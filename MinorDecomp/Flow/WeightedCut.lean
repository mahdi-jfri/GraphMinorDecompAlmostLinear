module

public import MinorDecomp.Flow.WeightedCutAns
import MinorDecomp.Wram.FastArithHook

/-!
# The vertex-weighted minimum cut of a small graph

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) makes a witness
minimal by a minimum cut for the vertex weights `w(v) = |V(T)| · |V(G)| + d(v)`. On a small graph,
such a cut can be found with an unweighted cut: blow up each vertex `v` into `w(v)` copies, and join
two copies when their vertices are equal or adjacent (`WeightedCutMath.lean`). A minimum separator
`S'` of the blow-up between the copies of `X₁` and the copies of `X₂` gives the vertices
`wcProj w n S'` all of whose copies are in `S'`. This set is a separator of `G` between `X₁` and
`X₂` (`wcProj_isSeparator`), and its weight is at most the weight of any separator
(`wcProj_weight_le`).

The program `wcCut` does this in seven steps:

1. `wcPrefix`: the first copy `wcOff w v` of each vertex, and the number `N` of copies;
2. `wcEmit`: the edges of the blow-up, after its number of vertices and of edges;
3. `incBuild`: the incidence arrays of the blow-up;
4. `wcMarks`: the marks of the copies of `X₁`, of `X₂`, of all copies, and the owner of each copy;
5. `disjointPaths` with `k = N + 1`, which must return a minimum separator `S'` (`wc_answer`);
6. `wcCount`: the number of copies of each vertex in `S'`;
7. `wcPick`: the marks of the vertices whose count is their weight.

With `m'` the number of edges of the blow-up, the work is `O((N + 1) · (N + m') + n + m · N)`,
which is polynomial in the size of the graph and in the weights. This is all that Korhonen needs:
the graphs of Lemma 15.22 have fewer than `(2s)^{k+2}` vertices and the weights are polynomial in
`‖G‖` and `‖T‖`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## The work area -/

/-- The bound `(m + 1) · N²` on the number of edges of the blow-up that `wcCut` reserves room
for, with `N` the number of copies. -/
def wcM (G : Graph) (wl : List ℕ) : ℕ :=
  G.m * (wcOff (wcW wl) G.n * wcOff (wcW wl) G.n) + wcOff (wcW wl) G.n * wcOff (wcW wl) G.n

/-- The size of the work area of `wcCut`: the offsets, the blow-up with room for `wcM` edges,
its incidence arrays, four arrays of marks, the area of `disjointPaths`, and the counts. -/
def wcSpace (G : Graph) (wl : List ℕ) : ℕ :=
  G.n + 1 + (2 * wcM G wl + 2) + (wcOff (wcW wl) G.n + 1 + 4 * wcM G wl) +
    4 * wcOff (wcW wl) G.n + flowSpace (wcOff (wcW wl) G.n) + G.n

lemma wc_join {a b : ℕ} (n m : ℕ) (hb : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  rw [hb, ← Assn.block_add]

lemma wc_inc_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  unfold Wram.incAssn Assn.adj
  have h1 := Assn.list_le_block (a := o) (l := offsets G.n (Wram.incNbrList G))
    (length_offsets G.n (Wram.incNbrList G))
  have h2 := Assn.list_le_block (a := o + G.n + 1) (l := targets G.n (Wram.incNbrList G))
    (Wram.length_targets_incNbrList hG)
  have h3 := Assn.list_le_block (a := o + G.n + 1 + (G.m + G.m))
    (l := targets G.n (Wram.incEidList G))
    (by rw [length_targets, Wram.start_incEidList_eq, Wram.start_incNbrList_eq hG])
  calc Assn.list o (offsets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1) (targets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G))
      ≤ Assn.block o (G.n + 1) *
        Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) := by gcongr
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        rw [show o + G.n + 1 = o + (G.n + 1) by wr_omega, ← Assn.block_add,
          show o + (G.n + 1) + (G.m + G.m) = o + (G.n + 1 + (G.m + G.m)) by wr_omega,
          ← Assn.block_add]

/-- All the pieces of the work area of `wcCut` form one block. -/
lemma wc_merge {h hE hi p1 hf cnt M N n : ℕ} {G : Graph} (hG : G.IsValid)
    {Of E Z A B V Ow O C : List ℕ} (hOf : Of.length = n + 1) (hhE : hE = h + n + 1)
    (hEl : E.length = 2 + 2 * G.m) (hZ : Z.length = 2 * (M - G.m)) (hmM : G.m ≤ M)
    (hhi : hi = hE + 2 + M + M) (hp1 : p1 = hi + G.n + 1 + (G.m + G.m) + (G.m + G.m))
    (hn : G.n = N) (hA : A.length = N) (hB : B.length = N) (hV : V.length = N)
    (hOw : Ow.length = N) (hhf : hf = p1 + N + N + N + N) (hO : O.length ≤ flowSpace N)
    (hcnt : cnt = hf + flowSpace N) (hC : C.length = n) :
    Assn.list h Of * Assn.list hE E * Assn.list (hE + E.length) Z *
        Wram.incAssn hi (hi + G.n + 1) (hi + G.n + 1 + (G.m + G.m)) G *
        Assn.list p1 A * Assn.list (p1 + N) B * Assn.list (p1 + N + N) V *
        Assn.list (p1 + N + N + N) Ow * Assn.list hf O *
        Assn.block (hf + O.length) (flowSpace N - O.length) * Assn.list cnt C ≤
      Assn.block h (n + 1 + (2 * M + 2) + (N + 1 + (G.m + G.m) + (G.m + G.m)) + 4 * N +
        flowSpace N + n) := by
  calc
    _ ≤ Assn.block h Of.length * Assn.block hE E.length * Assn.block (hE + E.length) Z.length *
        Assn.block hi (G.n + 1 + (G.m + G.m) + (G.m + G.m)) * Assn.block p1 A.length *
        Assn.block (p1 + N) B.length * Assn.block (p1 + N + N) V.length *
        Assn.block (p1 + N + N + N) Ow.length * Assn.block hf O.length *
        Assn.block (hf + O.length) (flowSpace N - O.length) * Assn.block cnt C.length := by
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) (wc_inc_le_block hi hG)) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) (Assn.list_le_block rfl)) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) le_rfl) (Assn.list_le_block rfl)
    _ = _ := by
      rw [wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega),
        wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega),
        wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega), wc_join _ _ (by wr_omega),
        wc_join _ _ (by wr_omega)]
      congr 1; wr_omega

/-- The marks written by `wcPick` for the counts of the copies in `S` are the marks of
`wcProj w n S` (`wcPick_eq`). -/
lemma wcPickF_eq {n : ℕ} {wl S : List ℕ} (hnd : S.Nodup) (hS : ∀ x ∈ S, x < wcOff (wcW wl) n) :
    (List.range n).map (wcPickF ((List.range n).map (wcCnt (wcW wl) n S)) wl) =
      wsMarks n (wcProj (wcW wl) n S.toFinset) := by
  rw [wsMarks, ← wcPick_eq hnd hS]
  refine List.map_congr_left fun v hv => ?_
  have hv' := List.mem_range.mp hv
  simp only [wcPickF]
  rw [List.getD_eq_getElem _ _ (by simpa using hv'), List.getElem_map, List.getElem_range]
  rfl

/-! ## The program -/

/-- The vertex-weighted minimum cut of Korhonen's Lemma 15.22: for the graph at `ge`, the weights
at `wa`, and the marks of `X₁` and `X₂` at `mA` and `mB`, write at `out` the marks of a
separator of minimum weight between `X₁` and `X₂`. The work area starts at `h`. -/
wram_def wcCut (pre emit inc marks flow count pick : ℕ) (ge, wa, mA, mB, out, h) {
  n := mem[ge]
  N := pre(wa, h, n)
  M := mem[ge + 1] * (N * N) + N * N
  hE := h + n + 1
  m := emit(ge, wa, h, hE + 2)
  mem[hE] := N
  mem[hE + 1] := m
  hi := hE + 2 + M + M
  p1 := inc(hE, hi)
  x := marks(p1, p1 + N, p1 + N + N, p1 + N + N + N, h, wa, mA, mB, n)
  hf := p1 + N + N + N + N
  x := flow(hi, hi + N + 1, hi + N + 1 + (m + m), N, p1, p1 + N, p1 + N + N, N + 1, hf)
  cnt := hf + 14 * N + 5
  x := count(hf, p1 + N + N + N, cnt)
  x := pick(cnt, wa, out, n)
  return 0
}

/-- The input of `wcCut`: the graph, its weights, the two sets, and the size of the tank. -/
structure WcCutArg where
  /-- The graph. -/
  G : Graph
  /-- The weights, one for each vertex. -/
  wl : List ℕ
  /-- The first set. -/
  X₁ : Finset ℕ
  /-- The second set. -/
  X₂ : Finset ℕ
  /-- The size of the tank. -/
  T : ℕ

/-- The spec of `wcCut`. Pre: a valid graph, one weight for each vertex, two sets of vertices,
and a tank of at least `wcSpace` cells. Post: at `out`, the marks of a set `C` that separates
`X₁` from `X₂` and whose weight is at most the weight of every separator between `X₁` and `X₂`.
The work area is left as a block of `u ≤ wcSpace` cells. -/
def wcCutSpec (w : ℕ) : Spec WcCutArg where
  pre x args := ⨆ (ge : ℕ) (wa : ℕ) (mA : ℕ) (mB : ℕ) (out : ℕ) (h : ℕ),
    ⌜args = [ge, wa, mA, mB, out, h] ∧ x.G.IsValid ∧ x.wl.length = x.G.n ∧
      x.X₁ ⊆ Finset.range x.G.n ∧ x.X₂ ⊆ Finset.range x.G.n ∧ wcSpace x.G x.wl ≤ x.T ∧
      h + x.T < 2 ^ w ∧ 15 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list wa x.wl * Assn.list mA (wsMarks x.G.n x.X₁) *
      Assn.list mB (wsMarks x.G.n x.X₂) * Assn.list out (List.replicate x.G.n 0) *
      Assn.tank h x.T
  post x args r := ⨆ (ge : ℕ) (wa : ℕ) (mA : ℕ) (mB : ℕ) (out : ℕ) (h : ℕ) (C : Finset ℕ)
      (u : ℕ),
    ⌜args = [ge, wa, mA, mB, out, h] ∧ r = 0 ∧ u ≤ wcSpace x.G x.wl ∧
      C ⊆ Finset.range x.G.n ∧ x.G.IsSeparator x.X₁ x.X₂ C ∧
      (∀ C', x.G.IsSeparator x.X₁ x.X₂ C' → ∑ v ∈ C, wcW x.wl v ≤ ∑ v ∈ C', wcW x.wl v)⌝ *
    Assn.list ge x.G.encode * Assn.list wa x.wl * Assn.list mA (wsMarks x.G.n x.X₁) *
      Assn.list mB (wsMarks x.G.n x.X₂) * Assn.list out (wsMarks x.G.n C) *
      Assn.block h u * Assn.tank (h + u) (x.T - u)

/-- The cost of `wcCut`, with `N` copies and `m'` edges in the blow-up. -/
def wcCutCost (x : WcCutArg) (_ : List ℕ) : ℕ :=
  wcEmitCost x.G x.wl +
    Wram.incBuildCost (wcOff (wcW x.wl) x.G.n) (wcEdges x.G (wcW x.wl)).length +
    disjointPathsCost (wcOff (wcW x.wl) x.G.n) (wcEdges x.G (wcW x.wl)).length
      (wcOff (wcW x.wl) x.G.n + 1) +
    85 * wcOff (wcW x.wl) x.G.n + 140 * x.G.n + 400

set_option maxHeartbeats 1000000 in
theorem wcCut_meets {w : ℕ} {p : Program} {f pre emit inc marks flow count pick : ℕ}
    (hp : p.procs[f]? = some (wcCut pre emit inc marks flow count pick))
    (hpre : Meets w p pre ((wcPrefixSpec w).withCost fun x _ => 30 * x.1 + 20))
    (hemit : Meets w p emit ((wcEmitSpec w).withCost fun x _ => wcEmitCost x.1 x.2.1))
    (hinc : Meets w p inc ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hmarks : Meets w p marks ((wcMarksSpec w).withCost fun x _ =>
      45 * wcOff (wcW x.2.1) x.1 + 70 * x.1 + 20))
    (hflow : Meets w p flow ((disjointPathsSpec w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k))
    (hcount : Meets w p count ((wcCountSpec w).withCost fun x _ => 40 * x.2.2.1.length + 20))
    (hpick : Meets w p pick ((wcPickSpec w).withCost fun x _ => 40 * x.1 + 20)) :
    Meets w p f ((wcCutSpec w).withCost wcCutCost) := by
  sep_enter ⟨G, wl, X₁, X₂, T⟩ with hG hwl hX₁ hX₂ hT hhT hw15
  have hw : 1 < 2 ^ w := by wr_omega
  wr_set N := wcOff (wcW wl) G.n with hN
  wr_set M := G.m * (N * N) + N * N with hM
  have henc := wc_encode_eq G
  have hlenc : G.encode.length = 2 + (G.m + G.m) := by
    rw [henc]; simp [length_edgeCells, Graph.m]; wr_omega
  have he0 : G.encode[0]'(by wr_omega) = G.n := by simp [henc]
  have he1 : G.encode[1]'(by wr_omega) = G.m := by simp [henc]
  have hMs : M = wcM G wl := rfl
  have hSp : wcSpace G wl = G.n + 1 + (2 * M + 2) + (N + 1 + 4 * M) + 4 * N + flowSpace N + G.n :=
    rfl
  have hEM : (wcEdges G (wcW wl)).length ≤ M := by
    have := length_wcEdges_le hG wl
    rw [← hN] at this
    wr_omega
  clear_value N M
  sep_step
  rw [he0] at hn
  subst hn
  sep_apply (show Assn.tank h T = Assn.tank h ((G.n + 1) + (T - (G.n + 1))) by congr 1; wr_omega)
  sep_apply (Assn.tank_take h (G.n + 1) (T - (G.n + 1)))
  have hNT : N + M + M ≤ T := by wr_omega
  sep_step from (G.n, wl)
  obtain rfl : N = N_1 := by rw [hN_1, hN]
  have hNN : N * N ≤ M := by wr_omega
  have hmNN : G.m * (N * N) ≤ M := by wr_omega
  have hM1 : G.encode[1]'(by wr_omega) * (N * N) < 2 ^ w := by rw [he1]; wr_omega
  have hM2 : G.encode[1]'(by wr_omega) * (N * N) + N * N < 2 ^ w := by rw [he1]; wr_omega
  sep_step
  rw [he1] at hM_1
  obtain rfl : M = M_1 := by rw [hM_1, hM]
  sep_step
  wr_set R1 := T - (G.n + 1) - 2 - 2 * M with hR1
  sep_apply (show Assn.tank (h + (G.n + 1)) (T - (G.n + 1)) =
      Assn.tank hE (2 + (2 * M + R1)) by congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take hE 2 (2 * M + R1))
  sep_apply (Assn.tank_take (hE + 2) (2 * M) R1)
  have hNw : wcOff (wcW wl) G.n < 2 ^ w := by rw [← hN]; wr_omega
  sep_step from (G, wl, M)
  sep_step
  sep_step
  rw [show ((List.replicate 2 0).set 0 N).set 1 m = [N, m] from rfl]
  obtain ⟨G', hG'⟩ : ∃ G', G' = wcGraph G (wcW wl) := ⟨_, rfl⟩
  have hG'n : G'.n = N := by rw [hG', hN]; rfl
  have hG'm : G'.m = m := by rw [hm, hG']; rfl
  have hG'e : G'.edges = wcEdges G (wcW wl) := by rw [hG']; rfl
  have hG'v : G'.IsValid := hG' ▸ wcGraph_isValid hG _
  have hEl : (edgeCells (wcEdges G (wcW wl))).length = m + m := by rw [length_edgeCells]; wr_omega
  sep_apply (Assn.list_append (hE + 2) (edgeCells (wcEdges G (wcW wl)))
    (List.replicate (2 * (M - (wcEdges G (wcW wl)).length)) 0))
  sep_apply (show Assn.list hE [N, m] * Assn.list (hE + 2) (edgeCells (wcEdges G (wcW wl))) =
      Assn.list hE G'.encode by
    rw [wc_encode_eq G', Assn.list_append, hG'n, hG'm, hG'e]; rfl)
  sep_step
  wr_set R2 := R1 - (N + 1 + (m + m) + (m + m)) with hR2
  sep_apply (show Assn.tank (hE + 2 + 2 * M) R1 =
      Assn.tank hi (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + R2) by
    rw [hG'n, hG'm]; congr 1 <;> wr_omega)
  sep_step from (G', R2)
  wr_set R3 := R2 - (N + N + N + N) with hR3
  sep_apply (show Assn.tank (hi + (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) R2 =
      Assn.tank p1 (N + (N + (N + (N + R3)))) by rw [hp1]; congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take p1 N (N + (N + (N + R3))))
  sep_apply (Assn.tank_take (p1 + N) N (N + (N + R3)))
  sep_apply (Assn.tank_take (p1 + N + N) N (N + R3))
  sep_apply (Assn.tank_take (p1 + N + N + N) N R3)
  sep_apply (show Assn.list p1 (List.replicate N 0) =
    Assn.list p1 (List.replicate (wcOff (wcW wl) G.n) 0) by rw [hN])
  sep_apply (show Assn.list (p1 + N) (List.replicate N 0) =
    Assn.list (p1 + N) (List.replicate (wcOff (wcW wl) G.n) 0) by rw [hN])
  sep_apply (show Assn.list (p1 + N + N) (List.replicate N 0) =
    Assn.list (p1 + N + N) (List.replicate (wcOff (wcW wl) G.n) 0) by rw [hN])
  sep_apply (show Assn.list (p1 + N + N + N) (List.replicate N 0) =
    Assn.list (p1 + N + N + N) (List.replicate (wcOff (wcW wl) G.n) 0) by rw [hN])
  have hmA : (wsMarks G.n X₁).length = G.n := by simp [wsMarks]
  have hmB : (wsMarks G.n X₂).length = G.n := by simp [wsMarks]
  sep_step from (G.n, wl, wsMarks G.n X₁, wsMarks G.n X₂)
  sep_step
  wr_set R4 := R3 - flowSpace N with hR4
  sep_apply (show Assn.tank (p1 + N + N + N + N) R3 = Assn.tank hf (flowSpace G'.n + R4) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_apply (show Wram.incAssn hi (hi + G'.n + 1) (hi + G'.n + 1 + (G'.m + G'.m)) G' =
      Wram.incAssn hi (hi + N + 1) (hi + N + 1 + (m + m)) G' by rw [hG'n, hG'm])
  have hlA : ((List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₁) wl G.n)).length =
      G'.n := by simp [hG'n, hN]
  have hlB : ((List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₂) wl G.n)).length =
      G'.n := by simp [hG'n, hN]
  have hlV : ((List.range (wcOff (wcW wl) G.n)).map fun _ => 1).length = G'.n := by
    simp [hG'n, hN]
  have hfw : hf + flowSpace G'.n < 2 ^ w := by rw [hG'n]; unfold flowSpace at *; wr_omega
  sep_step from (FlowInput.mk G'
    ((List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₁) wl G.n))
    ((List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₂) wl G.n))
    ((List.range (wcOff (wcW wl) G.n)).map fun _ => 1) (N + 1) R4)
  have hans := h_3
  rw [markSet_wcOnes, markSet_wcMarkF hX₁, markSet_wcMarkF hX₂, hN, hG'] at hans
  obtain ⟨S, As, hout, hSn, hSN, hmin⟩ := wc_answer hG hX₁ hX₂ hans
  subst hout
  clear h_3 hans
  have hSl : S.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hSn, hN]
    calc S.toFinset.card ≤ (Finset.range (wcOff (wcW wl) G.n)).card :=
          Finset.card_le_card fun i hi => Finset.mem_range.mpr (hSN i (List.mem_toFinset.mp hi))
      _ = _ := Finset.card_range _
  have h14 : 14 < 2 ^ w := by wr_omega
  have h14N : 14 * N < 2 ^ w := by unfold flowSpace at hSp; wr_omega
  have h14f : hf + 14 * N < 2 ^ w := by rw [hG'n] at hfw; unfold flowSpace at hfw; wr_omega
  -- flow output upper bound fits in a word
  have h14f5 : hf + 14 * N + 5 < 2 ^ w := by rw [hG'n] at hfw; unfold flowSpace at hfw; wr_omega
  sep_step
  wr_set R5 := R4 - G.n with hR5
  sep_apply (show Assn.tank (hf + flowSpace G'.n) R4 = Assn.tank cnt (G.n + R5) by
    rw [hG'n]; unfold flowSpace; congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take cnt G.n R5)
  sep_apply (show Assn.list hf (1 :: encList S ++ encList As) =
    Assn.list hf (1 :: S.length :: S ++ encList As) from rfl)
  sep_step from (wcW wl, G.n, S, encList As)
  have hcl : ((List.range G.n).map (wcCnt (wcW wl) G.n S)).length = G.n := by simp
  sep_step from (G.n, wl, (List.range G.n).map (wcCnt (wcW wl) G.n S))
  rw [wcPickF_eq hSn hSN]
  have hOl : (1 :: encList S ++ encList As).length ≤ flowSpace N := by
    rw [← hG'n]; unfold flowSpace; wr_omega
  have hGel : G'.encode.length = 2 + 2 * G'.m := by
    rw [wc_encode_eq G']; simp [length_edgeCells, Graph.m]; wr_omega
  sep_apply (show Assn.list (hE + 2 + (edgeCells (wcEdges G (wcW wl))).length)
        (List.replicate (2 * (M - (wcEdges G (wcW wl)).length)) 0) =
      Assn.list (hE + G'.encode.length) (List.replicate (2 * (M - G'.m)) 0) by
    rw [hGel, hEl, hG'm, ← hm, show hE + 2 + (m + m) = hE + (2 + 2 * m) by wr_omega])
  sep_apply (show Wram.incAssn hi (hi + N + 1) (hi + N + 1 + (m + m)) G' =
      Wram.incAssn hi (hi + G'.n + 1) (hi + G'.n + 1 + (G'.m + G'.m)) G' by rw [hG'n, hG'm])
  sep_apply (show Assn.list hf (1 :: S.length :: S ++ encList As) =
    Assn.list hf (1 :: encList S ++ encList As) from rfl)
  sep_apply (show Assn.block (hf + (1 :: encList S ++ encList As).length)
        (flowSpace G'.n - (1 :: encList S ++ encList As).length) =
      Assn.block (hf + (1 :: encList S ++ encList As).length)
        (flowSpace N - (1 :: encList S ++ encList As).length) by rw [hG'n])
  sep_apply (wc_merge (h := h) (hE := hE) (hi := hi) (p1 := p1) (hf := hf) (cnt := cnt) (M := M)
    (N := N) (n := G.n) hG'v (Of := wcOffs wl G.n) (E := G'.encode)
    (Z := List.replicate (2 * (M - G'.m)) 0)
    (A := (List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₁) wl G.n))
    (B := (List.range (wcOff (wcW wl) G.n)).map (wcMarkF (wsMarks G.n X₂) wl G.n))
    (V := (List.range (wcOff (wcW wl) G.n)).map fun _ => 1)
    (Ow := (List.range (wcOff (wcW wl) G.n)).map (wcOwner (wcW wl) G.n))
    (O := 1 :: encList S ++ encList As) (C := List.replicate G.n 0)
    (length_wcOffs wl G.n) hhE hGel (by simp) (by wr_omega) hhi hp1 hG'n (by simp [hN])
    (by simp [hN]) (by simp [hN]) (by simp [hN]) hhf hOl
    (by rw [hcnt]; unfold flowSpace; wr_omega) (by simp))
  wr_set u := G.n + 1 + (2 * M + 2) + (N + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + 4 * N +
    flowSpace N + G.n with hu
  have hmM : G'.m ≤ M := by wr_omega
  have hu' : u ≤ wcSpace G wl := by rw [hSp, hu]; wr_omega
  sep_apply (show Assn.tank (cnt + G.n) R5 = Assn.tank (h + u) (T - u) by
    rw [hcnt]; unfold flowSpace at *; congr 1 <;> wr_omega)
  have hc : 30 * G.n + 20 + wcEmitCost G wl + Wram.incBuildCost G'.n G'.m +
      (45 * wcOff (wcW wl) G.n + 70 * G.n + 20) + disjointPathsCost G'.n G'.m (N + 1) +
      (40 * S.length + 20) + (40 * G.n + 20) + 200 ≤
      wcCutCost { G := G, wl := wl, X₁ := X₁, X₂ := X₂, T := T } [ge, wa, mA, mB, out, h] := by
    unfold wcCutCost
    simp only
    rw [hG'n, hG'm, hm, hN]
    rw [hN] at hSl
    wr_omega
  have hsep := wcProj_isSeparator hG hX₁ hmin.1
  have hwt : ∀ C', G.IsSeparator X₁ X₂ C' →
      ∑ v ∈ wcProj (wcW wl) G.n S.toFinset, wcW wl v ≤ ∑ v ∈ C', wcW wl v :=
    fun C' hC' => wcProj_weight_le hG hX₁ hX₂ hmin hC'
  have hsub : wcProj (wcW wl) G.n S.toFinset ⊆ Finset.range G.n := Finset.filter_subset _ _
  clear_value u R5 R4 R3 R2 R1
  clear hlA hlB hlV hmA hmB hcl hEl hGel hM1 hM2 hlenc henc he0 he1 hOl h_2 hmin hSN hSn hpre hemit
    hinc hmarks hflow hcount hpick
  sep_step

end MinorDecomp.Flow
