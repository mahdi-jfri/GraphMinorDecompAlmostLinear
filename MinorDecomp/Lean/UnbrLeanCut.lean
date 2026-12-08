module

public import MinorDecomp.Lean.UnbrLeanCutAux
public import MinorDecomp.Flow.MainProof
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 15.18 as a program

Lemma 15.18 (`lem:alinkedwitness`) turns a non-`k`-lean-witness
`(N[C], V(G) \ C, t, t)` into an `A`-linked one. Korhonen builds the graph `G[N[C]]` without the
edges inside `N(C)`, in time `(|C| + k)^{O(1)}`, and finds in it a minimum cut `(X, Y)` between
`bag(t) ∩ N[C]` and `N(C)` with the Ford–Fulkerson algorithm.

The program `alCut` does this in a work area of `alW |C| k` cells taken from the tank:

1. `alNum` numbers the vertices of `N[C]`, with `C` first (`UnbrLeanCutNum.lean`);
2. `alEmit` writes the small graph `alGraph N L |C|` (`UnbrLeanCutEmit.lean`);
3. `Wram.incBuild` turns it into incidence arrays;
4. `alMarks` writes the marks of the numbers of `bag(t) ∩ N[C]`, of `N(C)`, and of all numbers;
5. `Flow.disjointPaths` is asked for `|N(C)| + 1` disjoint paths; it returns a minimum cut;
6. `alOut` writes the vertices of the side `X` and of the separator `S = X ∩ Y` of `G`;
7. `alClear` clears the numbers.

The postcondition is the minimum cut `IsMinLinkCut` (by `alCut_answer`). When
`(N[C], V(G) \ C, t, t)` is a non-`k`-lean-witness, `aLinked_of_minLinkCut` turns it into the
conclusion of Lemma 15.18. The cost `alCutCost` is at most
`4000 (|C| + k + 1)³` (`alCutCost_le`). The module `alCutMod` holds the procedures, and
`alCutMod_meets` is the module theorem.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Bounds -/

/-- The size of the work area of `alCut`. -/
def alW (r k : ℕ) : ℕ := 6 * (r * (r + k)) + 18 * (r + k) + 8

/-- The degree of a vertex of `C` is at most `|N[C]|`, since all its neighbours are in `N[C]`. -/
lemma AlNum.deg_le {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) {j : ℕ} (hj : j < Cl.length) :
    (N (L.getD j 0)).length ≤ L.length := by
  have hnd := (hN _ (h.getD_lt_of_lt hj)).1
  rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup h.nodup]
  exact Finset.card_le_card fun y hy =>
    List.mem_toFinset.mpr (h.nbr_mem hG hN hj (List.mem_toFinset.mp hy))

lemma AlNum.length_eq {G : Graph} {N : ℕ → List ℕ} {Cl L : List ℕ} (h : AlNum G N Cl L)
    (hCl : Cl.Nodup) : L.length = Cl.length + (G.setNbr Cl.toFinset).card := by
  rw [← List.toFinset_card_of_nodup h.nodup, ← List.toFinset_card_of_nodup hCl,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext x; rw [List.mem_toFinset, h.mem]
  · exact Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp hx').2 hx

lemma AlNum.edges_le {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) :
    (alEdges N L Cl.length).length ≤ Cl.length * L.length := by
  refine le_trans (length_alEdges_le N L _) ?_
  have : ∀ j ∈ List.range Cl.length, (N (L.getD j 0)).length ≤ L.length := fun j hj =>
    h.deg_le hG hN (List.mem_range.mp hj)
  calc ((List.range Cl.length).map fun j => (N (L.getD j 0)).length).sum
      ≤ ((List.range Cl.length).map fun _ => L.length).sum := List.sum_le_sum this
    _ = Cl.length * L.length := by simp

lemma AlNum.take_eq {G : Graph} {N : ℕ → List ℕ} {Cl L : List ℕ} (h : AlNum G N Cl L) :
    L.take Cl.length = Cl := by
  obtain ⟨t, ht⟩ := h.pre
  rw [← ht, List.take_left]

/-! ## Joining the pieces of the work area -/

lemma al_inc_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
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

lemma alGraph_encode_length (N : ℕ → List ℕ) (L : List ℕ) (r : ℕ) :
    (alGraph N L r).encode.length = 2 + 2 * (alEdges N L r).length := by
  simp only [Graph.encode, encPairs, List.length_cons, alGraph]
  rw [show (alEdges N L r).flatMap (fun p => [p.1, p.2]) = edgeCells (alEdges N L r) from rfl,
    length_edgeCells]; wr_omega

lemma al_join {a b : ℕ} (n m : ℕ) (hb : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  rw [hb, ← Assn.block_add]

/-- All the pieces of the work area of `alCut` form one block. -/
lemma al_merge {h hi p1 hf M n : ℕ} {G : Graph} (hG : G.IsValid) {E Z A B V O : List ℕ}
    (hE : E.length = 2 + 2 * G.m) (hZ : Z.length = 2 * (M - G.m)) (hmM : G.m ≤ M)
    (hhi : hi = h + 2 + M + M) (hp1 : p1 = hi + G.n + 1 + (G.m + G.m) + (G.m + G.m))
    (hn : G.n = n) (hA : A.length = n) (hB : B.length = n) (hV : V.length = n)
    (hhf : hf = p1 + n + n + n) (hO : O.length ≤ Flow.flowSpace n) :
    Assn.list h E * Assn.list (h + E.length) Z *
        Wram.incAssn hi (hi + G.n + 1) (hi + G.n + 1 + (G.m + G.m)) G *
        Assn.list p1 A * Assn.list (p1 + n) B * Assn.list (p1 + n + n) V * Assn.list hf O *
        Assn.block (hf + O.length) (Flow.flowSpace n - O.length) ≤
      Assn.block h (2 * M + 2 + (n + 1 + (G.m + G.m) + (G.m + G.m)) + 3 * n +
        Flow.flowSpace n) := by
  calc
    _ ≤ Assn.block h E.length * Assn.block (h + E.length) Z.length *
        Assn.block hi (G.n + 1 + (G.m + G.m) + (G.m + G.m)) * Assn.block p1 A.length *
        Assn.block (p1 + n) B.length * Assn.block (p1 + n + n) V.length *
        Assn.block hf O.length * Assn.block (hf + O.length) (Flow.flowSpace n - O.length) := by
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
        (al_inc_le_block hi hG)) (Assn.list_le_block rfl)) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) (Assn.list_le_block rfl)) le_rfl
    _ = _ := by
      rw [al_join _ _ rfl, al_join _ _ (by wr_omega), al_join _ _ (by wr_omega),
        al_join _ _ (by wr_omega), al_join _ _ (by wr_omega), al_join _ _ (by wr_omega),
        al_join _ _ (by wr_omega)]
      congr 1; wr_omega

lemma al_length_le {As : List ℕ} {n : ℕ} (hnd : As.Nodup) (h : ∀ i ∈ As, i < n) :
    As.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc As.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun i hi => Finset.mem_range.mpr (h i (List.mem_toFinset.mp hi))
    _ = n := Finset.card_range n

/-! ## The program -/

/-- Korhonen's Lemma 15.18: the minimum cut of `G[N[C]]` between `bag(t) ∩ N[C]` and `N(C)`,
written as the side `X` at `xo` and the separator `S` (with `|S|` first) at `so`. Returns
`|X|`. -/
wram_def alCut (num emit inc marks flow out clear : ℕ) (o, nb, xm, nm, cP, r, k, vl, xo, so, h) {
  nn := num(o, nb, nm, cP, r, vl)
  M := r * (r + k)
  m := emit(o, nb, nm, vl, h, r, nn)
  hi := h + 2 + M + M
  p1 := inc(h, hi)
  x := marks(xm, vl, nn, r, p1, p1 + nn, p1 + nn + nn)
  hf := p1 + nn + nn + nn
  x := flow(hi, hi + nn + 1, hi + nn + 1 + (m + m), nn, p1, p1 + nn, p1 + nn + nn, nn - r + 1, hf)
  al := out(vl, hf, xo, so)
  x := clear(nm, vl, nn)
  return al
}

/-- The input of `alCut`: the graph with its adjacency lists, `k`, the root bag `X₀`, the list
`Cl` of `C` (followed by `cb` in its array), the old contents of the scratch array of the
numbering and of the two output arrays, and the size of the tank. -/
structure AlCutArg where
  /-- The graph. -/
  G : Graph
  /-- Its adjacency lists. -/
  N : ℕ → List ℕ
  /-- The bound on the order of the witness. -/
  k : ℕ
  /-- The root bag. -/
  X₀ : Finset ℕ
  /-- The list of `C`. -/
  Cl : List ℕ
  /-- The rest of the array of `C`. -/
  cb : List ℕ
  /-- The scratch array of the numbering. -/
  vb : List ℕ
  /-- The output array of `X`. -/
  xb : List ℕ
  /-- The output array of `S`. -/
  sb : List ℕ
  /-- The size of the tank. -/
  T : ℕ

/-- The spec of `alCut`. Pre: `|N(C)| < k`, room for `|C| + k` vertices in the scratch arrays,
and a tank of at least `alW |C| k` cells. Post: the side `X` (at `xo`) and the separator `S`
(at `so`, after `|S|`) of a minimum cut `(X, Y)` of `G[N[C]]` between `X₀ ∩ N[C]` and `N(C)`,
with `X ∩ Y = S`. When `(N[C], V(G) \ C, t, t)` is a non-`k`-lean-witness for a tree
decomposition with `bag(t) = X₀`, `aLinked_of_minLinkCut` turns this into the conclusion of
Lemma 15.18. The work area is left as a block of `u ≤ alW |C| k` cells, and the arrays of marks
and numbers are as before. -/
def alCutSpec (w : ℕ) : Spec AlCutArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ) (xo : ℕ) (so : ℕ)
      (h : ℕ),
    ⌜args = [o, nb, xm, nm, cP, x.Cl.length, x.k, vl, xo, so, h] ∧ x.G.IsValid ∧
      x.G.IsAdjList x.N ∧ x.Cl.Nodup ∧ (∀ c ∈ x.Cl, c < x.G.n) ∧
      (x.G.setNbr x.Cl.toFinset).card < x.k ∧ x.Cl.length + x.k ≤ x.vb.length ∧
      x.Cl.length + x.k ≤ x.xb.length ∧ x.k ≤ x.sb.length ∧ alW x.Cl.length x.k ≤ x.T ∧
      h + x.T < 2 ^ w ∧ x.vb.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X₀) *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list cP (x.Cl ++ x.cb) * Assn.list vl x.vb *
      Assn.list xo x.xb * Assn.list so x.sb * Assn.tank h x.T
  post x args v := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ) (xo : ℕ) (so : ℕ)
      (h : ℕ) (vb' : List ℕ) (Xl : List ℕ) (Sl : List ℕ) (u : ℕ),
    ⌜args = [o, nb, xm, nm, cP, x.Cl.length, x.k, vl, xo, so, h] ∧ v = Xl.length ∧
      vb'.length = x.vb.length ∧ u ≤ alW x.Cl.length x.k ∧ Xl.Nodup ∧ Sl.Nodup ∧
      Xl.length ≤ x.Cl.length + x.k ∧ Sl.length < x.k ∧
      (∃ Y, IsMinLinkCut x.G x.X₀ x.Cl.toFinset Xl.toFinset Y ∧ Xl.toFinset ∩ Y = Sl.toFinset)⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n x.X₀) *
      Assn.list nm (wsMarks x.G.n ∅) * Assn.list cP (x.Cl ++ x.cb) * Assn.list vl vb' *
      Assn.list xo (Xl ++ x.xb.drop Xl.length) *
      Assn.list so ((Sl.length :: Sl) ++ x.sb.drop (Sl.length + 1)) *
      Assn.block h u * Assn.tank (h + u) (x.T - u)

/-- The cost of `alCut`, with `n' = |N[C]|` and `m'` the number of edges of the small graph. -/
def alCutCost (x : AlCutArg) (_ : List ℕ) : ℕ :=
  alNumCost x.N x.Cl + alEmitCost x.N (alNumList x.N x.Cl x.Cl.length) x.Cl.length +
    Wram.incBuildCost (alNumList x.N x.Cl x.Cl.length).length
      (alEdges x.N (alNumList x.N x.Cl x.Cl.length) x.Cl.length).length +
    Flow.disjointPathsCost (alNumList x.N x.Cl x.Cl.length).length
      (alEdges x.N (alNumList x.N x.Cl x.Cl.length) x.Cl.length).length
      ((alNumList x.N x.Cl x.Cl.length).length - x.Cl.length + 1) +
    150 * (alNumList x.N x.Cl x.Cl.length).length + 200

/-! ## The cost bound -/

lemma AlNum.alDeg_le {G : Graph} (hG : G.IsValid) {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    {Cl L : List ℕ} (h : AlNum G N Cl L) : alDeg N Cl ≤ Cl.length * L.length := by
  have hc : ∀ c ∈ Cl, (N c).length ≤ L.length := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have := h.deg_le hG hN hj
    rwa [h.getD_of_lt hj, List.getD_eq_getElem _ _ hj] at this
  calc alDeg N Cl ≤ (Cl.map fun _ => L.length).sum := List.sum_le_sum hc
    _ = Cl.length * L.length := by simp

/-- The cost of `alCut` is `O((|C| + k)³)`, as in the proof of Lemma 15.18,
where Korhonen spends `(|C| + k)^{O(1)}` time on the graph `G[N[C]]` with `|N[C]| < |C| + k`
vertices. -/
theorem alCutCost_le (x : AlCutArg) (out : List ℕ) (hG : x.G.IsValid) (hN : x.G.IsAdjList x.N)
    (hCl : x.Cl.Nodup) (hCn : ∀ c ∈ x.Cl, c < x.G.n)
    (hNk : (x.G.setNbr x.Cl.toFinset).card < x.k) :
    alCutCost x out ≤ 4000 * (x.Cl.length + x.k + 1) ^ 3 := by
  obtain ⟨G, N, k, X₀, Cl, cb, vb, xb, sb, T⟩ := x
  simp only at hG hN hCl hCn hNk ⊢
  have hA := alNum_final hG hN hCl hCn
  have hLlen := hA.length_eq hCl
  have hdeg := hA.alDeg_le hG hN
  have hm := hA.edges_le hG hN
  have htk := hA.take_eq
  unfold alCutCost alNumCost alEmitCost Wram.incBuildCost
  simp only
  rw [htk]
  generalize alNumList N Cl Cl.length = L at *
  generalize L.length = n' at *
  generalize (alEdges N L Cl.length).length = m' at *
  generalize Cl.length = r at *
  obtain ⟨K, hK⟩ : ∃ K, K = r + k + 1 := ⟨_, rfl⟩
  rw [show (r + k + 1) ^ 3 = K * (K * K) by rw [hK]; ring]
  have hn'K : n' ≤ K := by wr_omega
  have hrK : r ≤ K := by wr_omega
  have hkkK : n' - r + 1 ≤ K := by wr_omega
  have h1 : r * n' ≤ K * K := Nat.mul_le_mul hrK hn'K
  have h2 : (n' - r + 1) * n' ≤ K * K := Nat.mul_le_mul hkkK hn'K
  have h3 : (n' - r + 1) * m' ≤ K * (K * K) :=
    le_trans (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul hkkK h1)
  have h4 : K ≤ K * K := Nat.le_mul_of_pos_left K (by wr_omega)
  have h5 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hdp : Flow.disjointPathsCost n' m' (n' - r + 1) ≤
      900 * ((n' - r + 1) * n') + 250 * ((n' - r + 1) * m') + 250 * (n' - r + 1) + 280 * n' +
        260 := by
    unfold Flow.disjointPathsCost
    rw [show (n' - r + 1) * (900 * n' + 250 * m' + 250) =
      900 * ((n' - r + 1) * n') + 250 * ((n' - r + 1) * m') + 250 * (n' - r + 1) by ring]
    split_ifs <;> wr_omega
  wr_omega

set_option maxHeartbeats 1000000 in
theorem alCut_meets {w : ℕ} {p : Program} {f num emit inc marks flow out clear : ℕ}
    (hp : p.procs[f]? = some (alCut num emit inc marks flow out clear))
    (hnum : Meets w p num ((alNumSpec w).withCost fun x _ => alNumCost x.2.1 x.2.2.1))
    (hemit : Meets w p emit ((alEmitSpec w).withCost fun x _ =>
      alEmitCost x.2.1 x.2.2.1 x.2.2.2.2.2))
    (hinc : Meets w p inc ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hmarks : Meets w p marks ((alMarksSpec w).withCost fun x _ => 40 * x.2.2.1.length + 20))
    (hflow : Meets w p flow ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hout : Meets w p out ((alOutSpec w).withCost fun x _ =>
      30 * x.2.2.1.length + 30 * x.2.2.2.1.length + 45))
    (hclear : Meets w p clear ((alClearSpec w).withCost fun x _ => 20 * x.2.1.length + 15)) :
    Meets w p f ((alCutSpec w).withCost alCutCost) := by
  sep_enter ⟨G, N, k, X₀, Cl, cb, vb, xb, sb, T⟩ with hG hN hCl hCn hNk hvb hxb hsb hT hhw hvw hw3
  have hNn : ∀ x < G.n, ∀ y ∈ N x, y < G.n := fun x hx y hy =>
    (hG.adj_lt (((hN x hx).2 y).mp hy)).2
  have hA := alNum_final hG hN hCl hCn
  wr_set L := alNumList N Cl Cl.length with hL
  have hLlen := hA.length_eq hCl
  have hLv : L.length ≤ vb.length := by wr_omega
  sep_step from (G.n, N, Cl, cb, vb)
  sep_step
  have hEM : (alEdges N L Cl.length).length ≤ M := by
    have := hA.edges_le hG hN
    rw [hM]
    exact le_trans this (Nat.mul_le_mul_left _ (by wr_omega))
  have hWM : 2 * M + 2 ≤ T := by unfold alW at hT; wr_omega
  sep_apply (show Assn.tank h T = Assn.tank h ((2 * M + 2) + (T - (2 * M + 2))) by
    congr 1; wr_omega)
  sep_apply (Assn.tank_take h (2 * M + 2) (T - (2 * M + 2)))
  sep_step from (G.n, N, L, vb.drop L.length, M, Cl.length)
  sep_step
  wr_set G' := alGraph N L Cl.length with hG'
  have hG'v : G'.IsValid := alGraph_isValid hG hN hA
  wr_set m' := (alEdges N L Cl.length).length with hm'
  have hG'n : G'.n = L.length := rfl
  have hG'm : G'.m = m' := rfl
  have hLk : L.length < Cl.length + k := by wr_omega
  have hTW : 2 * M + 2 + (L.length + 1 + (m' + m') + (m' + m')) + 3 * L.length +
      Flow.flowSpace L.length ≤ T := by
    unfold alW at hT; unfold Flow.flowSpace; rw [hM] at hEM ⊢; wr_omega
  wr_set R1 := T - (2 * M + 2) - (L.length + 1 + (m' + m') + (m' + m')) with hR1
  sep_apply (Assn.list_append h G'.encode (List.replicate (2 * (M - m')) 0))
  sep_apply (show Assn.tank (h + (2 * M + 2)) (T - (2 * M + 2)) =
      Assn.tank (h + 2 + M + M) (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + R1) by
    rw [hG'n, hG'm]; congr 1 <;> wr_omega)
  sep_step from (G', R1)
  have hLn : ∀ x ∈ L, x < G.n := fun x hx => by
    rcases Finset.mem_union.mp ((hA.mem x).mp hx) with h1 | h1
    · exact hCn x (List.mem_toFinset.mp h1)
    · exact Finset.mem_range.mp (Graph.setNbr_subset_range G _ h1)
  subst h_7
  wr_set R2 := R1 - 3 * L.length with hR2
  sep_apply (show Assn.tank (hi + (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) R1 =
      Assn.tank p1 (L.length + (L.length + (L.length + R2))) by
    rw [hp1]; congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take p1 L.length (L.length + (L.length + R2)))
  sep_apply (Assn.tank_take (p1 + L.length) L.length (L.length + R2))
  sep_apply (Assn.tank_take (p1 + L.length + L.length) L.length R2)
  sep_step from (G.n, X₀, L, vb.drop L.length, Cl.length)
  sep_step
  wr_set R3 := R2 - Flow.flowSpace L.length with hR3
  sep_apply (show Assn.tank (p1 + L.length + L.length + L.length) R2 =
      Assn.tank hf (Flow.flowSpace G'.n + R3) by rw [hhf, hG'n]; congr 1; wr_omega)
  sep_apply (show Wram.incAssn hi (hi + G'.n + 1) (hi + G'.n + 1 + (G'.m + G'.m)) G' =
      Wram.incAssn hi (hi + L.length + 1) (hi + L.length + 1 + (m + m)) G' by
    rw [hG'n, hG'm, hm])
  sep_step from (Flow.FlowInput.mk G' (wsMarks L.length (alXH L X₀))
    (wsMarks L.length (alZH L Cl.length)) (List.replicate L.length 1)
    (L.length - Cl.length + 1) R3)
  have hans := ‹Flow.IsDisjointPathsAnswer G' _ _ _ _ _›
  rw [Flow.markSet_replicate_one,
    markSet_wsMarks (X := alXH L X₀) (by unfold alXH; exact Finset.filter_subset _ _),
    markSet_wsMarks (X := alZH L Cl.length) (by unfold alZH; exact Finset.filter_subset _ _)]
    at hans
  obtain ⟨S, As, hres, hSnd, hAsnd, hAsL, hSAs, hSlen, Y, hY, hXY⟩ := alCut_answer hG hN hA hans
  subst hres
  have hAsl : As.length ≤ L.length := al_length_le hAsnd hAsL
  have hSl : S.length ≤ As.length := by
    rw [← List.toFinset_card_of_nodup hSnd, ← List.toFinset_card_of_nodup hAsnd]
    exact Finset.card_le_card fun i hi =>
      List.mem_toFinset.mpr (hSAs i (List.mem_toFinset.mp hi))
  clear_value R3 R2 R1 m' G' L
  clear h_2 h_3 hans
  have hSL : ∀ i ∈ S, i < L.length := fun i hi => hAsL i (hSAs i hi)
  have hS1 : S.length + 1 ≤ sb.length := by wr_omega
  have hAx : As.length ≤ xb.length := by wr_omega
  sep_step from (L, vb.drop L.length, S, As, xb, sb)
  have hLnd : L.Nodup := hA.nodup
  sep_step from (G.n, L, vb.drop L.length)
  sep_apply (show Wram.incAssn hi (hi + L.length + 1) (hi + L.length + 1 + (m + m)) G' =
      Wram.incAssn hi (hi + G'.n + 1) (hi + G'.n + 1 + (G'.m + G'.m)) G' by rw [hG'n, hG'm, hm])
  sep_apply (show Assn.block (hf + (1 :: encList S ++ encList As).length)
        (Flow.flowSpace G'.n - (1 :: encList S ++ encList As).length) =
      Assn.block (hf + (1 :: encList S ++ encList As).length)
        (Flow.flowSpace L.length - (1 :: encList S ++ encList As).length) by rw [hG'n])
  sep_apply (al_merge (h := h) (hi := hi) (p1 := p1) (hf := hf) (M := M) (n := L.length) hG'v
    (E := G'.encode) (Z := List.replicate (2 * (M - m')) 0)
    (A := wsMarks L.length (alXH L X₀)) (B := wsMarks L.length (alZH L Cl.length))
    (V := List.replicate L.length 1) (O := 1 :: encList S ++ encList As)
    (by rw [hG', alGraph_encode_length]; rfl) (by rw [List.length_replicate, hG'm])
    (by wr_omega) hhi (by wr_omega) hG'n (by simp [wsMarks]) (by simp [wsMarks]) (by simp) hhf
    (by rw [alAns_length]; unfold Flow.flowSpace; wr_omega))
  wr_set g : ℕ → ℕ := fun i => L.getD i 0 with hg
  wr_set u := 2 * M + 2 + (L.length + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + 3 * L.length +
    Flow.flowSpace L.length with hu
  have hu' : u ≤ alW Cl.length k := by
    rw [hu, hG'm]; unfold alW Flow.flowSpace; rw [hM] at hEM ⊢; wr_omega
  sep_apply (show Assn.tank (hf + Flow.flowSpace G'.n) R3 = Assn.tank (h + u) (T - u) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_apply (show Assn.list xo (As.map g ++ xb.drop As.length) =
    Assn.list xo (As.map g ++ xb.drop (As.map g).length) by rw [List.length_map])
  sep_apply (show Assn.list so (S.length :: S.map g ++ sb.drop (S.length + 1)) =
    Assn.list so (((S.map g).length :: S.map g) ++ sb.drop ((S.map g).length + 1)) by
      rw [List.length_map, List.cons_append])
  sep_step
  all_goals first
    | exact ⟨Y, hY, hXY⟩
    | exact List.Nodup.map_on (fun a ha b hb hab => hA.injOn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hAsL a ha)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hAsL b hb))) hab) hAsnd
    | exact List.Nodup.map_on (fun a ha b hb hab => hA.injOn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSL a ha)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSL b hb))) hab) hSnd
    | exact fun i hi => ⟨hA.getD_lt_of_lt hi, fun y hy => hA.nbr_mem hG hN hi hy⟩
    | (rw [hG'n]; unfold Flow.flowSpace at *; wr_omega)
    | (simp only [alCutCost]; rw [← hL, hG'n, hG'm, hm']; wr_omega)
    | (unfold alW at hT; wr_omega)

/-! ## The module -/

/-- The procedures of Lemma 15.18. A program that places this module must also place
`arrayMod`, `stackMod`, `Wram.incMod` and `Flow.flowMod`. -/
def alCutMod : WordRAM.Module String :=
  ⟨[("alNumNbr", fun _ => alNumNbr),
    ("alNum", fun idx => alNum (idx "alNumNbr")),
    ("alEmitNbr", fun _ => alEmitNbr),
    ("alEmit", fun idx => alEmit (idx "alEmitNbr")),
    ("alMarks", fun _ => alMarks),
    ("alOut", fun _ => alOut),
    ("alClear", fun _ => alClear),
    ("alCut", fun idx => alCut (idx "alNum") (idx "alEmit") (idx "incBuild") (idx "alMarks")
      (idx "disjointPaths") (idx "alOut") (idx "alClear"))]⟩

theorem alCutMod_noRand : alCutMod.NoRand := by
  unfold alCutMod
  wram_no_rand

/-- **Korhonen, Lemma 15.18**, in every program that places `alCutMod` with `arrayMod`,
`stackMod`, `Wram.incMod` and `Flow.flowMod`. -/
theorem alCutMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hp : alCutMod.Placed p idx) :
    Meets w p (idx "alCut") ((alCutSpec w).withCost alCutCost) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod]))
  have hqnew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by first | mem_step | simp [stackMod]))
  have henq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by first | mem_step | simp [stackMod]))
  have hdeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by first | mem_step | simp [stackMod]))
  have hqsz := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by first | mem_step | simp [stackMod]))
  have hscan := Flow.flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => Flow.flowBfsScanOut (idx "enqueue"))
      (by first | mem_step | simp [Flow.flowMod])) henq
  have hbfs := Flow.flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound")
      (b := fun idx => Flow.flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
        (idx "queueSize") (idx "flowBfsScanOut")) (by first | mem_step | simp [Flow.flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := Flow.flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => Flow.flowAugRemove) (by first | mem_step | simp [Flow.flowMod]))
  have hadd := Flow.flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => Flow.flowAugAdd) (by first | mem_step | simp [Flow.flowMod]))
  have hwo := Flow.flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => Flow.flowWriteOnePath)
      (by first | mem_step | simp [Flow.flowMod]))
  have hwP := Flow.flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => Flow.flowWritePaths (idx "flowWriteOnePath"))
      (by first | mem_step | simp [Flow.flowMod])) hwo
  have hwS := Flow.flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => Flow.flowWriteSep) (by first | mem_step | simp [Flow.flowMod]))
  have hdp := Flow.disjointPaths_meets
    (hfl.get (n := "disjointPaths")
      (b := fun idx => Flow.disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound")
        (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep"))
      (by first | mem_step | simp [Flow.flowMod]))
    hfill hqnew hbfs hrem hadd hwP hwS
  have hcnt := Wram.incCount_meets hw
    (hinc.get (n := "incCount") (b := fun _ => Wram.incCount) (by first | mem_step | simp [Wram.incMod]))
  have hifl := Wram.incFill_meets hw
    (hinc.get (n := "incFill") (b := fun _ => Wram.incFill) (by first | mem_step | simp [Wram.incMod]))
  have hib := Wram.incBuild_meets hw
    (hinc.get (n := "incBuild")
      (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by first | mem_step | simp [Wram.incMod])) hcnt hpre hifl
  have hnn := alNumNbr_meets (w := w)
    (hp.get (n := "alNumNbr") (b := fun _ => alNumNbr) (by first | mem_step | simp [alCutMod]))
  have hnum := alNum_meets
    (hp.get (n := "alNum") (b := fun idx => alNum (idx "alNumNbr")) (by first | mem_step | simp [alCutMod])) hnn
  have hen := alEmitNbr_meets (w := w)
    (hp.get (n := "alEmitNbr") (b := fun _ => alEmitNbr) (by first | mem_step | simp [alCutMod]))
  have hem := alEmit_meets
    (hp.get (n := "alEmit") (b := fun idx => alEmit (idx "alEmitNbr")) (by first | mem_step | simp [alCutMod])) hen
  have hmk := alMarks_meets (w := w)
    (hp.get (n := "alMarks") (b := fun _ => alMarks) (by first | mem_step | simp [alCutMod]))
  have hout := alOut_meets (w := w)
    (hp.get (n := "alOut") (b := fun _ => alOut) (by first | mem_step | simp [alCutMod]))
  have hcl := alClear_meets (w := w)
    (hp.get (n := "alClear") (b := fun _ => alClear) (by first | mem_step | simp [alCutMod]))
  exact alCut_meets
    (hp.get (n := "alCut") (b := fun idx => alCut (idx "alNum") (idx "alEmit") (idx "incBuild")
      (idx "alMarks") (idx "disjointPaths") (idx "alOut") (idx "alClear")) (by first | mem_step | simp [alCutMod]))
    hnum hem hib hmk hdp hout hcl

end MinorDecomp
