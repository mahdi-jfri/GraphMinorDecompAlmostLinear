module

public import MinorDecomp.Nest.Lemma108NetM
public import MinorDecomp.Nest.Lemma108KeepG
public import MinorDecomp.Nest.Lemma108Ends
public import MinorDecomp.Nest.Lemma108Rim
public import MinorDecomp.Flow.MainProof
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The cut between the blue gaps (a step of `splitEntry`, the program)

The separation step runs a flow in the network from the blue ends of gap `0`
to the blue ends of gap `1`. There is no flow of value `k = 2B - 1` (`Drawn.no_flow`), so the
flow returns a separator `S` of fewer than `k` vertices. The program keeps the vertices of `S` in
the inner region at level `x` and off both boundary cycles: this is `Z₂` (`Drawn.sepOfCut`).

`l108Cut` takes the graph `G`, the masks of the network (`l108NetM`), the state (for the blue
ends) and the words of the drawing (for the region and the boundary cycles). It works in a tank:

1. `l108KeepG` writes the network as a graph, and `incBuild` its incidence arrays;
2. `l108MarkEnds` writes the marks of the two sets of blue ends;
3. `disjointPaths` returns the separator `S`;
4. `l108PartsOr3` and `l108RimSeg` write the masks of the region and of the two boundary cycles;
5. `l108FiltL` keeps the vertices of `S` in the region and off the boundary cycles.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The separator `Z₂` from the cut between the blue gaps. -/
wram_def l108Cut (keepP incP endsP flowP or3P rimP filtP : ℕ)
    (g, mV, mE, st, dw, n, m, x, t, k, zo, h) {
  c := keepP(g, mE, h)
  e := incP(h, h + 2 + m + m)
  z := endsP(st, 10 + 2 * t + t / 2, x, e, 1)
  z := endsP(st, 10 + 2 * t + t / 2 + (t / 2 - x), x, e + n, 1)
  hf := e + n + n
  z := flowP(h + 2 + m + m, h + 2 + m + m + n + 1, h + 2 + m + m + n + 1 + (c + c), n, e, e + n,
    mV, k, hf)
  mJ := hf + 14 * n + 5
  z := or3P(dw, 2, 12 + x, 14 + 4 * x, n, mJ)
  z := rimP(dw, 0, x, mJ + n, 1)
  z := rimP(dw, 1, x, mJ + n + n, 1)
  sl := mem[hf + 1]
  q := filtP(hf + 2, sl, mJ, mJ + n, mJ + n + n, zo)
  return q
}

/-- The input of `l108Cut`. -/
structure L108CutArg where
  /-- The graph. -/
  G : Graph
  /-- The mask of the vertices of the network. -/
  MV : List ℕ
  /-- The mask of the edges of the network. -/
  ME : List ℕ
  /-- The words of the state. -/
  ST : List ℕ
  /-- The parts of the words of the drawing. -/
  lsD : List (List ℕ)
  /-- The width `x`. -/
  x : ℕ
  /-- The number `t` of radial paths. -/
  t : ℕ
  /-- The bound `k = 2B - 1`. -/
  k : ℕ
  /-- The size of the tank. -/
  T : ℕ

/-- The word of the state where the blue ends of gap `0` start to be pointed at. -/
def l108BB0 (t : ℕ) : ℕ := 10 + 2 * t + t / 2

/-- The word of the state where the blue ends of gap `1` start to be pointed at. -/
def l108BB1 (t x : ℕ) : ℕ := 10 + 2 * t + t / 2 + (t / 2 - x)

/-- The mark array of `n` words with `1` at the ends read from word `b` of the state. -/
def l108EndMask (n : ℕ) (ST : List ℕ) (b x : ℕ) : List ℕ :=
  l108Put (List.replicate n 0) (endsWords ST b x) 1

/-- The mask of `n` words with `1` at the boundary cycle of opening `o`. -/
def l108RimMask (n : ℕ) (DW : List ℕ) (o x : ℕ) : List ℕ :=
  l108Put (List.replicate n 0) (l108RimW DW o x) 1

/-- The facts that `l108MarkEnds` needs, for marks of `n` words. -/
def L108EndsOk (ST : List ℕ) (b x n : ℕ) : Prop :=
  b + x ≤ ST.length ∧ ∀ i < x, ST.getD (b + i) 0 < ST.length ∧ ST.getD (ST.getD (b + i) 0) 0 < n

/-- The room that `l108Cut` takes from the tank. -/
def l108CutRoom (n m : ℕ) : ℕ := 2 + (m + m) + (n + 1 + (m + m) + (m + m)) + 5 * n + (14 * n + 5)

/-- The spec of `l108Cut`. Pre: no `k` disjoint paths between the two sets of blue ends in the
network. Post: the separator `S` of the flow, and the list of its vertices that lie in the region
and off both boundary cycles, at `zo`. -/
def l108CutSpec (w : ℕ) : Spec L108CutArg where
  pre a args := ⨆ (g : ℕ) (mV : ℕ) (mE : ℕ) (st : ℕ) (dw : ℕ) (zo : ℕ) (h : ℕ),
    ⌜args = [g, mV, mE, st, dw, a.G.n, a.G.m, a.x, a.t, a.k, zo, h] ∧ 3 < 2 ^ w ∧
      a.G.IsValid ∧ a.MV.length = a.G.n ∧ a.ME.length = a.G.m ∧
      L108EndsOk a.ST (l108BB0 a.t) a.x a.G.n ∧ L108EndsOk a.ST (l108BB1 a.t a.x) a.x a.G.n ∧
      ¬ (∃ ps, Flow.IsDisjointABPaths (l108Keep a.G a.ME) (Flow.markSet a.MV)
        (Flow.markSet (l108EndMask a.G.n a.ST (l108BB0 a.t) a.x))
        (Flow.markSet (l108EndMask a.G.n a.ST (l108BB1 a.t a.x) a.x)) ps ∧ ps.length = a.k) ∧
      14 + 4 * a.x < a.lsD.length ∧ a.G.n ≤ (a.lsD.getD 2 []).length ∧
      a.G.n ≤ (a.lsD.getD (12 + a.x) []).length ∧ a.G.n ≤ (a.lsD.getD (14 + 4 * a.x) []).length ∧
      L108RimOk (encParts a.lsD) 0 a.x ∧ (∀ v ∈ l108RimW (encParts a.lsD) 0 a.x, v < a.G.n) ∧
      L108RimOk (encParts a.lsD) 1 a.x ∧ (∀ v ∈ l108RimW (encParts a.lsD) 1 a.x, v < a.G.n) ∧
      l108CutRoom a.G.n a.G.m ≤ a.T ∧ g + 2 + (a.G.m + a.G.m) < 2 ^ w ∧ mV + a.G.n < 2 ^ w ∧
      mE + a.G.m < 2 ^ w ∧ st + a.ST.length < 2 ^ w ∧ dw + (encParts a.lsD).length < 2 ^ w ∧
      zo + a.k < 2 ^ w ∧ h + a.T < 2 ^ w⌝ *
    Assn.list g a.G.encode * Assn.list mV a.MV * Assn.list mE a.ME * Assn.list st a.ST *
    Assn.list dw (encParts a.lsD) * Assn.free zo a.k * Assn.tank h a.T
  post a args r := ⨆ (g : ℕ) (mV : ℕ) (mE : ℕ) (st : ℕ) (dw : ℕ) (zo : ℕ) (h : ℕ) (S : List ℕ)
      (u : ℕ),
    ⌜args = [g, mV, mE, st, dw, a.G.n, a.G.m, a.x, a.t, a.k, zo, h] ∧
      r = (l108FiltW S (l108RegVW a.lsD a.G.n a.x) (l108RimMask a.G.n (encParts a.lsD) 0 a.x)
        (l108RimMask a.G.n (encParts a.lsD) 1 a.x)).length ∧ u ≤ l108CutRoom a.G.n a.G.m ∧ S.Nodup ∧
      S.length < a.k ∧ Flow.IsABSeparator (l108Keep a.G a.ME) (Flow.markSet a.MV)
        (Flow.markSet (l108EndMask a.G.n a.ST (l108BB0 a.t) a.x))
        (Flow.markSet (l108EndMask a.G.n a.ST (l108BB1 a.t a.x) a.x)) {v | v ∈ S}⌝ *
    Assn.list g a.G.encode * Assn.list mV a.MV * Assn.list mE a.ME * Assn.list st a.ST *
    Assn.list dw (encParts a.lsD) *
    Assn.list zo (l108FiltW S (l108RegVW a.lsD a.G.n a.x) (l108RimMask a.G.n (encParts a.lsD) 0 a.x)
      (l108RimMask a.G.n (encParts a.lsD) 1 a.x)) *
    Assn.free (zo + (l108FiltW S (l108RegVW a.lsD a.G.n a.x)
      (l108RimMask a.G.n (encParts a.lsD) 0 a.x) (l108RimMask a.G.n (encParts a.lsD) 1 a.x)).length)
      (a.k - (l108FiltW S (l108RegVW a.lsD a.G.n a.x) (l108RimMask a.G.n (encParts a.lsD) 0 a.x)
        (l108RimMask a.G.n (encParts a.lsD) 1 a.x)).length) *
    Assn.block h u * Assn.tank (h + u) (a.T - u)

/-- The time of `l108Cut`. -/
def l108CutCost (a : L108CutArg) (_ : List ℕ) : ℕ :=
  60 * a.G.m + Wram.incBuildCost a.G.n (l108Keep a.G a.ME).m + 60 * a.x +
    Flow.disjointPathsCost a.G.n (l108Keep a.G a.ME).m a.k + 80 * a.G.n +
    30 * (l108RimW (encParts a.lsD) 0 a.x).length + 30 * (l108RimW (encParts a.lsD) 1 a.x).length +
    110 * a.k + 600

theorem l108Keep_isValid {G : Graph} (hG : G.IsValid) (mk : List ℕ) : (l108Keep G mk).IsValid := by
  intro e he
  simp only [l108Keep, l108KeepL, List.mem_map, List.mem_filter, List.mem_range] at he
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := he
  exact hG _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)

theorem l108_inc_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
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

theorem l108_join {a b : ℕ} (n m : ℕ) (hb : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  rw [hb, ← Assn.block_add]

theorem l108_cut_free_join (a : ℕ) {z s : ℕ} (k : ℕ) (hz : z ≤ s) (hs : s ≤ k) :
    Assn.free (a + z) (s - z) * Assn.free (a + s) (k - s) = Assn.free (a + z) (k - z) := by
  rw [show k - z = (s - z) + (k - s) by wr_omega, Assn.free_add']
  congr 2
  wr_omega

/-- The work area of `l108Cut`, as one block. -/
theorem l108_cut_merge {h e n m : ℕ} {G' : Graph} (hG : G'.IsValid) (hn : G'.n = n)
    (hm : G'.m ≤ m) (he : e = h + 2 + m + m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))
    {MA MB S EA MJ R0 R1 : List ℕ} (hA : MA.length = n) (hB : MB.length = n)
    (hJ : MJ.length = n) (hR0 : R0.length = n) (hR1 : R1.length = n)
    (hout : (1 :: encList S ++ EA).length ≤ Flow.flowSpace G'.n) :
    Assn.list h G'.encode * Assn.free (h + G'.encode.length) (m + m - (G'.m + G'.m)) *
      Wram.incAssn (h + 2 + m + m) (h + 2 + m + m + n + 1) (h + 2 + m + m + n + 1 + (G'.m + G'.m))
        G' *
      Assn.list e MA * Assn.list (e + n) MB * Assn.list (e + n + n) [1, S.length] *
      Assn.list (e + n + n + 2) S * Assn.list (e + n + n + 2 + S.length) EA *
      Assn.block (e + n + n + (1 :: encList S ++ EA).length)
        (Flow.flowSpace G'.n - (1 :: encList S ++ EA).length) *
      Assn.list (e + n + n + 14 * n + 5) MJ * Assn.list (e + n + n + 14 * n + 5 + n) R0 *
      Assn.list (e + n + n + 14 * n + 5 + n + n) R1 ≤
    Assn.block h (2 + (m + m) + (n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + n + n + 2 + S.length +
      EA.length + (Flow.flowSpace G'.n - (1 :: encList S ++ EA).length) + n + n + n) := by
  have hel : G'.encode.length = 2 + (G'.m + G'.m) := by
    simp only [Wram.encode_eq_cons, List.length_cons, length_edgeCells, Graph.m]
    wr_omega
  have hol : (1 :: encList S ++ EA).length = 2 + S.length + EA.length := by
    simp [encList]; wr_omega
  have hinc := l108_inc_le_block (h + 2 + m + m) hG
  rw [hn] at hinc
  calc
    _ ≤ Assn.block h G'.encode.length * Assn.block (h + G'.encode.length) (m + m - (G'.m + G'.m)) *
        Assn.block (h + 2 + m + m) (n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) *
        Assn.block e MA.length * Assn.block (e + n) MB.length *
        Assn.block (e + n + n) [1, S.length].length * Assn.block (e + n + n + 2) S.length *
        Assn.block (e + n + n + 2 + S.length) EA.length *
        Assn.block (e + n + n + (1 :: encList S ++ EA).length)
          (Flow.flowSpace G'.n - (1 :: encList S ++ EA).length) *
        Assn.block (e + n + n + 14 * n + 5) MJ.length *
        Assn.block (e + n + n + 14 * n + 5 + n) R0.length *
        Assn.block (e + n + n + 14 * n + 5 + n + n) R1.length := by
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl)
        (Assn.free_le_block _ _)) hinc) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) (Assn.list_le_block rfl)) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)) le_rfl) (Assn.list_le_block rfl)) (Assn.list_le_block rfl))
        (Assn.list_le_block rfl)
    _ = _ := by
      rw [hol, show [1, S.length].length = 2 from rfl, hA, hB, hJ, hR0, hR1]
      rw [hol] at hout
      rw [l108_join _ _ rfl,
        l108_join (a := h) (b := h + 2 + m + m) _ _ _,
        l108_join (a := h) (b := e) _ _ _,
        l108_join (a := h) (b := e + n) _ _ _,
        l108_join (a := h) (b := e + n + n) _ _ _,
        l108_join (a := h) (b := e + n + n + 2) _ _ _,
        l108_join (a := h) (b := e + n + n + 2 + S.length) _ _ _,
        l108_join (a := h) (b := e + n + n + (2 + S.length + EA.length)) _ _ _,
        l108_join (a := h) (b := e + n + n + 14 * n + 5) _ _ _,
        l108_join (a := h) (b := e + n + n + 14 * n + 5 + n) _ _ _,
        l108_join (a := h) (b := e + n + n + 14 * n + 5 + n + n) _ _ _]
      · congr 1
        wr_omega
      all_goals (try unfold Flow.flowSpace); unfold Flow.flowSpace at hout; wr_omega

set_option maxHeartbeats 2000000 in
/-- `l108Cut` meets `l108CutSpec` in time `l108CutCost`. -/
theorem l108Cut_meets {w : ℕ} {p : Program} {f keepP incP endsP flowP or3P rimP filtP : ℕ}
    (hp : p.procs[f]? = some (l108Cut keepP incP endsP flowP or3P rimP filtP))
    (hkeep : Meets w p keepP ((l108KeepGSpec w).withCost fun x _ => 60 * x.1.m + 40))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hends : Meets w p endsP ((l108MarkEndsSpec w).withCost fun x _ => 30 * x.2.2.1 + 20))
    (hflow : Meets w p flowP ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hrim : Meets w p rimP ((l108RimSegSpec w).withCost fun x _ =>
      30 * (l108RimW x.1 x.2.1 x.2.2.1).length + 100))
    (hfilt : Meets w p filtP ((l108FiltLSpec w).withCost fun x _ => 110 * x.1.length + 20)) :
    Meets w p f ((l108CutSpec w).withCost l108CutCost) := by
  sep_enter ⟨G, MV, ME, ST, lsD, x, t, k, T⟩ with hw hG hMV hME hE0 hE1 hnop hD hn2 hnA hnB hR0
    hR0v hR1 hR1v hT hg hmV hmE hst hdw hzo hh
  unfold l108CutCost
  unfold l108CutRoom at hT
  have hkm := l108Keep_m_le G ME
  have hkv := l108Keep_isValid hG ME
  have hDl := encParts_length lsD
  -- the network as a graph, at `h`
  sep_apply (show Assn.tank h T = Assn.tank h ((2 + (G.m + G.m)) + (T - (2 + (G.m + G.m)))) by
    congr 1; wr_omega)
  sep_apply (Assn.tank_take h (2 + (G.m + G.m)) (T - (2 + (G.m + G.m))))
  sep_apply (show Assn.list h (List.replicate (2 + (G.m + G.m)) 0) =
    Assn.free h (2 + (G.m + G.m)) from rfl)
  sep_step from (G, ME)
  subst hc
  -- its incidence arrays, at `h + 2 + m + m`
  wr_set G' := l108Keep G ME with hG'
  have hG'n : G'.n = G.n := rfl
  wr_set R1 := T - (2 + (G.m + G.m)) - (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) with hR1
  sep_apply (show Assn.tank (h + (2 + (G.m + G.m))) (T - (2 + (G.m + G.m))) =
      Assn.tank (h + 2 + G.m + G.m) (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + R1) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_step from (G', R1)
  subst he
  -- the marks of the blue ends
  wr_set e := h + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) with he
  wr_set R2 := R1 - (G.n + G.n) with hR2
  sep_apply (show Assn.tank (h + 2 + G.m + G.m + (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) R1 =
      Assn.tank e (G.n + (G.n + R2)) by congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take e G.n (G.n + R2))
  sep_apply (Assn.tank_take (e + G.n) G.n R2)
  unfold L108EndsOk l108BB0 at hE0
  unfold L108EndsOk l108BB1 at hE1
  sep_step from (ST, 10 + 2 * t + t / 2, x, List.replicate G.n 0, 1)
  all_goals try exact fun i hi => ⟨(hE0.2 i hi).1, by simpa using (hE0.2 i hi).2⟩
  sep_step from (ST, 10 + 2 * t + t / 2 + (t / 2 - x), x, List.replicate G.n 0, 1)
  all_goals try exact fun i hi => ⟨(hE1.2 i hi).1, by simpa using (hE1.2 i hi).2⟩
  sep_step
  subst hhf
  -- the flow
  wr_set R3 := R2 - Flow.flowSpace G.n with hR3
  sep_apply (show Assn.tank (e + G.n + G.n) R2 = Assn.tank (e + G.n + G.n)
      (Flow.flowSpace G'.n + R3) by rw [hG'n]; congr 1; unfold Flow.flowSpace at hR3 ⊢; wr_omega)
  sep_step from (Flow.FlowInput.mk G' (l108EndMask G.n ST (10 + 2 * t + t / 2) x)
    (l108EndMask G.n ST (10 + 2 * t + t / 2 + (t / 2 - x)) x) MV k R3)
  all_goals try (simp only [l108EndMask, l108Put_length, List.length_replicate]; rfl)
  all_goals try (unfold Flow.flowSpace at hR3 ⊢; wr_omega)
  have hans := ‹Flow.IsDisjointPathsAnswer G' _ _ _ _ _›
  rcases hans with ⟨ps, hps, hlen, -⟩ | ⟨S, A, hSnd, hAnd, hSk, hSep, -, -, hout⟩
  · exact (hnop ⟨ps, hps, hlen⟩).elim
  subst hout
  -- the masks of the region and of the boundary cycles
  wr_set R4 := R3 - (G.n + G.n + G.n) with hR4
  sep_apply (show Assn.tank (e + G.n + G.n + Flow.flowSpace G'.n) R3 =
      Assn.tank (e + G.n + G.n + 14 * G.n + 5) (G.n + (G.n + (G.n + R4))) by
    rw [hG'n]; unfold Flow.flowSpace at hR3 ⊢; congr 1; wr_omega)
  sep_apply (Assn.tank_take (e + G.n + G.n + 14 * G.n + 5) G.n (G.n + (G.n + R4)))
  sep_apply (Assn.tank_take (e + G.n + G.n + 14 * G.n + 5 + G.n) G.n (G.n + R4))
  sep_apply (Assn.tank_take (e + G.n + G.n + 14 * G.n + 5 + G.n + G.n) G.n R4)
  sep_step
  subst hmJ
  sep_apply (show Assn.list (e + G.n + G.n + 14 * G.n + 5) (List.replicate G.n 0) =
    Assn.free (e + G.n + G.n + 14 * G.n + 5) G.n from rfl)
  sep_step from (lsD, 2, 12 + x, 14 + 4 * x, G.n)
  sep_step from (encParts lsD, 0, x, List.replicate G.n 0, 1)
  sep_step from (encParts lsD, 1, x, List.replicate G.n 0, 1)
  -- the separator, cut out of the answer
  have hSV : ∀ v ∈ S, v < G.n := fun v hv => by
    have := (hSep.1 hv).1
    rw [hMV] at this
    exact this
  sep_apply (show Assn.list (e + G.n + G.n) (1 :: encList S ++ encList A) =
      Assn.list (e + G.n + G.n) [1, S.length] * Assn.list (e + G.n + G.n + 2) S *
        Assn.list (e + G.n + G.n + 2 + S.length) (encList A) by
    have a1 : e + G.n + G.n + [1, S.length].length = e + G.n + G.n + 2 := rfl
    have a2 : e + G.n + G.n + ([1, S.length] ++ S).length = e + G.n + G.n + 2 + S.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; wr_omega
    rw [show 1 :: encList S ++ encList A = [1, S.length] ++ S ++ encList A from rfl,
      Assn.list_append, Assn.list_append, a1, a2])
  sep_step
  obtain rfl : sl = S.length := by rw [hsl]; rfl
  sep_apply (show Assn.free zo k = Assn.free zo S.length * Assn.free (zo + S.length) (k - S.length)
    by rw [← Assn.free_add']; congr 1; wr_omega)
  sep_apply (show Assn.list (e + G.n + G.n + 14 * G.n + 5) (l108Or3W (encParts lsD)
      (partStart lsD 2) (partStart lsD (12 + x)) (partStart lsD (14 + 4 * x)) G.n) =
    Assn.list (e + G.n + G.n + 14 * G.n + 5) (l108RegVW lsD G.n x) from rfl)
  sep_apply (show Assn.list (e + G.n + G.n + 14 * G.n + 5 + G.n)
      (l108Put (List.replicate G.n 0) (l108RimW (encParts lsD) 0 x) 1) =
    Assn.list (e + G.n + G.n + 14 * G.n + 5 + G.n) (l108RimMask G.n (encParts lsD) 0 x) from rfl)
  sep_apply (show Assn.list (e + G.n + G.n + 14 * G.n + 5 + G.n + G.n)
      (l108Put (List.replicate G.n 0) (l108RimW (encParts lsD) 1 x) 1) =
    Assn.list (e + G.n + G.n + 14 * G.n + 5 + G.n + G.n) (l108RimMask G.n (encParts lsD) 1 x)
    from rfl)
  have h2 := ‹(1 :: encList S ++ encList A).length ≤ 3 * G'.n + 3›
  have hol : (1 :: encList S ++ encList A).length = 2 + S.length + (encList A).length := by
    simp only [encList, List.length_cons, List.length_append]; wr_omega
  have hSlen : ∀ v ∈ S, v < (l108RegVW lsD G.n x).length ∧
      v < (l108RimMask G.n (encParts lsD) 0 x).length ∧
      v < (l108RimMask G.n (encParts lsD) 1 x).length := fun v hv => by
    simp only [l108RegVW, l108RimMask, l108Or3W_length, l108Put_length, List.length_replicate]
    exact ⟨hSV v hv, hSV v hv, hSV v hv⟩
  sep_step from (S, l108RegVW lsD G.n x, l108RimMask G.n (encParts lsD) 0 x,
    l108RimMask G.n (encParts lsD) 1 x)
  sep_apply (l108_cut_free_join zo k (l108FiltW_length_le S (l108RegVW lsD G.n x)
    (l108RimMask G.n (encParts lsD) 0 x) (l108RimMask G.n (encParts lsD) 1 x)) hSk.le)
  sep_apply (l108_cut_merge (h := h) (e := e) (n := G.n) (m := G.m) hkv hG'n hkm he
    (MA := l108EndMask G.n ST (10 + 2 * t + t / 2) x)
    (MB := l108EndMask G.n ST (10 + 2 * t + t / 2 + (t / 2 - x)) x) (S := S) (EA := encList A)
    (MJ := l108RegVW lsD G.n x) (R0 := l108RimMask G.n (encParts lsD) 0 x)
    (R1 := l108RimMask G.n (encParts lsD) 1 x)
    (by simp only [l108EndMask, l108Put_length, List.length_replicate])
    (by simp only [l108EndMask, l108Put_length, List.length_replicate])
    (by simp only [l108RegVW, l108Or3W_length])
    (by simp only [l108RimMask, l108Put_length, List.length_replicate])
    (by simp only [l108RimMask, l108Put_length, List.length_replicate])
    (by unfold Flow.flowSpace; wr_omega))
  sep_apply (show Assn.tank (e + G.n + G.n + 14 * G.n + 5 + G.n + G.n + G.n) R4 =
      Assn.tank (h + (2 + (G.m + G.m) + (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n +
        2 + S.length + (encList A).length +
        (Flow.flowSpace G'.n - (1 :: encList S ++ encList A).length) + G.n + G.n + G.n))
      (T - (2 + (G.m + G.m) + (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n + 2 +
        S.length + (encList A).length +
        (Flow.flowSpace G'.n - (1 :: encList S ++ encList A).length) + G.n + G.n + G.n)) by
    unfold Flow.flowSpace at hR3 ⊢
    congr 1
    all_goals wr_omega)
  sep_step
  all_goals try first
    | (simp only [l108RegVW, l108RimMask, l108Or3W_length, l108Put_length, List.length_replicate]
       wr_omega)
    | (unfold Flow.flowSpace; wr_omega)
    | (simp only [l108CutRoom, Flow.flowSpace]; wr_omega)
    | (rw [hG'n]; wr_omega)

end

end MinorDecomp
