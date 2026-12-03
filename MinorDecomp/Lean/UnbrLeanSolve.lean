module

public import MinorDecomp.Lean.SmallLeanLoop
public import MinorDecomp.Lean.UnbrLeanSolveEdge
public import MinorDecomp.Lean.UnbrLeanSolveRoot
public import MinorDecomp.Lean.UnbrLeanSolveAdj

/-!
# One graph through Lemma 15.13, written out as lists

Main Lemma 4.9 runs Lemma 15.13 on small graphs: on `G` itself when `G` is small, and otherwise
on the graph of each leaf of the star of Lemma 15.12. `mlRun` does one such run. The graph `H` is
given by its words `H.encode`. The procedure

* lays out the work arrays of `slLean` in one area of zeros at `W`,
* builds two copies of the incidence lists of `H` (`Wram.incBuild`); the first serves as the
  adjacency lists, which is right since `H` is simple (`isAdjList_incNbrList`),
* runs `slLean`, which gives a `k`-lean tree decomposition `D` of `H`,
* writes the bags of `D`, mapped by `φ`, at `ob` (`mlBagsOut`), the tree edges of `D`, moved by
  `o`, at `oe` (`mlEdgesOut`), and finds a node whose bag holds the marked set `A`
  (`mlRootOf`),
* writes the number of nodes, the two lengths and the node to `rv`, and clears the work area.

The written decomposition is `TreeDecomp.sorted D H.n`, which is lean
(`TreeDecomp.sorted_isLean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Making a tank from free cells -/

/-- Turn the clear cells `list a (replicate n 0)`, the atom at place `i`, into a tank, paying `n`
credits. (The atom is given by its place, since a search through many atoms is slow.) -/
theorem SE.ml_tank_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} (i a n : ℕ) (hi : Hs[i]? = some (Assn.list a (List.replicate n 0)))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs.set i (Assn.tank a n)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  unfold SE at h ⊢
  have h1 : Hs = Hs.take i ++ Assn.list a (List.replicate n 0) :: Hs.drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h2 : Hs.set i (Assn.tank a n) = Hs.take i ++ Assn.tank a n :: Hs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs.set i (Assn.tank a n)).prod) := by
    funext ρ
    rw [h2]
    conv_lhs => rw [h1]
    rw [List.prod_append, List.prod_cons, List.prod_append, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-- A tank can be dropped to clear cells, giving up its credits. -/
lemma ml_tank_le_free_gc (a n : ℕ) :
    Assn.tank a n ≤ Assn.list a (List.replicate n 0) * Assn.gc := by
  rw [Assn.tank, Assn.free]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg n))

/-- The incidence lists of a valid graph as one list of cells. -/
lemma ml_incAssn_join (o : ℕ) {G : Graph} (hG : G.IsValid) :
    incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G =
      Assn.list o (offsets G.n (incNbrList G) ++ targets G.n (incNbrList G) ++
        targets G.n (incEidList G)) := by
  rw [incAssn_eq_lists, Assn.list_append, Assn.list_append, List.length_append, length_offsets,
    length_targets_incNbrList hG, Nat.add_assoc o G.n 1, Nat.add_assoc o (G.n + 1)]

lemma ml_length_inc {G : Graph} (hG : G.IsValid) :
    (offsets G.n (incNbrList G) ++ targets G.n (incNbrList G) ++
      targets G.n (incEidList G)).length = G.n + 1 + (G.m + G.m) + (G.m + G.m) := by
  rw [List.length_append, List.length_append, length_offsets, length_targets_incNbrList hG,
    length_targets_incEidList hG]

/-- A list of four cells. -/
lemma ml_list_four {l : List ℕ} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-! ## The work area -/

/-- The size of one copy of the incidence lists. -/
def mlI (n m : ℕ) : ℕ := n + 1 + (m + m) + (m + m)

/-- The size of the work area of `mlRun`, in the order of its arrays. (A sum to the left, since
`omega` is slow on long sums to the right.) -/
def mlZ (n m P s k : ℕ) : ℕ :=
  P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n + 2 + n + n + n +
    P + P + P + P * n + P * P + mlI n m + mlI n m + slMinSpace n m P

lemma mlZ_eq (n m P s k : ℕ) : mlZ n m P s k =
    P * n + (P * P + (n + (n + (s + (n + (s + (n + (n + (n + (2 * k + (n + (n + (n + (n +
    (n + (2 + (n + (n + (n + (P + (P + (P + (P * n + (P * P + (mlI n m + (mlI n m +
    slMinSpace n m P)))))))))))))))))))))))))) := by
  unfold mlZ; ring

set_option maxHeartbeats 2000000 in
/-- The work area, cut into the arrays of `mlRun` (with `mlI` folded). -/
lemma mlZ_split₀ (W n m P s k : ℕ) :
    Assn.list W (List.replicate (mlZ n m P s k) 0) =
      (Assn.list W (List.replicate (P * n) 0) *
      (Assn.list (W + P * n) (List.replicate (P * P) 0) *
      (Assn.list (W + P * n + P * P) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n) (List.replicate s 0) *
      (Assn.list (W + P * n + P * P + n + n + s) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n) (List.replicate s 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n) (List.replicate (2 * k) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n)
        (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n)
        (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n)
        (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n)
        (List.replicate 2 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P) (List.replicate (P * n) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n) (List.replicate (P * P) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P) (List.replicate (mlI n m) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P + mlI n m) (List.replicate (mlI n m) 0) *
      Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P + mlI n m + mlI n m)
        (List.replicate (slMinSpace n m P) 0)))))))))))))))))))))))))))) := by
  rw [wsMarks_empty, mlZ_eq]
  simp only [List.replicate_add, Assn.list_append, List.length_replicate]

set_option maxHeartbeats 2000000 in
/-- The work area, cut into the arrays of `mlRun`. -/
lemma mlZ_split (W n m P s k : ℕ) :
    Assn.list W (List.replicate (mlZ n m P s k) 0) =
      (Assn.list W (List.replicate (P * n) 0) *
      (Assn.list (W + P * n) (List.replicate (P * P) 0) *
      (Assn.list (W + P * n + P * P) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n) (List.replicate s 0) *
      (Assn.list (W + P * n + P * P + n + n + s) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n) (List.replicate s 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n) (List.replicate (2 * k) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n)
        (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n)
        (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n)
        (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n)
        (List.replicate 2 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n) (List.replicate n 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n) (wsMarks n ∅) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P) (List.replicate P 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P) (List.replicate (P * n) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n) (List.replicate (P * P) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P)
        (List.replicate (n + 1 + (m + m) + (m + m)) 0) *
      (Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P + (n + 1 + (m + m) + (m + m)))
        (List.replicate (n + 1 + (m + m) + (m + m)) 0) *
      Assn.list (W + P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n
        + 2 + n + n + n + P + P + P + P * n + P * P + (n + 1 + (m + m) + (m + m)) + (n + 1 + (m
        + m) + (m + m))) (List.replicate (slMinSpace n m P) 0)))))))))))))))))))))))))))) := by
  have h := mlZ_split₀ W n m P s k
  unfold mlI at h
  exact h

/-! ## The program -/

/-- One graph through Lemma 15.13, written out as lists (see the header). -/
wram_def mlRun (ibd fl sll bo eo ro : ℕ) (ge, n, m, s, k, P, W, ph, am, ob, oe, o, rv) {
  bm := W
  dm := bm + P * n
  xm := dm + P * P
  st := xm + n
  dP := st + n
  nm := dP + s
  obP := nm + n
  vl := obP + s
  l1 := vl + n
  l2 := l1 + n
  dg := l2 + n
  mA := dg + 2 * k
  mB := mA + n
  mV := mB + n
  mR := mV + n
  mS := mR + n
  res := mS + n
  wa := res + 2
  out := wa + n
  m2 := out + n
  kp := m2 + n
  od := kp + P
  ps := od + P
  B := ps + P
  M := B + P * n
  ia := M + P * P
  I := n + 1 + (m + m) + (m + m)
  ic := ia + I
  h := ic + I
  z := ibd(ge, ia)
  z := ibd(ge, ic)
  z := fl(mV, n, 1)
  nb := ia + n + 1
  ib := ic + n + 1
  ie := ib + (m + m)
  K := sll(bm, dm, n, m, s, k, ia, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
    ic, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M)
  c := bo(bm, n, K, ph, ob)
  e := eo(dm, K, o, oe)
  r := ro(bm, n, K, am)
  mem[rv] := K
  mem[rv + 1] := c
  mem[rv + 2] := e
  mem[rv + 3] := r
  z := fl(bm, K * n, 0)
  z := fl(dm, K * K, 0)
  z := fl(dP, s, 0)
  z := fl(obP, s, 0)
  z := fl(vl, n, 0)
  z := fl(l1, n, 0)
  z := fl(l2, n, 0)
  z := fl(dg, 2 * k, 0)
  z := fl(mV, n, 0)
  z := fl(res, 2, 0)
  z := fl(ia, I, 0)
  z := fl(ic, I, 0)
  return K
}

/-- The word facts that `mlRun` needs besides the ends of its areas. -/
def MlWords (w n P s k : ℕ) : Prop :=
  SlFits w P n ∧ 4 * P + 4 < 2 ^ w ∧ k + k < 2 ^ w ∧ s + s + 2 < 2 ^ w ∧ 15 < 2 ^ w

/-- The argument of `mlRun`: the graph `H`, the numbers `s`, `k` and `P` (the room for nodes), the
map `φ` of the vertices, the marked set `A`, the shift `o` of the nodes, the sizes of the two
output areas, and the four cells `rv`. -/
structure MlRunArg where
  H : Graph
  s : ℕ
  k : ℕ
  P : ℕ
  φ : List ℕ
  A : Finset ℕ
  o : ℕ
  Lb : ℕ
  Le : ℕ
  rv0 : List ℕ

/-- The spec of `mlRun`. -/
def mlRunSpec (w : ℕ) : Spec MlRunArg where
  pre := fun x args => ⨆ (ge : ℕ) (ph : ℕ) (am : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (W : ℕ),
    ⌜args = [ge, x.H.n, x.H.m, x.s, x.k, x.P, W, ph, am, ob, oe, x.o, rv] ∧
      x.H.IsSimple ∧ x.H.IsUnbreakable x.s x.k ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.H.n) + 1 ≤ x.P ∧ x.φ.length = x.H.n ∧ x.rv0.length = 4 ∧
      x.P * (x.H.n + 1) ≤ x.Lb ∧ 2 * (x.P * x.P) ≤ x.Le ∧
      W + mlZ x.H.n x.H.m x.P x.s x.k < 2 ^ w ∧ MlWords w x.H.n x.P x.s x.k ∧
      ge + 2 < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧ oe + x.Le < 2 ^ w ∧ x.o + x.P < 2 ^ w ∧
      rv + 4 < 2 ^ w⌝ *
    Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0) * Assn.list ge x.H.encode *
      Assn.list ph x.φ * Assn.list am (wsMarks x.H.n x.A) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0) *
      Assn.list rv x.rv0
  post := fun x args r => ⨆ (ge : ℕ) (ph : ℕ) (am : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (W : ℕ)
      (D : TreeDecomp),
    ⌜args = [ge, x.H.n, x.H.m, x.s, x.k, x.P, W, ph, am, ob, oe, x.o, rv] ∧
      D.IsLean x.H x.k ∧ r = D.k ∧ D.k ≤ bagPot x.k (Finset.range x.H.n)⌝ *
    Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0) * Assn.list ge x.H.encode *
      Assn.list ph x.φ * Assn.list am (wsMarks x.H.n x.A) *
      Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
        List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
      Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
        List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
      Assn.list rv [D.k, (mlBagsPre D x.H.n x.φ D.k).length, (mlEdgesPre D D.k).length,
        mlLastGood D x.A x.H.n D.k]

/-- The cost of `mlRun`: Lemma 15.13, the two copies of the incidence lists with their cells, the
writing out, and the clearing. With `P ≥ |V(T)|` all of it is `s^{O(k)} ‖H‖^{O(1)}`. -/
def mlRunCost (n m P s k : ℕ) : ℕ :=
  slLeanCost n m s k + 2 * incBuildCost n m + 30 * mlI n m + slMinSpace n m P +
    P * (40 * n + 70) + P * (70 * P + 60) + P * (40 * n + 60) + 14 * (P * n) + 14 * (P * P) +
    28 * s + 28 * k + 70 * n + 1000

set_option maxHeartbeats 4000000 in
/-- **One run of Lemma 15.13 for Main Lemma 4.9.** `mlRun` writes out a `k`-lean tree
decomposition `D` of the simple `(s, k)`-unbreakable graph `H`, and leaves the work area clear. -/
theorem mlRun_meets {w : ℕ} {p : Program} {f ibd fl sll bo eo ro : ℕ}
    (hp : p.procs[f]? = some (mlRun ibd fl sll bo eo ro))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hsl : Meets w p sll ((slLeanSpec w).withCost fun x _ => slLeanCost x.G.n x.G.m x.s x.k))
    (hbo : Meets w p bo ((mlBagsOutSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 70) + 30))
    (heo : Meets w p eo ((mlEdgesOutSpec w).withCost fun x _ => x.1.k * (70 * x.1.k + 60) + 30))
    (hro : Meets w p ro ((mlRootOfSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 60) + 30)) :
    Meets w p f ((mlRunSpec w).withCost fun x _ => mlRunCost x.H.n x.H.m x.P x.s x.k) := by
  sep_enter x with hS hunbr hk hks hP hφ hrv hLb hLe hW hMW hge hob hoe hoo hrvw
  obtain ⟨r0, r1, r2, r3, hr4⟩ := ml_list_four hrv
  sep_apply (show Assn.list rv x.rv0 = Assn.list rv [r0, r1, r2, r3] by rw [hr4])
  have hV : x.H.IsValid := hS.1
  have hw1 : 1 < 2 ^ w := by wr_omega
  obtain ⟨hfits, h4P, hkk, hss, h15⟩ := hMW
  have hfits' : x.P * (x.H.n + x.P + 2) < 2 ^ w := hfits
  have hPn : x.P * x.H.n < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfits'
  have hPP : x.P * x.P < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfits'
  clear hfits'
  have hk2 : 2 * x.k < 2 ^ w := by wr_omega
  have hge2 : ge + 1 + 1 < 2 ^ w := by wr_omega
  have hrv1 : rv + 1 < 2 ^ w := by wr_omega
  have hrv2 : rv + 2 < 2 ^ w := by wr_omega
  have hrv3 : rv + 3 < 2 ^ w := by wr_omega
  -- the ends of the arrays of the work area are words
  have hW' := hW
  unfold mlZ mlI at hW'
  have hb27 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) + slMinSpace x.H.n x.H.m x.P < 2 ^ w := by
      clear * - hW'; wr_omega
  have hc2 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) < 2 ^ w := by
    clear * - hW'; wr_omega
  have hc1 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m +
      x.H.m) < 2 ^ w := by
    clear * - hW'; wr_omega
  have hbie : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      x.H.n + 1 + (x.H.m + x.H.m) < 2 ^ w := by clear * - hW'; wr_omega
  have hib2 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      x.H.n + 1 < 2 ^ w := by clear * - hW'; wr_omega
  have hib1 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      x.H.n < 2 ^ w := by clear * - hW'; wr_omega
  have hnb2 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1 < 2 ^ w := by clear * - hW'; wr_omega
  have hnb1 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + x.H.n < 2 ^ w := by clear * - hW'; wr_omega
  have hb26 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) +
      (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m)) < 2 ^ w := by clear * - hW'; wr_omega
  have hb25 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m +
      x.H.m)) < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb26
  have hb24 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n + x.P * x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb25
  have hb23 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P + x.P * x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb24
  have hb22 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P + x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb23
  have hb21 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P +
      x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb22
  have hb20 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n +
      x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb21
  have hb19 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n +
      x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb20
  have hb18 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb19
  have hb17 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb18
  have hb16 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb17
  have hb15 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb16
  have hb14 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb15
  have hb13 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      hb14
  have hb12 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb13
  have hb11 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb12
  have hb10 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n + 2 * x.k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb11
  have hb9 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n +
      x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb10
  have hb8 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n +
      x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb9
  have hb7 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb8
  have hb6 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb7
  have hb5 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb6
  have hb4 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb5
  have hb3 : W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb4
  have hb2 : W + x.P * x.H.n + x.P * x.P + x.H.n < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_add_right _ _) hb3
  have hb1 : W + x.P * x.H.n + x.P * x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb2
  have hb0 : W + x.P * x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb1
  have hI4 : x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) < 2 ^ w := by clear * - hW'; wr_omega
  have hI3 : x.H.n + 1 + (x.H.m + x.H.m) < 2 ^ w := by clear * - hW'; wr_omega
  have hI2 : x.H.m + x.H.m < 2 ^ w := by clear * - hW'; wr_omega
  have hI1 : x.H.n + 1 < 2 ^ w := by clear * - hW'; wr_omega
  have hnw : x.H.n < 2 ^ w := by clear * - hW'; wr_omega
  have hfs : Flow.flowSpace x.H.n ≤ slMinSpace x.H.n x.H.m x.P := by
    unfold Flow.flowSpace slMinSpace; wr_omega
  have hSW : SlWords w x.H.n x.P x.s x.k (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s +
      x.H.n + x.s + x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 +
      x.H.n + x.H.n + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m +
      x.H.m) + (x.H.m + x.H.m)) + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m))) :=
    ⟨hfits, by clear * - hb27 hfs; wr_omega, hkk, hss, h15⟩
  clear hW'
  -- the addresses of the arrays
  sep_step
  sep_step; subst hdm
  sep_step; subst hxm
  sep_step; subst hst
  sep_step; subst hdP
  sep_step; subst hnm
  sep_step; subst hobP
  sep_step; subst hvl
  sep_step; subst hl1
  sep_step; subst hl2
  sep_step; subst hdg
  sep_step; subst hmA
  sep_step; subst hmB
  sep_step; subst hmV
  sep_step; subst hmR
  sep_step; subst hmS
  sep_step; subst hres
  sep_step; subst hwa
  sep_step; subst hout
  sep_step; subst hm2
  sep_step; subst hkp
  sep_step; subst hod
  sep_step; subst hps
  sep_step; subst hB
  sep_step; subst hM
  sep_step; subst hia
  sep_step; subst hI
  sep_step; subst hic
  sep_step; subst hh
  sep_apply mlZ_split W x.H.n x.H.m x.P x.s x.k
  apply SE.ml_tank_at 27 _ _ rfl
  apply SE.ml_tank_at 26 _ _ rfl
  apply SE.ml_tank_at 25 _ _ rfl
  simp only [List.set_cons_succ, List.set_cons_zero]
  -- the two copies of the incidence lists, and the marks `mV`
  sep_step from ((x.H, 0) : Graph × ℕ)
  sep_step from ((x.H, 0) : Graph × ℕ)
  sep_step
  simp only [List.length_replicate]
  sep_step; subst hnb
  sep_step; subst hib
  sep_step; subst hie
  sep_apply Wram.incAssn_eq (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s +
      x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n
      + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P) (W + x.P * x.H.n + x.P * x.P + x.H.n +
      x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n
      + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1)
      (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n + x.H.n
      + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P + x.P +
      x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1 + (x.H.m + x.H.m)) x.H
  have hadj : x.H.IsAdjList (incNbrList x.H) := isAdjList_incNbrList hS
  have hq : SlScratch.Fits ⟨List.replicate x.s 0, List.replicate x.s 0, List.replicate x.H.n 0,
      List.replicate x.H.n 0, List.replicate x.H.n 0, List.replicate (2 * x.k) 0⟩ x.H.n x.s x.k
      x.H.n := by
    simp [SlScratch.Fits, two_mul]
  have hrs2 : (List.replicate 2 0).length = 2 := rfl
  have hRW : RfWords w x.H.n x.P := ⟨hfits, h4P⟩
  sep_step from (⟨x.H, incNbrList x.H, x.s, x.k, x.H.n, ⟨List.replicate x.s 0,
    List.replicate x.s 0, List.replicate x.H.n 0, List.replicate x.H.n 0, List.replicate x.H.n 0,
    List.replicate (2 * x.k) 0⟩, List.replicate 2 0, x.P⟩ : SlLeanArg)
  clear hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19
    hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hc1 hc2 hbie hib1 hib2 hnb1 hnb2 hI1 hI2 hI3 hSW hRW hq
  simp only [SlScratch.Fits] at h
  obtain ⟨hbl, hobl, hvbl, hz1, hz2, hzd⟩ := h
  have hzd' : Zd.length = 2 * x.k := by wr_omega
  -- the number of nodes is at most `P`
  have hKP : D.k ≤ x.P := by wr_omega
  have hKn : D.k * x.H.n ≤ x.P * x.H.n := Nat.mul_le_mul_right _ hKP
  have hKK : D.k * D.k ≤ x.P * x.P := Nat.mul_le_mul hKP hKP
  have hKnw : D.k * x.H.n < 2 ^ w := by wr_omega
  have hKKw : D.k * D.k < 2 ^ w := by wr_omega
  have hKw : D.k < 2 ^ w := by wr_omega
  have hKL : D.k * (x.H.n + 1) ≤ x.Lb := le_trans (Nat.mul_le_mul_right _ hKP) hLb
  have hKLe : 2 * (D.k * D.k) ≤ x.Le := by wr_omega
  have hoK : x.o + D.k < 2 ^ w := by wr_omega
  -- writing out
  sep_step from ((D, x.H.n, x.φ, x.Lb) : TreeDecomp × ℕ × List ℕ × ℕ)
  sep_step from ((D, x.o, x.Le) : TreeDecomp × ℕ × ℕ)
  sep_step from ((D, x.H.n, x.A) : TreeDecomp × ℕ × Finset ℕ)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list rv (((([r0, r1, r2, r3].set 0 D.k).set 1 c).set 2 e).set 3 r) =
    Assn.list rv [D.k, c, e, r] from rfl)
  -- clearing the work area
  sep_apply (Wram.incAssn_eq (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s +
      x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n
      + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P) (W + x.P * x.H.n + x.P * x.P + x.H.n +
      x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n
      + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1)
      (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s + x.H.n + x.H.n + x.H.n
      + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n + x.H.n + x.P + x.P +
      x.P + x.P * x.H.n + x.P * x.P + x.H.n + 1 + (x.H.m + x.H.m)) x.H).symm
  sep_apply ml_incAssn_join (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s +
      x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n
      + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P) hV
  sep_apply ml_incAssn_join (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s +
      x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n
      + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m
      + x.H.m))) hV
  have hli := ml_length_inc hV
  iterate 12 sep_step
  simp only [TreeDecomp.length_slBM, TreeDecomp.length_slDM, List.length_replicate, hbl, hobl,
    hvbl, hz1, hz2, hzd', h_2, hli]
  sep_apply assn_list_replicate_join W (D.k * x.H.n) ((x.P - D.k) * x.H.n) (x.P * x.H.n) 0
    (by rw [← Nat.add_mul, Nat.add_sub_cancel' hKP])
  sep_apply assn_list_replicate_join (W + x.P * x.H.n) (D.k * D.k) (x.P * x.P - D.k * D.k)
    (x.P * x.P) 0 (by wr_omega)
  sep_apply ml_tank_le_free_gc (W + x.P * x.H.n + x.P * x.P + x.H.n + x.H.n + x.s + x.H.n + x.s +
      x.H.n + x.H.n + x.H.n + 2 * x.k + x.H.n + x.H.n + x.H.n + x.H.n + x.H.n + 2 + x.H.n + x.H.n
      + x.H.n + x.P + x.P + x.P + x.P * x.H.n + x.P * x.P + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m
      + x.H.m)) + (x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m))) (slMinSpace x.H.n x.H.m x.P)
  sep_apply (mlZ_split W x.H.n x.H.m x.P x.s x.k).symm
  have hc1 : D.k * (40 * x.H.n + 70) ≤ x.P * (40 * x.H.n + 70) := Nat.mul_le_mul_right _ hKP
  have hc2 : D.k * (70 * D.k + 60) ≤ x.P * (70 * x.P + 60) :=
    Nat.mul_le_mul hKP (by wr_omega)
  have hc3 : D.k * (40 * x.H.n + 60) ≤ x.P * (40 * x.H.n + 60) := Nat.mul_le_mul_right _ hKP
  subst hc he hr
  sep_step
  -- the credits
  unfold mlRunCost mlI
  zify at hc1 hc2 hc3 hKn hKK
  push_cast
  wr_linarith

end MinorDecomp
