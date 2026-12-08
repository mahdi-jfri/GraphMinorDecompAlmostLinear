module

public import MinorDecomp.Lean.SmallLeanStore
public import MinorDecomp.Lean.UnbrLeanCutAux
public import MinorDecomp.Lean.SmallLeanSide
public import MinorDecomp.Flow.MainProof
import MinorDecomp.Wram.FastArithHook

/-!
# One test of the small bags (Lemma 15.22)

For two nodes `t₁, t₂` whose bags have fewer than `2s` vertices, Korhonen's Lemma 15.22
(`lem:smallleanfindminiwitness`) tries all `X₁ ⊆ bag(t₁)` and
`X₂ ⊆ bag(t₂)` of size at most `k`, and computes the flow from `X₁` to `X₂` up to
`min(|X₁|, α)`. This file does one such test.

The sets are chosen by digits: with the bag `bag(t₁)` as a list `L₁`, the digits
`ds[0], …, ds[k - 1]` pick `X₁ = {L₁[d] : d < |L₁|}` (`slX`), and the digits `ds[k], …,
ds[2k - 1]` pick `X₂` from `L₂` in the same way. A digit `d = |L|` picks nothing, so every set of
at most `k` elements is picked by some digits.

* `slMarkX` marks the set picked by `kk` digits and returns its size.
* `slLeaf` marks `X₁` and `X₂`, calls `disjointPaths` with the target
  `c = min(|X₁|, |X₂|, α)`, and reads the answer. On a separator `S` of fewer than `c` vertices
  it returns `1` and marks `S` and the reachable side `R` of the answer (`slSide`), so that
  `(R, (V(G) \ R) ∪ S)` is a separation through `S` with `X₁ ⊆ R` (`SlHit`). Otherwise it
  returns `0`. Either way it clears the marks of `X₁, X₂`, zeroes the work area of
  `disjointPaths` and gives back the tank (`slBlock_join`, `free_le_tank`), so that the next
  test can use it again. The tests are up to `(2s)^{2k}` for
  one pair of nodes, so they must share their work area for the addresses to fit in a word.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The sets picked by the digits -/

/-- The element picked by the digit `ds[o + i]` from `L`: `{L[d]}` if `d < |L|`, else `∅`. -/
def slXd (L ds : List ℕ) (o i : ℕ) : Finset ℕ :=
  if ds.getD (o + i) 0 < L.length then {L.getD (ds.getD (o + i) 0) 0} else ∅

/-- The set picked from `L` by the digits `ds[o], …, ds[o + j - 1]`. -/
def slX (L ds : List ℕ) (o : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => slX L ds o j ∪ slXd L ds o j

lemma slX_succ (L ds : List ℕ) (o j : ℕ) : slX L ds o (j + 1) = slX L ds o j ∪ slXd L ds o j :=
  rfl

lemma slX_subset (L ds : List ℕ) (o j : ℕ) : slX L ds o j ⊆ L.toFinset := by
  induction j with
  | zero => exact Finset.empty_subset _
  | succ j ih =>
    rw [slX_succ]
    refine Finset.union_subset ih ?_
    unfold slXd
    split_ifs with h
    · rw [Finset.singleton_subset_iff, List.mem_toFinset, List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    · exact Finset.empty_subset _

lemma slX_card_le (L ds : List ℕ) (o j : ℕ) : (slX L ds o j).card ≤ j := by
  induction j with
  | zero => simp [slX]
  | succ j ih =>
    rw [slX_succ]
    refine le_trans (Finset.card_union_le _ _) ?_
    have : (slXd L ds o j).card ≤ 1 := by unfold slXd; split_ifs <;> simp
    wr_omega

/-! ## Marking a picked set -/

/-- `slMarkX` marks the set picked from the list `L` at `l` by the `kk` digits at `dg + o` and
returns its size. -/
wram_def slMarkX (mA, dg, o, kk, l, b) {
  c := 0
  d := 0
  u := 0
  for i in 0 .. kk {
    d := mem[dg + o + i]
    if d < b {
      u := mem[l + d]
      if mem[mA + u] == 0 {
        mem[mA + u] := 1
        c := c + 1
      }
    }
  }
  return c
}

/-- `slMarkX` turns the zero marks into the marks of `slX L ds o kk` and returns its size. -/
def slMarkXSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, L, ds, o, kk) args => ⨆ (mA : ℕ) (dg : ℕ) (l : ℕ),
    ⌜args = [mA, dg, o, kk, l, L.length] ∧ o + kk ≤ ds.length ∧ (∀ u ∈ L, u < n) ∧
      kk < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list mA (wsMarks n ∅) * Assn.list dg ds * Assn.list l L
  post := fun (n, L, ds, o, kk) args r => ⨆ (mA : ℕ) (dg : ℕ) (l : ℕ),
    ⌜args = [mA, dg, o, kk, l, L.length] ∧ r = (slX L ds o kk).card⌝ *
    Assn.list mA (wsMarks n (slX L ds o kk)) * Assn.list dg ds * Assn.list l L

theorem slMarkX_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slMarkX) :
    Meets w p f ((slMarkXSpec w).withCost fun x _ => 50 * x.2.2.2.2 + 30) := by
  sep_enter ⟨n, L, ds, o, kk⟩ with hlen hL hkw hw
  sep_step
  sep_step
  sep_step
  sep_for (fun i (q : ℕ × ℕ) => ⟨[mA, dg, o, kk, l, L.length, (slX L ds o i).card, q.1, q.2, i],
      i ≤ kk, 40 * (kk - i) + 5,
    [Assn.list mA (wsMarks n (slX L ds o i)), Assn.list dg ds, Assn.list l L]⟩) with ⟨d0, u0⟩
  · have hci := slX_card_le L ds o i
    have hoi : o + i < ds.length := by wr_omega
    sep_step
    sep_step
    · have hdl : ds[o + i] < L.length := by rw [← hd]; exact hcond
      have hu : L[ds[o + i]] < n := hL _ (List.getElem_mem hdl)
      have hxd : slXd L ds o i = {L[ds[o + i]]} := by
        unfold slXd
        rw [List.getD_eq_getElem _ _ hoi, ite_eq_left_of_eq_true _ _ (eq_true hdl),
          List.getD_eq_getElem _ _ hdl]
      subst hd
      sep_step
      subst hu_1
      have hum : L[ds[o + i]] < (wsMarks n (slX L ds o i)).length := by
        rw [length_wsMarks]; exact hu
      sep_step
      · rw [getElem_wsMarks] at hcond_1
        have hnot : L[ds[o + i]] ∉ slX L ds o i := by
          intro h; rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hcond_1; exact absurd hcond_1 (by norm_num)
        have hstep : slX L ds o (i + 1) = insert L[ds[o + i]] (slX L ds o i) := by
          rw [slX_succ, hxd, Finset.union_comm]; rfl
        rw [hstep, Finset.card_insert_of_notMem hnot]
        sep_run
        exact wsMarks_set_one
      · rw [getElem_wsMarks] at hcond_1
        have hin : L[ds[o + i]] ∈ slX L ds o i := by
          by_contra h; rw [ite_eq_right h] at hcond_1; exact hcond_1 rfl
        have hstep : slX L ds o (i + 1) = slX L ds o i := by
          rw [slX_succ, hxd, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hin)]
        rw [hstep]
        sep_run
    · have hdl : ¬ ds[o + i] < L.length := by rw [← hd]; exact not_lt.mpr hcond
      have hstep : slX L ds o (i + 1) = slX L ds o i := by
        rw [slX_succ]
        unfold slXd
        rw [List.getD_eq_getElem _ _ hoi, ite_eq_right hdl, Finset.union_empty]
      rw [hstep]
      sep_run
  · sep_run

/-! ## The minimum of two numbers -/

/-- `slMn` returns `min(a, b)`. -/
wram_def slMn (a, b) {
  if a < b {
    return a
  }
  return b
}

def slMnSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ 1 < 2 ^ w⌝
  post := fun (a, b) args r => ⌜args = [a, b] ∧ r = min a b⌝

theorem slMn_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slMn) :
    Meets w p f ((slMnSpec w).withCost fun _ _ => 10) := by
  sep_enter ⟨a, b⟩ with hw
  sep_step
  · sep_run
  · sep_run

/-! ## The work area of `disjointPaths` -/

/-- The answer and the rest of the work area of `disjointPaths` form one block. -/
lemma slBlock_join (h N : ℕ) {out : List ℕ} (hle : out.length ≤ N) :
    Assn.list h out * Assn.block (h + out.length) (N - out.length) ≤ Assn.block h N := by
  have e : N = out.length + (N - out.length) := by wr_omega
  calc Assn.list h out * Assn.block (h + out.length) (N - out.length)
      ≤ Assn.block h out.length * Assn.block (h + out.length) (N - out.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
    _ = Assn.block h N := by rw [← Assn.block_add, ← e]

/-- A zero block with its credits is a tank again. -/
lemma free_le_tank (h N : ℕ) :
    Assn.list h (List.replicate N 0) ≤ Assn.tank h N * $ (-(N : ℤ)) := by
  unfold Assn.tank Assn.free
  rw [mul_assoc, Assn.credits_mul_credits_neg, mul_one]

/-! ## The answer of one test -/

/-- What `disjointPaths` says about `X₁` and `X₂` with the target `c`: the answer starts with a
word `a`. If `a = 1`, some `(X₁, X₂)`-separator has fewer than `c` vertices. Otherwise every
`(X₁, X₂)`-separator has at least `c` vertices. -/
lemma slLeaf_answer {G : Graph} (hG : G.IsValid) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) (h₂ : X₂ ⊆ Finset.range G.n) {c : ℕ} {out : List ℕ}
    (h : Flow.IsDisjointPathsAnswer G (Flow.markSet (List.replicate G.n 1))
      (Flow.markSet (wsMarks G.n X₁)) (Flow.markSet (wsMarks G.n X₂)) c out) :
    ∃ a rest, out = a :: rest ∧ (a = 1 → ∃ S, G.IsSeparator X₁ X₂ S ∧ S.card < c) ∧
      (a ≠ 1 → ∀ S, G.IsSeparator X₁ X₂ S → c ≤ S.card) := by
  rw [Flow.markSet_replicate_one, markSet_wsMarks h₁, markSet_wsMarks h₂] at h
  rcases Flow.isDisjointPathsAnswer_minCut_ordered hG h₁ h₂ h with
    ⟨hP, -, ps, -, -, hout⟩ | ⟨S, A, -, -, hlt, -, hsc, -, -, -, hout⟩
  · refine ⟨0, _, hout, fun h => absurd h (by norm_num), fun _ S hS =>
      Graph.card_le_of_disjointPaths_and_separator hP hS⟩
  · refine ⟨1, _, hout, fun _ => ⟨S.toFinset, ?_, hlt⟩, fun h => absurd rfl h⟩
    exact (G.separatesComponents_iff_isSeparator hG h₁ h₂).mp hsc

/-- A test that finds a small separator `S`: a separation `(R, (V(G) \ R) ∪ S)` through `S` with
`X₁ ⊆ R` and `X₂` on the other side, and `|S| < c`. -/
def SlHit (G : Graph) (X₁ X₂ : Finset ℕ) (c : ℕ) (R S : Finset ℕ) : Prop :=
  S.card < c ∧ G.IsSeparation R ((Finset.range G.n \ R) ∪ S) ∧
    R ∩ ((Finset.range G.n \ R) ∪ S) = S ∧ X₁ ⊆ R ∧ X₂ ⊆ (Finset.range G.n \ R) ∪ S

/-- The answer of the flow with a separator gives a hit, read from the answer. -/
lemma slLeaf_answer_hit {G : Graph} (hG : G.IsValid) {X₁ X₂ : Finset ℕ}
    (h₁ : X₁ ⊆ Finset.range G.n) (h₂ : X₂ ⊆ Finset.range G.n) {c : ℕ} {rest : List ℕ}
    (h : Flow.IsDisjointPathsAnswer G (Flow.markSet (List.replicate G.n 1))
      (Flow.markSet (wsMarks G.n X₁)) (Flow.markSet (wsMarks G.n X₂)) c (1 :: rest)) :
    ∃ S A : List ℕ, rest = encList S ++ encList A ∧ SlHit G X₁ X₂ c A.toFinset S.toFinset ∧
      (∀ u ∈ S, u < G.n) ∧ (∀ u ∈ A, u < G.n) := by
  rw [Flow.markSet_replicate_one, markSet_wsMarks h₁, markSet_wsMarks h₂] at h
  rcases Flow.isDisjointPathsAnswer_minCut_ordered hG h₁ h₂ h with
    ⟨-, -, ps, -, -, hout⟩ | ⟨S, A, -, -, hlt, -, -, -, hcs, hAB, hout⟩
  · exact absurd (List.cons.inj hout).1 (by norm_num)
  obtain ⟨hU, hX₁, hX₂, hno, -⟩ := hcs
  have hA : ∀ u ∈ A, u < G.n := fun u hu => by
    have : u ∈ A.toFinset ∪ ((Finset.range G.n \ A.toFinset) ∪ S.toFinset) :=
      Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
    rw [hU] at this
    exact Finset.mem_range.mp this
  have hS : ∀ u ∈ S, u < G.n := fun u hu => by
    have : u ∈ A.toFinset ∩ ((Finset.range G.n \ A.toFinset) ∪ S.toFinset) := by
      rw [hAB]; exact List.mem_toFinset.mpr hu
    exact hA u (List.mem_toFinset.mp (Finset.mem_inter.mp this).1)
  refine ⟨S, A, (List.cons.inj hout).2, ⟨hlt, ⟨hU, hno⟩, hAB, hX₁, hX₂⟩, hS, hA⟩

/-! ## One test -/

/-- One test of Lemma 15.22: mark the picked sets `X₁, X₂`, compute the flow from `X₁` to `X₂`
up to `c = min(α, |X₁|, |X₂|)`, and read the answer. -/
wram_def slLeaf (mk mn fl fi sd : ℕ)
    (dg, kk, l1, b1, l2, b2, mA, mB, mV, mR, mS, io, ib, ie, n, al, h) {
  c1 := mk(mA, dg, 0, kk, l1, b1)
  c2 := mk(mB, dg, kk, kk, l2, b2)
  c := mn(al, c1)
  c := mn(c, c2)
  x := fl(io, ib, ie, n, mA, mB, mV, c, h)
  r := mem[h]
  if r == 1 {
    x := sd(h, mR, mS)
    x := fi(h, 14 * n + 5, 0)
    x := fi(mA, n, 0)
    x := fi(mB, n, 0)
    return 1
  }
  x := fi(h, 14 * n + 5, 0)
  x := fi(mA, n, 0)
  x := fi(mB, n, 0)
  return 0
}

/-- The argument of one test: the graph, the two bags as lists, the digits, the number `kk` of
digits of each side, and `α`. -/
structure SlLeafArg where
  G : Graph
  L₁ : List ℕ
  L₂ : List ℕ
  ds : List ℕ
  kk : ℕ
  al : ℕ

/-- The first picked set. -/
def SlLeafArg.X₁ (x : SlLeafArg) : Finset ℕ := slX x.L₁ x.ds 0 x.kk

/-- The second picked set. -/
def SlLeafArg.X₂ (x : SlLeafArg) : Finset ℕ := slX x.L₂ x.ds x.kk x.kk

/-- The target of the flow: `min(α, |X₁|, |X₂|)`. -/
def SlLeafArg.c (x : SlLeafArg) : ℕ := min (min x.al x.X₁.card) x.X₂.card

/-- The outcome of a test: `1` with a hit `(R, S)`, or `0` (with `R = S = ∅`) when every
separator has at least `c` vertices. -/
def SlLeafOut (G : Graph) (X₁ X₂ : Finset ℕ) (c : ℕ) (R S : Finset ℕ) (r : ℕ) : Prop :=
  (r = 1 ∧ SlHit G X₁ X₂ c R S) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧ ∀ S', G.IsSeparator X₁ X₂ S' → c ≤ S'.card)

/-- `slLeaf` runs one test. It marks the hit `(R, S)` at `mR, mS` when it returns `1`, clears
the marks of `X₁, X₂`, and gives back the work area at `h` as a tank. -/
def slLeafSpec (w : ℕ) : Spec SlLeafArg where
  pre x args := ⨆ (dg : ℕ) (l1 : ℕ) (l2 : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ),
    ⌜args = [dg, x.kk, l1, x.L₁.length, l2, x.L₂.length, mA, mB, mV, mR, mS, io, ib, ie, x.G.n,
        x.al, h] ∧
      x.G.IsValid ∧ x.kk + x.kk ≤ x.ds.length ∧ (∀ u ∈ x.L₁, u < x.G.n) ∧
      (∀ u ∈ x.L₂, u < x.G.n) ∧ h + Flow.flowSpace x.G.n < 2 ^ w ∧ x.kk + x.kk < 2 ^ w ∧
      15 < 2 ^ w⌝ *
    Assn.list dg x.ds * Assn.list l1 x.L₁ * Assn.list l2 x.L₂ *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)
  post x args r := ⨆ (dg : ℕ) (l1 : ℕ) (l2 : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (R : Finset ℕ) (S : Finset ℕ),
    ⌜args = [dg, x.kk, l1, x.L₁.length, l2, x.L₂.length, mA, mB, mV, mR, mS, io, ib, ie, x.G.n,
        x.al, h] ∧
      SlLeafOut x.G x.X₁ x.X₂ x.c R S r⌝ *
    Assn.list dg x.ds * Assn.list l1 x.L₁ * Assn.list l2 x.L₂ *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)

/-- The cost of one test: the flow up to `kk`, and `O(n + kk)` more. -/
def slLeafCost (n m kk : ℕ) : ℕ := kk * (900 * n + 250 * m + 250) + 100 * kk + 680 * n + 700

lemma disjointPathsCost_le_of_le {n m c kk : ℕ} (h : c ≤ kk) :
    Flow.disjointPathsCost n m c ≤ kk * (900 * n + 250 * m + 250) + 280 * n + 260 := by
  unfold Flow.disjointPathsCost
  split_ifs
  · wr_omega
  · have := Nat.mul_le_mul_right (900 * n + 250 * m + 250) h
    wr_linarith

theorem slLeaf_meets {w : ℕ} {p : Program} {f mk mn fl fi sd : ℕ}
    (hp : p.procs[f]? = some (slLeaf mk mn fl fi sd))
    (hmk : Meets w p mk ((slMarkXSpec w).withCost fun x _ => 50 * x.2.2.2.2 + 30))
    (hmn : Meets w p mn ((slMnSpec w).withCost fun _ _ => 10))
    (hfl : Meets w p fl ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hfi : Meets w p fi ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hsd : Meets w p sd ((slSideSpec w).withCost fun x _ =>
      20 * x.2.1.length + 20 * x.2.2.length + 80)) :
    Meets w p f ((slLeafSpec w).withCost fun x _ => slLeafCost x.G.n x.G.m x.kk) := by
  sep_enter ⟨G, L₁, L₂, ds, kk, al⟩ with hG hds hL₁ hL₂ hh hkw hw15
  have hkw1 : kk < 2 ^ w := by wr_omega
  have hw : 1 < 2 ^ w := by wr_omega
  have hw14 : 14 < 2 ^ w := by wr_omega
  sep_step from (G.n, L₁, ds, 0, kk)
  sep_step from (G.n, L₂, ds, kk, kk)
  sep_step from (al, (slX L₁ ds 0 kk).card)
  sep_step from (min al (slX L₁ ds 0 kk).card, (slX L₂ ds kk kk).card)
  have hX₁ : slX L₁ ds 0 kk ⊆ Finset.range G.n := fun u hu => Finset.mem_range.mpr
    (hL₁ u (List.mem_toFinset.mp (slX_subset L₁ ds 0 kk hu)))
  have hX₂ : slX L₂ ds kk kk ⊆ Finset.range G.n := fun u hu => Finset.mem_range.mpr
    (hL₂ u (List.mem_toFinset.mp (slX_subset L₂ ds kk kk hu)))
  have hcle : min (min al (slX L₁ ds 0 kk).card) (slX L₂ ds kk kk).card ≤ kk :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (slX_card_le _ _ _ _))
  have hfc := disjointPathsCost_le_of_le (n := G.n) (m := G.m) hcle
  sep_step from (⟨G, wsMarks G.n (slX L₁ ds 0 kk), wsMarks G.n (slX L₂ ds kk kk),
    List.replicate G.n 1, min (min al (slX L₁ ds 0 kk).card) (slX L₂ ds kk kk).card, 0⟩ :
    Flow.FlowInput)
  obtain ⟨a, rest, hout, h1, h0⟩ := slLeaf_answer hG hX₁ hX₂ h_6
  subst hout
  have hle : (a :: rest).length ≤ Flow.flowSpace G.n := by unfold Flow.flowSpace; wr_omega
  have hfs : Flow.flowSpace G.n = 14 * G.n + 5 := rfl
  have hfc' : Flow.disjointPathsCost G.n G.m (min al (min (slX L₁ ds 0 kk).card
      (slX L₂ ds kk kk).card)) ≤ kk * (900 * G.n + 250 * G.m + 250) + 280 * G.n + 260 := by
    rw [← min_assoc]; exact hfc
  have e1 : List.replicate (wsMarks G.n (slX L₁ ds 0 kk)).length 0 = wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  have e2 : List.replicate (wsMarks G.n (slX L₂ ds kk kk)).length 0 = wsMarks G.n ∅ := by
    simp [wsMarks_empty, length_wsMarks]
  sep_step
  rw [show (a :: rest)[0] = a from rfl] at hr
  subst hr
  unfold slLeafCost
  sep_step
  · subst hcond
    obtain ⟨S, A, hrest, hhit, hS, hA⟩ := slLeaf_answer_hit hG hX₁ hX₂ h_6
    subst hrest
    have hlen : (1 :: (encList S ++ encList A)).length = S.length + A.length + 3 := by
      simp [encList]; wr_omega
    sep_step
    sep_step from (G.n, S, A)
    sep_apply (slBlock_join h (Flow.flowSpace G.n) hle)
    sep_apply (show Assn.block h (Flow.flowSpace G.n) =
      ⨆ L : List ℕ, ⌜L.length = Flow.flowSpace G.n⌝ * Assn.list h L from rfl)
    sep_apply (show Assn.tank (h + Flow.flowSpace G.n) 0 = 1 by simp [Assn.tank, Assn.free])
    have hL4 : L.length = 14 * G.n + 5 := by rw [h_4]; rfl
    sep_step
    sep_step from (L, 0)
    sep_apply (show Assn.list h (List.replicate L.length 0) =
      Assn.list h (List.replicate (Flow.flowSpace G.n) 0) by rw [h_4])
    sep_apply (free_le_tank h (Flow.flowSpace G.n))
    sep_step
    sep_step from (wsMarks G.n (slX L₁ ds 0 kk), 0)
    sep_step
    sep_step from (wsMarks G.n (slX L₂ ds kk kk), 0)
    rw [e1, e2]
    sep_run
    exact Or.inl ⟨rfl, hhit⟩
  · sep_apply (slBlock_join h (Flow.flowSpace G.n) hle)
    sep_apply (show Assn.block h (Flow.flowSpace G.n) =
      ⨆ L : List ℕ, ⌜L.length = Flow.flowSpace G.n⌝ * Assn.list h L from rfl)
    sep_apply (show Assn.tank (h + Flow.flowSpace G.n) 0 = 1 by simp [Assn.tank, Assn.free])
    have hL4 : L.length = 14 * G.n + 5 := by rw [h_4]; rfl
    sep_step
    sep_step from (L, 0)
    sep_apply (show Assn.list h (List.replicate L.length 0) =
      Assn.list h (List.replicate (Flow.flowSpace G.n) 0) by rw [h_4])
    sep_apply (free_le_tank h (Flow.flowSpace G.n))
    sep_step from (wsMarks G.n (slX L₁ ds 0 kk), 0)
    sep_step from (wsMarks G.n (slX L₂ ds kk kk), 0)
    rw [e1, e2]
    sep_run
    exact Or.inr ⟨rfl, rfl, rfl, h0 hcond⟩

end MinorDecomp
