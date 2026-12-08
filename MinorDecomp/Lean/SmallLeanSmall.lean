module

public import MinorDecomp.Lean.SmallLeanRec
public import MinorDecomp.Lean.SmallLeanAlpha
import MinorDecomp.Wram.FastArithHook

/-!
# The test of two small bags (Lemma 15.22)

For two nodes `t₁, t₂` whose bags have fewer than `2s` vertices, Korhonen's Lemma 15.22
(`lem:smallleanfindminiwitness`) checks all `X₁ ⊆ bag(t₁)` and
`X₂ ⊆ bag(t₂)` of size at most `k` with a flow. This file puts the pieces together.

* `exists_digits`: every such pair of sets is picked by some digit vector, so the tests of
  `slRec` cover all pairs (`SlRecArg.none_zero`).
* `slBagList`: writes the list of the vertices of a bag from the bag marks.
* `slSmall`: lists the two bags, computes the least `(t₁, t₂)`-adhesion `α` (capped at `k`), and
  runs `slRec` from position `0`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Every pair of sets is picked by some digits -/

/-- The digit that picks the `j`-th element of `l` from `L`, or the empty digit `|L|`. -/
def slDig (L l : List ℕ) (j : ℕ) : ℕ := if h : j < l.length then L.idxOf l[j] else L.length

lemma slDig_le (L l : List ℕ) (j : ℕ) : slDig L l j ≤ L.length := by
  unfold slDig
  split_ifs
  · exact List.idxOf_le_length
  · exact le_rfl

/-- If the digits `ds[o], …, ds[o + j - 1]` are those of `slDig L l`, they pick the first `j`
elements of `l`. -/
lemma slX_of_digits {L l ds : List ℕ} {o : ℕ} (hl : ∀ u ∈ l, u ∈ L) (j : ℕ)
    (hds : ∀ i < j, ds.getD (o + i) 0 = slDig L l i) : slX L ds o j = (l.take j).toFinset := by
  induction j with
  | zero => simp [slX]
  | succ j ih =>
    rw [slX_succ, ih (fun i hi => hds i (by wr_omega)), List.take_add_one, List.toFinset_append]
    congr 1
    unfold slXd
    rw [hds j (by wr_omega)]
    unfold slDig
    by_cases hj : j < l.length
    · have hmem := hl _ (List.getElem_mem hj)
      have hlt := List.idxOf_lt_length_of_mem hmem
      simp only [hj, ↓reduceDIte]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), List.getD_eq_getElem _ _ hlt,
        List.getElem_idxOf hlt, List.getElem?_eq_getElem hj]
      simp
    · simp only [hj, ↓reduceDIte]
      rw [ite_eq_right (lt_irrefl _), List.getElem?_eq_none (by wr_omega)]
      simp

/-- The digit vector of `X₁, X₂`: the first `kk` digits pick `X₁` from `L₁`, the others pick
`X₂` from `L₂`. -/
noncomputable def slDigits (L₁ L₂ : List ℕ) (X₁ X₂ : Finset ℕ) (kk : ℕ) : List ℕ :=
  (List.range (kk + kk)).map fun j =>
    if j < kk then slDig L₁ X₁.toList j else slDig L₂ X₂.toList (j - kk)

/-- Every `X₁ ⊆ L₁` and `X₂ ⊆ L₂` with at most `kk` elements each are the sets picked by
some digit vector within the bounds. -/
lemma exists_digits {L₁ L₂ : List ℕ} {kk : ℕ} {X₁ X₂ : Finset ℕ} (h₁ : X₁ ⊆ L₁.toFinset)
    (h₂ : X₂ ⊆ L₂.toFinset) (hc₁ : X₁.card ≤ kk) (hc₂ : X₂.card ≤ kk) :
    ∃ ds', ds'.length = kk + kk ∧
      (∀ j (hj : j < ds'.length), ds'[j] ≤ slBnd L₁.length L₂.length kk j) ∧
      slX L₁ ds' 0 kk = X₁ ∧ slX L₂ ds' kk kk = X₂ := by
  refine ⟨slDigits L₁ L₂ X₁ X₂ kk, by simp [slDigits], ?_, ?_, ?_⟩
  · intro j hj
    simp only [slDigits, List.getElem_map, List.getElem_range, slBnd]
    split_ifs
    · exact slDig_le _ _ _
    · exact slDig_le _ _ _
  · have e := slX_of_digits (L := L₁) (l := X₁.toList) (ds := slDigits L₁ L₂ X₁ X₂ kk) (o := 0)
      (fun u hu => List.mem_toFinset.mp (h₁ (Finset.mem_toList.mp hu))) kk (fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp [slDigits]; wr_omega)]
        simp [slDigits, hi])
    rw [e, List.take_of_length_le (by rw [Finset.length_toList]; exact hc₁),
      Finset.toList_toFinset]
  · have e := slX_of_digits (L := L₂) (l := X₂.toList) (ds := slDigits L₁ L₂ X₁ X₂ kk) (o := kk)
      (fun u hu => List.mem_toFinset.mp (h₂ (Finset.mem_toList.mp hu))) kk (fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp [slDigits]; wr_omega)]
        simp [slDigits])
    rw [e, List.take_of_length_le (by rw [Finset.length_toList]; exact hc₂),
      Finset.toList_toFinset]

/-- When no test of `slRec` from position `0` finds a small separator, every `X₁ ⊆ L₁` and
`X₂ ⊆ L₂` with at most `kk` elements each have no separator of fewer than
`min(α, |X₁|, |X₂|)` vertices, by `exists_digits`. -/
lemma SlRecArg.none_zero {x : SlRecArg} (hi : x.i = 0) (hds : x.ds.length = x.kk + x.kk)
    (h : x.None) {X₁ X₂ : Finset ℕ} (h₁ : X₁ ⊆ x.L₁.toFinset) (h₂ : X₂ ⊆ x.L₂.toFinset)
    (hc₁ : X₁.card ≤ x.kk) (hc₂ : X₂.card ≤ x.kk) (S : Finset ℕ)
    (hS : x.G.IsSeparator X₁ X₂ S) : min (min x.al X₁.card) X₂.card ≤ S.card := by
  obtain ⟨ds', hl, hb, e₁, e₂⟩ := exists_digits h₁ h₂ hc₁ hc₂
  have hext : SlExt x.L₁.length x.L₂.length x.kk x.ds x.i ds' :=
    ⟨by rw [hl, hds], by rw [hi]; simp, fun j hj _ => hb j hj⟩
  have := h ds' hext S (by
    show x.G.IsSeparator (slX x.L₁ ds' 0 x.kk) (slX x.L₂ ds' x.kk x.kk) S
    rw [e₁, e₂]; exact hS)
  simpa [SlRecArg.leaf, SlLeafArg.c, SlLeafArg.X₁, SlLeafArg.X₂, e₁, e₂] using this

/-! ## The list of a bag -/

namespace TreeDecomp

/-- The vertices `v < n` of `bag(t)`, in order. -/
noncomputable def slBagL (D : TreeDecomp) (n t : ℕ) : List ℕ :=
  (List.range n).filter fun v => decide (v ∈ D.bag t)

lemma slBagL_succ (D : TreeDecomp) (n t : ℕ) :
    D.slBagL (n + 1) t = D.slBagL n t ++ (if n ∈ D.bag t then [n] else []) := by
  unfold slBagL
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : n ∈ D.bag t <;> simp [h]

lemma length_slBagL_le (D : TreeDecomp) (n t : ℕ) : (D.slBagL n t).length ≤ n := by
  unfold slBagL
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma lt_of_mem_slBagL {D : TreeDecomp} {n t u : ℕ} (hu : u ∈ D.slBagL n t) : u < n := by
  unfold slBagL at hu
  exact List.mem_range.mp (List.mem_filter.mp hu).1

/-- When every bag lies in `{0, …, n - 1}`, the list of `bag(t)` has the vertices of `bag(t)`. -/
lemma toFinset_slBagL {D : TreeDecomp} {n : ℕ} (hsub : ∀ t, D.bag t ⊆ Finset.range n) (t : ℕ) :
    (D.slBagL n t).toFinset = D.bag t := by
  ext v
  simp only [slBagL, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hsub t h), h⟩⟩

end TreeDecomp

/-- Writing `v` after a prefix `A` of the scratch list `Z`. -/
lemma set_append_drop {A Z : List ℕ} (h : A.length < Z.length) (v : ℕ) :
    (A ++ Z.drop A.length).set A.length v = (A ++ [v]) ++ Z.drop (A ++ [v]).length := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero]
  simp

/-- `slBagList` writes the list of the vertices of `bag(t)` at `l` and returns its length. -/
wram_def slBagList (bm, n, t, l) {
  c := 0
  for v in 0 .. n {
    if mem[bm + t * n + v] == 1 {
      mem[l + c] := v
      c := c + 1
    }
  }
  return c
}

def slBagListSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × List ℕ) where
  pre := fun (D, n, t, Z) args => ⨆ (bm : ℕ) (l : ℕ),
    ⌜args = [bm, n, t, l] ∧ t < D.k ∧ Z.length = n ∧ D.k * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bm (D.slBM n) * Assn.list l Z
  post := fun (D, n, t, Z) args r => ⨆ (bm : ℕ) (l : ℕ),
    ⌜args = [bm, n, t, l] ∧ r = (D.slBagL n t).length⌝ *
      Assn.list bm (D.slBM n) * Assn.list l (D.slBagL n t ++ Z.drop (D.slBagL n t).length)

theorem slBagList_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slBagList) :
    Meets w p f ((slBagListSpec w).withCost fun x _ => 40 * x.2.1 + 20) := by
  sep_enter ⟨D, n, t, Z⟩ with ht hZ hw hw1
  sep_step
  sep_for fun v => ⟨[bm, n, t, l, (D.slBagL v t).length, v], v ≤ n, 30 * (n - v) + 5,
    [Assn.list bm (D.slBM n), Assn.list l (D.slBagL v t ++ Z.drop (D.slBagL v t).length)]⟩
  · have hl1 : t * n + v < (D.slBM n).length := by rw [TreeDecomp.length_slBM]; wr_nlinarith
    have e1 := D.getElem_slBM n ht hhi hl1
    have hcv := D.length_slBagL_le v t
    have hnw : n < 2 ^ w := by
      rcases Nat.eq_zero_or_pos D.k with h0 | h0
      · wr_omega
      · wr_nlinarith
    rw [TreeDecomp.slBagL_succ]
    sep_step
    · rw [e1] at hcond
      have hvt : v ∈ D.bag t := by
        by_contra h; rw [ite_eq_right h] at hcond; exact absurd hcond (by norm_num)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hvt)]
      have hlt : (D.slBagL v t).length < Z.length := by wr_omega
      sep_step
      rw [set_append_drop hlt]
      sep_run
    · rw [e1] at hcond
      have hvt : v ∉ D.bag t := by
        intro h; rw [ite_eq_left h] at hcond; exact hcond rfl
      rw [ite_eq_right hvt, List.append_nil]
      sep_run
  · sep_run

/-! ## The test of two small bags -/

lemma TreeDecomp.bag_subset_range {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (t : ℕ) : D.bag t ⊆ Finset.range G.n := by
  intro v hv
  rcases Nat.lt_or_ge t D.k with ht | ht
  · exact Finset.mem_range.mpr (hD.2.2.2.2.1 ⟨t, ht⟩ v hv)
  · unfold TreeDecomp.bag at hv
    rw [List.getD_eq_default _ _ (by unfold TreeDecomp.k at ht; exact ht)] at hv
    simp at hv

/-- The outcome of the test of two small bags `t₁, t₂`, with `α` the least `(t₁, t₂)`-adhesion
capped at `kk`. Either it returns `1` with a hit `(R, S)` (`SlHit`) for some `X₁ ⊆ bag(t₁)` and
`X₂ ⊆ bag(t₂)` and the target `min(α, |X₁|, |X₂|)`, or it returns `0` (with `R = S = ∅`) and no
sets of at most `kk` vertices have a separator of fewer than `min(α, |X₁|, |X₂|)` vertices. -/
def SlSmallOut (G : Graph) (D : TreeDecomp) (kk α t₁ t₂ : ℕ) (R S : Finset ℕ) (r : ℕ) : Prop :=
  (r = 1 ∧ ∃ X₁ X₂, X₁ ⊆ D.bag t₁ ∧ X₂ ⊆ D.bag t₂ ∧
      SlHit G X₁ X₂ (min (min α X₁.card) X₂.card) R S) ∨
    (r = 0 ∧ R = ∅ ∧ S = ∅ ∧ ∀ X₁ ⊆ D.bag t₁, ∀ X₂ ⊆ D.bag t₂, X₁.card ≤ kk → X₂.card ≤ kk →
      ∀ S', G.IsSeparator X₁ X₂ S' → min (min α X₁.card) X₂.card ≤ S'.card)

/-- The outcome of `slRec` from position `0` on the lists of two bags is that of the test of the
two bags. -/
lemma slSmallOut_of_rec {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {kk al t₁ t₂ r : ℕ} {ds ds' : List ℕ} {R S : Finset ℕ} (hds : ds.length = kk + kk)
    (h : (r = 1 ∧ SlHit G (slX (D.slBagL G.n t₁) ds' 0 kk) (slX (D.slBagL G.n t₂) ds' kk kk)
        (min (min al (slX (D.slBagL G.n t₁) ds' 0 kk).card)
          (slX (D.slBagL G.n t₂) ds' kk kk).card) R S) ∨
      (r = 0 ∧ R = ∅ ∧ S = ∅ ∧
        SlRecArg.None ⟨G, D.slBagL G.n t₁, D.slBagL G.n t₂, ds, kk, al, 0⟩)) :
    SlSmallOut G D kk al t₁ t₂ R S r := by
  have hsub := TreeDecomp.bag_subset_range hD
  rcases h with ⟨h1, hS⟩ | ⟨h0, hR, hS, hn⟩
  · refine Or.inl ⟨h1, _, _, ?_, ?_, hS⟩
    · rw [← TreeDecomp.toFinset_slBagL hsub t₁]; exact slX_subset _ _ _ _
    · rw [← TreeDecomp.toFinset_slBagL hsub t₂]; exact slX_subset _ _ _ _
  · refine Or.inr ⟨h0, hR, hS, fun X₁ h₁ X₂ h₂ hc₁ hc₂ S hS => ?_⟩
    rw [← TreeDecomp.toFinset_slBagL hsub t₁] at h₁
    rw [← TreeDecomp.toFinset_slBagL hsub t₂] at h₂
    exact SlRecArg.none_zero (x := ⟨G, D.slBagL G.n t₁, D.slBagL G.n t₂, ds, kk, al, 0⟩) rfl hds
      hn h₁ h₂ hc₁ hc₂ S hS

/-- The test of two small bags `t₁, t₂`: list the bags, compute `α`, and run all tests. -/
wram_def slSmall (ba al rc : ℕ)
    (bm, dm, n, K, t1, t2, kk, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie, h) {
  b1 := ba(bm, n, t1, l1)
  b2 := ba(bm, n, t2, l2)
  a := al(bm, dm, n, K, t1, t2, kk)
  r := rc(dg, kk, l1, b1, l2, b2, mA, mB, mV, mR, mS, io, ib, ie, n, a, h, 0)
  return r
}

/-- The argument of `slSmall`: the graph, the stored decomposition, `kk`, the two nodes, and the
contents of the three scratch arrays. -/
structure SlSmallArg where
  G : Graph
  D : TreeDecomp
  kk : ℕ
  t₁ : ℕ
  t₂ : ℕ
  Z₁ : List ℕ
  Z₂ : List ℕ
  Zd : List ℕ

/-- `slSmall` runs the test of two small bags. It needs two scratch arrays of `n` cells for the
lists of the bags and one of `2kk` cells for the digits. -/
def slSmallSpec (w : ℕ) : Spec SlSmallArg where
  pre x args := ⨆ (bm : ℕ) (dm : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ)
      (mR : ℕ) (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, x.kk, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie,
        h] ∧
      x.G.IsValid ∧ x.D.IsTreeDecomposition x.G ∧ x.t₁ < x.D.k ∧ x.t₂ < x.D.k ∧
      x.Z₁.length = x.G.n ∧ x.Z₂.length = x.G.n ∧ x.Zd.length = x.kk + x.kk ∧
      SlFits w x.D.k x.G.n ∧ h + Flow.flowSpace x.G.n < 2 ^ w ∧ x.kk + x.kk < 2 ^ w ∧
      15 < 2 ^ w⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list l1 x.Z₁ *
      Assn.list l2 x.Z₂ * Assn.list dg x.Zd * Assn.list mA (wsMarks x.G.n ∅) *
      Assn.list mB (wsMarks x.G.n ∅) * Assn.list mV (List.replicate x.G.n 1) *
      Assn.list mR (wsMarks x.G.n ∅) * Assn.list mS (wsMarks x.G.n ∅) *
      Wram.incAssn io ib ie x.G * Assn.tank h (Flow.flowSpace x.G.n)
  post x args r := ⨆ (bm : ℕ) (dm : ℕ) (l1 : ℕ) (l2 : ℕ) (dg : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ)
      (mR : ℕ) (mS : ℕ) (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (Z₁ : List ℕ) (Z₂ : List ℕ)
      (Zd : List ℕ) (R : Finset ℕ) (S : Finset ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, x.kk, l1, l2, dg, mA, mB, mV, mR, mS, io, ib, ie,
        h] ∧
      Z₁.length = x.G.n ∧ Z₂.length = x.G.n ∧ Zd.length = x.kk + x.kk ∧
      SlSmallOut x.G x.D x.kk (x.D.slAlpha x.G.n x.kk x.t₁ x.t₂) x.t₁ x.t₂ R S r⌝ *
    Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list l1 Z₁ *
      Assn.list l2 Z₂ * Assn.list dg Zd * Assn.list mA (wsMarks x.G.n ∅) *
      Assn.list mB (wsMarks x.G.n ∅) * Assn.list mV (List.replicate x.G.n 1) *
      Assn.list mR (wsMarks x.G.n R) * Assn.list mS (wsMarks x.G.n S) *
      Wram.incAssn io ib ie x.G * Assn.tank h (Flow.flowSpace x.G.n)

/-- The cost of `slSmall`: two bag lists, `α`, and all tests. -/
noncomputable def slSmallCost (x : SlSmallArg) : ℕ :=
  2 * (40 * x.G.n + 20) + slAlphaCost x.D.k x.G.n +
    slRecCost ⟨x.G, x.D.slBagL x.G.n x.t₁, x.D.slBagL x.G.n x.t₂, x.Zd, x.kk, 0, 0⟩ + 80

theorem slSmall_meets {w : ℕ} {p : Program} {f ba al rc : ℕ}
    (hp : p.procs[f]? = some (slSmall ba al rc))
    (hba : Meets w p ba ((slBagListSpec w).withCost fun x _ => 40 * x.2.1 + 20))
    (hal : Meets w p al ((slAlphaSpec w).withCost fun x _ => slAlphaCost x.1.k x.2.1))
    (hrc : Meets w p rc ((slRecSpec w).withCost fun x _ => slRecCost x)) :
    Meets w p f ((slSmallSpec w).withCost fun x _ => slSmallCost x) := by
  sep_enter ⟨G, D, kk, t₁, t₂, Z₁, Z₂, Zd⟩ with hG hD ht₁ ht₂ hZ₁ hZ₂ hZd hfit hh hkw hw
  have hKn := hfit.mul_n
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hn1 : G.n + 1 < 2 ^ w := by unfold SlFits at hfit; wr_nlinarith
  have hb₁ := D.length_slBagL_le G.n t₁
  have hb₂ := D.length_slBagL_le G.n t₂
  have hL₁ : ∀ u ∈ D.slBagL G.n t₁, u < G.n := fun u hu => TreeDecomp.lt_of_mem_slBagL hu
  have hL₂ : ∀ u ∈ D.slBagL G.n t₂, u < G.n := fun u hu => TreeDecomp.lt_of_mem_slBagL hu
  have hT : D.tree.IsTree := hD.2.2.1
  sep_step from (D, G.n, t₁, Z₁)
  sep_step from (D, G.n, t₂, Z₂)
  sep_step from (D, G.n, kk, t₁, t₂)
  sep_apply (Assn.list_append l1 (D.slBagL G.n t₁) (Z₁.drop (D.slBagL G.n t₁).length))
  sep_apply (Assn.list_append l2 (D.slBagL G.n t₂) (Z₂.drop (D.slBagL G.n t₂).length))
  sep_step from (⟨G, D.slBagL G.n t₁, D.slBagL G.n t₂, Zd, kk, D.slAlpha G.n kk t₁ t₂, 0⟩ :
    SlRecArg)
  sep_apply (Assn.list_append l1 (D.slBagL G.n t₁) (Z₁.drop (D.slBagL G.n t₁).length)).symm
  sep_apply (Assn.list_append l2 (D.slBagL G.n t₂) (Z₂.drop (D.slBagL G.n t₂).length)).symm
  have hout := slSmallOut_of_rec hD hZd h_3
  sep_run
  have hc : slRecCost ⟨G, D.slBagL G.n t₁, D.slBagL G.n t₂, Zd, kk, D.slAlpha G.n kk t₁ t₂, 0⟩ =
      slRecCost ⟨G, D.slBagL G.n t₁, D.slBagL G.n t₂, Zd, kk, 0, 0⟩ := rfl
  unfold slSmallCost
  rw [hc]
  push_cast
  wr_omega

/-! ## What the outcome says about witnesses -/

/-- If the test of two small bags `t₁, t₂` (with `kk = k`) returns `0`, there is no
non-`k`-lean-witness `(A, B, t₁, t₂)`. This is the step "if `flow(X₁, X₂) ≥ min(|X₁|, α)` for
all such pairs, then there is no non-`k`-lean-witness of form `(A, B, t₁, t₂)`" of Lemma 15.22, by
`not_isNonLeanWitness_of_flow`. The capped `α` is `k` or the size of a `(t₁, t₂)`-adhesion
(`slAlpha_cases`). -/
theorem not_isNonLeanWitness_of_slSmall {G : Graph} (hG : G.IsValid) {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {t₁ t₂ : Fin D.k} {R S : Finset ℕ}
    (h : SlSmallOut G D k (D.slAlpha G.n k t₁ t₂) t₁ t₂ R S 0) (A B : Finset ℕ) :
    ¬ D.IsNonLeanWitness G k A B t₁ t₂ := by
  rcases h with ⟨h1, -⟩ | ⟨-, -, -, h0⟩
  · exact absurd h1 (by norm_num)
  refine TreeDecomp.not_isNonLeanWitness_of_flow hG (fun Y₁ hY₁ Y₂ hY₂ hc hk S hS => ?_) A B
  have hle := h0 Y₁ hY₁ Y₂ hY₂ hk (hc ▸ hk) S hS
  rcases min_le_iff.mp hle with hle | hle
  · rcases min_le_iff.mp hle with hle | hle
    · rcases TreeDecomp.slAlpha_cases hD.2.2.1 (TreeDecomp.bag_subset_range hD) k t₁ t₂ with hα | ⟨A', hA', hc'⟩
      · exact Or.inl (by wr_omega)
      · exact Or.inr ⟨A', hA', by wr_omega⟩
    · exact Or.inl hle
  · exact Or.inl (by wr_omega)

/-- If the test of two small bags returns `1` with the sets `X₁, X₂` and the separator `S`, then
every separation `(A, B)` with `X₁ ⊆ A`, `X₂ ⊆ B` and `A ∩ B = S` gives a non-`k`-lean-witness
`(A, B, t₁, t₂)`: `|S| < α ≤ k` (`slAlpha_le`), `|S| < |X₁| ≤ |bag(t₁) ∩ A|`, the same for `t₂`,
and `|S| < α ≤ |A'|` for every `(t₁, t₂)`-adhesion `A'` (`slAlpha_le_adh`). This is the step
"we find a non-`k`-lean-witness `(A, B, t₁, t₂)` with `X₁ ⊆ A`, `X₂ ⊆ B`" of Lemma 15.22. -/
theorem isNonLeanWitness_of_slSmall {G : Graph} {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {t₁ t₂ : Fin D.k} {X₁ X₂ S A B : Finset ℕ}
    (h₁ : X₁ ⊆ D.bag t₁) (h₂ : X₂ ⊆ D.bag t₂)
    (hS : S.card < min (min (D.slAlpha G.n k t₁ t₂) X₁.card) X₂.card)
    (hsep : G.IsSeparation A B) (hA : X₁ ⊆ A) (hB : X₂ ⊆ B) (hAB : A ∩ B = S) :
    D.IsNonLeanWitness G k A B t₁ t₂ := by
  have hα := D.slAlpha_le G.n k t₁ t₂
  have hS₁ : S.card < D.slAlpha G.n k t₁ t₂ := lt_of_lt_of_le hS
    (le_trans (min_le_left _ _) (min_le_left _ _))
  have hS₂ : S.card < X₁.card := lt_of_lt_of_le hS (le_trans (min_le_left _ _) (min_le_right _ _))
  have hS₃ : S.card < X₂.card := lt_of_lt_of_le hS (min_le_right _ _)
  have hc₁ : X₁.card ≤ (D.bag t₁ ∩ A).card :=
    Finset.card_le_card (Finset.subset_inter h₁ hA)
  have hc₂ : X₂.card ≤ (D.bag t₂ ∩ B).card :=
    Finset.card_le_card (Finset.subset_inter h₂ hB)
  subst hAB
  refine ⟨hsep, by wr_omega, by wr_omega, by wr_omega, fun A' hA' => ?_⟩
  have := TreeDecomp.slAlpha_le_adh hD.2.2.1 (TreeDecomp.bag_subset_range hD) k hA'
  wr_omega

/-- If the test of two small bags returns `1` with the hit `(R, S)`, then
`(R, (V(G) \ R) ∪ S, t₁, t₂)` is a non-`k`-lean-witness, by `isNonLeanWitness_of_slSmall`. -/
theorem isNonLeanWitness_of_slSmallOut {G : Graph} {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {t₁ t₂ : Fin D.k} {R S : Finset ℕ}
    (h : SlSmallOut G D k (D.slAlpha G.n k t₁ t₂) t₁ t₂ R S 1) :
    D.IsNonLeanWitness G k R ((Finset.range G.n \ R) ∪ S) t₁ t₂ := by
  rcases h with ⟨-, X₁, X₂, h₁, h₂, hc, hsep, hRS, hX₁, hX₂⟩ | ⟨h0, -⟩
  · exact isNonLeanWitness_of_slSmall hD h₁ h₂ hc hsep hX₁ hX₂ hRS
  · exact absurd h0 (by norm_num)

/-! ## The cost -/

/-- The cost of all tests is at most `(b + 2)^r` times the cost of one test (plus `160`), when
both bags have at most `b ≤ n` vertices. With `b < 2s` and `r = 2k` this is the bound
`(2s)^{2k} · ‖G‖^{O(1)}` of Lemma 15.22, up to the constant in the base. -/
lemma slRecCostAux_le {C b₁ b₂ kk b : ℕ} (h₁ : b₁ ≤ b) (h₂ : b₂ ≤ b) (hC : 80 * (b + 2) ≤ C + 160)
    (r i : ℕ) : slRecCostAux C b₁ b₂ kk r i ≤ (b + 2) ^ r * (C + 160) := by
  induction r generalizing i with
  | zero => simp [slRecCostAux]
  | succ r ih =>
    have hB : slBnd b₁ b₂ kk i + 1 ≤ b + 1 := by unfold slBnd; split_ifs <;> wr_omega
    have hP : 80 * (b + 2) ≤ (b + 2) ^ r * (C + 160) :=
      le_trans hC (Nat.le_mul_of_pos_left _ (by positivity))
    have ih' := ih (i + 1)
    obtain ⟨P, hPe⟩ : ∃ P, (b + 2) ^ r * (C + 160) = P := ⟨_, rfl⟩
    rw [hPe] at hP ih'
    calc slRecCostAux C b₁ b₂ kk (r + 1) i
        = (slBnd b₁ b₂ kk i + 1) * (slRecCostAux C b₁ b₂ kk r (i + 1) + 80) + 80 := rfl
      _ ≤ (b + 1) * (P + 80) + 80 := by
          have := Nat.mul_le_mul hB (Nat.add_le_add_right ih' 80)
          wr_omega
      _ ≤ (b + 2) * P := by wr_nlinarith
      _ = (b + 2) ^ (r + 1) * (C + 160) := by rw [← hPe]; ring

/-- The cost of the test of two small bags with at most `b ≤ n` vertices each is
`O(|V(T)|² n) + (b + 2)^{2kk} · O(kk · (n + m) + n)`. -/
lemma slSmallCost_le {x : SlSmallArg} {b : ℕ} (h₁ : (x.D.slBagL x.G.n x.t₁).length ≤ b)
    (h₂ : (x.D.slBagL x.G.n x.t₂).length ≤ b) (hb : b ≤ x.G.n) :
    slSmallCost x ≤ 2 * (40 * x.G.n + 20) + slAlphaCost x.D.k x.G.n +
      (b + 2) ^ (x.kk + x.kk) * (slLeafCost x.G.n x.G.m x.kk + 160) + 80 := by
  unfold slSmallCost
  have hC : 80 * (b + 2) ≤ slLeafCost x.G.n x.G.m x.kk + 160 := by unfold slLeafCost; wr_nlinarith
  have := slRecCostAux_le (kk := x.kk) h₁ h₂ hC (x.kk + x.kk - 0) 0
  simp only [Nat.sub_zero] at this
  unfold slRecCost
  simp only [Nat.sub_zero]
  wr_omega

end MinorDecomp
