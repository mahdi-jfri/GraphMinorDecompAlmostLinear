module

public import MinorDecomp.Dyn.WramLeanShallowMark

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Full Cluster Invariant & Round Preservation for `rcShallowLoop` (`[BH98, Lemma 2.2]`)

Proves the complete cluster invariant `RcClusterInv` connecting `rcRoundModel` (`WramShallowRound.lean`)
and `rcShallowLoop` (`WramShallowDriver.lean`) to `BTree` and `RootedTD`:
* `rcClusterInv_init`: initial single-node clusters (`botBL := topBL`, `botBag := topBag`,
  `active := List.range m`, `nextOut := m`) satisfy `RcClusterInv` at round `0`.
* `rcClusterInv_step`: one `rcRoundModel` round preserves `RcClusterInv` (incrementing round `r`
  by `1`), satisfies `RcRoundPre`, and achieves `alive + 1 ≤ 6 * (alive - alive')`.
* `rcClusterInv_final`: when `alive ≤ 1`, the final flat output arrays on `ms = 2 * m - 1` nodes
  yield a binary `RootedTD (Fin (2 * m - 1))` of `(G, VG)` of width `≤ 3 * B0 - 1` and
  height `≤ 4 * Nat.log 2 m + 4 ≤ 24 * Nat.log 2 m + 25`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ClusterHelpers

/-- Covered nodes of active cluster `c` in `Dbin`: descendants of `c` in `Dbin` that are NOT
descendants of either active child `cLeft[c]`, `cRight[c]` (when `< m`). -/
noncomputable def rcClusterCov {m : ℕ} (Dbin : RootedTD (Fin m)) (cLeft cRight : List ℕ)
    (c : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m =>
    Dbin.tree.Ancestor c x ∧
    (∀ h : cLeft.getD c.1 m < m, ¬ Dbin.tree.Ancestor ⟨cLeft.getD c.1 m, h⟩ x) ∧
    (∀ h : cRight.getD c.1 m < m, ¬ Dbin.tree.Ancestor ⟨cRight.getD c.1 m, h⟩ x)

lemma mem_rcClusterCov_iff {m : ℕ} {Dbin : RootedTD (Fin m)} {cLeft cRight : List ℕ}
    {c x : Fin m} :
    x ∈ rcClusterCov Dbin cLeft cRight c ↔
      Dbin.tree.Ancestor c x ∧
      (∀ h : cLeft.getD c.1 m < m, ¬ Dbin.tree.Ancestor ⟨cLeft.getD c.1 m, h⟩ x) ∧
      (∀ h : cRight.getD c.1 m < m, ¬ Dbin.tree.Ancestor ⟨cRight.getD c.1 m, h⟩ x) := by
  simp [rcClusterCov]

lemma encodeBagRow_take_card {B : ℕ} {S : Finset ℕ} (hS : S.card ≤ B) :
    (encodeBagRow B S).take S.card = S.sort (· ≤ ·) := by
  unfold encodeBagRow
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]

lemma encodeBagRow_pairwise_lt {B : ℕ} {S : Finset ℕ} (hS : S.card ≤ B) :
    ((encodeBagRow B S).take S.card).Pairwise (· < ·) := by
  rw [encodeBagRow_take_card hS]
  exact ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp fun h =>
    lt_of_le_of_ne h.1 h.2

lemma encodeBagRow_eq_of_sort {B : ℕ} {S : Finset ℕ} :
    S.sort (· ≤ ·) ++ List.replicate (B - (S.sort (· ≤ ·)).length) 0 = encodeBagRow B S := by
  unfold encodeBagRow; rw [Finset.length_sort]

lemma btree_existsBag_left {P : Finset ℕ → Prop} {B : Finset ℕ} {l r : BTree}
    (h : l.ExistsBag P) : (BTree.binary B l r).ExistsBag P :=
  Or.inr (Or.inl h)

lemma btree_existsBag_right {P : Finset ℕ → Prop} {B : Finset ℕ} {l r : BTree}
    (h : r.ExistsBag P) : (BTree.binary B l r).ExistsBag P :=
  Or.inr (Or.inr h)

private lemma getD_set_eq_inv {l : List ℕ} {i d v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne_inv {l : List ℕ} {i j d v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- In `Dbin`, if `p` is the parent of two distinct nodes `u ≠ v`, their subtrees are disjoint. -/
lemma disjoint_ancestors_of_same_parent {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} {p u v x : V}
    (hu : T.parent u = some p) (hv : T.parent v = some p) (hne : u ≠ v)
    (hux : T.Ancestor u x) (hvx : T.Ancestor v x) : False := by
  have hne_par : ∀ a, T.parent a ≠ some a := fun a h => by
    obtain ⟨d, hd⟩ := T.reaches_root a
    have hfix : ∀ k, (parentStep T.parent)^[k] (some a) = some a := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; exact h
    have har : a = T.root := Option.some.inj ((hfix d).symm.trans hd)
    subst har; rw [T.parent_root] at h; cases h
  rcases T.ancestor_total hux hvx with huv | hvu
  · have hup : T.Ancestor u p := T.ancestor_parent_of_ne huv hne hv
    have hpu : T.Ancestor p u := T.ancestor_of_parent hu
    have heq : u = p := T.ancestor_antisymm hup hpu
    subst heq; exact hne_par u hu
  · have hvp : T.Ancestor v p := T.ancestor_parent_of_ne hvu hne.symm hu
    have hpv : T.Ancestor p v := T.ancestor_of_parent hv
    have heq : v = p := T.ancestor_antisymm hvp hpv
    subst heq; exact hne_par v hv

/-- If `T.parent u = some p` and `T.Ancestor u x` and `¬ T.Ancestor u y`, no `x` can satisfy `y`. -/
lemma ancestor_of_parent_chain {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} {u b v x : V}
    (hub : T.Ancestor u b) (hv : T.parent v = some b) (hvx : T.Ancestor v x) :
    T.Ancestor u x :=
  T.ancestor_trans hub (T.ancestor_trans (T.ancestor_of_parent hv) hvx)

end ClusterHelpers

section ClusterCoreInv

/-- Core structural invariant for a set of active clusters `actSet` with per-cluster height budget
`hLim : ℕ → ℕ` (allowing Rake and Compress passes to step one cluster at a time cleanly). -/
structure RcCoreInv {m : ℕ} (G : SimpleGraph ℕ) (VG : Finset ℕ) (Dbin : RootedTD (Fin m))
    (capOut B0 : ℕ) (topBL topBag : List ℕ) (actSet : Finset ℕ) (hLim : ℕ → ℕ) (sumLim : ℕ)
    (st : RcPassState) : Prop where
  hm_pos : 1 ≤ m
  hcap : 2 * m ≤ capOut
  htop_bl_len : topBL.length = m
  htop_bag_len : topBag.length = m * B0
  htop_eq : ∀ (x : Fin m),
    topBL.getD x.1 0 = (Dbin.bag x).card ∧
    flatRow topBag B0 x.1 = encodeBagRow B0 (Dbin.bag x)
  hTree : RcActiveTree m actSet st.cPar st.cLeft st.cRight
  hOk : RcPassStateOk m capOut B0 st
  hnext : st.nextOut + actSet.card = 2 * m
  hroot_eq : Dbin.tree.root.1 ∈ actSet ∧ st.cPar.getD Dbin.tree.root.1 m = m
  hclusters : ∃ (bot : ℕ → Fin m) (outNs : ℕ → Finset ℕ) (bt : ℕ → BTree),
    (∀ c (hc : c ∈ actSet),
      let cF : Fin m := ⟨c, hTree.sub_m c hc⟩
      let covC := rcClusterCov Dbin st.cLeft st.cRight cF
      bot c ∈ covC ∧
      st.botBL.getD c 0 = (Dbin.bag (bot c)).card ∧
      flatRow st.botBag B0 c = encodeBagRow B0 (Dbin.bag (bot c)) ∧
      (∀ hl : st.cLeft.getD c m < m, Dbin.tree.parent ⟨st.cLeft.getD c m, hl⟩ = some (bot c)) ∧
      (∀ hr : st.cRight.getD c m < m, Dbin.tree.parent ⟨st.cRight.getD c m, hr⟩ = some (bot c)) ∧
      FlatOutSubtree st.out capOut (3 * B0) st.nextOut (st.outNode.getD c 0) (outNs c) (bt c) ∧
      (bt c).ConnectedBags ∧
      (bt c).allVerts = covC.biUnion Dbin.bag ∧
      Dbin.bag cF ∪ Dbin.bag (bot c) ⊆ (bt c).rootBag ∧
      (bt c).AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG) ∧
      (∀ x ∈ covC, (bt c).ExistsBag (fun S => Dbin.bag x ⊆ S)) ∧
      (bt c).height ≤ hLim c) ∧
    (∀ c₁ ∈ actSet, ∀ c₂ ∈ actSet, c₁ ≠ c₂ → Disjoint (outNs c₁) (outNs c₂)) ∧
    actSet.biUnion outNs = Finset.range st.nextOut ∧
    ∑ c ∈ actSet, btreeHeightSum (bt c) ≤ sumLim

/-- Single-step **Rake** preservation on `RcCoreInv`: given an active leaf `u` with active parent `p`,
executing `rcApplyRakeOneModel` updates `actSet` to `actSet.erase u`, increments `hLim` ONLY at `p`
by `1`, increases `sumLim` by `hLim p + 1`, and preserves `RcCoreInv`! -/
lemma rcCoreInv_rake_one {m capOut B0 sumLim : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} (hD : Dbin.IsRootedTD G VG)
    (hW : ∀ x : Fin m, (Dbin.bag x).card ≤ B0)
    {topBL topBag : List ℕ} {actSet : Finset ℕ} {hLim : ℕ → ℕ} {st : RcPassState}
    (hI : RcCoreInv G VG Dbin capOut B0 topBL topBag actSet hLim sumLim st)
    {p u : ℕ} (hp_a : p ∈ actSet) (hu_a : u ∈ actSet)
    (hpar_u : st.cPar.getD u m = p)
    (hleaf_u : st.cLeft.getD u m = m ∧ st.cRight.getD u m = m)
    (hh_le : hLim u ≤ hLim p) :
    let z := st.nextOut
    let res := rcApplyRakeOneModel m capOut B0 (3 * B0) p u z
      st.cLeft st.cRight st.outNode topBL st.botBL topBag st.botBag st.out
    let st' : RcPassState :=
      { st with cLeft := res.1, cRight := res.2.1, outNode := res.2.2.1, out := res.2.2.2, nextOut := z + 1 }
    RcCoreInv G VG Dbin capOut B0 topBL topBag (actSet.erase u)
      (fun x => if x = p then hLim p + 1 else hLim x) (sumLim + (hLim p + 1)) st' := by
  intro z res st'
  have hp_lt : p < m := hI.hTree.sub_m p hp_a
  have hu_lt : u < m := hI.hTree.sub_m u hu_a
  have hpu : p ≠ u := by intro h; exact hI.hTree.par_ne_self hu_a (hpar_u.trans h)
  have hch_u : st.cLeft.getD p m = u ∨ st.cRight.getD p m = u :=
    (hI.hTree.par_iff_ch p hp_a u hu_a).mp hpar_u
  have hz_lt_cap : z < capOut := by
    have h2 : 2 ≤ actSet.card := Finset.one_lt_card.mpr ⟨p, hp_a, u, hu_a, hpu⟩
    have := hI.hnext; have := hI.hcap; wr_omega
  have hcard_er : (actSet.erase u).card + 1 = actSet.card := Finset.card_erase_add_one hu_a
  have hroot_ne_u : Dbin.tree.root.1 ≠ u := by
    intro h; rw [← h, hI.hroot_eq.2] at hpar_u; wr_omega
  have hst_ok := hI.hOk
  rcases hst_ok with ⟨hcp_l, hcl_l, hcr_l, hon_l, hbbl_l, hbbag_l, hop_l, hol_l, hor_l, hobl_l, hobag_l, _, hon_lt, hbot_ok⟩
  -- Obtain cluster witnesses
  obtain ⟨bot, outNs, bt, hcl_all, hdisj_ns, hbi_ns, hsum_bt⟩ := hI.hclusters
  have hP := hcl_all p hp_a
  have hU := hcl_all u hu_a
  rcases hP with ⟨hbotP_cov, hblP, hbagP, hparLP, hparRP, hsubP, hconnP, hverP, hrtP, hallP, hexP, hhP⟩
  rcases hU with ⟨hbotU_cov, hblU, hbagU, _, _, hsubU, hconnU, hverU, hrtU, hallU, hexU, hhU⟩
  -- Establish `Dbin.tree.parent ⟨u, hu_lt⟩ = some (bot p)`
  have hDpar_u : Dbin.tree.parent ⟨u, hu_lt⟩ = some (bot p) := by
    rcases hch_u with hl | hr
    · have hlt : st.cLeft.getD p m < m := by rw [hl]; exact hu_lt
      have heq : (⟨u, hu_lt⟩ : Fin m) = ⟨st.cLeft.getD p m, hlt⟩ := Fin.ext hl.symm
      rw [heq]; exact hparLP hlt
    · have hlt : st.cRight.getD p m < m := by rw [hr]; exact hu_lt
      have heq : (⟨u, hu_lt⟩ : Fin m) = ⟨st.cRight.getD p m, hlt⟩ := Fin.ext hr.symm
      rw [heq]; exact hparRP hlt
  -- Establish `cLeft'[p]` and `cRight'[p]` remove ONLY `u`!
  have hcl_eq_ne : ∀ x, x ≠ p → st'.cLeft.getD x m = st.cLeft.getD x m := fun x hxp => by
    dsimp only [st', res, rcApplyRakeOneModel]; split_ifs
    · exact getD_set_ne_inv hxp.symm
    · rfl
  have hcr_eq_ne : ∀ x, x ≠ p → st'.cRight.getD x m = st.cRight.getD x m := fun x hxp => by
    dsimp only [st', res, rcApplyRakeOneModel]; split_ifs
    · exact getD_set_ne_inv hxp.symm
    · rfl
  have hcl_p : st'.cLeft.getD p m = if st.cLeft.getD p m = u then m else st.cLeft.getD p m := by
    dsimp only [st', res, rcApplyRakeOneModel]; split_ifs with h
    · exact getD_set_eq_inv (by wr_omega)
    · rfl
  have hcr_p : st'.cRight.getD p m = if st.cRight.getD p m = u then m else st.cRight.getD p m := by
    dsimp only [st', res, rcApplyRakeOneModel]; split_ifs with h
    · exact getD_set_eq_inv (by wr_omega)
    · rfl
  -- New `RcActiveTree` on `actSet.erase u`
  have hTree' : RcActiveTree m (actSet.erase u) st'.cPar st'.cLeft st'.cRight := by
    have hsub' : ∀ x ∈ actSet.erase u, x < m := fun x hx => hI.hTree.sub_m x (Finset.mem_of_mem_erase hx)
    refine ⟨hcp_l, by dsimp only [st', res, rcApplyRakeOneModel]; split_ifs <;> simp [hcl_l],
      by dsimp only [st', res, rcApplyRakeOneModel]; split_ifs <;> simp [hcr_l],
      hsub', ⟨p, Finset.mem_erase.mpr ⟨hpu, hp_a⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨(hI.hTree.bounds x hx).1, ?_, ?_⟩
      · by_cases hxp : x = p
        · subst hxp; rw [hcl_p]; split_ifs; exact le_rfl; exact (hI.hTree.bounds x hx).2.1
        · rw [hcl_eq_ne x hxp]; exact (hI.hTree.bounds x hx).2.1
      · by_cases hxp : x = p
        · subst hxp; rw [hcr_p]; split_ifs; exact le_rfl; exact (hI.hTree.bounds x hx).2.2
        · rw [hcr_eq_ne x hxp]; exact (hI.hTree.bounds x hx).2.2
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxp : x = p
      · subst x
        rw [hcl_p] at hlt ⊢; rw [hcr_p]
        by_cases h1 : st.cLeft.getD p m = u
        · rw [if_pos h1] at hlt; wr_omega
        · rw [if_neg h1] at hlt ⊢
          by_cases h2 : st.cRight.getD p m = u
          · rw [if_pos h2]; wr_omega
          · rw [if_neg h2]; exact hI.hTree.distinct_ch p hp_a hlt
      · rw [hcl_eq_ne x hxp] at hlt ⊢; rw [hcr_eq_ne x hxp]
        exact hI.hTree.distinct_ch x hxa hlt
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      have hpa := hI.hTree.par_mem x hxa hlt
      refine Finset.mem_erase.mpr ⟨?_, hpa⟩
      intro heq
      exact hI.hTree.not_leaf_of_par hxa heq hu_lt hleaf_u
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxp : x = p
      · subst x; rw [hcl_p] at hlt ⊢
        by_cases h1 : st.cLeft.getD p m = u
        · rw [if_pos h1] at hlt; wr_omega
        · rw [if_neg h1] at hlt ⊢
          exact Finset.mem_erase.mpr ⟨h1, hI.hTree.left_mem p hp_a hlt⟩
      · rw [hcl_eq_ne x hxp] at hlt ⊢
        have hla := hI.hTree.left_mem x hxa hlt
        refine Finset.mem_erase.mpr ⟨?_, hla⟩
        intro heq
        have hpx := (hI.hTree.par_iff_ch x hxa u hu_a).mpr (Or.inl heq)
        exact hxp (hpx.symm.trans hpar_u)
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxp : x = p
      · subst x; rw [hcr_p] at hlt ⊢
        by_cases h1 : st.cRight.getD p m = u
        · rw [if_pos h1] at hlt; wr_omega
        · rw [if_neg h1] at hlt ⊢
          exact Finset.mem_erase.mpr ⟨h1, hI.hTree.right_mem p hp_a hlt⟩
      · rw [hcr_eq_ne x hxp] at hlt ⊢
        have hra := hI.hTree.right_mem x hxa hlt
        refine Finset.mem_erase.mpr ⟨?_, hra⟩
        intro heq
        have hpx := (hI.hTree.par_iff_ch x hxa u hu_a).mpr (Or.inr heq)
        exact hxp (hpx.symm.trans hpar_u)
    · intro a ha b hb
      have haa := Finset.mem_of_mem_erase ha
      have hba := Finset.mem_of_mem_erase hb
      have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
      have hbm : b < m := hsub' b hb
      change st.cPar.getD b m = a ↔ _
      rw [hI.hTree.par_iff_ch a haa b hba]
      by_cases hap : a = p
      · subst a; rw [hcl_p, hcr_p]
        by_cases h1 : st.cLeft.getD p m = u <;> by_cases h2 : st.cRight.getD p m = u
        · rw [if_pos h1, if_pos h2]; constructor <;> rintro (h | h) <;> wr_omega
        · rw [if_pos h1, if_neg h2]; constructor <;> rintro (h | h)
          · wr_omega
          · exact Or.inr h
          · wr_omega
          · exact Or.inr h
        · rw [if_neg h1, if_pos h2]; constructor <;> rintro (h | h)
          · exact Or.inl h
          · wr_omega
          · exact Or.inl h
          · wr_omega
        · rw [if_neg h1, if_neg h2]
      · rw [hcl_eq_ne a hap, hcr_eq_ne a hap]
    · obtain ⟨r, hr_a, hr_p, hr_r⟩ := hI.hTree.root_unique
      have hr_u : r ≠ u := by
        intro h; subst h; have := (hr_p r hr_a).mpr rfl; wr_omega
      exact ⟨r, Finset.mem_erase.mpr ⟨hr_u, hr_a⟩,
        fun x hx => hr_p x (Finset.mem_of_mem_erase hx),
        fun x hx => hr_r x (Finset.mem_of_mem_erase hx)⟩
  -- `bagZ` matches `Dbin.bag p ∪ Dbin.bag (bot p) ∪ Dbin.bag u`!
  wr_set B3 := 3 * B0
  wr_set bagZSet : Finset ℕ := Dbin.bag ⟨p, hp_lt⟩ ∪ Dbin.bag (bot p) ∪ Dbin.bag ⟨u, hu_lt⟩
  have hbagZ_eq :
      sortedUnion (sortedUnion ((flatRow topBag B0 p).take (topBL.getD p 0))
        ((flatRow st.botBag B0 p).take (st.botBL.getD p 0)))
        ((flatRow topBag B0 u).take (topBL.getD u 0)) = bagZSet.sort (· ≤ ·) := by
    rw [(hI.htop_eq ⟨p, hp_lt⟩).1, (hI.htop_eq ⟨p, hp_lt⟩).2, hblP, hbagP,
      (hI.htop_eq ⟨u, hu_lt⟩).1, (hI.htop_eq ⟨u, hu_lt⟩).2,
      encodeBagRow_take_card (hW _), encodeBagRow_take_card (hW _), encodeBagRow_take_card (hW _)]
    exact sortedUnion3_eq_finset_union
  have hbagZ_card : bagZSet.card ≤ B3 := by
    calc bagZSet.card ≤ (Dbin.bag ⟨p, hp_lt⟩ ∪ Dbin.bag (bot p)).card + (Dbin.bag ⟨u, hu_lt⟩).card := Finset.card_union_le _ _
      _ ≤ (Dbin.bag ⟨p, hp_lt⟩).card + (Dbin.bag (bot p)).card + (Dbin.bag ⟨u, hu_lt⟩).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B0 + B0 + B0 := by have := hW ⟨p, hp_lt⟩; have := hW (bot p); have := hW ⟨u, hu_lt⟩; wr_omega
      _ = B3 := by wr_omega
  have hOk' : RcPassStateOk m capOut B0 st' := by
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    refine ⟨hTree'.lenP, hTree'.lenL, hTree'.lenR, by simp [st', res, rcApplyRakeOneModel, hon_l],
      hbbl_l, hbbag_l, by simp [st', res, rcApplyRakeOneModel, hop_l],
      by simp [st', res, rcApplyRakeOneModel, hol_l],
      by simp [st', res, rcApplyRakeOneModel, hor_l],
      by simp [st', res, rcApplyRakeOneModel, hobl_l],
      ?_, by dsimp only [st']; wr_omega, ?_, hbot_ok⟩
    · dsimp only [st', res, rcApplyRakeOneModel]
      rw [hbagZ_eq]; exact flatSetRow_length hobag_l hrow_len hz_lt_cap
    · intro x hx
      dsimp only [st', res, rcApplyRakeOneModel]
      by_cases hxp : x = p
      · subst hxp; rw [getD_set_eq_inv (by wr_omega)]; exact hz_lt_cap
      · rw [getD_set_ne_inv (Ne.symm hxp)]; exact hon_lt x hx
  -- Cov identity for `p`!
  have hcovP_eq : rcClusterCov Dbin st'.cLeft st'.cRight ⟨p, hp_lt⟩ =
      rcClusterCov Dbin st.cLeft st.cRight ⟨p, hp_lt⟩ ∪ rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩ := by
    ext x
    simp only [mem_rcClusterCov_iff, Finset.mem_union]
    have hcovU_simp : (Dbin.tree.Ancestor ⟨u, hu_lt⟩ x ∧
        (∀ h : st.cLeft.getD u m < m, ¬ Dbin.tree.Ancestor ⟨st.cLeft.getD u m, h⟩ x) ∧
        (∀ h : st.cRight.getD u m < m, ¬ Dbin.tree.Ancestor ⟨st.cRight.getD u m, h⟩ x)) ↔
        Dbin.tree.Ancestor ⟨u, hu_lt⟩ x := by
      rw [hleaf_u.1, hleaf_u.2]; simp
    rw [hcovU_simp, hcl_p, hcr_p]
    have hanc_p_u : Dbin.tree.Ancestor ⟨p, hp_lt⟩ (bot p) := (mem_rcClusterCov_iff.mp hbotP_cov).1
    constructor
    · rintro ⟨hpx, hnl, hnr⟩
      by_cases hux : Dbin.tree.Ancestor ⟨u, hu_lt⟩ x
      · exact Or.inr hux
      · left; refine ⟨hpx, ?_, ?_⟩
        · intro hl
          by_cases hlu : st.cLeft.getD p m = u
          · have heq : (⟨st.cLeft.getD p m, hl⟩ : Fin m) = ⟨u, hu_lt⟩ := Fin.ext hlu
            rw [heq]; exact hux
          · have hl' : (if st.cLeft.getD p m = u then m else st.cLeft.getD p m) < m := by rw [if_neg hlu]; exact hl
            have heq : (⟨st.cLeft.getD p m, hl⟩ : Fin m) = ⟨if st.cLeft.getD p m = u then m else st.cLeft.getD p m, hl'⟩ :=
              Fin.ext (if_neg hlu).symm
            rw [heq]; exact hnl hl'
        · intro hr
          by_cases hru : st.cRight.getD p m = u
          · have heq : (⟨st.cRight.getD p m, hr⟩ : Fin m) = ⟨u, hu_lt⟩ := Fin.ext hru
            rw [heq]; exact hux
          · have hr' : (if st.cRight.getD p m = u then m else st.cRight.getD p m) < m := by rw [if_neg hru]; exact hr
            have heq : (⟨st.cRight.getD p m, hr⟩ : Fin m) = ⟨if st.cRight.getD p m = u then m else st.cRight.getD p m, hr'⟩ :=
              Fin.ext (if_neg hru).symm
            rw [heq]; exact hnr hr'
    · rintro (⟨hpx, hnl, hnr⟩ | hux)
      · refine ⟨hpx, ?_, ?_⟩
        · intro hl
          by_cases h1 : st.cLeft.getD p m = u
          · rw [if_pos h1] at hl; wr_omega
          · have hl' : st.cLeft.getD p m < m := by rwa [if_neg h1] at hl
            have heq : (⟨if st.cLeft.getD p m = u then m else st.cLeft.getD p m, hl⟩ : Fin m) =
                ⟨st.cLeft.getD p m, hl'⟩ := Fin.ext (if_neg h1)
            rw [heq]; exact hnl hl'
        · intro hr
          by_cases h1 : st.cRight.getD p m = u
          · rw [if_pos h1] at hr; wr_omega
          · have hr' : st.cRight.getD p m < m := by rwa [if_neg h1] at hr
            have heq : (⟨if st.cRight.getD p m = u then m else st.cRight.getD p m, hr⟩ : Fin m) =
                ⟨st.cRight.getD p m, hr'⟩ := Fin.ext (if_neg h1)
            rw [heq]; exact hnr hr'
      · refine ⟨ancestor_of_parent_chain hanc_p_u hDpar_u hux, ?_, ?_⟩
        · intro hl
          by_cases h1 : st.cLeft.getD p m = u
          · rw [if_pos h1] at hl; wr_omega
          · have hl' : st.cLeft.getD p m < m := by rwa [if_neg h1] at hl
            have heq : (⟨if st.cLeft.getD p m = u then m else st.cLeft.getD p m, hl⟩ : Fin m) =
                ⟨st.cLeft.getD p m, hl'⟩ := Fin.ext (if_neg h1)
            rw [heq]; intro hax
            have hne_ch : (⟨u, hu_lt⟩ : Fin m) ≠ ⟨st.cLeft.getD p m, hl'⟩ := fun h => h1 (congrArg Fin.val h).symm
            exact disjoint_ancestors_of_same_parent hDpar_u (hparLP hl') hne_ch hux hax
        · intro hr
          by_cases h1 : st.cRight.getD p m = u
          · rw [if_pos h1] at hr; wr_omega
          · have hr' : st.cRight.getD p m < m := by rwa [if_neg h1] at hr
            have heq : (⟨if st.cRight.getD p m = u then m else st.cRight.getD p m, hr⟩ : Fin m) =
                ⟨st.cRight.getD p m, hr'⟩ := Fin.ext (if_neg h1)
            rw [heq]; intro hax
            have hne_ch : (⟨u, hu_lt⟩ : Fin m) ≠ ⟨st.cRight.getD p m, hr'⟩ := fun h => h1 (congrArg Fin.val h).symm
            exact disjoint_ancestors_of_same_parent hDpar_u (hparRP hr') hne_ch hux hax
  -- Apply `rc_rake_btree_correct`!
  have hno_u : ∀ x ∈ rcClusterCov Dbin st.cLeft st.cRight ⟨p, hp_lt⟩, ¬ Dbin.tree.Ancestor ⟨u, hu_lt⟩ x := by
    intro x hx
    obtain ⟨_, hnl, hnr⟩ := mem_rcClusterCov_iff.mp hx
    rcases hch_u with hl | hr
    · have hlt : st.cLeft.getD p m < m := by rw [hl]; exact hu_lt
      have heq : (⟨u, hu_lt⟩ : Fin m) = ⟨st.cLeft.getD p m, hlt⟩ := Fin.ext hl.symm
      rw [heq]; exact hnl hlt
    · have hlt : st.cRight.getD p m < m := by rw [hr]; exact hu_lt
      have heq : (⟨u, hu_lt⟩ : Fin m) = ⟨st.cRight.getD p m, hlt⟩ := Fin.ext hr.symm
      rw [heq]; exact hnr hlt
  have hsub_u_cov : ∀ x ∈ rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩, Dbin.tree.Ancestor ⟨u, hu_lt⟩ x :=
    fun x hx => (mem_rcClusterCov_iff.mp hx).1
  have hdisj_cov : Disjoint (rcClusterCov Dbin st.cLeft st.cRight ⟨p, hp_lt⟩)
      (rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩) :=
    Finset.disjoint_left.mpr fun x hxp hxu => hno_u x hxp (hsub_u_cov x hxu)
  have hbt_rk := rc_rake_btree_correct hD hW hdisj_cov hDpar_u hsub_u_cov hno_u
    hconnP hconnU hverP hverU hrtP (Finset.subset_union_left.trans hrtU) hallP hallU
  -- Assemble `FlatOutSubtree` for all surviving clusters!
  let outNs' : ℕ → Finset ℕ := fun c => if c = p then insert z (outNs p ∪ outNs u) else outNs c
  let bt' : ℕ → BTree := fun c => if c = p then BTree.binary bagZSet (bt p) (bt u) else bt c
  have hpres_sub : ∀ c (hc : c ∈ actSet),
      FlatOutSubtree st'.out capOut B3 (z + 1) (st.outNode.getD c 0) (outNs c) (bt c) := by
    intro c hc
    have hsubC := (hcl_all c hc).2.2.2.2.2.1
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    have hnp_mem : st.outNode.getD p 0 ∈ outNs p := hsubP.root_mem
    have hnu_mem : st.outNode.getD u 0 ∈ outNs u := hsubU.root_mem
    refine hsubC.preserve_append (by wr_omega) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have hylt : y < z := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_ne_inv (by wr_omega)
    · intro y hy
      have hylt : y < z := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyRakeOneModel]; rw [hbagZ_eq]
      exact flatRow_flatSetRow_ne hobag_l hrow_len hz_lt_cap (lt_trans hylt hz_lt_cap) (by wr_omega)
    · intro y hy
      have hylt : y < z := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_ne_inv (by wr_omega)
    · intro y hy
      have hylt : y < z := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_ne_inv (by wr_omega)
    · intro y hy hy_ne
      have hylt : y < z := hsubC.nodes_lt y hy
      have hy_ne_np : y ≠ st.outNode.getD p 0 := by
        intro heq; subst heq
        by_cases hcp : c = p
        · exact hy_ne (by rw [hcp])
        · exact Finset.disjoint_left.mp (hdisj_ns c hc p hp_a hcp) hy hnp_mem
      have hy_ne_nu : y ≠ st.outNode.getD u 0 := by
        intro heq; subst heq
        by_cases hcu : c = u
        · exact hy_ne (by rw [hcu])
        · exact Finset.disjoint_left.mp (hdisj_ns c hc u hu_a hcu) hy hnu_mem
      dsimp only [st', res, rcApplyRakeOneModel]
      rw [getD_set_ne_inv hy_ne_nu.symm, getD_set_ne_inv hy_ne_np.symm, getD_set_ne_inv (by wr_omega)]
  have hsubP' : FlatOutSubtree st'.out capOut B3 (z + 1) z (insert z (outNs p ∪ outNs u))
      (BTree.binary bagZSet (bt p) (bt u)) := by
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    have hnp_ne_nu : st.outNode.getD p 0 ≠ st.outNode.getD u 0 := fun h =>
      Finset.disjoint_left.mp (hdisj_ns p hp_a u hu_a hpu) hsubP.root_mem (h ▸ hsubU.root_mem)
    refine .binary (Nat.lt_succ_self z) hbagZ_card ?_ ?_ ?_ ?_ ?_ ?_
      (hdisj_ns p hp_a u hu_a hpu)
      (fun h => Nat.lt_irrefl z (hsubP.nodes_lt z h))
      (fun h => Nat.lt_irrefl z (hsubU.nodes_lt z h))
      (hpres_sub p hp_a) (hpres_sub u hu_a)
    · dsimp only [st', res, rcApplyRakeOneModel]; rw [hbagZ_eq, getD_set_eq_inv (by wr_omega), Finset.length_sort]
    · dsimp only [st', res, rcApplyRakeOneModel]; rw [hbagZ_eq, flatRow_flatSetRow_self hobag_l hrow_len hz_lt_cap]
      exact encodeBagRow_eq_of_sort
    · dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_eq_inv (by wr_omega)
    · dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_eq_inv (by wr_omega)
    · dsimp only [st', res, rcApplyRakeOneModel]
      rw [getD_set_ne_inv hnp_ne_nu.symm, getD_set_eq_inv (by rw [List.length_set, hop_l]; exact hon_lt p hp_lt)]
    · dsimp only [st', res, rcApplyRakeOneModel]
      exact getD_set_eq_inv (by rw [List.length_set, List.length_set, hop_l]; exact hon_lt u hu_lt)
  refine ⟨hI.hm_pos, hI.hcap, hI.htop_bl_len, hI.htop_bag_len, hI.htop_eq, hTree', hOk',
    by dsimp only [st']; have := hI.hnext; wr_omega,
    ⟨Finset.mem_erase.mpr ⟨hroot_ne_u, hI.hroot_eq.1⟩, hI.hroot_eq.2⟩,
    ⟨bot, outNs', bt', ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    have hca := Finset.mem_of_mem_erase hc
    have hc_lt : c < m := hTree'.sub_m c hc
    by_cases hcp : c = p
    · subst c
      have hon_p : st'.outNode.getD p 0 = z := by
        dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_eq_inv (by wr_omega)
      refine ⟨by rw [hcovP_eq]; exact Finset.mem_union_left _ hbotP_cov, hblP, hbagP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hl
        have hl1 : (if st.cLeft.getD p m = u then m else st.cLeft.getD p m) < m := by rwa [hcl_p] at hl
        by_cases h1 : st.cLeft.getD p m = u
        · rw [if_pos h1] at hl1; wr_omega
        · have hl2 : st.cLeft.getD p m < m := by rwa [if_neg h1] at hl1
          have heq : (⟨st'.cLeft.getD p m, hl⟩ : Fin m) = ⟨st.cLeft.getD p m, hl2⟩ :=
            Fin.ext (by change st'.cLeft.getD p m = st.cLeft.getD p m; rw [hcl_p, if_neg h1])
          rw [heq]; exact hparLP hl2
      · intro hr
        have hr1 : (if st.cRight.getD p m = u then m else st.cRight.getD p m) < m := by rwa [hcr_p] at hr
        by_cases h1 : st.cRight.getD p m = u
        · rw [if_pos h1] at hr1; wr_omega
        · have hr2 : st.cRight.getD p m < m := by rwa [if_neg h1] at hr1
          have heq : (⟨st'.cRight.getD p m, hr⟩ : Fin m) = ⟨st.cRight.getD p m, hr2⟩ :=
            Fin.ext (by change st'.cRight.getD p m = st.cRight.getD p m; rw [hcr_p, if_neg h1])
          rw [heq]; exact hparRP hr2
      · simp only [outNs', bt', ↓reduceIte, hon_p]; exact hsubP'
      · simp only [bt', ↓reduceIte]; exact hbt_rk.1
      · simp only [bt', ↓reduceIte]; rw [hcovP_eq]; exact hbt_rk.2.1
      · simp only [bt', ↓reduceIte]; exact hbt_rk.2.2.1
      · simp only [bt', ↓reduceIte]; exact hbt_rk.2.2.2.1
      · intro x hx
        simp only [bt', ↓reduceIte]
        rw [hcovP_eq, Finset.mem_union] at hx
        rcases hx with hxP | hxU
        · exact btree_existsBag_left (hexP x hxP)
        · exact btree_existsBag_right (hexU x hxU)
      · simp only [bt', ↓reduceIte]; rw [hbt_rk.2.2.2.2]; wr_omega
    · have hC := hcl_all c hca
      rcases hC with ⟨hbotC, hblC, hbagC, hparLC, hparRC, _, hconnC, hverC, hrtC, hallC, hexC, hhC⟩
      have hcovC_eq : rcClusterCov Dbin st'.cLeft st'.cRight ⟨c, hc_lt⟩ =
          rcClusterCov Dbin st.cLeft st.cRight ⟨c, hc_lt⟩ := by
        ext x; simp only [mem_rcClusterCov_iff, hcl_eq_ne c hcp, hcr_eq_ne c hcp]
      have hon_c : st'.outNode.getD c 0 = st.outNode.getD c 0 := by
        dsimp only [st', res, rcApplyRakeOneModel]; exact getD_set_ne_inv (Ne.symm hcp)
      refine ⟨by rw [hcovC_eq]; exact hbotC, hblC, hbagC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hl; have hl' : st.cLeft.getD c m < m := by rwa [hcl_eq_ne c hcp] at hl
        have heq : (⟨st'.cLeft.getD c m, hl⟩ : Fin m) = ⟨st.cLeft.getD c m, hl'⟩ := Fin.ext (hcl_eq_ne c hcp)
        rw [heq]; exact hparLC hl'
      · intro hr; have hr' : st.cRight.getD c m < m := by rwa [hcr_eq_ne c hcp] at hr
        have heq : (⟨st'.cRight.getD c m, hr⟩ : Fin m) = ⟨st.cRight.getD c m, hr'⟩ := Fin.ext (hcr_eq_ne c hcp)
        rw [heq]; exact hparRC hr'
      · simp only [outNs', bt', hcp, ↓reduceIte, hon_c]; exact hpres_sub c hca
      · simp only [bt', hcp, ↓reduceIte]; exact hconnC
      · simp only [bt', hcp, ↓reduceIte, hcovC_eq]; exact hverC
      · simp only [bt', hcp, ↓reduceIte]; exact hrtC
      · simp only [bt', hcp, ↓reduceIte]; exact hallC
      · intro x hx; simp only [bt', hcp, ↓reduceIte]; rw [hcovC_eq] at hx; exact hexC x hx
      · simp only [bt', hcp, ↓reduceIte]; exact hhC
  · intro c1 hc1 c2 hc2 hne
    have h1a := Finset.mem_of_mem_erase hc1
    have h2a := Finset.mem_of_mem_erase hc2
    have h1u : c1 ≠ u := (Finset.mem_erase.mp hc1).1
    have h2u : c2 ≠ u := (Finset.mem_erase.mp hc2).1
    dsimp only [outNs']
    by_cases h1p : c1 = p <;> by_cases h2p : c2 = p
    · exact absurd (h1p.trans h2p.symm) hne
    · rw [if_pos h1p, if_neg h2p]
      rw [Finset.disjoint_insert_left, Finset.disjoint_union_left]
      exact ⟨fun h => Nat.lt_irrefl z ((hcl_all c2 h2a).2.2.2.2.2.1.nodes_lt z h),
        hdisj_ns p hp_a c2 h2a (h1p ▸ hne), hdisj_ns u hu_a c2 h2a h2u.symm⟩
    · rw [if_neg h1p, if_pos h2p]
      rw [Finset.disjoint_insert_right, Finset.disjoint_union_right]
      exact ⟨fun h => Nat.lt_irrefl z ((hcl_all c1 h1a).2.2.2.2.2.1.nodes_lt z h),
        hdisj_ns c1 h1a p hp_a (h2p ▸ hne), hdisj_ns c1 h1a u hu_a h1u⟩
    · rw [if_neg h1p, if_neg h2p]
      exact hdisj_ns c1 h1a c2 h2a hne
  · ext y
    dsimp only [st']
    simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
    rw [← Finset.mem_range, ← hbi_ns, Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hy⟩
      have hca := Finset.mem_of_mem_erase hc
      dsimp only [outNs'] at hy
      split_ifs at hy with hcp
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inr rfl
        · left; rcases Finset.mem_union.mp hy' with h1 | h2
          · exact ⟨p, hp_a, h1⟩
          · exact ⟨u, hu_a, h2⟩
      · exact Or.inl ⟨c, hca, hy⟩
    · rintro (⟨c, hc, hy⟩ | rfl)
      · by_cases hcu : c = u
        · subst hcu
          refine ⟨p, Finset.mem_erase.mpr ⟨hpu, hp_a⟩, ?_⟩
          simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)
        · by_cases hcp : c = p
          · subst c
            refine ⟨p, Finset.mem_erase.mpr ⟨hpu, hp_a⟩, ?_⟩
            simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
          · refine ⟨c, Finset.mem_erase.mpr ⟨hcu, hc⟩, ?_⟩
            simp only [outNs', hcp, ↓reduceIte]; exact hy
      · refine ⟨p, Finset.mem_erase.mpr ⟨hpu, hp_a⟩, ?_⟩
        simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_self _ _
  · have hp_er : p ∈ actSet.erase u := Finset.mem_erase.mpr ⟨hpu, hp_a⟩
    have hsum_new : ∑ c ∈ actSet.erase u, btreeHeightSum (bt' c) =
        (BTree.binary bagZSet (bt p) (bt u)).height + ∑ c ∈ actSet, btreeHeightSum (bt c) := by
      rw [← Finset.add_sum_erase _ _ hp_er]
      have hrest : ∑ c ∈ (actSet.erase u).erase p, btreeHeightSum (bt' c) =
          ∑ c ∈ (actSet.erase u).erase p, btreeHeightSum (bt c) :=
        Finset.sum_congr rfl fun c hc => by
          have hcp : c ≠ p := (Finset.mem_erase.mp hc).1
          simp only [bt', hcp, ↓reduceIte]
      rw [hrest]
      have hsplit : ∑ c ∈ actSet, btreeHeightSum (bt c) =
          btreeHeightSum (bt u) + (btreeHeightSum (bt p) +
            ∑ c ∈ (actSet.erase u).erase p, btreeHeightSum (bt c)) := by
        rw [← Finset.add_sum_erase _ _ hu_a, ← Finset.add_sum_erase _ _ hp_er]
      simp only [bt', ↓reduceIte, btreeHeightSum]
      wr_omega
    rw [hsum_new, hbt_rk.2.2.2.2]
    wr_omega

end ClusterCoreInv

end MinorDecomp.Dyn
