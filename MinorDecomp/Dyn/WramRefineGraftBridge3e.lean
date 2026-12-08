module

public import MinorDecomp.Dyn.WramRefineGraftBridge3d

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b Pure Semantic Bridge (Part 2): Bucket Trees & Spine Join (`WramRefineGraftBridge3e`)

Proves `refGraftBuildBucketTreesModel_realizes` (realizing all `nNE` nonempty bucket heap trees
in `bRoots[0..nNE)`) and `refGraftJoinSpineModel_realizes` (realizing `refGraftJoinSpine`
over `bRoots[0..nNE)` with fresh spine nodes `Finset.Ico spineBase (spineBase + (nNE - 1))`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Section 3: `refGraftBuildBucketTreesModel` Realization -/

section RefGraftBucketTreesBridge

/-- Exact realization of all nonempty bucket trees built by `refGraftBuildBucketTreesModel`. -/
lemma refGraftBuildBucketTreesModel_realizes {localCap nB nf0 : ℕ}
    {bCount bOff bItems bRoots0 par0 left0 right0 : List ℕ}
    (hbrL : nB ≤ bRoots0.length)
    (hpL : par0.length = localCap) (hlL : left0.length = localCap) (hrL : right0.length = localCap)
    (hsum_fit : nf0 + (((List.range nB).map fun j => bCount.getD j 0).sum - 1) ≤ localCap)
    (hslice_ok : ∀ b < nB, bOff.getD b 0 + bCount.getD b 0 ≤ bItems.length)
    (hitems_lt : ∀ b < nB, ∀ x ∈ (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0), x < localCap)
    (hitems_nd : ∀ b < nB, ((bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)).Nodup)
    (hitems_disj_b : ∀ b1 < nB, ∀ b2 < nB, b1 ≠ b2 →
      ∀ x ∈ (bItems.drop (bOff.getD b1 0)).take (bCount.getD b1 0),
        x ∉ (bItems.drop (bOff.getD b2 0)).take (bCount.getD b2 0))
    (hitems_disj_int : ∀ b < nB, ∀ x ∈ (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0),
      ¬ (nf0 ≤ x ∧ x < nf0 + (((List.range nB).map fun j => bCount.getD j 0).sum - 1))) :
    ∀ m ≤ nB,
      let st := refGraftBuildBucketTreesModel localCap bCount bOff bItems m
        (0, nf0, bRoots0, par0, left0, right0)
      let trees : List (LTree ℕ) := (List.range m).filterMap fun b =>
        let ls := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
        if h : ls = [] then none else some (refGraftHeapLTree ls h)
      st.1 = trees.length ∧
      (∃ (intsList : List (Finset ℕ)) (hL : intsList.length = trees.length),
        (∀ j (hj : j < trees.length),
          RefGraftLTreeFlat localCap st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2
            (trees[j]'hj) (st.2.2.1.getD j 0) localCap (intsList[j]'(hL.symm ▸ hj))) ∧
        (∀ j1 (h1 : j1 < trees.length), ∀ j2 (h2 : j2 < trees.length), j1 ≠ j2 →
          Disjoint (intsList[j1]'(hL.symm ▸ h1)) (intsList[j2]'(hL.symm ▸ h2))) ∧
        (∀ j (hj : j < trees.length), ∀ u ∈ intsList[j]'(hL.symm ▸ hj), nf0 ≤ u ∧ u < st.2.1) ∧
        (∀ u, nf0 ≤ u ∧ u < st.2.1 → ∃ (j : ℕ) (hj : j < trees.length), u ∈ intsList[j]'(hL.symm ▸ hj))) ∧
      (∀ u < localCap,
        (∀ b < m, u ∉ (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)) →
        ¬ (nf0 ≤ u ∧ u < st.2.1) →
        st.2.2.2.1.getD u localCap = par0.getD u localCap) ∧
      (∀ u < localCap, ¬ (nf0 ≤ u ∧ u < st.2.1) →
        st.2.2.2.2.1.getD u localCap = left0.getD u localCap ∧
        st.2.2.2.2.2.getD u localCap = right0.getD u localCap) := by
  have hsum_mono : ∀ {a b : ℕ}, a ≤ b →
      ((List.range a).map fun j => bCount.getD j 0).sum ≤
      ((List.range b).map fun j => bCount.getD j 0).sum := by
    intro a b hab; induction b with
    | zero =>
      have ha0 : a = 0 := by wr_omega
      subst ha0; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · rw [List.range_succ, List.map_append, List.sum_append]; have := ih (by wr_omega); wr_omega
  intro m; induction m with
  | zero =>
    intro _
    dsimp only [refGraftBuildBucketTreesModel, List.range_zero, List.filterMap_nil]
    refine ⟨rfl, ⟨[], rfl, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by wr_omega⟩,
      fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < nB := by wr_omega
    have hprops := refGraftBuildBucketTreesModel_props localCap bCount bOff bItems nf0 bRoots0 par0 left0 right0 m
    obtain ⟨hnNE_eq, ⟨intsL, hintsL_len, hflat, hdisj_i, hint_sub, hint_cov⟩, hpar_unt, hlr_unt⟩ := ih (by wr_omega)
    wr_set st := refGraftBuildBucketTreesModel localCap bCount bOff bItems m
      (0, nf0, bRoots0, par0, left0, right0)
    wr_set treesPrev := (List.range m).filterMap fun b =>
      let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
      if h : l = [] then none else some (refGraftHeapLTree l h)
    let ls := (bItems.drop (bOff.getD m 0)).take (bCount.getD m 0)
    have hls_len : ls.length = bCount.getD m 0 := by
      dsimp only [ls]; rw [List.length_take, List.length_drop]
      have := hslice_ok m hm_lt; wr_omega
    have hsum_m1 : ((List.range (m + 1)).map fun j => bCount.getD j 0).sum ≤
        ((List.range nB).map fun j => bCount.getD j 0).sum := hsum_mono hm
    have hsum_split : ((List.range (m + 1)).map fun j => bCount.getD j 0).sum =
        ((List.range m).map fun j => bCount.getD j 0).sum + bCount.getD m 0 := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    have htrees_step : ((List.range (m + 1)).filterMap fun b =>
        let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
        if h : l = [] then none else some (refGraftHeapLTree l h)) =
        treesPrev ++ (if h : ls = [] then [] else [refGraftHeapLTree ls h]) := by
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      dsimp only [treesPrev, ls]
      split_ifs <;> rfl
    by_cases hcnt : 0 < bCount.getD m 0
    · have hls_ne : ls ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      let res := refGraftLtBalRes ls st.2.1 localCap st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2
      have hstep : refGraftBuildBucketTreesModel localCap bCount bOff bItems (m + 1)
          (0, nf0, bRoots0, par0, left0, right0) =
          (st.1 + 1, st.2.1 + (bCount.getD m 0 - 1), st.2.2.1.set st.1 res.1,
            res.2.1, res.2.2.1, res.2.2.2) := by
        show (if 0 < bCount.getD m 0 then _ else _) = _
        rw [ite_eq_left_iff.mpr fun h => absurd hcnt h]
      dsimp only
      rw [hstep]
      dsimp only
      have htrees_eq : ((List.range (m + 1)).filterMap fun b =>
          let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
          if h : l = [] then none else some (refGraftHeapLTree l h)) =
          treesPrev ++ [refGraftHeapLTree ls hls_ne] := by
        rw [htrees_step, dite_eq_right hls_ne]
      have hnf_le : st.2.1 + (ls.length - 1) ≤ nf0 + (((List.range nB).map fun j => bCount.getD j 0).sum - 1) := by
        have := hprops.2.1; have := hprops.2.2.1; wr_omega
      have hcap_m : st.2.1 + (ls.length - 1) ≤ localCap := le_trans hnf_le hsum_fit
      have hdisj_m : ∀ x ∈ ls, ¬ (st.2.1 ≤ x ∧ x < st.2.1 + (ls.length - 1)) := fun x hx h =>
        hitems_disj_int m hm_lt x hx ⟨le_trans hprops.2.2.1 h.1, lt_of_lt_of_le h.2 hnf_le⟩
      have hbal := refGraftLtBalRes_realizes hls_ne (hitems_nd m hm_lt) (hitems_lt m hm_lt)
        hdisj_m hcap_m (hprops.2.2.2.2.1.trans hpL) (hprops.2.2.2.2.2.1.trans hlL) (hprops.2.2.2.2.2.2.trans hrL)
      have hbr_len : st.2.2.1.length = bRoots0.length := hprops.2.2.2.1
      have hst1_lt : st.1 < bRoots0.length := lt_of_le_of_lt hprops.1 (lt_of_lt_of_le hm_lt hbrL)
      have hleaves_prev : ∀ j (hj : j < treesPrev.length), ∀ x ∈ (treesPrev[j]'hj).leaves,
          ∃ b < m, x ∈ (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0) := by
        intro j hj x hx
        have hmem : treesPrev[j]'hj ∈ treesPrev := List.getElem_mem hj
        rw [List.mem_filterMap] at hmem
        obtain ⟨b, hb_r, hb_eq⟩ := hmem
        have hb_lt : b < m := List.mem_range.mp hb_r
        dsimp only at hb_eq
        split_ifs at hb_eq with hne_b
        injection hb_eq with ht_eq
        rw [← ht_eq] at hx
        exact ⟨b, hb_lt, (refGraftHeapLTree_leaves_perm _ hne_b).mem_iff.mp hx⟩
      refine ⟨by rw [htrees_eq]; simp [hnNE_eq], ?_, ?_, ?_⟩
      · refine ⟨intsL ++ [Finset.Ico st.2.1 (st.2.1 + (bCount.getD m 0 - 1))],
          by rw [htrees_eq]; simp [hintsL_len], ?_, ?_, ?_, ?_⟩
        · intro j hj
          have hj' : j < (treesPrev ++ [refGraftHeapLTree ls hls_ne]).length := by rw [← htrees_eq]; exact hj
          have hget_t : ((List.range (m + 1)).filterMap fun b =>
              let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
              if h : l = [] then none else some (refGraftHeapLTree l h))[j]'hj =
              (treesPrev ++ [refGraftHeapLTree ls hls_ne])[j]'hj' := by
            congr 1
          rw [hget_t]
          by_cases hjp : j < treesPrev.length
          · have hbr_j : (st.2.2.1.set st.1 res.1).getD j 0 = st.2.2.1.getD j 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hbr_len]; wr_omega),
                List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hbr_len]; wr_omega)]
            rw [List.getElem_append_left hjp, List.getElem_append_left (by wr_omega), hbr_j]
            refine (hflat j hjp).frame (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
            · rcases hu with huI | huL
              · have hu_rng := hint_sub j hjp u huI
                have hu_lt : u < localCap := lt_of_lt_of_le hu_rng.2 (by wr_omega)
                have hu_not_ls : u ∉ ls := fun hm' =>
                  hitems_disj_int m hm_lt u hm' ⟨hu_rng.1, lt_of_lt_of_le hu_rng.2 (by wr_omega)⟩
                exact hbal.2.1 u hu_lt hu_not_ls (fun h => by wr_omega)
              · obtain ⟨b, hb_lt, hxb⟩ := hleaves_prev j hjp u huL
                have hu_lt : u < localCap := hitems_lt b (by wr_omega) u hxb
                have hu_not_ls : u ∉ ls := fun hm' => hitems_disj_b b (by wr_omega) m hm_lt (by wr_omega) u hxb hm'
                have hu_not_int : ¬ (st.2.1 ≤ u ∧ u < st.2.1 + (ls.length - 1)) := fun h =>
                  hitems_disj_int b (by wr_omega) u hxb ⟨le_trans hprops.2.2.1 h.1, lt_of_lt_of_le h.2 hnf_le⟩
                exact hbal.2.1 u hu_lt hu_not_ls hu_not_int
            · have hu_rng := hint_sub j hjp u hu
              exact (hbal.2.2 u (lt_of_lt_of_le hu_rng.2 (by wr_omega)) (fun h => by wr_omega)).1
            · have hu_rng := hint_sub j hjp u hu
              exact (hbal.2.2 u (lt_of_lt_of_le hu_rng.2 (by wr_omega)) (fun h => by wr_omega)).2
          · have hj_eq : j = treesPrev.length := by simp at hj'; wr_omega
            subst hj_eq
            have hbr_j : (st.2.2.1.set st.1 res.1).getD treesPrev.length 0 = res.1 := by
              rw [← hnNE_eq, List.getD_eq_getElem _ _ (by rw [List.length_set, hbr_len]; exact hst1_lt),
                List.getElem_set_self]
            rw [List.getElem_append_right le_rfl, List.getElem_append_right (by wr_omega), hbr_j]
            have hsub0 : treesPrev.length - intsL.length = 0 := by wr_omega
            simp only [hsub0, Nat.sub_self, List.getElem_cons_zero, ← hls_len]
            exact hbal.1
        · intro j1 h1 j2 h2 hne12
          have h1' : j1 < treesPrev.length + 1 := by rw [htrees_eq] at h1; simp at h1; wr_omega
          have h2' : j2 < treesPrev.length + 1 := by rw [htrees_eq] at h2; simp at h2; wr_omega
          by_cases h1p : j1 < treesPrev.length <;> by_cases h2p : j2 < treesPrev.length
          · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
            exact hdisj_i j1 h1p j2 h2p hne12
          · rw [List.getElem_append_left (by wr_omega), List.getElem_append_right (by wr_omega)]
            have hj2 : j2 - intsL.length = 0 := by wr_omega
            simp only [hj2, List.getElem_cons_zero]
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            have := hint_sub j1 h1p u hu1; have := Finset.mem_Ico.mp hu2; wr_omega
          · rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega)]
            have hj1 : j1 - intsL.length = 0 := by wr_omega
            simp only [hj1, List.getElem_cons_zero]
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            have := hint_sub j2 h2p u hu2; have := Finset.mem_Ico.mp hu1; wr_omega
          · wr_omega
        · intro j hj u hu
          have hj' : j < treesPrev.length + 1 := by rw [htrees_eq] at hj; simp at hj; wr_omega
          by_cases hjp : j < treesPrev.length
          · rw [List.getElem_append_left (by wr_omega)] at hu
            have := hint_sub j hjp u hu; wr_omega
          · rw [List.getElem_append_right (by wr_omega)] at hu
            have hj0 : j - intsL.length = 0 := by wr_omega
            simp only [hj0, List.getElem_cons_zero, Finset.mem_Ico] at hu
            exact ⟨le_trans hprops.2.2.1 hu.1, hu.2⟩
        · intro u hu
          by_cases hlt_nf : u < st.2.1
          · obtain ⟨j, hj, huj⟩ := hint_cov u ⟨hu.1, hlt_nf⟩
            refine ⟨j, by rw [htrees_eq]; simp; wr_omega, ?_⟩
            rw [List.getElem_append_left (by wr_omega)]; exact huj
          · refine ⟨treesPrev.length, by rw [htrees_eq]; simp, ?_⟩
            rw [List.getElem_append_right (by wr_omega)]
            have hsub0 : treesPrev.length - intsL.length = 0 := by wr_omega
            simp only [hsub0, List.getElem_cons_zero, Finset.mem_Ico]
            wr_omega
      · intro u hu huL huB
        have hnot_m : u ∉ ls := huL m (Nat.lt_succ_self m)
        have hnot_new : ¬ (st.2.1 ≤ u ∧ u < st.2.1 + (ls.length - 1)) := fun h =>
          huB ⟨le_trans hprops.2.2.1 h.1, by rw [← hls_len]; exact h.2⟩
        rw [hbal.2.1 u hu hnot_m hnot_new]
        exact hpar_unt u hu (fun b hb => huL b (by wr_omega)) (fun h => huB ⟨h.1, by wr_omega⟩)
      · intro u hu huB
        have hnot_new : ¬ (st.2.1 ≤ u ∧ u < st.2.1 + (ls.length - 1)) := fun h =>
          huB ⟨le_trans hprops.2.2.1 h.1, by rw [← hls_len]; exact h.2⟩
        have h1 := hbal.2.2 u hu hnot_new
        have h2 := hlr_unt u hu (fun h => huB ⟨h.1, by wr_omega⟩)
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · have h0 : bCount.getD m 0 = 0 := by wr_omega
      have hls_nil : ls = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
      have hstep : refGraftBuildBucketTreesModel localCap bCount bOff bItems (m + 1)
          (0, nf0, bRoots0, par0, left0, right0) = st := by
        show (if 0 < bCount.getD m 0 then _ else _) = _
        rw [ite_eq_right_iff.mpr fun h => absurd h hcnt]
      dsimp only
      rw [hstep]
      have htrees_eq : ((List.range (m + 1)).filterMap fun b =>
          let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
          if h : l = [] then none else some (refGraftHeapLTree l h)) = treesPrev := by
        rw [htrees_step, dite_eq_left hls_nil, List.append_nil]
      refine ⟨by rw [htrees_eq]; exact hnNE_eq, ⟨intsL, by rw [htrees_eq]; exact hintsL_len, ?_, ?_, ?_, ?_⟩, ?_, hlr_unt⟩
      · intro j hj
        have hj' : j < treesPrev.length := by rw [htrees_eq] at hj; exact hj
        have hget_t : ((List.range (m + 1)).filterMap fun b =>
            let l := (bItems.drop (bOff.getD b 0)).take (bCount.getD b 0)
            if h : l = [] then none else some (refGraftHeapLTree l h))[j]'hj = treesPrev[j]'hj' := by congr 1
        rw [hget_t]; exact hflat j hj'
      · intro j1 h1 j2 h2 hne12
        exact hdisj_i j1 (by rw [htrees_eq] at h1; exact h1) j2 (by rw [htrees_eq] at h2; exact h2) hne12
      · intro j hj u hu; exact hint_sub j (by rw [htrees_eq] at hj; exact hj) u hu
      · intro u hu; obtain ⟨j, hj, huj⟩ := hint_cov u hu; exact ⟨j, by rw [htrees_eq]; exact hj, huj⟩
      · intro u hu huL huB
        exact hpar_unt u hu (fun b hb => huL b (by wr_omega)) huB

end RefGraftBucketTreesBridge

/-! ## Section 4: `refGraftJoinSpineModel` Realization -/

section RefGraftJoinSpineBridge

/-- Exact `getD` specification of `refGraftJoinSpineStep` after `t ≤ nNE - 1` steps. -/
private lemma refGraftJoinSpineStep_getD {bRoots par0 left0 right0 : List ℕ}
    {spineBase nNE localCap : ℕ}
    (hnNE2 : 2 ≤ nNE)
    (hpL : par0.length = localCap) (hlL : left0.length = localCap) (hrL : right0.length = localCap)
    (hcap : spineBase + (nNE - 1) ≤ localCap)
    (hr_lt : ∀ j < nNE, bRoots.getD j 0 < localCap)
    (hr_nd : ∀ j1 < nNE, ∀ j2 < nNE, j1 ≠ j2 → bRoots.getD j1 0 ≠ bRoots.getD j2 0)
    (hr_disj : ∀ j < nNE, ¬ (spineBase ≤ bRoots.getD j 0 ∧ bRoots.getD j 0 < spineBase + (nNE - 1))) :
    ∀ t ≤ nNE - 1,
      let st := refGraftJoinSpineStep bRoots spineBase nNE t (bRoots.getD (nNE - 1) 0, par0, left0, right0)
      st.2.1.length = localCap ∧ st.2.2.1.length = localCap ∧ st.2.2.2.length = localCap ∧
      (∀ j, nNE - 1 - t ≤ j → j < nNE - 1 →
        let u := spineBase + j
        let rc := if j + 1 = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + (j + 1)
        st.2.2.1.getD u localCap = bRoots.getD j 0 ∧
        st.2.2.2.getD u localCap = rc ∧
        st.2.1.getD (bRoots.getD j 0) localCap = u ∧
        st.2.1.getD rc localCap = u) ∧
      (∀ u < localCap,
        (∀ j, nNE - 1 - t ≤ j → j < nNE - 1 → u ≠ bRoots.getD j 0) →
        (t = 0 ∨ u ≠ bRoots.getD (nNE - 1) 0) →
        ¬ (spineBase + (nNE - t) ≤ u ∧ u < spineBase + (nNE - 1)) →
        st.2.1.getD u localCap = par0.getD u localCap) ∧
      (∀ u < localCap, ¬ (spineBase + (nNE - 1 - t) ≤ u ∧ u < spineBase + (nNE - 1)) →
        st.2.2.1.getD u localCap = left0.getD u localCap ∧
        st.2.2.2.getD u localCap = right0.getD u localCap) := by
  intro t; induction t with
  | zero =>
    intro _
    dsimp only [refGraftJoinSpineStep]
    exact ⟨hpL, hlL, hrL, fun _ h1 h2 => by wr_omega, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ t ih =>
    intro ht
    have hsp := refGraftJoinSpineStep_props bRoots spineBase nNE (bRoots.getD (nNE - 1) 0) par0 left0 right0 t
    obtain ⟨hp, hl, hr, hdone, hpar_unt, hlr_unt⟩ := ih (by wr_omega)
    wr_set st := refGraftJoinSpineStep bRoots spineBase nNE t (bRoots.getD (nNE - 1) 0, par0, left0, right0)
    let j0 := nNE - 2 - t
    let u0 := spineBase + j0
    let lc0 := bRoots.getD j0 0
    have hstep : refGraftJoinSpineStep bRoots spineBase nNE (t + 1) (bRoots.getD (nNE - 1) 0, par0, left0, right0) =
        (u0, (st.2.1.set lc0 u0).set st.1 u0, st.2.2.1.set u0 lc0, st.2.2.2.set u0 st.1) := rfl
    dsimp only
    rw [hstep]
    dsimp only
    have hcur_eq : st.1 = if j0 + 1 = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + (j0 + 1) := by
      by_cases ht0 : t = 0
      · have h1 : j0 + 1 = nNE - 1 := by wr_omega
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; exact hsp.2.2.2.1 ht0
      · have h1 : j0 + 1 ≠ nNE - 1 := by wr_omega
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, hsp.2.2.2.2 (by wr_omega)]
        congr 1; wr_omega
    have hu0_lt : u0 < localCap := by dsimp only [u0, j0]; wr_omega
    have hlc0_lt : lc0 < localCap := hr_lt j0 (by wr_omega)
    have hcur_lt : st.1 < localCap := by
      rw [hcur_eq]; split_ifs
      · exact hr_lt (nNE - 1) (by wr_omega)
      · wr_omega
    have hlc_cur_ne : lc0 ≠ st.1 := by
      rw [hcur_eq]; split_ifs with h1
      · exact hr_nd j0 (by wr_omega) (nNE - 1) (by wr_omega) (by wr_omega)
      · intro heq; exact hr_disj j0 (by wr_omega) (by dsimp only [lc0] at heq; rw [heq]; wr_omega)
    have hp' : ((st.2.1.set lc0 u0).set st.1 u0).length = localCap := by
      rw [List.length_set, List.length_set]; exact hp
    have hl' : (st.2.2.1.set u0 lc0).length = localCap := by rw [List.length_set]; exact hl
    have hr' : (st.2.2.2.set u0 st.1).length = localCap := by rw [List.length_set]; exact hr
    refine ⟨hp', hl', hr', ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hjj0 : j = j0
      · subst hjj0
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hl']; exact hu0_lt), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [hr']; exact hu0_lt), List.getElem_set_self, ← hcur_eq]
        · rw [List.getD_eq_getElem _ _ (by rw [hp']; exact hlc0_lt),
            List.getElem_set_ne hlc_cur_ne.symm, List.getElem_set_self]
        · rw [← hcur_eq, List.getD_eq_getElem _ _ (by rw [hp']; exact hcur_lt), List.getElem_set_self]
      · have hj_prev : nNE - 1 - t ≤ j := by wr_omega
        obtain ⟨h1, h2, h3, h4⟩ := hdone j hj_prev hj2
        have hu_ne : spineBase + j ≠ u0 := by dsimp only [u0, j0]; wr_omega
        have hbj_lt : bRoots.getD j 0 < localCap := hr_lt j (by wr_omega)
        have hbj_ne_lc : bRoots.getD j 0 ≠ lc0 := hr_nd j (by wr_omega) j0 (by wr_omega) (by wr_omega)
        have hbj_ne_cur : bRoots.getD j 0 ≠ st.1 := by
          rw [hcur_eq]; split_ifs
          · exact hr_nd j (by wr_omega) (nNE - 1) (by wr_omega) (by wr_omega)
          · intro heq; exact hr_disj j (by wr_omega) (by rw [heq]; wr_omega)
        let rc := if j + 1 = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + (j + 1)
        have hrc_lt : rc < localCap := by
          dsimp only [rc]
          split_ifs
          · exact hr_lt (nNE - 1) (by wr_omega)
          · wr_omega
        have hrc_ne_lc : rc ≠ lc0 := by
          dsimp only [rc]
          split_ifs
          · exact hr_nd (nNE - 1) (by wr_omega) j0 (by wr_omega) (by wr_omega)
          · intro heq; exact hr_disj j0 (by wr_omega) (by dsimp only [lc0] at heq; rw [← heq]; wr_omega)
        have hrc_ne_cur : rc ≠ st.1 := by
          dsimp only [rc]; rw [hcur_eq]; split_ifs with h1' h2'
          · wr_omega
          · intro heq; exact hr_disj (nNE - 1) (by wr_omega) (by rw [heq]; wr_omega)
          · intro heq; exact hr_disj (nNE - 1) (by wr_omega) (by rw [← heq]; wr_omega)
          · wr_omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hl']; wr_omega), List.getElem_set_ne hu_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hl]; wr_omega)]; exact h1
        · rw [List.getD_eq_getElem _ _ (by rw [hr']; wr_omega), List.getElem_set_ne hu_ne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hr]; wr_omega)]; exact h2
        · rw [List.getD_eq_getElem _ _ (by rw [hp']; exact hbj_lt),
            List.getElem_set_ne hbj_ne_cur.symm, List.getElem_set_ne hbj_ne_lc.symm,
            ← List.getD_eq_getElem _ _ (by rw [hp]; exact hbj_lt)]; exact h3
        · rw [List.getD_eq_getElem _ _ (by rw [hp']; exact hrc_lt),
            List.getElem_set_ne hrc_ne_cur.symm, List.getElem_set_ne hrc_ne_lc.symm,
            ← List.getD_eq_getElem _ _ (by rw [hp]; exact hrc_lt)]; exact h4
    · intro x hx hnot_j hnot_last hnot_sp
      have hne_lc : x ≠ lc0 := hnot_j j0 (by dsimp only [j0]; wr_omega) (by dsimp only [j0]; wr_omega)
      have hne_cur : x ≠ st.1 := by
        rw [hcur_eq]; split_ifs with h1
        · exact hnot_last.resolve_left (Nat.succ_ne_zero t)
        · intro heq; exact hnot_sp ⟨by dsimp only [j0] at heq; wr_omega, by dsimp only [j0] at heq; wr_omega⟩
      rw [List.getD_eq_getElem _ _ (by rw [hp']; exact hx),
        List.getElem_set_ne hne_cur.symm, List.getElem_set_ne hne_lc.symm,
        ← List.getD_eq_getElem _ _ (by rw [hp]; exact hx)]
      refine hpar_unt x hx (fun j hj1 hj2 => hnot_j j (by wr_omega) hj2) ?_ (fun h => hnot_sp ⟨by wr_omega, h.2⟩)
      by_cases ht0 : t = 0
      · left; exact ht0
      · right; exact hnot_last.resolve_left (Nat.succ_ne_zero t)
    · intro x hx hnot_sp
      have hne_u0 : x ≠ u0 := fun heq => hnot_sp ⟨by dsimp only [u0, j0] at heq; wr_omega, by dsimp only [u0, j0] at heq; wr_omega⟩
      have hprev := hlr_unt x hx (fun h => hnot_sp ⟨by wr_omega, h.2⟩)
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by rw [hl']; exact hx), List.getElem_set_ne hne_u0.symm,
          ← List.getD_eq_getElem _ _ (by rw [hl]; exact hx)]; exact hprev.1
      · rw [List.getD_eq_getElem _ _ (by rw [hr']; exact hx), List.getElem_set_ne hne_u0.symm,
          ← List.getD_eq_getElem _ _ (by rw [hr]; exact hx)]; exact hprev.2

/-- Exact realization of `refGraftJoinSpine` by `refGraftJoinSpineModel`. -/
lemma refGraftJoinSpineModel_realizes {nNE spineBase localCap : ℕ}
    {bRoots par0 left0 right0 : List ℕ}
    {ts : List (LTree ℕ)} {intsL : List (Finset ℕ)}
    (hne : ts ≠ []) (hnNE : nNE = ts.length) (hintsL : intsL.length = ts.length)
    (hpL : par0.length = localCap) (hlL : left0.length = localCap) (hrL : right0.length = localCap)
    (hcap : spineBase + (nNE - 1) ≤ localCap)
    (hflat : ∀ j (hj : j < ts.length),
      RefGraftLTreeFlat localCap par0 left0 right0 (ts[j]'hj) (bRoots.getD j 0) localCap (intsL[j]'(by wr_omega)))
    (hdisj_i : ∀ j1 (h1 : j1 < ts.length), ∀ j2 (h2 : j2 < ts.length), j1 ≠ j2 →
      Disjoint (intsL[j1]'(by wr_omega)) (intsL[j2]'(by wr_omega)))
    (hdisj_il : ∀ j (hj : j < ts.length), ∀ u ∈ intsL[j]'(by wr_omega), u ∉ (ts[j]'hj).leaves)
    (hdisj_leaves : ∀ j1 (h1 : j1 < ts.length), ∀ j2 (h2 : j2 < ts.length), j1 ≠ j2 →
      ∀ x ∈ (ts[j1]'h1).leaves, x ∉ (ts[j2]'h2).leaves)
    (hdisj_cross : ∀ j1 (h1 : j1 < ts.length), ∀ j2 (h2 : j2 < ts.length),
      ∀ u ∈ intsL[j1]'(by wr_omega), u ∉ (ts[j2]'h2).leaves)
    (hdisj_sp_i : ∀ j (hj : j < ts.length), ∀ u ∈ intsL[j]'(by wr_omega),
      ¬ (spineBase ≤ u ∧ u < spineBase + (nNE - 1)))
    (hdisj_sp_l : ∀ j (hj : j < ts.length), ∀ x ∈ (ts[j]'hj).leaves,
      ¬ (spineBase ≤ x ∧ x < spineBase + (nNE - 1))) :
    let res := refGraftJoinSpineModel nNE spineBase localCap bRoots par0 left0 right0
    let allInts := intsL.foldr (· ∪ ·) ∅ ∪ Finset.Ico spineBase (spineBase + (nNE - 1))
    RefGraftLTreeFlat localCap res.2.1 res.2.2.1 res.2.2.2
      (refGraftJoinSpine ts hne) res.1 localCap allInts ∧
    (∀ u < localCap, (∀ j < nNE, u ≠ bRoots.getD j 0) → ¬ (spineBase ≤ u ∧ u < spineBase + (nNE - 1)) →
      res.2.1.getD u localCap = par0.getD u localCap) ∧
    (∀ u < localCap, ¬ (spineBase ≤ u ∧ u < spineBase + (nNE - 1)) →
      res.2.2.1.getD u localCap = left0.getD u localCap ∧
      res.2.2.2.getD u localCap = right0.getD u localCap) := by
  have hts_pos : 1 ≤ ts.length := List.length_pos_of_ne_nil hne
  have hr_lt : ∀ j < nNE, bRoots.getD j 0 < localCap := fun j hj =>
    (hflat j (by wr_omega)).root_lt
  have hr_nd : ∀ j1 < nNE, ∀ j2 < nNE, j1 ≠ j2 → bRoots.getD j1 0 ≠ bRoots.getD j2 0 := by
    intro j1 h1 j2 h2 hne12 heq
    rcases (hflat j1 (by wr_omega)).root_mem_or_leaf with hm1 | hl1 <;>
      rcases (hflat j2 (by wr_omega)).root_mem_or_leaf with hm2 | hl2
    · exact Finset.disjoint_left.mp (hdisj_i j1 (by wr_omega) j2 (by wr_omega) hne12) hm1 (heq ▸ hm2)
    · exact hdisj_cross j1 (by wr_omega) j2 (by wr_omega) _ hm1 (heq ▸ hl2)
    · exact hdisj_cross j2 (by wr_omega) j1 (by wr_omega) _ hm2 (heq.symm ▸ hl1)
    · exact hdisj_leaves j1 (by wr_omega) j2 (by wr_omega) hne12 _ hl1 (heq ▸ hl2)
  have hr_disj : ∀ j < nNE, ¬ (spineBase ≤ bRoots.getD j 0 ∧ bRoots.getD j 0 < spineBase + (nNE - 1)) := by
    intro j hj
    rcases (hflat j (by wr_omega)).root_mem_or_leaf with hm | hl
    · exact hdisj_sp_i j (by wr_omega) _ hm
    · exact hdisj_sp_l j (by wr_omega) _ hl
  unfold refGraftJoinSpineModel
  by_cases hlt2 : nNE < 2
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt2 h]
    have hlen1 : ts.length = 1 := by wr_omega
    cases ts with
    | nil => exact absurd rfl hne
    | cons t0 rest =>
      cases rest with
      | cons _ _ => simp at hlen1
      | nil =>
        cases intsL with
        | nil => simp at hintsL
        | cons i0 irest =>
          cases irest with
          | cons _ _ => simp at hintsL
          | nil =>
            have h0 : nNE = 1 := by wr_omega
            have hIco : Finset.Ico spineBase (spineBase + (nNE - 1)) = ∅ := by rw [h0]; simp
            have hfold : ([i0] : List (Finset ℕ)).foldr (· ∪ ·) ∅ ∪ Finset.Ico spineBase (spineBase + (nNE - 1)) = i0 := by
              rw [hIco]; simp
            rw [hfold]
            have hf0 := hflat 0 (by simp)
            refine ⟨hf0.reparent hpL (hdisj_il 0 (by simp)), ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
            intro u hu hne0 _
            have hne' : u ≠ bRoots.getD 0 0 := hne0 0 (by wr_omega)
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hu),
              List.getElem_set_ne hne'.symm, ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hu)]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt2]
    have hnNE2 : 2 ≤ nNE := by wr_omega
    have hstep := refGraftJoinSpineStep_getD hnNE2 hpL hlL hrL hcap hr_lt hr_nd hr_disj (nNE - 1) le_rfl
    obtain ⟨hp1, hl1, hr1, hdone, hpar_unt, hlr_unt⟩ := hstep
    let st := refGraftJoinSpineStep bRoots spineBase nNE (nNE - 1) (bRoots.getD (nNE - 1) 0, par0, left0, right0)
    let parF := st.2.1.set spineBase localCap
    have hparF_len : parF.length = localCap := by rw [List.length_set]; exact hp1
    have hparF_base : parF.getD spineBase localCap = localCap := by
      rw [List.getD_eq_getElem _ _ (by rw [hparF_len]; wr_omega), List.getElem_set_self]
    have hparF_ne : ∀ u < localCap, u ≠ spineBase → parF.getD u localCap = st.2.1.getD u localCap :=
      fun u hu hne' => by
        rw [List.getD_eq_getElem _ _ (by rw [hparF_len]; exact hu),
          List.getElem_set_ne hne'.symm, ← List.getD_eq_getElem _ _ (by rw [hp1]; exact hu)]
    -- Helper: every subtree j < nNE is realized in parF with expPar = if j = nNE - 1 then spineBase + (nNE - 2) else spineBase + j
    have hsub_real : ∀ j (hj : j < ts.length),
        let expP := if j = nNE - 1 then spineBase + (nNE - 2) else spineBase + j
        RefGraftLTreeFlat localCap parF st.2.2.1 st.2.2.2 (ts[j]'hj) (bRoots.getD j 0) expP (intsL[j]'(by wr_omega)) := by
      intro j hj expP
      have hroot_par : parF.getD (bRoots.getD j 0) localCap = expP := by
        rw [hparF_ne (bRoots.getD j 0) (hr_lt j (by wr_omega)) (fun he => hr_disj j (by wr_omega) ⟨by wr_omega, by wr_omega⟩)]
        by_cases hjL : j = nNE - 1
        · dsimp only [expP]; rw [ite_eq_left_iff.mpr fun h => absurd hjL h]
          have hd := hdone (nNE - 2) (by wr_omega) (by wr_omega)
          have h1 : nNE - 2 + 1 = nNE - 1 := by wr_omega
          rw [ite_eq_left_iff.mpr fun h => absurd h1 h] at hd
          rw [hjL]; exact hd.2.2.2
        · dsimp only [expP]; rw [ite_eq_right_iff.mpr fun h => absurd h hjL]
          exact (hdone j (by wr_omega) (by wr_omega)).2.2.1
      have hrep := (hflat j hj).reparent hpL (hdisj_il j hj) (newPar := expP)
      refine hrep.frame (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
      · by_cases hur : u = bRoots.getD j 0
        · subst hur
          rw [hroot_par, List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hr_lt j (by wr_omega)),
            List.getElem_set_self]
        · have hu_lt : u < localCap := hu.elim ((hflat j hj).ints_lt u) ((hflat j hj).leaves_lt u)
          have hu_not_sp : ¬ (spineBase ≤ u ∧ u < spineBase + (nNE - 1)) :=
            hu.elim (hdisj_sp_i j hj u) (hdisj_sp_l j hj u)
          have hu_not_roots : ∀ j' < nNE, u ≠ bRoots.getD j' 0 := fun j' hj' heq => by
            by_cases hjj' : j' = j
            · subst hjj'; exact hur heq
            · rcases hu with huI | huL <;> rcases (hflat j' (by wr_omega)).root_mem_or_leaf with hm' | hl'
              · exact Finset.disjoint_left.mp (hdisj_i j hj j' (by wr_omega) (Ne.symm hjj')) huI (heq.symm ▸ hm')
              · exact hdisj_cross j hj j' (by wr_omega) u huI (heq.symm ▸ hl')
              · exact hdisj_cross j' (by wr_omega) j hj u (heq.symm ▸ hm') huL
              · exact hdisj_leaves j hj j' (by wr_omega) (Ne.symm hjj') u huL (heq.symm ▸ hl')
          rw [hparF_ne u hu_lt (fun he => hu_not_sp ⟨by wr_omega, by wr_omega⟩),
            hpar_unt u hu_lt (fun j' _ hj' => hu_not_roots j' (by wr_omega))
              (Or.inr (hu_not_roots (nNE - 1) (by wr_omega))) (fun h => hu_not_sp ⟨by wr_omega, h.2⟩),
            List.getD_eq_getElem _ _ (by rw [hpL]; exact hu_lt),
            List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hu_lt),
            List.getElem_set_ne (Ne.symm hur)]
      · have hu_lt := (hflat j hj).ints_lt u hu
        have hu_not_sp := hdisj_sp_i j hj u hu
        exact (hlr_unt u hu_lt (fun h => hu_not_sp ⟨by wr_omega, h.2⟩)).1
      · have hu_lt := (hflat j hj).ints_lt u hu
        have hu_not_sp := hdisj_sp_i j hj u hu
        exact (hlr_unt u hu_lt (fun h => hu_not_sp ⟨by wr_omega, h.2⟩)).2
    -- Induction from the right: suffix starting at index j (0 ≤ j < nNE) realizes refGraftJoinSpine (ts.drop j)
    have hfold_drop : ∀ j (hj : j < nNE),
        let suffixInts := (intsL.drop j).foldr (· ∪ ·) ∅ ∪ Finset.Ico (spineBase + j) (spineBase + (nNE - 1))
        let rootJ := if j = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + j
        let parJ := if j = 0 then localCap else spineBase + (j - 1)
        RefGraftLTreeFlat localCap parF st.2.2.1 st.2.2.2
          (refGraftJoinSpine (ts.drop j) (by intro h; have := congrArg List.length h; simp at this; wr_omega))
          rootJ parJ suffixInts := by
      intro j
      induction d : nNE - 1 - j using Nat.strongRecOn generalizing j with
      | ind d ih =>
        intro hj
        by_cases hjL : j = nNE - 1
        · subst hjL
          have hdrop : ts.drop (nNE - 1) = [ts[nNE - 1]'(by wr_omega)] := by
            rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_iff.mpr (by wr_omega)]
          have hidrop : intsL.drop (nNE - 1) = [intsL[nNE - 1]'(by wr_omega)] := by
            rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_iff.mpr (by wr_omega)]
          have hIco : Finset.Ico (spineBase + (nNE - 1)) (spineBase + (nNE - 1)) = ∅ := by simp
          have hfold : (intsL.drop (nNE - 1)).foldr (· ∪ ·) ∅ ∪
              Finset.Ico (spineBase + (nNE - 1)) (spineBase + (nNE - 1)) = intsL[nNE - 1]'(by wr_omega) := by
            rw [hidrop, hIco]; simp
          have hj0 : nNE - 1 ≠ 0 := by wr_omega
          have hsub : nNE - 1 - 1 = nNE - 2 := by wr_omega
          simp only [↓reduceIte, hj0, hsub, hfold]
          have hsp_eq : ∀ hne', refGraftJoinSpine (ts.drop (nNE - 1)) hne' = ts[nNE - 1]'(by wr_omega) := by
            intro hne'
            have hcongr : ∀ (l : List (LTree ℕ)) (h : l ≠ []), l = [ts[nNE - 1]'(by wr_omega)] →
                refGraftJoinSpine l h = ts[nNE - 1]'(by wr_omega) := by
              intro l h heq; subst heq; rfl
            exact hcongr _ hne' hdrop
          rw [hsp_eq]
          have hs := hsub_real (nNE - 1) (by wr_omega)
          simp only [↓reduceIte] at hs; exact hs
        · have hj_lt : j < nNE - 1 := by wr_omega
          have hdrop : ts.drop j = ts[j]'(by wr_omega) :: ts.drop (j + 1) := List.drop_eq_getElem_cons (by wr_omega)
          have hdrop1_ne : ts.drop (j + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this; wr_omega
          have hsp_eq : ∀ hne', refGraftJoinSpine (ts.drop j) hne' =
              LTree.binary (ts[j]'(by wr_omega)) (refGraftJoinSpine (ts.drop (j + 1)) hdrop1_ne) := by
            intro hne'
            obtain ⟨t2, r2, h1⟩ := List.exists_cons_of_ne_nil hdrop1_ne
            have h2 : ts.drop j = ts[j]'(by wr_omega) :: t2 :: r2 := by rw [hdrop, h1]
            have hcongr : ∀ (l : List (LTree ℕ)) (h : l ≠ []), l = ts[j]'(by wr_omega) :: t2 :: r2 →
                refGraftJoinSpine l h = LTree.binary (ts[j]'(by wr_omega)) (refGraftJoinSpine (t2 :: r2) (List.cons_ne_nil t2 r2)) := by
              intro l h heq; subst heq; rfl
            rw [hcongr _ hne' h2]; congr 1
            have hcongr2 : ∀ (l : List (LTree ℕ)) (h : l ≠ []), l = t2 :: r2 →
                refGraftJoinSpine l h = refGraftJoinSpine (t2 :: r2) (List.cons_ne_nil t2 r2) := by
              intro l h heq; subst heq; rfl
            exact (hcongr2 _ hdrop1_ne h1).symm
          rw [hsp_eq]
          have hrec := ih (nNE - 1 - (j + 1)) (by wr_omega) (j + 1) rfl (by wr_omega)
          have hj1_ne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hj1_ne0, ↓reduceIte, Nat.add_sub_cancel] at hrec
          have hleft_sub := hsub_real j (by wr_omega)
          simp only [hjL, ↓reduceIte] at hleft_sub
          obtain ⟨hL_j, hR_j, _, _⟩ := hdone j (by wr_omega) hj_lt
          have hpar_uj : parF.getD (spineBase + j) localCap = if j = 0 then localCap else spineBase + (j - 1) := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [Nat.add_zero, ↓reduceIte]; exact hparF_base
            · simp only [hj0, ↓reduceIte]
              rw [hparF_ne (spineBase + j) (by wr_omega) (by wr_omega)]
              have hd := hdone (j - 1) (by wr_omega) (by wr_omega)
              have hne_last : j - 1 + 1 ≠ nNE - 1 := by wr_omega
              rw [ite_eq_right_iff.mpr fun h => absurd h hne_last] at hd
              have hsub_add : j - 1 + 1 = j := by wr_omega
              rw [hsub_add] at hd; exact hd.2.2.2
          have hrl_rr_ne : bRoots.getD j 0 ≠ (if j + 1 = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + (j + 1)) := by
            split_ifs
            · exact hr_nd j (by wr_omega) (nNE - 1) (by wr_omega) (by wr_omega)
            · intro heq; exact hr_disj j (by wr_omega) (by rw [heq]; wr_omega)
          have hmem_fold : ∀ {l : List (Finset ℕ)} {u : ℕ}, u ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, u ∈ s := by
            intro l u; induction l with
            | nil => simp
            | cons a t ihl => simp [ihl]
          have hnot_L : spineBase + j ∉ intsL[j]'(by wr_omega) := fun hm => hdisj_sp_i j (by wr_omega) _ hm ⟨by wr_omega, by wr_omega⟩
          have hnot_R : spineBase + j ∉ (intsL.drop (j + 1)).foldr (· ∪ ·) ∅ ∪
              Finset.Ico (spineBase + (j + 1)) (spineBase + (nNE - 1)) := by
            intro hm
            rcases Finset.mem_union.mp hm with hmF | hmI
            · obtain ⟨s, hs, hus⟩ := hmem_fold.mp hmF
              rw [List.mem_iff_getElem] at hs
              obtain ⟨idx, hidx, rfl⟩ := hs
              rw [List.getElem_drop] at hus
              exact hdisj_sp_i (j + 1 + idx) (by simp at hidx; wr_omega) _ hus ⟨by wr_omega, by wr_omega⟩
            · have := Finset.mem_Ico.mp hmI; wr_omega
          have hdisj_LR : Disjoint (intsL[j]'(by wr_omega))
              ((intsL.drop (j + 1)).foldr (· ∪ ·) ∅ ∪ Finset.Ico (spineBase + (j + 1)) (spineBase + (nNE - 1))) := by
            rw [Finset.disjoint_left]
            intro u huL huR
            rcases Finset.mem_union.mp huR with hmF | hmI
            · obtain ⟨s, hs, hus⟩ := hmem_fold.mp hmF
              rw [List.mem_iff_getElem] at hs
              obtain ⟨idx, hidx, rfl⟩ := hs
              rw [List.getElem_drop] at hus
              exact Finset.disjoint_left.mp (hdisj_i j (by wr_omega) (j + 1 + idx) (by simp at hidx; wr_omega) (by wr_omega)) huL hus
            · have := Finset.mem_Ico.mp hmI
              exact hdisj_sp_i j (by wr_omega) u huL ⟨by wr_omega, this.2⟩
          have hunion_eq : (intsL.drop j).foldr (· ∪ ·) ∅ ∪ Finset.Ico (spineBase + j) (spineBase + (nNE - 1)) =
              insert (spineBase + j) (intsL[j]'(by wr_omega) ∪
                ((intsL.drop (j + 1)).foldr (· ∪ ·) ∅ ∪ Finset.Ico (spineBase + (j + 1)) (spineBase + (nNE - 1)))) := by
            rw [List.drop_eq_getElem_cons (by wr_omega)]
            ext u; simp only [List.foldr_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
            constructor
            · rintro ((h1 | h2) | ⟨h1, h2⟩)
              · right; left; exact h1
              · right; right; left; exact h2
              · by_cases heq : u = spineBase + j
                · left; exact heq
                · right; right; right; wr_omega
            · rintro (rfl | h1 | h2 | ⟨h1, h2⟩)
              · right; wr_omega
              · left; left; exact h1
              · left; right; exact h2
              · right; wr_omega
          simp only [hjL, ↓reduceIte]
          exact ⟨bRoots.getD j 0, if j + 1 = nNE - 1 then bRoots.getD (nNE - 1) 0 else spineBase + (j + 1),
            intsL[j]'(by wr_omega),
            (intsL.drop (j + 1)).foldr (· ∪ ·) ∅ ∪ Finset.Ico (spineBase + (j + 1)) (spineBase + (nNE - 1)),
            by wr_omega, hpar_uj, hL_j, hR_j, hrl_rr_ne, hnot_L, hnot_R, hdisj_LR, hunion_eq, hleft_sub, hrec⟩
    have htop := hfold_drop 0 (by wr_omega)
    have h0_ne : (0 : ℕ) ≠ nNE - 1 := by wr_omega
    simp only [h0_ne, ↓reduceIte, Nat.add_zero, List.drop_zero] at htop
    refine ⟨htop, ?_, ?_⟩
    · intro u hu hnot_r hnot_sp
      rw [hparF_ne u hu (fun he => hnot_sp ⟨by wr_omega, by wr_omega⟩)]
      exact hpar_unt u hu (fun j _ hj => hnot_r j (by wr_omega))
        (Or.inr (hnot_r (nNE - 1) (by wr_omega))) (fun h => hnot_sp ⟨by wr_omega, h.2⟩)
    · intro u hu hnot_sp
      exact hlr_unt u hu (fun h => hnot_sp ⟨by wr_omega, h.2⟩)

end RefGraftJoinSpineBridge

end MinorDecomp.Dyn
