module

public import MinorDecomp.Dyn.WramRefineGraftBridge3a

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3a Pure Semantic Bridge (Part 2): `D_X` Local Copy Bundle & `D_s` BFS (`WramRefineGraftBridge3b`)

* **Section 1 (`refGraft_dx_copy_spec`):** Combines `refGraftCopyDXMetaModel`,
  `refGraftDedupRightModel`, and `refGraftCopyDXBagsModel` (with `BX ≤ B`) to establish the
  complete representation of `DX := expandedTD` in `(locPar, locLeft, locRight, locBL, locBag)` on
  `0..mX-1` (with unconditionally distinct left/right children and zero-padded stride-`B` bags
  `encodeBagRow B (DX.bag u)`) while preserving `mX..localCap-1`.
* **Section 2 (`refGraft_bfsS_spec`):** Proves `RefGraftBfsSValid` on the copied local arrays
  `(locLeft, locRight, locBL, locBag)` (stride `B`, sentinel `localCap`) and establishes exact
  `depS[r] = D_s.tree.depth r` for every `r : Fin ms` and `mapV[v] = (D_s.topNode hDs hv).1 + 1`
  for every `v ∈ X`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Bundled `D_X` Copy & Right-Child Deduplication (`refGraft_dx_copy_spec`) -/

section RefGraftDXCopyBundle

/-- Combined semantic specification of `refGraftCopyDXMetaModel`, `refGraftDedupRightModel`, and
`refGraftCopyDXBagsModel` (`BX ≤ B`): establishes exact parent, distinct left/right children, bag
lengths, and zero-padded stride-`B` bags for `DX := expandedTD` on `0..mX-1`, plus the exact `D_s`
child structure at `ms + r`, while preserving `mX..localCap-1`. -/
lemma refGraft_dx_copy_spec {ms BX B capIn capX localCap : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    {locPar0 locLeft0 locRight0 locBL0 locBag0 : List ℕ}
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hmX_loc : expandSubBase inBL ms ms ≤ localCap)
    (hBX_le : BX ≤ B)
    (hpL : locPar0.length = localCap) (hlL : locLeft0.length = localCap)
    (hrL : locRight0.length = localCap) (hbL : locBL0.length = localCap)
    (hbfL : locBag0.length = localCap * B)
    (hbag0_zero : ∀ u < expandSubBase inBL ms ms, flatRow locBag0 B u = List.replicate B 0) :
    let mX := expandSubBase inBL ms ms
    let DX := expandedTD hIn hExp hmX_le
    let meta1 := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL mX (locPar0, locLeft0, locRight0, locBL0)
    let locPar := meta1.1
    let locLeft := meta1.2.1
    let locRight := refGraftDedupRightModel localCap locLeft mX meta1.2.2.1
    let locBL := meta1.2.2.2
    let locBag := refGraftCopyDXBagsModel BX B xBL xBag mX locBag0
    locPar.length = localCap ∧ locLeft.length = localCap ∧ locRight.length = localCap ∧
    locBL.length = localCap ∧ locBag.length = localCap * B ∧
    (∀ u : Fin mX,
      (match DX.tree.parent u with
        | none => locPar.getD u.1 localCap = localCap
        | some p => locPar.getD u.1 localCap = p.1) ∧
      (locLeft.getD u.1 localCap < localCap → ∃ c : Fin mX, c.1 = locLeft.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (locRight.getD u.1 localCap < localCap → ∃ c : Fin mX, c.1 = locRight.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (locLeft.getD u.1 localCap < localCap → locRight.getD u.1 localCap < localCap →
        locLeft.getD u.1 localCap ≠ locRight.getD u.1 localCap) ∧
      (∀ c : Fin mX, DX.tree.parent c = some u →
        c.1 = locLeft.getD u.1 localCap ∨ c.1 = locRight.getD u.1 localCap) ∧
      locLeft.getD u.1 localCap ≤ localCap ∧ locRight.getD u.1 localCap ≤ localCap ∧
      locBL.getD u.1 0 = (DX.bag u).card ∧ (DX.bag u).card ≤ B ∧
      flatRow locBag B u.1 = encodeBagRow B (DX.bag u)) ∧
    (∀ r : Fin ms,
      locRight.getD r.1 localCap = expandSubBase inBL ms r.1 ∧
      locBL.getD r.1 0 = inBL.getD r.1 0 ∧
      (flatRow locBag B r.1).take (locBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·) ∧
      (locLeft.getD (ms + r.1) localCap < localCap →
        ∃ c : Fin ms, c.1 = locLeft.getD (ms + r.1) localCap ∧ D_s.tree.parent c = some r) ∧
      (locRight.getD (ms + r.1) localCap < localCap →
        ∃ c : Fin ms, c.1 = locRight.getD (ms + r.1) localCap ∧ D_s.tree.parent c = some r) ∧
      (locLeft.getD (ms + r.1) localCap < localCap → locRight.getD (ms + r.1) localCap < localCap →
        locLeft.getD (ms + r.1) localCap ≠ locRight.getD (ms + r.1) localCap) ∧
      (∀ c : Fin ms, D_s.tree.parent c = some r →
        c.1 = locLeft.getD (ms + r.1) localCap ∨ c.1 = locRight.getD (ms + r.1) localCap)) ∧
    (∀ u < localCap, mX ≤ u →
      locPar.getD u localCap = locPar0.getD u localCap ∧
      locLeft.getD u localCap = locLeft0.getD u localCap ∧
      locRight.getD u localCap = locRight0.getD u localCap ∧
      locBL.getD u 0 = locBL0.getD u 0 ∧
      flatRow locBag B u = flatRow locBag0 B u) := by
  let mX := expandSubBase inBL ms ms
  let DX := expandedTD hIn hExp hmX_le
  have h2ms_le : 2 * ms ≤ mX := expandSubBase_ge inBL ms ms
  let meta1 := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL mX (locPar0, locLeft0, locRight0, locBL0)
  obtain ⟨hpL1, hlL1, hrL1, hbL1, hmeta_get⟩ := refGraftCopyDXMetaModel_getD hpL hlL hrL hbL mX hmX_loc
  let locPar := meta1.1
  let locLeft := meta1.2.1
  let locRight := refGraftDedupRightModel localCap locLeft mX meta1.2.2.1
  let locBL := meta1.2.2.2
  obtain ⟨hrL2, hdedup_get⟩ := refGraftDedupRightModel_spec (locLeft := locLeft) hrL1 mX hmX_loc
  have hbl_le_BX : ∀ u < mX, xBL.getD u 0 ≤ BX := fun u hu => by
    have hrs := expandedTD_row_sort hIn hExp hmX_le ⟨u, hu⟩
    rw [hrs.1]; exact hrs.2.1
  obtain ⟨hbfL1, hbag_get⟩ := refGraftCopyDXBagsModel_spec hExp.2.2.2.2.1 hbfL hBX_le mX hmX_loc hmX_le hbl_le_BX
  let locBag := refGraftCopyDXBagsModel BX B xBL xBag mX locBag0
  refine ⟨hpL1, hlL1, hrL2, hbL1, hbfL1, ?_, ?_, ?_⟩
  · -- 1. Full DX representation on Fin mX
    intro u
    have hu_mX : u.1 < mX := u.2
    have hu_loc : u.1 < localCap := lt_of_lt_of_le hu_mX hmX_loc
    have hmu := hmeta_get u.1 hu_loc
    simp only [hu_mX, ↓reduceIte] at hmu
    have hdu := hdedup_get u.1 hu_loc
    simp only [hu_mX, ↓reduceIte] at hdu
    have hch := expandedTD_children_eq hIn hExp hmX_le u
    have hrs := expandedTD_row_sort hIn hExp hmX_le u
    have hbu := hbag_get u.1 hu_loc
    simp only [hu_mX, ↓reduceIte] at hbu
    have hL_le : locLeft.getD u.1 localCap ≤ localCap := by
      change meta1.2.1.getD u.1 localCap ≤ localCap
      rw [hmu.2.1]
      split_ifs with h1
      · exact le_rfl
      · have hlt : xLeft.getD u.1 capX < capX := by
          have := expandedTD_children_eq hIn hExp hmX_le u
          by_cases h1' : u.1 < ms
          · rw [(hExp.2.2.2.2.2.2 u.1 h1').2.2.1]; wr_omega
          · by_cases h2' : u.1 < 2 * ms
            · have hinv := hExp.2.2.2.2.2.2 (u.1 - ms) (by wr_omega)
              have heq : ms + (u.1 - ms) = u.1 := by wr_omega
              rw [← heq, hinv.2.2.2.2.2.2.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with hl_in
              · obtain ⟨c, hc, _⟩ := (hIn.2.2.2.2.2.2 ⟨u.1 - ms, by wr_omega⟩).2.2.2.2.1 hl_in
                dsimp only at hc; have := c.2; wr_omega
              · exact absurd rfl h1
            · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
              have hinv := hExp.2.2.2.2.2.2 hex.choose hex.choose_spec.1
              have hj := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
              have heq : expandSubBase inBL ms hex.choose + (u.1 - expandSubBase inBL ms hex.choose) = u.1 :=
                Nat.add_sub_of_le hex.choose_spec.2.1
              have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 _ hj
              rw [← heq, hsub.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with h2j
              · exact lt_of_lt_of_le (expandSubBase_slot_lt inBL hex.choose_spec.1 h2j) hmX_le
              · exact absurd rfl h1
        obtain ⟨c, hc, _⟩ := hch.2.1 hlt
        rw [← hc]; exact le_of_lt (lt_of_lt_of_le c.2 hmX_loc)
    have hR0_le : meta1.2.2.1.getD u.1 localCap ≤ localCap := by
      rw [hmu.2.2.1]
      split_ifs with h1
      · exact le_rfl
      · have hlt : xRight.getD u.1 capX < capX := by
          by_cases h1' : u.1 < ms
          · rw [(hExp.2.2.2.2.2.2 u.1 h1').2.2.2.1]
            have hpos : 0 < 2 ^ (inBL.getD u.1 0 + 1) - 1 := by
              have := Nat.two_pow_pos (inBL.getD u.1 0); rw [Nat.pow_succ]; wr_omega
            exact lt_of_lt_of_le (expandSubBase_slot_lt inBL h1' hpos) hmX_le
          · by_cases h2' : u.1 < 2 * ms
            · have hinv := hExp.2.2.2.2.2.2 (u.1 - ms) (by wr_omega)
              have heq : ms + (u.1 - ms) = u.1 := by wr_omega
              rw [← heq, hinv.2.2.2.2.2.2.2.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with hr_in
              · obtain ⟨c, hc, _⟩ := (hIn.2.2.2.2.2.2 ⟨u.1 - ms, by wr_omega⟩).2.2.2.2.2.1 hr_in
                dsimp only at hc; have := c.2; wr_omega
              · exact absurd rfl h1
            · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
              have hinv := hExp.2.2.2.2.2.2 hex.choose hex.choose_spec.1
              have hj := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
              have heq : expandSubBase inBL ms hex.choose + (u.1 - expandSubBase inBL ms hex.choose) = u.1 :=
                Nat.add_sub_of_le hex.choose_spec.2.1
              have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 _ hj
              rw [← heq, hsub.2.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with h2j
              · have h2j2 : 2 * (u.1 - expandSubBase inBL ms hex.choose) + 2 < 2 ^ (inBL.getD hex.choose 0 + 1) - 1 := by
                  have hpow : 2 ^ (inBL.getD hex.choose 0 + 1) = 2 * 2 ^ (inBL.getD hex.choose 0) := by rw [Nat.pow_succ]; ring
                  wr_omega
                exact lt_of_lt_of_le (expandSubBase_slot_lt inBL hex.choose_spec.1 h2j2) hmX_le
              · exact absurd rfl h1
        obtain ⟨c, hc, _⟩ := hch.2.2.1 hlt
        rw [← hc]; exact le_of_lt (lt_of_lt_of_le c.2 hmX_loc)
    have hL_lt_iff : locLeft.getD u.1 localCap < localCap → xLeft.getD u.1 capX < capX ∧ locLeft.getD u.1 localCap = xLeft.getD u.1 capX := by
      intro hl
      have hl' : meta1.2.1.getD u.1 localCap < localCap := hl
      rw [hmu.2.1] at hl'
      split_ifs at hl' with h1
      · wr_omega
      · have hxc : xLeft.getD u.1 capX < capX := by
          by_cases h1' : u.1 < ms
          · rw [(hExp.2.2.2.2.2.2 u.1 h1').2.2.1]; wr_omega
          · by_cases h2' : u.1 < 2 * ms
            · have hinv := hExp.2.2.2.2.2.2 (u.1 - ms) (by wr_omega)
              have heq : ms + (u.1 - ms) = u.1 := by wr_omega
              rw [← heq, hinv.2.2.2.2.2.2.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with hl_in
              · obtain ⟨c, hc, _⟩ := (hIn.2.2.2.2.2.2 ⟨u.1 - ms, by wr_omega⟩).2.2.2.2.1 hl_in
                dsimp only at hc; have := c.2; wr_omega
              · exact absurd rfl h1
            · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
              have hinv := hExp.2.2.2.2.2.2 hex.choose hex.choose_spec.1
              have hj := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
              have heq : expandSubBase inBL ms hex.choose + (u.1 - expandSubBase inBL ms hex.choose) = u.1 :=
                Nat.add_sub_of_le hex.choose_spec.2.1
              have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 _ hj
              rw [← heq, hsub.2.1] at h1 ⊢
              split_ifs at h1 ⊢ with h2j
              · exact lt_of_lt_of_le (expandSubBase_slot_lt inBL hex.choose_spec.1 h2j) hmX_le
              · exact absurd rfl h1
        exact ⟨hxc, by change meta1.2.1.getD u.1 localCap = _; rw [hmu.2.1, ite_eq_right_iff.mpr fun h => absurd h h1]⟩
    have hR_lt_iff : locRight.getD u.1 localCap < localCap →
        xRight.getD u.1 capX < capX ∧ locRight.getD u.1 localCap = xRight.getD u.1 capX ∧
        locRight.getD u.1 localCap ≠ locLeft.getD u.1 localCap := by
      intro hr
      rw [hdu] at hr
      split_ifs at hr with heq
      · wr_omega
      · have hr1 := hr
        rw [hmu.2.2.1] at hr1
        split_ifs at hr1 with h1
        · wr_omega
        · have hxc : xRight.getD u.1 capX < capX := by
            by_cases h1' : u.1 < ms
            · rw [(hExp.2.2.2.2.2.2 u.1 h1').2.2.2.1]
              have hpos : 0 < 2 ^ (inBL.getD u.1 0 + 1) - 1 := by
                have := Nat.two_pow_pos (inBL.getD u.1 0); rw [Nat.pow_succ]; wr_omega
              exact lt_of_lt_of_le (expandSubBase_slot_lt inBL h1' hpos) hmX_le
            · by_cases h2' : u.1 < 2 * ms
              · have hinv := hExp.2.2.2.2.2.2 (u.1 - ms) (by wr_omega)
                have heq' : ms + (u.1 - ms) = u.1 := by wr_omega
                rw [← heq', hinv.2.2.2.2.2.2.2.2.1] at h1 ⊢
                split_ifs at h1 ⊢ with hr_in
                · obtain ⟨c, hc, _⟩ := (hIn.2.2.2.2.2.2 ⟨u.1 - ms, by wr_omega⟩).2.2.2.2.2.1 hr_in
                  dsimp only at hc; have := c.2; wr_omega
                · exact absurd rfl h1
              · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
                have hinv := hExp.2.2.2.2.2.2 hex.choose hex.choose_spec.1
                have hj := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
                have heq' : expandSubBase inBL ms hex.choose + (u.1 - expandSubBase inBL ms hex.choose) = u.1 :=
                  Nat.add_sub_of_le hex.choose_spec.2.1
                have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 _ hj
                rw [← heq', hsub.2.2.1] at h1 ⊢
                split_ifs at h1 ⊢ with h2j
                · have h2j2 : 2 * (u.1 - expandSubBase inBL ms hex.choose) + 2 < 2 ^ (inBL.getD hex.choose 0 + 1) - 1 := by
                    have hpow : 2 ^ (inBL.getD hex.choose 0 + 1) = 2 * 2 ^ (inBL.getD hex.choose 0) := by rw [Nat.pow_succ]; ring
                    wr_omega
                  exact lt_of_lt_of_le (expandSubBase_slot_lt inBL hex.choose_spec.1 h2j2) hmX_le
                · exact absurd rfl h1
          have hreq : locRight.getD u.1 localCap = xRight.getD u.1 capX := by
            rw [hdu, ite_eq_right_iff.mpr fun h => absurd h heq, hmu.2.2.1, ite_eq_right_iff.mpr fun h => absurd h h1]
          exact ⟨hxc, hreq, by rw [hdu, ite_eq_right_iff.mpr fun h => absurd h heq]; exact heq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hL_le, ?_, ?_, le_trans hrs.2.1 hBX_le, ?_⟩
    · have hp := hch.1
      change match DX.tree.parent u with | none => meta1.1.getD u.1 localCap = localCap | some p => meta1.1.getD u.1 localCap = p.1
      rw [hmu.1]
      cases hpu : DX.tree.parent u with
      | none => rw [hpu] at hp; rw [hp]; simp
      | some p => rw [hpu] at hp; rw [hp]; have : p.1 < capX := lt_of_lt_of_le p.2 hmX_le; rw [ite_eq_right_iff.mpr fun h => by wr_omega]
    · intro hl
      obtain ⟨hxl, hleq⟩ := hL_lt_iff hl
      obtain ⟨c, hc, hpc⟩ := hch.2.1 hxl
      exact ⟨c, hc.trans hleq.symm, hpc⟩
    · intro hr
      obtain ⟨hxr, hreq, _⟩ := hR_lt_iff hr
      obtain ⟨c, hc, hpc⟩ := hch.2.2.1 hxr
      exact ⟨c, hc.trans hreq.symm, hpc⟩
    · intro _ hr
      exact (hR_lt_iff hr).2.2.symm
    · intro c hpc
      rcases hch.2.2.2 c hpc with hcL | hcR
      · left
        have hlt : xLeft.getD u.1 capX < capX := by rw [← hcL]; exact lt_of_lt_of_le c.2 hmX_le
        change c.1 = meta1.2.1.getD u.1 localCap
        rw [hmu.2.1, ite_eq_right_iff.mpr fun h => by wr_omega]; exact hcL
      · have hlt : xRight.getD u.1 capX < capX := by rw [← hcR]; exact lt_of_lt_of_le c.2 hmX_le
        have hr0 : meta1.2.2.1.getD u.1 localCap = c.1 := by
          rw [hmu.2.2.1, ite_eq_right_iff.mpr fun h => by wr_omega]; exact hcR.symm
        by_cases heq : meta1.2.2.1.getD u.1 localCap = locLeft.getD u.1 localCap
        · left; rw [← heq, hr0]
        · right; rw [hdu, ite_eq_right_iff.mpr fun h => absurd h heq, hr0]
    · rw [hdu]
      split_ifs
      · exact le_rfl
      · exact hR0_le
    · change meta1.2.2.2.getD u.1 0 = _; rw [hmu.2.2.2]; exact hrs.1
    · rw [hbu, hrs.2.2, hrs.1, hbag0_zero u.1 u.2, List.drop_replicate]
      rfl
  · -- 2. Exact D_s row & child arrays at r and ms + r
    intro r
    have hr_mX : r.1 < mX := by have := r.2; wr_omega
    have hmr_mX : ms + r.1 < mX := by have := r.2; wr_omega
    have hr_loc : r.1 < localCap := lt_of_lt_of_le hr_mX hmX_loc
    have hmr_loc : ms + r.1 < localCap := lt_of_lt_of_le hmr_mX hmX_loc
    have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
    have hin_r := hIn.2.2.2.2.2.2 r
    have hmu_r := hmeta_get r.1 hr_loc; simp only [hr_mX, ↓reduceIte] at hmu_r
    have hdu_r := hdedup_get r.1 hr_loc; simp only [hr_mX, ↓reduceIte] at hdu_r
    have hmu_mr := hmeta_get (ms + r.1) hmr_loc; simp only [hmr_mX, ↓reduceIte] at hmu_mr
    have hdu_mr := hdedup_get (ms + r.1) hmr_loc; simp only [hmr_mX, ↓reduceIte] at hdu_mr
    have hpos : 0 < 2 ^ (inBL.getD r.1 0 + 1) - 1 := by
      have := Nat.two_pow_pos (inBL.getD r.1 0); rw [Nat.pow_succ]; wr_omega
    have hbase_lt : expandSubBase inBL ms r.1 < mX := expandSubBase_slot_lt inBL r.2 hpos
    have hbase_ge : 2 * ms ≤ expandSubBase inBL ms r.1 := expandSubBase_ge inBL ms r.1
    have hr_L : locLeft.getD r.1 localCap = ms + r.1 := by
      change meta1.2.1.getD r.1 localCap = _
      rw [hmu_r.2.1, hinv_r.2.2.1, ite_eq_right_iff.mpr fun h => by wr_omega]
    have hr_R0 : meta1.2.2.1.getD r.1 localCap = expandSubBase inBL ms r.1 := by
      rw [hmu_r.2.2.1, hinv_r.2.2.2.1, ite_eq_right_iff.mpr fun h => by wr_omega]
    have hr_R : locRight.getD r.1 localCap = expandSubBase inBL ms r.1 := by
      rw [hdu_r, hr_R0, hr_L, ite_eq_right_iff.mpr fun h => by have := r.2; wr_omega]
    have hr_BL : locBL.getD r.1 0 = inBL.getD r.1 0 := by
      change meta1.2.2.2.getD r.1 0 = _; rw [hmu_r.2.2.2, hinv_r.2.2.2.2.1]
    have hr_Bag : (flatRow locBag B r.1).take (locBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·) := by
      have hbu := hbag_get r.1 hr_loc; simp only [hr_mX, ↓reduceIte] at hbu
      rw [hbu, hr_BL, hinv_r.2.2.2.2.1, hinv_r.2.2.2.2.2.1, hin_r.2.1, hin_r.2.2.1]
      unfold encodeBagRow
      rw [List.take_left' (Finset.length_sort _), List.take_left' (Finset.length_sort _)]
    have hmr_L_eq : locLeft.getD (ms + r.1) localCap =
        if inLeft.getD r.1 capIn < capIn then inLeft.getD r.1 capIn else localCap := by
      change meta1.2.1.getD (ms + r.1) localCap = _
      rw [hmu_mr.2.1, hinv_r.2.2.2.2.2.2.2.1]
      by_cases hl_in : inLeft.getD r.1 capIn < capIn
      · obtain ⟨c, hc, _⟩ := hin_r.2.2.2.2.1 hl_in; have := c.2
        rw [ite_eq_left_iff.mpr fun h => absurd hl_in h, ite_eq_left_iff.mpr fun h => absurd hl_in h,
          ite_eq_right_iff.mpr fun h => by wr_omega]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hl_in, ite_eq_right_iff.mpr fun h => absurd h hl_in,
          ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hmr_R0_eq : meta1.2.2.1.getD (ms + r.1) localCap =
        if inRight.getD r.1 capIn < capIn then inRight.getD r.1 capIn else localCap := by
      rw [hmu_mr.2.2.1, hinv_r.2.2.2.2.2.2.2.2.1]
      by_cases hr_in : inRight.getD r.1 capIn < capIn
      · obtain ⟨c, hc, _⟩ := hin_r.2.2.2.2.2.1 hr_in; have := c.2
        rw [ite_eq_left_iff.mpr fun h => absurd hr_in h, ite_eq_left_iff.mpr fun h => absurd hr_in h,
          ite_eq_right_iff.mpr fun h => by wr_omega]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hr_in, ite_eq_right_iff.mpr fun h => absurd h hr_in,
          ite_eq_left_iff.mpr fun h => absurd rfl h]
    refine ⟨hr_R, hr_BL, hr_Bag, ?_, ?_, ?_, ?_⟩
    · intro hl
      rw [hmr_L_eq] at hl ⊢
      split_ifs at hl ⊢ with hl_in
      · exact hin_r.2.2.2.2.1 hl_in
      · wr_omega
    · intro hr
      rw [hdu_mr] at hr ⊢
      split_ifs at hr ⊢ with heq
      · wr_omega
      · rw [hmr_R0_eq] at hr ⊢
        split_ifs at hr ⊢ with hr_in
        · exact hin_r.2.2.2.2.2.1 hr_in
        · wr_omega
    · intro _ hr
      rw [hdu_mr] at hr ⊢
      split_ifs at hr ⊢ with heq
      · wr_omega
      · exact Ne.symm heq
    · intro c hpc
      rcases hin_r.2.2.2.2.2.2 c hpc with hcL | hcR
      · left
        have hl_in : inLeft.getD r.1 capIn < capIn := by rw [← hcL]; exact lt_of_lt_of_le c.2 hIn.1
        rw [hmr_L_eq, ite_eq_left_iff.mpr fun h => absurd hl_in h]; exact hcL
      · have hr_in : inRight.getD r.1 capIn < capIn := by rw [← hcR]; exact lt_of_lt_of_le c.2 hIn.1
        have hr0 : meta1.2.2.1.getD (ms + r.1) localCap = c.1 := by
          rw [hmr_R0_eq, ite_eq_left_iff.mpr fun h => absurd hr_in h]; exact hcR.symm
        by_cases heq : meta1.2.2.1.getD (ms + r.1) localCap = locLeft.getD (ms + r.1) localCap
        · left; rw [← heq, hr0]
        · right; rw [hdu_mr, ite_eq_right_iff.mpr fun h => absurd h heq, hr0]
  · -- 3. Untouched slots mX .. localCap - 1
    intro u hu hm
    have hnot : ¬ u < mX := Nat.not_lt.mpr hm
    have hmu := hmeta_get u hu; simp only [hnot, ↓reduceIte] at hmu
    have hdu := hdedup_get u hu; simp only [hnot, ↓reduceIte] at hdu
    have hbu := hbag_get u hu; simp only [hnot, ↓reduceIte] at hbu
    exact ⟨hmu.1, hmu.2.1, hdu.trans hmu.2.2.1, hmu.2.2.2, hbu⟩

end RefGraftDXCopyBundle

/-! ## Section 2: `D_s` Top-Down BFS Bridge (`refGraft_bfsS_spec`) -/

section RefGraftBfsSBridge2

/-- Single-child enqueue step for `refGraftBfsSStepModel`: pushes `c` onto `(tail, q, depS)` when
`c < localCap` and preserves queue distinctness, depth exactness, depth monotonicity, and exact
visited set. -/
private lemma refGraft_bfsS_pushOne {ms localCap : ℕ} {D_s : RootedTD (Fin ms)}
    {rk : Fin ms} {tail c dR : ℕ} {q depS : List ℕ}
    (hqL : q.length = ms) (hdL : depS.length = ms)
    (ht_le : tail ≤ ms) (hdR : dR = D_s.tree.depth rk)
    (hq_lt : ∀ i < tail, q.getD i 0 < ms)
    (hq_inj : ∀ i < tail, ∀ j < tail, i ≠ j → q.getD i 0 ≠ q.getD j 0)
    (hdep : ∀ i < tail, ∀ x : Fin ms, q.getD i 0 = x.1 → depS.getD x.1 0 = D_s.tree.depth x)
    (hmono : ∀ i < tail, ∀ j < tail, i ≤ j → ∀ x y : Fin ms,
      q.getD i 0 = x.1 → q.getD j 0 = y.1 → D_s.tree.depth x ≤ D_s.tree.depth y)
    (hmax : ∀ i < tail, ∀ x : Fin ms, q.getD i 0 = x.1 → D_s.tree.depth x ≤ D_s.tree.depth rk + 1)
    (hc_ok : c < localCap → ∃ cf : Fin ms, cf.1 = c ∧ D_s.tree.parent cf = some rk ∧
      ∀ i < tail, q.getD i 0 ≠ c) :
    let res := if c < localCap then (tail + 1, q.set tail c, depS.set c (dR + 1)) else (tail, q, depS)
    (c < localCap → c < ms ∧ tail < ms) ∧
    res.1 ≤ ms ∧ res.2.1.length = ms ∧ res.2.2.length = ms ∧
    (∀ i < tail, res.2.1.getD i 0 = q.getD i 0) ∧
    (∀ i < res.1, res.2.1.getD i 0 < ms) ∧
    (∀ i < res.1, ∀ j < res.1, i ≠ j → res.2.1.getD i 0 ≠ res.2.1.getD j 0) ∧
    (∀ x : Fin ms, (∃ i < res.1, res.2.1.getD i 0 = x.1) ↔
      (∃ i < tail, q.getD i 0 = x.1) ∨ (c < localCap ∧ x.1 = c)) ∧
    (∀ i < res.1, ∀ x : Fin ms, res.2.1.getD i 0 = x.1 → res.2.2.getD x.1 0 = D_s.tree.depth x) ∧
    (∀ i < res.1, ∀ j < res.1, i ≤ j → ∀ x y : Fin ms,
      res.2.1.getD i 0 = x.1 → res.2.1.getD j 0 = y.1 → D_s.tree.depth x ≤ D_s.tree.depth y) ∧
    (∀ i < res.1, ∀ x : Fin ms, res.2.1.getD i 0 = x.1 → D_s.tree.depth x ≤ D_s.tree.depth rk + 1) := by
  by_cases hc : c < localCap
  · obtain ⟨cf, hcf_val, hcf_par, hcf_fresh⟩ := hc_ok hc
    have ht_lt : tail < ms := by
      let S : Finset (Fin ms) := (Finset.range tail).image fun i =>
        if h : i < tail then ⟨q.getD i 0, hq_lt i h⟩ else cf
      have hcard : S.card = tail := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
        simp only [ha', hb', ↓reduceDIte] at hab
        by_contra hne; exact hq_inj a ha' b hb' hne (congrArg Fin.val hab)
      have hnot : cf ∉ S := by
        intro hm; obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
        have ha' := Finset.mem_range.mp ha
        simp only [ha', ↓reduceDIte] at hae
        exact hcf_fresh a ha' (by rw [← hcf_val]; exact congrArg Fin.val hae)
      have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hu => hnot (hu ▸ Finset.mem_univ _)
      have := Finset.card_lt_card hsub; rw [hcard, Finset.card_univ, Fintype.card_fin] at this; exact this
    have hc_lt : c < ms := hcf_val ▸ cf.2
    have hdep_cf : D_s.tree.depth cf = D_s.tree.depth rk + 1 := D_s.tree.depth_eq_succ_of_parent hcf_par
    have hq_old : ∀ i < tail, (q.set tail c).getD i 0 = q.getD i 0 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hqL]; wr_omega),
        List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hqL]; wr_omega)]
    have hq_new : (q.set tail c).getD tail 0 = c := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hqL]; exact ht_lt), List.getElem_set_self]
    simp only [hc, true_and, ↓reduceIte]
    refine ⟨fun _ => ⟨hc_lt, ht_lt⟩, ht_lt, by rw [List.length_set, hqL], by rw [List.length_set, hdL],
      hq_old, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hit : i < tail
      · rw [hq_old i hit]; exact hq_lt i hit
      · have hi_eq : i = tail := by wr_omega
        rw [hi_eq, hq_new]; exact hc_lt
    · intro i hi j hj hij
      by_cases hit : i < tail <;> by_cases hjt : j < tail
      · rw [hq_old i hit, hq_old j hjt]; exact hq_inj i hit j hjt hij
      · have hj_eq : j = tail := by wr_omega
        rw [hq_old i hit, hj_eq, hq_new]; exact hcf_fresh i hit
      · have hi_eq : i = tail := by wr_omega
        rw [hi_eq, hq_new, hq_old j hjt]; exact (hcf_fresh j hjt).symm
      · wr_omega
    · intro x; constructor
      · rintro ⟨i, hi, hix⟩
        by_cases hit : i < tail
        · left; exact ⟨i, hit, by rwa [hq_old i hit] at hix⟩
        · have hi_eq : i = tail := by wr_omega
          rw [hi_eq, hq_new] at hix; right; exact hix.symm
      · rintro (⟨i, hit, hix⟩ | hxc)
        · exact ⟨i, by wr_omega, by rw [hq_old i hit]; exact hix⟩
        · exact ⟨tail, Nat.lt_succ_self tail, by rw [hq_new, hxc]⟩
    · intro i hi x hix
      by_cases hit : i < tail
      · rw [hq_old i hit] at hix
        have hne : x.1 ≠ c := by rw [← hix]; exact hcf_fresh i hit
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hdL]; exact x.2),
          List.getElem_set_ne hne.symm, ← List.getD_eq_getElem _ _ (by rw [hdL]; exact x.2)]
        exact hdep i hit x hix
      · have hi_eq : i = tail := by wr_omega
        rw [hi_eq, hq_new] at hix
        have hxcf : x = cf := Fin.ext (hix.symm.trans hcf_val.symm)
        rw [hxcf, hcf_val, List.getD_eq_getElem _ _ (by rw [List.length_set, hdL]; exact hc_lt),
          List.getElem_set_self, hdR, hdep_cf]
    · intro i hi j hj hij x y hix hjy
      by_cases hjt : j < tail
      · have hit : i < tail := by wr_omega
        rw [hq_old i hit] at hix; rw [hq_old j hjt] at hjy
        exact hmono i hit j hjt hij x y hix hjy
      · have hj_eq : j = tail := by wr_omega
        rw [hj_eq, hq_new] at hjy
        have hycf : y = cf := Fin.ext (hjy.symm.trans hcf_val.symm)
        rw [hycf, hdep_cf]
        by_cases hit : i < tail
        · rw [hq_old i hit] at hix; exact hmax i hit x hix
        · have hi_eq : i = tail := by wr_omega
          rw [hi_eq, hq_new] at hix
          have hxcf : x = cf := Fin.ext (hix.symm.trans hcf_val.symm)
          rw [hxcf, hdep_cf]
    · intro i hi x hix
      by_cases hit : i < tail
      · rw [hq_old i hit] at hix; exact hmax i hit x hix
      · have hi_eq : i = tail := by wr_omega
        rw [hi_eq, hq_new] at hix
        have hxcf : x = cf := Fin.ext (hix.symm.trans hcf_val.symm)
        rw [hxcf, hdep_cf]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
    exact ⟨fun h => absurd h hc, ht_le, hqL, hdL, fun _ _ => rfl, hq_lt, hq_inj,
      fun x => ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 hc⟩,
      hdep, hmono, hmax⟩

/-- Full semantic specification of `refGraftBfsSModel` on copied local arrays
`(locLeft, locRight, locBL, locBag)` (stride `B`, sentinel `localCap`): validates
`RefGraftBfsSValid` and proves exact `depS[r] = D_s.tree.depth r` for every `r : Fin ms` and
`mapV[v] = (D_s.topNode hDs hv).1 + 1` for every `v ∈ X`. -/
lemma refGraft_bfsS_spec {ms B localCap n : ℕ} {H : SimpleGraph ℕ} {X : Finset ℕ}
    {D_s : RootedTD (Fin ms)}
    {locLeft locRight locBL locBag queue0 depS0 mapV0 : List ℕ}
    (hDs : D_s.IsRootedTD H X)
    (h2ms : 2 * ms ≤ localCap)
    (hlL : locLeft.length = localCap) (hrL : locRight.length = localCap)
    (hblL : locBL.length = localCap) (hbfL : locBag.length = localCap * B)
    (hqL : queue0.length = ms) (hdL : depS0.length = ms) (hmvL : mapV0.length = n)
    (hXn : ∀ v ∈ X, v < n)
    (hmv0 : ∀ v ∈ X, mapV0.getD v 0 = 0)
    (hbag_r : ∀ r : Fin ms,
      locBL.getD r.1 0 = (D_s.bag r).card ∧ (D_s.bag r).card ≤ B ∧
      (flatRow locBag B r.1).take (locBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·))
    (hch_r : ∀ r : Fin ms,
      (locLeft.getD (ms + r.1) localCap < localCap →
        ∃ c : Fin ms, c.1 = locLeft.getD (ms + r.1) localCap ∧ D_s.tree.parent c = some r) ∧
      (locRight.getD (ms + r.1) localCap < localCap →
        ∃ c : Fin ms, c.1 = locRight.getD (ms + r.1) localCap ∧ D_s.tree.parent c = some r) ∧
      (locLeft.getD (ms + r.1) localCap < localCap → locRight.getD (ms + r.1) localCap < localCap →
        locLeft.getD (ms + r.1) localCap ≠ locRight.getD (ms + r.1) localCap) ∧
      (∀ c : Fin ms, D_s.tree.parent c = some r →
        c.1 = locLeft.getD (ms + r.1) localCap ∨ c.1 = locRight.getD (ms + r.1) localCap)) :
    let st0 := (1, queue0.set 0 D_s.tree.root.1, depS0.set D_s.tree.root.1 0, mapV0)
    let res := refGraftBfsSModel ms B localCap locLeft locRight locBL locBag ms st0
    RefGraftBfsSValid (RefGraftBfsSIn.mk ms D_s.tree.root.1 B localCap
      locLeft locRight locBL locBag queue0 depS0 mapV0) ∧
    res.1 = ms ∧ res.2.2.1.length = ms ∧ res.2.2.2.length = n ∧
    (∀ r : Fin ms, res.2.2.1.getD r.1 0 = D_s.tree.depth r) ∧
    (∀ v (hv : v ∈ X), res.2.2.2.getD v 0 = (D_s.topNode hDs hv).1 + 1) ∧
    (∀ v < n, v ∉ X → res.2.2.2.getD v 0 = mapV0.getD v 0) := by
  have hms_pos : 0 < ms := Fin.pos D_s.tree.root
  let st0 := (1, queue0.set 0 D_s.tree.root.1, depS0.set D_s.tree.root.1 0, mapV0)
  have hbag_mem : ∀ (r : Fin ms) (v : ℕ),
      (∃ j < locBL.getD r.1 0, (flatRow locBag B r.1).getD j 0 = v) ↔ v ∈ D_s.bag r := by
    intro r v
    obtain ⟨hbl, hcard, hsort⟩ := hbag_r r
    have hrow_len : (flatRow locBag B r.1).length = B :=
      flatRow_length hbfL (lt_of_lt_of_le (lt_of_lt_of_le r.2 (by wr_omega : ms ≤ 2 * ms)) h2ms)
    have htake_len : ((flatRow locBag B r.1).take (locBL.getD r.1 0)).length = locBL.getD r.1 0 := by
      rw [List.length_take, hrow_len]; wr_omega
    constructor
    · rintro ⟨j, hj, hjeq⟩
      have hj_take : j < ((flatRow locBag B r.1).take (locBL.getD r.1 0)).length := by wr_omega
      have h1 : (flatRow locBag B r.1).getD j 0 = ((flatRow locBag B r.1).take (locBL.getD r.1 0))[j]'hj_take := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hm : v ∈ (flatRow locBag B r.1).take (locBL.getD r.1 0) := by
        rw [← hjeq, h1]; exact List.getElem_mem hj_take
      rw [hsort, Finset.mem_sort] at hm; exact hm
    · intro hv
      rw [← Finset.mem_sort (· ≤ ·), ← hsort, List.mem_iff_getElem] at hv
      obtain ⟨j, hj, hjeq⟩ := hv
      have hj_bl : j < locBL.getD r.1 0 := by wr_omega
      refine ⟨j, hj_bl, ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), ← List.getElem_take (h := hj), hjeq]
  -- Helper: if S ⊆ Fin ms contains root and is closed under children of nodes in S, then S = univ.
  have hall_visited : ∀ (S : Finset (Fin ms)), D_s.tree.root ∈ S →
      (∀ x p : Fin ms, D_s.tree.parent x = some p → p ∈ S → x ∈ S) →
      ∀ x : Fin ms, x ∈ S := by
    intro S hrt hcl x
    have hgo : ∀ d (y : Fin ms), D_s.tree.depth y = d → y ∈ S := by
      intro d; induction d with
      | zero =>
        intro y hy
        rw [D_s.tree.depth_eq_zero_iff.mp hy]; exact hrt
      | succ d ih =>
        intro y hy
        cases hp : D_s.tree.parent y with
        | none =>
          have := D_s.tree.parent_eq_none_iff.mp hp
          rw [this, D_s.tree.depth_root] at hy; wr_omega
        | some p =>
          have hdp := D_s.tree.depth_eq_succ_of_parent hp
          exact hcl y p hp (ih p (by wr_omega))
    exact hgo (D_s.tree.depth x) x rfl
  -- Main BFS invariant by induction on k ≤ ms
  have hinv : ∀ k ≤ ms,
      let st := refGraftBfsSModel ms B localCap locLeft locRight locBL locBag k st0
      k ≤ st.1 ∧ st.1 ≤ ms ∧ (k < ms → k < st.1) ∧
      st.2.1.length = ms ∧ st.2.2.1.length = ms ∧ st.2.2.2.length = n ∧
      (∀ i < st.1, st.2.1.getD i 0 < ms) ∧
      (∀ i < st.1, ∀ j < st.1, i ≠ j → st.2.1.getD i 0 ≠ st.2.1.getD j 0) ∧
      (∀ x : Fin ms, (∃ i < st.1, st.2.1.getD i 0 = x.1) ↔
        x = D_s.tree.root ∨ ∃ p : Fin ms, D_s.tree.parent x = some p ∧ ∃ i < k, st.2.1.getD i 0 = p.1) ∧
      (∀ i < st.1, ∀ x : Fin ms, st.2.1.getD i 0 = x.1 → st.2.2.1.getD x.1 0 = D_s.tree.depth x) ∧
      (∀ i < st.1, ∀ j < st.1, i ≤ j → ∀ x y : Fin ms,
        st.2.1.getD i 0 = x.1 → st.2.1.getD j 0 = y.1 → D_s.tree.depth x ≤ D_s.tree.depth y) ∧
      (∀ v (hv : v ∈ X),
        (st.2.2.2.getD v 0 = 0 ∧ ∀ i < k, ∀ x : Fin ms, st.2.1.getD i 0 = x.1 → v ∉ D_s.bag x) ∨
        (st.2.2.2.getD v 0 = (D_s.topNode hDs hv).1 + 1 ∧ ∃ i < k, st.2.1.getD i 0 = (D_s.topNode hDs hv).1)) ∧
      (∀ v < n, v ∉ X → st.2.2.2.getD v 0 = mapV0.getD v 0) := by
    intro k; induction k with
    | zero =>
      intro _
      dsimp only [refGraftBfsSModel, st0]
      have hq0 : (queue0.set 0 D_s.tree.root.1).getD 0 0 = D_s.tree.root.1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hqL]; exact hms_pos), List.getElem_set_self]
      have hd0 : (depS0.set D_s.tree.root.1 0).getD D_s.tree.root.1 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hdL]; exact D_s.tree.root.2), List.getElem_set_self]
      refine ⟨Nat.zero_le 1, hms_pos, fun _ => Nat.zero_lt_one,
        by rw [List.length_set, hqL], by rw [List.length_set, hdL], hmvL,
        fun i hi => by
          have hi0 : i = 0 := by wr_omega
          rw [hi0, hq0]; exact D_s.tree.root.2,
        fun i hi j hj hij => by wr_omega,
        fun x => ⟨fun ⟨i, hi, hix⟩ => by
            have hi0 : i = 0 := by wr_omega
            rw [hi0, hq0] at hix; left; exact Fin.ext hix.symm,
          fun h => h.elim (fun hr => ⟨0, Nat.zero_lt_one, by rw [hq0, hr]⟩) fun ⟨_, _, i, hi, _⟩ => by wr_omega⟩,
        fun i hi x hix => by
          have hi0 : i = 0 := by wr_omega
          rw [hi0, hq0] at hix
          have hxr : x = D_s.tree.root := Fin.ext hix.symm
          rw [hxr, hd0, D_s.tree.depth_root],
        fun i hi j hj _ x y hix hjy => by
          have hi0 : i = 0 := by wr_omega
          have hj0 : j = 0 := by wr_omega
          rw [hi0, hq0] at hix; rw [hj0, hq0] at hjy
          have hxy : x = y := Fin.ext (hix.symm.trans hjy)
          rw [hxy],
        fun v hv => Or.inl ⟨hmv0 v hv, fun _ hi => by wr_omega⟩,
        fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk_le
      have hk_lt : k < ms := by wr_omega
      let st := refGraftBfsSModel ms B localCap locLeft locRight locBL locBag k st0
      obtain ⟨hkt_le, ht_le, hkt_lt_fn, hq_len, hd_len, hmv_len, hq_lt, hq_inj, hvis, hdep, hmono, hmv, hmv_out⟩ :=
        ih (Nat.le_of_lt hk_lt)
      have hk_lt_t : k < st.1 := hkt_lt_fn hk_lt
      let rk : Fin ms := ⟨st.2.1.getD k 0, hq_lt k hk_lt_t⟩
      have hrk_val : st.2.1.getD k 0 = rk.1 := rfl
      have hdR : st.2.2.1.getD rk.1 0 = D_s.tree.depth rk := hdep k hk_lt_t rk rfl
      -- Every currently queued node has depth ≤ depth(rk) + 1
      have hmax0 : ∀ i < st.1, ∀ x : Fin ms, st.2.1.getD i 0 = x.1 → D_s.tree.depth x ≤ D_s.tree.depth rk + 1 := by
        intro i hi x hix
        rcases (hvis x).mp ⟨i, hi, hix⟩ with rfl | ⟨p, hpx, ip, hip, hip_eq⟩
        · rw [D_s.tree.depth_root]; wr_omega
        · rw [D_s.tree.depth_eq_succ_of_parent hpx]
          have := hmono ip (lt_trans hip hk_lt_t) k hk_lt_t (le_of_lt hip) p rk hip_eq rfl
          wr_omega
      -- Every child of rk is NOT yet in st.2.1[0..st.1)
      have hchild_fresh : ∀ cf : Fin ms, D_s.tree.parent cf = some rk → ∀ i < st.1, st.2.1.getD i 0 ≠ cf.1 := by
        intro cf hpar i hi hcf_eq
        rcases (hvis cf).mp ⟨i, hi, hcf_eq⟩ with hrt | ⟨p, hp, ip, hip, hip_eq⟩
        · rw [hrt, D_s.tree.parent_root] at hpar; cases hpar
        · rw [hpar] at hp; injection hp with hprk; subst hprk
          exact hq_inj ip (lt_trans hip hk_lt_t) k hk_lt_t (ne_of_lt hip) hip_eq
      obtain ⟨hc1_ch, hc2_ch, hc12_ne, hch_surj⟩ := hch_r rk
      let c1 := locLeft.getD (ms + rk.1) localCap
      let c2 := locRight.getD (ms + rk.1) localCap
      -- Apply pushOne to c1
      have hp1 := refGraft_bfsS_pushOne (rk := rk) (c := c1) (dR := st.2.2.1.getD rk.1 0)
        hq_len hd_len ht_le hdR hq_lt hq_inj hdep hmono hmax0 fun hc1 => by
          obtain ⟨cf, hcf_v, hcf_p⟩ := hc1_ch hc1
          exact ⟨cf, hcf_v, hcf_p, fun i hi => by dsimp only [c1]; rw [← hcf_v]; exact hchild_fresh cf hcf_p i hi⟩
      let st1 := if c1 < localCap then (st.1 + 1, st.2.1.set st.1 c1, st.2.2.1.set c1 (st.2.2.1.getD rk.1 0 + 1))
        else (st.1, st.2.1, st.2.2.1)
      obtain ⟨_, ht1_le, hq1_len, hd1_len, hq1_old, hq1_lt, hq1_inj, hvis1, hdep1, hmono1, hmax1⟩ := hp1
      -- Apply pushOne to c2
      have hp2 := refGraft_bfsS_pushOne (rk := rk) (c := c2) (dR := st.2.2.1.getD rk.1 0)
        hq1_len hd1_len ht1_le hdR hq1_lt hq1_inj hdep1 hmono1 hmax1 fun hc2 => by
          obtain ⟨cf, hcf_v, hcf_p⟩ := hc2_ch hc2
          refine ⟨cf, hcf_v, hcf_p, fun i hi hq1_eq => ?_⟩
          rcases (hvis1 cf).mp ⟨i, hi, hq1_eq.trans hcf_v.symm⟩ with ⟨i0, hi0, hi0_eq⟩ | ⟨hc1, hcf_c1⟩
          · exact hchild_fresh cf hcf_p i0 hi0 hi0_eq
          · exact hc12_ne hc1 hc2 (hcf_c1.symm.trans hcf_v)
      let st2 := if c2 < localCap then (st1.1 + 1, st1.2.1.set st1.1 c2, st1.2.2.set c2 (st.2.2.1.getD rk.1 0 + 1))
        else (st1.1, st1.2.1, st1.2.2)
      obtain ⟨_, ht2_le, hq2_len, hd2_len, hq2_old, hq2_lt, hq2_inj, hvis2, hdep2, hmono2, _⟩ := hp2
      have ht_mono1 : st.1 ≤ st1.1 := by dsimp only [st1]; split_ifs <;> wr_omega
      have ht_mono2 : st1.1 ≤ st2.1 := by dsimp only [st2]; split_ifs <;> wr_omega
      have hq2_prefix : ∀ i < st.1, st2.2.1.getD i 0 = st.2.1.getD i 0 := fun i hi =>
        (hq2_old i (lt_of_lt_of_le hi ht_mono1)).trans (hq1_old i hi)
      -- Exact visited set at k + 1
      have hvis_next : ∀ x : Fin ms, (∃ i < st2.1, st2.2.1.getD i 0 = x.1) ↔
          x = D_s.tree.root ∨ ∃ p : Fin ms, D_s.tree.parent x = some p ∧ ∃ i < k + 1, st2.2.1.getD i 0 = p.1 := by
        intro x
        rw [hvis2, hvis1, hvis]
        constructor
        · rintro (((rfl | ⟨p, hp, ip, hip, hip_eq⟩) | ⟨hc1, hx1⟩) | ⟨hc2, hx2⟩)
          · left; rfl
          · right; exact ⟨p, hp, ip, by wr_omega, (hq2_prefix ip (lt_trans hip hk_lt_t)).trans hip_eq⟩
          · obtain ⟨cf, hcf_v, hcf_p⟩ := hc1_ch hc1
            have : x = cf := Fin.ext (hx1.trans hcf_v.symm)
            subst this; right; exact ⟨rk, hcf_p, k, Nat.lt_succ_self k, hq2_prefix k hk_lt_t⟩
          · obtain ⟨cf, hcf_v, hcf_p⟩ := hc2_ch hc2
            have : x = cf := Fin.ext (hx2.trans hcf_v.symm)
            subst this; right; exact ⟨rk, hcf_p, k, Nat.lt_succ_self k, hq2_prefix k hk_lt_t⟩
        · rintro (rfl | ⟨p, hp, ip, hip, hip_eq⟩)
          · left; left; left; rfl
          · by_cases hipk : ip < k
            · left; left; right
              exact ⟨p, hp, ip, hipk, (hq2_prefix ip (lt_trans hipk hk_lt_t)).symm.trans hip_eq⟩
            · have hip_k : ip = k := by wr_omega
              rw [hip_k] at hip_eq
              have hprk : p = rk := Fin.ext (hip_eq.symm.trans (hq2_prefix k hk_lt_t))
              subst hprk
              rcases hch_surj x hp with hxL | hxR
              · left; right; exact ⟨by dsimp only [c1]; rw [← hxL]; exact lt_of_lt_of_le (lt_of_lt_of_le x.2 (by wr_omega : ms ≤ 2 * ms)) h2ms, hxL⟩
              · right; exact ⟨by dsimp only [c2]; rw [← hxR]; exact lt_of_lt_of_le (lt_of_lt_of_le x.2 (by wr_omega : ms ≤ 2 * ms)) h2ms, hxR⟩
      -- Prove k + 1 < st2.1 when k + 1 < ms
      have hk1_lt_t2 : k + 1 < ms → k + 1 < st2.1 := by
        intro hk1_ms
        by_contra hnot
        have ht2_eq : st2.1 = k + 1 := by wr_omega
        let S : Finset (Fin ms) := (Finset.range (k + 1)).image fun i =>
          if h : i < st2.1 then ⟨st2.2.1.getD i 0, hq2_lt i h⟩ else D_s.tree.root
        have hmemS : ∀ x : Fin ms, x ∈ S ↔ ∃ i < st2.1, st2.2.1.getD i 0 = x.1 := fun x => by
          constructor
          · intro hm; obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hm
            have hi' : i < st2.1 := by rw [ht2_eq]; exact Finset.mem_range.mp hi
            simp only [hi', ↓reduceDIte] at hie
            exact ⟨i, hi', congrArg Fin.val hie⟩
          · rintro ⟨i, hi, hix⟩
            refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by wr_omega), ?_⟩
            simp only [hi, ↓reduceDIte]; exact Fin.ext hix
        have hS_univ : ∀ x : Fin ms, x ∈ S := hall_visited S
          ((hmemS _).mpr ((hvis_next _).mpr (Or.inl rfl)))
          fun x p hpx hpS => (hmemS x).mpr ((hvis_next x).mpr (Or.inr ⟨p, hpx, by
            obtain ⟨i, hi, hip⟩ := (hmemS p).mp hpS; exact ⟨i, by wr_omega, hip⟩⟩))
        have hcard_le : S.card ≤ k + 1 := le_trans Finset.card_image_le (by rw [Finset.card_range])
        have hS_eq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS_univ
        rw [hS_eq, Finset.card_univ, Fintype.card_fin] at hcard_le; wr_omega
      -- Now handle mapV update at step k
      let mv1 := refGraftMarkBagTopModel (flatRow locBag B rk.1) (rk.1 + 1) (locBL.getD rk.1 0) st.2.2.2
      have hmv1_len : mv1.length = n := (refGraftMarkBagTopModel_length ..).trans hmv_len
      have hmv1_get : ∀ v < n, mv1.getD v 0 =
          if st.2.2.2.getD v 0 = 0 ∧ v ∈ D_s.bag rk then rk.1 + 1 else st.2.2.2.getD v 0 := fun v hv => by
        rw [refGraftMarkBagTopModel_getD _ _ _ _ v (by rw [hmv_len]; exact hv)]
        simp only [hbag_mem rk v]
      have hmv_next : ∀ v (hv : v ∈ X),
          (mv1.getD v 0 = 0 ∧ ∀ i < k + 1, ∀ x : Fin ms, st2.2.1.getD i 0 = x.1 → v ∉ D_s.bag x) ∨
          (mv1.getD v 0 = (D_s.topNode hDs hv).1 + 1 ∧ ∃ i < k + 1, st2.2.1.getD i 0 = (D_s.topNode hDs hv).1) := by
        intro v hv
        rw [hmv1_get v (hXn v hv)]
        rcases hmv v hv with ⟨hv0, hnone⟩ | ⟨hvtop, it, hit, hit_eq⟩
        · by_cases hvr : v ∈ D_s.bag rk
          · -- rk is the FIRST node in BFS containing v, so rk = topNode v!
            have hrk_top : rk = D_s.topNode hDs hv := by
              have hanc : D_s.tree.Ancestor (D_s.topNode hDs hv) rk := D_s.topNode_ancestor_of_mem_bag hDs hv hvr
              by_contra hne
              have hstep_none : ∀ m, D_s.tree.step^[m] none = none := by
                intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
              have htop_vis : ∀ m (x y : Fin ms), D_s.tree.step^[m] (some y) = some x →
                  (∃ i < st.1, st.2.1.getD i 0 = y.1) → 0 < m → ∃ i < k, st.2.1.getD i 0 = x.1 := by
                intro m; induction m with
                | zero => intro _ _ _ _ h; wr_omega
                | succ m ih_m =>
                  intro x y hm hy _
                  rw [Function.iterate_succ_apply] at hm
                  rcases (hvis y).mp hy with hrt | ⟨p, hp, ip, hip, hip_eq⟩
                  · have hsy : D_s.tree.step (some y) = none := by rw [hrt]; exact D_s.tree.parent_root
                    rw [hsy, hstep_none] at hm; cases hm
                  · have hsy : D_s.tree.step (some y) = some p := hp
                    rw [hsy] at hm
                    cases m with
                    | zero =>
                      dsimp only [Function.iterate_zero, id_eq] at hm
                      injection hm with hpx; subst hpx; exact ⟨ip, hip, hip_eq⟩
                    | succ m' => exact ih_m x p hm ⟨ip, lt_trans hip hk_lt_t, hip_eq⟩ (Nat.succ_pos m')
              obtain ⟨m, hm⟩ := hanc
              have hm_pos : 0 < m := by
                cases m with
                | zero => dsimp only [Function.iterate_zero, id_eq] at hm; injection hm with heq; exact absurd heq hne
                | succ m' => exact Nat.succ_pos m'
              obtain ⟨itop, hitop, hitop_eq⟩ := htop_vis m (D_s.topNode hDs hv) rk hm ⟨k, hk_lt_t, rfl⟩ hm_pos
              exact hnone itop hitop (D_s.topNode hDs hv) hitop_eq (D_s.topNode_mem_bag hDs hv)
            right
            rw [ite_eq_left_iff.mpr fun h => absurd ⟨hv0, hvr⟩ h, ← hrk_top]
            exact ⟨rfl, k, Nat.lt_succ_self k, hq2_prefix k hk_lt_t⟩
          · left
            rw [ite_eq_right_iff.mpr fun h => absurd h.2 hvr]
            refine ⟨hv0, fun i hi x hix => ?_⟩
            by_cases hik : i < k
            · exact hnone i hik x ((hq2_prefix i (lt_trans hik hk_lt_t)).symm.trans hix)
            · have hi_eq : i = k := by wr_omega
              rw [hi_eq] at hix
              have hxrk : x = rk := Fin.ext (hix.symm.trans (hq2_prefix k hk_lt_t))
              rwa [hxrk]
        · right
          rw [ite_eq_right_iff.mpr fun h => by rw [hvtop] at h; wr_omega]
          exact ⟨hvtop, it, by wr_omega, (hq2_prefix it (lt_trans hit hk_lt_t)).trans hit_eq⟩
      have hmv_out_next : ∀ v < n, v ∉ X → mv1.getD v 0 = mapV0.getD v 0 := fun v hv hvX => by
        rw [hmv1_get v hv, ite_eq_right_iff.mpr fun h => absurd (hDs.1 rk h.2) hvX]
        exact hmv_out v hv hvX
      change let res := refGraftBfsSStepModel ms B localCap locLeft locRight locBL locBag k st; _
      have hstep_eq : refGraftBfsSStepModel ms B localCap locLeft locRight locBL locBag k st =
          (st2.1, st2.2.1, st2.2.2, mv1) := rfl
      rw [hstep_eq]
      exact ⟨Nat.le_trans hk_lt_t (le_trans ht_mono1 ht_mono2), ht2_le, hk1_lt_t2, hq2_len, hd2_len, hmv1_len,
        hq2_lt, hq2_inj, hvis_next, hdep2, hmono2, hmv_next, hmv_out_next⟩
  -- Specialize at k = ms
  obtain ⟨hms_le, hle_ms, _, hq_fin, hd_fin, hmv_fin, hq_lt_fin, _, hvis_fin, hdep_fin, _, hmv_fin_X, hmv_fin_out⟩ :=
    hinv ms le_rfl
  have hfin_tail : (refGraftBfsSModel ms B localCap locLeft locRight locBL locBag ms st0).1 = ms :=
    le_antisymm hle_ms hms_le
  -- Every x : Fin ms is visited in the final queue!
  have hall_fin : ∀ x : Fin ms, ∃ i < ms,
      (refGraftBfsSModel ms B localCap locLeft locRight locBL locBag ms st0).2.1.getD i 0 = x.1 := by
    let res := refGraftBfsSModel ms B localCap locLeft locRight locBL locBag ms st0
    have hres_t : res.1 = ms := hfin_tail
    let S : Finset (Fin ms) := (Finset.range ms).image fun i =>
      if h : i < res.1 then ⟨res.2.1.getD i 0, hq_lt_fin i h⟩ else D_s.tree.root
    have hmemS : ∀ x : Fin ms, x ∈ S ↔ ∃ i < res.1, res.2.1.getD i 0 = x.1 := fun x => by
      constructor
      · intro hm; obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hm
        have hi' : i < res.1 := by rw [hres_t]; exact Finset.mem_range.mp hi
        simp only [hi', ↓reduceDIte] at hie
        exact ⟨i, hi', congrArg Fin.val hie⟩
      · rintro ⟨i, hi, hix⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by rw [← hres_t]; exact hi), ?_⟩
        simp only [hi, ↓reduceDIte]; exact Fin.ext hix
    have hS_all := hall_visited S
      ((hmemS _).mpr ((hvis_fin _).mpr (Or.inl rfl)))
      fun x p hpx hpS => (hmemS x).mpr ((hvis_fin x).mpr (Or.inr ⟨p, hpx, by
        obtain ⟨i, hi, hip⟩ := (hmemS p).mp hpS; exact ⟨i, by rw [← hres_t]; exact hi, hip⟩⟩))
    intro x
    obtain ⟨i, hi, hix⟩ := (hmemS x).mp (hS_all x)
    exact ⟨i, by rw [← hres_t]; exact hi, hix⟩
  -- Helper: D_s.tree.depth rk < ms for any rk : Fin ms
  have hdepth_lt_ms : ∀ u : Fin ms, D_s.tree.depth u < ms := by
    intro u
    have hsome : ∀ j ≤ D_s.tree.depth u, ∃ w : Fin ms, D_s.tree.step^[j] (some u) = some w ∧
        D_s.tree.depth w = D_s.tree.depth u - j := by
      intro j hj
      have hreach := D_s.tree.step_depth u
      have hsplit : D_s.tree.step^[D_s.tree.depth u - j] (D_s.tree.step^[j] (some u)) = some D_s.tree.root := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]; exact hreach
      cases hval : D_s.tree.step^[j] (some u) with
      | none =>
        have hnone : ∀ m, D_s.tree.step^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
        rw [hval, hnone] at hsplit; cases hsplit
      | some w =>
        rw [hval] at hsplit
        exact ⟨w, rfl, D_s.tree.depth_eq_of_reaches hsplit⟩
    let S : Finset (Fin ms) := (Finset.range (D_s.tree.depth u + 1)).image fun j =>
      if h : j ≤ D_s.tree.depth u then (hsome j h).choose else u
    have hcard : S.card = D_s.tree.depth u + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' : a ≤ D_s.tree.depth u := by have := Finset.mem_range.mp ha; wr_omega
      have hb' : b ≤ D_s.tree.depth u := by have := Finset.mem_range.mp hb; wr_omega
      simp only [ha', hb', ↓reduceDIte] at hab
      have hda := (hsome a ha').choose_spec.2
      have hdb := (hsome b hb').choose_spec.2
      rw [hab] at hda; wr_omega
    have hle : S.card ≤ ms := by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
    wr_omega
  -- Validate RefGraftBfsSValid
  have hvalid : RefGraftBfsSValid (RefGraftBfsSIn.mk ms D_s.tree.root.1 B localCap
      locLeft locRight locBL locBag queue0 depS0 mapV0) := by
    rw [RefGraftBfsSValid_def]
    refine ⟨hms_pos, D_s.tree.root.2, h2ms, hlL, hrL, hblL, hbfL, hqL, hdL, fun k hk => ?_, hfin_tail⟩
    let st := refGraftBfsSModel ms B localCap locLeft locRight locBL locBag k st0
    obtain ⟨_, ht_le, hkt_lt_fn, hq_len, hd_len, _, hq_lt, hq_inj, hvis, hdep, hmono, _, _⟩ := hinv k (le_of_lt hk)
    have hk_lt_t : k < st.1 := hkt_lt_fn hk
    let rk : Fin ms := ⟨st.2.1.getD k 0, hq_lt k hk_lt_t⟩
    obtain ⟨hbl_r, hcard_r, _⟩ := hbag_r rk
    obtain ⟨hc1_ch, hc2_ch, hc12_ne, _⟩ := hch_r rk
    have hdep_rk : st.2.2.1.getD rk.1 0 = D_s.tree.depth rk := hdep k hk_lt_t rk rfl
    have hmax0 : ∀ i < st.1, ∀ x : Fin ms, st.2.1.getD i 0 = x.1 → D_s.tree.depth x ≤ D_s.tree.depth rk + 1 := by
      intro i hi x hix
      rcases (hvis x).mp ⟨i, hi, hix⟩ with rfl | ⟨p, hpx, ip, hip, hip_eq⟩
      · rw [D_s.tree.depth_root]; wr_omega
      · rw [D_s.tree.depth_eq_succ_of_parent hpx]
        have := hmono ip (lt_trans hip hk_lt_t) k hk_lt_t (le_of_lt hip) p rk hip_eq rfl
        wr_omega
    have hchild_fresh : ∀ cf : Fin ms, D_s.tree.parent cf = some rk → ∀ i < st.1, st.2.1.getD i 0 ≠ cf.1 := by
      intro cf hpar i hi hcf_eq
      rcases (hvis cf).mp ⟨i, hi, hcf_eq⟩ with hrt | ⟨p, hp, ip, hip, hip_eq⟩
      · rw [hrt, D_s.tree.parent_root] at hpar; cases hpar
      · rw [hpar] at hp; injection hp with hprk; subst hprk
        exact hq_inj ip (lt_trans hip hk_lt_t) k hk_lt_t (ne_of_lt hip) hip_eq
    have hp1 := refGraft_bfsS_pushOne (rk := rk) (c := locLeft.getD (ms + rk.1) localCap)
      (dR := st.2.2.1.getD rk.1 0) hq_len hd_len ht_le hdep_rk hq_lt hq_inj hdep hmono hmax0 fun hc1 => by
        obtain ⟨cf, hcf_v, hcf_p⟩ := hc1_ch hc1
        exact ⟨cf, hcf_v, hcf_p, fun i hi => by rw [← hcf_v]; exact hchild_fresh cf hcf_p i hi⟩
    have hp2 := refGraft_bfsS_pushOne (rk := rk) (c := locRight.getD (ms + rk.1) localCap)
      (dR := st.2.2.1.getD rk.1 0) hp1.2.2.1 hp1.2.2.2.1 hp1.2.1 hdep_rk hp1.2.2.2.2.2.1
      hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2.2.2 fun hc2 => by
        obtain ⟨cf, hcf_v, hcf_p⟩ := hc2_ch hc2
        refine ⟨cf, hcf_v, hcf_p, fun i hi hq1_eq => ?_⟩
        rcases (hp1.2.2.2.2.2.2.2.1 cf).mp ⟨i, hi, hq1_eq.trans hcf_v.symm⟩ with ⟨i0, hi0, hi0_eq⟩ | ⟨hc1, hcf_c1⟩
        · exact hchild_fresh cf hcf_p i0 hi0 hi0_eq
        · exact hc12_ne hc1 hc2 (hcf_c1.symm.trans hcf_v)
    refine ⟨hk_lt_t, ht_le, rk.2, by rw [hbl_r]; exact hcard_r, fun j hj => ?_, ?_, hp1.1, ?_⟩
    · rw [hmvL]; exact hXn _ (hDs.1 rk ((hbag_mem rk _).mp ⟨j, hj, rfl⟩))
    · rw [hdep_rk]; exact hdepth_lt_ms rk
    · intro hc2
      obtain ⟨h2a, h2b⟩ := hp2.1 hc2
      refine ⟨h2a, ?_⟩
      change (if locLeft.getD (ms + rk.1) localCap < localCap then st.1 + 1 else st.1) < ms
      by_cases hc1 : locLeft.getD (ms + rk.1) localCap < localCap
      · rw [ite_eq_left_iff.mpr fun h => absurd hc1 h] at h2b ⊢; exact h2b
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc1] at h2b ⊢; exact h2b
  refine ⟨hvalid, hfin_tail, hd_fin, hmv_fin, ?_, ?_, hmv_fin_out⟩
  · intro r
    obtain ⟨i, hi, hir⟩ := hall_fin r
    exact hdep_fin i (by wr_omega) r hir
  · intro v hv
    rcases hmv_fin_X v hv with ⟨_, hnone⟩ | ⟨hvtop, _⟩
    · exfalso
      obtain ⟨i, hi, hit⟩ := hall_fin (D_s.topNode hDs hv)
      exact hnone i hi (D_s.topNode hDs hv) hit (D_s.topNode_mem_bag hDs hv)
    · exact hvtop

end RefGraftBfsSBridge2

end MinorDecomp.Dyn
