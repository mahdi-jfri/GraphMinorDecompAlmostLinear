module

public import MinorDecomp.Dyn.WramRefineGraftBridge2e
public import MinorDecomp.Dyn.WramRefineGraftTree1
public import MinorDecomp.Dyn.WramRefineGraftTree2a
public import MinorDecomp.Dyn.WramRefineExpandMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3a Pure Semantic Bridge (Part 1): `D_X` Copy & `mapV` Clear/Mark Helpers (`WramRefineGraftBridge3a`)

Bridges the first part of Phase 3a pure WRAM models (`refGraftCopyDXMetaModel`,
`refGraftCopyDXBagsModel`, `refGraftClearMapVSModel`, and `refGraftMarkBagTopModel`) to the
expanded prefix tree decomposition `DX := expandedTD` of `WramRefineExpandMath`:

* **Section 1 (`D_X` rows, children, metadata & bag copy):** Proves that every node `u : Fin mX`
  of `expandedTD` has strictly sorted bag prefix `(flatRow xBag B u.1).take (xBL[u]) = (DX.bag u).sort`,
  exact parent/child array characterization, exact `refGraftCopyDXMetaModel` remapping `capX ↦ localCap`,
  and exact zero-padded `encodeBagRow B (DX.bag u)` after `refGraftCopyDXBagsModel`.
* **Section 2 (`mapV` clear and bag-top marking helpers):** Proves
  `refGraftMarkBagTopModel_getD`, feeding into `refGraft_bfsS_spec` in `WramRefineGraftBridge3b`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: `D_X` Row Sorting, Children, Metadata Copy & Bag Copy -/

section RefGraftDXCopyBridge

/-- Filtering a strictly increasing list by a bitmask preserves `Pairwise (· < ·)`. -/
lemma maskSubList_pairwise {src : List ℕ} {m : ℕ} (hpw : src.Pairwise (· < ·)) :
    (maskSubList src m).Pairwise (· < ·) := by
  unfold maskSubList
  have hrange : (List.range src.length).Pairwise (· < ·) := List.pairwise_lt_range
  have h1 : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ i ∈ l, i < src.length) →
      (l.filterMap fun i => if (m >>> i) &&& 1 = 1 then some (src.getD i 0) else none).Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons a t ih =>
      intro hlt hdom
      rw [List.pairwise_cons] at hlt
      have ha : a < src.length := hdom a (List.mem_cons_self ..)
      have ht_dom : ∀ i ∈ t, i < src.length := fun i hi => hdom i (List.mem_cons_of_mem _ hi)
      have iht := ih hlt.2 ht_dom
      dsimp only [List.filterMap]
      split_ifs with hb
      · rw [List.pairwise_cons]
        refine ⟨?_, iht⟩
        intro y hy
        rw [List.mem_filterMap] at hy
        rcases hy with ⟨j, hj, hopt⟩
        split_ifs at hopt with hbj
        injection hopt with hy_eq
        have hj_lt : j < src.length := ht_dom j hj
        rw [← hy_eq, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hj_lt]
        exact List.pairwise_iff_getElem.mp hpw a j ha hj_lt (hlt.1 j hj)
      · exact iht
  exact h1 (List.range src.length) hrange (fun _ hi => List.mem_range.mp hi)

/-- Every node `u : Fin mX` of `expandedTD` has `xBL[u] = (DX.bag u).card ≤ B` and its prefix of
`flatRow xBag B u` equals `(DX.bag u).sort (· ≤ ·)`. -/
lemma expandedTD_row_sort {ms B capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s B capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (u : Fin (expandSubBase inBL ms ms)) :
    let DX := expandedTD hIn hExp hmX_le
    xBL.getD u.1 0 = (DX.bag u).card ∧ (DX.bag u).card ≤ B ∧
    (flatRow xBag B u.1).take (xBL.getD u.1 0) = (DX.bag u).sort (· ≤ ·) := by
  intro DX
  have htake_eq_encode : ∀ (r : Fin ms),
      (flatRow inBag B r.1).take (inBL.getD r.1 0) = (D_s.bag r).sort (· ≤ ·) := fun r => by
    have hin_r := hIn.2.2.2.2.2.2 r
    rw [hin_r.2.1, hin_r.2.2.1]
    unfold encodeBagRow
    exact List.take_left' (Finset.length_sort _)
  by_cases h1 : u.1 < ms
  · let r : Fin ms := ⟨u.1, h1⟩
    have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
    have hin_r := hIn.2.2.2.2.2.2 r
    have hbag_u : DX.bag u = D_s.bag r := expandedTD_bag_upper hIn hExp hmX_le r
    rw [hbag_u, hinv_r.2.2.2.2.1, hinv_r.2.2.2.2.2.1, hin_r.2.1]
    exact ⟨rfl, hin_r.1, by rw [← hin_r.2.1]; exact htake_eq_encode r⟩
  · by_cases h2 : u.1 < 2 * ms
    · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
      have hu_eq : ms + r.1 = u.1 := by dsimp only [r]; wr_omega
      have hinv_r := hExp.2.2.2.2.2.2 r.1 r.2
      have hin_r := hIn.2.2.2.2.2.2 r
      have hbag_u : DX.bag u = D_s.bag r := by
        have hfin : u = ⟨ms + r.1, lt_of_lt_of_le (by have := r.2; wr_omega) (expandSubBase_ge inBL ms ms)⟩ :=
          Fin.ext hu_eq.symm
        rw [hfin]; exact expandedTD_bag_lower hIn hExp hmX_le r
      rw [hbag_u, ← hu_eq, hinv_r.2.2.2.2.2.2.2.2.2.1, hinv_r.2.2.2.2.2.2.2.2.2.2.1, hin_r.2.1]
      exact ⟨rfl, hin_r.1, by rw [← hin_r.2.1]; exact htake_eq_encode r⟩
    · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
      wr_set rIdx := hex.choose
      have hr_lt : rIdx < ms := hex.choose_spec.1
      let r : Fin ms := ⟨rIdx, hr_lt⟩
      have hinv_r := hExp.2.2.2.2.2.2 rIdx hr_lt
      have hin_r := hIn.2.2.2.2.2.2 r
      wr_set j := u.1 - expandSubBase inBL ms rIdx
      have hj_lt : j < 2 ^ (inBL.getD rIdx 0 + 1) - 1 := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
      have hu_eq : expandSubBase inBL ms rIdx + j = u.1 := Nat.add_sub_of_le hex.choose_spec.2.1
      have hsub := hinv_r.2.2.2.2.2.2.2.2.2.2.2 j hj_lt
      wr_set sb := maskSubList ((flatRow inBag B rIdx).take (inBL.getD rIdx 0)) (subsetNodeMask (inBL.getD rIdx 0) j)
      have hsrc_sort : (flatRow inBag B rIdx).take (inBL.getD rIdx 0) = (D_s.bag r).sort (· ≤ ·) :=
        htake_eq_encode r
      have hsb_pw : sb.Pairwise (· < ·) := by
        dsimp only [sb]; rw [hsrc_sort]
        exact maskSubList_pairwise (List.Pairwise.imp (fun {a b} h => lt_of_le_of_ne h.1 h.2)
          ((Finset.pairwise_sort (D_s.bag r) (· ≤ ·)).and (Finset.sort_nodup (D_s.bag r) (· ≤ ·))))
      have hbag_eq : DX.bag u = sb.toFinset := by
        dsimp only [DX, expandedTD]
        rw [← hu_eq, hsub.2.2.2.1, hsub.2.2.2.2]
      have hsb_sort : sb = (DX.bag u).sort (· ≤ ·) :=
        refGraft_eq_finset_sort_of_pairwise hsb_pw (fun x => by rw [hbag_eq, List.mem_toFinset])
      have hlen_eq : sb.length = (DX.bag u).card := by
        rw [hsb_sort, Finset.length_sort]
      have hcard_le : (DX.bag u).card ≤ B := by
        have hsub_bag : DX.bag u ⊆ D_s.bag r := by
          intro v hv; rw [hbag_eq, List.mem_toFinset] at hv
          have := mem_maskSubList_subset hv
          rwa [hsrc_sort, Finset.mem_sort] at this
        exact le_trans (Finset.card_le_card hsub_bag) hin_r.1
      rw [← hu_eq, hsub.2.2.2.1, hsub.2.2.2.2]
      exact ⟨hlen_eq, hcard_le, hsb_sort⟩

/-- Exact parent/child array characterization of `expandedTD` in `(xPar, xLeft, xRight)`. -/
lemma expandedTD_children_eq {ms BX capIn capX : ℕ} {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (u : Fin (expandSubBase inBL ms ms)) :
    let DX := expandedTD hIn hExp hmX_le
    (match DX.tree.parent u with
      | none => xPar.getD u.1 capX = capX
      | some p => xPar.getD u.1 capX = p.1) ∧
    (xLeft.getD u.1 capX < capX → ∃ c : Fin (expandSubBase inBL ms ms),
      c.1 = xLeft.getD u.1 capX ∧ DX.tree.parent c = some u) ∧
    (xRight.getD u.1 capX < capX → ∃ c : Fin (expandSubBase inBL ms ms),
      c.1 = xRight.getD u.1 capX ∧ DX.tree.parent c = some u) ∧
    (∀ c : Fin (expandSubBase inBL ms ms), DX.tree.parent c = some u →
      c.1 = xLeft.getD u.1 capX ∨ c.1 = xRight.getD u.1 capX) := by
  intro DX
  let mX := expandSubBase inBL ms ms
  have h2ms_le : 2 * ms ≤ mX := expandSubBase_ge inBL ms ms
  have hpar_iff : ∀ (c p : Fin mX), DX.tree.parent c = some p ↔ xPar.getD c.1 capX = p.1 := fun c p => by
    change expandedParent hIn hExp c = some p ↔ xPar.getD c.1 capX = p.1
    unfold expandedParent
    constructor
    · intro h
      dsimp only at h
      split_ifs at h with hlt
      exact congrArg Fin.val (Option.some.inj h)
    · intro h
      have hlt : xPar.getD c.1 capX < mX := by rw [h]; exact p.2
      dsimp only
      rw [dite_eq_left hlt]
      exact congrArg some (Fin.ext h)
  -- 1. Parent match
  have hpar_u : match DX.tree.parent u with
      | none => xPar.getD u.1 capX = capX
      | some p => xPar.getD u.1 capX = p.1 := by
    cases hp : DX.tree.parent u with
    | some p => exact (hpar_iff u p).mp hp
    | none =>
      by_cases hrt : u.1 = D_s.tree.root.1
      · have hinv := hExp.2.2.2.2.2.2 D_s.tree.root.1 D_s.tree.root.2
        have hin := (hIn.2.2.2.2.2.2 D_s.tree.root).2.2.2.1
        rw [D_s.tree.parent_root] at hin
        rw [hrt, hinv.2.1, hin]; simp
      · obtain ⟨p, hp', _⟩ := (expandedParent_lt_mX hIn hExp hmX_le u).2 hrt
        change expandedParent hIn hExp u = none at hp
        rw [hp'] at hp; cases hp
  refine ⟨hpar_u, ?_, ?_, ?_⟩
  · -- 2. Left child
    intro hl
    by_cases h1 : u.1 < ms
    · have hinv := hExp.2.2.2.2.2.2 u.1 h1
      rw [hinv.2.2.1]
      refine ⟨⟨ms + u.1, by wr_omega⟩, rfl, (hpar_iff _ u).mpr hinv.2.2.2.2.2.2.1⟩
    · by_cases h2 : u.1 < 2 * ms
      · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
        have hu_eq : ms + r.1 = u.1 := by dsimp only [r]; wr_omega
        have hinv := hExp.2.2.2.2.2.2 r.1 r.2
        have hin := hIn.2.2.2.2.2.2 r
        rw [← hu_eq, hinv.2.2.2.2.2.2.2.1] at hl ⊢
        split_ifs at hl ⊢ with hl_in
        · obtain ⟨c, hc_eq, hc_par⟩ := hin.2.2.2.2.1 hl_in
          have hinv_c := hExp.2.2.2.2.2.2 c.1 c.2
          have hin_c := (hIn.2.2.2.2.2.2 c).2.2.2.1
          rw [hc_par] at hin_c
          have hr_cap : r.1 < capIn := lt_of_lt_of_le r.2 hIn.1
          refine ⟨⟨c.1, by have := c.2; wr_omega⟩, hc_eq, (hpar_iff _ u).mpr ?_⟩
          rw [hinv_c.2.1, hin_c, ite_eq_left_iff.mpr fun h => absurd hr_cap h, hu_eq]
        · wr_omega
      · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
        wr_set rIdx := hex.choose
        have hr_lt : rIdx < ms := hex.choose_spec.1
        wr_set j := u.1 - expandSubBase inBL ms rIdx
        have hj_lt : j < 2 ^ (inBL.getD rIdx 0 + 1) - 1 := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
        have hu_eq : expandSubBase inBL ms rIdx + j = u.1 := Nat.add_sub_of_le hex.choose_spec.2.1
        have hinv := hExp.2.2.2.2.2.2 rIdx hr_lt
        have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 j hj_lt
        rw [← hu_eq, hsub.2.1] at hl ⊢
        split_ifs at hl ⊢ with h2j
        · have hc_lt : expandSubBase inBL ms rIdx + (2 * j + 1) < mX := expandSubBase_slot_lt inBL hr_lt h2j
          have hsub_c := hinv.2.2.2.2.2.2.2.2.2.2.2 (2 * j + 1) h2j
          refine ⟨⟨_, hc_lt⟩, rfl, (hpar_iff _ u).mpr ?_⟩
          rw [hsub_c.1]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hdiv : (2 * j + 1 - 1) / 2 = j := by wr_omega
          rw [hdiv, hu_eq]
        · wr_omega
  · -- 3. Right child
    intro hr
    by_cases h1 : u.1 < ms
    · have hinv := hExp.2.2.2.2.2.2 u.1 h1
      have hpos : 0 < 2 ^ (inBL.getD u.1 0 + 1) - 1 := by
        have := Nat.two_pow_pos (inBL.getD u.1 0); rw [Nat.pow_succ]; wr_omega
      have hbase_lt : expandSubBase inBL ms u.1 < mX := expandSubBase_slot_lt inBL h1 hpos
      have hsub0 := hinv.2.2.2.2.2.2.2.2.2.2.2 0 hpos
      rw [hinv.2.2.2.1]
      refine ⟨⟨expandSubBase inBL ms u.1, hbase_lt⟩, rfl, (hpar_iff _ u).mpr ?_⟩
      have := hsub0.1; simp only [Nat.add_zero, ↓reduceIte] at this; exact this
    · by_cases h2 : u.1 < 2 * ms
      · let r : Fin ms := ⟨u.1 - ms, by wr_omega⟩
        have hu_eq : ms + r.1 = u.1 := by dsimp only [r]; wr_omega
        have hinv := hExp.2.2.2.2.2.2 r.1 r.2
        have hin := hIn.2.2.2.2.2.2 r
        rw [← hu_eq, hinv.2.2.2.2.2.2.2.2.1] at hr ⊢
        split_ifs at hr ⊢ with hr_in
        · obtain ⟨c, hc_eq, hc_par⟩ := hin.2.2.2.2.2.1 hr_in
          have hinv_c := hExp.2.2.2.2.2.2 c.1 c.2
          have hin_c := (hIn.2.2.2.2.2.2 c).2.2.2.1
          rw [hc_par] at hin_c
          have hr_cap : r.1 < capIn := lt_of_lt_of_le r.2 hIn.1
          refine ⟨⟨c.1, by have := c.2; wr_omega⟩, hc_eq, (hpar_iff _ u).mpr ?_⟩
          rw [hinv_c.2.1, hin_c, ite_eq_left_iff.mpr fun h => absurd hr_cap h, hu_eq]
        · wr_omega
      · have hex := expandSubBase_exists_block inBL ms ms u.1 (by wr_omega) u.2
        wr_set rIdx := hex.choose
        have hr_lt : rIdx < ms := hex.choose_spec.1
        wr_set j := u.1 - expandSubBase inBL ms rIdx
        have hj_lt : j < 2 ^ (inBL.getD rIdx 0 + 1) - 1 := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
        have hu_eq : expandSubBase inBL ms rIdx + j = u.1 := Nat.add_sub_of_le hex.choose_spec.2.1
        have hinv := hExp.2.2.2.2.2.2 rIdx hr_lt
        have hsub := hinv.2.2.2.2.2.2.2.2.2.2.2 j hj_lt
        rw [← hu_eq, hsub.2.2.1] at hr ⊢
        split_ifs at hr ⊢ with h2j
        · have h2j2 : 2 * j + 2 < 2 ^ (inBL.getD rIdx 0 + 1) - 1 := by
            have hpow : 2 ^ (inBL.getD rIdx 0 + 1) = 2 * 2 ^ (inBL.getD rIdx 0) := by rw [Nat.pow_succ]; ring
            wr_omega
          have hc_lt : expandSubBase inBL ms rIdx + (2 * j + 2) < mX := expandSubBase_slot_lt inBL hr_lt h2j2
          have hsub_c := hinv.2.2.2.2.2.2.2.2.2.2.2 (2 * j + 2) h2j2
          refine ⟨⟨_, hc_lt⟩, rfl, (hpar_iff _ u).mpr ?_⟩
          rw [hsub_c.1]; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
          have hdiv : (2 * j + 2 - 1) / 2 = j := by wr_omega
          rw [hdiv, hu_eq]
        · wr_omega
  · -- 4. Surjectivity onto children
    intro c hc
    have hpar_c := (hpar_iff c u).mp hc
    by_cases hc1 : c.1 < ms
    · have hinv_c := hExp.2.2.2.2.2.2 c.1 hc1
      have hin_c := (hIn.2.2.2.2.2.2 ⟨c.1, hc1⟩).2.2.2.1
      rw [hinv_c.2.1] at hpar_c
      cases hp : D_s.tree.parent ⟨c.1, hc1⟩ with
      | none => rw [hp] at hin_c; rw [hin_c] at hpar_c; simp at hpar_c; have := u.2; wr_omega
      | some p =>
        rw [hp] at hin_c
        have hp_cap : p.1 < capIn := lt_of_lt_of_le p.2 hIn.1
        rw [hin_c, ite_eq_left_iff.mpr fun h => absurd hp_cap h] at hpar_c
        have hinv_p := hExp.2.2.2.2.2.2 p.1 p.2
        have hch_p := (hIn.2.2.2.2.2.2 p).2.2.2.2.2.2 ⟨c.1, hc1⟩ hp
        rw [← hpar_c, hinv_p.2.2.2.2.2.2.2.1, hinv_p.2.2.2.2.2.2.2.2.1]
        rcases hch_p with hL | hR
        · left; rw [← hL, ite_eq_left_iff.mpr fun h => absurd (lt_of_lt_of_le hc1 hIn.1) h]
        · right; rw [← hR, ite_eq_left_iff.mpr fun h => absurd (lt_of_lt_of_le hc1 hIn.1) h]
    · by_cases hc2 : c.1 < 2 * ms
      · have hinv_c := hExp.2.2.2.2.2.2 (c.1 - ms) (by wr_omega)
        have hc_eq : ms + (c.1 - ms) = c.1 := by wr_omega
        have h1 := hinv_c.2.2.2.2.2.2.1; rw [hc_eq, hpar_c] at h1
        left; rw [h1, hinv_c.2.2.1, hc_eq]
      · have hex := expandSubBase_exists_block inBL ms ms c.1 (by wr_omega) c.2
        wr_set rc := hex.choose
        have hrc : rc < ms := hex.choose_spec.1
        wr_set jc := c.1 - expandSubBase inBL ms rc
        have hjc_lt : jc < 2 ^ (inBL.getD rc 0 + 1) - 1 := expandSubBase_sub_lt hex.choose_spec.2.1 hex.choose_spec.2.2
        have hc_eq : expandSubBase inBL ms rc + jc = c.1 := Nat.add_sub_of_le hex.choose_spec.2.1
        have hinv_c := hExp.2.2.2.2.2.2 rc hrc
        have hsub_c := hinv_c.2.2.2.2.2.2.2.2.2.2.2 jc hjc_lt
        rw [← hc_eq] at hpar_c; rw [hsub_c.1] at hpar_c
        by_cases hjc0 : jc = 0
        · rw [ite_eq_left_iff.mpr fun h => absurd hjc0 h] at hpar_c
          right; rw [← hpar_c, hinv_c.2.2.2.1]; wr_omega
        · rw [ite_eq_right_iff.mpr fun h => absurd h hjc0] at hpar_c
          wr_set jp := (jc - 1) / 2
          have hjp_lt : jp < 2 ^ (inBL.getD rc 0 + 1) - 1 := by wr_omega
          have hsub_p := hinv_c.2.2.2.2.2.2.2.2.2.2.2 jp hjp_lt
          have h2jp_lt : 2 * jp + 1 < 2 ^ (inBL.getD rc 0 + 1) - 1 := by wr_omega
          rw [← hpar_c, hsub_p.2.1, hsub_p.2.2.1,
            ite_eq_left_iff.mpr fun h => absurd h2jp_lt h,
            ite_eq_left_iff.mpr fun h => absurd h2jp_lt h]
          by_cases hodd : jc % 2 = 1
          · left; wr_omega
          · right; wr_omega

/-- Exact `getD` behavior of `refGraftCopyDXMetaModel`. -/
lemma refGraftCopyDXMetaModel_getD {capX localCap : ℕ}
    {xPar xLeft xRight xBL locPar0 locLeft0 locRight0 locBL0 : List ℕ}
    (hpL : locPar0.length = localCap) (hlL : locLeft0.length = localCap)
    (hrL : locRight0.length = localCap) (hbL : locBL0.length = localCap) :
    ∀ k ≤ localCap,
      let r := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL k (locPar0, locLeft0, locRight0, locBL0)
      r.1.length = localCap ∧ r.2.1.length = localCap ∧ r.2.2.1.length = localCap ∧ r.2.2.2.length = localCap ∧
      (∀ u < localCap,
        r.1.getD u localCap = (if u < k then (if xPar.getD u capX = capX then localCap else xPar.getD u capX) else locPar0.getD u localCap) ∧
        r.2.1.getD u localCap = (if u < k then (if xLeft.getD u capX = capX then localCap else xLeft.getD u capX) else locLeft0.getD u localCap) ∧
        r.2.2.1.getD u localCap = (if u < k then (if xRight.getD u capX = capX then localCap else xRight.getD u capX) else locRight0.getD u localCap) ∧
        r.2.2.2.getD u 0 = (if u < k then xBL.getD u 0 else locBL0.getD u 0)) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hpL, hlL, hrL, hbL, fun u _ => by simp [refGraftCopyDXMetaModel]⟩
  | succ k ih =>
    intro hk
    let r := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL k (locPar0, locLeft0, locRight0, locBL0)
    obtain ⟨h1, h2, h3, h4, hget⟩ : r.1.length = localCap ∧ r.2.1.length = localCap ∧
        r.2.2.1.length = localCap ∧ r.2.2.2.length = localCap ∧
        ∀ u < localCap,
          (r.1.getD u localCap = if u < k then (if xPar.getD u capX = capX then localCap else xPar.getD u capX) else locPar0.getD u localCap) ∧
          (r.2.1.getD u localCap = if u < k then (if xLeft.getD u capX = capX then localCap else xLeft.getD u capX) else locLeft0.getD u localCap) ∧
          (r.2.2.1.getD u localCap = if u < k then (if xRight.getD u capX = capX then localCap else xRight.getD u capX) else locRight0.getD u localCap) ∧
          (r.2.2.2.getD u 0 = if u < k then xBL.getD u 0 else locBL0.getD u 0) := ih (by wr_omega)
    dsimp only [refGraftCopyDXMetaModel]
    refine ⟨by rw [List.length_set]; exact h1, by rw [List.length_set]; exact h2,
      by rw [List.length_set]; exact h3, by rw [List.length_set]; exact h4, fun u hu => ?_⟩
    by_cases huk : u = k
    · subst huk
      have h1' : (r.1.set u (if (xPar.getD u capX == capX) = true then localCap else xPar.getD u capX)).getD u localCap =
          if xPar.getD u capX = capX then localCap else xPar.getD u capX := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h1]; exact hu), List.getElem_set_self]
        simp only [beq_iff_eq]
      have h2' : (r.2.1.set u (if (xLeft.getD u capX == capX) = true then localCap else xLeft.getD u capX)).getD u localCap =
          if xLeft.getD u capX = capX then localCap else xLeft.getD u capX := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h2]; exact hu), List.getElem_set_self]
        simp only [beq_iff_eq]
      have h3' : (r.2.2.1.set u (if (xRight.getD u capX == capX) = true then localCap else xRight.getD u capX)).getD u localCap =
          if xRight.getD u capX = capX then localCap else xRight.getD u capX := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h3]; exact hu), List.getElem_set_self]
        simp only [beq_iff_eq]
      have h4' : (r.2.2.2.set u (xBL.getD u 0)).getD u 0 = xBL.getD u 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, h4]; exact hu), List.getElem_set_self]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      exact ⟨h1', h2', h3', h4'⟩
    · have hiff : (u < k + 1) ↔ (u < k) := by wr_omega
      simp only [hiff]
      have hg := hget u hu
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact Nat.lt_of_lt_of_eq hu h1.symm),
          List.getElem_set_ne (Ne.symm huk),
          ← List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_eq hu h1.symm)]; exact hg.1
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact Nat.lt_of_lt_of_eq hu h2.symm),
          List.getElem_set_ne (Ne.symm huk),
          ← List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_eq hu h2.symm)]; exact hg.2.1
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact Nat.lt_of_lt_of_eq hu h3.symm),
          List.getElem_set_ne (Ne.symm huk),
          ← List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_eq hu h3.symm)]; exact hg.2.2.1
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact Nat.lt_of_lt_of_eq hu h4.symm),
          List.getElem_set_ne (Ne.symm huk),
          ← List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_eq hu h4.symm)]; exact hg.2.2.2

/-- Pure model deduplicating `locRight[u]` against `locLeft[u]` for `u < k`: if `locRight[u] = locLeft[u]`,
replaces `locRight[u]` with `localCap`. -/
def refGraftDedupRightModel (localCap : ℕ) (locLeft : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, locRight => locRight
  | k + 1, locRight =>
    let lr := refGraftDedupRightModel localCap locLeft k locRight
    let l := locLeft.getD k localCap
    let r := lr.getD k localCap
    if r == l then lr.set k localCap else lr

lemma refGraftDedupRightModel_spec {localCap : ℕ} {locLeft locRight0 : List ℕ}
    (hrL : locRight0.length = localCap) :
    ∀ k ≤ localCap,
      let lr := refGraftDedupRightModel localCap locLeft k locRight0
      lr.length = localCap ∧
      (∀ u < localCap,
        lr.getD u localCap =
          if u < k then
            if locRight0.getD u localCap = locLeft.getD u localCap then localCap else locRight0.getD u localCap
          else locRight0.getD u localCap) := by
  intro k; induction k with
  | zero => intro _; exact ⟨hrL, fun _ _ => by simp [refGraftDedupRightModel]⟩
  | succ k ih =>
    intro hk
    let lr := refGraftDedupRightModel localCap locLeft k locRight0
    obtain ⟨hlen, hget⟩ : lr.length = localCap ∧ ∀ u < localCap,
        lr.getD u localCap =
          if u < k then
            if locRight0.getD u localCap = locLeft.getD u localCap then localCap else locRight0.getD u localCap
          else locRight0.getD u localCap := ih (by wr_omega)
    dsimp only [refGraftDedupRightModel]
    have hk_eq : lr.getD k localCap = locRight0.getD k localCap := by
      rw [hget k (by wr_omega)]; simp
    by_cases heq : locRight0.getD k localCap = locLeft.getD k localCap
    · have hb : (lr.getD k localCap == locLeft.getD k localCap) = true := by rw [hk_eq, beq_iff_eq]; exact heq
      rw [ite_eq_left_iff.mpr fun h => absurd hb h]
      refine ⟨by rw [List.length_set]; exact hlen, fun u hu => ?_⟩
      by_cases huk : u = k
      · subst huk
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hu), List.getElem_set_self]
        simp only [Nat.lt_succ_self, heq, ↓reduceIte]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact Nat.lt_of_lt_of_eq hu hlen.symm),
          List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_eq hu hlen.symm),
          hget u hu]
        have hiff : (u < k + 1) ↔ (u < k) := by wr_omega
        simp only [hiff]
    · have hb : (lr.getD k localCap == locLeft.getD k localCap) = false := by rw [hk_eq]; exact beq_false_of_ne heq
      rw [ite_eq_right_iff.mpr fun h => by rw [hb] at h; cases h]
      refine ⟨hlen, fun u hu => ?_⟩
      rw [hget u hu]
      by_cases huk : u = k
      · subst huk; simp only [Nat.lt_succ_self, Nat.lt_irrefl, heq, ↓reduceIte]
      · have hiff : (u < k + 1) ↔ (u < k) := by wr_omega
        simp only [hiff]

/-- Pure model copying only the active `xBL[u]` words of each bag row `u < k` from `xBag` (stride `BX`)
into `locBag` (stride `B`), preserving zero-padding on untouched `0..mX-1` rows and leaving
`mX..localCap-1` intact. -/
def refGraftCopyDXBagsModel (BX B : ℕ) (xBL xBag : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, locBag => locBag
  | k + 1, locBag =>
    let lb := refGraftCopyDXBagsModel BX B xBL xBag k locBag
    let bl := xBL.getD k 0
    let row := (flatRow xBag BX k).take bl ++ (flatRow lb B k).drop bl
    flatSetRow lb B k row

/-- Exact row behavior of `refGraftCopyDXBagsModel`. -/
lemma refGraftCopyDXBagsModel_spec {BX B capX localCap : ℕ} {xBL xBag locBag0 : List ℕ}
    (hxbf : xBag.length = capX * BX) (hlbf : locBag0.length = localCap * B)
    (hBX_le : BX ≤ B) :
    ∀ k ≤ localCap, k ≤ capX → (∀ u < k, xBL.getD u 0 ≤ BX) →
      let lb := refGraftCopyDXBagsModel BX B xBL xBag k locBag0
      lb.length = localCap * B ∧
      (∀ u < localCap,
        flatRow lb B u =
          if u < k then (flatRow xBag BX u).take (xBL.getD u 0) ++ (flatRow locBag0 B u).drop (xBL.getD u 0)
          else flatRow locBag0 B u) := by
  intro k; induction k with
  | zero =>
    intro _ _ _
    exact ⟨hlbf, fun _ _ => by simp [refGraftCopyDXBagsModel]⟩
  | succ k ih =>
    intro hk1 hk2 hbl_le
    obtain ⟨hlen, hrow⟩ := ih (by wr_omega) (by wr_omega) (fun u hu => hbl_le u (by wr_omega))
    dsimp only [refGraftCopyDXBagsModel]
    let lb := refGraftCopyDXBagsModel BX B xBL xBag k locBag0
    have hbl_k : xBL.getD k 0 ≤ BX := hbl_le k (Nat.lt_succ_self k)
    have hrow_len : ((flatRow xBag BX k).take (xBL.getD k 0) ++ (flatRow lb B k).drop (xBL.getD k 0)).length = B := by
      rw [List.length_append, List.length_take, flatRow_length hxbf (by wr_omega),
        List.length_drop, flatRow_length hlen (by wr_omega)]; wr_omega
    have hlb_k : flatRow lb B k = flatRow locBag0 B k := by
      rw [hrow k (by wr_omega)]; simp
    refine ⟨flatSetRow_length hlen hrow_len (by wr_omega), fun u hu => ?_⟩
    by_cases huk : u = k
    · subst huk
      rw [flatRow_flatSetRow_self hlen hrow_len hu, hlb_k]
      simp
    · rw [flatRow_flatSetRow_ne hlen hrow_len (by wr_omega) hu huk, hrow u hu]
      have hiff : (u < k + 1) ↔ (u < k) := by wr_omega
      simp only [hiff]

end RefGraftDXCopyBridge

/-! ## Section 2: `D_s` Top-Down BFS (`refGraftClearMapVSModel` + `refGraftBfsSModel`) -/

section RefGraftBfsSBridge

lemma refGraftClearBagMapVModel_getD (bagRow : List ℕ) (k : ℕ) (mv : List ℕ) :
    ∀ v < mv.length,
      (refGraftClearBagMapVModel bagRow k mv).getD v 0 =
        if ∃ j < k, bagRow.getD j 0 = v then 0 else mv.getD v 0 := by
  induction k with
  | zero => intro v _; simp [refGraftClearBagMapVModel]
  | succ k ih =>
    intro v hv
    dsimp only [refGraftClearBagMapVModel]
    have hlen : (refGraftClearBagMapVModel bagRow k mv).length = mv.length :=
      refGraftClearBagMapVModel_length bagRow k mv
    by_cases hvk : bagRow.getD k 0 = v
    · rw [hvk, List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_self]
      have hex : ∃ j < k + 1, bagRow.getD j 0 = v := ⟨k, Nat.lt_succ_self k, hvk⟩
      simp only [hex, ↓reduceIte]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_ne hvk,
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), ih v hv]
      have hiff : (∃ j < k + 1, bagRow.getD j 0 = v) ↔ (∃ j < k, bagRow.getD j 0 = v) := by
        constructor
        · rintro ⟨j, hj, hjeq⟩
          by_cases hjk : j < k
          · exact ⟨j, hjk, hjeq⟩
          · have : j = k := by wr_omega
            subst this; exact absurd hjeq hvk
        · rintro ⟨j, hj, hjeq⟩; exact ⟨j, by wr_omega, hjeq⟩
      simp only [hiff]

lemma refGraftMarkBagTopModel_getD (bagRow : List ℕ) (val k : ℕ) (mv : List ℕ) :
    ∀ v < mv.length,
      (refGraftMarkBagTopModel bagRow val k mv).getD v 0 =
        if mv.getD v 0 = 0 ∧ (∃ j < k, bagRow.getD j 0 = v) then val else mv.getD v 0 := by
  induction k with
  | zero => intro v _; simp [refGraftMarkBagTopModel]
  | succ k ih =>
    intro v hv
    dsimp only [refGraftMarkBagTopModel]
    let mv' := refGraftMarkBagTopModel bagRow val k mv
    have hlen : mv'.length = mv.length := refGraftMarkBagTopModel_length bagRow val k mv
    change (if (mv'.getD (bagRow.getD k 0) 0 == 0) = true then mv'.set (bagRow.getD k 0) val else mv').getD v 0 = _
    simp only [beq_iff_eq]
    by_cases h0 : mv'.getD (bagRow.getD k 0) 0 = 0
    · simp only [h0, ↓reduceIte]
      by_cases hvk : bagRow.getD k 0 = v
      · rw [hvk] at h0 ⊢
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv), List.getElem_set_self]
        have hmv0 : mv.getD v 0 = 0 := by
          rw [ih v hv] at h0
          split_ifs at h0 with hc
          · exact hc.1
          · exact h0
        have hcond : mv.getD v 0 = 0 ∧ ∃ j < k + 1, bagRow.getD j 0 = v :=
          ⟨hmv0, k, Nat.lt_succ_self k, hvk⟩
        exact (ite_eq_left_iff.mpr fun h => absurd hcond h).symm
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv),
          List.getElem_set_ne hvk, ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), ih v hv]
        have hiff : (∃ j < k + 1, bagRow.getD j 0 = v) ↔ (∃ j < k, bagRow.getD j 0 = v) := by
          constructor
          · rintro ⟨j, hj, hjeq⟩
            by_cases hjk : j < k
            · exact ⟨j, hjk, hjeq⟩
            · have : j = k := by wr_omega
              subst this; exact absurd hjeq hvk
          · rintro ⟨j, hj, hjeq⟩; exact ⟨j, by wr_omega, hjeq⟩
        simp only [hiff]
    · simp only [h0, ↓reduceIte]
      rw [ih v hv]
      by_cases hvk : bagRow.getD k 0 = v
      · subst hvk
        rw [ih _ hv] at h0
        split_ifs at h0 with hc
        · have hcond : mv.getD (bagRow.getD k 0) 0 = 0 ∧ ∃ j < k + 1, bagRow.getD j 0 = bagRow.getD k 0 :=
            ⟨hc.1, k, Nat.lt_succ_self k, rfl⟩
          rw [ite_eq_left_iff.mpr fun h => absurd hc h, ite_eq_left_iff.mpr fun h => absurd hcond h]
        · have hmv_ne : mv.getD (bagRow.getD k 0) 0 ≠ 0 := h0
          simp only [hmv_ne, false_and, ↓reduceIte]
      · have hiff : (∃ j < k + 1, bagRow.getD j 0 = v) ↔ (∃ j < k, bagRow.getD j 0 = v) := by
          constructor
          · rintro ⟨j, hj, hjeq⟩
            by_cases hjk : j < k
            · exact ⟨j, hjk, hjeq⟩
            · have : j = k := by wr_omega
              subst this; exact absurd hjeq hvk
          · rintro ⟨j, hj, hjeq⟩; exact ⟨j, by wr_omega, hjeq⟩
        simp only [hiff]

end RefGraftBfsSBridge

end MinorDecomp.Dyn
