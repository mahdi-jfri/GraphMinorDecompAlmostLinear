/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoRectCutMath
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.BandAlgoRectRefineMath
import all MinorDecomp.Nest.BandAlgoRectCutMath
import all MinorDecomp.Nest.StripRect
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Closed-Form Cell Refinement and Strip Boundary Cycle (`BandAlgoStripRectRim`)

Kind-independent closed forms for the deterministic refinement and boundary cycle-folding steps
shared by the rectangle cutter (`BandAlgoStripRectCert`) and the band refinement stages:

1. `refineCellsListDet_lcMeta` and `tracedMapDet_closed`: tie `refineCellsListDet` and
   `refineOrdCellsDet` to the deterministic offset, face, and chord metadata (`lcRefineCellBase`,
   `lcRefineFaceAs`, `lcRefineFaceBs`, `lcRefineChordFn`).
2. `stripTracedRimDet_closed`: builds `StripTracedRimData S_sub R_sub` on `stripTracedMapDet` and
   `NodeMap.rimFold`, together with closed forms for every cell's shrunk face and chord flags.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. Closed Forms for `refineCellsListDet` and `refineOrdCellsDet` -/

lemma labN_sub_one_eq_labTable (M : NodeMap) (z : ℕ) :
    M.labN z - 1 = (nodeMapLabTable M).getD z 0 := by
  by_cases hz : z < M.F
  · have htab := nodeMapLabTable_getD M ⟨z, hz⟩
    dsimp only at htab
    rw [htab]
    unfold NodeMap.labN labCode
    rw [dite_eq_left hz]
    cases M.lab ⟨z, hz⟩ <;> rfl
  · have hlen : (nodeMapLabTable M).length = M.F := by simp [nodeMapLabTable]
    rw [List.getD_eq_default _ _ (by wr_omega)]
    unfold NodeMap.labN
    rw [dite_eq_right hz]

private lemma refineCellDet_F_eq {M : NodeMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (_hle : c.ports.length ≤ 3)
    (hf : c.face < M.F) (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports) :
    (refineCellDet M c).F = M.F + (if c.ports.length = 2 then 4 else if c.ports.length = 3 then 12 else 0) := by
  have hscan := (scanFaceCornersDet_spec hM hnd happ).1
  by_cases h2 : c.ports.length = 2
  · have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 2 := by
      rw [List.length_map, hscan, h2]
    unfold refineCellDet
    rw [dite_eq_left ⟨hf, Or.inl h2⟩, ite_eq_left h2]
    generalize ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) = cs at hlen ⊢
    rcases cs with _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩ <;> simp_all [refineCellAtCorners]
  · by_cases h3 : c.ports.length = 3
    · have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 3 := by
        rw [List.length_map, hscan, h3]
      unfold refineCellDet
      rw [dite_eq_left ⟨hf, Or.inr h3⟩, ite_eq_right h2, ite_eq_left h3]
      generalize ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) = cs at hlen ⊢
      rcases cs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;> simp_all [refineCellAtCorners]
    · unfold refineCellDet
      have hnot : ¬ (c.face < M.F ∧ (c.ports.length = 2 ∨ c.ports.length = 3)) := by
        rintro ⟨_, h | h⟩; exact h2 h; exact h3 h
      rw [dite_eq_right hnot, ite_eq_right h2, ite_eq_right h3, Nat.add_zero]

private lemma refineCellsListDet_F_foldl {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    (refineCellsListDet M cs).F = cs.foldl (fun acc c =>
      if c.ports.length = 2 then acc + 4 else if c.ports.length = 3 then acc + 12 else acc) M.F := by
  induction cs generalizing M with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨hnd, hle, hf, happ⟩ := hcs c (List.mem_cons_self ..)
    obtain ⟨hF1, _, hV1, _, _, _, _, _, _, _, _, _, hunt1, _⟩ := refineCellDet_closed hM hnd hle hf happ
    have hF_step := refineCellDet_F_eq hM hnd hle hf happ
    have hrest_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ ⟨c'.face, hcf'⟩ := by
      intro c' hc' hcf'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact hdist ⟨0, by simp⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ (by simp) hf hcf'
    have hcs1 : ∀ c' ∈ rest, c'.ports.Nodup ∧ c'.ports.length ≤ 3 ∧
        ∃ h : c'.face < (refineCellDet M c).F, (refineCellDet M c).AppearsAround ⟨c'.face, h⟩ c'.ports := by
      intro c' hc'
      obtain ⟨hn', hl', hcf', happ'⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      exact ⟨hn', hl', Nat.lt_of_lt_of_le hcf' hF1, (hunt1 ⟨c'.face, hcf'⟩ (hrest_unt c' hc' hcf')).2.2.2.1 _ happ'⟩
    have hdist1 : ∀ i j : Fin rest.length, i ≠ j →
        ∀ (hi : rest[i].face < (refineCellDet M c).F) (hj : rest[j].face < (refineCellDet M c).F),
          ¬ (refineCellDet M c).SameFace ⟨rest[i].face, hi⟩ ⟨rest[j].face, hj⟩ := by
      intro i j hij hi hj
      obtain ⟨_, _, hi0, _⟩ := hcs rest[i] (List.mem_cons_of_mem _ (List.getElem_mem i.2))
      obtain ⟨_, _, hj0, _⟩ := hcs rest[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))
      have hne0 : ¬ M.SameFace ⟨rest[i].face, hi0⟩ ⟨rest[j].face, hj0⟩ :=
        hdist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (fun h => hij (Fin.ext (by simpa using h))) hi0 hj0
      have hne_c : ¬ M.SameFace ⟨c.face, hf⟩ ⟨rest[i].face, hi0⟩ := hrest_unt _ (List.getElem_mem i.2) hi0
      exact ((hunt1 ⟨rest[i].face, hi0⟩ hne_c).1 ⟨rest[j].face, hj0⟩).not.mpr hne0
    simp only [refineCellsListDet, List.foldl_cons]
    have := ih hV1 hcs1 hdist1
    rw [this, hF_step]
    split_ifs <;> rfl

/-- Closed-form metadata for `refineCellsListDet` matching `lcCellRefMeta`. -/
theorem refineCellsListDet_lcMeta {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    let M' := refineCellsListDet M cs
    ∃ (ms : MultiCellStep ⟨M, fun _ => false⟩ cs),
      ms.M'.toNodeMap = M' ∧
      ∀ k : Fin cs.length,
        let base := (cs.take k.1).foldl (fun acc c =>
          if c.ports.length = 2 then acc + 4 else if c.ports.length = 3 then acc + 12 else acc) M.F
        (ms.refs k).faceA.1 = (lcCellRefMeta M' cs[k] base).1 ∧
        (ms.refs k).faceB.1 = (lcCellRefMeta M' cs[k] base).2.1 ∧
        (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
          ((ms.refs k).chord a b).1 = (lcCellRefMeta M' cs[k] base).2.2 a b) := by
  intro M'
  obtain ⟨ms, hms_eq, hclosed⟩ := refineCellsListDet_closed hM cs hcs hdist
  refine ⟨ms, hms_eq, fun k => ?_⟩
  have htake_F : (refineCellsListDet M (cs.take k.1)).F =
      (cs.take k.1).foldl (fun acc c =>
        if c.ports.length = 2 then acc + 4 else if c.ports.length = 3 then acc + 12 else acc) M.F := by
    apply refineCellsListDet_F_foldl hM (cs.take k.1)
    · intro c hc; exact hcs c (List.mem_of_mem_take hc)
    · intro i j hij hi hj
      have hi' : i.1 < cs.length := lt_trans (Nat.lt_of_lt_of_le i.2 (List.length_take_le k.1 cs)) k.2
      have hj' : j.1 < cs.length := lt_trans (Nat.lt_of_lt_of_le j.2 (List.length_take_le k.1 cs)) k.2
      have hgi : (cs.take k.1)[i] = cs[i.1]'hi' := List.getElem_take
      have hgj : (cs.take k.1)[j] = cs[j.1]'hj' := List.getElem_take
      have hfi : (⟨(cs.take k.1)[i].face, hi⟩ : Fin M.F) = ⟨(cs[i.1]'hi').face, hgi ▸ hi⟩ := Fin.ext (congrArg Cell.face hgi)
      have hfj : (⟨(cs.take k.1)[j].face, hj⟩ : Fin M.F) = ⟨(cs[j.1]'hj').face, hgj ▸ hj⟩ := Fin.ext (congrArg Cell.face hgj)
      rw [hfi, hfj]
      exact hdist ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) (hgi ▸ hi) (hgj ▸ hj)
  obtain ⟨h2, h3, h01, hch⟩ := hclosed k
  simp only [htake_F] at h2 h3 h01 hch
  wr_set base := (cs.take k.1).foldl (fun acc c =>
    if c.ports.length = 2 then acc + 4 else if c.ports.length = 3 then acc + 12 else acc) M.F
  refine ⟨?_, ?_, ?_⟩
  · unfold lcCellRefMeta
    by_cases hp2 : cs[k].ports.length = 2
    · rw [ite_eq_left hp2]; exact (h2 hp2).1
    · rw [ite_eq_right hp2]
      by_cases hp3 : cs[k].ports.length = 3
      · rw [ite_eq_left hp3]; exact h3 hp3
      · rw [ite_eq_right hp3]; exact h01 hp2 hp3
  · unfold lcCellRefMeta
    by_cases hp2 : cs[k].ports.length = 2
    · rw [ite_eq_left hp2]; exact (h2 hp2).2
    · rw [ite_eq_right hp2, congrArg Fin.val ((ms.refs k).faceB_eq_of_ne_two hp2)]
      by_cases hp3 : cs[k].ports.length = 3
      · rw [ite_eq_left hp3]; exact h3 hp3
      · rw [ite_eq_right hp3]; exact h01 hp2 hp3
  · intro a ha b hb hab
    rw [hch a ha b hb hab]
    unfold diskRefineChord lcCellRefMeta
    simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero]
    rw [← labN_sub_one_eq_labTable M' base, ← labN_sub_one_eq_labTable M' (base + 2),
        ← labN_sub_one_eq_labTable M' (base + 6), ← labN_sub_one_eq_labTable M' (base + 10)]
    by_cases hp2 : cs[k].ports.length = 2
    · rw [ite_eq_left hp2, ite_eq_left hp2]; dsimp only
      by_cases hau : a = M'.labN base - 1
      · simp [hau]
      · simp [hau, Ne.symm hau]
    · rw [ite_eq_right hp2, ite_eq_right hp2]
      by_cases hp3 : cs[k].ports.length = 3
      · rw [ite_eq_left hp3, ite_eq_left hp3]
      · rw [ite_eq_right hp3, ite_eq_right hp3]

private lemma ordCells_take_eq_filter_range (cells : List Cell) (center : ℕ)
    (k : Fin cells.length) (hk : k.1 ≠ center) :
    let ordIdxs := (List.finRange cells.length).filter fun i => decide (i.1 ≠ center)
    let cs := ordIdxs.map fun i => cells[i]
    cs.take (ordIdxs.idxOf k) =
      ((List.range k.1).filter fun i => decide (i ≠ center)).map fun i => cells.getD i emptyCell := by
  intro ordIdxs cs
  have htake_ord : (ordIdxs.take (ordIdxs.idxOf k)).map Fin.val =
      (List.range k.1).filter fun i => decide (i ≠ center) := by
    have hnd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
    have hkm : k ∈ ordIdxs := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hk⟩
    have hsorted : ordIdxs.Pairwise (fun a b : Fin cells.length => a.1 < b.1) :=
      ((List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij).filter _)
    have hlt_iff : ∀ i : Fin cells.length, i ∈ ordIdxs.take (ordIdxs.idxOf k) ↔
        i ∈ ordIdxs ∧ i.1 < k.1 := by
      intro i
      constructor
      · intro hi
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
        have ht_lt : t < ordIdxs.idxOf k := lt_of_lt_of_le (by simpa [List.length_take] using ht) (Nat.min_le_left _ _)
        have ht_len : t < ordIdxs.length := lt_trans ht_lt (List.idxOf_lt_length_iff.mpr hkm)
        rw [List.getElem_take]
        refine ⟨List.getElem_mem ht_len, ?_⟩
        have hlt := List.pairwise_iff_getElem.mp hsorted t (ordIdxs.idxOf k) ht_len
          (List.idxOf_lt_length_iff.mpr hkm) ht_lt
        rwa [List.getElem_idxOf] at hlt
      · rintro ⟨hi, hilt⟩
        have hidx_lt : ordIdxs.idxOf i < ordIdxs.idxOf k := by
          by_contra hge
          have hle : ordIdxs.idxOf k ≤ ordIdxs.idxOf i := Nat.le_of_not_lt hge
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have : k = i := by
              rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hkm),
                  ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi)]
              simp [heq]
            wr_omega
          · have hgt := List.pairwise_iff_getElem.mp hsorted (ordIdxs.idxOf k) (ordIdxs.idxOf i)
              (List.idxOf_lt_length_iff.mpr hkm) (List.idxOf_lt_length_iff.mpr hi) hlt
            rw [List.getElem_idxOf, List.getElem_idxOf] at hgt; wr_omega
        have hi_len : ordIdxs.idxOf i < (ordIdxs.take (ordIdxs.idxOf k)).length := by
          rw [List.length_take]; exact Nat.lt_min.mpr ⟨hidx_lt, List.idxOf_lt_length_iff.mpr hi⟩
        have hget : (ordIdxs.take (ordIdxs.idxOf k))[ordIdxs.idxOf i]'hi_len = i := by
          rw [List.getElem_take, List.getElem_idxOf]
        exact hget ▸ List.getElem_mem hi_len
    have hnd1 : ((ordIdxs.take (ordIdxs.idxOf k)).map Fin.val).Nodup :=
      List.Nodup.map Fin.val_injective hnd.take
    have hnd2 : ((List.range k.1).filter fun i => decide (i ≠ center)).Nodup :=
      List.nodup_range.filter _
    have hpair1 : ((ordIdxs.take (ordIdxs.idxOf k)).map Fin.val).Pairwise (· < ·) :=
      List.pairwise_map.mpr hsorted.take
    have hpair2 : ((List.range k.1).filter fun i => decide (i ≠ center)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have hperm : ((ordIdxs.take (ordIdxs.idxOf k)).map Fin.val).Perm
        ((List.range k.1).filter fun i => decide (i ≠ center)) := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro v
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hi_o, hilt⟩ := (hlt_iff i).mp hi
        exact ⟨hilt, of_decide_eq_true (List.mem_filter.mp hi_o).2⟩
      · rintro ⟨hlt, hne⟩
        refine ⟨⟨v, lt_trans hlt k.2⟩, (hlt_iff _).mpr
          ⟨List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne⟩, hlt⟩, rfl⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hpair1.imp fun h => le_of_lt h) (hpair2.imp fun h => le_of_lt h)
  rw [← htake_ord]
  simp only [cs, ← List.map_take, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.2, Fin.getElem_fin]

/-- Closed-form `TracedMap` built by `refineOrdCellsDet R.map R.cells R.center`: matches
`lcRefineFaceAs`, `lcRefineFaceBs`, and `lcRefineChordFn` on every non-center cell. -/
theorem tracedMapDet_closed {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    let M' := refineOrdCellsDet R.map R.cells R.center
    ∃ T : TracedMap S R,
      T.map = M' ∧
      T.outerFlag.1 = R.outer ∧
      (∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
        (T.cellData i hi).faceA.1 = (lcRefineFaceAs R.map.F M' R.cells R.center).getD i.1 0 ∧
        (T.cellData i hi).faceB.1 = (lcRefineFaceBs R.map.F M' R.cells R.center).getD i.1 0 ∧
        (∀ a ∈ R.cells[i].ports, ∀ b ∈ R.cells[i].ports, a ≠ b →
          ((T.cellData i hi).chord a b).1 = lcRefineChordFn R.map.F M' R.cells R.center i.1 a b)) := by
  intro M'
  let ordIdxs : List (Fin R.cells.length) := (List.finRange R.cells.length).filter fun i => decide (i.1 ≠ R.center)
  let cs : List Cell := ordIdxs.map fun i => R.cells[i]
  have hordIdxs_nd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
  have hcs_len : cs.length = ordIdxs.length := List.length_map _
  have hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    obtain ⟨hnd, _, _, hf, happ⟩ := hR.cell_props (List.getElem_mem i.2)
    exact ⟨hnd, hCyl.2 i hi, hf, happ⟩
  have hdist : ∀ a b : Fin cs.length, a ≠ b →
      ∀ (ha : cs[a].face < R.map.F) (hb : cs[b].face < R.map.F),
        ¬ R.map.SameFace ⟨cs[a].face, ha⟩ ⟨cs[b].face, hb⟩ := by
    intro a b hab ha hb
    have ha' : a.1 < ordIdxs.length := hcs_len ▸ a.2
    have hb' : b.1 < ordIdxs.length := hcs_len ▸ b.2
    have hi_ne : ordIdxs[a.1]'ha' ≠ ordIdxs[b.1]'hb' := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hordIdxs_nd).mp h))
    have hca : cs[a] = R.cells[ordIdxs[a.1]'ha'] := by simp [cs]
    have hcb : cs[b] = R.cells[ordIdxs[b.1]'hb'] := by simp [cs]
    have hfa : (⟨cs[a].face, ha⟩ : Fin R.map.F) = ⟨R.cells[ordIdxs[a.1]'ha'].face, hca ▸ ha⟩ := Fin.ext (congrArg Cell.face hca)
    have hfb : (⟨cs[b].face, hb⟩ : Fin R.map.F) = ⟨R.cells[ordIdxs[b.1]'hb'].face, hcb ▸ hb⟩ := Fin.ext (congrArg Cell.face hcb)
    rw [hfa, hfb]
    exact hR.cells_face_disjoint hi_ne (hca ▸ ha) (hcb ▸ hb)
  obtain ⟨ms, hms_eq, hmeta⟩ := refineCellsListDet_lcMeta hR.map_valid cs hcs hdist
  obtain ⟨ho_lt, ho_app⟩ := hR.outer_appears
  have hcenter : R.center < R.cells.length := hCyl.1
  obtain ⟨_, _, _, hc_lt, hc_app⟩ := hR.cell_props (List.getElem_mem hcenter)
  have ho_unt : ∀ c ∈ cs, ∀ hcf : c.face < R.map.F, ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.outer, ho_lt⟩ := by
    intro c hc hcf; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hR.cell_ne_outer (List.getElem_mem i.2) hcf ho_lt
  have hc_unt : ∀ c ∈ cs, ∀ hcf : c.face < R.map.F,
      ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨R.cells[R.center].face, hc_lt⟩ := by
    intro c hc hcf; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    simp only [ordIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact hR.cells_face_disjoint (show i ≠ ⟨R.center, hcenter⟩ from fun h => hi (congrArg Fin.val h)) hcf hc_lt
  let posOf (i : Fin R.cells.length) (hi : i.1 ≠ R.center) : Fin cs.length :=
    ⟨ordIdxs.idxOf i, by
      rw [hcs_len]; exact List.idxOf_lt_length_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)⟩
  have hcs_posOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center), cs[posOf i hi] = R.cells[i] := by
    intro i hi; simp only [cs, posOf, Fin.getElem_fin, List.getElem_map, List.getElem_idxOf]
  have hposOf_inj : ∀ (i j : Fin R.cells.length) (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center),
      posOf i hi = posOf j hj → i = j := by
    intro i j hi hj h
    have hi_m : i ∈ ordIdxs := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    have hj_m : j ∈ ordIdxs := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
    have hidx : ordIdxs.idxOf i = ordIdxs.idxOf j := congrArg Fin.val h
    have heq : ordIdxs[ordIdxs.idxOf i]'(List.idxOf_lt_length_iff.mpr hi_m) =
        ordIdxs[ordIdxs.idxOf j]'(List.idxOf_lt_length_iff.mpr hj_m) := by simp [hidx]
    simpa [List.getElem_idxOf] using heq
  have hcast_faceA : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceA = cr.faceA := fun h _ => by cases h; rfl
  have hcast_faceB : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁),
      (h ▸ cr).faceB = cr.faceB := fun h _ => by cases h; rfl
  have hcast_chord : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement ms.M'.toNodeMap c₁) (a b : ℕ),
      (h ▸ cr).chord a b = cr.chord a b := fun h _ _ _ => by cases h; rfl
  refine ⟨{
    map := ms.M'.toNodeMap, valid := ms.valid.1, sphere := ms.euler.trans hR.map_sphere
    hF := ms.hF, lab_old := ms.lab_old, isNode_iff := ms.isNode_iff
    outerFlag := ⟨R.outer, Nat.lt_of_lt_of_le ho_lt ms.hF⟩
    outer_appears := ms.untouched_appears ⟨R.outer, ho_lt⟩ ho_unt S.sites ho_app
    centerFlag := ⟨R.cells[R.center].face, Nat.lt_of_lt_of_le hc_lt ms.hF⟩
    center_appears := fun _ => ms.untouched_appears ⟨R.cells[R.center].face, hc_lt⟩ hc_unt _ hc_app
    outer_ne_center := (ms.untouched_sameFace ⟨R.outer, ho_lt⟩ ho_unt ⟨R.cells[R.center].face, hc_lt⟩).not.mpr
      (fun h => hR.cell_ne_outer (List.getElem_mem hcenter) hc_lt ho_lt h.symm)
    cellData := fun i hi => hcs_posOf i hi ▸ ms.refs (posOf i hi)
    cell_ne_outer := fun i hi => by
      rw [hcast_faceA, hcast_faceB]; exact ms.refs_ne_untouched (posOf i hi) ⟨R.outer, ho_lt⟩ ho_unt
    cell_ne_center := fun i hi => by
      rw [hcast_faceA, hcast_faceB]; exact ms.refs_ne_untouched (posOf i hi) ⟨R.cells[R.center].face, hc_lt⟩ hc_unt
    cells_face_disjoint := fun i j hi hj hij => by
      rw [hcast_faceA, hcast_faceB, hcast_faceA, hcast_faceB]
      exact ms.faces_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
    chords_disjoint_cells := fun i j hi hj hij a ha b hb hab a' ha' b' hb' hab' => by
      rw [hcast_chord, hcast_chord]
      exact ms.chords_disjoint (posOf i hi) (posOf j hj) (fun hp => hij (hposOf_inj i j hi hj hp))
        a (hcs_posOf i hi ▸ ha) b (hcs_posOf i hi ▸ hb) hab
        a' (hcs_posOf j hj ▸ ha') b' (hcs_posOf j hj ▸ hb') hab' }, hms_eq, rfl, fun i hi => ?_⟩
  have hbase_eq : (cs.take (posOf i hi).1).foldl (fun acc c =>
      if c.ports.length = 2 then acc + 4 else if c.ports.length = 3 then acc + 12 else acc) R.map.F =
      lcRefineCellBase R.map.F R.cells R.center i.1 := by
    have htake := ordCells_take_eq_filter_range R.cells R.center i hi
    dsimp only [posOf]
    rw [htake, List.foldl_map]
    rfl
  obtain ⟨hA, hB, hch⟩ := hmeta (posOf i hi)
  have hget_i : R.cells.getD i.1 emptyCell = R.cells[i] := List.getD_eq_getElem _ _ i.2
  have hM'_eq : refineCellsListDet R.map cs = M' := rfl
  rw [hbase_eq, hM'_eq] at hA hB hch
  have hcs_i := hcs_posOf i hi
  refine ⟨?_, ?_, fun a ha b hb hab => ?_⟩
  · rw [hcast_faceA, hA, hcs_i]
    have hlen : (lcRefineFaceAs R.map.F M' R.cells R.center).length = R.cells.length := by simp [lcRefineFaceAs]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i.2)]
    simp only [lcRefineFaceAs, List.getElem_map, List.getElem_range, ite_eq_right hi, hget_i]
  · rw [hcast_faceB, hB, hcs_i]
    have hlen : (lcRefineFaceBs R.map.F M' R.cells R.center).length = R.cells.length := by simp [lcRefineFaceBs]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i.2)]
    simp only [lcRefineFaceBs, List.getElem_map, List.getElem_range, ite_eq_right hi, hget_i]
  · rw [hcast_chord, hch a (hcs_i ▸ ha) b (hcs_i ▸ hb) hab, hcs_i]
    unfold lcRefineChordFn; rw [hget_i]

/-! ## 2. Closed-Form Traced Boundary Cycle (`stripTracedRimDet_closed`) -/

set_option maxHeartbeats 600000 in
/-- Closed-form deterministic boundary cycle builder for `R_sub`: constructs
`rim : StripTracedRimData S_sub R_sub` matching `stripTracedMapDet`, `NodeMap.rimFold`,
`lcRefineFaceAs`, and `lcRefineChordFn`. -/
theorem stripTracedRimDet_closed {S_sub : Society} (hS_sub : S_sub.IsValid)
    {R_sub : Rendition} (hR_sub : R_sub.IsRendition S_sub)
    (hR_sub_ord : ∀ c ∈ R_sub.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ S_sub.sites.length) :
    let cs₁ := findRimCornersDet R_sub.map ⟨R_sub.outer, hR_sub.outer_appears.1⟩ S_sub.sites
    let M₁ := R_sub.map.rimFold cs₁
    let M_tr := stripTracedMapDet R_sub cs₁
    ∃ (hf1_lt : R_sub.map.F + 2 < M₁.F) (hftr : R_sub.map.F + 2 < M_tr.F)
      (rim : StripTracedRimData S_sub R_sub),
      let f_dummy := (M₁.t2 ⟨R_sub.map.F + 2, hf1_lt⟩).1
      let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_sub.cells
      rim.R_rim.cells = cells_tr ∧
      rim.T_st.map = M_tr ∧
      rim.T_st.outerFlag.1 = R_sub.map.F + 2 ∧
      rim.M_rim = M_tr.rimFold (findRimCornersDet M_tr ⟨R_sub.map.F + 2, hftr⟩ S_sub.sites) ∧
      rim.r_rim.1 = M_tr.F + 2 ∧
      (∀ z, (rim.embR z).1 = z.1) ∧
      (∀ (i : Fin R_sub.cells.length) (hi : i.1 + 1 < rim.R_rim.cells.length) (hne : i.1 + 1 ≠ rim.R_rim.center),
        (rim.T_st.cellData ⟨i.1 + 1, hi⟩ hne).faceA.1 = (lcRefineFaceAs M₁.F M_tr cells_tr 0).getD (i.1 + 1) 0 ∧
        (∀ a ∈ R_sub.cells[i].ports, ∀ b ∈ R_sub.cells[i].ports, a ≠ b →
          ((rim.T_st.cellData ⟨i.1 + 1, hi⟩ hne).chord a b).1 = lcRefineChordFn M₁.F M_tr cells_tr 0 (i.1 + 1) a b)) := by
  intro cs₁ M₁ M_tr
  obtain ⟨ho_lt, ho_app⟩ := hR_sub.outer_appears
  have hcs₁ : R_sub.map.IsRimCorners ⟨R_sub.outer, ho_lt⟩ S_sub.sites cs₁ :=
    findRimCornersDet_isRimCorners hR_sub.map_valid.1 hS_sub.2.1 (by wr_omega) ho_app
  obtain ⟨hM1_F, emb1, f1, hemb1, hf1, hM1_val, hM1_chi, _, hM1_node, _, hM1_t0,
    _, _, _, hM1_unt, hM1_fl, hM1_lab_f1, hM1_simple, hM1_off, _⟩ :=
    rimFold_spec_ext hR_sub.map_valid hΩ_len4 hS_sub.2.1 hcs₁
  have hf1_lt : R_sub.map.F + 2 < M₁.F := hf1 ▸ f1.2
  let f_dummy : Fin M₁.F := M₁.t2 f1
  have hf_eq : (⟨R_sub.map.F + 2, hf1_lt⟩ : Fin M₁.F) = f1 := Fin.ext hf1.symm
  have hdummy_ne_f1 : ¬ M₁.SameFace f_dummy f1 := fun h =>
    hM1_simple.1 f1 (M₁.toMap.sameFace_refl f1) h.symm
  have hM1_app_f1 : M₁.AppearsAround f1 S_sub.sites :=
    ⟨f1, M₁.toMap.sameFace_refl f1, fun i => i.1, fun _ _ h => h,
      fun i => by rw [hM1_fl]; exact i.2, hM1_lab_f1⟩
  have hdummy_ge : R_sub.map.F ≤ f_dummy.1 := by
    have h1 : R_sub.map.F ≤ M₁.t2N f1.1 :=
      ((foldl_addEdgeN_t0N_t2N R_sub.map (rimChords R_sub.map.F cs₁)).2 f1.1 (by wr_omega) f1.2).2
    have h2 : M₁.t2N f1.1 = f_dummy.1 := Map.t2N_val M₁.toMap f1
    wr_omega
  have hdummy_ne_old : ∀ z : Fin R_sub.map.F, ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ z →
      ¬ M₁.SameFace f_dummy (emb1 z) := by
    intro z hz hsf
    have hiter : ∀ k, M₁.faceStep^[k] (emb1 z) = emb1 (R_sub.map.faceStep^[k] z) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact (hM1_unt _ (fun h => hz (h.trans (R_sub.map.toMap.sameFace_faceStep_iterate z k).symm))).1
    rcases hM1_val.1.sameFace_iff_orbits.mp hsf.symm with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hiter k] at hk
      have hlt : (emb1 (R_sub.map.faceStep^[k] z)).1 < R_sub.map.F := by rw [hemb1]; exact (R_sub.map.faceStep^[k] z).2
      rw [hk] at hlt; wr_omega
    · have ht0_z : ¬ R_sub.map.SameFace ⟨R_sub.outer, ho_lt⟩ (R_sub.map.t0 z) := fun h =>
        hz (h.trans (R_sub.map.toMap.sameFace_t0 z).symm)
      have hiter0 : ∀ k, M₁.faceStep^[k] (emb1 (R_sub.map.t0 z)) = emb1 (R_sub.map.faceStep^[k] (R_sub.map.t0 z)) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          exact (hM1_unt _ (fun h => ht0_z (h.trans (R_sub.map.toMap.sameFace_faceStep_iterate _ k).symm))).1
      rw [hM1_t0 z, hiter0 k] at hk
      have hlt : (emb1 (R_sub.map.faceStep^[k] (R_sub.map.t0 z))).1 < R_sub.map.F := by
        rw [hemb1]; exact (R_sub.map.faceStep^[k] (R_sub.map.t0 z)).2
      rw [hk] at hlt; wr_omega
  let c_dummy : Cell := { ports := [], verts := [], edges := [], face := f_dummy.1 }
  let R_rim : Rendition := ⟨M₁, f1.1, c_dummy :: R_sub.cells, 0⟩
  have hR_rim_rend : R_rim.IsRendition S_sub := by
    refine ⟨hM1_val, hM1_chi.trans hR_sub.map_sphere,
      fun u hu => hR_sub.node_lt ((hM1_node u).mp hu), ⟨f1.2, hM1_app_f1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, f_dummy.2,
          ⟨f_dummy, M₁.toMap.sameFace_refl _, fun i => (Nat.not_lt_zero i.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1 i.2).elim, fun i => (Nat.not_lt_zero i.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1 i.2).elim⟩⟩
      · obtain ⟨hnd, hpv, hvl, hcf, happ⟩ := hR_sub.cell_props hc'
        have hne_out := hR_sub.cell_ne_outer hc' hcf ho_lt
        have hf_e : (emb1 ⟨c.face, hcf⟩).1 = c.face := hemb1 ⟨c.face, hcf⟩
        refine ⟨hnd, hpv, hvl, hf_e ▸ (emb1 ⟨c.face, hcf⟩).2, ?_⟩
        rw [show (⟨c.face, hf_e ▸ (emb1 ⟨c.face, hcf⟩).2⟩ : Fin M₁.F) = emb1 ⟨c.face, hcf⟩ from Fin.ext hf_e.symm]
        exact (hM1_unt ⟨c.face, hcf⟩ (fun h => hne_out h.symm)).2.2.2 c.ports happ
    · intro c hc hcf _; rcases List.mem_cons.mp hc with rfl | hc'
      · exact hdummy_ne_f1
      · obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props hc'
        have hne_out := hR_sub.cell_ne_outer hc' hcf0 ho_lt
        rw [show (⟨c.face, hcf⟩ : Fin M₁.F) = emb1 ⟨c.face, hcf0⟩ from Fin.ext (hemb1 ⟨c.face, hcf0⟩).symm]
        exact fun h => hM1_off ⟨c.face, hcf0⟩ (fun h' => hne_out h'.symm) h.symm
    · intro i j hij hi hj
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props (List.getElem_mem j'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem j'.2) hcf0 ho_lt
          rw [show (⟨(R_rim.cells[j'.succ]).face, hj⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[j'].face, hcf0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[j'].face, hcf0⟩).symm]
          exact hdummy_ne_old ⟨R_sub.cells[j'].face, hcf0⟩ (fun h => hne_out h.symm)
      | succ i' => cases j using Fin.cases with
        | zero =>
          obtain ⟨_, _, _, hcf0, _⟩ := hR_sub.cell_props (List.getElem_mem i'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem i'.2) hcf0 ho_lt
          rw [show (⟨(R_rim.cells[i'.succ]).face, hi⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[i'].face, hcf0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[i'].face, hcf0⟩).symm]
          exact fun h => hdummy_ne_old ⟨R_sub.cells[i'].face, hcf0⟩ (fun h' => hne_out h'.symm) h.symm
        | succ j' =>
          obtain ⟨_, _, _, hfi0, _⟩ := hR_sub.cell_props (List.getElem_mem i'.2)
          obtain ⟨_, _, _, hfj0, _⟩ := hR_sub.cell_props (List.getElem_mem j'.2)
          have hne_out := hR_sub.cell_ne_outer (List.getElem_mem i'.2) hfi0 ho_lt
          rw [show (⟨(R_rim.cells[i'.succ]).face, hi⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[i'].face, hfi0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[i'].face, hfi0⟩).symm,
              show (⟨(R_rim.cells[j'.succ]).face, hj⟩ : Fin M₁.F) = emb1 ⟨R_sub.cells[j'].face, hfj0⟩ from Fin.ext (hemb1 ⟨R_sub.cells[j'].face, hfj0⟩).symm]
          change ¬ (R_sub.map.rimFold cs₁).SameFace (emb1 ⟨R_sub.cells[i'].face, hfi0⟩) (emb1 ⟨R_sub.cells[j'].face, hfj0⟩)
          rw [(hM1_unt ⟨R_sub.cells[i'].face, hfi0⟩ (fun h => hne_out h.symm)).2.2.1 ⟨R_sub.cells[j'].face, hfj0⟩]
          exact hR_sub.cells_face_disjoint (fun h => hij (congrArg Fin.succ h)) hfi0 hfj0
    · intro c hc e he; rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil he).elim
      · exact hR_sub.edge_ends_in_cell hc' he
    · intro e he; obtain ⟨i, hi_mem, hi_uniq⟩ := hR_sub.2.2.2.2.2.2.2.2.1 e he
      refine ⟨i.succ, hi_mem, fun j hj => ?_⟩
      cases j using Fin.cases with
      | zero => exact (List.not_mem_nil hj).elim
      | succ j' => exact congrArg Fin.succ (hi_uniq j' hj)
    · intro v hv; rcases hR_sub.2.2.2.2.2.2.2.2.2.1 v hv with hn | ⟨c, hc, hvc⟩
      · exact Or.inl ((hM1_node v).mpr hn)
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
    · intro c hc v hvc hvn; rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.not_mem_nil hvc).elim
      · exact hR_sub.node_in_cell_is_port hc' hvc ((hM1_node v).mp hvn)
    · intro i j hij v hvi hvj
      cases i using Fin.cases with
      | zero => exact (List.not_mem_nil hvi).elim
      | succ i' => cases j using Fin.cases with
        | zero => exact (List.not_mem_nil hvj).elim
        | succ j' => exact (hM1_node v).mpr (hR_sub.shared_vert_is_node (fun h => hij (congrArg Fin.succ h)) hvi hvj)
  have hR_rim_cyl : R_rim.IsCylindrical := ⟨Nat.zero_lt_succ _, fun i hi => by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i' => exact hR_sub_ord _ (List.getElem_mem i'.2)⟩
  obtain ⟨T_st, hT_map, hT_out, hT_meta⟩ := tracedMapDet_closed hR_rim_rend hR_rim_cyl
  have hT_eq_det : T_st.map = M_tr := by
    rw [hT_map]; unfold M_tr stripTracedMapDet
    rw [dite_eq_left hf1_lt]
    simp only [R_rim, c_dummy, f_dummy, M₁, hf_eq]
  have hftr : R_sub.map.F + 2 < M_tr.F := by
    rw [← hT_eq_det]; exact (hf1.symm.trans hT_out.symm) ▸ T_st.outerFlag.2
  let cs₂ := findRimCornersDet T_st.map T_st.outerFlag S_sub.sites
  have hcs₂ : T_st.map.IsRimCorners T_st.outerFlag S_sub.sites cs₂ :=
    findRimCornersDet_isRimCorners T_st.valid.1 hS_sub.2.1 (by wr_omega) T_st.outer_appears
  obtain ⟨_, embR, r_rim, hembR, hr_rim, hMr_val, hMr_chi, _, hMr_node, hMr_lab, hMr_t0,
    hMr_t2, hMr_se, _, hMr_unt, _, hMr_rlab, _, _, hMr_rnew⟩ :=
    rimFold_spec_ext T_st.valid hΩ_len4 hS_sub.2.1 hcs₂
  have hMrim_eq : T_st.map.rimFold cs₂ =
      M_tr.rimFold (findRimCornersDet M_tr ⟨R_sub.map.F + 2, hftr⟩ S_sub.sites) := by
    have htr : ∀ (M0 : NodeMap) (f0 : Fin M0.F), M0 = M_tr → f0.1 = R_sub.map.F + 2 →
        M0.rimFold (findRimCornersDet M0 f0 S_sub.sites) =
          M_tr.rimFold (findRimCornersDet M_tr ⟨R_sub.map.F + 2, hftr⟩ S_sub.sites) := by
      intro M0 f0 hM hf; subst hM; rw [show f0 = ⟨R_sub.map.F + 2, hftr⟩ from Fin.ext hf]
    exact htr T_st.map T_st.outerFlag hT_eq_det (hT_out.trans hf1)
  refine ⟨hf1_lt, hftr, {
    R_rim := R_rim, hR_rim := hR_rim_rend, hR_rim_cyl := hR_rim_cyl
    T_st := T_st, M_rim := T_st.map.rimFold cs₂, embR := embR, r_rim := r_rim
    hR_rim_c0 := rfl, hR_rim_len := rfl, hR_rim_0 := fun _ => ⟨rfl, rfl⟩
    hR_rim_cells := fun _ _ => ⟨rfl, rfl, rfl⟩, hM1_node := hM1_node
    hMr_val := hMr_val, hMr_chi := hMr_chi, hMr_node := hMr_node
    hMr_lab := hMr_lab, hMr_t0 := hMr_t0, hMr_t2 := hMr_t2, hMr_se := hMr_se
    hMr_unt := hMr_unt, hr_lab := fun k hk => hMr_rlab ⟨k, hk⟩, hr_new := hMr_rnew
  }, ?_, hT_eq_det, hT_out.trans hf1, hMrim_eq, hr_rim.trans (by rw [hT_eq_det]), hembR, fun i hi hne => ?_⟩
  · simp only [R_rim, c_dummy, f_dummy, hf_eq]
  · obtain ⟨hA, _, hch⟩ := hT_meta ⟨i.1 + 1, hi⟩ hne
    have hM'_eq : refineOrdCellsDet R_rim.map R_rim.cells R_rim.center = M_tr := hT_map.symm.trans hT_eq_det
    rw [hM'_eq] at hA hch
    refine ⟨?_, fun a ha b hb hab => ?_⟩
    · simpa only [R_rim, c_dummy, f_dummy, hf_eq] using hA
    · have hch' := hch a (by simpa [R_rim] using ha) b (by simpa [R_rim] using hb) hab
      simpa only [R_rim, c_dummy, f_dummy, hf_eq] using hch'

/-! ## 3. Deterministic Peeling Specification (`concretePeel_stripSplitSpec`) -/

/-- Closed-form `StripSplitSpec` data for `concretePeelMap` with explicit outer face index and
`oldToNewTable` correspondence on interior flags. -/
theorem concretePeel_stripSplitSpec {M_rim : NodeMap} (hMr_val : M_rim.IsValid)
    (hMr_chi : M_rim.eulerChar = 2) {Γ_rect : List (Fin M_rim.F)} (hΓ_cyc : M_rim.IsCycle Γ_rect)
    (f_side : Fin M_rim.F) (side : List ℕ)
    (hside : ∀ z : Fin M_rim.F, side.getD z.1 0 = 1 ↔ M_rim.toMap.SameFaceSide Γ_rect f_side z)
    {bdry_sub : List ℕ} (hbdry_nd : bdry_sub.Nodup) (h4 : 4 ≤ bdry_sub.length)
    (hΓ_lab : Γ_rect.map M_rim.lab = bdry_sub.map some) :
    let C' := M_rim.toMap.alignCycleToSide Γ_rect f_side
    let kept := keptFlagsBySide M_rim.toMap side
    let M_sp := concretePeelMap M_rim C' kept
    ∃ (f_sp : Fin M_sp.F)
      (splitIn : ∀ z : Fin M_rim.F, (onChosenSide M_rim.toMap Γ_rect f_side z ∨ M_rim.OnCycle Γ_rect z) → Fin M_sp.F),
      f_sp.1 = kept.idxOf (M_rim.t2 (C'.getD 0 f_side)) ∧
      (∀ z (hz : onChosenSide M_rim.toMap Γ_rect f_side z),
        (splitIn z (Or.inl hz)).1 = (oldToNewTable M_rim.toMap side).getD z.1 0) ∧
      M_sp.IsValid ∧ M_sp.eulerChar = 2 ∧
      M_sp.IsSimpleFace f_sp ∧ M_sp.faceLabs f_sp = bdry_sub.map some ∧
      (∀ u, M_sp.IsNode u ↔ ∃ z, (onChosenSide M_rim.toMap Γ_rect f_side z ∨ M_rim.OnCycle Γ_rect z) ∧ M_rim.lab z = some u) ∧
      (∀ z (hz : onChosenSide M_rim.toMap Γ_rect f_side z) (ps : List ℕ),
        M_rim.AppearsAround z ps → M_sp.AppearsAround (splitIn z (Or.inl hz)) ps) ∧
      (∀ z (hz : onChosenSide M_rim.toMap Γ_rect f_side z),
        ¬ M_sp.SameFace (splitIn z (Or.inl hz)) f_sp) ∧
      (∀ z₁ z₂ (h₁ : onChosenSide M_rim.toMap Γ_rect f_side z₁) (h₂ : onChosenSide M_rim.toMap Γ_rect f_side z₂),
        M_sp.SameFace (splitIn z₁ (Or.inl h₁)) (splitIn z₂ (Or.inl h₂)) ↔ M_rim.SameFace z₁ z₂) := by
  classical
  intro C' kept M_sp
  obtain ⟨e, f_sp, he_idx, _, hf_idx, hMsp_val, hMsp_chi, hMsp_lab, _, _, _, _, hMsp_fl, hMsp_iter, hMsp_face⟩ :=
    concretePeelMap_spec hMr_val hMr_chi hΓ_cyc f_side side hside
  have hC'_sfs := M_rim.toMap.alignCycleToSide_sameFaceSide_iff Γ_rect f_side
  have hC'_len : (M_rim.toMap.alignCycleToSide Γ_rect f_side).length = Γ_rect.length :=
    Map.alignCycleToSide_length M_rim.toMap Γ_rect f_side
  have hC'_len' : C'.length = Γ_rect.length := hC'_len
  have hΓ_len : Γ_rect.length = bdry_sub.length := by
    have := congrArg List.length hΓ_lab; simpa using this
  have hkeep_iff : ∀ z : Fin M_rim.F,
      (M_rim.toMap.SameFaceSide C' f_side z ∨ M_rim.toMap.SameFaceSide C' f_side (M_rim.t2 z)) ↔
      (onChosenSide M_rim.toMap Γ_rect f_side z ∨ M_rim.OnCycle Γ_rect z) := by
    intro z
    rw [hC'_sfs, hC'_sfs]
    obtain ⟨_, _, hcov⟩ := M_rim.toMap.cycle_two_sides hMr_val.1 hMr_chi hΓ_cyc
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · by_cases hon : M_rim.OnCycle Γ_rect z
        · exact Or.inr hon
        · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩)) h.symm)
    · rintro (h | hon)
      · exact Or.inl h.symm
      · obtain ⟨c, hc, hse⟩ := hon
        have hsf_t0 : ∀ a, M_rim.SameFaceSide Γ_rect a (M_rim.t0 a) := fun a =>
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        rcases (M_rim.toMap.sameEdge_iff hMr_val.1).mp hse with rfl | rfl | rfl | rfl
        · exact hcov z hc f_side
        · rcases hcov c hc f_side with h1 | h2
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 (hsf_t0 c))
          · rw [← hMr_val.1.t0_t2]
            exact Or.inr (Relation.EqvGen.trans _ _ _ h2 (hsf_t0 (M_rim.t2 c)))
        · rw [hMr_val.1.t2_t2]; exact (hcov c hc f_side).symm
        · rw [← hMr_val.1.t0_t2, hMr_val.1.t2_t2]
          rcases hcov c hc f_side with h1 | h2
          · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 (hsf_t0 c))
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h2 (hsf_t0 (M_rim.t2 c)))
  let splitIn : ∀ z : Fin M_rim.F, (onChosenSide M_rim.toMap Γ_rect f_side z ∨ M_rim.OnCycle Γ_rect z) → Fin M_sp.F :=
    fun z hz => e ⟨z, (hkeep_iff z).mpr hz⟩
  have hC'_lab : ∀ i : Fin C'.length, M_rim.lab C'[i] = some (bdry_sub[i.1]'(by wr_omega)) := fun i => by
    have hget : (Γ_rect.map M_rim.lab)[i.1]'(by simp [← hC'_len']) = (bdry_sub.map some)[i.1]'(by simp; wr_omega) := by
      simp [hΓ_lab]
    simp only [List.getElem_map] at hget
    have hCi : C'[i] = if M_rim.SameFaceSide Γ_rect f_side (Γ_rect[i.1]'(by wr_omega)) then
        Γ_rect[i.1]'(by wr_omega) else M_rim.t2 (Γ_rect[i.1]'(by wr_omega)) := by
      change C'[i.1]'i.2 = _
      simp only [C', Map.alignCycleToSide, List.getElem_map]
    rw [hCi]; split_ifs
    · exact hget
    · exact ((hMr_val.2.1 _).2).trans hget
  have hf_lab_iter : ∀ i : Fin bdry_sub.length, M_sp.lab (M_sp.faceStep^[i.1] f_sp) = some bdry_sub[i] := fun i =>
    (hMsp_iter ⟨i.1, by wr_omega⟩).2.trans (hC'_lab ⟨i.1, by wr_omega⟩)
  have hfl : M_sp.faceLength f_sp = bdry_sub.length := hMsp_fl.trans (hC'_len.trans hΓ_len)
  have hf_simple : M_sp.IsSimpleFace f_sp :=
    rimFace_isSimpleFace hMsp_val (by wr_omega) hbdry_nd hfl hf_lab_iter
  have hf_labs : M_sp.faceLabs f_sp = bdry_sub.map some := by
    apply List.ext_getElem
    · simp [NodeMap.faceLabs, Map.faceFlags, hfl]
    · intro i h1 _
      have hi : i < bdry_sub.length := by simpa [NodeMap.faceLabs, Map.faceFlags, hfl] using h1
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
      exact hf_lab_iter ⟨i, hi⟩
  have hotn := oldToNewTable_getD_eq M_rim.toMap side
  obtain ⟨_, hkept_mem⟩ := keptFlagsBySide_spec Γ_rect f_side side hside
  refine ⟨f_sp, splitIn, ?_, ?_, hMsp_val, hMsp_chi, hf_simple, hf_labs, ?_, ?_, ?_, ?_⟩
  · rw [hf_idx, List.getD_eq_getElem _ _ (by rw [hC'_len]; exact hΓ_cyc.1)]
  · intro z hz
    have hzk : z ∈ kept := (hkept_mem z).mpr (Or.inl hz.symm)
    exact (he_idx ⟨z, (hkeep_iff z).mpr (Or.inl hz)⟩).trans (hotn z hzk).symm
  · intro u
    constructor
    · rintro ⟨x, hx⟩
      have hlab := hMsp_lab (e.symm x)
      rw [Equiv.apply_symm_apply] at hlab
      exact ⟨(e.symm x).1, (hkeep_iff _).mp (e.symm x).2, hlab.symm.trans hx⟩
    · rintro ⟨z, hz, hlab⟩
      exact ⟨splitIn z hz, (hMsp_lab ⟨z, (hkeep_iff z).mpr hz⟩).trans hlab⟩
  · intro z hz ps happ
    exact (hMsp_face z ((hC'_sfs _ _).mpr hz.symm)).2.2.2.2.2 ps happ
  · intro z hz h
    exact (hMsp_face z ((hC'_sfs _ _).mpr hz.symm)).2.1 h.symm
  · intro z₁ z₂ h₁ h₂
    exact (hMsp_face z₁ ((hC'_sfs _ _).mpr h₁.symm)).2.2.2.2.1 ⟨z₂, (hkeep_iff z₂).mpr (Or.inl h₂)⟩

/-! ## 4. Path and Slice Helpers for Rectangle Certification -/

lemma subSlice_eq_endpoints_range (L : List ℕ) (a b : ℕ) (hab : a < b) (hb : b < L.length) :
    Wall.subSlice L a b = [L[a]'(by wr_omega)] ++
      ((List.range (b - a - 1)).map fun d => L.getD (a + 1 + d) 0) ++ [L[b]'hb] := by
  apply List.ext_getElem (by simp [Wall.subSlice]; wr_omega)
  intro t ht1 _
  have ht : t < b - a + 1 := by simp only [Wall.subSlice, List.length_take, List.length_drop] at ht1; wr_omega
  simp only [Wall.subSlice, List.getElem_take, List.getElem_drop]
  by_cases h0 : t = 0
  · subst h0; simp
  · by_cases hlast : t = b - a
    · subst hlast
      rw [List.getElem_append_right (by simp; wr_omega)]
      simp [show a + (b - a) = b by wr_omega]
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_singleton, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by wr_omega : a + 1 + (t - 1) < L.length)]
      congr 1; wr_omega

lemma pullPath_first_eq (vInv eInv : ℕ → ℕ) {P : Path} (hne : P.verts ≠ []) :
    (pullPath vInv eInv P).first = vInv P.first := by
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons _ _ => simp [pullPath, Path.first, hv]

lemma pullPath_last_eq (vInv eInv : ℕ → ℕ) {P : Path} (hne : P.verts ≠ []) :
    (pullPath vInv eInv P).last = vInv P.last := by
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [pullPath]; wr_omega),
      List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega : P.verts.length - 1 < P.verts.length)]
  simp [pullPath]

lemma tracedRailData_of_tracePathDet {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : R.map.IsNode P.first) (hlast_node : R.map.IsNode P.last)
    (hno_center : ∀ e ∈ P.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    {isNode : ℕ → Bool} (hisNode : ∀ v < S.graph.n, isNode v = true ↔ R.map.IsNode v)
    {edgeCell : ℕ → ℕ} (hedgeCell : ∀ e < S.graph.m,
      ∃ h : edgeCell e < R.cells.length, e ∈ (R.cells[edgeCell e]'h).edges)
    {chordOf : ℕ → ℕ → ℕ → ℕ}
    (hchordOf : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (u v : ℕ),
      u ∈ R.cells[i].ports → v ∈ R.cells[i].ports → u ≠ v →
      chordOf i.1 u v = ((T.cellData i hi).chord u v).1)
    {res : List ℕ × List ℕ} (hres : tracePathDet P isNode edgeCell chordOf = res) :
    ∃ tr : TracedRailData T P, tr.Φ.map Fin.val = res.1 ∧ tr.nds = res.2 := by
  have hsp := tracePathDet_spec T hR hCyl hP hP_len hfirst_node hlast_node hno_center hisNode hedgeCell hchordOf
  subst hres
  obtain ⟨hΦ_pos, hnds_len, hnds_nd, hnds_hd, hnds_last, hnds_iff, hΦ_sp⟩ := hsp
  let Φ_fin : List (Fin T.map.F) := List.ofFn fun k : Fin (tracePathDet P isNode edgeCell chordOf).1.length =>
    ⟨(tracePathDet P isNode edgeCell chordOf).1[k], (hΦ_sp k).choose⟩
  refine ⟨{
    Φ := Φ_fin, nds := (tracePathDet P isNode edgeCell chordOf).2
    hΦ_pos := by simpa [Φ_fin] using hΦ_pos
    hnds_len := by simpa [Φ_fin] using hnds_len
    hnds_nd := hnds_nd, hnds_hd := hnds_hd, hnds_last := hnds_last, hnds_iff := hnds_iff
    hΦ_spec := fun k => by simpa [Φ_fin] using (hΦ_sp ⟨k.1, by simpa [Φ_fin] using k.2⟩).choose_spec },
    List.ext_getElem (by simp [Φ_fin]) fun k _ _ => by simp [Φ_fin], rfl⟩

end

end MinorDecomp
