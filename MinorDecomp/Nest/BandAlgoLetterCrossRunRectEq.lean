/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import MinorDecomp.Nest.BandAlgoStripRectRim
import MinorDecomp.Wram.FastArithHook

/-!
# Equality Between Crosscap and Generic Strip Rectangle Pipelines (`BandAlgoLetterCrossRunRectEq`)

Compares the crosscap Stage 2 pipeline `letterCrossRectDet idx cr st`
(`Nest/BandAlgoLetterCrossDet.lean`) with the letter-independent rectangle pipeline
`letterStripRectDet idx.n idx.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z (lcRunStripPart st) st.YQ.reverse`
(`Nest/BandAlgoLetterHandleDet.lean`).

Unfolding both definitions shows:
- Sixteen of the seventeen fields (`Zl`, `selAll`, `rails_g`, `rails_S`, `f_rect`, `rectCells`,
  `rectVMask`, `rectEMask`, `x1`, `xR`, `yR`, `y1`, `inX`, `inR`, `inY`, `inL`) are unconditionally
  equal (`lcRunRectEq_fields`).
- The single remaining field `M_rect` agrees whenever the three rim/trace guards (`hOut`, `hftr`,
  `hrim`) hold, and differs only in the unreachable fallback branch where `letterCrossRectDet`
  returns `cr.M_out` while `letterStripRectDet` returns
  `relabelNodeMap st.R_st.map (cr.keptV.getD · 0)`.
- Consequently, the full structure equality holds under the three guards (`lcRunRectEq_of_guards`),
  and in particular whenever `st.R_st` is a valid rendition of the strip society with at least 4
  society vertices and all cells of terminal-length at most 3 (`lcRunRectEq_of_rendition`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Extract the generic `LetterStripPart` from a crosscap strip output `LetterCrossStripOut`. -/
def lcRunStripPart (st : LetterCrossStripOut) : LetterStripPart :=
  ⟨st.Q_orig, st.XQ, st.YQ, st.M_V, st.M_E, st.R_st⟩

end

public section

/-- Full equality `letterCrossRectDet idx cr st = letterStripRectDet … st.YQ.reverse` whenever
the three rim/trace guards hold. -/
theorem lcRunRectEq_of_guards (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut)
    (hOut : st.R_st.outer < st.R_st.map.F)
    (hftr : st.R_st.map.F + 2 <
      (stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F)
    (hrim :
      let S_st := stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse
      let M_tr := stripTracedMapDet st.R_st (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites)
      M_tr.F + 2 < (M_tr.rimFold (findRimCornersDet M_tr ⟨st.R_st.map.F + 2, hftr⟩ S_st.sites)).F) :
    letterCrossRectDet idx cr st =
      letterStripRectDet idx.n idx.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
        (lcRunStripPart st) st.YQ.reverse := by
  dsimp only [letterCrossRectDet, letterStripRectDet, lcRunStripPart]
  rw [dite_eq_left hOut, dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hftr,
    dite_eq_left hrim, dite_eq_left hrim]

/-- Full equality `letterCrossRectDet idx cr st = letterStripRectDet … st.YQ.reverse` under the
rendition hypotheses on the strip society `S_st` (via `stripTracedRimDet_closed`). -/
theorem lcRunRectEq_of_rendition (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut)
    (hS_st : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).IsValid)
    (hR_st : st.R_st.IsRendition (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse))
    (hR_ord : ∀ c ∈ st.R_st.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites.length) :
    letterCrossRectDet idx cr st =
      letterStripRectDet idx.n idx.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
        (lcRunStripPart st) st.YQ.reverse := by
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_st hR_st hR_ord hΩ_len4
  exact lcRunRectEq_of_guards idx cr st hR_st.outer_appears.1 hftr
    (by dsimp only; rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2)

/-- Helper: when any of the three rim/trace guards fails, both `letterCrossRectDet` and
`letterStripRectDet` return their fallback records, which agree on all fields except `M_rect`. -/
private theorem lcRunRectEq_cases_core (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) :
    let C := letterCrossRectDet idx cr st
    let S := letterStripRectDet idx.n idx.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
      (lcRunStripPart st) st.YQ.reverse
    let S_st := stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse
    (∃ (hOut : st.R_st.outer < st.R_st.map.F),
      let cs₁ := findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites
      let M_tr := stripTracedMapDet st.R_st cs₁
      ∃ (hftr : st.R_st.map.F + 2 < M_tr.F),
        let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨st.R_st.map.F + 2, hftr⟩ S_st.sites)
        M_tr.F + 2 < M_rim.F ∧ C = S) ∨
    (C.Zl = S.Zl ∧ C.selAll = S.selAll ∧ C.rails_g = S.rails_g ∧ C.rails_S = S.rails_S ∧
     C.f_rect = S.f_rect ∧ C.rectCells = S.rectCells ∧
     C.rectVMask = S.rectVMask ∧ C.rectEMask = S.rectEMask ∧
     C.x1 = S.x1 ∧ C.xR = S.xR ∧ C.yR = S.yR ∧ C.y1 = S.y1 ∧
     C.inX = S.inX ∧ C.inR = S.inR ∧ C.inY = S.inY ∧ C.inL = S.inL ∧
     C.M_rect = cr.M_out ∧ S.M_rect = relabelNodeMap st.R_st.map (fun u => cr.keptV.getD u 0)) := by
  dsimp only
  by_cases hOut : st.R_st.outer < st.R_st.map.F
  · by_cases hftr : st.R_st.map.F + 2 <
        (stripTracedMapDet st.R_st
          (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
            (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F
    · by_cases hrim :
          (stripTracedMapDet st.R_st
            (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
              (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F + 2 <
          ((stripTracedMapDet st.R_st
            (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
              (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).rimFold
            (findRimCornersDet
              (stripTracedMapDet st.R_st
                (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
                  (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites))
              ⟨st.R_st.map.F + 2, hftr⟩
              (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ.reverse).sites)).F
      · refine Or.inl ⟨hOut, hftr, hrim, ?_⟩
        dsimp only [letterCrossRectDet, letterStripRectDet, lcRunStripPart]
        rw [dite_eq_left hOut, dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hftr,
          dite_eq_left hrim, dite_eq_left hrim]
      · right
        dsimp only [letterCrossRectDet, letterStripRectDet, lcRunStripPart]
        rw [dite_eq_left hOut, dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hftr,
          dite_eq_right hrim, dite_eq_right hrim]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · right
      dsimp only [letterCrossRectDet, letterStripRectDet, lcRunStripPart]
      rw [dite_eq_left hOut, dite_eq_left hOut, dite_eq_right hftr, dite_eq_right hftr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · right
    dsimp only [letterCrossRectDet, letterStripRectDet, lcRunStripPart]
    rw [dite_eq_right hOut, dite_eq_right hOut]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unconditional equality of the sixteen fields other than `M_rect` between `letterCrossRectDet`
and `letterStripRectDet` with `YQd = st.YQ.reverse`. -/
theorem lcRunRectEq_fields (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) :
    let C := letterCrossRectDet idx cr st
    let S := letterStripRectDet idx.n idx.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
      (lcRunStripPart st) st.YQ.reverse
    C.Zl = S.Zl ∧ C.selAll = S.selAll ∧ C.rails_g = S.rails_g ∧ C.rails_S = S.rails_S ∧
    C.f_rect = S.f_rect ∧ C.rectCells = S.rectCells ∧
    C.rectVMask = S.rectVMask ∧ C.rectEMask = S.rectEMask ∧
    C.x1 = S.x1 ∧ C.xR = S.xR ∧ C.yR = S.yR ∧ C.y1 = S.y1 ∧
    C.inX = S.inX ∧ C.inR = S.inR ∧ C.inY = S.inY ∧ C.inL = S.inL := by
  rcases lcRunRectEq_cases_core idx cr st with ⟨_, _, _, hEq⟩ | h
  · dsimp only; rw [hEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end

end MinorDecomp
