/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarDet
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import MinorDecomp.Nest.BandAlgoStripRectRim
import MinorDecomp.Wram.FastArithHook

/-!
# Equality Between Planar and Generic Strip Rectangle Pipelines (`BandAlgoPlanarRunRectEq`)

Compares the planar Stage 2 pipeline `planarRectDet I cr st` (`Nest/BandAlgoPlanarDet.lean`) with
the band-independent rectangle pipeline
`letterStripRectDet I.n I.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z (lpRunRectStripPart st) st.YQ`
(`Nest/BandAlgoLetterHandleDet.lean`).

- `lpRunRectStripPart st`: packs `st : PlanarStripOut` into `LetterStripPart`.
- `LpRunRectEq I rc S`: field-by-field agreement between `rc : PlanarRectDet` and
  `S : LetterCrossRectDet`, including `rc.zMask = markListMask I.S.graph.n S.Zl`.
- `lpRunRectEq_of_guards`: proves `LpRunRectEq` whenever the three rim/trace guards (`hOut`,
  `hftr`, `hrim`) hold.
- `lpRunRectEq_of_rendition` and `lpRunRect_masks_len`: discharge the three guards from the strip
  rendition hypotheses via `stripTracedRimDet_closed`, giving both `LpRunRectEq` and the exact
  mask lengths `rc.rectVMask.length = I.S.graph.n`, `rc.rectEMask.length = I.S.graph.m`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Extract the generic `LetterStripPart` from a planar strip output `PlanarStripOut`. -/
def lpRunRectStripPart (st : PlanarStripOut) : LetterStripPart :=
  ⟨st.Q_orig, st.XQ, st.YQ, st.M_V, st.M_E, st.R_st⟩

/-- Field-by-field equality between a planar rectangle `rc : PlanarRectDet` and a generic strip
rectangle `S : LetterCrossRectDet`, including `rc.zMask = markListMask I.S.graph.n S.Zl`. -/
structure LpRunRectEq (I : Lemma107PlanarInput) (rc : PlanarRectDet)
    (S : LetterCrossRectDet) : Prop where
  hZl : rc.Zl = S.Zl
  hzMask : rc.zMask = markListMask I.S.graph.n S.Zl
  hselAll : rc.selAll = S.selAll
  hrails_g : rc.rails_g = S.rails_g
  hrails_S : rc.rails_S = S.rails_S
  hM_rect : rc.M_rect = S.M_rect
  hf_rect : rc.f_rect = S.f_rect
  hrectCells : rc.rectCells = S.rectCells
  hrectVMask : rc.rectVMask = S.rectVMask
  hrectEMask : rc.rectEMask = S.rectEMask
  hx1 : rc.x1 = S.x1
  hxR : rc.xR = S.xR
  hyR : rc.yR = S.yR
  hy1 : rc.y1 = S.y1
  hinX : rc.inX = S.inX
  hinR : rc.inR = S.inR
  hinY : rc.inY = S.inY
  hinL : rc.inL = S.inL

end

private def lpToPlanarRectDet (G : Graph) (S : LetterCrossRectDet) : PlanarRectDet :=
  { Zl := S.Zl, zMask := markListMask G.n S.Zl, selAll := S.selAll,
    rails_g := S.rails_g, rails_S := S.rails_S,
    M_rect := S.M_rect, f_rect := S.f_rect, rectCells := S.rectCells,
    rectVMask := S.rectVMask, rectEMask := S.rectEMask,
    x1 := S.x1, xR := S.xR, yR := S.yR, y1 := S.y1,
    inX := S.inX, inR := S.inR, inY := S.inY, inL := S.inL }

private theorem lpRunRectEq_of_toPlanar (I : Lemma107PlanarInput) (S : LetterCrossRectDet) :
    LpRunRectEq I (lpToPlanarRectDet I.S.graph S) S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- Full field-by-field agreement `LpRunRectEq` between `planarRectDet I cr st` and
`letterStripRectDet … st.YQ` whenever the three rim/trace guards hold. -/
theorem lpRunRectEq_of_guards (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut)
    (hOut : st.R_st.outer < st.R_st.map.F)
    (hftr : st.R_st.map.F + 2 <
      (stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites)).F)
    (hrim :
      let S_st := stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ
      let M_tr := stripTracedMapDet st.R_st (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites)
      M_tr.F + 2 < (M_tr.rimFold (findRimCornersDet M_tr ⟨st.R_st.map.F + 2, hftr⟩ S_st.sites)).F) :
    LpRunRectEq I (planarRectDet I cr st)
      (letterStripRectDet I.n I.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
        (lpRunRectStripPart st) st.YQ) := by
  suffices hEq : planarRectDet I cr st =
      lpToPlanarRectDet I.S.graph
        (letterStripRectDet I.n I.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
          (lpRunRectStripPart st) st.YQ) by
    rw [hEq]
    exact lpRunRectEq_of_toPlanar I _
  dsimp only [planarRectDet, letterStripRectDet, lpRunRectStripPart, lpToPlanarRectDet]
  rw [dite_eq_left hOut, dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hftr,
    dite_eq_left hrim, dite_eq_left hrim]

/-- Full field-by-field agreement `LpRunRectEq` under the strip rendition hypotheses (via
`stripTracedRimDet_closed`). -/
theorem lpRunRectEq_of_rendition (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut)
    (hS_st : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid)
    (hR_st : st.R_st.IsRendition (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ))
    (hR_ord : ∀ c ∈ st.R_st.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length) :
    LpRunRectEq I (planarRectDet I cr st)
      (letterStripRectDet I.n I.S.graph cr.S_g cr.keptV cr.keptE cr.P_crop st.M_Z
        (lpRunRectStripPart st) st.YQ) := by
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_st hR_st hR_ord hΩ_len4
  exact lpRunRectEq_of_guards I cr st hR_st.outer_appears.1 hftr
    (by dsimp only; rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2)

/-- Under the strip rendition hypotheses, the Stage (b) vertex and edge masks of `planarRectDet`
have exact lengths `I.S.graph.n` and `I.S.graph.m`. -/
theorem lpRunRect_masks_len (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut)
    (hS_st : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid)
    (hR_st : st.R_st.IsRendition (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ))
    (hR_ord : ∀ c ∈ st.R_st.cells, c.ports.length ≤ 3)
    (hΩ_len4 : 4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length) :
    (planarRectDet I cr st).rectVMask.length = I.S.graph.n ∧
    (planarRectDet I cr st).rectEMask.length = I.S.graph.m := by
  have heq := lpRunRectEq_of_rendition I cr st hS_st hR_st hR_ord hΩ_len4
  rw [heq.hrectVMask, heq.hrectEMask]
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_st hR_st hR_ord hΩ_len4
  have hOut : st.R_st.outer < st.R_st.map.F := hR_st.outer_appears.1
  have hrim :
      (stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites)).F + 2 <
      ((stripTracedMapDet st.R_st
        (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites)).rimFold
        (findRimCornersDet
          (stripTracedMapDet st.R_st
            (findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩
              (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites))
          ⟨st.R_st.map.F + 2, hftr⟩
          (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites)).F := by
    rw [← hMrim_eq, ← hr_rim_val]; exact rim.r_rim.2
  constructor <;> (
    dsimp only [letterStripRectDet, lpRunRectStripPart]
    rw [dite_eq_left hOut, dite_eq_left hftr, dite_eq_left hrim]
    dsimp only [lcRectPeelStage]
    exact markListMask_length _ _)

end

end MinorDecomp
