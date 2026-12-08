/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertStrip
public import MinorDecomp.Nest.BandAlgoStripRectCert
public import MinorDecomp.Nest.Lemma107PlanarCore
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2 Rectangle Certification for Planar Lemma 10.7 (`BandAlgoPlanarCertRect`)

Certifies the deterministic rectangle cut of `planarRectDet` (`Nest/BandAlgoPlanarDet.lean`) by
applying the kind-independent certificate `stripRectDet_cert` (`Nest/BandAlgoStripRectCert.lean`)
to the planar strip `st_drawn` on `cc.rc.S_g` and lifting the resulting `RetainedRectData` from
`cc.rc.S_g` to `I.S` via `cc.rc.emb` (`keptV`, `keptE`), proving `PlanarRectCert`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Lifting helpers for `rectPeelMapDet`, `rectKeptCellsDet`, and `lcNodeList` -/

private lemma relabelNodeMap_comp (M : NodeMap) (f g : ℕ → ℕ) :
    relabelNodeMap M (fun u => f (g u)) =
      { toMap := (relabelNodeMap M g).toMap, lab := fun z => ((relabelNodeMap M g).lab z).map f } := by
  simp only [relabelNodeMap, Option.map_map]
  rfl

private lemma rectPeelMapDet_comp (M_rim : NodeMap) (Γ_rect : List (Fin M_rim.F))
    (side : List ℕ) (f embV : ℕ → ℕ) :
    rectPeelMapDet M_rim Γ_rect side (fun u => f (embV u)) =
      { toMap := (rectPeelMapDet M_rim Γ_rect side embV).toMap
        lab := fun z => ((rectPeelMapDet M_rim Γ_rect side embV).lab z).map f } :=
  relabelNodeMap_comp _ f embV

private lemma rectKeptCellsDet_comp (cells : List Cell) (cellFace : ℕ → ℕ)
    (side otn : List ℕ) (f g embV embE : ℕ → ℕ) :
    rectKeptCellsDet cells cellFace side otn (fun u => f (embV u)) (fun i => g (embE i)) =
      (rectKeptCellsDet cells cellFace side otn embV embE).map fun c =>
        { ports := c.ports.map f, verts := c.verts.map f, edges := c.edges.map g, face := c.face } := by
  unfold rectKeptCellsDet
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.map_map]
  rfl

private lemma lcNodeList_mem_iff (M : NodeMap) (v : ℕ) :
    v ∈ lcNodeList M ↔ M.IsNode v := by
  unfold lcNodeList
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, hsome⟩
    by_cases h0 : M.labN z = 0
    · simp [h0] at hsome
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hsome
      have hsucc : M.labN z = v + 1 := by wr_omega
      exact ⟨⟨z, hz⟩, (labN_eq_succ_iff M (z := ⟨z, hz⟩)).mp hsucc⟩
  · rintro ⟨z, hz⟩
    refine ⟨z.1, z.2, ?_⟩
    have hsucc : M.labN z.1 = v + 1 := (labN_eq_succ_iff M (z := z)).mpr hz
    simp [hsucc]

private lemma lcRectPeelStage_eq_stripRectPeelDet (G : Graph) (cells : List Cell)
    (faceAs : List ℕ) (M_rim : NodeMap) (r_rim : Fin M_rim.F)
    (kX i1 iR jR j1 : ℕ) (trR trL : List ℕ × List ℕ) (fV fE embV embE : ℕ → ℕ) :
    let res := lcRectPeelStage G cells faceAs M_rim r_rim kX i1 iR jR j1 trR trL
      (fun u => fV (embV u)) (fun i => fE (embE i))
    let sr := stripRectPeelDet cells faceAs M_rim r_rim kX i1 iR jR j1 trR trL embV embE
    res.1 = { toMap := sr.1.toMap, lab := fun z => (sr.1.lab z).map fV } ∧
    res.2.1 = sr.2.1 ∧
    res.2.2.1 = (sr.2.2.1.map fun c =>
      { ports := c.ports.map fV, verts := c.verts.map fV, edges := c.edges.map fE, face := c.face }) ∧
    res.2.2.2.1 = markListMask G.n (lcNodeList res.1 ++ res.2.2.1.flatMap Cell.verts) ∧
    res.2.2.2.2.1 = markListMask G.m (res.2.2.1.flatMap Cell.edges) ∧
    res.2.2.2.2.2.1 = sr.2.2.2.1.map fV ∧
    res.2.2.2.2.2.2 = sr.2.2.2.2.map fV := by
  dsimp only [lcRectPeelStage, stripRectPeelDet]
  refine ⟨rectPeelMapDet_comp _ _ _ _ _, rfl, rectKeptCellsDet_comp _ _ _ _ _ _ _ _,
    rfl, rfl, ?_, ?_⟩
  · rw [List.map_map]; rfl
  · rw [List.map_map]; rfl

private lemma dite3_eq_left {α : Type*} {p₁ : Prop} [Decidable p₁] {p₂ : p₁ → Prop}
    [∀ h, Decidable (p₂ h)] {p₃ : ∀ h₁, p₂ h₁ → Prop} [∀ h₁ h₂, Decidable (p₃ h₁ h₂)]
    {f : ∀ h₁ h₂, p₃ h₁ h₂ → α} {d₁ d₂ d₃ : α}
    (h₁ : p₁) (h₂ : p₂ h₁) (h₃ : p₃ h₁ h₂) :
    (if a : p₁ then if b : p₂ a then if c : p₃ a b then f a b c else d₃ else d₂ else d₁) =
      f h₁ h₂ h₃ := by
  rw [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃]

private lemma planarRect_rim_bounds {G : Graph} {M_V M_E XQ YQ : List ℕ} {R_st : Rendition}
    (hS_valid : (stripRenumberedSociety G M_V M_E XQ YQ).IsValid)
    (hR_sub : R_st.IsRendition (stripRenumberedSociety G M_V M_E XQ YQ))
    (hR_ord : R_st.IsOrdinary)
    (hΩ_len4 : 4 ≤ (stripRenumberedSociety G M_V M_E XQ YQ).sites.length) :
    let S_st := stripRenumberedSociety G M_V M_E XQ YQ
    ∃ (hOut : R_st.outer < R_st.map.F),
      let cs₁ := findRimCornersDet R_st.map ⟨R_st.outer, hOut⟩ S_st.sites
      let M_tr := stripTracedMapDet R_st cs₁
      let f_tr := R_st.map.F + 2
      ∃ (hftr : f_tr < M_tr.F),
        let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_st.sites)
        M_tr.F + 2 < M_rim.F := by
  have hOut : R_st.outer < R_st.map.F := hR_sub.outer_appears.1
  obtain ⟨_, hftr, rim, _, _, _, hMrim_eq, hr_rim_val, _, _⟩ :=
    stripTracedRimDet_closed hS_valid hR_sub hR_ord hΩ_len4
  refine ⟨hOut, hftr, ?_⟩
  dsimp only
  rw [← hMrim_eq, ← hr_rim_val]
  exact rim.r_rim.2

private lemma stripRectDet_eq_of_bounds (G : Graph) (M_V M_E XQ YQ : List ℕ)
    (R_st : Rendition) (r1 rR : Path)
    (hOut : R_st.outer < R_st.map.F) :
    let S_st := stripRenumberedSociety G M_V M_E XQ YQ
    let cs₁ := findRimCornersDet R_st.map ⟨R_st.outer, hOut⟩ S_st.sites
    let M₁ := R_st.map.rimFold cs₁
    let M_tr := stripTracedMapDet R_st cs₁
    let f_tr := R_st.map.F + 2
    ∀ (hftr : f_tr < M_tr.F),
    let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_st.sites)
    ∀ (hrim : M_tr.F + 2 < M_rim.F),
    let i1 := XQ.idxOf r1.first; let iR := XQ.idxOf rR.first
    let jR := YQ.idxOf rR.last; let j1 := YQ.idxOf r1.last
    let f_dummy := if hd : R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨R_st.map.F + 2, hd⟩).1 else 0
    let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: R_st.cells
    let isNode_tr := lcIsNodeFn M_tr S_st.graph.n
    let edgeCell_tr := lcEdgeCellFn R_st.cells S_st.graph.m
    let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
    let origV := subOrigV G.n (markPred M_V)
    let origE := maskOrigE G M_E
    let vInv_st := ascInvTable G.n origV
    let eInv_st := ascInvTable G.m origE
    let pullSt := pullPath (fun u => vInv_st.getD u 0) (fun e => eInv_st.getD e 0)
    let trR := tracePathDet (pullSt rR) isNode_tr edgeCell_tr chordOf_tr
    let trL := tracePathDet (pullSt r1).reverse isNode_tr edgeCell_tr chordOf_tr
    let sr := stripRectPeelDet R_st.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
      M_rim ⟨M_tr.F + 2, hrim⟩ XQ.length i1 iR jR j1 trR trL
      (fun u => origV.getD u 0) (fun i => origE.getD i 0)
    stripRectDet G M_V M_E XQ YQ R_st r1 rR =
      { M_rect := sr.1, f_rect := sr.2.1, rectCells := sr.2.2.1
        x1 := r1.first, xR := rR.first, yR := rR.last, y1 := r1.last
        inX := (XQ.drop (i1 + 1)).take (iR - i1 - 1)
        inR := sr.2.2.2.1
        inY := (YQ.drop (jR + 1)).take (j1 - jR - 1)
        inL := sr.2.2.2.2 } := fun hftr hrim =>
  dite3_eq_left hOut hftr hrim

private lemma planarRectDet_eq_of_bounds (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut)
    (hOut : st.R_st.outer < st.R_st.map.F) :
    let S_st := stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ
    let cs₁ := findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites
    let M₁ := st.R_st.map.rimFold cs₁
    let M_tr := stripTracedMapDet st.R_st cs₁
    let f_tr := st.R_st.map.F + 2
    ∀ (hftr : f_tr < M_tr.F),
    let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_st.sites)
    ∀ (hrim : M_tr.F + 2 < M_rim.F),
    let Z_g : Finset ℕ := (Finset.range cr.S_g.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
    let dOrig := delEdgeOrig cr.S_g.graph Z_g
    let orientRail (P : Path) : Path :=
      let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId cr.S_g.graph Z_g e) 0⟩
      if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
    let rails_g := (List.range (8 * I.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
    let rails_S := rails_g.map fun P =>
      Path.mk (P.verts.map (fun u => cr.keptV.getD u 0)) (P.edges.map (fun e => cr.keptE.getD e 0))
    let r1 := rails_g.getD 1 ⟨[], []⟩
    let rR := rails_g.getD (8 * I.n - 2) ⟨[], []⟩
    let i1 := st.XQ.idxOf r1.first; let iR := st.XQ.idxOf rR.first
    let jR := st.YQ.idxOf rR.last; let j1 := st.YQ.idxOf r1.last
    let f_dummy := if hd : st.R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨st.R_st.map.F + 2, hd⟩).1 else 0
    let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: st.R_st.cells
    let isNode_tr := lcIsNodeFn M_tr S_st.graph.n
    let edgeCell_tr := lcEdgeCellFn st.R_st.cells S_st.graph.m
    let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
    let origV := subOrigV cr.S_g.graph.n (markPred st.M_V)
    let origE := maskOrigE cr.S_g.graph st.M_E
    let vInv_st := ascInvTable cr.S_g.graph.n origV
    let eInv_st := ascInvTable cr.S_g.graph.m origE
    let pullSt := pullPath (fun u => vInv_st.getD u 0) (fun e => eInv_st.getD e 0)
    let trR := tracePathDet (pullSt rR) isNode_tr edgeCell_tr chordOf_tr
    let trL := tracePathDet (pullSt r1).reverse isNode_tr edgeCell_tr chordOf_tr
    let fV (u : ℕ) : ℕ := cr.keptV.getD u 0
    let fE (e : ℕ) : ℕ := cr.keptE.getD e 0
    let Zl := (ascCompactList cr.S_g.graph.n st.M_Z).map fV
    let res := lcRectPeelStage I.S.graph st.R_st.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
      M_rim ⟨M_tr.F + 2, hrim⟩ st.XQ.length i1 iR jR j1 trR trL
      (fun u => fV (origV.getD u 0)) (fun i => fE (origE.getD i 0))
    planarRectDet I cr st =
      { Zl := Zl, zMask := markListMask I.S.graph.n Zl
        selAll := rails_g.map fun P => (cr.P_crop.paths.map Path.first).idxOf P.first
        rails_g := rails_g, rails_S := rails_S
        M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
        rectVMask := res.2.2.2.1, rectEMask := res.2.2.2.2.1
        x1 := (rails_S.getD 1 ⟨[], []⟩).first
        xR := (rails_S.getD (8 * I.n - 2) ⟨[], []⟩).first
        yR := (rails_S.getD (8 * I.n - 2) ⟨[], []⟩).last
        y1 := (rails_S.getD 1 ⟨[], []⟩).last
        inX := ((st.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map fV
        inR := res.2.2.2.2.2.1
        inY := ((st.YQ.drop (jR + 1)).take (j1 - jR - 1)).map fV
        inL := res.2.2.2.2.2.2 } := fun hftr hrim =>
  congrArg (fun p : NodeMap × ℕ × List Cell × List ℕ × List ℕ × List ℕ × List ℕ =>
    ({ Zl := _, zMask := _, selAll := _, rails_g := _, rails_S := _
       M_rect := p.1, f_rect := p.2.1, rectCells := p.2.2.1
       rectVMask := p.2.2.2.1, rectEMask := p.2.2.2.2.1
       x1 := _, xR := _, yR := _, y1 := _, inX := _, inR := p.2.2.2.2.2.1
       inY := _, inL := p.2.2.2.2.2.2 } : PlanarRectDet)) (dite3_eq_left hOut hftr hrim)

private lemma planarRectDet_peel_fields (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut)
    (hS_valid : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid)
    (hR_sub : st.R_st.IsRendition (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ))
    (hR_ord : st.R_st.IsOrdinary)
    (hΩ_len4 : 4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length) :
    let rc2 := planarRectDet I cr st
    let r1 := rc2.rails_g.getD 1 ⟨[], []⟩
    let rR := rc2.rails_g.getD (8 * I.n - 2) ⟨[], []⟩
    let out := stripRectDet cr.S_g.graph st.M_V st.M_E st.XQ st.YQ st.R_st r1 rR
    let fV (u : ℕ) : ℕ := cr.keptV.getD u 0
    let fE (e : ℕ) : ℕ := cr.keptE.getD e 0
    rc2.M_rect = { toMap := out.M_rect.toMap, lab := fun z => (out.M_rect.lab z).map fV } ∧
    rc2.f_rect = out.f_rect ∧
    rc2.rectCells = (out.rectCells.map fun c =>
      { ports := c.ports.map fV, verts := c.verts.map fV, edges := c.edges.map fE, face := c.face }) ∧
    rc2.rectVMask = markListMask I.S.graph.n (lcNodeList rc2.M_rect ++ rc2.rectCells.flatMap Cell.verts) ∧
    rc2.rectEMask = markListMask I.S.graph.m (rc2.rectCells.flatMap Cell.edges) ∧
    rc2.x1 = (rc2.rails_S.getD 1 ⟨[], []⟩).first ∧
    rc2.xR = (rc2.rails_S.getD (8 * I.n - 2) ⟨[], []⟩).first ∧
    rc2.yR = (rc2.rails_S.getD (8 * I.n - 2) ⟨[], []⟩).last ∧
    rc2.y1 = (rc2.rails_S.getD 1 ⟨[], []⟩).last ∧
    rc2.inX = out.inX.map fV ∧
    rc2.inY = out.inY.map fV ∧
    rc2.inR = out.inR.map fV ∧
    rc2.inL = out.inL.map fV := by
  obtain ⟨hOut, hftr, hrim⟩ := planarRect_rim_bounds hS_valid hR_sub hR_ord hΩ_len4
  have hrc2 := planarRectDet_eq_of_bounds I cr st hOut hftr hrim
  have hout := stripRectDet_eq_of_bounds cr.S_g.graph st.M_V st.M_E st.XQ st.YQ st.R_st
    ((planarRectDet I cr st).rails_g.getD 1 ⟨[], []⟩)
    ((planarRectDet I cr st).rails_g.getD (8 * I.n - 2) ⟨[], []⟩) hOut hftr hrim
  dsimp only at hrc2 hout ⊢
  rw [hout, hrc2]
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    lcRectPeelStage_eq_stripRectPeelDet I.S.graph st.R_st.cells _ _ _
      st.XQ.length _ _ _ _ _ _ (fun u => cr.keptV.getD u 0) (fun e => cr.keptE.getD e 0)
      (fun u => (subOrigV cr.S_g.graph.n (markPred st.M_V)).getD u 0)
      (fun i => (maskOrigE cr.S_g.graph st.M_E).getD i 0)
  exact ⟨h1, h2, h3, h4, h5, rfl, rfl, rfl, rfl, rfl, rfl, h6, h7⟩

/-! ## 2. Stage 2 Rectangle Certificate (`PlanarRectCert`, `planarRectDet_cert`) -/

public section

/-- Certificate that Stage 2 (`planarRectDet`) produces a valid `RetainedRectData` matching its
lifted map, outer face, cells, vertex/edge masks, and boundary vertices/intervals. -/
structure PlanarRectCert {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    (Z_g : Finset ℕ)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g Z_g (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (rc2 : PlanarRectDet) where
  rect : RetainedRectData cc.rc.S_g Z_g (8 * I.n) (bandStep_8n_ge4 cc.hn) st_drawn
  hM_rect : rc2.M_rect = rectMapLift cc.rc rect
  hf_rect : rc2.f_rect = rect.f_rect.1
  hrectCells : rc2.rectCells = liftRectCells cc.rc rect
  hrectVMask_len : rc2.rectVMask.length = I.S.graph.n
  hrectVMask_iff : ∀ v < I.S.graph.n,
    rc2.rectVMask.getD v 0 ≠ 0 ↔ v ∈ cc.rc.emb.vEmb '' rect.V_rect
  hrectEMask_len : rc2.rectEMask.length = I.S.graph.m
  hrectEMask_iff : ∀ e < I.S.graph.m,
    rc2.rectEMask.getD e 0 ≠ 0 ↔ e ∈ cc.rc.emb.eEmb '' rect.E_rect
  hx1 : rc2.x1 = cc.rc.emb.vEmb rect.x1
  hxR : rc2.xR = cc.rc.emb.vEmb rect.xR
  hyR : rc2.yR = cc.rc.emb.vEmb rect.yR
  hy1 : rc2.y1 = cc.rc.emb.vEmb rect.y1
  hinX : rc2.inX = rect.inX.map cc.rc.emb.vEmb
  hinR : rc2.inR = rect.inR.map cc.rc.emb.vEmb
  hinY : rc2.inY = rect.inY.map cc.rc.emb.vEmb
  hinL : rc2.inL = rect.inL.map cc.rc.emb.vEmb

/-- Core Stage 2 rectangle certification on opaque `cr : PlanarCropDet` and opaque `rc2 : PlanarRectDet`. -/
private theorem planarRectDet_cert_core {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    (cr : PlanarCropDet) (rc2 : PlanarRectDet) {st : PlanarStripOut}
    (hS_g_eq : cr.S_g = cc.rc.S_g)
    (hkeptV : ∀ u < cc.rc.S_g.graph.n, cr.keptV.getD u 0 = cc.rc.emb.vEmb u)
    (hkeptE : ∀ i < cc.rc.S_g.graph.m, cr.keptE.getD i 0 = cc.rc.emb.eEmb i)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hst_paths : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hst_proper : ∀ k : Fin (8 * I.n), ∀ v ∈ (st_drawn.rails k).inner, v ∉ cc.rc.S_g.sites)
    (hst_disj : ∀ a b : Fin (8 * I.n), a ≠ b →
      Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts})
    (hXeq : st_drawn.X' = st.XQ) (hYeq : st_drawn.Y' = st.YQ)
    (hVeq : ∀ v, v ∈ st_drawn.V_st ↔ v < cc.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0)
    (hEeq : st_drawn.E_st = {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0})
    (hR_sub : st.R_st.IsRendition (stripRenumberedSociety cc.rc.S_g.graph st.M_V st.M_E st.XQ st.YQ))
    (hR_ord : st.R_st.IsOrdinary)
    (hrails_g : ∀ k : Fin (8 * I.n), st_drawn.rails k = rc2.rails_g.getD k.1 ⟨[], []⟩)
    (hrails_S : ∀ k : Fin (8 * I.n),
      cc.rc.emb.pushPath (st_drawn.rails k) = rc2.rails_S.getD k.1 ⟨[], []⟩)
    (hpeel :
      let out := stripRectDet cr.S_g.graph st.M_V st.M_E st.XQ st.YQ st.R_st
        (rc2.rails_g.getD 1 ⟨[], []⟩) (rc2.rails_g.getD (8 * I.n - 2) ⟨[], []⟩)
      let fV (u : ℕ) : ℕ := cr.keptV.getD u 0
      let fE (e : ℕ) : ℕ := cr.keptE.getD e 0
      rc2.M_rect = { toMap := out.M_rect.toMap, lab := fun z => (out.M_rect.lab z).map fV } ∧
      rc2.f_rect = out.f_rect ∧
      rc2.rectCells = (out.rectCells.map fun c =>
        { ports := c.ports.map fV, verts := c.verts.map fV, edges := c.edges.map fE, face := c.face }) ∧
      rc2.rectVMask = markListMask I.S.graph.n (lcNodeList rc2.M_rect ++ rc2.rectCells.flatMap Cell.verts) ∧
      rc2.rectEMask = markListMask I.S.graph.m (rc2.rectCells.flatMap Cell.edges) ∧
      rc2.x1 = (rc2.rails_S.getD 1 ⟨[], []⟩).first ∧
      rc2.xR = (rc2.rails_S.getD (8 * I.n - 2) ⟨[], []⟩).first ∧
      rc2.yR = (rc2.rails_S.getD (8 * I.n - 2) ⟨[], []⟩).last ∧
      rc2.y1 = (rc2.rails_S.getD 1 ⟨[], []⟩).last ∧
      rc2.inX = out.inX.map fV ∧
      rc2.inY = out.inY.map fV ∧
      rc2.inR = out.inR.map fV ∧
      rc2.inL = out.inL.map fV) :
    Nonempty (PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn rc2) := by
  classical
  have hm4 : 4 ≤ 8 * I.n := bandStep_8n_ge4 cc.hn
  let Sg := cc.rc.S_g
  have hE_iff : ∀ e, e ∈ st_drawn.E_st ↔ e < Sg.graph.m ∧ st.M_E.getD e 0 ≠ 0 := fun e => by
    rw [hEeq]; rfl
  have hR_sub' : st.R_st.IsRendition (stripRenumberedSociety Sg.graph st.M_V st.M_E st_drawn.X' st_drawn.Y') := by
    rw [hXeq, hYeq]; exact hR_sub
  obtain ⟨rect, hM_r, hf_r, hcells_r, hx1_r, hxR_r, hyR_r, hy1_r, hinX_r, hinY_r, hinR_r, hinL_r,
    hV_rect_iff, hE_rect_iff⟩ :=
    stripRectDet_cert cc.rc.hS_g hm4 st_drawn hst_paths hst_proper hst_disj
      hVeq hE_iff hR_sub' hR_ord
  obtain ⟨hM_lift, hf_lift, hcells_lift, hvmask_lift, hemask_lift,
    hx1_lift, hxR_lift, hyR_lift, hy1_lift, hinX_lift, hinY_lift, hinR_lift, hinL_lift⟩ := hpeel
  have hr1_eq : rc2.rails_g.getD 1 ⟨[], []⟩ = st_drawn.rails ⟨1, by wr_omega⟩ := (hrails_g ⟨1, by wr_omega⟩).symm
  have hrR_eq : rc2.rails_g.getD (8 * I.n - 2) ⟨[], []⟩ = st_drawn.rails ⟨8 * I.n - 2, by wr_omega⟩ :=
    (hrails_g ⟨8 * I.n - 2, by wr_omega⟩).symm
  have hout_eq : stripRectDet cr.S_g.graph st.M_V st.M_E st.XQ st.YQ st.R_st
      (rc2.rails_g.getD 1 ⟨[], []⟩) (rc2.rails_g.getD (8 * I.n - 2) ⟨[], []⟩) =
      stripRectDet Sg.graph st.M_V st.M_E st_drawn.X' st_drawn.Y' st.R_st
        (st_drawn.rails ⟨1, by wr_omega⟩) (st_drawn.rails ⟨8 * I.n - 2, by wr_omega⟩) := by
    rw [hS_g_eq, hXeq, hYeq, hr1_eq, hrR_eq]
  have hM_rect : rc2.M_rect = rectMapLift cc.rc rect := by
    rw [hM_lift, hout_eq, ← hM_r]
    unfold rectMapLift
    have hlab : (fun z => (rect.M_rect.lab z).map fun u => cr.keptV.getD u 0) =
        (fun z => (rect.M_rect.lab z).map cc.rc.emb.vEmb) := by
      funext z
      cases hz : rect.M_rect.lab z with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.some.injEq]
        exact hkeptV u (st_drawn.hV_sub (rect.hV_sub_st (rect.hnodes_sub u ⟨z, hz⟩))).1
    dsimp only
    rw [hlab]
  have hf_rect : rc2.f_rect = rect.f_rect.1 := by rw [hf_lift, hout_eq, ← hf_r]
  have hrectCells : rc2.rectCells = liftRectCells cc.rc rect := by
    rw [hcells_lift, hout_eq, ← hcells_r]
    unfold liftRectCells
    apply List.map_congr_left
    intro c hc
    obtain ⟨_, hpv, hvv, _⟩ := rect.hcells_props c hc
    have hp : c.ports.map (fun u => cr.keptV.getD u 0) = c.ports.map cc.rc.emb.vEmb :=
      List.map_congr_left fun u hu => hkeptV u (st_drawn.hV_sub (rect.hV_sub_st (hvv u (hpv u hu)))).1
    have hv : c.verts.map (fun u => cr.keptV.getD u 0) = c.verts.map cc.rc.emb.vEmb :=
      List.map_congr_left fun u hu => hkeptV u (st_drawn.hV_sub (rect.hV_sub_st (hvv u hu))).1
    have he : c.edges.map (fun e => cr.keptE.getD e 0) = c.edges.map cc.rc.emb.eEmb :=
      List.map_congr_left fun e he => hkeptE e (rect.hcells_edges c hc e he).1
    rw [hp, hv, he]
  have hrectVMask_len : rc2.rectVMask.length = I.S.graph.n := by
    rw [hvmask_lift, markListMask_length]
  have hrectVMask_iff : ∀ v < I.S.graph.n,
      rc2.rectVMask.getD v 0 ≠ 0 ↔ v ∈ cc.rc.emb.vEmb '' rect.V_rect := by
    intro v hv
    rw [hvmask_lift, markListMask_getD_ne_zero _ _ hv, List.mem_append, lcNodeList_mem_iff,
      List.mem_flatMap, hM_rect, hrectCells]
    constructor
    · rintro (⟨z, hz⟩ | ⟨c', hc', hvc'⟩)
      · cases hlab : rect.M_rect.lab z with
        | none => simp [rectMapLift, hlab] at hz
        | some u =>
          simp only [rectMapLift, hlab, Option.map_some, Option.some.injEq] at hz
          exact ⟨u, (hV_rect_iff u).mpr (Or.inl ⟨z, hlab⟩), hz⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvc'
        exact ⟨u, (hV_rect_iff u).mpr (Or.inr ⟨c, hc, hu⟩), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases (hV_rect_iff u).mp hu with ⟨z, hz⟩ | ⟨c, hc, huc⟩
      · exact Or.inl ⟨z, by simp [rectMapLift, hz]⟩
      · exact Or.inr ⟨_, List.mem_map_of_mem hc, List.mem_map_of_mem huc⟩
  have hrectEMask_len : rc2.rectEMask.length = I.S.graph.m := by
    rw [hemask_lift, markListMask_length]
  have hrectEMask_iff : ∀ e < I.S.graph.m,
      rc2.rectEMask.getD e 0 ≠ 0 ↔ e ∈ cc.rc.emb.eEmb '' rect.E_rect := by
    intro e he
    rw [hemask_lift, markListMask_getD_ne_zero _ _ he, List.mem_flatMap, hrectCells]
    constructor
    · rintro ⟨c', hc', hec'⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hec'
      exact ⟨i, (hE_rect_iff i).mpr ⟨c, hc, hi⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨c, hc, hic⟩ := (hE_rect_iff i).mp hi
      exact ⟨_, List.mem_map_of_mem hc, List.mem_map_of_mem hic⟩
  have hpush_first : ∀ k : Fin (8 * I.n),
      (cc.rc.emb.pushPath (st_drawn.rails k)).first = cc.rc.emb.vEmb (st_drawn.rails k).first := fun k => by
    cases h : (st_drawn.rails k).verts with
    | nil => exact ((hst_paths k).1 h).elim
    | cons x xs => simp [SocietyEmbed.pushPath, Path.first, h]
  have hpush_last : ∀ k : Fin (8 * I.n),
      (cc.rc.emb.pushPath (st_drawn.rails k)).last = cc.rc.emb.vEmb (st_drawn.rails k).last := fun k => by
    have hpos := List.length_pos_of_ne_nil (hst_paths k).1
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [SocietyEmbed.pushPath]; wr_omega),
      List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega : (st_drawn.rails k).verts.length - 1 < (st_drawn.rails k).verts.length)]
    simp [SocietyEmbed.pushPath]
  have hx1 : rc2.x1 = cc.rc.emb.vEmb rect.x1 := by
    rw [hx1_lift, ← hrails_S ⟨1, by wr_omega⟩, hpush_first, ← rect.hx1]
  have hxR : rc2.xR = cc.rc.emb.vEmb rect.xR := by
    rw [hxR_lift, ← hrails_S ⟨8 * I.n - 2, by wr_omega⟩, hpush_first, ← rect.hxR]
  have hyR : rc2.yR = cc.rc.emb.vEmb rect.yR := by
    rw [hyR_lift, ← hrails_S ⟨8 * I.n - 2, by wr_omega⟩, hpush_last, ← rect.hyR]
  have hy1 : rc2.y1 = cc.rc.emb.vEmb rect.y1 := by
    rw [hy1_lift, ← hrails_S ⟨1, by wr_omega⟩, hpush_last, ← rect.hy1]
  have hinX : rc2.inX = rect.inX.map cc.rc.emb.vEmb := by
    rw [hinX_lift, hout_eq, ← hinX_r]
    exact List.map_congr_left fun u hu => hkeptV u (st_drawn.hV_sub (st_drawn.hsites_in u (Or.inl (rect.hX_sub u hu)))).1
  have hinY : rc2.inY = rect.inY.map cc.rc.emb.vEmb := by
    rw [hinY_lift, hout_eq, ← hinY_r]
    exact List.map_congr_left fun u hu => hkeptV u (st_drawn.hV_sub (st_drawn.hsites_in u (Or.inr (rect.hY_sub u hu)))).1
  have hinR : rc2.inR = rect.inR.map cc.rc.emb.vEmb := by
    rw [hinR_lift, hout_eq, ← hinR_r]
    exact List.map_congr_left fun u hu =>
      hkeptV u ((hst_paths ⟨8 * I.n - 2, by wr_omega⟩).2.2.2.1 u
        (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hR_sub u hu))))
  have hinL : rc2.inL = rect.inL.map cc.rc.emb.vEmb := by
    rw [hinL_lift, hout_eq, ← hinL_r]
    exact List.map_congr_left fun u hu =>
      hkeptV u ((hst_paths ⟨1, by wr_omega⟩).2.2.2.1 u
        (List.mem_of_mem_tail ((List.dropLast_sublist _).subset (rect.hL_sub u hu))))
  exact ⟨{
    rect := rect, hM_rect := hM_rect, hf_rect := hf_rect, hrectCells := hrectCells
    hrectVMask_len := hrectVMask_len, hrectVMask_iff := hrectVMask_iff
    hrectEMask_len := hrectEMask_len, hrectEMask_iff := hrectEMask_iff
    hx1 := hx1, hxR := hxR, hyR := hyR, hy1 := hy1
    hinX := hinX, hinR := hinR, hinY := hinY, hinL := hinL }⟩

private theorem planarRectDet_cert_aux {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    (cr : PlanarCropDet) {st : PlanarStripOut}
    (hS_g_eq : cr.S_g = cc.rc.S_g)
    (hkeptV : ∀ u < cc.rc.S_g.graph.n, cr.keptV.getD u 0 = cc.rc.emb.vEmb u)
    (hkeptE : ∀ i < cc.rc.S_g.graph.m, cr.keptE.getD i 0 = cc.rc.emb.eEmb i)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hst_paths : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hst_proper : ∀ k : Fin (8 * I.n), ∀ v ∈ (st_drawn.rails k).inner, v ∉ cc.rc.S_g.sites)
    (hst_disj : ∀ a b : Fin (8 * I.n), a ≠ b →
      Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts})
    (hXeq : st_drawn.X' = st.XQ) (hYeq : st_drawn.Y' = st.YQ)
    (hVeq : ∀ v, v ∈ st_drawn.V_st ↔ v < cc.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0)
    (hEeq : st_drawn.E_st = {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0})
    (hR_sub : st.R_st.IsRendition (stripRenumberedSociety cc.rc.S_g.graph st.M_V st.M_E st.XQ st.YQ))
    (hR_ord : st.R_st.IsOrdinary)
    (hrails_g : ∀ k : Fin (8 * I.n), st_drawn.rails k = (planarRectDet I cr st).rails_g.getD k.1 ⟨[], []⟩)
    (hrails_S : ∀ k : Fin (8 * I.n),
      cc.rc.emb.pushPath (st_drawn.rails k) = (planarRectDet I cr st).rails_S.getD k.1 ⟨[], []⟩) :
    Nonempty (PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn (planarRectDet I cr st)) := by
  have hm4 : 4 ≤ 8 * I.n := bandStep_8n_ge4 cc.hn
  let Sg := cc.rc.S_g
  have hE_iff : ∀ e, e ∈ st_drawn.E_st ↔ e < Sg.graph.m ∧ st.M_E.getD e 0 ≠ 0 := fun e => by
    rw [hEeq]; rfl
  let S_st := stripRenumberedSociety Sg.graph st.M_V st.M_E st.XQ st.YQ
  have hXY_nd : (st_drawn.X' ++ st_drawn.Y').Nodup :=
    List.nodup_append.mpr ⟨st_drawn.hX'_nd, st_drawn.hY'_nd, fun a ha b hb hab =>
      Set.disjoint_left.mp st_drawn.hXY'_disj ha (hab ▸ hb)⟩
  let embS := stripRenumberedEmbed hVeq hE_iff st_drawn.hE_ends
    (fun v hv => st_drawn.hsites_in v (List.mem_append.mp hv))
  have hS_st_valid : S_st.IsValid := by
    have hS_sub : (stripRenumberedSociety Sg.graph st.M_V st.M_E st_drawn.X' st_drawn.Y').IsValid := by
      refine ⟨?_, List.Nodup.of_map embS.vEmb (by rw [embS.hsites]; exact hXY_nd), fun u hu => ?_⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        have hi' : i < (maskOrigE Sg.graph st.M_E).length := by
          rw [← maskSubGraph_m Sg.graph st.M_V st.M_E]; exact hi
        obtain ⟨hlt, hMe⟩ := maskOrigE_getD_lt_and_pred hi'
        obtain ⟨_, h1, h2⟩ := st_drawn.hE_ends _ ((hE_iff _).mpr ⟨hlt, hMe⟩)
        have hsub : (maskSubGraph Sg.graph st.M_V st.M_E).edges[i]'hi =
            (subNewId (markPred st.M_V) (Sg.graph.edges.getD ((maskOrigE Sg.graph st.M_E).getD i 0) (0, 0)).1,
             subNewId (markPred st.M_V) (Sg.graph.edges.getD ((maskOrigE Sg.graph st.M_E).getD i 0) (0, 0)).2) := by
          simp only [maskSubGraph, List.getElem_map, List.getD_eq_getElem _ _ hi']
        dsimp only [stripRenumberedSociety]
        rw [hsub, List.getD_eq_getElem _ _ hlt]
        exact ⟨subNewId_lt ((hVeq _).mp h1).1 (decide_eq_true ((hVeq _).mp h1).2),
               subNewId_lt ((hVeq _).mp h2).1 (decide_eq_true ((hVeq _).mp h2).2)⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        have hvv := (hVeq v).mp (st_drawn.hsites_in v (List.mem_append.mp hv))
        exact subNewId_lt hvv.1 (decide_eq_true hvv.2)
    rwa [hXeq, hYeq] at hS_sub
  have hΩ_len4 : 4 ≤ S_st.sites.length := by
    have hXlen : 8 * I.n ≤ st_drawn.X'.length := by have := st_drawn.hX'_sub.length_le; simpa using this
    have hYlen : 8 * I.n ≤ st_drawn.Y'.length := by have := st_drawn.hY'_sub.length_le; simpa using this
    have hlen : S_st.sites.length = (st_drawn.X' ++ st_drawn.Y').length := by
      have := congrArg List.length embS.hsites; simpa [S_st, hXeq, hYeq] using this
    simp only [List.length_append] at hlen; wr_omega
  have hS_valid_cr : (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).IsValid := by
    rw [hS_g_eq]; exact hS_st_valid
  have hR_sub_cr : st.R_st.IsRendition (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ) := by
    rw [hS_g_eq]; exact hR_sub
  have hΩ_len4_cr : 4 ≤ (stripRenumberedSociety cr.S_g.graph st.M_V st.M_E st.XQ st.YQ).sites.length := by
    rw [hS_g_eq]; exact hΩ_len4
  exact planarRectDet_cert_core cc cr (planarRectDet I cr st) hS_g_eq hkeptV hkeptE
    st_drawn hst_paths hst_proper hst_disj hXeq hYeq hVeq hEeq hR_sub hR_ord hrails_g hrails_S
    (planarRectDet_peel_fields I cr st hS_valid_cr hR_sub_cr hR_ord hΩ_len4_cr)

/-- **Stage 2 rectangle certification (`planarRectDet_cert`):** certifies `planarRectDet` directly
from `stripRectDet_cert` (`BandAlgoStripRectCert.lean`) without extra hypotheses. -/
theorem planarRectDet_cert {I : Lemma107PlanarInput} (cc : PlanarCropCert I)
    {rem : ℕ} {st : PlanarStripOut}
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st)
    (st_drawn : DrawnIsolatedStrip cc.rc.S_g (stripZ cc.rc.S_g st.M_Z) (8 * I.n) (bandStep_8n_ge2 cc.hn))
    (hst_paths : ∀ k : Fin (8 * I.n),
      (st_drawn.rails k).IsPathIn cc.rc.S_g.graph {v | v < cc.rc.S_g.graph.n} {e | e < cc.rc.S_g.graph.m})
    (hst_proper : ∀ k : Fin (8 * I.n), ∀ v ∈ (st_drawn.rails k).inner, v ∉ cc.rc.S_g.sites)
    (hst_disj : ∀ a b : Fin (8 * I.n), a ≠ b →
      Disjoint {v | v ∈ (st_drawn.rails a).verts} {v | v ∈ (st_drawn.rails b).verts})
    (hXeq : st_drawn.X' = st.XQ) (hYeq : st_drawn.Y' = st.YQ)
    (hVeq : ∀ v, v ∈ st_drawn.V_st ↔ v < cc.rc.S_g.graph.n ∧ st.M_V.getD v 0 ≠ 0)
    (hEeq : st_drawn.E_st = {e | e < cc.rc.S_g.graph.m ∧ st.M_E.getD e 0 ≠ 0})
    (hrails_g : ∀ k : Fin (8 * I.n),
      st_drawn.rails k = (planarRectDet I (planarCropDet I) st).rails_g.getD k.1 ⟨[], []⟩)
    (hrails_S : ∀ k : Fin (8 * I.n),
      cc.rc.emb.pushPath (st_drawn.rails k) = (planarRectDet I (planarCropDet I) st).rails_S.getD k.1 ⟨[], []⟩) :
    Nonempty (PlanarRectCert cc (stripZ cc.rc.S_g st.M_Z) st_drawn (planarRectDet I (planarCropDet I) st)) := by
  obtain ⟨-, -, -, -, -, hR_sub, hR_ord, -, -⟩ := hst
  rw [planarStripInput_S] at hR_sub
  exact planarRectDet_cert_aux cc (planarCropDet I) cc.hS_g_eq cc.hkeptV_getD cc.hkeptE_getD
    st_drawn hst_paths hst_proper hst_disj hXeq hYeq hVeq hEeq hR_sub hR_ord hrails_g hrails_S

end

end MinorDecomp
