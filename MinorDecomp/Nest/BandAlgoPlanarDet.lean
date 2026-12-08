module

public import MinorDecomp.Nest.Lemma108Contract
public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoCropMath
public import MinorDecomp.Nest.BandAlgoRectCutMath
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
public import MinorDecomp.Nest.BandAlgoLayersMaskMath
public import MinorDecomp.Wall.StripCutsAlgoSingle
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Pipeline for Planar Lemma 10.7 (`BandAlgoPlanarDet`)

Composes the pure deterministic functions of the stages in the execution order of the planar
picture entry (`bandPlanarPictureRun`) for Lemma 10.7 (`lem:band-step`, planar kind
`AA^R`):

* `PlanarStripOut` / `PlanarStripPost`: the decoded output and postcondition of the planar strip
  entry `stripCutsSingleSpec` (`MinorDecomp/Wall/StripCutsAlgoSingle.lean`) together with
  `flatBlockHitOut` (`MinorDecomp/Wall/FlatTransAlgoStripTestProg.lean`).
* `planarCropDet`: Stage 1 — restricts the cylinder at `g = c + lemma106L p + 1`, extracts planar
  boundaries, and restricts both the linkage `L` and the guards `Gd`.
* `planarRectDet`: Stage 2 — decodes `st : PlanarStripOut`, refines and traces paths `1` and
  `8n - 2` on `stripTracedMapDet`, and peels the retained rectangle `M_rect`.
* `planarRefBandDet`: Stage 3 — refines `(M_out, outerCells)` and `(M_rect, rectCells)`, builds
  `planarBandSkelDet`, and double-pastes the two-opening sphere `M_ref`.
* `planarCyclesDet`: Stage 4 — splices and traces the `3n + 2` level cycles `(D1 i, Γ1 i)` and
  `(D2 i, Γ2 i)` on `M_ref`.
* `planarSpheresHostDet`: Stage 5 — peels both opening spheres `sph 0, sph 1`, computes opening
  terminals, closed insides, and vortices, and double-peels the two-hole host rendition `host`.
* `planarPictureDet` / `planarPictureWordsDet`: Stage 6 — computes `Vout, Eout`, gap radial path
  indices `cut, join, enter`, middle-path selection `sel`, and packs all 13 groups of
  `BandSphereData.parts` via `encParts`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. Strip Entry Output and Refinement Helpers -/

/-- Decoded output of the planar strip entry (`stripCutsSingleSpec` + `flatBlockHitOut`). -/
structure PlanarStripOut where
  M_Z : List ℕ
  Q_orig : Transaction
  XQ : List ℕ
  YQ : List ℕ
  M_V : List ℕ
  M_E : List ℕ
  R_st : Rendition

/-- Pure postcondition of `stripCutsSingleSpec` together with `flatBlockHitOut` on `st`. -/
def PlanarStripPost (x : StripCutsSingleInput) (st : PlanarStripOut) : Prop :=
  let n := x.S.graph.n
  let m := x.S.graph.m
  let Z : Finset ℕ := (Finset.range n).filter fun v => st.M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety x.S Z
  let Q := canonicalLiftTx x.S.graph Z st.Q_orig
  let S_st := stripRenumberedSociety x.S.graph st.M_V st.M_E st.XQ st.YQ
  let origV := subOrigV n (markPred st.M_V)
  let origE := maskOrigE x.S.graph st.M_E
  StripCutsSinglePost x st.M_Z st.Q_orig st.XQ st.YQ ∧
  st.M_V.length = n ∧ st.M_E.length = m ∧
  (∀ v < n, st.M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q st.XQ st.YQ).verts) ∧
  (∀ e < m, st.M_E.getD e 0 ≠ 0 ↔
    ∃ (_ : edgeMissesZ x.S.graph Z e = true),
      delEdgeNewId x.S.graph Z e ∈ (stripSubgraph SZ Q st.XQ st.YQ).edges) ∧
  st.R_st.IsRendition S_st ∧ st.R_st.IsOrdinary ∧
  (liftRendition origV origE st.R_st).IsRenditionOn x.S.graph
    (stripSubgraph SZ Q st.XQ st.YQ).verts {e | e < m ∧ st.M_E.getD e 0 ≠ 0} (st.XQ ++ st.YQ) ∧
  (liftRendition origV origE st.R_st).IsOrdinary

/-- Radial path `k` of `I`, or the empty path if out of bounds. -/
def lpRay (I : Lemma107PlanarInput) (k : ℕ) : Path :=
  if h : k < I.K then I.P ⟨k, h⟩ else ⟨[], []⟩

/-- Cycle `i` of `I`, or the empty cycle if out of bounds. -/
def lpRing (I : Lemma107PlanarInput) (i : ℕ) : Cycle :=
  if h : i < I.s then I.C ⟨i, h⟩ else ⟨[], []⟩

/-- Block radial path index `blk[j]`, or `0` if out of bounds. -/
def lpBlk (I : Lemma107PlanarInput) (j : ℕ) : ℕ :=
  if h : j < BandKind.planar.blocks * I.r then (I.blk ⟨j, h⟩).1 else 0

/-! ## 1. Stage 1 — Restricted Cylinder at `C_g` (`planarCropDet`) -/

/-- Deterministic Stage 1 output: restricted outer annulus, compacted inner society, planar
boundaries, and restricted linkage and guard transactions. -/
structure PlanarCropDet where
  g : ℕ
  Γ_gFlags : List ℕ
  Ω_g : List ℕ
  omMask : List ℕ
  sideIn_g : List ℕ
  sideOut_g : List ℕ
  vMask_g : List ℕ
  eMask_g : List ℕ
  mCI0Old : List ℕ
  M_out : NodeMap
  outer_out : ℕ
  hole_out : ℕ
  outerCells : List Cell
  M_in : NodeMap
  S_g : Society
  keptV : List ℕ
  keptE : List ℕ
  vInv : List ℕ
  eInv : List ℕ
  innerCells : List Cell
  bRay : List ℕ
  bX0 : List ℕ
  bY0 : List ℕ
  x0 : ℕ
  xLast : ℕ
  yFirst : ℕ
  yLast : ℕ
  X_g : List ℕ
  Y_g : List ℕ
  X_sub : List ℕ
  Y_sub : List ℕ
  P_crop : Transaction
  Gd_crop : Transaction
  mCI0 : List ℕ

/-- Stage 1 computation from `I : Lemma107PlanarInput`, composing P1 functions from
`BandAlgoCropMath` and `traceCycleDet`. -/
noncomputable def planarCropDet (I : Lemma107PlanarInput) : PlanarCropDet :=
  let G := I.S.graph; let T := I.T; let M := T.map
  let g := I.c + Wall.lemma106L I.p + 1; let r0 := I.c + 1
  let Cg := lpRing I g; let Cr0 := lpRing I r0
  let isNodeT := lcIsNodeFn M G.n; let edgeCellT := lcEdgeCellFn I.R.cells G.m
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < I.R.cells.length then
      if hc : k = I.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc).chord a b).1
    else 0
  let rawFin := lcFlagsFin M (traceCycleDet Cg isNodeT edgeCellT chordT)
  let sideIn := lcSideMaskDet M.toMap rawFin T.centerFlag
  let sideOut := lcSideMaskDet M.toMap rawFin T.outerFlag
  let Ω_raw := rawFin.map fun z => M.labN z.1 - 1
  let omMask := markListMask G.n Ω_raw
  let bRay := (List.range I.K).map fun k => lastIdxInMask omMask (lpRay I k).verts
  let ptRay (k : ℕ) : ℕ := (lpRay I k).verts.getD (bRay.getD k 0) 0
  let bX0 := (List.range I.r).map fun j => bRay.getD (lpBlk I j) 0
  let bY0 := (List.range I.r).map fun j => bRay.getD (lpBlk I (2 * I.r - 1 - j)) 0
  let x0 := ptRay (lpBlk I 0)
  let xLast := ptRay (lpBlk I (I.r - 1))
  let yFirst := ptRay (lpBlk I I.r)
  let yLast := ptRay (lpBlk I (2 * I.r - 1))
  let L_raw := Ω_raw.rotate (Ω_raw.idxOf x0)
  let Γ_dir := if L_raw.idxOf xLast < L_raw.idxOf yFirst then rawFin
    else M.toMap.reverseCycle rawFin
  let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
  let Ω_g := Γ_g_fin.map fun z => M.labN z.1 - 1
  let shrunkFlags := List.ofFn fun i : Fin I.R.cells.length => (T.shrunkFace I.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m I.R.cells shrunkFlags sideIn
  let rawR0Fin := lcFlagsFin M (traceCycleDet Cr0 isNodeT edgeCellT chordT)
  let sideInR0 := lcSideMaskDet M.toMap rawR0Fin T.centerFlag
  let Ω_r0 := (alignCycleBySideDet M.toMap rawR0Fin sideInR0).map fun z => M.labN z.1 - 1
  let mCI0Old := closedInnerVertMask G.n
    (innerSideVertMask G.n I.R.cells shrunkFlags labCodes Ω_r0 sideInR0) Cr0.verts
  let keptOut := keptFlagsBySide M.toMap sideOut
  let keptV := ascCompactList G.n vMask_g; let keptE := ascCompactList G.m eMask_g
  let vInv := ascInvTable G.n keptV; let eInv := ascInvTable G.m keptE
  let banks := cropBanksDet Ω_g x0 xLast yFirst yLast
  let P_crop : Transaction := ⟨(List.range I.r).map fun j =>
    cropLinkagePathDet (bX0.getD j 0) (bY0.getD j 0) vInv eInv (I.L.getD j ⟨[], []⟩)⟩
  let Gd_crop : Transaction := ⟨(List.range I.Gd.length).map fun j =>
    let pr := I.gpairs.getD j (0, 0)
    cropLinkagePathDet (bRay.getD pr.1 0) (bRay.getD pr.2 0) vInv eInv (I.Gd.getD j ⟨[], []⟩)⟩
  { g := g, Γ_gFlags := Γ_g_fin.map Fin.val, Ω_g := Ω_g, omMask := omMask
    sideIn_g := sideIn, sideOut_g := sideOut, vMask_g := vMask_g, eMask_g := eMask_g
    mCI0Old := mCI0Old
    M_out := cropOuterMapDet M Γ_g_fin sideOut
    outer_out := keptOut.idxOf T.outerFlag
    hole_out := keptOut.idxOf (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 T.outerFlag))
    outerCells := cropOuterCellsDet I.R.cells shrunkFlags M.toMap sideOut
    M_in := cropInnerMapDet M Γ_g_fin sideIn
    S_g := compactSocietyDet G vMask_g eMask_g Ω_g
    keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
    innerCells := cropInnerCellsDet I.R.cells I.R.center shrunkFlags M.toMap sideIn vInv eInv
    bRay := bRay, bX0 := bX0, bY0 := bY0
    x0 := x0, xLast := xLast, yFirst := yFirst, yLast := yLast
    X_g := banks.1, Y_g := banks.2
    X_sub := banks.1.map fun v => vInv.getD v 0
    Y_sub := banks.2.map fun v => vInv.getD v 0
    P_crop := P_crop, Gd_crop := Gd_crop, mCI0 := pullVertMask keptV mCI0Old }

/-! ## 2. Stage 2 — Strip Decode and Rectangle Cut (`planarRectDet`) -/

/-- Deterministic Stage 2 output: lifted deletions `Zl` and `zMask`, selected paths `selAll`,
rectangle map `M_rect` (labels in `S.graph`), `f_rect`, boundary lists, and `rectCells`. -/
structure PlanarRectDet where
  Zl : List ℕ
  zMask : List ℕ
  selAll : List ℕ
  rails_g : List Path
  rails_S : List Path
  M_rect : NodeMap
  f_rect : ℕ
  rectCells : List Cell
  rectVMask : List ℕ
  rectEMask : List ℕ
  x1 : ℕ
  xR : ℕ
  yR : ℕ
  y1 : ℕ
  inX : List ℕ
  inR : List ℕ
  inY : List ℕ
  inL : List ℕ

/-- Stage 2 computation from `I`, Stage 1 `cr`, and strip output `st` (planar boundaries
`st.XQ, st.YQ`, without reversing `st.YQ`), using `lcRefineChordFn` and `lcRefineFaceAs` for
3-terminal cell accuracy. -/
noncomputable def planarRectDet (I : Lemma107PlanarInput) (cr : PlanarCropDet)
    (st : PlanarStripOut) : PlanarRectDet :=
  let G := I.S.graph; let Sg := cr.S_g
  let Z_g : Finset ℕ := (Finset.range Sg.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
  let Zl := (ascCompactList Sg.graph.n st.M_Z).map fun u => cr.keptV.getD u 0
  let zMask := markListMask G.n Zl
  let origV := subOrigV Sg.graph.n (markPred st.M_V)
  let origE := maskOrigE Sg.graph st.M_E
  let vInv_st := ascInvTable Sg.graph.n origV; let eInv_st := ascInvTable Sg.graph.m origE
  let embV_st (u : ℕ) : ℕ := cr.keptV.getD (origV.getD u 0) 0
  let embE_st (i : ℕ) : ℕ := cr.keptE.getD (origE.getD i 0) 0
  let dOrig := delEdgeOrig Sg.graph Z_g
  let orientRail (P : Path) : Path :=
    let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
    if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
  let rails_g := (List.range (8 * I.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
  let rails_S := rails_g.map fun P =>
    ⟨P.verts.map (fun u => cr.keptV.getD u 0), P.edges.map (fun e => cr.keptE.getD e 0)⟩
  let selAll := rails_g.map fun P => (cr.P_crop.paths.map Path.first).idxOf P.first
  let S_st := stripRenumberedSociety Sg.graph st.M_V st.M_E st.XQ st.YQ
  let r1 := rails_g.getD 1 ⟨[], []⟩; let rR := rails_g.getD (8 * I.n - 2) ⟨[], []⟩
  let x1 := (rails_S.getD 1 ⟨[], []⟩).first; let xR := (rails_S.getD (8 * I.n - 2) ⟨[], []⟩).first
  let yR := (rails_S.getD (8 * I.n - 2) ⟨[], []⟩).last; let y1 := (rails_S.getD 1 ⟨[], []⟩).last
  let i1 := st.XQ.idxOf r1.first; let iR := st.XQ.idxOf rR.first
  let jR := st.YQ.idxOf rR.last; let j1 := st.YQ.idxOf r1.last
  let inX := ((st.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map fun u => cr.keptV.getD u 0
  let inY := ((st.YQ.drop (jR + 1)).take (j1 - jR - 1)).map fun u => cr.keptV.getD u 0
  let peelFallback : NodeMap × ℕ × List Cell × List ℕ × List ℕ × List ℕ × List ℕ :=
    (cr.M_out, 0, [], [], [], [], [])
  let peel : NodeMap × ℕ × List Cell × List ℕ × List ℕ × List ℕ × List ℕ :=
    if hOut : st.R_st.outer < st.R_st.map.F then
      let cs₁ := findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites
      let M₁ := st.R_st.map.rimFold cs₁; let M_tr := stripTracedMapDet st.R_st cs₁
      let f_tr := st.R_st.map.F + 2
      if hftr : f_tr < M_tr.F then
        let f_dummy := if hd : st.R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨st.R_st.map.F + 2, hd⟩).1 else 0
        let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: st.R_st.cells
        let isNode_tr := lcIsNodeFn M_tr S_st.graph.n
        let edgeCell_tr := lcEdgeCellFn st.R_st.cells S_st.graph.m
        let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
        let pullSt := pullPath (fun u => vInv_st.getD u 0) (fun e => eInv_st.getD e 0)
        let trR := tracePathDet (pullSt rR) isNode_tr edgeCell_tr chordOf_tr
        let trL := tracePathDet (pullSt r1).reverse isNode_tr edgeCell_tr chordOf_tr
        let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_st.sites)
        if hrim : M_tr.F + 2 < M_rim.F then
          lcRectPeelStage G st.R_st.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
            M_rim ⟨M_tr.F + 2, hrim⟩ st.XQ.length i1 iR jR j1 trR trL embV_st embE_st
        else peelFallback
      else peelFallback
    else peelFallback
  { Zl := Zl, zMask := zMask, selAll := selAll, rails_g := rails_g, rails_S := rails_S
    M_rect := peel.1, f_rect := peel.2.1, rectCells := peel.2.2.1
    rectVMask := peel.2.2.2.1, rectEMask := peel.2.2.2.2.1
    x1 := x1, xR := xR, yR := yR, y1 := y1, inX := inX, inR := peel.2.2.2.2.2.1
    inY := inY, inL := peel.2.2.2.2.2.2 }

/-! ## 3. Stage 3 — Refined Annulus, Rectangle, Skeleton, and Double Paste (`planarRefBandDet`) -/

/-- Deterministic Stage 3 output: refined maps `M_A, M_R`, gap lists `inG1, inG2`, planar band
skeleton `B`, and the double-pasted two-opening sphere `M_ref` with its cells and refinements. -/
structure PlanarRefBandDet where
  M_A : NodeMap
  faceAs_A : List ℕ
  faceBs_A : List ℕ
  chordA : ℕ → ℕ → ℕ → ℕ
  M_R : NodeMap
  faceAs_R : List ℕ
  faceBs_R : List ℕ
  chordR : ℕ → ℕ → ℕ → ℕ
  shift : ℕ
  inG1 : List ℕ
  inG2 : List ℕ
  B : NodeMap
  M_ref : NodeMap
  outer_ref : ℕ
  f_open1 : ℕ
  f_open2 : ℕ
  surfCells : List Cell
  surfFaceAs : List ℕ
  surfFaceBs : List ℕ
  surfChord : ℕ → ℕ → ℕ → ℕ

/-- Stage 3 computation: refines `(M_out, outerCells)` and `(M_rect, rectCells)` via
`refineOrdCellsDet`, builds `planarBandSkelDet`, and double-pastes `M_ref` via `lcPasteNDet`. -/
noncomputable def planarRefBandDet (cr : PlanarCropDet) (rc2 : PlanarRectDet) : PlanarRefBandDet :=
  let M_A := refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length
  let faceAs_A := lcRefineFaceAs cr.M_out.F M_A cr.outerCells cr.outerCells.length
  let faceBs_A := lcRefineFaceBs cr.M_out.F M_A cr.outerCells cr.outerCells.length
  let chordA := lcRefineChordFn cr.M_out.F M_A cr.outerCells cr.outerCells.length
  let M_R := refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length
  let faceAs_R := lcRefineFaceAs rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length
  let faceBs_R := lcRefineFaceBs rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length
  let chordR := lcRefineChordFn rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length
  let shift := cr.Ω_g.idxOf rc2.x1
  let L_Ω := cr.Ω_g.rotate shift
  let iYR := L_Ω.idxOf rc2.yR
  let inG1 := lcSlice L_Ω (rc2.inX.length + 2) iYR
  let inG2 := L_Ω.drop (iYR + rc2.inY.length + 2)
  let x1_face := if h : cr.hole_out < M_A.F then (M_A.faceStep^[shift] ⟨cr.hole_out, h⟩).1 else 0
  let B := planarBandSkelDet rc2.x1 rc2.xR rc2.yR rc2.y1 rc2.inX inG1 rc2.inY inG2 rc2.inR rc2.inL
  let (P₁, inL₁, inR₁) := lcPasteNDet M_A B x1_face 0
  let (M_ref, inL₂, inR₂) := lcPasteNDet P₁ M_R (inR₁ 2) rc2.f_rect
  let mapA (z : ℕ) : ℕ := inL₂ (inL₁ z)
  let mapR (z : ℕ) : ℕ := inR₂ z
  let nA := cr.outerCells.length
  let surfCells :=
    ((List.range nA).map fun k =>
      { (cr.outerCells.getD k emptyCell) with face := mapA (faceAs_A.getD k 0) }) ++
    ((List.range rc2.rectCells.length).map fun k =>
      { (rc2.rectCells.getD k emptyCell) with face := mapR (faceAs_R.getD k 0) })
  let surfFaceAs := faceAs_A.map mapA ++ faceAs_R.map mapR
  let surfFaceBs := faceBs_A.map mapA ++ faceBs_R.map mapR
  let surfChord (k a b : ℕ) : ℕ :=
    if k < nA then mapA (chordA k a b) else mapR (chordR (k - nA) a b)
  { M_A := M_A, faceAs_A := faceAs_A, faceBs_A := faceBs_A, chordA := chordA
    M_R := M_R, faceAs_R := faceAs_R, faceBs_R := faceBs_R, chordR := chordR
    shift := shift, inG1 := inG1, inG2 := inG2, B := B
    M_ref := M_ref, outer_ref := mapA cr.outer_out
    f_open1 := inL₂ (inR₁ 16), f_open2 := inL₂ (inR₁ 20)
    surfCells := surfCells, surfFaceAs := surfFaceAs, surfFaceBs := surfFaceBs
    surfChord := surfChord }

/-! ## 4. Stage 4 — Level Cycles and Traces on `M_ref` (`planarCyclesDet`) -/

/-- Deterministic Stage 4 output: the `3n + 2` level cycles `(D1, D2)` and their traces `(Γ1, Γ2)`
on `M_ref`. -/
structure PlanarCyclesDet where
  D1 : List Cycle
  D2 : List Cycle
  Γ1 : List (List ℕ)
  Γ2 : List (List ℕ)

/-- Stage 4 computation: splices `D1 i, D2 i` (`i < 3n + 2`) via `lcCycleArcAvoiding`,
`lcMidPath`, and `spliceCycleDet`, and traces them on `M_ref` via `traceCycleDet`. -/
def planarCyclesDet (I : Lemma107PlanarInput) (cr : PlanarCropDet) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) : PlanarCyclesDet :=
  let G := I.S.graph
  let radX (k : ℕ) : Path := lpRay I (lpBlk I (rc2.selAll.getD k 0))
  let radY (k : ℕ) : Path := lpRay I (lpBlk I (2 * I.r - 1 - rc2.selAll.getD k 0))
  let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0
  let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
  let isNodeRef := lcIsNodeFn rb.M_ref G.n
  let edgeCellRef := lcEdgeCellFn rb.surfCells G.m
  let D1 := (List.range (3 * I.n + 2)).map fun i =>
    let kR := 8 * I.n - 3 - i; let kL := 2 + i
    let Ci := lpRing I (cr.g + 1 + i)
    let ciMask := markListMask G.n Ci.verts
    let axR := lastIdxInMask ciMask (radX kR).verts
    let ayR := lastIdxInMask ciMask (radY kR).verts
    let axL := lastIdxInMask ciMask (radX kL).verts
    let ayL := lastIdxInMask ciMask (radY kL).verts
    let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
    let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
    let arc1 := lcCycleArcAvoiding Ci uXR uYR [uXL, uYL]
    let midR := lcMidPath (radX kR) axR (bx kR) (rc2.rails_S.getD kR ⟨[], []⟩) (radY kR) ayR (by_ kR)
    spliceCycleDet [arc1, midR.reverse]
  let D2 := (List.range (3 * I.n + 2)).map fun i =>
    let kR := 8 * I.n - 3 - i; let kL := 2 + i
    let Ci := lpRing I (cr.g + 1 + i)
    let ciMask := markListMask G.n Ci.verts
    let axR := lastIdxInMask ciMask (radX kR).verts
    let ayR := lastIdxInMask ciMask (radY kR).verts
    let axL := lastIdxInMask ciMask (radX kL).verts
    let ayL := lastIdxInMask ciMask (radY kL).verts
    let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
    let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
    let arc2 := lcCycleArcAvoiding Ci uYL uXL [uXR, uYR]
    let midL := lcMidPath (radX kL) axL (bx kL) (rc2.rails_S.getD kL ⟨[], []⟩) (radY kL) ayL (by_ kL)
    spliceCycleDet [arc2, midL]
  let Γ1 := D1.map fun D => traceCycleDet D isNodeRef edgeCellRef rb.surfChord
  let Γ2 := D2.map fun D => traceCycleDet D isNodeRef edgeCellRef rb.surfChord
  { D1 := D1, D2 := D2, Γ1 := Γ1, Γ2 := Γ2 }

/-! ## 5. Stage 5 — Two Opening Spheres and Two-Hole Host (`planarSpheresHostDet`) -/

/-- Deterministic data of one opening sphere peeled from `M_ref`, together with its closed-inside
and vortex masks. -/
structure PlanarSphereDet where
  M : NodeMap
  fOpen : ℕ
  fOut : ℕ
  ports : List ℕ
  cells : List Cell
  faceAs : List ℕ
  faceBs : List ℕ
  chord : ℕ → ℕ → ℕ → ℕ
  D : List Cycle
  Γ : List (List ℕ)
  insideV : List (List ℕ)
  insideE : List (List ℕ)
  coreV : List ℕ
  coreE : List ℕ
  topList : List ℕ

/-- Peel one opening sphere from `rb.M_ref` along the other opening's top trace `Γ_other`, compute
opening terminals, and compute the `3n + 2` closed-inside masks and top vortex masks. -/
noncomputable def lpPeelSphereDet (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ))
    (Γ_other : List ℕ) : PlanarSphereDet :=
  if hout : rb.outer_ref < rb.M_ref.F then
    let pl := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other) ⟨rb.outer_ref, hout⟩
    let M_sp := pl.1; let side := pl.2.1; let otn := pl.2.2.1
    let fOpen := otn.getD fOpenRef 0
    let fOut := otn.getD rb.outer_ref 0
    let keptRecs :=
      ((List.range rb.surfCells.length).filter fun k =>
        decide (side.getD (rb.surfFaceAs.getD k 0) 0 = 1 ∧
                side.getD (rb.surfFaceBs.getD k 0) 0 = 1)).map fun k =>
        let c := rb.surfCells.getD k emptyCell
        let fA' := otn.getD (rb.surfFaceAs.getD k 0) 0
        let fB' := otn.getD (rb.surfFaceBs.getD k 0) 0
        (Cell.mk c.ports c.verts c.edges fA', fA', fB',
          fun a b => otn.getD (rb.surfChord k a b) 0)
    let cells := keptRecs.map fun r => r.1
    let faceAs := keptRecs.map fun r => r.2.1
    let faceBs := keptRecs.map fun r => r.2.2.1
    let chord (k a b : ℕ) : ℕ :=
      (keptRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b
    let Γ_sp := Γs.map fun γ => γ.map fun z => otn.getD z 0
    let topIdx := 3 * n + 1
    let topList := (Γ_sp.getD topIdx []).map fun z => M_sp.labN z - 1
    if hfo : fOpen < M_sp.F then
      let fOpenFin : Fin M_sp.F := ⟨fOpen, hfo⟩
      let insideV := (List.range (3 * n + 2)).map fun i =>
        let γ := lcFlagsFin M_sp (Γ_sp.getD i [])
        let sMask := lcSideMaskDet M_sp.toMap γ fOpenFin
        bandInsideVertMaskDet G.n M_sp sMask cells faceAs (Ds.getD i ⟨[], []⟩)
      let insideE := (List.range (3 * n + 2)).map fun i =>
        let γ := lcFlagsFin M_sp (Γ_sp.getD i [])
        let sMask := lcSideMaskDet M_sp.toMap γ fOpenFin
        bandInsideEdgeMaskDet G.m sMask cells faceAs (Ds.getD i ⟨[], []⟩)
      let γTop := lcFlagsFin M_sp (Γ_sp.getD topIdx [])
      let sTop := lcSideMaskDet M_sp.toMap γTop fOpenFin
      let onCTop := lcOnCycleMaskDet M_sp.toMap γTop
      let coreV := bandCoreVertMaskDet G.n M_sp sTop onCTop cells faceAs
      let coreE := bandCoreEdgeMaskDet G.m sTop cells faceAs
      { M := M_sp, fOpen := fOpen, fOut := fOut, ports := ports, cells := cells
        faceAs := faceAs, faceBs := faceBs, chord := chord, D := Ds, Γ := Γ_sp
        insideV := insideV, insideE := insideE, coreV := coreV, coreE := coreE
        topList := topList }
    else
      { M := M_sp, fOpen := fOpen, fOut := fOut, ports := ports, cells := cells
        faceAs := faceAs, faceBs := faceBs, chord := chord, D := Ds, Γ := Γ_sp
        insideV := [], insideE := [], coreV := [], coreE := [], topList := topList }
  else
    { M := rb.M_ref, fOpen := fOpenRef, fOut := rb.outer_ref, ports := ports, cells := []
      faceAs := [], faceBs := [], chord := fun _ _ _ => 0, D := Ds, Γ := Γs
      insideV := [], insideE := [], coreV := [], coreE := [], topList := [] }

/-- Deterministic Stage 5 output: both opening spheres and the double-peeled two-hole host
rendition. -/
structure PlanarSpheresHostDet where
  sph0 : PlanarSphereDet
  sph1 : PlanarSphereDet
  host : Rendition
  hole0 : ℕ
  hole1 : ℕ
  rev0 : Bool
  rev1 : Bool

/-- Stage 5 computation: peels `sph0` and `sph1` from `M_ref`, then double-peels `M_ref` along
`Γ1 top` and `Γ2 top` to assemble the two-hole planar host rendition with `rev = [false, true]`. -/
noncomputable def planarSpheresHostDet (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet) : PlanarSpheresHostDet :=
  let G := I.S.graph
  let topIdx := 3 * I.n + 1
  let Γ1Top := cyc.Γ1.getD topIdx []
  let Γ2Top := cyc.Γ2.getD topIdx []
  let ports0 := bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1
  let ports1 := bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2
  let sph0 := lpPeelSphereDet G I.n rb rb.f_open1 ports0 cyc.D1 cyc.Γ1 Γ2Top
  let sph1 := lpPeelSphereDet G I.n rb rb.f_open2 ports1 cyc.D2 cyc.Γ2 Γ1Top
  let fallbackHost : Rendition := ⟨rb.M_ref, rb.outer_ref, [], 0⟩
  if hout : rb.outer_ref < rb.M_ref.F then
    let pl1 := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ1Top) ⟨rb.outer_ref, hout⟩
    let M_h1 := pl1.1; let side1 := pl1.2.1; let otn1 := pl1.2.2.1; let hf1 := pl1.2.2.2
    let outer_h1 := otn1.getD rb.outer_ref 0
    if hout1 : outer_h1 < M_h1.F then
      let Γ2_h1 := Γ2Top.map fun z => otn1.getD z 0
      let pl2 := lcPeelDet M_h1 (lcFlagsFin M_h1 Γ2_h1) ⟨outer_h1, hout1⟩
      let M_h2 := pl2.1; let side2 := pl2.2.1; let otn2 := pl2.2.2.1; let hf2 := pl2.2.2.2
      let outer_h2 := otn2.getD outer_h1 0
      let hf1' := otn2.getD hf1 0
      let outCells :=
        ((List.range rb.surfCells.length).filter fun k =>
          let fA := rb.surfFaceAs.getD k 0
          decide (side1.getD fA 0 = 1 ∧ side2.getD (otn1.getD fA 0) 0 = 1)).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          let fA := rb.surfFaceAs.getD k 0
          Cell.mk c.ports c.verts c.edges (otn2.getD (otn1.getD fA 0) 0)
      let topL0 := sph0.topList
      let topL1 := sph1.topList
      let holeCell0 : Cell := ⟨topL0, topL0, [], hf1'⟩
      let holeCell1 : Cell := ⟨topL1, topL1, [], hf2⟩
      let host : Rendition := ⟨M_h2, outer_h2, outCells ++ [holeCell0, holeCell1], 0⟩
      { sph0 := sph0, sph1 := sph1, host := host
        hole0 := outCells.length, hole1 := outCells.length + 1
        rev0 := false, rev1 := false }
    else
      { sph0 := sph0, sph1 := sph1, host := fallbackHost
        hole0 := 0, hole1 := 0, rev0 := false, rev1 := false }
  else
    { sph0 := sph0, sph1 := sph1, host := fallbackHost
      hole0 := 0, hole1 := 0, rev0 := false, rev1 := false }

/-! ## 6. Stage 6 — Band Outputs and Word Encoding (`planarPictureDet`, `planarPictureWordsDet`) -/

/-- Complete deterministic output of the planar picture step, mirroring every field of
`BandSphereData.parts`. -/
structure PlanarPictureDet where
  cr : PlanarCropDet
  rc2 : PlanarRectDet
  rb : PlanarRefBandDet
  cyc : PlanarCyclesDet
  sh : PlanarSpheresHostDet
  voutMask : List ℕ
  eoutMask : List ℕ
  cut0 : List ℕ
  cut1 : List ℕ
  join0 : List ℕ
  join1 : List ℕ
  enter0 : List ℕ
  enter1 : List ℕ
  sel : List ℕ

/-- Complete deterministic pipeline for planar Lemma 10.7 (`bandPlanarPictureRun`). -/
noncomputable def planarPictureDet (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    PlanarPictureDet :=
  let G := I.S.graph
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let rb := planarRefBandDet cr rc2
  let cyc := planarCyclesDet I cr rc2 rb
  let sh := planarSpheresHostDet I rc2 rb cyc
  let portsAllMask := markListMask G.n (sh.sph0.ports ++ sh.sph1.ports)
  let voutMask := bandVoutMaskDet G.n cr.vMask_g rc2.zMask rc2.rectVMask portsAllMask
  let eoutMask := bandEoutMaskDet G cr.eMask_g rc2.zMask rc2.rectEMask
  let topIdx := 3 * I.n + 1
  let ports0Mask := markListMask G.n sh.sph0.ports
  let ports1Mask := markListMask G.n sh.sph1.ports
  let d0TopMask := markListMask G.n (sh.sph0.D.getD topIdx ⟨[], []⟩).verts
  let d1TopMask := markListMask G.n (sh.sph1.D.getD topIdx ⟨[], []⟩).verts
  let node0Mask := markListMask G.n (lcNodeList sh.sph0.M)
  let node1Mask := markListMask G.n (lcNodeList sh.sph1.M)
  let o0 : Fin BandKind.planar.openings := ⟨0, by decide⟩
  let o1 : Fin BandKind.planar.openings := ⟨1, by decide⟩
  let cut0 := List.ofFn fun k : Fin (I.nG o0) => bandCutDet (I.P (I.gap o0 k)) ports0Mask
  let cut1 := List.ofFn fun k : Fin (I.nG o1) => bandCutDet (I.P (I.gap o1 k)) ports1Mask
  let join0 := List.ofFn fun k : Fin (I.nG o0) =>
    bandJoinDet (I.P (I.gap o0 k)) (cut0.getD k.1 0) d0TopMask node0Mask
  let join1 := List.ofFn fun k : Fin (I.nG o1) =>
    bandJoinDet (I.P (I.gap o1 k)) (cut1.getD k.1 0) d1TopMask node1Mask
  let enter0 := List.replicate (I.nG o0) 0
  let enter1 := List.replicate (I.nG o1) 0
  let sel := bandSelDet rc2.selAll I.n
  { cr := cr, rc2 := rc2, rb := rb, cyc := cyc, sh := sh
    voutMask := voutMask, eoutMask := eoutMask
    cut0 := cut0, cut1 := cut1, join0 := join0, join1 := join1
    enter0 := enter0, enter1 := enter1, sel := sel }

/-- Refinement words of cell `k` in a `PlanarSphereDet`, matching `BandSphere.refWords`. -/
def lpRefWords (sp : PlanarSphereDet) (k : ℕ) : List ℕ :=
  [sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++
    (sp.cells.getD k emptyCell).ports.flatMap fun a =>
      (sp.cells.getD k emptyCell).ports.map fun b => sp.chord k a b

/-- Parts list of a `PlanarSphereDet`, matching `BandSphere.parts`. -/
def lpSphereParts (sp : PlanarSphereDet) : List (List ℕ) :=
  [sp.M.encode, [sp.fOpen, sp.fOut, sp.cells.length], sp.ports] ++
    sp.cells.map Cell.encode ++
    (List.range sp.cells.length).map (lpRefWords sp) ++
    sp.D.map Cycle.verts ++ sp.D.map Cycle.edges ++ sp.Γ

/-- Encoded words of a `PlanarSphereDet`, matching `BandSphere.words`. -/
def lpSphereWords (sp : PlanarSphereDet) : List ℕ :=
  encParts (lpSphereParts sp)

/-- All 13 part groups of `planarPictureDet`, matching `BandSphereData.parts`. -/
noncomputable def planarPicturePartsDet (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    List (List ℕ) :=
  let pic := planarPictureDet I st
  [pic.rc2.zMask, [pic.cr.g], pic.voutMask, pic.eoutMask] ++
    [pic.cut0, pic.cut1] ++
    [pic.join0, pic.join1] ++
    [pic.enter0, pic.enter1] ++
    [pic.sel] ++
    [lpSphereWords pic.sh.sph0, lpSphereWords pic.sh.sph1] ++
    (pic.sh.sph0.insideV ++ pic.sh.sph1.insideV) ++
    (pic.sh.sph0.insideE ++ pic.sh.sph1.insideE) ++
    [pic.sh.sph0.coreV, pic.sh.sph1.coreV] ++
    [pic.sh.sph0.coreE, pic.sh.sph1.coreE] ++
    [pic.sh.host.encode, [pic.sh.hole0, pic.sh.hole1], [pic.sh.rev0.toNat, pic.sh.rev1.toNat]]

/-- Final output words of the planar picture step (`bandPlanarPictureRun`), matching
`BandSphereData.words`. -/
noncomputable def planarPictureWordsDet (I : Lemma107PlanarInput) (st : PlanarStripOut) : List ℕ :=
  encParts (planarPicturePartsDet I st)

end

end MinorDecomp
