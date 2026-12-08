/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterBuildMain
public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
public import MinorDecomp.Nest.BandAlgoLayersMaskMath
public import MinorDecomp.Nest.L107ChildTracedMath
public import MinorDecomp.Wall.FlatTransAlgoStripMath
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Deterministic Pipeline for Crosscap Lemma 10.7 (`BandAlgoLetterCrossDet`)

Composes the deterministic functions of the stages in execution order to define
`letterCrossDet (idx : Lemma107Idx) (st : LetterCrossStripOut) : BandLetterBuildInput`,
where `st` is the decoded output of the crosscap strip entry (`stripCutsCrosscapSpec`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. General Deterministic Helpers -/

/-- Decoded output of the crosscap strip entry (`stripCutsCrosscapSpec` + `flatBlockHitOut`). -/
structure LetterCrossStripOut where
  M_Z : List ℕ
  Q_orig : Transaction
  XQ : List ℕ
  YQ : List ℕ
  M_V : List ℕ
  M_E : List ℕ
  R_st : Rendition

/-- Pure `0/1` side mask of length `M.F` marking `M.SameFaceSide C f_side z`. -/
noncomputable def lcSideMaskDet (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F) : List ℕ :=
  open Classical in
  List.ofFn fun z : Fin M.F => if M.SameFaceSide C f_side z then 1 else 0

/-- Pure `0/1` cycle-incidence mask of length `M.F` marking `M.OnCycle C z`. -/
noncomputable def lcOnCycleMaskDet (M : Map) (C : List (Fin M.F)) : List ℕ :=
  open Classical in
  List.ofFn fun z : Fin M.F => if M.OnCycle C z then 1 else 0

/-- Total wrapper around `NodeMap.pasteN` returning `(P, inLN, inRN)`. -/
noncomputable def lcPasteNDet (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) : NodeMap × (ℕ → ℕ) × (ℕ → ℕ) :=
  open Classical in
  if h : ∃ (hx1 : x₁ < M₁.F) (hx2 : x₂ < M₂.F), M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨x₁, hx1⟩ = M₂.faceLength ⟨x₂, hx2⟩ ∧ M₂.IsSimpleFace ⟨x₂, hx2⟩ then
    let hx1 := h.choose; let hx2 := h.choose_spec.choose; let hs := h.choose_spec.choose_spec
    (NodeMap.pasteN M₁ M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
      NodeMap.pasteInLN M₁ ⟨x₁, hx1⟩, NodeMap.pasteInRN M₁ M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩)
  else (M₁, id, id)

/-- Total peel of `M` along cycle `C` toward `f_side`, returning `(M_peel, side, otn, bdry)`. -/
noncomputable def lcPeelDet (M : NodeMap) (C : List (Fin M.F)) (f_side : Fin M.F) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let side := lcSideMaskDet M.toMap C f_side
  let C' := alignCycleBySideDet M.toMap C side
  let kept := keptFlagsBySide M.toMap side
  (concretePeelMap M C' kept, side, oldToNewTable M.toMap side, kept.idxOf (M.t2 (C'.getD 0 f_side)))

/-- Build a boolean node-indicator function from a `NodeMap`'s label array. -/
def lcIsNodeFn (M : NodeMap) (n : ℕ) : ℕ → Bool :=
  let mask := (List.range M.F).foldl (fun acc z =>
    let c := M.labN z
    if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
    (List.replicate n 0)
  fun v => mask.getD v 0 == 1

/-- List all node labels appearing on flags of `M`. -/
def lcNodeList (M : NodeMap) : List ℕ :=
  (List.range M.F).filterMap fun z =>
    let c := M.labN z; if c = 0 then none else some (c - 1)

/-- Build an edge-to-cell index lookup function from a list of cells. -/
def lcEdgeCellFn (cells : List Cell) (m : ℕ) : ℕ → ℕ :=
  let tab := (List.range cells.length).foldl (fun acc k =>
    (cells.getD k emptyCell).edges.foldl
      (fun a e => if e < a.length then a.set e k else a) acc)
    (List.replicate m 0)
  fun e => tab.getD e 0

/-- Deterministic refinement metadata `(faceA, faceB, chordFn)` for one cell `c` refined at `base`. -/
def lcCellRefMeta (M' : NodeMap) (c : Cell) (base : ℕ) : ℕ × ℕ × (ℕ → ℕ → ℕ) :=
  if c.ports.length = 2 then
    let u := (M'.labN base) - 1
    (base, base + 2, fun a _ => if a = u then base else base + 1)
  else if c.ports.length = 3 then
    let u := (M'.labN (base + 2)) - 1; let v := (M'.labN (base + 6)) - 1
    let w := (M'.labN (base + 10)) - 1
    let ch (a b : ℕ) : ℕ :=
      if a = u then (if b = v then base + 2 else base + 11)
      else if a = v then (if b = w then base + 6 else base + 3)
      else if b = u then base + 10 else base + 7
    (base + 2, base + 2, ch)
  else
    (c.face, c.face, fun _ _ => c.face)

/-- Starting flag offset added before refining cell `k` in `refineOrdCellsDet M cells center`. -/
def lcRefineCellBase (F0 : ℕ) (cells : List Cell) (center k : ℕ) : ℕ :=
  ((List.range k).filter fun i => decide (i ≠ center)).foldl (fun acc i =>
    let len := (cells.getD i emptyCell).ports.length
    if len = 2 then acc + 4 else if len = 3 then acc + 12 else acc) F0

/-- Deterministic chord-lookup function after `refineOrdCellsDet M cells center`. -/
def lcRefineChordFn (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ) :
    ℕ → ℕ → ℕ → ℕ :=
  fun k a b =>
    (lcCellRefMeta M' (cells.getD k emptyCell) (lcRefineCellBase F0 cells center k)).2.2 a b

/-- Deterministic `faceA` list for all cells after `refineOrdCellsDet M cells center`. -/
def lcRefineFaceAs (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ) : List ℕ :=
  (List.range cells.length).map fun k =>
    if k = center then (cells.getD k emptyCell).face
    else (lcCellRefMeta M' (cells.getD k emptyCell) (lcRefineCellBase F0 cells center k)).1

/-- Deterministic `faceB` list for all cells after `refineOrdCellsDet M cells center`. -/
def lcRefineFaceBs (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ) : List ℕ :=
  (List.range cells.length).map fun k =>
    if k = center then (cells.getD k emptyCell).face
    else (lcCellRefMeta M' (cells.getD k emptyCell) (lcRefineCellBase F0 cells center k)).2.1

/-- Sub-slice `l[lo .. hi - 1]` (matching `letterSlice`). -/
def lcSlice (l : List ℕ) (lo hi : ℕ) : List ℕ := (l.drop lo).take (hi - lo)

/-- Oriented segment between `u` and `v` in a nodup boundary list `bank`, excluding `v`. -/
def lcBankSeg (bank : List ℕ) (u v : ℕ) : List ℕ :=
  let iu := bank.idxOf u; let iv := bank.idxOf v
  if iu ≤ iv then (bank.drop iu).take (iv - iu)
  else ((bank.drop (iv + 1)).take (iu - iv)).reverse

/-- Extract the arc of cycle `C` from `u` to `v` avoiding `avoidVerts`. -/
def lcCycleArcAvoiding (C : Cycle) (u v : ℕ) (avoidVerts : List ℕ) : Path :=
  let L := C.verts.length; let iu := C.verts.idxOf u; let iv := C.verts.idxOf v
  let fwdSteps := if iu ≤ iv then iv - iu else iv + L - iu; let bwdSteps := L - fwdSteps
  let mkFwd (st len : ℕ) : Path :=
    ⟨(List.range (len + 1)).map fun d => C.verts.getD ((st + d) % L) 0,
     (List.range len).map fun d => C.edges.getD ((st + d) % L) 0⟩
  let pFwd := mkFwd iu fwdSteps
  if pFwd.verts.any (fun x => x ∈ avoidVerts) then
    let pBwd := mkFwd iv bwdSteps; ⟨pBwd.verts.reverse, pBwd.edges.reverse⟩
  else pFwd

/-- Glue two radial tails and a middle path into `letterMid`. -/
def lcMidPath (radX : Path) (ax bx : ℕ) (mid : Path) (radY : Path) (ay by_ : ℕ) : Path :=
  ((radX.subpath ax bx).append mid).append (radY.subpath ay by_).reverse

/-- Convert a raw flag list to `List (Fin M.F)` by filtering in-bounds entries. -/
def lcFlagsFin (M : NodeMap) (fs : List ℕ) : List (Fin M.F) :=
  fs.filterMap fun z => if h : z < M.F then some ⟨z, h⟩ else none

/-- Find the rotation step `r < len` along `M.faceStep` from `f` carrying label `some target`. -/
def lcFindFaceRot (M : NodeMap) (f : Fin M.F) (len target : ℕ) : ℕ :=
  ((List.range len).find? fun r => M.lab (M.faceStep^[r] f) == some target).getD 0

/-- Build a chord cycle in `M` closing traced chord `Φ` along the forward face arc `i2 → i1`. -/
def lcChordCycleDet (M : NodeMap) (f : Fin M.F) (len i1 i2 : ℕ) (Φ : List ℕ) :
    List (Fin M.F) × Fin M.F :=
  let steps := (i1 + len - i2) % len
  let arc := (List.range steps).map fun d => M.faceStep^[(i2 + d) % len] f
  (lcFlagsFin M Φ ++ arc, M.t2 (M.faceStep^[i2] f))

/-- Build a two-chord far-side cycle and side flag in `M` matching `TwoChordFar.C` and `side`. -/
def lcTwoChordCycleDet (M : NodeMap) (f : Fin M.F) (len s1 e1 s2 e2 : ℕ)
    (Φ1 Φ2 : List ℕ) : List (Fin M.F) × Fin M.F :=
  let s12 := (e1 + len - s2) % len; let s21 := (e2 + len - s1) % len
  let arc12 := (List.range s12).map fun d => M.faceStep^[(s2 + d) % len] f
  let arc21 := (List.range s21).map fun d => M.faceStep^[(s1 + d) % len] f
  let rev1 := (lcFlagsFin M Φ1).reverse.map M.t0; let rev2 := (lcFlagsFin M Φ2).reverse.map M.t0
  (arc12 ++ rev1 ++ arc21 ++ rev2, M.t2 (M.faceStep^[s2] f))

/-! ## 1. Stage 1 — Restricted Cylinder at `C_g` (`letterCrossCropDet`) -/

/-- Deterministic Stage 1 output: restricted outer annulus, compacted inner society, boundaries, and
restricted crosscap transaction. -/
structure LetterCrossCropDet where
  g : ℕ
  Γ_gFlags : List ℕ
  Ω_g : List ℕ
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
  mCI0 : List ℕ

/-- Pure Stage 1 computation from `idx : Lemma107Idx`, composing P1 functions from
`BandAlgoCropMath` and `traceCycleDet`. -/
noncomputable def letterCrossCropDet (idx : Lemma107Idx) : LetterCrossCropDet :=
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let g := idx.c + Wall.lemma106L idx.p + 1; let r0 := idx.c + 1
  let Cg : Cycle := if h : g < idx.s then idx.C ⟨g, h⟩ else ⟨[], []⟩
  let Cr0 : Cycle := if h : r0 < idx.s then idx.C ⟨r0, h⟩ else ⟨[], []⟩
  let isNodeT := lcIsNodeFn M G.n; let edgeCellT := lcEdgeCellFn idx.R.cells G.m
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < idx.R.cells.length then
      if hc : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc).chord a b).1
    else 0
  let rawFin := lcFlagsFin M (traceCycleDet Cg isNodeT edgeCellT chordT)
  let sideIn := lcSideMaskDet M.toMap rawFin T.centerFlag
  let sideOut := lcSideMaskDet M.toMap rawFin T.outerFlag
  let Ω_raw := rawFin.map fun z => M.labN z.1 - 1; let omMask := markListMask G.n Ω_raw
  let radX (j : ℕ) : Path := if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
  let radY (j : ℕ) : Path := if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
  let bX0 := (List.range idx.r).map fun j => lastIdxInMask omMask (radX j).verts
  let bY0 := (List.range idx.r).map fun j => lastIdxInMask omMask (radY j).verts
  let x0 := (radX 0).verts.getD (bX0.getD 0 0) 0
  let xLast := (radX (idx.r - 1)).verts.getD (bX0.getD (idx.r - 1) 0) 0
  let yFirst := (radY 0).verts.getD (bY0.getD 0 0) 0
  let yLast := (radY (idx.r - 1)).verts.getD (bY0.getD (idx.r - 1) 0) 0
  let L_raw := Ω_raw.rotate (Ω_raw.idxOf x0)
  let Γ_dir := if L_raw.idxOf xLast < L_raw.idxOf yFirst then rawFin else M.toMap.reverseCycle rawFin
  let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
  let Ω_g := Γ_g_fin.map fun z => M.labN z.1 - 1
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
  let rawR0Fin := lcFlagsFin M (traceCycleDet Cr0 isNodeT edgeCellT chordT)
  let sideInR0 := lcSideMaskDet M.toMap rawR0Fin T.centerFlag
  let Ω_r0 := (alignCycleBySideDet M.toMap rawR0Fin sideInR0).map fun z => M.labN z.1 - 1
  let mCI0Old := closedInnerVertMask G.n (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0) Cr0.verts
  let M_out := cropOuterMapDet M Γ_g_fin sideOut; let keptOut := keptFlagsBySide M.toMap sideOut
  let outer_out := keptOut.idxOf T.outerFlag
  let hole_out := keptOut.idxOf (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 T.outerFlag))
  let outerCells := cropOuterCellsDet idx.R.cells shrunkFlags M.toMap sideOut
  let M_in := cropInnerMapDet M Γ_g_fin sideIn
  let keptV := ascCompactList G.n vMask_g; let keptE := ascCompactList G.m eMask_g
  let vInv := ascInvTable G.n keptV; let eInv := ascInvTable G.m keptE
  let S_g := compactSocietyDet G vMask_g eMask_g Ω_g
  let innerCells := cropInnerCellsDet idx.R.cells idx.R.center shrunkFlags M.toMap sideIn vInv eInv
  let banks := cropBanksDet Ω_g x0 xLast yFirst yLast
  let X_sub := banks.1.map fun v => vInv.getD v 0; let Y_sub := banks.2.map fun v => vInv.getD v 0
  let P_crop : Transaction := ⟨(List.range idx.r).map fun j =>
    cropLinkagePathDet (bX0.getD j 0) (bY0.getD j 0) vInv eInv (idx.L.getD j ⟨[], []⟩)⟩
  { g := g, Γ_gFlags := Γ_g_fin.map Fin.val, Ω_g := Ω_g, sideIn_g := sideIn, sideOut_g := sideOut
    vMask_g := vMask_g, eMask_g := eMask_g, mCI0Old := mCI0Old
    M_out := M_out, outer_out := outer_out, hole_out := hole_out, outerCells := outerCells
    M_in := M_in, S_g := S_g, keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
    innerCells := innerCells, bX0 := bX0, bY0 := bY0
    x0 := x0, xLast := xLast, yFirst := yFirst, yLast := yLast
    X_g := banks.1, Y_g := banks.2, X_sub := X_sub, Y_sub := Y_sub
    P_crop := P_crop, mCI0 := pullVertMask keptV mCI0Old }

/-! ## 2. Stage 2 — Strip Decode and Rectangle Cut (`letterCrossRectDet`) -/

/-- Deterministic Stage 2 output: lifted deletions `Zl`, selected paths `selAll`, rectangle map
`M_rect` (labels in `S.graph`), `f_rect`, boundary lists, and `rectCells`. -/
structure LetterCrossRectDet where
  Zl : List ℕ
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

/-- Inner peel helper for Stage 2, keeping `M_rim` out of nested `let` chains. -/
noncomputable def lcRectPeelStage (G : Graph) (cells_st : List Cell) (faceAs_st : List ℕ)
    (M_rim : NodeMap) (r_rim : Fin M_rim.F) (lenX i1 iR jR j1 : ℕ)
    (trR trL : List ℕ × List ℕ) (embV_st embE_st : ℕ → ℕ) :
    NodeMap × ℕ × List Cell × List ℕ × List ℕ × List ℕ × List ℕ :=
  let Γ_rect := rectBoundaryCycleDet M_rim r_rim lenX i1 iR jR j1
    (lcFlagsFin M_rim trR.1) (lcFlagsFin M_rim trL.1)
  let f_side := rectInteriorSeedDet M_rim r_rim i1
  let side_rect := lcSideMaskDet M_rim.toMap Γ_rect f_side
  let M_rect := rectPeelMapDet M_rim Γ_rect side_rect embV_st
  let otn_rect := oldToNewTable M_rim.toMap side_rect
  let kept_rect := keptFlagsBySide M_rim.toMap side_rect
  let C_rect := alignCycleBySideDet M_rim.toMap Γ_rect side_rect
  let f_rect := kept_rect.idxOf (M_rim.t2 (C_rect.getD 0 f_side))
  let rectCells := rectKeptCellsDet cells_st (fun k => faceAs_st.getD (k + 1) 0)
    side_rect otn_rect embV_st embE_st
  let rectVMask := markListMask G.n (lcNodeList M_rect ++ rectCells.flatMap Cell.verts)
  let rectEMask := markListMask G.m (rectCells.flatMap Cell.edges)
  (M_rect, f_rect, rectCells, rectVMask, rectEMask,
    trR.2.tail.dropLast.map embV_st, trL.2.tail.dropLast.map embV_st)

/-- Pure Stage 2 computation from `idx`, Stage 1 `cr`, and strip output `st`, composing P2's
`findRimCornersDet`, `stripTracedMapDet`, `tracePathDet`, `rectBoundaryCycleDet`,
`rectInteriorSeedDet`, `rectPeelMapDet`, and `rectKeptCellsDet`. -/
noncomputable def letterCrossRectDet (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (st : LetterCrossStripOut) : LetterCrossRectDet :=
  let G := idx.S.graph; let Sg := cr.S_g
  let Z_g : Finset ℕ := (Finset.range Sg.graph.n).filter fun v => st.M_Z.getD v 0 ≠ 0
  let Zl := (ascCompactList Sg.graph.n st.M_Z).map fun u => cr.keptV.getD u 0
  let origV := subOrigV Sg.graph.n (markPred st.M_V); let origE := maskOrigE Sg.graph st.M_E
  let vInv_st := ascInvTable Sg.graph.n origV; let eInv_st := ascInvTable Sg.graph.m origE
  let embV_st (u : ℕ) : ℕ := cr.keptV.getD (origV.getD u 0) 0
  let embE_st (i : ℕ) : ℕ := cr.keptE.getD (origE.getD i 0) 0
  let dOrig := delEdgeOrig Sg.graph Z_g
  let orientRail (P : Path) : Path :=
    let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
    if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
  let rails_g := (List.range (8 * idx.n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
  let rails_S := rails_g.map fun P =>
    ⟨P.verts.map (fun u => cr.keptV.getD u 0), P.edges.map (fun e => cr.keptE.getD e 0)⟩
  let selAll := rails_g.map fun P => (cr.P_crop.paths.map Path.first).idxOf P.first
  let S_st := stripRenumberedSociety Sg.graph st.M_V st.M_E st.XQ st.YQ.reverse
  let x1 := (rails_S.getD 1 ⟨[], []⟩).first; let xR := (rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).first
  let yR := (rails_S.getD (8 * idx.n - 2) ⟨[], []⟩).last; let y1 := (rails_S.getD 1 ⟨[], []⟩).last
  let i1 := st.XQ.idxOf (rails_g.getD 1 ⟨[], []⟩).first
  let iR := st.XQ.idxOf (rails_g.getD (8 * idx.n - 2) ⟨[], []⟩).first
  let jR := st.YQ.reverse.idxOf (rails_g.getD (8 * idx.n - 2) ⟨[], []⟩).last
  let j1 := st.YQ.reverse.idxOf (rails_g.getD 1 ⟨[], []⟩).last
  let inX := ((st.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map fun u => cr.keptV.getD u 0
  let inY := ((st.YQ.reverse.drop (jR + 1)).take (j1 - jR - 1)).map fun u => cr.keptV.getD u 0
  let fallback : LetterCrossRectDet :=
    { Zl := Zl, selAll := selAll, rails_g := rails_g, rails_S := rails_S
      M_rect := cr.M_out, f_rect := 0, rectCells := [], rectVMask := [], rectEMask := []
      x1 := x1, xR := xR, yR := yR, y1 := y1, inX := inX, inR := [], inY := inY, inL := [] }
  if hOut : st.R_st.outer < st.R_st.map.F then
    let cs₁ := findRimCornersDet st.R_st.map ⟨st.R_st.outer, hOut⟩ S_st.sites
    let M₁ := st.R_st.map.rimFold cs₁; let M_tr := stripTracedMapDet st.R_st cs₁
    let f_tr := st.R_st.map.F + 2
    if hftr : f_tr < M_tr.F then
      let f_dummy := if hd : st.R_st.map.F + 2 < M₁.F then (M₁.t2 ⟨st.R_st.map.F + 2, hd⟩).1 else 0
      let cells_tr := { ports := [], verts := [], edges := [], face := f_dummy } :: st.R_st.cells
      let isNode_tr := lcIsNodeFn M_tr S_st.graph.n; let edgeCell_tr := lcEdgeCellFn st.R_st.cells S_st.graph.m
      let chordOf_tr (k a b : ℕ) : ℕ := lcRefineChordFn M₁.F M_tr cells_tr 0 (k + 1) a b
      let pullSt := pullPath (fun u => vInv_st.getD u 0) (fun e => eInv_st.getD e 0)
      let trR := tracePathDet (pullSt (rails_g.getD (8 * idx.n - 2) ⟨[], []⟩)) isNode_tr edgeCell_tr chordOf_tr
      let trL := tracePathDet (pullSt (rails_g.getD 1 ⟨[], []⟩)).reverse isNode_tr edgeCell_tr chordOf_tr
      let M_rim := M_tr.rimFold (findRimCornersDet M_tr ⟨f_tr, hftr⟩ S_st.sites)
      if hrim : M_tr.F + 2 < M_rim.F then
        let res := lcRectPeelStage G st.R_st.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
          M_rim ⟨M_tr.F + 2, hrim⟩ st.XQ.length i1 iR jR j1 trR trL embV_st embE_st
        { fallback with
          M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
          rectVMask := res.2.2.2.1, rectEMask := res.2.2.2.2.1
          inR := res.2.2.2.2.2.1, inL := res.2.2.2.2.2.2 }
      else fallback
    else fallback
  else fallback

/-! ## 3. Stage 3 — Refined Annulus and Rectangle (`letterCrossRefineDet`) -/

/-- Deterministic Stage 3 output: refined annulus `M_A` and refined rectangle `M_R`. -/
structure LetterCrossRefineDet where
  M_A : NodeMap
  faceAs_A : List ℕ
  faceBs_A : List ℕ
  chordA : ℕ → ℕ → ℕ → ℕ
  M_R : NodeMap
  faceAs_R : List ℕ
  faceBs_R : List ℕ
  chordR : ℕ → ℕ → ℕ → ℕ

/-- Pure Stage 3 computation via P2's `refineOrdCellsDet`. -/
def letterCrossRefineDet (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) :
    LetterCrossRefineDet :=
  let M_A := refineOrdCellsDet cr.M_out cr.outerCells cr.outerCells.length
  let M_R := refineOrdCellsDet rc2.M_rect rc2.rectCells rc2.rectCells.length
  { M_A := M_A
    faceAs_A := lcRefineFaceAs cr.M_out.F M_A cr.outerCells cr.outerCells.length
    faceBs_A := lcRefineFaceBs cr.M_out.F M_A cr.outerCells cr.outerCells.length
    chordA := lcRefineChordFn cr.M_out.F M_A cr.outerCells cr.outerCells.length
    M_R := M_R
    faceAs_R := lcRefineFaceAs rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length
    faceBs_R := lcRefineFaceBs rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length
    chordR := lcRefineChordFn rc2.M_rect.F M_R rc2.rectCells rc2.rectCells.length }

/-! ## 4. Stage 4 — Four Chords, Child Sphere, and Level Cycles (`letterCrossSphereDet`) -/

/-- Deterministic record of one traced chord and its peeled piece. -/
structure LetterCrossChordDet where
  Φ : List ℕ
  nds : List ℕ
  i1 : ℕ
  i2 : ℕ
  piece : NodeMap
  side : List ℕ
  otn : List ℕ
  bdry : ℕ

/-- Deterministic Stage 4 output: four chord pieces, pasted child sphere `A_sph`, and `3n + 2`
level cycles `D`, traces `Γ`, and side/core masks. -/
structure LetterCrossSphereDet where
  Xb : List ℕ
  Yb : List ℕ
  inG1 : List ℕ
  inG2 : List ℕ
  Ωc : List ℕ
  Λ : List ℕ
  fa : ℕ
  W1 : LetterCrossChordDet
  S1 : LetterCrossChordDet
  W2 : LetterCrossChordDet
  S2 : LetterCrossChordDet
  A_sph : NodeMap
  fOpen : ℕ
  fOut : ℕ
  sphCells : List Cell
  sphFaceAs : List ℕ
  sphFaceBs : List ℕ
  sphChord : ℕ → ℕ → ℕ → ℕ
  D : List Cycle
  Γ : List (List ℕ)
  sideTop : List ℕ
  onCTop : List ℕ
  insideV : List (List ℕ)
  insideE : List (List ℕ)
  coreE : List (List ℕ)
  coreVTop : List ℕ
  coreETop : List ℕ

/-- Peel one chord piece from `(M, f, Ω)` along traced path `(Φ, nds)`. -/
noncomputable def lcBuildChordPiece (M : NodeMap) (f : ℕ) (Ω : List ℕ) (Φ nds : List ℕ) :
    LetterCrossChordDet :=
  let i1 := Ω.idxOf (nds.getD 0 0)
  let i2 := Ω.idxOf (nds.getLastD 0)
  if hf : f < M.F then
    let cyc := lcChordCycleDet M ⟨f, hf⟩ Ω.length i1 i2 Φ
    let pl := lcPeelDet M cyc.1 cyc.2
    { Φ := Φ, nds := nds, i1 := i1, i2 := i2
      piece := pl.1, side := pl.2.1, otn := pl.2.2.1, bdry := pl.2.2.2 }
  else
    { Φ := Φ, nds := nds, i1 := i1, i2 := i2, piece := M, side := [], otn := [], bdry := 0 }

/-- Pure Stage 4 computation: builds `W1, S1, W2, S2`, `letterRing4SkelDet`, pastes `A_sph` via
4 `NodeMap.pasteN` steps, splices `D_0 .. D_{3n+1}`, traces `Γ_0 .. Γ_{3n+1}`, and computes side
and core masks. -/
noncomputable def letterCrossSphereDet (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) : LetterCrossSphereDet :=
  let G := idx.S.graph; let omMask := markListMask G.n cr.Ω_g
  let radX (k : ℕ) : Path :=
    let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
  let radY (k : ℕ) : Path :=
    let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
  let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0
  let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
  let fX (k : ℕ) : ℕ := bandCutDet (radX k) omMask; let fY (k : ℕ) : ℕ := bandCutDet (radY k) omMask
  let ringAt (i : ℕ) : Cycle :=
    if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
  let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
  let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
  let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
  let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
  let Xb := [rc2.x1] ++ rc2.inX ++ [rc2.xR]; let Yb := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
  let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
  let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
  let Ωc := Xb ++ inG1 ++ Yb ++ inG2; let Λ := Xb ++ rc2.inR ++ Yb.reverse ++ rc2.inL
  let fa := if h : cr.hole_out < rf.M_A.F then (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0
  let mkArcs (i : ℕ) : Path × Path :=
    let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
    let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
    let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
    (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
  let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
  let (arcG_ex, arcW_ex) := mkArcs ex
  let pathW1 := (((radY aS).subpath (ay ex aS) (fY aS)).reverse.append arcG_ex.reverse).append
    ((radX bS).subpath (ax ex bS) (fX bS))
  let pathW2 := (((radX aS).subpath (ax ex aS) (fX aS)).reverse.append arcW_ex.reverse).append
    ((radY bS).subpath (ay ex bS) (fY bS))
  let trW1 := tracePathDet pathW1 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
  let trW2 := tracePathDet pathW2 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
  let trS1 := tracePathDet (rc2.rails_S.getD aS ⟨[], []⟩)
    (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
  let trS2 := tracePathDet (rc2.rails_S.getD bS ⟨[], []⟩).reverse
    (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
  let W1 := lcBuildChordPiece rf.M_A fa Ωc trW1.1 trW1.2
  let S1 := lcBuildChordPiece rf.M_R rc2.f_rect Λ trS1.1 trS1.2
  let W2 := lcBuildChordPiece rf.M_A fa Ωc trW2.1 trW2.2
  let S2 := lcBuildChordPiece rf.M_R rc2.f_rect Λ trS2.1 trS2.2
  let pwA := Xb.idxOf (W2.nds.getD 0 0); let pcA := Xb.idxOf (S1.nds.getD 0 0)
  let pwB := Xb.idxOf (W1.nds.getLastD 0); let pcB := Xb.idxOf (S2.nds.getLastD 0)
  let qwA := Yb.idxOf (W1.nds.getD 0 0); let qcA := Yb.idxOf (S1.nds.getLastD 0)
  let qwB := Yb.idxOf (W2.nds.getLastD 0); let qcB := Yb.idxOf (S2.nds.getD 0 0)
  let b0p := max pwB pcB; let b1p := min qwA qcA; let b2p := min pwA pcA; let b3p := max qwB qcB
  let inO0 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ W1.nds.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
  let inO1 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ S1.nds.tail.dropLast ++
    (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
  let inO2 := lcSlice Xb (b2p + 1) (pwA + 1) ++ W2.nds.tail.dropLast ++ lcSlice Yb qwB b3p
  let inO3 := ((lcSlice Xb pcB b0p).reverse ++ S2.nds.tail.dropLast.reverse ++
    lcSlice Yb qcB b3p).reverse
  let B4 := letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
    (Xb.getD b0p 0) (Yb.getD b1p 0) (Xb.getD b2p 0) (Yb.getD b3p 0)
    inG1 rc2.inL inG2.reverse rc2.inR.reverse inO0 inO1 inO2 inO3
    (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse (lcSlice Yb 1 b1p)
    (lcSlice Xb 1 b2p) (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
  let g0 := if h : W1.bdry < W1.piece.F then
    (W1.piece.faceStep^[lcFindFaceRot W1.piece ⟨W1.bdry, h⟩ W1.piece.F rc2.xR] ⟨W1.bdry, h⟩).1 else 0
  let g1 := if h : S1.bdry < S1.piece.F then
    (S1.piece.faceStep^[lcFindFaceRot S1.piece ⟨S1.bdry, h⟩ S1.piece.F rc2.y1] ⟨S1.bdry, h⟩).1 else 0
  let g2 := if h : W2.bdry < W2.piece.F then
    (W2.piece.t1 (W2.piece.faceStep^[lcFindFaceRot W2.piece ⟨W2.bdry, h⟩ W2.piece.F rc2.x1] ⟨W2.bdry, h⟩)).1 else 0
  let g3 := if h : S2.bdry < S2.piece.F then
    (S2.piece.t1 (S2.piece.faceStep^[lcFindFaceRot S2.piece ⟨S2.bdry, h⟩ S2.piece.F rc2.yR] ⟨S2.bdry, h⟩)).1 else 0
  let (P1, l1, r1) := lcPasteNDet B4 W1.piece 2 g0
  let (P2, l2, r2) := lcPasteNDet P1 S1.piece (l1 6) g1
  let (P3, l3, r3) := lcPasteNDet P2 W2.piece (l2 (l1 10)) g2
  let (A_sph, l4, r4) := lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3
  let fOpen := l4 (l3 (l2 (l1 0)))
  let fOut := l4 (l3 (l2 (l1 16)))
  let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (W1.otn.getD z 0))))
  let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (S1.otn.getD z 0)))
  let map2 (z : ℕ) : ℕ := l4 (r3 (W2.otn.getD z 0))
  let map3 (z : ℕ) : ℕ := r4 (S2.otn.getD z 0)
  let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
    ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell
      (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
  let pieceRecs :=
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W1.side map0 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side map1 rf.chordR ++
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W2.side map2 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side map3 rf.chordR
  let sphCells := pieceRecs.map fun r => r.1
  let sphFaceAs := pieceRecs.map fun r => r.2.1
  let sphFaceBs := pieceRecs.map fun r => r.2.2.1
  let sphChord (k a b : ℕ) : ℕ := (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b
  let isNodeSph := lcIsNodeFn A_sph G.n
  let edgeCellSph := lcEdgeCellFn sphCells G.m
  let Ds := (List.range (3 * idx.n + 2)).map fun i =>
    let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let (arcG, arcW) := mkArcs i
    let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
    let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
    spliceCycleDet [midA, arcG.reverse, midB, arcW]
  let Γs := Ds.map fun D => traceCycleDet D isNodeSph edgeCellSph sphChord
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : fOpen < A_sph.F then lcSideMaskDet A_sph.toMap (lcFlagsFin A_sph Γ_raw) ⟨fOpen, h⟩ else []
  let sides := Γs.map mkSide
  let insideVs := (List.range (3 * idx.n + 2)).map fun i =>
    bandInsideVertMaskDet G.n A_sph (sides.getD i []) sphCells sphFaceAs (Ds.getD i ⟨[], []⟩)
  let insideEs := (List.range (3 * idx.n + 2)).map fun i =>
    bandInsideEdgeMaskDet G.m (sides.getD i []) sphCells sphFaceAs (Ds.getD i ⟨[], []⟩)
  let coreEs := (List.range (3 * idx.n + 2)).map fun i =>
    bandCoreEdgeMaskDet G.m (sides.getD i []) sphCells sphFaceAs
  let top := 3 * idx.n + 1; let sideTop := sides.getD top []
  let onCTop := lcOnCycleMaskDet A_sph.toMap (lcFlagsFin A_sph (Γs.getD top []))
  { Xb := Xb, Yb := Yb, inG1 := inG1, inG2 := inG2, Ωc := Ωc, Λ := Λ, fa := fa
    W1 := W1, S1 := S1, W2 := W2, S2 := S2
    A_sph := A_sph, fOpen := fOpen, fOut := fOut
    sphCells := sphCells, sphFaceAs := sphFaceAs, sphFaceBs := sphFaceBs, sphChord := sphChord
    D := Ds, Γ := Γs, sideTop := sideTop, onCTop := onCTop
    insideV := insideVs, insideE := insideEs, coreE := coreEs
    coreVTop := bandCoreVertMaskDet G.n A_sph sideTop onCTop sphCells sphFaceAs
    coreETop := coreEs.getD top [] }

/-! ## 5. Stage 5 — Host Surface on the Projective Plane (`letterCrossHostDet`) -/

/-- Deterministic Stage 5 output: projective-plane host rendition `H` with vortex hole at `0`. -/
structure LetterCrossHostDet where
  H : Rendition
  holeIdx : Fin H.cells.length

/-- Pure Stage 5 computation: peels `farA`, `farR`, and `nearMap`, builds `crosscapBandSkelDet`,
pastes the three maps via 3 `NodeMap.pasteN` steps, and collects host cells with vortex hole at `0`. -/
noncomputable def letterCrossHostDet (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) : LetterCrossHostDet :=
  let top := sp.Γ.length - 1
  let Xb := sp.Xb
  let Yb_cap := [rc2.yR] ++ rc2.inY ++ [rc2.y1]
  let w1Start := sp.W1.nds.getD 0 0; let w1End := sp.W1.nds.getLastD 0
  let w2Start := sp.W2.nds.getD 0 0; let w2End := sp.W2.nds.getLastD 0
  let s1Start := sp.S1.nds.getD 0 0; let s1End := sp.S1.nds.getLastD 0
  let s2Start := sp.S2.nds.getD 0 0; let s2End := sp.S2.nds.getLastD 0
  let iX0 := max (rc2.inX.idxOf w2Start) (rc2.inX.idxOf s1Start)
  let iX1 := min (rc2.inX.idxOf w1End) (rc2.inX.idxOf s2End)
  let iY0 := max (rc2.inY.idxOf w2End) (rc2.inY.idxOf s2Start)
  let iY1 := min (rc2.inY.idxOf w1Start) (rc2.inY.idxOf s1End)
  let c0 := rc2.inX.getD iX0 0; let c1 := rc2.inX.getD iX1 0
  let c2 := rc2.inY.getD iY1 0; let c3 := rc2.inY.getD iY0 0
  let sX := (rc2.inX.drop (iX0 + 1)).take (iX1 - iX0 - 1)
  let sY := ((rc2.inY.drop (iY0 + 1)).take (iY1 - iY0 - 1)).reverse
  let sG1 := (lcBankSeg Xb c1 w1End ++ sp.W1.nds.reverse.dropLast ++ lcBankSeg Yb_cap w1Start c2).tail
  let sG2 := (lcBankSeg Yb_cap c3 w2End ++ sp.W2.nds.reverse.dropLast ++ lcBankSeg Xb w2Start c0).tail
  let sR := (lcBankSeg Xb c1 s2End ++ sp.S2.nds.reverse.dropLast ++ lcBankSeg Yb_cap s2Start c3).tail
  let sL := (lcBankSeg Yb_cap c2 s1End ++ sp.S1.nds.reverse.dropLast ++ lcBankSeg Xb s1Start c0).tail
  let B_host := crosscapBandSkelDet c0 c1 c2 c3 sX sG1 sY sG2 sR sL
  let farA_pl :=
    if hfa : sp.fa < rf.M_A.F then
      let tc := lcTwoChordCycleDet rf.M_A ⟨sp.fa, hfa⟩ sp.Ωc.length
        sp.W1.i1 sp.W1.i2 sp.W2.i1 sp.W2.i2 sp.W1.Φ sp.W2.Φ
      lcPeelDet rf.M_A tc.1 tc.2
    else (rf.M_A, [], [], 0)
  let farR_pl :=
    if hfr : rc2.f_rect < rf.M_R.F then
      let tc := lcTwoChordCycleDet rf.M_R ⟨rc2.f_rect, hfr⟩ sp.Λ.length
        sp.S2.i1 sp.S2.i2 sp.S1.i1 sp.S1.i2 sp.S2.Φ sp.S1.Φ
      lcPeelDet rf.M_R tc.1 tc.2
    else (rf.M_R, [], [], 0)
  let near_pl :=
    if hft : sp.fOut < sp.A_sph.F then
      lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.Γ.getD top [])) ⟨sp.fOut, hft⟩
    else (sp.A_sph, [], [], 0)
  let farA := farA_pl.1; let farR := farR_pl.1; let nearM := near_pl.1
  let rA := (lcBankSeg Xb w2Start c0).length; let rR := (lcBankSeg Xb s1Start c0).length
  let xA := if h : farA_pl.2.2.2 < farA.F then (farA.faceStep^[rA] ⟨farA_pl.2.2.2, h⟩).1 else 0
  let xR := if h : farR_pl.2.2.2 < farR.F then (farR.faceStep^[rR] ⟨farR_pl.2.2.2, h⟩).1 else 0
  let fOut_near := near_pl.2.2.1.getD sp.fOut 0
  let xN := if h : fOut_near < nearM.F then
      let y := nearM.faceStep^[lcFindFaceRot nearM ⟨fOut_near, h⟩ nearM.F c1] ⟨fOut_near, h⟩
      if nearM.lab (nearM.faceStep y) = some ((sR ++ [c3]).headD 0) then y.1 else (nearM.t1 y).1
    else 0
  let (Q1, l1, r1) := lcPasteNDet B_host farA 0 xA
  let (Q2, l2, r2) := lcPasteNDet Q1 farR (l1 2) xR
  let (H_map, l3, r3) := lcPasteNDet Q2 nearM (l2 (l1 16)) xN
  let outer_H := l3 (l2 (r1 (farA_pl.2.2.1.getD cr.outer_out 0))); let hole_H := r3 near_pl.2.2.2
  let topNodes := (lcFlagsFin sp.A_sph (sp.Γ.getD top [])).map fun z => sp.A_sph.labN z.1 - 1
  let holeCell : Cell := ⟨topNodes, topNodes, [], hole_H⟩
  let nearCells := ((List.range sp.sphCells.length).filter fun k =>
    decide (near_pl.2.1.getD (sp.sphFaceAs.getD k 0) 0 = 1)).map fun k =>
      let c := sp.sphCells.getD k emptyCell
      Cell.mk c.ports c.verts c.edges (r3 (near_pl.2.2.1.getD (sp.sphFaceAs.getD k 0) 0))
  let farCells (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :=
    ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        let c := cs.getD k emptyCell; let fA := fAs.getD k 0; let fB := fBs.getD k 0
        Cell.mk c.ports c.verts c.edges (mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0))
  let farACells := farCells cr.outerCells rf.faceAs_A rf.faceBs_A farA_pl.2.1 farA_pl.2.2.1 (fun x => l3 (l2 (r1 x)))
  let farRCells := farCells rc2.rectCells rf.faceAs_R rf.faceBs_R farR_pl.2.1 farR_pl.2.2.1 (fun x => l3 (r2 x))
  let H : Rendition := ⟨H_map, outer_H, holeCell :: (nearCells ++ farACells ++ farRCells), 0⟩
  { H := H, holeIdx := ⟨0, by simp [H]⟩ }

/-! ## 6. Stage 6 — Band Outputs, Child Cylinder Words, and `letterCrossDet` -/

/-- Deterministic Stage 6 outputs (band masks, opening, gap indices, middle selection, and child
cylinder words `cyl'`). -/
structure LetterCrossOutDet where
  opening : List ℕ
  voutMask : List ℕ
  eoutMask : List ℕ
  holeVMask : List ℕ
  holeEMask : List ℕ
  cut : List ℕ
  join : List ℕ
  sel : List ℕ
  M_c : NodeMap
  Ω_c : List ℕ
  cyl' : List ℕ

/-- Deterministic `cyl'` encoder matching `cylParts` (`Surface/CylEncode.lean`) on
`l107ChildSociety`, `l107ChildRend`, and `l107ChildTracedMap` at `m = 0`. -/
noncomputable def lcEncodeChildCylDet (G : Graph) (sp : LetterCrossSphereDet)
    (vList eList Ω_c opening ctrV ctrE : List ℕ) (M_c : NodeMap) (outerF centerF : ℕ)
    (ordCells : List Cell) (ordFaceAs ordFaceBs : List ℕ) (ordChord : ℕ → ℕ → ℕ → ℕ)
    (isInt : Fin ordCells.length → Bool)
    (hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F)
    (s_c : ℕ) (P_c : List Path) : List ℕ :=
  let vInv := l107ChildVInv vList
  let eInv := l107ChildEInv eList
  let S_c := l107ChildSociety G vList eList Ω_c
  let c_ctr : Cell := ⟨opening, ctrV, ctrE, centerF⟩
  let R_c := l107ChildRend vList eList M_c outerF c_ctr ordCells
  let M_tr := l107ChildTracedMap vList eList M_c outerF c_ctr ordCells isInt hord_f_lt
  let bdryKs := l107ChildBdryKs ordCells.length isInt
  let nc := 1 + ordCells.length
  let shrunkF := centerF :: (List.finRange ordCells.length).map fun k =>
    if isInt k then ordFaceAs.getD k.1 0 else M_c.F + 4 * bdryKs.idxOf k
  let shrunkT := centerF :: (List.finRange ordCells.length).map fun k =>
    if isInt k then ordFaceBs.getD k.1 0 else M_c.F + 4 * bdryKs.idxOf k + 2
  let C_c := (List.range s_c).map fun i => pullCycle vInv eInv (sp.D.getD i ⟨[], []⟩)
  let ctrEMask := markListMask G.m ctrE
  let innerMasks := (List.range s_c).map fun i =>
    let cEi := sp.coreE.getD i []
    eList.map fun e => if cEi.getD e 0 = 1 ∨ ctrEMask.getD e 0 = 1 then 1 else 0
  let chordWordsList : List (List ℕ) :=
    [] :: (List.finRange ordCells.length).map fun k =>
      let portsC := ordCells[k].ports.map vInv
      if isInt k then
        portsC.flatMap fun a => portsC.map fun b =>
          if a = b then ordFaceAs.getD k.1 0 else ordChord k.1 (vList.getD a 0) (vList.getD b 0)
      else
        let p0 := portsC.getD 0 0
        let bi := bdryKs.idxOf k
        portsC.flatMap fun a => portsC.map fun _ =>
          if a = p0 then M_c.F + 4 * bi else M_c.F + 4 * bi + 1
  encParts (
    [[s_c, P_c.length, nc], S_c.graph.encode, S_c.sites, R_c.encode, M_tr.encode,
     [outerF, centerF], shrunkF, shrunkT, List.replicate nc 0] ++
    C_c.map Cycle.verts ++ C_c.map Cycle.edges ++
    P_c.map Path.verts ++ P_c.map Path.edges ++
    innerMasks ++ chordWordsList)

/-- Pure Stage 6 computation: band masks, opening, `(cut, join, sel)`, child peel `M_c`, and
deterministic child cylinder words `cyl'`. -/
noncomputable def letterCrossOutDet (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet) : LetterCrossOutDet :=
  let G := idx.S.graph; let top := 3 * idx.n + 1
  let portsFull := bandOpeningDet rc2.xR rc2.y1 sp.inG1 rc2.inL.reverse ++
    bandOpeningDet rc2.x1 rc2.yR sp.inG2.reverse rc2.inR
  let portsMask := markListMask G.n portsFull; let z1Mask := markListMask G.n rc2.Zl
  let voutMask := bandVoutMaskDet G.n cr.vMask_g z1Mask rc2.rectVMask portsMask
  let eoutMask := bandEoutMaskDet G cr.eMask_g z1Mask rc2.rectEMask
  let holeVMask := orMasks G.n sp.coreVTop voutMask; let holeEMask := orMasks G.m sp.coreETop eoutMask
  let Γ_top_fin := lcFlagsFin sp.A_sph (sp.Γ.getD top [])
  let topNodeMask := markListMask G.n (Γ_top_fin.map fun z => sp.A_sph.labN z.1 - 1)
  let topDMask := markListMask G.n (sp.D.getD top ⟨[], []⟩).verts
  let cuts := (List.range idx.n).map fun k =>
    if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) portsMask else 0
  let joins := (List.range idx.n).map fun k =>
    if h : k < idx.n then bandJoinDet (idx.P (idx.gap ⟨k, h⟩)) (cuts.getD k 0) topDMask topNodeMask else 0
  let sel := bandSelDet rc2.selAll idx.n
  let peelC := if h : sp.fOpen < sp.A_sph.F then lcPeelDet sp.A_sph Γ_top_fin ⟨sp.fOpen, h⟩
    else (sp.A_sph, [], [], 0)
  let M_c := peelC.1; let sideC := peelC.2.1; let otnC := peelC.2.2.1
  let outerF_c := peelC.2.2.2; let centerF_c := otnC.getD sp.fOpen 0
  let Ω_c := (alignCycleBySideDet sp.A_sph.toMap Γ_top_fin sideC).map fun z => sp.A_sph.labN z.1 - 1
  let vList := ascCompactList G.n holeVMask; let eList := ascCompactList G.m holeEMask
  let keptIdxs := (List.range sp.sphCells.length).filter fun k =>
    decide (sideC.getD (sp.sphFaceAs.getD k 0) 0 = 1 ∧ otnC.getD (sp.sphFaceAs.getD k 0) 0 < M_c.F)
  let ordCells := keptIdxs.map fun k =>
    let c := sp.sphCells.getD k emptyCell
    Cell.mk c.ports c.verts c.edges (otnC.getD (sp.sphFaceAs.getD k 0) 0)
  let ordFaceAs := keptIdxs.map fun k => otnC.getD (sp.sphFaceAs.getD k 0) 0
  let ordFaceBs := keptIdxs.map fun k => otnC.getD (sp.sphFaceBs.getD k 0) 0
  let ordChord (j a b : ℕ) : ℕ := otnC.getD (sp.sphChord (keptIdxs.getD j 0) a b) 0
  let isInt : Fin ordCells.length → Bool := fun j =>
    decide (sideC.getD (sp.sphFaceBs.getD (keptIdxs.getD j.1 0) 0) 0 = 1)
  have hord_f_lt : ∀ j : Fin ordCells.length, ordCells[j].face < M_c.F := fun j => by
    have hj : j.1 < keptIdxs.length := by simpa [ordCells] using j.2
    have hfilt := (List.mem_filter.mp (List.getElem_mem hj)).2
    rw [decide_eq_true_eq] at hfilt
    have hface : ordCells[j].face = otnC.getD (sp.sphFaceAs.getD (keptIdxs[j.1]'hj) 0) 0 := by
      simp only [ordCells, Fin.getElem_fin, List.getElem_map]
    rw [hface]; exact hfilt.2
  let P_c := (List.range idx.n).map fun k =>
    if h : k < idx.n then
      pullPath (l107ChildVInv vList) (l107ChildEInv eList)
        ((idx.P (idx.gap ⟨k, h⟩)).subpath (joins.getD k 0) (cuts.getD k 0))
    else ⟨[], []⟩
  let cyl' := lcEncodeChildCylDet G sp vList eList Ω_c portsFull
    (ascCompactList G.n voutMask) (ascCompactList G.m eoutMask)
    M_c outerF_c centerF_c ordCells ordFaceAs ordFaceBs ordChord isInt hord_f_lt (3 * idx.n) P_c
  { opening := portsFull, voutMask := voutMask, eoutMask := eoutMask
    holeVMask := holeVMask, holeEMask := holeEMask
    cut := cuts, join := joins, sel := sel, M_c := M_c, Ω_c := Ω_c, cyl' := cyl' }

/-- **Pure deterministic crosscap Lemma 10.7 pipeline (`letterCrossDet`):** composes all six stages
and returns the `BandLetterBuildInput` fed to the letter build `"bandLetterBuild"`. -/
noncomputable def letterCrossDet (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    BandLetterBuildInput :=
  let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2; let sp := letterCrossSphereDet idx cr rc2 rf
  let hs := letterCrossHostDet cr rc2 rf sp; let out := letterCrossOutDet idx cr rc2 sp
  let Γ_top := lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])
  let split : SplitChildInput :=
    if hF : sp.fOpen < sp.A_sph.F then
      ⟨sp.A_sph, Γ_top, ⟨sp.fOpen, hF⟩, 0, idx.S.graph, out.holeVMask, out.holeEMask, out.Ω_c⟩
    else
      ⟨idx.T.map, [], idx.T.outerFlag, 0, idx.S.graph, out.holeVMask, out.holeEMask, out.Ω_c⟩
  ⟨split, ⟨hs.H, hs.holeIdx, ascCompactList idx.S.graph.n out.holeVMask,
    ascCompactList idx.S.graph.m out.holeEMask⟩, rc2.Zl, out.cyl'⟩

end

end MinorDecomp
