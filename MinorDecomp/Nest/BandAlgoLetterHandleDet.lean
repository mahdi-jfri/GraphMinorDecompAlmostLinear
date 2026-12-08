module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The deterministic pipeline of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*, in the handle case: the letter is `ABA^R B^R`, with two planar strip
families `A` and `B`. This file computes, as pure functions, every object of the step, in the order
of the calls of the program: `letterHandleDet idx st : BandLetterBuildInput`, where `st` is the
decoded output of the strip entry `stripCutsTwoSpec` (the program cannot choose it, so it is a
parameter).

The stages are those of a crosscap (`Nest/BandAlgoLetterCrossDet.lean`):

1. `letterRingCropDet`: the restriction of the cylinder at the cycle `C_g`, the same for both
   letters, and `letterHandleCropDet`: the boundaries and restricted transactions of the two
   families.
2. `letterStripRectDet`: the rectangle of one decoded strip.
3. `letterRefineDet`: the refined annulus and rectangles.
4. `letterHandleSphereDet`: the eight chords, the prism over an octagon with its eight pieces
   (`letterPasteRingDet`), and the level cycles with their traces and masks.
5. `letterHandleHostDet`: the torus host from the handle skeleton and four pastes.
6. `letterHandleOutDet`: the outstanding masks, the opening, the gap radial paths and the child
   cylinder words (`letterChildCylDet`).

Several of these do not depend on the letter (`letterRingCropDet`, `letterStripRectDet`,
`letterRefineDet`, `letterPasteRingDet`, `lhFarCycleDet`, `letterChildCylDet`). The piece of a
chord is the crosscap's `lcBuildChordPiece`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## The output of the strip entry -/

/-- One decoded strip of the strip entry: its paths, its boundaries, its masks and its drawing. -/
structure LetterStripPart where
  Q_orig : Transaction
  XQ : List ℕ
  YQ : List ℕ
  M_V : List ℕ
  M_E : List ℕ
  R_st : Rendition

/-- The decoded output of `stripCutsTwoSpec`: the deletions and one strip for each family. -/
structure LetterHandleStripOut where
  M_Z : List ℕ
  st₁ : LetterStripPart
  st₂ : LetterStripPart

/-- The strip of family `φ`. -/
def LetterHandleStripOut.part (st : LetterHandleStripOut) (φ : Fin 2) : LetterStripPart :=
  if φ.1 = 0 then st.st₁ else st.st₂

/-! ## 1. The restriction at `C_g` -/

/-- The restriction of the cylinder at the cycle `C_g`, for any letter: the oriented trace of `C_g`,
its labels, the masks, the outer annulus, the compacted inner society, and the last index on each
block radial path of a vertex of `Ω_g`. -/
structure LetterRingCropDet where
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
  b0 : List ℕ
  mCI0 : List ℕ

/-- Radial path `k` of the cylinder, or the empty path. -/
def lhRay (idx : Lemma107Idx) (k : ℕ) : Path :=
  if h : k < idx.K then idx.P ⟨k, h⟩ else ⟨[], []⟩

/-- Cycle `i` of the cylinder, or the empty cycle. -/
def lhRing (idx : Lemma107Idx) (i : ℕ) : Cycle :=
  if h : i < idx.s then idx.C ⟨i, h⟩ else ⟨[], []⟩

/-- **The restriction at `C_g`** for a letter with `nRays` block radial paths. The trace of `C_g` is
turned so that the restriction points of the radial paths `0`, `r - 1` and `r` come in this order
along it. -/
noncomputable def letterRingCropDet (idx : Lemma107Idx) (nRays : ℕ) : LetterRingCropDet :=
  let G := idx.S.graph; let T := idx.T; let M := T.map
  let g := idx.c + Wall.lemma106L idx.p + 1
  let Cg := lhRing idx g; let Cr0 := lhRing idx (idx.c + 1)
  let isNodeT := lcIsNodeFn M G.n; let edgeCellT := lcEdgeCellFn idx.R.cells G.m
  let chordT (k a b : ℕ) : ℕ :=
    if hk : k < idx.R.cells.length then
      if hc : k = idx.R.center then 0 else ((T.cellData ⟨k, hk⟩ hc).chord a b).1
    else 0
  let rawFin := lcFlagsFin M (traceCycleDet Cg isNodeT edgeCellT chordT)
  let sideIn := lcSideMaskDet M.toMap rawFin T.centerFlag
  let sideOut := lcSideMaskDet M.toMap rawFin T.outerFlag
  let Ω_raw := rawFin.map fun z => M.labN z.1 - 1
  let omMask := markListMask G.n Ω_raw
  let b0 := (List.range nRays).map fun k => lastIdxInMask omMask (lhRay idx k).verts
  let pt (k : ℕ) : ℕ := (lhRay idx k).verts.getD (b0.getD k 0) 0
  let L_raw := Ω_raw.rotate (Ω_raw.idxOf (pt 0))
  let Γ_dir := if L_raw.idxOf (pt (idx.r - 1)) < L_raw.idxOf (pt idx.r) then rawFin
    else M.toMap.reverseCycle rawFin
  let Γ_g_fin := alignCycleBySideDet M.toMap Γ_dir sideIn
  let Ω_g := Γ_g_fin.map fun z => M.labN z.1 - 1
  let shrunkFlags := List.ofFn fun i : Fin idx.R.cells.length => (T.shrunkFace idx.arcChoice i).1
  let labCodes := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  let vMask_g := innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_g sideIn
  let eMask_g := innerSideEdgeMask G.m idx.R.cells shrunkFlags sideIn
  let rawR0Fin := lcFlagsFin M (traceCycleDet Cr0 isNodeT edgeCellT chordT)
  let sideInR0 := lcSideMaskDet M.toMap rawR0Fin T.centerFlag
  let Ω_r0 := (alignCycleBySideDet M.toMap rawR0Fin sideInR0).map fun z => M.labN z.1 - 1
  let mCI0Old := closedInnerVertMask G.n
    (innerSideVertMask G.n idx.R.cells shrunkFlags labCodes Ω_r0 sideInR0) Cr0.verts
  let keptOut := keptFlagsBySide M.toMap sideOut
  let keptV := ascCompactList G.n vMask_g; let keptE := ascCompactList G.m eMask_g
  let vInv := ascInvTable G.n keptV; let eInv := ascInvTable G.m keptE
  { g := g, Γ_gFlags := Γ_g_fin.map Fin.val, Ω_g := Ω_g, omMask := omMask
    sideIn_g := sideIn, sideOut_g := sideOut
    vMask_g := vMask_g, eMask_g := eMask_g, mCI0Old := mCI0Old
    M_out := cropOuterMapDet M Γ_g_fin sideOut
    outer_out := keptOut.idxOf T.outerFlag
    hole_out := keptOut.idxOf (M.t2 ((alignCycleBySide M.toMap Γ_g_fin sideOut).getD 0 T.outerFlag))
    outerCells := cropOuterCellsDet idx.R.cells shrunkFlags M.toMap sideOut
    M_in := cropInnerMapDet M Γ_g_fin sideIn
    S_g := compactSocietyDet G vMask_g eMask_g Ω_g
    keptV := keptV, keptE := keptE, vInv := vInv, eInv := eInv
    innerCells := cropInnerCellsDet idx.R.cells idx.R.center shrunkFlags M.toMap sideIn vInv eInv
    b0 := b0, mCI0 := pullVertMask keptV mCI0Old }

/-- The radial path of the `X` radial path `j` of family `φ` of a handle (`letterHBlkX`). -/
def lhRayX (r : ℕ) (φ : Fin 2) (j : ℕ) : ℕ := φ.1 * r + j

/-- The radial path of the `Y` radial path `j` of family `φ` of a handle (`letterHBlkY`). -/
def lhRayY (r : ℕ) (φ : Fin 2) (j : ℕ) : ℕ := (3 + φ.1) * r - 1 - j

/-- The restriction of a handle band: the cycle restriction, and for each family the restriction
indices of its radial paths, its boundaries on `Ω_g` (in `G` and in `S_g`), and its restricted
transaction. -/
structure LetterHandleCropDet where
  ring : LetterRingCropDet
  bX0 : Fin 2 → ℕ → ℕ
  bY0 : Fin 2 → ℕ → ℕ
  X_g : Fin 2 → List ℕ
  Y_g : Fin 2 → List ℕ
  X_sub : Fin 2 → List ℕ
  Y_sub : Fin 2 → List ℕ
  P_crop : Fin 2 → Transaction

/-- **The restriction of a handle band.** The boundaries of family `φ` are read in the planar order
(`letterPlanarX`, `letterPlanarY`): `X` from radial path `0` to radial path `r - 1`, `Y` from radial
path `r - 1` to radial path `0`. The linkage path `j` of family `φ` is `L[φ r + j]`. -/
noncomputable def letterHandleCropDet (idx : Lemma107Idx) : LetterHandleCropDet :=
  let rc := letterRingCropDet idx (4 * idx.r)
  let bX0 (φ : Fin 2) (j : ℕ) : ℕ := rc.b0.getD (lhRayX idx.r φ j) 0
  let bY0 (φ : Fin 2) (j : ℕ) : ℕ := rc.b0.getD (lhRayY idx.r φ j) 0
  let ptX (φ : Fin 2) (j : ℕ) : ℕ := (lhRay idx (lhRayX idx.r φ j)).verts.getD (bX0 φ j) 0
  let ptY (φ : Fin 2) (j : ℕ) : ℕ := (lhRay idx (lhRayY idx.r φ j)).verts.getD (bY0 φ j) 0
  let banks (φ : Fin 2) := cropBanksDet rc.Ω_g (ptX φ 0) (ptX φ (idx.r - 1))
    (ptY φ (idx.r - 1)) (ptY φ 0)
  { ring := rc, bX0 := bX0, bY0 := bY0
    X_g := fun φ => (banks φ).1, Y_g := fun φ => (banks φ).2
    X_sub := fun φ => (banks φ).1.map fun v => rc.vInv.getD v 0
    Y_sub := fun φ => (banks φ).2.map fun v => rc.vInv.getD v 0
    P_crop := fun φ => ⟨(List.range idx.r).map fun j =>
      cropLinkagePathDet (bX0 φ j) (bY0 φ j) rc.vInv rc.eInv
        (idx.L.getD (lhRayX idx.r φ j) ⟨[], []⟩)⟩ }

/-! ## 2. The rectangle of one strip -/

/-- **The rectangle of one decoded strip**, for any letter. The inputs are the number `n` (the
strip has `8n` paths), the graph `G`, the inner society `Sg` with its embedding tables, the
restricted transaction of the family, the deletion mask, the strip, and its boundary `Y` in the
order of the boundary of the drawing (`st.YQ` for a planar strip). -/
noncomputable def letterStripRectDet (n : ℕ) (G : Graph) (Sg : Society) (keptV keptE : List ℕ)
    (P_crop : Transaction) (M_Z : List ℕ) (st : LetterStripPart) (YQd : List ℕ) :
    LetterCrossRectDet :=
  let Z_g : Finset ℕ := (Finset.range Sg.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
  let Zl := (ascCompactList Sg.graph.n M_Z).map fun u => keptV.getD u 0
  let origV := subOrigV Sg.graph.n (markPred st.M_V); let origE := maskOrigE Sg.graph st.M_E
  let vInv_st := ascInvTable Sg.graph.n origV; let eInv_st := ascInvTable Sg.graph.m origE
  let embV_st (u : ℕ) : ℕ := keptV.getD (origV.getD u 0) 0
  let embE_st (i : ℕ) : ℕ := keptE.getD (origE.getD i 0) 0
  let dOrig := delEdgeOrig Sg.graph Z_g
  let orientRail (P : Path) : Path :=
    let P_fix : Path := ⟨P.verts, P.edges.map fun e => dOrig.getD (delEdgeNewId Sg.graph Z_g e) 0⟩
    if P_fix.first ∈ st.XQ then P_fix else P_fix.reverse
  let rails_g := (List.range (8 * n)).map fun k => orientRail (st.Q_orig.paths.getD k ⟨[], []⟩)
  let rails_S := rails_g.map fun P =>
    ⟨P.verts.map (fun u => keptV.getD u 0), P.edges.map (fun e => keptE.getD e 0)⟩
  let selAll := rails_g.map fun P => (P_crop.paths.map Path.first).idxOf P.first
  let S_st := stripRenumberedSociety Sg.graph st.M_V st.M_E st.XQ YQd
  let r1 := rails_g.getD 1 ⟨[], []⟩; let rR := rails_g.getD (8 * n - 2) ⟨[], []⟩
  let x1 := (rails_S.getD 1 ⟨[], []⟩).first; let xR := (rails_S.getD (8 * n - 2) ⟨[], []⟩).first
  let yR := (rails_S.getD (8 * n - 2) ⟨[], []⟩).last; let y1 := (rails_S.getD 1 ⟨[], []⟩).last
  let i1 := st.XQ.idxOf r1.first; let iR := st.XQ.idxOf rR.first
  let jR := YQd.idxOf rR.last; let j1 := YQd.idxOf r1.last
  let inX := ((st.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map fun u => keptV.getD u 0
  let inY := ((YQd.drop (jR + 1)).take (j1 - jR - 1)).map fun u => keptV.getD u 0
  let fallback : LetterCrossRectDet :=
    { Zl := Zl, selAll := selAll, rails_g := rails_g, rails_S := rails_S
      M_rect := relabelNodeMap st.R_st.map fun u => keptV.getD u 0, f_rect := 0, rectCells := []
      rectVMask := []
      rectEMask := [], x1 := x1, xR := xR, yR := yR, y1 := y1, inX := inX, inR := []
      inY := inY, inL := [] }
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
        let res := lcRectPeelStage G st.R_st.cells (lcRefineFaceAs M₁.F M_tr cells_tr 0)
          M_rim ⟨M_tr.F + 2, hrim⟩ st.XQ.length i1 iR jR j1 trR trL embV_st embE_st
        { fallback with
          M_rect := res.1, f_rect := res.2.1, rectCells := res.2.2.1
          rectVMask := res.2.2.2.1, rectEMask := res.2.2.2.2.1
          inR := res.2.2.2.2.2.1, inL := res.2.2.2.2.2.2 }
      else fallback
    else fallback
  else fallback

/-- **The rectangle of family `φ` of a handle**: its strip is planar, so its boundary `Y` is read
in the order of `st.YQ`. -/
noncomputable def letterHandleRectDet (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (st : LetterHandleStripOut) (φ : Fin 2) : LetterCrossRectDet :=
  letterStripRectDet idx.n idx.S.graph cr.ring.S_g cr.ring.keptV cr.ring.keptE (cr.P_crop φ)
    st.M_Z (st.part φ) (st.part φ).YQ

/-! ## 3. The refined maps -/

/-- A map with its cells refined (`refineOrdCellsDet`), with the two faces of each cell and its
chord lookup. -/
structure LetterRefinedDet where
  M : NodeMap
  faceAs : List ℕ
  faceBs : List ℕ
  chord : ℕ → ℕ → ℕ → ℕ

/-- **Refine all cells** of `M` (none is the center). -/
def letterRefineDet (M : NodeMap) (cells : List Cell) : LetterRefinedDet :=
  let M' := refineOrdCellsDet M cells cells.length
  { M := M'
    faceAs := lcRefineFaceAs M.F M' cells cells.length
    faceBs := lcRefineFaceBs M.F M' cells cells.length
    chord := lcRefineChordFn M.F M' cells cells.length }

/-! ## 4. The chords, the prism and the level cycles -/

/-- **The far cycle of several chords** of one face, for any letter. The chords `(i₁, i₂, Φ)` are
taken in turn; for each, the cycle runs along the face from the start of the chord before it to
its end, and then back along the chord. Its far side is across the first edge of the first arc
(`FourChordFar.C`, `FourChordFar.side`; for two chords, `TwoChordFar`). -/
def lhFarCycleDet (M : NodeMap) (f : Fin M.F) (len : ℕ) (chs : List (ℕ × ℕ × List ℕ)) :
    List (Fin M.F) × Fin M.F :=
  let k := chs.length
  let prev (j : ℕ) : ℕ × ℕ × List ℕ := chs.getD ((j + k - 1) % k) (0, 0, [])
  ((List.range k).flatMap fun j =>
      let c := chs.getD j (0, 0, [])
      letterArcFlags M.toMap f (prev j).1 (letterSteps len c.2.1 (prev j).1) ++
        (lcFlagsFin M c.2.2).reverse.map M.t0,
    M.t2 (M.faceStep^[(chs.getLastD (0, 0, [])).1] f))

/-- The start of a chord. -/
def lhStart (pc : LetterCrossChordDet) : ℕ := pc.nds.getD 0 0

/-- The end of a chord. -/
def lhEnd (pc : LetterCrossChordDet) : ℕ := pc.nds.getLastD 0

/-- The inner nodes of a chord (`LetterChord.mid`). -/
def lhMid (pc : LetterCrossChordDet) : List ℕ := (pc.nds.drop 1).take (pc.Φ.length - 1)

/-- The flag of the sealing face of a piece at which it is pasted: the flag labelled `a`, read
forwards, or backwards when `rev` holds. -/
def lhGlueFlag (pc : LetterCrossChordDet) (a : ℕ) (rev : Bool) : ℕ :=
  if h : pc.bdry < pc.piece.F then
    let z := pc.piece.faceStep^[lcFindFaceRot pc.piece ⟨pc.bdry, h⟩ pc.piece.F a] ⟨pc.bdry, h⟩
    if rev then (pc.piece.t1 z).1 else z.1
  else 0

/-- The flag of the face of `z` that starts at the node `a` and goes on to the node `b`: the flag
labelled `a`, read forwards when the next node is `b`, and backwards otherwise. -/
def lcAlignFlag (M : NodeMap) (z : Fin M.F) (a b : ℕ) : ℕ :=
  let y := M.faceStep^[lcFindFaceRot M z M.F a] z
  if M.lab (M.faceStep y) = some b then y.1 else (M.t1 y).1

/-- One paste of `letterPasteRingDet`: paste the piece `P` at its flag `x` into the lift of the
flag `q` of the skeleton. -/
noncomputable def letterPasteStepDet (st : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ))
    (pc : ℕ × NodeMap × ℕ) : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  let r := lcPasteNDet st.1 pc.2.1 (st.2.1 pc.1) pc.2.2
  (r.1, r.2.1 ∘ st.2.1, st.2.2.map (fun l => r.2.1 ∘ l) ++ [r.2.2])

/-- **Paste pieces in turn into the faces of a skeleton** (`LetterRingData.build`), for any
letter. Each piece `(q, P, x)` is pasted at its flag `x` into the lift of the flag `q` of `B`.
Returns the map, the lift of the flags of `B`, and the lift of the flags of each piece. -/
noncomputable def letterPasteRingDet (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) :
    NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  pcs.foldl letterPasteStepDet (B, id, [])

/-- The cells of a source kept by a cut, with their two faces and chords moved to the pasted map
by `mp`. The cell itself is the cell of the source, as in `letterKeptCells`: no later step reads
its face. -/
def lhKeepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) : List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)) :=
  ((List.range cs.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
    (cs.getD k emptyCell, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))

/-- The level cycles, their traces and the masks of a traced sphere, for any letter: the
cycles `Ds` traced through the cells of the sphere `A` with opening face `fOpen`. -/
structure LetterLevelsDet where
  Γ : List (List ℕ)
  sideTop : List ℕ
  onCTop : List ℕ
  insideV : List (List ℕ)
  insideE : List (List ℕ)
  coreE : List (List ℕ)
  coreVTop : List ℕ
  coreETop : List ℕ

/-- **Trace the level cycles** `Ds` (`3n + 2` of them) through the cells of the sphere. -/
noncomputable def letterLevelsDet (G : Graph) (n : ℕ) (A : NodeMap) (fOpen : ℕ)
    (cells : List Cell) (faceAs : List ℕ) (chord : ℕ → ℕ → ℕ → ℕ) (Ds : List Cycle) :
    LetterLevelsDet :=
  let Γs := Ds.map fun D => traceCycleDet D (lcIsNodeFn A G.n) (lcEdgeCellFn cells G.m) chord
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : fOpen < A.F then lcSideMaskDet A.toMap (lcFlagsFin A Γ_raw) ⟨fOpen, h⟩ else []
  let sides := Γs.map mkSide
  let top := 3 * n + 1; let sideTop := sides.getD top []
  let coreEs := (List.range (3 * n + 2)).map fun i =>
    bandCoreEdgeMaskDet G.m (sides.getD i []) cells faceAs
  let onCTop := lcOnCycleMaskDet A.toMap (lcFlagsFin A (Γs.getD top []))
  { Γ := Γs, sideTop := sideTop, onCTop := onCTop
    insideV := (List.range (3 * n + 2)).map fun i =>
      bandInsideVertMaskDet G.n A (sides.getD i []) cells faceAs (Ds.getD i ⟨[], []⟩)
    insideE := (List.range (3 * n + 2)).map fun i =>
      bandInsideEdgeMaskDet G.m (sides.getD i []) cells faceAs (Ds.getD i ⟨[], []⟩)
    coreE := coreEs
    coreVTop := bandCoreVertMaskDet G.n A sideTop onCTop cells faceAs
    coreETop := coreEs.getD top [] }

/-- The selected path of path `k` of family `φ`: its index among the cut paths. -/
def lhSelDet (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) : ℕ := (rc φ).selAll.getD k 0

/-- The `X` radial path of path `k` of family `φ`. -/
def lhRadXDet (idx : Lemma107Idx) (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) : Path :=
  lhRay idx (lhRayX idx.r φ (lhSelDet rc φ k))

/-- The `Y` radial path of path `k` of family `φ`. -/
def lhRadYDet (idx : Lemma107Idx) (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) : Path :=
  lhRay idx (lhRayY idx.r φ (lhSelDet rc φ k))

/-- The restriction index of the `X` radial path of path `k` of family `φ`. -/
def lhBxDet (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) :
    ℕ :=
  cr.bX0 φ (lhSelDet rc φ k)

/-- The restriction index of the `Y` radial path of path `k` of family `φ`. -/
def lhByDet (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) :
    ℕ :=
  cr.bY0 φ (lhSelDet rc φ k)

/-- Path `k` of family `φ`, in `G`. -/
def lhRailDet (rc : Fin 2 → LetterCrossRectDet) (φ : Fin 2) (k : ℕ) : Path :=
  (rc φ).rails_S.getD k ⟨[], []⟩

/-- The cycle of level `i`: cycle `g + 1 + i`. -/
def lhRingAtDet (idx : Lemma107Idx) (cr : LetterHandleCropDet) (i : ℕ) : Cycle :=
  lhRing idx (cr.ring.g + 1 + i)

/-- The contact of a radial path with the cycle `Ci`: its last vertex on `Ci`. -/
def lhContactDet (N : ℕ) (Ci : Cycle) (rad : Path) : ℕ :=
  rad.verts.getD (lastIdxInMask (markListMask N Ci.verts) rad.verts) 0

/-- The middle of path `k` of family `φ` at the cycle `Ci`: from the contact of its `X` radial path
with `Ci` along the radial path to the path, along the path, and back along its `Y` radial path to
`Ci`. -/
def lhLevelMidDet (N : ℕ) (Ci : Cycle) (radX radY : Fin 2 → ℕ → Path) (bx by_ : Fin 2 → ℕ → ℕ)
    (rail : Fin 2 → ℕ → Path) (φ : Fin 2) (k : ℕ) : Path :=
  lcMidPath (radX φ k) (lastIdxInMask (markListMask N Ci.verts) (radX φ k).verts) (bx φ k)
    (rail φ k) (radY φ k) (lastIdxInMask (markListMask N Ci.verts) (radY φ k).verts) (by_ φ k)

/-- **The four arcs of level `i`** of a handle, for the radial paths `radX`, `radY` of the two
families and the cycle `Ci` of the level. Level `i` uses paths `a = 2 + i` and `b = 8n - 3 - i`.
Each arc runs along `Ci` between two contacts and misses the other six. -/
def lhLevelArcsDet (N n : ℕ) (radX radY : Fin 2 → ℕ → Path) (Ci : Cycle) (i : ℕ) :
    Path × Path × Path × Path :=
  let uX (φ : Fin 2) (k : ℕ) : ℕ := lhContactDet N Ci (radX φ k)
  let uY (φ : Fin 2) (k : ℕ) : ℕ := lhContactDet N Ci (radY φ k)
  let a := 2 + i; let b := 8 * n - 3 - i
  let xAa := uX 0 a; let xAb := uX 0 b; let xBa := uX 1 a; let xBb := uX 1 b
  let yAa := uY 0 a; let yAb := uY 0 b; let yBa := uY 1 a; let yBb := uY 1 b
  (lcCycleArcAvoiding Ci xAb xBa [xAa, xBb, yAa, yAb, yBa, yBb],
   lcCycleArcAvoiding Ci xBb yAb [xAa, xAb, xBa, yAa, yBa, yBb],
   lcCycleArcAvoiding Ci yAa yBb [xAa, xAb, xBa, xBb, yAb, yBa],
   lcCycleArcAvoiding Ci yBa xAa [xAb, xBa, xBb, yAa, yAb, yBb])

/-- **The level cycle of level `i`** of a handle (`LetterHandleCycles.hD_eq`): the middles of
paths `a = 2 + i` and `b = 8n - 3 - i` of both families, glued with the four arcs of
`lhLevelArcsDet`. -/
def lhLevelCycleDet (N n : ℕ) (radX radY : Fin 2 → ℕ → Path) (bx by_ : Fin 2 → ℕ → ℕ)
    (rail : Fin 2 → ℕ → Path) (Ci : Cycle) (i : ℕ) : Cycle :=
  let mid := lhLevelMidDet N Ci radX radY bx by_ rail
  let a := 2 + i; let b := 8 * n - 3 - i; let ar := lhLevelArcsDet N n radX radY Ci i
  spliceCycleDet [mid 0 a, ar.2.2.1, (mid 1 b).reverse, ar.2.1, (mid 0 b).reverse, ar.1,
    mid 1 a, ar.2.2.2]

/-- The chords, the pieces and the child sphere of a handle band. -/
structure LetterHandleSphereDet where
  Xb : Fin 2 → List ℕ
  Yb : Fin 2 → List ℕ
  Λ : Fin 2 → List ℕ
  inG1 : List ℕ
  inG2 : List ℕ
  inG3 : List ℕ
  inG4 : List ℕ
  Ωc : List ℕ
  fa : ℕ
  W1 : LetterCrossChordDet
  W2 : LetterCrossChordDet
  W3 : LetterCrossChordDet
  W4 : LetterCrossChordDet
  S1 : Fin 2 → LetterCrossChordDet
  S2 : Fin 2 → LetterCrossChordDet
  A_sph : NodeMap
  fOpen : ℕ
  fOut : ℕ
  sphCells : List Cell
  sphFaceAs : List ℕ
  sphFaceBs : List ℕ
  sphChord : ℕ → ℕ → ℕ → ℕ
  D : List Cycle
  lv : LetterLevelsDet

/-- **The prism over an octagon of a handle band**, with the labels
`LetterHandleSetup.Chords.labels`: the corners of the two rectangles on the opening, the outer
corners of the pieces on the outside, and the nodes inside the edges and the seams. The inputs are
the two rectangles, their boundaries, the four gaps of the hole and the eight chords. -/
def letterHandleSkelDet (rc : Fin 2 → LetterCrossRectDet) (Xb Yb : Fin 2 → List ℕ)
    (inG1 inG2 inG3 inG4 : List ℕ) (W1 W2 W3 W4 : LetterCrossChordDet)
    (S1 S2 : Fin 2 → LetterCrossChordDet) : NodeMap :=
  let pwA0 := (Xb 0).idxOf (lhStart W4); let pwA1 := (Xb 1).idxOf (lhStart W1)
  let pwB0 := (Xb 0).idxOf (lhEnd W1); let pwB1 := (Xb 1).idxOf (lhEnd W2)
  let qwA0 := (Yb 0).idxOf (lhEnd W3); let qwA1 := (Yb 1).idxOf (lhEnd W4)
  let qwB0 := (Yb 0).idxOf (lhStart W2); let qwB1 := (Yb 1).idxOf (lhStart W3)
  let pcA (φ : Fin 2) := (Xb φ).idxOf (lhStart (S1 φ))
  let qcA (φ : Fin 2) := (Yb φ).idxOf (lhEnd (S1 φ))
  let pcB (φ : Fin 2) := (Xb φ).idxOf (lhEnd (S2 φ))
  let qcB (φ : Fin 2) := (Yb φ).idxOf (lhStart (S2 φ))
  let b0p := max pwB0 (pcB 0); let b1p := min pwA1 (pcA 1); let b2p := max qwA1 (qcA 1)
  let b3p := min pwA0 (pcA 0); let b4p := max qwA0 (qcA 0); let b5p := min qwB1 (qcB 1)
  let b6p := max pwB1 (pcB 1); let b7p := min qwB0 (qcB 0)
  let outerB (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
    lcSlice P (bp + 1) (t + 1) ++ mid ++ lcSlice Q e bq
  let outerF (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ := (outerB P Q mid t bp e bq).reverse
  letterRing8SkelDet (rc 0).xR (rc 1).x1 (rc 1).y1 (rc 0).x1 (rc 0).y1 (rc 1).yR
    (rc 1).xR (rc 0).yR
    ((Xb 0).getD b0p 0) ((Xb 1).getD b1p 0) ((Yb 1).getD b2p 0) ((Xb 0).getD b3p 0)
    ((Yb 0).getD b4p 0) ((Yb 1).getD b5p 0) ((Xb 1).getD b6p 0) ((Yb 0).getD b7p 0)
    inG1 (rc 1).inL.reverse inG4 (rc 0).inL.reverse inG3 (rc 1).inR.reverse inG2
    (rc 0).inR.reverse
    (outerF (Xb 1) (Xb 0) (lhMid W1) pwA1 b1p pwB0 b0p)
    (outerB (Xb 1) (Yb 1) (lhMid (S1 1)) (pcA 1) b1p (qcA 1) b2p)
    (outerF (Xb 0) (Yb 1) (lhMid W4) pwA0 b3p qwA1 b2p)
    (outerB (Xb 0) (Yb 0) (lhMid (S1 0)) (pcA 0) b3p (qcA 0) b4p)
    (outerF (Yb 1) (Yb 0) (lhMid W3) qwB1 b5p qwA0 b4p)
    (outerB (Yb 1) (Xb 1) (lhMid (S2 1)) (qcB 1) b5p (pcB 1) b6p)
    (outerF (Yb 0) (Xb 1) (lhMid W2) qwB0 b7p pwB1 b6p)
    (outerB (Yb 0) (Xb 0) (lhMid (S2 0)) (qcB 0) b7p (pcB 0) b0p)
    (lcSlice (Xb 0) (b0p + 1) ((Xb 0).length - 1)).reverse (lcSlice (Xb 1) 1 b1p)
    (lcSlice (Yb 1) (b2p + 1) ((Yb 1).length - 1)).reverse (lcSlice (Xb 0) 1 b3p)
    (lcSlice (Yb 0) (b4p + 1) ((Yb 0).length - 1)).reverse (lcSlice (Yb 1) 1 b5p)
    (lcSlice (Xb 1) (b6p + 1) ((Xb 1).length - 1)).reverse (lcSlice (Yb 0) 1 b7p)

/-- The eight chords of a handle band in the order of the cycle. -/
def letterHandlePieceList (W1 W2 W3 W4 : LetterCrossChordDet)
    (S1 S2 : Fin 2 → LetterCrossChordDet) : List LetterCrossChordDet :=
  [W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0]

/-- The corners on the opening where the eight pieces of a handle band start, in the order of the
cycle. -/
def letterHandleCornersDet (rc : Fin 2 → LetterCrossRectDet) : List ℕ :=
  [(rc 0).xR, (rc 1).x1, (rc 1).y1, (rc 0).x1, (rc 0).y1, (rc 1).yR, (rc 1).xR, (rc 0).yR]

/-- The eight pastes of a handle band: piece `i` goes into the flag `2 + 4 i` of the prism, at the
flag of its sealing face labelled by its corner, read backwards for the pieces of the
rectangles. -/
noncomputable def letterHandlePastesDet (rc : Fin 2 → LetterCrossRectDet)
    (W1 W2 W3 W4 : LetterCrossChordDet) (S1 S2 : Fin 2 → LetterCrossChordDet) :
    List (ℕ × NodeMap × ℕ) :=
  (List.range 8).map fun i =>
    let pc := (letterHandlePieceList W1 W2 W3 W4 S1 S2).getD i W1
    (2 + 4 * i, pc.piece, lhGlueFlag pc ((letterHandleCornersDet rc).getD i 0) (i % 2 == 1))

/-- **The chords, the prism over an octagon and the level cycles of a handle band.** The labels
of the prism are `LetterHandleSetup.Chords.labels`; the pieces, in the order of the cycle, are
`W1, S1 B, W4, S1 A, W3, S2 B, W2, S2 A`. Level `i` glues eight parts
(`LetterHandleCycles.hD_eq`). -/
noncomputable def letterHandleSphereDet (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet) :
    LetterHandleSphereDet :=
  let G := idx.S.graph; let n := idx.n
  let Xb (φ : Fin 2) : List ℕ := [(rc φ).x1] ++ (rc φ).inX ++ [(rc φ).xR]
  let Yb (φ : Fin 2) : List ℕ := [(rc φ).yR] ++ (rc φ).inY ++ [(rc φ).y1]
  let Λ (φ : Fin 2) : List ℕ := Xb φ ++ (rc φ).inR ++ Yb φ ++ (rc φ).inL
  let shift := cr.ring.Ω_g.idxOf (rc 0).x1
  let Ωc := cr.ring.Ω_g.rotate shift
  let pXB := Ωc.idxOf (rc 1).x1; let pYA := Ωc.idxOf (rc 0).yR; let pYB := Ωc.idxOf (rc 1).yR
  let inG1 := lcSlice Ωc (Xb 0).length pXB
  let inG2 := lcSlice Ωc (pXB + (Xb 1).length) pYA
  let inG3 := lcSlice Ωc (pYA + (Yb 0).length) pYB
  let inG4 := Ωc.drop (pYB + (Yb 1).length)
  let fa := if h : cr.ring.hole_out < rfA.M.F then
    (rfA.M.faceStep^[shift] ⟨cr.ring.hole_out, h⟩).1 else 0
  -- radial paths, contacts and arcs
  let radX := lhRadXDet idx rc; let radY := lhRadYDet idx rc
  let fX (φ : Fin 2) (k : ℕ) : ℕ := bandCutDet (radX φ k) cr.ring.omMask
  let fY (φ : Fin 2) (k : ℕ) : ℕ := bandCutDet (radY φ k) cr.ring.omMask
  let ringAt := lhRingAtDet idx cr
  let ax (i : ℕ) (φ : Fin 2) (k : ℕ) : ℕ :=
    lastIdxInMask (markListMask G.n (ringAt i).verts) (radX φ k).verts
  let ay (i : ℕ) (φ : Fin 2) (k : ℕ) : ℕ :=
    lastIdxInMask (markListMask G.n (ringAt i).verts) (radY φ k).verts
  let arcs (i : ℕ) : Path × Path × Path × Path := lhLevelArcsDet G.n n radX radY (ringAt i) i
  -- the chords of the extra level
  let ex := 3 * n + 2; let aS := 2 + ex; let bS := 8 * n - 3 - ex
  let arcX := arcs ex
  let legX (φ : Fin 2) (k : ℕ) : Path := (radX φ k).subpath (ax ex φ k) (fX φ k)
  let legY (φ : Fin 2) (k : ℕ) : Path := (radY φ k).subpath (ay ex φ k) (fY φ k)
  let pathW1 := ((legX 1 aS).reverse.append arcX.1.reverse).append (legX 0 bS)
  let pathW2 := ((legY 0 bS).reverse.append arcX.2.1.reverse).append (legX 1 bS)
  let pathW3 := ((legY 1 bS).reverse.append arcX.2.2.1.reverse).append (legY 0 aS)
  let pathW4 := ((legX 0 aS).reverse.append arcX.2.2.2.reverse).append (legY 1 aS)
  let trA (P : Path) := tracePathDet P (lcIsNodeFn rfA.M G.n) (lcEdgeCellFn cr.ring.outerCells G.m)
    rfA.chord
  let trR (φ : Fin 2) (P : Path) := tracePathDet P (lcIsNodeFn (rfR φ).M G.n)
    (lcEdgeCellFn (rc φ).rectCells G.m) (rfR φ).chord
  let pieceA (P : Path) := let t := trA P; lcBuildChordPiece rfA.M fa Ωc t.1 t.2
  let pieceR (φ : Fin 2) (P : Path) :=
    let t := trR φ P; lcBuildChordPiece (rfR φ).M (rc φ).f_rect (Λ φ) t.1 t.2
  let W1 := pieceA pathW1; let W2 := pieceA pathW2; let W3 := pieceA pathW3
  let W4 := pieceA pathW4
  let S1 (φ : Fin 2) := pieceR φ (lhRailDet rc φ aS)
  let S2 (φ : Fin 2) := pieceR φ (lhRailDet rc φ bS).reverse
  -- the eight pastes into the prism
  let pieces := letterHandlePieceList W1 W2 W3 W4 S1 S2
  let pst := letterPasteRingDet (letterHandleSkelDet rc Xb Yb inG1 inG2 inG3 inG4 W1 W2 W3 W4 S1 S2)
    (letterHandlePastesDet rc W1 W2 W3 W4 S1 S2)
  let A_sph := pst.1; let liftP (i : ℕ) : ℕ → ℕ := pst.2.2.getD i id
  let srcA := (cr.ring.outerCells, rfA.faceAs, rfA.faceBs, rfA.chord)
  let srcR (φ : Fin 2) := ((rc φ).rectCells, (rfR φ).faceAs, (rfR φ).faceBs, (rfR φ).chord)
  let srcs := [srcA, srcR 1, srcA, srcR 0, srcA, srcR 1, srcA, srcR 0]
  let pieceRecs := (List.range 8).flatMap fun i =>
    let s := srcs.getD i srcA; let pc := pieces.getD i W1
    lhKeepFrom s.1 s.2.1 s.2.2.1 pc.side (fun z => liftP i (pc.otn.getD z 0)) s.2.2.2
  let sphCells := pieceRecs.map fun r => r.1
  let sphFaceAs := pieceRecs.map fun r => r.2.1
  let sphFaceBs := pieceRecs.map fun r => r.2.2.1
  let sphChord (k a b : ℕ) : ℕ := (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b
  let fOpen := pst.2.1 0
  -- the level cycles
  let Ds := (List.range (3 * n + 2)).map fun i =>
    lhLevelCycleDet G.n n radX radY (lhBxDet cr rc) (lhByDet cr rc) (lhRailDet rc) (ringAt i) i
  { Xb := Xb, Yb := Yb, Λ := Λ, inG1 := inG1, inG2 := inG2, inG3 := inG3, inG4 := inG4
    Ωc := Ωc, fa := fa, W1 := W1, W2 := W2, W3 := W3, W4 := W4, S1 := S1, S2 := S2
    A_sph := A_sph, fOpen := fOpen, fOut := pst.2.1 32
    sphCells := sphCells, sphFaceAs := sphFaceAs, sphFaceBs := sphFaceBs, sphChord := sphChord
    D := Ds, lv := letterLevelsDet G n A_sph fOpen sphCells sphFaceAs sphChord Ds }

/-! ## 5. The host on the torus -/

/-- The torus host of a handle band, with its vortex cell at `0`. -/
structure LetterHandleHostDet where
  H : Rendition
  holeIdx : Fin H.cells.length

/-- A host with map `M`, outer face `outer`, vortex cell `hole` at `0` and the other cells
`rest`. -/
def lhHostRend (M : NodeMap) (outer : ℕ) (hole : Cell) (rest : List Cell) : LetterHandleHostDet :=
  { H := ⟨M, outer, hole :: rest, 0⟩, holeIdx := ⟨0, Nat.succ_pos _⟩ }

/-- The cells of a source on the far side of a cut, moved to the host by `mp`. -/
def lhFarCells (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) : List Cell :=
  ((List.range cs.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell; let fA := fAs.getD k 0; let fB := fBs.getD k 0
      Cell.mk c.ports c.verts c.edges (mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0))

/-- **The host of a handle band** (`HandleHost.buildHandleHostMap`): the handle skeleton with
corners and lists of `LetterHandleHostGeom`, and the far side of the annulus (four chords), the
middles of the two rectangles (two chords each) and the near side of the top trace, pasted at
its faces `0`, `2`, `10` and `32`. -/
noncomputable def letterHandleHostDet (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet)
    (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet) (sp : LetterHandleSphereDet) :
    LetterHandleHostDet :=
  let top := sp.lv.Γ.length - 1
  let XbA := sp.Xb 0; let XbB := sp.Xb 1; let YbA := sp.Yb 0; let YbB := sp.Yb 1
  let inXA := (rc 0).inX; let inXB := (rc 1).inX; let inYA := (rc 0).inY; let inYB := (rc 1).inY
  let SA1 := sp.S1 0; let SA2 := sp.S2 0; let SB1 := sp.S1 1; let SB2 := sp.S2 1
  let iXA0 := max (inXA.idxOf (lhStart sp.W4)) (inXA.idxOf (lhStart SA1))
  let iXA1 := min (inXA.idxOf (lhEnd sp.W1)) (inXA.idxOf (lhEnd SA2))
  let iXB0 := max (inXB.idxOf (lhStart sp.W1)) (inXB.idxOf (lhStart SB1))
  let iXB1 := min (inXB.idxOf (lhEnd sp.W2)) (inXB.idxOf (lhEnd SB2))
  let iYA0 := max (inYA.idxOf (lhStart sp.W2)) (inYA.idxOf (lhStart SA2))
  let iYA1 := min (inYA.idxOf (lhEnd sp.W3)) (inYA.idxOf (lhEnd SA1))
  let iYB0 := max (inYB.idxOf (lhStart sp.W3)) (inYB.idxOf (lhStart SB2))
  let iYB1 := min (inYB.idxOf (lhEnd sp.W4)) (inYB.idxOf (lhEnd SB1))
  let c0 := inXA.getD iXA0 0; let c1 := inXA.getD iXA1 0
  let c2 := inXB.getD iXB0 0; let c3 := inXB.getD iXB1 0
  let c4 := inYA.getD iYA0 0; let c5 := inYA.getD iYA1 0
  let c6 := inYB.getD iYB0 0; let c7 := inYB.getD iYB1 0
  let inner (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop (i + 1)).take (j - i - 1)
  let side (P : List ℕ) (u : ℕ) (pc : LetterCrossChordDet) (Q : List ℕ) (v : ℕ) : List ℕ :=
    (letterSeg P u (lhEnd pc) ++ pc.nds.reverse.dropLast ++ letterSeg Q (lhStart pc) v).tail
  let B_host := handleBandSkelDet c0 c1 c2 c3 c4 c5 c6 c7
    (inner inXA iXA0 iXA1) (side XbA c1 sp.W1 XbB c2)
    (inner inXB iXB0 iXB1) (side XbB c3 sp.W2 YbA c4)
    (inner inYA iYA0 iYA1) (side YbA c5 sp.W3 YbB c6)
    (inner inYB iYB0 iYB1) (side YbB c7 sp.W4 XbA c0)
    (side XbA c1 SA2 YbA c4) (side YbA c5 SA1 XbA c0)
    (side XbB c3 SB2 YbB c6) (side YbB c7 SB1 XbB c2)
  let chd (pc : LetterCrossChordDet) : ℕ × ℕ × List ℕ := (pc.i1, pc.i2, pc.Φ)
  let farA_pl :=
    if hfa : sp.fa < rfA.M.F then
      let tc := lhFarCycleDet rfA.M ⟨sp.fa, hfa⟩ sp.Ωc.length
        [chd sp.W1, chd sp.W2, chd sp.W3, chd sp.W4]
      lcPeelDet rfA.M tc.1 tc.2
    else (rfA.M, [], [], 0)
  let farR_pl (φ : Fin 2) :=
    if hfr : (rc φ).f_rect < (rfR φ).M.F then
      let tc := lhFarCycleDet (rfR φ).M ⟨(rc φ).f_rect, hfr⟩ (sp.Λ φ).length
        [chd (sp.S2 φ), chd (sp.S1 φ)]
      lcPeelDet (rfR φ).M tc.1 tc.2
    else ((rfR φ).M, [], [], 0)
  let near_pl :=
    if hft : sp.fOut < sp.A_sph.F then
      lcPeelDet sp.A_sph (lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])) ⟨sp.fOut, hft⟩
    else (sp.A_sph, [], [], 0)
  let rot (pl : NodeMap × List ℕ × List ℕ × ℕ) (k : ℕ) : ℕ :=
    if h : pl.2.2.2 < pl.1.F then (pl.1.faceStep^[k] ⟨pl.2.2.2, h⟩).1 else 0
  let xA := rot farA_pl (letterSeg XbA (lhStart sp.W4) c0).length
  let xRA := rot (farR_pl 0) (letterSeg XbA (lhStart SA1) c0).length
  let xRB := rot (farR_pl 1) (letterSeg XbB (lhStart SB1) c2).length
  let fOut_near := near_pl.2.2.1.getD sp.fOut 0
  let xN := if h : fOut_near < near_pl.1.F then
    lcAlignFlag near_pl.1 ⟨fOut_near, h⟩ c1 ((side XbA c1 SA2 YbA c4 ++ [c4]).headD 0) else 0
  let pst := letterPasteRingDet B_host
    [(0, farA_pl.1, xA), (2, (farR_pl 0).1, xRA), (10, (farR_pl 1).1, xRB), (32, near_pl.1, xN)]
  let liftP (i : ℕ) : ℕ → ℕ := pst.2.2.getD i id
  let topNodes := (lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])).map fun z => sp.A_sph.labN z.1 - 1
  let holeCell : Cell := ⟨topNodes, topNodes, [], liftP 3 near_pl.2.2.2⟩
  let nearCells := ((List.range sp.sphCells.length).filter fun k =>
    decide (near_pl.2.1.getD (sp.sphFaceAs.getD k 0) 0 = 1)).map fun k =>
      let c := sp.sphCells.getD k emptyCell
      Cell.mk c.ports c.verts c.edges (liftP 3 (near_pl.2.2.1.getD (sp.sphFaceAs.getD k 0) 0))
  let farACells := lhFarCells cr.ring.outerCells rfA.faceAs rfA.faceBs farA_pl.2.1 farA_pl.2.2.1
    (liftP 0)
  let farRCells (φ : Fin 2) := lhFarCells (rc φ).rectCells (rfR φ).faceAs (rfR φ).faceBs
    (farR_pl φ).2.1 (farR_pl φ).2.2.1 (liftP (1 + φ.1))
  lhHostRend pst.1 (liftP 0 (farA_pl.2.2.1.getD cr.ring.outer_out 0)) holeCell
    (nearCells ++ farACells ++ farRCells 0 ++ farRCells 1)

/-! ## 6. The outputs and the child cylinder -/

/-- **The words of the child cylinder**, for any letter (`cylParts` on `l107ChildSociety`,
`l107ChildRend` and `l107ChildTracedMap` at `m = 0`): as `lcEncodeChildCylDet`, with the level
cycles `Ds` and the core edge masks `coreE` of the sphere as inputs. -/
noncomputable def letterChildCylDet (G : Graph) (Ds : List Cycle) (coreE : List (List ℕ))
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
  let C_c := (List.range s_c).map fun i => pullCycle vInv eInv (Ds.getD i ⟨[], []⟩)
  let ctrEMask := markListMask G.m ctrE
  let innerMasks := (List.range s_c).map fun i =>
    let cEi := coreE.getD i []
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

/-- The outputs of a handle band: the outstanding masks, the opening, the gap indices, the
child peel and the child cylinder words. -/
structure LetterHandleOutDet where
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

/-- **The outputs of a handle band.** The opening reads `LetterHandleSetup.openPorts`. -/
noncomputable def letterHandleOutDet (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet) : LetterHandleOutDet :=
  let G := idx.S.graph; let top := 3 * idx.n + 1
  let portsFull := [(rc 0).xR] ++ sp.inG1 ++ [(rc 1).x1] ++ (rc 1).inL.reverse ++ [(rc 1).y1] ++
    sp.inG4 ++ [(rc 0).x1] ++ (rc 0).inL.reverse ++ [(rc 0).y1] ++ sp.inG3 ++ [(rc 1).yR] ++
    (rc 1).inR.reverse ++ [(rc 1).xR] ++ sp.inG2 ++ [(rc 0).yR] ++ (rc 0).inR.reverse
  let portsMask := markListMask G.n portsFull; let z1Mask := markListMask G.n (rc 0).Zl
  let rectVMask := orMasks G.n (rc 0).rectVMask (rc 1).rectVMask
  let rectEMask := orMasks G.m (rc 0).rectEMask (rc 1).rectEMask
  let voutMask := bandVoutMaskDet G.n cr.ring.vMask_g z1Mask rectVMask portsMask
  let eoutMask := bandEoutMaskDet G cr.ring.eMask_g z1Mask rectEMask
  let holeVMask := orMasks G.n sp.lv.coreVTop voutMask
  let holeEMask := orMasks G.m sp.lv.coreETop eoutMask
  let Γ_top_fin := lcFlagsFin sp.A_sph (sp.lv.Γ.getD top [])
  let topNodeMask := markListMask G.n (Γ_top_fin.map fun z => sp.A_sph.labN z.1 - 1)
  let topDMask := markListMask G.n (sp.D.getD top ⟨[], []⟩).verts
  let cuts := (List.range idx.n).map fun k =>
    if h : k < idx.n then bandCutDet (idx.P (idx.gap ⟨k, h⟩)) portsMask else 0
  let joins := (List.range idx.n).map fun k =>
    if h : k < idx.n then
      bandJoinDet (idx.P (idx.gap ⟨k, h⟩)) (cuts.getD k 0) topDMask topNodeMask
    else 0
  let peelC := if h : sp.fOpen < sp.A_sph.F then lcPeelDet sp.A_sph Γ_top_fin ⟨sp.fOpen, h⟩
    else (sp.A_sph, [], [], 0)
  let M_c := peelC.1; let sideC := peelC.2.1; let otnC := peelC.2.2.1
  let Ω_c := (alignCycleBySideDet sp.A_sph.toMap Γ_top_fin sideC).map fun z =>
    sp.A_sph.labN z.1 - 1
  let vList := ascCompactList G.n holeVMask; let eList := ascCompactList G.m holeEMask
  let keptIdxs := (List.range sp.sphCells.length).filter fun k =>
    decide (sideC.getD (sp.sphFaceAs.getD k 0) 0 = 1 ∧
      otnC.getD (sp.sphFaceAs.getD k 0) 0 < M_c.F)
  let ordCells := keptIdxs.map fun k =>
    let c := sp.sphCells.getD k emptyCell
    Cell.mk c.ports c.verts c.edges (otnC.getD (sp.sphFaceAs.getD k 0) 0)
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
  let cyl' := letterChildCylDet G sp.D sp.lv.coreE vList eList Ω_c portsFull
    (ascCompactList G.n voutMask) (ascCompactList G.m eoutMask)
    M_c peelC.2.2.2 (otnC.getD sp.fOpen 0) ordCells
    (keptIdxs.map fun k => otnC.getD (sp.sphFaceAs.getD k 0) 0)
    (keptIdxs.map fun k => otnC.getD (sp.sphFaceBs.getD k 0) 0)
    (fun j a b => otnC.getD (sp.sphChord (keptIdxs.getD j 0) a b) 0)
    isInt hord_f_lt (3 * idx.n) P_c
  { opening := portsFull, voutMask := voutMask, eoutMask := eoutMask
    holeVMask := holeVMask, holeEMask := holeEMask
    cut := cuts, join := joins, sel := bandSelDet (rc 0).selAll idx.n, M_c := M_c, Ω_c := Ω_c
    cyl' := cyl' }

/-- **The deterministic pipeline of a handle band** (`letterHandleDet`): the six stages in turn,
and the input of P7's `"bandLetterBuild"`. -/
noncomputable def letterHandleDet (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    BandLetterBuildInput :=
  let cr := letterHandleCropDet idx
  let rc := letterHandleRectDet idx cr st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let hs := letterHandleHostDet cr rc rfA rfR sp
  let out := letterHandleOutDet idx cr rc sp
  let Γ_top := lcFlagsFin sp.A_sph (sp.lv.Γ.getD (3 * idx.n + 1) [])
  let split : SplitChildInput :=
    if hF : sp.fOpen < sp.A_sph.F then
      ⟨sp.A_sph, Γ_top, ⟨sp.fOpen, hF⟩, 0, idx.S.graph, out.holeVMask, out.holeEMask, out.Ω_c⟩
    else
      ⟨idx.T.map, [], idx.T.outerFlag, 0, idx.S.graph, out.holeVMask, out.holeEMask, out.Ω_c⟩
  ⟨split, ⟨hs.H, hs.holeIdx, ascCompactList idx.S.graph.n out.holeVMask,
    ascCompactList idx.S.graph.m out.holeEMask⟩, (rc 0).Zl, out.cyl'⟩

end

end MinorDecomp
