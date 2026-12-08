/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleMod
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesTop
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordBanks
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordBanksOne
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordOmega
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordCopyRail1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesEight
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesPair
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesOne
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordTrace
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPeel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordSkel
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWArc1
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWArcs4
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWCutsPos
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordJoin1W
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordJoin4W
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsW
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeedsProof
import MinorDecomp.Nest.BandAlgoGlueStrip
import MinorDecomp.Nest.BandAlgoGluePiece
import MinorDecomp.Nest.BandAlgoGlueHostPrims
import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoRectMain
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueStripRect
import MinorDecomp.Nest.BandAlgoLetterRunSphereCells
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelPrepRays
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelPrepRails
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelStep
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevels
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePackSrcs
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePackLvlIn
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereWriteDesc
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSkelA
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSkelB
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePack
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelA
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelB
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelC
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelD
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
import MinorDecomp.Nest.BandAlgoCropMain
import MinorDecomp.Nest.BandAlgoCropProcs
import MinorDecomp.Nest.BandAlgoLayersMain
import MinorDecomp.Nest.BandAlgoPasteMain
import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import MinorDecomp.Nest.BandAlgoGlueChordsArc
import MinorDecomp.Surface.PasteScan
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sub-Module of the Handle Letter Program (`lhRunSphereSubMod`)

Packages every procedure below the top entry `lhRunSphere` of Stage (d) of the handle Lemma 87
program (`Nest/BandAlgoLetterHandleRunSphereSpecs.lean` and
`Nest/BandAlgoLetterHandleRunSphereLevelSpecs.lean`) that is not already provided by a fixed
module of `bandLetterHandleMod` (`Nest/BandAlgoLetterHandleMod.lean`).

- `lhRunSphereSubMod` holds 55 Stage (d) sub-procedures and helpers:
  - Skeleton & paste (6): `lhRunWriteRing8Base`, `lhRunSphereSkelA`, `lhRunPackSphTrack`,
    `lhRunPasteRing`, `lhRunSphereSkelB`, `lhRunSphereSkelPaste`.
  - Unpack (2): `lhRunLabEncToTab`, `lhRunSphereUnpack`.
  - Source packing & cell collection (5): `lhRunSphPackSrcs`, `lhRunSphCellsInit`,
    `lhRunSphereCellsOne`, `lhRunSphCellsFinish`, `lhRunSphereCells`.
  - Level-input packing & level loop (20): `lhRunSphPackLvlIn`, `lhRunTxOffs`,
    `lhRunCopyEncPart`, `lhRunSphPrepRays`, `lhRunCopyTxPath`, `lhRunSphPrepRails`,
    `lhRunHasAny6`, `lhRunCycleArc6`, `lhRunMidPath`, `lhRunSphContacts`, `lhRunSphFourArcs`,
    `lhRunSphOneMid`, `lhRunSphFourMids`, `lhRunSphPackSegs`, `lhRunSpliceSeg`, `lhRunSplice8`,
    `lhRunSphOneCycle`, `lhRunSphTraceAndMask`, `lhRunSphLevelStep`, `lhRunSphereLevels`.
  - Descriptor writer (1): `lhRunSphereWriteDesc`.
  - Chord pieces (21): `lhRunSphChordBanksOne`, `lhRunSphChordOmega`, `lhRunSphChordBanks`,
    `lhRunSphChordCopyRail1`, `lhRunSphChordCopyRails`, `lhRunSphTraceChord`,
    `lhRunSphPeelEmitChord`, `lhRunChordOne`, `lhRunChordPair`, `lhRunChordEight`, the six
    procedures of the four paths `W` (`lhRunSphChordPathsWArc1`, `lhRunSphChordPathsWArcs4`,
    `lhRunSphChordPathsWCutsPos`, `lhRunSphChordJoin1W`, `lhRunSphChordJoin4W`,
    `lhRunSphChordPathsW`), `lhRunBuildChordPieces`, and the four procedures of
    `lhRunSphChordSkelMod`.
- The 28 external callees (`bandBuildSkel`, `lcCopyRevSlice`, `bp.pcPeriod`, `lb.simplePaste`,
  `lb.remapFlags`, `lcUnpackMap`, `lcNodeMask`, `lcPieceCells`, `lcEdgeCellTab`,
  `bc.readPartMeta`, `bc.findIdx`, `lcCopyModFwd`, `lcCopyModBwd`, `lcSetSlice`, `bc.lastInMask`,
  `bandTraceCycle`, `bandSideMasks`, `lhBuildBankLambda`, `lhBuildOmegaGaps`, `lcTxPathOff`,
  `bandTraceRail`, `lcChordCycle`, `lcPeelCycle`, `lhGlueFlagProc`, `bp.emitMap`,
  `lhRing8Lists`, `bandCut`, `lcChordPathJoin`) live in the fixed modules of
  `bandLetterHandleMod` and are referenced by name through `idxBase`.
- `lhRunSphereSubMod_meets_ext`: in every placement of
  `lhRunSphereSubMod` agreeing on its external callees with a placement of `bandLetterHandleMod`,
  all eight top-level sub-procedures called by `lhRunSphere` (`lhRunBuildChordPieces`,
  `lhRunSphereSkelPaste`, `lhRunSphereUnpack`, `lhRunSphPackSrcs`, `lhRunSphereCells`,
  `lhRunSphPackLvlIn`, `lhRunSphereLevels`, `lhRunSphereWriteDesc`) meet their published
  specifications and explicit linear costs (`LhRunSphereSubCallsMeets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Module Definition and Name Lists -/

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (d) of the handle Lemma 87 program, containing all
55 sub-procedures and helpers below the top entry `lhRunSphere` that are not already in
`bandLetterHandleMod`. -/
def lhRunSphereSubMod : Module String :=
  ⟨[("lhRunWriteRing8Base", fun _ => lhRunWriteRing8Base),
    ("lhRunSphereSkelA", fun idx => lhRunSphereSkelA
      (idx "lhRunWriteRing8Base") (idx "bandBuildSkel")),
    ("lhRunPackSphTrack", fun idx => lhRunPackSphTrack (idx "lcCopyRevSlice")),
    ("lhRunPasteRing", fun idx => lhRunPasteRing
      (idx "bp.pcPeriod") (idx "lb.simplePaste") (idx "lb.remapFlags")),
    ("lhRunSphereSkelB", fun idx => lhRunSphereSkelB
      (idx "lhRunPackSphTrack") (idx "lhRunPasteRing")),
    ("lhRunSphereSkelPaste", fun idx => lhRunSphereSkelPaste
      (idx "lhRunSphereSkelA") (idx "lhRunSphereSkelB")),
    ("lhRunLabEncToTab", fun _ => lhRunLabEncToTab),
    ("lhRunSphereUnpack", fun idx => lhRunSphereUnpack
      (idx "lcUnpackMap") (idx "lhRunLabEncToTab") (idx "lcNodeMask")),
    ("lhRunSphPackSrcs", fun _ => lhRunSphPackSrcs),
    ("lhRunSphCellsInit", fun _ => lhRunSphCellsInit),
    ("lhRunSphereCellsOne", fun idx => lhRunSphereCellsOne (idx "lcPieceCells")),
    ("lhRunSphCellsFinish", fun idx => lhRunSphCellsFinish (idx "lcEdgeCellTab")),
    ("letterSphCells", fun idx => letterSphCells
      (idx "lhRunSphCellsInit") (idx "lhRunSphereCellsOne") (idx "lhRunSphCellsFinish")),
    ("lhRunSphereCells", fun idx => lhRunSphereCells (idx "letterSphCells")),
    ("lhRunSphPackLvlIn", fun _ => lhRunSphPackLvlIn),
    ("lhRunTxOffs", fun _ => lhRunTxOffs),
    ("lhRunCopyEncPart", fun idx => lhRunCopyEncPart
      (idx "bc.readPartMeta") (idx "lcCopyRevSlice")),
    ("lhRunSphPrepRays", fun idx => lhRunSphPrepRays (idx "lhRunCopyEncPart")),
    ("lhRunCopyTxPath", fun idx => lhRunCopyTxPath (idx "lcCopyRevSlice")),
    ("lhRunSphPrepRails", fun idx => lhRunSphPrepRails (idx "lhRunCopyTxPath")),
    ("lhRunHasAny6", fun _ => lhRunHasAny6),
    ("lhRunCycleArc6", fun idx => lhRunCycleArc6
      (idx "bc.findIdx") (idx "lcCopyModFwd") (idx "lcCopyModBwd") (idx "lhRunHasAny6")),
    ("lhRunMidPath", fun idx => lhRunMidPath (idx "lcCopyRevSlice")),
    ("lhRunSphContacts", fun idx => lhRunSphContacts
      (idx "lcSetSlice") (idx "bc.lastInMask")),
    ("lhRunSphFourArcs", fun idx => lhRunSphFourArcs (idx "lhRunCycleArc6")),
    ("lhRunSphOneMid", fun idx => lhRunSphOneMid (idx "lhRunMidPath")),
    ("lhRunSphFourMids", fun idx => lhRunSphFourMids (idx "lhRunSphOneMid")),
    ("lhRunSphPackSegs", fun _ => lhRunSphPackSegs),
    ("lhRunSpliceSeg", fun idx => lhRunSpliceSeg (idx "lcCopyRevSlice")),
    ("lhRunSplice8", fun idx => lhRunSplice8 (idx "lhRunSpliceSeg")),
    ("lhRunSphOneCycle", fun idx => lhRunSphOneCycle
      (idx "lhRunSphContacts") (idx "lhRunSphFourArcs") (idx "lhRunSphFourMids")
      (idx "lhRunSphPackSegs") (idx "lhRunSplice8")),
    ("lhRunSphTraceAndMask", fun idx => lhRunSphTraceAndMask
      (idx "bandTraceCycle") (idx "bandSideMasks")),
    ("lhRunSphLevelStep", fun idx => lhRunSphLevelStep
      (idx "lhRunSphPrepRays") (idx "lhRunSphPrepRails")
      (idx "lhRunSphOneCycle") (idx "lhRunSphTraceAndMask")),
    ("lhRunSphereLevels", fun idx => lhRunSphereLevels
      (idx "lhRunTxOffs") (idx "lhRunSphLevelStep") (idx "lcCopyRevSlice")),
    ("lhRunSphereWriteDesc", fun _ => lhRunSphereWriteDesc),
    ("lhRunSphChordBanksOne", fun idx => lhRunSphChordBanksOne (idx "lhBuildBankLambda")),
    ("lhRunSphChordOmega", fun idx => lhRunSphChordOmega (idx "lhBuildOmegaGaps")),
    ("lhRunSphChordBanks", fun idx => lhRunSphChordBanks
      (idx "lhRunSphChordBanksOne") (idx "lhRunSphChordOmega")),
    ("lhRunSphChordCopyRail1", fun idx => lhRunSphChordCopyRail1
      (idx "lcTxPathOff") (idx "lcCopyRevSlice")),
    ("lhRunSphChordCopyRails", fun idx => lhRunSphChordCopyRails
      (idx "lhRunSphChordCopyRail1")),
    ("lhRunSphTraceChord", fun idx => lhRunSphTraceChord
      (idx "bandTraceRail") (idx "bc.findIdx") (idx "lcChordCycle")),
    ("lhRunSphPeelEmitChord", fun idx => lhRunSphPeelEmitChord
      (idx "lcPeelCycle") (idx "lhGlueFlagProc") (idx "bp.emitMap")),
    ("lhRunChordOne", fun idx => lhRunChordOne
      (idx "lhRunSphTraceChord") (idx "lhRunSphPeelEmitChord")),
    ("lhRunChordPair", fun idx => lhRunChordPair (idx "lhRunChordOne")),
    ("lhRunChordEight", fun idx => lhRunChordEight (idx "lhRunChordPair")),
    ("lhRunSphChordPathsWArc1", fun idx => lhRunSphChordPathsWArc1
      (idx "lcCopyModFwd") (idx "lcCopyModBwd")),
    ("lhRunSphChordPathsWArcs4", fun idx => lhRunSphChordPathsWArcs4
      (idx "lhRunSphChordPathsWArc1")),
    ("lhRunSphChordPathsWCutsPos", fun idx => lhRunSphChordPathsWCutsPos (idx "bandCut")),
    ("lhRunSphChordJoin1W", fun idx => lhRunSphChordJoin1W (idx "lcChordPathJoin")),
    ("lhRunSphChordJoin4W", fun idx => lhRunSphChordJoin4W (idx "lhRunSphChordJoin1W")),
    ("lhRunSphChordPathsW", fun idx => lhRunSphChordPathsW
      (idx "lhRunSphPrepRays") (idx "lhRunSphContacts") (idx "lhRunSphChordPathsWCutsPos")
      (idx "lhRunSphChordPathsWArcs4") (idx "lhRunSphChordJoin4W")),
    ("lhRunBuildChordPieces", fun idx => lhRunBuildChordPieces
      (idx "lhRunSphChordBanks") (idx "lhRunSphChordPathsW") (idx "lhRunSphChordCopyRails")
      (idx "lhRunChordEight") (idx "lhRunSphChordSkel"))] ++ lhRunSphChordSkelMod.procs⟩

/-- Procedure names of `lhRunSphereSubMod`. -/
def lhRunSphereSubModNames : List String :=
  ["lhRunWriteRing8Base", "lhRunSphereSkelA", "lhRunPackSphTrack", "lhRunPasteRing",
   "lhRunSphereSkelB", "lhRunSphereSkelPaste",
   "lhRunLabEncToTab", "lhRunSphereUnpack",
   "lhRunSphPackSrcs",
   "lhRunSphCellsInit", "lhRunSphereCellsOne", "lhRunSphCellsFinish", "letterSphCells",
   "lhRunSphereCells",
   "lhRunSphPackLvlIn",
   "lhRunTxOffs", "lhRunCopyEncPart", "lhRunSphPrepRays", "lhRunCopyTxPath",
   "lhRunSphPrepRails", "lhRunHasAny6", "lhRunCycleArc6", "lhRunMidPath",
   "lhRunSphContacts", "lhRunSphFourArcs", "lhRunSphOneMid", "lhRunSphFourMids",
   "lhRunSphPackSegs", "lhRunSpliceSeg", "lhRunSplice8", "lhRunSphOneCycle",
   "lhRunSphTraceAndMask", "lhRunSphLevelStep", "lhRunSphereLevels",
   "lhRunSphereWriteDesc",
   "lhRunSphChordBanksOne", "lhRunSphChordOmega", "lhRunSphChordBanks", "lhRunSphChordCopyRail1",
   "lhRunSphChordCopyRails", "lhRunSphTraceChord", "lhRunSphPeelEmitChord", "lhRunChordOne",
   "lhRunChordPair", "lhRunChordEight",
   "lhRunSphChordPathsWArc1", "lhRunSphChordPathsWArcs4", "lhRunSphChordPathsWCutsPos",
   "lhRunSphChordJoin1W", "lhRunSphChordJoin4W", "lhRunSphChordPathsW",
   "lhRunBuildChordPieces",
   "lhRunSphChordSkelPackBanks", "lhRunSphChordSkelPackChords", "lhRunSphChordSkelShift",
   "lhRunSphChordSkel"]

/-- External procedure names in `bandLetterHandleMod` called by procedures in
`lhRunSphereSubMod`. -/
def lhRunSphereSubModExtNames : List String :=
  ["bandBuildSkel", "lcCopyRevSlice", "bp.pcPeriod", "lb.simplePaste", "lb.remapFlags",
   "lcUnpackMap", "lcNodeMask", "lcPieceCells", "lcEdgeCellTab",
   "bc.readPartMeta", "bc.findIdx", "lcCopyModFwd", "lcCopyModBwd",
   "lcSetSlice", "bc.lastInMask", "bandTraceCycle", "bandSideMasks",
   "lhBuildBankLambda", "lhBuildOmegaGaps", "lcTxPathOff", "bandTraceRail", "lcChordCycle",
   "lcPeelCycle", "lhGlueFlagProc", "bp.emitMap", "lhRing8Lists", "bandCut", "lcChordPathJoin"]

/-- Bundled verification of the eight Stage (d) sub-procedures called by the top entry
`lhRunSphere`. -/
structure LhRunSphereSubCallsMeets (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  buildChordPieces : Meets w p (idx "lhRunBuildChordPieces")
    ((lhRunBuildChordPiecesSpec w).withCost fun x _ => lhRunBuildChordPiecesCost x.idx x.st)
  skelPaste : Meets w p (idx "lhRunSphereSkelPaste")
    ((lhRunSphereSkelPasteSpec w).withCost fun x _ => lhRunSphSkelCost x)
  unpack : Meets w p (idx "lhRunSphereUnpack")
    ((lhRunSphereUnpackSpec w).withCost fun x _ => lhRunSphUnpackCost x.M.F)
  packSrcs : Meets w p (idx "lhRunSphPackSrcs")
    ((lhRunSphPackSrcsSpec w).withCost fun _ _ => lhRunSphPackSrcsCost)
  cells : Meets w p (idx "lhRunSphereCells")
    ((lhRunSphereCellsSpec w).withCost fun x _ => lhRunSphCellsCost x)
  packLvlIn : Meets w p (idx "lhRunSphPackLvlIn")
    ((lhRunSphPackLvlInSpec w).withCost fun _ _ => lhRunSphPackLvlInCost)
  levels : Meets w p (idx "lhRunSphereLevels")
    ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x)
  writeDesc : Meets w p (idx "lhRunSphereWriteDesc")
    ((lhRunSphereWriteDescSpec w).withCost fun _ _ => lhRunSphWriteDescCost)

end

/-! ## 2. Private Callee Helpers -/

private theorem meets_of_eq {α : Type*} {w : ℕ} {p : Program} {i j : ℕ} {S : Spec α}
    (he : i = j) (h : Meets w p j S) : Meets w p i S :=
  he ▸ h

/-- `"lb.simplePaste"` meets its spec in every placement of `bandLetterBuildMod`. -/
private theorem lhRunSphereSubMod_simplePaste_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hLB : bandLetterBuildMod.Placed p idx) :
    Meets w p (idx "lb.simplePaste")
      ((lbSimplePasteSpec w).withCost fun x _ => lbSimplePasteCost x.M₁.F x.M₂.F) := by
  have hMark := pcMark_meets (w := w)
    (get_proc hLB "lb.pcMark")
  have hRank := pcRank_meets (w := w)
    (get_proc hLB "lb.pcRank")
  have hEA := pcEmitA_meets (w := w)
    (get_proc hLB "lb.pcEmitA")
  have hET := pcEmitT2_meets (w := w)
    (get_proc hLB "lb.pcEmitT2")
  have hEL := pcEmitL_meets (w := w)
    (get_proc hLB "lb.pcEmitL")
  have hEM := pcEmitMap_meets (w := w)
    (get_proc hLB "lb.pcEmitMap") hEA hET hEL
  exact lbSimplePaste_meets (w := w)
    (get_proc hLB "lb.simplePaste")
    (hMark.withCost_mono fun _ _ => by wr_omega) hRank hEM

/-- For `2 ^ w ≤ 2`, the precondition of `lhRunSphereLevelsSpec` (`pLvlIn + 33 < 2 ^ w`) never
holds. -/
private theorem lhRunSphereLevels_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x) := by
  refine ⟨body, hproc, fun u args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lhRunSphereLevelsSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun pLvlIn => iSup_le fun hp => iSup_le fun pLvlOut => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, hPre⟩
  have hpLvlIn := hPre.hpLvlIn
  wr_omega

attribute [local simp] lhRunSphChordSkelMod

/-- The module of the skeleton of the chord pieces is placed whenever the sub-module is. -/
private theorem lhRunSphereSubMod_skel_placed {p : Program} {idx : String → ℕ}
    (hpl : lhRunSphereSubMod.Placed p idx) : lhRunSphChordSkelMod.Placed p idx :=
  fun n b hq => hpl n b (List.mem_append_right _ hq)

/-- For `2 ^ w ≤ 2`, the precondition of `lhRunBuildChordPiecesSpec` (`128 < 2 ^ w`) never
holds. -/
private theorem lhRunBuildChordPieces_meets_of_small {w : ℕ} {p : Program} {fn : ℕ} {body : Stmt}
    (hw2 : ¬ 2 < 2 ^ w) (hproc : p.procs[fn]? = some body) :
    Meets w p fn ((lhRunBuildChordPiecesSpec w).withCost fun x _ =>
      lhRunBuildChordPiecesCost x.idx x.st) := by
  refine ⟨body, hproc, fun u args => ?_⟩
  refine Tri.mono_pre Tri.of_bot fun ρ => ?_
  dsimp only [Spec.withCost, lhRunBuildChordPiecesSpec]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  refine iSup_le fun hp => iSup_le fun pMeta => ?_
  simp only [mul_assoc]
  rw [mul_left_comm (⌜ρ = argRegs args⌝ : Assn), Assn.pure_mul_le]
  rintro ⟨-, hPre⟩
  have hw := hPre.2.2.2.2.2.2.2.2.2.2
  wr_omega

/-! ## 3. Main Verification Theorems (`lhRunSphereSubMod_meets_ext`) -/

/-- **Verification of all eight Stage (d) sub-procedures from external-callee agreement.**
Whenever `lhRunSphereSubMod` is placed at `idx`, `bandLetterHandleMod` is placed at `idxBase`,
and `idx` agrees with `idxBase` on the 28 external callees in `lhRunSphereSubModExtNames`, all
eight top-level sub-procedures called by `lhRunSphere` meet their published specifications and
explicit linear costs.

Each procedure of the sub-module is proved from its own `_meets` theorem, bottom up, with the
external callees transported from `idxBase` to `idx`. Items 1 (`lhRunBuildChordPieces`) and 7
(`lhRunSphereLevels`) need `2 < 2 ^ w`, and so do some of their callees, so one case split serves
both. If `2 ^ w ≤ 2`, the preconditions of both items are false. -/
public theorem lhRunSphereSubMod_meets_ext {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hpl : lhRunSphereSubMod.Placed p idx)
    (hbase : bandLetterHandleMod.Placed p idxBase)
    (hA : ∀ s ∈ lhRunSphereSubModExtNames, idx s = idxBase s) :
    LhRunSphereSubCallsMeets w p idx := by
  -- Fixed sub-modules of `bandLetterHandleMod` placed at `idxBase`.
  have hGB := bandLetterHandleMod_sub_placed hbase (m := lcGlueBaseMod) (by mem_step)
  have hGC := bandLetterHandleMod_sub_placed hbase (m := lcGlueChordsMod) (by mem_step)
  have hBC := bandLetterHandleMod_sub_placed hbase (m := bandCropMod) (by mem_step)
  have hBL := bandLetterHandleMod_sub_placed hbase (m := bandLayersMod) (by mem_step)
  have hBP := bandLetterHandleMod_sub_placed hbase (m := bandPasteMod) (by mem_step)
  have hLB := bandLetterHandleMod_sub_placed hbase (m := bandLetterBuildMod) (by mem_step)
  have hGlue := bandLetterHandleMod_sub_placed hbase (m := lhGlueMod) (by mem_step)
  have hGH := bandLetterHandleMod_sub_placed hbase (m := lcGlueHostMod) (by mem_step)
  have hGSR := bandLetterHandleMod_sub_placed hbase (m := lcGlueStripRectMod)
    (by mem_step)
  have hBR := bandLetterHandleMod_sub_placed hbase (m := bandRectMod) (by mem_step)
  -- External callees needing no lower bound on `2 ^ w`, transported to `idx`.
  have hSkelB := meets_of_eq (hA "bandBuildSkel" (by decide))
    (bandPasteMod_skel_meets (w := w) hBP)
  have hCR := meets_of_eq (hA "lcCopyRevSlice" (by decide))
    (lcGlueChordsMod_copyRevSlice_meets (w := w) hGC)
  have hPer := meets_of_eq (hA "bp.pcPeriod" (by decide))
    (pcPeriod_meets (w := w) (get_proc hBP "bp.pcPeriod"))
  have hSP := meets_of_eq (hA "lb.simplePaste" (by decide))
    (lhRunSphereSubMod_simplePaste_meets (w := w) hLB)
  have hRemap := meets_of_eq (hA "lb.remapFlags" (by decide))
    (lbRemapFlags_meets (w := w)
      (get_proc hLB "lb.remapFlags"))
  have hUM := meets_of_eq (hA "lcUnpackMap" (by decide))
    (lcGlueBaseMod_unpackMap_meets (w := w) hGB)
  have hNM := meets_of_eq (hA "lcNodeMask" (by decide))
    (lcGlueBaseMod_nodeMask_meets (w := w) hGB)
  have hPC := meets_of_eq (hA "lcPieceCells" (by decide))
    (lcGlueChordsMod_pieceCells_meets (w := w) hGC hGB hBL)
  have hEC := meets_of_eq (hA "lcEdgeCellTab" (by decide))
    (lcGlueBaseMod_edgeCellTab_meets (w := w) hGB)
  have hRM := meets_of_eq (hA "bc.readPartMeta" (by decide))
    (cropReadPartMeta_meets (w := w)
      (get_proc hBC "bc.readPartMeta"))
  have hCF := meets_of_eq (hA "lcCopyModFwd" (by decide))
    (lcCopyModFwd_meets (w := w)
      (get_proc hGC "lcCopyModFwd"))
  have hCB := meets_of_eq (hA "lcCopyModBwd" (by decide))
    (lcCopyModBwd_meets (w := w)
      (get_proc hGC "lcCopyModBwd"))
  have hSS := meets_of_eq (hA "lcSetSlice" (by decide))
    (lcGlueBaseMod_setSlice_meets (w := w) hGB)
  have hTCyc := meets_of_eq (hA "bandTraceCycle" (by decide))
    (bandLayersMod_traceCycle_meets (w := w) hBL)
  have hCut := meets_of_eq (hA "bandCut" (by decide)) (bandLayersMod_cut_meets (w := w) hBL)
  have hJoin := meets_of_eq (hA "lcChordPathJoin" (by decide))
    (lcChordPathJoin_meets (get_proc hGC "lcChordPathJoin")
      (lcGlueChordsMod_copyRevSlice_meets (w := w) hGC))
  -- 2. `lhRunSphereSkelPaste`
  have hRing8 := lhRunWriteRing8Base_meets (w := w)
    (get_proc hpl "lhRunWriteRing8Base")
  have hSkelA := lhRunSphereSkelA_meets
    (get_proc hpl "lhRunSphereSkelA")
    hRing8 hSkelB
  have hPackTrack := lhRunPackSphTrack_meets
    (get_proc hpl "lhRunPackSphTrack") hCR
  have hPasteRing := lhRunPasteRing_meets
    (get_proc hpl "lhRunPasteRing")
    hPer hSP hRemap
  have hSkelBOut := lhRunSphereSkelB_meets
    (get_proc hpl "lhRunSphereSkelB")
    hPackTrack hPasteRing
  have hSkelPaste := lhRunSphereSkelPaste_meets
    (get_proc hpl "lhRunSphereSkelPaste")
    hSkelA hSkelBOut
  -- 3. `lhRunSphereUnpack`
  have hLabTab := lhRunLabEncToTab_meets (w := w)
    (get_proc hpl "lhRunLabEncToTab")
  have hUnpack := lhRunSphereUnpack_meets
    (get_proc hpl "lhRunSphereUnpack")
    hUM hLabTab hNM
  -- 4. `lhRunSphPackSrcs`
  have hPackSrcs := lhRunSphPackSrcs_meets (w := w)
    (get_proc hpl "lhRunSphPackSrcs")
  -- 5. `lhRunSphereCells` (via unified `letterSphCells`)
  have hCellsInit := lhRunSphCellsInit_meets (w := w)
    (get_proc hpl "lhRunSphCellsInit")
  have hCellsOne := lhRunSphereCellsOne_meets
    (get_proc hpl "lhRunSphereCellsOne") hPC
  have hCellsFin := lhRunSphCellsFinish_meets
    (get_proc hpl "lhRunSphCellsFinish") hEC
  have hLetterCells := letterSphCells_meets
    (get_proc hpl "letterSphCells")
    hCellsInit hCellsOne hCellsFin
  have hCells := lhRunSphereCells_meets
    (get_proc hpl "lhRunSphereCells")
    hLetterCells
  -- 6. `lhRunSphPackLvlIn`
  have hPackLvlIn := lhRunSphPackLvlIn_meets (w := w)
    (get_proc hpl "lhRunSphPackLvlIn")
  -- 8. `lhRunSphereWriteDesc`
  have hWriteDesc := lhRunSphereWriteDesc_meets (w := w)
    (get_proc hpl "lhRunSphereWriteDesc")
  -- Helpers of items 1 and 7 needing no lower bound on `2 ^ w`.
  have hCopyPart := lhRunCopyEncPart_meets
    (get_proc hpl "lhRunCopyEncPart") hRM hCR
  have hPrepRays := lhRunSphPrepRays_meets
    (get_proc hpl "lhRunSphPrepRays") hCopyPart
  -- 1 and 7. `lhRunBuildChordPieces` and `lhRunSphereLevels`, by one case split on `2 < 2 ^ w`.
  have hBuildP := get_proc hpl "lhRunBuildChordPieces"
  have hLevelsP := get_proc hpl "lhRunSphereLevels"
  obtain ⟨hBuildChords, hLevels⟩ :
      Meets w p (idx "lhRunBuildChordPieces")
        ((lhRunBuildChordPiecesSpec w).withCost fun x _ =>
          lhRunBuildChordPiecesCost x.idx x.st) ∧
      Meets w p (idx "lhRunSphereLevels")
        ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x) := by
    by_cases hw2 : 2 < 2 ^ w
    · have hw1 : 1 < 2 ^ w := by wr_omega
      -- Callees of both items that need `1 < 2 ^ w`.
      have hFi := meets_of_eq (hA "bc.findIdx" (by decide))
        (cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx"))
      have hLM := meets_of_eq (hA "bc.lastInMask" (by decide))
        (cropLastInMask_meets hw1 (get_proc hBC "bc.lastInMask"))
      have hContacts := lhRunSphContacts_meets
        (get_proc hpl "lhRunSphContacts") hSS hLM
      -- 1. `lhRunBuildChordPieces`: external callees.
      have hBankLam := meets_of_eq (hA "lhBuildBankLambda" (by decide))
        (lhGlueMod_buildBankLambda_meets (w := w) hGlue hBL)
      have hOmGaps := meets_of_eq (hA "lhBuildOmegaGaps" (by decide))
        (lhGlueMod_buildOmegaGaps_meets hw1 hGlue hGH hBC hBL)
      have hTxOff := meets_of_eq (hA "lcTxPathOff" (by decide))
        (lcTxPathOff_meets (w := w)
          (get_proc hGSR "lcTxPathOff"))
      have hTRail := meets_of_eq (hA "bandTraceRail" (by decide))
        (bandRectMod_trace_meets (w := w) hBR)
      have hCC := meets_of_eq (hA "lcChordCycle" (by decide))
        (lcChordCycle_meets (w := w)
          (get_proc hGC "lcChordCycle"))
      have hPeel := meets_of_eq (hA "lcPeelCycle" (by decide))
        (lcGlueChordsMod_peelCycle_meets hw2 hGC hBC)
      have hGF := meets_of_eq (hA "lhGlueFlagProc" (by decide))
        (lhGlueFlagProc_meets (get_proc hGlue "lhGlueFlagProc")
          (lcFindFaceRotProc_meets (w := w)
            (get_proc hGH "lcFindFaceRotProc"))
          (lcFaceStepPow_meets (w := w)
            (get_proc hGH "lcFaceStepPow")))
      have hEmit := meets_of_eq (hA "bp.emitMap" (by decide))
        (bandEmitEncodedMap_meets (w := w)
          (get_proc hBP "bp.emitMap"))
      -- 1. `lhRunBuildChordPieces`: the boundaries and the paths.
      have hBanksOne := lhRunSphChordBanksOne_meets
        (get_proc hpl "lhRunSphChordBanksOne") hBankLam
      have hOmega := lhRunSphChordOmega_meets
        (get_proc hpl "lhRunSphChordOmega") hOmGaps
      have hBanks := lhRunSphChordBanks_meets
        (get_proc hpl "lhRunSphChordBanks") hBanksOne hOmega
      have hRail1 := lhRunSphChordCopyRail1_meets
        (get_proc hpl "lhRunSphChordCopyRail1") hTxOff hCR
      have hRails := lhRunSphChordCopyRails_meets
        (get_proc hpl "lhRunSphChordCopyRails") hRail1
      -- 1. `lhRunBuildChordPieces`: the four paths `W`.
      have hArc1 := lhRunSphChordPathsWArc1_meets
        (get_proc hpl "lhRunSphChordPathsWArc1") hCF hCB
      have hArcs4 := lhRunSphChordPathsWArcs4_meets
        (get_proc hpl "lhRunSphChordPathsWArcs4") hArc1
      have hCutsPos := lhRunSphChordPathsWCutsPos_meets
        (get_proc hpl "lhRunSphChordPathsWCutsPos") hCut
      have hJoin1 := lhRunSphChordJoin1W_meets
        (get_proc hpl "lhRunSphChordJoin1W") hJoin
      have hJoin4 := lhRunSphChordJoin4W_meets
        (get_proc hpl "lhRunSphChordJoin4W") hJoin1
      have hPathsW := lhRunSphChordPathsW_meets
        (get_proc hpl "lhRunSphChordPathsW")
        hPrepRays hContacts hCutsPos hArcs4 hJoin4
      -- 1. `lhRunBuildChordPieces`: the eight chords and the skeleton.
      have hTrace := lhRunSphTraceChord_meets
        (get_proc hpl "lhRunSphTraceChord") hTRail hFi hCC
      have hPE := lhRunSphPeelEmitChord_meets
        (get_proc hpl "lhRunSphPeelEmitChord")
        hPeel hGF hEmit
      have hOne := lhRunChordOne_meets
        (get_proc hpl "lhRunChordOne") hTrace hPE
      have hPair := lhRunChordPair_meets
        (get_proc hpl "lhRunChordPair") hOne
      have hEight := lhRunChordEight_meets
        (get_proc hpl "lhRunChordEight") hPair
      have hSkel := lhRunSphChordSkelMod_meets (w := w) (lhRunSphereSubMod_skel_placed hpl) hbase
        (hA "lhRing8Lists" (by decide))
      -- 7. `lhRunSphereLevels`
      have hTxOffs := lhRunTxOffs_meets (w := w)
        (get_proc hpl "lhRunTxOffs")
      have hCopyTx := lhRunCopyTxPath_meets
        (get_proc hpl "lhRunCopyTxPath") hCR
      have hPrepRails := lhRunSphPrepRails_meets
        (get_proc hpl "lhRunSphPrepRails") hCopyTx
      have hHasAny6 := lhRunHasAny6_meets (w := w)
        (get_proc hpl "lhRunHasAny6")
      have hMidPath := lhRunMidPath_meets
        (get_proc hpl "lhRunMidPath") hCR
      have hOneMid := lhRunSphOneMid_meets
        (get_proc hpl "lhRunSphOneMid") hMidPath
      have hFourMids := lhRunSphFourMids_meets
        (get_proc hpl "lhRunSphFourMids") hOneMid
      have hPackSegs := lhRunSphPackSegs_meets (w := w)
        (get_proc hpl "lhRunSphPackSegs")
      have hSpliceSeg := lhRunSpliceSeg_meets
        (get_proc hpl "lhRunSpliceSeg") hCR
      have hSplice8 := lhRunSplice8_meets
        (get_proc hpl "lhRunSplice8") hSpliceSeg
      have hSM := meets_of_eq (hA "bandSideMasks" (by decide))
        (bandLayersMod_sideMasks_meets hw2 hBL)
      have hArc6 := lhRunCycleArc6_meets
        (get_proc hpl "lhRunCycleArc6")
        hFi hCF hCB hHasAny6
      have hFourArcs := lhRunSphFourArcs_meets
        (get_proc hpl "lhRunSphFourArcs") hArc6
      have hOneCycle := lhRunSphOneCycle_meets
        (get_proc hpl "lhRunSphOneCycle")
        hContacts hFourArcs hFourMids hPackSegs hSplice8
      have hTraceMask := lhRunSphTraceAndMask_meets
        (get_proc hpl "lhRunSphTraceAndMask")
        hTCyc hSM
      have hLevelStep := lhRunSphLevelStep_meets
        (get_proc hpl "lhRunSphLevelStep")
        hPrepRays hPrepRails hOneCycle hTraceMask
      exact ⟨lhRunBuildChordPieces_meets lhRunChordPiecesNeedsOfPre_holds hBuildP hBanks
          hPathsW hRails hEight hSkel,
        lhRunSphereLevels_meets hLevelsP hTxOffs hLevelStep hCR⟩
    · exact ⟨lhRunBuildChordPieces_meets_of_small hw2 hBuildP,
        lhRunSphereLevels_meets_of_small hw2 hLevelsP⟩
  exact ⟨hBuildChords, hSkelPaste, hUnpack, hPackSrcs, hCells, hPackLvlIn, hLevels, hWriteDesc⟩

end MinorDecomp
