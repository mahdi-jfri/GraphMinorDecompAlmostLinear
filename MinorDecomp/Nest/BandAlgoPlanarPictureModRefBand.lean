/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBand
import MinorDecomp.Wram.LinkAuto
public import MinorDecomp.Nest.BandAlgoPlanarPictureModGlue
public import MinorDecomp.Nest.BandAlgoPasteMain
public import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (c) Sub-Module for the Planar Picture Program (`lpRunRefBandMod`)

Packages all 26 Stage (c) (`lpRunRefBand`, refined planar band surface) procedures into a
deterministic linkable `Module String` with pairwise distinct names
and no randomness (`lpRunRefBandMod_noRand`), and verifies (`lpRunRefBandMod_meets`) that in every
placement of `lpRunRefBandMod`, `lpGlueMod`, `lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`,
`bandLayersMod`, `bandRectMod`, `bandPasteMod`, and `bandLetterBuildMod`, `"lpRunRefBand"` meets
`lpRunRefBandSpec w` in linear time `lpRunRefBandCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (c) (`lpRunRefBand`) of the planar Lemma 10.7
picture program. Reuses `lpGlueMod`, `lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`,
`bandLayersMod`, `bandRectMod`, `bandPasteMod`, and `bandLetterBuildMod`. -/
def lpRunRefBandMod : Module String :=
  ⟨[("lpRunRefBandAddOff", fun _ => lpRunRefBandAddOff),
    ("lpRunRefBandRemapChords", fun idx => lpRunRefBandRemapChords (idx "lpRemapChordRow")),
    ("lpRunRefBandInitBase", fun _ => lpRunRefBandInitBase),
    ("lpRunRefBandConcatCsr", fun idx => lpRunRefBandConcatCsr
      (idx "bl.copyOff") (idx "lpRunRefBandAddOff")),
    ("lpRunRefBandSurfMeta", fun idx => lpRunRefBandSurfMeta
      (idx "bl.copyOff") (idx "lcMapSliceOff") (idx "lpRunRefBandRemapChords")),
    ("lpRunRefBandWriteDesc", fun _ => lpRunRefBandWriteDesc),
    ("lpRunRefBandSkelGaps", fun idx => lpRunRefBandSkelGaps
      (idx "bc.findIdx") (idx "bc.rotateCopy") (idx "bl.copyOff") (idx "lcWalkFace")),
    ("lpRunRefBandSkelBuild", fun idx => lpRunRefBandSkelBuild
      (idx "bl.copyOff") (idx "lpRunRefBandInitBase") (idx "bandBuildSkel")),
    ("lpRunRefBandSkel", fun idx => lpRunRefBandSkel
      (idx "lpRunRefBandSkelGaps") (idx "lpRunRefBandSkelBuild")),
    ("lpRunRefBandPasteFirst", fun idx => lpRunRefBandPasteFirst
      (idx "bp.emitMap") (idx "lb.simplePaste")),
    ("lpRunRefBandPasteSecond", fun idx => lpRunRefBandPasteSecond
      (idx "lb.simplePaste") (idx "lcUnpackMap") (idx "lcMapSliceOff")
      (idx "lpRunRefBandAddOff")),
    ("lpRunRefBandPaste", fun idx => lpRunRefBandPaste
      (idx "lpRunRefBandPasteFirst") (idx "lpRunRefBandPasteSecond")),
    ("lpRunRefBandRefAnn", fun idx => lpRunRefBandRefAnn (idx "bandRefineMap")),
    ("lpRunRefBandRefRect", fun idx => lpRunRefBandRefRect (idx "bandRefineMap")),
    ("lpRunRefBandCallSkel", fun idx => lpRunRefBandCallSkel (idx "lpRunRefBandSkel")),
    ("lpRunRefBandCallPaste", fun idx => lpRunRefBandCallPaste (idx "lpRunRefBandPaste")),
    ("lpRunRefBandFinishCsr", fun idx => lpRunRefBandFinishCsr (idx "lpRunRefBandConcatCsr")),
    ("lpRunRefBandFinishMeta", fun idx => lpRunRefBandFinishMeta (idx "lpRunRefBandSurfMeta")),
    ("lpRunRefBandA1", fun idx => lpRunRefBandA1
      (idx "lpRunRefBandRefAnn") (idx "lpRunRefBandRefRect")),
    ("lpRunRefBandA2a", fun idx => lpRunRefBandA2a (idx "lpRunRefBandCallSkel")),
    ("lpRunRefBandA2b", fun idx => lpRunRefBandA2b (idx "lpRunRefBandCallPaste")),
    ("lpRunRefBandA", fun idx => lpRunRefBandA
      (idx "lpRunRefBandA1") (idx "lpRunRefBandA2a") (idx "lpRunRefBandA2b")),
    ("lpRunRefBandB1", fun idx => lpRunRefBandB1
      (idx "lpRunRefBandWriteDesc") (idx "lpRunRefBandFinishCsr")),
    ("lpRunRefBandB2", fun idx => lpRunRefBandB2 (idx "lpRunRefBandFinishMeta")),
    ("lpRunRefBandB", fun idx => lpRunRefBandB
      (idx "lpRunRefBandB1") (idx "lpRunRefBandB2")),
    ("lpRunRefBand", fun idx => lpRunRefBand
      (idx "lpRunRefBandA") (idx "lpRunRefBandB"))]⟩

/-- Procedure names of `lpRunRefBandMod`. -/
def lpRunRefBandModNames : List String :=
  ["lpRunRefBandAddOff", "lpRunRefBandRemapChords", "lpRunRefBandInitBase",
   "lpRunRefBandConcatCsr", "lpRunRefBandSurfMeta", "lpRunRefBandWriteDesc",
   "lpRunRefBandSkelGaps", "lpRunRefBandSkelBuild", "lpRunRefBandSkel",
   "lpRunRefBandPasteFirst", "lpRunRefBandPasteSecond", "lpRunRefBandPaste",
   "lpRunRefBandRefAnn", "lpRunRefBandRefRect", "lpRunRefBandCallSkel",
   "lpRunRefBandCallPaste", "lpRunRefBandFinishCsr", "lpRunRefBandFinishMeta",
   "lpRunRefBandA1", "lpRunRefBandA2a", "lpRunRefBandA2b", "lpRunRefBandA",
   "lpRunRefBandB1", "lpRunRefBandB2", "lpRunRefBandB", "lpRunRefBand"]

end

public theorem lpRunRefBandMod_noRand : lpRunRefBandMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem lpRefBand_simplePaste_meets {w : ℕ} {p : Program} {idx : String → ℕ}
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

/-- **Verification of `lpRunRefBandMod`:** in every placement of `lpRunRefBandMod`, `lpGlueMod`,
`lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`, `bandLayersMod`, `bandRectMod`, `bandPasteMod`,
and `bandLetterBuildMod`, `"lpRunRefBand"` meets `lpRunRefBandSpec w` in linear time
`lpRunRefBandCost`. -/
public theorem lpRunRefBandMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunRefBandMod.Placed p idx)
    (hGP : lpGlueMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx)
    (hBP : bandPasteMod.Placed p idx)
    (hLB : bandLetterBuildMod.Placed p idx) :
    Meets w p (idx "lpRunRefBand") ((lpRunRefBandSpec w).withCost fun x _ =>
      lpRunRefBandCost x.1 x.2) := by
  by_cases hw1 : 1 < 2 ^ w
  · have hCopy := layerCopyOff_meets (w := w)
      (get_proc hBL "bl.copyOff")
    have hFind := cropFindIdx_meets hw1
      (get_proc hBC "bc.findIdx")
    have hRot := cropRotateCopy_meets hw1
      (get_proc hBC "bc.rotateCopy")
    have hWalk := lcGlueChordsMod_walkFace_meets (w := w) hGC
    have hUnpack := lcGlueBaseMod_unpackMap_meets (w := w) hGB
    have hMapOff := lcGlueBaseMod_mapSliceOff_meets (w := w) hGB
    have hRefMap := lcGlueBaseMod_bandRefineMap_meets (w := w) hGB hBL hBR
    have hSkelMain := bandPasteMod_skel_meets (w := w) hBP
    have hEmitMap : Meets w p (idx "bp.emitMap")
        ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50) :=
      (bandEmitEncodedMap_meets (w := w)
        (get_proc hBP "bp.emitMap")).withCost_mono
        fun _ _ => by wr_omega
    have hSP := lpRefBand_simplePaste_meets (w := w) hLB
    have hAddOff := lpRunRefBandAddOff_meets (w := w)
      (get_proc hpl "lpRunRefBandAddOff")
    have hRemapCh := lpRunRefBandRemapChords_meets
      (get_proc hpl "lpRunRefBandRemapChords")
      (lpGlueMod_remapChordRow_meets (w := w) hGP hGB hBL)
    have hInitBase := lpRunRefBandInitBase_meets (w := w)
      (get_proc hpl "lpRunRefBandInitBase")
    have hConcatCsr := lpRunRefBandConcatCsr_meets
      (get_proc hpl "lpRunRefBandConcatCsr") hCopy hAddOff
    have hSurfMeta := lpRunRefBandSurfMeta_meets
      (get_proc hpl "lpRunRefBandSurfMeta")
      hCopy hMapOff hRemapCh
    have hWriteDesc := lpRunRefBandWriteDesc_meets (w := w)
      (get_proc hpl "lpRunRefBandWriteDesc")
    have hSkelGaps := lpRunRefBandSkelGaps_meets
      (get_proc hpl "lpRunRefBandSkelGaps")
      hFind hRot hCopy hWalk
    have hSkelBuild := lpRunRefBandSkelBuild_meets
      (get_proc hpl "lpRunRefBandSkelBuild")
      hCopy hInitBase hSkelMain
    have hSkel := lpRunRefBandSkel_meets
      (get_proc hpl "lpRunRefBandSkel")
      hSkelGaps hSkelBuild
    have hPaste1 := lpRunRefBandPasteFirst_meets
      (get_proc hpl "lpRunRefBandPasteFirst")
      hEmitMap hSP
    have hPaste2 := lpRunRefBandPasteSecond_meets
      (get_proc hpl "lpRunRefBandPasteSecond")
      hSP hUnpack hMapOff hAddOff
    have hPaste := lpRunRefBandPaste_meets
      (get_proc hpl "lpRunRefBandPaste")
      hPaste1 hPaste2
    have hRefAnn := lpRunRefBandRefAnn_meets
      (get_proc hpl "lpRunRefBandRefAnn") hRefMap
    have hRefRect := lpRunRefBandRefRect_meets
      (get_proc hpl "lpRunRefBandRefRect") hRefMap
    have hCallSkel := lpRunRefBandCallSkel_meets
      (get_proc hpl "lpRunRefBandCallSkel") hSkel
    have hCallPaste := lpRunRefBandCallPaste_meets
      (get_proc hpl "lpRunRefBandCallPaste") hPaste
    have hFinCsr := lpRunRefBandFinishCsr_meets
      (get_proc hpl "lpRunRefBandFinishCsr") hConcatCsr
    have hFinMeta := lpRunRefBandFinishMeta_meets
      (get_proc hpl "lpRunRefBandFinishMeta") hSurfMeta
    have hA1 := lpRunRefBandA1_meets
      (get_proc hpl "lpRunRefBandA1") hRefAnn hRefRect
    have hA2a := lpRunRefBandA2a_meets
      (get_proc hpl "lpRunRefBandA2a") hCallSkel
    have hA2b := lpRunRefBandA2b_meets
      (get_proc hpl "lpRunRefBandA2b") hCallPaste
    have hA := lpRunRefBandA_meets
      (get_proc hpl "lpRunRefBandA") hA1 hA2a hA2b
    have hB1 := lpRunRefBandB1_meets
      (get_proc hpl "lpRunRefBandB1") hWriteDesc hFinCsr
    have hB2 := lpRunRefBandB2_meets
      (get_proc hpl "lpRunRefBandB2") hFinMeta
    have hB := lpRunRefBandB_meets
      (get_proc hpl "lpRunRefBandB") hB1 hB2
    exact lpRunRefBand_meets
      (get_proc hpl "lpRunRefBand") hA hB
  · refine ⟨_, get_proc hpl "lpRunRefBand", fun x args => ?_⟩
    have hSp : 1 < lpRunRefBandSpace x.1 x.2 := by
      unfold lpRunRefBandSpace lpRunRefBandSpaceAt
      exact Nat.lt_of_lt_of_le (by wr_omega : 1 < 28)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hbot : ((lpRunRefBandSpec w).withCost fun x _ =>
        lpRunRefBandCost x.1 x.2).pre x args ≤ ⊥ := by
      simp only [Spec.withCost, lpRunRefBandSpec, Assn.iSup_mul]
      refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, _, _, hhp⟩ => (hw1 (by wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * ((lpRunRefBandSpec w).withCost fun x _ =>
            lpRunRefBandCost x.1 x.2).pre x args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end MinorDecomp
