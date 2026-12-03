/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBand
public import MinorDecomp.Nest.BandAlgoPlanarPictureModGlue
public import MinorDecomp.Nest.BandAlgoPasteMain
public import MinorDecomp.Nest.BandAlgoLetterBuildMain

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
    (hLB.get (n := "lb.pcMark") (by simp [bandLetterBuildMod]; rfl))
  have hRank := pcRank_meets (w := w)
    (hLB.get (n := "lb.pcRank") (by simp [bandLetterBuildMod]; rfl))
  have hEA := pcEmitA_meets (w := w)
    (hLB.get (n := "lb.pcEmitA") (by simp [bandLetterBuildMod]; rfl))
  have hET := pcEmitT2_meets (w := w)
    (hLB.get (n := "lb.pcEmitT2") (by simp [bandLetterBuildMod]; rfl))
  have hEL := pcEmitL_meets (w := w)
    (hLB.get (n := "lb.pcEmitL") (by simp [bandLetterBuildMod]; rfl))
  have hEM := pcEmitMap_meets (w := w)
    (hLB.get (n := "lb.pcEmitMap") (by simp [bandLetterBuildMod]; rfl)) hEA hET hEL
  exact lbSimplePaste_meets (w := w)
    (hLB.get (n := "lb.simplePaste") (by simp [bandLetterBuildMod]; rfl))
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
      (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
    have hFind := cropFindIdx_meets hw1
      (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
    have hRot := cropRotateCopy_meets hw1
      (hBC.get (n := "bc.rotateCopy") (by simp [bandCropMod]; rfl))
    have hWalk := lcGlueChordsMod_walkFace_meets (w := w) hGC
    have hUnpack := lcGlueBaseMod_unpackMap_meets (w := w) hGB
    have hMapOff := lcGlueBaseMod_mapSliceOff_meets (w := w) hGB
    have hRefMap := lcGlueBaseMod_bandRefineMap_meets (w := w) hGB hBL hBR
    have hSkelMain := bandPasteMod_skel_meets (w := w) hBP
    have hEmitMap : Meets w p (idx "bp.emitMap")
        ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50) :=
      (bandEmitEncodedMap_meets (w := w)
        (hBP.get (n := "bp.emitMap") (by simp [bandPasteMod]; rfl))).withCost_mono
        fun _ _ => by wr_omega
    have hSP := lpRefBand_simplePaste_meets (w := w) hLB
    have hAddOff := lpRunRefBandAddOff_meets (w := w)
      (hpl.get (n := "lpRunRefBandAddOff") (by simp [lpRunRefBandMod]; rfl))
    have hRemapCh := lpRunRefBandRemapChords_meets
      (hpl.get (n := "lpRunRefBandRemapChords") (by simp [lpRunRefBandMod]; rfl))
      (lpGlueMod_remapChordRow_meets (w := w) hGP hGB hBL)
    have hInitBase := lpRunRefBandInitBase_meets (w := w)
      (hpl.get (n := "lpRunRefBandInitBase") (by simp [lpRunRefBandMod]; rfl))
    have hConcatCsr := lpRunRefBandConcatCsr_meets
      (hpl.get (n := "lpRunRefBandConcatCsr") (by simp [lpRunRefBandMod]; rfl)) hCopy hAddOff
    have hSurfMeta := lpRunRefBandSurfMeta_meets
      (hpl.get (n := "lpRunRefBandSurfMeta") (by simp [lpRunRefBandMod]; rfl))
      hCopy hMapOff hRemapCh
    have hWriteDesc := lpRunRefBandWriteDesc_meets (w := w)
      (hpl.get (n := "lpRunRefBandWriteDesc") (by simp [lpRunRefBandMod]; rfl))
    have hSkelGaps := lpRunRefBandSkelGaps_meets
      (hpl.get (n := "lpRunRefBandSkelGaps") (by simp [lpRunRefBandMod]; rfl))
      hFind hRot hCopy hWalk
    have hSkelBuild := lpRunRefBandSkelBuild_meets
      (hpl.get (n := "lpRunRefBandSkelBuild") (by simp [lpRunRefBandMod]; rfl))
      hCopy hInitBase hSkelMain
    have hSkel := lpRunRefBandSkel_meets
      (hpl.get (n := "lpRunRefBandSkel") (by simp [lpRunRefBandMod]; rfl))
      hSkelGaps hSkelBuild
    have hPaste1 := lpRunRefBandPasteFirst_meets
      (hpl.get (n := "lpRunRefBandPasteFirst") (by simp [lpRunRefBandMod]; rfl))
      hEmitMap hSP
    have hPaste2 := lpRunRefBandPasteSecond_meets
      (hpl.get (n := "lpRunRefBandPasteSecond") (by simp [lpRunRefBandMod]; rfl))
      hSP hUnpack hMapOff hAddOff
    have hPaste := lpRunRefBandPaste_meets
      (hpl.get (n := "lpRunRefBandPaste") (by simp [lpRunRefBandMod]; rfl))
      hPaste1 hPaste2
    have hRefAnn := lpRunRefBandRefAnn_meets
      (hpl.get (n := "lpRunRefBandRefAnn") (by simp [lpRunRefBandMod]; rfl)) hRefMap
    have hRefRect := lpRunRefBandRefRect_meets
      (hpl.get (n := "lpRunRefBandRefRect") (by simp [lpRunRefBandMod]; rfl)) hRefMap
    have hCallSkel := lpRunRefBandCallSkel_meets
      (hpl.get (n := "lpRunRefBandCallSkel") (by simp [lpRunRefBandMod]; rfl)) hSkel
    have hCallPaste := lpRunRefBandCallPaste_meets
      (hpl.get (n := "lpRunRefBandCallPaste") (by simp [lpRunRefBandMod]; rfl)) hPaste
    have hFinCsr := lpRunRefBandFinishCsr_meets
      (hpl.get (n := "lpRunRefBandFinishCsr") (by simp [lpRunRefBandMod]; rfl)) hConcatCsr
    have hFinMeta := lpRunRefBandFinishMeta_meets
      (hpl.get (n := "lpRunRefBandFinishMeta") (by simp [lpRunRefBandMod]; rfl)) hSurfMeta
    have hA1 := lpRunRefBandA1_meets
      (hpl.get (n := "lpRunRefBandA1") (by simp [lpRunRefBandMod]; rfl)) hRefAnn hRefRect
    have hA2a := lpRunRefBandA2a_meets
      (hpl.get (n := "lpRunRefBandA2a") (by simp [lpRunRefBandMod]; rfl)) hCallSkel
    have hA2b := lpRunRefBandA2b_meets
      (hpl.get (n := "lpRunRefBandA2b") (by simp [lpRunRefBandMod]; rfl)) hCallPaste
    have hA := lpRunRefBandA_meets
      (hpl.get (n := "lpRunRefBandA") (by simp [lpRunRefBandMod]; rfl)) hA1 hA2a hA2b
    have hB1 := lpRunRefBandB1_meets
      (hpl.get (n := "lpRunRefBandB1") (by simp [lpRunRefBandMod]; rfl)) hWriteDesc hFinCsr
    have hB2 := lpRunRefBandB2_meets
      (hpl.get (n := "lpRunRefBandB2") (by simp [lpRunRefBandMod]; rfl)) hFinMeta
    have hB := lpRunRefBandB_meets
      (hpl.get (n := "lpRunRefBandB") (by simp [lpRunRefBandMod]; rfl)) hB1 hB2
    exact lpRunRefBand_meets
      (hpl.get (n := "lpRunRefBand") (by simp [lpRunRefBandMod]; rfl)) hA hB
  · refine ⟨_, hpl.get (n := "lpRunRefBand") (by simp [lpRunRefBandMod]; rfl), fun x args => ?_⟩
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
