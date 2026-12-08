/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunPackMain
import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (f) Self-Contained Module for the Planar Picture Program (`lpRunPackMod`)

Packages all 22 deterministic procedures needed by Stage (f) (`bl.copyOff`, `lcEmitCell`,
`lpEmitEncPart`, `lpEmitEncCsr`, `lpEmitEncFixed`, `lpChordLookup10Proc`, `lpEmitRefRow`,
`lpEmitRefWords`, `lpEmitEnc3`, `lpEmitSphereCells`, `lpEmitSphereRefs`, `lpPackSphereWords`,
`lpRunPackSphPrep`, `lpRunPackBandPrep`, `lpEmitEnc1`, `lpEmitEnc2`, `lpPackBandPartsA`,
`lpPackBandPartsB1`, `lpPackBandPartsB2`, `lpPackBandWords`, `lpRunPack`, and the wrapper entry
`lpRunPackMain`) into a self-contained linkable `Module String` with pairwise distinct names
(`lpRunPackMod_names_nodup`) and no randomness (`lpRunPackMod_noRand`).

Proves:
- `lpRunPackMod_block_meets`: `"lpRunPack"` meets `lpRunPackBlockSpec w` in linear time
  `lpRunPackCost`.
- `lpRunPackMod_main_meets` and `lpRunPackMod_stageF_meets`: `"lpRunPackMain"` meets
  `(lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1` in every placement of
  `lpRunPackMod` (requiring zero external module dependencies, directly matching the Stage (f)
  hypothesis of `bandPlanarPictureMod_closed` and `lemma107PlanarContract_of_stage_modules`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Self-contained deterministic Word-RAM module of Stage (f) (`lpRunPackMain`, wrapping
`lpRunPack` and its sphere/band packing callees) of the planar Lemma 10.7 picture program. -/
def lpRunPackMod : Module String :=
  ⟨[("bl.copyOff", fun _ => layerCopyOff),
    ("lcEmitCell", fun idx => lcEmitCell (idx "bl.copyOff")),
    ("lpEmitEncPart", fun idx => lpEmitEncPart (idx "bl.copyOff")),
    ("lpEmitEncCsr", fun idx => lpEmitEncCsr (idx "lpEmitEncPart")),
    ("lpEmitEncFixed", fun idx => lpEmitEncFixed (idx "lpEmitEncPart")),
    ("lpChordLookup10Proc", fun _ => lpChordLookup10Proc),
    ("lpEmitRefRow", fun idx => lpEmitRefRow (idx "lpChordLookup10Proc")),
    ("lpEmitRefWords", fun idx => lpEmitRefWords (idx "lpEmitRefRow")),
    ("lpEmitEnc3", fun _ => lpEmitEnc3),
    ("lpEmitSphereCells", fun idx => lpEmitSphereCells (idx "lcEmitCell")),
    ("lpEmitSphereRefs", fun idx => lpEmitSphereRefs (idx "lpEmitRefWords")),
    ("lpPackSphereWords", fun idx => lpPackSphereWords
      (idx "lpEmitEncPart") (idx "lpEmitEnc3") (idx "lpEmitSphereCells")
      (idx "lpEmitSphereRefs") (idx "lpEmitEncCsr")),
    ("lpRunPackSphPrep", fun _ => lpRunPackSphPrep),
    ("lpRunPackBandPrep", fun _ => lpRunPackBandPrep),
    ("lpEmitEnc1", fun _ => lpEmitEnc1),
    ("lpEmitEnc2", fun _ => lpEmitEnc2),
    ("lpPackBandPartsA", fun idx => lpPackBandPartsA (idx "lpEmitEncPart") (idx "lpEmitEnc1")),
    ("lpPackBandPartsB1", fun idx => lpPackBandPartsB1 (idx "lpEmitEncFixed")),
    ("lpPackBandPartsB2", fun idx => lpPackBandPartsB2 (idx "lpEmitEncPart") (idx "lpEmitEnc2")),
    ("lpPackBandWords", fun idx => lpPackBandWords
      (idx "lpPackBandPartsA") (idx "lpPackBandPartsB1") (idx "lpPackBandPartsB2")),
    ("lpRunPack", fun idx => lpRunPack
      (idx "lpRunPackSphPrep") (idx "lpPackSphereWords")
      (idx "lpRunPackBandPrep") (idx "lpPackBandWords")),
    ("lpRunPackMain", fun idx => lpRunPackMain (idx "lpRunPack"))]⟩

/-- Procedure names of `lpRunPackMod`. -/
def lpRunPackModNames : List String :=
  ["bl.copyOff", "lcEmitCell", "lpEmitEncPart", "lpEmitEncCsr", "lpEmitEncFixed",
   "lpChordLookup10Proc", "lpEmitRefRow", "lpEmitRefWords", "lpEmitEnc3",
   "lpEmitSphereCells", "lpEmitSphereRefs", "lpPackSphereWords",
   "lpRunPackSphPrep", "lpRunPackBandPrep", "lpEmitEnc1", "lpEmitEnc2",
   "lpPackBandPartsA", "lpPackBandPartsB1", "lpPackBandPartsB2",
   "lpPackBandWords", "lpRunPack", "lpRunPackMain"]

end

public theorem lpRunPackMod_names : lpRunPackMod.names = lpRunPackModNames := rfl

public theorem lpRunPackMod_names_nodup : lpRunPackMod.names.Nodup := by
  rw [lpRunPackMod_names]; decide

public theorem lpRunPackMod_noRand : lpRunPackMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Block-preserving verification of `"lpRunPack"` in `lpRunPackMod`:** in every placement of
`lpRunPackMod`, `"lpRunPack"` meets `lpRunPackBlockSpec w` in linear time `lpRunPackCost`. -/
public theorem lpRunPackMod_block_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunPackMod.Placed p idx) :
    Meets w p (idx "lpRunPack") ((lpRunPackBlockSpec w).withCost fun x _ =>
      lpRunPackCost x.1 x.2.1) := by
  have hcopy := layerCopyOff_meets (w := w)
    (get_proc hpl "bl.copyOff")
  have hcell := lcEmitCell_meets
    (get_proc hpl "lcEmitCell") hcopy
  have hpart := lpEmitEncPart_meets
    (get_proc hpl "lpEmitEncPart") hcopy
  have hcsr := lpEmitEncCsr_meets
    (get_proc hpl "lpEmitEncCsr") hpart
  have hfix := lpEmitEncFixed_meets
    (get_proc hpl "lpEmitEncFixed") hpart
  have hlook := lpChordLookup10Proc_meets (w := w)
    (get_proc hpl "lpChordLookup10Proc")
  have hrow := lpEmitRefRow_meets
    (get_proc hpl "lpEmitRefRow") hlook
  have hrefW := lpEmitRefWords_meets
    (get_proc hpl "lpEmitRefWords") hrow
  have henc3 := lpEmitEnc3_meets (w := w)
    (get_proc hpl "lpEmitEnc3")
  have hcells := lpEmitSphereCells_meets
    (get_proc hpl "lpEmitSphereCells") hcell
  have hrefs := lpEmitSphereRefs_meets
    (get_proc hpl "lpEmitSphereRefs") hrefW
  have hpackS := lpPackSphereWords_meets
    (get_proc hpl "lpPackSphereWords")
    hpart henc3 hcells hrefs hcsr
  have henc1 := lpEmitEnc1_meets (w := w)
    (get_proc hpl "lpEmitEnc1")
  have henc2 := lpEmitEnc2_meets (w := w)
    (get_proc hpl "lpEmitEnc2")
  have hA := lpPackBandPartsA_meets
    (get_proc hpl "lpPackBandPartsA") hpart henc1
  have hB1 := lpPackBandPartsB1_meets
    (get_proc hpl "lpPackBandPartsB1") hfix
  have hB2 := lpPackBandPartsB2_meets
    (get_proc hpl "lpPackBandPartsB2") hpart henc2
  have hpackB := lpPackBandWords_meets
    (get_proc hpl "lpPackBandWords") hA hB1 hB2
  have hprepS := lpRunPackSphPrep_meets (w := w)
    (get_proc hpl "lpRunPackSphPrep")
  have hprepB := lpRunPackBandPrep_meets (w := w)
    (get_proc hpl "lpRunPackBandPrep")
  exact lpRunPack_block_meets
    (get_proc hpl "lpRunPack") hprepS hpackS hprepB hpackB

/-- **Verification of `"lpRunPackMain"` in `lpRunPackMod`:** in every placement of `lpRunPackMod`,
`"lpRunPackMain"` meets `(lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1`. -/
public theorem lpRunPackMod_main_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunPackMod.Placed p idx) :
    Meets w p (idx "lpRunPackMain")
      ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) :=
  lpRunPackMain_meets
    (get_proc hpl "lpRunPackMain")
    (lpRunPackMod_block_meets hpl)

/-- **Stage (f) closing-assembly theorem for `lpRunPackMod`:** matches the exact `hFM` hypothesis
of `bandPlanarPictureMod_closed` and `lemma107PlanarContract_of_stage_modules`
(`Nest/Lemma107PlanarContractClose.lean`), for any planar picture module `mPic`. -/
public theorem lpRunPackMod_stageF_meets {mPic : Module String} {w : ℕ} {p : Program}
    {idx idxBase : String → ℕ}
    (hpl : lpRunPackMod.Placed p idx)
    (_hPic : mPic.Placed p idxBase)
    (_hExt : ∀ s, s ∉ lpRunPackMod.names → s ≠ "lpRunPackMain" → idx s = idxBase s) :
    Meets w p (idx "lpRunPackMain")
      ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) :=
  lpRunPackMod_main_meets hpl

end MinorDecomp
