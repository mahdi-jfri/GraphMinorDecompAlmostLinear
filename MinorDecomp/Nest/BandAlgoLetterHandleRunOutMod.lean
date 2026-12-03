/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOut
public import MinorDecomp.Nest.BandAlgoLetterHandleMod
import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost
import MinorDecomp.Nest.BandAlgoLayersMain
import WordRAM.Sep.Tactic

/-!
# Stage (f) Module for the Handle Letter Program (`lhRunOutMod`)

Packages the verified deterministic linear-time Word-RAM procedures of Stage (f) of the handle
Lemma 10.7 letter program (`lhRunOutOpening`, `lhRunOutUnpackEdges`, `lhRunOutMarkGamNodes`,
`lhRunOutGapCutsJoins`, `lhRunOutPart1`, `lhRunOutPart2`, and entry `lhRunOut`) into a
`WordRAM.Module String`:

- `lhRunOutMod`: the 7-procedure Stage (f) module with entry `"lhRunOut"`.
- `lhRunOutMod_names`, `lhRunOutMod_names_nodup`, `lhRunOutMod_noRand`.
- `lhRunOutMod_meets`: verifies `"lhRunOut"` against
  `(lhRunMainOutSpec w).withCost fun x _ => lhRunOutCost x.1 x.2.1` in the exact `idx`/`idxBase`
  interface expected by `bandLetterHandleMod_closed`
  (`MinorDecomp/Nest/Lemma107ContractClose.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Module Definition and Basic Properties -/

@[expose] public section

/-- Deterministic Word-RAM module for Stage (f) (`lhRunOut`) of the handle Lemma 10.7 program. -/
def lhRunOutMod : Module String :=
  ⟨[("lhRunOutOpening", fun idx => lhRunOutOpening (idx "bandOpening")),
    ("lhRunOutUnpackEdges", fun _ => lhRunOutUnpackEdges),
    ("lhRunOutMarkGamNodes", fun _ => lhRunOutMarkGamNodes),
    ("lhRunOutGapCutsJoins", fun idx => lhRunOutGapCutsJoins (idx "bandCut") (idx "bandJoin")),
    ("lhRunOutPart1", fun idx => lhRunOutPart1
      (idx "lhRunOutOpening") (idx "bl.markSlice") (idx "lcOrMasks")
      (idx "lhRunOutUnpackEdges") (idx "bandOutMasks")),
    ("lhRunOutPart2", fun idx => lhRunOutPart2
      (idx "bl.markSlice") (idx "lhRunOutMarkGamNodes") (idx "lhRunOutGapCutsJoins")
      (idx "bandSel") (idx "lcBuildHoleLists")),
    ("lhRunOut", fun idx => lhRunOut
      (idx "lhRunOutPart1") (idx "lhRunOutPart2") (idx "lb.fillHostHole")
      (idx "letterChildCylHandle") (idx "lb.emitEncParts5"))]⟩

end

/-- Exact procedure-name list of `lhRunOutMod`. -/
public theorem lhRunOutMod_names :
    lhRunOutMod.names =
      ["lhRunOutOpening", "lhRunOutUnpackEdges", "lhRunOutMarkGamNodes",
       "lhRunOutGapCutsJoins", "lhRunOutPart1", "lhRunOutPart2", "lhRunOut"] := rfl

/-- All procedure names of `lhRunOutMod` are distinct. -/
public theorem lhRunOutMod_names_nodup : lhRunOutMod.names.Nodup := by
  rw [lhRunOutMod_names]; decide

/-- `lhRunOutMod` is deterministic (uses no `rand` instruction). -/
public theorem lhRunOutMod_noRand : lhRunOutMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## 2. Definitional Alignment with `lhRunMainOutSpec` and `lhRunOutCost` -/

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet letterHandleDet in
private theorem lhRunOutExactSpec_eq_main (w : ℕ) :
    lhRunOutExactSpec w = lhRunMainOutSpec w := rfl

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet letterHandleDet in
private theorem lhRunOutExactCost_eq_main :
    lhRunOutExactCost = lhRunOutCost := rfl

/-! ## 3. Top-Level Module Verification Theorem -/

/-- **Verification of `lhRunOutMod` for `bandLetterHandleMod_closed`:** in every placement of
`lhRunOutMod` alongside
`bandLetterHandleMod` (with external callees routed to `idxBase` and `"l107ChildCylCore"` meeting
`l107ChildCylCoreSpec w`), `"lhRunOut"` meets
`(lhRunMainOutSpec w).withCost fun x _ => lhRunOutCost x.1 x.2.1`. -/
public theorem lhRunOutMod_meets (w : ℕ) (p : Program) (idx idxBase : String → ℕ)
    (hpl : lhRunOutMod.Placed p idx)
    (hBase : bandLetterHandleMod.Placed p idxBase)
    (hExt : ∀ s, s ∉ lhRunOutMod.names → s ≠ "lhRunOut" → idx s = idxBase s)
    (hCore : Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "lhRunOut")
      ((lhRunMainOutSpec w).withCost fun x _ => lhRunOutCost x.1 x.2.1) := by
  by_cases hw1 : 1 < 2 ^ w
  · rw [← lhRunOutExactSpec_eq_main w, ← lhRunOutExactCost_eq_main]
    have hBL := bandLetterHandleMod_sub_placed hBase (m := bandLayersMod) (by simp [lhFixedMods])
    have hBC := bandLetterHandleMod_sub_placed hBase (m := bandCropMod) (by simp [lhFixedMods])
    have hGH := bandLetterHandleMod_sub_placed hBase (m := lcGlueHostMod) (by simp [lhFixedMods])
    have hLB := bandLetterHandleMod_sub_placed hBase (m := bandLetterBuildMod) (by simp [lhFixedMods])
    have hOpenBase : Meets w p (idx "bandOpening")
        ((layerBuildOpeningSpec w).withCost fun x _ =>
          55 * (x.2.2.1.length + x.2.2.2.length) + 70) := by
      rw [hExt "bandOpening" (by decide) (by decide)]
      exact bandLayersMod_opening_meets hBL
    have hMarkSlice : Meets w p (idx "bl.markSlice")
        ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30) := by
      rw [hExt "bl.markSlice" (by decide) (by decide)]
      exact layerMarkSlice_meets (hBL.get (n := "bl.markSlice") (by simp [bandLayersMod]; rfl))
    have hOrMasks : Meets w p (idx "lcOrMasks")
        ((lcOrMasksSpec w).withCost fun x _ => lcOrMasksCost x.1) := by
      rw [hExt "lcOrMasks" (by decide) (by decide)]
      exact lcOrMasks_meets (hGH.get (n := "lcOrMasks") (by simp [lcGlueHostMod]; rfl))
    have hOutMasks : Meets w p (idx "bandOutMasks")
        ((layerOutMasksSpec w).withCost fun x _ => 110 * x.G.n + 130 * x.G.m + 60) := by
      rw [hExt "bandOutMasks" (by decide) (by decide)]
      exact bandLayersMod_outMasks_meets hBL
    have hCut : Meets w p (idx "bandCut")
        ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50) := by
      rw [hExt "bandCut" (by decide) (by decide)]
      exact bandLayersMod_cut_meets hBL
    have hJoin : Meets w p (idx "bandJoin")
        ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50) := by
      rw [hExt "bandJoin" (by decide) (by decide)]
      exact bandLayersMod_join_meets hBL
    have hSel : Meets w p (idx "bandSel")
        ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40) := by
      rw [hExt "bandSel" (by decide) (by decide)]
      exact bandLayersMod_sel_meets hBL
    have hHL : Meets w p (idx "lcBuildHoleLists")
        ((lcBuildHoleListsSpec w).withCost fun x _ => lcBuildHoleListsCost x.n x.m) := by
      rw [hExt "lcBuildHoleLists" (by decide) (by decide)]
      exact lcGlueHostMod_buildHoleLists_meets hw1 hGH hBC
    have hLBm := bandLetterBuildMod_meets (w := w) hLB
    have hFH : Meets w p (idx "lb.fillHostHole")
        ((lbFillHostHoleSpec w).withCost fun x _ =>
          lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length) := by
      rw [hExt "lb.fillHostHole" (by decide) (by decide)]
      exact hLBm.2.2.1
    have hE5 : Meets w p (idx "lb.emitEncParts5")
        ((lbEmitEncParts5Spec w).withCost fun x _ =>
          lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length) := by
      rw [hExt "lb.emitEncParts5" (by decide) (by decide)]
      exact hLBm.2.2.2
    have hChild : Meets w p (idx "letterChildCylHandle")
        ((lhRunChildCylSpec w).withCost fun x _ => letterChildCylHandleCost x) := by
      rw [hExt "letterChildCylHandle" (by decide) (by decide)]
      exact bandLetterHandleMod_childCyl_meets hBase hCore
    have hOpenAll := lhRunOutOpening_meets
      (hpl.get (n := "lhRunOutOpening") (by simp [lhRunOutMod]; rfl)) hOpenBase
    have hUnpack := lhRunOutUnpackEdges_meets (w := w)
      (hpl.get (n := "lhRunOutUnpackEdges") (by simp [lhRunOutMod]; rfl))
    have hMarkGam := lhRunOutMarkGamNodes_meets (w := w)
      (hpl.get (n := "lhRunOutMarkGamNodes") (by simp [lhRunOutMod]; rfl))
    have hGapCJ := lhRunOutGapCutsJoins_meets
      (hpl.get (n := "lhRunOutGapCutsJoins") (by simp [lhRunOutMod]; rfl)) hCut hJoin
    have hPart1 := lhRunOutPart1_meets
      (hpl.get (n := "lhRunOutPart1") (by simp [lhRunOutMod]; rfl))
      hOpenAll hMarkSlice hOrMasks hUnpack hOutMasks
    have hPart2 := lhRunOutPart2_meets
      (hpl.get (n := "lhRunOutPart2") (by simp [lhRunOutMod]; rfl))
      hMarkSlice hMarkGam hGapCJ hSel hHL
    exact lhRunOut_meets
      (hpl.get (n := "lhRunOut") (by simp [lhRunOutMod]; rfl))
      hPart1 hPart2 hFH hChild hE5
  · have hproc := hpl.get (n := "lhRunOut") (by simp [lhRunOutMod]; rfl)
    sep_enter ⟨idx0, st0, ptIn0, ptCrop0, pr0, pr1, ptSp0, ptHost0, rem0⟩ with
      _ _ _ _ _ _ _ _ _ _ hhpW
    exfalso
    unfold lhRunOutSpace at hhpW
    dsimp only at hhpW
    wr_omega

end MinorDecomp
