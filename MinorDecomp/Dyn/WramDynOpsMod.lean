module

public import MinorDecomp.Dyn.WramDynOpsModDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Uniform Operation Specifications for `dynOpsMod` (`WramDynOpsMod`)

Proves the uniform-constant (program-independent) `Meets` specifications for every operation
linked into `dynOpsMod` (`WramDynOpsModDefs.lean`):

* `dynOpsMod_init_meets` (`DynOpsFacts.init_meets`),
* `dynOpsMod_delEdge_meets` (`DynOpsFacts.delEdge_meets`),
* `dynOpsMod_flipColor_meets` (`DynOpsFacts.flipColor_meets`),
* `dynOpsMod_query_meets` (`DynOpsFacts.query_meets`),
* `dynOpsMod_addEdgeFast_meets` (shared-bag fast path),
* `dynOpsMod_strengthen_meets` (edge-insertion strengthening step, parameterized by `"refRefine"`),
* `dynOpsMod_shrink_meets` (tree-decomposition shrinking step, parameterized by `leanName`), and
* `dynOpsFacts_of_addEdge : DynAddEdgeContractForm dynOpsMod → DynOpsFacts dynOpsMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Uniform-Constant `Meets` for `"dynInit"` -/

section InitMeets

/-- Lifts `tdInitEmptyStats_meets` (`150 * max n 1 + 40`) to cost `190 * (cap + 1)` using the
precondition `max n 1 ≤ cap` inside `tdInitEmptyStatsSpec`. -/
private theorem tdInitEmptyStats_meets_cap {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdInitEmptyStats) :
    Meets ws prog f ((tdInitEmptyStatsSpec ws).withCost fun (_, cap) _ => 190 * (cap + 1)) := by
  refine (tdInitEmptyStats_meets hp).conseq (fun (n, cap) args => ?_)
    (fun _ _ _ => Assn.le_mul_gc _)
  dsimp only [Spec.withCost, tdInitEmptyStatsSpec]
  intro h c hpre
  rcases hpre with ⟨h1, h2, c1, c2, hdisj, rfl, rfl, hrest, hc2⟩
  rcases hc2 with ⟨rfl, rfl⟩
  have hrest_orig := hrest
  simp only [Assn.iSup_apply] at hrest
  obtain ⟨pLeft, pRight, pBagLen, pHeight, pSize, pCmp, hrest⟩ := hrest
  rcases hrest with ⟨hL, hR, cL, cR, hdisj2, -, -, hL', -⟩
  rcases hL' with ⟨hL1, hL2, cL1, cL2, hdisj3, -, -, hL1', -⟩
  rcases hL1' with ⟨hL3, hL4, cL3, cL4, hdisj4, -, -, hL3', -⟩
  rcases hL3' with ⟨hL5, hL6, cL5, cL6, hdisj5, -, -, hL5', -⟩
  rcases hL5' with ⟨hL7, hL8, cL7, cL8, hdisj6, -, -, hL7', -⟩
  rcases hL7' with ⟨hL9, hL10, cL9, cL10, hdisj7, -, -, hpure, -⟩
  have hm_le : max n 1 ≤ cap := (Assn.pure_apply.mp hpure).1.2.1
  have hm_nat : 150 * max n 1 + 40 ≤ 190 * (cap + 1) := by wr_omega
  have hm_int : ((150 * max n 1 + 40 : ℕ) : ℤ) ≤ ((190 * (cap + 1) : ℕ) : ℤ) :=
    Nat.cast_le.mpr hm_nat
  have hdiff_nn : (0 : ℤ) ≤ ((190 * (cap + 1) : ℕ) : ℤ) - ((150 * max n 1 + 40 : ℕ) : ℤ) := by
    wr_omega
  refine ⟨h1.union Heap.empty, Heap.empty,
    c1 + ((150 * max n 1 + 40 : ℕ) : ℤ),
    ((190 * (cap + 1) : ℕ) : ℤ) - ((150 * max n 1 + 40 : ℕ) : ℤ),
    Heap.disjoint_empty_right _, by simp, by wr_omega, ?_, hdiff_nn⟩
  exact ⟨h1, Heap.empty, c1, ((150 * max n 1 + 40 : ℕ) : ℤ), Heap.disjoint_empty_right _, rfl, rfl,
    hrest_orig, ⟨rfl, rfl⟩⟩

/-- Uniform-constant verification of `"dynInit"` in `dynOpsMod`, matching the exact type of
`DynOpsFacts.init_meets` (`DynMSO2Main.lean`). -/
theorem dynOpsMod_init_meets :
    ∃ (K A Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit : ℕ)
      (Tfill Tcopy Kref : ℕ → ℕ),
      Computable Kref ∧
      (∀ x, Tfill x ≤ A * (x + 1)) ∧
      (∀ x, Tcopy x ≤ A * (x + 1)) ∧
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ)
        (Mfun B_M T_M : ℕ → ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx evalName) (dynEvalSpec w Mfun B_M T_M) →
        Meets w prog (idx "dynInit")
          ((dynInitOpsSpec w Mfun B_M).withCost fun d _ =>
            K * dynInitCost T_M Tfill Tcopy Kpow Klog Kseq Kpot Ksh Ktree Kstats Kcl Kwit Kref
              (Mfun d.k) d.k d.numColors d.φ d.n) := by
  refine ⟨1, 17, 40, 35, 60, 80, 150, 120, 190, kClRebuild, kWitRebuild,
    dynFillCost, dynCopyCost, dynInitKref,
    computable_dynInitKref, dynFillCost_le, dynCopyCost_le, ?_⟩
  intro leanName evalName w prog idx Mfun B_M T_M hpl hevalM
  have ha := dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules])
  have ht := dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules])
  have hclC := dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules])
  have hclT := dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules])
  have hclA := dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules])
  have hclW := dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules])
  have hpd := dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules])
  have hpr := dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules])
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hwe := dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules])
  have hwp := dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules])
  have htd := dynOpsMod_sub_placed hpl dynTDMod (by first | mem_step | simp [dynOpsModules])
  have hdta := dynOpsMod_sub_placed hpl dtaCompileCoreMod (by first | mem_step | simp [dynOpsModules])
  have hih := dynOpsMod_sub_placed hpl (dynInitHelperMod evalName) (by first | mem_step | simp [dynOpsModules])
  have hcomp := dtaCompile_meets_unif (ws := w) ha hdta
  have hpow : Meets w prog (idx "dtaPow")
      ((dtaPowSpec w).withCost fun (_, e) _ => 40 * (e + 1)) :=
    (dtaPow_meets (hdta "dtaPow" (fun _ => dtaPow)
      (by first | mem_step | simp [dtaCompileCoreMod, dtaCompileMod]))).withCost_mono
      fun (_, e) _ => by dsimp only; wr_omega
  have hlog : Meets w prog (idx "dynLog2")
      ((dynLog2Spec w).withCost fun x _ => 35 * (Nat.log 2 x + 1)) :=
    (dynLog2_meets (hih "dynLog2" (fun _ => dynLog2) (by first | mem_step | simp [dynInitHelperMod]))).withCost_mono
      fun x _ => by wr_omega
  have hseq : Meets w prog (idx "dynFindSeqLen")
      ((dynFindSeqLenSpec w).withCost fun (c, N) _ => 60 * (heightSeqLen c N + 1)) :=
    (dynFindSeqLen_meets (hih "dynFindSeqLen" (fun _ => dynFindSeqLen)
      (by first | mem_step | simp [dynInitHelperMod]))).withCost_mono fun (c, N) _ => by dsimp only; wr_omega
  have hpot : Meets w prog (idx "dynComputePotConst")
      ((dynComputePotConstSpec w).withCost fun (M, k, cCl) _ =>
        80 * (leanDynWidth k + k + Nat.log 2 (M * (leanDynWidth k + 3 + 2 * cCl)) +
          Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * cCl) + 2) + 10)) :=
    (dynComputePotConst_meets
      (hih "dynComputePotConst" (fun i => dynComputePotConst (i "dtaPow") (i "dynLog2"))
        (by first | mem_step | simp [dynInitHelperMod])) hpow hlog).withCost_mono fun (M, k, cCl) _ => by
      dsimp only; wr_omega
  have hsh := dynComputeShrinkScr_meets (ws := w)
    (hih "dynComputeShrinkScr" (fun _ => dynComputeShrinkScr) (by first | mem_step | simp [dynInitHelperMod]))
  have hrd := dynOpsMod_sub_placed hpl refineDriverMod (by first | mem_step | simp [dynOpsModules])
  have hrefEval := refEvalScr_meets (ws := w)
    (hrd "refEvalScr" (fun _ => refEvalScr) (by first | mem_step | simp [refineDriverMod]))
  have hrefTab := dynComputeRefTab_meets
    (hih "dynComputeRefTab" (fun i => dynComputeRefTab (i "dtaPow") (i "refEvalScr"))
      (by first | mem_step | simp [dynInitHelperMod])) hpow hrefEval
  have hrefFac : Meets w prog (idx "dynComputeRefScrFac")
      ((dynComputeRefScrFacSpec w).withCost fun (_, k) _ => dynInitKref k) :=
    dynComputeRefScrFac_meets
      (hih "dynComputeRefScrFac" (fun i => dynComputeRefScrFac (i "dtaPow")
        (i "dynComputeRefTab")) (by first | mem_step | simp [dynInitHelperMod])) hpow hrefTab
  have hmax := dynMax_meets (ws := w)
    (hih "dynMax" (fun _ => dynMax) (by first | mem_step | simp [dynInitHelperMod]))
  have hhdrSc := dynWriteHdrScalars_meets
    (hih "dynWriteHdrScalars" (fun i => dynWriteHdrScalars (i "dtaPow") (i "dynLog2")
      (i "dynFindSeqLen") (i "dynComputePotConst") (i "dynComputeShrinkScr")
      (i "dynComputeRefScrFac") (i "dynMax")) (by first | mem_step | simp [dynInitHelperMod]))
    hpow hlog hseq hpot hsh hrefFac hmax
  have hhdrP1 := dynWriteHdrPtrs1_meets (ws := w)
    (hih "dynWriteHdrPtrs1" (fun _ => dynWriteHdrPtrs1) (by first | mem_step | simp [dynInitHelperMod]))
  have hhdrP2 := dynWriteHdrPtrs2_meets
    (hih "dynWriteHdrPtrs2" (fun i => dynWriteHdrPtrs2 (i "dtaPow"))
      (by first | mem_step | simp [dynInitHelperMod])) hpow
  have hwhdr := dynInitWriteHdr_meets
    (hih "dynInitWriteHdr" (fun i => dynInitWriteHdr (i "dynWriteHdrScalars")
      (i "dynWriteHdrPtrs1") (i "dynWriteHdrPtrs2")) (by first | mem_step | simp [dynInitHelperMod]))
    hhdrSc hhdrP1 hhdrP2
  have hcopyRaw := copy_meets (w := w)
    (ha "copy" (fun _ => WordRAM.Std.copy) (by first | mem_step | simp [arrayMod]))
  have hfillRaw := fill_meets (w := w)
    (ha "fill" (fun _ => WordRAM.Std.fill) (by first | mem_step | simp [arrayMod]))
  have hctx := dynInitCtxs_meets
    (hih "dynInitCtxs" (fun i => dynInitCtxs (i "dtaPow") (i "copy"))
      (by first | mem_step | simp [dynInitHelperMod])) hpow hcopyRaw
  have htree : Meets w prog (idx "tdInitEmptyTree")
      ((tdInitEmptyTreeSpec w).withCost fun (n, cap, B) _ => 120 * (cap * B + n + 1)) :=
    (tdInitEmptyTree_meets (htd "tdInitEmptyTree" (fun _ => tdInitEmptyTree)
      (by first | mem_step | simp [dynTDMod]))).withCost_mono fun (n, cap, B) _ => by dsimp only; wr_omega
  have hstats := tdInitEmptyStats_meets_cap (ws := w)
    (htd "tdInitEmptyStats" (fun _ => tdInitEmptyStats) (by first | mem_step | simp [dynTDMod]))
  have hfree := dynInitFreeStack_meets (ws := w)
    (hih "dynInitFreeStack" (fun _ => dynInitFreeStack) (by first | mem_step | simp [dynInitHelperMod]))
  have harr := dynInitEmptyArrays_meets
    (hih "dynInitEmptyArrays" (fun i => dynInitEmptyArrays (i "fill") (i "tdInitEmptyTree")
      (i "tdInitEmptyStats") (i "dynInitFreeStack")) (by first | mem_step | simp [dynInitHelperMod]))
    hfillRaw htree hstats hfree
  have hrev := dynInitRevOrder_meets (ws := w)
    (hih "dynInitRevOrder" (fun _ => dynInitRevOrder) (by first | mem_step | simp [dynInitHelperMod]))
  have hclReb := clRebuildBottomUp_meets_unif (ws := w) ha ht hclC hclT hclA hclW hpd hpr
  have hwitReb := witRebuildBottomUp_meets_unif (ws := w) hpd hwa hwe hwp
  have hreb := dynInitRunRebuilds_meets
    (hih "dynInitRunRebuilds" (fun i => dynInitRunRebuilds (i "dynInitRevOrder")
      (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp")) (by first | mem_step | simp [dynInitHelperMod]))
    hrev hclReb hwitReb
  have hfin := dynInitFinalize_meets
    (hih "dynInitFinalize" (fun i => dynInitFinalize (i "dynInitCtxs")
      (i "dynInitEmptyArrays") (i "dynInitRunRebuilds")) (by first | mem_step | simp [dynInitHelperMod]))
    hctx harr hreb
  have hinit := dynInit_meets
    (hih "dynInit" (fun i => dynInit (i evalName) (i "compileWitnessDTA")
      (i "dynInitWriteHdr") (i "dynInitFinalize")) (by first | mem_step | simp [dynInitHelperMod]))
    hevalM hcomp hwhdr hfin
  exact hinit.withCost_mono fun d _ => by wr_omega

end InitMeets

/-! ## Section 2: Uniform-Constant `Meets` for Update, Query, Strengthen, and Shrink Operations -/

section OpsMeets

/-- Uniform-constant verification of `"dynDelEdge"` in `dynOpsMod`, matching the exact type of
`DynOpsFacts.delEdge_meets` (`DynMSO2Main.lean`). -/
theorem dynOpsMod_delEdge_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynDelEdge")
            ((dynDelEdgeOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynDelEdgeCost M k numColors φ d.s.n) := by
  refine ⟨180 + 70 + kClRebuild + kWitRebuild + 250, ?_⟩
  intro leanName evalName w prog idx hpl M k numColors φ
  have ha := dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules])
  have ht := dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules])
  have hclC := dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules])
  have hclT := dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules])
  have hclA := dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules])
  have hclW := dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules])
  have hpd := dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules])
  have hpr := dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules])
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hwe := dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules])
  have hwp := dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules])
  have hoe := dynOpsMod_sub_placed hpl (dynOpsEntryMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hclr := dynClearEdgeH_meets_unif (ws := w)
    (hoe "dynClearEdgeH" (fun i => dynClearEdgeH (i "clIdxOf")) (by first | mem_step | simp [dynOpsEntryMod])) hclC
  have hpath := tdPathToRootH_meets_unif (ws := w)
    (hoe "tdPathToRootH" (fun _ => tdPathToRootH) (by first | mem_step | simp [dynOpsEntryMod]))
  have hcl := clRebuildBottomUp_meets_unif (ws := w) ha ht hclC hclT hclA hclW hpd hpr
    (leanSmallClosureC k)
  have hwit : ∀ (s : ColoredGraph numColors),
      Meets w prog (idx "witTdRebuildBottomUp")
        ((tdRebuildBottomUpSpec w
          (witAutFamily (dynEllAut k) numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n
            (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors
            (witnessDTA (dynEllAut k) numColors φ) w)).withCost fun d _ =>
          kWitRebuild * (d.order.length *
            (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates +
              d.ell + 2) + 1)) :=
    fun s => witRebuildBottomUp_meets_unif (ws := w) hpd hwa hwe hwp
      (dynEllAut k) numColors s.n s.colorMask (witnessDTA (dynEllAut k) numColors φ)
  exact dynDelEdge_meets φ
    (hoe "dynDelEdge" (fun i => dynDelEdge (i "dynClearEdgeH") (i "tdPathToRootH")
      (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp")) (by first | mem_step | simp [dynOpsEntryMod]))
    hclr hpath hcl hwit

/-- Uniform-constant verification of `"dynFlipColor"` in `dynOpsMod`, matching the exact type of
`DynOpsFacts.flipColor_meets` (`DynMSO2Main.lean`). -/
theorem dynOpsMod_flipColor_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynFlipColor")
            ((dynFlipColorOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynFlipColorCost M k numColors φ d.s.n) := by
  refine ⟨30 + 70 + kWitRebuild + 200, ?_⟩
  intro leanName evalName w prog idx hpl M k numColors φ
  have hpd := dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules])
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hwe := dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules])
  have hwp := dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules])
  have htd := dynOpsMod_sub_placed hpl dynTDMod (by first | mem_step | simp [dynOpsModules])
  have hoe := dynOpsMod_sub_placed hpl (dynOpsEntryMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hflip : Meets w prog (idx "tdFlipVertexColor")
      ((tdFlipVertexColorSpec w).withCost fun _ _ => 30 * 1) :=
    (tdFlipVertexColor_meets_unif (ws := w) htd).withCost_mono fun _ _ => by wr_omega
  have hpath := tdPathToRootH_meets_unif (ws := w)
    (hoe "tdPathToRootH" (fun _ => tdPathToRootH) (by first | mem_step | simp [dynOpsEntryMod]))
  have hwit : ∀ (s : ColoredGraph numColors),
      Meets w prog (idx "witTdRebuildBottomUp")
        ((tdRebuildBottomUpSpec w
          (witAutFamily (dynEllAut k) numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n
            (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors
            (witnessDTA (dynEllAut k) numColors φ) w)).withCost fun d _ =>
          kWitRebuild * (d.order.length *
            (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates +
              d.ell + 2) + 1)) :=
    fun s => witRebuildBottomUp_meets_unif (ws := w) hpd hwa hwe hwp
      (dynEllAut k) numColors s.n s.colorMask (witnessDTA (dynEllAut k) numColors φ)
  exact dynFlipColor_meets φ
    (hoe "dynFlipColor" (fun i => dynFlipColor (i "tdFlipVertexColor") (i "tdPathToRootH")
      (i "witTdRebuildBottomUp")) (by first | mem_step | simp [dynOpsEntryMod]))
    hflip hpath hwit

/-- Uniform-constant verification of `"dynQuery"` in `dynOpsMod`, matching the exact type of
`DynOpsFacts.query_meets` (`DynMSO2Main.lean`). -/
theorem dynOpsMod_query_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynQuery")
            ((dynQueryOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynQueryCost M k numColors φ d.s.n) := by
  refine ⟨60 + 120, ?_⟩
  intro leanName evalName w prog idx hpl M k numColors φ
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hoe := dynOpsMod_sub_placed hpl (dynOpsEntryMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hext := witExtract_meets_unif (ws := w) hwa
  exact dynQuery_meets φ
    (hoe "dynQuery" (fun i => dynQuery (i "witExtract")) (by first | mem_step | simp [dynOpsEntryMod]))
    hext

/-- Uniform-constant verification of `"dynAddEdgeFast"` in `dynOpsMod`. -/
theorem dynOpsMod_addEdgeFast_meets :
    ∃ K : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        ∀ (M k numColors : ℕ) (φ : MSO2Formula numColors),
          Meets w prog (idx "dynAddEdgeFast")
            ((dynAddEdgeFastOpSpec w M k numColors φ).withCost fun d _ =>
              K * dynDelEdgeCost M k numColors φ d.s.n) := by
  refine ⟨130 + 180 + 70 + kClRebuild + kWitRebuild + 280, ?_⟩
  intro leanName evalName w prog idx hpl M k numColors φ
  have ha := dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules])
  have ht := dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules])
  have hclC := dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules])
  have hclT := dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules])
  have hclA := dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules])
  have hclW := dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules])
  have hpd := dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules])
  have hpr := dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules])
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hwe := dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules])
  have hwp := dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules])
  have hst := dynOpsMod_sub_placed hpl (strengthenDriverMod "refRefine") (by first | mem_step | simp [dynOpsModules])
  have hoe := dynOpsMod_sub_placed hpl (dynOpsEntryMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hidx : Meets w prog (idx "clIdxOf")
      ((clIdxOfSpec w).withCost fun (xs, _) _ => 30 * (xs.length + 1)) :=
    (clIdxOf_meets (hclC "clIdxOf" (fun _ => clIdxOf) (by first | mem_step | simp [clCoreMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only; wr_omega
  have hchk : Meets w prog (idx "dynCheckSharedBagH")
      ((dynCheckSharedBagHSpec w).withCost fun d _ => 130 * (d.B + 1)) :=
    (dynCheckSharedBagH_meets (Tidx := fun l => 30 * (l + 1))
      (hoe "dynCheckSharedBagH" (fun i => dynCheckSharedBagH (i "clIdxOf"))
        (by first | mem_step | simp [dynOpsEntryMod]))
      hidx (fun _ _ h => Nat.mul_le_mul_left 30 (by wr_omega))).withCost_mono fun d _ => by wr_omega
  have hplc : Meets w prog (idx "tdPlaceEdgeH")
      ((tdPlaceEdgeHSpec w).withCost fun d _ => 180 * (d.B + 1)) :=
    (tdPlaceEdgeH_meets (Tidx := fun l => 30 * (l + 1))
      (hst "tdPlaceEdgeH" (fun i => tdPlaceEdgeH (i "clIdxOf"))
        (by first | mem_step | simp [strengthenDriverMod]))
      hidx (fun _ _ h => Nat.mul_le_mul_left 30 (by wr_omega))).withCost_mono fun d _ => by wr_omega
  have hpath := tdPathToRootH_meets_unif (ws := w)
    (hoe "tdPathToRootH" (fun _ => tdPathToRootH) (by first | mem_step | simp [dynOpsEntryMod]))
  have hcl := clRebuildBottomUp_meets_unif (ws := w) ha ht hclC hclT hclA hclW hpd hpr
    (leanSmallClosureC k)
  have hwit : ∀ (s : ColoredGraph numColors),
      Meets w prog (idx "witTdRebuildBottomUp")
        ((tdRebuildBottomUpSpec w
          (witAutFamily (dynEllAut k) numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n
            (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask
            (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors
            (witnessDTA (dynEllAut k) numColors φ) w)).withCost fun d _ =>
          kWitRebuild * (d.order.length *
            (witEvalCost (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates +
              d.ell + 2) + 1)) :=
    fun s => witRebuildBottomUp_meets_unif (ws := w) hpd hwa hwe hwp
      (dynEllAut k) numColors s.n s.colorMask (witnessDTA (dynEllAut k) numColors φ)
  exact dynAddEdgeFast_meets φ
    (hoe "dynAddEdgeFast" (fun i => dynAddEdgeFast (i "dynCheckSharedBagH") (i "tdPlaceEdgeH")
      (i "tdPathToRootH") (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp"))
      (by first | mem_step | simp [dynOpsEntryMod]))
    hchk hplc hpath hcl hwit

/-- Uniform-constant verification of `"dynStrengthen"` in `dynOpsMod` given a verified
`"refRefine"` callee with constant `Kref`. -/
theorem dynOpsMod_strengthen_meets (Kref : ℕ) :
    ∃ K₀ : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ)
        (C : ℕ → ℕ) (C' : ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) →
        ∀ K : ℕ, K₀ ≤ K →
          Meets w prog (idx "dynStrengthen")
            ((dynStrengthenSpec w C C' K).withCost fun d _ => K * d.credits) := by
  obtain ⟨K₀, hK₀⟩ := strengthenDriverMod_meets Kref
  refine ⟨K₀, fun leanName evalName w prog idx C C' hpl href K hK => hK₀
    (dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl dynTDMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (strengthenDriverMod "refRefine") (by first | mem_step | simp [dynOpsModules]))
    href K hK⟩

/-- Uniform-constant verification of `"dynShrink"` in `dynOpsMod` given a verified `[Lean]`
callee at `leanName`. -/
theorem dynOpsMod_shrink_meets :
    ∃ Ksh : ℕ,
      ∀ (leanName evalName : String) (w : ℕ) (prog : Program) (idx : String → ℕ)
        (C : ℕ → ℕ) (C' : ℕ),
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx leanName) (leanSpec w C C') →
        Meets w prog (idx "dynShrink")
          ((dynShrinkSpec w C C').withCost fun d _ =>
            Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) := by
  obtain ⟨Ksh, hKsh⟩ := shrinkDriverMod_meetsO
  refine ⟨Ksh, fun leanName evalName w prog idx C C' hpl hlean => hKsh
    (dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl adjMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl bfsMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl tdDecodeBagsMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl tdDecodeTreeMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl tdBinarizeMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl leanInitMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl shallowTDMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl shallowDriverMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (leanShallowMod leanName) (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl graphExtractMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl prefixEngineMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules]))
    (dynOpsMod_sub_placed hpl shrinkDriverMod (by first | mem_step | simp [dynOpsModules]))
    hlean⟩

/-- Assembles the full `DynOpsFacts dynOpsMod` record once `DynAddEdgeContractForm dynOpsMod`
is supplied. -/
theorem dynOpsFacts_of_addEdge (hadd : DynAddEdgeContractForm dynOpsMod) :
    DynOpsFacts dynOpsMod where
  init_mem := dynOpsMod_init_mem
  addEdge_mem := dynOpsMod_addEdge_mem
  delEdge_mem := dynOpsMod_delEdge_mem
  flipColor_mem := dynOpsMod_flipColor_mem
  query_mem := dynOpsMod_query_mem
  names_nodup := dynOpsMod_names_nodup
  nameFree := dynOpsMod_nameFree
  noRand := dynOpsMod_noRand
  init_meets := dynOpsMod_init_meets
  delEdge_meets := dynOpsMod_delEdge_meets
  flipColor_meets := dynOpsMod_flipColor_meets
  query_meets := dynOpsMod_query_meets
  addEdge_contract := hadd

end OpsMeets

end MinorDecomp.Dyn
