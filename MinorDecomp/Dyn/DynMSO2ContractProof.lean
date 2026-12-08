module

public import MinorDecomp.Dyn.DynMSO2AddEdgeBridge
public import MinorDecomp.Dyn.WramDynOpsMod
public import MinorDecomp.Lean.TubrAlgoLeanContract

import MinorDecomp.Dyn.WramDynOpsUnifShrink
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The Proof of `DynMSO2Contract`

Combines:
* `dynOpsMod` and its uniform-constant operation specifications (`WramDynOpsMod.lean`:
  `dynOpsMod_init_meets`, `dynOpsMod_delEdge_meets`, `dynOpsMod_flipColor_meets`,
  `dynOpsMod_query_meets`, `dynOpsMod_addEdgeFast_meets`, `dynOpsMod_strengthen_meets`,
  `dynOpsMod_shrink_meets`, and `dynOpsFacts_of_addEdge`);
* `refineDriverMod_meetsO` (`WramRefineDriverMod.lean`) and the uniform-constant verifications of
  its 13 in-module callees;
* `dynAddEdge_meets` (`WramDynAddEdge.lean`) and `dynAddEdge_contract`
  (`DynMSO2AddEdgeBridge.lean`);
* `MinorDecomp.leanContract` (`TubrAlgoLeanContract.lean`) and `dynMSO2Contract_of_ops`
  (`DynMSO2Main.lean`).

Exports:
* `dynOpsMod_refRefine_meets`: uniform-constant verification of `"refRefine"` in `dynOpsMod` from
  the lean entry and `"refGraftComponents"`.
* `dynOpsMod_improveHeight_meets`: uniform-constant verification of `"dynImproveHeight"` in
  `dynOpsMod` from `"dynShrink"` and `"refRefine"` via `improveHeightMod_meetsO`.
* `dynOpsMod_addEdge_contract`: produces `DynAddEdgeContractForm dynOpsMod` from uniform-constant
  specifications for `"refRefine"` (`href`) and `"dynImproveHeight"` (`hih`).
* `dynMSO2Contract_of_callees`: assembles `DynMSO2Contract` from `hih` and `href`.
* `dynMSO2Contract_of_graft_improve`: assembles `DynMSO2Contract` from `hih` and a uniform-constant
  specification `hgraft` for `"refGraftComponents"`.
* `dynMSO2Contract_of_graft`: assembles `DynMSO2Contract` from `hgraft` alone, discharging both
  `"dynImproveHeight"` and `"refRefine"`.
* `dynOpsMod_refGraft_meets`: the hypothesis `hgraft`, from `refineGraftMod_meetsO`
  (`WramRefineGraftMod.lean`).
* `dynMSO2Contract`: the contract itself.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp MinorDecomp.Mso
open scoped Classical

/-- **Uniform-constant verification of `"refRefine"` in `dynOpsMod`**: combines
`refineDriverMod_meetsO` with uniform-constant specifications of its 13 in-module callees,
taking only the lean entry and `"refGraftComponents"` (at multiplicative constant `Kg`). -/
theorem dynOpsMod_refRefine_meets (Kg : ℕ) :
    ∃ Kref : ℕ, ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ}
      {leanName evalName : String},
      (dynOpsMod leanName evalName).Placed prog idx →
      Meets w prog (idx leanName) (leanSpec w C C') →
      Meets w prog (idx "refGraftComponents")
        ((refGraftComponentsSpec w).withCost fun d _ => Kg * refGraftCost d) →
      Meets w prog (idx "refRefine")
        ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) := by
  obtain ⟨Ktop, Kcol, hprefDrv⟩ := prefixDriverMod_meetsO_core
  obtain ⟨_, Kdp, hzetaDp⟩ := zetaNodeMod_meetsO.{0} 220
  obtain ⟨_, Ktr, hzetaTr⟩ := zetaTraceMod_meetsO.{0} 220
  obtain ⟨Kded, hdedM⟩ := refineDedupMod_meetsO kUnifFill
  obtain ⟨Ktor, htorM⟩ := refineTorsoMod_meetsO Kded
  obtain ⟨Klean, hleanM⟩ := leanShallowMod_meetsO
  obtain ⟨_, Kinit, hinitM⟩ := refinePrefProfMod_meetsO
  obtain ⟨_, Kexp, hexpM⟩ := refineExpandMod_meetsO
  obtain ⟨Kdfs, _, hdfsM⟩ := refineDfsMod_meetsO.{0}
  obtain ⟨_, Kwit, hwitM⟩ := witPrefixMod_meetsO
  let Kpl : ℕ := kTdPlaceEdge + 60
  let Kx : ℕ :=
    max Kg (max Kcol (max Kdp (max Ktr (max Ktor (max Klean (max 140
      (max Ktop (max Kpl (max Kinit (max Kexp (max Kdfs (max kClRebuild Kwit))))))))))))
  have hKg : Kg ≤ Kx := le_max_left _ _
  have hKcol : Kcol ≤ Kx := le_max_of_le_right (le_max_left _ _)
  have hKdp : Kdp ≤ Kx := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKtr : Ktr ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hKtor : Ktor ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _))))
  have hKlean : Klean ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))))
  have hK140 : 140 ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
  have hKtop : Ktop ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  have hKpl : Kpl ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))))))
  have hKinit : Kinit ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))))))))
  have hKexp : Kexp ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))))))
  have hKdfs : Kdfs ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))))))
  have hKcl : kClRebuild ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_left _ _))))))))))))
  have hKwit : Kwit ≤ Kx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_right _ _))))))))))))
  obtain ⟨Kref, hdrv⟩ := refineDriverMod_meetsO Kx
  refine ⟨Kref, fun {w C' C prog idx leanName evalName} hpl hlean hgraft => ?_⟩
  have ha := dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules])
  have hadj := dynOpsMod_sub_placed hpl adjMod (by first | mem_step | simp [dynOpsModules])
  have hbfs := dynOpsMod_sub_placed hpl bfsMod (by first | mem_step | simp [dynOpsModules])
  have ht := dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules])
  have hclC := dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules])
  have hclT := dynOpsMod_sub_placed hpl clTorsoMod (by first | mem_step | simp [dynOpsModules])
  have hclA := dynOpsMod_sub_placed hpl clAutMod (by first | mem_step | simp [dynOpsModules])
  have hclW := dynOpsMod_sub_placed hpl clAutWrapMod (by first | mem_step | simp [dynOpsModules])
  have hpe := dynOpsMod_sub_placed hpl prefixEngineMod (by first | mem_step | simp [dynOpsModules])
  have hpd := dynOpsMod_sub_placed hpl (prefixDataMod "clAutEvalWrap") (by first | mem_step | simp [dynOpsModules])
  have hpr := dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules])
  have hwa := dynOpsMod_sub_placed hpl witnessAutMod (by first | mem_step | simp [dynOpsModules])
  have hwe := dynOpsMod_sub_placed hpl witnessEvalMod (by first | mem_step | simp [dynOpsModules])
  have hwp := dynOpsMod_sub_placed hpl witPrefixMod (by first | mem_step | simp [dynOpsModules])
  have hdb := dynOpsMod_sub_placed hpl tdDecodeBagsMod (by first | mem_step | simp [dynOpsModules])
  have hdt := dynOpsMod_sub_placed hpl tdDecodeTreeMod (by first | mem_step | simp [dynOpsModules])
  have hbin := dynOpsMod_sub_placed hpl tdBinarizeMod (by first | mem_step | simp [dynOpsModules])
  have hli := dynOpsMod_sub_placed hpl leanInitMod (by first | mem_step | simp [dynOpsModules])
  have hsh := dynOpsMod_sub_placed hpl shallowTDMod (by first | mem_step | simp [dynOpsModules])
  have hsd := dynOpsMod_sub_placed hpl shallowDriverMod (by first | mem_step | simp [dynOpsModules])
  have hls := dynOpsMod_sub_placed hpl (leanShallowMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hshr := dynOpsMod_sub_placed hpl shrinkDriverMod (by first | mem_step | simp [dynOpsModules])
  have hbkc := dynOpsMod_sub_placed hpl bkCoreMod (by first | mem_step | simp [dynOpsModules])
  have hbkk := dynOpsMod_sub_placed hpl bkChecksMod (by first | mem_step | simp [dynOpsModules])
  have hbkp := dynOpsMod_sub_placed hpl bkProjectMod (by first | mem_step | simp [dynOpsModules])
  have hbks := dynOpsMod_sub_placed hpl bkSetMod (by first | mem_step | simp [dynOpsModules])
  have hbkt := dynOpsMod_sub_placed hpl bkTransMod (by first | mem_step | simp [dynOpsModules])
  have hz := dynOpsMod_sub_placed hpl zetaDPMod (by first | mem_step | simp [dynOpsModules])
  have hzh := dynOpsMod_sub_placed hpl zetaHelpersMod (by first | mem_step | simp [dynOpsModules])
  have hze := dynOpsMod_sub_placed hpl zetaEvalMod (by first | mem_step | simp [dynOpsModules])
  have hzs := dynOpsMod_sub_placed hpl zetaStepMod (by first | mem_step | simp [dynOpsModules])
  have hzn := dynOpsMod_sub_placed hpl zetaNodeMod (by first | mem_step | simp [dynOpsModules])
  have hzt := dynOpsMod_sub_placed hpl zetaTraceMod (by first | mem_step | simp [dynOpsModules])
  have hrded := dynOpsMod_sub_placed hpl refineDedupMod (by first | mem_step | simp [dynOpsModules])
  have hrtor := dynOpsMod_sub_placed hpl refineTorsoMod (by first | mem_step | simp [dynOpsModules])
  have hrpp := dynOpsMod_sub_placed hpl refinePrefProfMod (by first | mem_step | simp [dynOpsModules])
  have hrm := dynOpsMod_sub_placed hpl refineMod (by first | mem_step | simp [dynOpsModules])
  have hrsub := dynOpsMod_sub_placed hpl refineSubsetMod (by first | mem_step | simp [dynOpsModules])
  have hrexp := dynOpsMod_sub_placed hpl refineExpandMod (by first | mem_step | simp [dynOpsModules])
  have hblk := dynOpsMod_sub_placed hpl blockageMod (by first | mem_step | simp [dynOpsModules])
  have hpdfs := dynOpsMod_sub_placed hpl profileDfsMod (by first | mem_step | simp [dynOpsModules])
  have hrhelp := dynOpsMod_sub_placed hpl refineDfsHelpMod (by first | mem_step | simp [dynOpsModules])
  have hrdfs := dynOpsMod_sub_placed hpl refineDfsMod (by first | mem_step | simp [dynOpsModules])
  have hrdrv := dynOpsMod_sub_placed hpl refineDriverMod (by first | mem_step | simp [dynOpsModules])
  have hinter : Meets w prog (idx "tdSortedInter")
      ((tdSortedInterSpec w).withCost fun (as, bs, _) _ => 80 * (as.length + bs.length + 1)) :=
    (tdSortedInter_meets
      (hpd "tdSortedInter" (fun _ => tdSortedInter) (by first | mem_step | simp [prefixDataMod]))).withCost_mono
      fun (as, bs, _) _ => by dsimp only; wr_omega
  have hadh : Meets w prog (idx "tdAdhesion")
      ((tdAdhesionSpec w).withCost fun (_, B, _, _, _, _, _, _) _ => 220 * (B + 1)) :=
    (tdAdhesion_meets (Tinter := fun a b => 80 * (a + b + 1))
      (hpd "tdAdhesion" (fun i => tdAdhesion (i "tdSortedInter")) (by first | mem_step | simp [prefixDataMod]))
      hinter (fun _ _ _ _ h1 h2 => Nat.mul_le_mul_left 80 (by wr_omega))).withCost_mono
      fun (_, B, _, _, _, _, _, _) _ => by dsimp only; wr_omega
  have ⟨htop0, hcol0⟩ := hprefDrv (ws := w) hclC hpe hpr
  have hdp0 := (hzetaDp ha ht hbkc hbkk hbkp hbks hbkt hclC hz hzh hze hzs hadh hzn).2
  have htr0 := (hzetaTr ha ht hbkc hbkk hbkp hbks hbkt hclC hz hzh hze hadh hzt).2
  have hded0 := hdedM hrded (fill_meets_unif (ws := w) ha)
  have htor0 := htorM hrtor hded0
  have hlean0 := hleanM ha hadj hbfs hdb hdt hbin hli hsh hsd hls hlean
  have hbfs0 : Meets w prog (idx "tdBfsOrders")
      ((tdBfsOrdersSpec w).withCost fun d _ => 140 * (d.ms + 1)) :=
    (tdBfsOrders_meets
      (hshr "tdBfsOrders" (fun _ => tdBfsOrders) (by first | mem_step | simp [shrinkDriverMod]))).withCost_mono
      fun d _ => by wr_omega
  have hplE := tdPlaceEdge_meets_unif (ws := w) ha ht hclC hpe
  have hpl0 : Meets w prog (idx "tdPlaceAllEdges")
      ((tdPlaceAllEdgesSpec w).withCost fun d _ => Kpl * (d.G0.m * (d.B + 1) + 1)) :=
    (tdPlaceAllEdges_meets
      (hshr "tdPlaceAllEdges" (fun i => tdPlaceAllEdges (i "tdPlaceEdge"))
        (by first | mem_step | simp [shrinkDriverMod])) hplE).withCost_mono fun d _ => by
      dsimp only [Kpl]
      have h1 : kTdPlaceEdge * (d.B + 1) + 60 ≤ (kTdPlaceEdge + 60) * (d.B + 1) := by wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.G0.m h1
      wr_nlinarith
  have hinit0 := (hinitM (ws := w) hclC hrpp).2
  have hexp0 := (hexpM (ws := w) ha hrm hrsub hrexp).2
  have hdfs0 := (hdfsM (ws := w) ha ht hclC hclT hpd hblk hpdfs hrhelp hrdfs).1
  have hclReb0 := clRebuildBottomUp_meets_unif (ws := w) ha ht hclC hclT hclA hclW hpd hpr
  have hwit0 := (hwitM (ws := w) hpd hwa hwe hwp).2
  exact hdrv hrdrv ha hpe hls hrsub
    (hcol0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKcol)
    (fun V _ _ => (hdp0 V).withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKdp)
    (fun V _ _ => (htr0 V).withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKtr)
    (htor0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKtor)
    (hlean0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKlean)
    (hbfs0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hK140)
    (htop0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKtop)
    (hpl0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKpl)
    (hinit0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKinit)
    (hexp0.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKexp)
    (fun V _ _ => (hdfs0 V).withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKdfs)
    (hgraft.withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKg)
    (fun c => (hclReb0 c).withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKcl)
    (fun ℓ₀ numColors n vcol A =>
      (hwit0 ℓ₀ numColors n vcol A).withCost_mono fun _ _ => Nat.mul_le_mul_right _ hKwit)

/-- **Contract form of `"dynAddEdge"` in `dynOpsMod`** from uniform-constant specifications for
`"dynImproveHeight"` (`hih`, matching `improveHeightMod_meetsO`) and `"refRefine"` (`href`,
matching `refineDriverMod_meetsO`). -/
theorem dynOpsMod_addEdge_contract
    (hih : ∀ Ksh Kref : ℕ, ∃ K₀ : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "dynShrink")
          ((dynShrinkSpec w C C').withCost fun d _ =>
            Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) →
        ∀ K ≥ K₀,
          Meets w prog (idx "dynImproveHeight")
            ((dynImproveHeightSpec w C C' K).withCost fun d _ => K * d.credits))
    (href : ∃ Kref : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx leanName) (leanSpec w C C') →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits)) :
    DynAddEdgeContractForm dynOpsMod := by
  obtain ⟨K_fast, hfastUnif⟩ := dynOpsMod_addEdgeFast_meets
  obtain ⟨Kref, hrefUnif⟩ := href
  obtain ⟨Ksh, hshUnif⟩ := dynOpsMod_shrink_meets
  obtain ⟨Kstr, hstrUnif⟩ := dynOpsMod_strengthen_meets Kref
  obtain ⟨Kih, hihUnif⟩ := hih Ksh Kref
  refine dynAddEdge_contract
    ⟨max Kstr (max Kih (8 * K_fast + 100)), fun K hK {w C'} {C B_M T_M} {prog idx leanName evalName}
      hpl hlean _ k numColors φ => ?_⟩
  have hoe := dynOpsMod_sub_placed hpl (dynOpsEntryMod leanName) (by first | mem_step | simp [dynOpsModules])
  have hproc := hoe "dynAddEdge"
    (fun i => dynAddEdge (i "dynAddEdgeFast") (i "dynStrengthen") (i "dynImproveHeight"))
    (by first | mem_step | simp [dynOpsEntryMod])
  have hfast := hfastUnif leanName evalName w prog idx hpl (dynLinearFactor C C' k) k numColors φ
  have href' := hrefUnif hpl hlean
  have hsh' := hshUnif leanName evalName w prog idx C C' hpl hlean
  have hstr' := hstrUnif leanName evalName w prog idx C C' hpl href' Kstr le_rfl
  have hih' := hihUnif hpl hsh' href' Kih le_rfl
  exact dynAddEdge_meets φ le_rfl hproc hfast hstr' hih' hK

/-- **Assembly of `DynMSO2Contract`** from uniform-constant specifications for `"dynImproveHeight"`
(`hih`) and `"refRefine"` (`href`) in `dynOpsMod`. -/
theorem dynMSO2Contract_of_callees
    (hih : ∀ Ksh Kref : ℕ, ∃ K₀ : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "dynShrink")
          ((dynShrinkSpec w C C').withCost fun d _ =>
            Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) →
        ∀ K ≥ K₀,
          Meets w prog (idx "dynImproveHeight")
            ((dynImproveHeightSpec w C C' K).withCost fun d _ => K * d.credits))
    (href : ∃ Kref : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx leanName) (leanSpec w C C') →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits)) :
    DynMSO2Contract :=
  dynMSO2Contract_of_ops MinorDecomp.leanContract
    (dynOpsFacts_of_addEdge (dynOpsMod_addEdge_contract hih href))

/-- **Assembly of `DynMSO2Contract`** from uniform-constant specifications for `"dynImproveHeight"`
(`hih`) and `"refGraftComponents"` (`hgraft`) in `dynOpsMod`. Discharges `"refRefine"` via
`dynOpsMod_refRefine_meets`. -/
theorem dynMSO2Contract_of_graft_improve
    (hih : ∀ Ksh Kref : ℕ, ∃ K₀ : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "dynShrink")
          ((dynShrinkSpec w C C').withCost fun d _ =>
            Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) →
        ∀ K ≥ K₀,
          Meets w prog (idx "dynImproveHeight")
            ((dynImproveHeightSpec w C C' K).withCost fun d _ => K * d.credits))
    (hgraft : ∃ Kg : ℕ,
      ∀ {w : ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "refGraftComponents")
          ((refGraftComponentsSpec w).withCost fun d _ => Kg * refGraftCost d)) :
    DynMSO2Contract := by
  obtain ⟨Kg, hg⟩ := hgraft
  obtain ⟨Kref, href⟩ := dynOpsMod_refRefine_meets Kg
  exact dynMSO2Contract_of_callees hih
    ⟨Kref, fun hpl hlean => href hpl hlean (hg hpl)⟩

/-- **Uniform-constant verification of `"dynImproveHeight"` in `dynOpsMod`**: discharges the
`hih` hypothesis of `dynMSO2Contract_of_callees` from `improveHeightMod_meetsO` (`[Dyn2023, §6,
Lemma 6.1]`). -/
theorem dynOpsMod_improveHeight_meets (Ksh Kref : ℕ) :
    ∃ K₀ : ℕ,
      ∀ {w C' : ℕ} {C : ℕ → ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "dynShrink")
          ((dynShrinkSpec w C C').withCost fun d _ =>
            Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) →
        Meets w prog (idx "refRefine")
          ((refRefineSpec w C C' Kref).withCost fun d _ => Kref * d.credits) →
        ∀ K ≥ K₀,
          Meets w prog (idx "dynImproveHeight")
            ((dynImproveHeightSpec w C C' K).withCost fun d _ => K * d.credits) := by
  obtain ⟨K₀, hih⟩ := improveHeightMod_meetsO Ksh Kref
  exact ⟨K₀, fun hpl hshr href K hK =>
    hih (dynOpsMod_sub_placed hpl improveHeightMod (by first | mem_step | simp [dynOpsModules]))
      (dynOpsMod_sub_placed hpl heightImproveMod (by first | mem_step | simp [dynOpsModules]))
      hshr href K hK⟩

/-- **Assembly of `DynMSO2Contract`** from a uniform-constant specification for
`"refGraftComponents"` (`hgraft`) in `dynOpsMod`, discharging both `"dynImproveHeight"`
(`dynOpsMod_improveHeight_meets`) and `"refRefine"` (`dynOpsMod_refRefine_meets`). -/
theorem dynMSO2Contract_of_graft
    (hgraft : ∃ Kg : ℕ,
      ∀ {w : ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "refGraftComponents")
          ((refGraftComponentsSpec w).withCost fun d _ => Kg * refGraftCost d)) :
    DynMSO2Contract :=
  dynMSO2Contract_of_graft_improve dynOpsMod_improveHeight_meets hgraft

/-- **Uniform-constant verification of `"refGraftComponents"` in `dynOpsMod`**: the hypothesis
`hgraft` of `dynMSO2Contract_of_graft`. It applies `refineGraftMod_meetsO` with the larger of the
constants of `"tdUpdateTopList"` (`prefixDriverMod_meetsO_core`) and `"tdPlaceEdge"`
(`tdPlaceEdge_meets_unif`). -/
theorem dynOpsMod_refGraft_meets :
    ∃ Kg : ℕ,
      ∀ {w : ℕ} {prog : Program} {idx : String → ℕ} {leanName evalName : String},
        (dynOpsMod leanName evalName).Placed prog idx →
        Meets w prog (idx "refGraftComponents")
          ((refGraftComponentsSpec w).withCost fun d _ => Kg * refGraftCost d) := by
  obtain ⟨Ktop, _, hprefDrv⟩ := prefixDriverMod_meetsO_core
  obtain ⟨Kg, hgraft⟩ := refineGraftMod_meetsO (max Ktop kTdPlaceEdge)
  refine ⟨Kg, fun {w prog idx leanName evalName} hpl => ?_⟩
  have ha := dynOpsMod_sub_placed hpl arrayMod (by first | mem_step | simp [dynOpsModules])
  have ht := dynOpsMod_sub_placed hpl typSeqMod (by first | mem_step | simp [dynOpsModules])
  have hclC := dynOpsMod_sub_placed hpl clCoreMod (by first | mem_step | simp [dynOpsModules])
  have hpe := dynOpsMod_sub_placed hpl prefixEngineMod (by first | mem_step | simp [dynOpsModules])
  have hpr := dynOpsMod_sub_placed hpl (prefixDriverMod "tdRecomputeNode") (by first | mem_step | simp [dynOpsModules])
  have hrm := dynOpsMod_sub_placed hpl refineMod (by first | mem_step | simp [dynOpsModules])
  have hrexp := dynOpsMod_sub_placed hpl refineExpandMod (by first | mem_step | simp [dynOpsModules])
  have hgm := dynOpsMod_sub_placed hpl refineGraftMod (by first | mem_step | simp [dynOpsModules])
  have htop := (hprefDrv (ws := w) hclC hpe hpr).1
  have hplE := tdPlaceEdge_meets_unif (ws := w) ha ht hclC hpe
  exact hgraft hgm ha hrm hrexp hpe
    (htop.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (le_max_left _ _))
    (hplE.withCost_mono fun _ _ => Nat.mul_le_mul_right _ (le_max_right _ _))

/-- **The dynamic MSO₂ contract** (`[Dyn2023, Lemma 3.9]` with `[KPS, Thm 4.4 / App. B]`):
`dynMSO2Contract_of_graft` applied to `dynOpsMod_refGraft_meets`. -/
theorem dynMSO2Contract : DynMSO2Contract :=
  dynMSO2Contract_of_graft dynOpsMod_refGraft_meets

end MinorDecomp.Dyn
