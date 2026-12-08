module

public import MinorDecomp.Dyn.WramRefineDriverCore
public import MinorDecomp.Dyn.WramRefineDriverTop
import MinorDecomp.Wram.FastArithHook

/-!
# `refRefine` meets its specification

`refRefine` loads the header, lays out the scratch and calls `refRefineCore`
(`refRefine_meets_core`), and `refRefineCore` runs the four stages (`refRefineCore_meets`). This
file puts the two together (`refRefine_meets`), and gives the form with one constant for the cost
(`refRefine_meetsO`) from the forms of the stages. The graft `"refGraftComponents"` is a callee
that meets `refGraftComponentsSpec`, in the same way as the other stages are callees.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefRefineMain

/-- **`refRefine` meets `refRefineSpec`**, for stages that meet their specifications with the
costs `Kf * refFrontCost`, `Km * refMidCost` and `refBackCost Kg K₁ K₂`, and a constant `K` of
at least `refCoreK Kf Km Kg K₁ K₂` for the cost. -/
theorem refRefine_meets {ws : ℕ} {prog : Program} {f coreP depthP frontP midP backP : ℕ}
    {C : ℕ → ℕ} {C' K Kf Km Kg K₁ K₂ : ℕ}
    (hf : prog.procs[f]? = some (refRefine coreP))
    (hcore : prog.procs[coreP]? = some (refRefineCore depthP frontP midP backP))
    (hdepth : Meets ws prog depthP ((refDepthStageSpec ws).withCost fun d _ =>
      100 * d.Wl.length + 30))
    (hfront : Meets ws prog frontP ((refRefineFrontSpec ws C C').withCost fun d _ =>
      Kf * refFrontCost d))
    (hmid : Meets ws prog midP ((refRefineMidSpec ws).withCost fun d _ => Km * refMidCost d))
    (hback : Meets ws prog backP ((refRefineBackSpec ws).withCost fun d _ =>
      refBackCost Kg K₁ K₂ d)) (hK : refCoreK Kf Km Kg K₁ K₂ ≤ K) :
    Meets ws prog f ((refRefineSpec ws C C' K).withCost fun d _ => K * d.credits) :=
  refRefine_meets_core hf (refRefineCore_meets hcore hdepth hfront hmid hback hK)
    (le_trans (by unfold refCoreK; wr_omega) hK)

/-- **The cost form of `refRefine_meets`**: for stages with the given constants, there is a
constant `K`, the same for every word size, program and pair `C`, `C'`, such that `refRefine`
meets `refRefineSpec ws C C' K` with `K * d.credits` credits. The procedures of the driver are
given by their bodies. The phases of the front, the stages of the middle, the graft
`"refGraftComponents"`, the two rebuilds and `tdSetMarks` are callees with their own
specifications: the phases with the constants `Kcl`, `Kto` and `Kpr`, the stages with `Kex` and
`Kdf`, the graft with `Kgc`, and the rebuilds with `K₁` and `K₂`. The rebuilds run with automata
that depend on the input, so each of their hypotheses has one constant for all of them. -/
theorem refRefine_meetsO (Kcl Kto Kpr Kex Kdf Kgc K₁ K₂ : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program}
      {f coreP depthP setP frontP closureP torsoP prefP midP expandP dfsP backP graftP gcP
        rebuildP clP witP marksP : ℕ} {C : ℕ → ℕ} {C' : ℕ},
      prog.procs[f]? = some (refRefine coreP) →
      prog.procs[coreP]? = some (refRefineCore depthP frontP midP backP) →
      prog.procs[depthP]? = some (refDepthStage setP) →
      prog.procs[setP]? = some refDepthSet →
      prog.procs[frontP]? = some (refRefineFront closureP torsoP prefP) →
      Meets ws prog closureP ((refClosurePhaseSpec ws).withCost fun d _ =>
        Kcl * refClosurePhaseCost d) →
      Meets ws prog torsoP ((refTorsoPhaseSpec ws C C').withCost fun d _ =>
        Kto * refTorsoPhaseCost d) →
      Meets ws prog prefP ((refPrefPhaseSpec ws).withCost fun d _ =>
        Kpr * refPrefPhaseCost d) →
      prog.procs[midP]? = some (refRefineMid expandP dfsP) →
      Meets ws prog expandP ((refExpandStageSpec ws).withCost fun d _ =>
        Kex * refExpandStageCost d) →
      (∀ (V : Type) [Fintype V] [DecidableEq V], Meets ws prog dfsP
        ((refDfsStageSpec (V := V) ws).withCost fun d _ => Kdf * refDfsStageCost d)) →
      prog.procs[backP]? = some (refRefineBack graftP rebuildP marksP) →
      prog.procs[graftP]? = some (refGraftStage marksP gcP) →
      Meets ws prog gcP ((refGraftComponentsSpec ws).withCost fun d _ => Kgc * refGraftCost d) →
      prog.procs[rebuildP]? = some (refRebuildStage clP witP) →
      (∀ c : ℕ, Meets ws prog clP
        ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
          (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
          K₁ * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1))) →
      (∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
        (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
        Meets ws prog witP
          ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
            (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
            (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
            K₂ * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) →
      Meets ws prog marksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ =>
        40 * nodes.length + 30) →
      Meets ws prog f ((refRefineSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  obtain ⟨Kf, hKf⟩ := refRefineFront_meetsO Kcl Kto Kpr
  obtain ⟨Km, hKm⟩ := refRefineMid_meetsO Kex Kdf
  exact ⟨refCoreK Kf Km Kgc K₁ K₂, fun hf hcore hdepth hset hfront hcl htorso hpref hmid hexp
    hdfs hback hgraft hgc hreb hclR hwit hmarks => refRefine_meets hf hcore
    (refDepthStage_meets hdepth (refDepthSet_meets hset)) (hKf hfront hcl htorso hpref)
    (hKm hmid hexp hdfs)
    (refRefineBack_meets hback (refGraftStage_meets hgraft hmarks hgc) hreb hclR hwit hmarks)
    le_rfl⟩

end RefRefineMain

end MinorDecomp.Dyn
