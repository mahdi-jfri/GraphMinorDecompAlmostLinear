module

public import MinorDecomp.Dyn.WramRefineDriverMain
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of `refRefine`

`refineDriverMod` lists the procedures of the refinement driver, from `"refRefine"` down to the
stages and their small helpers. Each procedure names its callees by string, so the module can be
placed next to the modules of the callees in any program. The callees outside the module are:

* `arrayMod` (`"copy"`, `"fill"`), `prefixEngineMod` (`"tdSetMarks"`, `"tdComputeDepths"`),
  `prefixDriverMod` (`"tdCollectApps"`, `"tdUpdateTopList"`, `"tdRebuildBottomUp"`) and
  `witPrefixMod` (`"witTdRebuildBottomUp"`), for the marks, the depths and the two rebuilds;
* `zetaNodeMod` (`"zetaDPOnTD"`) and `zetaTraceMod` (`"zetaTraceback"`), for the closure DP;
* `refineTorsoMod` (`"refExtractTorso"`), `leanShallowMod` (`"tdLeanToShallow"`, `"tdWriteHdr9"`)
  and `shrinkDriverMod` (`"tdBfsOrders"`, `"tdPlaceAllEdges"`), for the torso and its
  decomposition;
* `refinePrefProfMod` (`"refInitPrefProfs"`), `refineSubsetMod` (`"refRemapAllBags"`),
  `refineExpandMod` (`"refExpandAllSubsets"`) and `refineDfsMod` (`"refLazyDfsStep"`), for the
  profiles, the expansion and the search;
* `"refGraftComponents"`, the graft, which meets `refGraftComponentsSpec`.

`refRefine_meetsO` (`WramRefineDriverMain`) is the cost theorem of `"refRefine"` from the
procedures of this module and the specifications of the callees. `refineDriverMod_meetsO` puts
the stages together for a placed module. Its constant comes first, before the word size, the
program and the placement, so a caller can use it in a contract with one constant. The callees in
`arrayMod`, `prefixEngineMod` and `leanShallowMod` come from their bodies. Each other callee is a
hypothesis with the cost of its specification times one given constant `Kx`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp MinorDecomp.Mso

section RefineDriverMod

/-- The procedures of the refinement driver `refRefine`. -/
def refineDriverMod : Module String :=
  ⟨[
    ("refRefine", fun i => refRefine (i "refRefineCore")),
    ("refRefineCore", fun i => refRefineCore (i "refDepthStage") (i "refRefineFront")
      (i "refRefineMid") (i "refRefineBack")),
    ("refDepthStage", fun i => refDepthStage (i "refDepthSet")),
    ("refDepthSet", fun _ => refDepthSet),
    ("refRefineFront", fun i => refRefineFront (i "refClosurePhase") (i "refTorsoPhase")
      (i "refPrefPhase")),
    ("refClosurePhase", fun i => refClosurePhase (i "refPrepStage") (i "refZetaCfgBuild")
      (i "refClosureZetaRun")),
    ("refPrepStage", fun i => refPrepStage (i "tdCollectApps") (i "tdSetMarks") (i "copy")),
    ("refZetaCfgBuild", fun i => refZetaCfgBuild (i "refPow") (i "refEvalScr")),
    ("refPow", fun _ => refPow),
    ("refEvalScr", fun _ => refEvalScr),
    ("refClosureZetaRun", fun i => refClosureZetaRun (i "refZetaStage")),
    ("refZetaStage", fun i => refZetaStage (i "zetaDPOnTD") (i "zetaTraceback")),
    ("refTorsoPhase", fun i => refTorsoPhase (i "refExtractTorso") (i "refShallowStage")
      (i "refLookupStage")),
    ("refShallowStage", fun i => refShallowStage (i "fill") (i "tdLeanToShallow")),
    ("refLookupStage", fun i => refLookupStage (i "tdBfsOrders") (i "tdComputeDepths")
      (i "tdUpdateTopList") (i "fill") (i "tdPlaceAllEdges")),
    ("refPrefPhase", fun i => refPrefPhase (i "refMapPrefBags") (i "refInitPrefProfs")),
    ("refMapPrefBags", fun i => refMapPrefBags (i "refMapBagRow")),
    ("refMapBagRow", fun _ => refMapBagRow),
    ("refRefineMid", fun i => refRefineMid (i "refExpandStage") (i "refDfsStage")),
    ("refExpandStage", fun i => refExpandStage (i "refRemapAllBags") (i "refExpandAllSubsets")
      (i "tdWriteHdr9")),
    ("refDfsStage", fun i => refDfsStage (i "copy") (i "refDfsLoop")),
    ("refDfsLoop", fun i => refDfsLoop (i "refLazyDfsStep")),
    ("refRefineBack", fun i => refRefineBack (i "refGraftStage") (i "refRebuildStage")
      (i "tdSetMarks")),
    ("refGraftStage", fun i => refGraftStage (i "tdSetMarks") (i "refGraftComponents")),
    ("refRebuildStage", fun i => refRebuildStage (i "tdRebuildBottomUp")
      (i "witTdRebuildBottomUp"))
  ]⟩

theorem refineDriverMod_noRand : refineDriverMod.NoRand := by
  unfold refineDriverMod
  wram_no_rand

set_option maxHeartbeats 1000000 in
/-- **The cost of `"refRefine"`, with one constant first.** For the callees outside the modules
of this file, each with the cost of its specification times the given constant `Kx`, there is a
constant `K` such that, for every word size, program and placement of `refineDriverMod`,
`arrayMod`, `prefixEngineMod`, `leanShallowMod` and `refineSubsetMod`, the procedure
`"refRefine"` meets `refRefineSpec ws C C' K` with `K * d.credits` credits. The constant does not
depend on the word size, the program, the placement or the pair `C`, `C'`. -/
theorem refineDriverMod_meetsO (Kx : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ} {leanName : String} {C : ℕ → ℕ}
      {C' : ℕ},
      refineDriverMod.Placed prog idx → arrayMod.Placed prog idx →
      prefixEngineMod.Placed prog idx → (leanShallowMod leanName).Placed prog idx →
      refineSubsetMod.Placed prog idx →
      Meets ws prog (idx "tdCollectApps") ((tdCollectAppsSpec ws).withCost
        fun (_, W, _, _, _) _ => Kx * (W.length + 1)) →
      (∀ (V : Type) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "zetaDPOnTD") ((zetaDPOnTDSpec (V := V) ws).withCost fun d _ =>
          Kx * (d.ordV.length *
            zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap +
            d.ctx.cfg.tabCap + 1))) →
      (∀ (V : Type) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "zetaTraceback") ((zetaTracebackSpec (V := V) ws).withCost fun d _ =>
          Kx * (d.ordV.length * zetaTraceStepCost d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c
            d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 1))) →
      Meets ws prog (idx "refExtractTorso") ((refExtractTorsoSpec ws).withCost fun d _ =>
        Kx * (d.base.order.length *
          (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) +
          d.xToV.length + d.base.capRaw + 1)) →
      Meets ws prog (idx "tdLeanToShallow") ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
        Kx * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) →
      Meets ws prog (idx "tdBfsOrders") ((tdBfsOrdersSpec ws).withCost fun d _ =>
        Kx * (d.ms + 1)) →
      Meets ws prog (idx "tdUpdateTopList") ((tdUpdateTopListSpec ws).withCost fun d _ =>
        Kx * (d.nodes.length * (d.B * d.B + 1) + 1)) →
      Meets ws prog (idx "tdPlaceAllEdges") ((tdPlaceAllEdgesSpec ws).withCost fun d _ =>
        Kx * (d.G0.m * (d.B + 1) + 1)) →
      Meets ws prog (idx "refInitPrefProfs") ((refInitPrefProfsSpec ws).withCost fun d _ =>
        Kx * (d.pref.length * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 1)) →
      Meets ws prog (idx "refExpandAllSubsets") ((refExpandAllSubsetsSpec ws).withCost
        fun d _ => Kx * (d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1)) →
      (∀ (V : Type) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "refLazyDfsStep") ((refLazyDfsStepSpec (V := V) ws).withCost
          fun d _ => Kx * refComputeProfCost d.ro.c d.ro.ell)) →
      Meets ws prog (idx "refGraftComponents") ((refGraftComponentsSpec ws).withCost
        fun d _ => Kx * refGraftCost d) →
      (∀ c : ℕ, Meets ws prog (idx "tdRebuildBottomUp")
        ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
          (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
          Kx * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1))) →
      (∀ (ℓ₀ numColors n : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
        (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
        Meets ws prog (idx "witTdRebuildBottomUp")
          ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
            (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
            (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
            Kx * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) →
      Meets ws prog (idx "refRefine") ((refRefineSpec ws C C' K).withCost fun d _ =>
        K * d.credits) := by
  obtain ⟨Kpre, hKpre⟩ := refPrepStage_meetsO Kx 40 27
  obtain ⟨Kcfg, hKcfg⟩ := refZetaCfgBuild_meetsO
  obtain ⟨Kzs, hKzs⟩ := refZetaStage_meetsO.{0} Kx Kx
  obtain ⟨Krun, hKrun⟩ := refClosureZetaRun_meetsO.{0} Kzs
  obtain ⟨Kcl, hKcl⟩ := refClosurePhase_meetsO Kpre Kcfg Krun
  obtain ⟨Ksh, hKsh⟩ := refShallowStage_meetsO 24 Kx
  obtain ⟨Klk, hKlk⟩ := refLookupStage_meetsO Kx 100 Kx 24 Kx
  obtain ⟨Kto, hKto⟩ := refTorsoPhase_meetsO Kx Ksh Klk
  obtain ⟨Kmap, hKmap⟩ := refMapPrefBags_meetsO
  obtain ⟨Kpp, hKpp⟩ := refPrefPhase_meetsO Kmap Kx
  obtain ⟨Krm, hKrm⟩ := refRemapAllBags_meetsO
  obtain ⟨Kex, hKex⟩ := refExpandStage_meetsO Krm Kx
  obtain ⟨Kdl, hKdl⟩ := refDfsLoop_meetsO.{0} Kx
  obtain ⟨Kds, hKds⟩ := refDfsStage_meetsO.{0} 27 Kdl
  obtain ⟨K, hK⟩ := refRefine_meetsO Kcl Kto Kpp Kex Kds Kx Kx Kx
  refine ⟨K, fun {ws prog idx leanName C C'} hdm ha he hls hsub hcol hdp htr htor hlean hbfs
    htop hplace hinit hexpA hstep hgc hclR hwit => ?_⟩
  -- the callees in `arrayMod`, `prefixEngineMod` and `leanShallowMod`, by their bodies
  have hfill : Meets ws prog (idx "fill") ((fillSpec ws).withCost fun x _ =>
      24 * (x.1.length + 1)) :=
    (WordRAM.Std.fill_meets (w := ws) (ha "fill" (fun _ => WordRAM.Std.fill)
      (by first | mem_step | simp [arrayMod]))).withCost_mono fun x _ => by wr_omega
  have hcopy : Meets ws prog (idx "copy") ((copySpec ws).withCost fun x _ =>
      27 * (x.1.length + 1)) :=
    (WordRAM.Std.copy_meets (w := ws) (ha "copy" (fun _ => WordRAM.Std.copy)
      (by first | mem_step | simp [arrayMod]))).withCost_mono fun x _ => by wr_omega
  have hmarks := tdSetMarks_meets (ws := ws)
    (he "tdSetMarks" (fun _ => tdSetMarks) (by first | mem_step | simp [prefixEngineMod]))
  have hmarks' : Meets ws prog (idx "tdSetMarks") ((tdSetMarksSpec ws).withCost
      fun (nodes, _, _) _ => 40 * (nodes.length + 1)) :=
    hmarks.withCost_mono fun x _ => by rcases x with ⟨nodes, _, _⟩; dsimp only; wr_omega
  have hdep : Meets ws prog (idx "tdComputeDepths") ((tdComputeDepthsSpec ws).withCost
      fun (_, order, _, _) _ => 100 * (order.length + 1)) :=
    (tdComputeDepths_meets (ws := ws) (he "tdComputeDepths" (fun _ => tdComputeDepths)
      (by first | mem_step | simp [prefixEngineMod]))).withCost_mono fun x _ => by
        rcases x with ⟨_, order, _, _⟩; dsimp only; wr_omega
  have hhdr := hls "tdWriteHdr9" (fun _ => tdWriteHdr9) (by first | mem_step | simp [leanShallowMod])
  -- the closure phase, from the bodies of `refineDriverMod`
  have hprep := hKpre (hdm "refPrepStage" (fun i => refPrepStage (i "tdCollectApps")
    (i "tdSetMarks") (i "copy")) (by first | mem_step | simp [refineDriverMod])) hcol hmarks' hcopy
  have hcfg := hKcfg (ws := ws) (hdm "refZetaCfgBuild" (fun i => refZetaCfgBuild (i "refPow")
    (i "refEvalScr")) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refPow" (fun _ => refPow) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refEvalScr" (fun _ => refEvalScr) (by first | mem_step | simp [refineDriverMod]))
  have hzeta := hKzs (hdm "refZetaStage" (fun i => refZetaStage (i "zetaDPOnTD")
    (i "zetaTraceback")) (by first | mem_step | simp [refineDriverMod])) hdp htr
  have hrun := hKrun (hdm "refClosureZetaRun" (fun i => refClosureZetaRun (i "refZetaStage"))
    (by first | mem_step | simp [refineDriverMod])) hzeta
  have hclos := hKcl (hdm "refClosurePhase" (fun i => refClosurePhase (i "refPrepStage")
    (i "refZetaCfgBuild") (i "refClosureZetaRun")) (by first | mem_step | simp [refineDriverMod])) hprep hcfg hrun
  -- the torso phase
  have hsh := refShallowStage_keep (hKsh (hdm "refShallowStage" (fun i => refShallowStage
    (i "fill") (i "tdLeanToShallow")) (by first | mem_step | simp [refineDriverMod])) hfill hlean)
  have hlk := hKlk (hdm "refLookupStage" (fun i => refLookupStage (i "tdBfsOrders")
    (i "tdComputeDepths") (i "tdUpdateTopList") (i "fill") (i "tdPlaceAllEdges"))
    (by first | mem_step | simp [refineDriverMod])) hbfs hdep htop hfill hplace
  have htorso := hKto (hdm "refTorsoPhase" (fun i => refTorsoPhase (i "refExtractTorso")
    (i "refShallowStage") (i "refLookupStage")) (by first | mem_step | simp [refineDriverMod])) htor hsh hlk
  -- the prefix phase
  have hmap := hKmap (ws := ws) (hdm "refMapPrefBags" (fun i => refMapPrefBags (i "refMapBagRow"))
    (by first | mem_step | simp [refineDriverMod])) (hdm "refMapBagRow" (fun _ => refMapBagRow)
    (by first | mem_step | simp [refineDriverMod]))
  have hpref := hKpp (hdm "refPrefPhase" (fun i => refPrefPhase (i "refMapPrefBags")
    (i "refInitPrefProfs")) (by first | mem_step | simp [refineDriverMod])) hmap hinit
  -- the expansion and the search
  have hexp := hKex (hdm "refExpandStage" (fun i => refExpandStage (i "refRemapAllBags")
    (i "refExpandAllSubsets") (i "tdWriteHdr9")) (by first | mem_step | simp [refineDriverMod])) (hKrm hsub)
    hexpA hhdr
  have hloop := hKdl (hdm "refDfsLoop" (fun i => refDfsLoop (i "refLazyDfsStep"))
    (by first | mem_step | simp [refineDriverMod])) hstep
  have hdfs := hKds (hdm "refDfsStage" (fun i => refDfsStage (i "copy") (i "refDfsLoop"))
    (by first | mem_step | simp [refineDriverMod])) hcopy hloop
  -- the driver
  exact hK (hdm "refRefine" (fun i => refRefine (i "refRefineCore")) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refRefineCore" (fun i => refRefineCore (i "refDepthStage") (i "refRefineFront")
      (i "refRefineMid") (i "refRefineBack")) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refDepthStage" (fun i => refDepthStage (i "refDepthSet")) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refDepthSet" (fun _ => refDepthSet) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refRefineFront" (fun i => refRefineFront (i "refClosurePhase") (i "refTorsoPhase")
      (i "refPrefPhase")) (by first | mem_step | simp [refineDriverMod]))
    hclos htorso hpref
    (hdm "refRefineMid" (fun i => refRefineMid (i "refExpandStage") (i "refDfsStage"))
      (by first | mem_step | simp [refineDriverMod]))
    hexp hdfs
    (hdm "refRefineBack" (fun i => refRefineBack (i "refGraftStage") (i "refRebuildStage")
      (i "tdSetMarks")) (by first | mem_step | simp [refineDriverMod]))
    (hdm "refGraftStage" (fun i => refGraftStage (i "tdSetMarks") (i "refGraftComponents"))
      (by first | mem_step | simp [refineDriverMod]))
    hgc
    (hdm "refRebuildStage" (fun i => refRebuildStage (i "tdRebuildBottomUp")
      (i "witTdRebuildBottomUp")) (by first | mem_step | simp [refineDriverMod]))
    hclR hwit hmarks

end RefineDriverMod

end MinorDecomp.Dyn
