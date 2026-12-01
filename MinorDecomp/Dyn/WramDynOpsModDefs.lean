module

public import MinorDecomp.Dyn.DynMSO2Main
public import MinorDecomp.Dyn.WramDynInit
public import MinorDecomp.Dyn.WramDynInitArrays
public import MinorDecomp.Dyn.WramDynInitCalc
public import MinorDecomp.Dyn.WramDynInitHdr
public import MinorDecomp.Dyn.WramDynInitReb
public import MinorDecomp.Dyn.WramDynInitSetup
public import MinorDecomp.Dyn.WramDynAddEdge
public import MinorDecomp.Dyn.WramDynAddEdgeFast
public import MinorDecomp.Dyn.WramDynAddEdgeMath
public import MinorDecomp.Dyn.WramPlaceEdgeH
public import MinorDecomp.Dyn.WramDynDelEdge
public import MinorDecomp.Dyn.WramDynFlipColor
public import MinorDecomp.Dyn.WramDynQuery
public import MinorDecomp.Dyn.WramStrengthenDriver
public import MinorDecomp.Dyn.WramShrinkDriver
public import MinorDecomp.Dyn.WramDynOpsUnifDta
public import MinorDecomp.Dyn.WramDynOpsUnifCl2
public import MinorDecomp.Dyn.WramZetaNode
public import MinorDecomp.Dyn.WramZetaTrace
public import MinorDecomp.Dyn.WramRefineTorso
public import MinorDecomp.Dyn.WramRefinePrefProf
public import MinorDecomp.Dyn.WramRefineExpand
public import MinorDecomp.Dyn.WramRefineDFS4
public import MinorDecomp.Dyn.WramRefineDriverMod
public import MinorDecomp.Dyn.WramImproveHeightMod
public import MinorDecomp.Dyn.WramRefineGraftMod

/-!
# Linked Operations Module Definition and Structural Facts (`WramDynOpsModDefs`)

Defines `dynInitHelperMod`, `dynOpsEntryMod`, `dynOpsModules`, and
`dynOpsMod (leanName evalName : String) : Module String`, linking all deterministic Word-RAM
procedures for initialization, witness DTA compilation, closure and witness automata with prefix
rebuilds, the refinement driver and its graft (`refineDriverMod`, `refineGraftMod`), edge
strengthening (`strengthenDriverMod "refRefine"`), tree-decomposition shrinking
(`shrinkDriverMod` and its `leanShallowMod leanName` / `graphExtractMod` / `prefixEngineMod`
dependencies), and dynamic update/query entry points.

Proves the structural fields of `DynOpsFacts dynOpsMod`:
* entry membership (`dynOpsMod_init_mem`, `dynOpsMod_addEdge_mem`, `dynOpsMod_delEdge_mem`,
  `dynOpsMod_flipColor_mem`, `dynOpsMod_query_mem`),
* pairwise distinct procedure names (`dynOpsMod_names_nodup`),
* reserved-prefix freedom (`dynOpsMod_nameFree`),
* determinism (`dynOpsMod_noRand`), and
* sub-module placement projection (`dynOpsMod_sub_placed`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Module Definitions (`dynInitHelperMod`, `dynOpsEntryMod`, `dynOpsMod`) -/

section ModuleDefs

/-- Deterministic Word-RAM sub-module containing `dynInit` and all its dedicated initialization
helpers. Calls `evalName` for the computable linear-factor evaluator `Mfun`. -/
def dynInitHelperMod (evalName : String) : Module String :=
  ⟨[
    ("dynLog2", fun _ => dynLog2),
    ("dynFindSeqLen", fun _ => dynFindSeqLen),
    ("dynComputePotConst", fun i => dynComputePotConst (i "dtaPow") (i "dynLog2")),
    ("dynComputeShrinkScr", fun _ => dynComputeShrinkScr),
    ("dynComputeRefTab", fun i => dynComputeRefTab (i "dtaPow") (i "refEvalScr")),
    ("dynComputeRefScrFac", fun i => dynComputeRefScrFac (i "dtaPow") (i "dynComputeRefTab")),
    ("dynMax", fun _ => dynMax),
    ("dynWriteHdrScalars", fun i => dynWriteHdrScalars (i "dtaPow") (i "dynLog2")
      (i "dynFindSeqLen") (i "dynComputePotConst") (i "dynComputeShrinkScr")
      (i "dynComputeRefScrFac") (i "dynMax")),
    ("dynWriteHdrPtrs1", fun _ => dynWriteHdrPtrs1),
    ("dynWriteHdrPtrs2", fun i => dynWriteHdrPtrs2 (i "dtaPow")),
    ("dynInitWriteHdr", fun i => dynInitWriteHdr (i "dynWriteHdrScalars")
      (i "dynWriteHdrPtrs1") (i "dynWriteHdrPtrs2")),
    ("dynInitCtxs", fun i => dynInitCtxs (i "dtaPow") (i "copy")),
    ("dynInitFreeStack", fun _ => dynInitFreeStack),
    ("dynInitEmptyArrays", fun i => dynInitEmptyArrays (i "fill") (i "tdInitEmptyTree")
      (i "tdInitEmptyStats") (i "dynInitFreeStack")),
    ("dynInitRevOrder", fun _ => dynInitRevOrder),
    ("dynInitRunRebuilds", fun i => dynInitRunRebuilds (i "dynInitRevOrder")
      (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp")),
    ("dynInitFinalize", fun i => dynInitFinalize (i "dynInitCtxs")
      (i "dynInitEmptyArrays") (i "dynInitRunRebuilds")),
    ("dynInit", fun i => dynInit (i evalName) (i "compileWitnessDTA")
      (i "dynInitWriteHdr") (i "dynInitFinalize"))
  ]⟩

/-- Deterministic Word-RAM sub-module containing the update and query operations (`dynAddEdge`,
`dynDelEdge`, `dynFlipColor`, `dynQuery`) and their heap-indexed helpers. -/
def dynOpsEntryMod (_leanName : String) : Module String :=
  ⟨[
    ("tdPathToRootH", fun _ => tdPathToRootH),
    ("dynClearEdgeH", fun i => dynClearEdgeH (i "clIdxOf")),
    ("dynCheckSharedBagH", fun i => dynCheckSharedBagH (i "clIdxOf")),
    ("dynAddEdgeFast", fun i => dynAddEdgeFast (i "dynCheckSharedBagH") (i "tdPlaceEdgeH")
      (i "tdPathToRootH") (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp")),
    ("dynAddEdge", fun i => dynAddEdge (i "dynAddEdgeFast")
      (i "dynStrengthen") (i "dynImproveHeight")),
    ("dynDelEdge", fun i => dynDelEdge (i "dynClearEdgeH") (i "tdPathToRootH")
      (i "tdRebuildBottomUp") (i "witTdRebuildBottomUp")),
    ("dynFlipColor", fun i => dynFlipColor (i "tdFlipVertexColor") (i "tdPathToRootH")
      (i "witTdRebuildBottomUp")),
    ("dynQuery", fun i => dynQuery (i "witExtract"))
  ]⟩

/-- Ordered list of sub-modules linked into `dynOpsMod leanName evalName`. -/
def dynOpsModules (leanName evalName : String) : List (Module String) :=
  [ arrayMod,
    adjMod,
    bfsMod,
    typSeqMod,
    clCoreMod,
    clTorsoMod,
    clAutMod,
    clAutWrapMod,
    prefixEngineMod,
    prefixDataMod "clAutEvalWrap",
    prefixDriverMod "tdRecomputeNode",
    witnessAutMod,
    witnessEvalMod,
    witPrefixMod,
    dynTDMod,
    tdDecodeBagsMod,
    tdDecodeTreeMod,
    tdBinarizeMod,
    leanInitMod,
    shallowTDMod,
    shallowDriverMod,
    leanShallowMod leanName,
    graphExtractMod,
    shrinkDriverMod,
    dtaCompileCoreMod,
    bkCoreMod,
    bkChecksMod,
    bkProjectMod,
    bkSetMod,
    bkTransMod,
    zetaDPMod,
    zetaHelpersMod,
    zetaEvalMod,
    zetaStepMod,
    zetaNodeMod,
    zetaTraceMod,
    refineDedupMod,
    refineTorsoMod,
    refinePrefProfMod,
    refineMod,
    refineSubsetMod,
    refineExpandMod,
    heightImproveMod,
    improveHeightMod,
    blockageMod,
    profileDfsMod,
    refineDfsHelpMod,
    refineDfsMod,
    refineDriverMod,
    refineGraftMod,
    strengthenDriverMod "refRefine",
    dynInitHelperMod evalName,
    dynOpsEntryMod leanName ]

/-- **Linked deterministic operations module for the dynamic MSO₂ data structure**,
parameterized by the external procedure names `leanName` (for `[Lean]`) and `evalName` (for the
computable linear-factor evaluator `Mfun`). -/
def dynOpsMod (leanName evalName : String) : Module String :=
  ⟨linkProcs (dynOpsModules leanName evalName)⟩

end ModuleDefs

/-! ## Section 2: Names, Distinctness, Prefix-Freedom, Determinism, and Placement -/

section StructuralFacts

private theorem leanShallowMod_names (leanName : String) :
    (leanShallowMod leanName).names =
      ["tdWriteHdr8", "tdInitSentinels3", "tdAllocBinArrays", "tdLeanCallDecode",
       "tdLeanBfsBin", "tdLeanBinStage", "tdWriteHdr9", "tdLeanRcPrepA",
       "tdLeanRcPrepB", "tdLeanRcPrep", "tdLeanRcRun", "tdLeanRcStage",
       "tdLeanToShallow"] := rfl

private theorem dynInitHelperMod_names (evalName : String) :
    (dynInitHelperMod evalName).names =
      ["dynLog2", "dynFindSeqLen", "dynComputePotConst", "dynComputeShrinkScr",
       "dynComputeRefTab", "dynComputeRefScrFac", "dynMax", "dynWriteHdrScalars",
       "dynWriteHdrPtrs1", "dynWriteHdrPtrs2", "dynInitWriteHdr", "dynInitCtxs",
       "dynInitFreeStack", "dynInitEmptyArrays", "dynInitRevOrder", "dynInitRunRebuilds",
       "dynInitFinalize", "dynInit"] := rfl

private theorem dynOpsEntryMod_names (leanName : String) :
    (dynOpsEntryMod leanName).names =
      ["tdPathToRootH", "dynClearEdgeH", "dynCheckSharedBagH",
       "dynAddEdgeFast", "dynAddEdge", "dynDelEdge", "dynFlipColor", "dynQuery"] := rfl

private def dynOpsNamesG1 : List String :=
  arrayMod.names ++ adjMod.names ++ bfsMod.names ++ typSeqMod.names ++ clCoreMod.names ++
  clTorsoMod.names

private def dynOpsNamesG2 : List String :=
  clAutMod.names ++ clAutWrapMod.names ++ prefixEngineMod.names ++
  (prefixDataMod "clAutEvalWrap").names ++ (prefixDriverMod "tdRecomputeNode").names

private def dynOpsNamesG3 : List String :=
  witnessAutMod.names ++ witnessEvalMod.names ++ witPrefixMod.names ++ dynTDMod.names

private def dynOpsNamesG4 : List String :=
  tdDecodeBagsMod.names ++ tdDecodeTreeMod.names ++ tdBinarizeMod.names ++
  leanInitMod.names ++ shallowTDMod.names ++ shallowDriverMod.names ++
  (leanShallowMod "").names ++ graphExtractMod.names ++ shrinkDriverMod.names

private def dynOpsNamesG5 : List String :=
  dtaCompileCoreMod.names

private def dynOpsNamesG7 : List String :=
  bkCoreMod.names ++ bkChecksMod.names ++ bkProjectMod.names

private def dynOpsNamesG8 : List String :=
  bkSetMod.names ++ bkTransMod.names ++ zetaDPMod.names ++ zetaHelpersMod.names ++
  zetaEvalMod.names

private def dynOpsNamesG9 : List String :=
  zetaStepMod.names ++ zetaNodeMod.names ++ zetaTraceMod.names

private def dynOpsNamesG10 : List String :=
  refineDedupMod.names ++ refineTorsoMod.names ++ refinePrefProfMod.names ++
  refineMod.names ++ refineSubsetMod.names ++ refineExpandMod.names ++
  heightImproveMod.names ++ improveHeightMod.names

private def dynOpsNamesG11 : List String :=
  blockageMod.names ++ profileDfsMod.names ++ refineDfsHelpMod.names ++
  refineDfsMod.names ++ refineDriverMod.names

private def dynOpsNamesG12 : List String :=
  refineGraftMod.names

private def dynOpsNamesG6 : List String :=
  (strengthenDriverMod "refRefine").names ++ (dynInitHelperMod "").names ++
  (dynOpsEntryMod "").names

private def dynOpsNameGroups : List (List String) :=
  [dynOpsNamesG5, dynOpsNamesG1, dynOpsNamesG2, dynOpsNamesG3, dynOpsNamesG4,
   dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9, dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12,
   dynOpsNamesG6]

private theorem dynOpsMod_names_eq (leanName evalName : String) :
    (dynOpsMod leanName evalName).names =
      dynOpsNamesG1 ++ dynOpsNamesG2 ++ dynOpsNamesG3 ++ dynOpsNamesG4 ++
      dynOpsNamesG5 ++ dynOpsNamesG7 ++ dynOpsNamesG8 ++ dynOpsNamesG9 ++
      dynOpsNamesG10 ++ dynOpsNamesG11 ++ dynOpsNamesG12 ++ dynOpsNamesG6 := by
  simp only [dynOpsMod, dynOpsModules, dynOpsNamesG1, dynOpsNamesG2, dynOpsNamesG3,
    dynOpsNamesG4, dynOpsNamesG5, dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9,
    dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6, Module.names, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.append_assoc]
  have h0 : (leanShallowMod leanName).procs.map Prod.fst =
      (leanShallowMod "").procs.map Prod.fst :=
    (leanShallowMod_names leanName).trans (leanShallowMod_names "").symm
  have h1 : (dynInitHelperMod evalName).procs.map Prod.fst =
      (dynInitHelperMod "").procs.map Prod.fst :=
    (dynInitHelperMod_names evalName).trans (dynInitHelperMod_names "").symm
  have h2 : (dynOpsEntryMod leanName).procs.map Prod.fst =
      (dynOpsEntryMod "").procs.map Prod.fst :=
    (dynOpsEntryMod_names leanName).trans (dynOpsEntryMod_names "").symm
  rw [h0, h1, h2]

theorem dynOpsMod_init_mem (leanName evalName : String) :
    "dynInit" ∈ (dynOpsMod leanName evalName).names := by
  rw [dynOpsMod_names_eq]
  exact List.mem_append_right _ (by
    unfold dynOpsNamesG6
    exact List.mem_append_left _ (List.mem_append_right _ (by rw [dynInitHelperMod_names]; decide)))

theorem dynOpsMod_addEdge_mem (leanName evalName : String) :
    "dynAddEdge" ∈ (dynOpsMod leanName evalName).names := by
  rw [dynOpsMod_names_eq]
  exact List.mem_append_right _ (by
    unfold dynOpsNamesG6
    exact List.mem_append_right _ (by rw [dynOpsEntryMod_names]; decide))

theorem dynOpsMod_delEdge_mem (leanName evalName : String) :
    "dynDelEdge" ∈ (dynOpsMod leanName evalName).names := by
  rw [dynOpsMod_names_eq]
  exact List.mem_append_right _ (by
    unfold dynOpsNamesG6
    exact List.mem_append_right _ (by rw [dynOpsEntryMod_names]; decide))

theorem dynOpsMod_flipColor_mem (leanName evalName : String) :
    "dynFlipColor" ∈ (dynOpsMod leanName evalName).names := by
  rw [dynOpsMod_names_eq]
  exact List.mem_append_right _ (by
    unfold dynOpsNamesG6
    exact List.mem_append_right _ (by rw [dynOpsEntryMod_names]; decide))

theorem dynOpsMod_query_mem (leanName evalName : String) :
    "dynQuery" ∈ (dynOpsMod leanName evalName).names := by
  rw [dynOpsMod_names_eq]
  exact List.mem_append_right _ (by
    unfold dynOpsNamesG6
    exact List.mem_append_right _ (by rw [dynOpsEntryMod_names]; decide))

private theorem nodup_flatten {gs : List (List String)}
    (h1 : ∀ g ∈ gs, g.Nodup)
    (h2 : gs.Pairwise fun g₁ g₂ => ∀ x ∈ g₁, ∀ y ∈ g₂, x ≠ y) :
    gs.flatten.Nodup := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatten_cons, List.nodup_append]
    simp only [List.pairwise_cons] at h2
    refine ⟨h1 g List.mem_cons_self, ih (fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg')) h2.2, ?_⟩
    intro x hx y hy
    obtain ⟨g', hg', hy'⟩ := List.mem_flatten.mp hy
    exact h2.1 g' hg' x hx y hy'

set_option maxRecDepth 4096 in
private theorem disj_g5 :
    ∀ g ∈ [dynOpsNamesG1, dynOpsNamesG2, dynOpsNamesG3, dynOpsNamesG4, dynOpsNamesG7, dynOpsNamesG8,
      dynOpsNamesG9, dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG5, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g1 :
    ∀ g ∈ [dynOpsNamesG2, dynOpsNamesG3, dynOpsNamesG4, dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9,
      dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG1, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g2 :
    ∀ g ∈ [dynOpsNamesG3, dynOpsNamesG4, dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9,
      dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG2, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g3 :
    ∀ g ∈ [dynOpsNamesG4, dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9, dynOpsNamesG10,
      dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG3, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g4 :
    ∀ g ∈ [dynOpsNamesG7, dynOpsNamesG8, dynOpsNamesG9, dynOpsNamesG10, dynOpsNamesG11,
      dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG4, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g7 :
    ∀ g ∈ [dynOpsNamesG8, dynOpsNamesG9, dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12,
      dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG7, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g8 :
    ∀ g ∈ [dynOpsNamesG9, dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG8, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g9 :
    ∀ g ∈ [dynOpsNamesG10, dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG9, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g10 :
    ∀ g ∈ [dynOpsNamesG11, dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG10, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g11 :
    ∀ g ∈ [dynOpsNamesG12, dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG11, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem disj_g12 :
    ∀ g ∈ [dynOpsNamesG6],
      ∀ x ∈ dynOpsNamesG12, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl; decide

private theorem nodup_groups : dynOpsNameGroups.flatten.Nodup := by
  have h5 : dynOpsNamesG5.Nodup := dtaCompileCoreMod_names_nodup
  have h1 : dynOpsNamesG1.Nodup := by decide
  have h2 : dynOpsNamesG2.Nodup := by decide
  have h3 : dynOpsNamesG3.Nodup := by decide
  have h4 : dynOpsNamesG4.Nodup := by decide
  have h7 : dynOpsNamesG7.Nodup := by decide
  have h8 : dynOpsNamesG8.Nodup := by decide
  have h9 : dynOpsNamesG9.Nodup := by decide
  have h10 : dynOpsNamesG10.Nodup := by decide
  have h11 : dynOpsNamesG11.Nodup := by decide
  have h12 : dynOpsNamesG12.Nodup := refineGraftMod_names_nodup
  have h6 : dynOpsNamesG6.Nodup := by decide
  refine nodup_flatten ?_ ?_
  · intro g hg
    simp only [dynOpsNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h5, h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h6]
  · simp only [dynOpsNameGroups, List.pairwise_cons, List.Pairwise.nil, and_true]
    exact ⟨disj_g5, disj_g1, disj_g2, disj_g3, disj_g4, disj_g7, disj_g8, disj_g9, disj_g10,
      disj_g11, disj_g12, fun _ h => False.elim (List.not_mem_nil h)⟩

theorem dynOpsMod_names_nodup (leanName evalName : String) :
    (dynOpsMod leanName evalName).names.Nodup := by
  rw [dynOpsMod_names_eq]
  have hperm : (dynOpsNamesG1 ++ dynOpsNamesG2 ++ dynOpsNamesG3 ++ dynOpsNamesG4 ++
      dynOpsNamesG5 ++ dynOpsNamesG7 ++ dynOpsNamesG8 ++ dynOpsNamesG9 ++
      dynOpsNamesG10 ++ dynOpsNamesG11 ++ dynOpsNamesG12 ++ dynOpsNamesG6).Perm
        dynOpsNameGroups.flatten := by
    simp only [dynOpsNameGroups, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    have hp := List.perm_append_comm (l₁ := dynOpsNamesG1 ++ (dynOpsNamesG2 ++
      (dynOpsNamesG3 ++ dynOpsNamesG4))) (l₂ := dynOpsNamesG5)
    have h1 := hp.append_right (dynOpsNamesG7 ++ (dynOpsNamesG8 ++
      (dynOpsNamesG9 ++ (dynOpsNamesG10 ++ (dynOpsNamesG11 ++ (dynOpsNamesG12 ++
        dynOpsNamesG6))))))
    simpa only [List.append_assoc] using h1
  exact hperm.nodup_iff.mpr nodup_groups

theorem dynOpsMod_nameFree (leanName evalName x : String)
    (hx : x ∈ (dynOpsMod leanName evalName).names) : DynMSO2NameFree x := by
  have f1 : ∀ y ∈ dynOpsNamesG1, DynMSO2NameFree y := by decide
  have f2 : ∀ y ∈ dynOpsNamesG2, DynMSO2NameFree y := by decide
  have f3 : ∀ y ∈ dynOpsNamesG3, DynMSO2NameFree y := by decide
  have f4 : ∀ y ∈ dynOpsNamesG4, DynMSO2NameFree y := by decide
  have f5 : ∀ y ∈ dynOpsNamesG5, DynMSO2NameFree y := by decide
  have f7 : ∀ y ∈ dynOpsNamesG7, DynMSO2NameFree y := by decide
  have f8 : ∀ y ∈ dynOpsNamesG8, DynMSO2NameFree y := by decide
  have f9 : ∀ y ∈ dynOpsNamesG9, DynMSO2NameFree y := by decide
  have f10 : ∀ y ∈ dynOpsNamesG10, DynMSO2NameFree y := by decide
  have f11 : ∀ y ∈ dynOpsNamesG11, DynMSO2NameFree y := by decide
  have f12 : ∀ y ∈ dynOpsNamesG12, DynMSO2NameFree y := by decide
  have f6 : ∀ y ∈ dynOpsNamesG6, DynMSO2NameFree y := by decide
  rw [dynOpsMod_names_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact f1 x h
  · exact f2 x h
  · exact f3 x h
  · exact f4 x h
  · exact f5 x h
  · exact f7 x h
  · exact f8 x h
  · exact f9 x h
  · exact f10 x h
  · exact f11 x h
  · exact f12 x h
  · exact f6 x h

private theorem arrayMod_noRand_local : arrayMod.NoRand := by
  unfold arrayMod; wram_no_rand

private theorem adjMod_noRand_local : adjMod.NoRand := by
  unfold adjMod; wram_no_rand

private theorem bfsMod_noRand_local : bfsMod.NoRand := by
  unfold bfsMod; wram_no_rand

private theorem dynInitHelperMod_noRand (evalName : String) :
    (dynInitHelperMod evalName).NoRand := by
  unfold dynInitHelperMod; wram_no_rand

private theorem dynOpsEntryMod_noRand (leanName : String) :
    (dynOpsEntryMod leanName).NoRand := by
  unfold dynOpsEntryMod; wram_no_rand

theorem dynOpsMod_noRand (leanName evalName : String) :
    (dynOpsMod leanName evalName).NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [dynOpsModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact arrayMod_noRand_local q hqm idx
  · exact adjMod_noRand_local q hqm idx
  · exact bfsMod_noRand_local q hqm idx
  · exact typSeqMod_noRand q hqm idx
  · exact clCoreMod_noRand q hqm idx
  · exact clTorsoMod_noRand q hqm idx
  · exact clAutMod_noRand q hqm idx
  · exact clAutWrapMod_noRand q hqm idx
  · exact prefixEngineMod_noRand q hqm idx
  · exact prefixDataMod_noRand "clAutEvalWrap" q hqm idx
  · exact prefixDriverMod_noRand "tdRecomputeNode" q hqm idx
  · exact witnessAutMod_noRand q hqm idx
  · exact witnessEvalMod_noRand q hqm idx
  · exact witPrefixMod_noRand q hqm idx
  · exact dynTDMod_noRand q hqm idx
  · exact tdDecodeBagsMod_noRand q hqm idx
  · exact tdDecodeTreeMod_noRand q hqm idx
  · exact tdBinarizeMod_noRand q hqm idx
  · exact leanInitMod_noRand q hqm idx
  · exact shallowTDMod_noRand q hqm idx
  · exact shallowDriverMod_noRand q hqm idx
  · exact leanShallowMod_noRand leanName q hqm idx
  · exact graphExtractMod_noRand q hqm idx
  · exact shrinkDriverMod_noRand q hqm idx
  · exact dtaCompileCoreMod_noRand q hqm idx
  · exact bkCoreMod_noRand q hqm idx
  · exact bkChecksMod_noRand q hqm idx
  · exact bkProjectMod_noRand q hqm idx
  · exact bkSetMod_noRand q hqm idx
  · exact bkTransMod_noRand q hqm idx
  · exact zetaDPMod_noRand q hqm idx
  · exact zetaHelpersMod_noRand q hqm idx
  · exact zetaEvalMod_noRand q hqm idx
  · exact zetaStepMod_noRand q hqm idx
  · exact zetaNodeMod_noRand q hqm idx
  · exact zetaTraceMod_noRand q hqm idx
  · exact refineDedupMod_noRand q hqm idx
  · exact refineTorsoMod_noRand q hqm idx
  · exact refinePrefProfMod_noRand q hqm idx
  · exact refineMod_noRand q hqm idx
  · exact refineSubsetMod_noRand q hqm idx
  · exact refineExpandMod_noRand q hqm idx
  · exact heightImproveMod_noRand q hqm idx
  · exact improveHeightMod_noRand q hqm idx
  · exact blockageMod_noRand q hqm idx
  · exact profileDfsMod_noRand q hqm idx
  · exact refineDfsHelpMod_noRand q hqm idx
  · exact refineDfsMod_noRand q hqm idx
  · exact refineDriverMod_noRand q hqm idx
  · exact refineGraftMod_noRand q hqm idx
  · exact strengthenDriverMod_noRand "refRefine" q hqm idx
  · exact dynInitHelperMod_noRand evalName q hqm idx
  · exact dynOpsEntryMod_noRand leanName q hqm idx

/-- Any sub-module of `dynOpsModules leanName evalName` is placed whenever `dynOpsMod` is. -/
theorem dynOpsMod_sub_placed {leanName evalName : String} {prog : Program} {idx : String → ℕ}
    (hpl : (dynOpsMod leanName evalName).Placed prog idx)
    (m : Module String) (hm : m ∈ dynOpsModules leanName evalName) :
    m.Placed prog idx :=
  fun name body hmem => hpl name body (List.mem_flatMap.mpr ⟨m, hm, hmem⟩)

end StructuralFacts

end MinorDecomp.Dyn
