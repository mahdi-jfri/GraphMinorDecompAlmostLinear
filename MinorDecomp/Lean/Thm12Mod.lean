module

public import MinorDecomp.Lean.Thm12Imp
public import MinorDecomp.Lean.UnbrLeanMod
public import MinorDecomp.Lean.TangleUnbrAlgoDecompMod
public import MinorDecomp.Lean.BodlRecMod
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the modules of the step `𝒜`

The step `𝒜` (`thImp`, placed under the name `"imp"` that `bodlTail` calls) runs Main Lemmas 4.2
to 4.9. Most of the procedures it calls are already in modules: the hypergraph operations
(`hgOpsMod`), the local search of Lemma 11.2 (`connChipSeedMod`), the splits of the store
(`connChipDecompMod`), Main Lemma 4.9 (`ml49Mod`), and the procedures of Main Lemma 4.1
(`lfMod`, `bodlRecMod`, and others). This file adds the other three:

* `tdsMod`: Main Lemma 4.2, a tree decomposition turned into a store.
* `dwMod`: Main Lemmas 4.3 and 4.6, with the contraction of the store.
* `thMod`: the driver of Theorem 1.2. It reads the four constants of Main Lemmas 4.4, 4.5, 4.7
  and 4.8, and it calls these four lemmas by the names `n44`, `n45`, `n47` and `n48`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- **Main Lemma 4.2**: the procedures of the builder besides those of the store. -/
def tdsMod : Module String :=
  ⟨[("tdsCount", fun idx => tdsCount (idx "fill") (idx "centroidBagWt")
      (idx "centroidSubtreeSums")),
    ("tdsDirs", fun _ => tdsDirs),
    ("tdsFlags", fun _ => tdsFlags),
    ("tdsNb", fun _ => tdsNb),
    ("tdsFindZ", fun _ => tdsFindZ),
    ("tdsFindC", fun _ => tdsFindC),
    ("tdsBuckets", fun _ => tdsBuckets),
    ("tdsPrep", fun idx => tdsPrep (idx "tdsCount") (idx "tdsDirs") (idx "tdsFlags") (idx "tdsNb")
      (idx "tdsFindZ") (idx "tdsFindC") (idx "tdsBuckets")),
    ("tdsHasE", fun idx => tdsHasE (idx "fill")),
    ("tdsWrite2L", fun _ => tdsWrite2L),
    ("tdsStarHGLoop", fun idx => tdsStarHGLoop (idx "tdsWrite2L") (idx "hgAddEdge")
      (idx "hgAddIncList") (idx "sbdAddAdhList")),
    ("tdsStar", fun idx => tdsStar (idx "tdsStarArr") (idx "tdsStarHGLoop")),
    ("tdsStore", fun idx => tdsStore (idx "tdsHasE") (idx "tdsStar") (idx "affWrite")),
    ("tdsCopy", fun _ => tdsCopy),
    ("tdsSplitOne", fun idx => tdsSplitOne (idx "tdsCopy") (idx "sbdSplit")),
    ("tdsStep", fun idx => tdsStep (idx "tdsSplitOne")),
    ("tdsLoop", fun idx => tdsLoop (idx "tdsStep")),
    ("tdsWrite2", fun _ => tdsWrite2),
    ("tdsAtt", fun idx => tdsAtt (idx "tdsWrite2") (idx "cliqQuery"))]⟩

theorem tdsMod_noRand : tdsMod.NoRand := by
  intro q hq idx
  simp only [tdsMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | wram_no_rand
    | apply tdsCount_noRand
    | apply tdsDirs_noRand
    | apply tdsFlags_noRand
    | apply tdsNb_noRand
    | apply tdsFindZ_noRand
    | apply tdsFindC_noRand
    | apply tdsBuckets_noRand
    | apply tdsPrep_noRand
    | apply tdsHasE_noRand
    | apply tdsWrite2L_noRand
    | apply tdsStarHGLoop_noRand
    | apply tdsStar_noRand
    | apply tdsStore_noRand
    | apply tdsCopy_noRand
    | apply tdsSplitOne_noRand
    | apply tdsStep_noRand
    | apply tdsLoop_noRand
    | apply tdsWrite2_noRand
    | apply tdsAtt_noRand

/-- **Main Lemmas 4.3 and 4.6**: the down-well-linked decomposition (`dwLemma43`, with its two
runs of `dwMain`: one with the split of Lemma 4.3 (`dw…`) and one with the split by keys
(`sc…`)), the multiplicity step (`mu…`), the small adhesions (`sa…`), and the contraction of the
store (`sbdContractInto`). -/
def dwMod : Module String :=
  ⟨[("sbdMarkEdgeGlob", fun _ => sbdMarkEdgeGlob),
    ("sbdContractMoveLoop", fun idx => sbdContractMoveLoop (idx "sbdCopyEdgeGlob")
      (idx "sbdUnlinkHalf") (idx "sbdLinkHalf") (idx "hgAddEdge") (idx "hgDelEdge")),
    ("sbdContractFinalize", fun _ => sbdContractFinalize),
    ("sbdContractInto", fun idx => sbdContractInto (idx "sbdMarkEdgeGlob")
      (idx "sbdClearGlobMarks") (idx "sbdContractMoveLoop") (idx "sbdUnlinkHalf")
      (idx "hgDelEdge") (idx "sbdContractFinalize")),
    ("saBfs", fun _ => saBfs),
    ("saStep", fun idx => saStep (idx "sbdContractInto")),
    ("saLoop", fun idx => saLoop (idx "saStep")),
    ("saMain", fun idx => saMain (idx "saBfs") (idx "saLoop")),
    ("sbdSplitFamily", fun idx => sbdSplitFamily (idx "sbdSplit")),
    ("dwRoot", fun _ => dwRoot),
    ("dwPsKids", fun _ => dwPsKids),
    ("dwKidStep", fun idx => dwKidStep (idx "sbdContractInto")),
    ("dwKids", fun idx => dwKids (idx "dwKidStep")),
    ("pwSplit", fun idx => pwSplit (idx "copy")),
    ("pwTest", fun idx => DownWL.pwTest (idx "lsWl") (idx "pwSplit")),
    ("pwPart", fun idx => DownWL.pwPart (idx "pwTest")),
    ("dwSplitNode", fun idx => dwSplitNode (idx "dwCollect") (idx "pwPart")
      (idx "sbdSplitFamily")),
    ("dwCase3", fun idx => dwCase3 (idx "dwSplitNode")),
    ("dwStep", fun idx => dwStep (idx "dwPsKids") (idx "dwKids") (idx "dwCase3")),
    ("dwLoop", fun idx => dwLoop (idx "dwStep")),
    ("dwMain", fun idx => dwMain (idx "saBfs") (idx "dwLoop")),
    ("scVertKey", fun _ => scVertKey),
    ("scEdgeKey", fun idx => scEdgeKey (idx "scVertKey")),
    ("scKeys", fun idx => scKeys (idx "scEdgeKey")),
    ("scPairs", fun _ => scPairs),
    ("scEnds", fun _ => scEnds),
    ("scPart", fun idx => scPart (idx "hgInternalComps") (idx "scKeys") (idx "scPairs")
      (idx "adjBuild") (idx "scEnds") (idx "copy")),
    ("scSplitNode", fun idx => scSplitNode (idx "dwCollect") (idx "scPart")
      (idx "sbdSplitFamily")),
    ("scCase3", fun idx => dwCase3 (idx "scSplitNode")),
    ("scStep", fun idx => dwStep (idx "dwPsKids") (idx "dwKids") (idx "scCase3")),
    ("scLoop", fun idx => dwLoop (idx "scStep")),
    ("scMain", fun idx => dwMain (idx "saBfs") (idx "scLoop")),
    ("muNumEdge", fun _ => muNumEdge),
    ("muNum", fun idx => muNum (idx "muNumEdge")),
    ("muBkt", fun _ => muBkt),
    ("muRefine", fun idx => muRefine (idx "muBkt")),
    ("muCls", fun idx => muCls (idx "muNum") (idx "adjBuild") (idx "muRefine") (idx "fill")
      (idx "hgClearMarks")),
    ("muPair", fun idx => muPair (idx "sbdSplit")),
    ("muChain", fun idx => muChain (idx "muPair")),
    ("muRound", fun idx => muRound (idx "dwCollect") (idx "muCls") (idx "muChain") (idx "fill")),
    ("muTurn", fun idx => muTurn (idx "muRound")),
    ("muLoop", fun idx => muLoop (idx "muTurn")),
    ("muMain", fun idx => muMain (idx "saBfs") (idx "muLoop")),
    ("dwLemma43", fun idx => dwLemma43 (idx "dwRoot") (idx "scMain") (idx "muMain")
      (idx "dwMain"))]⟩

theorem dwMod_noRand : dwMod.NoRand := by
  intro q hq idx
  simp only [dwMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | wram_no_rand
    | apply saBfs_noRand
    | apply saStep_noRand
    | apply saLoop_noRand
    | apply saMain_noRand
    | apply dwPsKids_noRand
    | apply dwKidStep_noRand
    | apply dwKids_noRand
    | apply pwSplit_noRand
    | apply DownWL.pwTest_noRand
    | apply DownWL.pwPart_noRand
    | apply dwSplitNode_noRand
    | apply scSplitNode_noRand

/-- **The driver of Theorem 1.2**: the sizes (`thPar`), the steps of `thMid`, and the step `𝒜`
itself under the name `"imp"`. The constants `c44`, `c45`, `c47`, `c48` of Main Lemmas 4.4,
4.5, 4.7, 4.8 enter the sizes, and the four lemmas are called by the names `n44`, `n45`, `n47`,
`n48`. The module does not depend on `k`. -/
def thMod (c44 c45 c47 c48 : ℕ) (n44 n45 n47 n48 : String) : Module String :=
  ⟨[("thPow", fun _ => thPow),
    ("thRate", fun idx => thRate (idx "thPow")),
    ("thPa", fun idx => thPa (idx "thPow") c44 c45 c47),
    ("thPb", fun idx => thPb (idx "thPow")),
    ("thPc", fun idx => thPc (idx "thRate") c44 c45 c47 c48),
    ("thPd", fun idx => thPd (idx "thPow")),
    ("thPar", fun idx => thPar (idx "thPa") (idx "thPb") (idx "thPc") (idx "thPd")),
    ("thIso", fun _ => thIso),
    ("thStripG", fun idx => thStripG (idx "incBuild") (idx "thIso") (idx "elBuild")),
    ("thFilterBag", fun _ => thFilterBag),
    ("thRestrict", fun idx => thRestrict (idx "thFilterBag")),
    ("thLoadT", fun idx => thLoadT (idx "thRestrict") (idx "copy") (idx "incBuild")),
    ("thTdsMain", fun idx => thTdsMain (idx "tdsPrep") (idx "tdsStore") (idx "tdsLoop")),
    ("thTdsBuild", fun idx => thTdsBuild (idx "cliqInit") (idx "tdsAtt") (idx "thTdsMain")),
    ("thStore", fun idx => thStore (idx "sbdInit") (idx "thTdsBuild")),
    ("thDwStage", fun idx => thDwStage (idx "dwLemma43")),
    ("thSaStage", fun idx => thSaStage (idx "saMain")),
    ("thStages", fun idx => thStages (idx "thDwStage") (idx n44) (idx n45) (idx "thSaStage")
      (idx n47)),
    ("thCollect", fun _ => thCollect),
    ("thVMap", fun _ => thVMap),
    ("thTorso", fun idx => thTorso (idx "thCollect") (idx "lsPrimal") (idx "simpleShadow")
      (idx "thVMap") (idx "ml49") (idx "hgClearMarks")),
    ("thTorsos", fun idx => thTorsos (idx "thTorso")),
    ("thRest", fun idx => thRest (idx "thStages") (idx "thTorsos") (idx n48)),
    ("thCore", fun idx => thCore (idx "thLoadT") (idx "thStore") (idx "thRest")),
    ("thMid", fun idx => thMid (idx "thStripG") (idx "thCore") (idx "smOut")),
    ("imp", fun idx => thImp (idx "thPar") (idx "thMid"))]⟩

theorem thMod_noRand (c44 c45 c47 c48 : ℕ) (n44 n45 n47 n48 : String) :
    (thMod c44 c45 c47 c48 n44 n45 n47 n48).NoRand := by
  intro q hq idx
  simp only [thMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | wram_no_rand
    | apply thCollect_noRand

end MinorDecomp
