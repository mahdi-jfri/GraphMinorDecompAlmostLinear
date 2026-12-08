module

public import MinorDecomp.Mso.ProgramAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Modules of `BagQuery`

This file defines the modules that make up `BagQuery`: `bagQueryStdMod`, `bagQueryRootMod`,
`bagQueryColorMod`, `bagQueryBuildMod` and `bagQueryAutoExecMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## 4. Modules -/

/-- Standard Word-RAM library procedures used by `BagQuery`. -/
def bagQueryStdMod : Module String :=
  ⟨[("prefixSums", fun _ => prefixSums),
    ("adjCount", fun _ => adjCount),
    ("adjFill", fun _ => adjFill),
    ("adjBuild", fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")),
    ("bfsScan", fun _ => bfsScan),
    ("bfs", fun idx => bfs (idx "bfsScan"))]⟩

/-- Tree-rooting procedures (`WramRoot`). -/
def bagQueryRootMod : Module String :=
  ⟨[("doubleEdges", fun _ => doubleEdges),
    ("computeParents", fun _ => computeParents),
    ("makeDepthPairs", fun _ => makeDepthPairs),
    ("rootTree", fun idx =>
      rootTree (idx "doubleEdges") (idx "adjBuild") (idx "bfs")
        (idx "computeParents") (idx "makeDepthPairs"))]⟩

/-- Parameter-free bag-coloring procedures (`WramColor`). -/
def bagQueryColorMod : Module String :=
  ⟨[("fillConst", fun _ => fillConst),
    ("findFreeColor", fun _ => findFreeColor),
    ("packBagCode", fun _ => packBagCode),
    ("markInherited", fun _ => markInherited),
    ("assignBorn", fun idx => assignBorn (idx "findFreeColor")),
    ("colorAllBags", fun idx =>
      colorAllBags (idx "fillConst") (idx "markInherited")
        (idx "assignBorn") (idx "packBagCode"))]⟩

/-- Parameter-free binary tree encoding builder procedures (`WramBuildTree`). -/
def bagQueryBuildMod : Module String :=
  ⟨[("attachEdges", fun _ => attachEdges),
    ("buildCombs", fun _ => buildCombs),
    ("fixSentinel", fun _ => fixSentinel),
    ("emitTreeEdges", fun _ => emitTreeEdges),
    ("orderBinaryTree", fun idx =>
      orderBinaryTree (idx "emitTreeEdges") (idx "adjBuild") (idx "bfs") (idx "makeDepthPairs")),
    ("buildTreeStage1A", fun idx =>
      buildTreeStage1A (idx "rootTree") (idx "fillConst") (idx "colorAllBags")),
    ("buildTreeStage1B", fun idx =>
      buildTreeStage1B (idx "attachEdges") (idx "buildCombs")),
    ("buildTreeStage1", fun idx =>
      buildTreeStage1 (idx "buildTreeStage1A") (idx "buildTreeStage1B")),
    ("buildTree", fun idx =>
      buildTree (idx "buildTreeStage1") (idx "fixSentinel") (idx "orderBinaryTree"))]⟩

/-- Parameter-free tree-automaton DP, witness recovery, and witness decoding procedures
(`WramAutomataDP`, `WramAutomataRecover`, `WramAutomata`, `ProgramAuto`). -/
def bagQueryAutoExecMod : Module String :=
  ⟨[("dpNode", fun _ => dpNode),
    ("dpBottomUp", fun idx => dpBottomUp (idx "dpNode")),
    ("findAccept", fun _ => findAccept),
    ("recoverNode", fun _ => recoverNode),
    ("recoverTopDown", fun idx => recoverTopDown (idx "recoverNode")),
    ("decodeOneSet", fun _ => decodeOneSet),
    ("decodeSets", fun idx => decodeSets (idx "decodeOneSet")),
    ("bagQueryExecAuto", fun idx =>
      bagQueryExecAuto (idx "dpBottomUp") (idx "findAccept")
        (idx "recoverTopDown") (idx "decodeSets"))]⟩

end MinorDecomp.Mso
