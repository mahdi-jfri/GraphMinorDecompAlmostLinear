module

public import MinorDecomp.Surface.MeshOrderProg
public import MinorDecomp.Drivers.SmallDecompMinorCheck
public import MinorDecomp.Drivers.SmallSocietyDigits
public import MinorDecomp.Drivers.SmallSocietyFlagConnected
public import MinorDecomp.Drivers.SmallSocietyFlags
public import MinorDecomp.Drivers.SmallSocietyOrbits
public import WordRAM.Std.Array
public import WordRAM.Std.Bfs
public import WordRAM.Std.Search
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the mesh order `M` of Lemma 10.9

This file links the program `meshOrder` (`Surface/MeshOrderProg.lean`) with all the procedures
it calls into one deterministic `Module String`, and proves that the entry `"mo:order"` meets
`meshOrderSpec` in every program that places the module (`meshOrderMod_meets`).

The procedures of the file are in `meshOrderMod`, with names that start with `mo:`. The minor
search and the planarity test come from `smallMinorMod` and `smallMinorCheckMod`
(`Drivers/SmallDecompMinorSearch.lean`), and the array, search and graph search procedures come
from `arrayMod`, `searchMod` and `bfsMod`. `meshOrderMod_meets` assumes that each of these
modules is placed. So a larger program that places these modules once can use it.
`meshOrderBundle` links all six modules.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- The procedures of the program of the mesh order. Names that do not start with `mo:` come
from `smallMinorMod`, `arrayMod`, `searchMod` and `bfsMod`. -/
def meshOrderMod : Module String :=
  ⟨[("mo:up", fun _ => writeUpPairs),
    ("mo:down", fun _ => writeDownPairs),
    ("mo:ring", fun _ => writeRingEdges),
    ("mo:letter", fun i => writeLetterPairs (i "mo:up") (i "mo:down")),
    ("mo:pairs", fun i => writeMeshPairs (i "mo:letter")),
    ("mo:mesh", fun i => writeMesh (i "mo:ring") (i "mo:up") (i "mo:pairs")),
    ("mo:count", fun _ => countOnes),
    ("mo:below", fun _ => checkedBelow),
    ("mo:orbit", fun _ => checkedFlagOrbit),
    ("mo:least", fun i => checkedLeastOrbitFlag (i "mo:orbit")),
    ("mo:orbitCount", fun i => checkedFlagOrbitCount (i "mo:least")),
    ("mo:genus", fun i => checkedEulerGenus (i "mo:orbitCount")),
    ("mo:row", fun i => checkedOrbitRow (i "mo:orbit")),
    ("mo:inj", fun i => checkedOrbitInj (i "mo:row")),
    ("mo:ends", fun i => checkedOrbitEnds (i "mo:orbit")),
    ("mo:color", fun _ => colorTest),
    ("mo:colorScan", fun i => scanDepthCandidates (i "mo:color") (i "sm:advanceDigit")),
    ("mo:adj", fun _ => buildFlagAdjacency),
    ("mo:dist", fun i => checkedFlagDistances (i "find")),
    ("mo:conn", fun i => checkedFlagConnectivity (i "mo:adj") (i "bfs") (i "mo:dist")),
    ("mo:map", fun i => embedMapTest (i "mo:below") (i "mo:genus") (i "mo:inj") (i "mo:ends")
      (i "mo:colorScan") (i "mo:conn") (i "fill")),
    ("mo:inv", fun _ => checkedFlagInvolution),
    ("mo:pair", fun _ => checkedFlagPair),
    ("mo:cand", fun i => embedCandTest (i "mo:inv") (i "mo:pair") (i "mo:map")),
    ("mo:scanEmbed", fun i => scanDepthCandidates (i "mo:cand") (i "sm:advanceDigit")),
    ("mo:embed", fun i => embedTest (i "fill") (i "mo:scanEmbed")),
    ("mo:word", fun i => wordTest (i "mo:count") (i "mo:embed") (i "mo:mesh") (i "sm:hasMinor")),
    ("mo:scanWord", fun i => scanDepthCandidates (i "mo:word") (i "sm:advanceDigit")),
    ("mo:scanLengths", fun i => scanDepthLengths (i "fill") (i "mo:scanWord")),
    ("mo:order", fun i => meshOrder (i "sm:planarTest") (i "mo:scanLengths"))]⟩

theorem meshOrderMod_noRand : meshOrderMod.NoRand := by
  unfold meshOrderMod; wram_no_rand

/-- The minor search of `smallMinorMod` meets its specification. -/
theorem smallMinorMod_hasMinor_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : smallMinorMod.Placed P idx) (hchk_mod : smallMinorCheckMod.Placed P idx)
    (harr : arrayMod.Placed P idx) :
    Meets w P (idx "sm:hasMinor") (hasMinorSearchSpec w) := by
  have hfill : P.procs[idx "fill"]? = some WordRAM.Std.fill :=
    arrayMod_get harr (by first | mem_step | simp [arrayMod])
  have hchk : Meets w P (idx "sm:checkMinor") (checkTaggedMinorSpec w) :=
    smallMinorCheckMod_placed_meets hchk_mod harr
  have hadv : Meets w P (idx "sm:advanceDigit") (advanceDigitArraySpec w) :=
    advanceDigitArray_meets (hpl "sm:advanceDigit" (fun _ => advanceDigitArray)
      (by first | mem_step | simp [smallMinorMod]))
  have hcand := checkMinorCand_meets (w := w) (hpl "sm:checkCand"
    (fun i => checkMinorCand (i "sm:checkMinor")) (by first | mem_step | simp [smallMinorMod])) hchk
  have hdepth := scanFirstCandidate_meets (hpl "sm:scanDepth"
    (fun i => scanDepthCandidates (i "sm:checkCand") (i "sm:advanceDigit"))
    (by first | mem_step | simp [smallMinorMod])) hcand hadv
  have hfirst := scanFirstAnswer_meets (hpl "sm:scanFirst"
    (fun i => scanFirstAnswer (i "fill") (i "sm:scanDepth")) (by first | mem_step | simp [smallMinorMod]))
    hfill hdepth
  exact hasMinorSearch_meets (hpl "sm:hasMinor" (fun i => hasMinorSearch (i "sm:scanFirst"))
    (by first | mem_step | simp [smallMinorMod])) hfirst

/-- The embedding test of `meshOrderMod` meets `embedTestSpec`. -/
theorem meshOrderMod_embed_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : meshOrderMod.Placed P idx) (hsm : smallMinorMod.Placed P idx)
    (harr : arrayMod.Placed P idx) (hbfs : bfsMod.Placed P idx)
    (hsearch : searchMod.Placed P idx) :
    Meets w P (idx "mo:embed") (embedTestSpec w) := by
  have hfill : P.procs[idx "fill"]? = some WordRAM.Std.fill :=
    arrayMod_get harr (by first | mem_step | simp [arrayMod])
  have hfind : P.procs[idx "find"]? = some WordRAM.Std.find :=
    hsearch.get (n := "find") (b := fun _ => WordRAM.Std.find) (by first | mem_step | simp [searchMod])
  have hBfsScan := bfsScan_meets (w := w)
    (hbfs.get (n := "bfsScan") (b := fun _ => WordRAM.Std.bfsScan) (by first | mem_step | simp [bfsMod]))
  have hBfs := bfs_meets (w := w)
    (hbfs.get (n := "bfs") (b := fun i => WordRAM.Std.bfs (i "bfsScan")) (by first | mem_step | simp [bfsMod]))
    hBfsScan
  have hadv : Meets w P (idx "sm:advanceDigit") (advanceDigitArraySpec w) :=
    advanceDigitArray_meets (hsm "sm:advanceDigit" (fun _ => advanceDigitArray)
      (by first | mem_step | simp [smallMinorMod]))
  have hBelow := checkedBelow_meets (w := w)
    (hpl.get (n := "mo:below") (b := fun _ => checkedBelow) (by first | mem_step | simp [meshOrderMod]))
  have hOrbit := checkedFlagOrbit_meets (w := w)
    (hpl.get (n := "mo:orbit") (b := fun _ => checkedFlagOrbit) (by first | mem_step | simp [meshOrderMod]))
  have hLeast := checkedLeastOrbitFlag_meets (hpl.get (n := "mo:least")
    (b := fun i => checkedLeastOrbitFlag (i "mo:orbit")) (by first | mem_step | simp [meshOrderMod])) hOrbit
  have hCount := checkedFlagOrbitCount_meets (hpl.get (n := "mo:orbitCount")
    (b := fun i => checkedFlagOrbitCount (i "mo:least")) (by first | mem_step | simp [meshOrderMod])) hLeast
  have hGenus := checkedEulerGenus_meets (hpl.get (n := "mo:genus")
    (b := fun i => checkedEulerGenus (i "mo:orbitCount")) (by first | mem_step | simp [meshOrderMod])) hCount
  have hRow := checkedOrbitRow_meets (hpl.get (n := "mo:row")
    (b := fun i => checkedOrbitRow (i "mo:orbit")) (by first | mem_step | simp [meshOrderMod])) hOrbit
  have hInj := checkedOrbitInj_meets (hpl.get (n := "mo:inj")
    (b := fun i => checkedOrbitInj (i "mo:row")) (by first | mem_step | simp [meshOrderMod])) hRow
  have hEnds := checkedOrbitEnds_meets (hpl.get (n := "mo:ends")
    (b := fun i => checkedOrbitEnds (i "mo:orbit")) (by first | mem_step | simp [meshOrderMod])) hOrbit
  have hColor := colorTest_meets (w := w)
    (hpl.get (n := "mo:color") (b := fun _ => colorTest) (by first | mem_step | simp [meshOrderMod]))
  have hColorScan := scanDepthCandidates_meets (hpl.get (n := "mo:colorScan")
    (b := fun i => scanDepthCandidates (i "mo:color") (i "sm:advanceDigit"))
    (by first | mem_step | simp [meshOrderMod])) hColor hadv
  have hAdj := buildFlagAdjacency_meets (w := w)
    (hpl.get (n := "mo:adj") (b := fun _ => buildFlagAdjacency) (by first | mem_step | simp [meshOrderMod]))
  have hDist := checkedFlagDistances_meets (w := w) (hpl.get (n := "mo:dist")
    (b := fun i => checkedFlagDistances (i "find")) (by first | mem_step | simp [meshOrderMod])) hfind
  have hConn := checkedFlagConnectivity_meets (hpl.get (n := "mo:conn")
    (b := fun i => checkedFlagConnectivity (i "mo:adj") (i "bfs") (i "mo:dist"))
    (by first | mem_step | simp [meshOrderMod])) hAdj hBfs hDist
  have hMap := embedMapTest_meets (hpl.get (n := "mo:map")
    (b := fun i => embedMapTest (i "mo:below") (i "mo:genus") (i "mo:inj") (i "mo:ends")
      (i "mo:colorScan") (i "mo:conn") (i "fill")) (by first | mem_step | simp [meshOrderMod]))
    hBelow hGenus hInj hEnds hColorScan hConn hfill
  have hInv := checkedFlagInvolution_meets (w := w)
    (hpl.get (n := "mo:inv") (b := fun _ => checkedFlagInvolution) (by first | mem_step | simp [meshOrderMod]))
  have hPair := checkedFlagPair_meets (w := w)
    (hpl.get (n := "mo:pair") (b := fun _ => checkedFlagPair) (by first | mem_step | simp [meshOrderMod]))
  have hCand := embedCandTest_meets (hpl.get (n := "mo:cand")
    (b := fun i => embedCandTest (i "mo:inv") (i "mo:pair") (i "mo:map"))
    (by first | mem_step | simp [meshOrderMod])) hInv hPair hMap
  have hScanE := scanDepthCandidates_meets (hpl.get (n := "mo:scanEmbed")
    (b := fun i => scanDepthCandidates (i "mo:cand") (i "sm:advanceDigit"))
    (by first | mem_step | simp [meshOrderMod])) hCand hadv
  exact embedTest_meets (hpl.get (n := "mo:embed")
    (b := fun i => embedTest (i "fill") (i "mo:scanEmbed")) (by first | mem_step | simp [meshOrderMod]))
    hfill hScanE

/-- The writer of the mesh in `meshOrderMod` meets `writeMeshSpec`. -/
theorem meshOrderMod_mesh_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : meshOrderMod.Placed P idx) :
    Meets w P (idx "mo:mesh") (writeMeshSpec w) := by
  have hUp := writeUpPairs_meets (w := w)
    (hpl.get (n := "mo:up") (b := fun _ => writeUpPairs) (by first | mem_step | simp [meshOrderMod]))
  have hDown := writeDownPairs_meets (w := w)
    (hpl.get (n := "mo:down") (b := fun _ => writeDownPairs) (by first | mem_step | simp [meshOrderMod]))
  have hRing := writeRingEdges_meets (w := w)
    (hpl.get (n := "mo:ring") (b := fun _ => writeRingEdges) (by first | mem_step | simp [meshOrderMod]))
  have hLetter := writeLetterPairs_meets (hpl.get (n := "mo:letter")
    (b := fun i => writeLetterPairs (i "mo:up") (i "mo:down")) (by first | mem_step | simp [meshOrderMod]))
    hUp hDown
  have hPairs := writeMeshPairs_meets (hpl.get (n := "mo:pairs")
    (b := fun i => writeMeshPairs (i "mo:letter")) (by first | mem_step | simp [meshOrderMod])) hLetter
  exact writeMesh_meets (hpl.get (n := "mo:mesh")
    (b := fun i => writeMesh (i "mo:ring") (i "mo:up") (i "mo:pairs")) (by first | mem_step | simp [meshOrderMod]))
    hRing hUp hPairs

/-- The program of the mesh order meets `meshOrderSpec` in every program that places
`meshOrderMod` and the five modules it calls. -/
theorem meshOrderMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : meshOrderMod.Placed P idx) (hsm : smallMinorMod.Placed P idx)
    (hchk : smallMinorCheckMod.Placed P idx) (harr : arrayMod.Placed P idx)
    (hbfs : bfsMod.Placed P idx) (hsearch : searchMod.Placed P idx) :
    Meets w P (idx "mo:order") (meshOrderSpec w) := by
  have hfill : P.procs[idx "fill"]? = some WordRAM.Std.fill :=
    arrayMod_get harr (by first | mem_step | simp [arrayMod])
  have hadv : Meets w P (idx "sm:advanceDigit") (advanceDigitArraySpec w) :=
    advanceDigitArray_meets (hsm "sm:advanceDigit" (fun _ => advanceDigitArray)
      (by first | mem_step | simp [smallMinorMod]))
  have hMinor := smallMinorMod_hasMinor_meets (w := w) hsm hchk harr
  have hPlanar := (smallMinorMod_placed_meets (w := w) hsm hchk harr).1
  have hEmbed := meshOrderMod_embed_meets (w := w) hpl hsm harr hbfs hsearch
  have hMesh := meshOrderMod_mesh_meets (w := w) hpl
  have hCount := countOnes_meets (w := w)
    (hpl.get (n := "mo:count") (b := fun _ => countOnes) (by first | mem_step | simp [meshOrderMod]))
  have hWord := wordTest_meets (hpl.get (n := "mo:word")
    (b := fun i => wordTest (i "mo:count") (i "mo:embed") (i "mo:mesh") (i "sm:hasMinor"))
    (by first | mem_step | simp [meshOrderMod])) hCount hEmbed hMesh hMinor
  have hScanW := scanDepthCandidates_meets (hpl.get (n := "mo:scanWord")
    (b := fun i => scanDepthCandidates (i "mo:word") (i "sm:advanceDigit"))
    (by first | mem_step | simp [meshOrderMod])) hWord hadv
  have hScanL := scanDepthLengths_meets (Cost := fun d : WordData w => wordTestCost d.H d.lim d.M)
    (hpl.get (n := "mo:scanLengths")
      (b := fun i => scanDepthLengths (i "fill") (i "mo:scanWord")) (by first | mem_step | simp [meshOrderMod]))
    hfill hScanW
  exact meshOrder_meets (hpl.get (n := "mo:order")
    (b := fun i => meshOrder (i "sm:planarTest") (i "mo:scanLengths")) (by first | mem_step | simp [meshOrderMod]))
    hPlanar hScanL

/-- The six modules of the program of the mesh order. -/
def meshOrderMods : List (Module String) :=
  [meshOrderMod, smallMinorMod, smallMinorCheckMod, arrayMod, bfsMod, searchMod]

/-- The program of the mesh order as one module. -/
def meshOrderBundle : Module String :=
  ⟨linkProcs meshOrderMods⟩

private theorem arrayMod_noRand : arrayMod.NoRand := by
  unfold arrayMod; wram_no_rand

private theorem bfsMod_noRand : bfsMod.NoRand := by
  unfold bfsMod; wram_no_rand

private theorem searchMod_noRand : searchMod.NoRand := by
  unfold searchMod; wram_no_rand

theorem meshOrderBundle_noRand : meshOrderBundle.NoRand := by
  intro q hq idx
  simp only [meshOrderBundle, meshOrderMods, linkProcs, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with ⟨m, rfl | rfl | rfl | rfl | rfl | rfl, hm⟩
  · exact meshOrderMod_noRand q hm idx
  · exact smallMinorMod_noRand q hm idx
  · exact smallMinorCheckMod_noRand q hm idx
  · exact arrayMod_noRand q hm idx
  · exact bfsMod_noRand q hm idx
  · exact searchMod_noRand q hm idx

end MinorDecomp
