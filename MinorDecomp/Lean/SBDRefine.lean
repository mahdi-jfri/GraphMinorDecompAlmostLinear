module

public import MinorDecomp.Lean.SBDReplace
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement of a stored superbranch decomposition by a set (Korhonen, Lemma 8.6)

Korhonen, Lemma 8.6 (`lem:superbdalgrefinebyrefiset`): given a superbranch decomposition `𝒯`
and a refinement set `{𝒯_t}_{t ∈ Y}` with `adhsize(𝒯_t) < k`, the decomposition `𝒯 ◁ {𝒯_t}`
can be computed in time `O((k + adhsize(𝒯)) · ‖G‖)`. The proof calls Lemma 8.5 for each
`t ∈ Y` in turn.

The program `sbdRefineBySet` is that loop. Each call replaces one target node, and
`isReplacedState_other_torsoHGraph_eq` shows that the torsos of the other targets do not change,
so the later calls still get a decomposition of their torso. `tangleUnbrRefine_meets`
(`TangleUnbrAlgoRefine.lean`) proves the loop.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Korhonen, Lemma 8.6 (`lem:superbdalgrefinebyrefiset`): `sbdRefineBySet` -/

/-- Sequentially replace every target node `targets[0..count-1]` in `sbdDescP` with the
corresponding refinement store `refs[0..count-1]`, using scratch buffers `nodeMapP` and `qBufP`. -/
wram_def sbdRefineBySet (replaceNodeP : ℕ)
    (sbdDescP, targetsP, refsP, count, nodeMapP, qBufP) {
  i := 0
  while i < count {
    t := mem[targetsP + i]
    stDescP := mem[refsP + i]
    rNew := replaceNodeP(sbdDescP, t, stDescP, nodeMapP, qBufP)
    i := i + 1
  }
  return 0
}

/-- Input bundle for **Korhonen, Lemma 8.6 (`lem:superbdalgrefinebyrefiset`)**. -/
structure RefineBySetIn where
  L : SBDLayout
  G : HGraph ℕ ℕ
  S0 : SBDState
  k : ℕ
  targets : List ℕ
  refs : List (SBDLayout × SBDState)
  nodeMap0 : List ℕ
  qBuf0 : List ℕ

/-- Suffix sum of a per-refinement quantity over indices `i ≤ j < refs.length`. -/
def refSuffixSum (refs : List (SBDLayout × SBDState)) (f : SBDState → ℕ) (i : ℕ) : ℕ :=
  ((refs.drop i).map (fun p => f p.2)).sum

lemma refSuffixSum_step (refs : List (SBDLayout × SBDState)) (f : SBDState → ℕ) {i : ℕ}
    (hi : i < refs.length) :
    refSuffixSum refs f i = f (refs[i]'hi).2 + refSuffixSum refs f (i + 1) := by
  unfold refSuffixSum
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

/-- Cumulative headroom predicate ensuring `S` has enough remaining capacity and word-size
headroom for all refinements at indices `≥ i`. -/
def RefineHeadroom (I : RefineBySetIn) (w i : ℕ) (S : SBDState) : Prop :=
  let sumV := refSuffixSum I.refs (fun St => St.vNext) i
  let sumN := refSuffixSum I.refs (fun St => countIntNodes St St.nodeNext) i
  let sumTE := refSuffixSum I.refs (fun St => countIntEdges St St.teNext) i
  let sumA := refSuffixSum I.refs (fun St => sumIntEdgeAdh St St.teNext) i
  let sumE := refSuffixSum I.refs (fun St => 2 * countIntEdges St St.teNext + countLeaves St St.nodeNext) i
  let sumI := refSuffixSum I.refs (fun St => 2 * sumIntEdgeAdh St St.teNext + sumLeafDstInc St St.nodeNext) i
  S.vNext + sumV ≤ S.hg.capV ∧
  S.nodeNext + sumN ≤ S.capN ∧
  S.teNext + sumTE ≤ S.capTE ∧
  S.adhNext + sumA ≤ S.capA ∧
  S.hg.edgeNext + sumE ≤ S.hg.capE ∧
  S.hg.incNext + sumI ≤ S.hg.capI ∧
  S.hg.numEdges + 2 * sumTE + 1 < 2 ^ w ∧
  S.hg.totalInc + sumI < 2 ^ w ∧
  (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + sumE + 1 < 2 ^ w) ∧
  2 * (S.teNext + sumTE) < 2 ^ w

end MinorDecomp
