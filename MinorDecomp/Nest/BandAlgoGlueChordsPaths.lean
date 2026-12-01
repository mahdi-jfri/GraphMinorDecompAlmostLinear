/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsArc
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import WordRAM.Sep.Tactic

/-!
# Glue Procedures for Chord Pieces: Cross Chord Paths

Deterministic Word-RAM procedure `lcCrossChordPaths` (`lcCrossChordPaths_meets`) for
`lcBuildChordPieces`.

Builds `ringMask = markListMask nG Ci.verts`, radial path cut/landing indices `axA..ayB` and
`fXA..fYB`, the avoiding cycle arcs `arcG_ex` and `arcW_ex`, and the joined chord paths `pathW1`
and `pathW2` at level `3n + 2`, matching `letterCrossSphereDet` in
`O(|Ci| + |radXa| + |radYa| + |radXb| + |radYb| + 1)`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

@[expose] public section

/-- Build `pathW1` and `pathW2` at level `ex = 3n + 2` (`letterCrossSphereDet`),
writing their vertex and edge lists into `(pW1V, pW1E)` and `(pW2V, pW2E)` and their edge counts
`[|pathW1.edges|, |pathW2.edges|]` into `pOutLen` (2 words). Returns `|pathW1.edges|`. -/
wram_def lcCrossChordPaths (setSlice lastInMask findCut cycleArc joinPath : ℕ)
    (nG, pCiV, pCiE, lenCi, pOmM,
     pRXaV, lenRXa, pRXaE, pRYaV, lenRYa, pRYaE,
     pRXbV, lenRXb, pRXbE, pRYbV, lenRYb, pRYbE,
     pRingM, pArcGV, pArcGE, pArcWV, pArcWE,
     pW1V, pW1E, pW2V, pW2E, pOutLen) {
  r0 := setSlice(pCiV, 0, lenCi, pRingM, nG, 1)
  axA := lastInMask(pRingM, pRXaV, lenRXa)
  ayA := lastInMask(pRingM, pRYaV, lenRYa)
  axB := lastInMask(pRingM, pRXbV, lenRXb)
  ayB := lastInMask(pRingM, pRYbV, lenRYb)
  fXA := findCut(pRXaV, lenRXa, pOmM)
  fYA := findCut(pRYaV, lenRYa, pOmM)
  fXB := findCut(pRXbV, lenRXb, pOmM)
  fYB := findCut(pRYbV, lenRYb, pOmM)
  uA := mem[pRXaV + axA]
  vA := mem[pRYaV + ayA]
  uB := mem[pRXbV + axB]
  vB := mem[pRYbV + ayB]
  laG := cycleArc(pCiV, pCiE, lenCi, uB, vA, uA, vB, pArcGV, pArcGE)
  laW := cycleArc(pCiV, pCiE, lenCi, vB, uA, uB, vA, pArcWV, pArcWE)
  eW1 := joinPath(pRYaV, pRYaE, ayA, fYA, pArcGV, pArcGE, laG, pRXbV, pRXbE, axB, fXB, pW1V, pW1E)
  eW2 := joinPath(pRXaV, pRXaE, axA, fXA, pArcWV, pArcWE, laW, pRYbV, pRYbE, ayB, fYB, pW2V, pW2E)
  mem[pOutLen + 0] := eW1
  mem[pOutLen + 1] := eW2
  return eW1
}

/-- Input of `lcCrossChordPaths`. -/
structure CrossChordPathsInput where
  nG : ℕ
  Ci : Cycle
  omMask : List ℕ
  radXa : Path
  radYa : Path
  radXb : Path
  radYb : Path
  capW1V : ℕ
  capW1E : ℕ
  capW2V : ℕ
  capW2E : ℕ

/-- Specification of `lcCrossChordPaths`: writes `pathW1` and `pathW2` matching
`letterCrossSphereDet`. -/
def lcCrossChordPathsSpec (w : ℕ) : Spec CrossChordPathsInput where
  pre := fun x args =>
    ⨆ (pCiV : ℕ) (pCiE : ℕ) (pOmM : ℕ)
      (pRXaV : ℕ) (pRXaE : ℕ) (pRYaV : ℕ) (pRYaE : ℕ)
      (pRXbV : ℕ) (pRXbE : ℕ) (pRYbV : ℕ) (pRYbE : ℕ)
      (pRingM : ℕ) (pArcGV : ℕ) (pArcGE : ℕ) (pArcWV : ℕ) (pArcWE : ℕ)
      (pW1V : ℕ) (pW1E : ℕ) (pW2V : ℕ) (pW2E : ℕ) (pOutLen : ℕ),
      let rMask := markListMask x.nG x.Ci.verts
      let axA := lastIdxInMask rMask x.radXa.verts
      let ayA := lastIdxInMask rMask x.radYa.verts
      let axB := lastIdxInMask rMask x.radXb.verts
      let ayB := lastIdxInMask rMask x.radYb.verts
      let fXA := bandCutDet x.radXa x.omMask
      let fYA := bandCutDet x.radYa x.omMask
      let fXB := bandCutDet x.radXb x.omMask
      let fYB := bandCutDet x.radYb x.omMask
      let uA := x.radXa.verts.getD axA 0
      let vA := x.radYa.verts.getD ayA 0
      let uB := x.radXb.verts.getD axB 0
      let vB := x.radYb.verts.getD ayB 0
      let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
      let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
      let pW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
      let pW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
      ⌜args = [x.nG, pCiV, pCiE, x.Ci.verts.length, pOmM,
          pRXaV, x.radXa.verts.length, pRXaE, pRYaV, x.radYa.verts.length, pRYaE,
          pRXbV, x.radXb.verts.length, pRXbE, pRYbV, x.radYb.verts.length, pRYbE,
          pRingM, pArcGV, pArcGE, pArcWV, pArcWE, pW1V, pW1E, pW2V, pW2E, pOutLen] ∧
        x.Ci.edges.length = x.Ci.verts.length ∧ 0 < x.Ci.verts.length ∧
        (∀ v ∈ x.radXa.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radYa.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radXb.verts, v < x.nG ∧ v < x.omMask.length) ∧
        (∀ v ∈ x.radYb.verts, v < x.nG ∧ v < x.omMask.length) ∧
        axA ≤ fXA ∧ fXA < x.radXa.verts.length ∧ fXA ≤ x.radXa.edges.length ∧
        ayA ≤ fYA ∧ fYA < x.radYa.verts.length ∧ fYA ≤ x.radYa.edges.length ∧
        axB ≤ fXB ∧ fXB < x.radXb.verts.length ∧ fXB ≤ x.radXb.edges.length ∧
        ayB ≤ fYB ∧ fYB < x.radYb.verts.length ∧ fYB ≤ x.radYb.edges.length ∧
        uA ∈ x.Ci.verts ∧ vA ∈ x.Ci.verts ∧ uB ∈ x.Ci.verts ∧ vB ∈ x.Ci.verts ∧
        pW1.verts.length ≤ x.capW1V ∧ pW1.edges.length ≤ x.capW1E ∧
        pW2.verts.length ≤ x.capW2V ∧ pW2.edges.length ≤ x.capW2E ∧
        pCiV + x.Ci.verts.length < 2 ^ w ∧ pCiE + x.Ci.verts.length < 2 ^ w ∧
        pOmM + x.omMask.length < 2 ^ w ∧ pRingM + x.nG < 2 ^ w ∧
        pRXaV + x.radXa.verts.length < 2 ^ w ∧ pRXaE + x.radXa.edges.length < 2 ^ w ∧
        pRYaV + x.radYa.verts.length < 2 ^ w ∧ pRYaE + x.radYa.edges.length < 2 ^ w ∧
        pRXbV + x.radXb.verts.length < 2 ^ w ∧ pRXbE + x.radXb.edges.length < 2 ^ w ∧
        pRYbV + x.radYb.verts.length < 2 ^ w ∧ pRYbE + x.radYb.edges.length < 2 ^ w ∧
        pArcGV + x.Ci.verts.length + 1 < 2 ^ w ∧ pArcGE + x.Ci.verts.length < 2 ^ w ∧
        pArcWV + x.Ci.verts.length + 1 < 2 ^ w ∧ pArcWE + x.Ci.verts.length < 2 ^ w ∧
        pW1V + x.capW1V < 2 ^ w ∧ pW1E + x.capW1E < 2 ^ w ∧
        pW2V + x.capW2V < 2 ^ w ∧ pW2E + x.capW2E < 2 ^ w ∧ pOutLen + 2 < 2 ^ w ∧
        2 * x.Ci.verts.length + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pCiV x.Ci.verts * Assn.list pCiE x.Ci.edges * Assn.list pOmM x.omMask *
      Assn.list pRXaV x.radXa.verts * Assn.list pRXaE x.radXa.edges *
      Assn.list pRYaV x.radYa.verts * Assn.list pRYaE x.radYa.edges *
      Assn.list pRXbV x.radXb.verts * Assn.list pRXbE x.radXb.edges *
      Assn.list pRYbV x.radYb.verts * Assn.list pRYbE x.radYb.edges *
      Assn.free pRingM x.nG *
      Assn.free pArcGV (x.Ci.verts.length + 1) * Assn.free pArcGE x.Ci.verts.length *
      Assn.free pArcWV (x.Ci.verts.length + 1) * Assn.free pArcWE x.Ci.verts.length *
      Assn.free pW1V x.capW1V * Assn.free pW1E x.capW1E *
      Assn.free pW2V x.capW2V * Assn.free pW2E x.capW2E * Assn.free pOutLen 2
  post := fun x args ret =>
    ⨆ (pCiV : ℕ) (pCiE : ℕ) (pOmM : ℕ)
      (pRXaV : ℕ) (pRXaE : ℕ) (pRYaV : ℕ) (pRYaE : ℕ)
      (pRXbV : ℕ) (pRXbE : ℕ) (pRYbV : ℕ) (pRYbE : ℕ)
      (pRingM : ℕ) (pArcGV : ℕ) (pArcGE : ℕ) (pArcWV : ℕ) (pArcWE : ℕ)
      (pW1V : ℕ) (pW1E : ℕ) (pW2V : ℕ) (pW2E : ℕ) (pOutLen : ℕ),
      let rMask := markListMask x.nG x.Ci.verts
      let axA := lastIdxInMask rMask x.radXa.verts
      let ayA := lastIdxInMask rMask x.radYa.verts
      let axB := lastIdxInMask rMask x.radXb.verts
      let ayB := lastIdxInMask rMask x.radYb.verts
      let fXA := bandCutDet x.radXa x.omMask
      let fYA := bandCutDet x.radYa x.omMask
      let fXB := bandCutDet x.radXb x.omMask
      let fYB := bandCutDet x.radYb x.omMask
      let uA := x.radXa.verts.getD axA 0
      let vA := x.radYa.verts.getD ayA 0
      let uB := x.radXb.verts.getD axB 0
      let vB := x.radYb.verts.getD ayB 0
      let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
      let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
      let pW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
      let pW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
      ⌜args = [x.nG, pCiV, pCiE, x.Ci.verts.length, pOmM,
          pRXaV, x.radXa.verts.length, pRXaE, pRYaV, x.radYa.verts.length, pRYaE,
          pRXbV, x.radXb.verts.length, pRXbE, pRYbV, x.radYb.verts.length, pRYbE,
          pRingM, pArcGV, pArcGE, pArcWV, pArcWE, pW1V, pW1E, pW2V, pW2E, pOutLen] ∧
        ret = pW1.edges.length⌝ *
      Assn.list pCiV x.Ci.verts * Assn.list pCiE x.Ci.edges * Assn.list pOmM x.omMask *
      Assn.list pRXaV x.radXa.verts * Assn.list pRXaE x.radXa.edges *
      Assn.list pRYaV x.radYa.verts * Assn.list pRYaE x.radYa.edges *
      Assn.list pRXbV x.radXb.verts * Assn.list pRXbE x.radXb.edges *
      Assn.list pRYbV x.radYb.verts * Assn.list pRYbE x.radYb.edges *
      Assn.list pRingM rMask *
      Assn.list pArcGV arcG.verts * Assn.block (pArcGV + arcG.verts.length) (x.Ci.verts.length + 1 - arcG.verts.length) *
      Assn.list pArcGE arcG.edges * Assn.block (pArcGE + arcG.edges.length) (x.Ci.verts.length - arcG.edges.length) *
      Assn.list pArcWV arcW.verts * Assn.block (pArcWV + arcW.verts.length) (x.Ci.verts.length + 1 - arcW.verts.length) *
      Assn.list pArcWE arcW.edges * Assn.block (pArcWE + arcW.edges.length) (x.Ci.verts.length - arcW.edges.length) *
      Assn.list pW1V pW1.verts * Assn.free (pW1V + pW1.verts.length) (x.capW1V - pW1.verts.length) *
      Assn.list pW1E pW1.edges * Assn.free (pW1E + pW1.edges.length) (x.capW1E - pW1.edges.length) *
      Assn.list pW2V pW2.verts * Assn.free (pW2V + pW2.verts.length) (x.capW2V - pW2.verts.length) *
      Assn.list pW2E pW2.edges * Assn.free (pW2E + pW2.edges.length) (x.capW2E - pW2.edges.length) *
      Assn.list pOutLen [pW1.edges.length, pW2.edges.length]

/-- Cost of `lcCrossChordPaths`: linear in `|Ci| + |radXa| + |radYa| + |radXb| + |radYb| + 1`. -/
def lcCrossChordPathsCost (x : CrossChordPathsInput) : ℕ :=
  2200 * x.Ci.verts.length +
    400 * (x.radXa.verts.length + x.radYa.verts.length + x.radXb.verts.length + x.radYb.verts.length) + 2600

end

private lemma list_set2_eq (a b : ℕ) :
    ((List.replicate 2 0).set 0 a).set 1 b = [a, b] := rfl

private lemma lcCrossChordPaths_credit
    (nCi nXa nYa nXb nYb axA ayA axB ayB fXA fYA fXB fYB lG lW : ℕ)
    (hfXA : fXA < nXa) (hfYA : fYA < nYa) (hfXB : fXB < nXb) (hfYB : fYB < nYb)
    (hlG : lG ≤ nCi) (hlW : lW ≤ nCi) :
    (0 : ℤ) ≤
      ↑(2200 * nCi + 400 * (nXa + nYa + nXb + nYb) + 2600) -
        ↑(40 * nCi + 25) - 8 -
        ↑(120 * nXa + 40) - 5 - ↑(120 * nYa + 40) - 5 -
        ↑(120 * nXb + 40) - 5 - ↑(120 * nYb + 40) - 5 -
        ↑(80 * nXa + 50) - 5 - ↑(80 * nYa + 50) - 5 -
        ↑(80 * nXb + 50) - 5 - ↑(80 * nYb + 50) - 29 -
        ↑(680 * nCi + 440) - 11 - ↑(680 * nCi + 440) - 11 -
        ↑(140 * (fYA - ayA + lG + (fXB - axB)) + 360) - 15 -
        ↑(140 * (fXA - axA + lW + (fYB - ayB)) + 360) - 29 := by
  omega

set_option maxHeartbeats 3000000 in
public theorem lcCrossChordPaths_meets {w : ℕ} {p : Program}
    {fn setSlice lastInMask findCut cycleArc joinPath : ℕ}
    (hp : p.procs[fn]? = some (lcCrossChordPaths setSlice lastInMask findCut cycleArc joinPath))
    (hss : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 40 * x.2.2.1 + 25))
    (hlm : Meets w p lastInMask ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length))
    (hfc : Meets w p findCut ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50))
    (hca : Meets w p cycleArc ((lcCycleArcAvoidingSpec w).withCost fun x _ =>
      lcCycleArcAvoidingCost x.C.verts.length))
    (hjp : Meets w p joinPath ((lcChordPathJoinSpec w).withCost fun x _ => lcChordPathJoinCost x)) :
    Meets w p fn ((lcCrossChordPathsSpec w).withCost fun x _ => lcCrossChordPathsCost x) := by
  sep_enter x with hCiE hCiPos hRXaV hRYaV hRXbV hRYbV haxA hfXAV hfXAE hayA hfYAV hfYAE
    haxB hfXBV hfXBE hayB hfYBV hfYBE huA hvA huB hvB hW1V hW1E hW2V hW2E
    hpCiV hpCiE hpOmM hpRM hpRXaV hpRXaE hpRYaV hpRYaE hpRXbV hpRXbE hpRYbV hpRYbE
    hpAGV hpAGE hpAWV hpAWE hpW1V hpW1E hpW2V hpW2E hpOL h2Ci hw4
  rcases x with ⟨nG, Ci, omMask, radXa, radYa, radXb, radYb, capW1V, capW1E, capW2V, capW2E⟩
  dsimp only [lcCrossChordPathsCost] at *
  set rMask := markListMask nG Ci.verts with hrMask
  have hrMaskL : rMask.length = nG := markListMask_length nG Ci.verts
  set axA := lastIdxInMask rMask radXa.verts
  set ayA := lastIdxInMask rMask radYa.verts
  set axB := lastIdxInMask rMask radXb.verts
  set ayB := lastIdxInMask rMask radYb.verts
  set fXA := bandCutDet radXa omMask
  set fYA := bandCutDet radYa omMask
  set fXB := bandCutDet radXb omMask
  set fYB := bandCutDet radYb omMask
  set uA := radXa.verts.getD axA 0
  set vA := radYa.verts.getD ayA 0
  set uB := radXb.verts.getD axB 0
  set vB := radYb.verts.getD ayB 0
  set arcG := lcCycleArcAvoiding Ci uB vA [uA, vB]
  set arcW := lcCycleArcAvoiding Ci vB uA [uB, vA]
  set pW1 := lcChordPathDet radYa ayA fYA arcG radXb axB fXB
  set pW2 := lcChordPathDet radXa axA fXA arcW radYb ayB fYB
  have harcG1 : arcG.edges.length + 1 = arcG.verts.length := lcCycleArcAvoiding_edges_add_one
  have harcW1 : arcW.edges.length + 1 = arcW.verts.length := lcCycleArcAvoiding_edges_add_one
  have harcGL : arcG.edges.length ≤ Ci.verts.length := lcCycleArcAvoiding_edges_le huB hvA
  have harcWL : arcW.edges.length ≤ Ci.verts.length := lcCycleArcAvoiding_edges_le hvB huA
  have hpW1VL : pW1.verts.length = (fYA - ayA) + arcG.edges.length + (fXB - axB) + 1 :=
    lcChordPathDet_verts_length harcG1
  have hpW1EL : pW1.edges.length = (fYA - ayA) + arcG.edges.length + (fXB - axB) :=
    lcChordPathDet_edges_length _ _ _ _ _ _ _
  have hpW2VL : pW2.verts.length = (fXA - axA) + arcW.edges.length + (fYB - ayB) + 1 :=
    lcChordPathDet_verts_length harcW1
  have hpW2EL : pW2.edges.length = (fXA - axA) + arcW.edges.length + (fYB - ayB) :=
    lcChordPathDet_edges_length _ _ _ _ _ _ _
  have hrepNG : (List.replicate nG 0).length = nG := List.length_replicate
  have hRXaM : ∀ v ∈ radXa.verts, v < rMask.length := fun v hv => by rw [hrMaskL]; exact (hRXaV v hv).1
  have hRYaM : ∀ v ∈ radYa.verts, v < rMask.length := fun v hv => by rw [hrMaskL]; exact (hRYaV v hv).1
  have hRXbM : ∀ v ∈ radXb.verts, v < rMask.length := fun v hv => by rw [hrMaskL]; exact (hRXbV v hv).1
  have hRYbM : ∀ v ∈ radYb.verts, v < rMask.length := fun v hv => by rw [hrMaskL]; exact (hRYbV v hv).1
  have hRXaO : ∀ v ∈ radXa.verts, v < omMask.length := fun v hv => (hRXaV v hv).2
  have hRYaO : ∀ v ∈ radYa.verts, v < omMask.length := fun v hv => (hRYaV v hv).2
  have hRXbO : ∀ v ∈ radXb.verts, v < omMask.length := fun v hv => (hRXbV v hv).2
  have hRYbO : ∀ v ∈ radYb.verts, v < omMask.length := fun v hv => (hRYbV v hv).2
  have hpAGV' : pArcGV + arcG.verts.length < 2 ^ w := by omega
  have hpAGE' : pArcGE + arcG.edges.length < 2 ^ w := by omega
  have hpAWV' : pArcWV + arcW.verts.length < 2 ^ w := by omega
  have hpAWE' : pArcWE + arcW.edges.length < 2 ^ w := by omega
  -- Step 1: mark ringMask
  sep_apply (show Assn.free pRingM nG = Assn.list pRingM (List.replicate nG 0) by simp [Assn.free])
  sep_step from (Ci.verts, 0, Ci.verts.length, List.replicate nG 0, 1)
  rw [List.drop_zero, List.take_length, lcSetFold_markListMask, ← hrMask]
  -- Step 2: 4 lastInMask calls
  sep_step from (rMask, radXa.verts)
  have haxA' : axA_1 = axA := by assumption
  subst haxA'
  sep_step from (rMask, radYa.verts)
  have hayA' : ayA_1 = ayA := by assumption
  subst hayA'
  sep_step from (rMask, radXb.verts)
  have haxB' : axB_1 = axB := by assumption
  subst haxB'
  sep_step from (rMask, radYb.verts)
  have hayB' : ayB_1 = ayB := by assumption
  subst hayB'
  -- Step 3: 4 findCut calls
  sep_step from (radXa, omMask)
  sep_step from (radYa, omMask)
  sep_step from (radXb, omMask)
  sep_step from (radYb, omMask)
  -- Step 4: read uA, vA, uB, vB
  have hguA : radXa.verts[axA]'(by omega) = uA := (List.getD_eq_getElem _ _ (by omega)).symm
  have hgvA : radYa.verts[ayA]'(by omega) = vA := (List.getD_eq_getElem _ _ (by omega)).symm
  have hguB : radXb.verts[axB]'(by omega) = uB := (List.getD_eq_getElem _ _ (by omega)).symm
  have hgvB : radYb.verts[ayB]'(by omega) = vB := (List.getD_eq_getElem _ _ (by omega)).symm
  sep_step; rw [hguA] at huA_1; subst huA_1
  sep_step; rw [hgvA] at hvA_1; subst hvA_1
  sep_step; rw [hguB] at huB_1; subst huB_1
  sep_step; rw [hgvB] at hvB_1; subst hvB_1
  -- Step 5: 2 cycleArc calls
  sep_step from (⟨Ci, uB, vA, uA, vB⟩ : CycleArcInput)
  sep_step from (⟨Ci, vB, uA, uB, vA⟩ : CycleArcInput)
  -- Step 6: 2 joinPath calls
  sep_step from (⟨radYa, ayA, fYA, arcG, radXb, axB, fXB, capW1V, capW1E⟩ : ChordPathJoinInput)
  subst heW1
  sep_step from (⟨radXa, axA, fXA, arcW, radYb, ayB, fYB, capW2V, capW2E⟩ : ChordPathJoinInput)
  subst heW2
  -- Step 7: write pOutLen and return
  sep_apply (show Assn.free pOutLen 2 = Assn.list pOutLen (List.replicate 2 0) by simp [Assn.free])
  sep_step; sep_step
  rw [list_set2_eq]
  dsimp only [cropLastInMaskCost, lcCycleArcAvoidingCost, lcChordPathJoinCost]
  sep_run
  exact lcCrossChordPaths_credit Ci.verts.length radXa.verts.length radYa.verts.length
    radXb.verts.length radYb.verts.length axA ayA axB ayB fXA fYA fXB fYB
    arcG.edges.length arcW.edges.length hfXAV hfYAV hfXBV hfYBV harcGL harcWL

end MinorDecomp
