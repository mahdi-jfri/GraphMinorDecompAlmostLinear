/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoGluePiece
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Single-Chord Tracer and Cycle Builder (`lhRunSphTraceChord`)

Four-call reusable sub-procedure for Stage (d) of the handle letter program:
1. `rectTraceRail`: trace a path `P` in `(isNodeTab, edgeCellTab, chordTab)` to produce `(Φ, nds)`.
2. `cropFindIdx` (×2): locate the endpoint indices `(i1, i2)` of `nds` on the sealing face `Ω`.
3. `lcChordCycle`: build the peel cycle `cyc = lcChordCycleDet M f |Ω| i1 i2 Φ` and return `fSide`.

Carves `3 * |P.verts| + 2 * |Ω|` words from `hp`, writes the 9-word summary
`[pPhi, Φ.length, pNds, nds.length, i1, i2, pCyc, cyc.1.length, fSide]` at `pOut9` (whose first
6 words are `LhRunChordPtrs.desc`), and preserves every allocated word inside
`Assn.block hp (3 * |P.verts| + 2 * |Ω|)` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphTraceChord`. -/
structure LhRunSphTraceChordInput where
  P : Path
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ
  M : NodeMap
  f : ℕ
  hf : f < M.F
  Ω : List ℕ

/-- Heap space carved by `lhRunSphTraceChord`: `3 * |P.verts| + 2 * |Ω|`. -/
def lhRunSphTraceChordSpace (lenV lenOm : ℕ) : ℕ :=
  3 * lenV + 2 * lenOm

/-- Linear time bound of `lhRunSphTraceChord`. -/
def lhRunSphTraceChordCost (lenV lenOm : ℕ) : ℕ :=
  rectTraceRailCost lenV + 2 * cropFindIdxCost lenOm + lcChordCycleCost lenOm lenV + 300

/-- Four-call chord tracer and cycle builder: traces `P`, locates `(i1, i2)` on `Ω`, builds
`lcChordCycleDet`, writes `[pPhi, nPhi, pNds, nNds, i1, i2, pCyc, cycLen, fSide]` at `pOut9`,
and returns `hp + 3 * lenV + 2 * lenOm`. -/
wram_def lhRunSphTraceChord (traceRailP findIdxP chordCycleP : ℕ)
    (pPV, lenV, pPE, pIsNode, pEdgeCell, pChords, pT0, pT1, pT2, f, pOm, lenOm, hp, pOut9) {
  pPhi := hp
  pNds := hp + lenV
  pRing := pNds + lenV
  pCyc := pRing + lenOm
  nNds := traceRailP(pPV, lenV, pPE, pIsNode, pEdgeCell, pChords, pPhi, pNds)
  nPhi := nNds - 1
  v0 := mem[pNds + 0]
  v1 := mem[pNds + nPhi]
  i1 := findIdxP(pOm, lenOm, v0)
  i2 := findIdxP(pOm, lenOm, v1)
  fSide := chordCycleP(pT0, pT1, pT2, f, lenOm, i1, i2, pPhi, nPhi, pRing, pCyc)
  cycLen := nPhi + (i1 + lenOm - i2) % lenOm
  mem[pOut9 + 0] := pPhi
  mem[pOut9 + 1] := nPhi
  mem[pOut9 + 2] := pNds
  mem[pOut9 + 3] := nNds
  mem[pOut9 + 4] := i1
  mem[pOut9 + 5] := i2
  mem[pOut9 + 6] := pCyc
  mem[pOut9 + 7] := cycLen
  mem[pOut9 + 8] := fSide
  ret := pCyc + (lenV + lenOm)
  return ret
}

/-- Specification of `lhRunSphTraceChord`: preserves all allocated scratch inside
`Assn.block hp (3 * |P.verts| + 2 * |Ω|)` with zero dropped memory. -/
def lhRunSphTraceChordSpec (w : ℕ) : Spec LhRunSphTraceChordInput where
  pre := fun x args =>
    let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
    let Φ := tr.1
    let nds := tr.2
    let i1 := x.Ω.idxOf (nds.getD 0 0)
    let i2 := x.Ω.idxOf (nds.getLastD 0)
    let space := lhRunSphTraceChordSpace x.P.verts.length x.Ω.length
    ⨆ (pPV : ℕ) (pPE : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pOm : ℕ) (hp : ℕ) (pOut9 : ℕ),
      ⌜args = [pPV, x.P.verts.length, pPE, pIsNode, pEdgeCell, pChords,
          pT0, pT1, pT2, x.f, pOm, x.Ω.length, hp, pOut9] ∧
        x.P.edges.length + 1 = x.P.verts.length ∧
        (∀ v ∈ x.P.verts, v < x.isNodeTab.length) ∧
        (∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
          10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
        0 < x.Ω.length ∧ 0 < nds.length ∧
        i1 < x.Ω.length ∧ i2 < x.Ω.length ∧
        (∀ z ∈ Φ, z < x.M.F) ∧
        nds.getD 0 0 < 2 ^ w ∧ nds.getLastD 0 < 2 ^ w ∧
        i1 + x.Ω.length < 2 ^ w ∧ i2 + x.Ω.length < 2 ^ w ∧
        pPV + x.P.verts.length < 2 ^ w ∧ pPE + x.P.edges.length < 2 ^ w ∧
        pIsNode + x.isNodeTab.length < 2 ^ w ∧ pEdgeCell + x.edgeCellTab.length < 2 ^ w ∧
        pChords + x.chordTab.length < 2 ^ w ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧
        hp + space < 2 ^ w ∧ pOut9 + 9 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pOm x.Ω *
      Assn.free hp space * Assn.free pOut9 9
  post := fun x args ret =>
    let tr := tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
    let Φ := tr.1
    let nds := tr.2
    let i1 := x.Ω.idxOf (nds.getD 0 0)
    let i2 := x.Ω.idxOf (nds.getLastD 0)
    let cyc := lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.Ω.length i1 i2 Φ
    let space := lhRunSphTraceChordSpace x.P.verts.length x.Ω.length
    ⨆ (pPV : ℕ) (pPE : ℕ) (pIsNode : ℕ) (pEdgeCell : ℕ) (pChords : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pOm : ℕ) (hp : ℕ) (pOut9 : ℕ) (junk : Assn),
      let pPhi := hp
      let pNds := hp + x.P.verts.length
      let pCyc := hp + 2 * x.P.verts.length + x.Ω.length
      ⌜args = [pPV, x.P.verts.length, pPE, pIsNode, pEdgeCell, pChords,
          pT0, pT1, pT2, x.f, pOm, x.Ω.length, hp, pOut9] ∧
        ret = hp + space ∧
        cyc.1.length = Φ.length + (i1 + x.Ω.length - i2) % x.Ω.length ∧
        Assn.list pPhi Φ * Assn.list pNds nds * Assn.list pCyc (cyc.1.map Fin.val) * junk ≤
          Assn.block hp space⌝ *
      Assn.list pPV x.P.verts * Assn.list pPE x.P.edges *
      Assn.list pIsNode x.isNodeTab * Assn.list pEdgeCell x.edgeCellTab *
      Assn.list pChords x.chordTab *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pOm x.Ω *
      Assn.list pPhi Φ * Assn.list pNds nds * Assn.list pCyc (cyc.1.map Fin.val) *
      junk *
      Assn.list pOut9 [pPhi, Φ.length, pNds, nds.length, i1, i2, pCyc, cyc.1.length, cyc.2.1]

end

private lemma tracePathDet_phi_len_ct (P : Path) (isNode : ℕ → Bool) (edgeCell : ℕ → ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ) :
    (tracePathDet P isNode edgeCell ch).1.length =
      (tracePathDet P isNode edgeCell ch).2.length - 1 := by
  simp [tracePathDet]

private lemma list_getElem_last_ct (vs : List ℕ) (h : 0 < vs.length) :
    vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
  cases vs with
  | nil => simp at h
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

private lemma lcFlagsFin_len_ct (M : NodeMap) (xs : List ℕ) (h : ∀ z ∈ xs, z < M.F) :
    (lcFlagsFin M xs).length = xs.length := by
  unfold lcFlagsFin
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : a < M.F := h a List.mem_cons_self
    simp only [List.filterMap_cons, ha, ↓reduceDIte, List.length_cons]
    exact congrArg (· + 1) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma lcChordCycleDet_len_ct (M : NodeMap) (f : Fin M.F) (len i1 i2 : ℕ) (Φ : List ℕ)
    (hPhiF : ∀ z ∈ Φ, z < M.F) :
    (lcChordCycleDet M f len i1 i2 Φ).1.length = Φ.length + (i1 + len - i2) % len := by
  unfold lcChordCycleDet
  simp only [List.length_append, List.length_map, List.length_range]
  rw [lcFlagsFin_len_ct M Φ hPhiF]

private lemma free_split_ct (hp lenV lenOm cycLen : ℕ) (hcyc : cycLen ≤ lenV + lenOm) :
    Assn.free hp (3 * lenV + 2 * lenOm) =
      Assn.free hp lenV * Assn.free (hp + lenV) lenV *
      Assn.free (hp + lenV + lenV) lenOm *
      Assn.free (hp + lenV + lenV + lenOm) cycLen *
      Assn.free (hp + lenV + lenV + lenOm + cycLen) (lenV + lenOm - cycLen) := by
  simp only [mul_assoc]
  rw [← Assn.free_add' (hp + lenV + lenV + lenOm) cycLen (lenV + lenOm - cycLen),
    Nat.add_sub_of_le hcyc,
    ← Assn.free_add' (hp + lenV + lenV) lenOm (lenV + lenOm),
    show hp + lenV + lenV = hp + lenV + lenV from rfl,
    ← Assn.free_add' (hp + lenV) lenV (lenOm + (lenV + lenOm)),
    ← Assn.free_add' hp lenV (lenV + (lenOm + (lenV + lenOm)))]
  congr 1; wr_omega

private lemma free9_split_ct (p : ℕ) :
    Assn.free p 9 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) *
      ((p + 4) ↦ 0) * ((p + 5) ↦ 0) * ((p + 6) ↦ 0) * ((p + 7) ↦ 0) * ((p + 8) ↦ 0) := by
  simp [Assn.free, Assn.list, mul_assoc]

private lemma list9_eq_ct (p a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) * ((p + 3) ↦ a3) *
      ((p + 4) ↦ a4) * ((p + 5) ↦ a5) * ((p + 6) ↦ a6) * ((p + 7) ↦ a7) * ((p + 8) ↦ a8) =
      Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  simp [Assn.list, mul_assoc]

private lemma block_pack_ct (hp lenV lenOm : ℕ) (Φ nds ring cyc : List ℕ)
    (hPhi : Φ.length ≤ lenV) (hNds : nds.length ≤ lenV)
    (hRing : ring.length = lenOm) (hCyc : cyc.length ≤ lenV + lenOm) :
    Assn.list hp Φ * Assn.list (hp + lenV) nds * Assn.list (hp + 2 * lenV + lenOm) cyc *
      (Assn.free (hp + Φ.length) (lenV - Φ.length) *
       Assn.free (hp + lenV + nds.length) (lenV - nds.length) *
       Assn.list (hp + 2 * lenV) ring *
       Assn.free (hp + 2 * lenV + lenOm + cyc.length) (lenV + lenOm - cyc.length)) ≤
      Assn.block hp (3 * lenV + 2 * lenOm) := by
  have h1 : Assn.list hp Φ * Assn.free (hp + Φ.length) (lenV - Φ.length) ≤ Assn.block hp lenV := by
    have ha : Assn.list hp Φ ≤ Assn.block hp Φ.length := Assn.list_le_block rfl
    have hb : Assn.free (hp + Φ.length) (lenV - Φ.length) ≤
        Assn.block (hp + Φ.length) (lenV - Φ.length) :=
      Assn.list_le_block List.length_replicate
    exact (Assn.mul_le_mul_of_le ha hb).trans
      (by rw [← Assn.block_add, Nat.add_sub_of_le hPhi])
  have h2 : Assn.list (hp + lenV) nds * Assn.free (hp + lenV + nds.length) (lenV - nds.length) ≤
      Assn.block (hp + lenV) lenV := by
    have ha : Assn.list (hp + lenV) nds ≤ Assn.block (hp + lenV) nds.length :=
      Assn.list_le_block rfl
    have hb : Assn.free (hp + lenV + nds.length) (lenV - nds.length) ≤
        Assn.block (hp + lenV + nds.length) (lenV - nds.length) :=
      Assn.list_le_block List.length_replicate
    exact (Assn.mul_le_mul_of_le ha hb).trans
      (by rw [← Assn.block_add, Nat.add_sub_of_le hNds])
  have h3 : Assn.list (hp + 2 * lenV) ring ≤ Assn.block (hp + 2 * lenV) lenOm :=
    Assn.list_le_block hRing
  have h4 : Assn.list (hp + 2 * lenV + lenOm) cyc *
      Assn.free (hp + 2 * lenV + lenOm + cyc.length) (lenV + lenOm - cyc.length) ≤
      Assn.block (hp + 2 * lenV + lenOm) (lenV + lenOm) := by
    have ha : Assn.list (hp + 2 * lenV + lenOm) cyc ≤
        Assn.block (hp + 2 * lenV + lenOm) cyc.length := Assn.list_le_block rfl
    have hb : Assn.free (hp + 2 * lenV + lenOm + cyc.length) (lenV + lenOm - cyc.length) ≤
        Assn.block (hp + 2 * lenV + lenOm + cyc.length) (lenV + lenOm - cyc.length) :=
      Assn.list_le_block List.length_replicate
    exact (Assn.mul_le_mul_of_le ha hb).trans
      (by rw [← Assn.block_add, Nat.add_sub_of_le hCyc])
  have hcomb : Assn.block hp lenV * Assn.block (hp + lenV) lenV *
      Assn.block (hp + 2 * lenV) lenOm * Assn.block (hp + 2 * lenV + lenOm) (lenV + lenOm) =
      Assn.block hp (3 * lenV + 2 * lenOm) := by
    rw [← Assn.block_add hp lenV lenV,
      show lenV + lenV = 2 * lenV by wr_omega,
      ← Assn.block_add hp (2 * lenV) lenOm,
      show hp + 2 * lenV + lenOm = hp + (2 * lenV + lenOm) by wr_omega,
      ← Assn.block_add hp (2 * lenV + lenOm) (lenV + lenOm)]
    congr 1; wr_omega
  calc _ = (Assn.list hp Φ * Assn.free (hp + Φ.length) (lenV - Φ.length)) *
          (Assn.list (hp + lenV) nds * Assn.free (hp + lenV + nds.length) (lenV - nds.length)) *
          Assn.list (hp + 2 * lenV) ring *
          (Assn.list (hp + 2 * lenV + lenOm) cyc *
            Assn.free (hp + 2 * lenV + lenOm + cyc.length) (lenV + lenOm - cyc.length)) := by
        ac_rfl
    _ ≤ Assn.block hp lenV * Assn.block (hp + lenV) lenV *
          Assn.block (hp + 2 * lenV) lenOm *
          Assn.block (hp + 2 * lenV + lenOm) (lenV + lenOm) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) h4
    _ = Assn.block hp (3 * lenV + 2 * lenOm) := hcomb

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphTraceChord`. -/
theorem lhRunSphTraceChord_meets {w : ℕ} {p : Program} {fn traceRailP findIdxP chordCycleP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphTraceChord traceRailP findIdxP chordCycleP))
    (hTr : Meets w p traceRailP ((rectTraceRailSpec w).withCost fun x _ =>
      rectTraceRailCost x.P.verts.length))
    (hFi : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hCy : Meets w p chordCycleP ((lcChordCycleSpec w).withCost fun x _ =>
      lcChordCycleCost x.len x.Φ.length)) :
    Meets w p fn ((lhRunSphTraceChordSpec w).withCost fun x _ =>
      lhRunSphTraceChordCost x.P.verts.length x.Ω.length) := by
  sep_enter x with hPE hVlt hElt hOmPos hNdsPos hi1 hi2 hPhiF hv0W hv1W hi1w hi2w
    hpPV hpPE hpIN hpEC hpCh hpT0 hpT1 hpT2 hpOm hhpW hpOutW hw10
  rcases x with ⟨P, isNodeTab, edgeCellTab, chordTab, M, f, hf, Ω⟩
  dsimp only [lhRunSphTraceChordSpace, lhRunSphTraceChordCost] at *
  wr_set tr := tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
    (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab) with htrDef
  wr_set Φ := tr.1 with hΦ
  wr_set nds := tr.2 with hnds
  wr_set i1 := Ω.idxOf (nds.getD 0 0) with hi1Def
  wr_set i2 := Ω.idxOf (nds.getLastD 0) with hi2Def
  wr_set steps := (i1 + Ω.length - i2) % Ω.length with hstepsDef
  wr_set cyc := lcChordCycleDet M ⟨f, hf⟩ Ω.length i1 i2 Φ with hcycDef
  have hPhiLen : Φ.length = nds.length - 1 := tracePathDet_phi_len_ct P _ _ _
  have hStepsLt : steps < Ω.length := Nat.mod_lt _ hOmPos
  have hCycLen : cyc.1.length = Φ.length + steps := lcChordCycleDet_len_ct M ⟨f, hf⟩ Ω.length i1 i2 Φ hPhiF
  have hNdsLe : nds.length ≤ P.verts.length := by
    have : (tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
        (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab)).2.length ≤ P.verts.length := by
      simp [tracePathDet]; exact (List.length_filter_le _ _).trans (by simp)
    exact this
  have hPhiLe : Φ.length ≤ P.verts.length := by wr_omega
  have hCycLe : Φ.length + steps ≤ P.verts.length + Ω.length := by wr_omega
  sep_apply free_split_ct hp P.verts.length Ω.length (Φ.length + steps) hCycLe
  sep_apply free9_split_ct pOut9
  sep_step -- pPhi := hp
  sep_step -- pNds := hp + lenV
  sep_step -- pRing := pNds + lenV
  sep_step -- pCyc := pRing + lenOm
  -- Call 1: rectTraceRail
  sep_step from (⟨P, isNodeTab, edgeCellTab, chordTab⟩ : RectTraceRailInput)
  have hNdsEq : nNds = nds.length := by assumption
  have hNdsPos' : 0 < nds.length := hNdsPos
  sep_step -- nPhi := nNds - 1
  have h0lt : 0 < (tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
      (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab)).2.length := hNdsPos
  have h1lt : nNds - 1 < (tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
      (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab)).2.length := by
    change nNds - 1 < nds.length; wr_omega
  have h0eq : (tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
      (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab)).2[0]'h0lt = nds.getD 0 0 :=
    (List.getD_eq_getElem nds 0 hNdsPos).symm
  have h1eq : (tracePathDet P (fun v => decide (isNodeTab.getD v 0 ≠ 0))
      (fun e => edgeCellTab.getD e 0) (chordLookup10 chordTab)).2[nNds - 1]'h1lt = nds.getLastD 0 := by
    have h := list_getElem_last_ct nds hNdsPos
    convert h using 2; wr_omega
  sep_step -- v0 := mem[pNds + 0]
  sep_step -- v1 := mem[pNds + nPhi]
  -- Call 2: cropFindIdx for i1
  have hv0Eq : v0 = nds.getD 0 0 := by rw [hv0, h0eq]
  have hv1Eq : v1 = nds.getLastD 0 := by rw [hv1, h1eq]
  rw [hv0Eq]
  sep_step from (Ω, nds.getD 0 0)
  -- Call 3: cropFindIdx for i2
  rw [hv1Eq]
  sep_step from (Ω, nds.getLastD 0)
  -- Call 4: lcChordCycle
  have hnPhiEq : nNds - 1 = Φ.length := by wr_omega
  rw [hnPhiEq]
  sep_step from (⟨M, f, hf, Ω.length, i1, i2, Φ⟩ : ChordCycleInput)
  have hCycBoundW : Φ.length + (i1_1 + Ω.length - i2_1) % Ω.length < 2 ^ w := by
    rw [h_7, h_8]; wr_omega
  sep_step -- cycLen := nPhi + (i1 + lenOm - i2) % lenOm
  sep_step -- mem[pOut9 + 0] := pPhi
  sep_step -- mem[pOut9 + 1] := nPhi
  sep_step -- mem[pOut9 + 2] := pNds
  sep_step -- mem[pOut9 + 3] := nNds
  sep_step -- mem[pOut9 + 4] := i1
  sep_step -- mem[pOut9 + 5] := i2
  sep_step -- mem[pOut9 + 6] := pCyc
  sep_step -- mem[pOut9 + 7] := cycLen
  sep_step -- mem[pOut9 + 8] := fSide
  sep_step -- ret := pCyc + (lenV + lenOm)
  -- Package 9-word output and junk block
  have hCycLenEq : cycLen = cyc.1.length := by rw [hcycLen, h_7, h_8, hCycLen]
  have hpCycAddr : pCyc = hp + 2 * P.verts.length + Ω.length := by wr_omega
  have hpNdsAddr : pNds = hp + P.verts.length := hpNds
  have hpRingAddr : pRing = hp + 2 * P.verts.length := by wr_omega
  have hRetEq : ret = hp + (3 * P.verts.length + 2 * Ω.length) := by wr_omega
  sep_apply list9_eq_ct pOut9 hp Φ.length pNds nNds i1_1 i2_1 pCyc cycLen fSide
  rw [hpNdsAddr, hNdsEq, h_7, h_8, hpCycAddr, hCycLenEq, hfSide]
  have hRingLen : (lcFaceRing M.toMap ⟨f, hf⟩ Ω.length).length = Ω.length := by
    simp [lcFaceRing]
  have hCycMapLen : (cyc.1.map Fin.val).length = Φ.length + steps := by
    rw [List.length_map, hCycLen]
  have hBlk := block_pack_ct hp P.verts.length Ω.length Φ nds
    (lcFaceRing M.toMap ⟨f, hf⟩ Ω.length) (cyc.1.map Fin.val) hPhiLe hNdsLe hRingLen (by wr_omega)
  have hCostMono : lcChordCycleCost Ω.length Φ.length ≤ lcChordCycleCost Ω.length P.verts.length := by
    unfold lcChordCycleCost; wr_omega
  let junk : Assn :=
    Assn.free (hp + Φ.length) (P.verts.length - Φ.length) *
    Assn.free (hp + P.verts.length + nds.length) (P.verts.length - nds.length) *
    Assn.list (hp + 2 * P.verts.length) (lcFaceRing M.toMap ⟨f, hf⟩ Ω.length) *
    Assn.free (hp + 2 * P.verts.length + Ω.length + (cyc.1.map Fin.val).length)
      (P.verts.length + Ω.length - (cyc.1.map Fin.val).length)
  sep_apply (show Assn.free (hp + Φ.length) (P.verts.length - Φ.length) *
      Assn.free (hp + P.verts.length + nds.length) (P.verts.length - nds.length) *
      Assn.list (hp + 2 * P.verts.length) (lcFaceRing M.toMap ⟨f, hf⟩ Ω.length) *
      Assn.free (hp + 2 * P.verts.length + Ω.length + (Φ.length + steps))
        (P.verts.length + Ω.length - (Φ.length + steps)) = junk by
    dsimp only [junk]; rw [hCycMapLen])
  refine SE.ret (v := hp + (3 * P.verts.length + 2 * Ω.length)) (n := 2)
    ((EvalsTo.reg _).congr_val hRetEq) rfl rfl ?_
  sep_exists pPV, pPE, pIsNode, pEdgeCell, pChords, pT0, pT1, pT2, pOm, hp, pOut9, junk

end

end MinorDecomp
