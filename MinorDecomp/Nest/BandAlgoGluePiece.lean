/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueCrop
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: peeling a cycle and chord pieces

Every peel in the band programs (`lcBuildChordPiece` for chord pieces, `lcTwoChordCycleDet` /
`lhFarCycleDet` for far sides, `lcPeelDet` for the near map, and the planar peels) runs
`"bc.peelMapSide"` (`peelMapSideLabNSpec`) on a cycle of flags and reads the new boundary flag
`bdry = kept.idxOf (M.t2 (C'.getD 0 f_side))` from the old-to-new table.

This file provides:
1. `lcPeelCycle`: calls `"bc.peelMapSide"` and writes `bdry` to `pBdry`, returning the exact
   deterministic tuple `lcPeelDet M C f_side` in `O(M.F + |C| + 1)`.
2. `lcChordCycle`: builds the chord cycle and side seed `lcChordCycleDet M ⟨f, hf⟩ len i1 i2 Φ`
   by walking `faceStep` around the face of length `len`, in `O(len + |Φ| + 1)`.
3. `lcChordPiece`: finds `i1`, `i2` in `Ω`, builds the chord cycle with `lcChordCycle`,
   and peels it with `lcPeelCycle`, writing the exact fields of `lcBuildChordPiece M f Ω Φ nds`
   in `O(M.F + |Ω| + |Φ| + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure helper lemmas -/

/-- `lcFlagsFin M Φ` preserves `Φ` as flag values when every entry is `< M.F`. -/
theorem glue_lcFlagsFin_map_val (M : NodeMap) (Φ : List ℕ) (h : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).map Fin.val = Φ := by
  induction Φ with
  | nil => rfl
  | cons a as ih =>
    have ha : a < M.F := h a (List.mem_cons_self ..)
    have has : ∀ z ∈ as, z < M.F := fun z hz => h z (List.mem_cons_of_mem a hz)
    simp only [lcFlagsFin, List.filterMap_cons, ha, ↓reduceDIte, List.map_cons]
    exact congrArg (a :: ·) (ih has)

theorem glue_lcFlagsFin_length (M : NodeMap) (Φ : List ℕ) (h : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  rw [← List.length_map (f := Fin.val), glue_lcFlagsFin_map_val M Φ h]

/-- The list of the first `len` flags along `M.faceStep` starting at `f`. -/
@[expose] def lcFaceRing (M : Map) (f : Fin M.F) (len : ℕ) : List ℕ :=
  (List.range len).map fun r => (M.faceStep^[r] f).1

theorem lcFaceRing_length (M : Map) (f : Fin M.F) (len : ℕ) :
    (lcFaceRing M f len).length = len := by
  simp [lcFaceRing]

theorem lcFaceRing_getElem (M : Map) (f : Fin M.F) {len r : ℕ} (hr : r < len) :
    (lcFaceRing M f len)[r]'(by rw [lcFaceRing_length]; exact hr) = (M.faceStep^[r] f).1 := by
  simp [lcFaceRing]

/-- The deterministic `lcPeelDet` agrees with `peelMapSide`'s output on any cycle `C`. -/
theorem lcPeelDet_eq_of_scan {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) {side : List ℕ}
    (hL : side.length = M.F)
    (hiff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z)
    (h01 : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    let pl := lcPeelDet M C f_side
    side = pl.2.1 ∧
    C' = alignCycleBySideDet M.toMap C pl.2.1 ∧
    concretePeelMap M C' kept = pl.1 ∧
    oldToNewTable M.toMap side = pl.2.2.1 ∧
    (oldToNewTable M.toMap side).getD (M.t2 (C'.getD 0 f_side)).1 0 = pl.2.2.2 := by
  have hside : side = lcSideMaskDet M.toMap C f_side := lcSideMaskDet_of_scan hL hiff h01
  have hC' : M.toMap.alignCycleToSide C f_side = alignCycleBySideDet M.toMap C side := by
    rw [← alignCycleBySide_eq_det, alignCycleBySide_eq C f_side side hiff]
  have hC'_side := M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  obtain ⟨_, hkept_mem⟩ := keptFlagsBySide_spec C f_side side hiff
  have hpos : 0 < (M.toMap.alignCycleToSide C f_side).length := by
    rw [Map.alignCycleToSide_length]; exact hC.1
  have h0mem : (M.toMap.alignCycleToSide C f_side).getD 0 f_side ∈
      M.toMap.alignCycleToSide C f_side := by
    rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
  have ht2_kept : M.t2 ((M.toMap.alignCycleToSide C f_side).getD 0 f_side) ∈
      keptFlagsBySide M.toMap side := by
    apply (hkept_mem _).mpr
    right
    rw [hM.1.t2_t2]
    exact (hC'_sfs _ _).mp (hC'_side _ h0mem)
  have hotn : (oldToNewTable M.toMap side).getD
      (M.t2 ((M.toMap.alignCycleToSide C f_side).getD 0 f_side)).1 0 =
      (keptFlagsBySide M.toMap side).idxOf (M.t2 ((M.toMap.alignCycleToSide C f_side).getD 0 f_side)) :=
    oldToNewTable_getD_eq M.toMap side _ ht2_kept
  refine ⟨hside, ?_, ?_, ?_, ?_⟩
  · unfold lcPeelDet; dsimp only; rw [← hside]; exact hC'
  · unfold lcPeelDet; dsimp only; rw [← hside, ← hC']
  · unfold lcPeelDet; dsimp only; rw [← hside]
  · unfold lcPeelDet; dsimp only; rw [← hside, ← hC']; exact hotn

/-- `peelMapSideCost` is monotone in the cycle length `len`. -/
theorem peelMapSideCost_mono_len {F l1 l2 : ℕ} (h : l1 ≤ l2) :
    peelMapSideCost F l1 ≤ peelMapSideCost F l2 := by
  unfold peelMapSideCost peelMapScanCost peelMapBuildCost
    markCycleFlagsCost alignCycleBySideCost rewirePeelT1Cost
  wr_omega

end

/-! ## 1. `lcPeelCycle`: general peel of a cycle, returning `lcPeelDet` -/

@[expose] public section

/-- Peel `M` along the cycle at `pCyc` toward `fSide` using `"bc.peelMapSide"`, and write the
new boundary flag `bdry = kept.idxOf (M.t2 (C'.getD 0 f_side))` at `pBdry`. Return the number of
flags of the peeled map. -/
wram_def lcPeelCycle (peelSide : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
     pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry) {
  F' := peelSide(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab)
  c0 := mem[pCycA + 0]
  t := mem[pT2 + c0]
  bdry := mem[pOTN + t]
  mem[pBdry + 0] := bdry
  return F'
}

/-- Specification of `lcPeelCycle`: writes the exact deterministic `lcPeelDet s.M s.C s.f_side`. -/
def lcPeelCycleSpec (w : ℕ) : Spec PeelMapInput where
  pre := fun s args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pBdry : ℕ),
      let F := s.M.F
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, s.C.length, s.f_side.1,
          pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry] ∧
        s.M.IsValid ∧ s.M.eulerChar = 2 ∧ s.M.toMap.IsCycle s.C ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + s.C.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + s.C.length < 2 ^ w ∧ pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pBdry + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + s.rTank) *
      Assn.free pCycA s.C.length * Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pBdry 1
  post := fun s args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pBdry : ℕ),
      let F := s.M.F
      let pl := lcPeelDet s.M s.C s.f_side
      let C' := alignCycleBySideDet s.M.toMap s.C pl.2.1
      let kept := keptFlagsBySide s.M.toMap pl.2.1
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, s.C.length, s.f_side.1,
          pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry] ∧
        ret = pl.1.F⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.list pOnC (cycleMarkArray s.M.toMap s.C) *
      Assn.list pTank pl.2.1 * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) s.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + pl.1.F) (F - pl.1.F) *
      Assn.list pOTN pl.2.2.1 *
      Assn.list pNT0 (mapT0Table pl.1.toMap) * Assn.free (pNT0 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT1 (mapT1Table pl.1.toMap) * Assn.free (pNT1 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT2 (mapT2Table pl.1.toMap) * Assn.free (pNT2 + pl.1.F) (F - pl.1.F) *
      Assn.list pNLab (nodeMapLabEnc pl.1) * Assn.free (pNLab + pl.1.F) (F - pl.1.F) *
      Assn.list pBdry [pl.2.2.2]

/-- Cost of `lcPeelCycle`: `peelMapSideCost F len + 60` (`O(F + len + 1)`). -/
def lcPeelCycleCost (F len : ℕ) : ℕ := peelMapSideCost F len + 60

end

private lemma glue_mapT0_getElem (M : Map) (z : Fin M.F) (h : z.1 < (mapT0Table M).length) :
    (mapT0Table M)[z.1] = (M.t0 z).1 := by
  simp [mapT0Table]

private lemma glue_mapT1_getElem (M : Map) (z : Fin M.F) (h : z.1 < (mapT1Table M).length) :
    (mapT1Table M)[z.1] = (M.t1 z).1 := by
  simp [mapT1Table]

private lemma glue_mapT2_getElem (M : Map) (z : Fin M.F) (h : z.1 < (mapT2Table M).length) :
    (mapT2Table M)[z.1] = (M.t2 z).1 := by
  simp [mapT2Table]

set_option maxHeartbeats 4000000 in
public theorem lcPeelCycle_meets {w : ℕ} {p : Program} {fn peelSide : ℕ}
    (hp : p.procs[fn]? = some (lcPeelCycle peelSide))
    (hpeel : Meets w p peelSide ((peelMapSideLabNSpec w).withCost fun s _ =>
      peelMapSideCost s.M.F s.C.length)) :
    Meets w p fn ((lcPeelCycleSpec w).withCost fun s _ => lcPeelCycleCost s.M.F s.C.length) := by
  sep_enter s with hM hχ hC hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKept hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpBdry hw
  rcases s with ⟨M, C, f_side, rTank⟩
  dsimp only [lcPeelCycleCost] at *
  sep_step from (⟨M, C, f_side, rTank⟩ : PeelMapInput)
  have hF' : F' = (concretePeelMap M (M.toMap.alignCycleToSide C f_side)
      (keptFlagsBySide M.toMap side)).F := by assumption
  subst hF'
  have hsideL : side.length = M.F := by assumption
  have hsideIff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z := by
    assumption
  have hside01 : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := by assumption
  obtain ⟨hS, hC', hM', hO, hB⟩ := lcPeelDet_eq_of_scan hM hχ hC f_side hsideL hsideIff hside01
  wr_set C' := M.toMap.alignCycleToSide C f_side with hC'def
  have hC'pos : 0 < C'.length := by rw [hC'def, Map.alignCycleToSide_length]; exact hC.1
  have hT2L : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
  have hotnL : (oldToNewTable M.toMap side).length = M.F := oldToNewPrefix_length M.toMap side M.F
  have hc0_eq : (C'.map Fin.val)[0]'(by simp; exact hC'pos) = (C'.getD 0 f_side).1 := by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hC'pos]
  sep_step
  have hc0' : c0 = (C'.getD 0 f_side).1 := hc0.trans hc0_eq
  subst hc0'
  have hc0lt : (C'.getD 0 f_side).1 < M.F := (C'.getD 0 f_side).2
  sep_step
  have ht' : t = (M.t2 (C'.getD 0 f_side)).1 := by
    rw [ht, glue_mapT2_getElem M.toMap (C'.getD 0 f_side) (by wr_omega)]
  subst ht'
  have htlt : (M.t2 (C'.getD 0 f_side)).1 < M.F := (M.t2 (C'.getD 0 f_side)).2
  sep_step
  have hbdry' : bdry = (lcPeelDet M C f_side).2.2.2 := by
    rw [hbdry, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hB
  subst hbdry'
  sep_step
  rw [hM', hO, hS, hC']
  sep_run

/-! ## 2. `lcChordCycle`: build the cycle and side flag of `lcChordCycleDet` -/

@[expose] public section

/-- Build the chord cycle `lcChordCycleDet M ⟨f, hf⟩ len i1 i2 Φ` at `pCyc` using a scratch cycle
buffer `pRing` of length `len`, and return the side flag `f_side`. -/
wram_def lcChordCycle (pT0, pT1, pT2, f, len, i1, i2, pPhi, phiLen, pRing, pCyc) {
  cur := f
  for r in 0 .. len {
    mem[pRing + r] := cur
    a := mem[pT0 + cur]
    cur := mem[pT1 + a]
  }
  for k in 0 .. phiLen {
    z := mem[pPhi + k]
    mem[pCyc + k] := z
  }
  steps := (i1 + len - i2) % len
  for d in 0 .. steps {
    idx := (i2 + d) % len
    z2 := mem[pRing + idx]
    mem[pCyc + phiLen + d] := z2
  }
  zf := mem[pRing + i2]
  fSide := mem[pT2 + zf]
  return fSide
}

/-- Input of `lcChordCycle`. -/
structure ChordCycleInput where
  M : NodeMap
  f : ℕ
  hf : f < M.F
  len : ℕ
  i1 : ℕ
  i2 : ℕ
  Φ : List ℕ

/-- Specification of `lcChordCycle`: writes `(cyc.1).map Fin.val` to `pCyc` and returns `cyc.2.1`,
where `cyc = lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.i1 x.i2 x.Φ`. -/
def lcChordCycleSpec (w : ℕ) : Spec ChordCycleInput where
  pre := fun x args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pPhi : ℕ) (pRing : ℕ) (pCyc : ℕ),
      let steps := (x.i1 + x.len - x.i2) % x.len
      ⌜args = [pT0, pT1, pT2, x.f, x.len, x.i1, x.i2, pPhi, x.Φ.length, pRing, pCyc] ∧
        0 < x.len ∧ x.i1 < x.len ∧ x.i2 < x.len ∧
        (∀ z ∈ x.Φ, z < x.M.F) ∧
        x.i1 + x.len < 2 ^ w ∧ x.i2 + x.len < 2 ^ w ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pPhi + x.Φ.length < 2 ^ w ∧ pRing + x.len < 2 ^ w ∧
        pCyc + (x.Φ.length + steps) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pPhi x.Φ *
      Assn.free pRing x.len * Assn.free pCyc (x.Φ.length + steps)
  post := fun x args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pPhi : ℕ) (pRing : ℕ) (pCyc : ℕ),
      let cyc := lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.i1 x.i2 x.Φ
      ⌜args = [pT0, pT1, pT2, x.f, x.len, x.i1, x.i2, pPhi, x.Φ.length, pRing, pCyc] ∧
        ret = cyc.2.1⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pPhi x.Φ *
      Assn.list pRing (lcFaceRing x.M.toMap ⟨x.f, x.hf⟩ x.len) *
      Assn.list pCyc (cyc.1.map Fin.val)

/-- Cost of `lcChordCycle`: `O(len + |Φ| + 1)`. -/
def lcChordCycleCost (len phiLen : ℕ) : ℕ := 140 * len + 45 * phiLen + 90

end

set_option maxHeartbeats 4000000 in
public theorem lcChordCycle_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcChordCycle) :
    Meets w p fn ((lcChordCycleSpec w).withCost fun x _ => lcChordCycleCost x.len x.Φ.length) := by
  sep_enter x with hlen hi1 hi2 hPhiF hi1w hi2w hp0 hp1 hp2 hpP hpR hpC hw
  rcases x with ⟨M, f, hf, len, i1, i2, Φ⟩
  dsimp only [lcChordCycleCost] at *
  wr_set f0 : Fin M.F := ⟨f, hf⟩
  wr_set ring := lcFaceRing M.toMap f0 len with hring
  wr_set steps := (i1 + len - i2) % len with hsteps
  have hsteps_lt : steps < len := Nat.mod_lt _ hlen
  have hringL : ring.length = len := lcFaceRing_length M.toMap f0 len
  have hT0L : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
  have hT1L : (mapT1Table M.toMap).length = M.F := mapT1Table_length M.toMap
  have hT2L : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
  let gr : ℕ → ℕ := fun r => ring.getD r 0
  sep_apply (show Assn.free pRing len = Assn.list pRing (glueTabPref len 0 gr) by
    rw [glueTabPref_zero]; rfl)
  sep_step
  sep_for (fun r (st : ℕ) =>
    ⟨[pT0, pT1, pT2, f, len, i1, i2, pPhi, Φ.length, pRing, pCyc,
      (M.toMap.faceStep^[r] f0).1, r, st, 0, 0, 0, 0, 0, 0, 0, 0],
     r ≤ len, 55 * (len - r) + 45 * Φ.length + 70 * len + 65,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi Φ,
      Assn.list pRing (glueTabPref len r gr), Assn.free pCyc (Φ.length + steps)]⟩) with a0
  · have hr : r < len := by wr_omega
    have hPL := glueTabPref_length gr (le_of_lt hr)
    have hcur_lt : (M.toMap.faceStep^[r] f0).1 < M.F := (M.toMap.faceStep^[r] f0).2
    have hset := glueTabPref_set_of gr hr (v := (M.toMap.faceStep^[r] f0).1) (by
      show _ = ring.getD r 0
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (lcFaceRing_getElem M.toMap f0 hr).symm)
    sep_step
    sep_step
    have ha' : a = (M.toMap.t0 (M.toMap.faceStep^[r] f0)).1 := by
      rw [ha, glue_mapT0_getElem M.toMap _ (by wr_omega)]
    subst ha'
    have halt : (M.toMap.t0 (M.toMap.faceStep^[r] f0)).1 < M.F :=
      (M.toMap.t0 (M.toMap.faceStep^[r] f0)).2
    have hnext : (mapT1Table M.toMap)[(M.toMap.t0 (M.toMap.faceStep^[r] f0)).1]'(by wr_omega) =
        (M.toMap.faceStep^[r + 1] f0).1 := by
      rw [glue_mapT1_getElem M.toMap _ (by wr_omega), Function.iterate_succ_apply']
      rfl
    sep_step
  · have hring_fin : glueTabPref len len gr = ring := by
      rw [glueTabPref_self, show len = ring.length from hringL.symm, glue_tab_getD]
    rw [hring_fin]
    let gphi : ℕ → ℕ := fun k => Φ.getD k 0
    sep_apply (show Assn.free pCyc (Φ.length + steps) =
        Assn.list pCyc (glueTabPref (Φ.length + steps) 0 gphi) by
      rw [glueTabPref_zero]; rfl)
    sep_for (fun k (st : ℕ) =>
      ⟨[pT0, pT1, pT2, f, len, i1, i2, pPhi, Φ.length, pRing, pCyc,
        (M.toMap.faceStep^[len] f0).1, len, a0, k, st, 0, 0, 0, 0, 0, 0],
       k ≤ Φ.length, 35 * (Φ.length - k) + 70 * len + 55,
       [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
        Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi Φ,
        Assn.list pRing ring, Assn.list pCyc (glueTabPref (Φ.length + steps) k gphi)]⟩) with z0
    · have hk : k < Φ.length := by wr_omega
      have hPL := glueTabPref_length gphi (show k ≤ Φ.length + steps by wr_omega)
      sep_step
      have hset := glueTabPref_set_of gphi (show k < Φ.length + steps by wr_omega) (v := Φ[k]) (by
        exact (List.getD_eq_getElem Φ 0 hk).symm)
      sep_step
    · wr_set arc := (List.range steps).map fun d => (M.toMap.faceStep^[(i2 + d) % len] f0).1 with harc
      have harcL : arc.length = steps := by simp [arc]
      have hmid : glueTabPref (Φ.length + steps) Φ.length gphi =
          Φ ++ arc.take 0 ++ List.replicate (steps - 0) 0 := by
        simp only [glueTabPref, Nat.add_sub_cancel_left, List.take_zero, List.append_nil,
          Nat.sub_zero]
        congr 1
        exact glue_tab_getD Φ
      rw [hmid]
      sep_step; try subst steps_1
      sep_for (fun d (st : ℕ × ℕ) =>
        ⟨[pT0, pT1, pT2, f, len, i1, i2, pPhi, Φ.length, pRing, pCyc,
          (M.toMap.faceStep^[len] f0).1, len, a0, Φ.length, z0, steps, d, st.1, st.2, 0, 0],
         d ≤ steps, 55 * (steps - d) + 35,
         [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
          Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi Φ,
          Assn.list pRing ring,
          Assn.list pCyc (Φ ++ arc.take d ++ List.replicate (steps - d) 0)]⟩) with ⟨idx0, z20⟩
      · have hd : d < steps := by wr_omega
        have hmod : (i2 + d) % len < len := Nat.mod_lt _ hlen
        sep_step; subst hidx
        sep_step
        have hz2' : z2 = arc[d]'(by wr_omega) := by
          rw [hz2, lcFaceRing_getElem M.toMap f0 hmod]
          simp [arc]
        have hset : (Φ ++ arc.take d ++ List.replicate (steps - d) 0).set (Φ.length + d) z2 =
            Φ ++ arc.take (d + 1) ++ List.replicate (steps - (d + 1)) 0 := by
          rw [hz2']
          have h1 := glue_set_after (Φ ++ arc.take d) (arc[d]'(by wr_omega))
            (m := steps - d) (o := Φ.length + d) (by wr_omega) (by simp; wr_omega)
          rw [h1, List.take_succ_eq_append_getElem (by wr_omega)]
          simp [List.append_assoc, Nat.sub_sub]
        sep_step
      · have hfin : Φ ++ arc.take steps ++ List.replicate (steps - steps) 0 =
            (lcChordCycleDet M f0 len i1 i2 Φ).1.map Fin.val := by
          rw [List.take_of_length_le (le_of_eq harcL), Nat.sub_self, List.replicate_zero,
            List.append_nil]
          simp only [lcChordCycleDet, List.map_append, glue_lcFlagsFin_map_val M Φ hPhiF,
            List.map_map, arc, steps]
          rfl
        rw [hfin]
        sep_step
        rw [lcFaceRing_getElem M.toMap f0 hi2]
        have hzflt : (M.toMap.faceStep^[i2] f0).1 < M.F := (M.toMap.faceStep^[i2] f0).2
        sep_step
        have hfS' : fSide = (M.toMap.t2 (M.toMap.faceStep^[i2] f0)).1 := by
          rw [hfSide, glue_mapT2_getElem M.toMap _ (by wr_omega)]
        subst hfS'
        sep_run

/-! ## 3. `lcChordPiece`: peel one chord piece `lcBuildChordPiece` -/

@[expose] public section

/-- Build and peel one chord piece (`lcBuildChordPiece M f Ω Φ nds`): find `i1`, `i2` in `Ω`,
build the chord cycle with `lcChordCycle`, peel with `lcPeelCycle`, and write `[i1, i2, F', bdry]`
to `pMeta`. Return `F'`. -/
wram_def lcChordPiece (findIdx chordCycle peelCycle : ℕ)
    (pT0, pT1, pT2, pLab, F, f, pOm, omLen, pPhi, phiLen, pNds, ndsLen,
     pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta) {
  v1 := mem[pNds + 0]
  v2 := mem[pNds + (ndsLen - 1)]
  i1 := findIdx(pOm, omLen, v1)
  i2 := findIdx(pOm, omLen, v2)
  fSide := chordCycle(pT0, pT1, pT2, f, omLen, i1, i2, pPhi, phiLen, pRing, pCyc)
  steps := (i1 + omLen - i2) % omLen
  cycLen := phiLen + steps
  F' := peelCycle(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta + 3)
  mem[pMeta + 0] := i1
  mem[pMeta + 1] := i2
  mem[pMeta + 2] := F'
  return F'
}

/-- Input of `lcChordPiece`. -/
structure ChordPieceInput where
  M : NodeMap
  f : ℕ
  hf : f < M.F
  Ω : List ℕ
  Φ : List ℕ
  nds : List ℕ
  rTank : ℕ

/-- Specification of `lcChordPiece`: writes `[ch.i1, ch.i2, ch.piece.F, ch.bdry]` to `pMeta`,
`ch.side` to `pTank`, `ch.otn` to `pOTN`, and the tables of `ch.piece` to `pNT0 .. pNLab`, where
`ch = lcBuildChordPiece x.M x.f x.Ω x.Φ x.nds`. -/
def lcChordPieceSpec (w : ℕ) : Spec ChordPieceInput where
  pre := fun x args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOm : ℕ) (pPhi : ℕ) (pNds : ℕ)
      (pRing : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ)
      (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pMeta : ℕ),
      let F := x.M.F
      let i1 := x.Ω.idxOf (x.nds.getD 0 0)
      let i2 := x.Ω.idxOf (x.nds.getLastD 0)
      let cyc := lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.Ω.length i1 i2 x.Φ
      let cycLen := x.Φ.length + (i1 + x.Ω.length - i2) % x.Ω.length
      ⌜args = [pT0, pT1, pT2, pLab, F, x.f, pOm, x.Ω.length, pPhi, x.Φ.length, pNds, x.nds.length,
          pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta] ∧
        x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle cyc.1 ∧
        0 < x.Ω.length ∧ 0 < x.nds.length ∧ i1 < x.Ω.length ∧ i2 < x.Ω.length ∧
        (∀ z ∈ x.Φ, z < F) ∧
        i1 + x.Ω.length < 2 ^ w ∧ i2 + x.Ω.length < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧ pPhi + x.Φ.length < 2 ^ w ∧ pNds + x.nds.length < 2 ^ w ∧
        pRing + x.Ω.length < 2 ^ w ∧ pCyc + cycLen < 2 ^ w ∧ pOnC + F < 2 ^ w ∧
        pTank + F + F < 2 ^ w ∧ pCycA + cycLen < 2 ^ w ∧ pKept + F < 2 ^ w ∧
        pOTN + F < 2 ^ w ∧ pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧
        pNLab + F < 2 ^ w ∧ pMeta + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω * Assn.list pPhi x.Φ * Assn.list pNds x.nds *
      Assn.free pRing x.Ω.length * Assn.free pCyc cycLen * Assn.free pOnC F *
      Assn.tank pTank (F + F + x.rTank) * Assn.free pCycA cycLen * Assn.free pKept F *
      Assn.free pOTN F * Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F *
      Assn.free pNLab F * Assn.free pMeta 4
  post := fun x args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOm : ℕ) (pPhi : ℕ) (pNds : ℕ)
      (pRing : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ)
      (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pMeta : ℕ),
      let F := x.M.F
      let ch := lcBuildChordPiece x.M x.f x.Ω x.Φ x.nds
      ⌜args = [pT0, pT1, pT2, pLab, F, x.f, pOm, x.Ω.length, pPhi, x.Φ.length, pNds, x.nds.length,
          pRing, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pMeta] ∧
        ret = ch.piece.F⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pOm x.Ω * Assn.list pPhi x.Φ * Assn.list pNds x.nds *
      Assn.list pTank ch.side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pOTN ch.otn *
      Assn.list pNT0 (mapT0Table ch.piece.toMap) * Assn.free (pNT0 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNT1 (mapT1Table ch.piece.toMap) * Assn.free (pNT1 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNT2 (mapT2Table ch.piece.toMap) * Assn.free (pNT2 + ch.piece.F) (F - ch.piece.F) *
      Assn.list pNLab (nodeMapLabEnc ch.piece) * Assn.free (pNLab + ch.piece.F) (F - ch.piece.F) *
      Assn.list pMeta [ch.i1, ch.i2, ch.piece.F, ch.bdry]

/-- Cost of `lcChordPiece`: linear in `M.F + |Ω| + |Φ| + 1`. -/
def lcChordPieceCost (x : ChordPieceInput) : ℕ :=
  380 * x.Ω.length + 45 * x.Φ.length + peelMapSideCost x.M.F (x.Φ.length + x.Ω.length) + 360

end

private lemma list_getElem_last' (vs : List ℕ) (h : 0 < vs.length) :
    vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
  cases vs with
  | nil => simp at h
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

private lemma list_set3_append (a0 a1 a2 a3 : ℕ) :
    (((List.replicate 3 0).set 0 a0).set 1 a1).set 2 a2 ++ [a3] = [a0, a1, a2, a3] := rfl

set_option maxHeartbeats 4000000 in
public theorem lcChordPiece_meets {w : ℕ} {p : Program}
    {fn findIdx chordCycle peelCycle : ℕ}
    (hp : p.procs[fn]? = some (lcChordPiece findIdx chordCycle peelCycle))
    (hfind : Meets w p findIdx ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hcyc : Meets w p chordCycle ((lcChordCycleSpec w).withCost fun x _ =>
      lcChordCycleCost x.len x.Φ.length))
    (hpeel : Meets w p peelCycle ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length)) :
    Meets w p fn ((lcChordPieceSpec w).withCost fun x _ => lcChordPieceCost x) := by
  sep_enter x with hM hχ hCyc hom hnds hi1 hi2 hPhiF hi1w hi2w hp0 hp1 hp2 hpL hpOm hpPh hpNd
    hpRi hpCy hpOn hpTk hpCA hpKp hpOT hpN0 hpN1 hpN2 hpNL hpMe hw
  rcases x with ⟨M, f, hf, Ω, Φ, nds, rTank⟩
  dsimp only [lcChordPieceCost] at *
  wr_set i1 := Ω.idxOf (nds.getD 0 0) with hi1def
  wr_set i2 := Ω.idxOf (nds.getLastD 0) with hi2def
  wr_set steps := (i1 + Ω.length - i2) % Ω.length with hsteps
  wr_set cyc := lcChordCycleDet M ⟨f, hf⟩ Ω.length i1 i2 Φ with hcycdef
  have hsteps_lt : steps < Ω.length := Nat.mod_lt _ hom
  have hcycL : cyc.1.length = Φ.length + steps := by
    simp only [cyc, lcChordCycleDet, List.length_append, glue_lcFlagsFin_length M Φ hPhiF,
      List.length_map, List.length_range, steps]
  have hcost_mono : peelMapSideCost M.F cyc.1.length ≤ peelMapSideCost M.F (Φ.length + Ω.length) :=
    peelMapSideCost_mono_len (by wr_omega)
  have hv1_eq : nds[0]'hnds = nds.getD 0 0 := (List.getD_eq_getElem nds 0 hnds).symm
  have hv2_eq : nds[nds.length - 1]'(by wr_omega) = nds.getLastD 0 := list_getElem_last' nds hnds
  sep_words
  sep_step
  rw [hv1_eq]
  sep_step
  have hv2' : v2 = nds.getLastD 0 := hv2.trans hv2_eq
  subst hv2'
  sep_step from (Ω, nds.getD 0 0)
  have hi1' : i1_1 = i1 := by assumption
  subst hi1'
  sep_step from (Ω, nds.getLastD 0)
  have hi2' : i2_1 = i2 := by assumption
  subst hi2'
  sep_step from (⟨M, f, hf, Ω.length, i1, i2, Φ⟩ : ChordCycleInput)
  have hfS' : fSide = cyc.2.1 := by assumption
  subst hfS'
  sep_step
  sep_step
  have hcycLen_eq : Φ.length + steps = cyc.1.length := hcycL.symm
  sep_apply (show Assn.free pMeta 4 = Assn.free pMeta 3 * Assn.free (pMeta + 3) 1 by
    rw [← Assn.free_add'])
  sep_apply (show Assn.free pCycA (Φ.length + steps) = Assn.free pCycA cyc.1.length by
    rw [hcycLen_eq])
  have hpCy' : pCyc + cyc.1.length < 2 ^ w := by wr_omega
  have hpCA' : pCycA + cyc.1.length < 2 ^ w := by wr_omega
  have hpMe3 : pMeta + 3 + 1 < 2 ^ w := by wr_omega
  sep_step from (⟨M, cyc.1, cyc.2, rTank⟩ : PeelMapInput)
  have hF'eq : F' = (lcPeelDet M cyc.1 cyc.2).1.F := by assumption
  subst hF'eq
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list pMeta ((((List.replicate 3 0).set 0 i1).set 1 i2).set 2
      (lcPeelDet M cyc.1 cyc.2).1.F) * Assn.list (pMeta + 3) [(lcPeelDet M cyc.1 cyc.2).2.2.2] =
      Assn.list pMeta [i1, i2, (lcPeelDet M cyc.1 cyc.2).1.F, (lcPeelDet M cyc.1 cyc.2).2.2.2] by
    rw [← list_set3_append, Assn.list_append]; simp)
  have hch : lcBuildChordPiece M f Ω Φ nds =
      { Φ := Φ, nds := nds, i1 := i1, i2 := i2,
        piece := (lcPeelDet M cyc.1 cyc.2).1,
        side := (lcPeelDet M cyc.1 cyc.2).2.1,
        otn := (lcPeelDet M cyc.1 cyc.2).2.2.1,
        bdry := (lcPeelDet M cyc.1 cyc.2).2.2.2 } := by
    unfold lcBuildChordPiece
    simp only [hf, ↓reduceDIte, ← hi1def, ← hi2def, ← hcycdef]
  rw [hch]
  dsimp only [cropFindIdxCost, lcChordCycleCost, lcPeelCycleCost]
  sep_run

end MinorDecomp
