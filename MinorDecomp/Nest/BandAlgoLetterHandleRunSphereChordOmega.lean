/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1d-i: Rotated Hole Boundary and Four Gaps (`lhRunSphChordOmega`)

1-call helper wrapping `lhBuildOmegaGaps`: reads `holeOut`, `|Ω_g|`, `pOmG`, `pT0A`, `pT1A`,
the four boundary corners `x1A, yRA, x1B, yRB`, and the four boundary lengths from
`pMeta0[0,1,3,4]`, computes `(Ωc, inG1, inG2, inG3, inG4, fa)` into a `5 * |Ω_g| + 4`-word bump
slice at `hpOm`, writes the 6 scalars to `pMeta0[6..11]` and 5 pointers to `pMeta14[6..10]`, and
preserves every allocated word inside `Assn.block hpOm (5 * |Ω_g| + 4)` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordOmega`. -/
structure LhRunSphChordOmegaInput where
  Ω_g : List ℕ
  x1A : ℕ
  yRA : ℕ
  x1B : ℕ
  yRB : ℕ
  nXb0 : ℕ
  nYb0 : ℕ
  nLam0 : ℕ
  nXb1 : ℕ
  nYb1 : ℕ
  nLam1 : ℕ
  M_A : NodeMap
  holeOut : Fin M_A.F
  dCr : List ℕ
  dRc0 : List ℕ
  dRc1 : List ℕ
  dRfA : List ℕ
  pOmG : ℕ
  pT0A : ℕ
  pT1A : ℕ

/-- Bump-heap space used by `lhRunSphChordOmega`. -/
def lhRunSphChordOmegaSpace (nOm : ℕ) : ℕ :=
  5 * nOm + 4

/-- Linear cost bound for `lhRunSphChordOmega`. -/
def lhRunSphChordOmegaCost (nOm : ℕ) : ℕ :=
  lhBuildOmegaGapsCost nOm + 300

/-- Precondition bundle for `lhRunSphChordOmega`. -/
structure LhRunSphChordOmegaValid (w : ℕ) (x : LhRunSphChordOmegaInput)
    (pCrop pRect0 pRect1 pRefA hpOm pMeta0 pMeta14 : ℕ) : Prop where
  hdCrL : 48 ≤ x.dCr.length
  hdRc0L : 8 ≤ x.dRc0.length
  hdRc1L : 8 ≤ x.dRc1.length
  hdRfAL : 4 ≤ x.dRfA.length
  hc8 : x.dCr.getD 8 0 = x.holeOut.1
  hc12 : x.dCr.getD 12 0 = x.Ω_g.length
  hc47 : x.dCr.getD 47 0 = x.pOmG
  hrf2 : x.dRfA.getD 2 0 = x.pT0A
  hrf3 : x.dRfA.getD 3 0 = x.pT1A
  hr0_5 : x.dRc0.getD 5 0 = x.x1A
  hr0_7 : x.dRc0.getD 7 0 = x.yRA
  hr1_5 : x.dRc1.getD 5 0 = x.x1B
  hr1_7 : x.dRc1.getD 7 0 = x.yRB
  hPart1 : x.nXb0 ≤ (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.x1B
  hPart2 : (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.x1B + x.nXb1 ≤
    (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.yRA
  hPart3 : (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.yRA + x.nYb0 ≤
    (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.yRB
  hPart4 : (x.Ω_g.rotate (x.Ω_g.idxOf x.x1A)).idxOf x.yRB + x.nYb1 ≤ x.Ω_g.length
  hx1A : x.x1A < 2 ^ w
  hyRA : x.yRA < 2 ^ w
  hx1B : x.x1B < 2 ^ w
  hyRB : x.yRB < 2 ^ w
  hpCrop : pCrop + x.dCr.length < 2 ^ w
  hpRect0 : pRect0 + x.dRc0.length < 2 ^ w
  hpRect1 : pRect1 + x.dRc1.length < 2 ^ w
  hpRefA : pRefA + x.dRfA.length < 2 ^ w
  hpOmG : x.pOmG + x.Ω_g.length < 2 ^ w
  hpT0A : x.pT0A + x.M_A.F < 2 ^ w
  hpT1A : x.pT1A + x.M_A.F < 2 ^ w
  hhpOm : hpOm + lhRunSphChordOmegaSpace x.Ω_g.length < 2 ^ w
  hpMeta0 : pMeta0 + 12 < 2 ^ w
  hpMeta14 : pMeta14 + 11 < 2 ^ w
  hw4 : 4 < 2 ^ w

/-- Build `Ωc`, `inG1..inG4`, and `fa`, writing metadata slots `pMeta0[6..11]` and `pMeta14[6..10]`. -/
wram_def lhRunSphChordOmega (omegaGapsP : ℕ)
    (pCrop, pRect0, pRect1, pRefA, hpOm, pMeta0, pMeta14) {
  holeOut := mem[pCrop + 8]
  nOm := mem[pCrop + 12]
  pOmG := mem[pCrop + 47]
  pT0A := mem[pRefA + 2]
  pT1A := mem[pRefA + 3]
  x1A := mem[pRect0 + 5]
  yRA := mem[pRect0 + 7]
  x1B := mem[pRect1 + 5]
  yRB := mem[pRect1 + 7]
  nXbA := mem[pMeta0 + 0]
  nYbA := mem[pMeta0 + 1]
  nXbB := mem[pMeta0 + 3]
  nYbB := mem[pMeta0 + 4]
  pG1 := hpOm + nOm
  pG2 := pG1 + nOm
  pG3 := pG2 + nOm
  pG4 := pG3 + nOm
  pLens := pG4 + nOm
  fa := omegaGapsP(pOmG, nOm, x1A, x1B, yRA, yRB, nXbA, nXbB, nYbA, nYbB,
    pT0A, pT1A, holeOut, hpOm, pG1, pG2, pG3, pG4, pLens)
  l1 := mem[pLens + 0]
  l2 := mem[pLens + 1]
  l3 := mem[pLens + 2]
  l4 := mem[pLens + 3]
  mem[pMeta0 + 6] := nOm
  mem[pMeta0 + 7] := l1
  mem[pMeta0 + 8] := l2
  mem[pMeta0 + 9] := l3
  mem[pMeta0 + 10] := l4
  mem[pMeta0 + 11] := fa
  mem[pMeta14 + 6] := hpOm
  mem[pMeta14 + 7] := pG1
  mem[pMeta14 + 8] := pG2
  mem[pMeta14 + 9] := pG3
  mem[pMeta14 + 10] := pG4
  ret := pLens + 4
  return ret
}

/-- Specification of `lhRunSphChordOmega`. -/
def lhRunSphChordOmegaSpec (w : ℕ) : Spec LhRunSphChordOmegaInput where
  pre := fun x args =>
    ⨆ (pCrop : ℕ) (pRect0 : ℕ) (pRect1 : ℕ) (pRefA : ℕ) (hpOm : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ),
      ⌜args = [pCrop, pRect0, pRect1, pRefA, hpOm, pMeta0, pMeta14] ∧
        LhRunSphChordOmegaValid w x pCrop pRect0 pRect1 pRefA hpOm pMeta0 pMeta14⌝ *
      Assn.list pCrop x.dCr * Assn.list pRect0 x.dRc0 *
      Assn.list pRect1 x.dRc1 * Assn.list pRefA x.dRfA *
      Assn.list x.pOmG x.Ω_g *
      Assn.list x.pT0A (mapT0Table x.M_A.toMap) * Assn.list x.pT1A (mapT1Table x.M_A.toMap) *
      Assn.list pMeta0 [x.nXb0, x.nYb0, x.nLam0] *
      Assn.list (pMeta0 + 3) [x.nXb1, x.nYb1, x.nLam1] *
      Assn.free (pMeta0 + 6) 6 *
      Assn.free (pMeta14 + 6) 5 *
      Assn.free hpOm (lhRunSphChordOmegaSpace x.Ω_g.length)
  post := fun x args ret =>
    let shift := x.Ω_g.idxOf x.x1A
    let Ωc := x.Ω_g.rotate shift
    let pXB := Ωc.idxOf x.x1B
    let pYA := Ωc.idxOf x.yRA
    let pYB := Ωc.idxOf x.yRB
    let inG1 := lcSlice Ωc x.nXb0 pXB
    let inG2 := lcSlice Ωc (pXB + x.nXb1) pYA
    let inG3 := lcSlice Ωc (pYA + x.nYb0) pYB
    let inG4 := Ωc.drop (pYB + x.nYb1)
    let fa := (x.M_A.faceStep^[shift] x.holeOut).1
    let nOm := x.Ω_g.length
    ⨆ (pCrop : ℕ) (pRect0 : ℕ) (pRect1 : ℕ) (pRefA : ℕ) (hpOm : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ)
      (junk : Assn),
      let pG1 := hpOm + nOm
      let pG2 := pG1 + nOm
      let pG3 := pG2 + nOm
      let pG4 := pG3 + nOm
      ⌜args = [pCrop, pRect0, pRect1, pRefA, hpOm, pMeta0, pMeta14] ∧
        ret = hpOm + lhRunSphChordOmegaSpace nOm ∧
        Assn.list hpOm Ωc * Assn.list pG1 inG1 * Assn.list pG2 inG2 *
        Assn.list pG3 inG3 * Assn.list pG4 inG4 * junk ≤
          Assn.block hpOm (lhRunSphChordOmegaSpace nOm)⌝ *
      Assn.list pCrop x.dCr * Assn.list pRect0 x.dRc0 *
      Assn.list pRect1 x.dRc1 * Assn.list pRefA x.dRfA *
      Assn.list x.pOmG x.Ω_g *
      Assn.list x.pT0A (mapT0Table x.M_A.toMap) * Assn.list x.pT1A (mapT1Table x.M_A.toMap) *
      Assn.list pMeta0 [x.nXb0, x.nYb0, x.nLam0] *
      Assn.list (pMeta0 + 3) [x.nXb1, x.nYb1, x.nLam1] *
      Assn.list (pMeta0 + 6) [Ωc.length, inG1.length, inG2.length, inG3.length, inG4.length, fa] *
      Assn.list (pMeta14 + 6) [hpOm, pG1, pG2, pG3, pG4] *
      Assn.list hpOm Ωc * Assn.list pG1 inG1 * Assn.list pG2 inG2 *
      Assn.list pG3 inG3 * Assn.list pG4 inG4 * junk

end

private lemma tab_eq_mapT0_co (M : NodeMap) : tab M.F M.t0N = mapT0Table M.toMap := by
  apply List.ext_getElem (by simp [tab, mapT0Table])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, mapT0Table, Map.t0N, hlt]

private lemma tab_eq_mapT1_co (M : NodeMap) : tab M.F M.t1N = mapT1Table M.toMap := by
  apply List.ext_getElem (by simp [tab, mapT1Table])
  intro i hi _
  have hlt : i < M.F := by simpa [tab] using hi
  simp [tab, mapT1Table, Map.t1N, hlt]

private lemma free_split_om_co (b nOm l1 l2 l3 l4 : ℕ)
    (hl1 : l1 ≤ nOm) (hl2 : l2 ≤ nOm) (hl3 : l3 ≤ nOm) (hl4 : l4 ≤ nOm) :
    Assn.free b (5 * nOm + 4) =
      Assn.free b nOm *
      Assn.free (b + nOm) l1 * Assn.free (b + nOm + l1) (nOm - l1) *
      Assn.free (b + nOm + nOm) l2 * Assn.free (b + nOm + nOm + l2) (nOm - l2) *
      Assn.free (b + nOm + nOm + nOm) l3 * Assn.free (b + nOm + nOm + nOm + l3) (nOm - l3) *
      Assn.free (b + nOm + nOm + nOm + nOm) l4 * Assn.free (b + nOm + nOm + nOm + nOm + l4) (nOm - l4) *
      Assn.free (b + nOm + nOm + nOm + nOm + nOm) 4 := by
  simp only [mul_assoc]
  rw [← mul_assoc (Assn.free (b + nOm + nOm + nOm + nOm) l4),
    ← Assn.free_add' (b + nOm + nOm + nOm + nOm) l4 (nOm - l4), Nat.add_sub_of_le hl4,
    ← Assn.free_add' (b + nOm + nOm + nOm + nOm) nOm 4,
    ← mul_assoc (Assn.free (b + nOm + nOm + nOm) l3),
    ← Assn.free_add' (b + nOm + nOm + nOm) l3 (nOm - l3), Nat.add_sub_of_le hl3,
    ← Assn.free_add' (b + nOm + nOm + nOm) nOm (nOm + 4),
    ← mul_assoc (Assn.free (b + nOm + nOm) l2),
    ← Assn.free_add' (b + nOm + nOm) l2 (nOm - l2), Nat.add_sub_of_le hl2,
    ← Assn.free_add' (b + nOm + nOm) nOm (nOm + (nOm + 4)),
    ← mul_assoc (Assn.free (b + nOm) l1),
    ← Assn.free_add' (b + nOm) l1 (nOm - l1), Nat.add_sub_of_le hl1,
    ← Assn.free_add' (b + nOm) nOm (nOm + (nOm + (nOm + 4))),
    ← Assn.free_add' b nOm (nOm + (nOm + (nOm + (nOm + 4))))]
  congr 1; wr_omega

private lemma free6_split_co (p : ℕ) :
    Assn.free p 6 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) * ((p + 4) ↦ 0) * ((p + 5) ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma free5_split_co (p : ℕ) :
    Assn.free p 5 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) * ((p + 4) ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma list6_join_co (p a0 a1 a2 a3 a4 a5 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) * ((p + 3) ↦ a3) * ((p + 4) ↦ a4) * ((p + 5) ↦ a5) =
      Assn.list p [a0, a1, a2, a3, a4, a5] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma list5_join_co (p a0 a1 a2 a3 a4 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) * ((p + 3) ↦ a3) * ((p + 4) ↦ a4) =
      Assn.list p [a0, a1, a2, a3, a4] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma list_free_le_block_co (p n : ℕ) (xs : List ℕ) (hle : xs.length ≤ n) :
    Assn.list p xs * Assn.free (p + xs.length) (n - xs.length) ≤ Assn.block p n := by
  calc Assn.list p xs * Assn.free (p + xs.length) (n - xs.length)
        ≤ Assn.block p xs.length * Assn.block (p + xs.length) (n - xs.length) :=
      Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block p (xs.length + (n - xs.length)) := (Assn.block_add _ _ _).symm
    _ = Assn.block p n := by rw [Nat.add_sub_of_le hle]

private lemma block_pack_co (hpOm nOm : ℕ) (Ωc g1 g2 g3 g4 lens : List ℕ)
    (hOm : Ωc.length = nOm) (hg1 : g1.length ≤ nOm) (hg2 : g2.length ≤ nOm)
    (hg3 : g3.length ≤ nOm) (hg4 : g4.length ≤ nOm) (hlens : lens.length = 4) :
    let pG1 := hpOm + nOm
    let pG2 := pG1 + nOm
    let pG3 := pG2 + nOm
    let pG4 := pG3 + nOm
    let pLens := pG4 + nOm
    Assn.list hpOm Ωc * Assn.list pG1 g1 * Assn.list pG2 g2 *
    Assn.list pG3 g3 * Assn.list pG4 g4 *
    (Assn.free (pG1 + g1.length) (nOm - g1.length) *
     Assn.free (pG2 + g2.length) (nOm - g2.length) *
     Assn.free (pG3 + g3.length) (nOm - g3.length) *
     Assn.free (pG4 + g4.length) (nOm - g4.length) *
     Assn.list pLens lens) ≤ Assn.block hpOm (5 * nOm + 4) := by
  dsimp only
  wr_set pG1 := hpOm + nOm
  wr_set pG2 := pG1 + nOm
  wr_set pG3 := pG2 + nOm
  wr_set pG4 := pG3 + nOm
  wr_set pLens := pG4 + nOm
  have h1 : Assn.list hpOm Ωc ≤ Assn.block hpOm nOm := Assn.list_le_block hOm
  have h2 := list_free_le_block_co pG1 nOm g1 hg1
  have h3 := list_free_le_block_co pG2 nOm g2 hg2
  have h4 := list_free_le_block_co pG3 nOm g3 hg3
  have h5 := list_free_le_block_co pG4 nOm g4 hg4
  have h6 : Assn.list pLens lens ≤ Assn.block pLens 4 := Assn.list_le_block hlens
  have hB : Assn.block hpOm nOm * Assn.block pG1 nOm * Assn.block pG2 nOm *
      Assn.block pG3 nOm * Assn.block pG4 nOm * Assn.block pLens 4 =
      Assn.block hpOm (5 * nOm + 4) := by
    have ha : pG1 = hpOm + nOm := rfl
    have hb : pG2 = hpOm + (nOm + nOm) := by dsimp only [pG2, pG1]; wr_omega
    have hc : pG3 = hpOm + (nOm + nOm + nOm) := by dsimp only [pG3, pG2, pG1]; wr_omega
    have hd : pG4 = hpOm + (nOm + nOm + nOm + nOm) := by dsimp only [pG4, pG3, pG2, pG1]; wr_omega
    have he : pLens = hpOm + (nOm + nOm + nOm + nOm + nOm) := by dsimp only [pLens, pG4, pG3, pG2, pG1]; wr_omega
    rw [ha, ← Assn.block_add, hb, ← Assn.block_add, hc, ← Assn.block_add,
      hd, ← Assn.block_add, he, ← Assn.block_add]
    congr 1; wr_omega
  calc _ = Assn.list hpOm Ωc *
          (Assn.list pG1 g1 * Assn.free (pG1 + g1.length) (nOm - g1.length)) *
          (Assn.list pG2 g2 * Assn.free (pG2 + g2.length) (nOm - g2.length)) *
          (Assn.list pG3 g3 * Assn.free (pG3 + g3.length) (nOm - g3.length)) *
          (Assn.list pG4 g4 * Assn.free (pG4 + g4.length) (nOm - g4.length)) *
          Assn.list pLens lens := by ac_rfl
    _ ≤ Assn.block hpOm nOm * Assn.block pG1 nOm * Assn.block pG2 nOm *
        Assn.block pG3 nOm * Assn.block pG4 nOm * Assn.block pLens 4 :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) h4) h5) h6
    _ = Assn.block hpOm (5 * nOm + 4) := hB

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphChordOmega`. -/
theorem lhRunSphChordOmega_meets {w : ℕ} {p : Program} {fn omegaGapsP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphChordOmega omegaGapsP))
    (hOG : Meets w p omegaGapsP ((lhBuildOmegaGapsSpec w).withCost fun x _ =>
      lhBuildOmegaGapsCost x.Ω_g.length)) :
    Meets w p fn ((lhRunSphChordOmegaSpec w).withCost fun x _ =>
      lhRunSphChordOmegaCost x.Ω_g.length) := by
  sep_enter x with hV
  rcases x with ⟨Ω_g, x1A, yRA, x1B, yRB, nXb0, nYb0, nLam0, nXb1, nYb1, nLam1,
    M_A, holeOut, dCr, dRc0, dRc1, dRfA, pOmG, pT0A, pT1A⟩
  rcases hV with ⟨hdCrL, hdRc0L, hdRc1L, hdRfAL,
    hc8, hc12, hc47, hrf2, hrf3, hr0_5, hr0_7, hr1_5, hr1_7,
    hpt1, hpt2, hpt3, hpt4, hx1A, hyRA, hx1B, hyRB,
    hpCr, hpR0, hpR1, hpRfA, hpOmG, hpT0A, hpT1A, hhpOm, hpM0, hpM14, hw4⟩
  dsimp only [lhRunSphChordOmegaSpace, lhRunSphChordOmegaCost] at *
  wr_set shift := Ω_g.idxOf x1A
  wr_set Ωc := Ω_g.rotate shift
  wr_set pXB := Ωc.idxOf x1B
  wr_set pYA := Ωc.idxOf yRA
  wr_set pYB := Ωc.idxOf yRB
  wr_set inG1 := lcSlice Ωc nXb0 pXB
  wr_set inG2 := lcSlice Ωc (pXB + nXb1) pYA
  wr_set inG3 := lcSlice Ωc (pYA + nYb0) pYB
  wr_set inG4 := Ωc.drop (pYB + nYb1)
  have hOmCL : Ωc.length = Ω_g.length := List.length_rotate Ω_g shift
  have hg1Le : inG1.length ≤ Ω_g.length := by simp [inG1, lcSlice, hOmCL]
  have hg2Le : inG2.length ≤ Ω_g.length := by simp [inG2, lcSlice, hOmCL]
  have hg3Le : inG3.length ≤ Ω_g.length := by simp [inG3, lcSlice, hOmCL]
  have hg4Le : inG4.length ≤ Ω_g.length := by simp [inG4, hOmCL]
  have hget : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length), L[i]'hi = L.getD i 0 :=
    fun L i hi => (List.getD_eq_getElem L 0 hi).symm
  have hdCr8 : dCr[8]'(by wr_omega) = holeOut.1 := by rw [hget _ _ (by wr_omega), hc8]
  have hdCr12 : dCr[12]'(by wr_omega) = Ω_g.length := by rw [hget _ _ (by wr_omega), hc12]
  have hdCr47 : dCr[47]'(by wr_omega) = pOmG := by rw [hget _ _ (by wr_omega), hc47]
  have hdRf2 : dRfA[2]'(by wr_omega) = pT0A := by rw [hget _ _ (by wr_omega), hrf2]
  have hdRf3 : dRfA[3]'(by wr_omega) = pT1A := by rw [hget _ _ (by wr_omega), hrf3]
  have hdR0_5 : dRc0[5]'(by wr_omega) = x1A := by rw [hget _ _ (by wr_omega), hr0_5]
  have hdR0_7 : dRc0[7]'(by wr_omega) = yRA := by rw [hget _ _ (by wr_omega), hr0_7]
  have hdR1_5 : dRc1[5]'(by wr_omega) = x1B := by rw [hget _ _ (by wr_omega), hr1_5]
  have hdR1_7 : dRc1[7]'(by wr_omega) = yRB := by rw [hget _ _ (by wr_omega), hr1_7]
  -- 13 loads + 5 pointer additions
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  rw [hdCr8, hdCr12, hdCr47, hdRf2, hdRf3, hdR0_5, hdR0_7, hdR1_5, hdR1_7]
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply free_split_om_co hpOm Ω_g.length inG1.length inG2.length inG3.length inG4.length
    hg1Le hg2Le hg3Le hg4Le
  rw [← tab_eq_mapT0_co M_A, ← tab_eq_mapT1_co M_A]
  have hpG1Eq : pG1 = hpOm + Ω_g.length := by wr_omega
  have hpG2Eq : pG2 = hpOm + Ω_g.length + Ω_g.length := by wr_omega
  have hpG3Eq : pG3 = hpOm + Ω_g.length + Ω_g.length + Ω_g.length := by wr_omega
  have hpG4Eq : pG4 = hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length := by wr_omega
  have hpLensEq : pLens = hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length := by wr_omega
  have hnXbA' : nXbA = nXb0 := hnXbA
  have hnYbA' : nYbA = nYb0 := hnYbA
  have hnXbB' : nXbB = nXb1 := hnXbB
  have hnYbB' : nYbB = nYb1 := hnYbB
  have hpG1W : hpOm + Ω_g.length + inG1.length < 2 ^ w := by wr_omega
  have hpG2W : hpOm + Ω_g.length + Ω_g.length + inG2.length < 2 ^ w := by wr_omega
  have hpG3W : hpOm + Ω_g.length + Ω_g.length + Ω_g.length + inG3.length < 2 ^ w := by wr_omega
  have hpG4W : hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + inG4.length < 2 ^ w := by wr_omega
  have hpLensW : hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + 4 < 2 ^ w := by wr_omega
  have h2OmW : 2 * Ω_g.length < 2 ^ w := by wr_omega
  have hOmCW : hpOm + Ω_g.length < 2 ^ w := by wr_omega
  rw [hpG1Eq, hpG2Eq, hpG3Eq, hpG4Eq, hpLensEq, hnXbA', hnYbA', hnXbB', hnYbB']
  sep_step from (⟨Ω_g, x1A, x1B, yRA, yRB, nXb0, nXb1, nYb0, nYb1,
    M_A, M_A.F, holeOut⟩ : HandleOmegaGapsInput)
  rw [tab_eq_mapT0_co M_A, tab_eq_mapT1_co M_A]
  sep_step; sep_step; sep_step; sep_step
  have hl1' : l1 = inG1.length := hl1
  have hl2' : l2 = inG2.length := hl2
  have hl3' : l3 = inG3.length := hl3
  have hl4' : l4 = inG4.length := hl4
  rw [hl1', hl2', hl3', hl4']
  sep_apply free6_split_co (pMeta0 + 6)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply list6_join_co (pMeta0 + 6) Ω_g.length inG1.length inG2.length inG3.length inG4.length
    (M_A.faceStep^[shift] holeOut).1
  sep_apply (show Assn.list (pMeta0 + 6) [Ω_g.length, inG1.length, inG2.length, inG3.length,
      inG4.length, (M_A.faceStep^[shift] holeOut).1] =
    Assn.list (pMeta0 + 6) [Ωc.length, inG1.length, inG2.length, inG3.length,
      inG4.length, (M_A.faceStep^[shift] holeOut).1] by rw [hOmCL])
  sep_apply free5_split_co (pMeta14 + 6)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply list5_join_co (pMeta14 + 6) hpOm (hpOm + Ω_g.length) (hpOm + Ω_g.length + Ω_g.length)
    (hpOm + Ω_g.length + Ω_g.length + Ω_g.length)
    (hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length)
  sep_step -- ret := pLens + 4
  have hBlk := block_pack_co hpOm Ω_g.length Ωc inG1 inG2 inG3 inG4
    [inG1.length, inG2.length, inG3.length, inG4.length] hOmCL hg1Le hg2Le hg3Le hg4Le rfl
  let junk : Assn :=
    Assn.free (hpOm + Ω_g.length + inG1.length) (Ω_g.length - inG1.length) *
    Assn.free (hpOm + Ω_g.length + Ω_g.length + inG2.length) (Ω_g.length - inG2.length) *
    Assn.free (hpOm + Ω_g.length + Ω_g.length + Ω_g.length + inG3.length) (Ω_g.length - inG3.length) *
    Assn.free (hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + inG4.length) (Ω_g.length - inG4.length) *
    Assn.list (hpOm + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length)
      [inG1.length, inG2.length, inG3.length, inG4.length]
  refine SE.ret (v := hpOm + (5 * Ω_g.length + 4)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pCrop, pRect0, pRect1, pRefA, hpOm, pMeta0, pMeta14, junk
  dsimp only [junk]
  sep_entail
  exact hBlk

end

end MinorDecomp
