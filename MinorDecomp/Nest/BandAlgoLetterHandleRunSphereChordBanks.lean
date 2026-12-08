/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordBanksOne
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordOmega
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1d: Boundaries, Λ, Rotated Ωc, and Four Gaps (`lhRunSphChordBanks`)

3-call helper composing `lhRunSphChordBanksOne` (for `rc 0` and `rc 1`) and `lhRunSphChordOmega`
to materialize `Xb 0, Yb 0, Λ 0, Xb 1, Yb 1, Λ 1, Ωc, inG1, inG2, inG3, inG4` into a single
contiguous bump-heap slice `hp`, writing `pMeta0[0..11]` (the 12 bank/gap/fa scalars) and
`pMeta14[0..10]` (the 11 bank/gap pointers), and preserving every allocated word inside
`Assn.block hp (lhRunSphChordBanksSpace ...)` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordBanks`. -/
structure LhRunSphChordBanksInput where
  rc0 : LetterCrossRectDet
  rc1 : LetterCrossRectDet
  Ω_g : List ℕ
  M_A : NodeMap
  holeOut : Fin M_A.F
  dCr : List ℕ
  dRc0 : List ℕ
  dRc1 : List ℕ
  dRfA : List ℕ
  pOmG : ℕ
  pT0A : ℕ
  pT1A : ℕ
  pInX0 : ℕ
  pInR0 : ℕ
  pInY0 : ℕ
  pInL0 : ℕ
  pInX1 : ℕ
  pInR1 : ℕ
  pInY1 : ℕ
  pInL1 : ℕ

/-- Bump-heap space used by `lhRunSphChordBanks`. -/
def lhRunSphChordBanksSpace (rc0 rc1 : LetterCrossRectDet) (nOm : ℕ) : ℕ :=
  lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 + lhRunSphChordOmegaSpace nOm

/-- Linear cost bound for `lhRunSphChordBanks`. -/
def lhRunSphChordBanksCost (rc0 rc1 : LetterCrossRectDet) (nOm : ℕ) : ℕ :=
  lhRunSphChordBanksOneCost rc0 + lhRunSphChordBanksOneCost rc1 + lhRunSphChordOmegaCost nOm + 120

/-- Heap assertion for the 11 bank/gap tables emitted at `hp` by `lhRunSphChordBanks`. -/
def lhRunSphChordBanksOutAssn (hp : ℕ) (rc0 rc1 : LetterCrossRectDet) (Ω_g : List ℕ) : Assn :=
  let Xb0 := [rc0.x1] ++ rc0.inX ++ [rc0.xR]
  let Yb0 := [rc0.yR] ++ rc0.inY ++ [rc0.y1]
  let Lam0 := Xb0 ++ rc0.inR ++ Yb0 ++ rc0.inL
  let Xb1 := [rc1.x1] ++ rc1.inX ++ [rc1.xR]
  let Yb1 := [rc1.yR] ++ rc1.inY ++ [rc1.y1]
  let Lam1 := Xb1 ++ rc1.inR ++ Yb1 ++ rc1.inL
  let shift := Ω_g.idxOf rc0.x1
  let Ωc := Ω_g.rotate shift
  let pXB := Ωc.idxOf rc1.x1
  let pYA := Ωc.idxOf rc0.yR
  let pYB := Ωc.idxOf rc1.yR
  let inG1 := lcSlice Ωc Xb0.length pXB
  let inG2 := lcSlice Ωc (pXB + Xb1.length) pYA
  let inG3 := lcSlice Ωc (pYA + Yb0.length) pYB
  let inG4 := Ωc.drop (pYB + Yb1.length)
  let pXb0 := hp
  let pYb0 := pXb0 + Xb0.length
  let pLam0 := pYb0 + Yb0.length
  let pXb1 := hp + lhRunSphChordBanksOneSpace rc0
  let pYb1 := pXb1 + Xb1.length
  let pLam1 := pYb1 + Yb1.length
  let pOmC := pXb1 + lhRunSphChordBanksOneSpace rc1
  let pG1 := pOmC + Ω_g.length
  let pG2 := pG1 + Ω_g.length
  let pG3 := pG2 + Ω_g.length
  let pG4 := pG3 + Ω_g.length
  Assn.list pXb0 Xb0 * Assn.list pYb0 Yb0 * Assn.list pLam0 Lam0 *
  Assn.list pXb1 Xb1 * Assn.list pYb1 Yb1 * Assn.list pLam1 Lam1 *
  Assn.list pOmC Ωc * Assn.list pG1 inG1 * Assn.list pG2 inG2 *
  Assn.list pG3 inG3 * Assn.list pG4 inG4

/-- The 12 bank/gap/fa scalar metadata words written at `pMeta0[0..11]`. -/
def lhRunSphChordBanksMeta0 (rc0 rc1 : LetterCrossRectDet) (Ω_g : List ℕ)
    (M_A : NodeMap) (holeOut : Fin M_A.F) : List ℕ :=
  let Xb0 := [rc0.x1] ++ rc0.inX ++ [rc0.xR]
  let Yb0 := [rc0.yR] ++ rc0.inY ++ [rc0.y1]
  let Lam0 := Xb0 ++ rc0.inR ++ Yb0 ++ rc0.inL
  let Xb1 := [rc1.x1] ++ rc1.inX ++ [rc1.xR]
  let Yb1 := [rc1.yR] ++ rc1.inY ++ [rc1.y1]
  let Lam1 := Xb1 ++ rc1.inR ++ Yb1 ++ rc1.inL
  let shift := Ω_g.idxOf rc0.x1
  let Ωc := Ω_g.rotate shift
  let pXB := Ωc.idxOf rc1.x1
  let pYA := Ωc.idxOf rc0.yR
  let pYB := Ωc.idxOf rc1.yR
  let inG1 := lcSlice Ωc Xb0.length pXB
  let inG2 := lcSlice Ωc (pXB + Xb1.length) pYA
  let inG3 := lcSlice Ωc (pYA + Yb0.length) pYB
  let inG4 := Ωc.drop (pYB + Yb1.length)
  let fa := (M_A.faceStep^[shift] holeOut).1
  [Xb0.length, Yb0.length, Lam0.length, Xb1.length, Yb1.length, Lam1.length,
   Ωc.length, inG1.length, inG2.length, inG3.length, inG4.length, fa]

/-- The 11 bank/gap pointer metadata words written at `pMeta14[0..10]`. -/
def lhRunSphChordBanksMeta14 (hp : ℕ) (rc0 rc1 : LetterCrossRectDet) (nOm : ℕ) : List ℕ :=
  let Xb0 := [rc0.x1] ++ rc0.inX ++ [rc0.xR]
  let Yb0 := [rc0.yR] ++ rc0.inY ++ [rc0.y1]
  let Xb1 := [rc1.x1] ++ rc1.inX ++ [rc1.xR]
  let Yb1 := [rc1.yR] ++ rc1.inY ++ [rc1.y1]
  let pXb1 := hp + lhRunSphChordBanksOneSpace rc0
  let pOmC := pXb1 + lhRunSphChordBanksOneSpace rc1
  [hp, hp + Xb0.length, hp + Xb0.length + Yb0.length,
   pXb1, pXb1 + Xb1.length, pXb1 + Xb1.length + Yb1.length,
   pOmC, pOmC + nOm, pOmC + nOm + nOm, pOmC + nOm + nOm + nOm,
   pOmC + nOm + nOm + nOm + nOm]

/-- Read-only input tables of `lhRunSphChordBanks` (bundled as 3 atoms for fast framing). -/
def lhRunSphChordBanksInAssn (x : LhRunSphChordBanksInput) (pCrop pRect0 pRect1 pRefA : ℕ) : Assn :=
  (Assn.list pRect0 x.dRc0 * Assn.list x.pInX0 x.rc0.inX * Assn.list x.pInR0 x.rc0.inR *
    Assn.list x.pInY0 x.rc0.inY * Assn.list x.pInL0 x.rc0.inL) *
  (Assn.list pRect1 x.dRc1 * Assn.list x.pInX1 x.rc1.inX * Assn.list x.pInR1 x.rc1.inR *
    Assn.list x.pInY1 x.rc1.inY * Assn.list x.pInL1 x.rc1.inL) *
  (Assn.list pCrop x.dCr * Assn.list pRefA x.dRfA * Assn.list x.pOmG x.Ω_g *
    Assn.list x.pT0A (mapT0Table x.M_A.toMap) * Assn.list x.pT1A (mapT1Table x.M_A.toMap))

/-- Precondition bundle for `lhRunSphChordBanks`. -/
structure LhRunSphChordBanksValid (w : ℕ) (x : LhRunSphChordBanksInput)
    (pCrop pRect0 pRect1 pRefA hp pMeta0 pMeta14 : ℕ) : Prop where
  hdCrL : 48 ≤ x.dCr.length
  hdRc0L : x.dRc0.length = 38
  hdRc1L : x.dRc1.length = 38
  hdRfAL : 4 ≤ x.dRfA.length
  hc8 : x.dCr.getD 8 0 = x.holeOut.1
  hc12 : x.dCr.getD 12 0 = x.Ω_g.length
  hc47 : x.dCr.getD 47 0 = x.pOmG
  hrf2 : x.dRfA.getD 2 0 = x.pT0A
  hrf3 : x.dRfA.getD 3 0 = x.pT1A
  hr0_5 : x.dRc0.getD 5 0 = x.rc0.x1
  hr0_6 : x.dRc0.getD 6 0 = x.rc0.xR
  hr0_7 : x.dRc0.getD 7 0 = x.rc0.yR
  hr0_8 : x.dRc0.getD 8 0 = x.rc0.y1
  hr0_9 : x.dRc0.getD 9 0 = x.rc0.inX.length
  hr0_10 : x.dRc0.getD 10 0 = x.rc0.inR.length
  hr0_11 : x.dRc0.getD 11 0 = x.rc0.inY.length
  hr0_12 : x.dRc0.getD 12 0 = x.rc0.inL.length
  hr0_34 : x.dRc0.getD 34 0 = x.pInX0
  hr0_35 : x.dRc0.getD 35 0 = x.pInR0
  hr0_36 : x.dRc0.getD 36 0 = x.pInY0
  hr0_37 : x.dRc0.getD 37 0 = x.pInL0
  hr1_5 : x.dRc1.getD 5 0 = x.rc1.x1
  hr1_6 : x.dRc1.getD 6 0 = x.rc1.xR
  hr1_7 : x.dRc1.getD 7 0 = x.rc1.yR
  hr1_8 : x.dRc1.getD 8 0 = x.rc1.y1
  hr1_9 : x.dRc1.getD 9 0 = x.rc1.inX.length
  hr1_10 : x.dRc1.getD 10 0 = x.rc1.inR.length
  hr1_11 : x.dRc1.getD 11 0 = x.rc1.inY.length
  hr1_12 : x.dRc1.getD 12 0 = x.rc1.inL.length
  hr1_34 : x.dRc1.getD 34 0 = x.pInX1
  hr1_35 : x.dRc1.getD 35 0 = x.pInR1
  hr1_36 : x.dRc1.getD 36 0 = x.pInY1
  hr1_37 : x.dRc1.getD 37 0 = x.pInL1
  hPart1 : ([x.rc0.x1] ++ x.rc0.inX ++ [x.rc0.xR]).length ≤
    (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc1.x1
  hPart2 : (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc1.x1 +
    ([x.rc1.x1] ++ x.rc1.inX ++ [x.rc1.xR]).length ≤
    (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc0.yR
  hPart3 : (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc0.yR +
    ([x.rc0.yR] ++ x.rc0.inY ++ [x.rc0.y1]).length ≤
    (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc1.yR
  hPart4 : (x.Ω_g.rotate (x.Ω_g.idxOf x.rc0.x1)).idxOf x.rc1.yR +
    ([x.rc1.yR] ++ x.rc1.inY ++ [x.rc1.y1]).length ≤ x.Ω_g.length
  hx1A : x.rc0.x1 < 2 ^ w
  hxRA : x.rc0.xR < 2 ^ w
  hyRA : x.rc0.yR < 2 ^ w
  hy1A : x.rc0.y1 < 2 ^ w
  hx1B : x.rc1.x1 < 2 ^ w
  hxRB : x.rc1.xR < 2 ^ w
  hyRB : x.rc1.yR < 2 ^ w
  hy1B : x.rc1.y1 < 2 ^ w
  hpCrop : pCrop + x.dCr.length < 2 ^ w
  hpRect0 : pRect0 + x.dRc0.length < 2 ^ w
  hpRect1 : pRect1 + x.dRc1.length < 2 ^ w
  hpRefA : pRefA + x.dRfA.length < 2 ^ w
  hpOmG : x.pOmG + x.Ω_g.length < 2 ^ w
  hpT0A : x.pT0A + x.M_A.F < 2 ^ w
  hpT1A : x.pT1A + x.M_A.F < 2 ^ w
  hpInX0 : x.pInX0 + x.rc0.inX.length < 2 ^ w
  hpInR0 : x.pInR0 + x.rc0.inR.length < 2 ^ w
  hpInY0 : x.pInY0 + x.rc0.inY.length < 2 ^ w
  hpInL0 : x.pInL0 + x.rc0.inL.length < 2 ^ w
  hpInX1 : x.pInX1 + x.rc1.inX.length < 2 ^ w
  hpInR1 : x.pInR1 + x.rc1.inR.length < 2 ^ w
  hpInY1 : x.pInY1 + x.rc1.inY.length < 2 ^ w
  hpInL1 : x.pInL1 + x.rc1.inL.length < 2 ^ w
  hhp : hp + lhRunSphChordBanksSpace x.rc0 x.rc1 x.Ω_g.length < 2 ^ w
  hpMeta0 : pMeta0 + 12 < 2 ^ w
  hpMeta14 : pMeta14 + 11 < 2 ^ w
  hw4 : 4 < 2 ^ w

/-- Build both rectangle banks/Λ and rotated `Ωc` + four gaps in 3 calls. -/
wram_def lhRunSphChordBanks (bankOneP omegaP : ℕ)
    (pCrop, pRect0, pRect1, pRefA, hp, pMeta0, pMeta14) {
  hp1 := bankOneP(pRect0, hp, pMeta0, pMeta14)
  hp2 := bankOneP(pRect1, hp1, pMeta0 + 3, pMeta14 + 3)
  ret := omegaP(pCrop, pRect0, pRect1, pRefA, hp2, pMeta0, pMeta14)
  return ret
}

/-- Specification of `lhRunSphChordBanks`. -/
def lhRunSphChordBanksSpec (w : ℕ) : Spec LhRunSphChordBanksInput where
  pre := fun x args =>
    ⨆ (pCrop : ℕ) (pRect0 : ℕ) (pRect1 : ℕ) (pRefA : ℕ) (hp : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ),
      ⌜args = [pCrop, pRect0, pRect1, pRefA, hp, pMeta0, pMeta14] ∧
        LhRunSphChordBanksValid w x pCrop pRect0 pRect1 pRefA hp pMeta0 pMeta14⌝ *
      lhRunSphChordBanksInAssn x pCrop pRect0 pRect1 pRefA *
      Assn.free hp (lhRunSphChordBanksSpace x.rc0 x.rc1 x.Ω_g.length) *
      Assn.free pMeta0 12 *
      Assn.free pMeta14 11
  post := fun x args ret =>
    ⨆ (pCrop : ℕ) (pRect0 : ℕ) (pRect1 : ℕ) (pRefA : ℕ) (hp : ℕ) (pMeta0 : ℕ) (pMeta14 : ℕ)
      (junk : Assn),
      let space := lhRunSphChordBanksSpace x.rc0 x.rc1 x.Ω_g.length
      ⌜args = [pCrop, pRect0, pRect1, pRefA, hp, pMeta0, pMeta14] ∧
        ret = hp + space ∧
        lhRunSphChordBanksOutAssn hp x.rc0 x.rc1 x.Ω_g * junk ≤ Assn.block hp space⌝ *
      lhRunSphChordBanksInAssn x pCrop pRect0 pRect1 pRefA *
      lhRunSphChordBanksOutAssn hp x.rc0 x.rc1 x.Ω_g * junk *
      Assn.list pMeta0 (lhRunSphChordBanksMeta0 x.rc0 x.rc1 x.Ω_g x.M_A x.holeOut) *
      Assn.list pMeta14 (lhRunSphChordBanksMeta14 hp x.rc0 x.rc1 x.Ω_g.length)

end

private lemma free_split_top_cb (hp s0 s1 s2 : ℕ) :
    Assn.free hp (s0 + s1 + s2) =
      Assn.free hp s0 * Assn.free (hp + s0) s1 * Assn.free (hp + s0 + s1) s2 := by
  rw [← Assn.free_add' hp s0 s1, Nat.add_assoc hp s0 s1, ← Assn.free_add' hp (s0 + s1) s2]

private lemma free12_split336_cb (p : ℕ) :
    Assn.free p 12 = Assn.free p 3 * Assn.free (p + 3) 3 * Assn.free (p + 6) 6 := by
  rw [← Assn.free_add' p 3 3, Nat.add_assoc p 3 3, ← Assn.free_add' p 6 6]

private lemma free11_split335_cb (p : ℕ) :
    Assn.free p 11 = Assn.free p 3 * Assn.free (p + 3) 3 * Assn.free (p + 6) 5 := by
  rw [← Assn.free_add' p 3 3, Nat.add_assoc p 3 3, ← Assn.free_add' p 6 5]

private lemma list_join336_cb (p : ℕ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) :
    Assn.list p [a0, a1, a2] * Assn.list (p + 3) [a3, a4, a5] *
      Assn.list (p + 6) [b0, b1, b2, b3, b4, b5] =
    Assn.list p [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma list_join335_cb (p : ℕ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 : ℕ) :
    Assn.list p [a0, a1, a2] * Assn.list (p + 3) [a3, a4, a5] *
      Assn.list (p + 6) [b0, b1, b2, b3, b4] =
    Assn.list p [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma banks_one_le_block_cb (hp : ℕ) (rc : LetterCrossRectDet) :
    let Xb := [rc.x1] ++ rc.inX ++ [rc.xR]
    let Yb := [rc.yR] ++ rc.inY ++ [rc.y1]
    let Lam := Xb ++ rc.inR ++ Yb ++ rc.inL
    Assn.list hp Xb * Assn.list (hp + Xb.length) Yb * Assn.list (hp + Xb.length + Yb.length) Lam ≤
      Assn.block hp (lhRunSphChordBanksOneSpace rc) := by
  dsimp only
  wr_set Xb := [rc.x1] ++ rc.inX ++ [rc.xR]
  wr_set Yb := [rc.yR] ++ rc.inY ++ [rc.y1]
  wr_set Lam := Xb ++ rc.inR ++ Yb ++ rc.inL
  have hS : Xb.length + Yb.length + Lam.length = lhRunSphChordBanksOneSpace rc := by
    simp only [Xb, Yb, Lam, lhRunSphChordBanksOneSpace, List.length_append, List.length_cons,
      List.length_nil]
    wr_omega
  calc Assn.list hp Xb * Assn.list (hp + Xb.length) Yb * Assn.list (hp + Xb.length + Yb.length) Lam
        ≤ Assn.block hp Xb.length * Assn.block (hp + Xb.length) Yb.length *
          Assn.block (hp + Xb.length + Yb.length) Lam.length :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl)
        (Assn.list_le_block rfl)) (Assn.list_le_block rfl)
    _ = Assn.block hp (Xb.length + Yb.length + Lam.length) := by
      rw [← Assn.block_add hp Xb.length Yb.length, Nat.add_assoc hp Xb.length Yb.length,
        ← Assn.block_add hp (Xb.length + Yb.length) Lam.length]
    _ = Assn.block hp (lhRunSphChordBanksOneSpace rc) := by rw [hS]

private lemma banks_in_unfold_cb (x : LhRunSphChordBanksInput) (pCrop pRect0 pRect1 pRefA : ℕ) :
    lhRunSphChordBanksInAssn x pCrop pRect0 pRect1 pRefA =
      Assn.list pRect0 x.dRc0 * Assn.list x.pInX0 x.rc0.inX * Assn.list x.pInR0 x.rc0.inR *
      Assn.list x.pInY0 x.rc0.inY * Assn.list x.pInL0 x.rc0.inL *
      (Assn.list pRect1 x.dRc1 * Assn.list x.pInX1 x.rc1.inX * Assn.list x.pInR1 x.rc1.inR *
      Assn.list x.pInY1 x.rc1.inY * Assn.list x.pInL1 x.rc1.inL) *
      (Assn.list pCrop x.dCr * Assn.list pRefA x.dRfA * Assn.list x.pOmG x.Ω_g *
      Assn.list x.pT0A (mapT0Table x.M_A.toMap) * Assn.list x.pT1A (mapT1Table x.M_A.toMap)) := rfl

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphChordBanks`. -/
theorem lhRunSphChordBanks_meets {w : ℕ} {p : Program} {fn bankOneP omegaP : ℕ}
    (hproc : p.procs[fn]? = some (lhRunSphChordBanks bankOneP omegaP))
    (hB1 : Meets w p bankOneP ((lhRunSphChordBanksOneSpec w).withCost fun x _ =>
      lhRunSphChordBanksOneCost x.rc))
    (hOm : Meets w p omegaP ((lhRunSphChordOmegaSpec w).withCost fun x _ =>
      lhRunSphChordOmegaCost x.Ω_g.length)) :
    Meets w p fn ((lhRunSphChordBanksSpec w).withCost fun x _ =>
      lhRunSphChordBanksCost x.rc0 x.rc1 x.Ω_g.length) := by
  sep_enter x with hV
  rcases x with ⟨rc0, rc1, Ω_g, M_A, holeOut, dCr, dRc0, dRc1, dRfA,
    pOmG, pT0A, pT1A, pInX0, pInR0, pInY0, pInL0, pInX1, pInR1, pInY1, pInL1⟩
  rcases hV with ⟨hdCrL, hdRc0L, hdRc1L, hdRfAL,
    hc8, hc12, hc47, hrf2, hrf3,
    hr0_5, hr0_6, hr0_7, hr0_8, hr0_9, hr0_10, hr0_11, hr0_12, hr0_34, hr0_35, hr0_36, hr0_37,
    hr1_5, hr1_6, hr1_7, hr1_8, hr1_9, hr1_10, hr1_11, hr1_12, hr1_34, hr1_35, hr1_36, hr1_37,
    hpt1, hpt2, hpt3, hpt4,
    hx1A, hxRA, hyRA, hy1A, hx1B, hxRB, hyRB, hy1B,
    hpCr, hpR0, hpR1, hpRfA, hpOmG, hpT0A, hpT1A,
    hpX0, hpR0p, hpY0, hpL0, hpX1, hpR1p, hpY1, hpL1, hhpW, hpM0, hpM14, hw4⟩
  dsimp only [lhRunSphChordBanksSpace, lhRunSphChordBanksCost] at *
  wr_set Xb0 := [rc0.x1] ++ rc0.inX ++ [rc0.xR]
  wr_set Yb0 := [rc0.yR] ++ rc0.inY ++ [rc0.y1]
  wr_set Lam0 := Xb0 ++ rc0.inR ++ Yb0 ++ rc0.inL
  wr_set Xb1 := [rc1.x1] ++ rc1.inX ++ [rc1.xR]
  wr_set Yb1 := [rc1.yR] ++ rc1.inY ++ [rc1.y1]
  wr_set Lam1 := Xb1 ++ rc1.inR ++ Yb1 ++ rc1.inL
  sep_apply banks_in_unfold_cb
    ⟨rc0, rc1, Ω_g, M_A, holeOut, dCr, dRc0, dRc1, dRfA,
      pOmG, pT0A, pT1A, pInX0, pInR0, pInY0, pInL0, pInX1, pInR1, pInY1, pInL1⟩
    pCrop pRect0 pRect1 pRefA
  sep_apply free_split_top_cb hp (lhRunSphChordBanksOneSpace rc0)
    (lhRunSphChordBanksOneSpace rc1) (lhRunSphChordOmegaSpace Ω_g.length)
  sep_apply free12_split336_cb pMeta0
  sep_apply free11_split335_cb pMeta14
  -- Call 1: bankOneP for rc0
  sep_step from (⟨rc0, dRc0, pInX0, pInR0, pInY0, pInL0⟩ : LhRunSphChordBanksOneInput)
  rw [hhp1]
  -- Call 2: bankOneP for rc1
  sep_step from (⟨rc1, dRc1, pInX1, pInR1, pInY1, pInL1⟩ : LhRunSphChordBanksOneInput)
  have hhp2Eq : hp2 = hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 := by wr_omega
  rw [hhp2Eq]
  -- Call 3: omegaP
  have hOmV : LhRunSphChordOmegaValid w
      ⟨Ω_g, rc0.x1, rc0.yR, rc1.x1, rc1.yR,
        Xb0.length, Yb0.length, Lam0.length, Xb1.length, Yb1.length, Lam1.length,
        M_A, holeOut, dCr, dRc0, dRc1, dRfA, pOmG, pT0A, pT1A⟩
      pCrop pRect0 pRect1 pRefA
      (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1) pMeta0 pMeta14 :=
    ⟨hdCrL, by dsimp only; wr_omega, by dsimp only; wr_omega, hdRfAL, hc8, hc12, hc47, hrf2, hrf3, hr0_5, hr0_7, hr1_5, hr1_7,
      hpt1, hpt2, hpt3, hpt4, hx1A, hyRA, hx1B, hyRB,
      hpCr, hpR0, hpR1, hpRfA, hpOmG, hpT0A, hpT1A, by dsimp only; wr_omega, hpM0, hpM14, hw4⟩
  sep_step from (⟨Ω_g, rc0.x1, rc0.yR, rc1.x1, rc1.yR,
      Xb0.length, Yb0.length, Lam0.length, Xb1.length, Yb1.length, Lam1.length,
      M_A, holeOut, dCr, dRc0, dRc1, dRfA, pOmG, pT0A, pT1A⟩ : LhRunSphChordOmegaInput)
  -- Re-fold input, meta0, meta14, and output
  sep_apply (banks_in_unfold_cb
    ⟨rc0, rc1, Ω_g, M_A, holeOut, dCr, dRc0, dRc1, dRfA,
      pOmG, pT0A, pT1A, pInX0, pInR0, pInY0, pInL0, pInX1, pInR1, pInY1, pInL1⟩
    pCrop pRect0 pRect1 pRefA).symm
  sep_apply list_join336_cb pMeta0
  sep_apply list_join335_cb pMeta14
  have hBlk : lhRunSphChordBanksOutAssn hp rc0 rc1 Ω_g * junk ≤
      Assn.block hp (lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 +
        lhRunSphChordOmegaSpace Ω_g.length) := by
    have h0 := banks_one_le_block_cb hp rc0
    have h1 := banks_one_le_block_cb (hp + lhRunSphChordBanksOneSpace rc0) rc1
    unfold lhRunSphChordBanksOutAssn
    dsimp only [Xb0, Yb0, Lam0, Xb1, Yb1, Lam1] at h0 h1 ⊢
    calc _ = (Assn.list hp ([rc0.x1] ++ rc0.inX ++ [rc0.xR]) *
              Assn.list (hp + ([rc0.x1] ++ rc0.inX ++ [rc0.xR]).length) ([rc0.yR] ++ rc0.inY ++ [rc0.y1]) *
              Assn.list (hp + ([rc0.x1] ++ rc0.inX ++ [rc0.xR]).length + ([rc0.yR] ++ rc0.inY ++ [rc0.y1]).length)
                (([rc0.x1] ++ rc0.inX ++ [rc0.xR]) ++ rc0.inR ++ ([rc0.yR] ++ rc0.inY ++ [rc0.y1]) ++ rc0.inL)) *
            (Assn.list (hp + lhRunSphChordBanksOneSpace rc0) ([rc1.x1] ++ rc1.inX ++ [rc1.xR]) *
              Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + ([rc1.x1] ++ rc1.inX ++ [rc1.xR]).length)
                ([rc1.yR] ++ rc1.inY ++ [rc1.y1]) *
              Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + ([rc1.x1] ++ rc1.inX ++ [rc1.xR]).length +
                ([rc1.yR] ++ rc1.inY ++ [rc1.y1]).length)
                (([rc1.x1] ++ rc1.inX ++ [rc1.xR]) ++ rc1.inR ++ ([rc1.yR] ++ rc1.inY ++ [rc1.y1]) ++ rc1.inL)) *
            (Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1)
              (Ω_g.rotate (Ω_g.idxOf rc0.x1)) *
             Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 + Ω_g.length)
              (lcSlice (Ω_g.rotate (Ω_g.idxOf rc0.x1)) ([rc0.x1] ++ rc0.inX ++ [rc0.xR]).length
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.x1)) *
             Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 + Ω_g.length + Ω_g.length)
              (lcSlice (Ω_g.rotate (Ω_g.idxOf rc0.x1))
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.x1 + ([rc1.x1] ++ rc1.inX ++ [rc1.xR]).length)
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc0.yR)) *
             Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 + Ω_g.length + Ω_g.length + Ω_g.length)
              (lcSlice (Ω_g.rotate (Ω_g.idxOf rc0.x1))
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc0.yR + ([rc0.yR] ++ rc0.inY ++ [rc0.y1]).length)
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.yR)) *
             Assn.list (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 + Ω_g.length + Ω_g.length + Ω_g.length + Ω_g.length)
              ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).drop
                ((Ω_g.rotate (Ω_g.idxOf rc0.x1)).idxOf rc1.yR + ([rc1.yR] ++ rc1.inY ++ [rc1.y1]).length)) * junk) := by ac_rfl
      _ ≤ Assn.block hp (lhRunSphChordBanksOneSpace rc0) *
          Assn.block (hp + lhRunSphChordBanksOneSpace rc0) (lhRunSphChordBanksOneSpace rc1) *
          Assn.block (hp + lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1)
            (lhRunSphChordOmegaSpace Ω_g.length) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h0 h1) (by assumption)
      _ = _ := by
        rw [← Assn.block_add hp (lhRunSphChordBanksOneSpace rc0) (lhRunSphChordBanksOneSpace rc1),
          Nat.add_assoc hp _ _,
          ← Assn.block_add hp (lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1)
            (lhRunSphChordOmegaSpace Ω_g.length)]
  refine SE.ret (v := hp + (lhRunSphChordBanksOneSpace rc0 + lhRunSphChordBanksOneSpace rc1 +
      lhRunSphChordOmegaSpace Ω_g.length)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pCrop, pRect0, pRect1, pRefA, hp, pMeta0, pMeta14, junk
  dsimp only [lhRunSphChordBanksOutAssn, lhRunSphChordBanksMeta0, lhRunSphChordBanksMeta14]
  sep_entail

end

end MinorDecomp
