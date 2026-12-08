/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3D
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3E: Stage (a) Descriptor Packer (`BandAlgoPlanarRunCrop3E`)

Implements `lpCropPackDesc`: a pure 0-call helper that copies the 49 fields of `lpRunCropDesc`
from the 6 sub-stage descriptors (`pSD, pOD, pMD, pCD, pTD, pXD`) plus `g = c + p + 20` into
`pOut .. pOut + 48` in `O(1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Index for the polymorphic 49-word Stage (a) descriptor packer. -/
structure LpCropPackDescInput where
  p : ℕ
  c : ℕ
  dSD : List ℕ
  dOD : List ℕ
  dMD : List ℕ
  dCD : List ℕ
  dTD : List ℕ
  dXD : List ℕ

/-- The 49-word list assembled from the 6 sub-stage descriptors plus `g = c + p + 20`. -/
def lpCropPackDescList (x : LpCropPackDescInput) : List ℕ :=
  let g := x.c + x.p + 20
  [ x.dOD.getD 6 0, x.dMD.getD 0 0, x.dMD.getD 1 0,
    x.dCD.getD 0 0, x.dCD.getD 1 0, x.dCD.getD 2 0, x.dCD.getD 18 0,
    x.dXD.getD 0 0, x.dXD.getD 1 0, x.dXD.getD 2 0, x.dXD.getD 3 0,
    x.dXD.getD 4 0, x.dXD.getD 5 0, x.dXD.getD 6 0, x.dXD.getD 7 0,
    x.dCD.getD 5 0, x.dCD.getD 6 0, x.dTD.getD 2 0,
    x.dCD.getD 7 0, x.dCD.getD 8 0, x.dOD.getD 7 0, x.dOD.getD 8 0, x.dOD.getD 9 0,
    x.dCD.getD 11 0, x.dCD.getD 12 0, x.dTD.getD 0 0, x.dTD.getD 1 0, x.dCD.getD 13 0,
    g, x.dOD.getD 12 0, x.dOD.getD 13 0, x.dOD.getD 14 0, x.dOD.getD 15 0,
    x.dCD.getD 19 0, x.dCD.getD 20 0,
    x.dSD.getD 22 0, x.dCD.getD 21 0, x.dXD.getD 8 0, x.dCD.getD 24 0,
    x.dCD.getD 22 0, x.dCD.getD 23 0, x.dTD.getD 5 0, x.dCD.getD 25 0, x.dCD.getD 26 0,
    x.dTD.getD 3 0, x.dTD.getD 4 0,
    x.dXD.getD 9 0, x.dXD.getD 10 0, x.dXD.getD 11 0 ]

/-- Copies the 49 fields of `lpRunCropDesc` into `pOut .. pOut + 48`. -/
wram_def lpCropPackDesc (p, c, pSD, pOD, pMD, pCD, pTD, pXD, pOut) {
  v := mem[pOD + 6]; mem[pOut] := v
  v := mem[pMD]; mem[pOut + 1] := v
  v := mem[pMD + 1]; mem[pOut + 2] := v
  v := mem[pCD]; mem[pOut + 3] := v
  v := mem[pCD + 1]; mem[pOut + 4] := v
  v := mem[pCD + 2]; mem[pOut + 5] := v
  v := mem[pCD + 18]; mem[pOut + 6] := v
  v := mem[pXD]; mem[pOut + 7] := v
  v := mem[pXD + 1]; mem[pOut + 8] := v
  v := mem[pXD + 2]; mem[pOut + 9] := v
  v := mem[pXD + 3]; mem[pOut + 10] := v
  v := mem[pXD + 4]; mem[pOut + 11] := v
  v := mem[pXD + 5]; mem[pOut + 12] := v
  v := mem[pXD + 6]; mem[pOut + 13] := v
  v := mem[pXD + 7]; mem[pOut + 14] := v
  v := mem[pCD + 5]; mem[pOut + 15] := v
  v := mem[pCD + 6]; mem[pOut + 16] := v
  v := mem[pTD + 2]; mem[pOut + 17] := v
  v := mem[pCD + 7]; mem[pOut + 18] := v
  v := mem[pCD + 8]; mem[pOut + 19] := v
  v := mem[pOD + 7]; mem[pOut + 20] := v
  v := mem[pOD + 8]; mem[pOut + 21] := v
  v := mem[pOD + 9]; mem[pOut + 22] := v
  v := mem[pCD + 11]; mem[pOut + 23] := v
  v := mem[pCD + 12]; mem[pOut + 24] := v
  v := mem[pTD]; mem[pOut + 25] := v
  v := mem[pTD + 1]; mem[pOut + 26] := v
  v := mem[pCD + 13]; mem[pOut + 27] := v
  v := c + p + 20; mem[pOut + 28] := v
  v := mem[pOD + 12]; mem[pOut + 29] := v
  v := mem[pOD + 13]; mem[pOut + 30] := v
  v := mem[pOD + 14]; mem[pOut + 31] := v
  v := mem[pOD + 15]; mem[pOut + 32] := v
  v := mem[pCD + 19]; mem[pOut + 33] := v
  v := mem[pCD + 20]; mem[pOut + 34] := v
  v := mem[pSD + 22]; mem[pOut + 35] := v
  v := mem[pCD + 21]; mem[pOut + 36] := v
  v := mem[pXD + 8]; mem[pOut + 37] := v
  v := mem[pCD + 24]; mem[pOut + 38] := v
  v := mem[pCD + 22]; mem[pOut + 39] := v
  v := mem[pCD + 23]; mem[pOut + 40] := v
  v := mem[pTD + 5]; mem[pOut + 41] := v
  v := mem[pCD + 25]; mem[pOut + 42] := v
  v := mem[pCD + 26]; mem[pOut + 43] := v
  v := mem[pTD + 3]; mem[pOut + 44] := v
  v := mem[pTD + 4]; mem[pOut + 45] := v
  v := mem[pXD + 9]; mem[pOut + 46] := v
  v := mem[pXD + 10]; mem[pOut + 47] := v
  v := mem[pXD + 11]; mem[pOut + 48] := v
  return 0
}

def lpCropPackDescCost : ℕ := 600

/-- Spec of `lpCropPackDesc`. -/
def lpCropPackDescSpec (w : ℕ) : Spec LpCropPackDescInput where
  pre := fun x args =>
    ⨆ (pSD : ℕ) (pOD : ℕ) (pMD : ℕ) (pCD : ℕ) (pTD : ℕ) (pXD : ℕ) (pOut : ℕ),
      ⌜args = [x.p, x.c, pSD, pOD, pMD, pCD, pTD, pXD, pOut] ∧
        x.dSD.length = 24 ∧ x.dOD.length = 17 ∧ x.dMD.length = 3 ∧
        x.dCD.length = 27 ∧ x.dTD.length = 6 ∧ x.dXD.length = 12 ∧
        x.c + x.p + 20 < 2 ^ w ∧
        pSD + 24 < 2 ^ w ∧ pOD + 17 < 2 ^ w ∧ pMD + 3 < 2 ^ w ∧
        pCD + 27 < 2 ^ w ∧ pTD + 6 < 2 ^ w ∧ pXD + 12 < 2 ^ w ∧ pOut + 49 < 2 ^ w⌝ *
      Assn.list pSD x.dSD * Assn.list pOD x.dOD * Assn.list pMD x.dMD *
      Assn.list pCD x.dCD * Assn.list pTD x.dTD * Assn.list pXD x.dXD *
      Assn.free pOut 49
  post := fun x args ret =>
    ⨆ (pSD : ℕ) (pOD : ℕ) (pMD : ℕ) (pCD : ℕ) (pTD : ℕ) (pXD : ℕ) (pOut : ℕ),
      ⌜args = [x.p, x.c, pSD, pOD, pMD, pCD, pTD, pXD, pOut] ∧ ret = 0⌝ *
      Assn.list pSD x.dSD * Assn.list pOD x.dOD * Assn.list pMD x.dMD *
      Assn.list pCD x.dCD * Assn.list pTD x.dTD * Assn.list pXD x.dXD *
      Assn.list pOut (lpCropPackDescList x)

end

private lemma lpC3E_split49 (p : ℕ) :
    Assn.free p 49 =
      Assn.list p (List.replicate 10 0) *
      Assn.list (p + 10) (List.replicate 10 0) *
      Assn.list (p + 20) (List.replicate 10 0) *
      Assn.list (p + 30) (List.replicate 10 0) *
      Assn.list (p + 40) (List.replicate 9 0) := by
  have h10 : ∀ q, Assn.list q (List.replicate 10 0) = Assn.free q 10 := fun _ => rfl
  have h9 : Assn.list (p + 40) (List.replicate 9 0) = Assn.free (p + 40) 9 := rfl
  rw [h10, h10, h10, h10, h9]
  symm; repeat rw [lpCS_fstep (by wr_omega)]

private lemma lpC3E_merge {p q : ℕ} {a b : List ℕ} (h : p + a.length = q) :
    Assn.list p a * Assn.list q b = Assn.list p (a ++ b) := by
  subst h; exact (Assn.list_append p a b).symm

set_option maxHeartbeats 800000 in
public theorem lpCropPackDesc_meets {w : ℕ} {prog : Program} {fn : ℕ}
    (hp : prog.procs[fn]? = some lpCropPackDesc) :
    Meets w prog fn ((lpCropPackDescSpec w).withCost fun _ _ => lpCropPackDescCost) := by
  sep_enter ⟨p, c, dSD, dOD, dMD, dCD, dTD, dXD⟩ with
    hSD hOD hMD hCD hTD hXD hgW hpSD hpOD hpMD hpCD hpTD hpXD hpOut
  dsimp only [lpCropPackDescCost]
  sep_apply (lpC3E_split49 pOut)
  dsimp only [List.replicate]
  -- 49 load-store pairs (each store hits a 9- or 10-element list)
  iterate 49 (sep_step; sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero])
  -- Merge the 5 output chunks
  sep_apply (lpC3E_merge (p := pOut) (q := pOut + 10) (by simp))
  sep_apply (lpC3E_merge (p := pOut) (q := pOut + 20) (by simp))
  sep_apply (lpC3E_merge (p := pOut) (q := pOut + 30) (by simp))
  sep_apply (lpC3E_merge (p := pOut) (q := pOut + 40) (by simp))
  subst hv
  refine SE.ret (v := 0) (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropPackDescSpec, lpCropPackDescList]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of pSD (Assn.le_iSup_of pOD (Assn.le_iSup_of pMD
      (Assn.le_iSup_of pCD (Assn.le_iSup_of pTD (Assn.le_iSup_of pXD
        (Assn.le_iSup_of pOut le_rfl))))))) le_rfl)
  have hL_eq :
      ([dOD[6], dMD[0], dMD[1], dCD[0], dCD[1], dCD[2], dCD[18], dXD[0], dXD[1], dXD[2]] ++
       [dXD[3], dXD[4], dXD[5], dXD[6], dXD[7], dCD[5], dCD[6], dTD[2], dCD[7], dCD[8]] ++
       [dOD[7], dOD[8], dOD[9], dCD[11], dCD[12], dTD[0], dTD[1], dCD[13], c + p + 20, dOD[12]] ++
       [dOD[13], dOD[14], dOD[15], dCD[19], dCD[20], dSD[22], dCD[21], dXD[8], dCD[24], dCD[22]] ++
       [dCD[23], dTD[5], dCD[25], dCD[26], dTD[3], dTD[4], dXD[9], dXD[10], dXD[11]]) =
      [dOD.getD 6 0, dMD.getD 0 0, dMD.getD 1 0, dCD.getD 0 0, dCD.getD 1 0, dCD.getD 2 0,
       dCD.getD 18 0, dXD.getD 0 0, dXD.getD 1 0, dXD.getD 2 0, dXD.getD 3 0, dXD.getD 4 0,
       dXD.getD 5 0, dXD.getD 6 0, dXD.getD 7 0, dCD.getD 5 0, dCD.getD 6 0, dTD.getD 2 0,
       dCD.getD 7 0, dCD.getD 8 0, dOD.getD 7 0, dOD.getD 8 0, dOD.getD 9 0, dCD.getD 11 0,
       dCD.getD 12 0, dTD.getD 0 0, dTD.getD 1 0, dCD.getD 13 0, c + p + 20, dOD.getD 12 0,
       dOD.getD 13 0, dOD.getD 14 0, dOD.getD 15 0, dCD.getD 19 0, dCD.getD 20 0,
       dSD.getD 22 0, dCD.getD 21 0, dXD.getD 8 0, dCD.getD 24 0, dCD.getD 22 0,
       dCD.getD 23 0, dTD.getD 5 0, dCD.getD 25 0, dCD.getD 26 0, dTD.getD 3 0, dTD.getD 4 0,
       dXD.getD 9 0, dXD.getD 10 0, dXD.getD 11 0] := by
    simp [hSD, hOD, hMD, hCD, hTD, hXD]
  rw [hL_eq]
  sep_entail

end MinorDecomp
