/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunBase
public import MinorDecomp.Nest.BandAlgoGlueMap
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Radial path path-Contact Helper (`BandAlgoPlanarRunCropRays`)

Computes the last contact index `bRay[k]` of every radial path `k < K` against `omMask`, extracts
the boundary contact tables `bX0` and `bY0`, the guard-pair contact tables `bGdA` and `bGdB`, and
the four boundary corner vertices `[x0, xLast, yFirst, yLast]` in linear time
`O(Σ |P_k.verts| + K + r + |gpairs| + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Helpers -/

private theorem flatMap_pair_getD_even (ps : List (ℕ × ℕ)) {j : ℕ} (hj : j < ps.length) :
    (ps.flatMap fun p => [p.1, p.2]).getD (2 * j) 0 = (ps.getD j (0, 0)).1 := by
  induction ps generalizing j with
  | nil => cases hj
  | cons p rest ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by wr_omega, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ]
      exact ih (by simpa using hj)

private theorem flatMap_pair_getD_odd (ps : List (ℕ × ℕ)) {j : ℕ} (hj : j < ps.length) :
    (ps.flatMap fun p => [p.1, p.2]).getD (2 * j + 1) 0 = (ps.getD j (0, 0)).2 := by
  induction ps generalizing j with
  | nil => cases hj
  | cons p rest ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2 * (j' + 1) + 1 = (2 * j' + 1 + 1) + 1 by wr_omega, List.getD_cons_succ,
        List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simpa using hj)

private theorem sum_range_drop_succ (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) :
    ((List.range n).drop k |>.map f).sum =
      f k + ((List.range n).drop (k + 1) |>.map f).sum := by
  have hdrop : (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

/-! ## 2. Word-RAM Procedure and Specification -/

@[expose] public section

/-- Compute `bRay` (last contact of each radial path in `omMask`), `bX0`, `bY0`, `bGdA`, `bGdB`, and
the four boundary corner vertices `[x0, xLast, yFirst, yLast]` at `pPts`. -/
wram_def lpCropRayBounds (lastInMaskP : ℕ)
    (pCyl, s, K, pBlk, r, pGp, nGd, pOmMask, pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts) {
  base := 9 + 2 * s
  a := 0
  for k in 0 .. K {
    idx := base + k
    st := mem[pCyl + 1 + idx]
    en := mem[pCyl + 1 + idx + 1]
    b := lastInMaskP(pOmMask, pCyl + st, en - st)
    mem[pBRay + k] := b
  }
  en := 2 * r
  for k in 0 .. r {
    a := mem[pBlk + k]
    b := mem[pBRay + a]
    mem[pBX0 + k] := b
    a := mem[pBlk + (en - 1 - k)]
    b := mem[pBRay + a]
    mem[pBY0 + k] := b
  }
  a := mem[pBlk + 0]
  st := mem[pCyl + 1 + (base + a)]
  b := mem[pBRay + a]
  idx := mem[pCyl + st + b]
  mem[pPts + 0] := idx
  a := mem[pBlk + (r - 1)]
  st := mem[pCyl + 1 + (base + a)]
  b := mem[pBRay + a]
  idx := mem[pCyl + st + b]
  mem[pPts + 1] := idx
  a := mem[pBlk + r]
  st := mem[pCyl + 1 + (base + a)]
  b := mem[pBRay + a]
  idx := mem[pCyl + st + b]
  mem[pPts + 2] := idx
  a := mem[pBlk + (en - 1)]
  st := mem[pCyl + 1 + (base + a)]
  b := mem[pBRay + a]
  idx := mem[pCyl + st + b]
  mem[pPts + 3] := idx
  for k in 0 .. nGd {
    a := mem[pGp + 2 * k]
    b := mem[pGp + 2 * k + 1]
    st := mem[pBRay + a]
    idx := mem[pBRay + b]
    mem[pBGdA + k] := st
    mem[pBGdB + k] := idx
  }
  return 0
}

structure CropRayBoundsInput where
  cylPs : List (List ℕ)
  s : ℕ
  K : ℕ
  blk : List ℕ
  r : ℕ
  gpairs : List (ℕ × ℕ)
  omMask : List ℕ

def lpCropRayBoundsCost (x : CropRayBoundsInput) : ℕ :=
  120 * ((List.range x.K).map fun k => (x.cylPs.getD (9 + 2 * x.s + k) []).length).sum +
    120 * x.K + 90 * x.r + 90 * x.gpairs.length + 250

def lpCropRayBoundsSpec (w : ℕ) : Spec CropRayBoundsInput where
  pre := fun x args =>
    let base := 9 + 2 * x.s
    ⨆ (pCyl : ℕ) (pBlk : ℕ) (pGp : ℕ) (pOmMask : ℕ)
      (pBRay : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pBGdA : ℕ) (pBGdB : ℕ) (pPts : ℕ),
      ⌜args = [pCyl, x.s, x.K, pBlk, x.r, pGp, x.gpairs.length, pOmMask,
               pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts] ∧
        base + x.K ≤ x.cylPs.length ∧
        2 ≤ x.r ∧ x.blk.length = 2 * x.r ∧
        (∀ j < 2 * x.r, x.blk.getD j 0 < x.K) ∧
        (∀ j < x.gpairs.length, (x.gpairs.getD j (0, 0)).1 < x.K ∧ (x.gpairs.getD j (0, 0)).2 < x.K) ∧
        (∀ k < x.K, ∀ v ∈ x.cylPs.getD (base + k) [], v < x.omMask.length) ∧
        (∀ j ∈ [0, x.r - 1, x.r, 2 * x.r - 1],
          lastIdxInMask x.omMask (x.cylPs.getD (base + x.blk.getD j 0) []) <
            (x.cylPs.getD (base + x.blk.getD j 0) []).length) ∧
        pCyl + (encParts x.cylPs).length < 2 ^ w ∧
        pBlk + 2 * x.r < 2 ^ w ∧
        pGp + 2 * x.gpairs.length < 2 ^ w ∧
        pOmMask + x.omMask.length < 2 ^ w ∧
        pBRay + x.K < 2 ^ w ∧ pBX0 + x.r < 2 ^ w ∧ pBY0 + x.r < 2 ^ w ∧
        pBGdA + x.gpairs.length < 2 ^ w ∧ pBGdB + x.gpairs.length < 2 ^ w ∧
        pPts + 4 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts x.cylPs) *
      Assn.list pBlk x.blk *
      Assn.list pGp (x.gpairs.flatMap fun pr => [pr.1, pr.2]) *
      Assn.list pOmMask x.omMask *
      Assn.free pBRay x.K * Assn.free pBX0 x.r * Assn.free pBY0 x.r *
      Assn.free pBGdA x.gpairs.length * Assn.free pBGdB x.gpairs.length * Assn.free pPts 4
  post := fun x args ret =>
    let base := 9 + 2 * x.s
    let bRay := (List.range x.K).map fun k => lastIdxInMask x.omMask (x.cylPs.getD (base + k) [])
    let bX0 := (List.range x.r).map fun j => bRay.getD (x.blk.getD j 0) 0
    let bY0 := (List.range x.r).map fun j => bRay.getD (x.blk.getD (2 * x.r - 1 - j) 0) 0
    let bGdA := (List.range x.gpairs.length).map fun j => bRay.getD (x.gpairs.getD j (0, 0)).1 0
    let bGdB := (List.range x.gpairs.length).map fun j => bRay.getD (x.gpairs.getD j (0, 0)).2 0
    let pt := fun j => (x.cylPs.getD (base + x.blk.getD j 0) []).getD
      (bRay.getD (x.blk.getD j 0) 0) 0
    ⨆ (pCyl : ℕ) (pBlk : ℕ) (pGp : ℕ) (pOmMask : ℕ)
      (pBRay : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pBGdA : ℕ) (pBGdB : ℕ) (pPts : ℕ),
      ⌜args = [pCyl, x.s, x.K, pBlk, x.r, pGp, x.gpairs.length, pOmMask,
               pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts x.cylPs) *
      Assn.list pBlk x.blk *
      Assn.list pGp (x.gpairs.flatMap fun pr => [pr.1, pr.2]) *
      Assn.list pOmMask x.omMask *
      Assn.list pBRay bRay * Assn.list pBX0 bX0 * Assn.list pBY0 bY0 *
      Assn.list pBGdA bGdA * Assn.list pBGdB bGdB *
      Assn.list pPts [pt 0, pt (x.r - 1), pt x.r, pt (2 * x.r - 1)]

end

/-! ## 3. Verification Proof -/

private theorem lpCropRayBounds_corner_read {cylPs : List (List ℕ)} {base k b : ℕ}
    (hk : base + k < cylPs.length) (hb : b < (cylPs.getD (base + k) []).length) :
    (encParts cylPs)[partStart cylPs (base + k) + b]'(by
      have := partStart_add_le cylPs hk
      have := encParts_length cylPs
      wr_omega) = (cylPs.getD (base + k) []).getD b 0 := by
  have hdt := encParts_drop_take cylPs hk
  have h1 : (encParts cylPs)[partStart cylPs (base + k) + b]'(by
      have := partStart_add_le cylPs hk
      have := encParts_length cylPs; wr_omega) =
      (((encParts cylPs).drop (partStart cylPs (base + k))).take
        (cylPs.getD (base + k) []).length)[b]'(by
      rw [hdt]; exact hb) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [h1]
  simp only [hdt]
  rw [List.getD_eq_getElem _ _ hb]

set_option maxHeartbeats 2000000 in
public theorem lpCropRayBounds_meets {w : ℕ} {p : Program} {fn lastInMaskP : ℕ}
    (hp : p.procs[fn]? = some (lpCropRayBounds lastInMaskP))
    (hLast : Meets w p lastInMaskP ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length)) :
    Meets w p fn ((lpCropRayBoundsSpec w).withCost fun x _ => lpCropRayBoundsCost x) := by
  sep_enter x with hbase hr2 hblkL hblkLt hgpLt hrayV hcorLt hpC hpB hpG hpO hpBR hpBX hpBY hpGA hpGB hpP hw
  rcases x with ⟨cylPs, s, K, blk, r, gpairs, omMask⟩
  dsimp only at *
  dsimp only [lpCropRayBoundsCost]
  wr_set base := 9 + 2 * s with hbase_def
  wr_set fRay : ℕ → ℕ := fun k => lastIdxInMask omMask (cylPs.getD (base + k) []) with hfRay
  wr_set bRay := (List.range K).map fRay with hbRay
  have hbRay_eq : bRay = tab K fRay := rfl
  have hbRayL : bRay.length = K := by simp [bRay]
  have hbRay_getD : ∀ k < K, bRay.getD k 0 = fRay k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hbRayL]; exact hk)]; simp [bRay]
  wr_set fX0 : ℕ → ℕ := fun j => bRay.getD (blk.getD j 0) 0 with hfX0
  wr_set fY0 : ℕ → ℕ := fun j => bRay.getD (blk.getD (2 * r - 1 - j) 0) 0 with hfY0
  wr_set fGdA : ℕ → ℕ := fun j => bRay.getD (gpairs.getD j (0, 0)).1 0 with hfGdA
  wr_set fGdB : ℕ → ℕ := fun j => bRay.getD (gpairs.getD j (0, 0)).2 0 with hfGdB
  have hencL := encParts_length cylPs
  wr_set gpFlat := gpairs.flatMap fun pr => [pr.1, pr.2] with hgpFlat
  have hgpEncL : gpFlat.length = 2 * gpairs.length := by
    simp [gpFlat, List.length_flatMap]; wr_omega
  have hbase_lt : base + K < 2 ^ w := by
    have : 2 + cylPs.length ≤ (encParts cylPs).length := by rw [hencL]; wr_omega
    wr_omega
  sep_apply (show Assn.free pBRay K = Assn.list pBRay (glueTabPref K 0 fRay) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pBX0 r = Assn.list pBX0 (glueTabPref r 0 fX0) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pBY0 r = Assn.list pBY0 (glueTabPref r 0 fY0) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pBGdA gpairs.length = Assn.list pBGdA (glueTabPref gpairs.length 0 fGdA) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pBGdB gpairs.length = Assn.list pBGdB (glueTabPref gpairs.length 0 fGdB) by
    rw [glueTabPref_zero]; rfl)
  sep_step
  sep_step
  -- Loop 1: `bRay`
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, s, K, pBlk, r, pGp, gpairs.length, pOmMask, pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts,
      base, 0, k, st.1, st.2.1, st.2.2.1, st.2.2.2],
     k ≤ K,
     120 * (((List.range K).drop k).map fun i => (cylPs.getD (base + i) []).length).sum +
       100 * (K - k) + 90 * r + 90 * gpairs.length + 220,
     [Assn.list pCyl (encParts cylPs), Assn.list pBlk blk, Assn.list pGp gpFlat,
      Assn.list pOmMask omMask, Assn.list pBRay (glueTabPref K k fRay),
      Assn.list pBX0 (glueTabPref r 0 fX0), Assn.list pBY0 (glueTabPref r 0 fY0),
      Assn.list pBGdA (glueTabPref gpairs.length 0 fGdA),
      Assn.list pBGdB (glueTabPref gpairs.length 0 fGdB), Assn.free pPts 4]⟩)
    with ⟨idx0, st0, en0, b0⟩
  · have hk : k < K := by wr_omega
    have hbk : base + k < cylPs.length := by wr_omega
    have hS0 := encParts_getD_start cylPs (i := base + k) (by wr_omega)
    have hE0 := encParts_getD_start cylPs (i := base + k + 1) (by wr_omega)
    have hsucc := partStart_succ cylPs hbk
    have hle := partStart_add_le cylPs hbk
    have hsum := sum_range_drop_succ (fun i => (cylPs.getD (base + i) []).length) hk
    sep_step
    sep_step
    have hst' : st = partStart cylPs (base + k) := by
      rw [hst, ← List.getD_eq_getElem _ 0, hS0]
    subst hst'
    sep_step
    have hen' : en = partStart cylPs (base + k + 1) := by
      rw [hen, ← List.getD_eq_getElem _ 0]; exact hE0
    subst hen'
    have hsub : partStart cylPs (base + k + 1) - partStart cylPs (base + k) =
        (cylPs.getD (base + k) []).length := by rw [hsucc]; wr_omega
    sep_apply (lp_encParts_focus pCyl cylPs hbk)
    have hrayVk : ∀ v ∈ cylPs.getD (base + k) [], v < omMask.length := hrayV k hk
    sep_step from (omMask, cylPs.getD (base + k) [])
    sep_apply (lp_encParts_focus pCyl cylPs hbk).symm
    subst hb
    have hset := glueTabPref_set_of fRay hk (v := fRay k) rfl
    sep_step
    · dsimp only [cropLastInMaskCost]; wr_omega
  · rw [glueTabPref_self, ← hbRay_eq]
    sep_step
    -- Loop 2: `bX0`, `bY0`
    sep_for (fun k (st : ℕ × ℕ) =>
      ⟨[pCyl, s, K, pBlk, r, pGp, gpairs.length, pOmMask, pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts,
        base, st.1, k, idx0, st0, 2 * r, st.2],
       k ≤ r, 80 * (r - k) + 90 * gpairs.length + 180,
       [Assn.list pCyl (encParts cylPs), Assn.list pBlk blk, Assn.list pGp gpFlat,
        Assn.list pOmMask omMask, Assn.list pBRay bRay,
        Assn.list pBX0 (glueTabPref r k fX0), Assn.list pBY0 (glueTabPref r k fY0),
        Assn.list pBGdA (glueTabPref gpairs.length 0 fGdA),
        Assn.list pBGdB (glueTabPref gpairs.length 0 fGdB), Assn.free pPts 4]⟩)
      with ⟨a1, b1⟩
    · have hk : k < r := by wr_omega
      have ha1_lt : blk[k]'(by wr_omega) < K := by
        rw [← List.getD_eq_getElem blk 0 (by wr_omega)]; exact hblkLt k (by wr_omega)
      have ha2_lt : blk[2 * r - 1 - k]'(by wr_omega) < K := by
        rw [← List.getD_eq_getElem blk 0 (by wr_omega)]; exact hblkLt (2 * r - 1 - k) (by wr_omega)
      have hb1_eq : bRay[blk[k]'(by wr_omega)]'(by wr_omega) = fX0 k := by
        rw [← List.getD_eq_getElem bRay 0 (by wr_omega), ← List.getD_eq_getElem blk 0 (by wr_omega)]
      have hb2_eq : bRay[blk[2 * r - 1 - k]'(by wr_omega)]'(by wr_omega) = fY0 k := by
        rw [← List.getD_eq_getElem bRay 0 (by wr_omega), ← List.getD_eq_getElem blk 0 (by wr_omega)]
      have hsX := glueTabPref_set_of fX0 hk (v := fX0 k) rfl
      have hsY := glueTabPref_set_of fY0 hk (v := fY0 k) rfl
      sep_step
      sep_step
      rw [hb1_eq] at hb; subst hb
      sep_step
      rw [hsX]
      sep_step
      subst ha
      sep_step
      rw [hb2_eq] at hb; subst hb
      sep_step
    · rw [glueTabPref_self, glueTabPref_self]
      -- Four corner vertices `[pt 0, pt (r-1), pt r, pt (2*r-1)]`
      have hk0 : blk.getD 0 0 < K := hblkLt 0 (by wr_omega)
      have hk1 : blk.getD (r - 1) 0 < K := hblkLt (r - 1) (by wr_omega)
      have hk2 : blk.getD r 0 < K := hblkLt r (by wr_omega)
      have hk3 : blk.getD (2 * r - 1) 0 < K := hblkLt (2 * r - 1) (by wr_omega)
      have hc0 := hcorLt 0 (by simp)
      have hc1 := hcorLt (r - 1) (by simp)
      have hc2 := hcorLt r (by simp)
      have hc3 := hcorLt (2 * r - 1) (by simp)
      have hS0 := encParts_getD_start cylPs (i := base + blk.getD 0 0) (by wr_omega)
      have hS1 := encParts_getD_start cylPs (i := base + blk.getD (r - 1) 0) (by wr_omega)
      have hS2 := encParts_getD_start cylPs (i := base + blk.getD r 0) (by wr_omega)
      have hS3 := encParts_getD_start cylPs (i := base + blk.getD (2 * r - 1) 0) (by wr_omega)
      have hl0 := partStart_add_le cylPs (i := base + blk.getD 0 0) (by wr_omega)
      have hl1 := partStart_add_le cylPs (i := base + blk.getD (r - 1) 0) (by wr_omega)
      have hl2 := partStart_add_le cylPs (i := base + blk.getD r 0) (by wr_omega)
      have hl3 := partStart_add_le cylPs (i := base + blk.getD (2 * r - 1) 0) (by wr_omega)
      have hblk0 : blk[0]'(by wr_omega) = blk.getD 0 0 := (List.getD_eq_getElem blk 0 (by wr_omega)).symm
      have hblk1 : blk[r - 1]'(by wr_omega) = blk.getD (r - 1) 0 := (List.getD_eq_getElem blk 0 (by wr_omega)).symm
      have hblk2 : blk[r]'(by wr_omega) = blk.getD r 0 := (List.getD_eq_getElem blk 0 (by wr_omega)).symm
      have hblk3 : blk[2 * r - 1]'(by wr_omega) = blk.getD (2 * r - 1) 0 := (List.getD_eq_getElem blk 0 (by wr_omega)).symm
      have hb0_lt : bRay.getD (blk.getD 0 0) 0 < (cylPs.getD (base + blk.getD 0 0) []).length := by
        rw [hbRay_getD _ hk0]; exact hc0
      have hb1_lt : bRay.getD (blk.getD (r - 1) 0) 0 < (cylPs.getD (base + blk.getD (r - 1) 0) []).length := by
        rw [hbRay_getD _ hk1]; exact hc1
      have hb2_lt : bRay.getD (blk.getD r 0) 0 < (cylPs.getD (base + blk.getD r 0) []).length := by
        rw [hbRay_getD _ hk2]; exact hc2
      have hb3_lt : bRay.getD (blk.getD (2 * r - 1) 0) 0 < (cylPs.getD (base + blk.getD (2 * r - 1) 0) []).length := by
        rw [hbRay_getD _ hk3]; exact hc3
      have hst0_eq : (encParts cylPs)[base + blk.getD 0 0 + 1]'(by wr_omega) =
          partStart cylPs (base + blk.getD 0 0) := by rw [← List.getD_eq_getElem _ 0, hS0]
      have hst1_eq : (encParts cylPs)[base + blk.getD (r - 1) 0 + 1]'(by wr_omega) =
          partStart cylPs (base + blk.getD (r - 1) 0) := by rw [← List.getD_eq_getElem _ 0, hS1]
      have hst2_eq : (encParts cylPs)[base + blk.getD r 0 + 1]'(by wr_omega) =
          partStart cylPs (base + blk.getD r 0) := by rw [← List.getD_eq_getElem _ 0, hS2]
      have hst3_eq : (encParts cylPs)[base + blk.getD (2 * r - 1) 0 + 1]'(by wr_omega) =
          partStart cylPs (base + blk.getD (2 * r - 1) 0) := by rw [← List.getD_eq_getElem _ 0, hS3]
      have hbr0_eq : bRay[blk.getD 0 0]'(by wr_omega) = bRay.getD (blk.getD 0 0) 0 :=
        (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
      have hbr1_eq : bRay[blk.getD (r - 1) 0]'(by wr_omega) = bRay.getD (blk.getD (r - 1) 0) 0 :=
        (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
      have hbr2_eq : bRay[blk.getD r 0]'(by wr_omega) = bRay.getD (blk.getD r 0) 0 :=
        (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
      have hbr3_eq : bRay[blk.getD (2 * r - 1) 0]'(by wr_omega) = bRay.getD (blk.getD (2 * r - 1) 0) 0 :=
        (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
      have hv0_eq := lpCropRayBounds_corner_read (k := blk.getD 0 0) (b := bRay.getD (blk.getD 0 0) 0) (by wr_omega) hb0_lt
      have hv1_eq := lpCropRayBounds_corner_read (k := blk.getD (r - 1) 0) (b := bRay.getD (blk.getD (r - 1) 0) 0) (by wr_omega) hb1_lt
      have hv2_eq := lpCropRayBounds_corner_read (k := blk.getD r 0) (b := bRay.getD (blk.getD r 0) 0) (by wr_omega) hb2_lt
      have hv3_eq := lpCropRayBounds_corner_read (k := blk.getD (2 * r - 1) 0) (b := bRay.getD (blk.getD (2 * r - 1) 0) 0) (by wr_omega) hb3_lt
      -- Corner 0..3
      sep_step; rw [hblk0]; sep_step; rw [hst0_eq] at hst; subst hst; sep_step; rw [hbr0_eq] at hb; subst hb; sep_step; rw [hv0_eq] at hidx; subst hidx; sep_step
      sep_step; rw [hblk1] at ha; subst ha; sep_step; rw [hst1_eq] at hst; subst hst; sep_step; rw [hbr1_eq] at hb; subst hb; sep_step; rw [hv1_eq] at hidx; subst hidx; sep_step
      sep_step; rw [hblk2]; sep_step; rw [hst2_eq] at hst; subst hst; sep_step; rw [hbr2_eq] at hb; subst hb; sep_step; rw [hv2_eq] at hidx; subst hidx; sep_step
      sep_step; rw [hblk3] at ha; subst ha; sep_step; rw [hst3_eq] at hst; subst hst; sep_step; rw [hbr3_eq] at hb; subst hb; sep_step; rw [hv3_eq] at hidx; subst hidx; sep_step
      -- Loop 3: `bGdA`, `bGdB`
      sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
        ⟨[pCyl, s, K, pBlk, r, pGp, gpairs.length, pOmMask, pBRay, pBX0, pBY0, pBGdA, pBGdB, pPts,
          base, st.1, k, st.2.1, st.2.2.1, 2 * r, st.2.2.2],
         k ≤ gpairs.length, 80 * (gpairs.length - k) + 20,
         [Assn.list pCyl (encParts cylPs), Assn.list pBlk blk, Assn.list pGp gpFlat,
          Assn.list pOmMask omMask, Assn.list pBRay bRay,
          Assn.list pBX0 (tab r fX0), Assn.list pBY0 (tab r fY0),
          Assn.list pBGdA (glueTabPref gpairs.length k fGdA),
          Assn.list pBGdB (glueTabPref gpairs.length k fGdB),
          Assn.list pPts
            [(cylPs.getD (base + blk.getD 0 0) []).getD (bRay.getD (blk.getD 0 0) 0) 0,
             (cylPs.getD (base + blk.getD (r - 1) 0) []).getD (bRay.getD (blk.getD (r - 1) 0) 0) 0,
             (cylPs.getD (base + blk.getD r 0) []).getD (bRay.getD (blk.getD r 0) 0) 0,
             (cylPs.getD (base + blk.getD (2 * r - 1) 0) []).getD (bRay.getD (blk.getD (2 * r - 1) 0) 0) 0]]⟩)
        with ⟨pa0, pidx0, pst0, pb0⟩
      · have hk : k < gpairs.length := by wr_omega
        obtain ⟨hpa_lt, hpb_lt⟩ := hgpLt k hk
        have hpa_eq : gpFlat[2 * k]'(by wr_omega) = (gpairs.getD k (0, 0)).1 := by
          rw [← List.getD_eq_getElem _ 0, flatMap_pair_getD_even gpairs hk]
        have hpb_eq : gpFlat[2 * k + 1]'(by wr_omega) = (gpairs.getD k (0, 0)).2 := by
          rw [← List.getD_eq_getElem _ 0, flatMap_pair_getD_odd gpairs hk]
        have hba_eq : bRay[(gpairs.getD k (0, 0)).1]'(by wr_omega) = fGdA k :=
          (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
        have hbb_eq : bRay[(gpairs.getD k (0, 0)).2]'(by wr_omega) = fGdB k :=
          (List.getD_eq_getElem bRay 0 (by wr_omega)).symm
        have hsA := glueTabPref_set_of fGdA hk (v := fGdA k) rfl
        have hsB := glueTabPref_set_of fGdB hk (v := fGdB k) rfl
        sep_step; rw [hpa_eq] at ha; subst ha
        sep_step; rw [hpb_eq] at hb; subst hb
        sep_step; rw [hba_eq] at hst; subst hst
        sep_step; rw [hbb_eq] at hidx; subst hidx
        sep_step; rw [hsA]; sep_step
      · rw [glueTabPref_self, glueTabPref_self]
        sep_run
  · simp; wr_omega

end MinorDecomp
