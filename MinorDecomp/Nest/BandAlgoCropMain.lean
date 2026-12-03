module

public import MinorDecomp.Nest.BandAlgoCropProcs
public import MinorDecomp.Wall.Lemma131PeelAlgo
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax

/-!
# Self-Contained Deterministic Word-RAM Module for Piece 1 (Restriction and Compaction)

Completes Piece 1 of the word-RAM program of Lemma 10.7 (`lem:band-step`):

1. `cropMapIdxSlice`: maps a slice `(src.drop off).take len` through an index table `tbl`
   in `O(len + 1)`.
2. `cropPullPath`: computes `(cropLinkagePathDet bA bB vInv eInv Q)` (both vertices and edges)
   in `O(|Q| + 1)`.
3. `cropFindIdx`: computes `L.idxOf target` in `O(|L| + 1)`.
4. `cropExtractBanks`: rotates `Ω_g` to `x0` and copies `(X_g, Y_g) = cropBanksDet Ω_g x0 xLast yFirst yLast`
   verbatim in `O(|Ω_g| + 1)`.
5. `bandCropStep`: orchestrates map peeling (`Wall.peelMapSide`), ascending vertex and edge
   compaction (`cropAscCompact`), graph compaction (`cropCompactGraph`), society vertex pullback
   (`cropMapIdxSlice`), boundary extraction (`cropExtractBanks`), and `M_CI0` pullback
   (`cropPullVertMask`) in linear time and space.
6. `bandCropMod : Module String`: self-contained deterministic linkable module exporting
   `"bandCrop"` together with `"bc.readPartMeta"`, `"bc.lastInMask"`, and `"bc.pullPath"`.
-/

namespace MinorDecomp.Nest

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

private lemma free_split_le (p a b : ℕ) (hab : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hrep : List.replicate b 0 = List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hab]
  rw [Assn.free, Assn.free, Assn.free, hrep, Assn.list_append, List.length_replicate]

/-! ## 1. `cropMapIdxSlice`: Pull a Contiguous Slice Through an Index Table in `O(len + 1)` -/

@[expose] public section

/-- Map `(src.drop off).take len` through `tbl`, writing the result to `pOut` and returning `len`. -/
wram_def cropMapIdxSlice (pSrc, off, len, pTbl, pOut) {
  for i in 0 .. len {
    v := mem[pSrc + off + i]
    nv := mem[pTbl + v]
    mem[pOut + i] := nv
  }
  return len
}

structure MapIdxSliceInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  tbl : List ℕ

def cropMapIdxSliceSpec (w : ℕ) : Spec MapIdxSliceInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, x.off, x.len, pTbl, pOut] ∧
        x.off + x.len ≤ x.src.length ∧
        (∀ v ∈ (x.src.drop x.off).take x.len, v < x.tbl.length) ∧
        pSrc + x.src.length < 2 ^ w ∧
        pTbl + x.tbl.length < 2 ^ w ∧
        pOut + x.len < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl * Assn.free pOut x.len
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, x.off, x.len, pTbl, pOut] ∧ ret = x.len⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl *
      Assn.list pOut (((x.src.drop x.off).take x.len).map fun v => x.tbl.getD v 0)

def cropMapIdxSliceCost (len : ℕ) : ℕ := 100 * len + 40

end

public theorem cropMapIdxSlice_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropMapIdxSlice) :
    Meets w p f ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len) := by
  sep_enter x with hle hlt hpSrc hpTbl hpOut
  dsimp only [cropMapIdxSliceCost]
  let sl := (x.src.drop x.off).take x.len
  let out := sl.map fun v => x.tbl.getD v 0
  have hslL : sl.length = x.len := by simp [sl]; wr_omega
  have houtL : out.length = x.len := by simp [out, hslL]
  let D := List.replicate x.len 0
  have hDlen : D.length = x.len := List.length_replicate
  let pref (k : ℕ) := out.take k ++ D.drop k
  have hinit : Assn.free pOut x.len = Assn.list pOut (pref 0) := by simp [Assn.free, pref, D]
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pSrc, x.off, x.len, pTbl, pOut, i, st.1, st.2],
     i ≤ x.len,
     80 * (x.len - i) + 15,
     [Assn.list pSrc x.src, Assn.list pTbl x.tbl, Assn.list pOut (pref i)]⟩) with st
  · have hi : i < x.len := by wr_omega
    have hsi : x.off + i < x.src.length := by wr_omega
    have hsl_get : sl[i]'(by wr_omega) = x.src[x.off + i]'hsi := by
      simp [sl, List.getElem_take, List.getElem_drop]
    have hvlt : x.src[x.off + i]'hsi < x.tbl.length := by
      rw [← hsl_get]; exact hlt _ (List.getElem_mem _)
    have hprefL : (pref i).length = x.len := by simp [pref, houtL, hDlen]; wr_omega
    have htbl_get : x.tbl[x.src[x.off + i]'hsi]'hvlt = x.tbl.getD (x.src[x.off + i]'hsi) 0 :=
      (List.getD_eq_getElem x.tbl 0 hvlt).symm
    sep_step; subst v
    sep_step; subst nv; rw [htbl_get]
    have hset : (pref i).set i (x.tbl.getD (x.src[x.off + i]'hsi) 0) = pref (i + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := out.take i) (i := i)
        (v := x.tbl.getD (x.src[x.off + i]'hsi) 0) (by simp [houtL]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show pref i = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by wr_omega)]
      simp [out, hsl_get]
    sep_step
  · have hfin : pref x.len = out := by simp [pref, houtL, D]
    rw [hfin]
    sep_step

/-! ## 2. `cropPullPath`: Compute `cropLinkagePathDet` in `O(|Q| + 1)` -/

@[expose] public section

/-- Pull `Q.subpath bA (Q.verts.length - 1 - bB)` through `(vInv, eInv)`, writing the vertex list
to `pOutV` and edge list to `pOutE`, returning the restricted vertex count. -/
wram_def cropPullPath (mapSliceP : ℕ)
    (pQv, qvLen, pQe, bA, bB, pVInv, pEInv, pOutV, pOutE) {
  vLen := qvLen - bB - bA
  eLen := vLen - 1
  tmp1 := mapSliceP(pQv, bA, vLen, pVInv, pOutV)
  tmp2 := mapSliceP(pQe, bA, eLen, pEInv, pOutE)
  return vLen
}

end

/-! ## 3. `cropFindIdx` and `cropExtractBanks`: Compute `cropBanksDet` in `O(|Ω| + 1)` -/

@[expose] public section

/-- Return the first index `i < len` with `L[i] = target` (or `len` if absent), i.e., `L.idxOf target`. -/
wram_def cropFindIdx (pL, len, target) {
  ans := len
  for i in 0 .. len {
    if ans == len {
      v := mem[pL + i]
      if v == target {
        ans := i
      }
    }
  }
  return ans
}

def cropFindIdxSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun ⟨L, target⟩ args =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, L.length, target] ∧ pL + L.length < 2 ^ w ∧ target < 2 ^ w⌝ *
      Assn.list pL L
  post := fun ⟨L, target⟩ args ret =>
    ⨆ (pL : ℕ),
      ⌜args = [pL, L.length, target] ∧ ret = L.idxOf target⌝ *
      Assn.list pL L

def cropFindIdxCost (len : ℕ) : ℕ := 120 * len + 40

end

private def findIdxPref (L : List ℕ) (target k : ℕ) : ℕ :=
  let idx := (L.take k).idxOf target
  if idx < k then idx else L.length

private lemma findIdxPref_length (L : List ℕ) (target : ℕ) :
    findIdxPref L target L.length = L.idxOf target := by
  unfold findIdxPref
  rw [List.take_length]
  by_cases h : L.idxOf target < L.length
  · simp [h]
  · have hge : L.idxOf target = L.length := Nat.le_antisymm List.idxOf_le_length (Nat.le_of_not_lt h)
    simp [hge]

private lemma findIdxPref_succ (L : List ℕ) (target : ℕ) {i : ℕ} (hi : i < L.length) :
    findIdxPref L target (i + 1) =
      if findIdxPref L target i = L.length then
        if L[i]'hi = target then i else L.length
      else findIdxPref L target i := by
  unfold findIdxPref
  have hle_i : (L.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hidx_le : (L.take i).idxOf target ≤ i := by
    simpa [hle_i] using (List.idxOf_le_length (a := target) (l := L.take i))
  rw [List.take_succ_eq_append_getElem hi]
  by_cases hfound : (L.take i).idxOf target < i
  · have hmem : target ∈ L.take i := List.idxOf_lt_length_iff.mp (by rw [hle_i]; exact hfound)
    have hne : (L.take i).idxOf target ≠ L.length := by wr_omega
    rw [List.idxOf_append_of_mem hmem]
    simp [hfound, hne, show (L.take i).idxOf target < i + 1 by wr_omega]
  · have hnot : target ∉ L.take i := fun hm => by
      have h := List.idxOf_lt_length_iff.mpr hm; wr_omega
    rw [List.idxOf_append_of_notMem hnot, hle_i]
    simp only [hfound, ↓reduceIte]
    by_cases heq : L[i]'hi = target
    · subst heq; simp
    · have h1 : [L[i]'hi].idxOf target = 1 := by
        simp [Ne.symm heq]
      rw [h1]
      simp [heq]

public theorem cropFindIdx_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropFindIdx) :
    Meets w p f ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length) := by
  sep_enter ⟨L, target⟩ with hpL htarget
  dsimp only [cropFindIdxCost]
  sep_step
  sep_for (fun i (v : ℕ) =>
    ⟨[pL, L.length, target, findIdxPref L target i, i, v],
     i ≤ L.length,
     100 * (L.length - i) + 15,
     [Assn.list pL L]⟩) with v
  · have hi : i < L.length := by wr_omega
    sep_step
    · sep_step
      sep_step
      · have hstep : findIdxPref L target (i + 1) = i := by
          rw [findIdxPref_succ L target hi, ite_eq_left hcond, ite_eq_left hcond_1]
        sep_step
      · have hstep : findIdxPref L target (i + 1) = L.length := by
          rw [findIdxPref_succ L target hi, ite_eq_left hcond, ite_eq_right hcond_1]
        sep_step
    · have hstep : findIdxPref L target (i + 1) = findIdxPref L target i := by
        rw [findIdxPref_succ L target hi, ite_eq_right hcond]
      sep_step
  · rw [findIdxPref_length]
    sep_step

@[expose] public section

/-- Rotate `Ω` left by `rot` into `pRot` in `O(|Ω| + 1)`. -/
wram_def cropRotateCopy (pOm, len, rot, pRot) {
  for i in 0 .. len {
    idx := i + rot
    if idx < len {
      v := mem[pOm + idx]
      mem[pRot + i] := v
    } else {
      idx2 := idx - len
      v := mem[pOm + idx2]
      mem[pRot + i] := v
    }
  }
  return len
}

def cropRotateCopySpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun ⟨Ω, rot⟩ args =>
    ⨆ (pOm : ℕ) (pRot : ℕ),
      ⌜args = [pOm, Ω.length, rot, pRot] ∧ rot ≤ Ω.length ∧
        pOm + Ω.length < 2 ^ w ∧ pRot + Ω.length < 2 ^ w ∧
        2 * Ω.length < 2 ^ w⌝ *
      Assn.list pOm Ω * Assn.free pRot Ω.length
  post := fun ⟨Ω, rot⟩ args ret =>
    ⨆ (pOm : ℕ) (pRot : ℕ),
      ⌜args = [pOm, Ω.length, rot, pRot] ∧ ret = Ω.length⌝ *
      Assn.list pOm Ω * Assn.list pRot (Ω.rotate rot)

def cropRotateCopyCost (len : ℕ) : ℕ := 130 * len + 40

end

public theorem cropRotateCopy_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropRotateCopy) :
    Meets w p f ((cropRotateCopySpec w).withCost fun x _ => cropRotateCopyCost x.1.length) := by
  sep_enter ⟨Ω, rot⟩ with hrot hpOm hpRot h2len
  dsimp only [cropRotateCopyCost]
  let out := Ω.rotate rot
  have houtL : out.length = Ω.length := List.length_rotate Ω rot
  let D := List.replicate Ω.length 0
  have hDlen : D.length = Ω.length := List.length_replicate
  let pref (k : ℕ) := out.take k ++ D.drop k
  have hinit : Assn.free pRot Ω.length = Assn.list pRot (pref 0) := by simp [Assn.free, pref, D]
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pOm, Ω.length, rot, pRot, i, st.1, st.2.1, st.2.2],
     i ≤ Ω.length,
     110 * (Ω.length - i) + 15,
     [Assn.list pOm Ω, Assn.list pRot (pref i)]⟩) with st
  · have hi : i < Ω.length := by wr_omega
    have hprefL : (pref i).length = Ω.length := by simp [pref, houtL, hDlen]; wr_omega
    sep_step
    sep_step
    · have hmod : (i + rot) % Ω.length = i + rot := Nat.mod_eq_of_lt hcond
      have hgetR : out[i]'(by wr_omega) = Ω[i + rot]'hcond := by
        simp [out, List.getElem_rotate, hmod]
      have hset : (pref i).set i (Ω[i + rot]'hcond) = pref (i + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := out.take i) (i := i)
          (v := Ω[i + rot]'hcond) (by simp [houtL]; wr_omega) (by rw [hDlen]; wr_omega)
        rw [show pref i = _ from rfl, h1]; congr 1
        rw [List.take_succ_eq_append_getElem (by wr_omega), hgetR]
      sep_step
      sep_step
    · have hge : Ω.length ≤ i + rot := hcond
      have hsubLt : i + rot - Ω.length < Ω.length := by wr_omega
      have hmod : (i + rot) % Ω.length = i + rot - Ω.length := by
        have hadd : i + rot = (i + rot - Ω.length) + Ω.length := by wr_omega
        conv_lhs => rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsubLt]
      have hgetR : out[i]'(by wr_omega) = Ω[i + rot - Ω.length]'hsubLt := by
        simp [out, List.getElem_rotate, hmod]
      have hset : (pref i).set i (Ω[i + rot - Ω.length]'hsubLt) = pref (i + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := out.take i) (i := i)
          (v := Ω[i + rot - Ω.length]'hsubLt) (by simp [houtL]; wr_omega) (by rw [hDlen]; wr_omega)
        rw [show pref i = _ from rfl, h1]; congr 1
        rw [List.take_succ_eq_append_getElem (by wr_omega), hgetR]
      sep_step
      sep_step
      sep_step
  · have hfin : pref Ω.length = out := by simp [pref, houtL, D]
    rw [hfin]
    sep_step

@[expose] public section

/-- Extract the rotated boundary intervals `(X_g, Y_g) = cropBanksDet Ω x0 xLast yFirst yLast` and
pull them through `vInv` into `(pXgOut, pYgOut)`, writing `[X_g.length, Y_g.length]` to `pLens`. -/
wram_def cropExtractBanks (findIdxP rotCopyP mapSliceP : ℕ)
    (pOm, omLen, x0, xLast, yFirst, yLast, pVInv, pRotBuf, pXgOut, pYgOut, pLens) {
  rot := findIdxP(pOm, omLen, x0)
  tmp0 := rotCopyP(pOm, omLen, rot, pRotBuf)
  ixL := findIdxP(pRotBuf, omLen, xLast)
  iyF := findIdxP(pRotBuf, omLen, yFirst)
  iyL := findIdxP(pRotBuf, omLen, yLast)
  xLen := ixL + 1
  yLen := iyL - iyF + 1
  tmp1 := mapSliceP(pRotBuf, 0, xLen, pVInv, pXgOut)
  tmp2 := mapSliceP(pRotBuf, iyF, yLen, pVInv, pYgOut)
  mem[pLens + 0] := xLen
  mem[pLens + 1] := yLen
  return xLen
}

structure CropBanksInput where
  Ω : List ℕ
  x0 : ℕ
  xLast : ℕ
  yFirst : ℕ
  yLast : ℕ
  vInv : List ℕ

def cropExtractBanksSpec (w : ℕ) : Spec CropBanksInput where
  pre := fun x args =>
    let L := x.Ω.rotate (x.Ω.idxOf x.x0)
    let ixL := L.idxOf x.xLast
    let iyF := L.idxOf x.yFirst
    let iyL := L.idxOf x.yLast
    ⨆ (pOm : ℕ) (pVInv : ℕ) (pRotBuf : ℕ) (pXgOut : ℕ) (pYgOut : ℕ) (pLens : ℕ),
      ⌜args = [pOm, x.Ω.length, x.x0, x.xLast, x.yFirst, x.yLast,
               pVInv, pRotBuf, pXgOut, pYgOut, pLens] ∧
        ixL < iyF ∧ iyF < iyL ∧ iyL < L.length ∧
        (∀ v ∈ x.Ω, v < x.vInv.length) ∧
        x.x0 < 2 ^ w ∧ x.xLast < 2 ^ w ∧ x.yFirst < 2 ^ w ∧ x.yLast < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧ pVInv + x.vInv.length < 2 ^ w ∧
        pRotBuf + x.Ω.length < 2 ^ w ∧ 2 * x.Ω.length < 2 ^ w ∧
        pXgOut + x.Ω.length < 2 ^ w ∧ pYgOut + x.Ω.length < 2 ^ w ∧
        pLens + 2 < 2 ^ w⌝ *
      Assn.list pOm x.Ω * Assn.list pVInv x.vInv *
      Assn.free pRotBuf x.Ω.length * Assn.free pXgOut x.Ω.length *
      Assn.free pYgOut x.Ω.length * Assn.free pLens 2
  post := fun x args ret =>
    let banks := cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast
    let Xsub := banks.1.map fun v => x.vInv.getD v 0
    let Ysub := banks.2.map fun v => x.vInv.getD v 0
    ⨆ (pOm : ℕ) (pVInv : ℕ) (pRotBuf : ℕ) (pXgOut : ℕ) (pYgOut : ℕ) (pLens : ℕ),
      ⌜args = [pOm, x.Ω.length, x.x0, x.xLast, x.yFirst, x.yLast,
               pVInv, pRotBuf, pXgOut, pYgOut, pLens] ∧
        ret = Xsub.length⌝ *
      Assn.list pOm x.Ω * Assn.list pVInv x.vInv *
      Assn.list pRotBuf (x.Ω.rotate (x.Ω.idxOf x.x0)) *
      Assn.list pXgOut Xsub * Assn.free (pXgOut + Xsub.length) (x.Ω.length - Xsub.length) *
      Assn.list pYgOut Ysub * Assn.free (pYgOut + Ysub.length) (x.Ω.length - Ysub.length) *
      Assn.list pLens [Xsub.length, Ysub.length]

def cropExtractBanksCost (omLen : ℕ) : ℕ := 900 * omLen + 360

end

set_option maxHeartbeats 400000 in
public theorem cropExtractBanks_meets {w : ℕ} {p : Program} {f findIdxP rotCopyP mapSliceP : ℕ}
    (hp : p.procs[f]? = some (cropExtractBanks findIdxP rotCopyP mapSliceP))
    (hFind : Meets w p findIdxP ((cropFindIdxSpec w).withCost fun x _ => cropFindIdxCost x.1.length))
    (hRot : Meets w p rotCopyP ((cropRotateCopySpec w).withCost fun x _ => cropRotateCopyCost x.1.length))
    (hMap : Meets w p mapSliceP ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p f ((cropExtractBanksSpec w).withCost fun x _ => cropExtractBanksCost x.Ω.length) := by
  sep_enter x with hixL hiyF hiyL hvLt hx0 hxL hyF hyL hpOm hpVInv hpRot h2len hpXg hpYg hpLens
  dsimp only [cropExtractBanksCost]
  wr_set L := x.Ω.rotate (x.Ω.idxOf x.x0)
  have hLlen : L.length = x.Ω.length := List.length_rotate x.Ω (x.Ω.idxOf x.x0)
  have hrot_le : x.Ω.idxOf x.x0 ≤ x.Ω.length := List.idxOf_le_length
  have hL_lt : ∀ v ∈ L, v < x.vInv.length := fun v hv => hvLt v (List.mem_rotate.mp hv)
  have hfreeL : Assn.free pLens 2 = Assn.list pLens [0, 0] := by simp [Assn.free]
  sep_apply hfreeL
  sep_step from (⟨x.Ω, x.x0⟩ : List ℕ × ℕ)
  sep_step from (⟨x.Ω, x.Ω.idxOf x.x0⟩ : List ℕ × ℕ)
  sep_step from (⟨L, x.xLast⟩ : List ℕ × ℕ)
  sep_step from (⟨L, x.yFirst⟩ : List ℕ × ℕ)
  sep_step from (⟨L, x.yLast⟩ : List ℕ × ℕ)
  sep_step
  sep_step
  have hxLen_le : L.idxOf x.xLast + 1 ≤ x.Ω.length := by wr_omega
  have hyLen_le : L.idxOf x.yLast - L.idxOf x.yFirst + 1 ≤ x.Ω.length := by wr_omega
  have hsplitX := free_split_le pXgOut (L.idxOf x.xLast + 1) x.Ω.length hxLen_le
  have hsplitY := free_split_le pYgOut (L.idxOf x.yLast - L.idxOf x.yFirst + 1) x.Ω.length hyLen_le
  sep_apply hsplitX; sep_apply hsplitY
  have hmemX : ∀ v ∈ (L.drop 0).take (L.idxOf x.xLast + 1), v < x.vInv.length := fun v hv =>
    hL_lt v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hmemY : ∀ v ∈ (L.drop (L.idxOf x.yFirst)).take (L.idxOf x.yLast - L.idxOf x.yFirst + 1),
      v < x.vInv.length := fun v hv =>
    hL_lt v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  sep_step from (⟨L, 0, L.idxOf x.xLast + 1, x.vInv⟩ : MapIdxSliceInput)
  sep_step from (⟨L, L.idxOf x.yFirst, L.idxOf x.yLast - L.idxOf x.yFirst + 1, x.vInv⟩ : MapIdxSliceInput)
  sep_step
  sep_step
  have hXeq : ((L.drop 0).take (L.idxOf x.xLast + 1)).map (fun v => x.vInv.getD v 0) =
      (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.map fun v => x.vInv.getD v 0 := by
    simp [cropBanksDet, L]
  have hYeq : ((L.drop (L.idxOf x.yFirst)).take (L.idxOf x.yLast - L.idxOf x.yFirst + 1)).map
      (fun v => x.vInv.getD v 0) =
      (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.map fun v => x.vInv.getD v 0 := by
    simp [cropBanksDet, L]
  have hXlen : ((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.map fun v => x.vInv.getD v 0).length =
      L.idxOf x.xLast + 1 := by
    rw [← hXeq]; simp [hLlen]; wr_omega
  have hYlen : ((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.map fun v => x.vInv.getD v 0).length =
      L.idxOf x.yLast - L.idxOf x.yFirst + 1 := by
    rw [← hYeq]; simp [hLlen]; wr_omega
  have hXlen' : (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.length = L.idxOf x.xLast + 1 := by
    simpa using hXlen
  have hYlen' : (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.length =
      L.idxOf x.yLast - L.idxOf x.yFirst + 1 := by
    simpa using hYlen
  have hLensEq : ([0, 0].set 0 (ixL + 1)).set 1 yLen =
      [((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.map fun v => x.vInv.getD v 0).length,
       ((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.map fun v => x.vInv.getD v 0).length] := by
    simp [hXlen', hYlen', hixL_1, hiyF_1, hiyL_1, hyLen]
  rw [hXeq, hYeq, hLensEq]
  dsimp only [cropFindIdxCost, cropRotateCopyCost, cropMapIdxSliceCost]
  sep_step

/-! ## 4. Top-Level P1 Driver `bandCropMain` and Linkable `bandCropMod : Module String` -/

@[expose] public section

/-- Complete Piece 1 driver:
1. peels `M` along `Γ_g` toward `f_side` (`Wall.peelMapSide`),
2. compacts `vMask` and `eMask` in ascending order (`cropAscCompact`),
3. emits `(compactGraphDet G vMask eMask).encode` (`cropCompactGraph`) and `Ω_g.map vInv`
   (`cropMapIdxSlice`),
4. extracts the pulled-back boundary intervals `(X_g, Y_g)` (`cropExtractBanks`), and
5. pulls back the closed inner mask `M_CI0` (`cropPullVertMask`). -/
wram_def bandCropMain
    (peelSideP ascCompactP compactGraphP mapSliceP extractBanksP pullMaskP : ℕ)
    (pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
     pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab,
     pG, n, m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
     pOm, omLen, pSitesOut, x0, xLast, yFirst, yLast, pRotBuf, pXgOut, pYgOut, pLens,
     pMCI0Old, pMCI0Out, pMeta) {
  F' := peelSideP(pT0, pT1, pT2, pLab, F, pCyc, cLen, fSide,
    pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab)
  n' := ascCompactP(pVMask, n, pKeptV, pVInv)
  m' := ascCompactP(pEMask, m, pKeptE, pEInv)
  gOutLen := compactGraphP(pG, pKeptE, m', n', pVInv, pGOut)
  tmpS := mapSliceP(pOm, 0, omLen, pVInv, pSitesOut)
  xLen := extractBanksP(pOm, omLen, x0, xLast, yFirst, yLast, pVInv, pRotBuf, pXgOut, pYgOut, pLens)
  tmpM := pullMaskP(pKeptV, n', pMCI0Old, pMCI0Out)
  mem[pMeta + 0] := F'
  mem[pMeta + 1] := n'
  mem[pMeta + 2] := m'
  mem[pMeta + 3] := gOutLen
  return F'
}

structure BandCropInput where
  M : NodeMap
  Γ : List (Fin M.F)
  f_side : Fin M.F
  rTank : ℕ
  G : Graph
  vMask : List ℕ
  eMask : List ℕ
  Ω : List ℕ
  x0 : ℕ
  xLast : ℕ
  yFirst : ℕ
  yLast : ℕ
  mCI0Old : List ℕ

def bandCropCost (x : BandCropInput) : ℕ :=
  peelMapSideCost x.M.F x.Γ.length +
  cropAscCompactCost x.G.n + cropAscCompactCost x.G.m +
  cropCompactGraphCost x.G.m + cropMapIdxSliceCost x.Ω.length +
  cropExtractBanksCost x.Ω.length + cropPullVertMaskCost x.G.n + 400

def bandCropSpec (w : ℕ) : Spec BandCropInput where
  pre := fun x args =>
    let F := x.M.F
    let L := x.Ω.rotate (x.Ω.idxOf x.x0)
    let ixL := L.idxOf x.xLast
    let iyF := L.idxOf x.yFirst
    let iyL := L.idxOf x.yLast
    let keptE := ascCompactList x.G.m x.eMask
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pRotBuf : ℕ) (pXgOut : ℕ) (pYgOut : ℕ) (pLens : ℕ)
      (pMCI0Old : ℕ) (pMCI0Out : ℕ) (pMeta : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ.length, x.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab,
               pG, x.G.n, x.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.Ω.length, pSitesOut, x.x0, x.xLast, x.yFirst, x.yLast,
               pRotBuf, pXgOut, pYgOut, pLens, pMCI0Old, pMCI0Out, pMeta] ∧
        2 < 2 ^ w ∧
        x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle x.Γ ∧
        x.vMask.length = x.G.n ∧ x.eMask.length = x.G.m ∧ x.mCI0Old.length = x.G.n ∧
        (∀ e ∈ keptE, ∃ h : e < x.G.m,
          (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
          x.vMask.getD (x.G.edge ⟨e, h⟩).1 0 ≠ 0 ∧ x.vMask.getD (x.G.edge ⟨e, h⟩).2 0 ≠ 0) ∧
        (∀ v ∈ x.Ω, v < x.G.n ∧ x.vMask.getD v 0 ≠ 0) ∧
        ixL < iyF ∧ iyF < iyL ∧ iyL < L.length ∧
        x.x0 < 2 ^ w ∧ x.xLast < 2 ^ w ∧ x.yFirst < 2 ^ w ∧ x.yLast < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + x.Γ.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + x.Γ.length < 2 ^ w ∧ pKeptF + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pG + x.G.encode.length < 2 ^ w ∧ pVMask + x.G.n < 2 ^ w ∧ pEMask + x.G.m < 2 ^ w ∧
        pKeptV + x.G.n < 2 ^ w ∧ pVInv + x.G.n < 2 ^ w ∧
        pKeptE + x.G.m < 2 ^ w ∧ pEInv + x.G.m < 2 ^ w ∧
        pGOut + (2 + 2 * x.G.m) < 2 ^ w ∧
        pOm + x.Ω.length < 2 ^ w ∧ pSitesOut + x.Ω.length < 2 ^ w ∧
        pRotBuf + x.Ω.length < 2 ^ w ∧ 2 * x.Ω.length < 2 ^ w ∧
        pXgOut + x.Ω.length < 2 ^ w ∧ pYgOut + x.Ω.length < 2 ^ w ∧
        pLens + 2 < 2 ^ w ∧
        pMCI0Old + x.G.n < 2 ^ w ∧ pMCI0Out + x.G.n < 2 ^ w ∧ pMeta + 4 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabTable x.M) *
      Assn.list pCyc (x.Γ.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + x.rTank) *
      Assn.free pCycA x.Γ.length * Assn.free pKeptF F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.list pG x.G.encode * Assn.list pVMask x.vMask * Assn.list pEMask x.eMask *
      Assn.free pKeptV x.G.n * Assn.free pVInv x.G.n *
      Assn.free pKeptE x.G.m * Assn.free pEInv x.G.m *
      Assn.free pGOut (2 + 2 * x.G.m) *
      Assn.list pOm x.Ω * Assn.free pSitesOut x.Ω.length *
      Assn.free pRotBuf x.Ω.length * Assn.free pXgOut x.Ω.length *
      Assn.free pYgOut x.Ω.length * Assn.free pLens 2 *
      Assn.list pMCI0Old x.mCI0Old * Assn.free pMCI0Out x.G.n * Assn.free pMeta 4
  post := fun x args ret =>
    let F := x.M.F
    let C' := x.M.toMap.alignCycleToSide x.Γ x.f_side
    let keptV := ascCompactList x.G.n x.vMask
    let keptE := ascCompactList x.G.m x.eMask
    let S_sub := compactSocietyDet x.G x.vMask x.eMask x.Ω
    let banks := cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast
    let Xsub := banks.1.map keptV.idxOf
    let Ysub := banks.2.map keptV.idxOf
    let mCI0 := pullVertMask keptV x.mCI0Old
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKeptF : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pG : ℕ) (pVMask : ℕ) (pEMask : ℕ) (pKeptV : ℕ) (pVInv : ℕ)
      (pKeptE : ℕ) (pEInv : ℕ) (pGOut : ℕ)
      (pOm : ℕ) (pSitesOut : ℕ) (pRotBuf : ℕ) (pXgOut : ℕ) (pYgOut : ℕ) (pLens : ℕ)
      (pMCI0Old : ℕ) (pMCI0Out : ℕ) (pMeta : ℕ)
      (side : List ℕ) (vInv : List ℕ) (eInv : List ℕ),
      let keptF := keptFlagsBySide x.M.toMap side
      let M' := concretePeelMap x.M C' keptF
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, x.Γ.length, x.f_side.1,
               pOnC, pTank, pCycA, pKeptF, pOTN, pNT0, pNT1, pNT2, pNLab,
               pG, x.G.n, x.G.m, pVMask, pEMask, pKeptV, pVInv, pKeptE, pEInv, pGOut,
               pOm, x.Ω.length, pSitesOut, x.x0, x.xLast, x.yFirst, x.yLast,
               pRotBuf, pXgOut, pYgOut, pLens, pMCI0Old, pMCI0Out, pMeta] ∧
        ret = M'.F ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ x.M.toMap.SameFaceSide x.Γ x.f_side z) ∧
        vInv.length = x.G.n ∧ eInv.length = x.G.m ∧
        (∀ v < x.G.n, x.vMask.getD v 0 ≠ 0 → vInv.getD v 0 = keptV.idxOf v) ∧
        (∀ e < x.G.m, x.eMask.getD e 0 ≠ 0 → eInv.getD e 0 = keptE.idxOf e)⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabTable x.M) *
      Assn.list pCyc (x.Γ.map Fin.val) *
      Assn.list pOnC (cycleMarkArray x.M.toMap x.Γ) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKeptF (keptF.map Fin.val) * Assn.free (pKeptF + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable x.M.toMap side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabTable M') * Assn.free (pNLab + M'.F) (F - M'.F) *
      Assn.list pG x.G.encode * Assn.list pVMask x.vMask * Assn.list pEMask x.eMask *
      Assn.list pKeptV keptV * Assn.free (pKeptV + keptV.length) (x.G.n - keptV.length) *
      Assn.list pVInv vInv *
      Assn.list pKeptE keptE * Assn.free (pKeptE + keptE.length) (x.G.m - keptE.length) *
      Assn.list pEInv eInv *
      Assn.list pGOut S_sub.graph.encode *
      Assn.free (pGOut + (2 + 2 * keptE.length)) (2 + 2 * x.G.m - (2 + 2 * keptE.length)) *
      Assn.list pOm x.Ω * Assn.list pSitesOut S_sub.sites *
      Assn.list pRotBuf (x.Ω.rotate (x.Ω.idxOf x.x0)) *
      Assn.list pXgOut Xsub * Assn.free (pXgOut + Xsub.length) (x.Ω.length - Xsub.length) *
      Assn.list pYgOut Ysub * Assn.free (pYgOut + Ysub.length) (x.Ω.length - Ysub.length) *
      Assn.list pLens [Xsub.length, Ysub.length] *
      Assn.list pMCI0Old x.mCI0Old *
      Assn.list pMCI0Out mCI0 * Assn.free (pMCI0Out + keptV.length) (x.G.n - keptV.length) *
      Assn.list pMeta [M'.F, keptV.length, keptE.length, 2 + 2 * keptE.length]

end

set_option maxHeartbeats 800000 in
public theorem bandCropMain_meets {w : ℕ} {p : Program}
    {f peelSideP ascCompactP compactGraphP mapSliceP extractBanksP pullMaskP : ℕ}
    (hp : p.procs[f]? = some (bandCropMain peelSideP ascCompactP compactGraphP mapSliceP extractBanksP pullMaskP))
    (hPeel : 2 < 2 ^ w → Meets w p peelSideP ((peelMapSideSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length))
    (hAsc : 2 < 2 ^ w → Meets w p ascCompactP ((cropAscCompactSpec w).withCost fun x _ => cropAscCompactCost x.1))
    (hCG : 2 < 2 ^ w → Meets w p compactGraphP ((cropCompactGraphSpec w).withCost fun x _ =>
      cropCompactGraphCost (ascCompactList x.G.m x.eMask).length))
    (hMap : 2 < 2 ^ w → Meets w p mapSliceP ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len))
    (hBanks : 2 < 2 ^ w → Meets w p extractBanksP ((cropExtractBanksSpec w).withCost fun x _ => cropExtractBanksCost x.Ω.length))
    (hPull : 2 < 2 ^ w → Meets w p pullMaskP ((cropPullVertMaskSpec w).withCost fun x _ => cropPullVertMaskCost x.1.length)) :
    Meets w p f ((bandCropSpec w).withCost fun x _ => bandCropCost x) := by
  sep_enter x with hw2 hMval hMchi hMcyc hvMaskL heMaskL hmCI0L hkeptE hΩok hixL hiyF hiyL
    hx0 hxL hyF hyL hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKeptF hpOTN
    hpNT0 hpNT1 hpNT2 hpNLab hpG hpVM hpEM hpKV hpVI hpKE hpEI hpGOut hpOm hpSOut
    hpRot h2Om hpXg hpYg hpLens hpMCI0Old hpMCI0Out hpMeta
  have hPeel' := hPeel hw2
  have hAsc' := hAsc hw2
  have hCG' := hCG hw2
  have hMap' := hMap hw2
  have hBanks' := hBanks hw2
  have hPull' := hPull hw2
  dsimp only [bandCropCost]
  wr_set keptV := ascCompactList x.G.n x.vMask
  wr_set keptE := ascCompactList x.G.m x.eMask
  have hKV_le : keptV.length ≤ x.G.n := by
    dsimp only [keptV, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hKE_le : keptE.length ≤ x.G.m := by
    dsimp only [keptE, ascCompactList]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hpGOut_k : pGOut + (2 + 2 * keptE.length) < 2 ^ w := by wr_omega
  have hpKV_k : pKeptV + keptV.length < 2 ^ w := by wr_omega
  have hpKE_k : pKeptE + keptE.length < 2 ^ w := by wr_omega
  have hpMCI_k : pMCI0Out + keptV.length < 2 ^ w := by wr_omega
  have hsplitGOut := free_split_le pGOut (2 + 2 * keptE.length) (2 + 2 * x.G.m) (by wr_omega)
  have hsplitMCI := free_split_le pMCI0Out keptV.length x.G.n hKV_le
  have hfreeMeta : Assn.free pMeta 4 = Assn.list pMeta [0, 0, 0, 0] := by simp [Assn.free]
  sep_apply hsplitGOut; sep_apply hsplitMCI; sep_apply hfreeMeta
  sep_step from (⟨x.M, x.Γ, x.f_side, x.rTank⟩ : PeelMapInput)
  sep_step from (⟨x.G.n, x.vMask⟩ : ℕ × List ℕ)
  sep_step from (⟨x.G.m, x.eMask⟩ : ℕ × List ℕ)
  have hCG_edges : ∀ e ∈ keptE, ∃ h : e < x.G.m,
      (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
      inv.getD (x.G.edge ⟨e, h⟩).1 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).1 ∧
      inv.getD (x.G.edge ⟨e, h⟩).2 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).2 := by
    intro e he
    obtain ⟨h, h1, h2, hm1, hm2⟩ := hkeptE e he
    exact ⟨h, h1, h2, h_5 _ h1 hm1, h_5 _ h2 hm2⟩
  sep_step from (⟨x.G, x.vMask, x.eMask, inv⟩ : CompactGraphInput)
  have hΩ_lt_inv : ∀ v ∈ (x.Ω.drop 0).take x.Ω.length, v < inv.length := fun v hv => by
    have hv' : v ∈ x.Ω := List.mem_of_mem_drop (List.mem_of_mem_take hv)
    have := (hΩok v hv').1; wr_omega
  sep_step from (⟨x.Ω, 0, x.Ω.length, inv⟩ : MapIdxSliceInput)
  have hΩ_lt_inv2 : ∀ v ∈ x.Ω, v < inv.length := fun v hv => by
    have := (hΩok v hv).1; wr_omega
  sep_step from (⟨x.Ω, x.x0, x.xLast, x.yFirst, x.yLast, inv⟩ : CropBanksInput)
  have hKV_lt_mci : ∀ v ∈ keptV, v < x.mCI0Old.length := fun v hv => by
    have := ((mem_ascCompactList x.G.n x.vMask v).mp hv).1; wr_omega
  sep_step from (⟨keptV, x.mCI0Old⟩ : List ℕ × List ℕ)
  sep_step
  sep_step
  sep_step
  sep_step
  have hsites_eq : (((x.Ω.drop 0).take x.Ω.length).map fun v => inv.getD v 0) =
      (compactSocietyDet x.G x.vMask x.eMask x.Ω).sites := by
    simp only [List.drop_zero, List.take_length, compactSocietyDet]
    apply List.map_congr_left
    intro v hv
    exact h_5 v (hΩok v hv).1 (hΩok v hv).2
  have hbankX_eq : ((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.map fun v => inv.getD v 0) =
      (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).1.map keptV.idxOf := by
    apply List.map_congr_left
    intro v hv
    have hvΩ : v ∈ x.Ω := List.mem_rotate.mp (List.mem_of_mem_take hv)
    exact h_5 v (hΩok v hvΩ).1 (hΩok v hvΩ).2
  have hbankY_eq : ((cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.map fun v => inv.getD v 0) =
      (cropBanksDet x.Ω x.x0 x.xLast x.yFirst x.yLast).2.map keptV.idxOf := by
    apply List.map_congr_left
    intro v hv
    have hvΩ : v ∈ x.Ω := List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    exact h_5 v (hΩok v hvΩ).1 (hΩok v hvΩ).2
  have hMetaEq : (((([0, 0, 0, 0].set 0 F').set 1 n').set 2 m').set 3 gOutLen) =
      [(concretePeelMap x.M (x.M.alignCycleToSide x.Γ x.f_side) (keptFlagsBySide x.M.toMap side)).F,
       keptV.length, keptE.length, 2 + 2 * keptE.length] := by
    simp [hF', hn', hm', hgOutLen, keptV, keptE]
  rw [hsites_eq, hbankX_eq, hbankY_eq, hMetaEq]
  have hKE_le' : (ascCompactList x.G.m x.eMask).length ≤ x.G.m := hKE_le
  have hcost_cg : cropCompactGraphCost (ascCompactList x.G.m x.eMask).length ≤ cropCompactGraphCost x.G.m := by
    dsimp only [cropCompactGraphCost]; wr_omega
  have hcost_pm : cropPullVertMaskCost keptV.length ≤ cropPullVertMaskCost x.G.n := by
    dsimp only [cropPullVertMaskCost]; wr_omega
  sep_step

@[expose] public section

/-- Self-contained deterministic Word-RAM module for Piece 1 (restriction and compaction), with
entry `"bandCrop"` and auxiliary entries `"bc.readPartMeta"`, `"bc.lastInMask"`, and
`"bc.pullPath"`. -/
def bandCropMod : Module String :=
  ⟨[("bc.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("bc.traceSideScan", fun idx => traceSideScan (idx "bc.traceRelaxFlag")),
    ("bc.markCycleFlags", fun _ => markCycleFlags),
    ("bc.alignCycleBySide", fun _ => alignCycleBySideAlgo),
    ("bc.collectKeptFlags", fun _ => collectKeptFlags),
    ("bc.copyPeeledTables", fun _ => copyPeeledTables),
    ("bc.rewirePeelT1", fun _ => rewirePeelT1),
    ("bc.peelMapScan", fun idx => peelMapScan
      (idx "bc.markCycleFlags") (idx "bc.traceSideScan") (idx "bc.alignCycleBySide")),
    ("bc.peelMapBuild", fun idx => peelMapBuild
      (idx "bc.collectKeptFlags") (idx "bc.copyPeeledTables") (idx "bc.rewirePeelT1")),
    ("bc.peelMapSide", fun idx => peelMapSide (idx "bc.peelMapScan") (idx "bc.peelMapBuild")),
    ("bc.readPartMeta", fun _ => cropReadPartMeta),
    ("bc.ascCompact", fun _ => cropAscCompact),
    ("bc.compactGraph", fun _ => cropCompactGraph),
    ("bc.lastInMask", fun _ => cropLastInMask),
    ("bc.pullVertMask", fun _ => cropPullVertMask),
    ("bc.mapIdxSlice", fun _ => cropMapIdxSlice),
    ("bc.pullPath", fun idx => cropPullPath (idx "bc.mapIdxSlice")),
    ("bc.findIdx", fun _ => cropFindIdx),
    ("bc.rotateCopy", fun _ => cropRotateCopy),
    ("bc.extractBanks", fun idx => cropExtractBanks
      (idx "bc.findIdx") (idx "bc.rotateCopy") (idx "bc.mapIdxSlice")),
    ("bandCrop", fun idx => bandCropMain
      (idx "bc.peelMapSide") (idx "bc.ascCompact") (idx "bc.compactGraph")
      (idx "bc.mapIdxSlice") (idx "bc.extractBanks") (idx "bc.pullVertMask"))]⟩

end

public theorem bandCropMod_noRand : bandCropMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Main Piece 1 module correctness theorem:** whenever `bandCropMod` is placed in a program `p`,
entry `"bandCrop"` meets `bandCropSpec w` in linear time `bandCropCost x` (`O(F + |Γ| + n + m + |Ω|)`). -/
public theorem bandCropMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandCropMod.Placed p idx) :
    Meets w p (idx "bandCrop") ((bandCropSpec w).withCost fun x _ => bandCropCost x) := by
  refine bandCropMain_meets (hpl.get (n := "bandCrop") (by simp [bandCropMod]; rfl)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro hw2
    have hw1 : 1 < 2 ^ w := by wr_omega
    refine peelMapSide_meets (hpl.get (n := "bc.peelMapSide") (by simp [bandCropMod]; rfl)) ?_ ?_
    · refine peelMapScan_meets (hpl.get (n := "bc.peelMapScan") (by simp [bandCropMod]; rfl))
        (markCycleFlags_meets hw2 (hpl.get (n := "bc.markCycleFlags") (by simp [bandCropMod]; rfl)))
        (traceSideScan_meets hw1 (hpl.get (n := "bc.traceSideScan") (by simp [bandCropMod]; rfl))
          (traceRelaxFlag_meets hw1 (hpl.get (n := "bc.traceRelaxFlag") (by simp [bandCropMod]; rfl))))
        (alignCycleBySide_meets hw2 (hpl.get (n := "bc.alignCycleBySide") (by simp [bandCropMod]; rfl)))
    · refine peelMapBuild_meets hw2 (hpl.get (n := "bc.peelMapBuild") (by simp [bandCropMod]; rfl))
        (collectKeptFlags_meets hw2 (hpl.get (n := "bc.collectKeptFlags") (by simp [bandCropMod]; rfl)))
        (copyPeeledTables_meets hw1 (hpl.get (n := "bc.copyPeeledTables") (by simp [bandCropMod]; rfl)))
        (rewirePeelT1_meets hw1 (hpl.get (n := "bc.rewirePeelT1") (by simp [bandCropMod]; rfl)))
  · intro hw2
    exact cropAscCompact_meets (by wr_omega) (hpl.get (n := "bc.ascCompact") (by simp [bandCropMod]; rfl))
  · intro hw2
    exact cropCompactGraph_meets (by wr_omega) (hpl.get (n := "bc.compactGraph") (by simp [bandCropMod]; rfl))
  · intro hw2
    exact cropMapIdxSlice_meets (by wr_omega) (hpl.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl))
  · intro hw2
    have hw1 : 1 < 2 ^ w := by wr_omega
    exact cropExtractBanks_meets (hpl.get (n := "bc.extractBanks") (by simp [bandCropMod]; rfl))
      (cropFindIdx_meets hw1 (hpl.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl)))
      (cropRotateCopy_meets hw1 (hpl.get (n := "bc.rotateCopy") (by simp [bandCropMod]; rfl)))
      (cropMapIdxSlice_meets hw1 (hpl.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl)))
  · intro hw2
    exact cropPullVertMask_meets (by wr_omega) (hpl.get (n := "bc.pullVertMask") (by simp [bandCropMod]; rfl))

end MinorDecomp.Nest
