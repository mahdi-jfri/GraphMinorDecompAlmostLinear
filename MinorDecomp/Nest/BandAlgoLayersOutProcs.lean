/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersMaskMath
public import MinorDecomp.Nest.BandAlgoPasteTwo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Linear-Time Word-RAM Procedures for Band Outputs (`Vout`, `Eout`, `opening`, `cut`, `join`, `sel`)

Provides the verified deterministic Word-RAM procedures (with `Meets` theorems and linear time
bounds) for all band output structures of **Lemma 10.7** (`lem:band-step`):

1. `layerOutMasks` / `layerOutMasks_meets`: computes `bandVoutMaskDet` and `bandEoutMaskDet` in
   `O(G.n + G.m)` time.
2. `layerBuildOpening` / `layerBuildOpening_meets`: computes `bandOpeningDet` in `O(|inSide| + |inGap|)`.
3. `layerFindCut` / `layerFindCut_meets`: computes `bandCutDet` in `O(|P.verts|)`.
4. `layerFindJoin` / `layerFindJoin_meets`: computes `bandJoinDet` in `O(cutLim)`.
5. `layerSliceSel` / `layerSliceSel_meets`: computes `bandSelDet` in `O(n)`.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Output Vertex and Edge Masks (`layerOutMasks`) -/

@[expose] public section

/-- Input bundle for `layerOutMasks`. -/
structure OutMasksInput where
  G : Graph
  innerVMask : List ℕ
  z1Mask : List ℕ
  rectVMask : List ℕ
  portsMask : List ℕ
  innerEMask : List ℕ
  rectEMask : List ℕ

/-- Flat edge-endpoint tables `(G.edge e).1` and `(G.edge e).2` of length `G.m`. -/
def graphEdgeU (G : Graph) : List ℕ := List.ofFn fun e : Fin G.m => (G.edge e).1
def graphEdgeV (G : Graph) : List ℕ := List.ofFn fun e : Fin G.m => (G.edge e).2

/-- Compute `bandVoutMaskDet` (into `outV`) and `bandEoutMaskDet` (into `outE`) in `O(G.n + G.m)` time. -/
wram_def layerOutMasks (n, m, edgeUPtr, edgeVPtr, innerVPtr, z1Ptr, rectVPtr, portsPtr,
    innerEPtr, rectEPtr, outV, outE) {
  for v in 0 .. n {
    iv := mem[innerVPtr + v]
    zv := mem[z1Ptr + v]
    rv := mem[rectVPtr + v]
    pv := mem[portsPtr + v]
    ok := 0
    if iv == 1 {
      if zv == 0 {
        if rv == 0 {
          ok := 1
        }
      }
    }
    if pv == 1 {
      ok := 1
    }
    mem[outV + v] := ok
  }
  for e in 0 .. m {
    ie := mem[innerEPtr + e]
    re := mem[rectEPtr + e]
    u := mem[edgeUPtr + e]
    v2 := mem[edgeVPtr + e]
    zu := mem[z1Ptr + u]
    zv2 := mem[z1Ptr + v2]
    ok := 0
    if ie == 1 {
      if zu == 0 {
        if zv2 == 0 {
          if re == 0 {
            ok := 1
          }
        }
      }
    }
    mem[outE + e] := ok
  }
  return 0
}

def layerOutMasksSpec (w : ℕ) : Spec OutMasksInput where
  pre := fun x args =>
    ⨆ (edgeUPtr : ℕ) (edgeVPtr : ℕ) (innerVPtr : ℕ) (z1Ptr : ℕ) (rectVPtr : ℕ) (portsPtr : ℕ)
      (innerEPtr : ℕ) (rectEPtr : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [x.G.n, x.G.m, edgeUPtr, edgeVPtr, innerVPtr, z1Ptr, rectVPtr, portsPtr,
          innerEPtr, rectEPtr, outV, outE] ∧
        (∀ e : Fin x.G.m, (x.G.edge e).1 < x.G.n ∧ (x.G.edge e).2 < x.G.n) ∧
        x.innerVMask.length = x.G.n ∧ x.z1Mask.length = x.G.n ∧
        x.rectVMask.length = x.G.n ∧ x.portsMask.length = x.G.n ∧
        x.innerEMask.length = x.G.m ∧ x.rectEMask.length = x.G.m ∧
        edgeUPtr + x.G.m < 2 ^ w ∧ edgeVPtr + x.G.m < 2 ^ w ∧
        innerVPtr + x.G.n < 2 ^ w ∧ z1Ptr + x.G.n < 2 ^ w ∧
        rectVPtr + x.G.n < 2 ^ w ∧ portsPtr + x.G.n < 2 ^ w ∧
        innerEPtr + x.G.m < 2 ^ w ∧ rectEPtr + x.G.m < 2 ^ w ∧
        outV + x.G.n < 2 ^ w ∧ outE + x.G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list edgeUPtr (graphEdgeU x.G) * Assn.list edgeVPtr (graphEdgeV x.G) *
      Assn.list innerVPtr x.innerVMask * Assn.list z1Ptr x.z1Mask *
      Assn.list rectVPtr x.rectVMask * Assn.list portsPtr x.portsMask *
      Assn.list innerEPtr x.innerEMask * Assn.list rectEPtr x.rectEMask *
      Assn.free outV x.G.n * Assn.free outE x.G.m
  post := fun x args ret =>
    ⨆ (edgeUPtr : ℕ) (edgeVPtr : ℕ) (innerVPtr : ℕ) (z1Ptr : ℕ) (rectVPtr : ℕ) (portsPtr : ℕ)
      (innerEPtr : ℕ) (rectEPtr : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [x.G.n, x.G.m, edgeUPtr, edgeVPtr, innerVPtr, z1Ptr, rectVPtr, portsPtr,
          innerEPtr, rectEPtr, outV, outE] ∧ ret = 0⌝ *
      Assn.list edgeUPtr (graphEdgeU x.G) * Assn.list edgeVPtr (graphEdgeV x.G) *
      Assn.list innerVPtr x.innerVMask * Assn.list z1Ptr x.z1Mask *
      Assn.list rectVPtr x.rectVMask * Assn.list portsPtr x.portsMask *
      Assn.list innerEPtr x.innerEMask * Assn.list rectEPtr x.rectEMask *
      Assn.list outV (bandVoutMaskDet x.G.n x.innerVMask x.z1Mask x.rectVMask x.portsMask) *
      Assn.list outE (bandEoutMaskDet x.G x.innerEMask x.z1Mask x.rectEMask)

end

set_option maxHeartbeats 800000 in
public theorem layerOutMasks_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerOutMasks) :
    Meets w p fn ((layerOutMasksSpec w).withCost fun x _ => 110 * x.G.n + 130 * x.G.m + 60) := by
  sep_enter x with hG hiVl hz1l hrVl hpml hiEl hrEl heU heV hiV hz1 hrV hpM hiE hrE hoV hoE hw2
  let vOut := bandVoutMaskDet x.G.n x.innerVMask x.z1Mask x.rectVMask x.portsMask
  let eOut := bandEoutMaskDet x.G x.innerEMask x.z1Mask x.rectEMask
  have hvOutL : vOut.length = x.G.n := by simp only [vOut, bandVoutMaskDet, List.length_ofFn]
  have heOutL : eOut.length = x.G.m := by simp only [eOut, bandEoutMaskDet, List.length_ofFn]
  sep_apply (show Assn.free outV x.G.n = Assn.list outV (vOut.take 0 ++ List.replicate (x.G.n - 0) 0) by
    simp [Assn.free])
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[x.G.n, x.G.m, edgeUPtr, edgeVPtr, innerVPtr, z1Ptr, rectVPtr, portsPtr,
      innerEPtr, rectEPtr, outV, outE, v, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2,
      0, 0, 0, 0, 0, 0, 0],
     v ≤ x.G.n, 95 * (x.G.n - v) + (125 * x.G.m + 30),
     [Assn.list edgeUPtr (graphEdgeU x.G), Assn.list edgeVPtr (graphEdgeV x.G),
      Assn.list innerVPtr x.innerVMask, Assn.list z1Ptr x.z1Mask,
      Assn.list rectVPtr x.rectVMask, Assn.list portsPtr x.portsMask,
      Assn.list innerEPtr x.innerEMask, Assn.list rectEPtr x.rectEMask,
      Assn.list outV (vOut.take v ++ List.replicate (x.G.n - v) 0),
      Assn.free outE x.G.m]⟩) with ⟨iv0, zv0, rv0, pv0, ok0⟩
  · have hv : v < x.G.n := by wr_omega
    have hgi : x.innerVMask[v]'(by wr_omega) = x.innerVMask.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgz : x.z1Mask[v]'(by wr_omega) = x.z1Mask.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgr : x.rectVMask[v]'(by wr_omega) = x.rectVMask.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgp : x.portsMask[v]'(by wr_omega) = x.portsMask.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hv_val : vOut[v]'(by wr_omega) =
        if (x.innerVMask.getD v 0 = 1 ∧ x.z1Mask.getD v 0 = 0 ∧ x.rectVMask.getD v 0 = 0) ∨
            x.portsMask.getD v 0 = 1 then 1 else 0 := by
      simp only [vOut, bandVoutMaskDet, List.getElem_ofFn]
    have hset : (vOut.take v ++ List.replicate (x.G.n - v) 0).set v (vOut[v]'(by wr_omega)) =
        vOut.take (v + 1) ++ List.replicate (x.G.n - (v + 1)) 0 := by
      have h := surf_set_acc (vOut.take v) (show 0 < x.G.n - v by wr_omega) (vOut[v]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, List.take_succ_eq_append_getElem (by wr_omega), show x.G.n - v - 1 = x.G.n - (v + 1) by wr_omega]
    sep_step; obtain rfl : iv = x.innerVMask.getD v 0 := hiv.trans hgi
    sep_step; obtain rfl : zv = x.z1Mask.getD v 0 := hzv.trans hgz
    sep_step; obtain rfl : rv = x.rectVMask.getD v 0 := hrv.trans hgr
    sep_step; obtain rfl : pv = x.portsMask.getD v 0 := hpv.trans hgp
    sep_run
    all_goals first
      | (have h1 : vOut[v]'(by wr_omega) = 1 := by rw [hv_val, ite_eq_left (by wr_omega)]
         rwa [h1] at hset)
      | (have h0 : vOut[v]'(by wr_omega) = 0 := by rw [hv_val, ite_eq_right (by wr_omega)]
         rwa [h0] at hset)
  · sep_apply (show Assn.list outV (vOut.take x.G.n ++ List.replicate (x.G.n - x.G.n) 0) =
        Assn.list outV vOut by rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hvOutL, List.take_length])
    sep_apply (show Assn.free outE x.G.m = Assn.list outE (eOut.take 0 ++ List.replicate (x.G.m - 0) 0) by
      simp [Assn.free])
    sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[x.G.n, x.G.m, edgeUPtr, edgeVPtr, innerVPtr, z1Ptr, rectVPtr, portsPtr,
        innerEPtr, rectEPtr, outV, outE, x.G.n,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, e,
        st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
       e ≤ x.G.m, 110 * (x.G.m - e) + 12,
       [Assn.list edgeUPtr (graphEdgeU x.G), Assn.list edgeVPtr (graphEdgeV x.G),
        Assn.list innerVPtr x.innerVMask, Assn.list z1Ptr x.z1Mask,
        Assn.list rectVPtr x.rectVMask, Assn.list portsPtr x.portsMask,
        Assn.list innerEPtr x.innerEMask, Assn.list rectEPtr x.rectEMask,
        Assn.list outV vOut,
        Assn.list outE (eOut.take e ++ List.replicate (x.G.m - e) 0)]⟩)
      with ⟨iv0, zv0, rv0, pv0, ok0, ie0, re0, u0, v20, zu0, zv20⟩
    · have he : e < x.G.m := by wr_omega
      have hUL : (graphEdgeU x.G).length = x.G.m := by simp [graphEdgeU]
      have hVL : (graphEdgeV x.G).length = x.G.m := by simp [graphEdgeV]
      obtain ⟨hu_lt, hw_lt⟩ := hG ⟨e, he⟩
      have hgie : x.innerEMask[e]'(by wr_omega) = x.innerEMask.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hgre : x.rectEMask[e]'(by wr_omega) = x.rectEMask.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hgu : (graphEdgeU x.G)[e]'(by wr_omega) = (x.G.edge ⟨e, he⟩).1 := by simp [graphEdgeU]
      have hgv : (graphEdgeV x.G)[e]'(by wr_omega) = (x.G.edge ⟨e, he⟩).2 := by simp [graphEdgeV]
      have hgzu : x.z1Mask[(x.G.edge ⟨e, he⟩).1]'(by wr_omega) = x.z1Mask.getD (x.G.edge ⟨e, he⟩).1 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hgzw : x.z1Mask[(x.G.edge ⟨e, he⟩).2]'(by wr_omega) = x.z1Mask.getD (x.G.edge ⟨e, he⟩).2 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have he_val : eOut[e]'(by wr_omega) =
          if x.innerEMask.getD e 0 = 1 ∧ x.z1Mask.getD (x.G.edge ⟨e, he⟩).1 0 = 0 ∧
              x.z1Mask.getD (x.G.edge ⟨e, he⟩).2 0 = 0 ∧ x.rectEMask.getD e 0 = 0 then 1 else 0 := by
        simp only [eOut, bandEoutMaskDet, List.getElem_ofFn]
      have hset : (eOut.take e ++ List.replicate (x.G.m - e) 0).set e (eOut[e]'(by wr_omega)) =
          eOut.take (e + 1) ++ List.replicate (x.G.m - (e + 1)) 0 := by
        have h := surf_set_acc (eOut.take e) (show 0 < x.G.m - e by wr_omega) (eOut[e]'(by wr_omega))
        rw [List.length_take_of_le (by wr_omega)] at h
        rw [h, List.take_succ_eq_append_getElem (by wr_omega), show x.G.m - e - 1 = x.G.m - (e + 1) by wr_omega]
      sep_step; obtain rfl : ie = x.innerEMask.getD e 0 := hie.trans hgie
      sep_step; obtain rfl : re = x.rectEMask.getD e 0 := hre.trans hgre
      sep_step; obtain rfl : u = (x.G.edge ⟨e, he⟩).1 := hu.trans hgu
      sep_step; obtain rfl : v2 = (x.G.edge ⟨e, he⟩).2 := hv2.trans hgv
      sep_step; obtain rfl : zu = x.z1Mask.getD (x.G.edge ⟨e, he⟩).1 0 := hzu.trans hgzu
      sep_step; obtain rfl : zv2 = x.z1Mask.getD (x.G.edge ⟨e, he⟩).2 0 := hzv2.trans hgzw
      sep_run
      all_goals first
        | (have h1 : eOut[e]'(by wr_omega) = 1 := by rw [he_val, ite_eq_left (by wr_omega)]
           rwa [h1] at hset)
        | (have h0 : eOut[e]'(by wr_omega) = 0 := by rw [he_val, ite_eq_right (by wr_omega)]
           rwa [h0] at hset)
    · sep_apply (show Assn.list outE (eOut.take x.G.m ++ List.replicate (x.G.m - x.G.m) 0) =
          Assn.list outE eOut by rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← heOutL, List.take_length])
      sep_run

/-! ## 2. Opening, Cut, Join, and Path Selection (`opening`, `cut`, `join`, `sel`) -/

@[expose] public section

/-- Build `bandOpeningDet cStart cEnd inSide inGap = [cStart] ++ inSide ++ [cEnd] ++ inGap.reverse`. -/
wram_def layerBuildOpening (cStart, cEnd, sidePtr, nSide, gapPtr, nGap, out) {
  mem[out] := cStart
  for i in 0 .. nSide {
    v := mem[sidePtr + i]
    mem[out + 1 + i] := v
  }
  mem[out + 1 + nSide] := cEnd
  for j in 0 .. nGap {
    v := mem[gapPtr + nGap - 1 - j]
    mem[out + 2 + nSide + j] := v
  }
  return 2 + nSide + nGap
}

def layerBuildOpeningSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cStart, cEnd, inSide, inGap) args =>
    ⨆ (sidePtr : ℕ) (gapPtr : ℕ) (out : ℕ),
      ⌜args = [cStart, cEnd, sidePtr, inSide.length, gapPtr, inGap.length, out] ∧
        cStart < 2 ^ w ∧ cEnd < 2 ^ w ∧
        sidePtr + inSide.length < 2 ^ w ∧ gapPtr + inGap.length < 2 ^ w ∧
        out + 2 + inSide.length + inGap.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list sidePtr inSide * Assn.list gapPtr inGap *
      Assn.free out (2 + inSide.length + inGap.length)
  post := fun (cStart, cEnd, inSide, inGap) args ret =>
    ⨆ (sidePtr : ℕ) (gapPtr : ℕ) (out : ℕ),
      ⌜args = [cStart, cEnd, sidePtr, inSide.length, gapPtr, inGap.length, out] ∧
        ret = 2 + inSide.length + inGap.length⌝ *
      Assn.list sidePtr inSide * Assn.list gapPtr inGap *
      Assn.list out (bandOpeningDet cStart cEnd inSide inGap)

/-- Find the first index along `P.verts` where `mask[v] == 1` (`bandCutDet P mask`). -/
wram_def layerFindCut (pVerts, L, maskPtr) {
  ans := L
  found := 0
  for j in 0 .. L {
    if found == 0 {
      v := mem[pVerts + j]
      m := mem[maskPtr + v]
      if m == 1 {
        ans := j
        found := 1
      }
    }
  }
  return ans
}

def layerFindCutSpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (P, mask) args =>
    ⨆ (pVerts : ℕ) (maskPtr : ℕ),
      ⌜args = [pVerts, P.verts.length, maskPtr] ∧
        (∀ v ∈ P.verts, v < mask.length) ∧
        pVerts + P.verts.length < 2 ^ w ∧ maskPtr + mask.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pVerts P.verts * Assn.list maskPtr mask
  post := fun (P, mask) args ret =>
    ⨆ (pVerts : ℕ) (maskPtr : ℕ),
      ⌜args = [pVerts, P.verts.length, maskPtr] ∧ ret = bandCutDet P mask⌝ *
      Assn.list pVerts P.verts * Assn.list maskPtr mask

/-- Find the last index `< cutLim` along `P.verts` with `maskA[v] = 1 ∧ maskB[v] = 1`
(`bandJoinDet P cutLim maskA maskB`). -/
wram_def layerFindJoin (pVerts, cutLim, maskAPtr, maskBPtr) {
  best := 0
  for j in 0 .. cutLim {
    v := mem[pVerts + j]
    a := mem[maskAPtr + v]
    b := mem[maskBPtr + v]
    if a == 1 {
      if b == 1 {
        best := j
      }
    }
  }
  return best
}

def layerFindJoinSpec (w : ℕ) : Spec (Path × ℕ × List ℕ × List ℕ) where
  pre := fun (P, cutLim, maskA, maskB) args =>
    ⨆ (pVerts : ℕ) (maskAPtr : ℕ) (maskBPtr : ℕ),
      ⌜args = [pVerts, cutLim, maskAPtr, maskBPtr] ∧ cutLim ≤ P.verts.length ∧
        (∀ v ∈ P.verts, v < maskA.length ∧ v < maskB.length) ∧
        pVerts + P.verts.length < 2 ^ w ∧
        maskAPtr + maskA.length < 2 ^ w ∧ maskBPtr + maskB.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pVerts P.verts * Assn.list maskAPtr maskA * Assn.list maskBPtr maskB
  post := fun (P, cutLim, maskA, maskB) args ret =>
    ⨆ (pVerts : ℕ) (maskAPtr : ℕ) (maskBPtr : ℕ),
      ⌜args = [pVerts, cutLim, maskAPtr, maskBPtr] ∧ ret = bandJoinDet P cutLim maskA maskB⌝ *
      Assn.list pVerts P.verts * Assn.list maskAPtr maskA * Assn.list maskBPtr maskB

/-- Extract the middle `n` path selections `selAll[3 * n + 4 .. 4 * n + 4)` (`bandSelDet`). -/
wram_def layerSliceSel (selAllPtr, n, out) {
  base := 3 * n + 4
  for t in 0 .. n {
    v := mem[selAllPtr + base + t]
    mem[out + t] := v
  }
  return n
}

def layerSliceSelSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (selAll, n) args =>
    ⨆ (selAllPtr : ℕ) (out : ℕ),
      ⌜args = [selAllPtr, n, out] ∧ 4 * n + 4 ≤ selAll.length ∧
        selAllPtr + selAll.length < 2 ^ w ∧ out + n < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list selAllPtr selAll * Assn.free out n
  post := fun (selAll, n) args ret =>
    ⨆ (selAllPtr : ℕ) (out : ℕ),
      ⌜args = [selAllPtr, n, out] ∧ ret = n⌝ *
      Assn.list selAllPtr selAll * Assn.list out (bandSelDet selAll n)

end

public theorem layerBuildOpening_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerBuildOpening) :
    Meets w p fn ((layerBuildOpeningSpec w).withCost fun x _ =>
      55 * (x.2.2.1.length + x.2.2.2.length) + 70) := by
  sep_enter ⟨cStart, cEnd, inSide, inGap⟩ with hcS hcE hsW hgW hoW hw2
  let nS := inSide.length; let nG := inGap.length
  sep_apply (show Assn.free out (2 + nS + nG) =
      Assn.free out 1 * Assn.free (out + 1) nS *
      Assn.free (out + 1 + nS) 1 * Assn.free (out + 2 + nS) nG by
    rw [show 2 + nS + nG = (1 + nS + 1) + nG by wr_omega, assn_free_split,
      assn_free_split, assn_free_split, show out + (1 + nS + 1) = out + 2 + nS by wr_omega,
      show out + (1 + nS) = out + 1 + nS by wr_omega])
  sep_step
  sep_apply (show Assn.free (out + 1) nS =
      Assn.list (out + 1) (inSide.take 0 ++ List.replicate (nS - 0) 0) by simp [Assn.free])
  sep_for (fun i (st : ℕ) =>
    ⟨[cStart, cEnd, sidePtr, nS, gapPtr, nG, out, i, st, 0],
     i ≤ nS, 35 * (nS - i) + (45 * nG + 35),
     [Assn.list sidePtr inSide, Assn.list gapPtr inGap,
      Assn.list out [cStart],
      Assn.list (out + 1) (inSide.take i ++ List.replicate (nS - i) 0),
      Assn.free (out + 1 + nS) 1, Assn.free (out + 2 + nS) nG]⟩) with v0
  · have hi : i < nS := by wr_omega
    have hset : (inSide.take i ++ List.replicate (nS - i) 0).set i (inSide[i]'hi) =
        inSide.take (i + 1) ++ List.replicate (nS - (i + 1)) 0 := by
      have h := surf_set_acc (inSide.take i) (show 0 < nS - i by wr_omega) (inSide[i]'hi)
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, List.take_succ_eq_append_getElem hi, show nS - i - 1 = nS - (i + 1) by wr_omega]
    sep_step; sep_run
  · sep_apply (show Assn.list (out + 1) (inSide.take nS ++ List.replicate (nS - nS) 0) =
        Assn.list (out + 1) inSide by simp [nS])
    sep_step
    sep_apply (show Assn.free (out + 2 + nS) nG =
        Assn.list (out + 2 + nS) (inGap.reverse.take 0 ++ List.replicate (nG - 0) 0) by
      simp [Assn.free])
    sep_for (fun j (st : ℕ) =>
      ⟨[cStart, cEnd, sidePtr, nS, gapPtr, nG, out, nS, st, j],
       j ≤ nG, 35 * (nG - j) + 10,
       [Assn.list sidePtr inSide, Assn.list gapPtr inGap,
        Assn.list out [cStart], Assn.list (out + 1) inSide,
        Assn.list (out + 1 + nS) [cEnd],
        Assn.list (out + 2 + nS) (inGap.reverse.take j ++ List.replicate (nG - j) 0)]⟩) with v1
    · have hj : j < nG := by wr_omega
      have hrev : inGap[nG - 1 - j]'(by wr_omega) = inGap.reverse[j]'(by simp; wr_omega) := by
        simp [List.getElem_reverse, nG]
      have hset : (inGap.reverse.take j ++ List.replicate (nG - j) 0).set j
          (inGap.reverse[j]'(by simp; wr_omega)) =
          inGap.reverse.take (j + 1) ++ List.replicate (nG - (j + 1)) 0 := by
        have h := surf_set_acc (inGap.reverse.take j) (show 0 < nG - j by wr_omega)
          (inGap.reverse[j]'(by simp; wr_omega))
        rw [List.length_take_of_le (by simp; wr_omega)] at h
        rw [h, List.take_succ_eq_append_getElem (by simp; wr_omega),
          show nG - j - 1 = nG - (j + 1) by wr_omega]
      sep_step; obtain rfl : v = inGap.reverse[j]'(by simp; wr_omega) := hv.trans hrev
      sep_run
    · sep_apply (show Assn.list out [cStart] * Assn.list (out + 1) inSide *
          Assn.list (out + 1 + nS) [cEnd] *
          Assn.list (out + 2 + nS) (inGap.reverse.take nG ++ List.replicate (nG - nG) 0) =
          Assn.list out (bandOpeningDet cStart cEnd inSide inGap) by
        simp only [bandOpeningDet, Assn.list_append, List.length_append, List.length_singleton,
          show inGap.reverse.take nG = inGap.reverse from List.take_of_length_le (by simp [nG]),
          Nat.sub_self, List.replicate_zero, List.append_nil, nS]
        rw [show out + (1 + inSide.length) = out + 1 + inSide.length by wr_omega,
          show out + (1 + inSide.length + 1) = out + 2 + inSide.length by wr_omega])
      sep_run

public theorem layerFindCut_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerFindCut) :
    Meets w p fn ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50) := by
  sep_enter ⟨P, mask⟩ with hvm hpW hmW hw2
  let L := P.verts.length
  let findPref (k : ℕ) : Option ℕ :=
    (List.range k).find? fun j => mask.getD (P.verts.getD j 0) 0 == 1
  sep_step; sep_step
  -- initial answer matches `findPref 0`
  have hans0 : ans = (findPref 0).getD L := by simpa [findPref] using hans
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[pVerts, L, maskPtr, (findPref j).getD L, if (findPref j).isSome then 1 else 0, j, st.1, st.2],
     j ≤ L, 65 * (L - j) + 12,
     [Assn.list pVerts P.verts, Assn.list maskPtr mask]⟩) with ⟨v0, m0⟩
  · have hj : j < L := by wr_omega
    have hstep : findPref (j + 1) = match findPref j with
        | some a => some a
        | none => if mask.getD (P.verts.getD j 0) 0 = 1 then some j else none := by
      simp only [findPref, List.range_succ, List.find?_append]
      cases h : (List.range j).find? fun k => mask.getD (P.verts.getD k 0) 0 == 1 with
      | some a => rfl
      | none =>
        simp only [Option.none_or, List.find?_cons, List.find?_nil]
        by_cases hm : mask.getD (P.verts.getD j 0) 0 = 1
        · rw [ite_eq_left hm, beq_iff_eq.mpr hm]
        · rw [ite_eq_right hm, beq_false_of_ne hm]
    have hv_lt : P.verts[j]'hj < mask.length := hvm _ (List.getElem_mem hj)
    have hm_get : mask[P.verts[j]'hj]'hv_lt = mask.getD (P.verts.getD j 0) 0 := by
      rw [List.getD_eq_getElem P.verts 0 hj, List.getD_eq_getElem mask 0 hv_lt]
    cases hfj : findPref j with
    | none =>
      rw [hstep, hfj]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      sep_step
      sep_step; obtain rfl : v = P.verts[j]'hj := hv
      sep_step; obtain rfl : m = mask.getD (P.verts.getD j 0) 0 := hm.trans hm_get
      by_cases hm1 : mask.getD (P.verts.getD j 0) 0 = 1
      · rw [ite_eq_left hm1]; sep_run
      · rw [ite_eq_right hm1]; sep_run
    | some a =>
      rw [hstep, hfj]; simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      sep_run
  · sep_run

public theorem layerFindJoin_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerFindJoin) :
    Meets w p fn ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50) := by
  sep_enter ⟨P, cutLim, maskA, maskB⟩ with hcut hvm hpW haW hbW hw2
  let bestPref (k : ℕ) : ℕ :=
    (List.range k).foldl (fun best j =>
      let v := P.verts.getD j 0
      if maskA.getD v 0 = 1 ∧ maskB.getD v 0 = 1 then j else best) 0
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    ⟨[pVerts, cutLim, maskAPtr, maskBPtr, bestPref j, j, st.1, st.2.1, st.2.2],
     j ≤ cutLim, 65 * (cutLim - j) + 12,
     [Assn.list pVerts P.verts, Assn.list maskAPtr maskA, Assn.list maskBPtr maskB]⟩)
    with ⟨v0, a0, b0⟩
  · have hj : j < cutLim := by wr_omega
    have hjL : j < P.verts.length := by wr_omega
    obtain ⟨hva, hvb⟩ := hvm _ (List.getElem_mem hjL)
    have ha_get : maskA[P.verts[j]'hjL]'hva = maskA.getD (P.verts.getD j 0) 0 := by
      rw [List.getD_eq_getElem P.verts 0 hjL, List.getD_eq_getElem maskA 0 hva]
    have hb_get : maskB[P.verts[j]'hjL]'hvb = maskB.getD (P.verts.getD j 0) 0 := by
      rw [List.getD_eq_getElem P.verts 0 hjL, List.getD_eq_getElem maskB 0 hvb]
    have hstep : bestPref (j + 1) =
        if maskA.getD (P.verts.getD j 0) 0 = 1 ∧ maskB.getD (P.verts.getD j 0) 0 = 1 then j
        else bestPref j := by
      simp [bestPref, List.range_succ]
    sep_step; obtain rfl : v = P.verts[j]'hjL := hv
    sep_step; obtain rfl : a = maskA.getD (P.verts.getD j 0) 0 := ha.trans ha_get
    sep_step; obtain rfl : b = maskB.getD (P.verts.getD j 0) 0 := hb.trans hb_get
    by_cases ha1 : maskA.getD (P.verts.getD j 0) 0 = 1
    · by_cases hb1 : maskB.getD (P.verts.getD j 0) 0 = 1
      · rw [hstep, ite_eq_left ⟨ha1, hb1⟩]; sep_run
      · rw [hstep, ite_eq_right (fun h => hb1 h.2)]; sep_run
    · rw [hstep, ite_eq_right (fun h => ha1 h.1)]; sep_run
  · sep_run

public theorem layerSliceSel_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerSliceSel) :
    Meets w p fn ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40) := by
  sep_enter ⟨selAll, n⟩ with hlen hsW hoW hw4
  let sl := bandSelDet selAll n
  have hslLen : sl.length = n := by simp [sl, bandSelDet]; wr_omega
  sep_step
  sep_apply (show Assn.free out n = Assn.list out (sl.take 0 ++ List.replicate (n - 0) 0) by
    simp [Assn.free])
  sep_for (fun t (st : ℕ) =>
    ⟨[selAllPtr, n, out, 3 * n + 4, t, st], t ≤ n, 35 * (n - t) + 10,
     [Assn.list selAllPtr selAll, Assn.list out (sl.take t ++ List.replicate (n - t) 0)]⟩) with v0
  · have ht : t < n := by wr_omega
    have hget : selAll[3 * n + t + 4]'(by wr_omega) = sl[t]'(by wr_omega) := by
      simp only [sl, bandSelDet, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega
    have hset : (sl.take t ++ List.replicate (n - t) 0).set t (sl[t]'(by wr_omega)) =
        sl.take (t + 1) ++ List.replicate (n - (t + 1)) 0 := by
      have h := surf_set_acc (sl.take t) (show 0 < n - t by wr_omega) (sl[t]'(by wr_omega))
      rw [List.length_take_of_le (by wr_omega)] at h
      rw [h, List.take_succ_eq_append_getElem (by wr_omega), show n - t - 1 = n - (t + 1) by wr_omega]
    sep_step
    rw [hget] at hv
    sep_run
  · sep_apply (show Assn.list out (sl.take n ++ List.replicate (n - n) 0) = Assn.list out sl by
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← hslLen, List.take_length])
    sep_run

end MinorDecomp
