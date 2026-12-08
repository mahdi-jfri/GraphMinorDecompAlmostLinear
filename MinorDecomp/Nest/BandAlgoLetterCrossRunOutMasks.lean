/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap Stage (f) Helper 2: Graph Edge Unpack and Band Output Masks (`BandAlgoLetterCrossRunOutMasks`)

Unpacks the edge endpoint tables `graphEdgeU G` and `graphEdgeV G` from part 1 (`G.encode`) of
`cylEnc`, reads the restricted graph and rectangle mask pointers from the Stage (a) and Stage (b)
descriptors, and calls `"bandOutMasks"` (`layerOutMasksSpec`) to write `voutMask` and `eoutMask` in
`O(G.n + G.m)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pure input bundle for `lcRunOutMasks`. -/
structure LcRunOutMasksIn where
  G : Graph
  cylEnc : List ℕ
  s1 : ℕ
  cropDesc : List ℕ
  rectDesc : List ℕ
  innerVMask : List ℕ
  z1Mask : List ℕ
  rectVMask : List ℕ
  portsMask : List ℕ
  innerEMask : List ℕ
  rectEMask : List ℕ

/-- Time cost of `lcRunOutMasks`. -/
def lcRunOutMasksCost (n m : ℕ) : ℕ :=
  120 * n + 180 * m + 180

/-- Unpack `(graphEdgeU G, graphEdgeV G)` from `cylEnc` and call `outMasksP` (`"bandOutMasks"`)
to write `voutMask` and `eoutMask`. -/
wram_def lcRunOutMasks (outMasksP : ℕ)
    (cylPtr, pCropDesc, pRectDesc, pPorts, pEdgeU, pEdgeV, pVout, pEout) {
  s1 := mem[cylPtr + 2]
  nV := mem[cylPtr + s1]
  mE := mem[cylPtr + s1 + 1]
  off := s1 + 2
  for e in 0 .. mE {
    k := off + e + e
    u := mem[cylPtr + k]
    v := mem[cylPtr + k + 1]
    mem[pEdgeU + e] := u
    mem[pEdgeV + e] := v
  }
  pInnerV := mem[pCropDesc + 1]
  pInnerE := mem[pCropDesc + 2]
  pZ1 := mem[pRectDesc + 1]
  pRectV := mem[pRectDesc + 16]
  pRectE := mem[pRectDesc + 17]
  r := outMasksP(nV, mE, pEdgeU, pEdgeV, pInnerV, pZ1, pRectV, pPorts, pInnerE, pRectE, pVout, pEout)
  return 0
}

/-- Specification of `lcRunOutMasks`. -/
def lcRunOutMasksSpec (w : ℕ) : Spec LcRunOutMasksIn where
  pre := fun x args =>
    ⨆ (cylPtr : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPorts : ℕ)
      (pEdgeU : ℕ) (pEdgeV : ℕ) (pVout : ℕ) (pEout : ℕ)
      (pInV : ℕ) (pInE : ℕ) (pZ : ℕ) (pRV : ℕ) (pRE : ℕ),
      ⌜args = [cylPtr, pCropDesc, pRectDesc, pPorts, pEdgeU, pEdgeV, pVout, pEout] ∧
        2 < x.cylEnc.length ∧ x.cylEnc.getD 2 0 = x.s1 ∧
        x.s1 + x.G.encode.length ≤ x.cylEnc.length ∧
        (x.cylEnc.drop x.s1).take x.G.encode.length = x.G.encode ∧
        x.cropDesc.length = 46 ∧ x.cropDesc.getD 1 0 = pInV ∧ x.cropDesc.getD 2 0 = pInE ∧
        x.rectDesc.length = 38 ∧ x.rectDesc.getD 1 0 = pZ ∧
        x.rectDesc.getD 16 0 = pRV ∧ x.rectDesc.getD 17 0 = pRE ∧
        (∀ e : Fin x.G.m, (x.G.edge e).1 < x.G.n ∧ (x.G.edge e).2 < x.G.n) ∧
        x.innerVMask.length = x.G.n ∧ x.z1Mask.length = x.G.n ∧
        x.rectVMask.length = x.G.n ∧ x.portsMask.length = x.G.n ∧
        x.innerEMask.length = x.G.m ∧ x.rectEMask.length = x.G.m ∧
        cylPtr + x.cylEnc.length < 2 ^ w ∧
        pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
        pInV + x.G.n < 2 ^ w ∧ pInE + x.G.m < 2 ^ w ∧
        pZ + x.G.n < 2 ^ w ∧ pRV + x.G.n < 2 ^ w ∧ pRE + x.G.m < 2 ^ w ∧
        pPorts + x.G.n < 2 ^ w ∧
        pEdgeU + x.G.m < 2 ^ w ∧ pEdgeV + x.G.m < 2 ^ w ∧
        pVout + x.G.n < 2 ^ w ∧ pEout + x.G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list cylPtr x.cylEnc *
      Assn.list pCropDesc x.cropDesc * Assn.list pRectDesc x.rectDesc *
      Assn.list pInV x.innerVMask * Assn.list pInE x.innerEMask *
      Assn.list pZ x.z1Mask * Assn.list pRV x.rectVMask * Assn.list pRE x.rectEMask *
      Assn.list pPorts x.portsMask *
      Assn.free pEdgeU x.G.m * Assn.free pEdgeV x.G.m *
      Assn.free pVout x.G.n * Assn.free pEout x.G.m
  post := fun x args ret =>
    ⨆ (cylPtr : ℕ) (pCropDesc : ℕ) (pRectDesc : ℕ) (pPorts : ℕ)
      (pEdgeU : ℕ) (pEdgeV : ℕ) (pVout : ℕ) (pEout : ℕ)
      (pInV : ℕ) (pInE : ℕ) (pZ : ℕ) (pRV : ℕ) (pRE : ℕ),
      ⌜args = [cylPtr, pCropDesc, pRectDesc, pPorts, pEdgeU, pEdgeV, pVout, pEout] ∧ ret = 0 ∧
        x.cropDesc.getD 1 0 = pInV ∧ x.cropDesc.getD 2 0 = pInE ∧
        x.rectDesc.getD 1 0 = pZ ∧ x.rectDesc.getD 16 0 = pRV ∧ x.rectDesc.getD 17 0 = pRE⌝ *
      Assn.list cylPtr x.cylEnc *
      Assn.list pCropDesc x.cropDesc * Assn.list pRectDesc x.rectDesc *
      Assn.list pInV x.innerVMask * Assn.list pInE x.innerEMask *
      Assn.list pZ x.z1Mask * Assn.list pRV x.rectVMask * Assn.list pRE x.rectEMask *
      Assn.list pPorts x.portsMask *
      Assn.list pEdgeU (graphEdgeU x.G) * Assn.list pEdgeV (graphEdgeV x.G) *
      Assn.list pVout (bandVoutMaskDet x.G.n x.innerVMask x.z1Mask x.rectVMask x.portsMask) *
      Assn.list pEout (bandEoutMaskDet x.G x.innerEMask x.z1Mask x.rectEMask)

end

private lemma cylEnc_getElem_of_slice {cylEnc sub : List ℕ} {s j : ℕ}
    (hle : s + sub.length ≤ cylEnc.length)
    (hslice : (cylEnc.drop s).take sub.length = sub)
    (hj : j < sub.length) :
    cylEnc[s + j]'(by wr_omega) = sub[j]'hj := by
  have h1 : ((cylEnc.drop s).take sub.length)[j]'(by rw [hslice]; exact hj) = sub[j]'hj := by
    simp [hslice]
  rw [List.getElem_take, List.getElem_drop] at h1
  exact h1

private lemma graphEncode_getElem_0 (G : Graph) :
    G.encode[0]'(by rw [graph_encode_length]; wr_omega) = G.n := rfl

private lemma graphEncode_getElem_1 (G : Graph) :
    G.encode[1]'(by rw [graph_encode_length]; wr_omega) = G.m := by
  have h : G.encode = G.n :: G.edges.length :: (G.edges.flatMap fun p => [p.1, p.2]) := rfl
  simp only [h]
  rfl

private lemma take_rep_set_edge (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (xs.take i ++ List.replicate (xs.length - i) 0).set i (xs[i]'hi) =
      xs.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have h := surf_set_acc (xs.take i) (show 0 < xs.length - i by wr_omega) (xs[i]'hi)
  rw [List.length_take_of_le (le_of_lt hi)] at h
  rw [h, List.take_succ_eq_append_getElem hi, show xs.length - i - 1 = xs.length - (i + 1) by wr_omega]

set_option maxHeartbeats 800000 in
public theorem lcRunOutMasks_meets {w : ℕ} {p : Program} {fn outMasksP : ℕ}
    (hp : p.procs[fn]? = some (lcRunOutMasks outMasksP))
    (hOutMasks : Meets w p outMasksP ((layerOutMasksSpec w).withCost fun x _ =>
      110 * x.G.n + 130 * x.G.m + 60)) :
    Meets w p fn ((lcRunOutMasksSpec w).withCost fun x _ =>
      lcRunOutMasksCost x.G.n x.G.m) := by
  sep_enter x with hcyl2 hcylS1 hS1Le hSlice hCL hc1 hc2 hRL hr1 hr16 hr17
    hEdges hiVL hz1L hrVL hpL hiEL hrEL hcylW hpCW hpRW hpInVW hpInEW hpZW hpRVW hpREW
    hpPW hpEUW hpEVW hpVoutW hpEoutW hw2
  dsimp only [lcRunOutMasksCost]
  have hGencL : x.G.encode.length = 2 + 2 * x.G.m := graph_encode_length x.G
  have hs1Get : x.cylEnc[2]'hcyl2 = x.s1 := by
    rw [← List.getD_eq_getElem _ 0 hcyl2]; exact hcylS1
  have hnGet : x.cylEnc[x.s1]'(by wr_omega) = x.G.n := by
    have h := cylEnc_getElem_of_slice hS1Le hSlice (j := 0) (by wr_omega)
    simpa [graphEncode_getElem_0] using h
  have hmGet : x.cylEnc[x.s1 + 1]'(by wr_omega) = x.G.m := by
    have h := cylEnc_getElem_of_slice hS1Le hSlice (j := 1) (by wr_omega)
    simpa [graphEncode_getElem_1] using h
  have hgetC : ∀ k (hk : k < 46), x.cropDesc[k]'(by wr_omega) = x.cropDesc.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hgetR : ∀ k (hk : k < 38), x.rectDesc[k]'(by wr_omega) = x.rectDesc.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step; obtain rfl : s1 = x.s1 := hs1.trans hs1Get
  sep_step; obtain rfl : nV = x.G.n := hnV.trans hnGet
  sep_step; obtain rfl : mE = x.G.m := hmE.trans hmGet
  sep_step
  wr_set eU := graphEdgeU x.G
  wr_set eV := graphEdgeV x.G
  have heUL : eU.length = x.G.m := by simp [eU, graphEdgeU]
  have heVL : eV.length = x.G.m := by simp [eV, graphEdgeV]
  sep_apply (show Assn.free pEdgeU x.G.m =
      Assn.list pEdgeU (eU.take 0 ++ List.replicate (x.G.m - 0) 0) by simp [Assn.free])
  sep_apply (show Assn.free pEdgeV x.G.m =
      Assn.list pEdgeV (eV.take 0 ++ List.replicate (x.G.m - 0) 0) by simp [Assn.free])
  sep_for (fun e (st : ℕ × ℕ × ℕ) =>
    ⟨[cylPtr, pCropDesc, pRectDesc, pPorts, pEdgeU, pEdgeV, pVout, pEout,
      x.s1, x.G.n, x.G.m, x.s1 + 2, e, st.1, st.2.1, st.2.2, 0, 0, 0, 0, 0, 0],
     e ≤ x.G.m,
     35 * (x.G.m - e) + 110 * x.G.n + 130 * x.G.m + 120,
     [Assn.list cylPtr x.cylEnc,
      Assn.list pCropDesc x.cropDesc, Assn.list pRectDesc x.rectDesc,
      Assn.list pInV x.innerVMask, Assn.list pInE x.innerEMask,
      Assn.list pZ x.z1Mask, Assn.list pRV x.rectVMask, Assn.list pRE x.rectEMask,
      Assn.list pPorts x.portsMask,
      Assn.list pEdgeU (eU.take e ++ List.replicate (x.G.m - e) 0),
      Assn.list pEdgeV (eV.take e ++ List.replicate (x.G.m - e) 0),
      Assn.free pVout x.G.n, Assn.free pEout x.G.m]⟩) with ⟨k0, u0, v0⟩
  · have he : e < x.G.m := by wr_omega
    have huGet : x.cylEnc[x.s1 + 2 + e + e]'(by wr_omega) = eU[e]'(by wr_omega) := by
      have h1 := cylEnc_getElem_of_slice hS1Le hSlice (j := 2 + 2 * e) (by wr_omega)
      have h2 := (lcRunOut_graphEncode_get x.G he).1
      have h3 : eU[e]'(by wr_omega) = (x.G.edge ⟨e, he⟩).1 := by simp [eU, graphEdgeU]
      have hidx : x.s1 + 2 + e + e = x.s1 + (2 + 2 * e) := by wr_omega
      simp only [hidx]
      exact h1.trans (h2.trans h3.symm)
    have hvGet : x.cylEnc[x.s1 + e + e + 3]'(by wr_omega) = eV[e]'(by wr_omega) := by
      have h1 := cylEnc_getElem_of_slice hS1Le hSlice (j := 3 + 2 * e) (by wr_omega)
      have h2 := (lcRunOut_graphEncode_get x.G he).2
      have h3 : eV[e]'(by wr_omega) = (x.G.edge ⟨e, he⟩).2 := by simp [eV, graphEdgeV]
      have hidx : x.s1 + e + e + 3 = x.s1 + (3 + 2 * e) := by wr_omega
      simp only [hidx]
      exact h1.trans (h2.trans h3.symm)
    sep_step; obtain rfl : k = x.s1 + 2 + e + e := hk
    sep_step
    sep_step
    sep_step
    sep_step
    · rw [hu, huGet]
      simpa only [heUL] using take_rep_set_edge eU (i := e) (by wr_omega)
    · rw [hv, hvGet]
      simpa only [heVL] using take_rep_set_edge eV (i := e) (by wr_omega)
  · rw [show eU.take x.G.m ++ List.replicate (x.G.m - x.G.m) 0 = eU by
        rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← heUL, List.take_length],
      show eV.take x.G.m ++ List.replicate (x.G.m - x.G.m) 0 = eV by
        rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← heVL, List.take_length]]
    sep_step; obtain rfl : pInV = pInnerV := Eq.symm (by rw [hpInnerV, hgetC 1 (by wr_omega), hc1])
    sep_step; obtain rfl : pInE = pInnerE := Eq.symm (by rw [hpInnerE, hgetC 2 (by wr_omega), hc2])
    sep_step; obtain rfl : pZ = pZ1 := Eq.symm (by rw [hpZ1, hgetR 1 (by wr_omega), hr1])
    sep_step; obtain rfl : pRV = pRectV := Eq.symm (by rw [hpRectV, hgetR 16 (by wr_omega), hr16])
    sep_step; obtain rfl : pRE = pRectE := Eq.symm (by rw [hpRectE, hgetR 17 (by wr_omega), hr17])
    sep_step from (⟨x.G, x.innerVMask, x.z1Mask, x.rectVMask, x.portsMask,
      x.innerEMask, x.rectEMask⟩ : OutMasksInput)
    sep_run

end MinorDecomp
