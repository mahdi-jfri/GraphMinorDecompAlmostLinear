/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandAux
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoGlueCrop
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Surface-Cell & Descriptor Builders (`BandAlgoPlanarRunRefBandCells`)

Three small, verified linear-time procedures assembling the 11 surface-cell/chord tables and
28-word descriptor of `lpRunRefBandTabs`:
1. `lpRunRefBandConcatCsr`: concatenates two CSR tables `(pAF, pAO)` and `(pRF, pRO)` into
   `(qF, qO)`, shifting the second offset array by `aLen` via `lpRunRefBandAddOff`.
2. `lpRunRefBandSurfMeta`: builds `surfFA`, `surfFace` (`= surfFA`), `surfFB`, `surfNp`, and
   the remapped 10-word chord table `surfCh` via `lcMapSliceOff`, `layerCopyOff`, and
   `lpRunRefBandRemapChords`.
3. `lpRunRefBandWriteDesc`: writes the 28-word `lpRunRefBandDesc` at `pDesc` from `pSkelMeta`
   (8 words), `pPasteMeta` (10 words), the cell-table base `hpCells`, and the cell counts/lengths.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lpRunRefBandConcatCsr`: concatenate two CSR tables -/

@[expose] public section

/-- Concatenate CSR arrays `(pAF, pAO)` (`nA` items, `aLen` flat words) and `(pRF, pRO)` (`nR`
items, `rLen` flat words) into `(qF, qO)`. -/
wram_def lpRunRefBandConcatCsr (copyOffP addOffP : ℕ)
    (nA, pAF, pAO, aLen, nR, pRF, pRO, rLen, qF, qO) {
  u := copyOffP(pAF, 0, qF, 0, aLen)
  u := copyOffP(pRF, 0, qF, aLen, rLen)
  u := copyOffP(pAO, 0, qO, 0, nA)
  u := addOffP(pRO, 0, nR + 1, aLen, qO, nA)
  return 0
}

/-- Specification of `lpRunRefBandConcatCsr`. -/
def lpRunRefBandConcatCsrSpec (w : ℕ) : Spec (List (List ℕ) × List (List ℕ)) where
  pre := fun (A, B) args =>
    let nA := A.length; let nR := B.length
    let aLen := A.flatten.length; let rLen := B.flatten.length
    ⨆ (pAF : ℕ) (pAO : ℕ) (pRF : ℕ) (pRO : ℕ) (qF : ℕ) (qO : ℕ),
      ⌜args = [nA, pAF, pAO, aLen, nR, pRF, pRO, rLen, qF, qO] ∧
        pAF + aLen < 2 ^ w ∧ pAO + nA + 1 < 2 ^ w ∧
        pRF + rLen < 2 ^ w ∧ pRO + nR + 1 < 2 ^ w ∧
        qF + aLen + rLen < 2 ^ w ∧ qO + nA + nR + 1 < 2 ^ w ∧
        aLen + rLen < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pAF A.flatten * Assn.list pAO (csrListOffs A) *
      Assn.list pRF B.flatten * Assn.list pRO (csrListOffs B) *
      Assn.free qF (aLen + rLen) * Assn.free qO (nA + nR + 1)
  post := fun (A, B) args ret =>
    let nA := A.length; let nR := B.length
    let aLen := A.flatten.length; let rLen := B.flatten.length
    ⨆ (pAF : ℕ) (pAO : ℕ) (pRF : ℕ) (pRO : ℕ) (qF : ℕ) (qO : ℕ),
      ⌜args = [nA, pAF, pAO, aLen, nR, pRF, pRO, rLen, qF, qO] ∧ ret = 0⌝ *
      Assn.list pAF A.flatten * Assn.list pAO (csrListOffs A) *
      Assn.list pRF B.flatten * Assn.list pRO (csrListOffs B) *
      Assn.list qF (A ++ B).flatten * Assn.list qO (csrListOffs (A ++ B))

/-- Cost of `lpRunRefBandConcatCsr`: linear in flattened lengths and item counts. -/
def lpRunRefBandConcatCsrCost (A B : List (List ℕ)) : ℕ :=
  60 * (A.flatten.length + B.flatten.length + A.length + B.length) + 200

end

private lemma csrListOffs_getD_le (B : List (List ℕ)) (i : ℕ) (hi : i < B.length + 1) :
    (csrListOffs B).getD i 0 ≤ B.flatten.length := by
  rw [List.getD_eq_getElem _ _ (by simp [csrListOffs]; wr_omega)]
  simp only [csrListOffs, List.getElem_ofFn]
  have hsub := List.take_append_drop i B
  have hlen : (B.take i).flatten.length + (B.drop i).flatten.length = B.flatten.length := by
    rw [← List.length_append, ← List.flatten_append, hsub]
  wr_omega

private lemma cells_copy_pair (L1 L2 : List ℕ) :
    ((List.replicate (L1.length + L2.length) 0).take 0 ++ (L1.drop 0).take L1.length ++
      (List.replicate (L1.length + L2.length) 0).drop (0 + L1.length)).take L1.length ++
      (L2.drop 0).take L2.length ++
    ((List.replicate (L1.length + L2.length) 0).take 0 ++ (L1.drop 0).take L1.length ++
      (List.replicate (L1.length + L2.length) 0).drop (0 + L1.length)).drop (L1.length + L2.length) =
    L1 ++ L2 := by
  simp only [List.take_zero, List.nil_append, List.drop_zero, List.take_length, Nat.zero_add,
    List.drop_replicate, Nat.add_sub_cancel_left]
  have hdrop : (L1 ++ List.replicate L2.length 0).drop (L1.length + L2.length) = [] := by
    rw [List.drop_eq_nil_iff, List.length_append, List.length_replicate]
  rw [List.take_left, hdrop, List.append_nil]

public theorem lpRunRefBandConcatCsr_meets {w : ℕ} {p : Program} {fn copyOffP addOffP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandConcatCsr copyOffP addOffP))
    (hCopy : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hAdd : Meets w p addOffP ((lpRunRefBandAddOffSpec w).withCost fun x _ => lpRunRefBandAddOffCost x.len)) :
    Meets w p fn ((lpRunRefBandConcatCsrSpec w).withCost fun x _ => lpRunRefBandConcatCsrCost x.1 x.2) := by
  sep_enter ⟨A, B⟩ with hpAF hpAO hpRF hpRO hqF hqO har hw
  dsimp only [lpRunRefBandConcatCsrCost] at *
  wr_set nA := A.length; wr_set nR := B.length
  wr_set aLen := A.flatten.length; wr_set rLen := B.flatten.length
  have hAOL : (csrListOffs A).length = nA + 1 := by simp [csrListOffs, nA]
  have hBOL : (csrListOffs B).length = nR + 1 := by simp [csrListOffs, nR]
  sep_apply (show Assn.free qF (aLen + rLen) = Assn.list qF (List.replicate (aLen + rLen) 0) from rfl)
  sep_step from (A.flatten, 0, aLen, List.replicate (aLen + rLen) 0, 0)
  sep_step from (B.flatten, 0, rLen,
      (List.replicate (aLen + rLen) 0).take 0 ++ (A.flatten.drop 0).take aLen ++
        (List.replicate (aLen + rLen) 0).drop (0 + aLen), aLen)
  rw [cells_copy_pair A.flatten B.flatten, ← List.flatten_append]
  sep_apply (show Assn.free qO (nA + nR + 1) = Assn.list qO (List.replicate (nA + nR + 1) 0) from rfl)
  sep_step from (csrListOffs A, 0, nA, List.replicate (nA + nR + 1) 0, 0)
  have hmidO : (List.replicate (nA + nR + 1) 0).take 0 ++ ((csrListOffs A).drop 0).take nA ++
      (List.replicate (nA + nR + 1) 0).drop (0 + nA) =
      (csrListOffs A).take nA ++ List.replicate (nR + 1) 0 := by
    simp only [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate]
    congr 2; wr_omega
  rw [hmidO]
  have htkL : ((csrListOffs A).take nA).length = nA := by rw [List.length_take, hAOL]; wr_omega
  have haddBd : ∀ i < nR + 1, aLen + (csrListOffs B).getD (0 + i) 0 < 2 ^ w := by
    intro i hi
    have hle := csrListOffs_getD_le B i hi
    rw [Nat.zero_add]; wr_omega
  sep_step from (⟨csrListOffs B, 0, nR + 1, aLen,
    (csrListOffs A).take nA ++ List.replicate (nR + 1) 0, nA⟩ : LpRunRefBandAddOffInput)
  have hfinO : ((csrListOffs A).take nA ++ List.replicate (nR + 1) 0).take nA ++
      (((csrListOffs B).drop 0).take (nR + 1)).map (aLen + ·) ++
      ((csrListOffs A).take nA ++ List.replicate (nR + 1) 0).drop (nA + (nR + 1)) =
      csrListOffs (A ++ B) := by
    rw [lpRunRefBand_csrListOffs_append A B]
    have h1 : ((csrListOffs A).take nA ++ List.replicate (nR + 1) 0).take nA =
        (csrListOffs A).take nA := by
      rw [List.take_append_of_le_length (by wr_omega), List.take_take, Nat.min_self]
    have h2 : ((csrListOffs B).drop 0).take (nR + 1) = csrListOffs B := by
      rw [List.drop_zero, ← hBOL, List.take_length]
    have h3 : ((csrListOffs A).take nA ++ List.replicate (nR + 1) 0).drop (nA + (nR + 1)) = [] := by
      rw [List.drop_eq_nil_iff, List.length_append, htkL, List.length_replicate]
    rw [h1, h2, h3, List.append_nil]
  rw [hfinO]
  dsimp only [lpRunRefBandAddOffCost]
  sep_run

/-! ## 2. `lpRunRefBandSurfMeta`: faces, terminal counts, and 10-word chord table -/

@[expose] public section

/-- Build `surfFA`, `surfFace` (`= surfFA`), `surfFB`, `surfNp`, and `surfCh` for `nA + nR`
surface cells. -/
wram_def lpRunRefBandSurfMeta (copyOffP mapSliceP remapChordsP : ℕ)
    (nA, nR, pFAA, pFBA, pChA, pMapA, pFAR, pFBR, pChR, pMapR,
      pOutNp, pRectNp, pSurfFace, pSurfNp, pSurfFA, pSurfFB, pSurfCh) {
  u := mapSliceP(pFAA, 0, nA, pMapA, pSurfFA, 0)
  u := mapSliceP(pFAR, 0, nR, pMapR, pSurfFA, nA)
  u := copyOffP(pSurfFA, 0, pSurfFace, 0, nA + nR)
  u := mapSliceP(pFBA, 0, nA, pMapA, pSurfFB, 0)
  u := mapSliceP(pFBR, 0, nR, pMapR, pSurfFB, nA)
  u := copyOffP(pOutNp, 0, pSurfNp, 0, nA)
  u := copyOffP(pRectNp, 0, pSurfNp, nA, nR)
  u := remapChordsP(pChA, nA, pMapA, pSurfCh, 0)
  u := remapChordsP(pChR, nR, pMapR, pSurfCh, nA)
  return 0
}

/-- Input of `lpRunRefBandSurfMeta`. -/
structure LpRunRefBandSurfMetaInput where
  fAA : List ℕ
  fBA : List ℕ
  chA : List ℕ
  mapA : List ℕ
  fAR : List ℕ
  fBR : List ℕ
  chR : List ℕ
  mapR : List ℕ
  npA : List ℕ
  npR : List ℕ

/-- Specification of `lpRunRefBandSurfMeta`. -/
def lpRunRefBandSurfMetaSpec (w : ℕ) : Spec LpRunRefBandSurfMetaInput where
  pre := fun x args =>
    let nA := x.fAA.length; let nR := x.fAR.length
    ⨆ (pFAA : ℕ) (pFBA : ℕ) (pChA : ℕ) (pMapA : ℕ)
      (pFAR : ℕ) (pFBR : ℕ) (pChR : ℕ) (pMapR : ℕ)
      (pOutNp : ℕ) (pRectNp : ℕ)
      (pSurfFace : ℕ) (pSurfNp : ℕ) (pSurfFA : ℕ) (pSurfFB : ℕ) (pSurfCh : ℕ),
      ⌜args = [nA, nR, pFAA, pFBA, pChA, pMapA, pFAR, pFBR, pChR, pMapR,
          pOutNp, pRectNp, pSurfFace, pSurfNp, pSurfFA, pSurfFB, pSurfCh] ∧
        x.fBA.length = nA ∧ x.npA.length = nA ∧ 10 * nA ≤ x.chA.length ∧
        x.fBR.length = nR ∧ x.npR.length = nR ∧ 10 * nR ≤ x.chR.length ∧
        (∀ z ∈ x.fAA, z < x.mapA.length) ∧ (∀ z ∈ x.fBA, z < x.mapA.length) ∧
        (∀ z ∈ x.fAR, z < x.mapR.length) ∧ (∀ z ∈ x.fBR, z < x.mapR.length) ∧
        (∀ k < nA, ∀ z ∈ (x.chA.drop (10 * k + 4)).take 6, z < x.mapA.length) ∧
        (∀ k < nR, ∀ z ∈ (x.chR.drop (10 * k + 4)).take 6, z < x.mapR.length) ∧
        pFAA + nA < 2 ^ w ∧ pFBA + nA < 2 ^ w ∧ pChA + x.chA.length < 2 ^ w ∧
        pMapA + x.mapA.length < 2 ^ w ∧
        pFAR + nR < 2 ^ w ∧ pFBR + nR < 2 ^ w ∧ pChR + x.chR.length < 2 ^ w ∧
        pMapR + x.mapR.length < 2 ^ w ∧
        pOutNp + nA < 2 ^ w ∧ pRectNp + nR < 2 ^ w ∧
        pSurfFace + (nA + nR) < 2 ^ w ∧ pSurfNp + (nA + nR) < 2 ^ w ∧
        pSurfFA + (nA + nR) < 2 ^ w ∧ pSurfFB + (nA + nR) < 2 ^ w ∧
        pSurfCh + 10 * (nA + nR) < 2 ^ w ∧ 10 * (nA + nR) + 10 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFAA x.fAA * Assn.list pFBA x.fBA *
      Assn.list pChA x.chA * Assn.list pMapA x.mapA *
      Assn.list pFAR x.fAR * Assn.list pFBR x.fBR *
      Assn.list pChR x.chR * Assn.list pMapR x.mapR *
      Assn.list pOutNp x.npA * Assn.list pRectNp x.npR *
      Assn.free pSurfFace (nA + nR) * Assn.free pSurfNp (nA + nR) *
      Assn.free pSurfFA (nA + nR) * Assn.free pSurfFB (nA + nR) *
      Assn.free pSurfCh (10 * (nA + nR))
  post := fun x args ret =>
    let nA := x.fAA.length; let nR := x.fAR.length
    let sFA := x.fAA.map (x.mapA.getD · 0) ++ x.fAR.map (x.mapR.getD · 0)
    let sFB := x.fBA.map (x.mapA.getD · 0) ++ x.fBR.map (x.mapR.getD · 0)
    let sCh := lpRunRefBandRemapTab x.mapA x.chA nA ++ lpRunRefBandRemapTab x.mapR x.chR nR
    ⨆ (pFAA : ℕ) (pFBA : ℕ) (pChA : ℕ) (pMapA : ℕ)
      (pFAR : ℕ) (pFBR : ℕ) (pChR : ℕ) (pMapR : ℕ)
      (pOutNp : ℕ) (pRectNp : ℕ)
      (pSurfFace : ℕ) (pSurfNp : ℕ) (pSurfFA : ℕ) (pSurfFB : ℕ) (pSurfCh : ℕ),
      ⌜args = [nA, nR, pFAA, pFBA, pChA, pMapA, pFAR, pFBR, pChR, pMapR,
          pOutNp, pRectNp, pSurfFace, pSurfNp, pSurfFA, pSurfFB, pSurfCh] ∧ ret = 0⌝ *
      Assn.list pFAA x.fAA * Assn.list pFBA x.fBA *
      Assn.list pChA x.chA * Assn.list pMapA x.mapA *
      Assn.list pFAR x.fAR * Assn.list pFBR x.fBR *
      Assn.list pChR x.chR * Assn.list pMapR x.mapR *
      Assn.list pOutNp x.npA * Assn.list pRectNp x.npR *
      Assn.list pSurfFace sFA * Assn.list pSurfNp (x.npA ++ x.npR) *
      Assn.list pSurfFA sFA * Assn.list pSurfFB sFB *
      Assn.list pSurfCh sCh

/-- Cost of `lpRunRefBandSurfMeta`: linear in `nA + nR`. -/
def lpRunRefBandSurfMetaCost (nA nR : ℕ) : ℕ := 950 * (nA + nR) + 600

end

private lemma cells_map_pair (A B T1 T2 : List ℕ) :
    ((List.replicate (A.length + B.length) 0).take 0 ++ ((A.drop 0).take A.length).map (T1.getD · 0) ++
      (List.replicate (A.length + B.length) 0).drop (0 + A.length)).take A.length ++
      ((B.drop 0).take B.length).map (T2.getD · 0) ++
    ((List.replicate (A.length + B.length) 0).take 0 ++ ((A.drop 0).take A.length).map (T1.getD · 0) ++
      (List.replicate (A.length + B.length) 0).drop (0 + A.length)).drop (A.length + B.length) =
    A.map (T1.getD · 0) ++ B.map (T2.getD · 0) := by
  simp only [List.take_zero, List.nil_append, List.drop_zero, List.take_length, Nat.zero_add,
    List.drop_replicate, Nat.add_sub_cancel_left]
  have h1 : (A.map (T1.getD · 0) ++ List.replicate B.length 0).take A.length = A.map (T1.getD · 0) := by
    conv_lhs => rw [show A.length = (A.map (T1.getD · 0)).length by simp]
    exact List.take_left
  have h2 : (A.map (T1.getD · 0) ++ List.replicate B.length 0).drop (A.length + B.length) = [] := by
    rw [List.drop_eq_nil_iff, List.length_append, List.length_map, List.length_replicate]
  rw [h1, h2, List.append_nil]

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandSurfMeta_meets {w : ℕ} {p : Program}
    {fn copyOffP mapSliceP remapChordsP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandSurfMeta copyOffP mapSliceP remapChordsP))
    (hCopy : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hMap : Meets w p mapSliceP ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20))
    (hCh : Meets w p remapChordsP ((lpRunRefBandRemapChordsSpec w).withCost fun x _ =>
      lpRunRefBandRemapChordsCost x.nc)) :
    Meets w p fn ((lpRunRefBandSurfMetaSpec w).withCost fun x _ =>
      lpRunRefBandSurfMetaCost x.fAA.length x.fAR.length) := by
  sep_enter x with hfBA hnpA hchA hfBR hnpR hchR hbdAA hbdBA hbdAR hbdBR hbdChA hbdChR
    hpFAA hpFBA hpChA hpMapA hpFAR hpFBR hpChR hpMapR hpONp hpRNp hpSF hpSNp hpSFA hpSFB hpSCh h10w hw
  rcases x with ⟨fAA, fBA, chA, mapA, fAR, fBR, chR, mapR, npA, npR⟩
  dsimp only [lpRunRefBandSurfMetaCost] at *
  wr_set nA := fAA.length; wr_set nR := fAR.length
  wr_set sFA := fAA.map (mapA.getD · 0) ++ fAR.map (mapR.getD · 0)
  wr_set sFB := fBA.map (mapA.getD · 0) ++ fBR.map (mapR.getD · 0)
  have hsFAL : sFA.length = nA + nR := by simp [sFA, nA, nR]
  have hbdAA' : ∀ v ∈ (fAA.drop 0).take nA, v < mapA.length := by
    rw [List.drop_zero, List.take_length]; exact hbdAA
  have hbdAR' : ∀ v ∈ (fAR.drop 0).take nR, v < mapR.length := by
    rw [List.drop_zero, List.take_length]; exact hbdAR
  have hbdBA' : ∀ v ∈ (fBA.drop 0).take nA, v < mapA.length := by
    rw [List.drop_zero, ← hfBA, List.take_length]; exact hbdBA
  have hbdBR' : ∀ v ∈ (fBR.drop 0).take nR, v < mapR.length := by
    rw [List.drop_zero, ← hfBR, List.take_length]; exact hbdBR
  -- 1. `surfFA`
  sep_apply (show Assn.free pSurfFA (nA + nR) = Assn.list pSurfFA (List.replicate (nA + nR) 0) from rfl)
  sep_step from (⟨fAA, 0, nA, mapA, List.replicate (nA + nR) 0, 0⟩ : MapSliceOffInput)
  sep_step from (⟨fAR, 0, nR, mapR,
      (List.replicate (nA + nR) 0).take 0 ++ ((fAA.drop 0).take nA).map (mapA.getD · 0) ++
        (List.replicate (nA + nR) 0).drop (0 + nA), nA⟩ : MapSliceOffInput)
  rw [cells_map_pair fAA fAR mapA mapR]
  -- 2. `surfFace = surfFA`
  sep_apply (show Assn.free pSurfFace (nA + nR) = Assn.list pSurfFace (List.replicate (nA + nR) 0) from rfl)
  sep_step from (sFA, 0, nA + nR, List.replicate (nA + nR) 0, 0)
  have hfaceEq : (List.replicate (nA + nR) 0).take 0 ++ (sFA.drop 0).take (nA + nR) ++
      (List.replicate (nA + nR) 0).drop (0 + (nA + nR)) = sFA := by
    rw [← hsFAL]; simp
  rw [hfaceEq]
  -- 3. `surfFB`
  sep_apply (show Assn.free pSurfFB (nA + nR) = Assn.list pSurfFB (List.replicate (nA + nR) 0) from rfl)
  sep_step from (⟨fBA, 0, nA, mapA, List.replicate (nA + nR) 0, 0⟩ : MapSliceOffInput)
  sep_step from (⟨fBR, 0, nR, mapR,
      (List.replicate (nA + nR) 0).take 0 ++ ((fBA.drop 0).take nA).map (mapA.getD · 0) ++
        (List.replicate (nA + nR) 0).drop (0 + nA), nA⟩ : MapSliceOffInput)
  have hsFB_eq : ((List.replicate (nA + nR) 0).take 0 ++ ((fBA.drop 0).take nA).map (mapA.getD · 0) ++
      (List.replicate (nA + nR) 0).drop (0 + nA)).take nA ++ ((fBR.drop 0).take nR).map (mapR.getD · 0) ++
      ((List.replicate (nA + nR) 0).take 0 ++ ((fBA.drop 0).take nA).map (mapA.getD · 0) ++
        (List.replicate (nA + nR) 0).drop (0 + nA)).drop (nA + nR) = sFB := by
    have h := cells_map_pair fBA fBR mapA mapR
    simpa [hfBA, hfBR, sFB] using h
  rw [hsFB_eq]
  -- 4. `surfNp`
  sep_apply (show Assn.free pSurfNp (nA + nR) = Assn.list pSurfNp (List.replicate (nA + nR) 0) from rfl)
  sep_step from (npA, 0, nA, List.replicate (nA + nR) 0, 0)
  sep_step from (npR, 0, nR,
      (List.replicate (nA + nR) 0).take 0 ++ (npA.drop 0).take nA ++
        (List.replicate (nA + nR) 0).drop (0 + nA), nA)
  have hsNp_eq : ((List.replicate (nA + nR) 0).take 0 ++ (npA.drop 0).take nA ++
      (List.replicate (nA + nR) 0).drop (0 + nA)).take nA ++ (npR.drop 0).take nR ++
      ((List.replicate (nA + nR) 0).take 0 ++ (npA.drop 0).take nA ++
        (List.replicate (nA + nR) 0).drop (0 + nA)).drop (nA + nR) = npA ++ npR := by
    have h := cells_copy_pair npA npR
    simpa [hnpA, hnpR] using h
  rw [hsNp_eq]
  -- 5. `surfCh`
  sep_apply (show Assn.free pSurfCh (10 * (nA + nR)) =
      Assn.list pSurfCh ([] ++ List.replicate (10 * (nA + nR)) 0) by simp [Assn.free])
  sep_step from (⟨chA, nA, mapA, [], 0, 10 * (nA + nR)⟩ : LpRunRefBandRemapChordsInput)
  rw [show 10 * (nA + nR) - 10 * nA = 10 * nR by wr_omega]
  have hchAL' : (lpRunRefBandRemapTab mapA chA nA).length = 10 * nA :=
    lpRunRefBandRemapTab_length hchA
  sep_step from (⟨chR, nR, mapR, lpRunRefBandRemapTab mapA chA nA, nA, 10 * nR⟩ :
    LpRunRefBandRemapChordsInput)
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  dsimp only [lpRunRefBandRemapChordsCost]
  sep_run

/-! ## 3. `lpRunRefBandWriteDesc`: write the 28-word `lpRunRefBandDesc` -/

@[expose] public section

/-- Write the 28-word Stage (c) descriptor at `pDesc` from `pSkelMeta` (8 words), `pPasteMeta`
(10 words), the cell-table pointers, and total cell/flatten lengths. -/
wram_def lpRunRefBandWriteDesc
    (pDesc, pSkelMeta, pPasteMeta, nS, pLen, vLen, eLen, hpCells) {
  r0 := mem[pPasteMeta + 0]; mem[pDesc + 0] := r0
  r1 := mem[pPasteMeta + 1]; mem[pDesc + 1] := r1
  r2 := mem[pPasteMeta + 2]; mem[pDesc + 2] := r2
  r3 := mem[pPasteMeta + 3]; mem[pDesc + 3] := r3
  c0 := hpCells
  c1 := c0 + nS
  c2 := c1 + nS
  c3 := c2 + pLen
  c4 := c3 + nS + 1
  c5 := c4 + vLen
  c6 := c5 + nS + 1
  c7 := c6 + eLen
  c8 := c7 + nS + 1
  c9 := c8 + nS
  c10 := c9 + nS
  mem[pDesc + 4] := c0; mem[pDesc + 5] := c1; mem[pDesc + 6] := c2; mem[pDesc + 7] := c3
  mem[pDesc + 8] := c4; mem[pDesc + 9] := c5; mem[pDesc + 10] := c6; mem[pDesc + 11] := c7
  mem[pDesc + 12] := c8; mem[pDesc + 13] := c9; mem[pDesc + 14] := c10
  g1 := mem[pSkelMeta + 4]; mem[pDesc + 15] := g1
  g2 := mem[pSkelMeta + 5]; mem[pDesc + 16] := g2
  r4 := mem[pPasteMeta + 4]; mem[pDesc + 17] := r4
  r5 := mem[pPasteMeta + 5]; mem[pDesc + 18] := r5
  r6 := mem[pPasteMeta + 6]; mem[pDesc + 19] := r6
  r7 := mem[pPasteMeta + 7]; mem[pDesc + 20] := r7
  mem[pDesc + 21] := nS
  mem[pDesc + 22] := pLen
  mem[pDesc + 23] := vLen
  mem[pDesc + 24] := eLen
  lg1 := mem[pSkelMeta + 1]; mem[pDesc + 25] := lg1
  lg2 := mem[pSkelMeta + 2]; mem[pDesc + 26] := lg2
  sh := mem[pSkelMeta + 0]; mem[pDesc + 27] := sh
  return 0
}

/-- Specification of `lpRunRefBandWriteDesc`. -/
def lpRunRefBandWriteDescSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (sM, pM, nS, pLen, vLen, eLen, hpCells) args =>
    ⨆ (pDesc : ℕ) (pSkelMeta : ℕ) (pPasteMeta : ℕ),
      ⌜args = [pDesc, pSkelMeta, pPasteMeta, nS, pLen, vLen, eLen, hpCells] ∧
        sM.length = 8 ∧ pM.length = 10 ∧
        pDesc + 28 < 2 ^ w ∧ pSkelMeta + 8 < 2 ^ w ∧ pPasteMeta + 10 < 2 ^ w ∧
        hpCells + 16 * nS + 3 + pLen + vLen + eLen < 2 ^ w ∧ 28 < 2 ^ w⌝ *
      Assn.list pSkelMeta sM * Assn.list pPasteMeta pM * Assn.free pDesc 28
  post := fun (sM, pM, nS, pLen, vLen, eLen, hpCells) args ret =>
    let c0 := hpCells
    let c1 := c0 + nS
    let c2 := c1 + nS
    let c3 := c2 + pLen
    let c4 := c3 + nS + 1
    let c5 := c4 + vLen
    let c6 := c5 + nS + 1
    let c7 := c6 + eLen
    let c8 := c7 + nS + 1
    let c9 := c8 + nS
    let c10 := c9 + nS
    ⨆ (pDesc : ℕ) (pSkelMeta : ℕ) (pPasteMeta : ℕ),
      ⌜args = [pDesc, pSkelMeta, pPasteMeta, nS, pLen, vLen, eLen, hpCells] ∧ ret = 0⌝ *
      Assn.list pSkelMeta sM * Assn.list pPasteMeta pM *
      Assn.list pDesc [pM.getD 0 0, pM.getD 1 0, pM.getD 2 0, pM.getD 3 0,
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
        sM.getD 4 0, sM.getD 5 0,
        pM.getD 4 0, pM.getD 5 0, pM.getD 6 0, pM.getD 7 0,
        nS, pLen, vLen, eLen,
        sM.getD 1 0, sM.getD 2 0, sM.getD 0 0]

/-- Cost of `lpRunRefBandWriteDesc`: constant `400`. -/
def lpRunRefBandWriteDescCost : ℕ := 400

end

private lemma writeDesc_split28 (p : ℕ) :
    Assn.free p 28 =
      Assn.list p [0, 0, 0, 0] * Assn.list (p + 4) [0, 0, 0, 0] *
      Assn.list (p + 8) [0, 0, 0, 0] * Assn.list (p + 12) [0, 0, 0, 0] *
      Assn.list (p + 16) [0, 0, 0, 0] * Assn.list (p + 20) [0, 0, 0, 0] *
      Assn.list (p + 24) [0, 0, 0, 0] := by
  have h4 : ∀ a, Assn.free a 4 = Assn.list a [0, 0, 0, 0] := fun _ => rfl
  rw [← h4, ← h4, ← h4, ← h4, ← h4, ← h4, ← h4]
  simp only [← Assn.free_add']

private lemma writeDesc_join28 (p : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 : ℕ) :
    Assn.list p [a0, a1, a2, a3] * Assn.list (p + 4) [a4, a5, a6, a7] *
      Assn.list (p + 8) [a8, a9, a10, a11] * Assn.list (p + 12) [a12, a13, a14, a15] *
      Assn.list (p + 16) [a16, a17, a18, a19] * Assn.list (p + 20) [a20, a21, a22, a23] *
      Assn.list (p + 24) [a24, a25, a26, a27] =
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27] := by
  have hj : ∀ a (L1 L2 : List ℕ), Assn.list a L1 * Assn.list (a + L1.length) L2 = Assn.list a (L1 ++ L2) :=
    fun a L1 L2 => (Assn.list_append a L1 L2).symm
  rw [show p + 4 = p + [a0, a1, a2, a3].length from rfl, hj]
  rw [show p + 8 = p + ([a0, a1, a2, a3] ++ [a4, a5, a6, a7]).length from rfl, hj]
  rw [show p + 12 = p + ([a0, a1, a2, a3] ++ [a4, a5, a6, a7] ++ [a8, a9, a10, a11]).length from rfl, hj]
  rw [show p + 16 = p + ([a0, a1, a2, a3] ++ [a4, a5, a6, a7] ++ [a8, a9, a10, a11] ++ [a12, a13, a14, a15]).length from rfl, hj]
  rw [show p + 20 = p + ([a0, a1, a2, a3] ++ [a4, a5, a6, a7] ++ [a8, a9, a10, a11] ++ [a12, a13, a14, a15] ++ [a16, a17, a18, a19]).length from rfl, hj]
  rw [show p + 24 = p + ([a0, a1, a2, a3] ++ [a4, a5, a6, a7] ++ [a8, a9, a10, a11] ++ [a12, a13, a14, a15] ++ [a16, a17, a18, a19] ++ [a20, a21, a22, a23]).length from rfl, hj]
  rfl

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandWriteDesc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunRefBandWriteDesc) :
    Meets w p fn ((lpRunRefBandWriteDescSpec w).withCost fun _ _ => lpRunRefBandWriteDescCost) := by
  sep_enter ⟨sM, pM, nS, pLen, vLen, eLen, hpCells⟩ with hsL hpL hpD hpS hpP hhp hw28
  dsimp only [lpRunRefBandWriteDescCost] at *
  have hsG : ∀ i (hi : i < 8), sM[i]'(by wr_omega) = sM.getD i 0 :=
    fun i hi => (List.getD_eq_getElem sM 0 (by wr_omega)).symm
  have hpG : ∀ i (hi : i < 10), pM[i]'(by wr_omega) = pM.getD i 0 :=
    fun i hi => (List.getD_eq_getElem pM 0 (by wr_omega)).symm
  sep_apply (writeDesc_split28 pDesc)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_apply (writeDesc_join28 pDesc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  simp only [hpG 0 (by wr_omega), hpG 1 (by wr_omega), hpG 2 (by wr_omega), hpG 3 (by wr_omega),
    hpG 4 (by wr_omega), hpG 5 (by wr_omega), hpG 6 (by wr_omega), hpG 7 (by wr_omega),
    hsG 0 (by wr_omega), hsG 1 (by wr_omega), hsG 2 (by wr_omega), hsG 4 (by wr_omega), hsG 5 (by wr_omega),
    hc10, hc8, hc6, hc4, hc2]
  sep_run

end MinorDecomp
