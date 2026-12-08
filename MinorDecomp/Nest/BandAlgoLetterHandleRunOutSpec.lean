/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import MinorDecomp.Wram.FastArithHook

/-!
# Exact-Linear Stage (f) Specification for the Handle Letter Program (`BandAlgoLetterHandleRunOutSpec`)

Defines the exact-linear space/cost budgets and specification for Stage (f) (`lhRunOut`) of the
handle Lemma 10.7 program (`bandLetterHandleRun`):

- `lhRunOutExactSpace idx st`:
  `2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100`.
- `lhRunOutExactCost idx st`:
  `3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000`.
- `lhRunOutExactSpec w`: identical to `lhRunMainOutSpec w` with exact-linear footprint
  `lhRunOutExactSpace idx st` (matching `coremid`'s exact-linear Stage (f) contract in
  `BandAlgoLetterHandleRunOutFootprint` / `Lemma107ContractClose`).
- Lightweight `Assn.free` / `Assn.block` splitting and merging helpers reused across Stage (f).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Exact-Linear Space, Cost, and Specification for Stage (f) (`lhRunOut`) -/

/-- Exact-linear space budget of Stage (f) (`lhRunOut`), linear in `lhRunChildCylSpace`,
`hs.H.encode.length`, `idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lhRunOutExactSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let hs := letterHandleHostDet cr rc rfA rfR sp
  let out := letterHandleOutDet idx cr rc sp
  let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
  let cylSpace := lhRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
  2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100

/-- Exact-linear time budget of Stage (f) (`lhRunOut`), linear in `lhRunChildCylCost`,
`hs.H.encode.length`, `idx.cylEnc.length`, and `idx.n`. -/
noncomputable def lhRunOutExactCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
  let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let hs := letterHandleHostDet cr rc rfA rfR sp
  let out := letterHandleOutDet idx cr rc sp
  let sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
  let cylCost := lhRunChildCylCost idx.n idx.cylEnc.length sphLen idx.n
  3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000

/-- Exact-linear specification for Stage (f) (`lhRunOut`, calls 27–32):
reads the input, restriction, rect, sphere, and host tables, writes
`out = (letterHandleDet idx st).answerWords` at `outPtr` with `(outPtr, out.length)` at
`(hp, hp + 1)`, and returns `ret` with
`hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lhRunOutExactSpace idx st`. -/
noncomputable def lhRunOutExactSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunCropPtrs ×
      LhRunRectPtrs × LhRunRectPtrs × LhRunSpherePtrs × LhRunHostPtrs × ℕ) where
  pre := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp, ptHost, rem) args =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        Lemma107Pre wallBandStepD idx ∧ idx.ℓ = .handle ∧ lhRunStripPost idx st ∧
        LhRunSphChordOk idx st ∧
        ptIn.Fits idx w ∧ ptCrop.Fits idx w ∧
        pr0.Fits idx.S.graph (rc 0) w ∧ pr1.Fits idx.S.graph (rc 1) w ∧
        ptSp.Fits idx cr rc rfA rfR w ∧ ptHost.Fits hs w ∧
        hp + lhRunOutExactSpace idx st + rem < 2 ^ w⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      Assn.free hp (lhRunOutExactSpace idx st + rem)
  post := fun (idx, st, ptIn, ptCrop, pr0, pr1, ptSp, ptHost, rem) args ret =>
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let hs := letterHandleHostDet cr rc rfA rfR sp
    ⨆ (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
      ⌜args = [idx.p, idx.n, ptIn.cylPtr, ptIn.gapPtr, ptCrop.pDesc, pr0.pDesc, pr1.pDesc,
               ptSp.pDesc, ptHost.pDesc, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lhRunOutExactSpace idx st ∧
        out = (letterHandleDet idx st).answerWords⌝ *
      lhRunInputTabs idx ptIn *
      lhRunCropTabs idx ptCrop *
      lhRunRectTabs idx.S.graph (rc 0) pr0 *
      lhRunRectTabs idx.S.graph (rc 1) pr1 *
      lhRunSphereTabs idx cr rc rfA rfR ptSp *
      lhRunHostTabs hs ptHost *
      (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (ret - (outPtr + out.length)) *
      Assn.free ret rem * Assn.gc

end

/-! ## 2. Separation-Logic Helpers for Contiguous Scratch Blocks -/

public section

lemma lhRunOut_free_split_le (p a b : ℕ) (hab : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hrep : List.replicate b 0 = List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hab]
  rw [Assn.free, Assn.free, Assn.free, hrep, Assn.list_append, List.length_replicate]

lemma lhRunOut_free_add (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  rw [lhRunOut_free_split_le p a (a + b) (Nat.le_add_right a b), Nat.add_sub_cancel_left]

lemma lhRunOut_block_add (p a b : ℕ) :
    Assn.block p a * Assn.block (p + a) b ≤ Assn.block p (a + b) := by
  rw [← Assn.block_add]

lemma lhRunOut_free_le_block (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (List.length_replicate)

lemma lhRunOut_pointsTo_le_block (p v : ℕ) : (p ↦ v) ≤ Assn.block p 1 := by
  have h : (p ↦ v) = Assn.list p [v] := by simp
  rw [h]
  exact Assn.list_le_block rfl

lemma lhRunOut_free_le_gc (p n : ℕ) : Assn.free p n ≤ Assn.gc :=
  (lhRunOut_free_le_block p n).trans (Assn.noDebt_block p n)

lemma lhRunOut_list_split3 (p : ℕ) (xs : List ℕ) {off len : ℕ} (h : off + len ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take off) *
      Assn.list (p + off) ((xs.drop off).take len) *
      Assn.list (p + off + len) (xs.drop (off + len)) := by
  have hxs : xs = xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have h1 : (xs.take off).length = off := by simp; wr_omega
  have h2 : ((xs.drop off).take len).length = len := by simp; wr_omega
  conv_lhs => rw [hxs]
  rw [Assn.list_append, Assn.list_append, List.length_append, h1, h2, Nat.add_assoc]

lemma lhRunOut_auxTabs_le_block (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pDesc : ℕ)
    (hV : (lhOutD idx st).voutMask.length = idx.S.graph.n)
    (hE : (lhOutD idx st).eoutMask.length = idx.S.graph.m)
    (hC : (lhOutD idx st).cut.length = idx.n)
    (hJ : (lhOutD idx st).join.length = idx.n)
    (hS : (lhOutD idx st).sel.length = idx.n) :
    let n := idx.S.graph.n; let m := idx.S.graph.m
    let pVout := pDesc + 7
    let pEout := pVout + n
    let pCut := pEout + m
    let pJoin := pCut + idx.n
    let pSel := pJoin + idx.n
    let pOpen := pSel + idx.n
    let ptAux : LhRunOutAuxPtrs := ⟨pDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩
    lhRunOutAuxTabs idx st ptAux ≤
      Assn.block pDesc (7 + n + m + 3 * idx.n + (lhOutD idx st).opening.length) := by
  intro n m pVout pEout pCut pJoin pSel pOpen ptAux
  unfold lhRunOutAuxTabs
  dsimp only [ptAux]
  have hD : (lhRunOutAuxDesc idx st ⟨pDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩).length = 7 := rfl
  have hre :
      Assn.list pDesc (lhRunOutAuxDesc idx st ⟨pDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩) *
      Assn.list pOpen (lhOutD idx st).opening *
      Assn.list pVout (lhOutD idx st).voutMask *
      Assn.list pEout (lhOutD idx st).eoutMask *
      Assn.list pCut (lhOutD idx st).cut *
      Assn.list pJoin (lhOutD idx st).join *
      Assn.list pSel (lhOutD idx st).sel =
      Assn.list pDesc (lhRunOutAuxDesc idx st ⟨pDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩) *
      Assn.list pVout (lhOutD idx st).voutMask *
      Assn.list pEout (lhOutD idx st).eoutMask *
      Assn.list pCut (lhOutD idx st).cut *
      Assn.list pJoin (lhOutD idx st).join *
      Assn.list pSel (lhOutD idx st).sel *
      Assn.list pOpen (lhOutD idx st).opening := by ac_rfl
  change Assn.list pDesc (lhRunOutAuxDesc idx st ⟨pDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩) *
      Assn.list pOpen (lhOutD idx st).opening *
      Assn.list pVout (lhOutD idx st).voutMask *
      Assn.list pEout (lhOutD idx st).eoutMask *
      Assn.list pCut (lhOutD idx st).cut *
      Assn.list pJoin (lhOutD idx st).join *
      Assn.list pSel (lhOutD idx st).sel ≤ _
  rw [hre]
  calc _ ≤ Assn.block pDesc 7 * Assn.block pVout n * Assn.block pEout m *
            Assn.block pCut idx.n * Assn.block pJoin idx.n * Assn.block pSel idx.n *
            Assn.block pOpen (lhOutD idx st).opening.length := by
          refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.list_le_block hD) (Assn.list_le_block hV)) (Assn.list_le_block hE))
              (Assn.list_le_block hC)) (Assn.list_le_block hJ)) (Assn.list_le_block hS))
            (Assn.list_le_block rfl)
    _ ≤ Assn.block pDesc (7 + n + m + 3 * idx.n + (lhOutD idx st).opening.length) := by
          have h1 : Assn.block pDesc 7 * Assn.block (pDesc + 7) n ≤ Assn.block pDesc (7 + n) :=
            lhRunOut_block_add pDesc 7 n
          have h2 : Assn.block pDesc (7 + n) * Assn.block (pDesc + (7 + n)) m ≤
              Assn.block pDesc (7 + n + m) := lhRunOut_block_add pDesc (7 + n) m
          have h3 : Assn.block pDesc (7 + n + m) * Assn.block (pDesc + (7 + n + m)) idx.n ≤
              Assn.block pDesc (7 + n + m + idx.n) := lhRunOut_block_add pDesc (7 + n + m) idx.n
          have h4 : Assn.block pDesc (7 + n + m + idx.n) *
              Assn.block (pDesc + (7 + n + m + idx.n)) idx.n ≤
              Assn.block pDesc (7 + n + m + idx.n + idx.n) :=
            lhRunOut_block_add pDesc (7 + n + m + idx.n) idx.n
          have h5 : Assn.block pDesc (7 + n + m + idx.n + idx.n) *
              Assn.block (pDesc + (7 + n + m + idx.n + idx.n)) idx.n ≤
              Assn.block pDesc (7 + n + m + idx.n + idx.n + idx.n) :=
            lhRunOut_block_add pDesc (7 + n + m + idx.n + idx.n) idx.n
          have h6 : Assn.block pDesc (7 + n + m + idx.n + idx.n + idx.n) *
              Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n)) (lhOutD idx st).opening.length ≤
              Assn.block pDesc (7 + n + m + idx.n + idx.n + idx.n + (lhOutD idx st).opening.length) :=
            lhRunOut_block_add pDesc _ _
          have ha1 : pEout = pDesc + (7 + n) := by dsimp only [pEout, pVout]; wr_omega
          have ha2 : pCut = pDesc + (7 + n + m) := by dsimp only [pCut, pEout, pVout]; wr_omega
          have ha3 : pJoin = pDesc + (7 + n + m + idx.n) := by
            dsimp only [pJoin, pCut, pEout, pVout]; wr_omega
          have ha4 : pSel = pDesc + (7 + n + m + idx.n + idx.n) := by
            dsimp only [pSel, pJoin, pCut, pEout, pVout]; wr_omega
          have ha5 : pOpen = pDesc + (7 + n + m + idx.n + idx.n + idx.n) := by
            dsimp only [pOpen, pSel, pJoin, pCut, pEout, pVout]; wr_omega
          have ha6 : 7 + n + m + idx.n + idx.n + idx.n + (lhOutD idx st).opening.length =
              7 + n + m + 3 * idx.n + (lhOutD idx st).opening.length := by wr_omega
          rw [show pVout = pDesc + 7 from rfl, ha1, ha2, ha3, ha4, ha5]
          calc _ ≤ Assn.block pDesc (7 + n) * Assn.block (pDesc + (7 + n)) m *
                    Assn.block (pDesc + (7 + n + m)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n))
                      (lhOutD idx st).opening.length := by
                  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl) le_rfl)
                    le_rfl) le_rfl
            _ ≤ Assn.block pDesc (7 + n + m) *
                    Assn.block (pDesc + (7 + n + m)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n))
                      (lhOutD idx st).opening.length := by
                  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le h2 le_rfl) le_rfl) le_rfl) le_rfl
            _ ≤ Assn.block pDesc (7 + n + m + idx.n) *
                    Assn.block (pDesc + (7 + n + m + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n))
                      (lhOutD idx st).opening.length := by
                  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le h3 le_rfl) le_rfl) le_rfl
            _ ≤ Assn.block pDesc (7 + n + m + idx.n + idx.n) *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n)) idx.n *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n))
                      (lhOutD idx st).opening.length := by
                  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h4 le_rfl) le_rfl
            _ ≤ Assn.block pDesc (7 + n + m + idx.n + idx.n + idx.n) *
                    Assn.block (pDesc + (7 + n + m + idx.n + idx.n + idx.n))
                      (lhOutD idx st).opening.length :=
                  Assn.mul_le_mul_of_le h5 le_rfl
            _ ≤ Assn.block pDesc (7 + n + m + idx.n + idx.n + idx.n + (lhOutD idx st).opening.length) :=
                  h6
            _ = _ := by rw [ha6]

end

end MinorDecomp
