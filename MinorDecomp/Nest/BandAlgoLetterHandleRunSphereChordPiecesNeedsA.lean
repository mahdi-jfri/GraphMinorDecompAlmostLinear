/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeeds
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Structural, Boundary, Path, and Edge Fields of `LhRunChordPiecesNeeds`

Proves all non-budget, non-chord-ok fields of `LhRunChordPiecesNeeds w idx st` under the pure
hypotheses of `LhRunChordPiecesNeedsOfPre`:

- `lhRunChordPiecesNeeds_n_ge`: `10 ≤ idx.n`.
- `lhRunChordPiecesNeeds_hole_lt`: `(letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F`.
- `lhRunChordPiecesNeeds_parts`: the four boundary-partition inequalities `LhRunChordBanksParts`.
- `lhRunChordPiecesNeeds_corners`: all eight rectangle corners are `< idx.S.graph.n`.
- `lhRunChordPiecesNeeds_meta0`: `lhRunSphChordBanksMeta0` matches `lhRunChordMeta0 (lhSpD idx st)`.
- `lhRunChordPiecesNeeds_banks`: `lhRunSphChordBanksOutAssn` matches `lhRunChordBanksKeep`.
- `lhRunChordPiecesNeeds_lens`: lengths of `Xb`, `Yb`, `Λ`, `Ωc`, and bounds on `inG1..inG4`.
- `lhRunChordPiecesNeeds_rails`: `rails_S.length = 8 * idx.n` and `edges.length + 1 = verts.length`
  for the extra-level paths `3 * idx.n + 4` and `5 * idx.n - 5`.
- `lhRunChordPiecesNeeds_edges_len`: `(lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).length = 24`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Internal Helpers -/

private theorem lhNeeds_hole_lt {idx : Lemma107Idx} (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) :
    (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  rw [lhCr_hole_out hrun, (lhRfA_meta hrun).1]
  exact (letterHole (lhSetup hrun).ext.rc (lhSetup hrun).msA).2

private theorem lhNeeds_xb_len (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    ((lhSpD idx st).Xb φ).length = (lhRcD idx st φ).inX.length + 2 := by
  change ([(lhRcD idx st φ).x1] ++ (lhRcD idx st φ).inX ++ [(lhRcD idx st φ).xR]).length = _
  simp

private theorem lhNeeds_yb_len (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    ((lhSpD idx st).Yb φ).length = (lhRcD idx st φ).inY.length + 2 := by
  change ([(lhRcD idx st φ).yR] ++ (lhRcD idx st φ).inY ++ [(lhRcD idx st φ).y1]).length = _
  simp

/-! ## 2. Public Field Lemmas -/

/-- Field `n_ge` of `LhRunChordPiecesNeeds`: `10 ≤ idx.n`. -/
public theorem lhRunChordPiecesNeeds_n_ge
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    10 ≤ idx.n :=
  (lhRunSphereFacts_of idx hℓ hpre hst).hn10

/-- Field `hole_lt` of `LhRunChordPiecesNeeds`: the hole flag lies in `(lhRfA idx).M.F`. -/
public theorem lhRunChordPiecesNeeds_hole_lt
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F :=
  lhNeeds_hole_lt hℓ hpre hst

/-- Field `parts` of `LhRunChordPiecesNeeds`: the four boundaries split the rotated hole in order.
-/
public theorem lhRunChordPiecesNeeds_parts
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    LhRunChordBanksParts (lhRcD idx st 0) (lhRcD idx st 1)
      (letterHandleCropDet idx).ring.Ω_g := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  have hΩc : (letterHandleCropDet idx).ring.Ω_g.rotate
      ((letterHandleCropDet idx).ring.Ω_g.idxOf (lhRcD idx st 0).x1) = su.Ωc :=
    lhSpD_Ωc hrun
  have hXb0 : [(lhRcD idx st 0).x1] ++ (lhRcD idx st 0).inX ++ [(lhRcD idx st 0).xR] = su.Xb 0 :=
    lhSpD_Xb hrun 0
  have hXb1 : [(lhRcD idx st 1).x1] ++ (lhRcD idx st 1).inX ++ [(lhRcD idx st 1).xR] = su.Xb 1 :=
    lhSpD_Xb hrun 1
  have hYb0 : [(lhRcD idx st 0).yR] ++ (lhRcD idx st 0).inY ++ [(lhRcD idx st 0).y1] = su.Yb 0 :=
    lhSpD_Yb hrun 0
  have hYb1 : [(lhRcD idx st 1).yR] ++ (lhRcD idx st 1).inY ++ [(lhRcD idx st 1).y1] = su.Yb 1 :=
    lhSpD_Yb hrun 1
  have hpXB : su.Ωc.idxOf (lhRcD idx st 1).x1 = (su.Xb 0).length + su.prep.inG1.length := by
    rw [(lhRcD_spec hrun 1).2.2.2.2.2.2.2.1,
      su.Ωc_idx_X (φ := 1) (by simp [su, LetterHandleSetup.Xb]),
      show (su.Xb 1).idxOf (su.ext.rc.emb.vEmb (su.prep.rect 1).x1) = 0 by
        simp [LetterHandleSetup.Xb],
      su.offX_one, Nat.add_zero]
  have hpYA : su.Ωc.idxOf (lhRcD idx st 0).yR =
      (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length + su.prep.inG2.length := by
    rw [(lhRcD_spec hrun 0).2.2.2.2.2.2.2.2.2.1,
      su.Ωc_idx_Y (φ := 0) (by simp [su, LetterHandleSetup.Yb]),
      show (su.Yb 0).idxOf (su.ext.rc.emb.vEmb (su.prep.rect 0).yR) = 0 by
        simp [LetterHandleSetup.Yb],
      su.offY_zero, Nat.add_zero]
  have hpYB : su.Ωc.idxOf (lhRcD idx st 1).yR =
      (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length + su.prep.inG2.length +
        (su.Yb 0).length + su.prep.inG3.length := by
    rw [(lhRcD_spec hrun 1).2.2.2.2.2.2.2.2.2.1,
      su.Ωc_idx_Y (φ := 1) (by simp [su, LetterHandleSetup.Yb]),
      show (su.Yb 1).idxOf (su.ext.rc.emb.vEmb (su.prep.rect 1).yR) = 0 by
        simp [LetterHandleSetup.Yb],
      su.offY_one, Nat.add_zero]
  have hΩlen : (letterHandleCropDet idx).ring.Ω_g.length =
      (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length + su.prep.inG2.length +
        (su.Yb 0).length + su.prep.inG3.length + (su.Yb 1).length + su.prep.inG4.length := by
    have h1 := congrArg List.length hΩc
    rw [List.length_rotate, su.Ωc_eq] at h1
    simpa only [List.length_append, Nat.add_assoc] using h1
  unfold LhRunChordBanksParts
  rw [hΩc, hXb0, hXb1, hYb0, hYb1, hpXB, hpYA, hpYB, hΩlen]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Field `corners` of `LhRunChordPiecesNeeds`: all eight rectangle corners are valid graph
vertices `< idx.S.graph.n`. -/
public theorem lhRunChordPiecesNeeds_corners
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    ∀ φ : Fin 2, (lhRcD idx st φ).x1 < idx.S.graph.n ∧
      (lhRcD idx st φ).xR < idx.S.graph.n ∧ (lhRcD idx st φ).yR < idx.S.graph.n ∧
      (lhRcD idx st φ).y1 < idx.S.graph.n := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  have hΩlt : ∀ v ∈ su.ext.rc.Ω_g, v < idx.S.graph.n := fun _ hv =>
    letterRing_Ω_lt idx.T idx.hR H.hCyl idx.arcChoice idx.hN _ su.ext.rc hv
  intro φ
  have hXb : [(lhRcD idx st φ).x1] ++ (lhRcD idx st φ).inX ++ [(lhRcD idx st φ).xR] = su.Xb φ :=
    lhSpD_Xb hrun φ
  have hYb : [(lhRcD idx st φ).yR] ++ (lhRcD idx st φ).inY ++ [(lhRcD idx st φ).y1] = su.Yb φ :=
    lhSpD_Yb hrun φ
  exact ⟨hΩlt _ (su.Xb_Ω (by rw [← hXb]; simp)),
    hΩlt _ (su.Xb_Ω (by rw [← hXb]; simp)),
    hΩlt _ (su.Yb_Ω (by rw [← hYb]; simp)),
    hΩlt _ (su.Yb_Ω (by rw [← hYb]; simp))⟩

private lemma lhNeeds_meta0_aux (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (hole_lt : cr.ring.hole_out < rfA.M.F) :
    lhRunSphChordBanksMeta0 (rc 0) (rc 1) cr.ring.Ω_g rfA.M ⟨cr.ring.hole_out, hole_lt⟩ =
      lhRunChordMeta0 (letterHandleSphereDet idx cr rc rfA rfR) := by
  have hfa : (letterHandleSphereDet idx cr rc rfA rfR).fa =
      (rfA.M.faceStep^[cr.ring.Ω_g.idxOf (rc 0).x1] ⟨cr.ring.hole_out, hole_lt⟩).1 := by
    change (if h : cr.ring.hole_out < rfA.M.F then
      (rfA.M.faceStep^[cr.ring.Ω_g.idxOf (rc 0).x1] ⟨cr.ring.hole_out, h⟩).1 else 0) = _
    exact dite_eq_left hole_lt
  unfold lhRunSphChordBanksMeta0 lhRunChordMeta0
  rw [hfa]
  rfl

private lemma lhNeeds_banks_aux (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (h : ℕ) :
    lhRunSphChordBanksOutAssn h (rc 0) (rc 1) cr.ring.Ω_g =
      lhRunChordBanksKeep (letterHandleSphereDet idx cr rc rfA rfR)
        (lhRunSphChordBanksMeta14 h (rc 0) (rc 1) cr.ring.Ω_g.length) :=
  rfl

/-- Field `meta0` of `LhRunChordPiecesNeeds`: `lhRunSphChordBanksMeta0` agrees with
`lhRunChordMeta0 (lhSpD idx st)`. -/
public theorem lhRunChordPiecesNeeds_meta0
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (_hℓ : idx.ℓ = .handle) (_hpre : Lemma107Pre wallBandStepD idx) (_hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w)
    (hole_lt : (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F) :
    lhRunSphChordBanksMeta0 (lhRcD idx st 0) (lhRcD idx st 1)
        (letterHandleCropDet idx).ring.Ω_g (lhRfA idx).M
        ⟨(letterHandleCropDet idx).ring.hole_out, hole_lt⟩ =
      lhRunChordMeta0 (lhSpD idx st) :=
  lhNeeds_meta0_aux idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) hole_lt

/-- Field `banks` of `LhRunChordPiecesNeeds`: `lhRunSphChordBanksOutAssn` equals
`lhRunChordBanksKeep` at the pointers `lhRunSphChordBanksMeta14`. -/
public theorem lhRunChordPiecesNeeds_banks
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (_hℓ : idx.ℓ = .handle) (_hpre : Lemma107Pre wallBandStepD idx) (_hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    ∀ h : ℕ,
      lhRunSphChordBanksOutAssn h (lhRcD idx st 0) (lhRcD idx st 1)
          (letterHandleCropDet idx).ring.Ω_g =
        lhRunChordBanksKeep (lhSpD idx st)
          (lhRunSphChordBanksMeta14 h (lhRcD idx st 0) (lhRcD idx st 1)
            (letterHandleCropDet idx).ring.Ω_g.length) :=
  lhNeeds_banks_aux idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)

/-- Fields `xb_len`, `yb_len`, `lam_len`, `om_len`, and `gap_len` of `LhRunChordPiecesNeeds`. -/
public theorem lhRunChordPiecesNeeds_lens
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    (∀ φ : Fin 2, ((lhSpD idx st).Xb φ).length = (lhRcD idx st φ).inX.length + 2) ∧
    (∀ φ : Fin 2, ((lhSpD idx st).Yb φ).length = (lhRcD idx st φ).inY.length + 2) ∧
    (∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length =
      (lhRcD idx st φ).inX.length + 2 + (lhRcD idx st φ).inR.length +
        ((lhRcD idx st φ).inY.length + 2) + (lhRcD idx st φ).inL.length) ∧
    (lhSpD idx st).Ωc.length = (letterHandleCropDet idx).ring.Ω_g.length ∧
    ((lhSpD idx st).inG1.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
     (lhSpD idx st).inG2.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
     (lhSpD idx st).inG3.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
     (lhSpD idx st).inG4.length ≤ (letterHandleCropDet idx).ring.Ω_g.length) := by
  have hXb := lhNeeds_xb_len idx st
  have hYb := lhNeeds_yb_len idx st
  have hLam : ∀ φ : Fin 2, ((lhSpD idx st).Λ φ).length =
      (lhRcD idx st φ).inX.length + 2 + (lhRcD idx st φ).inR.length +
        ((lhRcD idx st φ).inY.length + 2) + (lhRcD idx st φ).inL.length := by
    intro φ
    change (((lhSpD idx st).Xb φ) ++ (lhRcD idx st φ).inR ++
      ((lhSpD idx st).Yb φ) ++ (lhRcD idx st φ).inL).length = _
    simp only [List.length_append, hXb, hYb]
  have hOm : (lhSpD idx st).Ωc.length = (letterHandleCropDet idx).ring.Ω_g.length := by
    change ((letterHandleCropDet idx).ring.Ω_g.rotate _).length = _
    exact List.length_rotate _ _
  have hGaps :
      (lhSpD idx st).inG1.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
      (lhSpD idx st).inG2.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
      (lhSpD idx st).inG3.length ≤ (letterHandleCropDet idx).ring.Ω_g.length ∧
      (lhSpD idx st).inG4.length ≤ (letterHandleCropDet idx).ring.Ω_g.length := by
    have H := letterHandlePre_of idx hℓ hpre
    obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
    obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
    rw [lhSpD_inG1 hrun, lhSpD_inG2 hrun, lhSpD_inG3 hrun, lhSpD_inG4 hrun, ← hOm,
      lhSpD_Ωc hrun, (lhSetup hrun).Ωc_eq]
    simp only [List.length_append]
    exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  exact ⟨hXb, hYb, hLam, hOm, hGaps⟩

/-- Fields `rails_len` and `rails_e` of `LhRunChordPiecesNeeds`. -/
public theorem lhRunChordPiecesNeeds_rails
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    (∀ φ : Fin 2, (lhRcD idx st φ).rails_S.length = 8 * idx.n) ∧
    (∀ φ : Fin 2,
      ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).edges.length + 1 =
        ((lhRcD idx st φ).rails_S.getD (3 * idx.n + 4) ⟨[], []⟩).verts.length ∧
      ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).edges.length + 1 =
        ((lhRcD idx st φ).rails_S.getD (5 * idx.n - 5) ⟨[], []⟩).verts.length) := by
  have hF := lhRunSphereFacts_of idx hℓ hpre hst
  have hn := hF.hn10
  exact ⟨hF.hRails_len, fun φ =>
    ⟨(hF.hRail_path φ (3 * idx.n + 4) (by wr_omega)).1,
     (hF.hRail_path φ (5 * idx.n - 5) (by wr_omega)).1⟩⟩

/-- Field `edges_len` of `LhRunChordPiecesNeeds`: the prism skeleton has 24 edge lists. -/
public theorem lhRunChordPiecesNeeds_edges_len
    (_w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (_pIn : LhRunInputPtrs)
    (_pCr : LhRunCropPtrs) (_pRc0 _pRc1 : LhRunRectPtrs) (_pRf : LhRunRefinePtrs) (_hp _rem : ℕ)
    (_hℓ : idx.ℓ = .handle) (_hpre : Lemma107Pre wallBandStepD idx) (_hst : lhRunStripPost idx st)
    (_hpIn : _pIn.Fits idx _w) (_hpCr : _pCr.Fits idx _w)
    (_hpRc0 : _pRc0.Fits idx.S.graph (lhRcD idx st 0) _w)
    (_hpRc1 : _pRc1.Fits idx.S.graph (lhRcD idx st 1) _w)
    (_hpRf : _pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) _w)
    (_hhp : _hp + lhRunBuildChordPiecesSpace idx st + _rem < 2 ^ _w)
    (_hw128 : 128 < 2 ^ _w) :
    (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).length = 24 := rfl

end MinorDecomp
