/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostSize
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoA
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Bridge, Part A (`BandAlgoLetterHandleRunHostBridgeA`)

Polymorphic descriptor-slot lemmas, basic Stage (e) size/length bounds, and Call 1–2
(`lhRunHostReadSize`, `lhRunHostDoSkel`) input constructors, table-splitting lemmas, and `Ok`
proofs for `lhRunHost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. Polymorphic Descriptor-Slot Lemmas -/

theorem lhRunHost_crDesc_slots (pt : LhRunCropPtrs) (idx : Lemma107Idx) :
    let cr := letterHandleCropDet idx
    (pt.desc idx).length = 52 ∧
    (pt.desc idx).getD 7 0 = cr.ring.outer_out ∧
    (pt.desc idx).getD 9 0 = cr.ring.outerCells.length ∧
    (pt.desc idx).getD 29 0 = pt.pOCPF ∧
    (pt.desc idx).getD 30 0 = pt.pOCPO ∧
    (pt.desc idx).getD 31 0 = pt.pOCVF ∧
    (pt.desc idx).getD 32 0 = pt.pOCVO ∧
    (pt.desc idx).getD 33 0 = pt.pOCEF ∧
    (pt.desc idx).getD 34 0 = pt.pOCEO := by
  simp [LhRunCropPtrs.desc]

theorem lhRunHost_rcDesc_slots (pt : LhRunRectPtrs) (rc : LetterCrossRectDet) :
    (pt.desc rc).length = 38 ∧
    (pt.desc rc).getD 3 0 = rc.f_rect ∧
    (pt.desc rc).getD 4 0 = rc.rectCells.length ∧
    (pt.desc rc).getD 9 0 = rc.inX.length ∧
    (pt.desc rc).getD 11 0 = rc.inY.length ∧
    (pt.desc rc).getD 26 0 = pt.pRCPF ∧
    (pt.desc rc).getD 27 0 = pt.pRCPO ∧
    (pt.desc rc).getD 28 0 = pt.pRCVF ∧
    (pt.desc rc).getD 29 0 = pt.pRCVO ∧
    (pt.desc rc).getD 30 0 = pt.pRCEF ∧
    (pt.desc rc).getD 31 0 = pt.pRCEO ∧
    (pt.desc rc).getD 34 0 = pt.pInX ∧
    (pt.desc rc).getD 36 0 = pt.pInY := by
  simp [LhRunRectPtrs.desc]

theorem lhRunHost_rfDesc_slots (pt : LhRunRefOnePtrs) (M0 : NodeMap) (cells : List Cell) :
    (pt.desc M0 cells).length = 11 ∧
    (pt.desc M0 cells).getD 0 0 = (letterRefineDet M0 cells).M.F ∧
    (pt.desc M0 cells).getD 2 0 = pt.pT0 ∧
    (pt.desc M0 cells).getD 3 0 = pt.pT1 ∧
    (pt.desc M0 cells).getD 4 0 = pt.pT2 ∧
    (pt.desc M0 cells).getD 5 0 = pt.pLb ∧
    (pt.desc M0 cells).getD 6 0 = pt.pFA ∧
    (pt.desc M0 cells).getD 7 0 = pt.pFB := by
  simp [LhRunRefOnePtrs.desc]

theorem lhRunHost_spDesc_slots (pt : LhRunSpherePtrs) (idx : Lemma107Idx)
    (sp : LetterHandleSphereDet) :
    (pt.desc idx sp).length = 66 ∧
    (pt.desc idx sp).getD 0 0 = (sp.Xb 0).length ∧
    (pt.desc idx sp).getD 1 0 = (sp.Yb 0).length ∧
    (pt.desc idx sp).getD 2 0 = (sp.Λ 0).length ∧
    (pt.desc idx sp).getD 3 0 = (sp.Xb 1).length ∧
    (pt.desc idx sp).getD 4 0 = (sp.Yb 1).length ∧
    (pt.desc idx sp).getD 5 0 = (sp.Λ 1).length ∧
    (pt.desc idx sp).getD 6 0 = sp.Ωc.length ∧
    (pt.desc idx sp).getD 11 0 = sp.fa ∧
    (pt.desc idx sp).getD 12 0 = sp.A_sph.F ∧
    (pt.desc idx sp).getD 14 0 = sp.fOut ∧
    (pt.desc idx sp).getD 15 0 = sp.sphCells.length ∧
    (pt.desc idx sp).getD 19 0 = (sp.lv.Γ.getD (3 * idx.n + 1) []).length ∧
    (pt.desc idx sp).getD 23 0 = pt.pChDesc ∧
    (pt.desc idx sp).getD 24 0 = pt.pXbA ∧
    (pt.desc idx sp).getD 25 0 = pt.pYbA ∧
    (pt.desc idx sp).getD 27 0 = pt.pXbB ∧
    (pt.desc idx sp).getD 28 0 = pt.pYbB ∧
    (pt.desc idx sp).getD 35 0 = pt.pSphT0 ∧
    (pt.desc idx sp).getD 36 0 = pt.pSphT1 ∧
    (pt.desc idx sp).getD 37 0 = pt.pSphT2 ∧
    (pt.desc idx sp).getD 38 0 = pt.pSphLb ∧
    (pt.desc idx sp).getD 43 0 = pt.pSCPF ∧
    (pt.desc idx sp).getD 44 0 = pt.pSCPO ∧
    (pt.desc idx sp).getD 45 0 = pt.pSCVF ∧
    (pt.desc idx sp).getD 46 0 = pt.pSCVO ∧
    (pt.desc idx sp).getD 47 0 = pt.pSCEF ∧
    (pt.desc idx sp).getD 48 0 = pt.pSCEO ∧
    (pt.desc idx sp).getD 49 0 = pt.pSCFA ∧
    (pt.desc idx sp).getD 64 0 = pt.pGamTop := by
  simp [LhRunSpherePtrs.desc]

theorem lhRunHost_chDesc_slotsA (pt : LhRunSpherePtrs) (sp : LetterHandleSphereDet) :
    (pt.chDesc sp).length = 48 ∧
    (pt.chDesc sp).getD 0 0 = sp.W1.i1 ∧ (pt.chDesc sp).getD 1 0 = sp.W1.i2 ∧
    (pt.chDesc sp).getD 2 0 = sp.W1.Φ.length ∧ (pt.chDesc sp).getD 3 0 = sp.W1.nds.length ∧
    (pt.chDesc sp).getD 4 0 = pt.w1.pPhi ∧ (pt.chDesc sp).getD 5 0 = pt.w1.pNds ∧
    (pt.chDesc sp).getD 6 0 = sp.W2.i1 ∧ (pt.chDesc sp).getD 7 0 = sp.W2.i2 ∧
    (pt.chDesc sp).getD 8 0 = sp.W2.Φ.length ∧ (pt.chDesc sp).getD 9 0 = sp.W2.nds.length ∧
    (pt.chDesc sp).getD 10 0 = pt.w2.pPhi ∧ (pt.chDesc sp).getD 11 0 = pt.w2.pNds ∧
    (pt.chDesc sp).getD 12 0 = sp.W3.i1 ∧ (pt.chDesc sp).getD 13 0 = sp.W3.i2 ∧
    (pt.chDesc sp).getD 14 0 = sp.W3.Φ.length ∧ (pt.chDesc sp).getD 15 0 = sp.W3.nds.length ∧
    (pt.chDesc sp).getD 16 0 = pt.w3.pPhi ∧ (pt.chDesc sp).getD 17 0 = pt.w3.pNds ∧
    (pt.chDesc sp).getD 18 0 = sp.W4.i1 ∧ (pt.chDesc sp).getD 19 0 = sp.W4.i2 ∧
    (pt.chDesc sp).getD 20 0 = sp.W4.Φ.length ∧ (pt.chDesc sp).getD 21 0 = sp.W4.nds.length ∧
    (pt.chDesc sp).getD 22 0 = pt.w4.pPhi ∧ (pt.chDesc sp).getD 23 0 = pt.w4.pNds := by
  simp [LhRunSpherePtrs.chDesc, LhRunChordPtrs.desc]

theorem lhRunHost_chDesc_slotsB (pt : LhRunSpherePtrs) (sp : LetterHandleSphereDet) :
    (pt.chDesc sp).getD 24 0 = (sp.S1 0).i1 ∧ (pt.chDesc sp).getD 25 0 = (sp.S1 0).i2 ∧
    (pt.chDesc sp).getD 26 0 = (sp.S1 0).Φ.length ∧
    (pt.chDesc sp).getD 27 0 = (sp.S1 0).nds.length ∧
    (pt.chDesc sp).getD 28 0 = pt.sA1.pPhi ∧ (pt.chDesc sp).getD 29 0 = pt.sA1.pNds ∧
    (pt.chDesc sp).getD 30 0 = (sp.S2 0).i1 ∧ (pt.chDesc sp).getD 31 0 = (sp.S2 0).i2 ∧
    (pt.chDesc sp).getD 32 0 = (sp.S2 0).Φ.length ∧
    (pt.chDesc sp).getD 33 0 = (sp.S2 0).nds.length ∧
    (pt.chDesc sp).getD 34 0 = pt.sA2.pPhi ∧ (pt.chDesc sp).getD 35 0 = pt.sA2.pNds ∧
    (pt.chDesc sp).getD 36 0 = (sp.S1 1).i1 ∧ (pt.chDesc sp).getD 37 0 = (sp.S1 1).i2 ∧
    (pt.chDesc sp).getD 38 0 = (sp.S1 1).Φ.length ∧
    (pt.chDesc sp).getD 39 0 = (sp.S1 1).nds.length ∧
    (pt.chDesc sp).getD 40 0 = pt.sB1.pPhi ∧ (pt.chDesc sp).getD 41 0 = pt.sB1.pNds ∧
    (pt.chDesc sp).getD 42 0 = (sp.S2 1).i1 ∧ (pt.chDesc sp).getD 43 0 = (sp.S2 1).i2 ∧
    (pt.chDesc sp).getD 44 0 = (sp.S2 1).Φ.length ∧
    (pt.chDesc sp).getD 45 0 = (sp.S2 1).nds.length ∧
    (pt.chDesc sp).getD 46 0 = pt.sB2.pPhi ∧ (pt.chDesc sp).getD 47 0 = pt.sB2.pNds := by
  simp [LhRunSpherePtrs.chDesc, LhRunChordPtrs.desc]

/-! ## 2. Basic Size & Far-Cycle / Cell-Encoding Length Bounds -/

theorem lhRunHostSize_bounds (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    let cr := letterHandleCropDet idx
    let rc := letterHandleRectDet idx cr st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let sp := letterHandleSphereDet idx cr rc rfA rfR
    let S := lhRunHostSize idx st
    let cellFlat (cs : List Cell) : ℕ :=
      cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length
    rfA.M.F + (rfR 0).M.F + (rfR 1).M.F + sp.A_sph.F ≤ S ∧
    (sp.Xb 0).length + (sp.Yb 0).length + (sp.Λ 0).length +
      (sp.Xb 1).length + (sp.Yb 1).length + (sp.Λ 1).length + sp.Ωc.length ≤ S ∧
    (rc 0).inX.length + (rc 1).inX.length + (rc 0).inY.length + (rc 1).inY.length ≤ S ∧
    sp.W1.Φ.length + sp.W2.Φ.length + sp.W3.Φ.length + sp.W4.Φ.length +
      (sp.S1 0).Φ.length + (sp.S2 0).Φ.length +
      (sp.S1 1).Φ.length + (sp.S2 1).Φ.length ≤ S ∧
    sp.W1.nds.length + sp.W2.nds.length + sp.W3.nds.length + sp.W4.nds.length +
      (sp.S1 0).nds.length + (sp.S2 0).nds.length +
      (sp.S1 1).nds.length + (sp.S2 1).nds.length ≤ S ∧
    cellFlat cr.ring.outerCells + cellFlat (rc 0).rectCells +
      cellFlat (rc 1).rectCells + cellFlat sp.sphCells ≤ S ∧
    (sp.lv.Γ.getD (3 * idx.n + 1) []).length ≤ S ∧
    (rc 0).inX.length + (rc 1).inX.length + (rc 0).inY.length + (rc 1).inY.length +
      4 * ((sp.Xb 0).length + (sp.Xb 1).length + (sp.Yb 0).length + (sp.Yb 1).length) +
      sp.W1.nds.length + sp.W2.nds.length + sp.W3.nds.length + sp.W4.nds.length +
      (sp.S1 0).nds.length + (sp.S2 0).nds.length +
      (sp.S1 1).nds.length + (sp.S2 1).nds.length ≤ 4 * S := by
  dsimp only [lhRunHostSize]
  wr_omega

theorem lhRunHostSize_ge_12 {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (hf : LhRunHostFacts idx st) : 12 ≤ lhRunHostSize idx st := by
  have hL := hf.hLists
  have hA := hf.hFarA
  have hR0 := hf.hFarR 0
  have hR1 := hf.hFarR 1
  have hN := hf.hNear
  rcases hA with ⟨hfa, _⟩
  rcases hR0 with ⟨hfr0, _⟩
  rcases hR1 with ⟨hfr1, _⟩
  dsimp only [lhRunHostSize]
  wr_omega

theorem lhFarCycleDet_length_le (M : NodeMap) (f : Fin M.F) (len : ℕ)
    (chs : List (ℕ × ℕ × List ℕ)) (hlen : 0 < len)
    (hchs : ∀ c ∈ chs, ∀ z ∈ c.2.2, z < M.F) :
    (lhFarCycleDet M f len chs).1.length ≤
      chs.length * len + (chs.map (·.2.2)).flatten.length := by
  have h1 : ∀ j ≤ chs.length,
      (lhFarCyclePref M f len chs j).length ≤
        j * len + ((chs.take j).map (·.2.2)).flatten.length := by
    intro j
    induction j with
    | zero => intro _; simp [lhFarCyclePref]
    | succ j ih =>
      intro hj
      rw [lhFarCyclePref_succ, List.length_append]
      have hlt : j < chs.length := by wr_omega
      have hmem : chs[j]'hlt ∈ chs := List.getElem_mem hlt
      have hget : chs.getD j (0, 0, []) = chs[j]'hlt := List.getD_eq_getElem _ _ hlt
      rw [hget]
      have hΦ : ∀ z ∈ (chs[j]'hlt).2.2, z < M.F := hchs _ hmem
      rw [lhFarPieceFlags_length M f len _ _ _ hΦ]
      have hst : letterSteps len (chs[j]'hlt).2.1
          (chs.getD ((j + chs.length - 1) % chs.length) (0, 0, [])).1 < len :=
        Nat.mod_lt _ hlen
      have htake : chs.take (j + 1) = chs.take j ++ [chs[j]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      rw [htake, List.map_append, List.flatten_append, List.length_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hih := ih (by wr_omega)
      rw [Nat.succ_mul]
      wr_omega
  have hfull := h1 chs.length (le_refl _)
  rw [List.take_length] at hfull
  exact hfull

theorem lhFarCells_encode_length_le (cells : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    ((lhFarCells cells fAs fBs side otn mp).flatMap Cell.encode).length ≤
      4 * cells.length + (cells.map Cell.ports).flatten.length +
      (cells.map Cell.verts).flatten.length + (cells.map Cell.edges).flatten.length := by
  have hcell : ∀ c : Cell, ∀ f : ℕ,
      (Cell.encode { c with face := f }).length =
        4 + c.ports.length + c.verts.length + c.edges.length := by
    intro c f
    simp [Cell.encode, encList]
    wr_omega
  let p (k : ℕ) : Bool := decide (side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1)
  let g (k : ℕ) : Cell :=
    let c := cells.getD k emptyCell
    let fA := fAs.getD k 0
    let fB := fBs.getD k 0
    { c with face := mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0) }
  have hstep : ∀ n : ℕ, n ≤ cells.length →
      ((((List.range n).filter p).map g).flatMap Cell.encode).length ≤
      4 * n + ((cells.take n).map Cell.ports).flatten.length +
      ((cells.take n).map Cell.verts).flatten.length +
      ((cells.take n).map Cell.edges).flatten.length := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < cells.length := by wr_omega
      have htake : cells.take (n + 1) = cells.take n ++ [cells[n]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      rw [List.range_succ, List.filter_append, List.map_append, List.flatMap_append,
        List.length_append, htake, List.map_append, List.map_append, List.map_append,
        List.flatten_append, List.flatten_append, List.flatten_append,
        List.length_append, List.length_append, List.length_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hget : cells.getD n emptyCell = cells[n]'hlt := List.getD_eq_getElem _ _ hlt
      have hih := ih (by wr_omega)
      cases hp : p n
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.map_nil, List.flatMap_nil, List.length_nil]
        wr_omega
      · have hlen : (g n).encode.length =
            4 + (cells[n]'hlt).ports.length + (cells[n]'hlt).verts.length +
            (cells[n]'hlt).edges.length := by
          dsimp only [g]; rw [hget]; exact hcell _ _
        simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.map_cons,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hlen]
        wr_omega
  have hfull := hstep cells.length (le_refl _)
  rw [List.take_length] at hfull
  unfold lhFarCells
  exact hfull

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace

/-! ## 3. Call 1 (`lhRunHostReadSize`) Constructor and Table Split -/

/-- Input record for Call 1 (`lhRunHostReadSize`). -/
noncomputable def LhRunHostCtx.readSizeIn (c : LhRunHostCtx) : LhRunHostReadSizeIn where
  dCr := c.ptCrop.desc c.idx
  dRcA := c.pr0.desc (c.rc 0)
  dRcB := c.pr1.desc (c.rc 1)
  dRfA := c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells
  dRfRA := c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells
  dRfRB := c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells
  dSp := c.ptSp.desc c.idx c.sp
  dCh := c.ptSp.chDesc c.sp

/-- The 8 descriptor tables read by Call 1 (`lhRunHostReadSize`). -/
noncomputable def LhRunHostCtx.readSizeRo (c : LhRunHostCtx) : Assn :=
  Assn.list c.ptCrop.pDesc c.readSizeIn.dCr *
  Assn.list c.pr0.pDesc c.readSizeIn.dRcA *
  Assn.list c.pr1.pDesc c.readSizeIn.dRcB *
  Assn.list c.ptRef.ann.pDesc c.readSizeIn.dRfA *
  Assn.list c.ptRef.recA.pDesc c.readSizeIn.dRfRA *
  Assn.list c.ptRef.recB.pDesc c.readSizeIn.dRfRB *
  Assn.list c.ptSp.pDesc c.readSizeIn.dSp *
  Assn.list c.ptSp.pChDesc c.readSizeIn.dCh

private lemma mul_split3_rf (a1 r1 a2 r2 a3 r3 : Assn) :
    (a1 * r1) * (a2 * r2) * (a3 * r3) = (a1 * a2 * a3) * (r1 * r2 * r3) := by ac_rfl

private lemma mul_split5_rs (a1 r1 a2 r2 a3 r3 a4 r4 a5 r5 : Assn) :
    (a1 * r1) * (a2 * r2) * (a3 * r3) * (a4 * r4) * (a5 * r5) =
    (a1 * a2 * a3 * a4 * a5) * (r1 * r2 * r3 * r4 * r5) := by ac_rfl

/-- Split `c.allTabs` into the 8 descriptors read by Call 1 (`lhRunHostReadSize`) and an opaque
framed remainder. -/
theorem LhRunHostCtx.allTabs_split_readSize (c : LhRunHostCtx) :
    ∃ R : Assn, c.allTabs = c.readSizeRo * R := by
  have hCr : ∃ R, lhRunCropTabs c.idx c.ptCrop =
      Assn.list c.ptCrop.pDesc c.readSizeIn.dCr * R := by
    let rc := c.cr.ring
    let ops := rc.outerCells.map Cell.ports
    let ovs := rc.outerCells.map Cell.verts
    let oes := rc.outerCells.map Cell.edges
    refine ⟨Assn.list c.ptCrop.pOutT0 (mapT0Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutT1 (mapT1Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutT2 (mapT2Table rc.M_out.toMap) *
      Assn.list c.ptCrop.pOutLb (nodeMapLabEnc rc.M_out) *
      Assn.list c.ptCrop.pOCFace (rc.outerCells.map Cell.face) *
      Assn.list c.ptCrop.pOCNp (rc.outerCells.map fun x => x.ports.length) *
      Assn.list c.ptCrop.pOCPF ops.flatten * Assn.list c.ptCrop.pOCPO (csrListOffs ops) *
      Assn.list c.ptCrop.pOCVF ovs.flatten * Assn.list c.ptCrop.pOCVO (csrListOffs ovs) *
      Assn.list c.ptCrop.pOCEF oes.flatten * Assn.list c.ptCrop.pOCEO (csrListOffs oes) *
      Assn.list c.ptCrop.pSgG rc.S_g.graph.encode *
      Assn.list c.ptCrop.pSgSites rc.S_g.sites *
      Assn.list c.ptCrop.pXSubA (c.cr.X_sub 0) * Assn.list c.ptCrop.pYSubA (c.cr.Y_sub 0) *
      Assn.list c.ptCrop.pXSubB (c.cr.X_sub 1) * Assn.list c.ptCrop.pYSubB (c.cr.Y_sub 1) *
      Assn.list c.ptCrop.pPcropA (c.cr.P_crop 0).encode *
      Assn.list c.ptCrop.pPcropB (c.cr.P_crop 1).encode *
      Assn.list c.ptCrop.pR0Verts
        ((lhRing c.idx (c.idx.c + 1)).verts.map fun v => rc.vInv.getD v 0) *
      Assn.list c.ptCrop.pMCI0 rc.mCI0 * Assn.list c.ptCrop.pKeptV rc.keptV *
      Assn.list c.ptCrop.pKeptE rc.keptE * Assn.list c.ptCrop.pOmG rc.Ω_g *
      Assn.list c.ptCrop.pOmMask rc.omMask * Assn.list c.ptCrop.pB0 rc.b0 *
      Assn.list c.ptCrop.pVMask rc.vMask_g * Assn.list c.ptCrop.pEMask rc.eMask_g, ?_⟩
    unfold lhRunCropTabs readSizeIn; dsimp only [rc, ops, ovs, oes]; simp only [← mul_assoc]
  have hRect : ∀ (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs),
      ∃ R, lhRunRectTabs G rc pt = Assn.list pt.pDesc (pt.desc rc) * R := by
    intro G rc pt
    refine ⟨Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
      Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
      Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
      Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
      Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
      Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
      Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
      Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
      Assn.list pt.pRCPF (rc.rectCells.map Cell.ports).flatten *
      Assn.list pt.pRCPO (csrListOffs (rc.rectCells.map Cell.ports)) *
      Assn.list pt.pRCVF (rc.rectCells.map Cell.verts).flatten *
      Assn.list pt.pRCVO (csrListOffs (rc.rectCells.map Cell.verts)) *
      Assn.list pt.pRCEF (rc.rectCells.map Cell.edges).flatten *
      Assn.list pt.pRCEO (csrListOffs (rc.rectCells.map Cell.edges)) *
      Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
      Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
      Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL, ?_⟩
    unfold lhRunRectTabs; dsimp only; simp only [← mul_assoc]
  have hRef1 : ∀ (G : Graph) (M0 : NodeMap) (cells : List Cell) (pt : LhRunRefOnePtrs),
      ∃ R, lhRunRefOneTabs G M0 cells pt = Assn.list pt.pDesc (pt.desc M0 cells) * R := by
    intro G M0 cells pt
    let rf := letterRefineDet M0 cells
    refine ⟨Assn.list pt.pT0 (mapT0Table rf.M.toMap) * Assn.list pt.pT1 (mapT1Table rf.M.toMap) *
      Assn.list pt.pT2 (mapT2Table rf.M.toMap) * Assn.list pt.pLb (nodeMapLabEnc rf.M) *
      Assn.list pt.pFA rf.faceAs * Assn.list pt.pFB rf.faceBs *
      Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
      Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
      Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m), ?_⟩
    unfold lhRunRefOneTabs; dsimp only [rf]; simp only [← mul_assoc]
  have hRf : ∃ R, lhRunRefineTabs c.idx c.cr c.rc c.ptRef =
      (Assn.list c.ptRef.ann.pDesc c.readSizeIn.dRfA *
      Assn.list c.ptRef.recA.pDesc c.readSizeIn.dRfRA *
      Assn.list c.ptRef.recB.pDesc c.readSizeIn.dRfRB) * R := by
    rcases hRef1 c.idx.S.graph c.cr.ring.M_out c.cr.ring.outerCells c.ptRef.ann with ⟨Ra, hRa⟩
    rcases hRef1 c.idx.S.graph (c.rc 0).M_rect (c.rc 0).rectCells c.ptRef.recA with ⟨Rb, hRb⟩
    rcases hRef1 c.idx.S.graph (c.rc 1).M_rect (c.rc 1).rectCells c.ptRef.recB with ⟨Rc, hRc⟩
    refine ⟨Ra * Rb * Rc, ?_⟩
    unfold lhRunRefineTabs readSizeIn; dsimp only
    rw [hRa, hRb, hRc]; exact mul_split3_rf _ Ra _ Rb _ Rc
  have hSp : ∃ R, lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
      (Assn.list c.ptSp.pDesc c.readSizeIn.dSp *
      Assn.list c.ptSp.pChDesc c.readSizeIn.dCh) * R := by
    let sps := c.sp.sphCells.map Cell.ports
    let svs := c.sp.sphCells.map Cell.verts
    let ses := c.sp.sphCells.map Cell.edges
    let dvs := c.sp.D.map Cycle.verts
    let des := c.sp.D.map Cycle.edges
    refine ⟨Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pYbA (c.sp.Yb 0) *
      Assn.list c.ptSp.pLamA (c.sp.Λ 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
      Assn.list c.ptSp.pYbB (c.sp.Yb 1) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) *
      Assn.list c.ptSp.pOmC c.sp.Ωc *
      Assn.list c.ptSp.pInG1 c.sp.inG1 * Assn.list c.ptSp.pInG2 c.sp.inG2 *
      Assn.list c.ptSp.pInG3 c.sp.inG3 * Assn.list c.ptSp.pInG4 c.sp.inG4 *
      lhRunChordTabs c.sp.W1 c.ptSp.w1 * lhRunChordTabs c.sp.W2 c.ptSp.w2 *
      lhRunChordTabs c.sp.W3 c.ptSp.w3 * lhRunChordTabs c.sp.W4 c.ptSp.w4 *
      lhRunChordTabs (c.sp.S1 0) c.ptSp.sA1 * lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
      lhRunChordTabs (c.sp.S1 1) c.ptSp.sB1 * lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 *
      Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
      Assn.list c.ptSp.pSphLabTab (nodeMapLabTable c.sp.A_sph) *
      Assn.list c.ptSp.pSphIsNode (lcNodeMaskDet c.sp.A_sph c.idx.S.graph.n) *
      Assn.list c.ptSp.pSCFace (c.sp.sphCells.map Cell.face) *
      Assn.list c.ptSp.pSCNp (c.sp.sphCells.map fun cl => cl.ports.length) *
      Assn.list c.ptSp.pSCPF sps.flatten * Assn.list c.ptSp.pSCPO (csrListOffs sps) *
      Assn.list c.ptSp.pSCVF svs.flatten * Assn.list c.ptSp.pSCVO (csrListOffs svs) *
      Assn.list c.ptSp.pSCEF ses.flatten * Assn.list c.ptSp.pSCEO (csrListOffs ses) *
      Assn.list c.ptSp.pSCFA c.sp.sphFaceAs * Assn.list c.ptSp.pSCFB c.sp.sphFaceBs *
      Assn.list c.ptSp.pSCCh (lhRunSphChordTab c.cr c.rc c.rfA c.rfR c.sp) *
      Assn.list c.ptSp.pSphEdgeCell (lcEdgeCellTabDet c.sp.sphCells c.idx.S.graph.m) *
      Assn.list c.ptSp.pDVFlat dvs.flatten * Assn.list c.ptSp.pDVOffs (csrListOffs dvs) *
      Assn.list c.ptSp.pDEFlat des.flatten * Assn.list c.ptSp.pDEOffs (csrListOffs des) *
      Assn.list c.ptSp.pGamFlat c.sp.lv.Γ.flatten * Assn.list c.ptSp.pGamOffs (csrListOffs c.sp.lv.Γ) *
      Assn.list c.ptSp.pInV c.sp.lv.insideV.flatten * Assn.list c.ptSp.pInE c.sp.lv.insideE.flatten *
      Assn.list c.ptSp.pCoreE c.sp.lv.coreE.flatten * Assn.list c.ptSp.pCoreVTop c.sp.lv.coreVTop *
      Assn.list c.ptSp.pCoreETop c.sp.lv.coreETop *
      Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []) *
      Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts, ?_⟩
    unfold lhRunSphereTabs readSizeIn; dsimp only [sps, svs, ses, dvs, des]; simp only [← mul_assoc]
  rcases hCr with ⟨Rcr, hRcr⟩
  rcases hRect c.idx.S.graph (c.rc 0) c.pr0 with ⟨Rr0, hRr0⟩
  rcases hRect c.idx.S.graph (c.rc 1) c.pr1 with ⟨Rr1, hRr1⟩
  rcases hRf with ⟨Rrf, hRrf⟩; rcases hSp with ⟨Rsp, hRsp⟩
  refine ⟨Rcr * Rr0 * Rr1 * Rrf * Rsp, ?_⟩
  have hRo : c.readSizeRo =
      Assn.list c.ptCrop.pDesc c.readSizeIn.dCr *
      Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
      Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
      (Assn.list c.ptRef.ann.pDesc c.readSizeIn.dRfA *
       Assn.list c.ptRef.recA.pDesc c.readSizeIn.dRfRA *
       Assn.list c.ptRef.recB.pDesc c.readSizeIn.dRfRB) *
      (Assn.list c.ptSp.pDesc c.readSizeIn.dSp *
       Assn.list c.ptSp.pChDesc c.readSizeIn.dCh) := by
    unfold readSizeRo readSizeIn; dsimp only; simp only [← mul_assoc]
  rw [hRo]; unfold allTabs
  rw [hRcr, hRr0, hRr1, hRrf, hRsp]
  exact mul_split5_rs _ Rcr _ Rr0 _ Rr1 _ Rrf _ Rsp

theorem LhRunHostCtx.readSizeVal_eq (c : LhRunHostCtx) :
    lhRunHostReadSizeVal c.readSizeIn.dCr c.readSizeIn.dRcA c.readSizeIn.dRcB
      c.readSizeIn.dRfA c.readSizeIn.dRfRA c.readSizeIn.dRfRB
      c.readSizeIn.dSp c.readSizeIn.dCh = c.S :=
  lhRunHostReadSizeVal_eq c.idx c.st c.ptCrop c.pr0 c.pr1 c.ptRef c.ptSp

/-! ## 4. Call 2 (`lhRunHostDoSkel`) Constructor, Table Split, and `Ok` -/

/-- Input record for Call 2 (`lhRunHostDoSkel`). -/
noncomputable def LhRunHostCtx.doSkelIn (c : LhRunHostCtx) : LhRunHostDoSkelIn where
  skel := {
    rcAD := c.pr0.desc (c.rc 0)
    rcBD := c.pr1.desc (c.rc 1)
    spD := c.ptSp.desc c.idx c.sp
    chD := c.ptSp.chDesc c.sp
    inXA := (c.rc 0).inX
    inXB := (c.rc 1).inX
    inYA := (c.rc 0).inY
    inYB := (c.rc 1).inY
    XbA := c.sp.Xb 0
    XbB := c.sp.Xb 1
    YbA := c.sp.Yb 0
    YbB := c.sp.Yb 1
    w1Nds := c.sp.W1.nds
    w2Nds := c.sp.W2.nds
    w3Nds := c.sp.W3.nds
    w4Nds := c.sp.W4.nds
    sa1Nds := (c.sp.S1 0).nds
    sa2Nds := (c.sp.S2 0).nds
    sb1Nds := (c.sp.S1 1).nds
    sb2Nds := (c.sp.S2 1).nds
    capFlat := 4 * c.S
    capF := 64 * c.S
    pRcAD := c.pr0.pDesc
    pRcBD := c.pr1.pDesc
    pSpD := c.ptSp.pDesc
    pChD := c.ptSp.pChDesc
    pInXA := c.pr0.pInX
    pInXB := c.pr1.pInX
    pInYA := c.pr0.pInY
    pInYB := c.pr1.pInY
    pXbA := c.ptSp.pXbA
    pXbB := c.ptSp.pXbB
    pYbA := c.ptSp.pYbA
    pYbB := c.ptSp.pYbB
    pW1N := c.ptSp.w1.pNds
    pW2N := c.ptSp.w2.pNds
    pW3N := c.ptSp.w3.pNds
    pW4N := c.ptSp.w4.pNds
    pSA1N := c.ptSp.sA1.pNds
    pSA2N := c.ptSp.sA2.pNds
    pSB1N := c.ptSp.sB1.pNds
    pSB2N := c.ptSp.sB2.pNds
    pBOut := c.pBuf
    pScr := c.pBuf + 260 * c.S
  }
  hp := c.hp
  S := c.S

theorem LhRunHostCtx.doSkelIn_toListsIn (c : LhRunHostCtx) :
    c.doSkelIn.skel.toSkelListsIn.toListsIn = lhRunHostListsIn c.idx c.st := rfl

theorem LhRunHostCtx.doSkelIn_edges (c : LhRunHostCtx) :
    c.doSkelIn.skel.toEdgesIn.edges = lhRunHostEdgeLists c.idx c.st := rfl

theorem LhRunHostCtx.doSkelIn_B (c : LhRunHostCtx) :
    c.doSkelIn.skel.B = lhRunHostB c.idx c.st := rfl

private lemma mul_split_rc_skel (d pre ix ir iy il : Assn) :
    d * pre * ix * ir * iy * il = (d * ix * iy) * (pre * ir * il) := by ac_rfl

private lemma mul_split_sp_skel (d cd xa ya la xb yb lb mid
    w1p w1n w2p w2n w3p w3n w4p w4n sa1p sa1n sa2p sa2n sb1p sb1n sb2p sb2n t : Assn) :
    d * cd * xa * ya * la * xb * yb * lb * mid *
      (w1p * w1n) * (w2p * w2n) * (w3p * w3n) * (w4p * w4n) *
      (sa1p * sa1n) * (sa2p * sa2n) * (sb1p * sb1n) * (sb2p * sb2n) * t =
    (d * cd * xa * xb * ya * yb * (w1n * w2n * w3n * w4n * sa1n * sa2n * sb1n * sb2n)) *
      (la * lb * mid * w1p * w2p * w3p * w4p * sa1p * sa2p * sb1p * sb2p * t) := by ac_rfl

private lemma mul_split3_doSkel (cr d0 ix0 iy0 r0 d1 ix1 iy1 r1 rf
    dSp cd xa xb ya yb tailSp rSp : Assn) :
    cr * ((d0 * ix0 * iy0) * r0) * ((d1 * ix1 * iy1) * r1) * rf *
      ((dSp * cd * xa * xb * ya * yb * tailSp) * rSp) =
    (d0 * d1 * dSp * cd * ix0 * ix1 * iy0 * iy1 * xa * xb * ya * yb * tailSp) *
      (cr * rf * r0 * r1 * rSp) := by ac_rfl

/-- Split `c.allTabs` into the read-only tables of Call 2 (`lhRunHostDoSkel`) and an opaque
framed remainder. -/
theorem LhRunHostCtx.allTabs_split_doSkel (c : LhRunHostCtx) :
    ∃ R : Assn, c.allTabs = c.doSkelIn.skel.toEdgesIn.roTabs * R := by
  have hRc : ∀ (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs),
      ∃ R, lhRunRectTabs G rc pt =
        (Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pInX rc.inX * Assn.list pt.pInY rc.inY) * R := by
    intro G rc pt
    let rPre :=
      Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
      Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
      Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
      Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
      Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
      Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
      Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
      Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
      Assn.list pt.pRCPF (rc.rectCells.map Cell.ports).flatten *
      Assn.list pt.pRCPO (csrListOffs (rc.rectCells.map Cell.ports)) *
      Assn.list pt.pRCVF (rc.rectCells.map Cell.verts).flatten *
      Assn.list pt.pRCVO (csrListOffs (rc.rectCells.map Cell.verts)) *
      Assn.list pt.pRCEF (rc.rectCells.map Cell.edges).flatten *
      Assn.list pt.pRCEO (csrListOffs (rc.rectCells.map Cell.edges)) *
      Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask
    have hEq : lhRunRectTabs G rc pt =
        Assn.list pt.pDesc (pt.desc rc) * rPre *
        Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
        Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL := by
      unfold lhRunRectTabs; dsimp only [rPre]; simp only [← mul_assoc]
    refine ⟨rPre * Assn.list pt.pInR rc.inR * Assn.list pt.pInL rc.inL, ?_⟩
    rw [hEq]; exact mul_split_rc_skel _ rPre _ _ _ _
  let chNds : Assn :=
    Assn.list c.ptSp.w1.pNds c.sp.W1.nds * Assn.list c.ptSp.w2.pNds c.sp.W2.nds *
    Assn.list c.ptSp.w3.pNds c.sp.W3.nds * Assn.list c.ptSp.w4.pNds c.sp.W4.nds *
    Assn.list c.ptSp.sA1.pNds (c.sp.S1 0).nds * Assn.list c.ptSp.sA2.pNds (c.sp.S2 0).nds *
    Assn.list c.ptSp.sB1.pNds (c.sp.S1 1).nds * Assn.list c.ptSp.sB2.pNds (c.sp.S2 1).nds
  have hSp : ∃ R, lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
      (Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
      Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
      Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
      Assn.list c.ptSp.pYbA (c.sp.Yb 0) * Assn.list c.ptSp.pYbB (c.sp.Yb 1) * chNds) * R := by
    let spMid :=
      Assn.list c.ptSp.pOmC c.sp.Ωc *
      Assn.list c.ptSp.pInG1 c.sp.inG1 * Assn.list c.ptSp.pInG2 c.sp.inG2 *
      Assn.list c.ptSp.pInG3 c.sp.inG3 * Assn.list c.ptSp.pInG4 c.sp.inG4
    let spTail : Assn :=
      let sps := c.sp.sphCells.map Cell.ports
      let svs := c.sp.sphCells.map Cell.verts
      let ses := c.sp.sphCells.map Cell.edges
      let dvs := c.sp.D.map Cycle.verts
      let des := c.sp.D.map Cycle.edges
      Assn.list c.ptSp.pSphT0 (mapT0Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT1 (mapT1Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphT2 (mapT2Table c.sp.A_sph.toMap) *
      Assn.list c.ptSp.pSphLb (nodeMapLabEnc c.sp.A_sph) *
      Assn.list c.ptSp.pSphLabTab (nodeMapLabTable c.sp.A_sph) *
      Assn.list c.ptSp.pSphIsNode (lcNodeMaskDet c.sp.A_sph c.idx.S.graph.n) *
      Assn.list c.ptSp.pSCFace (c.sp.sphCells.map Cell.face) *
      Assn.list c.ptSp.pSCNp (c.sp.sphCells.map fun cl => cl.ports.length) *
      Assn.list c.ptSp.pSCPF sps.flatten * Assn.list c.ptSp.pSCPO (csrListOffs sps) *
      Assn.list c.ptSp.pSCVF svs.flatten * Assn.list c.ptSp.pSCVO (csrListOffs svs) *
      Assn.list c.ptSp.pSCEF ses.flatten * Assn.list c.ptSp.pSCEO (csrListOffs ses) *
      Assn.list c.ptSp.pSCFA c.sp.sphFaceAs * Assn.list c.ptSp.pSCFB c.sp.sphFaceBs *
      Assn.list c.ptSp.pSCCh (lhRunSphChordTab c.cr c.rc c.rfA c.rfR c.sp) *
      Assn.list c.ptSp.pSphEdgeCell (lcEdgeCellTabDet c.sp.sphCells c.idx.S.graph.m) *
      Assn.list c.ptSp.pDVFlat dvs.flatten * Assn.list c.ptSp.pDVOffs (csrListOffs dvs) *
      Assn.list c.ptSp.pDEFlat des.flatten * Assn.list c.ptSp.pDEOffs (csrListOffs des) *
      Assn.list c.ptSp.pGamFlat c.sp.lv.Γ.flatten * Assn.list c.ptSp.pGamOffs (csrListOffs c.sp.lv.Γ) *
      Assn.list c.ptSp.pInV c.sp.lv.insideV.flatten * Assn.list c.ptSp.pInE c.sp.lv.insideE.flatten *
      Assn.list c.ptSp.pCoreE c.sp.lv.coreE.flatten * Assn.list c.ptSp.pCoreVTop c.sp.lv.coreVTop *
      Assn.list c.ptSp.pCoreETop c.sp.lv.coreETop *
      Assn.list c.ptSp.pGamTop (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []) *
      Assn.list c.ptSp.pDTopV (c.sp.D.getD (3 * c.idx.n + 1) ⟨[], []⟩).verts
    have hHead : lhRunSphereTabs c.idx c.cr c.rc c.rfA c.rfR c.ptSp =
        Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
        Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
        Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pYbA (c.sp.Yb 0) *
        Assn.list c.ptSp.pLamA (c.sp.Λ 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
        Assn.list c.ptSp.pYbB (c.sp.Yb 1) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) * spMid *
        lhRunChordTabs c.sp.W1 c.ptSp.w1 * lhRunChordTabs c.sp.W2 c.ptSp.w2 *
        lhRunChordTabs c.sp.W3 c.ptSp.w3 * lhRunChordTabs c.sp.W4 c.ptSp.w4 *
        lhRunChordTabs (c.sp.S1 0) c.ptSp.sA1 * lhRunChordTabs (c.sp.S2 0) c.ptSp.sA2 *
        lhRunChordTabs (c.sp.S1 1) c.ptSp.sB1 * lhRunChordTabs (c.sp.S2 1) c.ptSp.sB2 * spTail := by
      unfold lhRunSphereTabs; dsimp only [spMid, spTail]; simp only [← mul_assoc]
    refine ⟨Assn.list c.ptSp.pLamA (c.sp.Λ 0) * Assn.list c.ptSp.pLamB (c.sp.Λ 1) * spMid *
      Assn.list c.ptSp.w1.pPhi c.sp.W1.Φ * Assn.list c.ptSp.w2.pPhi c.sp.W2.Φ *
      Assn.list c.ptSp.w3.pPhi c.sp.W3.Φ * Assn.list c.ptSp.w4.pPhi c.sp.W4.Φ *
      Assn.list c.ptSp.sA1.pPhi (c.sp.S1 0).Φ * Assn.list c.ptSp.sA2.pPhi (c.sp.S2 0).Φ *
      Assn.list c.ptSp.sB1.pPhi (c.sp.S1 1).Φ * Assn.list c.ptSp.sB2.pPhi (c.sp.S2 1).Φ * spTail, ?_⟩
    rw [hHead]; unfold lhRunChordTabs
    exact mul_split_sp_skel _ _ _ _ _ _ _ _ spMid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ spTail
  rcases hRc c.idx.S.graph (c.rc 0) c.pr0 with ⟨Rr0, hRr0⟩
  rcases hRc c.idx.S.graph (c.rc 1) c.pr1 with ⟨Rr1, hRr1⟩
  rcases hSp with ⟨Rsp, hRsp⟩
  refine ⟨lhRunCropTabs c.idx c.ptCrop * lhRunRefineTabs c.idx c.cr c.rc c.ptRef *
    Rr0 * Rr1 * Rsp, ?_⟩
  have hRo : c.doSkelIn.skel.toEdgesIn.roTabs =
      Assn.list c.pr0.pDesc (c.pr0.desc (c.rc 0)) *
      Assn.list c.pr1.pDesc (c.pr1.desc (c.rc 1)) *
      Assn.list c.ptSp.pDesc (c.ptSp.desc c.idx c.sp) *
      Assn.list c.ptSp.pChDesc (c.ptSp.chDesc c.sp) *
      Assn.list c.pr0.pInX (c.rc 0).inX * Assn.list c.pr1.pInX (c.rc 1).inX *
      Assn.list c.pr0.pInY (c.rc 0).inY * Assn.list c.pr1.pInY (c.rc 1).inY *
      Assn.list c.ptSp.pXbA (c.sp.Xb 0) * Assn.list c.ptSp.pXbB (c.sp.Xb 1) *
      Assn.list c.ptSp.pYbA (c.sp.Yb 0) * Assn.list c.ptSp.pYbB (c.sp.Yb 1) * chNds := by
    unfold doSkelIn LhRunHostSkelIn.toEdgesIn LhRunHostSkelEdgesIn.roTabs
    dsimp only [chNds]; simp only [← mul_assoc]
  rw [hRo]
  unfold allTabs
  rw [hRr0, hRr1, hRsp]
  exact mul_split3_doSkel _ _ _ _ Rr0 _ _ _ Rr1 _ _ _ _ _ _ _ chNds Rsp

private lemma doSkel_arith (hp S w fl : ℕ) (hS : 12 ≤ S) (hfl : fl ≤ 4 * S)
    (hh : hp + (16 + 3203 * S) < 2 ^ w) :
    4 ≤ S ∧
    hp + 16 + 260 * S + 18 < 2 ^ w ∧
    hp + 16 + 260 * S + 18 + 8 < 2 ^ w ∧
    hp + 16 + 260 * S + 26 + 8 < 2 ^ w ∧
    66 < 2 ^ w ∧
    hp + 16 + 260 * S + 47 + 4 * S < 2 ^ w ∧
    hp + 16 + 260 * S + 34 + 13 < 2 ^ w ∧
    48 + 4 * fl ≤ 64 * S ∧
    64 * S + 4 < 2 ^ w ∧
    hp + 16 + (1 + 4 * (64 * S)) < 2 ^ w ∧
    hp + 16 + 260 * S + (143 + 4 * S + 4 * (64 * S)) < 2 ^ w ∧
    hp + 16 + 560 * S < 2 ^ w := by
  wr_omega

theorem LhRunHostCtx.doSkel_ok (c : LhRunHostCtx) {w : ℕ} (hP : c.Pre w) :
    c.doSkelIn.Ok w := by
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hP.hFacts
  have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
    have := hP.hHeap; unfold lhRunHostSpace at this; exact this
  have hL := hP.hFacts.hLists
  have hCrop := hP.hCrop
  have hRc0 := hP.hRc0
  have hRc1 := hP.hRc1
  have hSp := hP.hSp
  dsimp only [LhRunCropPtrs.Fits] at hCrop
  dsimp only [LhRunRectPtrs.Fits] at hRc0 hRc1
  dsimp only [LhRunSpherePtrs.Fits, LhRunChordPtrs.Fits] at hSp
  have hGnW : c.idx.S.graph.n < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hCrop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRc0S := lhRunHost_rcDesc_slots c.pr0 (c.rc 0)
  have hRc1S := lhRunHost_rcDesc_slots c.pr1 (c.rc 1)
  have hSpS := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
  have hChA := lhRunHost_chDesc_slotsA c.ptSp c.sp
  have hChB := lhRunHost_chDesc_slotsB c.ptSp c.sp
  have hCapFlat := (lhRunHostSize_bounds c.idx c.st).2.2.2.2.2.2.2
  have hEdgesOk : c.doSkelIn.skel.toEdgesIn.Ok := by
    dsimp only [LhRunHostSkelEdgesIn.Ok, doSkelIn, LhRunHostSkelIn.toEdgesIn,
      LhRunHostSkelIn.toSkelListsIn, LhRunHostSkelListsIn.toListsIn, LhRunHostSkelListsIn.ends]
    refine ⟨by simp [lhHostIdxs], by simp [lhHostCorners], ?_⟩
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.1, ?_⟩
    rcases hL with ⟨_, _, _, _, _, _, _, _, hL⟩
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.1, ?_⟩
    rcases hL with ⟨_, _, _, _, _, _, _, _, hL⟩
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.1, ?_⟩
    rcases hL with ⟨_, _, _, _, _, _, _, _, hL⟩
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCapFlat⟩
  have hFlLe : c.doSkelIn.skel.toEdgesIn.edges.flatten.length ≤ 4 * c.S :=
    lhRunHostSkelEdges_flatten_le_cap c.doSkelIn.skel.toEdgesIn hEdgesOk
  have hAr := doSkel_arith c.hp c.S w c.doSkelIn.skel.toEdgesIn.edges.flatten.length hS12 hFlLe hHeap
  have hSkelListsOk : c.doSkelIn.skel.toSkelListsIn.Ok w := by
    dsimp only [LhRunHostSkelListsIn.Ok, doSkelIn, LhRunHostSkelIn.toSkelListsIn,
      LhRunHostSkelListsIn.toListsIn, LhRunHostSkelListsIn.ends]
    refine ⟨hRc0S.1, hRc1S.1, hSpS.1, hChA.1,
      hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc0S.2.2.2.1, hRc0S.2.2.2.2.1,
      hRc0S.2.2.2.2.2.2.2.2.2.2.2.1, hRc0S.2.2.2.2.2.2.2.2.2.2.2.2,
      hRc1S.2.2.2.1, hRc1S.2.2.2.2.1,
      hRc1S.2.2.2.2.2.2.2.2.2.2.2.1, hRc1S.2.2.2.2.2.2.2.2.2.2.2.2,
      hChA.2.2.2.2.1, hChA.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hChB.2.2.2.1, hChB.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    rcases hL with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      hRc0.1, hRc1.1, hSp.1, hSp.2.1,
      hRc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hAr.2.1, hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.1⟩
  have hEdgesDesc : c.doSkelIn.skel.toEdgesIn.DescOk := by
    dsimp only [LhRunHostSkelEdgesIn.DescOk, doSkelIn, LhRunHostSkelIn.toEdgesIn]
    refine ⟨hRc0S.1, hRc1S.1, hSpS.1, hChA.1,
      hRc0S.2.2.2.2.2.2.2.2.2.2.2.1, hRc0S.2.2.2.2.2.2.2.2.2.2.2.2,
      hRc1S.2.2.2.2.2.2.2.2.2.2.2.1, hRc1S.2.2.2.2.2.2.2.2.2.2.2.2,
      hSpS.2.1, hSpS.2.2.1, hSpS.2.2.2.2.1, hSpS.2.2.2.2.2.1,
      hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.1, hChA.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hChB.2.2.2.1, hChB.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hChB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hEdgesFits : c.doSkelIn.skel.toEdgesIn.Fits w := by
    dsimp only [LhRunHostSkelEdgesIn.Fits, doSkelIn, LhRunHostSkelIn.toEdgesIn]
    refine ⟨hRc0.1, hRc1.1, hSp.1, hSp.2.1,
      hRc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hSp.2.2.1, hSp.2.2.2.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.2.2.1,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2,
      hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.2.1, hAr.2.2.2.2.2.2.1, hAr.2.2.2.2.1⟩
  have hCorW : ∀ u ∈ lhHostCorners c.doSkelIn.skel.toSkelListsIn.toListsIn, u + 1 < 2 ^ w := by
    intro u hu
    have hlt : u < c.idx.S.graph.n := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    exact Nat.lt_of_le_of_lt hlt hGnW
  have hFlW : ∀ u ∈ c.doSkelIn.skel.toEdgesIn.edges.flatten, u + 1 < 2 ^ w := by
    intro u hu
    have hlt : u < c.idx.S.graph.n := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu
    exact Nat.lt_of_le_of_lt hlt hGnW
  exact {
    hS4 := hAr.1
    hSkelOk := ⟨hSkelListsOk, hEdgesDesc, hEdgesOk, hEdgesFits,
      hAr.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.1, hCorW, hFlW,
      hAr.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.1, hAr.2.2.2.2.1⟩
    hpBOut := rfl
    hpScr := rfl
    hCapFlat := rfl
    hCapF := rfl
    hSliceW := hAr.2.2.2.2.2.2.2.2.2.2.2
  }

end

end MinorDecomp
