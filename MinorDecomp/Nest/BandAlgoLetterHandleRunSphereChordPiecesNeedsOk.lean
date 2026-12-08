/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeeds
import MinorDecomp.Nest.BandAlgoLetterHandleCertChords
import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: The Chord Fields `ok` and `room` of `LhRunChordPiecesNeeds`

Proves `lhRunChordPiecesNeeds_ok_room`, establishing the two chord-level fields `ok` and `room`
of `LhRunChordPiecesNeeds w idx st` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesNeeds.lean`)
under the hypotheses of `LhRunChordPiecesNeedsOfPre`:

1. `lhRunChordOne_ok_room_of`: reduces both `LhRunChordOneOk w x` and `LhRunChordOneRoom x` for a
   single chord `x : LhRunChordOneIn` to a matching `LetterChord M f Ω` together with path, cell,
   and word-size bounds (using `lcBuildChordPiece_spec`, `lcRun_chord_piece_props`,
   `lcRun_nodup_faceLabs_length_le_F`, and `lcRun_edgeCellTab_lt`).
2. `lhRunChordPathsD_eq`: identifies the eight paths `lhRunChordPathsD idx st k` (`k < 8`) with
   `pathW1..pathW4`, `pathS1 0`, `pathS2 0`, `pathS1 1`, `pathS2 1` of `lhSetup hrun`.
3. `lhRunChordPiecesNeeds_ok_room`: combines `lhRun_refineChordTab_lookup`,
   `lcRun_tracePathDet_chord_congr`, `LetterHandleSetup.annChord_trace`,
   `LetterHandleSetup.chordS1_trace`, `LetterHandleSetup.chordS2_trace`, and `lhSpD_W1..lhSpD_S2`
   to discharge `(lhRunChordEightD idx st).Ok w` and `∀ k < 8, LhRunChordOneRoom _`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram
  MinorDecomp.LetterKind

private lemma hcyc_transport {M₁ M₂ : NodeMap} (hM : M₁ = M₂) {f₁ f₂ : ℕ} (hf : f₁ = f₂)
    (h1 : f₁ < M₁.F) (h2 : f₂ < M₂.F) (L i1 i2 : ℕ) (Φ : List ℕ)
    (h : M₁.toMap.IsCycle (lcChordCycleDet M₁ ⟨f₁, h1⟩ L i1 i2 Φ).1) :
    M₂.toMap.IsCycle (lcChordCycleDet M₂ ⟨f₂, h2⟩ L i1 i2 Φ).1 := by
  subst hM; subst hf; exact h

/-- Single-chord reduction: a matching `LetterChord M f Ω` together with path, cell, and word-size
bounds implies both `LhRunChordOneOk w x` and `LhRunChordOneRoom x`. -/
private theorem lhRunChordOne_ok_room_of {w : ℕ} {x : LhRunChordOneIn}
    {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {cs : List Cell}
    (hM : x.M = M) (hf : x.f = f.1) (hΩ : x.Ω = Ω) (hcs : x.cells = cs)
    (ch : LetterChord M f Ω)
    (htr1 : ch.Φ.map Fin.val = x.tr.1)
    (htr2 : ch.nds = x.tr.2)
    (hsub : ch.nds.Sublist x.P.verts)
    (hP : x.P.IsPathIn x.G {v | v < x.G.n} {e | e < x.G.m})
    (hP_edges : ∀ e ∈ x.P.edges, ∃ c ∈ cs, e ∈ c.edges)
    (hG_lt : x.G.n < 2 ^ w)
    (hcorner_lt : x.corner < x.G.n)
    (hMF_lt : 2 * M.F + 4 < 2 ^ w) :
    LhRunChordOneOk w x ∧ LhRunChordOneRoom x := by
  have hf_lt : x.f < x.M.F := by rw [hf, hM]; exact f.2
  have hpc_eq : x.pc = lcBuildChordPiece M f.1 Ω (ch.Φ.map Fin.val) ch.nds := by
    rw [LhRunChordOneIn.pc, hM, hf, hΩ, htr1, htr2]
  have hspec := lcBuildChordPiece_spec ch
  rw [← hpc_eq] at hspec
  obtain ⟨hm, -, ψ, -, hbdry⟩ := hspec
  obtain ⟨hcyc, hΩpos, hi1, hi2, hΦ_lt, hbdry_lt, hF_le, hotn_len, -, hside_len, hnds_ge2⟩ :=
    lcRun_chord_piece_props ch hpc_eq hm ψ hbdry
  have hpc_def : x.pc =
      let cyc := lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1
      let pl := lcPeelDet x.M cyc.1 cyc.2
      { Φ := x.tr.1, nds := x.tr.2, i1 := x.i1, i2 := x.i2,
        piece := pl.1, side := pl.2.1, otn := pl.2.2.1, bdry := pl.2.2.2 } := by
    simp only [LhRunChordOneIn.pc, lcBuildChordPiece, hf_lt, ↓reduceDIte]
    rfl
  have hpc_Φ : x.pc.Φ = x.tr.1 := by rw [hpc_def]
  have hpc_nds : x.pc.nds = x.tr.2 := by rw [hpc_def]
  have hpc_i1 : x.pc.i1 = x.i1 := by rw [hpc_def]
  have hpc_i2 : x.pc.i2 = x.i2 := by rw [hpc_def]
  have hpc_piece : x.pc.piece =
      (lcPeelDet x.M (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).1
        (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).2).1 := by
    rw [hpc_def]
  have hpc_side : x.pc.side =
      (lcPeelDet x.M (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).1
        (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).2).2.1 := by
    rw [hpc_def]
  have hpc_otn : x.pc.otn =
      (lcPeelDet x.M (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).1
        (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).2).2.2.1 := by
    rw [hpc_def]
  have hpc_bdry : x.pc.bdry =
      (lcPeelDet x.M (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).1
        (lcChordCycleDet x.M ⟨x.f, hf_lt⟩ x.Ω.length x.i1 x.i2 x.tr.1).2).2.2.2 := by
    rw [hpc_def]
  have hΩ_le_F : x.Ω.length ≤ M.F := by
    rw [hΩ]; exact lcRun_nodup_faceLabs_length_le_F ch.hΩ ch.hΩnd
  have hnds_len_pos : 0 < x.tr.2.length := by rw [← hpc_nds]; wr_omega
  have hget0_lt : x.tr.2.getD 0 0 < x.G.n := by
    rw [List.getD_eq_getElem _ _ hnds_len_pos]
    have hmem0 : x.tr.2[0]'hnds_len_pos ∈ ch.nds := by
      rw [htr2]; exact List.getElem_mem hnds_len_pos
    exact hP.2.2.2.1 _ (hsub.subset hmem0)
  have hgetL_lt : x.tr.2.getLastD 0 < x.G.n := by
    have hlast_idx : x.tr.2.length - 1 < x.tr.2.length := by wr_omega
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    have hmemL : x.tr.2[x.tr.2.length - 1]'hlast_idx ∈ ch.nds := by
      rw [htr2]; exact List.getElem_mem hlast_idx
    exact hP.2.2.2.1 _ (hsub.subset hmemL)
  have hi1' : x.i1 < x.Ω.length := by rw [← hpc_i1, hΩ]; exact hi1
  have hi2' : x.i2 < x.Ω.length := by rw [← hpc_i2, hΩ]; exact hi2
  have hΦ_len : x.pc.Φ.length ≤ x.P.verts.length := by
    have h1 : x.pc.Φ.length = ch.Φ.length := by rw [hpc_Φ, ← htr1, List.length_map]
    have h2 : ch.nds.length ≤ x.P.verts.length := hsub.length_le
    have h3 := ch.hlen
    wr_omega
  have hnds_len : x.pc.nds.length ≤ x.P.verts.length := by
    rw [hpc_nds, ← htr2]; exact hsub.length_le
  constructor
  · refine ⟨hf_lt, hP.2.2.1, ?_, ?_, ?_, hnds_len_pos, hi1', hi2', ?_, ?_, ?_, ?_, ?_, ?_,
      hget0_lt.trans hG_lt, hgetL_lt.trans hG_lt, by wr_omega, by wr_omega, by wr_omega, by rw [hM]; wr_omega⟩
    · intro v hv
      rw [LhRunChordOneIn.isNodeTab, lcRun_nodeMask_length]
      exact hP.2.2.2.1 v hv
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have he_lt : x.P.edges[j] < x.G.m := (hP.2.2.2.2 ⟨j, hj⟩).1
      obtain ⟨c, hc, _⟩ := hP_edges _ (List.getElem_mem hj)
      have hpos : 0 < x.cells.length := by
        rw [hcs]; exact List.length_pos_of_mem hc
      refine ⟨by rw [LhRunChordOneIn.edgeCellTab, lcRun_edgeCellTab_length]; exact he_lt, ?_⟩
      rw [LhRunChordOneIn.chordTab, lcRefineChordTabDet_length, LhRunChordOneIn.edgeCellTab]
      have hlt := lcRun_edgeCellTab_lt x.cells x.G.m x.P.edges[j] hpos
      wr_omega
    · rw [hΩ]; exact hΩpos
    · intro z hz; rw [hM]; exact hΦ_lt z (hpc_Φ ▸ hz)
    · rw [hM]; exact ch.hM
    · rw [hM]; exact ch.hχ
    · rw [hpc_i1, hpc_i2, hpc_Φ] at hcyc
      rw [hΩ]
      exact hcyc_transport hM.symm hf.symm f.2 hf_lt _ _ _ _ hcyc
    · rw [← hpc_bdry, ← hpc_piece]; exact hbdry_lt
    · rw [← hpc_piece, hM]; exact hF_le
  · unfold LhRunChordOneRoom lhRunChordOneSpace lhRunSphTraceChordSpace lhRunSphPeelEmitChordSpace
    rw [hM]
    wr_omega

/-- The eight paths `lhRunChordPathsD idx st k` (`k < 8`) agree with `pathW1..pathW4`, `pathS1 0`,
`pathS2 0`, `pathS1 1`, `pathS2 1` of `lhSetup hrun`. -/
private theorem lhRunChordPathsD_eq {idx : Lemma107Idx} {H : LetterHandlePre idx}
    {cc : LetterHandleCropCert H} {st : LetterHandleStripOut}
    {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
    (hrun : LetterHandleRunHit cc st run) :
    let su := lhSetup hrun
    lhRunChordPathsD idx st 0 = su.pathW1 ∧
    lhRunChordPathsD idx st 1 = su.pathW2 ∧
    lhRunChordPathsD idx st 2 = su.pathW3 ∧
    lhRunChordPathsD idx st 3 = su.pathW4 ∧
    lhRunChordPathsD idx st 4 = su.pathS1 0 ∧
    lhRunChordPathsD idx st 5 = su.pathS2 0 ∧
    lhRunChordPathsD idx st 6 = su.pathS1 1 ∧
    lhRunChordPathsD idx st 7 = su.pathS2 1 := by
  intro su
  have hlegX : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      (lhRadXDet idx (lhRcD idx st) φ k.1).subpath
        (lastIdxInMask (markListMask idx.S.graph.n
          (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
          (lhRadXDet idx (lhRcD idx st) φ k.1).verts)
        (bandCutDet (lhRadXDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask) =
      su.legX φ k := fun φ k => by
    have hc : lastIdxInMask (markListMask idx.S.graph.n
        (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
        (lhRadXDet idx (lhRcD idx st) φ k.1).verts = su.cyc.ax (letterEx idx.n) φ k :=
      letterHandle_contactX hrun su.cyc (letterEx idx.n) φ k
    rw [hc, lhSpD_fX hrun φ k, lhRadXDet_eq hrun φ k]
    rfl
  have hlegY : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      (lhRadYDet idx (lhRcD idx st) φ k.1).subpath
        (lastIdxInMask (markListMask idx.S.graph.n
          (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
          (lhRadYDet idx (lhRcD idx st) φ k.1).verts)
        (bandCutDet (lhRadYDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask) =
      su.legY φ k := fun φ k => by
    have hc : lastIdxInMask (markListMask idx.S.graph.n
        (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
        (lhRadYDet idx (lhRcD idx st) φ k.1).verts = su.cyc.ay (letterEx idx.n) φ k :=
      letterHandle_contactY hrun su.cyc (letterEx idx.n) φ k
    rw [hc, lhSpD_fY hrun φ k, lhRadYDet_eq hrun φ k]
    rfl
  have harcs : lhLevelArcsDet idx.S.graph.n idx.n (lhRadXDet idx (lhRcD idx st))
      (lhRadYDet idx (lhRcD idx st))
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)) (3 * idx.n + 2) =
      (su.cyc.arc1 (letterEx idx.n), su.cyc.arc2 (letterEx idx.n),
        su.cyc.arc3 (letterEx idx.n), su.cyc.arc4 (letterEx idx.n)) :=
    letterHandle_levelArcs hrun su.cyc (letterEx idx.n)
  have haS : 2 + (3 * idx.n + 2) = su.aS.1 := rfl
  have hbS : 8 * idx.n - 3 - (3 * idx.n + 2) = su.bS.1 := rfl
  have haS' : 3 * idx.n + 4 = su.aS.1 := by show 3 * idx.n + 4 = 2 + (3 * idx.n + 2); wr_omega
  have hbS' : 5 * idx.n - 5 = su.bS.1 := by show 5 * idx.n - 5 = 8 * idx.n - 3 - (3 * idx.n + 2); wr_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hbS, hlegX 1 su.aS, hlegX 0 su.bS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [hbS, hlegY 0 su.bS, hlegX 1 su.bS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hbS, hlegY 1 su.bS, hlegY 0 su.aS, harcs]; rfl
  · simp only [lhRunChordPathsD, lhRunChordPathWDet]
    rw [haS, hlegX 0 su.aS, hlegY 1 su.aS, harcs]; rfl
  · simp only [lhRunChordPathsD]
    rw [haS']; exact lhRailDet_eq hrun 0 su.aS
  · simp only [lhRunChordPathsD]
    rw [hbS']; exact congrArg Path.reverse (lhRailDet_eq hrun 0 su.bS)
  · simp only [lhRunChordPathsD]
    rw [haS']; exact lhRailDet_eq hrun 1 su.aS
  · simp only [lhRunChordPathsD]
    rw [hbS']; exact congrArg Path.reverse (lhRailDet_eq hrun 1 su.bS)

/-- **The chord fields `ok` and `room` of `LhRunChordPiecesNeeds`.** Under the hypotheses of
`LhRunChordPiecesNeedsOfPre`, the eight chords `lhRunChordEightD idx st` satisfy
`(lhRunChordEightD idx st).Ok w` and `∀ k < 8, LhRunChordOneRoom ((lhRunChordEightD idx st).chord k)`. -/
public theorem lhRunChordPiecesNeeds_ok_room
    (w : ℕ) (idx : Lemma107Idx) (st : LetterHandleStripOut) (pIn : LhRunInputPtrs)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs) (hp rem : ℕ)
    (hℓ : idx.ℓ = .handle) (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st)
    (_hpIn : pIn.Fits idx w) (_hpCr : pCr.Fits idx w)
    (_hpRc0 : pRc0.Fits idx.S.graph (lhRcD idx st 0) w)
    (_hpRc1 : pRc1.Fits idx.S.graph (lhRcD idx st 1) w)
    (_hpRf : pRf.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w)
    (hhp : hp + lhRunBuildChordPiecesSpace idx st + rem < 2 ^ w)
    (_hw128 : 128 < 2 ^ w) :
    (lhRunChordEightD idx st).Ok w ∧
      ∀ k < 8, LhRunChordOneRoom ((lhRunChordEightD idx st).chord k) := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem', hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  have hPF := lhRunSphPasteFacts_of idx hℓ hpre ⟨_, cc, M_CI0, rem', hhyp⟩
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  wr_set su := lhSetup hrun
  -- Word-size bounds from `hp + lhRunBuildChordPiecesSpace idx st + rem < 2 ^ w`.
  have hSpLt : lhRunBuildChordPiecesSpace idx st < 2 ^ w := by wr_omega
  unfold lhRunBuildChordPiecesSpace at hSpLt
  dsimp only at hSpLt
  have hGn_lt : idx.S.graph.n < 2 ^ w := by wr_omega
  have hFA_lt : 2 * su.msA.M'.F + 4 < 2 ^ w := by
    have hM := (lhRfA_meta hrun).1
    have : (lhRfA idx).M.F = su.msA.M'.F := congrArg (fun M : NodeMap => M.F) hM
    wr_omega
  have hFR_lt : ∀ φ : Fin 2, 2 * (su.msR φ).M'.F + 4 < 2 ^ w := fun φ => by
    fin_cases φ
    · have : (lhRfR idx st 0).M.F = (su.msR 0).M'.F :=
        congrArg (fun M : NodeMap => M.F) (lhRfR_meta hrun 0).1
      exact (by wr_omega : 2 * (su.msR 0).M'.F + 4 < 2 ^ w)
    · have : (lhRfR idx st 1).M.F = (su.msR 1).M'.F :=
        congrArg (fun M : NodeMap => M.F) (lhRfR_meta hrun 1).1
      exact (by wr_omega : 2 * (su.msR 1).M'.F + 4 < 2 ^ w)
  -- All eight corners lie below `idx.S.graph.n`.
  have hCor :
      (rc 0).xR < idx.S.graph.n ∧ (rc 1).xR < idx.S.graph.n ∧
      (rc 0).y1 < idx.S.graph.n ∧ (rc 1).y1 < idx.S.graph.n ∧
      (rc 0).x1 < idx.S.graph.n ∧ (rc 0).yR < idx.S.graph.n ∧
      (rc 1).x1 < idx.S.graph.n ∧ (rc 1).yR < idx.S.graph.n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact hPF.hCorners_lt _ (by simp [lhRunSphSkelCorners, rc])
  -- Chord table lookups agree with `rfA.chord` and `(rfR φ).chord`.
  have hsuA := lhRfA_meta hrun
  have hMout := lhCr_M_out hrun
  have hOC : cr.ring.outerCells = su.ext.rc.outerCells := lhCr_outerCells hrun
  have hchA_tab : ∀ k : Fin cr.ring.outerCells.length, ∀ a ∈ cr.ring.outerCells[k].ports,
      ∀ b ∈ cr.ring.outerCells[k].ports, a ≠ b →
      chordLookup10 (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
        cr.ring.outerCells.length) k.1 a b = rfA.chord k.1 a b := by
    have h1 := lhRun_refineChordTab_lookup su.msA
      (by have h0 := hsuA.1; dsimp only [rfA, lhRfA] at h0; rwa [hMout, hOC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hsuA.2 k).2.2 a ha b hb hab
        dsimp only [rfA, lhRfA] at h0; rwa [hMout, hOC] at h0)
      (fun c hc => (su.ext.rc.houterCells_props c hc).1)
    intro k a ha b hb hab
    have hk' : k.1 < su.ext.rc.outerCells.length := by rw [← hOC]; exact k.2
    have h1' := h1 ⟨k.1, hk'⟩ a (by simp only [← hOC]; exact ha)
      b (by simp only [← hOC]; exact hb) hab
    change chordLookup10 (lcRefineChordTabDet cr.ring.M_out.F
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).M cr.ring.outerCells
      cr.ring.outerCells.length) k.1 a b =
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).chord k.1 a b
    change chordLookup10 _ k.1 a b = _ at h1'
    generalize k.1 = kn at h1' ⊢
    dsimp only [cr]; rw [hMout, hOC]; exact h1'
  have hchR_tab : ∀ (φ : Fin 2) (k : Fin (rc φ).rectCells.length),
      ∀ a ∈ (rc φ).rectCells[k].ports, ∀ b ∈ (rc φ).rectCells[k].ports, a ≠ b →
      chordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
        (rc φ).rectCells.length) k.1 a b = (rfR φ).chord k.1 a b := by
    intro φ
    have hMR := (lhRcD_spec hrun φ).1
    have hRC : (rc φ).rectCells = liftRectCells su.ext.rc (su.prep.rect φ) :=
      (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props su.ext.rc (su.prep.rect φ)
    have h1 := lhRun_refineChordTab_lookup (su.msR φ)
      (by have h0 := hmeta.1; dsimp only [rfR, lhRfR] at h0; rwa [hMR, hRC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hmeta.2 k).2.2 a ha b hb hab
        dsimp only [rfR, lhRfR] at h0; rwa [hMR, hRC] at h0)
      (fun c hc => (hcsr_props c hc).1)
    intro k a ha b hb hab
    have hk' : k.1 < (liftRectCells su.ext.rc (su.prep.rect φ)).length := by
      rw [← hRC]; exact k.2
    have h1' := h1 ⟨k.1, hk'⟩ a (by simp only [← hRC]; exact ha)
      b (by simp only [← hRC]; exact hb) hab
    change chordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F
      (letterRefineDet (rc φ).M_rect (rc φ).rectCells).M (rc φ).rectCells
      (rc φ).rectCells.length) k.1 a b =
      (letterRefineDet (rc φ).M_rect (rc φ).rectCells).chord k.1 a b
    change chordLookup10 _ k.1 a b = _ at h1'
    generalize k.1 = kn at h1' ⊢
    dsimp only [rc]; rw [hMR, hRC]; exact h1'
  -- Table-based `tracePathDet` agrees with `rfA.chord` / `(rfR φ).chord` on valid paths.
  have hCA := letterAnnulus_cells su.ext.rc su.msA
  have htrA_eq : ∀ {Q : Path},
      Q.IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m} →
      (∀ e ∈ Q.edges, ∃ c ∈ su.ext.rc.outerCells, e ∈ c.edges) →
      tracePathDet Q (fun v => decide ((lcNodeMaskDet rfA.M idx.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet cr.ring.outerCells idx.S.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
          cr.ring.outerCells.length)) =
      tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord := by
    intro Q hQ hQe
    have hM := hsuA.1
    rw [← hM, ← hOC]
    refine lcRun_tracePathDet_chord_congr
      (hcells_edges := fun c hc e he => hCA.1 c (hOC ▸ hc) e he)
      (hcells_edisj := fun i j hij e hi hj => by
        have hmem_i : cr.ring.outerCells[i] ∈ su.ext.rc.outerCells := by
          rw [← hOC]; exact List.getElem_mem i.2
        obtain ⟨k, _, huniq⟩ := hCA.2.1 e ⟨cr.ring.outerCells[i], hmem_i, hi⟩
        have hi' : e ∈ (su.ext.rc.outerCells[i.1]'(hOC ▸ i.2)).edges := by
          simpa [hOC] using hi
        have hj' : e ∈ (su.ext.rc.outerCells[j.1]'(hOC ▸ j.2)).edges := by
          simpa [hOC] using hj
        have hfin : (⟨i.1, hOC ▸ i.2⟩ : Fin su.ext.rc.outerCells.length) = ⟨j.1, hOC ▸ j.2⟩ :=
          (huniq ⟨i.1, hOC ▸ i.2⟩ hi').trans (huniq ⟨j.1, hOC ▸ j.2⟩ hj').symm
        exact hij (Fin.ext (by simpa using congrArg Fin.val hfin)))
      (hcells_np := fun c hc v hv hn => hCA.2.2.1 c (hOC ▸ hc) v hv (hM ▸ hn))
      (hcells_sh := fun i j hij v hi hj => by
        rw [hM]
        exact hCA.2.2.2.1 ⟨i.1, hOC ▸ i.2⟩ ⟨j.1, hOC ▸ j.2⟩
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v
          (by simpa [hOC] using hi) (by simpa [hOC] using hj))
      hQ (fun e he => hOC ▸ hQe e he) hchA_tab
  have htrR_eq : ∀ (φ : Fin 2) {Q : Path},
      Q.IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m} →
      (∀ e ∈ Q.edges, ∃ c ∈ liftRectCells su.ext.rc (su.prep.rect φ), e ∈ c.edges) →
      tracePathDet Q (fun v => decide ((lcNodeMaskDet (rfR φ).M idx.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet (rc φ).rectCells idx.S.graph.m).getD e 0)
        (chordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
          (rc φ).rectCells.length)) =
      tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m)
        (rfR φ).chord := by
    intro φ Q hQ hQe
    have hCR := letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)
    have hM := (lhRfR_meta hrun φ).1
    have hRC : (rc φ).rectCells = liftRectCells su.ext.rc (su.prep.rect φ) :=
      (lhRcD_spec hrun φ).2.2.1
    rw [← hM, ← hRC]
    refine lcRun_tracePathDet_chord_congr
      (hcells_edges := fun c hc e he => hCR.1 c (hRC ▸ hc) e he)
      (hcells_edisj := fun i j hij e hi hj => by
        have hmem_i : (rc φ).rectCells[i] ∈ liftRectCells su.ext.rc (su.prep.rect φ) := by
          rw [← hRC]; exact List.getElem_mem i.2
        obtain ⟨k, _, huniq⟩ := hCR.2.1 e ⟨(rc φ).rectCells[i], hmem_i, hi⟩
        have hi' : e ∈ ((liftRectCells su.ext.rc (su.prep.rect φ))[i.1]'(hRC ▸ i.2)).edges := by
          simpa [hRC] using hi
        have hj' : e ∈ ((liftRectCells su.ext.rc (su.prep.rect φ))[j.1]'(hRC ▸ j.2)).edges := by
          simpa [hRC] using hj
        have hfin : (⟨i.1, hRC ▸ i.2⟩ : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length) =
            ⟨j.1, hRC ▸ j.2⟩ :=
          (huniq ⟨i.1, hRC ▸ i.2⟩ hi').trans (huniq ⟨j.1, hRC ▸ j.2⟩ hj').symm
        exact hij (Fin.ext (by simpa using congrArg Fin.val hfin)))
      (hcells_np := fun c hc v hv hn => hCR.2.2.1 c (hRC ▸ hc) v hv (hM ▸ hn))
      (hcells_sh := fun i j hij v hi hj => by
        rw [hM]
        exact hCR.2.2.2.1 ⟨i.1, hRC ▸ i.2⟩ ⟨j.1, hRC ▸ j.2⟩
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v
          (by simpa [hRC] using hi) (by simpa [hRC] using hj))
      hQ (fun e he => hRC ▸ hQe e he) (hchR_tab φ)
  -- The eight `LetterChord` witnesses (as in `lhChords_cert`).
  have hchA := fun k => ((lhRfA_meta hrun).2 k).2.2
  have hchR := fun φ k => ((lhRfR_meta hrun φ).2 k).2.2
  have ha := su.aS_inner
  have hb := su.bS_inner
  have hL := su.Ωc_length
  have o1 := su.offX_one
  have o2 := su.offY_zero
  have o3 := su.offY_one
  have pX0a := su.Xb_pos (su.wX_inX 0 ha); have pX0b := su.Xb_pos (su.wX_inX 0 hb)
  have pX1a := su.Xb_pos (su.wX_inX 1 ha); have pX1b := su.Xb_pos (su.wX_inX 1 hb)
  have pY0a := su.Yb_pos (su.wY_inY 0 ha); have pY0b := su.Yb_pos (su.wY_inY 0 hb)
  have pY1a := su.Yb_pos (su.wY_inY 1 ha); have pY1b := su.Yb_pos (su.wY_inY 1 hb)
  have mX0a := su.mem_Xb_of_inX (su.wX_inX 0 ha); have mX0b := su.mem_Xb_of_inX (su.wX_inX 0 hb)
  have mX1a := su.mem_Xb_of_inX (su.wX_inX 1 ha); have mX1b := su.mem_Xb_of_inX (su.wX_inX 1 hb)
  have mY0a := su.mem_Yb_of_inY (su.wY_inY 0 ha); have mY0b := su.mem_Yb_of_inY (su.wY_inY 0 hb)
  have mY1a := su.mem_Yb_of_inY (su.wY_inY 1 ha); have mY1b := su.mem_Yb_of_inY (su.wY_inY 1 hb)
  have iX0a := su.Ωc_idx_X mX0a; have iX0b := su.Ωc_idx_X mX0b
  have iX1a := su.Ωc_idx_X mX1a; have iX1b := su.Ωc_idx_X mX1b
  have iY0a := su.Ωc_idx_Y mY0a; have iY0b := su.Ωc_idx_Y mY0b
  have iY1a := su.Ωc_idx_Y mY1a; have iY1b := su.Ωc_idx_Y mY1b
  rw [su.offX_zero] at iX0a iX0b
  rw [o1] at iX1a iX1b
  rw [o2] at iY0a iY0b
  rw [o3] at iY1a iY1b
  have hΩ : ∀ {φ : Fin 2} {v : ℕ}, v ∈ su.Xb φ ∨ v ∈ su.Yb φ → v ∈ su.Ωc := fun h =>
    su.mem_Ωc.mpr (h.elim su.Xb_Ω su.Yb_Ω)
  obtain ⟨W1, t1, u1, -, -, -, s1, -⟩ := su.annChord_trace hchA su.pathW1_props
    (hΩ (Or.inl mX1a)) (hΩ (Or.inl mX0b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W2, t2, u2, -, -, -, s2, -⟩ := su.annChord_trace hchA su.pathW2_props
    (hΩ (Or.inr mY0b)) (hΩ (Or.inl mX1b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W3, t3, u3, -, -, -, s3, -⟩ := su.annChord_trace hchA su.pathW3_props
    (hΩ (Or.inr mY1b)) (hΩ (Or.inr mY0a)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W4, t4, u4, -, -, -, s4, -⟩ := su.annChord_trace hchA su.pathW4_props
    (hΩ (Or.inl mX0a)) (hΩ (Or.inr mY1a)) (by rw [letterSteps_of_gt (by wr_omega) (by wr_omega)]; wr_omega)
  choose S1 t5 u5 _ _ _ s5 _ using fun φ => su.chordS1_trace φ (hchR φ)
  choose S2 t6 u6 _ _ _ s6 _ using fun φ => su.chordS2_trace φ (hchR φ)
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := lhRunChordPathsD_eq hrun
  -- Helper for annulus chords (`k = 0..3`).
  have hAnnOne : ∀ {k : ℕ} {Q P₁ A P₂ : Path} {w₁ w₂ : ℕ}
      (ch : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc)
      (hPeq : ((lhRunChordEightD idx st).chord k).P = Q)
      (hMeq : ((lhRunChordEightD idx st).chord k).M = su.msA.M'.toNodeMap)
      (hfeq : ((lhRunChordEightD idx st).chord k).f = su.fa.1)
      (hΩeq : ((lhRunChordEightD idx st).chord k).Ω = su.Ωc)
      (hceq : ((lhRunChordEightD idx st).chord k).cells = su.ext.rc.outerCells)
      (hM0eq : ((lhRunChordEightD idx st).chord k).M0 = cr.ring.M_out)
      (hcs0 : ((lhRunChordEightD idx st).chord k).cells = cr.ring.outerCells)
      (hGeq : ((lhRunChordEightD idx st).chord k).G = idx.S.graph)
      (hQ : su.AnnProps Q w₁ w₂ P₁ A P₂)
      (ht1 : ch.Φ.map Fin.val = (tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord).1)
      (ht2 : ch.nds = (tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord).2)
      (hsub : ch.nds.Sublist Q.verts)
      (hcor : ((lhRunChordEightD idx st).chord k).corner < idx.S.graph.n)
      (hsp : (lhRunChordEightD idx st).pcs.getD k sp.W1 =
        lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc
          (tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
            (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord).1
          (tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
            (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord).2),
      (LhRunChordOneOk w ((lhRunChordEightD idx st).chord k) ∧
        ((lhRunChordEightD idx st).chord k).pc = (lhRunChordEightD idx st).pcs.getD k sp.W1) ∧
      LhRunChordOneRoom ((lhRunChordEightD idx st).chord k) := by
    intro k Q P₁ A P₂ w₁ w₂ ch hPeq hMeq hfeq hΩeq hceq hM0eq hcs0 hGeq hQ ht1 ht2 hsub hcor hsp
    have hQe : ∀ e ∈ Q.edges, ∃ c ∈ su.ext.rc.outerCells, e ∈ c.edges :=
      fun e he => hCA.2.2.2.2 e (hQ.2.2.2.2.2.1 e he)
    have htr : ((lhRunChordEightD idx st).chord k).tr =
        tracePathDet Q (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
          (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) rfA.chord := by
      unfold LhRunChordOneIn.tr LhRunChordOneIn.isNodeTab LhRunChordOneIn.edgeCellTab
        LhRunChordOneIn.chordTab
      have hM_rf : ((lhRunChordEightD idx st).chord k).M = rfA.M := by rw [hMeq, hsuA.1]
      rw [hPeq, hGeq, hM0eq, hcs0, hM_rf]
      exact htrA_eq hQ.1 hQe
    have hpc_eq : ((lhRunChordEightD idx st).chord k).pc =
        (lhRunChordEightD idx st).pcs.getD k sp.W1 := by
      rw [LhRunChordOneIn.pc, hMeq, hfeq, hΩeq, htr, hsp]
    have hOR := lhRunChordOne_ok_room_of hMeq hfeq hΩeq hceq ch
      (ht1.trans (congrArg Prod.fst htr).symm) (ht2.trans (congrArg Prod.snd htr).symm)
      (hPeq.symm ▸ hsub) (hGeq.symm ▸ hPeq.symm ▸ hQ.1)
      (fun e he => hQe e (hPeq ▸ he)) (hGeq.symm ▸ hGn_lt) (hGeq.symm ▸ hcor) hFA_lt
    exact ⟨⟨hOR.1, hpc_eq⟩, hOR.2⟩
  -- Helper for rectangle chords (`k = 4..7`).
  have hRectOne : ∀ {k : ℕ} (φ : Fin 2) {Q : Path}
      (ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ))
      (hPeq : ((lhRunChordEightD idx st).chord k).P = Q)
      (hMeq : ((lhRunChordEightD idx st).chord k).M = (su.msR φ).M'.toNodeMap)
      (hfeq : ((lhRunChordEightD idx st).chord k).f = (su.fr φ).1)
      (hΩeq : ((lhRunChordEightD idx st).chord k).Ω = su.Λ φ)
      (hceq : ((lhRunChordEightD idx st).chord k).cells = liftRectCells su.ext.rc (su.prep.rect φ))
      (hM0eq : ((lhRunChordEightD idx st).chord k).M0 = (rc φ).M_rect)
      (hcs0 : ((lhRunChordEightD idx st).chord k).cells = (rc φ).rectCells)
      (hGeq : ((lhRunChordEightD idx st).chord k).G = idx.S.graph)
      (hQ : Q.IsPathIn idx.S.graph {v | v < idx.S.graph.n} {e | e < idx.S.graph.m})
      (hQe : ∀ e ∈ Q.edges, ∃ c ∈ liftRectCells su.ext.rc (su.prep.rect φ), e ∈ c.edges)
      (ht1 : ch.Φ.map Fin.val = (tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (rfR φ).chord).1)
      (ht2 : ch.nds = (tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (rfR φ).chord).2)
      (hsub : ch.nds.Sublist Q.verts)
      (hcor : ((lhRunChordEightD idx st).chord k).corner < idx.S.graph.n)
      (hsp : (lhRunChordEightD idx st).pcs.getD k sp.W1 =
        lcBuildChordPiece (su.msR φ).M'.toNodeMap (su.fr φ).1 (su.Λ φ)
          (tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
            (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m)
            (rfR φ).chord).1
          (tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
            (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m)
            (rfR φ).chord).2),
      (LhRunChordOneOk w ((lhRunChordEightD idx st).chord k) ∧
        ((lhRunChordEightD idx st).chord k).pc = (lhRunChordEightD idx st).pcs.getD k sp.W1) ∧
      LhRunChordOneRoom ((lhRunChordEightD idx st).chord k) := by
    intro k φ Q ch hPeq hMeq hfeq hΩeq hceq hM0eq hcs0 hGeq hQ hQe ht1 ht2 hsub hcor hsp
    have htr : ((lhRunChordEightD idx st).chord k).tr =
        tracePathDet Q (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
          (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (rfR φ).chord := by
      unfold LhRunChordOneIn.tr LhRunChordOneIn.isNodeTab LhRunChordOneIn.edgeCellTab
        LhRunChordOneIn.chordTab
      have hM_rf : ((lhRunChordEightD idx st).chord k).M = (rfR φ).M := by
        rw [hMeq, (lhRfR_meta hrun φ).1]
      rw [hPeq, hGeq, hM0eq, hcs0, hM_rf]
      exact htrR_eq φ hQ hQe
    have hpc_eq : ((lhRunChordEightD idx st).chord k).pc =
        (lhRunChordEightD idx st).pcs.getD k sp.W1 := by
      rw [LhRunChordOneIn.pc, hMeq, hfeq, hΩeq, htr, hsp]
    have hOR := lhRunChordOne_ok_room_of hMeq hfeq hΩeq hceq ch
      (ht1.trans (congrArg Prod.fst htr).symm) (ht2.trans (congrArg Prod.snd htr).symm)
      (hPeq.symm ▸ hsub) (hGeq.symm ▸ hPeq.symm ▸ hQ)
      (fun e he => hQe e (hPeq ▸ he)) (hGeq.symm ▸ hGn_lt) (hGeq.symm ▸ hcor) (hFR_lt φ)
    exact ⟨⟨hOR.1, hpc_eq⟩, hOR.2⟩
  -- Prove both `Ok` and `room` simultaneously for all `k < 8`.
  have hAll : ∀ k < 8,
      (LhRunChordOneOk w ((lhRunChordEightD idx st).chord k) ∧
        ((lhRunChordEightD idx st).chord k).pc = (lhRunChordEightD idx st).pcs.getD k sp.W1) ∧
      LhRunChordOneRoom ((lhRunChordEightD idx st).chord k) := by
    intro k hk
    interval_cases k
    · exact hAnnOne W1 hp0 hsuA.1 (lhSpD_fa hrun) (lhSpD_Ωc hrun) hOC rfl rfl rfl
        su.pathW1_props t1 u1 s1 hCor.1 (lhSpD_W1 hrun)
    · exact hAnnOne W2 hp1 hsuA.1 (lhSpD_fa hrun) (lhSpD_Ωc hrun) hOC rfl rfl rfl
        su.pathW2_props t2 u2 s2 hCor.2.1 (lhSpD_W2 hrun)
    · exact hAnnOne W3 hp2 hsuA.1 (lhSpD_fa hrun) (lhSpD_Ωc hrun) hOC rfl rfl rfl
        su.pathW3_props t3 u3 s3 hCor.2.2.1 (lhSpD_W3 hrun)
    · exact hAnnOne W4 hp3 hsuA.1 (lhSpD_fa hrun) (lhSpD_Ωc hrun) hOC rfl rfl rfl
        su.pathW4_props t4 u4 s4 hCor.2.2.2.1 (lhSpD_W4 hrun)
    · have hS1p := su.rail_props 0 su.aS ha.1 ha.2
      have hCR := letterRect_cells su.ext.rc (su.prep.rect 0) (su.msR 0)
      exact hRectOne 0 (S1 0) hp4 (lhRfR_meta hrun 0).1 (lhRcD_spec hrun 0).2.1 (lhSpD_Λ hrun 0)
        (lhRcD_spec hrun 0).2.2.1 rfl rfl rfl hS1p.1
        (fun e he => hCR.2.2.2.2 e (hS1p.2.2.2.2.1 e he))
        (t5 0) (u5 0) (s5 0) hCor.2.2.2.2.1 (lhSpD_S1 hrun 0)
    · have hS2p := su.rail_props 0 su.bS hb.1 hb.2
      have hCR := letterRect_cells su.ext.rc (su.prep.rect 0) (su.msR 0)
      exact hRectOne 0 (S2 0) hp5 (lhRfR_meta hrun 0).1 (lhRcD_spec hrun 0).2.1 (lhSpD_Λ hrun 0)
        (lhRcD_spec hrun 0).2.2.1 rfl rfl rfl (Path.reverse_isPathIn hS2p.1)
        (fun e he => hCR.2.2.2.2 e
          (hS2p.2.2.2.2.1 e (by simpa [LetterHandleSetup.pathS2, Path.reverse] using he)))
        (t6 0) (u6 0) (s6 0) hCor.2.2.2.2.2.1 (lhSpD_S2 hrun 0)
    · have hS1p := su.rail_props 1 su.aS ha.1 ha.2
      have hCR := letterRect_cells su.ext.rc (su.prep.rect 1) (su.msR 1)
      exact hRectOne 1 (S1 1) hp6 (lhRfR_meta hrun 1).1 (lhRcD_spec hrun 1).2.1 (lhSpD_Λ hrun 1)
        (lhRcD_spec hrun 1).2.2.1 rfl rfl rfl hS1p.1
        (fun e he => hCR.2.2.2.2 e (hS1p.2.2.2.2.1 e he))
        (t5 1) (u5 1) (s5 1) hCor.2.2.2.2.2.2.1 (lhSpD_S1 hrun 1)
    · have hS2p := su.rail_props 1 su.bS hb.1 hb.2
      have hCR := letterRect_cells su.ext.rc (su.prep.rect 1) (su.msR 1)
      exact hRectOne 1 (S2 1) hp7 (lhRfR_meta hrun 1).1 (lhRcD_spec hrun 1).2.1 (lhSpD_Λ hrun 1)
        (lhRcD_spec hrun 1).2.2.1 rfl rfl rfl (Path.reverse_isPathIn hS2p.1)
        (fun e he => hCR.2.2.2.2 e
          (hS2p.2.2.2.2.1 e (by simpa [LetterHandleSetup.pathS2, Path.reverse] using he)))
        (t6 1) (u6 1) (s6 1) hCor.2.2.2.2.2.2.2 (lhSpD_S2 hrun 1)
  exact ⟨fun k hk => (hAll k hk).1, fun k hk => (hAll k hk).2⟩

end MinorDecomp
