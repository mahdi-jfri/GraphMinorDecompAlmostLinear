/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts6
import MinorDecomp.Nest.BandAlgoLetterRunSphereChordOk
import MinorDecomp.Nest.BandAlgoGluePlanarRef
import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import MinorDecomp.Nest.BandAlgoGluePiece2
import MinorDecomp.Nest.BandAlgoLetterCrossDet
import MinorDecomp.Wram.FastArithHook

/-!
# Full-Terminal `lpChordLookup10` Agreement for Stage (d) (`BandAlgoLetterCrossRunSphereChordOk`)

Proves `lcRunSphChordOk_of_valid`: under `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and
`LcRunValidStrip idx st`, the 10-word-per-cell flat chord table `lcRunSphChordTab idx st` written
by Stage (d) (`lcRunSphere`) satisfies `LcRunSphChordOk idx st` (`BandAlgoLetterCrossRunTabs2.lean`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] lcRefineChordTabDet lcPieceCellRec
  letterCrossCropDet letterCrossRectDet letterCrossRefineDet letterCrossSphereDet

private lemma lcSphChordTab_lp_of_fvar
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (hup : LetterCrossPasteSpec cr rc2 rf sp)
    (hW1_otn : sp.W1.otn.length = rf.M_A.F) (hS1_otn : sp.S1.otn.length = rf.M_R.F)
    (hW2_otn : sp.W2.otn.length = rf.M_A.F) (hS2_otn : sp.S2.otn.length = rf.M_R.F)
    (hchA_lp :
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports,
        lpChordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F)
    (hchR_lp :
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        lpChordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F) :
    (lcRunSphChordTabOf cr rc2 rf sp).length = 10 * sp.sphCells.length ∧
    ∀ k < sp.sphCells.length,
      ∀ a ∈ (sp.sphCells.getD k emptyCell).ports, ∀ b ∈ (sp.sphCells.getD k emptyCell).ports,
      lpChordLookup10 (lcRunSphChordTabOf cr rc2 rf sp) k a b = sp.sphChord k a b := by
  obtain ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    hp1, hp2, hp3, hp4, _, _, _, hsphCells_eq, _, _, hsphChord_eq⟩ := hup
  wr_set f0 : ℕ → ℕ := fun y => l4 (l3 (l2 (r1f y)))
  wr_set f1 : ℕ → ℕ := fun y => l4 (l3 (r2f y))
  wr_set f2 : ℕ → ℕ := fun y => l4 (r3f y)
  wr_set f3 : ℕ → ℕ := fun y => r4f y
  wr_set mp0 := sp.W1.otn.map f0; wr_set mp1 := sp.S1.otn.map f1
  wr_set mp2 := sp.W2.otn.map f2; wr_set mp3 := sp.S2.otn.map f3
  wr_set chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
  wr_set chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
  wr_set R0 := (List.range cr.outerCells.length).filterMap
    (lcPieceCellRec cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA)
  wr_set R1 := (List.range rc2.rectCells.length).filterMap
    (lcPieceCellRec rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR)
  wr_set R2 := (List.range cr.outerCells.length).filterMap
    (lcPieceCellRec cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA)
  wr_set R3 := (List.range rc2.rectCells.length).filterMap
    (lcPieceCellRec rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR)
  wr_set o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
  wr_set o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
  wr_set o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
  wr_set o4 := lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
  have hpref : ∀ (O0 : List (Cell × ℕ × ℕ × List ℕ)) (cs : List Cell) (fAs fBs side mp srcCh : List ℕ),
      lcPieceRecPref O0 cs fAs fBs side mp srcCh cs.length =
        O0 ++ (List.range cs.length).filterMap (lcPieceCellRec cs fAs fBs side mp srcCh) := fun _ _ _ _ _ _ _ => rfl
  have ho4_eq : o4 = ((R0 ++ R1) ++ R2) ++ R3 := by
    dsimp only [o4, o3, o2, o1, R0, R1, R2, R3]
    rw [hpref, hpref, hpref, hpref, List.nil_append]
  have htab_eq : ((((R0 ++ R1) ++ R2) ++ R3).map (·.2.2.2)).flatten = lcRunSphChordTabOf cr rc2 rf sp := by
    rw [← ho4_eq]
    unfold lcRunSphChordTabOf; dsimp only
    rw [show lcPasteNDet _ sp.W1.piece 2 _ = (P1, l1, r1f) from hp1]
    rw [show lcPasteNDet P1 sp.S1.piece (l1 6) _ = (P2, l2, r2f) from hp2]
    rw [show lcPasteNDet P2 sp.W2.piece (l2 (l1 10)) _ = (P3, l3, r3f) from hp3]
    rw [show lcPasteNDet P3 sp.S2.piece (l3 (l2 (l1 14))) _ = (A_sph, l4, r4f) from hp4]
  have hmp_map : ∀ (otn : List ℕ) (f : ℕ → ℕ) (F : ℕ), otn.length = F →
      ∀ z < F, (otn.map f).getD z 0 = f (otn.getD z 0) := fun otn f F hF z hz => by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  wr_set K0 := lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side (fun z => f0 (sp.W1.otn.getD z 0)) rf.chordA
  wr_set K1 := lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side (fun z => f1 (sp.S1.otn.getD z 0)) rf.chordR
  wr_set K2 := lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side (fun z => f2 (sp.W2.otn.getD z 0)) rf.chordA
  wr_set K3 := lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side (fun z => f3 (sp.S2.otn.getD z 0)) rf.chordR
  have hp0 := letterSph_pieceRec_one_lpChord (fAs := rf.faceAs_A) (fBs := rf.faceBs_A)
    (side := sp.W1.side) (mp := mp0) (hmp_map sp.W1.otn f0 rf.M_A.F hW1_otn) hchA_lp
  have hp1' := letterSph_pieceRec_one_lpChord (fAs := rf.faceAs_R) (fBs := rf.faceBs_R)
    (side := sp.S1.side) (mp := mp1) (hmp_map sp.S1.otn f1 rf.M_R.F hS1_otn) hchR_lp
  have hp2' := letterSph_pieceRec_one_lpChord (fAs := rf.faceAs_A) (fBs := rf.faceBs_A)
    (side := sp.W2.side) (mp := mp2) (hmp_map sp.W2.otn f2 rf.M_A.F hW2_otn) hchA_lp
  have hp3' := letterSph_pieceRec_one_lpChord (fAs := rf.faceAs_R) (fBs := rf.faceBs_R)
    (side := sp.S2.side) (mp := mp3) (hmp_map sp.S2.otn f3 rf.M_R.F hS2_otn) hchR_lp
  have hAll := letterSph_cat4_lpChordLookup10 (R0 := R0) (R1 := R1) (R2 := R2) (R3 := R3)
    (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) hp0 hp1' hp2' hp3'
  have hKs_cells : sp.sphCells = (((K0 ++ K1) ++ K2) ++ K3).map (·.1) := hsphCells_eq
  have hKs_len : (((K0 ++ K1) ++ K2) ++ K3).length = sp.sphCells.length := by
    rw [hKs_cells, List.length_map]
  refine ⟨by rw [← htab_eq, hAll.1, hKs_len], fun k hk a ha b hb => ?_⟩
  have hkK : k < (((K0 ++ K1) ++ K2) ++ K3).length := hKs_len ▸ hk
  have hcell_k : sp.sphCells.getD k emptyCell =
      ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).1 := by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkK]
    simpa only [List.getElem_map] using List.getElem_of_eq hKs_cells hk
  rw [hcell_k] at ha hb
  have hsph_k : sp.sphChord k a b =
      ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    rw [hsphChord_eq]; rfl
  rw [← htab_eq, hsph_k]
  exact hAll.2 k hkK a ha b hb

private lemma lcRun_hChordsEx_otn_lens
    {idx : Lemma107Idx} {cr : LetterCrossCropDet} {rc2 : LetterCrossRectDet}
    {rf : LetterCrossRefineDet} {sp : LetterCrossSphereDet} {chTab : List ℕ} {S_sz : ℕ}
    (hF : LcRunSphereFactsOf idx cr rc2 rf sp chTab S_sz) :
    sp.W1.otn.length = rf.M_A.F ∧ sp.S1.otn.length = rf.M_R.F ∧
    sp.W2.otn.length = rf.M_A.F ∧ sp.S2.otn.length = rf.M_R.F := by
  rcases hF.hChordsEx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _,
    hW1o, _, _, hS1o, _, _, hW2o, _, _, hS2o, _⟩
  exact ⟨hW1o, hS1o, hW2o, hS2o⟩

public section

/-- **Stage (d) full-terminal chord-table agreement (`LcRunSphChordOk`)**: under `Lemma107Pre`,
`idx.ℓ = .crosscap`, and `LcRunValidStrip idx st`, `lcRunSphChordTab idx st` has `10 * |sphCells|`
words and `lpChordLookup10` matches `sp.sphChord` on every pair of terminals `(a, b)` of every cell
(including `a = b`). -/
theorem lcRunSphChordOk_of_valid (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterCrossStripOut}
    (hst : LcRunValidStrip idx st) :
    LcRunSphChordOk idx st := by
  have hF := lcRunSphereFacts_of_valid idx hℓ hpre hst
  obtain ⟨hn10, hs, hc_room, hK, cc, hValid⟩ := hst
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn10 hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn10 hs hc_room hK cc st hValid sc
  have hRefA := lcRunRefineFacts_annulus idx hn10 hs hc_room hK cc
  have hRefR := lcRunRefineFacts_rect idx hn10 hs hc_room hK cc st sc rc
  have hrfCh := lcRun_refineDet_chords (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
  have hup := letterCrossSphereDet_paste_unpack idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
  have hchA_lp :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports,
        lpChordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F := by
    dsimp only; intro k hk a ha b _
    have hnd : ((letterCrossCropDet idx).outerCells.getD k emptyCell).ports.Nodup := by
      rw [List.getD_eq_getElem _ _ hk]; exact (hRefA.hcells _ (List.getElem_mem hk)).1
    have heq : lpChordLookup10
        (lcRefineChordTabDet (letterCrossCropDet idx).M_out.F
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A
          (letterCrossCropDet idx).outerCells (letterCrossCropDet idx).outerCells.length) k a b =
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordA k a b := by
      rw [hrfCh.1]; exact lpChordLookup10_refineChordTab _ _ _ _ hk (Nat.ne_of_lt hk) (fun _ => ⟨ha, hnd⟩)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact letterSph_lpChordLookup10_lt_of_slots (hF.hOuterCells.2.2.2.2 k hk)
  have hchR_lp :
      let cr := letterCrossCropDet idx; let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        lpChordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F := by
    dsimp only; intro k hk a ha b _
    have hnd : ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.getD k emptyCell).ports.Nodup := by
      rw [List.getD_eq_getElem _ _ hk]; exact (hRefR.hcells _ (List.getElem_mem hk)).1
    have heq : lpChordLookup10
        (lcRefineChordTabDet (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R
          (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells
          (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length) k a b =
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordR k a b := by
      rw [hrfCh.2]; exact lpChordLookup10_refineChordTab _ _ _ _ hk (Nat.ne_of_lt hk) (fun _ => ⟨ha, hnd⟩)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact letterSph_lpChordLookup10_lt_of_slots (hF.hRectCells.2.2.2.2 k hk)
  have hOtn := lcRun_hChordsEx_otn_lens hF
  have hres := lcSphChordTab_lp_of_fvar (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)))
    hup hOtn.1 hOtn.2.1 hOtn.2.2.1 hOtn.2.2.2 hchA_lp hchR_lp
  exact ⟨hF.hSphMap.2.2.2.2.1, hF.hSphMap.2.2.2.2.2.1, le_of_eq hres.1.symm, hres.2⟩

end

end MinorDecomp
