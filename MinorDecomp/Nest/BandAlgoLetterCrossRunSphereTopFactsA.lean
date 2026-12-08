/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereMainFacts
import MinorDecomp.Nest.BandAlgoGluePiece2
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Top-Level Chords & Map Bridges (`BandAlgoLetterCrossRunSphereTopFactsA`)

Bridges `LcRunSphereFacts`, `LcRunSphSBoundsOf`, and the Stage (a)–(c) `.Fits` hypotheses into:
1. **Call 18b (`lcRunSphereChords`)**:
   - `lcRunSph_chords_out_eq`: identifies every banks/piece/ring-4 output of `lcRunSphBuildChordsIn`
     with the corresponding fields of `letterCrossSphereDet`.
   - `lcRunSph_chords_pre`: proves `LcRunSphereChordsPre w`.
2. **Calls 19–20 (`lcRunSphereMap`)**:
   - `lcRunSph_map_out_eq`: proves `LhRunPasteRingValid` and identifies `letterPasteRingDet` and
     `(u.cellsIn hEL).outRecs` with `sp.A_sph`, `sp.fOpen`, `sp.fOut`, `sp.sphCells`,
     `sp.sphFaceAs`, `sp.sphFaceBs`, `lcRunSphChordTab`, plus `4 * S` cell-size bounds.
   - `lcRunSph_map_pre`: proves `LcRunSphereMapPre w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Chords Output Identification and Precondition Bridge -/

section ChordsBridge

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunSphChordTab lcRunSphereSize lcRunStageSize
  lcRunSphereSpace lcRunSphereCost lcRunSphereTotalSpace lcRunRing4B4 letterPasteRingDet

private lemma lcBuildChordPiece_fields (M : NodeMap) (f : ℕ) (Ω Φ nds : List ℕ) :
    (lcBuildChordPiece M f Ω Φ nds).Φ = Φ ∧
    (lcBuildChordPiece M f Ω Φ nds).nds = nds ∧
    (lcBuildChordPiece M f Ω Φ nds).i1 = Ω.idxOf (nds.getD 0 0) ∧
    (lcBuildChordPiece M f Ω Φ nds).i2 = Ω.idxOf (nds.getLastD 0) := by
  unfold lcBuildChordPiece; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private lemma tracePathDet_lens (P : Path) (isN : ℕ → Bool) (ec : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :
    (tracePathDet P isN ec ch).1.length = (tracePathDet P isN ec ch).2.length - 1 ∧
    (tracePathDet P isN ec ch).2.length ≤ P.verts.length := by
  simp only [tracePathDet, List.length_map, List.length_range]
  exact ⟨trivial, (List.length_filter_le _ _).trans (by simp)⟩

private lemma list_getD_lt_of_mem {L : List ℕ} {nG : ℕ} (hL : ∀ x ∈ L, x < nG) (hn : 0 < nG)
    (k : ℕ) : L.getD k 0 < nG := by
  by_cases hlt : k < L.length
  · rw [List.getD_eq_getElem _ _ hlt]; exact hL _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact hn

private lemma lcChordPathDet_verts_lt (r1 : Path) (a1 f1 : ℕ) (arc : Path) (r2 : Path) (a2 f2 : ℕ)
    (nG : ℕ) (h1 : ∀ v ∈ r1.verts, v < nG) (h2 : ∀ v ∈ arc.verts, v < nG)
    (h3 : ∀ v ∈ r2.verts, v < nG) (hn : 0 < nG) :
    ∀ v ∈ (lcChordPathDet r1 a1 f1 arc r2 a2 f2).verts, v < nG := by
  have hsub : ∀ (P : Path) (a b : ℕ), (∀ v ∈ P.verts, v < nG) →
      ∀ v ∈ (P.subpath a b).verts, v < nG := by
    intro P a b hP v hv
    simp only [Path.subpath, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨k, _, rfl⟩
    exact list_getD_lt_of_mem hP hn (a + k)
  intro v hv
  unfold lcChordPathDet at hv
  simp only [Path.append, Path.reverse, List.mem_append, List.mem_reverse] at hv
  rcases hv with (hv | hv) | hv
  · exact hsub r1 a1 f1 h1 v hv
  · exact h2 v (List.mem_reverse.mp (List.mem_of_mem_tail hv))
  · exact hsub r2 a2 f2 h3 v (List.mem_of_mem_tail hv)

private lemma lcCycleArcAvoiding_verts_lt (C : Cycle) (u v : ℕ) (avoid : List ℕ) (nG : ℕ)
    (hC : ∀ x ∈ C.verts, x < nG) (hn : 0 < nG) :
    ∀ x ∈ (lcCycleArcAvoiding C u v avoid).verts, x < nG := by
  intro x hx
  unfold lcCycleArcAvoiding at hx
  dsimp only at hx
  split_ifs at hx <;>
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hx <;>
    rcases hx with ⟨d, _, rfl⟩ <;>
    exact list_getD_lt_of_mem hC hn _

private lemma lcRunSph_piece_valid_aux {w : ℕ}
    (x : TracePeelChordInput) (pPiece : ℕ) (b : PieceBufPtrs) (S : ℕ)
    (ch : LetterCrossChordDet)
    (hch : ch = lcBuildChordPiece x.M x.f x.Ω
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1
      (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
        (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2)
    (hPV : ∀ v ∈ x.P.verts, v < x.isNodeTab.length)
    (hPE : ∀ e ∈ x.P.edges, e < x.edgeCellTab.length ∧
      10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length)
    (hMV : x.M.IsValid) (hME : x.M.eulerChar = 2)
    (hCyc : x.M.toMap.IsCycle (lcChordCycleDet x.M ⟨x.f, x.hf⟩ x.Ω.length ch.i1 ch.i2 ch.Φ).1)
    (hOmPos : 0 < x.Ω.length) (hNdsPos : 0 < ch.nds.length)
    (hi1 : ch.i1 < x.Ω.length) (hi2 : ch.i2 < x.Ω.length)
    (hPhiLt : ∀ z ∈ ch.Φ, z < x.M.F)
    (hBdry : ch.bdry < ch.piece.F) (hPcF : ch.piece.F ≤ x.M.F)
    (hPVle : x.P.verts.length ≤ 4 * S) (hOmLe : x.Ω.length ≤ 4 * S + 4) (hFLe : x.M.F ≤ S)
    (hpPce : pPiece + 14 < 2 ^ w)
    (hpEnd : b.pPhi + lcRunChordPieceBlockSpace S < 2 ^ w)
    (hb : b = lcRunChordPieceBufPtrs b.pPhi S)
    (hTgt : x.target + 1 < 2 ^ w) (hUse : x.useT1 < 2 ^ w) :
    lcPieceBufValid w x pPiece b := by
  have hfl := lcBuildChordPiece_fields x.M x.f x.Ω
    (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).1
    (tracePathDet x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
      (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).2
  have htr := tracePathDet_lens x.P (fun v => decide (x.isNodeTab.getD v 0 ≠ 0))
    (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
  rw [← hch] at hfl
  rw [← hfl.1, ← hfl.2.1] at htr
  have hMod : (ch.i1 + x.Ω.length - ch.i2) % x.Ω.length < x.Ω.length := Nat.mod_lt _ hOmPos
  have hBlk : lcRunChordPieceBlockSpace S = 37 * S + 18 := rfl
  unfold lcPieceBufValid
  dsimp only
  rw [← hch, ← hfl.2.2.1, ← hfl.2.2.2, ← hfl.1, ← hfl.2.1]
  have hb_eq : b.pNds = b.pPhi + 4 * S ∧ b.pRing = b.pPhi + 8 * S ∧
      b.pCyc = b.pPhi + 12 * S + 4 ∧ b.pOnC = b.pPhi + 20 * S + 8 ∧
      b.pTank = b.pPhi + 21 * S + 8 ∧ b.pCycA = b.pPhi + 23 * S + 8 ∧
      b.pKept = b.pPhi + 31 * S + 12 ∧ b.pOTN = b.pPhi + 32 * S + 12 ∧
      b.pNT0 = b.pPhi + 33 * S + 12 ∧ b.pNT1 = b.pPhi + 34 * S + 12 ∧
      b.pNT2 = b.pPhi + 35 * S + 12 ∧ b.pNLab = b.pPhi + 36 * S + 12 ∧
      b.pMeta = b.pPhi + 37 * S + 12 := by
    rw [hb]; simp [lcRunChordPieceBufPtrs]
  refine ⟨hPV, hPE, hMV, hME, hCyc, hOmPos, hNdsPos, hi1, hi2, hPhiLt, hBdry, hPcF,
    by wr_omega, by wr_omega, hpPce, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hTgt, hUse⟩

private lemma lcRunSph_banks_valid_aux {w S pDescBuf pWork : ℕ}
    (x : CrossBanksInput) (bp : BanksBufPtrs)
    (hb : bp.pLOm = pWork ∧ bp.pXb = pWork + S ∧ bp.pYb = pWork + 2 * S + 2 ∧
      bp.pInG1 = pWork + 3 * S + 4 ∧ bp.pInG2 = pWork + 4 * S + 4 ∧
      bp.pOmC = pWork + 5 * S + 4 ∧ bp.pLam = pWork + 6 * S + 4 ∧
      bp.pBMeta = pWork + 10 * S + 8)
    (ha0 : (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.x1 + (x.inX.length + 2) ≤
      (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.y1)
    (hb0 : (x.Ω_g.rotate (x.Ω_g.idxOf x.x0)).idxOf x.y1 + (x.inY.length + 2) ≤ x.Ω_g.length)
    (hOm : x.Ω_g.length ≤ S) (_hX : x.inX.length ≤ S) (_hY : x.inY.length ≤ S)
    (hR : x.inR.length ≤ S) (hL : x.inL.length ≤ S)
    (hx0 : x.x0 < S) (hx1 : x.x1 < S) (hxR : x.xR < S) (hy1 : x.y1 < S) (hyR : x.yR < S)
    (hpOm : bp.pOmG + x.Ω_g.length < 2 ^ w) (hpX : bp.pInX + x.inX.length < 2 ^ w)
    (hpY : bp.pInY + x.inY.length < 2 ^ w) (hpR : bp.pInR + x.inR.length < 2 ^ w)
    (hpL : bp.pInL + x.inL.length < 2 ^ w)
    (hpD : pDescBuf + 24 < 2 ^ w) (hpW : pWork + 201 * S + 124 < 2 ^ w) :
    lcBanksValid w x pDescBuf bp := by
  unfold lcBanksValid; dsimp only
  refine ⟨ha0, hb0, hpD, hpOm, hpX, hpY, hpR, hpL,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma lcRunSph_paths_valid_aux {w S pPaths pChBuf pPrep pWork nG : ℕ}
    (x : CrossChordPathsInput) (pp : PathsBufPtrs)
    (hp : let pWP := pWork + 10 * S + 11
      pp.pCiV = pChBuf + 24 ∧ pp.pCiE = pChBuf + 24 + S ∧ pp.pOmM = pPrep ∧
      pp.pRingM = pWP ∧
      pp.pRXaV = pChBuf + 24 + 2 * S ∧ pp.pRXaE = pChBuf + 24 + 3 * S ∧
      pp.pRYaV = pChBuf + 24 + 4 * S ∧ pp.pRYaE = pChBuf + 24 + 5 * S ∧
      pp.pRXbV = pChBuf + 24 + 6 * S ∧ pp.pRXbE = pChBuf + 24 + 7 * S ∧
      pp.pRYbV = pChBuf + 24 + 8 * S ∧ pp.pRYbE = pChBuf + 24 + 9 * S ∧
      pp.pArcGV = pWP + S ∧ pp.pArcGE = pWP + 2 * S + 1 ∧
      pp.pArcWV = pWP + 3 * S + 1 ∧ pp.pArcWE = pWP + 4 * S + 2 ∧
      pp.pW1V = pWP + 5 * S + 2 ∧ pp.pW1E = pWP + 9 * S + 2 ∧
      pp.pW2V = pWP + 13 * S + 2 ∧ pp.pW2E = pWP + 17 * S + 2 ∧
      pp.pPLen = pWP + 21 * S + 2)
    (hnG : x.nG = nG) (hOmML : x.omMask.length = nG)
    (hCap : x.capW1V = 4 * S ∧ x.capW1E = 4 * S ∧ x.capW2V = 4 * S ∧ x.capW2E = 4 * S)
    (hCiEL : x.Ci.edges.length = x.Ci.verts.length) (hCiPos : 0 < x.Ci.verts.length)
    (hCiLe : x.Ci.verts.length ≤ S) (hnGLe : nG ≤ S)
    (hrXaV : x.radXa.verts.length ≤ S) (hrXaE : x.radXa.edges.length ≤ S)
    (hrYaV : x.radYa.verts.length ≤ S) (hrYaE : x.radYa.edges.length ≤ S)
    (hrXbV : x.radXb.verts.length ≤ S) (hrXbE : x.radXb.edges.length ≤ S)
    (hrYbV : x.radYb.verts.length ≤ S) (hrYbE : x.radYb.edges.length ≤ S)
    (hvXa : ∀ v ∈ x.radXa.verts, v < nG) (hvYa : ∀ v ∈ x.radYa.verts, v < nG)
    (hvXb : ∀ v ∈ x.radXb.verts, v < nG) (hvYb : ∀ v ∈ x.radYb.verts, v < nG)
    (hCore :
      let rMask := markListMask x.nG x.Ci.verts
      let axA := lastIdxInMask rMask x.radXa.verts; let ayA := lastIdxInMask rMask x.radYa.verts
      let axB := lastIdxInMask rMask x.radXb.verts; let ayB := lastIdxInMask rMask x.radYb.verts
      let fXA := bandCutDet x.radXa x.omMask; let fYA := bandCutDet x.radYa x.omMask
      let fXB := bandCutDet x.radXb x.omMask; let fYB := bandCutDet x.radYb x.omMask
      let uA := x.radXa.verts.getD axA 0; let vA := x.radYa.verts.getD ayA 0
      let uB := x.radXb.verts.getD axB 0; let vB := x.radYb.verts.getD ayB 0
      let arcG := lcCycleArcAvoiding x.Ci uB vA [uA, vB]
      let arcW := lcCycleArcAvoiding x.Ci vB uA [uB, vA]
      let pathW1 := lcChordPathDet x.radYa ayA fYA arcG x.radXb axB fXB
      let pathW2 := lcChordPathDet x.radXa axA fXA arcW x.radYb ayB fYB
      axA ≤ fXA ∧ fXA < x.radXa.verts.length ∧ fXA ≤ x.radXa.edges.length ∧
      ayA ≤ fYA ∧ fYA < x.radYa.verts.length ∧ fYA ≤ x.radYa.edges.length ∧
      axB ≤ fXB ∧ fXB < x.radXb.verts.length ∧ fXB ≤ x.radXb.edges.length ∧
      ayB ≤ fYB ∧ fYB < x.radYb.verts.length ∧ fYB ≤ x.radYb.edges.length ∧
      uA ∈ x.Ci.verts ∧ vA ∈ x.Ci.verts ∧ uB ∈ x.Ci.verts ∧ vB ∈ x.Ci.verts ∧
      pathW1.verts.length ≤ 4 * S ∧ pathW1.edges.length ≤ 4 * S ∧
      pathW2.verts.length ≤ 4 * S ∧ pathW2.edges.length ≤ 4 * S)
    (hpP : pPaths + 27 < 2 ^ w) (hpCh : pChBuf + 24 + 14 * S < 2 ^ w)
    (hpPr : pPrep + nG < 2 ^ w) (hpW : pWork + 201 * S + 124 < 2 ^ w) :
    lcPathsValid w x pPaths pp := by
  have hPtrs : pp.pCiV + x.Ci.verts.length < 2 ^ w ∧ pp.pCiE + x.Ci.verts.length < 2 ^ w ∧
      pp.pOmM + x.omMask.length < 2 ^ w ∧ pp.pRingM + x.nG < 2 ^ w ∧
      pp.pRXaV + x.radXa.verts.length < 2 ^ w ∧ pp.pRXaE + x.radXa.edges.length < 2 ^ w ∧
      pp.pRYaV + x.radYa.verts.length < 2 ^ w ∧ pp.pRYaE + x.radYa.edges.length < 2 ^ w ∧
      pp.pRXbV + x.radXb.verts.length < 2 ^ w ∧ pp.pRXbE + x.radXb.edges.length < 2 ^ w ∧
      pp.pRYbV + x.radYb.verts.length < 2 ^ w ∧ pp.pRYbE + x.radYb.edges.length < 2 ^ w ∧
      pp.pArcGV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcGE + x.Ci.verts.length < 2 ^ w ∧
      pp.pArcWV + x.Ci.verts.length + 1 < 2 ^ w ∧ pp.pArcWE + x.Ci.verts.length < 2 ^ w ∧
      pp.pW1V + x.capW1V < 2 ^ w ∧ pp.pW1E + x.capW1E < 2 ^ w ∧
      pp.pW2V + x.capW2V < 2 ^ w ∧ pp.pW2E + x.capW2E < 2 ^ w ∧
      pp.pPLen + 2 < 2 ^ w ∧ 2 * x.Ci.verts.length + 2 < 2 ^ w := by
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
    rcases hCap with ⟨hc1, hc2, hc3, hc4⟩
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      hc1, hc2, hc3, hc4, hOmML, hnG]
    clear hCore hvXa hvYa hvXb hvYb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 hc1 hc2 hc3 hc4 hOmML hnG hCiEL hCiPos
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  unfold lcPathsValid; dsimp only
  exact ⟨hCiEL, hCiPos,
    fun v hv => ⟨hnG ▸ hvXa v hv, hOmML ▸ hvXa v hv⟩,
    fun v hv => ⟨hnG ▸ hvYa v hv, hOmML ▸ hvYa v hv⟩,
    fun v hv => ⟨hnG ▸ hvXb v hv, hOmML ▸ hvXb v hv⟩,
    fun v hv => ⟨hnG ▸ hvYb v hv, hOmML ▸ hvYb v hv⟩,
    hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2.1, hCore.2.2.2.2.2.1,
    hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.1,
    hCore.2.2.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.2.2.2.1,
    hCore.2.2.2.2.2.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCap.1 ▸ hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCap.2.1 ▸ hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCap.2.2.1 ▸ hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCap.2.2.2 ▸ hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hpP, hPtrs⟩

private lemma lcRunSph_rails_valid_aux {w S pDescBuf pChBuf pPrep pWork nG mG : ℕ}
    (x : BuildChordPiecesInput) (rp : RailsBufPtrs) (mA mR : MapDescPtrs)
    (hr : let pWR := pWork + 31 * S + 15
      rp.pRaV = pChBuf + 24 + 10 * S ∧ rp.pRaE = pChBuf + 24 + 11 * S ∧
      rp.pRbV = pChBuf + 24 + 12 * S ∧ rp.pRbE = pChBuf + 24 + 13 * S ∧
      rp.pRbRV = pWR ∧ rp.pRbRE = pWR + S)
    (hmA : mA.pIN = pPrep + nG ∧ mA.pEC = pPrep + 2 * nG)
    (hmR : mR.pIN = pPrep + 2 * nG + mG ∧ mR.pEC = pPrep + 3 * nG + mG)
    (hRa1 : x.railA.edges.length + 1 = x.railA.verts.length)
    (hRb1 : x.railB.edges.length + 1 = x.railB.verts.length)
    (hRaV : x.railA.verts.length ≤ S) (_hRaE : x.railA.edges.length ≤ S)
    (hRbV : x.railB.verts.length ≤ S) (_hRbE : x.railB.edges.length ≤ S)
    (hINA : x.isNodeA.length = nG) (hECA : x.edgeCellA.length = mG)
    (hINR : x.isNodeR.length = nG) (hECR : x.edgeCellR.length = mG)
    (hpChA : mA.pCh + x.chordTabA.length < 2 ^ w)
    (hpAT0 : mA.pT0 + x.banks.M_A.F < 2 ^ w) (hpAT1 : mA.pT1 + x.banks.M_A.F < 2 ^ w)
    (hpAT2 : mA.pT2 + x.banks.M_A.F < 2 ^ w) (hpALb : mA.pLb + x.banks.M_A.F < 2 ^ w)
    (hpChR : mR.pCh + x.chordTabR.length < 2 ^ w)
    (hpRT0 : mR.pT0 + x.M_R.F < 2 ^ w) (hpRT1 : mR.pT1 + x.M_R.F < 2 ^ w)
    (hpRT2 : mR.pT2 + x.M_R.F < 2 ^ w) (hpRLb : mR.pLb + x.M_R.F < 2 ^ w)
    (hpD : pDescBuf + 76 < 2 ^ w) (hpCh : pChBuf + 24 + 14 * S < 2 ^ w)
    (hpPr : pPrep + 3 * nG + 2 * mG < 2 ^ w) (hpW : pWork + 201 * S + 124 < 2 ^ w) :
    lcRailsMapsValid w x (pDescBuf + 51) (pDescBuf + 60) (pDescBuf + 68) rp mA mR := by
  unfold lcRailsMapsValid
  refine ⟨hRa1, hRb1, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, hpChA, hpAT0, hpAT1, hpAT2, hpALb,
    by wr_omega, by wr_omega, hpChR, hpRT0, hpRT1, hpRT2, hpRLb⟩

private lemma lcRunSph_chords_ptr_bounds {w hp n nG mG S : ℕ}
    (hTot : hp + lcRunSphereTotalSpace n nG mG S < 2 ^ w) (hS11 : 11 ≤ S) :
    let pPrep := lcRunSphPrepPtr hp
    let pChBuf := lcRunSphChordsPtr hp n nG mG
    let pDescBuf := pChBuf + 24 + 14 * S
    let pWork := pDescBuf + 137
    let blk := lcRunChordPieceBlockSpace S
    pPrep + 3 * nG + 2 * mG + 8 * n < 2 ^ w ∧
    pPrep + 3 * nG + 2 * mG < 2 ^ w ∧
    pPrep + nG < 2 ^ w ∧
    pChBuf + lcRunSphereChordsSpace S < 2 ^ w ∧
    pChBuf + 24 + 14 * S < 2 ^ w ∧
    pDescBuf + 137 < 2 ^ w ∧
    pWork + 201 * S + 124 < 2 ^ w ∧
    (pWork + 33 * S + 15) + blk < 2 ^ w ∧
    (pWork + 33 * S + 15 + blk) + blk < 2 ^ w ∧
    (pWork + 33 * S + 15 + 2 * blk) + blk < 2 ^ w ∧
    (pWork + 33 * S + 15 + 3 * blk) + blk < 2 ^ w ∧
    8 * n < 2 ^ w ∧ 181 < 2 ^ w := by
  unfold lcRunSphereTotalSpace lcRunSphereChordsSpace lcRunSphereChordsCopySpace
    lcRunChordsWorkSpace at hTot
  unfold lcRunSphPrepPtr lcRunSphChordsPtr lcRunSphereChordsSpace
    lcRunSphereChordsCopySpace lcRunChordsWorkSpace lcRunChordPieceBlockSpace
  dsimp only
  wr_omega

private lemma lcRunSph_omc_len_aux {a b c a0 b0 S : ℕ}
    (ha0 : a0 + (a + 2) ≤ b0) (hb0 : b0 + (b + 2) ≤ c) (hc : c ≤ S) :
    a + 2 + min (b0 - (a0 + (a + 2))) (c - (a0 + (a + 2))) +
      (b + 2) + (c - (b0 + (b + 2)) + min a0 c) ≤ 4 * S + 4 := by wr_omega

private lemma lcRunSph_lam_len_aux {a b c d S : ℕ}
    (ha : a ≤ S) (hb : b ≤ S) (hc : c ≤ S) (hd : d ≤ S) :
    a + 2 + c + (b + 2) + d ≤ 4 * S + 4 := by wr_omega

private lemma lcRunSph_ro_ptrs_aux {pw S M : ℕ} (h : pw + 201 * S + 124 < M) :
    pw + 181 * S + 87 + 12 < M ∧
    pw + 181 * S + 87 + 12 + 8 < M ∧
    pw + 181 * S + 87 + 20 + 13 < M ∧
    pw + 181 * S + 87 + 33 + 20 * S < M ∧
    pw + 181 * S + 87 + 20 * S + 33 + 4 < M := by wr_omega

private lemma lcRunSph_pred_le {e v S : ℕ} (h1 : e + 1 = v) (h2 : v ≤ S) : e ≤ S := by wr_omega

private lemma crossRing4ListsInput_ext {a1 a2 a3 a4 : ℕ}
    {Xb1 Xb2 Yb1 Yb2 G1a G1b G2a G2b R L w1a w1b s1a s1b w2a w2b s2a s2b : List ℕ} {c : ℕ}
    (hXb : Xb1 = Xb2) (hYb : Yb1 = Yb2) (hG1 : G1a = G1b) (hG2 : G2a = G2b)
    (hw1 : w1a = w1b) (hs1 : s1a = s1b) (hw2 : w2a = w2b) (hs2 : s2a = s2b) :
    CrossRing4ListsInput.mk a1 a2 a3 a4 Xb1 Yb1 G1a G2a R L w1a s1a w2a s2a c =
    CrossRing4ListsInput.mk a1 a2 a3 a4 Xb2 Yb2 G1b G2b R L w1b s1b w2b s2b c := by
  subst hXb hYb hG1 hG2 hw1 hs1 hw2 hs2; rfl

@[expose] public section

/-- Identification of every boundaries, chord-piece, and cycle-4 output of `lcRunSphBuildChordsIn`
with the corresponding fields of `letterCrossSphereDet`. -/
theorem lcRunSph_chords_out_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hF : LcRunSphereFacts idx st) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let x := lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2
    let dA := twoPiecesADerived (buildChordPiecesTwoA x)
    let dR := twoPiecesRDerived (buildChordPiecesTwoR x)
    let inW1 := dA.2.2.2.2.1; let inW2 := dA.2.2.2.2.2
    let inS1 := dR.2.1; let inS2 := dR.2.2
    let rOut := buildChordPiecesRingOut x
    let rIn := runRing4Input rOut
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
    let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    let Xb := [rc2.x1] ++ rc2.inX ++ [rc2.xR]
    let Yb := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
    let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
    let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
    let Ωc := Xb ++ inG1 ++ Yb ++ inG2
    let Λ := Xb ++ rc2.inR ++ Yb.reverse ++ rc2.inL
    let fa := (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, hF.hMA_val.2.2⟩).1
    Xb = sp.Xb ∧ Yb = sp.Yb ∧ inG1 = sp.inG1 ∧ inG2 = sp.inG2 ∧
    Ωc = sp.Ωc ∧ Λ = sp.Λ ∧ fa = sp.fa ∧
    (let trW1 := tracePathDet inW1.P (fun v => decide (inW1.isNodeTab.getD v 0 ≠ 0))
       (fun e => inW1.edgeCellTab.getD e 0) (chordLookup10 inW1.chordTab)
     let trS1 := tracePathDet inS1.P (fun v => decide (inS1.isNodeTab.getD v 0 ≠ 0))
       (fun e => inS1.edgeCellTab.getD e 0) (chordLookup10 inS1.chordTab)
     let trW2 := tracePathDet inW2.P (fun v => decide (inW2.isNodeTab.getD v 0 ≠ 0))
       (fun e => inW2.edgeCellTab.getD e 0) (chordLookup10 inW2.chordTab)
     let trS2 := tracePathDet inS2.P (fun v => decide (inS2.isNodeTab.getD v 0 ≠ 0))
       (fun e => inS2.edgeCellTab.getD e 0) (chordLookup10 inS2.chordTab)
     lcBuildChordPiece inW1.M inW1.f inW1.Ω trW1.1 trW1.2 = sp.W1 ∧
     lcBuildChordPiece inS1.M inS1.f inS1.Ω trS1.1 trS1.2 = sp.S1 ∧
     lcBuildChordPiece inW2.M inW2.f inW2.Ω trW2.1 trW2.2 = sp.W2 ∧
     lcBuildChordPiece inS2.M inS2.f inS2.Ω trS2.1 trS2.2 = sp.S2 ∧
     trW1.1 = sp.W1.Φ ∧ trW1.2 = sp.W1.nds ∧
     trS1.1 = sp.S1.Φ ∧ trS1.2 = sp.S1.nds ∧
     trW2.1 = sp.W2.Φ ∧ trW2.2 = sp.W2.nds ∧
     trS2.1 = sp.S2.Φ ∧ trS2.2 = sp.S2.nds ∧
     lcPieceMeta inW1 = [sp.W1.i1, sp.W1.i2, sp.W1.piece.F, sp.W1.bdry, rOut.g0, sp.W1.nds.length] ∧
     lcPieceMeta inS1 = [sp.S1.i1, sp.S1.i2, sp.S1.piece.F, sp.S1.bdry, rOut.g1, sp.S1.nds.length] ∧
     lcPieceMeta inW2 = [sp.W2.i1, sp.W2.i2, sp.W2.piece.F, sp.W2.bdry, rOut.g2, sp.W2.nds.length] ∧
     lcPieceMeta inS2 = [sp.S2.i1, sp.S2.i2, sp.S2.piece.F, sp.S2.bdry, rOut.g3, sp.S2.nds.length] ∧
     rOut.g0 = (if h : sp.W1.bdry < sp.W1.piece.F then
       lcGlueFlagVal sp.W1.piece ⟨sp.W1.bdry, h⟩ sp.W1.piece.F rc2.xR 0 else 0) ∧
     rOut.g1 = (if h : sp.S1.bdry < sp.S1.piece.F then
       lcGlueFlagVal sp.S1.piece ⟨sp.S1.bdry, h⟩ sp.S1.piece.F rc2.y1 0 else 0) ∧
     rOut.g2 = (if h : sp.W2.bdry < sp.W2.piece.F then
       lcGlueFlagVal sp.W2.piece ⟨sp.W2.bdry, h⟩ sp.W2.piece.F rc2.x1 1 else 0) ∧
     rOut.g3 = (if h : sp.S2.bdry < sp.S2.piece.F then
       lcGlueFlagVal sp.S2.piece ⟨sp.S2.bdry, h⟩ sp.S2.piece.F rc2.yR 1 else 0) ∧
     rIn = ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
       sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * lcRunSphereSize idx st⟩) := by
  have hbk := hF.hBanks
  have hch := hF.hChordsEx
  have hgr := hF.hg_room
  have hXb : [((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
      [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR] =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Xb := hbk.2.2.2.2.2.2.2.1.symm
  have hYb : [((letterCrossRectDet idx (letterCrossCropDet idx) st)).y1] ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.reverse ++
      [(letterCrossRectDet idx (letterCrossCropDet idx) st).yR] =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb := hbk.2.2.2.2.2.2.2.2.1.symm
  have hG1 : (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
      (letterCrossCropDet idx).x0)).drop
      (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).idxOf
        (letterCrossRectDet idx (letterCrossCropDet idx) st).x1 +
        ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
          (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
          [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]).length)).take
      (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).idxOf
        (letterCrossRectDet idx (letterCrossCropDet idx) st).y1 -
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).x1 +
          ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
            (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
            [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]).length)) =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG1 := by
    rw [hXb]; exact hbk.2.2.2.2.2.2.2.2.2.1.symm
  have hG2 : (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
      (letterCrossCropDet idx).x0)).drop
      (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).idxOf
        (letterCrossRectDet idx (letterCrossCropDet idx) st).y1 +
        ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).y1] ++
          (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.reverse ++
          [(letterCrossRectDet idx (letterCrossCropDet idx) st).yR]).length)) ++
      (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).take
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).x1)) =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).inG2 := by
    rw [hYb]; exact hbk.2.2.2.2.2.2.2.2.2.2.1.symm
  have hOmC : ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
      [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]) ++
      (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).drop
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).x1 +
          ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
            (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
            [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]).length)).take
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).y1 -
          (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
            (letterCrossCropDet idx).x0)).idxOf
            (letterCrossRectDet idx (letterCrossCropDet idx) st).x1 +
            ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
              (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
              [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]).length)) ++
      ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).y1] ++
        (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.reverse ++
        [(letterCrossRectDet idx (letterCrossCropDet idx) st).yR]) ++
      ((((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
        (letterCrossCropDet idx).x0)).drop
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).y1 +
          ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).y1] ++
            (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.reverse ++
            [(letterCrossRectDet idx (letterCrossCropDet idx) st).yR]).length)) ++
        (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossCropDet idx).x0)).take
          (((letterCrossCropDet idx).Ω_g.rotate ((letterCrossCropDet idx).Ω_g.idxOf
            (letterCrossCropDet idx).x0)).idxOf
            (letterCrossRectDet idx (letterCrossCropDet idx) st).x1))) =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Ωc := by
    rw [hG1, hG2, hXb, hYb]; exact hbk.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hLam : ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).x1] ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inX ++
      [(letterCrossRectDet idx (letterCrossCropDet idx) st).xR]) ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inR ++
      ([((letterCrossRectDet idx (letterCrossCropDet idx) st)).y1] ++
        (letterCrossRectDet idx (letterCrossCropDet idx) st).inY.reverse ++
        [(letterCrossRectDet idx (letterCrossCropDet idx) st).yR]).reverse ++
      (letterCrossRectDet idx (letterCrossCropDet idx) st).inL =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Λ := by
    rw [hXb, hYb]; exact hbk.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hfa : ((letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.faceStep^[
        (letterCrossCropDet idx).Ω_g.idxOf
          (letterCrossRectDet idx (letterCrossCropDet idx) st).x1]
      ⟨(letterCrossCropDet idx).hole_out, hF.hMA_val.2.2⟩).1 =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).fa :=
    hbk.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hCiEq : (if h : (letterCrossCropDet idx).g + 1 + (3 * idx.n + 2) < idx.s then
      idx.C ⟨(letterCrossCropDet idx).g + 1 + (3 * idx.n + 2), h⟩ else ⟨[], []⟩) =
      idx.C ⟨(letterCrossCropDet idx).g + 1 + (3 * idx.n + 2), by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hChEq := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only
  have hW1 : lcBuildChordPiece (twoPiecesADerived (buildChordPiecesTwoA
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.M
      (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.f
      (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.Ω
      (tracePathDet (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.P
        (fun v => decide ((twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.chordTab)).1
      (tracePathDet (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.P
        (fun v => decide ((twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.chordTab)).2 =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).W1 := by
    dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
    rw [hOmC, hfa, hCiEq]; exact hChEq.1.symm
  have hS1 : lcBuildChordPiece (twoPiecesRDerived (buildChordPiecesTwoR
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.M
      (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.f
      (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.Ω
      (tracePathDet (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.P
        (fun v => decide ((twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.chordTab)).1
      (tracePathDet (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.P
        (fun v => decide ((twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.chordTab)).2 =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).S1 := by
    dsimp only [twoPiecesRDerived, buildChordPiecesTwoR, lcRunSphBuildChordsIn]
    rw [hLam]; exact hChEq.2.1.symm
  have hW2 : lcBuildChordPiece (twoPiecesADerived (buildChordPiecesTwoA
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.M
      (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.f
      (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.Ω
      (tracePathDet (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.P
        (fun v => decide ((twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.chordTab)).1
      (tracePathDet (twoPiecesADerived (buildChordPiecesTwoA
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.P
        (fun v => decide ((twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.chordTab)).2 =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).W2 := by
    dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
    rw [hOmC, hfa, hCiEq]; exact hChEq.2.2.1.symm
  have hS2 : lcBuildChordPiece (twoPiecesRDerived (buildChordPiecesTwoR
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.M
      (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.f
      (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.Ω
      (tracePathDet (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.P
        (fun v => decide ((twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.chordTab)).1
      (tracePathDet (twoPiecesRDerived (buildChordPiecesTwoR
        (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.P
        (fun v => decide ((twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.isNodeTab.getD v 0 ≠ 0))
        (fun e => (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.edgeCellTab.getD e 0)
        (chordLookup10 (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.chordTab)).2 =
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).S2 := by
    dsimp only [twoPiecesRDerived, buildChordPiecesTwoR, lcRunSphBuildChordsIn]
    rw [hLam]; exact hChEq.2.2.2.1.symm
  have hPieceProj : ∀ {M f Ω Φ nds ch}, lcBuildChordPiece M f Ω Φ nds = ch →
      ch.Φ = Φ ∧ ch.nds = nds ∧ ch.i1 = Ω.idxOf (nds.getD 0 0) ∧ ch.i2 = Ω.idxOf (nds.getLastD 0) := by
    intro M f Ω Φ nds ch h; subst h; exact lcBuildChordPiece_fields M f Ω Φ nds
  have hfW1 := hPieceProj hW1
  have hfS1 := hPieceProj hS1
  have hfW2 := hPieceProj hW2
  have hfS2 := hPieceProj hS2
  refine ⟨hXb, hYb, hG1, hG2, hOmC, hLam, hfa,
    hW1, hS1, hW2, hS2,
    hfW1.1.symm, hfW1.2.1.symm, hfS1.1.symm, hfS1.2.1.symm,
    hfW2.1.symm, hfW2.2.1.symm, hfS2.1.symm, hfS2.2.1.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lcPieceMeta; dsimp only; rw [hW1, hfW1.2.1]
  · unfold lcPieceMeta; dsimp only; rw [hS1, hfS1.2.1]
  · unfold lcPieceMeta; dsimp only; rw [hW2, hfW2.2.1]
  · unfold lcPieceMeta; dsimp only; rw [hS2, hfS2.2.1]
  · unfold lcPieceGlue; dsimp only; rw [hW1]; rfl
  · unfold lcPieceGlue; dsimp only; rw [hS1]; rfl
  · unfold lcPieceGlue; dsimp only; rw [hW2]; rfl
  · unfold lcPieceGlue; dsimp only; rw [hS2]; rfl
  · unfold runRing4Input buildChordPiecesRingOut
    dsimp only [lcRunSphBuildChordsIn]
    exact crossRing4ListsInput_ext hXb hYb hG1 hG2
      hfW1.2.1.symm hfS1.2.1.symm hfW2.2.1.symm hfS2.2.1.symm

private lemma lcRunSph_chords_idxs_lt {s K r n g jA jB nc q : ℕ}
    (hgr : g + 3 * n + 3 < s) (h2r : 2 * r ≤ K) (hjA : jA < r) (hjB : jB < r)
    (hq : q ∈ [9 + (g + 1 + (3 * n + 2)), 9 + s + (g + 1 + (3 * n + 2)),
        9 + 2 * s + jA, 9 + 2 * s + K + jA,
        9 + 2 * s + r + jA, 9 + 2 * s + K + r + jA,
        9 + 2 * s + jB, 9 + 2 * s + K + jB,
        9 + 2 * s + r + jB, 9 + 2 * s + K + r + jB]) :
    q < 9 + 3 * s + 2 * K + nc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega

/-- Precondition bridge for Call 18b (`lcRunSphereChordsSpec`). -/
theorem lcRunSph_chords_pre (w : ℕ) (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hIn : ptIn.Fits idx w) (hCr : ptCrop.Fits idx w)
    (hRc : ptRect.Fits idx st w) (hRf : ptRef.Fits idx st w)
    (hHp : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    LcRunSphereChordsPre w (lcRunSphChordsIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      ptIn.cylPtr ptCrop.pDesc ptRect.pDesc ptRef.pDesc
      (lcRunSphPrepPtr hp) (lcRunSphChordsPtr hp idx.n nG mG)
      ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL ptRect.pSelAll ptRect.pRailsS
      ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
      ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR := by
  have hS := lcRunSph_S_basic idx st hF
  have hB := lcRunSph_ring4_and_paths_le_S idx st hF
  have hSp := lcRunSph_space_le idx st hF
  have hOut := lcRunSph_chords_out_eq idx st hF
  have hn10 := hF.hn10; have hs := hF.hs; have h2r := hF.h2r_K; have hgr := hF.hg_room
  have hsel := hF.hSelAll; have hrails := hF.hRailsS; have hbk := hF.hBanks
  have hch := hF.hChordsEx; have hCB := hF.hCylBounds
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set nG := idx.S.graph.n; wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  wr_set pPrep := lcRunSphPrepPtr hp
  wr_set pChBuf := lcRunSphChordsPtr hp idx.n nG mG
  wr_set pDescBuf := pChBuf + 24 + 14 * S
  wr_set pWork := pDescBuf + 137
  have hTotLt : hp + lcRunSphereTotalSpace idx.n nG mG S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hSp hp) (Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) hHp)
  obtain ⟨hPrep8n, hPrepBase, hPrepNG, hBufLt, hChBufEnd, hDescEnd, hWork201,
      hBlk0, hBlk1, hBlk2, hBlk3, h8n, h181⟩ :=
    lcRunSph_chords_ptr_bounds hTotLt hS.1
  have hPrepLt : pPrep + 3 * nG + 2 * mG + rc2.rails_S.length < 2 ^ w := hrails.1.symm ▸ hPrep8n
  have hDesc24 : pDescBuf + 24 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc51 : pDescBuf + 24 + 27 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc76 : pDescBuf + 76 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc90 : pDescBuf + 76 + 14 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc104 : pDescBuf + 90 + 14 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc118 : pDescBuf + 104 + 14 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc132 : pDescBuf + 118 + 14 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hDescEnd
  have hDesc137 : pDescBuf + 132 + 5 < 2 ^ w := hDescEnd
  have h27Lt : 27 < 2 ^ w := Nat.lt_of_le_of_lt (by decide) h181
  have hjA : rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r := hsel.2 _ (by wr_omega)
  have hjB : rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r := hsel.2 _ (by wr_omega)
  have hjA_K : rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K := by wr_omega
  have hjA_rK : idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K := by wr_omega
  have hjB_K : rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K := by wr_omega
  have hjB_rK : idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K := by wr_omega
  have hLsLen : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length =
      9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hPartEq : ∀ (ls : List (List ℕ)) (q : ℕ), q < ls.length →
      (ls.getD q []).length ≤ (encParts ls).length := by
    intro ls q hq
    have h1 := partStart_add_le ls hq
    have h2 : partStart ls q + (ls.getD q []).length ≤ (encParts ls).length := h1
    wr_omega
  have hEncCyl : encParts (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) = idx.cylEnc := rfl
  have hCiEq : (if h : cr.g + 1 + (3 * idx.n + 2) < idx.s then
      idx.C ⟨cr.g + 1 + (3 * idx.n + 2), h⟩ else ⟨[], []⟩) =
      idx.C ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hrXaEq : (if h : rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hrYaEq : (if h : idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hrXbEq : (if h : rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hrYbEq : (if h : idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) =
      idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, by wr_omega⟩ :=
    dite_eq_left_of_eq_true (eq_true (by wr_omega))
  have hLsRingV : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD
      (9 + cr.g + 1 + (3 * idx.n + 2)) [] =
      (idx.C ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩).verts := by
    have := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩
    simpa [Nat.add_assoc] using this
  have hLsRingE : (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD
      (9 + idx.s + cr.g + 1 + (3 * idx.n + 2)) [] =
      (idx.C ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩).edges := by
    have := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩
    simpa [Nat.add_assoc] using this
  have hLsRayV : ∀ (k : ℕ) (hk : k < idx.K),
      (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 2 * idx.s + k) [] =
      (idx.P ⟨k, hk⟩).verts := fun k hk =>
    cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have hLsRayE : ∀ (k : ℕ) (hk : k < idx.K),
      (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 2 * idx.s + idx.K + k) [] =
      (idx.P ⟨k, hk⟩).edges := fun k hk =>
    cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have hDescCr : (lcRunCropDesc idx ptCrop).length = 46 ∧
      (lcRunCropDesc idx ptCrop)[0]! = ptCrop.pOmG ∧
      (lcRunCropDesc idx ptCrop)[26]! = cr.g ∧
      (lcRunCropDesc idx ptCrop)[27]! = cr.x0 ∧
      (lcRunCropDesc idx ptCrop)[32]! = cr.hole_out ∧
      (lcRunCropDesc idx ptCrop)[33]! = cr.Ω_g.length := by
    simp [lcRunCropDesc, cr]
  have hDescRc : (lcRunRectDesc idx st ptRect).length = 38 ∧
      (lcRunRectDesc idx st ptRect)[2]! = ptRect.pSelAll ∧
      (lcRunRectDesc idx st ptRect)[3]! = ptRect.pRailsS ∧
      (lcRunRectDesc idx st ptRect)[18]! = ptRect.pInX ∧
      (lcRunRectDesc idx st ptRect)[19]! = ptRect.pInR ∧
      (lcRunRectDesc idx st ptRect)[20]! = ptRect.pInY ∧
      (lcRunRectDesc idx st ptRect)[21]! = ptRect.pInL ∧
      (lcRunRectDesc idx st ptRect)[25]! = rc2.f_rect ∧
      (lcRunRectDesc idx st ptRect)[30]! = rc2.x1 ∧
      (lcRunRectDesc idx st ptRect)[31]! = rc2.xR ∧
      (lcRunRectDesc idx st ptRect)[32]! = rc2.yR ∧
      (lcRunRectDesc idx st ptRect)[33]! = rc2.y1 ∧
      (lcRunRectDesc idx st ptRect)[34]! = rc2.inX.length ∧
      (lcRunRectDesc idx st ptRect)[35]! = rc2.inR.length ∧
      (lcRunRectDesc idx st ptRect)[36]! = rc2.inY.length ∧
      (lcRunRectDesc idx st ptRect)[37]! = rc2.inL.length := by
    simp [lcRunRectDesc, cr, rc2]
  have hDescRf : (lcRunRefineDesc idx st ptRef).length = 16 ∧
      (lcRunRefineDesc idx st ptRef)[0]! = ptRef.pAT0 ∧
      (lcRunRefineDesc idx st ptRef)[1]! = ptRef.pAT1 ∧
      (lcRunRefineDesc idx st ptRef)[2]! = ptRef.pAT2 ∧
      (lcRunRefineDesc idx st ptRef)[3]! = ptRef.pALb ∧
      (lcRunRefineDesc idx st ptRef)[6]! = ptRef.pChordA ∧
      (lcRunRefineDesc idx st ptRef)[7]! = ptRef.pRT0 ∧
      (lcRunRefineDesc idx st ptRef)[8]! = ptRef.pRT1 ∧
      (lcRunRefineDesc idx st ptRef)[9]! = ptRef.pRT2 ∧
      (lcRunRefineDesc idx st ptRef)[10]! = ptRef.pRLb ∧
      (lcRunRefineDesc idx st ptRef)[13]! = ptRef.pChordR ∧
      (lcRunRefineDesc idx st ptRef)[14]! = rf.M_A.F ∧
      (lcRunRefineDesc idx st ptRef)[15]! = rf.M_R.F := by
    simp [lcRunRefineDesc, cr, rc2, rf]
  have hRa := hrails.2 (2 + (3 * idx.n + 2)) (by wr_omega)
  have hRb := hrails.2 (8 * idx.n - 3 - (3 * idx.n + 2)) (by wr_omega)
  have hRing := hF.hRings (3 * idx.n + 2) le_rfl
  obtain ⟨_, hCiEL, hCiPos, hCiVlt, _, hCiLe⟩ := hRing
  have hrXaF := hF.hRays ⟨rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, by wr_omega⟩
  have hrYaF := hF.hRays ⟨idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, by wr_omega⟩
  have hrXbF := hF.hRays ⟨rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, by wr_omega⟩
  have hrYbF := hF.hRays ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, by wr_omega⟩
  have hnG_pos : 0 < nG := by
    have h0 := hCiVlt ((idx.C ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩).verts[0]'hCiPos)
      (List.getElem_mem hCiPos)
    wr_omega
  rcases hIn with ⟨hInCyl, _⟩
  rcases hCr with ⟨hCrDesc, hCrOmG, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hRc with ⟨hRcDesc, _, _, hRcSel, hRcRails, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hRcInX, hRcInR, hRcInY, hRcInL⟩
  rcases hRf with ⟨hRfDesc, hRfAT0, hRfAT1, hRfAT2, hRfALb, _, _, hRfChA,
    hRfRT0, hRfRT1, hRfRT2, hRfRLb, _, _, hRfChR⟩
  have hRaLe : (rc2.rails_S.getD (2 + (3 * idx.n + 2)) ⟨[], []⟩).verts.length ≤ S ∧
      (rc2.rails_S.getD (2 + (3 * idx.n + 2)) ⟨[], []⟩).edges.length ≤ S :=
    ⟨hRa.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     lcRunSph_pred_le hRa.1 (hRa.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  have hRbLe : (rc2.rails_S.getD (8 * idx.n - 3 - (3 * idx.n + 2)) ⟨[], []⟩).verts.length ≤ S ∧
      (rc2.rails_S.getD (8 * idx.n - 3 - (3 * idx.n + 2)) ⟨[], []⟩).edges.length ≤ S :=
    ⟨hRb.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     lcRunSph_pred_le hRb.1 (hRb.2.2.2.trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  have hSlt : S + 1 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hWork201
  have hSLt2 : ∀ v, v < nG → v + 1 < 2 ^ w := fun v hv =>
    Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_lt (hv.trans_le hS.2.2.2.2.1))) hSlt
  have h0Lt : 0 < 2 ^ w := Nat.lt_trans (by decide) h27Lt
  have h1Lt : 1 < 2 ^ w := Nat.lt_trans (by decide) h27Lt
  have hChRest := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNds := hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hOmC_le : sp.Ωc.length ≤ 4 * S + 4 := by
    have hXbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Xb.length = rc2.inX.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.1]; simp [List.length_append]; rfl
    have hYbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length = rc2.inY.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]; rfl
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.1, hbk.2.2.2.2.2.2.2.2.2.1, hbk.2.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_append, List.length_take, List.length_drop, List.length_rotate,
      hXbL, hYbL]
    exact lcRunSph_omc_len_aux hbk.1 hbk.2.1 hS.2.2.2.2.2.2.1
  have hLam_le : sp.Λ.length ≤ 4 * S + 4 := by
    have hXbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Xb.length = rc2.inX.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.1]; simp [List.length_append]; rfl
    have hYbL : (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).Yb.length = rc2.inY.length + 2 := by
      rw [hbk.2.2.2.2.2.2.2.2.1]; simp [List.length_append]; rfl
    rw [hbk.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [List.length_append, List.length_reverse, hXbL, hYbL]
    exact lcRunSph_lam_len_aux hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRO_ptrs := lcRunSph_ro_ptrs_aux hWork201
  -- Build `lcBuildChordPiecesValid`
  have hValid : lcBuildChordPiecesValid w
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)
      (lcRunChordsBuildPtrs ptCrop.pOmG ptRect.pInX ptRect.pInY ptRect.pInR ptRect.pInL
        ptRef.pAT0 ptRef.pAT1 ptRef.pAT2 ptRef.pALb ptRef.pChordA
        ptRef.pRT0 ptRef.pRT1 ptRef.pRT2 ptRef.pRLb ptRef.pChordR
        pPrep pChBuf pWork nG mG S)
      pDescBuf (pDescBuf + 24) (pDescBuf + 51) (pDescBuf + 60) (pDescBuf + 68)
      (pDescBuf + 76) (pDescBuf + 90) (pDescBuf + 104) (pDescBuf + 118) (pDescBuf + 132) := by
    dsimp only [lcBuildChordPiecesValid]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h27Lt⟩
    · -- lcBanksValid
      exact lcRunSph_banks_valid_aux (w := w) (S := S) (pDescBuf := pDescBuf) (pWork := pWork)
        _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hbk.1 hbk.2.1
        hS.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hbk.2.2.1.trans_le hS.2.2.2.2.1)
        (hbk.2.2.2.1.trans_le hS.2.2.2.2.1)
        (hbk.2.2.2.2.1.trans_le hS.2.2.2.2.1)
        (hbk.2.2.2.2.2.1.trans_le hS.2.2.2.2.1)
        (hbk.2.2.2.2.2.2.1.trans_le hS.2.2.2.2.1)
        hCrOmG hRcInX hRcInY hRcInR hRcInL hDesc24 hWork201
    · -- lcPathsValid
      refine lcRunSph_paths_valid_aux (w := w) (S := S) (pPaths := pDescBuf + 24)
        (pChBuf := pChBuf) (pPrep := pPrep) (pWork := pWork) (nG := nG)
        _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (markListMask_length nG cr.Ω_g) ⟨rfl, rfl, rfl, rfl⟩
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hCiEq]; exact hCiEL)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hCiEq]; exact hCiPos)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hCiEq]; exact hCiLe.trans hS.2.2.1)
        hS.2.2.2.2.1
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXaEq]; exact hrXaF.2.2.2.trans hS.2.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXaEq]
            exact lcRunSph_pred_le hrXaF.1 (hrXaF.2.2.2.trans hS.2.2.1))
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYaEq]; exact hrYaF.2.2.2.trans hS.2.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYaEq]
            exact lcRunSph_pred_le hrYaF.1 (hrYaF.2.2.2.trans hS.2.2.1))
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXbEq]; exact hrXbF.2.2.2.trans hS.2.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXbEq]
            exact lcRunSph_pred_le hrXbF.1 (hrXbF.2.2.2.trans hS.2.2.1))
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYbEq]; exact hrYbF.2.2.2.trans hS.2.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYbEq]
            exact lcRunSph_pred_le hrYbF.1 (hrYbF.2.2.2.trans hS.2.2.1))
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXaEq]; exact hrXaF.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYaEq]; exact hrYaF.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrXbEq]; exact hrXbF.2.1)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [hrYbEq]; exact hrYbF.2.1)
        ?_ hDesc51 hChBufEnd hPrepNG hWork201
      dsimp only [lcRunSphBuildChordsIn]; rw [hCiEq]
      exact ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2.1,
        hch.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.1,
        hch.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.2.1,
        hch.2.2.2.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hB.hW1V.1, hB.hW1V.2, hB.hW2V.1, hB.hW2V.2⟩
    · -- lcRailsMapsValid
      exact lcRunSph_rails_valid_aux (w := w) (S := S) (pDescBuf := pDescBuf) (pChBuf := pChBuf)
        (pPrep := pPrep) (pWork := pWork) (nG := nG) (mG := mG)
        _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        hRa.1 hRb.1 hRaLe.1 hRaLe.2 hRbLe.1 hRbLe.2
        (lcRun_nodeMask_length _ _) (lcRun_edgeCellTab_length _ _)
        (lcRun_nodeMask_length _ _) (lcRun_edgeCellTab_length _ _)
        (by dsimp only [lcRunSphBuildChordsIn]; rw [lcRefineChordTabDet_length]; exact hRfChA)
        hRfAT0 hRfAT1 hRfAT2 hRfALb
        (by dsimp only [lcRunSphBuildChordsIn]; rw [lcRefineChordTabDet_length]; exact hRfChR)
        hRfRT0 hRfRT1 hRfRT2 hRfRLb
        hDesc76 hChBufEnd hPrepBase hWork201
    · -- bW1 : lcPieceBufValid
      have hW1Vlt : ∀ v ∈ (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.P.verts,
          v < (lcNodeMaskDet rf.M_A nG).length := by
        rw [lcRun_nodeMask_length]
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq, hrYaEq, hrXbEq]
        exact lcChordPathDet_verts_lt _ _ _ _ _ _ _ nG hrYaF.2.1
          (lcCycleArcAvoiding_verts_lt _ _ _ _ nG hCiVlt hnG_pos) hrXbF.2.1 hnG_pos
      have hW1Elt : ∀ e ∈ (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.P.edges,
          e < (lcEdgeCellTabDet cr.outerCells mG).length ∧
          10 * (lcEdgeCellTabDet cr.outerCells mG).getD e 0 + 10 ≤
            (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length).length := by
        rw [lcRun_edgeCellTab_length]
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq]; exact hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hW1PV : (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.P.verts.length ≤ 4 * S := by
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq]; exact hB.hW1V.1
      have hW1Om : (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.Ω = sp.Ωc :=
        hOut.2.2.2.2.1
      have hW1F : (⟨(twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.f,
          (twoPiecesADerived (buildChordPiecesTwoA
            (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.hf⟩ :
          Fin (twoPiecesADerived (buildChordPiecesTwoA
            (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1.M.F) =
          ⟨sp.fa, hbk.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ := Fin.ext hOut.2.2.2.2.2.2.1
      refine lcRunSph_piece_valid_aux _ _ _ S sp.W1 hOut.2.2.2.2.2.2.2.1.symm
        hW1Vlt hW1Elt hF.hMA_val.1 hF.hMA_val.2.1
        (by rw [hW1Om, hW1F]; exact hChRest.1)
        (by rw [hW1Om]; exact hChRest.2.2.2.2.1)
        (Nat.lt_of_lt_of_le (by decide) hNds.1)
        (by rw [hW1Om]; exact hChRest.2.2.2.2.2.2.1)
        (by rw [hW1Om]; exact hChRest.2.2.2.2.2.2.2.1)
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hW1PV (by rw [hW1Om]; exact hOmC_le) hS.2.2.2.2.2.2.2.1
        hDesc90 hBlk0 rfl (hSLt2 _ hbk.2.2.2.2.1) h0Lt
    · -- bS1 : lcPieceBufValid
      have hS1Vlt : ∀ v ∈ (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.P.verts,
          v < (lcNodeMaskDet rf.M_R nG).length := by
        rw [lcRun_nodeMask_length]; exact hRa.2.1
      have hS1Elt : ∀ e ∈ (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.P.edges,
          e < (lcEdgeCellTabDet rc2.rectCells mG).length ∧
          10 * (lcEdgeCellTabDet rc2.rectCells mG).getD e 0 + 10 ≤
            (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length).length := by
        rw [lcRun_edgeCellTab_length]; exact hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hS1Lam : (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1.Ω = sp.Λ :=
        hOut.2.2.2.2.2.1
      refine lcRunSph_piece_valid_aux _ _ _ S sp.S1 hOut.2.2.2.2.2.2.2.2.1.symm
        hS1Vlt hS1Elt hF.hMR_val.1 hF.hMR_val.2.1
        (by rw [hS1Lam]; exact hChRest.2.1)
        (by rw [hS1Lam]; exact hChRest.2.2.2.2.2.1)
        (Nat.lt_of_lt_of_le (by decide) hNds.2.1)
        (by rw [hS1Lam]; exact hChRest.2.2.2.2.2.2.2.2.1)
        (by rw [hS1Lam]; exact hChRest.2.2.2.2.2.2.2.2.2.1)
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hRaLe.1.trans (Nat.le_mul_of_pos_left S (by decide)))
        (by rw [hS1Lam]; exact hLam_le) hS.2.2.2.2.2.2.2.2.1
        hDesc104 hBlk1 rfl (hSLt2 _ hbk.2.2.2.2.2.1) h0Lt
    · -- bW2 : lcPieceBufValid
      have hW2Vlt : ∀ v ∈ (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.P.verts,
          v < (lcNodeMaskDet rf.M_A nG).length := by
        rw [lcRun_nodeMask_length]
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq, hrXaEq, hrYbEq]
        exact lcChordPathDet_verts_lt _ _ _ _ _ _ _ nG hrXaF.2.1
          (lcCycleArcAvoiding_verts_lt _ _ _ _ nG hCiVlt hnG_pos) hrYbF.2.1 hnG_pos
      have hW2Elt : ∀ e ∈ (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.P.edges,
          e < (lcEdgeCellTabDet cr.outerCells mG).length ∧
          10 * (lcEdgeCellTabDet cr.outerCells mG).getD e 0 + 10 ≤
            (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length).length := by
        rw [lcRun_edgeCellTab_length]
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq]; exact hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hW2PV : (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.P.verts.length ≤ 4 * S := by
        dsimp only [twoPiecesADerived, buildChordPiecesTwoA, lcRunSphBuildChordsIn]
        rw [hCiEq]; exact hB.hW2V.1
      have hW2Om : (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.Ω = sp.Ωc :=
        hOut.2.2.2.2.1
      have hW2F : (⟨(twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.f,
          (twoPiecesADerived (buildChordPiecesTwoA
            (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.hf⟩ :
          Fin (twoPiecesADerived (buildChordPiecesTwoA
            (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2.M.F) =
          ⟨sp.fa, hbk.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ := Fin.ext hOut.2.2.2.2.2.2.1
      refine lcRunSph_piece_valid_aux _ _ _ S sp.W2 hOut.2.2.2.2.2.2.2.2.2.1.symm
        hW2Vlt hW2Elt hF.hMA_val.1 hF.hMA_val.2.1
        (by rw [hW2Om, hW2F]; exact hChRest.2.2.1)
        (by rw [hW2Om]; exact hChRest.2.2.2.2.1)
        (Nat.lt_of_lt_of_le (by decide) hNds.2.2.1)
        (by rw [hW2Om]; exact hChRest.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hW2Om]; exact hChRest.2.2.2.2.2.2.2.2.2.2.2.1)
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hW2PV (by rw [hW2Om]; exact hOmC_le) hS.2.2.2.2.2.2.2.1
        hDesc118 hBlk2 rfl (hSLt2 _ hbk.2.2.2.1) h1Lt
    · -- bS2 : lcPieceBufValid
      have hS2Vlt : ∀ v ∈ (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.P.verts,
          v < (lcNodeMaskDet rf.M_R nG).length := by
        rw [lcRun_nodeMask_length]
        dsimp only [twoPiecesRDerived, buildChordPiecesTwoR, lcRunSphBuildChordsIn, Path.reverse]
        intro v hv; exact hRb.2.1 v (List.mem_reverse.mp hv)
      have hS2Elt : ∀ e ∈ (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.P.edges,
          e < (lcEdgeCellTabDet rc2.rectCells mG).length ∧
          10 * (lcEdgeCellTabDet rc2.rectCells mG).getD e 0 + 10 ≤
            (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length).length := by
        rw [lcRun_edgeCellTab_length]; exact hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hS2Lam : (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.Ω = sp.Λ :=
        hOut.2.2.2.2.2.1
      refine lcRunSph_piece_valid_aux _ _ _ S sp.S2 hOut.2.2.2.2.2.2.2.2.2.2.1.symm
        hS2Vlt hS2Elt hF.hMR_val.1 hF.hMR_val.2.1
        (by rw [hS2Lam]; exact hChRest.2.2.2.1)
        (by rw [hS2Lam]; exact hChRest.2.2.2.2.2.1)
        (Nat.lt_of_lt_of_le (by decide) hNds.2.2.2.1)
        (by rw [hS2Lam]; exact hChRest.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hS2Lam]; exact hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by dsimp only [twoPiecesRDerived, buildChordPiecesTwoR, lcRunSphBuildChordsIn, Path.reverse]
            rw [List.length_reverse]; exact hRbLe.1.trans (Nat.le_mul_of_pos_left S (by decide)))
        (by rw [hS2Lam]; exact hLam_le) hS.2.2.2.2.2.2.2.2.1
        hDesc132 hBlk3 rfl (hSLt2 _ hbk.2.2.2.2.2.2.1) h1Lt
    · -- lcRing4OutValid
      unfold lcRing4OutValid
      dsimp only
      have hRO : runRing4Input (buildChordPiecesRingOut
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)) =
          ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
            sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S⟩ :=
        hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hRO]
      have hN1 : lcPieceNds (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.1 = sp.W1.nds :=
        hOut.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hN2 : lcPieceNds (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.1 = sp.S1.nds :=
        hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hN3 : lcPieceNds (twoPiecesADerived (buildChordPiecesTwoA
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2.2.2.2 = sp.W2.nds :=
        hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hN4 : lcPieceNds (twoPiecesRDerived (buildChordPiecesTwoR
          (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2))).2.2 = sp.S2.nds :=
        hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hN1, hN2, hN3, hN4]
      exact ⟨hNds.1, hNds.2.1, hNds.2.2.1, hNds.2.2.2.1,
        hNds.2.2.2.2.1, hNds.2.2.2.2.2.1, hNds.2.2.2.2.2.2.1, hNds.2.2.2.2.2.2.2.1,
        hNds.2.2.2.2.2.2.2.2.1, hNds.2.2.2.2.2.2.2.2.2.1, hNds.2.2.2.2.2.2.2.2.2.2.1,
        hNds.2.2.2.2.2.2.2.2.2.2.2.1, hB.hFlatLe,
        hDesc137, hRO_ptrs.1, hRO_ptrs.2.1, hRO_ptrs.2.2.1, hRO_ptrs.2.2.2.1, hRO_ptrs.2.2.2.2⟩
  -- Assemble `LcRunSphereChordsPre`
  unfold LcRunSphereChordsPre lcRunSphChordsIn lcRunSphBuildChordsIn
  dsimp only [LcRunSphereChordsInput.toCopy, lcRunChordsPartIdxs]
  refine ⟨hn10, hsel.1, hrails.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_,
    hRaLe.1, hRaLe.2, hRbLe.1, hRbLe.2,
    hS.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1,
    hDescCr.1, hDescRc.1, hDescRf.1,
    hDescCr.2.1, hDescCr.2.2.1, hDescCr.2.2.2.1, hDescCr.2.2.2.2.1, hDescCr.2.2.2.2.2,
    hDescRc.2.1, hDescRc.2.2.1, hDescRc.2.2.2.1, hDescRc.2.2.2.2.1,
    hDescRc.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.2.1,
    hDescRc.2.2.2.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.2.2.2.1,
    hDescRc.2.2.2.2.2.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.2.2.2.2.2.1,
    hDescRc.2.2.2.2.2.2.2.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hDescRc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDescRc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hDescRf.2.1, hDescRf.2.2.1, hDescRf.2.2.2.1, hDescRf.2.2.2.2.1, hDescRf.2.2.2.2.2.1,
    hDescRf.2.2.2.2.2.2.1, hDescRf.2.2.2.2.2.2.2.1, hDescRf.2.2.2.2.2.2.2.2.1,
    hDescRf.2.2.2.2.2.2.2.2.2.1, hDescRf.2.2.2.2.2.2.2.2.2.2.1,
    hDescRf.2.2.2.2.2.2.2.2.2.2.2.1, hDescRf.2.2.2.2.2.2.2.2.2.2.2.2,
    hInCyl, hCrDesc, hRcDesc, hRfDesc, hPrepLt,
    hRcSel, hRcRails, hBufLt, h8n, h181, hValid⟩
  · have h := hLsRingV
    rw [← hCiEq, Nat.add_assoc 9 cr.g 1, Nat.add_assoc 9 (cr.g + 1) (3 * idx.n + 2)] at h
    exact h
  · have h := hLsRingE
    rw [← hCiEq, Nat.add_assoc (9 + idx.s) cr.g 1,
      Nat.add_assoc (9 + idx.s) (cr.g + 1) (3 * idx.n + 2)] at h
    exact h
  · have h := hLsRayV _ hjA_K
    rw [← hrXaEq] at h
    exact h
  · have h := hLsRayE _ hjA_K
    rw [← hrXaEq] at h
    exact h
  · have h := hLsRayV _ hjA_rK
    rw [← hrYaEq, ← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h
    exact h
  · have h := hLsRayE _ hjA_rK
    rw [← hrYaEq, ← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h
    exact h
  · have h := hLsRayV _ hjB_K
    rw [← hrXbEq] at h
    exact h
  · have h := hLsRayE _ hjB_K
    rw [← hrXbEq] at h
    exact h
  · have h := hLsRayV _ hjB_rK
    rw [← hrYbEq, ← Nat.add_assoc (9 + 2 * idx.s) idx.r] at h
    exact h
  · have h := hLsRayE _ hjB_rK
    rw [← hrYbEq, ← Nat.add_assoc (9 + 2 * idx.s + idx.K) idx.r] at h
    exact h
  · intro q hq
    have hql : q < (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length := by
      rw [hLsLen]
      exact lcRunSph_chords_idxs_lt hgr h2r hjA hjB hq
    exact ⟨hql, (hPartEq _ _ hql).trans (hEncCyl.symm ▸ hS.2.2.1)⟩

end

end ChordsBridge

/-! ## 2. Map Output Identification and Precondition Bridge -/

section MapBridge

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet lcRunSphereSize lcRunStageSize
  lcRunSphereSpace lcRunSphereCost lcRunSphereTotalSpace lcRunRing4B4 letterPasteRingDet

private lemma lcPasteNDet_eq_of_valid {M₁ M₂ : NodeMap} {x₁ x₂ : ℕ}
    (hx1 : x₁ < M₁.F) (hx2 : x₂ < M₂.F) (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength ⟨x₁, hx1⟩ = M₂.faceLength ⟨x₂, hx2⟩)
    (hS2 : M₂.IsSimpleFace ⟨x₂, hx2⟩) :
    lcPasteNDet M₁ M₂ x₁ x₂ =
      (M₁.pasteN M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ h1 h2 hL hS2,
       M₁.pasteInLN ⟨x₁, hx1⟩, M₁.pasteInRN M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩) := by
  have hex : ∃ (hx1' : x₁ < M₁.F) (hx2' : x₂ < M₂.F), M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨x₁, hx1'⟩ = M₂.faceLength ⟨x₂, hx2'⟩ ∧ M₂.IsSimpleFace ⟨x₂, hx2'⟩ :=
    ⟨hx1, hx2, h1, h2, hL, hS2⟩
  unfold lcPasteNDet
  rw [dite_eq_left_of_eq_true (eq_true hex)]

private lemma lcRunSph_paste_ring_bridge {B4 M0 M1 M2 M3 : NodeMap} {g0 g1 g2 g3 : ℕ}
    {P1 P2 P3 A_sph : NodeMap} {l1 r1 l2 r2 l3 r3 l4 r4 : ℕ → ℕ}
    (h1 : ∃ (hx1 : 2 < B4.F) (hx2 : g0 < M0.F) (hc1 : B4.IsClosed) (hc2 : M0.IsClosed)
        (hL : B4.faceLength ⟨2, hx1⟩ = M0.faceLength ⟨g0, hx2⟩) (hS2 : M0.IsSimpleFace ⟨g0, hx2⟩),
        B4.IsSimpleFace ⟨2, hx1⟩ ∧ P1 = B4.pasteN M0 ⟨2, hx1⟩ ⟨g0, hx2⟩ hc1 hc2 hL hS2 ∧
        l1 = B4.pasteInLN ⟨2, hx1⟩ ∧ r1 = B4.pasteInRN M0 ⟨2, hx1⟩ ⟨g0, hx2⟩)
    (h2 : ∃ (hx1 : l1 6 < P1.F) (hx2 : g1 < M1.F) (hc1 : P1.IsClosed) (hc2 : M1.IsClosed)
        (hL : P1.faceLength ⟨l1 6, hx1⟩ = M1.faceLength ⟨g1, hx2⟩) (hS2 : M1.IsSimpleFace ⟨g1, hx2⟩),
        P1.IsSimpleFace ⟨l1 6, hx1⟩ ∧ P2 = P1.pasteN M1 ⟨l1 6, hx1⟩ ⟨g1, hx2⟩ hc1 hc2 hL hS2 ∧
        l2 = P1.pasteInLN ⟨l1 6, hx1⟩ ∧ r2 = P1.pasteInRN M1 ⟨l1 6, hx1⟩ ⟨g1, hx2⟩)
    (h3 : ∃ (hx1 : l2 (l1 10) < P2.F) (hx2 : g2 < M2.F) (hc1 : P2.IsClosed) (hc2 : M2.IsClosed)
        (hL : P2.faceLength ⟨l2 (l1 10), hx1⟩ = M2.faceLength ⟨g2, hx2⟩) (hS2 : M2.IsSimpleFace ⟨g2, hx2⟩),
        P2.IsSimpleFace ⟨l2 (l1 10), hx1⟩ ∧ P3 = P2.pasteN M2 ⟨l2 (l1 10), hx1⟩ ⟨g2, hx2⟩ hc1 hc2 hL hS2 ∧
        l3 = P2.pasteInLN ⟨l2 (l1 10), hx1⟩ ∧ r3 = P2.pasteInRN M2 ⟨l2 (l1 10), hx1⟩ ⟨g2, hx2⟩)
    (h4 : ∃ (hx1 : l3 (l2 (l1 14)) < P3.F) (hx2 : g3 < M3.F) (hc1 : P3.IsClosed) (hc2 : M3.IsClosed)
        (hL : P3.faceLength ⟨l3 (l2 (l1 14)), hx1⟩ = M3.faceLength ⟨g3, hx2⟩) (hS2 : M3.IsSimpleFace ⟨g3, hx2⟩),
        P3.IsSimpleFace ⟨l3 (l2 (l1 14)), hx1⟩ ∧
        A_sph = P3.pasteN M3 ⟨l3 (l2 (l1 14)), hx1⟩ ⟨g3, hx2⟩ hc1 hc2 hL hS2 ∧
        l4 = P3.pasteInLN ⟨l3 (l2 (l1 14)), hx1⟩ ∧ r4 = P3.pasteInRN M3 ⟨l3 (l2 (l1 14)), hx1⟩ ⟨g3, hx2⟩) :
    let pcs := [(2, M0, g0), (6, M1, g1), (10, M2, g2), (14, M3, g3)]
    LhRunPasteRingValid B4 pcs ∧
    letterPasteRingDet B4 pcs =
      (A_sph, l4 ∘ l3 ∘ l2 ∘ l1, [l4 ∘ l3 ∘ l2 ∘ r1, l4 ∘ l3 ∘ r2, l4 ∘ r3, r4]) := by
  rcases h1 with ⟨hx1₁, hx2₁, hc1₁, hc2₁, hL₁, hS2₁, hS1₁, hP1, hl1, hr1⟩
  rcases h2 with ⟨hx1₂, hx2₂, hc1₂, hc2₂, hL₂, hS2₂, hS1₂, hP2, hl2, hr2⟩
  rcases h3 with ⟨hx1₃, hx2₃, hc1₃, hc2₃, hL₃, hS2₃, hS1₃, hP3, hl3, hr3⟩
  rcases h4 with ⟨hx1₄, hx2₄, hc1₄, hc2₄, hL₄, hS2₄, hS1₄, hP4, hl4, hr4⟩
  have hs1 : lcPasteNDet B4 M0 2 g0 = (P1, l1, r1) := by
    rw [lcPasteNDet_eq_of_valid hx1₁ hx2₁ hc1₁ hc2₁ hL₁ hS2₁, ← hP1, ← hl1, ← hr1]
  have hs2 : lcPasteNDet P1 M1 (l1 6) g1 = (P2, l2, r2) := by
    rw [lcPasteNDet_eq_of_valid hx1₂ hx2₂ hc1₂ hc2₂ hL₂ hS2₂, ← hP2, ← hl2, ← hr2]
  have hs3 : lcPasteNDet P2 M2 (l2 (l1 10)) g2 = (P3, l3, r3) := by
    rw [lcPasteNDet_eq_of_valid hx1₃ hx2₃ hc1₃ hc2₃ hL₃ hS2₃, ← hP3, ← hl3, ← hr3]
  have hs4 : lcPasteNDet P3 M3 (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4) := by
    rw [lcPasteNDet_eq_of_valid hx1₄ hx2₄ hc1₄ hc2₄ hL₄ hS2₄, ← hP4, ← hl4, ← hr4]
  wr_set pcs : List (ℕ × NodeMap × ℕ) := [(2, M0, g0), (6, M1, g1), (10, M2, g2), (14, M3, g3)]
  have hp0 : lhRunPastePref B4 pcs 0 = (B4, id, []) := rfl
  have hp1 : lhRunPastePref B4 pcs 1 = (P1, l1, [r1]) := by
    simp [lhRunPastePref, pcs, letterPasteStepDet, hs1]
  have hp2 : lhRunPastePref B4 pcs 2 = (P2, l2 ∘ l1, [l2 ∘ r1, r2]) := by
    simp [lhRunPastePref, pcs, letterPasteStepDet, hs1, hs2]
  have hp3 : lhRunPastePref B4 pcs 3 = (P3, l3 ∘ l2 ∘ l1, [l3 ∘ l2 ∘ r1, l3 ∘ r2, r3]) := by
    simp [lhRunPastePref, pcs, letterPasteStepDet, hs1, hs2, hs3]
  have hDet : letterPasteRingDet B4 pcs =
      (A_sph, l4 ∘ l3 ∘ l2 ∘ l1, [l4 ∘ l3 ∘ l2 ∘ r1, l4 ∘ l3 ∘ r2, l4 ∘ r3, r4]) := by
    unfold letterPasteRingDet
    simp [pcs, letterPasteStepDet, hs1, hs2, hs3, hs4]
  refine ⟨⟨hc1₁, fun i hi => ?_⟩, hDet⟩
  have hi4 : i < 4 := by simpa [pcs] using hi
  interval_cases i
  · rw [hp0]; exact ⟨hx1₁, hx2₁, hc1₁, hc2₁, hL₁, hS1₁, hS2₁⟩
  · rw [hp1]; exact ⟨hx1₂, hx2₂, hc1₂, hc2₂, hL₂, hS1₂, hS2₂⟩
  · rw [hp2]; exact ⟨hx1₃, hx2₃, hc1₃, hc2₃, hL₃, hS1₃, hS2₃⟩
  · rw [hp3]; exact ⟨hx1₄, hx2₄, hc1₄, hc2₄, hL₄, hS1₄, hS2₄⟩

private lemma lcRunRing4B4_eq {c1 c2 : List ℕ} {e1 e2 : List (List ℕ)}
    {h1 : e1.length = 12} {h2 : e2.length = 12} (hc : c1 = c2) (he : e1 = e2) :
    lcRunRing4B4 c1 e1 h1 = lcRunRing4B4 c2 e2 h2 := by
  subst hc he; rfl

private lemma lcRunSph_map_ptr_bounds {w hp n nG mG S : ℕ}
    (hTot : hp + lcRunSphereTotalSpace n nG mG S < 2 ^ w) (hS11 : 11 ≤ S) :
    let pWork := lcRunSphWorkPtr hp n nG mG S
    let pMap := lcRunSphMapPtr hp n nG mG S
    pWork + lcRunChordsWorkSpace S < 2 ^ w ∧
    pMap + lcRunSphereMapSpace S < 2 ^ w ∧
    pMap + lcRunMapPasteOff S + lcRunSpherePasteSpace S < 2 ^ w ∧
    pMap + lcRunMapCellsOff S + lcRunSphereCellsSpace S < 2 ^ w ∧
    168 * S + 2692 < 2 ^ w ∧ 10 < 2 ^ w := by
  unfold lcRunSphereTotalSpace lcRunSphereChordsSpace lcRunSphereChordsCopySpace
    lcRunChordsWorkSpace lcRunSphereMapSpace at hTot
  unfold lcRunSphWorkPtr lcRunSphMapPtr lcRunSphChordsPtr lcRunSphereChordsSpace
    lcRunSphereChordsCopySpace lcRunChordsWorkSpace lcRunSphereMapSpace
    lcRunMapPasteOff lcRunMapCellsOff lcRunSpherePasteSpace lcRunSphereCellsSpace
  dsimp only
  wr_omega

@[expose] public section

/-- Identification of `letterPasteRingDet` and `(u.cellsIn hEL).outRecs` for `lcRunSphMapIn` with
`letterCrossSphereDet` and `lcRunSphChordTab`, plus `4 * S` bounds on `sphCells`. -/
theorem lcRunSph_map_out_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hF : LcRunSphereFacts idx st) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let u := lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2
    ∃ hEL : u.edges.length = 12,
      let pa := u.pasteIn hEL
      let res := letterPasteRingDet pa.B4 pa.pcs
      let ce := u.cellsIn hEL
      let O := ce.outRecs
      let S := lcRunSphereSize idx st
      LhRunPasteRingValid pa.B4 pa.pcs ∧
      res.1 = sp.A_sph ∧ res.2.1 0 = sp.fOpen ∧ res.2.1 16 = sp.fOut ∧
      O.map (·.1) = sp.sphCells ∧
      O.map (·.2.1) = sp.sphFaceAs ∧
      O.map (·.2.2.1) = sp.sphFaceBs ∧
      (O.map (·.2.2.2)).flatten = lcRunSphChordTab idx st ∧
      sp.sphCells.length ≤ 4 * S ∧
      (sp.sphCells.map Cell.ports).flatten.length ≤ 4 * S ∧
      (sp.sphCells.map Cell.verts).flatten.length ≤ 4 * S ∧
      (sp.sphCells.map Cell.edges).flatten.length ≤ 4 * S ∧
      (lcRunSphChordTab idx st).length = 10 * sp.sphCells.length ∧
      pa.B4.F ≤ 80 * S + 48 ∧ 16 ≤ pa.B4.F ∧ sp.A_sph.F ≤ 84 * S + 48 := by
  have hS := lcRunSph_S_basic idx st hF
  have hB := lcRunSph_ring4_and_paths_le_S idx st hF
  have hOut := lcRunSph_chords_out_eq idx st hF
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set u := lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2
  have hEL : u.edges.length = 12 := by simp [u, lcRunSphMapIn, lcCrossRing4Edges]
  have hRO : runRing4Input (buildChordPiecesRingOut
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)) =
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * lcRunSphereSize idx st⟩ :=
    hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCorEq : u.corners = lcCrossRing4Corners
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩ := by
    dsimp only [u, lcRunSphMapIn]; rw [hRO]; rfl
  have hEdgEq : u.edges = lcCrossRing4Edges
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩ := by
    dsimp only [u, lcRunSphMapIn]; rw [hRO]; rfl
  have hB4Eq : (u.pasteIn hEL).B4 =
      mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls
        (lcCrossRing4Corners ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 0⟩)
        (by simp [lcCrossRing4Edges]) := by
    dsimp only [LcRunSphereMapInput.pasteIn]
    unfold lcRunRing4B4
    congr 1
  have hgEq : u.g0 = (if h : sp.W1.bdry < sp.W1.piece.F then
        lcGlueFlagVal sp.W1.piece ⟨sp.W1.bdry, h⟩ sp.W1.piece.F rc2.xR 0 else 0) ∧
      u.g1 = (if h : sp.S1.bdry < sp.S1.piece.F then
        lcGlueFlagVal sp.S1.piece ⟨sp.S1.bdry, h⟩ sp.S1.piece.F rc2.y1 0 else 0) ∧
      u.g2 = (if h : sp.W2.bdry < sp.W2.piece.F then
        lcGlueFlagVal sp.W2.piece ⟨sp.W2.bdry, h⟩ sp.W2.piece.F rc2.x1 1 else 0) ∧
      u.g3 = (if h : sp.S2.bdry < sp.S2.piece.F then
        lcGlueFlagVal sp.S2.piece ⟨sp.S2.bdry, h⟩ sp.S2.piece.F rc2.yR 1 else 0) :=
    ⟨hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rcases hF.hPaste.paste_exists with
    ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4, hp1, hp2, hp3, hp4, hTrack⟩
  have hPcsEq : (u.pasteIn hEL).pcs =
      [(2, sp.W1.piece, if h : sp.W1.bdry < sp.W1.piece.F then
          lcGlueFlagVal sp.W1.piece ⟨sp.W1.bdry, h⟩ sp.W1.piece.F rc2.xR 0 else 0),
       (6, sp.S1.piece, if h : sp.S1.bdry < sp.S1.piece.F then
          lcGlueFlagVal sp.S1.piece ⟨sp.S1.bdry, h⟩ sp.S1.piece.F rc2.y1 0 else 0),
       (10, sp.W2.piece, if h : sp.W2.bdry < sp.W2.piece.F then
          lcGlueFlagVal sp.W2.piece ⟨sp.W2.bdry, h⟩ sp.W2.piece.F rc2.x1 1 else 0),
       (14, sp.S2.piece, if h : sp.S2.bdry < sp.S2.piece.F then
          lcGlueFlagVal sp.S2.piece ⟨sp.S2.bdry, h⟩ sp.S2.piece.F rc2.yR 1 else 0)] := by
    dsimp only [LcRunSpherePasteInput.pcs, LcRunSphereMapInput.pasteIn]
    rw [hgEq.1, hgEq.2.1, hgEq.2.2.1, hgEq.2.2.2]; rfl
  obtain ⟨hPRV, hDet⟩ := lcRunSph_paste_ring_bridge hp1 hp2 hp3 hp4
  rw [← hB4Eq, ← hPcsEq] at hPRV hDet
  have hResA : (letterPasteRingDet (u.pasteIn hEL).B4 (u.pasteIn hEL).pcs).1 = sp.A_sph := by
    rw [hDet]; exact hTrack.1.symm
  have hResO : (letterPasteRingDet (u.pasteIn hEL).B4 (u.pasteIn hEL).pcs).2.1 0 = sp.fOpen := by
    rw [hDet]; exact hTrack.2.1.symm
  have hResOut : (letterPasteRingDet (u.pasteIn hEL).B4 (u.pasteIn hEL).pcs).2.1 16 = sp.fOut := by
    rw [hDet]; exact hTrack.2.2.1.symm
  have hOeq : (u.cellsIn hEL).outRecs =
      (let mp0 := sp.W1.otn.map fun y => l4 (l3 (l2 (r1 y)))
       let mp1 := sp.S1.otn.map fun y => l4 (l3 (r2 y))
       let mp2 := sp.W2.otn.map fun y => l4 (r3 y)
       let mp3 := sp.S2.otn.map fun y => r4 y
       let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
       let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
       let o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
       let o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
       let o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
       lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length) := by
    unfold LcRunSphereCellsInput.outRecs LcRunSphereMapInput.cellsIn
    dsimp only
    rw [hDet]; rfl
  have hCellsEq : (u.cellsIn hEL).outRecs.map (·.1) = sp.sphCells := hOeq ▸ hTrack.2.2.2.1
  have hFAEq : (u.cellsIn hEL).outRecs.map (·.2.1) = sp.sphFaceAs := hOeq ▸ hTrack.2.2.2.2.1
  have hFBEq : (u.cellsIn hEL).outRecs.map (·.2.2.1) = sp.sphFaceBs := hOeq ▸ hTrack.2.2.2.2.2.1
  have hChTabEq : ((u.cellsIn hEL).outRecs.map (·.2.2.2)).flatten = lcRunSphChordTab idx st := by
    rw [hOeq]; exact hTrack.2.2.2.2.2.2.1
  -- 4 * S bounds on sphCells via lcPieceRecPref_length_le and lcPieceRecPref_flat_le
  wr_set mp0 := sp.W1.otn.map fun y => l4 (l3 (l2 (r1 y)))
  wr_set mp1 := sp.S1.otn.map fun y => l4 (l3 (r2 y))
  wr_set mp2 := sp.W2.otn.map fun y => l4 (r3 y)
  wr_set mp3 := sp.S2.otn.map fun y => r4 y
  wr_set chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
  wr_set chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
  wr_set o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
  wr_set o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
  wr_set o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
  wr_set o4 := lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
  have hSphLen : sp.sphCells.length ≤ 4 * lcRunSphereSize idx st := by
    rw [← hTrack.2.2.2.1, List.length_map]
    have h1 : o1.length ≤ ([] : List (Cell × ℕ × ℕ × List ℕ)).length + cr.outerCells.length :=
      lcPieceRecPref_length_le [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
    have h2 : o2.length ≤ o1.length + rc2.rectCells.length :=
      lcPieceRecPref_length_le o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
    have h3 : o3.length ≤ o2.length + cr.outerCells.length :=
      lcPieceRecPref_length_le o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
    have h4 : o4.length ≤ o3.length + rc2.rectCells.length :=
      lcPieceRecPref_length_le o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
    have hoA : cr.outerCells.length ≤ lcRunSphereSize idx st := hS.2.2.2.2.2.2.2.2.2.1
    have hoR : rc2.rectCells.length ≤ lcRunSphereSize idx st := hS.2.2.2.2.2.2.2.2.2.2.1
    simp only [List.length_nil] at h1
    change o4.length ≤ 4 * lcRunSphereSize idx st
    wr_omega
  have hFlatLe : ∀ (f : Cell → List ℕ),
      (cr.outerCells.map f).flatten.length ≤ lcRunSphereSize idx st →
      (rc2.rectCells.map f).flatten.length ≤ lcRunSphereSize idx st →
      (sp.sphCells.map f).flatten.length ≤ 4 * lcRunSphereSize idx st := by
    intro f hfA hfR
    have heq : sp.sphCells.map f = o4.map (fun r => f r.1) := by
      rw [← hTrack.2.2.2.1, List.map_map]; rfl
    rw [heq]
    have h1 : (o1.map (fun r => f r.1)).flatten.length ≤
        (([] : List (Cell × ℕ × ℕ × List ℕ)).map (fun r => f r.1)).flatten.length +
        ((cr.outerCells.map f).take cr.outerCells.length).flatten.length :=
      lcPieceRecPref_flat_le [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA f cr.outerCells.length le_rfl
    have h2 : (o2.map (fun r => f r.1)).flatten.length ≤
        (o1.map (fun r => f r.1)).flatten.length +
        ((rc2.rectCells.map f).take rc2.rectCells.length).flatten.length :=
      lcPieceRecPref_flat_le o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR f rc2.rectCells.length le_rfl
    have h3 : (o3.map (fun r => f r.1)).flatten.length ≤
        (o2.map (fun r => f r.1)).flatten.length +
        ((cr.outerCells.map f).take cr.outerCells.length).flatten.length :=
      lcPieceRecPref_flat_le o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA f cr.outerCells.length le_rfl
    have h4 : (o4.map (fun r => f r.1)).flatten.length ≤
        (o3.map (fun r => f r.1)).flatten.length +
        ((rc2.rectCells.map f).take rc2.rectCells.length).flatten.length :=
      lcPieceRecPref_flat_le o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR f rc2.rectCells.length le_rfl
    have htA : (cr.outerCells.map f).take cr.outerCells.length = cr.outerCells.map f :=
      List.take_of_length_le (by simp)
    have htR : (rc2.rectCells.map f).take rc2.rectCells.length = rc2.rectCells.map f :=
      List.take_of_length_le (by simp)
    simp only [List.map_nil, List.flatten_nil, List.length_nil, htA, htR] at h1 h2 h3 h4
    wr_omega
  have hChLen : (lcRunSphChordTab idx st).length = 10 * sp.sphCells.length := by
    unfold lcRunSphChordTab
    rw [← hTrack.2.2.2.2.2.2.1, ← hTrack.2.2.2.1, List.length_map]
    have hrow : ∀ (O0 : List (Cell × ℕ × ℕ × List ℕ)), (∀ r ∈ O0, r.2.2.2.length = 10) →
        ∀ cs fAs fBs side mp srcCh k,
        ∀ r ∈ lcPieceRecPref O0 cs fAs fBs side mp srcCh k, r.2.2.2.length = 10 := by
      intro O0 hO0 cs fAs fBs side mp srcCh k r hr
      simp only [lcPieceRecPref, List.mem_append, List.mem_filterMap] at hr
      rcases hr with hr | ⟨j, _, hj⟩
      · exact hO0 r hr
      · unfold lcPieceCellRec at hj; split_ifs at hj; cases hj; rfl
    have hr1 := hrow [] (by simp) cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
    have hr2 := hrow o1 hr1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
    have hr3 := hrow o2 hr2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
    exact lcPieceRecPref_chords_len o3 hr3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
  have hB4F : (u.pasteIn hEL).B4.F ≤ 80 * lcRunSphereSize idx st + 48 ∧ 16 ≤ (u.pasteIn hEL).B4.F := by
    have hB4Eq2 : (u.pasteIn hEL).B4 =
        lcRunRing4B4 (lcCrossRing4Corners ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
            rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * lcRunSphereSize idx st⟩)
          (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
            rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * lcRunSphereSize idx st⟩)
          (by simp [lcCrossRing4Edges]) :=
      lcRunRing4B4_eq hCorEq hEdgEq
    rw [hB4Eq2]
    have h16 : 16 ≤ (lcRunRing4B4 (lcCrossRing4Corners ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb,
        sp.inG1, sp.inG2, rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds,
        20 * lcRunSphereSize idx st⟩)
        (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
          rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds,
          20 * lcRunSphereSize idx st⟩) (by simp [lcCrossRing4Edges])).F := by
      unfold lcRunRing4B4
      rw [lcRun_mkBandSkelDet_F]
      have hbase : letterRing4BaseMap.F = 48 := rfl
      wr_omega
    exact ⟨hB.hB4F, h16⟩
  exact ⟨hEL, hPRV, hResA, hResO, hResOut, hCellsEq, hFAEq, hFBEq, hChTabEq, hSphLen,
    hFlatLe Cell.ports hS.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFlatLe Cell.verts hS.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFlatLe Cell.edges hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hChLen, hB4F.1, hB4F.2, hB.hAsphF⟩

/-- Precondition bridge for Calls 19–20 (`lcRunSphereMapSpec`). -/
theorem lcRunSph_map_pre (w : ℕ) (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptCrop : LcRunCropPtrs) (ptRect : LcRunRectPtrs) (ptRef : LcRunRefinePtrs)
    (hp rem : ℕ)
    (hF : LcRunSphereFacts idx st)
    (hCr : ptCrop.Fits idx w) (hRc : ptRect.Fits idx st w) (hRf : ptRef.Fits idx st w)
    (hHp : hp + lcRunSphereSpace idx st + rem < 2 ^ w) :
    let nG := idx.S.graph.n; let mG := idx.S.graph.m
    let S := lcRunSphereSize idx st
    LcRunSphereMapPre w (lcRunSphMapIn idx st ptCrop ptRect ptRef hF.hMA_val.2.2 hF.hMR_val.2.2)
      ptCrop.pDesc ptRect.pDesc ptRef.pDesc
      (lcRunSphWorkPtr hp idx.n nG mG S) (lcRunSphMapPtr hp idx.n nG mG S) := by
  have hS := lcRunSph_S_basic idx st hF
  have hB := lcRunSph_ring4_and_paths_le_S idx st hF
  have hSp := lcRunSph_space_le idx st hF
  have hChOut := lcRunSph_chords_out_eq idx st hF
  obtain ⟨hEL, hPRV, hResA, hResO, hResOut, _, _, _, _, _, _, _, _, _, hB4Le, hB4Ge, hAsphLe⟩ :=
    lcRunSph_map_out_eq idx st ptCrop ptRect ptRef hF
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set nG := idx.S.graph.n; wr_set mG := idx.S.graph.m
  wr_set S := lcRunSphereSize idx st
  have hTotLt : hp + lcRunSphereTotalSpace idx.n nG mG S < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hSp hp) (Nat.lt_of_le_of_lt (Nat.le_add_right _ rem) hHp)
  obtain ⟨hWorkLt, hMapLt, hPasteLt, hCellsLt, hSmall, h10Lt⟩ :=
    lcRunSph_map_ptr_bounds hTotLt hS.1
  have hSlt : S + 1 < 2 ^ w := Nat.lt_of_le_of_lt (by wr_omega) hSmall
  have hChRest := hF.hChordsEx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPcs := hChRest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hOtn := hPcs.2.2.2.2.2.2.2.2
  have hR4 := hOtn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRO : runRing4Input (buildChordPiecesRingOut
      (lcRunSphBuildChordsIn idx st hF.hMA_val.2.2 hF.hMR_val.2.2)) =
      ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
        sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S⟩ :=
    hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hMeta0 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta1 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta2 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMeta3 := hChOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hCr with ⟨hCrDesc, _, _, _, _, _, _, _, hCrFace, _, hCrPF, hCrPO, hCrVF, hCrVO,
    hCrEF, hCrEO, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hRc with ⟨hRcDesc, _, _, _, _, _, _, _, _, hRcFace, _, hRcPF, hRcPO, hRcVF, hRcVO,
    hRcEF, hRcEO, _, _, _, _, _, _⟩
  rcases hRf with ⟨hRfDesc, _, _, _, _, hRfFAA, hRfFBA, hRfChA, _, _, _, _, hRfFAR, hRfFBR, hRfChR⟩
  have hChALen : (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length).length =
      10 * cr.outerCells.length := lcRefineChordTabDet_length _ _ _ _
  have hChRLen : (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length).length =
      10 * rc2.rectCells.length := lcRefineChordTabDet_length _ _ _ _
  refine ⟨hEL, ?_⟩
  dsimp only [lcRunSphMapIn]
  refine ⟨by rw [hRO]; simp [lcCrossRing4Corners], by rw [hRO]; exact hB.hFlatLe,
    fun c hc => by
      rw [hRO] at hc
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_lt ((hR4.2.1 c hc).trans_le hS.2.2.2.2.1))) hSlt,
    fun v hv => by
      rw [hRO] at hv
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_lt ((hR4.2.2 v hv).trans_le hS.2.2.2.2.1))) hSlt,
    hPcs.2.1.trans hS.2.2.2.2.2.2.2.1,
    hPcs.2.2.2.1.trans hS.2.2.2.2.2.2.2.2.1,
    hPcs.2.2.2.2.2.1.trans hS.2.2.2.2.2.2.2.1,
    hPcs.2.2.2.2.2.2.2.1.trans hS.2.2.2.2.2.2.2.2.1,
    by rw [hMeta0]; rfl, by rw [hMeta1]; rfl, by rw [hMeta2]; rfl, by rw [hMeta3]; rfl,
    by rw [hMeta0]; rfl, by rw [hMeta1]; rfl, by rw [hMeta2]; rfl, by rw [hMeta3]; rfl,
    hPRV, hB4Ge, hB4Le, hResA ▸ hAsphLe,
    hOtn.1, hOtn.2.2.2.1, hOtn.2.2.2.2.2.2.1, hOtn.2.2.2.2.2.2.2.2.2.1,
    fun z hz => (hOtn.2.1 z hz).le,
    fun z hz => (hOtn.2.2.2.2.1 z hz).le,
    fun z hz => (hOtn.2.2.2.2.2.2.2.1 z hz).le,
    fun z hz => (hOtn.2.2.2.2.2.2.2.2.2.2.1 z hz).le,
    hMapLt, hSmall, ?_⟩
  -- LcRunSphereCellsPre
  unfold LcRunSphereCellsPre LcRunSphereMapInput.cellsIn
  dsimp only [lcRunSphMapIn]
  refine ⟨hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    hResA ▸ hAsphLe,
    hF.hOuterCells.1, hF.hOuterCells.2.1, hChALen,
    hF.hRectCells.1, hF.hRectCells.2.1, hChRLen,
    hOtn.2.2.1, hOtn.2.2.2.2.2.1, hOtn.2.2.2.2.2.2.2.2.1, hOtn.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [List.length_map]; exact hOtn.1,
    by rw [List.length_map]; exact hOtn.2.2.2.1,
    by rw [List.length_map]; exact hOtn.2.2.2.2.2.2.1,
    by rw [List.length_map]; exact hOtn.2.2.2.2.2.2.2.2.2.1,
    hF.hOuterCells.2.2.1, hF.hOuterCells.2.2.2.2,
    hF.hRectCells.2.2.1, hF.hRectCells.2.2.2.2,
    by simp [lcRunCropDesc], by simp [lcRunRectDesc], by simp [lcRunRefineDesc],
    by simp [lcRunCropDesc], by simp [lcRunCropDesc], by simp [lcRunCropDesc],
    by simp [lcRunCropDesc], by simp [lcRunCropDesc], by simp [lcRunCropDesc],
    by simp [lcRunCropDesc], by simp [lcRunCropDesc],
    by simp [lcRunRectDesc], by simp [lcRunRectDesc], by simp [lcRunRectDesc],
    by simp [lcRunRectDesc], by simp [lcRunRectDesc], by simp [lcRunRectDesc],
    by simp [lcRunRectDesc], by simp [lcRunRectDesc],
    by simp [lcRunRefineDesc], by simp [lcRunRefineDesc], by simp [lcRunRefineDesc],
    by simp [lcRunRefineDesc], by simp [lcRunRefineDesc], by simp [lcRunRefineDesc],
    by simp [lcRunRefineDesc], by simp [lcRunRefineDesc],
    hCrDesc, hRcDesc, hRfDesc, hWorkLt, hPasteLt, hCellsLt,
    hCrFace, hRfFAA, hRfFBA, hRfChA,
    hCrPF, hCrPO, hCrVF, hCrVO, hCrEF, hCrEO,
    hRcFace, hRfFAR, hRfFBR, hRfChR,
    hRcPF, hRcPO, hRcVF, hRcVO, hRcEF, hRcEO,
    h10Lt⟩

end

end MapBridge

end MinorDecomp
