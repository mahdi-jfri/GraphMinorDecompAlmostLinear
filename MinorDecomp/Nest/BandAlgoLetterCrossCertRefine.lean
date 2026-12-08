/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertRect
public import MinorDecomp.Nest.Lemma107LetterCrossSetup
import MinorDecomp.Nest.BandAlgoLetterHandleSides
import MinorDecomp.Nest.BandAlgoPlanarCertBand
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 3 Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertRefine`)

Certifies Stage 3 (`letterCrossRefineDet`) against `letterRefineAnnulus_det`,
`letterRefineRect_det` (`BandAlgoLetterHandleSides`), `lcRefineMeta_of_closed`
(`BandAlgoPlanarCertBand`), and `letterCrossCycles_of_prep` (`Lemma107LetterCrossSetup`),
producing a certified `LetterCrossSetup` whose `ext`, `prep`, `msA`, and `msR` match the
program's refined annulus and rectangle maps, `faceAs`, `faceBs`, and `chord` functions verbatim.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- Certified Stage 3 bundle tying `letterCrossRefineDet` to `msA`, `msR`, and `LetterCrossCycles`,
assembling `LetterCrossSetup` with definitional `ext`, `prep`, `msA`, and `msR`. -/
structure LetterCrossRefineCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc) where
  msA : MultiCellStep (letterBM sc.ext.rc.M_out) sc.ext.rc.outerCells
  hmsA_sides : LetterKeepsSides msA
  msR : MultiCellStep (letterBM (rectMapLift sc.ext.rc rc.prep.rect))
    (liftRectCells sc.ext.rc rc.prep.rect)
  cyc : LetterCrossCycles idx.T idx.hR idx.arcChoice hn idx.hN (bandStep_g_room hn hc_room)
    sc.ext.rc
    (fun k => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) (sc.ext.sel k)))
    (fun k => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) (sc.ext.sel k)))
    (fun k => sc.ext.bX0 (sc.ext.sel k))
    (fun k => sc.ext.bY0 (sc.ext.sel k))
    (fun k => sc.ext.hbX0 (sc.ext.sel k))
    (fun k => sc.ext.hbY0 (sc.ext.sel k))
    sc.ext.st.rails (sc.ext.rc.emb.eEmb '' rc.prep.rect.E_rect)
    Fin.elim0 (fun k => idx.P (idx.gap k))
  hS : idx.S.IsValid
  hCyl : idx.R.IsCylindrical
  hX_orth : ∀ i : Fin idx.r, idx.T.IsOrthogonal idx.arcChoice hs
    (fun m => idx.T.fullTrace idx.hR (idx.hN.grounded m) (idx.hN.avoids_center m)) idx.C
    (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) i))
  hY_orth : ∀ i : Fin idx.r, idx.T.IsOrthogonal idx.arcChoice hs
    (fun m => idx.T.fullTrace idx.hR (idx.hN.grounded m) (idx.hN.avoids_center m)) idx.C
    (idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) i))
  hG2_orth : ∀ j : Fin idx.n, idx.T.IsOrthogonal idx.arcChoice hs
    (fun m => idx.T.fullTrace idx.hR (idx.hN.grounded m) (idx.hN.avoids_center m)) idx.C
    (idx.P (idx.gap j))
  hAll_disj :
    let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
      fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
    let all : List Path :=
      List.ofFn (fun j => idx.P (letterBlkX blk j)) ++ List.ofFn Fin.elim0 ++
      List.ofFn (fun j => idx.P (letterBlkY blk j)) ++ List.ofFn (fun k => idx.P (idx.gap k))
    ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts}
  hP_disj : ∀ i j : Fin idx.r, i ≠ j →
    Disjoint {v | v ∈ (idx.L.getD i.1 ⟨[], []⟩).verts} {v | v ∈ (idx.L.getD j.1 ⟨[], []⟩).verts}
  hM_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A = msA.M'.toNodeMap
  hfaceAs_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A =
    (List.finRange sc.ext.rc.outerCells.length).map fun k => (msA.refs k).faceA.1
  hfaceBs_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A =
    (List.finRange sc.ext.rc.outerCells.length).map fun k => (msA.refs k).faceB.1
  hchordA : ∀ k : Fin sc.ext.rc.outerCells.length,
    ∀ a ∈ sc.ext.rc.outerCells[k].ports, ∀ b ∈ sc.ext.rc.outerCells[k].ports, a ≠ b →
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordA k.1 a b =
      ((msA.refs k).chord a b).1
  hM_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R = msR.M'.toNodeMap
  hfaceAs_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R =
    (List.finRange (liftRectCells sc.ext.rc rc.prep.rect).length).map fun k => (msR.refs k).faceA.1
  hfaceBs_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R =
    (List.finRange (liftRectCells sc.ext.rc rc.prep.rect).length).map fun k => (msR.refs k).faceB.1
  hchordR : ∀ k : Fin (liftRectCells sc.ext.rc rc.prep.rect).length,
    ∀ a ∈ (liftRectCells sc.ext.rc rc.prep.rect)[k].ports,
    ∀ b ∈ (liftRectCells sc.ext.rc rc.prep.rect)[k].ports, a ≠ b →
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordR k.1 a b =
      ((msR.refs k).chord a b).1

/-- Extract `LetterCrossSetup` from a Stage 3 certificate with definitional `ext`, `prep`, `cyc`,
`msA`, and `msR`. -/
@[expose] def LetterCrossRefineCert.toSetup {idx : Lemma107Idx} {hn : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc}
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) :
    LetterCrossSetup idx.T idx.hR idx.arcChoice hn hs idx.hN hc_room
      (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
      (fun j => idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      (fun j => idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) j))
      Fin.elim0 (fun k => idx.P (idx.gap k)) where
  ext := sc.ext
  prep := rc.prep
  cyc := rfc.cyc
  msA := rfc.msA
  msR := rfc.msR
  hS := rfc.hS
  hCyl := rfc.hCyl
  hX_orth := rfc.hX_orth
  hY_orth := rfc.hY_orth
  hG1_orth := fun j => j.elim0
  hG2_orth := rfc.hG2_orth
  hAll_disj := rfc.hAll_disj
  hP_disj := rfc.hP_disj
  hmsA_sides := rfc.hmsA_sides

private lemma list_eq_map_finRange_of_getD {n : ℕ} {l : List ℕ} {f : Fin n → ℕ}
    (hlen : l.length = n) (hget : ∀ k : Fin n, l.getD k.1 0 = f k) :
    l = (List.finRange n).map f := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < n := hlen ▸ h1
    rw [List.getElem_map, List.getElem_finRange]
    have hg := hget ⟨i, hi⟩
    rwa [List.getD_eq_getElem _ _ h1] at hg

/-- **Stage 3 refinement certificate (`letterCrossRefine_cert`):** certifies `letterCrossRefineDet`
via `letterRefineAnnulus_det`, `letterRefineRect_det`, `lcRefineMeta_of_closed`, and
`letterCrossCycles_of_prep`. -/
theorem letterCrossRefine_cert (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc) :
    Nonempty (LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) := by
  classical
  obtain ⟨_, _, hS, _, hCyl, _, hc, hP, _, _, _, hlink0, hgap, hgap_ge⟩ := hpre
  let blk : Fin ((BandKind.letter .crosscap).blocks * idx.r) → Fin idx.K :=
    fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  have hblk : StrictMono blk := fun _ _ hab => hab
  have hlink : IsRayLinkage idx.S idx.P (bandRayPairs (.letter .crosscap) idx.r blk) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
    rw [hℓ] at hlink0; rwa [surfaceWordPairs_crosscap_eq hK] at hlink0
  have hin : ∀ k i, (blk i).1 < (idx.gap k).1 := fun k i => by
    have h1 := hgap_ge k; rw [hℓ] at h1
    have hi : i.1 < 2 * idx.r := by simpa [letterCross_blocks] using i.2
    simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps] at h1
    change i.1 < (idx.gap k).1; wr_omega
  -- 1. Refined annulus `msA` with `LetterKeepsSides` and exact metadata.
  obtain ⟨msA, hmsA_eq, hmsA_sides, hmsA_cl⟩ := letterRefineAnnulus_det sc.ext.rc
  have hmetaA := lcRefineMeta_of_closed sc.ext.rc.hM_out_valid sc.ext.rc.outerCells
    (fun c hc' => let ⟨hnd, _, _, hf, happ, _, _⟩ := sc.ext.rc.houterCells_props c hc'
      ⟨hnd, sc.ext.rc.houterCells_ord c hc', hf, happ⟩)
    sc.ext.rc.houterCells_disj msA hmsA_eq hmsA_cl
  -- 2. Refined rectangle `msR` with exact metadata.
  obtain ⟨msR, hmsR_eq, hmsR_cl⟩ := letterRefineRect_det sc.ext.rc rc.prep.rect
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ :=
    rectMapLift_props sc.ext.rc rc.prep.rect
  have hmetaR := lcRefineMeta_of_closed hMr_val (liftRectCells sc.ext.rc rc.prep.rect)
    (fun c hc' => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc'; ⟨hnd, hle, hf, happ⟩)
    hcsr_disj msR hmsR_eq hmsR_cl
  -- 3. Level cycles `cyc` from `letterCrossCycles_of_prep`.
  obtain ⟨cyc⟩ := letterCrossCycles_of_prep hS hCyl hn hc_room
    (fun j : Fin idx.r => idx.L.getD j.1 ⟨[], []⟩)
    (fun j => idx.P (letterBlkX blk j)) (fun j => idx.P (letterBlkY blk j))
    Fin.elim0 (fun k => idx.P (idx.gap k))
    (fun _ => hP.1 _) (fun _ => hP.1 _) (fun j => j.elim0) (fun _ => hP.1 _)
    (letterCross_all_disj hP hblk hgap hin) (letterCross_all_cyc hP hblk hgap hin)
    (letterCross_P_disj hlink) sc.ext rc.prep
  -- 4. Align `letterCrossRefineDet` fields with `msA` and `msR`.
  have hM_out_eq : (letterCrossCropDet idx).M_out = sc.ext.rc.M_out := by
    rw [cc.hM_out_eq, sc.hrc]
  have houterCells_eq : (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells := by
    rw [cc.houterCells_eq, sc.hrc]
  have hM_rect_eq : (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect =
      rectMapLift sc.ext.rc rc.prep.rect := rc.hM_rect
  have hrectCells_eq : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells =
      liftRectCells sc.ext.rc rc.prep.rect := rc.hrectCells
  have hM_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A = msA.M'.toNodeMap := by
    simp only [letterCrossRefineDet, hM_out_eq, houterCells_eq, refineOrdCellsDet_self, hmsA_eq]
  have hM_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R = msR.M'.toNodeMap := by
    simp only [letterCrossRefineDet, hM_rect_eq, hrectCells_eq, refineOrdCellsDet_self, hmsR_eq]
  have hfaceAs_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A =
      (List.finRange sc.ext.rc.outerCells.length).map fun k => (msA.refs k).faceA.1 := by
    apply list_eq_map_finRange_of_getD
    · simp only [letterCrossRefineDet, houterCells_eq, lcRefineFaceAs, List.length_map,
        List.length_range]
    · intro k
      have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A =
          lcRefineFaceAs sc.ext.rc.M_out.F msA.M'.toNodeMap sc.ext.rc.outerCells
            sc.ext.rc.outerCells.length := by
        simp only [letterCrossRefineDet, hM_out_eq, houterCells_eq, refineOrdCellsDet_self, hmsA_eq]
      rw [h1]; exact (hmetaA k).1
  have hfaceBs_A : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A =
      (List.finRange sc.ext.rc.outerCells.length).map fun k => (msA.refs k).faceB.1 := by
    apply list_eq_map_finRange_of_getD
    · simp only [letterCrossRefineDet, houterCells_eq, lcRefineFaceBs, List.length_map,
        List.length_range]
    · intro k
      have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A =
          lcRefineFaceBs sc.ext.rc.M_out.F msA.M'.toNodeMap sc.ext.rc.outerCells
            sc.ext.rc.outerCells.length := by
        simp only [letterCrossRefineDet, hM_out_eq, houterCells_eq, refineOrdCellsDet_self, hmsA_eq]
      rw [h1]; exact (hmetaA k).2.1
  have hchordA : ∀ k : Fin sc.ext.rc.outerCells.length,
      ∀ a ∈ sc.ext.rc.outerCells[k].ports, ∀ b ∈ sc.ext.rc.outerCells[k].ports, a ≠ b →
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordA k.1 a b =
        ((msA.refs k).chord a b).1 := by
    intro k a ha b hb hab
    have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordA =
        lcRefineChordFn sc.ext.rc.M_out.F msA.M'.toNodeMap sc.ext.rc.outerCells
          sc.ext.rc.outerCells.length := by
      simp only [letterCrossRefineDet, hM_out_eq, houterCells_eq, refineOrdCellsDet_self, hmsA_eq]
    rw [h1]; exact (hmetaA k).2.2 a ha b hb hab
  have hfaceAs_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R =
      (List.finRange (liftRectCells sc.ext.rc rc.prep.rect).length).map fun k => (msR.refs k).faceA.1 := by
    apply list_eq_map_finRange_of_getD
    · simp only [letterCrossRefineDet, hrectCells_eq, lcRefineFaceAs, List.length_map,
        List.length_range]
    · intro k
      have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R =
          lcRefineFaceAs (rectMapLift sc.ext.rc rc.prep.rect).F msR.M'.toNodeMap
            (liftRectCells sc.ext.rc rc.prep.rect) (liftRectCells sc.ext.rc rc.prep.rect).length := by
        simp only [letterCrossRefineDet, hM_rect_eq, hrectCells_eq, refineOrdCellsDet_self, hmsR_eq]
      rw [h1]; exact (hmetaR k).1
  have hfaceBs_R : (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R =
      (List.finRange (liftRectCells sc.ext.rc rc.prep.rect).length).map fun k => (msR.refs k).faceB.1 := by
    apply list_eq_map_finRange_of_getD
    · simp only [letterCrossRefineDet, hrectCells_eq, lcRefineFaceBs, List.length_map,
        List.length_range]
    · intro k
      have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R =
          lcRefineFaceBs (rectMapLift sc.ext.rc rc.prep.rect).F msR.M'.toNodeMap
            (liftRectCells sc.ext.rc rc.prep.rect) (liftRectCells sc.ext.rc rc.prep.rect).length := by
        simp only [letterCrossRefineDet, hM_rect_eq, hrectCells_eq, refineOrdCellsDet_self, hmsR_eq]
      rw [h1]; exact (hmetaR k).2.1
  have hchordR : ∀ k : Fin (liftRectCells sc.ext.rc rc.prep.rect).length,
      ∀ a ∈ (liftRectCells sc.ext.rc rc.prep.rect)[k].ports,
      ∀ b ∈ (liftRectCells sc.ext.rc rc.prep.rect)[k].ports, a ≠ b →
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordR k.1 a b =
        ((msR.refs k).chord a b).1 := by
    intro k a ha b hb hab
    have h1 : (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordR =
        lcRefineChordFn (rectMapLift sc.ext.rc rc.prep.rect).F msR.M'.toNodeMap
          (liftRectCells sc.ext.rc rc.prep.rect) (liftRectCells sc.ext.rc rc.prep.rect).length := by
      simp only [letterCrossRefineDet, hM_rect_eq, hrectCells_eq, refineOrdCellsDet_self, hmsR_eq]
    rw [h1]; exact (hmetaR k).2.2 a ha b hb hab
  exact ⟨{
    msA := msA, hmsA_sides := hmsA_sides, msR := msR, cyc := cyc
    hS := hS, hCyl := hCyl
    hX_orth := fun _ => hP.1 _, hY_orth := fun _ => hP.1 _, hG2_orth := fun _ => hP.1 _
    hAll_disj := letterCross_all_disj hP hblk hgap hin
    hP_disj := letterCross_P_disj hlink
    hM_A := hM_A, hfaceAs_A := hfaceAs_A, hfaceBs_A := hfaceBs_A, hchordA := hchordA
    hM_R := hM_R, hfaceAs_R := hfaceAs_R, hfaceBs_R := hfaceBs_R, hchordR := hchordR
  }⟩

end

end MinorDecomp
