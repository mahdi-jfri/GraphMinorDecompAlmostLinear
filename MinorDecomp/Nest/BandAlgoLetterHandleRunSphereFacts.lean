/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
public import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
public import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import all MinorDecomp.Nest.BandAlgoLetterHandleCertSphere
import all MinorDecomp.Nest.BandAlgoLetterHandleCertCells
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Bundled Pure Facts (`BandAlgoLetterHandleRunSphereFacts`)

Defines `LhRunSphereFacts idx st` and proves `lhRunSphereFacts_of`: extracts all pure
structural facts about `letterHandleSphereDet` needed to verify Stage (d) (`lhRunSphere`)
from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet
  lhRunSphPieceRecs lhRunSphChordTab

/-- All pure mathematical facts about `idx`, `st`, and `sp := letterHandleSphereDet ...` needed
to verify Stage (d) (`lhRunSphere`), derived once from `idx.ℓ = .handle`,
`Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st`. -/
structure LhRunSphereFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hn10 : 10 ≤ idx.n
  hr2 : 2 ≤ idx.r
  h4r_le_K : 4 * idx.r ≤ idx.K
  hg_room : (letterHandleCropDet idx).ring.g + 3 * idx.n + 3 < idx.s
  hG_edges : ∀ e : Fin idx.S.graph.m,
    (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n
  hA_valid : (lhSpD idx st).A_sph.IsValid
  hA_chi : (lhSpD idx st).A_sph.eulerChar = 2
  hfOpen_lt : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F
  hfOut_lt : (lhSpD idx st).fOut < (lhSpD idx st).A_sph.F
  hsphFaceAs_len : (lhSpD idx st).sphFaceAs.length = (lhSpD idx st).sphCells.length
  hsphFaceBs_len : (lhSpD idx st).sphFaceBs.length = (lhSpD idx st).sphCells.length
  hsphFaceAs_lt : ∀ u ∈ (lhSpD idx st).sphFaceAs, u < (lhSpD idx st).A_sph.F
  hsphFaceBs_lt : ∀ u ∈ (lhSpD idx st).sphFaceBs, u < (lhSpD idx st).A_sph.F
  hD_len : (lhSpD idx st).D.length = 3 * idx.n + 2
  hΓ_len : (lhSpD idx st).lv.Γ.length = 3 * idx.n + 2
  hD_edges : ∀ i < 3 * idx.n + 2,
    ((lhSpD idx st).D.getD i ⟨[], []⟩).edges.length =
      ((lhSpD idx st).D.getD i ⟨[], []⟩).verts.length
  hD_verts_lt : ∀ i < 3 * idx.n + 2,
    ∀ v ∈ ((lhSpD idx st).D.getD i ⟨[], []⟩).verts, v < idx.S.graph.n
  hD_edges_lt : ∀ i < 3 * idx.n + 2,
    ∀ e ∈ ((lhSpD idx st).D.getD i ⟨[], []⟩).edges, e < idx.S.graph.m
  hΓ_lt : ∀ i < 3 * idx.n + 2,
    ∀ z ∈ (lhSpD idx st).lv.Γ.getD i [], z < (lhSpD idx st).A_sph.F
  hΓ_cyc : ∀ i < 3 * idx.n + 2,
    (lhSpD idx st).A_sph.toMap.IsCycle
      (lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD i []))
  hRecs_cells :
    (lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
      (lhSpD idx st)).map (·.1) = (lhSpD idx st).sphCells
  hRecs_faceAs :
    (lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
      (lhSpD idx st)).map (·.2.1) = (lhSpD idx st).sphFaceAs
  hRecs_faceBs :
    (lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
      (lhSpD idx st)).map (·.2.2.1) = (lhSpD idx st).sphFaceBs
  hChordTab_eq :
    ∀ (k : Fin (lhSpD idx st).sphCells.length),
      ∀ a ∈ (lhSpD idx st).sphCells[k].ports, ∀ b ∈ (lhSpD idx st).sphCells[k].ports, a ≠ b →
        chordLookup10 (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st)
          (lhRfA idx) (lhRfR idx st) (lhSpD idx st)) k.1 a b =
          (lhSpD idx st).sphChord k.1 a b
  hΓ_trace : ∀ i < 3 * idx.n + 2,
    traceCycleDet ((lhSpD idx st).D.getD i ⟨[], []⟩)
      (lcIsNodeFn (lhSpD idx st).A_sph idx.S.graph.n)
      (lcEdgeCellFn (lhSpD idx st).sphCells idx.S.graph.m)
      (chordLookup10 (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st)
        (lhRfA idx) (lhRfR idx st) (lhSpD idx st))) =
      (lhSpD idx st).lv.Γ.getD i []
  hSelAll_len : ∀ φ : Fin 2, (lhRcD idx st φ).selAll.length = 8 * idx.n
  hSel_lt : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n → lhSelDet (lhRcD idx st) φ k < idx.r
  hRails_len : ∀ φ : Fin 2, (lhRcD idx st φ).rails_S.length = 8 * idx.n
  hRail_path : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n →
    (lhRailDet (lhRcD idx st) φ k).edges.length + 1 = (lhRailDet (lhRcD idx st) φ k).verts.length ∧
    0 < (lhRailDet (lhRcD idx st) φ k).verts.length
  hRad_path : ∀ k < 4 * idx.r,
    (lhRay idx k).edges.length + 1 = (lhRay idx k).verts.length ∧
    (∀ v ∈ (lhRay idx k).verts, v < idx.S.graph.n)
  hRing_props : ∀ i ≤ 3 * idx.n + 2,
    (lhRingAtDet idx (letterHandleCropDet idx) i).edges.length =
      (lhRingAtDet idx (letterHandleCropDet idx) i).verts.length ∧
    0 < (lhRingAtDet idx (letterHandleCropDet idx) i).verts.length ∧
    (∀ v ∈ (lhRingAtDet idx (letterHandleCropDet idx) i).verts, v < idx.S.graph.n)

set_option maxHeartbeats 1200000 in
/-- Extract all bundled Stage (d) facts from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`,
and `lhRunStripPost idx st`. -/
theorem lhRunSphereFacts_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhRunSphereFacts idx st := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  have hsuA := lhRfA_meta hrun
  have hA_valid : sp.A_sph.IsValid := by
    rw [← lhSph_M pc]; exact (lhSph pc).valid
  have hA_chi : sp.A_sph.eulerChar = 2 := by
    rw [← lhSph_M pc]; exact (lhSph pc).sphere
  have hfOpen_lt : sp.fOpen < sp.A_sph.F := by
    rw [lhSph_fOpen_val pc, ← lhSph_M pc]; exact (lhSph pc).fOpen.2
  have hfOut_lt : sp.fOut < sp.A_sph.F := by
    rw [lhSph_fOut_val pc, ← lhSph_M pc]; exact (lhSph pc).fOut.2
  have hsphCells_eq := lhSph_sphCells pc
  have hsphFaceAs_eq := lhSph_sphFaceAs pc
  have hsphFaceBs_eq := lhSph_sphFaceBs pc
  have hD_len : sp.D.length = 3 * idx.n + 2 := lhSpD_D_length (idx := idx) (st := st)
  have hΓ_len : sp.lv.Γ.length = 3 * idx.n + 2 := lhSpD_lvΓ_length (idx := idx) (st := st)
  have hfA_lt : ∀ k < cr.ring.outerCells.length, rfA.faceAs.getD k 0 < rfA.M.F := fun k hk => by
    have h1 := (hsuA.2 ⟨k, by rwa [← lhCr_outerCells hrun]⟩).1
    rw [h1, hsuA.1]; exact ((lhSetup hrun).msA.refs _).faceA.2
  have hfB_lt : ∀ k < cr.ring.outerCells.length, rfA.faceBs.getD k 0 < rfA.M.F := fun k hk => by
    have h1 := (hsuA.2 ⟨k, by rwa [← lhCr_outerCells hrun]⟩).2.1
    rw [h1, hsuA.1]; exact ((lhSetup hrun).msA.refs _).faceB.2
  have hchA_lt : ∀ k : Fin cr.ring.outerCells.length, ∀ a ∈ cr.ring.outerCells[k].ports,
      ∀ b ∈ cr.ring.outerCells[k].ports, a ≠ b → rfA.chord k.1 a b < rfA.M.F := by
    intro k a ha b hb hab
    have hk' : k.1 < (lhSetup hrun).ext.rc.outerCells.length := by
      rw [← lhCr_outerCells hrun]; exact k.2
    have ha' : a ∈ ((lhSetup hrun).ext.rc.outerCells[k.1]'hk').ports := by
      have h := lhCr_outerCells hrun; simp only [← h]; exact ha
    have hb' : b ∈ ((lhSetup hrun).ext.rc.outerCells[k.1]'hk').ports := by
      have h := lhCr_outerCells hrun; simp only [← h]; exact hb
    have h1 := (hsuA.2 ⟨k.1, hk'⟩).2.2 a ha' b hb' hab
    rw [h1, hsuA.1]; exact (((lhSetup hrun).msA.refs ⟨k.1, hk'⟩).chord a b).2
  have hchA_tab : ∀ k : Fin cr.ring.outerCells.length, ∀ a ∈ cr.ring.outerCells[k].ports,
      ∀ b ∈ cr.ring.outerCells[k].ports, a ≠ b →
      chordLookup10 (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
        cr.ring.outerCells.length) k.1 a b = rfA.chord k.1 a b := by
    have hMout := lhCr_M_out hrun
    have hOC := lhCr_outerCells hrun
    have h1 : ∀ k : Fin (lhSetup hrun).ext.rc.outerCells.length,
        ∀ a ∈ (lhSetup hrun).ext.rc.outerCells[k].ports,
        ∀ b ∈ (lhSetup hrun).ext.rc.outerCells[k].ports, a ≠ b →
        chordLookup10 (lcRefineChordTabDet (lhSetup hrun).ext.rc.M_out.F
          (letterRefineDet (lhSetup hrun).ext.rc.M_out (lhSetup hrun).ext.rc.outerCells).M
          (lhSetup hrun).ext.rc.outerCells (lhSetup hrun).ext.rc.outerCells.length) k.1 a b =
          (letterRefineDet (lhSetup hrun).ext.rc.M_out (lhSetup hrun).ext.rc.outerCells).chord k.1 a b :=
      lhRun_refineChordTab_lookup (lhSetup hrun).msA
        (by have h0 := hsuA.1; dsimp only [rfA, lhRfA] at h0; rwa [hMout, hOC] at h0)
        (fun k a ha b hb hab => by
          have h0 := (hsuA.2 k).2.2 a ha b hb hab
          dsimp only [rfA, lhRfA] at h0; rwa [hMout, hOC] at h0)
        (fun c hc => ((lhSetup hrun).ext.rc.houterCells_props c hc).1)
    intro k a ha b hb hab
    have hk' : k.1 < (lhSetup hrun).ext.rc.outerCells.length := by rw [← hOC]; exact k.2
    have h1' := h1 ⟨k.1, hk'⟩ a (by simp only [← hOC]; exact ha)
      b (by simp only [← hOC]; exact hb) hab
    change chordLookup10 (lcRefineChordTabDet cr.ring.M_out.F
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).M cr.ring.outerCells
      cr.ring.outerCells.length) k.1 a b =
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).chord k.1 a b
    change chordLookup10 _ k.1 a b = _ at h1'
    generalize k.1 = kn at h1' ⊢
    dsimp only [cr]; rw [hMout, hOC]; exact h1'
  have hfRA_lt : ∀ (φ : Fin 2) (k : ℕ), k < (rc φ).rectCells.length →
      (rfR φ).faceAs.getD k 0 < (rfR φ).M.F ∧ (rfR φ).faceBs.getD k 0 < (rfR φ).M.F := by
    intro φ k hk
    have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    have h1 := hmeta.2 ⟨k, by rwa [← hRC]⟩
    rw [h1.1, h1.2.1, hmeta.1]
    exact ⟨(((lhSetup hrun).msR φ).refs _).faceA.2, (((lhSetup hrun).msR φ).refs _).faceB.2⟩
  have hchR_lt : ∀ (φ : Fin 2) (k : Fin (rc φ).rectCells.length),
      ∀ a ∈ (rc φ).rectCells[k].ports, ∀ b ∈ (rc φ).rectCells[k].ports, a ≠ b →
        (rfR φ).chord k.1 a b < (rfR φ).M.F := by
    intro φ k a ha b hb hab
    have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    have hk' : k.1 < (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
      rw [← hRC]; exact k.2
    have h1 := (hmeta.2 ⟨k.1, hk'⟩).2.2 a (by simp only [← hRC]; exact ha)
      b (by simp only [← hRC]; exact hb) hab
    rw [h1, hmeta.1]; exact ((((lhSetup hrun).msR φ).refs ⟨k.1, hk'⟩).chord a b).2
  have hchR_tab : ∀ (φ : Fin 2) (k : Fin (rc φ).rectCells.length),
      ∀ a ∈ (rc φ).rectCells[k].ports, ∀ b ∈ (rc φ).rectCells[k].ports, a ≠ b →
        chordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
          (rc φ).rectCells.length) k.1 a b = (rfR φ).chord k.1 a b := by
    intro φ
    have hMR := (lhRcD_spec hrun φ).1
    have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)
    have h1 := lhRun_refineChordTab_lookup ((lhSetup hrun).msR φ)
      (by have h0 := hmeta.1; dsimp only [rfR, lhRfR] at h0; rwa [hMR, hRC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hmeta.2 k).2.2 a ha b hb hab
        dsimp only [rfR, lhRfR] at h0; rwa [hMR, hRC] at h0)
      (fun c hc => (hcsr_props c hc).1)
    intro k a ha b hb hab
    have hk' : k.1 < (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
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
  have hRecs_all :
      (lhRunSphPieceRecs cr rc rfA rfR sp).map (·.1) = sp.sphCells ∧
      (lhRunSphPieceRecs cr rc rfA rfR sp).map (·.2.1) = sp.sphFaceAs ∧
      (lhRunSphPieceRecs cr rc rfA rfR sp).map (·.2.2.1) = sp.sphFaceBs ∧
      ∀ (k : Fin sp.sphCells.length),
        ∀ a ∈ sp.sphCells[k].ports, ∀ b ∈ sp.sphCells[k].ports, a ≠ b →
          chordLookup10 (lhRunSphChordTab cr rc rfA rfR sp) k.1 a b = sp.sphChord k.1 a b := by
    let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    let pst := letterPasteRingDet
      (letterHandleSkelDet rc sp.Xb sp.Yb sp.inG1 sp.inG2 sp.inG3 sp.inG4
        sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
      (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
    let liftP (i : ℕ) : ℕ → ℕ := pst.2.2.getD i id
    let chA := lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells cr.ring.outerCells.length
    let chR (φ : Fin 2) := lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
      (rc φ).rectCells.length
    let srcA_t := (cr.ring.outerCells, rfA.faceAs, rfA.faceBs, chA, rfA.M.F)
    let srcR_t (φ : Fin 2) := ((rc φ).rectCells, (rfR φ).faceAs, (rfR φ).faceBs, chR φ, (rfR φ).M.F)
    let srcs_t := [srcA_t, srcR_t 1, srcA_t, srcR_t 0, srcA_t, srcR_t 1, srcA_t, srcR_t 0]
    let srcA_f := (cr.ring.outerCells, rfA.faceAs, rfA.faceBs, rfA.chord)
    let srcR_f (φ : Fin 2) := ((rc φ).rectCells, (rfR φ).faceAs, (rfR φ).faceBs, (rfR φ).chord)
    let srcs_f := [srcA_f, srcR_f 1, srcA_f, srcR_f 0, srcA_f, srcR_f 1, srcA_f, srcR_f 0]
    let Rfn (i : ℕ) :=
      let s := srcs_t.getD i srcA_t; let pc_i := pieces.getD i sp.W1
      let mp := (List.range s.2.2.2.2).map fun z => liftP i (pc_i.otn.getD z 0)
      (List.range s.1.length).filterMap (lcPieceCellRec s.1 s.2.1 s.2.2.1 pc_i.side mp s.2.2.2.1)
    let Kfn (i : ℕ) :=
      let s := srcs_f.getD i srcA_f; let pc_i := pieces.getD i sp.W1
      lhKeepFrom s.1 s.2.1 s.2.2.1 pc_i.side (fun z => liftP i (pc_i.otn.getD z 0)) s.2.2.2
    have hR_def : lhRunSphPieceRecs cr rc rfA rfR sp = (List.range 8).flatMap Rfn := by
      unfold lhRunSphPieceRecs; rfl
    have hK_eq : lhRecsD idx st = (List.range 8).flatMap Kfn := rfl
    have hK_cells : sp.sphCells = ((List.range 8).flatMap Kfn).map (·.1) := by
      rw [← hK_eq]; exact lhSpD_sphCells
    have hK_fA : sp.sphFaceAs = ((List.range 8).flatMap Kfn).map (·.2.1) := by
      rw [← hK_eq]; exact lhSpD_sphFaceAs
    have hK_fB : sp.sphFaceBs = ((List.range 8).flatMap Kfn).map (·.2.2.1) := by
      rw [← hK_eq]; exact lhSpD_sphFaceBs
    have hK_ch : ∀ k a b, sp.sphChord k a b =
        (((List.range 8).flatMap Kfn).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
      intro k a b; rw [← hK_eq]; exact lhSpD_sphChord k a b
    have hone : ∀ i < 8,
        (Rfn i).map (·.1) = (Kfn i).map (·.1) ∧
        (Rfn i).map (·.2.1) = (Kfn i).map (·.2.1) ∧
        (Rfn i).map (·.2.2.1) = (Kfn i).map (·.2.2.1) ∧
        ∀ j (hj : j < (Rfn i).length) a b,
          a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports → a ≠ b →
          chordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
            ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
      have hA_one : ∀ (i : ℕ), srcs_t.getD i srcA_t = srcA_t → srcs_f.getD i srcA_f = srcA_f →
          (Rfn i).map (·.1) = (Kfn i).map (·.1) ∧
          (Rfn i).map (·.2.1) = (Kfn i).map (·.2.1) ∧
          (Rfn i).map (·.2.2.1) = (Kfn i).map (·.2.2.1) ∧
          ∀ j (hj : j < (Rfn i).length) a b,
            a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports → a ≠ b →
            chordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
              ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
        intro i ht hf
        have h1 := lhRunKeepFrom_one_eq (side := (pieces.getD i sp.W1).side) (srcCh := chA)
          (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
          (ch := rfA.chord) hfA_lt hfB_lt
        have h2 := lhRunKeepFrom_one_chord (fAs := rfA.faceAs) (fBs := rfA.faceBs)
          (side := (pieces.getD i sp.W1).side) (srcCh := chA)
          (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
          hchA_lt hchA_tab
        dsimp only [Rfn, Kfn]; rw [ht, hf]
        exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
      have hR_one : ∀ (φ : Fin 2) (i : ℕ),
          srcs_t.getD i srcA_t = srcR_t φ → srcs_f.getD i srcA_f = srcR_f φ →
          (Rfn i).map (·.1) = (Kfn i).map (·.1) ∧
          (Rfn i).map (·.2.1) = (Kfn i).map (·.2.1) ∧
          (Rfn i).map (·.2.2.1) = (Kfn i).map (·.2.2.1) ∧
          ∀ j (hj : j < (Rfn i).length) a b,
            a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports → a ≠ b →
            chordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
              ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
        intro φ i ht hf
        have h1 := lhRunKeepFrom_one_eq (side := (pieces.getD i sp.W1).side) (srcCh := chR φ)
          (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
          (ch := (rfR φ).chord) (fun k hk => (hfRA_lt φ k hk).1) (fun k hk => (hfRA_lt φ k hk).2)
        have h2 := lhRunKeepFrom_one_chord (fAs := (rfR φ).faceAs) (fBs := (rfR φ).faceBs)
          (side := (pieces.getD i sp.W1).side) (srcCh := chR φ)
          (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
          (hchR_lt φ) (hchR_tab φ)
        dsimp only [Rfn, Kfn]; rw [ht, hf]
        exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
      intro i hi
      match i with
      | 0 => exact hA_one 0 rfl rfl
      | 1 => exact hR_one 1 1 rfl rfl
      | 2 => exact hA_one 2 rfl rfl
      | 3 => exact hR_one 0 3 rfl rfl
      | 4 => exact hA_one 4 rfl rfl
      | 5 => exact hR_one 1 5 rfl rfl
      | 6 => exact hA_one 6 rfl rfl
      | 7 => exact hR_one 0 7 rfl rfl
      | i + 8 => wr_omega
    have hmap_flat : ∀ {γ : Type} (f1 : Cell × ℕ × ℕ × List ℕ → γ)
        (f2 : Cell × ℕ × ℕ × (ℕ → ℕ → ℕ) → γ),
        (∀ i < 8, (Rfn i).map f1 = (Kfn i).map f2) →
        ((List.range 8).flatMap Rfn).map f1 = ((List.range 8).flatMap Kfn).map f2 := by
      intro γ f1 f2 heq
      rw [List.map_flatMap, List.map_flatMap]
      exact List.flatMap_congr fun i hi => heq i (List.mem_range.mp hi)
    have hC := hmap_flat (·.1) (·.1) (fun i hi => (hone i hi).1)
    have hFA := hmap_flat (·.2.1) (·.2.1) (fun i hi => (hone i hi).2.1)
    have hFB := hmap_flat (·.2.2.1) (·.2.2.1) (fun i hi => (hone i hi).2.2.1)
    refine ⟨by rw [hR_def, hK_cells, hC], by rw [hR_def, hK_fA, hFA],
      by rw [hR_def, hK_fB, hFB], fun k a ha b hb hab => ?_⟩
    have hlenR : ((List.range 8).flatMap Rfn).length = sp.sphCells.length := by
      rw [hK_cells, ← hC, List.length_map]
    have hkR : k.1 < ((List.range 8).flatMap Rfn).length := by rw [hlenR]; exact k.2
    have hcell_eq : (((List.range 8).flatMap Rfn)[k.1]'hkR).1 = sp.sphCells[k] := by
      have hcc : ((List.range 8).flatMap Rfn).map (·.1) = sp.sphCells := by
        rw [hK_cells, hC]
      have h1 : (((List.range 8).flatMap Rfn).map (·.1))[k.1]'(by simp [hlenR]) =
          sp.sphCells[k] := List.getElem_of_eq hcc (by simp [hlenR])
      simpa only [List.getElem_map] using h1
    have h10 : ∀ i ∈ List.range 8, ∀ r ∈ Rfn i, r.2.2.2.length = 10 := by
      intro i _ r hr
      simp only [Rfn, List.mem_filterMap] at hr
      rcases hr with ⟨_, _, hrec⟩
      unfold lcPieceCellRec at hrec; split_ifs at hrec; cases hrec; rfl
    have hlen_i : ∀ i ∈ List.range 8, (Rfn i).length = (Kfn i).length := by
      intro i hi
      have := congrArg List.length (hone i (List.mem_range.mp hi)).1
      simpa using this
    have ha' : a ∈ (((List.range 8).flatMap Rfn)[k.1]'hkR).1.ports := by rw [hcell_eq]; exact ha
    have hb' : b ∈ (((List.range 8).flatMap Rfn)[k.1]'hkR).1.ports := by rw [hcell_eq]; exact hb
    have hch_all := lhRunFlatMap_chordLookup10_mem (List.range 8) Rfn Kfn h10 hlen_i
      (fun i hi => (hone i (List.mem_range.mp hi)).2.2.2) k.1 hkR a b ha' hb' hab
    rw [hK_ch]
    unfold lhRunSphChordTab
    rw [hR_def]
    exact hch_all
  have hΓ_trace : ∀ i < 3 * idx.n + 2,
      traceCycleDet (sp.D.getD i ⟨[], []⟩) (lcIsNodeFn sp.A_sph idx.S.graph.n)
        (lcEdgeCellFn sp.sphCells idx.S.graph.m)
        (chordLookup10 (lhRunSphChordTab cr rc rfA rfR sp)) = sp.lv.Γ.getD i [] := by
    intro i hi
    let fi : Fin (3 * idx.n + 2) := ⟨i, hi⟩
    have hD_eq : sp.D.getD i ⟨[], []⟩ = (lhSphMoved pc).D fi := lhSph_D_getD pc fi
    have hΓ_eq : sp.lv.Γ.getD i [] =
        traceCycleDet ((lhSphMoved pc).D fi) (lcIsNodeFn sp.A_sph idx.S.graph.n)
          (lcEdgeCellFn sp.sphCells idx.S.graph.m) sp.sphChord := by
      rw [lhSph_lvΓ pc fi]
      exact (lhSphMoved pc).withDetTraces_Γ _ _ _ _ _ _ fi
    rw [hD_eq, hΓ_eq]
    let hB := lhSphMoved pc
    have hcongr : ∀ (c1 c2 : ℕ → ℕ → ℕ → ℕ),
        (∀ (k : Fin hB.cells.length), ∀ a ∈ hB.cells[k].ports, ∀ b ∈ hB.cells[k].ports, a ≠ b →
          c1 k.1 a b = ((hB.refs k).chord a b).1) →
        (∀ (k : Fin hB.cells.length), ∀ a ∈ hB.cells[k].ports, ∀ b ∈ hB.cells[k].ports, a ≠ b →
          c2 k.1 a b = ((hB.refs k).chord a b).1) →
        traceCycleDet (hB.D fi) (lcIsNodeFn sp.A_sph idx.S.graph.n)
          (lcEdgeCellFn sp.sphCells idx.S.graph.m) c1 =
        traceCycleDet (hB.D fi) (lcIsNodeFn sp.A_sph idx.S.graph.n)
          (lcEdgeCellFn sp.sphCells idx.S.graph.m) c2 := by
      intro c1 c2 hc1 hc2
      classical
      let D := hB.D fi
      have hD := hB.D_cyc fi
      let P : ℕ → Bool := fun t => decide (hB.M.IsNode (D.verts.getD t 0))
      have hE0 : D.edges.getD 0 0 ∈ D.edges := by
        rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact hD.1)]; exact List.getElem_mem _
      obtain ⟨k₀, -⟩ := hB.D_cov fi _ hE0
      have hex : ∀ t, ∃ k : Fin hB.cells.length, t < D.verts.length → D.edges.getD t 0 ∈ hB.cells[k].edges := by
        intro t
        by_cases ht : t < D.verts.length
        · have hE : D.edges.getD t 0 ∈ D.edges := by
            rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact ht)]; exact List.getElem_mem _
          obtain ⟨k, hk⟩ := hB.D_cov fi _ hE; exact ⟨k, fun _ => hk⟩
        · exact ⟨k₀, fun h => absurd h ht⟩
      choose cell hcell using hex
      have hnp : letterNP D.verts.length P = traceCycleNodeIdxs D (lcIsNodeFn sp.A_sph idx.S.graph.n) := by
        apply List.filter_congr; intro t ht
        have ht' := List.mem_range.mp ht
        simp only [P]; rw [List.getD_eq_getElem _ _ ht']
        exact Bool.eq_iff_iff.mpr (by
          rw [decide_eq_true_eq]
          exact (lhSphMoved_isNode pc _ (hD.2.2.2.2.1 _ (List.getElem_mem ht'))).symm)
      have h3 : 3 ≤ (letterNP D.verts.length P).length := by
        have hΓ := hB.Γ_len fi
        have hBlab : ∀ c ∈ hB.Γ fi, ∃ v, hB.M.lab c = some v := fun c hc => by
          obtain ⟨⟨v, _, hv⟩, _⟩ := hB.Γ_lab fi c hc; exact ⟨v, hv⟩
        have hlen := NodeMap.cycle_length_eq_filter_nodes hB.valid (hB.Γ_cyc fi) hBlab hD.2.2.1 (hB.Γ_nodes fi)
        have hmap : (letterNP D.verts.length P).map (fun t => D.verts.getD t 0) =
            D.verts.filter (fun v => decide (hB.M.IsNode v)) := by
          have hv : D.verts = (List.range D.verts.length).map (fun t => D.verts.getD t 0) := by
            apply List.ext_getElem (by simp); intro j h1 h2
            simp only [List.getElem_map, List.getElem_range]
            exact (List.getD_eq_getElem _ _ h1).symm
          conv_rhs => rw [hv]
          rw [List.filter_map]; rfl
        have h2 := congrArg List.length hmap; simp only [List.length_map] at h2
        change (hB.Γ fi).length = (D.verts.filter (fun v => decide (hB.M.IsNode v))).length at hlen
        wr_omega
      have Htr : LetterTraceHyp idx.S.graph hB.M hB.cells D P cell :=
        { edges := hB.cell_edges, uniq := fun e i i' h h' => by by_contra hne; exact hB.cell_edisj i i' hne e h h'
          np := hB.cell_np, sh := hB.cell_sh, cyc := hD, hP := fun _ => by simp only [P, decide_eq_true_eq]
          hcell := fun t ht => hcell t ht, three := h3 }
      have heval : ∀ (cFn : ℕ → ℕ → ℕ → ℕ),
          (∀ (k : Fin hB.cells.length), ∀ a ∈ hB.cells[k].ports, ∀ b ∈ hB.cells[k].ports, a ≠ b →
            cFn k.1 a b = ((hB.refs k).chord a b).1) →
          traceCycleDet D (lcIsNodeFn sp.A_sph idx.S.graph.n)
            (lcEdgeCellFn sp.sphCells idx.S.graph.m) cFn =
            (letterTrace hB.refs D P cell).map Fin.val := fun cFn hcFn => by
        apply List.ext_getElem
        · simp [letterTrace_length, traceCycleDet, hnp]
        · intro k h1 h2
          have hk : k < (letterNP D.verts.length P).length := by simpa [traceCycleDet, hnp] using h1
          rw [List.getElem_map, letterTrace_getElem hB.refs D P cell (by rw [letterTrace_length]; exact hk)]
          simp only [traceCycleDet, List.getElem_map, List.getElem_range]
          rw [← hnp, lhSphMoved_edgeCell pc _ _ (Htr.hcell _ (letterNP_lt hk)),
            hcFn _ _ (Htr.port_cur hk) _ (Htr.port_next hk) (Htr.ne_next hk)]
      exact (heval c1 hc1).trans (heval c2 hc2).symm
    exact hcongr _ _ (fun k a ha b hb hab => by
      have hk' : k.1 < sp.sphCells.length := by rw [lhSphMoved_sphCells pc]; exact k.2
      have hcell : sp.sphCells[k.1]'hk' = hB.cells[k] := List.getElem_of_eq (lhSphMoved_sphCells pc) hk'
      rw [hRecs_all.2.2.2 ⟨k.1, hk'⟩ a (hcell.symm ▸ ha) b (hcell.symm ▸ hb) hab]
      exact lhSphMoved_chord pc k a ha b hb hab) (lhSphMoved_chord pc)
  have hr2 : 2 ≤ idx.r := by
    have hD1 : 1 ≤ wallBandStepD idx.p := by
      have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
      have h2 := wall_lemma106A_pos idx.p
      unfold wallBandStepD; wr_omega
    have hmul : 1 * 10 ≤ wallBandStepD idx.p * idx.n := Nat.mul_le_mul hD1 H.hn
    have hhr := H.hr; wr_omega
  have hg_room : cr.ring.g + 3 * idx.n + 3 < idx.s := by
    have hg : cr.ring.g = idx.c + Wall.lemma106L idx.p + 1 := by
      rw [cc.hring, cc.ring.hg_eq]
    rw [hg]; exact bandStep_g_room H.hn H.hc_room
  have hG_edges : ∀ e : Fin idx.S.graph.m,
      (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n := fun e => by
    obtain ⟨i, hi, -⟩ := idx.hR.2.2.2.2.2.2.2.2.1 e.1 e.2
    obtain ⟨_, h1, h2⟩ := idx.hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem i.2) e.1 hi
    have hv := (idx.hR.2.2.2.2.1 _ (List.getElem_mem i.2)).2.2.1
    exact ⟨hv _ h1, hv _ h2⟩
  have hsphFaceAs_len : sp.sphFaceAs.length = sp.sphCells.length := by
    rw [hsphFaceAs_eq, hsphCells_eq]; simp
  have hsphFaceBs_len : sp.sphFaceBs.length = sp.sphCells.length := by
    rw [hsphFaceBs_eq, hsphCells_eq]; simp
  have hsphFaceAs_lt : ∀ u ∈ sp.sphFaceAs, u < sp.A_sph.F := by
    intro u hu
    rw [hsphFaceAs_eq] at hu
    rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    rw [← lhSph_M pc]; exact ((lhSph pc).refs k).faceA.2
  have hsphFaceBs_lt : ∀ u ∈ sp.sphFaceBs, u < sp.A_sph.F := by
    intro u hu
    rw [hsphFaceBs_eq] at hu
    rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    rw [← lhSph_M pc]; exact ((lhSph pc).refs k).faceB.2
  have hD_edges : ∀ i < 3 * idx.n + 2,
      (sp.D.getD i ⟨[], []⟩).edges.length = (sp.D.getD i ⟨[], []⟩).verts.length := fun i hi => by
    rw [lhSph_D_getD pc ⟨i, hi⟩]; exact ((lhSph pc).D_cyc ⟨i, hi⟩).2.1
  have hD_verts_lt : ∀ i < 3 * idx.n + 2,
      ∀ v ∈ (sp.D.getD i ⟨[], []⟩).verts, v < idx.S.graph.n := fun i hi v hv => by
    rw [lhSph_D_getD pc ⟨i, hi⟩] at hv; exact ((lhSph pc).D_cyc ⟨i, hi⟩).2.2.2.2.1 v hv
  have hD_edges_lt : ∀ i < 3 * idx.n + 2,
      ∀ e ∈ (sp.D.getD i ⟨[], []⟩).edges, e < idx.S.graph.m := fun i hi e he => by
    rw [lhSph_D_getD pc ⟨i, hi⟩] at he
    obtain ⟨k, hk⟩ := (lhSph pc).D_cov ⟨i, hi⟩ e he
    exact ((lhSph pc).cell_edges _ (List.getElem_mem k.2) e hk).1
  have hΓ_lt : ∀ i < 3 * idx.n + 2, ∀ z ∈ sp.lv.Γ.getD i [], z < sp.A_sph.F := fun i hi z hz => by
    rw [lhSph_lvΓ pc ⟨i, hi⟩] at hz
    rcases List.mem_map.mp hz with ⟨f, _, rfl⟩
    rw [← lhSph_M pc]; exact f.2
  have hΓ_cyc : ∀ i < 3 * idx.n + 2,
      sp.A_sph.toMap.IsCycle (lcFlagsFin sp.A_sph (sp.lv.Γ.getD i [])) := fun i hi => by
    have hfl_map := (lhSph pc).lcFlagsFin_level (lhSph_M pc) ⟨i, hi⟩ (lhSph_lvΓ pc ⟨i, hi⟩)
    have hfl : lcFlagsFin sp.A_sph (sp.lv.Γ.getD i []) = (lhSph pc).Γ ⟨i, hi⟩ :=
      (List.map_injective_iff.mpr Fin.val_injective) hfl_map
    rw [hfl]; exact (lhSph pc).Γ_cyc ⟨i, hi⟩
  have hRailsG_len : ∀ φ : Fin 2, (rc φ).rails_g.length = 8 * idx.n := fun φ => by
    dsimp only [rc, lhRcD]
    unfold letterHandleRectDet
    rw [letterStripRectDet_rails_g]
    simp
  have hSelAll_len : ∀ φ : Fin 2, (rc φ).selAll.length = 8 * idx.n := fun φ => by
    have h1 : (rc φ).selAll.length = (rc φ).rails_g.length := by
      dsimp only [rc, lhRcD]; unfold letterHandleRectDet
      rw [letterStripRectDet_selAll]; simp
    exact h1.trans (hRailsG_len φ)
  have hSel_lt : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n → lhSelDet rc φ k < idx.r := fun φ k hk => by
    rw [lhSelDet_eq hrun φ ⟨k, hk⟩]; exact (run.sel φ ⟨k, hk⟩).2
  have hRails_len : ∀ φ : Fin 2, (rc φ).rails_S.length = 8 * idx.n := fun φ => by
    have h1 : (rc φ).rails_S.length = (rc φ).rails_g.length := by
      dsimp only [rc, lhRcD]; unfold letterHandleRectDet
      rw [letterStripRectDet_rails_S]; simp
    exact h1.trans (hRailsG_len φ)
  have hRail_path : ∀ (φ : Fin 2) (k : ℕ), k < 8 * idx.n →
      (lhRailDet rc φ k).edges.length + 1 = (lhRailDet rc φ k).verts.length ∧
      0 < (lhRailDet rc φ k).verts.length := fun φ k hk => by
    rw [lhRailDet_eq hrun φ ⟨k, hk⟩]
    have hp := run.hst_paths φ ⟨k, hk⟩
    simp only [SocietyEmbed.pushPath, List.length_map]
    exact ⟨hp.2.2.1, List.length_pos_of_ne_nil hp.1⟩
  have hRad_path : ∀ k < 4 * idx.r,
      (lhRay idx k).edges.length + 1 = (lhRay idx k).verts.length ∧
      (∀ v ∈ (lhRay idx k).verts, v < idx.S.graph.n) := fun k hk => by
    have hK : 4 * idx.r ≤ idx.K := H.hK
    have hkK : k < idx.K := by wr_omega
    have hray : lhRay idx k = idx.P ⟨k, hkK⟩ := by unfold lhRay; simp [hkK]
    rw [hray]
    have hp := (H.hP.1 ⟨k, hkK⟩).1.1
    exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  have hRing_props : ∀ i ≤ 3 * idx.n + 2,
      (lhRingAtDet idx cr i).edges.length = (lhRingAtDet idx cr i).verts.length ∧
      0 < (lhRingAtDet idx cr i).verts.length ∧
      (∀ v ∈ (lhRingAtDet idx cr i).verts, v < idx.S.graph.n) := fun i hi => by
    have hlt : cr.ring.g + 1 + i < idx.s := by wr_omega
    have hr_eq : lhRingAtDet idx cr i = idx.C ⟨cr.ring.g + 1 + i, hlt⟩ := by
      unfold lhRingAtDet lhRing; simp [hlt]
    rw [hr_eq]
    have hc := (idx.hN.grounded ⟨cr.ring.g + 1 + i, hlt⟩).1
    exact ⟨hc.2.1, hc.1, hc.2.2.2.2.1⟩
  exact ⟨H.hn, hr2, H.hK, hg_room, hG_edges, hA_valid, hA_chi, hfOpen_lt, hfOut_lt,
    hsphFaceAs_len, hsphFaceBs_len, hsphFaceAs_lt, hsphFaceBs_lt,
    hD_len, hΓ_len, hD_edges, hD_verts_lt, hD_edges_lt, hΓ_lt, hΓ_cyc,
    hRecs_all.1, hRecs_all.2.1, hRecs_all.2.2.1, hRecs_all.2.2.2, hΓ_trace,
    hSelAll_len, hSel_lt, hRails_len, hRail_path, hRad_path, hRing_props⟩

end

end MinorDecomp
