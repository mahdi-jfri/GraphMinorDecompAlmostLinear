/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Nest.BandAlgoLetterRunSphereChordOk
import MinorDecomp.Nest.BandAlgoLetterHandleCertCells
import MinorDecomp.Nest.BandAlgoLetterHandleCertDiag
import MinorDecomp.Nest.BandAlgoLetterChildRays
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): Full-Pair Chord Table Correctness (`LhRunSphChordOk`)

Proves `lhRunSphChordOk_of`: under `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and
`lhRunStripPost idx st`, the 10-word chord table `lhRunSphChordTab cr rc rfA rfR sp` satisfies
`LhRunSphChordOk idx st` — i.e., `lpChordLookup10` matches `sp.sphChord k a b` for every sphere
cell `k` and **all** pairs of terminals `a, b` (including diagonal pairs `a = b`).
-/

namespace MinorDecomp

open WordRAM MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma lhRun_chord_ne_facts {M : NodeMap} {c : Cell} (r : CellRefinement M c) :
    (∀ p ∈ c.ports, ∀ q ∈ c.ports, p ≠ q → (r.chord p q).1 ≠ (r.chord q p).1) ∧
    ∀ a ∈ c.ports, ∀ p ∈ c.ports, ∀ q ∈ c.ports, a ≠ p → a ≠ q → p ≠ q →
      (r.chord a p).1 ≠ (r.chord a q).1 := by
  refine ⟨fun p hp q hq hpq h => hpq ?_, fun a ha p hp q hq hap haq hpq h => ?_⟩
  · have h1 := (r.chord_lab p hp q hq hpq).1
    rw [Fin.ext h, (r.chord_lab q hq p hp (Ne.symm hpq)).1] at h1
    exact (Option.some.inj h1).symm
  · have hse : M.SameEdge (r.chord a p) (r.chord a q) := by
      unfold Map.SameEdge; rw [Fin.ext h]
    rcases (r.chord_sameEdge_iff a ha p hp hap a ha q hq haq).mp hse with h' | h'
    · exact hpq h'.2
    · exact haq h'.1

private lemma lhRun_refineChord_lt_all {M0 : NodeMap} {cells : List Cell}
    (ms : MultiCellStep (letterBM M0) cells)
    (hM : (letterRefineDet M0 cells).M = ms.M'.toNodeMap)
    (hfa : ∀ k : Fin cells.length, (letterRefineDet M0 cells).faceAs.getD k.1 0 = (ms.refs k).faceA.1)
    (hch : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      (letterRefineDet M0 cells).chord k.1 a b = ((ms.refs k).chord a b).1)
    (hnd : ∀ c ∈ cells, c.ports.Nodup) :
    ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports,
      (letterRefineDet M0 cells).chord k.1 a b < (letterRefineDet M0 cells).M.F := by
  intro k a ha b hb
  by_cases hab : a = b
  · subst hab
    obtain ⟨hrev0, hinj0⟩ := lhRun_chord_ne_facts (ms.refs k)
    have hget : cells.getD k.1 emptyCell = cells[k] := List.getD_eq_getElem _ _ k.2
    have hnd_k : (cells.getD k.1 emptyCell).ports.Nodup := by rw [hget]; exact hnd _ (List.getElem_mem k.2)
    have ha' : a ∈ (cells.getD k.1 emptyCell).ports := by rw [hget]; exact ha
    have hrev : ∀ p ∈ (cells.getD k.1 emptyCell).ports, ∀ q ∈ (cells.getD k.1 emptyCell).ports,
        p ≠ q → id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 p q) ≠
          id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 q p) := by
      intro p hp q hq hpq; rw [hget] at hp hq
      change (letterRefineDet M0 cells).chord k.1 p q ≠ (letterRefineDet M0 cells).chord k.1 q p
      rw [hch k p hp q hq hpq, hch k q hq p hp (Ne.symm hpq)]; exact hrev0 p hp q hq hpq
    have hinj : ∀ x ∈ (cells.getD k.1 emptyCell).ports, ∀ p ∈ (cells.getD k.1 emptyCell).ports,
        ∀ q ∈ (cells.getD k.1 emptyCell).ports, x ≠ p → x ≠ q → p ≠ q →
        id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 x p) ≠
          id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 x q) := by
      intro x hx p hp q hq hxp hxq hpq; rw [hget] at hx hp hq
      change (letterRefineDet M0 cells).chord k.1 x p ≠ (letterRefineDet M0 cells).chord k.1 x q
      rw [hch k x hx p hp hxp, hch k x hx q hq hxq]; exact hinj0 x hx p hp q hq hxp hxq hpq
    rcases lcRefineChordFn_diag M0.F (letterRefineDet M0 cells).M cells cells.length k.1 id
        hnd_k hrev hinj ha' with ⟨b', hb', hba, heq⟩ | heq
    · rw [hget] at hb'
      change (letterRefineDet M0 cells).chord k.1 a a = (letterRefineDet M0 cells).chord k.1 a b' at heq
      rw [heq, hch k a ha b' hb' (Ne.symm hba), hM]; exact ((ms.refs k).chord a b').2
    · change (letterRefineDet M0 cells).chord k.1 a a = (letterRefineDet M0 cells).faceAs.getD k.1 0 at heq
      rw [heq, hfa k, hM]; exact (ms.refs k).faceA.2
  · rw [hch k a ha b hb hab, hM]; exact ((ms.refs k).chord a b).2

public section

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet
  letterHandleSkelDet letterRing8SkelDet letterHandleCropDet letterHandleRectDet

set_option maxHeartbeats 1200000 in
/-- **Stage (d) proves `LhRunSphChordOk idx st`**: the 10-word chord table produced by Stage (d)
has 10 words per cell and `lpChordLookup10` matches `sp.sphChord k a b` for every sphere cell `k`
and all pairs of terminals `a, b` (including `a = b`). -/
theorem lhRunSphChordOk_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhRunSphChordOk idx st := by
  have hF := lhRunSphereFacts_of idx hℓ hpre hst
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  have hsuA := lhRfA_meta hrun; have hMout := lhCr_M_out hrun; have hOC := lhCr_outerCells hrun
  have hndA : ∀ c ∈ cr.ring.outerCells, c.ports.Nodup := fun c hc =>
    ((lhSetup hrun).ext.rc.houterCells_props c (by rwa [← hOC])).1
  have hchA_all : ∀ k < cr.ring.outerCells.length, ∀ a ∈ (cr.ring.outerCells.getD k emptyCell).ports,
      ∀ b ∈ (cr.ring.outerCells.getD k emptyCell).ports,
      lpChordLookup10 (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
        cr.ring.outerCells.length) k a b = rfA.chord k a b ∧ rfA.chord k a b < rfA.M.F := by
    have h1 := lhRun_refineChord_lt_all (lhSetup hrun).msA
      (by have h0 := hsuA.1; unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun k => by have h0 := (hsuA.2 k).1; unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun k a ha b hb hab => by have h0 := (hsuA.2 k).2.2 a ha b hb hab; unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun c hc => ((lhSetup hrun).ext.rc.houterCells_props c hc).1)
    intro k hk a ha b hb
    refine ⟨lpChordLookup10_refineChordTab _ _ _ _ hk (ne_of_lt hk) (fun _ => ⟨ha, by
      rw [List.getD_eq_getElem _ _ hk]; exact hndA _ (List.getElem_mem hk)⟩), ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at ha hb
    have hk' : k < (lhSetup hrun).ext.rc.outerCells.length := by rw [← hOC]; exact hk
    have h1' := h1 ⟨k, hk'⟩ a (by simp only [← hOC]; exact ha) b (by simp only [← hOC]; exact hb)
    change (letterRefineDet cr.ring.M_out cr.ring.outerCells).chord k a b <
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).M.F
    dsimp only [cr]; rw [hMout, hOC]; exact h1'
  have hchR_all : ∀ (φ : Fin 2) k, k < (rc φ).rectCells.length →
      ∀ a ∈ ((rc φ).rectCells.getD k emptyCell).ports, ∀ b ∈ ((rc φ).rectCells.getD k emptyCell).ports,
      lpChordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
        (rc φ).rectCells.length) k a b = (rfR φ).chord k a b ∧ (rfR φ).chord k a b < (rfR φ).M.F := by
    intro φ
    have hMR := (lhRcD_spec hrun φ).1; have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)
    have h1 := lhRun_refineChord_lt_all ((lhSetup hrun).msR φ)
      (by have h0 := hmeta.1; unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun k => by have h0 := (hmeta.2 k).1; unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun k a ha b hb hab => by have h0 := (hmeta.2 k).2.2 a ha b hb hab; unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun c hc => (hcsr_props c hc).1)
    intro k hk a ha b hb
    refine ⟨lpChordLookup10_refineChordTab _ _ _ _ hk (ne_of_lt hk) (fun _ => ⟨ha, by
      rw [List.getD_eq_getElem _ _ hk]; exact (hcsr_props _ (by rw [← hRC]; exact List.getElem_mem hk)).1⟩), ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at ha hb
    have hk' : k < (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
      rw [← hRC]; exact hk
    have h1' := h1 ⟨k, hk'⟩ a (by simp only [← hRC]; exact ha) b (by simp only [← hRC]; exact hb)
    change (letterRefineDet (rc φ).M_rect (rc φ).rectCells).chord k a b <
      (letterRefineDet (rc φ).M_rect (rc φ).rectCells).M.F
    dsimp only [rc]; rw [hMR, hRC]; exact h1'
  let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  let pst := letterPasteRingDet
    (letterHandleSkelDet rc sp.Xb sp.Yb sp.inG1 sp.inG2 sp.inG3 sp.inG4
      sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
    (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
  let liftP (i : ℕ) : ℕ → ℕ := pst.2.2.getD i id
  let chA := lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells cr.ring.outerCells.length
  let chR (φ : Fin 2) := lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells (rc φ).rectCells.length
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
  have hmp_tab : ∀ (n : ℕ) (f : ℕ → ℕ) z, z < n → ((List.range n).map f).getD z 0 = f z := by
    intro n f z hz
    rw [List.getD_eq_getElem _ _ (by simp; exact hz), List.getElem_map, List.getElem_range]
  have hpiece : ∀ i ∈ List.range 8,
      (Rfn i).length = (Kfn i).length ∧ (∀ r ∈ Rfn i, r.2.2.2.length = 10) ∧
      ∀ j < (Rfn i).length,
        ∀ a ∈ ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
          ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    intro i hi
    have hi8 : i < 8 := List.mem_range.mp hi
    have hA_p : ∀ j, srcs_t.getD j srcA_t = srcA_t → srcs_f.getD j srcA_f = srcA_f →
        (Rfn j).length = (Kfn j).length ∧ (∀ r ∈ Rfn j, r.2.2.2.length = 10) ∧
        ∀ m < (Rfn j).length,
          ∀ a ∈ ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
          ∀ b ∈ ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
          lpChordLookup10 ((Rfn j).map (·.2.2.2)).flatten m a b =
            ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := fun j ht hf => by
      dsimp only [Rfn, Kfn]; rw [ht, hf]
      exact letterSph_pieceRec_one_lpChord (hmp_tab _ _) hchA_all
    have hR_p : ∀ (φ : Fin 2) j, srcs_t.getD j srcA_t = srcR_t φ → srcs_f.getD j srcA_f = srcR_f φ →
        (Rfn j).length = (Kfn j).length ∧ (∀ r ∈ Rfn j, r.2.2.2.length = 10) ∧
        ∀ m < (Rfn j).length,
          ∀ a ∈ ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
          ∀ b ∈ ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
          lpChordLookup10 ((Rfn j).map (·.2.2.2)).flatten m a b =
            ((Kfn j).getD m (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := fun φ j ht hf => by
      dsimp only [Rfn, Kfn]; rw [ht, hf]
      exact letterSph_pieceRec_one_lpChord (hmp_tab _ _) (hchR_all φ)
    match i with
    | 0 => exact hA_p 0 rfl rfl | 1 => exact hR_p 1 1 rfl rfl
    | 2 => exact hA_p 2 rfl rfl | 3 => exact hR_p 0 3 rfl rfl
    | 4 => exact hA_p 4 rfl rfl | 5 => exact hR_p 1 5 rfl rfl
    | 6 => exact hA_p 6 rfl rfl | 7 => exact hR_p 0 7 rfl rfl
    | _ + 8 => wr_omega
  have hAll := letterSph_flatMap_lpChordLookup10 (List.range 8) Rfn Kfn
    (fun i hi => (hpiece i hi).2.1) (fun i hi => (hpiece i hi).1) (fun i hi => (hpiece i hi).2.2)
  have hR_def : lhRunSphPieceRecs cr rc rfA rfR sp = (List.range 8).flatMap Rfn := rfl
  have hK_eq : lhRecsD idx st = (List.range 8).flatMap Kfn := rfl
  have hCells_eq : sp.sphCells = ((List.range 8).flatMap Kfn).map (·.1) := by
    rw [← hK_eq]; exact lhSpD_sphCells
  have hLenK : ((List.range 8).flatMap Kfn).length = sp.sphCells.length := by
    rw [hCells_eq, List.length_map]
  unfold LhRunSphChordOk
  refine ⟨hF.hsphFaceAs_len, hF.hsphFaceBs_len, ?_, ?_⟩
  · unfold lhRunSphChordTab; rw [hR_def, hAll.1, hLenK]
  · intro k hk a ha b hb
    have hkK : k < ((List.range 8).flatMap Kfn).length := hLenK ▸ hk
    have hcell_k : sp.sphCells.getD k emptyCell =
        (((List.range 8).flatMap Kfn).getD k (emptyCell, 0, 0, fun _ _ => 0)).1 := by
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkK]
      simpa only [List.getElem_map] using List.getElem_of_eq hCells_eq hk
    rw [hcell_k] at ha hb
    unfold lhRunSphChordTab
    rw [hR_def, lhSpD_sphChord, hK_eq]
    exact hAll.2 k hkK a ha b hb

end

end MinorDecomp
