/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Nest.BandAlgoLetterHandleCertCells
import MinorDecomp.Nest.BandAlgoLetterHandleCertDiag
import MinorDecomp.Nest.BandAlgoLetterChildRays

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
      intro p hp q hq hpq
      rw [hget] at hp hq
      change (letterRefineDet M0 cells).chord k.1 p q ≠ (letterRefineDet M0 cells).chord k.1 q p
      rw [hch k p hp q hq hpq, hch k q hq p hp (Ne.symm hpq)]
      exact hrev0 p hp q hq hpq
    have hinj : ∀ x ∈ (cells.getD k.1 emptyCell).ports, ∀ p ∈ (cells.getD k.1 emptyCell).ports,
        ∀ q ∈ (cells.getD k.1 emptyCell).ports, x ≠ p → x ≠ q → p ≠ q →
        id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 x p) ≠
          id (lcRefineChordFn M0.F (letterRefineDet M0 cells).M cells cells.length k.1 x q) := by
      intro x hx p hp q hq hxp hxq hpq
      rw [hget] at hx hp hq
      change (letterRefineDet M0 cells).chord k.1 x p ≠ (letterRefineDet M0 cells).chord k.1 x q
      rw [hch k x hx p hp hxp, hch k x hx q hq hxq]
      exact hinj0 x hx p hp q hq hxp hxq hpq
    rcases lcRefineChordFn_diag M0.F (letterRefineDet M0 cells).M cells cells.length k.1 id
        hnd_k hrev hinj ha' with ⟨b', hb', hba, heq⟩ | heq
    · rw [hget] at hb'
      change (letterRefineDet M0 cells).chord k.1 a a = (letterRefineDet M0 cells).chord k.1 a b' at heq
      rw [heq, hch k a ha b' hb' (Ne.symm hba), hM]
      exact ((ms.refs k).chord a b').2
    · change (letterRefineDet M0 cells).chord k.1 a a = (letterRefineDet M0 cells).faceAs.getD k.1 0 at heq
      rw [heq, hfa k, hM]
      exact (ms.refs k).faceA.2
  · rw [hch k a ha b hb hab, hM]
    exact ((ms.refs k).chord a b).2

private lemma lhRun_lpChordLookup10_drop10 (ch : List ℕ) (k a b : ℕ) :
    lpChordLookup10 (ch.drop 10) k a b = lpChordLookup10 ch (k + 1) a b := by
  unfold lpChordLookup10
  have hd : ∀ s, (ch.drop 10).getD (10 * k + s) 0 = ch.getD (10 * (k + 1) + s) 0 := fun s => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; wr_omega
  have hd0 := hd 0; simp only [Nat.add_zero] at hd0
  simp only [hd0, hd 1, hd 2, hd 3, hd 4, hd 5, hd 6, hd 7, hd 8, hd 9]

private lemma lhRun_lpChordLookup10_mapRow (dst src : List ℕ) (mp : List ℕ) (j k a b : ℕ)
    (hrow : ∀ s < 10, dst.getD (10 * j + s) 0 = (lcMapChordRowDet src mp k).getD s 0) :
    lpChordLookup10 dst j a b = mp.getD (lpChordLookup10 src k a b) 0 := by
  refine lpChordLookup10_remap src dst (fun z => mp.getD z 0) ?_ ?_
  · intro s hs
    rw [hrow s (by wr_omega)]
    unfold lcMapChordRowDet
    interval_cases s <;> rfl
  · intro s hs4 hs10
    rw [hrow s hs10]
    unfold lcMapChordRowDet
    interval_cases s <;> rfl

private lemma lhRunKeepFrom_one_lpChord
    {cells : List Cell} {fAs fBs side srcCh : List ℕ} {srcF : ℕ}
    {mpFn : ℕ → ℕ} {ch : ℕ → ℕ → ℕ → ℕ}
    (hch_lt : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports,
      ch k.1 a b < srcF)
    (hch_eq : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports,
      lpChordLookup10 srcCh k.1 a b = ch k.1 a b) :
    let R := (List.range cells.length).filterMap
      (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)
    let K := lhKeepFrom cells fAs fBs side mpFn ch
    ∀ j (hj : j < R.length) a b,
      a ∈ (R[j]'hj).1.ports → b ∈ (R[j]'hj).1.ports →
      lpChordLookup10 (R.map (·.2.2.2)).flatten j a b =
        (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  have key : ∀ (ks : List ℕ), (∀ k ∈ ks, k < cells.length) →
      let R := ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)
      let K := (ks.filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        (cells.getD k emptyCell, mpFn (fAs.getD k 0), mpFn (fBs.getD k 0), fun a b => mpFn (ch k a b))
      ∀ j (hj : j < R.length) a b,
        a ∈ (R.getD j (emptyCell, 0, 0, [])).1.ports → b ∈ (R.getD j (emptyCell, 0, 0, [])).1.ports →
        lpChordLookup10 (R.map (·.2.2.2)).flatten j a b =
          (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    intro ks
    induction ks with
    | nil => intro _; dsimp only; intro j hj; simp at hj
    | cons k ks ih =>
      intro hks
      have hklt : k < cells.length := hks k (by simp)
      have ih' := ih (fun x hx => hks x (by simp [hx]))
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hcond : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
      · have hsome : lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh k =
            some (cells.getD k emptyCell, (tab srcF mpFn).getD (fAs.getD k 0) 0,
              (tab srcF mpFn).getD (fBs.getD k 0) 0,
              lcMapChordRowDet srcCh (tab srcF mpFn) k) := by
          unfold lcPieceCellRec; exact ite_eq_left hcond
        simp only [hsome, hcond, and_self, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons]
        intro j hj a b ha hb
        cases j with
        | zero =>
          simp only [List.getD_cons_zero] at ha hb ⊢
          have hget : cells.getD k emptyCell = cells[k]'hklt := List.getD_eq_getElem _ _ hklt
          rw [hget] at ha hb
          have hrow : ∀ s < 10,
              (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten).getD (10 * 0 + s) 0 =
              (lcMapChordRowDet srcCh (tab srcF mpFn) k).getD s 0 := fun s hs => by
            simp only [Nat.mul_zero, Nat.zero_add]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, lcMapChordRowDet_length]; wr_omega),
              List.getElem_append_left (by simp only [lcMapChordRowDet_length]; exact hs),
              List.getD_eq_getElem _ _ (by simp only [lcMapChordRowDet_length]; exact hs)]
          rw [lhRun_lpChordLookup10_mapRow _ srcCh (tab srcF mpFn) 0 k a b hrow,
            hch_eq ⟨k, hklt⟩ a ha b hb,
            List.getD_eq_getElem _ _ (by simp; exact hch_lt ⟨k, hklt⟩ a ha b hb),
            surf_getElem_tab]
        | succ j' =>
          simp only [List.getD_cons_succ] at ha hb ⊢
          have hj' : j' < (ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).length := by
            simp only [List.length_cons] at hj; wr_omega
          have hdrop : lpChordLookup10 (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
              ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten) (j' + 1) a b =
              lpChordLookup10 ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten j' a b := by
            have h1 := lhRun_lpChordLookup10_drop10 (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
              ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten) j' a b
            have hdrop_eq : (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten).drop 10 =
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten := by
              rw [List.drop_append, lcMapChordRowDet_length]
              simp [lcMapChordRowDet_length]
            rw [hdrop_eq] at h1
            exact h1.symm
          rw [hdrop]
          exact ih' j' hj' a b ha hb
      · have hnone : lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh k = none := by
          unfold lcPieceCellRec; exact ite_eq_right hcond
        simp only [hnone, decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih'
  intro R K j hj a b ha hb
  have hg : R.getD j (emptyCell, 0, 0, []) = R[j]'hj := List.getD_eq_getElem _ _ hj
  exact key (List.range cells.length) (fun _ hk => List.mem_range.mp hk) j hj a b
    (hg.symm ▸ ha) (hg.symm ▸ hb)

private lemma lhRunFlatMap_lpChordLookup10_mem {ι : Type*}
    (l : List ι) (R : ι → List (Cell × ℕ × ℕ × List ℕ))
    (K : ι → List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)))
    (h10 : ∀ x ∈ l, ∀ r ∈ R x, r.2.2.2.length = 10)
    (hlen : ∀ x ∈ l, (R x).length = (K x).length)
    (hcell : ∀ x ∈ l, ∀ j (hj : j < (R x).length),
      ∀ a b, a ∈ ((R x)[j]'hj).1.ports → b ∈ ((R x)[j]'hj).1.ports →
        lpChordLookup10 ((R x).map (·.2.2.2)).flatten j a b =
          ((K x).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) :
    ∀ j (hj : j < (l.flatMap R).length) a b,
      a ∈ ((l.flatMap R)[j]'hj).1.ports → b ∈ ((l.flatMap R)[j]'hj).1.ports →
      lpChordLookup10 ((l.flatMap R).map (·.2.2.2)).flatten j a b =
        ((l.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj a b ha hb
    simp only [List.flatMap_cons] at hj ha hb ⊢
    have hx10 : ((R x).map (·.2.2.2)).flatten.length = 10 * (R x).length := by
      rw [List.length_flatten, List.map_map]
      have hm : ((R x).map (List.length ∘ fun r => r.2.2.2)) = List.replicate (R x).length 10 := by
        apply List.ext_getElem (by simp); intro k hk _; simp [h10 x (by simp) _ (List.getElem_mem _)]
      rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hflat_eq : ((R x ++ xs.flatMap R).map (·.2.2.2)).flatten =
        ((R x).map (·.2.2.2)).flatten ++ ((xs.flatMap R).map (·.2.2.2)).flatten := by
      simp [List.map_append, List.flatten_append]
    rw [hflat_eq]
    by_cases hlt : j < (R x).length
    · rw [List.getElem_append_left hlt] at ha hb
      have hkx : j < (K x).length := by rw [← hlen x (by simp)]; exact hlt
      have hKget : (K x ++ xs.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0) =
          (K x).getD j (emptyCell, 0, 0, fun _ _ => 0) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
          List.getElem_append_left hkx, List.getD_eq_getElem _ _ hkx]
      rw [hKget]
      have hch_pref : lpChordLookup10 (((R x).map (·.2.2.2)).flatten ++
          ((xs.flatMap R).map (·.2.2.2)).flatten) j a b =
          lpChordLookup10 ((R x).map (·.2.2.2)).flatten j a b := by
        unfold lpChordLookup10
        have hget : ∀ s < 10, (((R x).map (·.2.2.2)).flatten ++
            ((xs.flatMap R).map (·.2.2.2)).flatten).getD (10 * j + s) 0 =
            ((R x).map (·.2.2.2)).flatten.getD (10 * j + s) 0 := fun s hs => by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx10]; wr_omega),
            List.getElem_append_left (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
        have h0 := hget 0 (by wr_omega); simp only [Nat.add_zero] at h0
        simp only [h0, hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega),
          hget 4 (by wr_omega), hget 5 (by wr_omega), hget 6 (by wr_omega),
          hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
      rw [hch_pref]
      exact hcell x (by simp) j hlt a b ha hb
    · have hj' : j - (R x).length < (xs.flatMap R).length := by
        rw [List.length_append] at hj; wr_omega
      rw [List.getElem_append_right (by wr_omega)] at ha hb
      have hKget : (K x ++ xs.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0) =
          (xs.flatMap K).getD (j - (R x).length) (emptyCell, 0, 0, fun _ _ => 0) := by
        have hkx := hlen x (by simp)
        by_cases hjm : j - (R x).length < (xs.flatMap K).length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
            List.getElem_append_right (by wr_omega), List.getD_eq_getElem _ _ hjm]
          congr 1; wr_omega
        · rw [List.getD_eq_default _ _ (by rw [List.length_append]; wr_omega),
            List.getD_eq_default _ _ (by wr_omega)]
      rw [hKget]
      have hch_suf : lpChordLookup10 (((R x).map (·.2.2.2)).flatten ++
          ((xs.flatMap R).map (·.2.2.2)).flatten) j a b =
          lpChordLookup10 ((xs.flatMap R).map (·.2.2.2)).flatten (j - (R x).length) a b := by
        unfold lpChordLookup10
        have hget : ∀ s < 10, (((R x).map (·.2.2.2)).flatten ++
            ((xs.flatMap R).map (·.2.2.2)).flatten).getD (10 * j + s) 0 =
            ((xs.flatMap R).map (·.2.2.2)).flatten.getD (10 * (j - (R x).length) + s) 0 := fun s hs => by
          by_cases hbd : 10 * (j - (R x).length) + s < ((xs.flatMap R).map (·.2.2.2)).flatten.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx10]; wr_omega),
              List.getElem_append_right (by wr_omega),
              List.getD_eq_getElem _ _ hbd]
            congr 1; wr_omega
          · rw [List.getD_eq_default _ _ (by rw [List.length_append, hx10]; wr_omega),
              List.getD_eq_default _ _ (by wr_omega)]
        have h0 := hget 0 (by wr_omega); simp only [Nat.add_zero] at h0
        simp only [h0, hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega),
          hget 4 (by wr_omega), hget 5 (by wr_omega), hget 6 (by wr_omega),
          hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
      rw [hch_suf]
      exact ih (fun y hy => h10 y (by simp [hy])) (fun y hy => hlen y (by simp [hy]))
        (fun y hy => hcell y (by simp [hy])) (j - (R x).length) hj' a b ha hb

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
  have hsuA := lhRfA_meta hrun
  have hMout := lhCr_M_out hrun
  have hOC := lhCr_outerCells hrun
  have hndA : ∀ c ∈ cr.ring.outerCells, c.ports.Nodup := fun c hc => by
    have hc' : c ∈ (lhSetup hrun).ext.rc.outerCells := by rwa [← hOC]
    exact ((lhSetup hrun).ext.rc.houterCells_props c hc').1
  have hchA_lt : ∀ k : Fin cr.ring.outerCells.length, ∀ a ∈ cr.ring.outerCells[k].ports,
      ∀ b ∈ cr.ring.outerCells[k].ports, rfA.chord k.1 a b < rfA.M.F := by
    have h1 := lhRun_refineChord_lt_all (lhSetup hrun).msA
      (by have h0 := hsuA.1; unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun k => by have h0 := (hsuA.2 k).1; unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hsuA.2 k).2.2 a ha b hb hab
        unfold lhRfA at h0; rwa [hMout, hOC] at h0)
      (fun c hc => ((lhSetup hrun).ext.rc.houterCells_props c hc).1)
    intro k a ha b hb
    have hk' : k.1 < (lhSetup hrun).ext.rc.outerCells.length := by rw [← hOC]; exact k.2
    have h1' := h1 ⟨k.1, hk'⟩ a (by simp only [← hOC]; exact ha) b (by simp only [← hOC]; exact hb)
    change (letterRefineDet cr.ring.M_out cr.ring.outerCells).chord k.1 a b <
      (letterRefineDet cr.ring.M_out cr.ring.outerCells).M.F
    generalize k.1 = kn at h1' ⊢
    dsimp only [cr]; rw [hMout, hOC]; exact h1'
  have hchA_tab : ∀ k : Fin cr.ring.outerCells.length, ∀ a ∈ cr.ring.outerCells[k].ports,
      ∀ b ∈ cr.ring.outerCells[k].ports,
      lpChordLookup10 (lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
        cr.ring.outerCells.length) k.1 a b = rfA.chord k.1 a b := by
    intro k a ha b _
    exact lpChordLookup10_refineChordTab cr.ring.M_out.F rfA.M cr.ring.outerCells
      cr.ring.outerCells.length k.2 (ne_of_lt k.2)
      (fun _ => by
        rw [List.getD_eq_getElem _ _ k.2]
        exact ⟨ha, hndA _ (List.getElem_mem k.2)⟩)
  have hndR : ∀ (φ : Fin 2) c, c ∈ (rc φ).rectCells → c.ports.Nodup := fun φ c hc => by
    have hRC := (lhRcD_spec hrun φ).2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)
    have hc' : c ∈ liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ) := by rwa [← hRC]
    exact (hcsr_props c hc').1
  have hchR_lt : ∀ (φ : Fin 2) (k : Fin (rc φ).rectCells.length),
      ∀ a ∈ (rc φ).rectCells[k].ports, ∀ b ∈ (rc φ).rectCells[k].ports,
      (rfR φ).chord k.1 a b < (rfR φ).M.F := by
    intro φ
    have hMR := (lhRcD_spec hrun φ).1
    have hRC := (lhRcD_spec hrun φ).2.2.1
    have hmeta := lhRfR_meta hrun φ
    obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, _⟩ :=
      rectMapLift_props (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)
    have h1 := lhRun_refineChord_lt_all ((lhSetup hrun).msR φ)
      (by have h0 := hmeta.1; unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun k => by have h0 := (hmeta.2 k).1; unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun k a ha b hb hab => by
        have h0 := (hmeta.2 k).2.2 a ha b hb hab
        unfold lhRfR at h0; rwa [hMR, hRC] at h0)
      (fun c hc => (hcsr_props c hc).1)
    intro k a ha b hb
    have hk' : k.1 < (liftRectCells (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)).length := by
      rw [← hRC]; exact k.2
    have h1' := h1 ⟨k.1, hk'⟩ a (by simp only [← hRC]; exact ha) b (by simp only [← hRC]; exact hb)
    change (letterRefineDet (rc φ).M_rect (rc φ).rectCells).chord k.1 a b <
      (letterRefineDet (rc φ).M_rect (rc φ).rectCells).M.F
    generalize k.1 = kn at h1' ⊢
    dsimp only [rc]; rw [hMR, hRC]; exact h1'
  have hchR_tab : ∀ (φ : Fin 2) (k : Fin (rc φ).rectCells.length),
      ∀ a ∈ (rc φ).rectCells[k].ports, ∀ b ∈ (rc φ).rectCells[k].ports,
      lpChordLookup10 (lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
        (rc φ).rectCells.length) k.1 a b = (rfR φ).chord k.1 a b := by
    intro φ k a ha b _
    exact lpChordLookup10_refineChordTab (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
      (rc φ).rectCells.length k.2 (ne_of_lt k.2)
      (fun _ => by
        rw [List.getD_eq_getElem _ _ k.2]
        exact ⟨ha, hndR φ _ (List.getElem_mem k.2)⟩)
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
  have hR_def : lhRunSphPieceRecs cr rc rfA rfR sp = (List.range 8).flatMap Rfn := by
    unfold lhRunSphPieceRecs; rfl
  have hK_eq : lhRecsD idx st = (List.range 8).flatMap Kfn := rfl
  have hK_ch : ∀ k a b, sp.sphChord k a b =
      (((List.range 8).flatMap Kfn).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    intro k a b; rw [← hK_eq]; exact lhSpD_sphChord k a b
  have hR_len_one : ∀ i < 8, (Rfn i).length = (Kfn i).length := by
    have hkey : ∀ (cs : List Cell) (fAs fBs side srcCh : List ℕ) (srcF : ℕ)
        (mpFn : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ),
        ((List.range cs.length).filterMap (lcPieceCellRec cs fAs fBs side (tab srcF mpFn) srcCh)).length =
          (lhKeepFrom cs fAs fBs side mpFn ch).length := by
      intro cs fAs fBs side srcCh srcF mpFn ch
      have hlen_ks : ∀ (ks : List ℕ),
          (ks.filterMap (lcPieceCellRec cs fAs fBs side (tab srcF mpFn) srcCh)).length =
            (ks.filter fun k => decide (side.getD (fAs.getD k 0) 0 = 1 ∧
              side.getD (fBs.getD k 0) 0 = 1)).length := by
        intro ks; induction ks with
        | nil => rfl
        | cons k ks ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hc : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
          · have hs : ∃ v, lcPieceCellRec cs fAs fBs side (tab srcF mpFn) srcCh k = some v :=
              ⟨_, by unfold lcPieceCellRec; exact ite_eq_left hc⟩
            rcases hs with ⟨_, hs⟩
            rw [hs, decide_eq_true hc]; simp [ih]
          · have hn : lcPieceCellRec cs fAs fBs side (tab srcF mpFn) srcCh k = none := by
              unfold lcPieceCellRec; exact ite_eq_right hc
            rw [hn, decide_eq_false hc]; exact ih
      unfold lhKeepFrom; rw [List.length_map]; exact hlen_ks _
    have hA_len : ∀ i, srcs_t.getD i srcA_t = srcA_t → srcs_f.getD i srcA_f = srcA_f →
        (Rfn i).length = (Kfn i).length := fun i ht hf => by
      dsimp only [Rfn, Kfn]; rw [ht, hf]; exact hkey _ _ _ _ _ _ _ _
    have hR_len : ∀ (φ : Fin 2) i, srcs_t.getD i srcA_t = srcR_t φ → srcs_f.getD i srcA_f = srcR_f φ →
        (Rfn i).length = (Kfn i).length := fun φ i ht hf => by
      dsimp only [Rfn, Kfn]; rw [ht, hf]; exact hkey _ _ _ _ _ _ _ _
    intro i hi
    match i with
    | 0 => exact hA_len 0 rfl rfl
    | 1 => exact hR_len 1 1 rfl rfl
    | 2 => exact hA_len 2 rfl rfl
    | 3 => exact hR_len 0 3 rfl rfl
    | 4 => exact hA_len 4 rfl rfl
    | 5 => exact hR_len 1 5 rfl rfl
    | 6 => exact hA_len 6 rfl rfl
    | 7 => exact hR_len 0 7 rfl rfl
    | i + 8 => wr_omega
  have hone : ∀ i < 8, ∀ j (hj : j < (Rfn i).length) a b,
      a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports →
      lpChordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
        ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    have hA_one : ∀ (i : ℕ), srcs_t.getD i srcA_t = srcA_t → srcs_f.getD i srcA_f = srcA_f →
        ∀ j (hj : j < (Rfn i).length) a b,
          a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports →
          lpChordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
            ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
      intro i ht hf
      have h2 := lhRunKeepFrom_one_lpChord (fAs := rfA.faceAs) (fBs := rfA.faceBs)
        (side := (pieces.getD i sp.W1).side) (srcCh := chA)
        (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
        hchA_lt hchA_tab
      dsimp only [Rfn, Kfn]; rw [ht, hf]; exact h2
    have hR_one : ∀ (φ : Fin 2) (i : ℕ),
        srcs_t.getD i srcA_t = srcR_t φ → srcs_f.getD i srcA_f = srcR_f φ →
        ∀ j (hj : j < (Rfn i).length) a b,
          a ∈ ((Rfn i)[j]'hj).1.ports → b ∈ ((Rfn i)[j]'hj).1.ports →
          lpChordLookup10 ((Rfn i).map (·.2.2.2)).flatten j a b =
            ((Kfn i).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
      intro φ i ht hf
      have h2 := lhRunKeepFrom_one_lpChord (fAs := (rfR φ).faceAs) (fBs := (rfR φ).faceBs)
        (side := (pieces.getD i sp.W1).side) (srcCh := chR φ)
        (mpFn := fun z => liftP i ((pieces.getD i sp.W1).otn.getD z 0))
        (hchR_lt φ) (hchR_tab φ)
      dsimp only [Rfn, Kfn]; rw [ht, hf]; exact h2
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
  have h10 : ∀ i ∈ List.range 8, ∀ r ∈ Rfn i, r.2.2.2.length = 10 := by
    intro i _ r hr
    simp only [Rfn, List.mem_filterMap] at hr
    rcases hr with ⟨_, _, hrec⟩
    unfold lcPieceCellRec at hrec; split_ifs at hrec; cases hrec; rfl
  have hlenR : ((List.range 8).flatMap Rfn).length = sp.sphCells.length := by
    have h1 := congrArg List.length hF.hRecs_cells
    rw [List.length_map, hR_def] at h1
    exact h1
  unfold LhRunSphChordOk
  refine ⟨hF.hsphFaceAs_len, hF.hsphFaceBs_len, ?_, ?_⟩
  · rw [lhRunSphChordTab_length, hR_def, hlenR]
  · intro k hk a ha b hb
    have hk' : k < sp.sphCells.length := hk
    have hkR : k < ((List.range 8).flatMap Rfn).length := by rw [hlenR]; exact hk'
    have hcell_eq : (((List.range 8).flatMap Rfn)[k]'hkR).1 = sp.sphCells.getD k emptyCell := by
      rw [List.getD_eq_getElem _ _ hk']
      have h1 : (((List.range 8).flatMap Rfn).map (·.1))[k]'(by simp [hlenR]; exact hk') =
          sp.sphCells[k]'hk' := List.getElem_of_eq (by rw [← hR_def]; exact hF.hRecs_cells) _
      simpa only [List.getElem_map] using h1
    have ha' : a ∈ (((List.range 8).flatMap Rfn)[k]'hkR).1.ports := by rw [hcell_eq]; exact ha
    have hb' : b ∈ (((List.range 8).flatMap Rfn)[k]'hkR).1.ports := by rw [hcell_eq]; exact hb
    have hch_all := lhRunFlatMap_lpChordLookup10_mem (List.range 8) Rfn Kfn h10
      (fun i hi => hR_len_one i (List.mem_range.mp hi))
      (fun i hi => hone i (List.mem_range.mp hi)) k hkR a b ha' hb'
    rw [hK_ch]
    unfold lhRunSphChordTab
    rw [hR_def]
    exact hch_all

end

end MinorDecomp
