/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts6
import MinorDecomp.Nest.BandAlgoGluePlanarRef
import MinorDecomp.Nest.BandAlgoLetterCrossRunRefineFacts
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import all MinorDecomp.Nest.BandAlgoGluePiece2
import all MinorDecomp.Nest.BandAlgoLetterCrossDet

/-!
# Full-Terminal `lpChordLookup10` Agreement for Stage (d) (`BandAlgoLetterCrossRunSphereChordOk`)

Proves `lcRunSphChordOk_of_valid`: under `Lemma107Pre wallBandStepD idx`, `idx.ℓ = .crosscap`, and
`LcRunValidStrip idx st`, the 10-word-per-cell flat chord table `lcRunSphChordTab idx st` written
by Stage (d) (`lcRunSphere`) satisfies `LcRunSphChordOk idx st` (`BandAlgoLetterCrossRunTabs2.lean`):

- `sp.sphFaceAs.length = sp.sphCells.length` and `sp.sphFaceBs.length = sp.sphCells.length`,
- `10 * sp.sphCells.length ≤ (lcRunSphChordTab idx st).length`, and
- for every cell `k < sp.sphCells.length` and every pair of terminals
  `a, b ∈ (sp.sphCells.getD k emptyCell).ports` (including `a = b`),
  `lpChordLookup10 (lcRunSphChordTab idx st) k a b = sp.sphChord k a b`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma lpChordLookup10_lt_of_slots {tb : List ℕ} {k a b F : ℕ}
    (h : ∀ s, 4 ≤ s → s < 10 → tb.getD (10 * k + s) 0 < F) :
    lpChordLookup10 tb k a b < F := by
  unfold lpChordLookup10
  dsimp only
  split_ifs <;> exact h _ (by wr_omega) (by wr_omega)

private lemma lpChordLookup10_append_left {t1 t2 : List ℕ} {n1 k a b : ℕ}
    (h1 : t1.length = 10 * n1) (hk : k < n1) :
    lpChordLookup10 (t1 ++ t2) k a b = lpChordLookup10 t1 k a b := by
  have hg : ∀ s < 10, (t1 ++ t2).getD (10 * k + s) 0 = t1.getD (10 * k + s) 0 := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
      ← List.getD_eq_getElem _ _ (by wr_omega)]
  unfold lpChordLookup10
  have h0 : (t1 ++ t2).getD (10 * k) 0 = t1.getD (10 * k) 0 := by simpa using hg 0 (by wr_omega)
  simp only [h0, hg 1 (by wr_omega), hg 2 (by wr_omega), hg 3 (by wr_omega), hg 4 (by wr_omega),
    hg 5 (by wr_omega), hg 6 (by wr_omega), hg 7 (by wr_omega), hg 8 (by wr_omega), hg 9 (by wr_omega)]

private lemma lpChordLookup10_append_right {t1 t2 : List ℕ} {n1 k a b : ℕ}
    (h1 : t1.length = 10 * n1) (hk : n1 ≤ k) :
    lpChordLookup10 (t1 ++ t2) k a b = lpChordLookup10 t2 (k - n1) a b := by
  have hg : ∀ s < 10, (t1 ++ t2).getD (10 * k + s) 0 = t2.getD (10 * (k - n1) + s) 0 := fun s hs => by
    simp only [List.getD_eq_getElem?_getD]
    rw [show 10 * k + s = t1.length + (10 * (k - n1) + s) by wr_omega,
      List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]
  unfold lpChordLookup10
  have h0 : (t1 ++ t2).getD (10 * k) 0 = t2.getD (10 * (k - n1)) 0 := by simpa using hg 0 (by wr_omega)
  simp only [h0, hg 1 (by wr_omega), hg 2 (by wr_omega), hg 3 (by wr_omega), hg 4 (by wr_omega),
    hg 5 (by wr_omega), hg 6 (by wr_omega), hg 7 (by wr_omega), hg 8 (by wr_omega), hg 9 (by wr_omega)]

private lemma lpChordLookup10_cat2 {t1 t2 : List ℕ} {K1 K2 : List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ))}
    {n1 n2 : ℕ} (ht1 : t1.length = 10 * n1) (hK1 : K1.length = n1)
    (h1 : ∀ k < n1, ∀ a ∈ (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t1 k a b = (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h2 : ∀ k < n2, ∀ a ∈ (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t2 k a b = (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (k : ℕ) (hk : k < n1 + n2)
    (a : ℕ) (ha : a ∈ ((K1 ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports)
    (b : ℕ) (hb : b ∈ ((K1 ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports) :
    lpChordLookup10 (t1 ++ t2) k a b =
      ((K1 ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  by_cases hlt : k < n1
  · have hget : (K1 ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0) =
        K1.getD k (emptyCell, 0, 0, fun _ _ => 0) := by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hget] at ha hb ⊢
    rw [lpChordLookup10_append_left ht1 hlt]
    exact h1 k hlt a ha b hb
  · have hge : n1 ≤ k := by wr_omega
    have hget : (K1 ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0) =
        K2.getD (k - n1) (emptyCell, 0, 0, fun _ _ => 0) := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by wr_omega), hK1]
    rw [hget] at ha hb ⊢
    rw [lpChordLookup10_append_right ht1 hge]
    exact h2 (k - n1) (by wr_omega) a ha b hb

private lemma lpChordLookup10_cat4 {t0 t1 t2 t3 : List ℕ}
    {K0 K1 K2 K3 : List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ))} {n0 n1 n2 n3 : ℕ}
    (ht0 : t0.length = 10 * n0) (ht1 : t1.length = 10 * n1)
    (ht2 : t2.length = 10 * n2) (_ht3 : t3.length = 10 * n3)
    (hK0 : K0.length = n0) (hK1 : K1.length = n1) (hK2 : K2.length = n2) (hK3 : K3.length = n3)
    (h0 : ∀ k < n0, ∀ a ∈ (K0.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K0.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t0 k a b = (K0.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h1 : ∀ k < n1, ∀ a ∈ (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t1 k a b = (K1.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h2 : ∀ k < n2, ∀ a ∈ (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t2 k a b = (K2.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h3 : ∀ k < n3, ∀ a ∈ (K3.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K3.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 t3 k a b = (K3.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (k : ℕ) (hk : k < (((K0 ++ K1) ++ K2) ++ K3).length)
    (a : ℕ) (ha : a ∈ ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports)
    (b : ℕ) (hb : b ∈ ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports) :
    lpChordLookup10 (((t0 ++ t1) ++ t2) ++ t3) k a b =
      ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  have hlen : (((K0 ++ K1) ++ K2) ++ K3).length = n0 + n1 + n2 + n3 := by
    simp only [List.length_append, hK0, hK1, hK2, hK3]
  have h01 := lpChordLookup10_cat2 ht0 hK0 h0 h1
  have h012 := lpChordLookup10_cat2 (t1 := t0 ++ t1) (t2 := t2) (K1 := K0 ++ K1) (K2 := K2)
    (n1 := n0 + n1) (n2 := n2) (by simp only [List.length_append, ht0, ht1]; wr_omega)
    (by simp only [List.length_append, hK0, hK1]) h01 h2
  exact lpChordLookup10_cat2 (t1 := (t0 ++ t1) ++ t2) (t2 := t3) (K1 := (K0 ++ K1) ++ K2) (K2 := K3)
    (n1 := n0 + n1 + n2) (n2 := n3) (by simp only [List.length_append, ht0, ht1, ht2]; wr_omega)
    (by simp only [List.length_append, hK0, hK1, hK2])
    h012 h3 k (by wr_omega) a ha b hb

private lemma lcRun_pieceRecPref_lpChTab_lookup (cells : List Cell) (fAs fBs side mp srcCh : List ℕ)
    (ch : ℕ → ℕ → ℕ → ℕ)
    (hsrc_lookup : ∀ k < cells.length, ∀ a ∈ (cells.getD k emptyCell).ports,
      ∀ b ∈ (cells.getD k emptyCell).ports, lpChordLookup10 srcCh k a b = ch k a b) :
    let R := lcPieceRecPref [] cells fAs fBs side mp srcCh cells.length
    let K := lhKeepFrom cells fAs fBs side (fun z => mp.getD z 0) ch
    let tb := (R.map (·.2.2.2)).flatten
    R.length = K.length ∧ tb.length = 10 * R.length ∧
    ∀ j < R.length,
      ∀ a ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 tb j a b = (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  dsimp only
  wr_set R := lcPieceRecPref [] cells fAs fBs side mp srcCh cells.length
  wr_set K := lhKeepFrom cells fAs fBs side (fun z => mp.getD z 0) ch
  wr_set tb := (R.map (·.2.2.2)).flatten
  have hRK := lcPieceRecPref_eq_lhKeepFrom cells fAs fBs side mp srcCh ch
  have hRL : R.length = K.length := by
    have := congrArg List.length hRK.1; simpa [R, K] using this
  have hR_ch10 : ∀ r ∈ R, r.2.2.2.length = 10 := by
    intro r hr
    simp only [R, lcPieceRecPref, List.nil_append, List.mem_filterMap] at hr
    obtain ⟨k, _, hk⟩ := hr
    unfold lcPieceCellRec at hk
    split_ifs at hk
    cases hk
    exact lcMapChordRowDet_length srcCh mp k
  have htb_len : tb.length = 10 * R.length :=
    lcPieceRecPref_chords_len [] (by simp) cells fAs fBs side mp srcCh cells.length
  refine ⟨hRL, htb_len, ?_⟩
  let pred : ℕ → Bool := fun k => decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  let L_kept := (List.range cells.length).filter pred
  have hR_eq : R = L_kept.map fun k =>
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        lcMapChordRowDet srcCh mp k) := by
    have key : ∀ l : List ℕ,
        l.filterMap (lcPieceCellRec cells fAs fBs side mp srcCh) =
        (l.filter pred).map fun k =>
          (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
            lcMapChordRowDet srcCh mp k) := by
      intro l; induction l with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
        · have hs : lcPieceCellRec cells fAs fBs side mp srcCh k =
              some (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
                lcMapChordRowDet srcCh mp k) := by
            unfold lcPieceCellRec; exact ite_eq_left h
          have hp : pred k = true := decide_eq_true h
          rw [hs, hp]; simp only [ih]; rfl
        · have hn : lcPieceCellRec cells fAs fBs side mp srcCh k = none := by
            unfold lcPieceCellRec; exact ite_eq_right h
          have hp : pred k = false := decide_eq_false h
          rw [hn, hp]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
    simpa [R, lcPieceRecPref, L_kept] using key (List.range cells.length)
  have hK_eq : K = L_kept.map fun k =>
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        fun a b => mp.getD (ch k a b) 0) := rfl
  intro j hj a ha b hb
  have hjL : j < L_kept.length := by simpa [hR_eq] using hj
  wr_set k := L_kept[j]'hjL
  have hk_lt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem hjL))
  have hKj : K.getD j (emptyCell, 0, 0, fun _ _ => 0) =
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        fun a b => mp.getD (ch k a b) 0) := by
    rw [List.getD_eq_getElem _ _ (by rw [hK_eq, List.length_map]; exact hjL)]
    simp [hK_eq, k]
  rw [hKj] at ha hb ⊢
  have htb_slot : ∀ s < 10, tb.getD (10 * j + s) 0 = (lcMapChordRowDet srcCh mp k).getD s 0 := by
    intro s hs
    have hRj : (R.map (·.2.2.2))[j]'(by simp; exact hj) = lcMapChordRowDet srcCh mp k := by
      simp [hR_eq, k]
    have hget : ∀ (ls : List (List ℕ)), (∀ x ∈ ls, x.length = 10) → ∀ (idx : ℕ) (hidx : idx < ls.length),
        ls.flatten.getD (10 * idx + s) 0 = ls[idx].getD s 0 := by
      intro ls h10 idx hidx
      induction ls generalizing idx with
      | nil => simp at hidx
      | cons x xs ih =>
        have hx10 : x.length = 10 := h10 x (List.mem_cons_self ..)
        cases idx with
        | zero =>
          simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
            ← List.getD_eq_getElem _ _ (by wr_omega)]
        | succ idx' =>
          have hidx' : idx' < xs.length := by simpa using hidx
          simp only [List.flatten_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
          rw [show 10 * (idx' + 1) + s = x.length + (10 * idx' + s) by wr_omega,
            List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]
          simpa [List.getD_eq_getElem?_getD] using ih (fun y hy => h10 y (List.mem_cons_of_mem x hy)) idx' hidx'
    have := hget (R.map (·.2.2.2)) (by intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hR_ch10 r hr) j (by simp; exact hj)
    rw [hRj] at this
    exact this
  have hrow : lpChordLookup10 tb j a b = mp.getD (lpChordLookup10 srcCh k a b) 0 := by
    refine lpChordLookup10_remap srcCh tb (fun z => mp.getD z 0) ?_ ?_
    · intro s hs
      rw [htb_slot s (by wr_omega)]
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by wr_omega) with rfl | rfl | rfl | rfl <;>
        simp [lcMapChordRowDet]
    · intro s hs1 hs2
      rw [htb_slot s hs2]
      rcases (show s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 by wr_omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lcMapChordRowDet]
  rw [hrow, hsrc_lookup k hk_lt a ha b hb]

private lemma lcKeep_lpChord_congr (cs : List Cell) (fAs fBs side otn : List ℕ)
    (f : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ)
    (hch_lt : ∀ k < cs.length, ∀ a ∈ (cs.getD k emptyCell).ports,
      ∀ b ∈ (cs.getD k emptyCell).ports, ch k a b < otn.length) :
    let K1 := lhKeepFrom cs fAs fBs side (fun z => (otn.map f).getD z 0) ch
    let K2 := lhKeepFrom cs fAs fBs side (fun z => f (otn.getD z 0)) ch
    ∀ j < K1.length,
      ∀ a ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b =
      (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  dsimp only
  wr_set L := (List.range cs.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  intro j hj a ha b hb
  have hjL : j < L.length := by simpa [lhKeepFrom, L] using hj
  wr_set k := L[j]'hjL
  have hk_lt : k < cs.length := List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem hjL))
  have hg1 : (lhKeepFrom cs fAs fBs side (fun z => (otn.map f).getD z 0) ch).getD j
      (emptyCell, 0, 0, fun _ _ => 0) =
      (cs.getD k emptyCell, (otn.map f).getD (fAs.getD k 0) 0, (otn.map f).getD (fBs.getD k 0) 0,
        fun x y => (otn.map f).getD (ch k x y) 0) := by
    rw [List.getD_eq_getElem _ _ (by simp only [lhKeepFrom, List.length_map]; exact hjL)]
    simp [lhKeepFrom, L, k]
  have hg2 : (lhKeepFrom cs fAs fBs side (fun z => f (otn.getD z 0)) ch).getD j
      (emptyCell, 0, 0, fun _ _ => 0) =
      (cs.getD k emptyCell, f (otn.getD (fAs.getD k 0) 0), f (otn.getD (fBs.getD k 0) 0),
        fun x y => f (otn.getD (ch k x y) 0)) := by
    rw [List.getD_eq_getElem _ _ (by simp only [lhKeepFrom, List.length_map]; exact hjL)]
    simp [lhKeepFrom, L, k]
  rw [hg2] at ha hb
  rw [hg1, hg2]
  dsimp only
  have hlt := hch_lt k hk_lt a ha b hb
  rw [List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_map, List.getD_eq_getElem _ _ hlt]

private lemma lhKeepFrom_getD_fst_eq (cs : List Cell) (fAs fBs side : List ℕ)
    (mp1 mp2 : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) (j : ℕ) :
    ((lhKeepFrom cs fAs fBs side mp1 ch).getD j (emptyCell, 0, 0, fun _ _ => 0)).1 =
    ((lhKeepFrom cs fAs fBs side mp2 ch).getD j (emptyCell, 0, 0, fun _ _ => 0)).1 := by
  let L := (List.range cs.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  have hlen1 : (lhKeepFrom cs fAs fBs side mp1 ch).length = L.length := by
    simp [lhKeepFrom, L]
  have hlen2 : (lhKeepFrom cs fAs fBs side mp2 ch).length = L.length := by
    simp [lhKeepFrom, L]
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    simp [lhKeepFrom]
  · rw [List.getD_eq_default _ _ (by wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma lcPieceRecPref_append (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    lcPieceRecPref O0 cells fAs fBs side mp srcCh k =
      O0 ++ lcPieceRecPref [] cells fAs fBs side mp srcCh k := by
  simp [lcPieceRecPref]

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
  wr_set R0 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
  wr_set R1 := lcPieceRecPref [] rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
  wr_set R2 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
  wr_set R3 := lcPieceRecPref [] rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
  wr_set o1 := lcPieceRecPref [] cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA cr.outerCells.length
  wr_set o2 := lcPieceRecPref o1 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rc2.rectCells.length
  wr_set o3 := lcPieceRecPref o2 cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA cr.outerCells.length
  wr_set o4 := lcPieceRecPref o3 rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rc2.rectCells.length
  have ho4_eq : o4 = R0 ++ R1 ++ R2 ++ R3 := by
    dsimp only [o4, o3, o2, o1, R0, R1, R2, R3]
    rw [lcPieceRecPref_append (lcPieceRecPref (lcPieceRecPref _ _ _ _ _ _ _ _) _ _ _ _ _ _ _),
        lcPieceRecPref_append (lcPieceRecPref _ _ _ _ _ _ _ _),
        lcPieceRecPref_append]
  have htab_eq : (o4.map (·.2.2.2)).flatten = lcRunSphChordTabOf cr rc2 rf sp := by
    unfold lcRunSphChordTabOf
    dsimp only
    rw [show lcPasteNDet _ sp.W1.piece 2 _ = (P1, l1, r1f) from hp1]
    rw [show lcPasteNDet P1 sp.S1.piece (l1 6) _ = (P2, l2, r2f) from hp2]
    rw [show lcPasteNDet P2 sp.W2.piece (l2 (l1 10)) _ = (P3, l3, r3f) from hp3]
    rw [show lcPasteNDet P3 sp.S2.piece (l3 (l2 (l1 14))) _ = (A_sph, l4, r4f) from hp4]
  wr_set K0 := lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side (fun z => f0 (sp.W1.otn.getD z 0)) rf.chordA
  wr_set K1 := lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side (fun z => f1 (sp.S1.otn.getD z 0)) rf.chordR
  wr_set K2 := lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side (fun z => f2 (sp.W2.otn.getD z 0)) rf.chordA
  wr_set K3 := lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side (fun z => f3 (sp.S2.otn.getD z 0)) rf.chordR
  have ht0 := lcRun_pieceRecPref_lpChTab_lookup cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA rf.chordA
    (fun k hk a ha b hb => (hchA_lp k hk a ha b hb).1)
  have ht1 := lcRun_pieceRecPref_lpChTab_lookup rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rf.chordR
    (fun k hk a ha b hb => (hchR_lp k hk a ha b hb).1)
  have ht2 := lcRun_pieceRecPref_lpChTab_lookup cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA rf.chordA
    (fun k hk a ha b hb => (hchA_lp k hk a ha b hb).1)
  have ht3 := lcRun_pieceRecPref_lpChTab_lookup rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rf.chordR
    (fun k hk a ha b hb => (hchR_lp k hk a ha b hb).1)
  have hc0 := lcKeep_lpChord_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side sp.W1.otn f0 rf.chordA
    (fun k hk a ha b hb => hW1_otn ▸ (hchA_lp k hk a ha b hb).2)
  have hc1 := lcKeep_lpChord_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side sp.S1.otn f1 rf.chordR
    (fun k hk a ha b hb => hS1_otn ▸ (hchR_lp k hk a ha b hb).2)
  have hc2 := lcKeep_lpChord_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side sp.W2.otn f2 rf.chordA
    (fun k hk a ha b hb => hW2_otn ▸ (hchA_lp k hk a ha b hb).2)
  have hc3 := lcKeep_lpChord_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side sp.S2.otn f3 rf.chordR
    (fun k hk a ha b hb => hS2_otn ▸ (hchR_lp k hk a ha b hb).2)
  have hK0_len : K0.length = R0.length := by
    have h1 : (lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side (fun z => mp0.getD z 0) rf.chordA).length = K0.length := by
      simp [lhKeepFrom, K0]
    exact h1.symm.trans ht0.1.symm
  have hK1_len : K1.length = R1.length := by
    have h1 : (lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side (fun z => mp1.getD z 0) rf.chordR).length = K1.length := by
      simp [lhKeepFrom, K1]
    exact h1.symm.trans ht1.1.symm
  have hK2_len : K2.length = R2.length := by
    have h1 : (lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side (fun z => mp2.getD z 0) rf.chordA).length = K2.length := by
      simp [lhKeepFrom, K2]
    exact h1.symm.trans ht2.1.symm
  have hK3_len : K3.length = R3.length := by
    have h1 : (lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side (fun z => mp3.getD z 0) rf.chordR).length = K3.length := by
      simp [lhKeepFrom, K3]
    exact h1.symm.trans ht3.1.symm
  wr_set tb0 := (R0.map (·.2.2.2)).flatten; wr_set tb1 := (R1.map (·.2.2.2)).flatten
  wr_set tb2 := (R2.map (·.2.2.2)).flatten; wr_set tb3 := (R3.map (·.2.2.2)).flatten
  have htab_cat : lcRunSphChordTabOf cr rc2 rf sp = ((tb0 ++ tb1) ++ tb2) ++ tb3 := by
    rw [← htab_eq, ho4_eq]; simp [tb0, tb1, tb2, tb3]
  wr_set Ks := ((K0 ++ K1) ++ K2) ++ K3
  have hKs_cells : sp.sphCells = Ks.map (·.1) := hsphCells_eq
  have hKs_len : Ks.length = sp.sphCells.length := by rw [hKs_cells, List.length_map]
  have htab_len : (lcRunSphChordTabOf cr rc2 rf sp).length = 10 * sp.sphCells.length := by
    rw [htab_cat, ← hKs_len]
    simp only [List.length_append, Ks]
    have h0 : tb0.length = 10 * R0.length := ht0.2.1
    have h1 : tb1.length = 10 * R1.length := ht1.2.1
    have h2 : tb2.length = 10 * R2.length := ht2.2.1
    have h3 : tb3.length = 10 * R3.length := ht3.2.1
    wr_omega
  refine ⟨htab_len, ?_⟩
  intro k hk a ha b hb
  have hk_Ks : k < Ks.length := hKs_len ▸ hk
  have hcell_k : sp.sphCells.getD k emptyCell = (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).1 := by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk_Ks]
    simp [hKs_cells]
  rw [hcell_k] at ha hb
  have hsph_k : sp.sphChord k a b = (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    rw [hsphChord_eq]; rfl
  rw [htab_cat, hsph_k]
  refine lpChordLookup10_cat4 ht0.2.1 ht1.2.1 ht2.2.1 ht3.2.1 hK0_len hK1_len hK2_len hK3_len
    ?_ ?_ ?_ ?_ k hk_Ks a ha b hb
  · intro j hj x hx y hy
    have hp := lhKeepFrom_getD_fst_eq cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side
      (mp0.getD · 0) (fun z => f0 (sp.W1.otn.getD z 0)) rf.chordA j
    exact (ht0.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy)).trans (hc0 j (ht0.1 ▸ hj) x hx y hy)
  · intro j hj x hx y hy
    have hp := lhKeepFrom_getD_fst_eq rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side
      (mp1.getD · 0) (fun z => f1 (sp.S1.otn.getD z 0)) rf.chordR j
    exact (ht1.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy)).trans (hc1 j (ht1.1 ▸ hj) x hx y hy)
  · intro j hj x hx y hy
    have hp := lhKeepFrom_getD_fst_eq cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side
      (mp2.getD · 0) (fun z => f2 (sp.W2.otn.getD z 0)) rf.chordA j
    exact (ht2.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy)).trans (hc2 j (ht2.1 ▸ hj) x hx y hy)
  · intro j hj x hx y hy
    have hp := lhKeepFrom_getD_fst_eq rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side
      (mp3.getD · 0) (fun z => f3 (sp.S2.otn.getD z 0)) rf.chordR j
    exact (ht3.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy)).trans (hc3 j (ht3.1 ▸ hj) x hx y hy)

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
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports,
        lpChordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F := by
    dsimp only
    intro k hk a ha b hb
    have hnd : ((letterCrossCropDet idx).outerCells.getD k emptyCell).ports.Nodup := by
      rw [List.getD_eq_getElem _ _ hk]
      exact (hRefA.hcells _ (List.getElem_mem hk)).1
    have heq : lpChordLookup10
        (lcRefineChordTabDet (letterCrossCropDet idx).M_out.F
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A
          (letterCrossCropDet idx).outerCells (letterCrossCropDet idx).outerCells.length) k a b =
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordA k a b := by
      rw [hrfCh.1]
      exact lpChordLookup10_refineChordTab _ _ _ _ hk (Nat.ne_of_lt hk) (fun _ => ⟨ha, hnd⟩)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact lpChordLookup10_lt_of_slots (hF.hOuterCells.2.2.2.2 k hk)
  have hchR_lp :
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports,
        lpChordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F := by
    dsimp only
    intro k hk a ha b hb
    have hnd : ((letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.getD k emptyCell).ports.Nodup := by
      rw [List.getD_eq_getElem _ _ hk]
      exact (hRefR.hcells _ (List.getElem_mem hk)).1
    have heq : lpChordLookup10
        (lcRefineChordTabDet (letterCrossRectDet idx (letterCrossCropDet idx) st).M_rect.F
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R
          (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells
          (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length) k a b =
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).chordR k a b := by
      rw [hrfCh.2]
      exact lpChordLookup10_refineChordTab _ _ _ _ hk (Nat.ne_of_lt hk) (fun _ => ⟨ha, hnd⟩)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact lpChordLookup10_lt_of_slots (hF.hRectCells.2.2.2.2 k hk)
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
