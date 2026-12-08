/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
public import MinorDecomp.Nest.BandAlgoLetterCrossCertChords
public import MinorDecomp.Nest.BandAlgoLetterCrossCertCycles
import MinorDecomp.Nest.BandAlgoLetterCrossCertRing
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import MinorDecomp.Nest.BandAlgoLetterHostCert
import MinorDecomp.Nest.BandAlgoGlueChordsRing
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) 4-Step Paste Witness and Sphere Chord-Table Proof (`BandAlgoLetterCrossRunSphereFacts3`)

Proves `lcRunSpherePasteWitness_and_chTab`: derives `LcRunSpherePasteWitness idx st` (the four
`NodeMap.pasteN` steps, flag-count bounds, and kept-cell alignment with `letterCrossSphereDet`)
together with the exact `chordLookup10` agreement between `lcRunSphChordTab idx st` and
`sp.sphChord`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma chordLookup10_append {tb1 tb2 : List ℕ} {k1 j a b : ℕ}
    (hlen : tb1.length = 10 * k1) :
    chordLookup10 (tb1 ++ tb2) j a b =
      if j < k1 then chordLookup10 tb1 j a b else chordLookup10 tb2 (j - k1) a b := by
  have hget : ∀ s < 10, (tb1 ++ tb2).getD (10 * j + s) 0 =
      if j < k1 then tb1.getD (10 * j + s) 0 else tb2.getD (10 * (j - k1) + s) 0 := by
    intro s hs
    split_ifs with hj
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by wr_omega)]
      congr 2; wr_omega
  unfold chordLookup10
  simp only [hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega),
    hget 4 (by wr_omega), hget 5 (by wr_omega), hget 6 (by wr_omega),
    hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
  split_ifs <;> rfl

private lemma lcPieceRecPref_append (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    lcPieceRecPref O0 cells fAs fBs side mp srcCh k =
      O0 ++ lcPieceRecPref [] cells fAs fBs side mp srcCh k := by
  simp [lcPieceRecPref]

private lemma lcKeep_proj_congr (cells : List Cell) (fAs fBs side otn : List ℕ)
    (f : ℕ → ℕ) (chFn : ℕ → ℕ → ℕ → ℕ)
    (hlt : ∀ k < cells.length, fAs.getD k 0 < otn.length ∧ fBs.getD k 0 < otn.length) :
    let K1 := lhKeepFrom cells fAs fBs side ((otn.map f).getD · 0) chFn
    let K2 := lhKeepFrom cells fAs fBs side (fun z => f (otn.getD z 0)) chFn
    K1.map (·.1) = K2.map (·.1) ∧ K1.map (·.2.1) = K2.map (·.2.1) ∧
    K1.map (·.2.2.1) = K2.map (·.2.2.1) := by
  have hmp : ∀ z < otn.length, (otn.map f).getD z 0 = f (otn.getD z 0) := fun z hz => by
    rw [List.getD_eq_getElem _ _ (by simp; exact hz), List.getElem_map,
      List.getD_eq_getElem _ _ hz]
  refine ⟨?_, ?_, ?_⟩
  · simp only [lhKeepFrom, List.map_map]; rfl
  · simp only [lhKeepFrom, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk_lt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter hk)
    exact hmp _ (hlt k hk_lt).1
  · simp only [lhKeepFrom, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk_lt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter hk)
    exact hmp _ (hlt k hk_lt).2

private lemma lcKeep_chord_congr (cells : List Cell) (fAs fBs side otn : List ℕ)
    (f : ℕ → ℕ) (chFn : ℕ → ℕ → ℕ → ℕ)
    (hch_lt : ∀ k < cells.length, ∀ a ∈ (cells.getD k emptyCell).ports,
      ∀ b ∈ (cells.getD k emptyCell).ports, a ≠ b → chFn k a b < otn.length) :
    let K1 := lhKeepFrom cells fAs fBs side ((otn.map f).getD · 0) chFn
    let K2 := lhKeepFrom cells fAs fBs side (fun z => f (otn.getD z 0)) chFn
    ∀ j < K1.length, ∀ a ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b =
        (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  intro K1 K2 j hj a ha b hb hab
  let L := (List.range cells.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  have hjL : j < L.length := by simpa [K1, lhKeepFrom, L] using hj
  wr_set k := L[j]'hjL
  have hk_lt : k < cells.length :=
    List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem hjL))
  have h1 : K1.getD j (emptyCell, 0, 0, fun _ _ => 0) =
      (cells.getD k emptyCell, (otn.map f).getD (fAs.getD k 0) 0,
        (otn.map f).getD (fBs.getD k 0) 0, fun x y => (otn.map f).getD (chFn k x y) 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa [K1, lhKeepFrom, L] using hjL)]
    simp [K1, lhKeepFrom, L, k]
  have h2 : K2.getD j (emptyCell, 0, 0, fun _ _ => 0) =
      (cells.getD k emptyCell, f (otn.getD (fAs.getD k 0) 0),
        f (otn.getD (fBs.getD k 0) 0), fun x y => f (otn.getD (chFn k x y) 0)) := by
    rw [List.getD_eq_getElem _ _ (by simpa [K2, lhKeepFrom, L] using hjL)]
    simp [K2, lhKeepFrom, L, k]
  rw [h2] at ha hb
  rw [h1, h2]
  dsimp only
  have hlt := hch_lt k hk_lt a ha b hb hab
  rw [List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_map,
    List.getD_eq_getElem _ _ hlt]

private lemma lhKeepFrom_getD_fst (cells : List Cell) (fAs fBs side : List ℕ)
    (mp1 mp2 : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) (j : ℕ) :
    ((lhKeepFrom cells fAs fBs side mp1 ch).getD j (emptyCell, 0, 0, fun _ _ => 0)).1 =
      ((lhKeepFrom cells fAs fBs side mp2 ch).getD j (emptyCell, 0, 0, fun _ _ => 0)).1 := by
  unfold lhKeepFrom
  wr_set L := (List.range cells.length).filter fun k =>
    decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ (by simp; exact hj), List.getD_eq_getElem _ _ (by simp; exact hj),
      List.getElem_map, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by simp; wr_omega)]

private lemma ofEq_val {M₁ M₂ : NodeMap} (h : M₁ = M₂) (z : Fin M₁.F) :
    ((NodeMapIso.ofEq h).e z).1 = z.1 := by
  subst h; rfl

private lemma chordLookup10_cat4
    {tb0 tb1 tb2 tb3 : List ℕ}
    {K0 K1 K2 K3 : List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ))}
    {n0 n1 n2 n3 : ℕ}
    (ht0 : tb0.length = 10 * n0) (ht1 : tb1.length = 10 * n1)
    (ht2 : tb2.length = 10 * n2) (_ht3 : tb3.length = 10 * n3)
    (hk0 : K0.length = n0) (hk1 : K1.length = n1)
    (hk2 : K2.length = n2) (hk3 : K3.length = n3)
    (h0 : ∀ j < n0, ∀ a ∈ (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 tb0 j a b = (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h1 : ∀ j < n1, ∀ a ∈ (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 tb1 j a b = (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h2 : ∀ j < n2, ∀ a ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 tb2 j a b = (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h3 : ∀ j < n3, ∀ a ∈ (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 tb3 j a b = (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) :
    let Ks := ((K0 ++ K1) ++ K2) ++ K3
    ∀ k < Ks.length, ∀ a ∈ (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 (((tb0 ++ tb1) ++ tb2) ++ tb3) k a b =
        (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  intro Ks k hk a ha b hb hab
  have hgetD_app : ∀ {α : Type} (L1 L2 : List α) (d : α) (j : ℕ),
      (L1 ++ L2).getD j d = if j < L1.length then L1.getD j d else L2.getD (j - L1.length) d := by
    intro α L1 L2 d j
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left h,
        ← List.getD_eq_getElem _ _ h]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]
  have hKs_len : Ks.length = n0 + n1 + n2 + n3 := by simp [Ks, hk0, hk1, hk2, hk3]; wr_omega
  have hlen012 : ((tb0 ++ tb1) ++ tb2).length = 10 * (n0 + n1 + n2) := by
    simp [ht0, ht1, ht2]; wr_omega
  have hlen01 : (tb0 ++ tb1).length = 10 * (n0 + n1) := by simp [ht0, ht1]; wr_omega
  rw [chordLookup10_append hlen012]
  by_cases c012 : k < n0 + n1 + n2
  · rw [ite_eq_left c012, chordLookup10_append hlen01]
    have hKs012 : Ks.getD k (emptyCell, 0, 0, fun _ _ => 0) =
        ((K0 ++ K1) ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0) := by
      dsimp only [Ks]; rw [hgetD_app, ite_eq_left (by simp [hk0, hk1, hk2]; wr_omega)]
    rw [hKs012] at ha hb ⊢
    by_cases c01 : k < n0 + n1
    · rw [ite_eq_left c01, chordLookup10_append ht0]
      have hKs01 : ((K0 ++ K1) ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0) =
          (K0 ++ K1).getD k (emptyCell, 0, 0, fun _ _ => 0) := by
        rw [hgetD_app, ite_eq_left (by simp [hk0, hk1]; wr_omega)]
      rw [hKs01] at ha hb ⊢
      by_cases c0 : k < n0
      · rw [ite_eq_left c0]
        have hKs0 : (K0 ++ K1).getD k (emptyCell, 0, 0, fun _ _ => 0) =
            K0.getD k (emptyCell, 0, 0, fun _ _ => 0) := by
          rw [hgetD_app, ite_eq_left (by wr_omega)]
        rw [hKs0] at ha hb ⊢
        exact h0 k c0 a ha b hb hab
      · rw [ite_eq_right c0]
        have hKs1 : (K0 ++ K1).getD k (emptyCell, 0, 0, fun _ _ => 0) =
            K1.getD (k - n0) (emptyCell, 0, 0, fun _ _ => 0) := by
          rw [hgetD_app, ite_eq_right (by wr_omega), hk0]
        rw [hKs1] at ha hb ⊢
        exact h1 (k - n0) (by wr_omega) a ha b hb hab
    · rw [ite_eq_right c01]
      have hKs2 : ((K0 ++ K1) ++ K2).getD k (emptyCell, 0, 0, fun _ _ => 0) =
          K2.getD (k - (n0 + n1)) (emptyCell, 0, 0, fun _ _ => 0) := by
        rw [hgetD_app, ite_eq_right (by simp [hk0, hk1]; wr_omega), List.length_append, hk0, hk1]
      rw [hKs2] at ha hb ⊢
      exact h2 (k - (n0 + n1)) (by wr_omega) a ha b hb hab
  · rw [ite_eq_right c012]
    have hKs3 : Ks.getD k (emptyCell, 0, 0, fun _ _ => 0) =
        K3.getD (k - (n0 + n1 + n2)) (emptyCell, 0, 0, fun _ _ => 0) := by
      dsimp only [Ks]
      rw [hgetD_app, ite_eq_right (by simp [hk0, hk1, hk2]; wr_omega),
        List.length_append, List.length_append, hk0, hk1, hk2]
    rw [hKs3] at ha hb ⊢
    exact h3 (k - (n0 + n1 + n2)) (by wr_omega) a ha b hb hab

private def LcPasteStepProp (A B P : NodeMap) (x1 x2 : ℕ) (l r : ℕ → ℕ) : Prop :=
  ∃ (hx1 : x1 < A.F) (hx2 : x2 < B.F) (h1 : A.IsClosed) (h2 : B.IsClosed)
    (hL : A.faceLength ⟨x1, hx1⟩ = B.faceLength ⟨x2, hx2⟩)
    (hS2 : B.IsSimpleFace ⟨x2, hx2⟩),
    A.IsSimpleFace ⟨x1, hx1⟩ ∧
    P = A.pasteN B ⟨x1, hx1⟩ ⟨x2, hx2⟩ h1 h2 hL hS2 ∧
    l = A.pasteInLN ⟨x1, hx1⟩ ∧ r = A.pasteInRN B ⟨x1, hx1⟩ ⟨x2, hx2⟩

private lemma lcGlueFlag_of_iso {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (W : LetterChord M f Ω) (pc : LetterCrossChordDet)
    (ψ : NodeMapIso W.piece pc.piece) (hbdry : (ψ.e W.bdry).1 = pc.bdry)
    {v r fl : ℕ} (hfl01 : fl = 0 ∨ fl = 1) (hr : r < W.ν.length) (hv : W.ν[r]'hr = v)
    (g : Fin W.piece.F)
    (hg : g = if fl = 1 then W.piece.t1 ((W.piece.faceStep^[r]) W.bdry)
              else (W.piece.faceStep^[r]) W.bdry) :
    (if h : pc.bdry < pc.piece.F then
      lcGlueFlagVal pc.piece ⟨pc.bdry, h⟩ pc.piece.F v fl else 0) = (ψ.e g).1 := by
  have hlt : pc.bdry < pc.piece.F := hbdry ▸ (ψ.e W.bdry).2
  have hbeq : (⟨pc.bdry, hlt⟩ : Fin pc.piece.F) = ψ.e W.bdry := Fin.ext hbdry.symm
  have hfl : W.piece.faceLabs W.bdry = W.ν.map some := by
    have h := (W.piece_face 0).2.2.2; rw [List.rotate_zero] at h; exact h
  have hrot : lcFindFaceRot pc.piece ⟨pc.bdry, hlt⟩ pc.piece.F v = r := by
    rw [hbeq, ← hv]
    exact lcFindFaceRot_spec (ψ.isValid_iff.mp W.piece_valid)
      ((ψ.faceLabs_eq W.bdry).trans hfl) W.ν_nodup hr
  rw [dite_eq_left hlt]; unfold lcGlueFlagVal; dsimp only
  rcases hfl01 with rfl | rfl
  · simp only [Nat.zero_ne_one, ↓reduceIte] at hg ⊢
    rw [hrot, hbeq, hg, ψ.map_faceStep_iter]
  · simp only [↓reduceIte] at hg ⊢
    rw [hrot, hbeq, hg, ψ.map_faceStep_iter, ψ.map_t1]

private lemma lcPasteStep_of_iso {M₁ M₂ M₁' M₂' P' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁_n x₂_n : ℕ} {l r : ℕ → ℕ}
    (hx₁ : (e₁.e x₁).1 = x₁_n) (hx₂ : (e₂.e x₂).1 = x₂_n)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F)
    (hdet : lcPasteNDet M₁' M₂' x₁_n x₂_n = (P', l, r)) :
    LcPasteStepProp M₁' M₂' P' x₁_n x₂_n l r ∧ P'.F ≤ M₁'.F + M₂'.F ∧
    ∃ e : NodeMapIso (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂) P',
      ∀ z, ¬ M₁.SameFace x₁ z →
        (e.e ((letterLiftL h1 h2 hL hS₂ hP).f z)).1 = l (e₁.e z).1 := by
  have hx1_lt : x₁_n < M₁'.F := hx₁ ▸ (e₁.e x₁).2
  have hx2_lt : x₂_n < M₂'.F := hx₂ ▸ (e₂.e x₂).2
  have h1' : M₁'.IsClosed := e₁.toMapIso.isClosed_iff.mp h1
  have h2' : M₂'.IsClosed := e₂.toMapIso.isClosed_iff.mp h2
  have hfin1 : e₁.e x₁ = ⟨x₁_n, hx1_lt⟩ := Fin.ext hx₁
  have hfin2 : e₂.e x₂ = ⟨x₂_n, hx2_lt⟩ := Fin.ext hx₂
  have hL' : M₁'.faceLength ⟨x₁_n, hx1_lt⟩ = M₂'.faceLength ⟨x₂_n, hx2_lt⟩ := by
    rw [← hfin1, ← hfin2]
    exact (e₁.faceLength_eq x₁).trans (hL.trans (e₂.faceLength_eq x₂).symm)
  have hS1' : M₁'.IsSimpleFace ⟨x₁_n, hx1_lt⟩ := by
    rw [← hfin1]; exact (e₁.isSimpleFace_iff x₁).mpr hS₁
  have hS2' : M₂'.IsSimpleFace ⟨x₂_n, hx2_lt⟩ := by
    rw [← hfin2]; exact (e₂.isSimpleFace_iff x₂).mpr hS₂
  have htuple := hdet.symm.trans (LetterHostCert.lcPasteNDet_eq ⟨x₁_n, hx1_lt⟩ ⟨x₂_n, hx2_lt⟩ h1' h2' hL' hS2')
  have hPeq : P' = M₁'.pasteN M₂' ⟨x₁_n, hx1_lt⟩ ⟨x₂_n, hx2_lt⟩ h1' h2' hL' hS2' :=
    congrArg Prod.fst htuple
  have hleq : l = M₁'.pasteInLN ⟨x₁_n, hx1_lt⟩ := congrArg (fun t => t.2.1) htuple
  have hreq : r = M₁'.pasteInRN M₂' ⟨x₁_n, hx1_lt⟩ ⟨x₂_n, hx2_lt⟩ := congrArg (fun t => t.2.2) htuple
  have hF : P'.F ≤ M₁'.F + M₂'.F := by
    rw [hPeq]; exact lcRun_pasteN_F_le h1' h2' hL' hS2'
  obtain ⟨e, heL, _⟩ := letterRing_pasteStep_iso e₁ e₂ hfin1 hfin2 h1 h2 h1' h2' hL hS₂ hP hdet
  exact ⟨⟨hx1_lt, hx2_lt, h1', h2', hL', hS2', hS1', hPeq, hleq, hreq⟩, hF, ⟨e, heL⟩⟩

private lemma lcPaste_four_steps
    (D : LetterRingData 4)
    {B4 Q0 Q1 Q2 Q3 P1 P2 P3 A_sph : NodeMap}
    {g0 g1 g2 g3 : ℕ} {l1 r1 l2 r2 l3 r3 l4 r4 : ℕ → ℕ}
    (hB4_eq : B4 = D.B)
    (hfs2 : (D.q 0).1 = 2) (hfs3 : (D.q 1).1 = 6)
    (hfs4 : (D.q 2).1 = 10) (hfs5 : (D.q 3).1 = 14)
    (ψ0 : NodeMapIso (D.P 0) Q0) (ψ1 : NodeMapIso (D.P 1) Q1)
    (ψ2 : NodeMapIso (D.P 2) Q2) (ψ3 : NodeMapIso (D.P 3) Q3)
    (hg0 : (ψ0.e (D.g 0)).1 = g0) (hg1 : (ψ1.e (D.g 1)).1 = g1)
    (hg2 : (ψ2.e (D.g 2)).1 = g2) (hg3 : (ψ3.e (D.g 3)).1 = g3)
    (hp1 : lcPasteNDet B4 Q0 2 g0 = (P1, l1, r1))
    (hp2 : lcPasteNDet P1 Q1 (l1 6) g1 = (P2, l2, r2))
    (hp3 : lcPasteNDet P2 Q2 (l2 (l1 10)) g2 = (P3, l3, r3))
    (hp4 : lcPasteNDet P3 Q3 (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4)) :
    LcPasteStepProp B4 Q0 P1 2 g0 l1 r1 ∧
    LcPasteStepProp P1 Q1 P2 (l1 6) g1 l2 r2 ∧
    LcPasteStepProp P2 Q2 P3 (l2 (l1 10)) g2 l3 r3 ∧
    LcPasteStepProp P3 Q3 A_sph (l3 (l2 (l1 14))) g3 l4 r4 ∧
    P1.F ≤ B4.F + Q0.F ∧ P2.F ≤ P1.F + Q1.F ∧
    P3.F ≤ P2.F + Q2.F ∧ A_sph.F ≤ P3.F + Q3.F := by
  let S0 := D.build 0 (by wr_omega)
  let S1 := D.build 1 (by wr_omega)
  let S2 := D.build 2 (by wr_omega)
  let S3 := D.build 3 (by wr_omega)
  let e0 : NodeMapIso S0.A B4 := NodeMapIso.ofEq hB4_eq.symm
  have he0_val : ∀ z : Fin S0.A.F, (e0.e z).1 = z.1 := fun z => ofEq_val hB4_eq.symm z
  obtain ⟨hs1, hF1, e1, he1L⟩ := lcPasteStep_of_iso e0 ψ0
    ((he0_val _).trans hfs2) hg0 S0.valid.1 (D.hP 0).1
    (S0.x1_faceLength (by wr_omega)) (S0.x1_simple (by wr_omega)) (D.hg_simple 0)
    (S0.pasteMap_pos (by wr_omega)) hp1
  have hS1_B : ∀ a : Fin D.B.F, ¬ D.glued 1 a → (e1.e (S1.liftB.f a)).1 = l1 a.1 := fun a ha => by
    obtain ⟨_, h2⟩ := S0.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he1L (S0.liftB.f a) h2).trans (congrArg l1 (he0_val _))
  obtain ⟨hs2, hF2, e2, he2L⟩ := lcPasteStep_of_iso e1 ψ1
    ((hS1_B (D.q 1) (D.not_glued_self (j := 1) (by wr_omega))).trans (congrArg l1 hfs3))
    hg1 S1.valid.1 (D.hP 1).1
    (S1.x1_faceLength (by wr_omega)) (S1.x1_simple (by wr_omega)) (D.hg_simple 1)
    (S1.pasteMap_pos (by wr_omega)) hp2
  have hS2_B : ∀ a : Fin D.B.F, ¬ D.glued 2 a → (e2.e (S2.liftB.f a)).1 = l2 (l1 a.1) := fun a ha => by
    obtain ⟨h1, h2⟩ := S1.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he2L (S1.liftB.f a) h2).trans (congrArg l2 (hS1_B a h1))
  obtain ⟨hs3, hF3, e3, he3L⟩ := lcPasteStep_of_iso e2 ψ2
    ((hS2_B (D.q 2) (D.not_glued_self (j := 2) (by wr_omega))).trans (congrArg (fun u => l2 (l1 u)) hfs4))
    hg2 S2.valid.1 (D.hP 2).1
    (S2.x1_faceLength (by wr_omega)) (S2.x1_simple (by wr_omega)) (D.hg_simple 2)
    (S2.pasteMap_pos (by wr_omega)) hp3
  have hS3_B : ∀ a : Fin D.B.F, ¬ D.glued 3 a → (e3.e (S3.liftB.f a)).1 = l3 (l2 (l1 a.1)) := fun a ha => by
    obtain ⟨h1, h2⟩ := S2.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he3L (S2.liftB.f a) h2).trans (congrArg l3 (hS2_B a h1))
  obtain ⟨hs4, hF4, _, _⟩ := lcPasteStep_of_iso e3 ψ3
    ((hS3_B (D.q 3) (D.not_glued_self (j := 3) (by wr_omega))).trans (congrArg (fun u => l3 (l2 (l1 u))) hfs5))
    hg3 S3.valid.1 (D.hP 3).1
    (S3.x1_faceLength (by wr_omega)) (S3.x1_simple (by wr_omega)) (D.hg_simple 3)
    (S3.pasteMap_pos (by wr_omega)) hp4
  exact ⟨hs1, hs2, hs3, hs4, hF1, hF2, hF3, hF4⟩

private lemma lcPaste_cells_align
    (cA : List Cell) (fAA fBA : List ℕ) (chA : List ℕ) (chAFn : ℕ → ℕ → ℕ → ℕ)
    (cR : List Cell) (fAR fBR : List ℕ) (chR : List ℕ) (chRFn : ℕ → ℕ → ℕ → ℕ)
    (s0 otn0 s1 otn1 s2 otn2 s3 otn3 : List ℕ)
    (f0 f1 f2 f3 : ℕ → ℕ)
    (h0 : ∀ k < cA.length, fAA.getD k 0 < otn0.length ∧ fBA.getD k 0 < otn0.length)
    (h1 : ∀ k < cR.length, fAR.getD k 0 < otn1.length ∧ fBR.getD k 0 < otn1.length)
    (h2 : ∀ k < cA.length, fAA.getD k 0 < otn2.length ∧ fBA.getD k 0 < otn2.length)
    (h3 : ∀ k < cR.length, fAR.getD k 0 < otn3.length ∧ fBR.getD k 0 < otn3.length) :
    let o1 := lcPieceRecPref [] cA fAA fBA s0 (otn0.map f0) chA cA.length
    let o2 := lcPieceRecPref o1 cR fAR fBR s1 (otn1.map f1) chR cR.length
    let o3 := lcPieceRecPref o2 cA fAA fBA s2 (otn2.map f2) chA cA.length
    let o4 := lcPieceRecPref o3 cR fAR fBR s3 (otn3.map f3) chR cR.length
    let K0 := lhKeepFrom cA fAA fBA s0 (fun z => f0 (otn0.getD z 0)) chAFn
    let K1 := lhKeepFrom cR fAR fBR s1 (fun z => f1 (otn1.getD z 0)) chRFn
    let K2 := lhKeepFrom cA fAA fBA s2 (fun z => f2 (otn2.getD z 0)) chAFn
    let K3 := lhKeepFrom cR fAR fBR s3 (fun z => f3 (otn3.getD z 0)) chRFn
    o4.map (·.1) = (K0 ++ K1 ++ K2 ++ K3).map (·.1) ∧
    o4.map (·.2.1) = (K0 ++ K1 ++ K2 ++ K3).map (·.2.1) ∧
    o4.map (·.2.2.1) = (K0 ++ K1 ++ K2 ++ K3).map (·.2.2.1) := by
  intro o1 o2 o3 o4 K0 K1 K2 K3
  have ho4 : o4 = lcPieceRecPref [] cA fAA fBA s0 (otn0.map f0) chA cA.length ++
      lcPieceRecPref [] cR fAR fBR s1 (otn1.map f1) chR cR.length ++
      lcPieceRecPref [] cA fAA fBA s2 (otn2.map f2) chA cA.length ++
      lcPieceRecPref [] cR fAR fBR s3 (otn3.map f3) chR cR.length := by
    dsimp only [o4, o3, o2, o1]
    rw [lcPieceRecPref_append (lcPieceRecPref (lcPieceRecPref _ _ _ _ _ _ _ _) _ _ _ _ _ _ _),
        lcPieceRecPref_append (lcPieceRecPref _ _ _ _ _ _ _ _),
        lcPieceRecPref_append]
  have hR0 := lcPieceRecPref_eq_lhKeepFrom cA fAA fBA s0 (otn0.map f0) chA chAFn
  have hR1 := lcPieceRecPref_eq_lhKeepFrom cR fAR fBR s1 (otn1.map f1) chR chRFn
  have hR2 := lcPieceRecPref_eq_lhKeepFrom cA fAA fBA s2 (otn2.map f2) chA chAFn
  have hR3 := lcPieceRecPref_eq_lhKeepFrom cR fAR fBR s3 (otn3.map f3) chR chRFn
  have hC0 := lcKeep_proj_congr cA fAA fBA s0 otn0 f0 chAFn h0
  have hC1 := lcKeep_proj_congr cR fAR fBR s1 otn1 f1 chRFn h1
  have hC2 := lcKeep_proj_congr cA fAA fBA s2 otn2 f2 chAFn h2
  have hC3 := lcKeep_proj_congr cR fAR fBR s3 otn3 f3 chRFn h3
  rw [ho4]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_append]; rw [hR0.1.trans hC0.1, hR1.1.trans hC1.1, hR2.1.trans hC2.1, hR3.1.trans hC3.1]
  · simp only [List.map_append]; rw [hR0.2.1.trans hC0.2.1, hR1.2.1.trans hC1.2.1, hR2.2.1.trans hC2.2.1, hR3.2.1.trans hC3.2.1]
  · simp only [List.map_append]; rw [hR0.2.2.trans hC0.2.2, hR1.2.2.trans hC1.2.2, hR2.2.2.trans hC2.2.2, hR3.2.2.trans hC3.2.2]

private lemma lcChord_ends_of_matches {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {pc : LetterCrossChordDet} {W : LetterChord M f Ω} {v1 v2 : ℕ}
    (hm : pc.Matches W) (hi1 : W.i₁ = Ω.idxOf v1) (hi2 : W.i₂ = Ω.idxOf v2) :
    pc.nds.getD 0 0 = v1 ∧ pc.nds.getLastD 0 = v2 ∧ pc.nds.tail.dropLast = W.mid := by
  have hgetIdx : ∀ {l : List ℕ} {i v : ℕ} (hi : i < l.length), i = l.idxOf v → l[i]'hi = v := by
    intro l i v hi h; subst h; exact List.getElem_idxOf hi
  have h1 := hgetIdx W.hi₁ hi1
  have h2 := hgetIdx W.hi₂ hi2
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.2.1, List.getD_eq_getElem _ _ (by have := W.hlen; wr_omega), W.hfirst, h1]
  · have hlt : W.Φ.length < W.nds.length := by have := W.hlen; wr_omega
    rw [hm.2.1, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, W.hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hlt, Option.getD_some, W.hlast, h2]
  · rw [hm.2.1, ← letterChord_mid_eq_tail_dropLast W]

private theorem lcPasteWitness_only_of_fvar
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) (S_sz : ℕ)
    (hS_ge11 : 11 ≤ S_sz) (hMA_S : rf.M_A.F ≤ S_sz) (hMR_S : rf.M_R.F ≤ S_sz)
    (hxR_eq : rc2.xR = su.ext.rc.emb.vEmb su.prep.rect.xR)
    (hy1_eq : rc2.y1 = su.ext.rc.emb.vEmb su.prep.rect.y1)
    (hx1_eq : rc2.x1 = su.ext.rc.emb.vEmb su.prep.rect.x1)
    (hyR_eq : rc2.yR = su.ext.rc.emb.vEmb su.prep.rect.yR)
    (hinL_eq : rc2.inL = su.prep.rect.inL.map su.ext.rc.emb.vEmb)
    (hinR_eq : rc2.inR = su.prep.rect.inR.map su.ext.rc.emb.vEmb)
    (hXb_eq : sp.Xb = su.Xb) (hYb_eq : sp.Yb = su.Yb)
    (hinG1_eq : sp.inG1 = su.prep.inG1) (hinG2_eq : sp.inG2 = su.prep.inG2)
    (hW1_m : sp.W1.Matches ch.W1) (hS1_m : sp.S1.Matches ch.S1)
    (hW2_m : sp.W2.Matches ch.W2) (hS2_m : sp.S2.Matches ch.S2)
    (ψ0 : NodeMapIso ch.W1.piece sp.W1.piece) (hψ0_bdry : (ψ0.e ch.W1.bdry).1 = sp.W1.bdry)
    (ψ1 : NodeMapIso ch.S1.piece sp.S1.piece) (hψ1_bdry : (ψ1.e ch.S1.bdry).1 = sp.S1.bdry)
    (ψ2 : NodeMapIso ch.W2.piece sp.W2.piece) (hψ2_bdry : (ψ2.e ch.W2.bdry).1 = sp.W2.bdry)
    (ψ3 : NodeMapIso ch.S2.piece sp.S2.piece) (hψ3_bdry : (ψ3.e ch.S2.bdry).1 = sp.S2.bdry)
    (hup : LetterCrossPasteSpec cr rc2 rf sp)
    (hW1_otn : sp.W1.otn.length = rf.M_A.F) (hS1_otn : sp.S1.otn.length = rf.M_R.F)
    (hW2_otn : sp.W2.otn.length = rf.M_A.F) (hS2_otn : sp.S2.otn.length = rf.M_R.F)
    (hfA_lt : ∀ k < cr.outerCells.length, rf.faceAs_A.getD k 0 < rf.M_A.F ∧ rf.faceBs_A.getD k 0 < rf.M_A.F)
    (hfR_lt : ∀ k < rc2.rectCells.length, rf.faceAs_R.getD k 0 < rf.M_R.F ∧ rf.faceBs_R.getD k 0 < rf.M_R.F)
    (hflat_le :
      (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
        rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩).flatten.length ≤
        20 * S_sz)
    (hPieceF_le : sp.W1.piece.F ≤ rf.M_A.F ∧ sp.S1.piece.F ≤ rf.M_R.F ∧
      sp.W2.piece.F ≤ rf.M_A.F ∧ sp.S2.piece.F ≤ rf.M_R.F) :
    LcRunSpherePasteWitnessOf cr rc2 rf sp S_sz := by
  obtain ⟨X, r0, r1, r2, r3, hr0, hr1, hr2, hr3, hXB, hXfs, hv0, hv1, hv2, hv3,
    hXg0, hXg1, hXg2, hXg3⟩ := pieceRing_of_skelDet su ch
  obtain ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    hp1, hp2, hp3, hp4, hAsph_eq, hfOpen_eq, hfOut_eq, hsphCells_eq, hsphFaceAs_eq,
    hsphFaceBs_eq, _⟩ := hup
  constructor
  intro rIn corners edges B4 g0 g1 g2 g3
  have hW1e := lcChord_ends_of_matches hW1_m ch.W1_i₁ ch.W1_i₂
  have hS1e := lcChord_ends_of_matches hS1_m ch.S1_i₁ ch.S1_i₂
  have hW2e := lcChord_ends_of_matches hW2_m ch.W2_i₁ ch.W2_i₂
  have hS2e := lcChord_ends_of_matches hS2_m ch.S2_i₁ ch.S2_i₂
  have hg0_eq : g0 = (ψ0.e (X.g 0)).1 :=
    lcGlueFlag_of_iso ch.W1 sp.W1 ψ0 hψ0_bdry (Or.inl rfl) hr0 (hv0.trans hxR_eq.symm) (X.g 0) hXg0
  have hg1_eq : g1 = (ψ1.e (X.g 1)).1 :=
    lcGlueFlag_of_iso ch.S1 sp.S1 ψ1 hψ1_bdry (Or.inl rfl) hr1 (hv1.trans hy1_eq.symm) (X.g 1) hXg1
  have hg2_eq : g2 = (ψ2.e (X.g 2)).1 :=
    lcGlueFlag_of_iso ch.W2 sp.W2 ψ2 hψ2_bdry (Or.inr rfl) hr2 (hv2.trans hx1_eq.symm) (X.g 2) hXg2
  have hg3_eq : g3 = (ψ3.e (X.g 3)).1 :=
    lcGlueFlag_of_iso ch.S2 sp.S2 ψ3 hψ3_bdry (Or.inr rfl) hr3 (hv3.trans hyR_eq.symm) (X.g 3) hXg3
  have hB4_eq : B4 = X.B := by
    change letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = X.B
    dsimp only [rIn]
    rw [hXB, hxR_eq, hy1_eq, hx1_eq, hyR_eq, hXb_eq, hYb_eq, hinG1_eq, hinG2_eq, hinL_eq, hinR_eq,
      hW1e.1, hW1e.2.1, hS1e.1, hS1e.2.1, hW2e.1, hW2e.2.1, hS2e.1, hS2e.2.1,
      hW1e.2.2, hS1e.2.2, hW2e.2.2, hS2e.2.2]
    rfl
  have hfour := lcPaste_four_steps X.toChordRing.toRing hB4_eq
    (hXfs 2) (hXfs 3) (hXfs 4) (hXfs 5) ψ0 ψ1 ψ2 ψ3
    hg0_eq.symm hg1_eq.symm hg2_eq.symm hg3_eq.symm
    (by simpa [B4, corners, edges, g0, lcGlueFlagVal, letterRing4SkelDet, rIn,
      lcCrossRing4Corners, lcCrossRing4Edges] using hp1)
    (by simpa [g1, lcGlueFlagVal] using hp2)
    (by simpa [g2, lcGlueFlagVal] using hp3)
    (by simpa [g3, lcGlueFlagVal] using hp4)
  have hB4_F : B4.F ≤ 100 * S_sz := by
    have hF := lcRun_mkBandSkelDet_F letterRing4BaseMap letterRing4BaseVCls corners edges
      (by simp [edges, lcCrossRing4Edges])
    have hbase : letterRing4BaseMap.F = 48 := rfl
    have heq : edges = lcCrossRing4Edges
        ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
          sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩ := rfl
    rw [hF, hbase, heq]; wr_omega
  have hP1_F : P1.F ≤ 110 * S_sz := by have := hfour.2.2.2.2.1; wr_omega
  have hP2_F : P2.F ≤ 115 * S_sz := by have := hfour.2.2.2.2.2.1; wr_omega
  have hP3_F : P3.F ≤ 118 * S_sz := by have := hfour.2.2.2.2.2.2.1; wr_omega
  have hA_F : A_sph.F ≤ 120 * S_sz := by have := hfour.2.2.2.2.2.2.2; wr_omega
  have hcells := lcPaste_cells_align
    cr.outerCells rf.faceAs_A rf.faceBs_A
      (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length) rf.chordA
    rc2.rectCells rf.faceAs_R rf.faceBs_R
      (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length) rf.chordR
    sp.W1.side sp.W1.otn sp.S1.side sp.S1.otn sp.W2.side sp.W2.otn sp.S2.side sp.S2.otn
    (fun y => l4 (l3 (l2 (r1f y)))) (fun y => l4 (l3 (r2f y))) (fun y => l4 (r3f y)) r4f
    (fun k hk => by rw [hW1_otn]; exact hfA_lt k hk)
    (fun k hk => by rw [hS1_otn]; exact hfR_lt k hk)
    (fun k hk => by rw [hW2_otn]; exact hfA_lt k hk)
    (fun k hk => by rw [hS2_otn]; exact hfR_lt k hk)
  refine ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2.1,
    hAsph_eq, hfOpen_eq, hfOut_eq,
    hcells.1.trans hsphCells_eq.symm,
    hcells.2.1.trans hsphFaceAs_eq.symm,
    hcells.2.2.trans hsphFaceBs_eq.symm,
    ?_, hB4_F, hP1_F, hP2_F, hP3_F, hA_F⟩
  unfold lcRunSphChordTabOf; dsimp only
  rw [show lcPasteNDet _ sp.W1.piece 2 _ = (P1, l1, r1f) from hp1]
  rw [show lcPasteNDet P1 sp.S1.piece (l1 6) _ = (P2, l2, r2f) from hp2]
  rw [show lcPasteNDet P2 sp.W2.piece (l2 (l1 10)) _ = (P3, l3, r3f) from hp3]
  rw [show lcPasteNDet P3 sp.S2.piece (l3 (l2 (l1 14))) _ = (A_sph, l4, r4f) from hp4]

private theorem lcSphChordTab_lookup_of_fvar
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (hup : LetterCrossPasteSpec cr rc2 rf sp)
    (hW1_otn : sp.W1.otn.length = rf.M_A.F) (hS1_otn : sp.S1.otn.length = rf.M_R.F)
    (hW2_otn : sp.W2.otn.length = rf.M_A.F) (hS2_otn : sp.S2.otn.length = rf.M_R.F)
    (hfA_lt : ∀ k < cr.outerCells.length, rf.faceAs_A.getD k 0 < rf.M_A.F ∧ rf.faceBs_A.getD k 0 < rf.M_A.F)
    (hfR_lt : ∀ k < rc2.rectCells.length, rf.faceAs_R.getD k 0 < rf.M_R.F ∧ rf.faceBs_R.getD k 0 < rf.M_R.F)
    (hchA_lookup :
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F)
    (hchR_lookup :
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F) :
    (lcRunSphChordTabOf cr rc2 rf sp).length = 10 * sp.sphCells.length ∧
    (∀ k < sp.sphCells.length,
      ∀ a ∈ (sp.sphCells.getD k emptyCell).ports, ∀ b ∈ (sp.sphCells.getD k emptyCell).ports,
      a ≠ b → chordLookup10 (lcRunSphChordTabOf cr rc2 rf sp) k a b = sp.sphChord k a b) := by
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
  have hR0_K0 := lcPieceRecPref_eq_lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA rf.chordA
  have hR1_K1 := lcPieceRecPref_eq_lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rf.chordR
  have hR2_K2 := lcPieceRecPref_eq_lhKeepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA rf.chordA
  have hR3_K3 := lcPieceRecPref_eq_lhKeepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rf.chordR
  have hK0_c := lcKeep_proj_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side sp.W1.otn f0 rf.chordA
    (fun k hk => by rw [hW1_otn]; exact hfA_lt k hk)
  have hK1_c := lcKeep_proj_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side sp.S1.otn f1 rf.chordR
    (fun k hk => by rw [hS1_otn]; exact hfR_lt k hk)
  have hK2_c := lcKeep_proj_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side sp.W2.otn f2 rf.chordA
    (fun k hk => by rw [hW2_otn]; exact hfA_lt k hk)
  have hK3_c := lcKeep_proj_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side sp.S2.otn f3 rf.chordR
    (fun k hk => by rw [hS2_otn]; exact hfR_lt k hk)
  have ho4_cells : o4.map (·.1) = sp.sphCells := by
    rw [ho4_eq, hsphCells_eq]; simp only [List.map_append]
    rw [hR0_K0.1.trans hK0_c.1, hR1_K1.1.trans hK1_c.1, hR2_K2.1.trans hK2_c.1, hR3_K3.1.trans hK3_c.1]; rfl
  have ht0 := lcRun_pieceRecPref_chTab_lookup cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side mp0 chA rf.chordA
    (fun k hk a ha b hb hab => (hchA_lookup k hk a ha b hb hab).1)
  have ht1 := lcRun_pieceRecPref_chTab_lookup rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side mp1 chR rf.chordR
    (fun k hk a ha b hb hab => (hchR_lookup k hk a ha b hb hab).1)
  have ht2 := lcRun_pieceRecPref_chTab_lookup cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side mp2 chA rf.chordA
    (fun k hk a ha b hb hab => (hchA_lookup k hk a ha b hb hab).1)
  have ht3 := lcRun_pieceRecPref_chTab_lookup rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side mp3 chR rf.chordR
    (fun k hk a ha b hb hab => (hchR_lookup k hk a ha b hb hab).1)
  have hc0 := lcKeep_chord_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side sp.W1.otn f0 rf.chordA
    (fun k hk a ha b hb hab => hW1_otn ▸ (hchA_lookup k hk a ha b hb hab).2)
  have hc1 := lcKeep_chord_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side sp.S1.otn f1 rf.chordR
    (fun k hk a ha b hb hab => hS1_otn ▸ (hchR_lookup k hk a ha b hb hab).2)
  have hc2 := lcKeep_chord_congr cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side sp.W2.otn f2 rf.chordA
    (fun k hk a ha b hb hab => hW2_otn ▸ (hchA_lookup k hk a ha b hb hab).2)
  have hc3 := lcKeep_chord_congr rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side sp.S2.otn f3 rf.chordR
    (fun k hk a ha b hb hab => hS2_otn ▸ (hchR_lookup k hk a ha b hb hab).2)
  have hK0_len : K0.length = R0.length := by
    have := congrArg List.length (hR0_K0.1.trans hK0_c.1); simpa [R0, K0] using this.symm
  have hK1_len : K1.length = R1.length := by
    have := congrArg List.length (hR1_K1.1.trans hK1_c.1); simpa [R1, K1] using this.symm
  have hK2_len : K2.length = R2.length := by
    have := congrArg List.length (hR2_K2.1.trans hK2_c.1); simpa [R2, K2] using this.symm
  have hK3_len : K3.length = R3.length := by
    have := congrArg List.length (hR3_K3.1.trans hK3_c.1); simpa [R3, K3] using this.symm
  wr_set tb0 := (R0.map (·.2.2.2)).flatten; wr_set tb1 := (R1.map (·.2.2.2)).flatten
  wr_set tb2 := (R2.map (·.2.2.2)).flatten; wr_set tb3 := (R3.map (·.2.2.2)).flatten
  have htab_cat : lcRunSphChordTabOf cr rc2 rf sp = ((tb0 ++ tb1) ++ tb2) ++ tb3 := by
    rw [← htab_eq, ho4_eq]; simp [tb0, tb1, tb2, tb3]
  have htab_len : (lcRunSphChordTabOf cr rc2 rf sp).length = 10 * sp.sphCells.length := by
    rw [htab_cat, ← ho4_cells, ho4_eq]
    simp only [List.length_append, List.length_map]
    have h0 : tb0.length = 10 * R0.length := ht0.2.1
    have h1 : tb1.length = 10 * R1.length := ht1.2.1
    have h2 : tb2.length = 10 * R2.length := ht2.2.1
    have h3 : tb3.length = 10 * R3.length := ht3.2.1
    wr_omega
  refine ⟨htab_len, ?_⟩
  intro k hk a ha b hb hab
  wr_set Ks := ((K0 ++ K1) ++ K2) ++ K3
  have hKs_cells : sp.sphCells = Ks.map (·.1) := hsphCells_eq
  have hKs_len : Ks.length = sp.sphCells.length := by rw [hKs_cells, List.length_map]
  have hk_Ks : k < Ks.length := hKs_len ▸ hk
  have hcell_k : sp.sphCells.getD k emptyCell = (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).1 := by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk_Ks]
    simp [hKs_cells]
  rw [hcell_k] at ha hb
  have hsph_k : sp.sphChord k a b = (Ks.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    rw [hsphChord_eq]; rfl
  rw [htab_cat, hsph_k]
  refine chordLookup10_cat4 ht0.2.1 ht1.2.1 ht2.2.1 ht3.2.1 hK0_len hK1_len hK2_len hK3_len
    ?_ ?_ ?_ ?_ k hk_Ks a ha b hb hab
  · intro j hj x hx y hy hxy
    have hp := lhKeepFrom_getD_fst cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side
      (mp0.getD · 0) (fun z => f0 (sp.W1.otn.getD z 0)) rf.chordA j
    exact (ht0.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy) hxy).trans
      (hc0 j (ht0.1 ▸ hj) x hx y hy hxy)
  · intro j hj x hx y hy hxy
    have hp := lhKeepFrom_getD_fst rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side
      (mp1.getD · 0) (fun z => f1 (sp.S1.otn.getD z 0)) rf.chordR j
    exact (ht1.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy) hxy).trans
      (hc1 j (ht1.1 ▸ hj) x hx y hy hxy)
  · intro j hj x hx y hy hxy
    have hp := lhKeepFrom_getD_fst cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side
      (mp2.getD · 0) (fun z => f2 (sp.W2.otn.getD z 0)) rf.chordA j
    exact (ht2.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy) hxy).trans
      (hc2 j (ht2.1 ▸ hj) x hx y hy hxy)
  · intro j hj x hx y hy hxy
    have hp := lhKeepFrom_getD_fst rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side
      (mp3.getD · 0) (fun z => f3 (sp.S2.otn.getD z 0)) rf.chordR j
    exact (ht3.2.2 j hj x (hp.symm ▸ hx) y (hp.symm ▸ hy) hxy).trans
      (hc3 j (ht3.1 ▸ hj) x hx y hy hxy)

private lemma lcRunStageSize_bounds (idx : Lemma107Idx) (st : LetterCrossStripOut) (hn : 10 ≤ idx.n) :
    11 ≤ lcRunStageSize idx st ∧
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ≤ lcRunStageSize idx st ∧
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ≤ lcRunStageSize idx st := by
  unfold lcRunStageSize; dsimp only; wr_omega

public section

/-- Derive `LcRunSpherePasteWitness idx st` together with the length and exact `chordLookup10`
agreement of `lcRunSphChordTab idx st` with `sp.sphChord`. -/
theorem lcRunSpherePasteWitness_and_chTab (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cycC : LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc)
    (chc : LetterCrossChordsCert idx hn hs hc_room hK cc st sc rc rfc)
    (hflat_le :
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let sp := letterCrossStage4 idx st
      (lcCrossRing4Edges ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2,
        rc2.inR, rc2.inL, sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds,
        20 * lcRunStageSize idx st⟩).flatten.length ≤ 20 * lcRunStageSize idx st)
    (hPieceF_le :
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let sp := letterCrossStage4 idx st
      sp.W1.piece.F ≤ rf.M_A.F ∧ sp.S1.piece.F ≤ rf.M_R.F ∧
      sp.W2.piece.F ≤ rf.M_A.F ∧ sp.S2.piece.F ≤ rf.M_R.F)
    (hchA_lookup :
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      ∀ k < cr.outerCells.length, ∀ a ∈ (cr.outerCells.getD k emptyCell).ports,
        ∀ b ∈ (cr.outerCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chA k a b = rf.chordA k a b ∧ rf.chordA k a b < rf.M_A.F)
    (hchR_lookup :
      let cr := letterCrossCropDet idx
      let rc2 := letterCrossRectDet idx cr st
      let rf := letterCrossRefineDet cr rc2
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      ∀ k < rc2.rectCells.length, ∀ a ∈ (rc2.rectCells.getD k emptyCell).ports,
        ∀ b ∈ (rc2.rectCells.getD k emptyCell).ports, a ≠ b →
        chordLookup10 chR k a b = rf.chordR k a b ∧ rf.chordR k a b < rf.M_R.F) :
    let sp := letterCrossStage4 idx st
    LcRunSpherePasteWitness idx st ∧
    (lcRunSphChordTab idx st).length = 10 * sp.sphCells.length ∧
    (∀ k < sp.sphCells.length,
      ∀ a ∈ (sp.sphCells.getD k emptyCell).ports, ∀ b ∈ (sp.sphCells.getD k emptyCell).ports,
      a ≠ b → chordLookup10 (lcRunSphChordTab idx st) k a b = sp.sphChord k a b) := by
  have hotn_len : ∀ (M : NodeMap) (f : ℕ) (_hf : f < M.F) (Ω Φ nds : List ℕ),
      (lcBuildChordPiece M f Ω Φ nds).otn.length = M.F := fun M f hf Ω Φ nds => by
    unfold lcBuildChordPiece; rw [dite_eq_left hf]
    exact oldToNewPrefix_length M.toMap _ M.F
  have hW1_otn : (letterCrossStage4 idx st).W1.otn.length =
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F := by
    have := cycC.hW1; rw [this, rfc.hM_A]; exact hotn_len _ _ rfc.toSetup.fa.2 _ _ _
  have hS1_otn : (letterCrossStage4 idx st).S1.otn.length =
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F := by
    have := cycC.hS1; rw [this, rfc.hM_R]; exact hotn_len _ _ rfc.toSetup.fr.2 _ _ _
  have hW2_otn : (letterCrossStage4 idx st).W2.otn.length =
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F := by
    have := cycC.hW2; rw [this, rfc.hM_A]; exact hotn_len _ _ rfc.toSetup.fa.2 _ _ _
  have hS2_otn : (letterCrossStage4 idx st).S2.otn.length =
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F := by
    have := cycC.hS2; rw [this, rfc.hM_R]; exact hotn_len _ _ rfc.toSetup.fr.2 _ _ _
  have hfA_lt : ∀ k < (letterCrossCropDet idx).outerCells.length,
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_A.getD k 0 <
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ∧
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_A.getD k 0 <
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F := by
    intro k hk
    have hoc : (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells := by
      rw [cc.houterCells_eq, sc.hrc]
    have hk' : k < sc.ext.rc.outerCells.length := by rw [← hoc]; exact hk
    rw [rfc.hM_A, rfc.hfaceAs_A, rfc.hfaceBs_A,
      List.getD_eq_getElem _ _ (by simp; exact hk'), List.getD_eq_getElem _ _ (by simp; exact hk'),
      List.getElem_map, List.getElem_map]
    exact ⟨(rfc.msA.refs _).faceA.2, (rfc.msA.refs _).faceB.2⟩
  have hfR_lt : ∀ k < (letterCrossRectDet idx (letterCrossCropDet idx) st).rectCells.length,
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceAs_R.getD k 0 <
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ∧
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)).faceBs_R.getD k 0 <
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F := by
    intro k hk
    have hk' : k < (liftRectCells sc.ext.rc rc.prep.rect).length := by
      change k < (rc.prep.rect.rectCells.map (liftCell sc.ext.rc.emb.vEmb sc.ext.rc.emb.eEmb)).length
      rw [← rc.hrectCells]; exact hk
    rw [rfc.hM_R, rfc.hfaceAs_R, rfc.hfaceBs_R,
      List.getD_eq_getElem _ _ (by simp; exact hk'), List.getD_eq_getElem _ _ (by simp; exact hk'),
      List.getElem_map, List.getElem_map]
    exact ⟨(rfc.msR.refs _).faceA.2, (rfc.msR.refs _).faceB.2⟩
  have hSz := lcRunStageSize_bounds idx st hn
  have hpw := lcPasteWitness_only_of_fvar rfc.toSetup chc.ch
    (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    (lcRunStageSize idx st)
    hSz.1 hSz.2.1 hSz.2.2
    rc.hxR rc.hy1 rc.hx1 rc.hyR rc.hinL rc.hinR
    cycC.hXb cycC.hYb cycC.hinG1 cycC.hinG2
    chc.hW1_m chc.hS1_m chc.hW2_m chc.hS2_m
    chc.ψ0 chc.hψ0_bdry chc.ψ1 chc.hψ1_bdry chc.ψ2 chc.hψ2_bdry chc.ψ3 chc.hψ3_bdry
    (letterCrossSphereDet_paste_unpack idx _ _ _)
    hW1_otn hS1_otn hW2_otn hS2_otn hfA_lt hfR_lt hflat_le hPieceF_le
  have hlu := lcSphChordTab_lookup_of_fvar
    (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    (letterCrossSphereDet_paste_unpack idx _ _ _)
    hW1_otn hS1_otn hW2_otn hS2_otn hfA_lt hfR_lt hchA_lookup hchR_lookup
  exact ⟨hpw, hlu.1, hlu.2⟩

end

end MinorDecomp
