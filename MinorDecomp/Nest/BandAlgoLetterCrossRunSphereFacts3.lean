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
  constructor
  intro rIn corners edges B4 g0 g1 g2 g3
  obtain ⟨X, r0, r1, r2, r3, hr0, hr1, hr2, hr3, hXB, hXfs, hv0, hv1, hv2, hv3,
    hXg0, hXg1, hXg2, hXg3⟩ := pieceRing_of_skelDet su ch
  obtain ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    hp1, hp2, hp3, hp4, hAsph_eq, hfOpen_eq, hfOut_eq, hsphCells_eq, hsphFaceAs_eq,
    hsphFaceBs_eq, _⟩ := hup
  have hhead_of : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {pc : LetterCrossChordDet}
      {W : LetterChord M f Ω}, pc.Matches W → pc.nds.getD 0 0 = Ω[W.i₁]'W.hi₁ := fun {M f Ω pc W} h => by
    rw [h.2.1, List.getD_eq_getElem _ _ (by have := W.hlen; wr_omega), W.hfirst]
  have hlast_of : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {pc : LetterCrossChordDet}
      {W : LetterChord M f Ω}, pc.Matches W → pc.nds.getLastD 0 = Ω[W.i₂]'W.hi₂ := fun {M f Ω pc W} h => by
    have hlt : W.Φ.length < W.nds.length := by have := W.hlen; wr_omega
    rw [h.2.1, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, W.hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hlt]
    exact W.hlast
  have hgetIdx : ∀ {l : List ℕ} {i v : ℕ} (hi : i < l.length), i = l.idxOf v → l[i]'hi = v := by
    intro l i v hi h; subst h; exact List.getElem_idxOf hi
  have hW1_0 : sp.W1.nds.getD 0 0 = su.wY su.aS := (hhead_of hW1_m).trans (hgetIdx ch.W1.hi₁ ch.W1_i₁)
  have hW1_L : sp.W1.nds.getLastD 0 = su.wX su.bS := (hlast_of hW1_m).trans (hgetIdx ch.W1.hi₂ ch.W1_i₂)
  have hS1_0 : sp.S1.nds.getD 0 0 = su.cX su.aS := (hhead_of hS1_m).trans (hgetIdx ch.S1.hi₁ ch.S1_i₁)
  have hS1_L : sp.S1.nds.getLastD 0 = su.cY su.aS := (hlast_of hS1_m).trans (hgetIdx ch.S1.hi₂ ch.S1_i₂)
  have hW2_0 : sp.W2.nds.getD 0 0 = su.wX su.aS := (hhead_of hW2_m).trans (hgetIdx ch.W2.hi₁ ch.W2_i₁)
  have hW2_L : sp.W2.nds.getLastD 0 = su.wY su.bS := (hlast_of hW2_m).trans (hgetIdx ch.W2.hi₂ ch.W2_i₂)
  have hS2_0 : sp.S2.nds.getD 0 0 = su.cY su.bS := (hhead_of hS2_m).trans (hgetIdx ch.S2.hi₁ ch.S2_i₁)
  have hS2_L : sp.S2.nds.getLastD 0 = su.cX su.bS := (hlast_of hS2_m).trans (hgetIdx ch.S2.hi₂ ch.S2_i₂)
  have hW1_mid : sp.W1.nds.tail.dropLast = ch.W1.mid := by rw [hW1_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.W1]
  have hS1_mid : sp.S1.nds.tail.dropLast = ch.S1.mid := by rw [hS1_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.S1]
  have hW2_mid : sp.W2.nds.tail.dropLast = ch.W2.mid := by rw [hW2_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.W2]
  have hS2_mid : sp.S2.nds.tail.dropLast = ch.S2.mid := by rw [hS2_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.S2]
  have hbd0_lt : sp.W1.bdry < sp.W1.piece.F := hψ0_bdry ▸ (ψ0.e ch.W1.bdry).2
  have hbd1_lt : sp.S1.bdry < sp.S1.piece.F := hψ1_bdry ▸ (ψ1.e ch.S1.bdry).2
  have hbd2_lt : sp.W2.bdry < sp.W2.piece.F := hψ2_bdry ▸ (ψ2.e ch.W2.bdry).2
  have hbd3_lt : sp.S2.bdry < sp.S2.piece.F := hψ3_bdry ▸ (ψ3.e ch.S2.bdry).2
  have hbd0_eq : (⟨sp.W1.bdry, hbd0_lt⟩ : Fin sp.W1.piece.F) = ψ0.e ch.W1.bdry := Fin.ext hψ0_bdry.symm
  have hbd1_eq : (⟨sp.S1.bdry, hbd1_lt⟩ : Fin sp.S1.piece.F) = ψ1.e ch.S1.bdry := Fin.ext hψ1_bdry.symm
  have hbd2_eq : (⟨sp.W2.bdry, hbd2_lt⟩ : Fin sp.W2.piece.F) = ψ2.e ch.W2.bdry := Fin.ext hψ2_bdry.symm
  have hbd3_eq : (⟨sp.S2.bdry, hbd3_lt⟩ : Fin sp.S2.piece.F) = ψ3.e ch.S2.bdry := Fin.ext hψ3_bdry.symm
  have hfl_bdry : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c0 : LetterChord M f Ω),
      c0.piece.faceLabs c0.bdry = c0.ν.map some := fun c0 => by
    have h := (c0.piece_face 0).2.2.2; rw [List.rotate_zero] at h; exact h
  have hrot0 : lcFindFaceRot sp.W1.piece ⟨sp.W1.bdry, hbd0_lt⟩ sp.W1.piece.F rc2.xR = r0 := by
    rw [hbd0_eq, hxR_eq]; change lcFindFaceRot sp.W1.piece (ψ0.e ch.W1.bdry) sp.W1.piece.F su.xR' = r0
    rw [← hv0]
    exact lcFindFaceRot_spec (ψ0.isValid_iff.mp ch.W1.piece_valid)
      ((ψ0.faceLabs_eq ch.W1.bdry).trans (hfl_bdry ch.W1)) ch.W1.ν_nodup hr0
  have hrot1 : lcFindFaceRot sp.S1.piece ⟨sp.S1.bdry, hbd1_lt⟩ sp.S1.piece.F rc2.y1 = r1 := by
    rw [hbd1_eq, hy1_eq]; change lcFindFaceRot sp.S1.piece (ψ1.e ch.S1.bdry) sp.S1.piece.F su.y1' = r1
    rw [← hv1]
    exact lcFindFaceRot_spec (ψ1.isValid_iff.mp ch.S1.piece_valid)
      ((ψ1.faceLabs_eq ch.S1.bdry).trans (hfl_bdry ch.S1)) ch.S1.ν_nodup hr1
  have hrot2 : lcFindFaceRot sp.W2.piece ⟨sp.W2.bdry, hbd2_lt⟩ sp.W2.piece.F rc2.x1 = r2 := by
    rw [hbd2_eq, hx1_eq]; change lcFindFaceRot sp.W2.piece (ψ2.e ch.W2.bdry) sp.W2.piece.F su.x1' = r2
    rw [← hv2]
    exact lcFindFaceRot_spec (ψ2.isValid_iff.mp ch.W2.piece_valid)
      ((ψ2.faceLabs_eq ch.W2.bdry).trans (hfl_bdry ch.W2)) ch.W2.ν_nodup hr2
  have hrot3 : lcFindFaceRot sp.S2.piece ⟨sp.S2.bdry, hbd3_lt⟩ sp.S2.piece.F rc2.yR = r3 := by
    rw [hbd3_eq, hyR_eq]; change lcFindFaceRot sp.S2.piece (ψ3.e ch.S2.bdry) sp.S2.piece.F su.yR' = r3
    rw [← hv3]
    exact lcFindFaceRot_spec (ψ3.isValid_iff.mp ch.S2.piece_valid)
      ((ψ3.faceLabs_eq ch.S2.bdry).trans (hfl_bdry ch.S2)) ch.S2.ν_nodup hr3
  have hB4_eq : B4 = X.B := by
    change letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = X.B
    dsimp only [rIn]
    rw [hXB, hxR_eq, hy1_eq, hx1_eq, hyR_eq, hXb_eq, hYb_eq, hinG1_eq, hinG2_eq, hinL_eq, hinR_eq,
      hW1_0, hW1_L, hS1_0, hS1_L, hW2_0, hW2_L, hS2_0, hS2_L, hW1_mid, hS1_mid, hW2_mid, hS2_mid]
    rfl
  have hg0_eq : g0 = (ψ0.e (X.g 0)).1 := by
    dsimp only [g0]; rw [dite_eq_left hbd0_lt]
    unfold lcGlueFlagVal; dsimp only; rw [ite_eq_right (by wr_omega), hrot0, hbd0_eq, hXg0, ψ0.map_faceStep_iter]
  have hg1_eq : g1 = (ψ1.e (X.g 1)).1 := by
    dsimp only [g1]; rw [dite_eq_left hbd1_lt]
    unfold lcGlueFlagVal; dsimp only; rw [ite_eq_right (by wr_omega), hrot1, hbd1_eq, hXg1, ψ1.map_faceStep_iter]
  have hg2_eq : g2 = (ψ2.e (X.g 2)).1 := by
    dsimp only [g2]; rw [dite_eq_left hbd2_lt]
    unfold lcGlueFlagVal; dsimp only
    rw [ite_eq_left rfl, hrot2, hbd2_eq, hXg2, ψ2.map_faceStep_iter, ψ2.map_t1]
  have hg3_eq : g3 = (ψ3.e (X.g 3)).1 := by
    dsimp only [g3]; rw [dite_eq_left hbd3_lt]
    unfold lcGlueFlagVal; dsimp only
    rw [ite_eq_left rfl, hrot3, hbd3_eq, hXg3, ψ3.map_faceStep_iter, ψ3.map_t1]
  let D := X.toChordRing.toRing
  let S0 := D.build 0 (by wr_omega)
  let S1 := D.build 1 (by wr_omega)
  let S2 := D.build 2 (by wr_omega)
  let S3 := D.build 3 (by wr_omega)
  have hfs2 : (D.q 0).1 = 2 := hXfs 2
  have hfs3 : (D.q 1).1 = 6 := hXfs 3
  have hfs4 : (D.q 2).1 = 10 := hXfs 4
  have hfs5 : (D.q 3).1 = 14 := hXfs 5
  have hp1_det : lcPasteNDet B4 sp.W1.piece 2 g0 = (P1, l1, r1f) := by
    simpa [B4, corners, edges, g0, lcGlueFlagVal, letterRing4SkelDet, rIn,
      lcCrossRing4Corners, lcCrossRing4Edges] using hp1
  have hp2_det : lcPasteNDet P1 sp.S1.piece (l1 6) g1 = (P2, l2, r2f) := by
    simpa [g1, lcGlueFlagVal] using hp2
  have hp3_det : lcPasteNDet P2 sp.W2.piece (l2 (l1 10)) g2 = (P3, l3, r3f) := by
    simpa [g2, lcGlueFlagVal] using hp3
  have hp4_det : lcPasteNDet P3 sp.S2.piece (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4f) := by
    simpa [g3, lcGlueFlagVal] using hp4
  let hB4_iso : NodeMapIso S0.A B4 := NodeMapIso.ofEq hB4_eq.symm
  have hB4_iso_val : ∀ z : Fin S0.A.F, (hB4_iso.e z).1 = z.1 := fun z => ofEq_val hB4_eq.symm z
  have h2_lt : 2 < B4.F := by rw [hB4_eq, ← hfs2]; exact (D.q 0).2
  have hg0_lt : g0 < sp.W1.piece.F := hg0_eq ▸ (ψ0.e (X.g 0)).2
  have hB4_cl : B4.IsClosed := hB4_eq ▸ X.hB.1
  have hW1_cl : sp.W1.piece.IsClosed := (ψ0.isValid_iff.mp ch.W1.piece_valid).1
  have hS0x1 : (hB4_iso.e (S0.x1 (by wr_omega))).1 = 2 := (hB4_iso_val _).trans hfs2
  have hL1 : B4.faceLength ⟨2, h2_lt⟩ = sp.W1.piece.faceLength ⟨g0, hg0_lt⟩ := by
    have hfin1 : hB4_iso.e (S0.x1 (by wr_omega)) = ⟨2, h2_lt⟩ := Fin.ext hS0x1
    have hfin2 : ψ0.e (X.g 0) = ⟨g0, hg0_lt⟩ := Fin.ext hg0_eq.symm
    rw [← hfin1, ← hfin2]
    exact (hB4_iso.faceLength_eq _).trans ((S0.x1_faceLength (by wr_omega)).trans (ψ0.faceLength_eq _).symm)
  have hS1_r : sp.W1.piece.IsSimpleFace ⟨g0, hg0_lt⟩ := by
    rw [show (⟨g0, hg0_lt⟩ : Fin sp.W1.piece.F) = ψ0.e (X.g 0) from Fin.ext hg0_eq]
    exact (ψ0.isSimpleFace_iff _).mpr (D.hg_simple 0)
  have hS1_l : B4.IsSimpleFace ⟨2, h2_lt⟩ := by
    rw [show (⟨2, h2_lt⟩ : Fin B4.F) = hB4_iso.e (S0.x1 (by wr_omega)) from Fin.ext hS0x1.symm]
    exact (hB4_iso.isSimpleFace_iff _).mpr (S0.x1_simple (by wr_omega))
  have hstep1 : P1 = B4.pasteN sp.W1.piece ⟨2, h2_lt⟩ ⟨g0, hg0_lt⟩ hB4_cl hW1_cl hL1 hS1_r ∧
      l1 = B4.pasteInLN ⟨2, h2_lt⟩ ∧ r1f = B4.pasteInRN sp.W1.piece ⟨2, h2_lt⟩ ⟨g0, hg0_lt⟩ := by
    cases hp1_det.symm.trans (LetterHostCert.lcPasteNDet_eq ⟨2, h2_lt⟩ ⟨g0, hg0_lt⟩ hB4_cl hW1_cl hL1 hS1_r); exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e1, he1L, _⟩ := letterRing_pasteStep_iso hB4_iso ψ0
    (show hB4_iso.e (S0.x1 (by wr_omega)) = ⟨2, h2_lt⟩ from Fin.ext hS0x1)
    (show ψ0.e (X.g 0) = ⟨g0, hg0_lt⟩ from Fin.ext hg0_eq.symm)
    S0.valid.1 (D.hP 0).1 hB4_cl hW1_cl (S0.x1_faceLength (by wr_omega))
    (D.hg_simple 0) (S0.pasteMap_pos (by wr_omega)) hp1_det
  have hS1_B : ∀ a : Fin D.B.F, ¬ D.glued 1 a → (e1.e (S1.liftB.f a)).1 = l1 a.1 := fun a ha => by
    obtain ⟨_, h2⟩ := S0.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he1L (S0.liftB.f a) h2).trans (congrArg l1 (hB4_iso_val _))
  -- Step 2
  have hl1_6_eq : (e1.e (S1.x1 (by wr_omega))).1 = l1 6 :=
    (hS1_B (D.q 1) (D.not_glued_self (j := 1) (by wr_omega))).trans (congrArg l1 hfs3)
  have hl1_6_lt : l1 6 < P1.F := hl1_6_eq ▸ (e1.e (S1.x1 (by wr_omega))).2
  have hg1_lt : g1 < sp.S1.piece.F := hg1_eq ▸ (ψ1.e (X.g 1)).2
  have hP1_cl : P1.IsClosed := e1.toMapIso.isClosed_iff.mp S1.valid.1
  have hS1_cl : sp.S1.piece.IsClosed := (ψ1.isValid_iff.mp ch.S1.piece_valid).1
  have hL2 : P1.faceLength ⟨l1 6, hl1_6_lt⟩ = sp.S1.piece.faceLength ⟨g1, hg1_lt⟩ := by
    have hfin1 : e1.e (S1.x1 (by wr_omega)) = ⟨l1 6, hl1_6_lt⟩ := Fin.ext hl1_6_eq
    have hfin2 : ψ1.e (X.g 1) = ⟨g1, hg1_lt⟩ := Fin.ext hg1_eq.symm
    rw [← hfin1, ← hfin2]
    exact (e1.faceLength_eq _).trans ((S1.x1_faceLength (by wr_omega)).trans (ψ1.faceLength_eq _).symm)
  have hS2_r : sp.S1.piece.IsSimpleFace ⟨g1, hg1_lt⟩ := by
    rw [show (⟨g1, hg1_lt⟩ : Fin sp.S1.piece.F) = ψ1.e (X.g 1) from Fin.ext hg1_eq]
    exact (ψ1.isSimpleFace_iff _).mpr (D.hg_simple 1)
  have hS2_l : P1.IsSimpleFace ⟨l1 6, hl1_6_lt⟩ := by
    rw [show (⟨l1 6, hl1_6_lt⟩ : Fin P1.F) = e1.e (S1.x1 (by wr_omega)) from Fin.ext hl1_6_eq.symm]
    exact (e1.isSimpleFace_iff _).mpr (S1.x1_simple (by wr_omega))
  have hstep2 : P2 = P1.pasteN sp.S1.piece ⟨l1 6, hl1_6_lt⟩ ⟨g1, hg1_lt⟩ hP1_cl hS1_cl hL2 hS2_r ∧
      l2 = P1.pasteInLN ⟨l1 6, hl1_6_lt⟩ ∧ r2f = P1.pasteInRN sp.S1.piece ⟨l1 6, hl1_6_lt⟩ ⟨g1, hg1_lt⟩ := by
    cases hp2_det.symm.trans (LetterHostCert.lcPasteNDet_eq ⟨l1 6, hl1_6_lt⟩ ⟨g1, hg1_lt⟩ hP1_cl hS1_cl hL2 hS2_r); exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e2, he2L, _⟩ := letterRing_pasteStep_iso e1 ψ1
    (show e1.e (S1.x1 (by wr_omega)) = ⟨l1 6, hl1_6_lt⟩ from Fin.ext hl1_6_eq)
    (show ψ1.e (X.g 1) = ⟨g1, hg1_lt⟩ from Fin.ext hg1_eq.symm)
    S1.valid.1 (D.hP 1).1 hP1_cl hS1_cl (S1.x1_faceLength (by wr_omega))
    (D.hg_simple 1) (S1.pasteMap_pos (by wr_omega)) hp2_det
  have hS2_B : ∀ a : Fin D.B.F, ¬ D.glued 2 a → (e2.e (S2.liftB.f a)).1 = l2 (l1 a.1) := fun a ha => by
    obtain ⟨h1, h2⟩ := S1.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he2L (S1.liftB.f a) h2).trans (congrArg l2 (hS1_B a h1))
  -- Step 3
  have hl2_10_eq : (e2.e (S2.x1 (by wr_omega))).1 = l2 (l1 10) :=
    (hS2_B (D.q 2) (D.not_glued_self (j := 2) (by wr_omega))).trans (congrArg (fun u => l2 (l1 u)) hfs4)
  have hl2_10_lt : l2 (l1 10) < P2.F := hl2_10_eq ▸ (e2.e (S2.x1 (by wr_omega))).2
  have hg2_lt : g2 < sp.W2.piece.F := hg2_eq ▸ (ψ2.e (X.g 2)).2
  have hP2_cl : P2.IsClosed := e2.toMapIso.isClosed_iff.mp S2.valid.1
  have hW2_cl : sp.W2.piece.IsClosed := (ψ2.isValid_iff.mp ch.W2.piece_valid).1
  have hL3 : P2.faceLength ⟨l2 (l1 10), hl2_10_lt⟩ = sp.W2.piece.faceLength ⟨g2, hg2_lt⟩ := by
    have hfin1 : e2.e (S2.x1 (by wr_omega)) = ⟨l2 (l1 10), hl2_10_lt⟩ := Fin.ext hl2_10_eq
    have hfin2 : ψ2.e (X.g 2) = ⟨g2, hg2_lt⟩ := Fin.ext hg2_eq.symm
    rw [← hfin1, ← hfin2]
    exact (e2.faceLength_eq _).trans ((S2.x1_faceLength (by wr_omega)).trans (ψ2.faceLength_eq _).symm)
  have hS3_r : sp.W2.piece.IsSimpleFace ⟨g2, hg2_lt⟩ := by
    rw [show (⟨g2, hg2_lt⟩ : Fin sp.W2.piece.F) = ψ2.e (X.g 2) from Fin.ext hg2_eq]
    exact (ψ2.isSimpleFace_iff _).mpr (D.hg_simple 2)
  have hS3_l : P2.IsSimpleFace ⟨l2 (l1 10), hl2_10_lt⟩ := by
    rw [show (⟨l2 (l1 10), hl2_10_lt⟩ : Fin P2.F) = e2.e (S2.x1 (by wr_omega)) from Fin.ext hl2_10_eq.symm]
    exact (e2.isSimpleFace_iff _).mpr (S2.x1_simple (by wr_omega))
  have hstep3 : P3 = P2.pasteN sp.W2.piece ⟨l2 (l1 10), hl2_10_lt⟩ ⟨g2, hg2_lt⟩ hP2_cl hW2_cl hL3 hS3_r ∧
      l3 = P2.pasteInLN ⟨l2 (l1 10), hl2_10_lt⟩ ∧ r3f = P2.pasteInRN sp.W2.piece ⟨l2 (l1 10), hl2_10_lt⟩ ⟨g2, hg2_lt⟩ := by
    cases hp3_det.symm.trans (LetterHostCert.lcPasteNDet_eq ⟨l2 (l1 10), hl2_10_lt⟩ ⟨g2, hg2_lt⟩ hP2_cl hW2_cl hL3 hS3_r); exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e3, he3L, _⟩ := letterRing_pasteStep_iso e2 ψ2
    (show e2.e (S2.x1 (by wr_omega)) = ⟨l2 (l1 10), hl2_10_lt⟩ from Fin.ext hl2_10_eq)
    (show ψ2.e (X.g 2) = ⟨g2, hg2_lt⟩ from Fin.ext hg2_eq.symm)
    S2.valid.1 (D.hP 2).1 hP2_cl hW2_cl (S2.x1_faceLength (by wr_omega))
    (D.hg_simple 2) (S2.pasteMap_pos (by wr_omega)) hp3_det
  have hS3_B : ∀ a : Fin D.B.F, ¬ D.glued 3 a → (e3.e (S3.liftB.f a)).1 = l3 (l2 (l1 a.1)) := fun a ha => by
    obtain ⟨h1, h2⟩ := S2.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he3L (S2.liftB.f a) h2).trans (congrArg l3 (hS2_B a h1))
  -- Step 4
  have hl3_14_eq : (e3.e (S3.x1 (by wr_omega))).1 = l3 (l2 (l1 14)) :=
    (hS3_B (D.q 3) (D.not_glued_self (j := 3) (by wr_omega))).trans (congrArg (fun u => l3 (l2 (l1 u))) hfs5)
  have hl3_14_lt : l3 (l2 (l1 14)) < P3.F := hl3_14_eq ▸ (e3.e (S3.x1 (by wr_omega))).2
  have hg3_lt : g3 < sp.S2.piece.F := hg3_eq ▸ (ψ3.e (X.g 3)).2
  have hP3_cl : P3.IsClosed := e3.toMapIso.isClosed_iff.mp S3.valid.1
  have hS2_cl : sp.S2.piece.IsClosed := (ψ3.isValid_iff.mp ch.S2.piece_valid).1
  have hL4 : P3.faceLength ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ = sp.S2.piece.faceLength ⟨g3, hg3_lt⟩ := by
    have hfin1 : e3.e (S3.x1 (by wr_omega)) = ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ := Fin.ext hl3_14_eq
    have hfin2 : ψ3.e (X.g 3) = ⟨g3, hg3_lt⟩ := Fin.ext hg3_eq.symm
    rw [← hfin1, ← hfin2]
    exact (e3.faceLength_eq _).trans ((S3.x1_faceLength (by wr_omega)).trans (ψ3.faceLength_eq _).symm)
  have hS4_r : sp.S2.piece.IsSimpleFace ⟨g3, hg3_lt⟩ := by
    rw [show (⟨g3, hg3_lt⟩ : Fin sp.S2.piece.F) = ψ3.e (X.g 3) from Fin.ext hg3_eq]
    exact (ψ3.isSimpleFace_iff _).mpr (D.hg_simple 3)
  have hS4_l : P3.IsSimpleFace ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ := by
    rw [show (⟨l3 (l2 (l1 14)), hl3_14_lt⟩ : Fin P3.F) = e3.e (S3.x1 (by wr_omega)) from Fin.ext hl3_14_eq.symm]
    exact (e3.isSimpleFace_iff _).mpr (S3.x1_simple (by wr_omega))
  have hstep4 : A_sph = P3.pasteN sp.S2.piece ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ ⟨g3, hg3_lt⟩ hP3_cl hS2_cl hL4 hS4_r ∧
      l4 = P3.pasteInLN ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ ∧ r4f = P3.pasteInRN sp.S2.piece ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ ⟨g3, hg3_lt⟩ := by
    cases hp4_det.symm.trans (LetterHostCert.lcPasteNDet_eq ⟨l3 (l2 (l1 14)), hl3_14_lt⟩ ⟨g3, hg3_lt⟩ hP3_cl hS2_cl hL4 hS4_r); exact ⟨rfl, rfl, rfl⟩
  have hB4_F : B4.F ≤ 100 * S_sz := by
    have hF := lcRun_mkBandSkelDet_F letterRing4BaseMap letterRing4BaseVCls corners edges
      (by simp [edges, lcCrossRing4Edges])
    have hbase : letterRing4BaseMap.F = 48 := rfl
    have heq : edges = lcCrossRing4Edges
        ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
          sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩ := rfl
    rw [hF, hbase, heq]; wr_omega
  have hP1_F : P1.F ≤ 110 * S_sz := by
    rw [hstep1.1]; have := lcRun_pasteN_F_le hB4_cl hW1_cl hL1 hS1_r; wr_omega
  have hP2_F : P2.F ≤ 115 * S_sz := by
    rw [hstep2.1]; have := lcRun_pasteN_F_le hP1_cl hS1_cl hL2 hS2_r; wr_omega
  have hP3_F : P3.F ≤ 118 * S_sz := by
    rw [hstep3.1]; have := lcRun_pasteN_F_le hP2_cl hW2_cl hL3 hS3_r; wr_omega
  have hA_F : A_sph.F ≤ 120 * S_sz := by
    rw [hstep4.1]; have := lcRun_pasteN_F_le hP3_cl hS2_cl hL4 hS4_r; wr_omega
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
  have ho4_fA : o4.map (·.2.1) = sp.sphFaceAs := by
    rw [ho4_eq, hsphFaceAs_eq]; simp only [List.map_append]
    rw [hR0_K0.2.1.trans hK0_c.2.1, hR1_K1.2.1.trans hK1_c.2.1, hR2_K2.2.1.trans hK2_c.2.1, hR3_K3.2.1.trans hK3_c.2.1]; rfl
  have ho4_fB : o4.map (·.2.2.1) = sp.sphFaceBs := by
    rw [ho4_eq, hsphFaceBs_eq]; simp only [List.map_append]
    rw [hR0_K0.2.2.trans hK0_c.2.2, hR1_K1.2.2.trans hK1_c.2.2, hR2_K2.2.2.trans hK2_c.2.2, hR3_K3.2.2.trans hK3_c.2.2]; rfl
  exact ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    ⟨h2_lt, hg0_lt, hB4_cl, hW1_cl, hL1, hS1_r, hS1_l, hstep1.1, hstep1.2.1, hstep1.2.2⟩,
    ⟨hl1_6_lt, hg1_lt, hP1_cl, hS1_cl, hL2, hS2_r, hS2_l, hstep2.1, hstep2.2.1, hstep2.2.2⟩,
    ⟨hl2_10_lt, hg2_lt, hP2_cl, hW2_cl, hL3, hS3_r, hS3_l, hstep3.1, hstep3.2.1, hstep3.2.2⟩,
    ⟨hl3_14_lt, hg3_lt, hP3_cl, hS2_cl, hL4, hS4_r, hS4_l, hstep4.1, hstep4.2.1, hstep4.2.2⟩,
    hAsph_eq, hfOpen_eq, hfOut_eq, ho4_cells, ho4_fA, ho4_fB, htab_eq,
    hB4_F, hP1_F, hP2_F, hP3_F, hA_F⟩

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
