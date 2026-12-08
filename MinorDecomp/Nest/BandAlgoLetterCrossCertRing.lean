/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107LetterCrossRing
public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoLetterHostCert
import all MinorDecomp.Nest.BandAlgoLetterBuildMath
import all MinorDecomp.Nest.BandAlgoPasteMath
import MinorDecomp.Surface.PasteScan
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Cycle-Paste Helpers and Skeleton Construction for Crosscap Lemma 10.7

Provides the reusable cycle-pasting lemmas used by `BandAlgoLetterCrossCertSphereMap`:

1. `letterChord_mid_eq_tail_dropLast`: aligns `LetterChord.mid` with `nds.tail.dropLast`.
2. `lcFindFaceRot_spec`: certifies `lcFindFaceRot` on a face with nodup labels.
3. `letterRing_pasteStep_iso`: one concrete `lcPasteNDet` step isomorphic to
   `NodeMap.pasteSimpleFace`, aligning `letterLiftL` and `letterLiftR` with the returned flag maps.
4. `pieceRing_of_skelDet`: constructs `ch.PieceRing` directly on `letterRing4SkelDet` using
   `letterRing4SkelDet_spec`, with explicit rotation indices for `W1, S1, W2, S2`.
5. `letterCells_fin4`: unfolds `letterCells` for `k = 4` as the concatenation of the four pieces.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert

public section

/-! ## 1. Chord Middle, Face Rotation Lookup, and Paste Step Iso -/

/-- The interior vertices `ch.mid` of a chord equal `ch.nds.tail.dropLast`. -/
theorem letterChord_mid_eq_tail_dropLast {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) :
    ch.mid = ch.nds.tail.dropLast := by
  unfold LetterChord.mid
  rw [← List.drop_one, List.dropLast_eq_take, List.length_drop, ch.hlen]
  simp only [Nat.add_sub_cancel]

private theorem range_find?_eq_some (n : ℕ) (p : ℕ → Bool) {r : ℕ}
    (hr : r < n) (hpr : p r = true) (hprev : ∀ k < r, p k = false) :
    (List.range n).find? p = some r := by
  induction n with
  | zero => wr_omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    by_cases hrm : r < m
    · rw [ih hrm]; rfl
    · have hrm_eq : r = m := by wr_omega
      subst hrm_eq
      have hnone : (List.range r).find? p = none := by
        rw [List.find?_eq_none]
        intro k hk
        rw [List.mem_range] at hk
        simp [hprev k hk]
      rw [hnone]
      simp [hpr]

/-- `lcFindFaceRot M f M.F L[r]` returns `r` when `f` reads a nodup list `L` and `r < L.length`. -/
theorem lcFindFaceRot_spec {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {L : List ℕ}
    (hL : M.faceLabs f = L.map some) (hLnd : L.Nodup) {r : ℕ} (hr : r < L.length) :
    lcFindFaceRot M f M.F L[r] = r := by
  have hfl : M.faceLength f = L.length := by
    have := congrArg List.length hL
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hle : L.length ≤ M.F := hfl ▸ surf_faceLength_le M.toMap f
  have hlab : ∀ k (hk : k < L.length), M.lab (M.faceStep^[k] f) = some (L[k]'hk) := fun k hk => by
    have h := letterLab_faceStep hM hL k
    rw [Nat.mod_eq_of_lt hk, List.getD_eq_getElem _ _ hk] at h
    exact h
  unfold lcFindFaceRot
  rw [range_find?_eq_some M.F _ (lt_of_lt_of_le hr hle)]
  · rfl
  · simp [hlab r hr]
  · intro k hk
    have hkL : k < L.length := lt_trans hk hr
    rw [hlab k hkL]
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    intro heq
    have := (List.Nodup.getElem_inj_iff hLnd).mp heq
    wr_omega

/-- One cycle-pasting step: given isomorphisms `e₁ : M₁ ≃ M₁'` and `e₂ : M₂ ≃ M₂'` matching the
pasted faces `x₁ ↦ x₁'` and `x₂ ↦ x₂'`, `M₁.pasteSimpleFace M₂ x₁ x₂` is isomorphic to the
concrete paste `lcPasteNDet M₁' M₂' x₁'.1 x₂'.1`, aligning `letterLiftL` and `letterLiftR` with
the two returned flag maps. -/
theorem letterRing_pasteStep_iso {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F)
    {r : NodeMap × (ℕ → ℕ) × (ℕ → ℕ)} (hr : lcPasteNDet M₁' M₂' x₁'.1 x₂'.1 = r) :
    ∃ e : NodeMapIso (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂) r.1,
      (∀ z (_hz : ¬ M₁.SameFace x₁ z),
        (e.e ((letterLiftL h1 h2 hL hS₂ hP).f z)).1 = r.2.1 (e₁.e z).1) ∧
      (∀ z (_hz : ¬ M₂.SameFace x₂ z),
        (e.e ((letterLiftR h1 h2 hL hS₂ hP).f z)).1 = r.2.2 (e₂.e z).1) := by
  have hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂' := by
    rw [← hx₁, ← hx₂, e₁.faceLength_eq, e₂.faceLength_eq, hL]
  have hS₂' : M₂'.IsSimpleFace x₂' := hx₂ ▸ (e₂.isSimpleFace_iff x₂).mpr hS₂
  have hr' : r = (M₁'.pasteN M₂' x₁' x₂' h1' h2' hL' hS₂',
      M₁'.pasteInLN x₁', M₁'.pasteInRN M₂' x₁' x₂') :=
    hr.symm.trans (lcPasteNDet_eq x₁' x₂' h1' h2' hL' hS₂')
  subst hr'
  let e := (pasteSimpleFace_iso_congr e₁ e₂ hx₁ hx₂ h1 h2 h1' h2' hL hL' hS₂ hS₂').trans
    (pasteN_iso M₁' M₂' x₁' x₂' h1' h2' hL' hS₂')
  refine ⟨e, fun z hz => ?_, fun z hz => ?_⟩
  · change ((pasteN_iso M₁' M₂' x₁' x₂' h1' h2' hL' hS₂').e
      ((pasteSimpleFace_iso_congr e₁ e₂ hx₁ hx₂ h1 h2 h1' h2' hL hL' hS₂ hS₂').e
        ((letterLiftL h1 h2 hL hS₂ hP).f z))).1 = M₁'.pasteInLN x₁' (e₁.e z).1
    rw [letterLiftL_f h1 h2 hL hS₂ hP hz, pasteSimpleFace_iso_congr_inL, pasteN_iso_inL]
  · change ((pasteN_iso M₁' M₂' x₁' x₂' h1' h2' hL' hS₂').e
      ((pasteSimpleFace_iso_congr e₁ e₂ hx₁ hx₂ h1 h2 h1' h2' hL hL' hS₂ hS₂').e
        ((letterLiftR h1 h2 hL hS₂ hP).f z))).1 = M₁'.pasteInRN M₂' x₁' x₂' (e₂.e z).1
    rw [letterLiftR_f h1 h2 hL hS₂ hP hz, pasteSimpleFace_iso_congr_inR, pasteN_iso_inR]

private theorem rotate_head_eq {α : Type*} (l : List α) (r : ℕ) (hr : r < l.length) :
    (l.rotate r)[0]'(by rw [List.length_rotate]; wr_omega) = l[r]'hr := by
  simp [List.getElem_rotate, Nat.mod_eq_of_lt hr]

private theorem rev_rot1_head_eq {α : Type*} (l : List α) (r : ℕ) (hr : r < l.length) :
    (((l.rotate r).rotate 1).reverse)[0]'(by simp; wr_omega) = l[r]'hr := by
  have h1 : (l.length - 1 + 1) % l.length = 0 := by
    rw [Nat.sub_add_cancel (by wr_omega), Nat.mod_self]
  have h2 : ((l.length - 1 + 1) % l.length + r) % l.length = r := by
    rw [h1, Nat.zero_add, Nat.mod_eq_of_lt hr]
  simp only [List.getElem_reverse, List.length_rotate, Nat.sub_zero, List.getElem_rotate]
  congr 1

/-! ## 2. Building `X : ch.PieceRing` Directly on `letterRing4SkelDet` -/

/-- Construct `ch.PieceRing` directly on the deterministic skeleton `letterRing4SkelDet`,
with explicit rotation indices `r0..r3` matching `W1, S1, W2, S2`. -/
theorem pieceRing_of_skelDet
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) :
    let L := ch.labels
    let B4 := letterRing4SkelDet (L.a 0) (L.a 1) (L.a 2) (L.a 3)
      (L.b 0) (L.b 1) (L.b 2) (L.b 3)
      (L.inI 0) (L.inI 1) (L.inI 2) (L.inI 3)
      (L.inO 0) (L.inO 1) (L.inO 2) (L.inO 3)
      (L.inR 0) (L.inR 1) (L.inR 2) (L.inR 3)
    ∃ (X : ch.PieceRing) (r0 r1 r2 r3 : ℕ)
      (hr0 : r0 < ch.W1.ν.length) (hr1 : r1 < ch.S1.ν.length)
      (hr2 : r2 < ch.W2.ν.length) (hr3 : r3 < ch.S2.ν.length),
      X.B = B4 ∧
      (∀ i : Fin 6, (X.fs i).1 = #[0, 16, 2, 6, 10, 14].getD i.1 0) ∧
      ch.W1.ν[r0]'hr0 = su.xR' ∧ ch.S1.ν[r1]'hr1 = su.y1' ∧
      ch.W2.ν[r2]'hr2 = su.x1' ∧ ch.S2.ν[r3]'hr3 = su.yR' ∧
      X.g 0 = ch.W1.piece.faceStep^[r0] ch.W1.bdry ∧
      X.g 1 = ch.S1.piece.faceStep^[r1] ch.S1.bdry ∧
      X.g 2 = ch.W2.piece.t1 (ch.W2.piece.faceStep^[r2] ch.W2.bdry) ∧
      X.g 3 = ch.S2.piece.t1 (ch.S2.piece.faceStep^[r3] ch.S2.bdry) := by
  intro L B4
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hall : L.all = [L.a 0, L.a 1, L.a 2, L.a 3, L.b 0, L.b 1, L.b 2, L.b 3] ++ L.inI 0 ++
      L.inI 1 ++ L.inI 2 ++ L.inI 3 ++ L.inO 0 ++ L.inO 1 ++ L.inO 2 ++ L.inO 3 ++ L.inR 0 ++
      L.inR 1 ++ L.inR 2 ++ L.inR 3 := by
    simp only [LetterRingLabels.all, h4, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]
  have hnd : L.all.Nodup := ch.labels_nodup
  have hnd' := hnd
  rw [hall] at hnd'
  obtain ⟨fs, hfs_val, hB, hBχ, hnode, hsimple, hne, hcover, h0, h1, h2, h3, h4', h5⟩ :=
    letterRing4SkelDet_spec (L.a 0) (L.a 1) (L.a 2) (L.a 3)
      (L.b 0) (L.b 1) (L.b 2) (L.b 3)
      (L.inI 0) (L.inI 1) (L.inI 2) (L.inI 3)
      (L.inO 0) (L.inO 1) (L.inO 2) (L.inO 3)
      (L.inR 0) (L.inR 1) (L.inR 2) (L.inR 3) hnd'
  have hlabs : ∀ i : Fin 6, ∃ l : List ℕ, B4.faceLabs (fs i) = l.map some := fun i => by
    fin_cases i; exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4'⟩, ⟨_, h5⟩]
  have hB_lab : ∀ z : Fin B4.F, ∃ v, B4.lab z = some v := fun z => by
    obtain ⟨i, hi⟩ := hcover z
    obtain ⟨l, hl⟩ := hlabs i
    obtain ⟨v, -, hv⟩ := letterLab_of_sameFace hB hl hi
    exact ⟨v, hv⟩
  have hOT : ∀ a, B4.SameFace (fs 0) a → ¬ B4.SameFace (fs 1) (B4.t2 a) := by
    intro a ha hb
    obtain ⟨u, hu, hlu⟩ := letterLab_of_sameFace hB h0 ha
    obtain ⟨w, hw, hlw⟩ := letterLab_of_sameFace hB h1 hb
    rw [(hB.2.1 a).2, hlu, Option.some.injEq] at hlw
    subst hlw
    have hout : L.IsOut u := by
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hw
      rcases hw with h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
        ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h
    · rw [h] at hout; exact L.a_not_out hnd 0 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 1 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 2 hout
    · exact L.inI_not_out hnd h hout
    · rw [h] at hout; exact L.a_not_out hnd 3 hout
    · exact L.inI_not_out hnd h hout
  have hq : ∀ i : Fin 4, B4.faceLabs (fs ⟨i.1 + 2, by wr_omega⟩) = (L.quad i).map some := fun i => by
    fin_cases i
    · rw [LetterRingLabels.quad]; exact h2
    · rw [LetterRingLabels.quad]; exact h3
    · rw [LetterRingLabels.quad]; exact h4'
    · rw [LetterRingLabels.quad]; exact h5
  obtain ⟨r0', hq0'⟩ := ch.quad0_eq
  obtain ⟨r1', hq1'⟩ := ch.quad1_eq
  obtain ⟨r2', hq2'⟩ := ch.quad2_eq
  obtain ⟨r3', hq3'⟩ := ch.quad3_eq
  have hpos0 : 0 < ch.W1.ν.length := by
    have := congrArg List.length hq0'; simp [LetterRingLabels.quad] at this; wr_omega
  have hpos1 : 0 < ch.S1.ν.length := by
    have := congrArg List.length hq1'; simp [LetterRingLabels.quad] at this; wr_omega
  have hpos2 : 0 < ch.W2.ν.length := by
    have := congrArg List.length hq2'; simp [LetterRingLabels.quad] at this; wr_omega
  have hpos3 : 0 < ch.S2.ν.length := by
    have := congrArg List.length hq3'; simp [LetterRingLabels.quad] at this; wr_omega
  let r0 := r0' % ch.W1.ν.length
  let r1 := r1' % ch.S1.ν.length
  let r2 := r2' % ch.W2.ν.length
  let r3 := r3' % ch.S2.ν.length
  have hr0 : r0 < ch.W1.ν.length := Nat.mod_lt _ hpos0
  have hr1 : r1 < ch.S1.ν.length := Nat.mod_lt _ hpos1
  have hr2 : r2 < ch.W2.ν.length := Nat.mod_lt _ hpos2
  have hr3 : r3 < ch.S2.ν.length := Nat.mod_lt _ hpos3
  have hq0 : L.quad 0 = ch.W1.ν.rotate r0 := by rw [List.rotate_mod]; exact hq0'
  have hq1 : L.quad 1 = ch.S1.ν.rotate r1 := by rw [List.rotate_mod]; exact hq1'
  have hq2 : L.quad 2 = ((ch.W2.ν.rotate r2).rotate 1).reverse := by
    rw [List.rotate_mod]; exact hq2'
  have hq3 : L.quad 3 = ((ch.S2.ν.rotate r3).rotate 1).reverse := by
    rw [List.rotate_mod]; exact hq3'
  have hv0 : ch.W1.ν[r0]'hr0 = su.xR' := by
    have h := congrArg (fun l => l.getD 0 0) hq0.symm
    rw [List.getD_eq_getElem _ _ (by rw [List.length_rotate]; wr_omega),
      rotate_head_eq ch.W1.ν r0 hr0] at h
    exact h
  have hv1 : ch.S1.ν[r1]'hr1 = su.y1' := by
    have h := congrArg (fun l => l.getD 0 0) hq1.symm
    rw [List.getD_eq_getElem _ _ (by rw [List.length_rotate]; wr_omega),
      rotate_head_eq ch.S1.ν r1 hr1] at h
    exact h
  have hv2 : ch.W2.ν[r2]'hr2 = su.x1' := by
    have h := congrArg (fun l => l.getD 0 0) hq2.symm
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
      rev_rot1_head_eq ch.W2.ν r2 hr2] at h
    exact h
  have hv3 : ch.S2.ν[r3]'hr3 = su.yR' := by
    have h := congrArg (fun l => l.getD 0 0) hq3.symm
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
      rev_rot1_head_eq ch.S2.ν r3 hr3] at h
    exact h
  have e0 := ch.W1.piece_face r0
  have e1 := ch.S1.piece_face r1
  have e2 := ch.W2.piece_face_rev r2
  have e3 := ch.S2.piece_face_rev r3
  let X : ch.PieceRing := {
    B := B4, fs := fs
    g := letterCrossG (ch.W1.piece.faceStep^[r0] ch.W1.bdry)
      (ch.S1.piece.faceStep^[r1] ch.S1.bdry)
      (ch.W2.piece.t1 (ch.W2.piece.faceStep^[r2] ch.W2.bdry))
      (ch.S2.piece.t1 (ch.S2.piece.faceStep^[r3] ch.S2.bdry))
    hB := hB, hBχ := hBχ, hfs_simple := hsimple, hfs_ne := hne, hfs_cover := hcover
    hB_lab := hB_lab
    hg_simple := fun i => by fin_cases i; exacts [e0.2.2.1, e1.2.2.1, e2.1, e3.1]
    hg_labs := fun i => by
      fin_cases i
      · exact e0.2.2.2.trans (hq0 ▸ (hq 0).symm)
      · exact e1.2.2.2.trans (hq1 ▸ (hq 1).symm)
      · exact e2.2.trans (hq2 ▸ (hq 2).symm)
      · exact e3.2.trans (hq3 ▸ (hq 3).symm)
    hnodesB := fun i v hB' hP => by
      have hv := (hnode v).mp hB'; rw [← hall] at hv
      refine (hq i).symm ▸ List.mem_map_of_mem ?_
      fin_cases i
      · exact ch.mem_quad0.mpr (ch.W1_nodesB hv hP)
      · exact ch.mem_quad1.mpr (ch.S1_nodesB hv hP)
      · exact ch.mem_quad2.mpr (ch.W2_nodesB hv hP)
      · exact ch.mem_quad3.mpr (ch.S2_nodesB hv hP)
    hnodesP := fun i i' v hne' h h' => by
      refine (hq i).symm ▸ List.mem_map_of_mem ?_
      have hW21 : ∀ v ∈ ch.W1.ν, v ∉ ch.W2.ν := fun v h1 h2 => ch.W_ν_disj v h2 h1
      have hS21 : ∀ v ∈ ch.S1.ν, v ∉ ch.S2.ν := fun v h1 h2 => ch.S_ν_disj v h2 h1
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne'
      · exact ch.mem_quad0.mpr (LetterCrossSetup.Chords.W_cross ch.W1 h (ch.S1.node_of_piece h'))
      · exact ch.mem_quad0.mpr (ch.W1.mem_ν_of_two ch.W2 ch.W_ν_disj h h')
      · exact ch.mem_quad0.mpr (LetterCrossSetup.Chords.W_cross ch.W1 h (ch.S2.node_of_piece h'))
      · exact ch.mem_quad1.mpr (LetterCrossSetup.Chords.S_cross ch.S1 h (ch.W1.node_of_piece h'))
      · exact absurd rfl hne'
      · exact ch.mem_quad1.mpr (LetterCrossSetup.Chords.S_cross ch.S1 h (ch.W2.node_of_piece h'))
      · exact ch.mem_quad1.mpr (ch.S1.mem_ν_of_two ch.S2 ch.S_ν_disj h h')
      · exact ch.mem_quad2.mpr (ch.W2.mem_ν_of_two ch.W1 hW21 h h')
      · exact ch.mem_quad2.mpr (LetterCrossSetup.Chords.W_cross ch.W2 h (ch.S1.node_of_piece h'))
      · exact absurd rfl hne'
      · exact ch.mem_quad2.mpr (LetterCrossSetup.Chords.W_cross ch.W2 h (ch.S2.node_of_piece h'))
      · exact ch.mem_quad3.mpr (LetterCrossSetup.Chords.S_cross ch.S2 h (ch.W1.node_of_piece h'))
      · exact ch.mem_quad3.mpr (ch.S2.mem_ν_of_two ch.S1 hS21 h h')
      · exact ch.mem_quad3.mpr (LetterCrossSetup.Chords.S_cross ch.S2 h (ch.W2.node_of_piece h'))
      · exact absurd rfl hne'
    hOT := hOT
    hg_bdry := fun i => by
      fin_cases i
      · exact (ch.W1.piece.toMap.sameFace_faceStep_iterate _ _).symm
      · exact (ch.S1.piece.toMap.sameFace_faceStep_iterate _ _).symm
      · exact ((ch.W2.piece.toMap.sameFace_faceStep_iterate _ _).trans
          (ch.W2.piece.toMap.sameFace_t1 _)).symm
      · exact ((ch.S2.piece.toMap.sameFace_faceStep_iterate _ _).trans
          (ch.S2.piece.toMap.sameFace_t1 _)).symm
    hB_node := fun v => by rw [hnode, hall]
    hfs0 := h0, hfs1 := h1, hquad := hq }
  exact ⟨X, r0, r1, r2, r3, hr0, hr1, hr2, hr3, rfl, hfs_val, hv0, hv1, hv2, hv3,
    rfl, rfl, rfl, rfl⟩

/-! ## 3. Cell List Helper -/

/-- `letterCells` for `k = 4` is the concatenation of the four piece cell lists. -/
theorem letterCells_fin4 (cs : Fin 4 → List Cell) :
    letterCells cs = cs 0 ++ cs 1 ++ cs 2 ++ cs 3 := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hmap : ∀ i : Fin 4,
      ((List.range (cs i).length).map fun j => (cs i).getD j letterNoCell) = cs i := fun i => by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ hj2
  simp only [letterCells, letterCellPairs, h4, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_map, Function.comp_def, hmap, List.append_assoc]


end

end MinorDecomp
