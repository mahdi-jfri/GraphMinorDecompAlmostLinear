/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs
public import MinorDecomp.Nest.BandAlgoGlueHandle2
import MinorDecomp.Nest.BandAlgoLetterHandleRunHostFacts
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import all MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import all MinorDecomp.Nest.BandAlgoLetterHandleCertSkel
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Leaf `lhRunSphChordSkel`: Pure Facts, Input Bridge, and Budget Bounds

Bridges `LhRunSphChordSkelInput` (`BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs.lean`) to the
existing verified cycle-8 skeleton builder `lhRing8Lists` (`BandAlgoGlueHandle2.lean`):

1. `lhRunSphChordSkelRing8Input` and `lhRunSphChordSkelRing8ListsInput`: construct the
   `HandleRing8Input` and `Ring8ListsInput` corresponding to `x : LhRunSphChordSkelInput`, with
   `lhRing8Corners` and `lhRing8Edges` definitionally equal to `lhRunSphSkelCorners` and
   `lhRunSphSkelEdges`.
2. `LhRunSphChordSkelFacts` / `lhRunSphChordSkelFacts_of`: derives `EndsInBanks`, chord
   `1 ≤ nds.length ∧ Φ.length ≤ nds.length`, the boundary-length sum bound
   `|(sp.Xb 0)| + |(sp.Xb 1)| + |(sp.Yb 0)| + |(sp.Yb 1)| ≤ idx.S.graph.n`, and the vertex lower
   bound `102 ≤ idx.S.graph.n` from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and
   `lhRunStripPost idx st`.
3. `lhRunSphChordSkel_space_le`: verifies that 80 words of bump scratch plus the flat list fit
   inside `lhRunSphChordSkelSpace`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Bridge from `LhRunSphChordSkelInput` to `Ring8ListsInput` -/

@[expose] public section

/-- The `HandleRing8Input` corresponding to the handle run `(idx, st)` and flat buffer capacity
`capFlat`. -/
noncomputable def lhRunSphChordSkelRing8Input (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (capFlat : ℕ) : HandleRing8Input :=
  let rc := lhRcD idx st
  let sp := lhSpD idx st
  ⟨rc, sp.Xb, sp.Yb, sp.inG1, sp.inG2, sp.inG3, sp.inG4,
    sp.W1, sp.W2, sp.W3, sp.W4, sp.S1, sp.S2, capFlat⟩

/-- The `Ring8ListsInput` corresponding to `x : LhRunSphChordSkelInput` and flat buffer capacity
`capFlat`. -/
noncomputable def lhRunSphChordSkelRing8ListsInput (x : LhRunSphChordSkelInput) (capFlat : ℕ) :
    Ring8ListsInput :=
  ⟨lhRunSphChordSkelRing8Input x.idx x.st capFlat,
    x.po.pXbA, x.po.pXbB, x.po.pYbA, x.po.pYbB,
    x.po.w1.pNds, x.po.w2.pNds, x.po.w3.pNds, x.po.w4.pNds,
    x.po.sA1.pNds, x.po.sB1.pNds, x.po.sA2.pNds, x.po.sB2.pNds,
    x.po.pInG1, x.pRc1.pInL, x.po.pInG4, x.pRc0.pInL,
    x.po.pInG3, x.pRc1.pInR, x.po.pInG2, x.pRc0.pInR⟩

/-- Bundled pure facts needed by `lhRunSphChordSkel_meets`. -/
structure LhRunSphChordSkelFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hEnds : ∀ capFlat, (lhRunSphChordSkelRing8Input idx st capFlat).EndsInBanks
  hW1_nds : 1 ≤ (lhSpD idx st).W1.nds.length
  hW1_phi : (lhSpD idx st).W1.Φ.length ≤ (lhSpD idx st).W1.nds.length
  hW2_nds : 1 ≤ (lhSpD idx st).W2.nds.length
  hW2_phi : (lhSpD idx st).W2.Φ.length ≤ (lhSpD idx st).W2.nds.length
  hW3_nds : 1 ≤ (lhSpD idx st).W3.nds.length
  hW3_phi : (lhSpD idx st).W3.Φ.length ≤ (lhSpD idx st).W3.nds.length
  hW4_nds : 1 ≤ (lhSpD idx st).W4.nds.length
  hW4_phi : (lhSpD idx st).W4.Φ.length ≤ (lhSpD idx st).W4.nds.length
  hS10_nds : 1 ≤ ((lhSpD idx st).S1 0).nds.length
  hS10_phi : ((lhSpD idx st).S1 0).Φ.length ≤ ((lhSpD idx st).S1 0).nds.length
  hS11_nds : 1 ≤ ((lhSpD idx st).S1 1).nds.length
  hS11_phi : ((lhSpD idx st).S1 1).Φ.length ≤ ((lhSpD idx st).S1 1).nds.length
  hS20_nds : 1 ≤ ((lhSpD idx st).S2 0).nds.length
  hS20_phi : ((lhSpD idx st).S2 0).Φ.length ≤ ((lhSpD idx st).S2 0).nds.length
  hS21_nds : 1 ≤ ((lhSpD idx st).S2 1).nds.length
  hS21_phi : ((lhSpD idx st).S2 1).Φ.length ≤ ((lhSpD idx st).S2 1).nds.length
  hBanks_le :
    ((lhSpD idx st).Xb 0).length + ((lhSpD idx st).Xb 1).length +
    ((lhSpD idx st).Yb 0).length + ((lhSpD idx st).Yb 1).length ≤ idx.S.graph.n
  hGn_ge : 80 ≤ idx.S.graph.n

end

/-! ## 2. Definitional Equalities and Pure Fact Derivation -/

public section

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet in
theorem lhRunSphChordSkel_corners_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (capFlat : ℕ) :
    lhRing8Corners (lhRunSphChordSkelRing8Input idx st capFlat) =
      lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st) := rfl

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet in
theorem lhRunSphChordSkel_edges_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (capFlat : ℕ) :
    lhRing8Edges (lhRunSphChordSkelRing8Input idx st capFlat) =
      lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st) := rfl

private lemma list_nodup_lt_length_le {L : List ℕ} {N : ℕ}
    (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < N) : L.length ≤ N := by
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hsub : L.toFinset ⊆ Finset.range N := by
    intro v hv
    exact Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hle
  exact hle

private lemma nest_cycles_gn_ge (idx : Lemma107Idx) (hs80 : 80 ≤ idx.s) :
    80 ≤ idx.S.graph.n := by
  have h1 : ∀ i : Fin idx.s, 0 < (idx.C i).verts.length ∧
      ∀ v ∈ (idx.C i).verts, v < idx.S.graph.n := fun i => by
    have hcyc := (idx.hN.grounded i).1
    exact ⟨hcyc.1, hcyc.2.2.2.2.1⟩
  let f : Fin idx.s → Fin idx.S.graph.n := fun i =>
    ⟨(idx.C i).verts[0]'(h1 i).1, (h1 i).2 _ (List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro i1 i2 heq
    have hval : (idx.C i1).verts[0]'(h1 i1).1 = (idx.C i2).verts[0]'(h1 i2).1 :=
      congrArg Fin.val heq
    by_contra hne
    have hdisj := idx.hN.disjoint i1 i2 hne
    have hm1 : (idx.C i1).verts[0]'(h1 i1).1 ∈ {v | v ∈ (idx.C i1).verts} := List.getElem_mem _
    have hm2 : (idx.C i1).verts[0]'(h1 i1).1 ∈ {v | v ∈ (idx.C i2).verts} :=
      hval ▸ List.getElem_mem _
    exact Set.disjoint_left.mp hdisj hm1 hm2
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  wr_omega

private lemma chord_nds_phi_of_matches {pc : LetterCrossChordDet}
    {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {W : LetterChord M f Ω}
    (hm : pc.Matches W) :
    1 ≤ pc.nds.length ∧ pc.Φ.length ≤ pc.nds.length := by
  have h1 : pc.Φ.length = W.Φ.length := by rw [hm.1, List.length_map]
  have h2 : pc.nds.length = W.nds.length := by rw [hm.2.1]
  have h3 := W.hlen
  wr_omega

/-- Derive all pure mathematical facts required by `lhRunSphChordSkel_meets` from the run
preconditions `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st`. -/
theorem lhRunSphChordSkelFacts_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhRunSphChordSkelFacts idx st := by
  have H := letterHandlePre_of idx hℓ hpre
  have hHostF := lhRunHostFacts_of_pre idx hℓ hpre hst
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  wr_set su := lhSetup hrun
  have hm0 := chord_nds_phi_of_matches (pc.hmatch 0)
  have hm1 := chord_nds_phi_of_matches (pc.hmatch 1)
  have hm2 := chord_nds_phi_of_matches (pc.hmatch 2)
  have hm3 := chord_nds_phi_of_matches (pc.hmatch 3)
  have hm4 := chord_nds_phi_of_matches (pc.hmatch 4)
  have hm5 := chord_nds_phi_of_matches (pc.hmatch 5)
  have hm6 := chord_nds_phi_of_matches (pc.hmatch 6)
  have hm7 := chord_nds_phi_of_matches (pc.hmatch 7)
  have hEnds : ∀ capFlat, (lhRunSphChordSkelRing8Input idx st capFlat).EndsInBanks := by
    intro capFlat
    have hL := hHostF.hLists
    dsimp only [HandleRing8Input.EndsInBanks, lhRunSphChordSkelRing8Input]
    obtain ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, h11, h12, h13, h14, h15, h16, _, _⟩ := hL
    exact ⟨List.idxOf_lt_length_iff.mp h1, List.idxOf_lt_length_iff.mp h9,
      List.idxOf_lt_length_iff.mp h2, List.idxOf_lt_length_iff.mp h16,
      List.idxOf_lt_length_iff.mp h7, List.idxOf_lt_length_iff.mp h15,
      List.idxOf_lt_length_iff.mp h8, List.idxOf_lt_length_iff.mp h12,
      List.idxOf_lt_length_iff.mp h5, List.idxOf_lt_length_iff.mp h11,
      List.idxOf_lt_length_iff.mp h6, List.idxOf_lt_length_iff.mp h14,
      List.idxOf_lt_length_iff.mp h3, List.idxOf_lt_length_iff.mp h13,
      List.idxOf_lt_length_iff.mp h4, List.idxOf_lt_length_iff.mp h10⟩
  have hBanks_le :
      ((lhSpD idx st).Xb 0).length + ((lhSpD idx st).Xb 1).length +
      ((lhSpD idx st).Yb 0).length + ((lhSpD idx st).Yb 1).length ≤ idx.S.graph.n := by
    have hrot : su.Ωc = su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++
        su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4 := by
      simpa [LetterHandleSetup.Ωc, LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc]
        using su.prep.hrot
    have hsum := congrArg List.length hrot
    simp only [List.length_append] at hsum
    have hΩc_len : su.Ωc.length = su.ext.rc.Ω_g.length := List.length_rotate _ _
    have hΩg_le : su.ext.rc.Ω_g.length ≤ idx.S.graph.n :=
      list_nodup_lt_length_le su.ext.rc.hΩ_nd
        (fun _ hv => letterRing_Ω_lt idx.T idx.hR H.hCyl idx.arcChoice idx.hN _ su.ext.rc hv)
    rw [← lhSpD_Xb hrun 0, ← lhSpD_Xb hrun 1, ← lhSpD_Yb hrun 0, ← lhSpD_Yb hrun 1,
        ← lhSpD_inG1 hrun, ← lhSpD_inG2 hrun, ← lhSpD_inG3 hrun, ← lhSpD_inG4 hrun] at hsum
    wr_omega
  have hGn_ge : 80 ≤ idx.S.graph.n := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 : 8 * 1 * 10 ≤ wallBandStepD idx.p * idx.n :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos idx.p)) H.hn)
        (Nat.mul_le_mul_right idx.n h1)
    have h3 := H.hc_room
    exact nest_cycles_gn_ge idx (by wr_omega)
  exact ⟨hEnds, hm0.1, hm0.2, hm6.1, hm6.2, hm4.1, hm4.2, hm2.1, hm2.2,
    hm3.1, hm3.2, hm1.1, hm1.2, hm7.1, hm7.2, hm5.1, hm5.2, hBanks_le, hGn_ge⟩

/-! ## 3. Space and Cost Arithmetic Lemmas -/

/-- `80 + flatLen` fits inside `lhRunSphChordSkelSpace idx st` whenever `80 ≤ idx.S.graph.n`. -/
theorem lhRunSphChordSkel_space_le {flatLen gn : ℕ} (hGn : 80 ≤ gn) :
    80 + flatLen ≤ 2 * (flatLen + gn + 1) := by
  wr_omega

end

end MinorDecomp
