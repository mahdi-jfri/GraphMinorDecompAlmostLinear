/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHostCert
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Nest.Lemma107LetterPiece
import MinorDecomp.Nest.Lemma107LetterPieceLift
import MinorDecomp.Nest.Lemma107LetterRingSep
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a letter band, from the program's map: the chords and the near side

The programs of the crosscap and of the handle read their chords and cut their sphere in the same
way. This file gives these steps once, for both kinds.

1. *The chords.* A chord of the program (`LetterCrossChordDet`) is a chord of the proof when it has
   the same flags, nodes and ends (`LetterCrossChordDet.Matches`). Then the program reads the
   ends of the proof (`lhStart_of_matches`, `lhEnd_of_matches`).
2. *The flag at which a far side is pasted* (`lhcRot`, `lhcRot_eq`): the program steps along the
   sealing face of its cut, and so does the proof.
3. *The near side.* The program cuts the sphere `sph` itself along its top trace (`peelN`). The
   proof cuts the sphere moved along an isomorphism `e`. The nodes of the two cuts agree
   (`nearOrig_isNode_iff`). The face of the cut at the outside face is simple and reads the labels
   of the outside face (`nearOrig_out`). The flag at which the program pastes the near side
   (`nearFlag`) reads the opening face of the skeleton (`exists_nearFlag`). The other lemmas move
   sides, faces and cells between the two spheres.
-/

namespace MinorDecomp.LetterHostCert

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-! ## 1. The chords -/

/-- A chord of the program is the chord `W` of the proof: the same flags, nodes and ends. -/
def _root_.MinorDecomp.LetterCrossChordDet.Matches (pc : LetterCrossChordDet) {M : NodeMap}
    {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω) : Prop :=
  pc.Φ = W.Φ.map Fin.val ∧ pc.nds = W.nds ∧ pc.i1 = W.i₁ ∧ pc.i2 = W.i₂

theorem lhStart_of_matches {pc : LetterCrossChordDet} {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {W : LetterChord M f Ω} (h : pc.Matches W) : lhStart pc = W.startLab := by
  unfold lhStart LetterChord.startLab
  rw [h.2.1, List.getD_eq_getElem _ _ (by have := W.hlen; wr_omega), W.hfirst]

theorem lhEnd_of_matches {pc : LetterCrossChordDet} {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {W : LetterChord M f Ω} (h : pc.Matches W) : lhEnd pc = W.endLab := by
  unfold lhEnd LetterChord.endLab
  rw [h.2.1, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, W.hlen,
    show W.Φ.length + 1 - 1 = W.Φ.length by wr_omega, List.getElem?_eq_getElem (by rw [W.hlen]; wr_omega),
    Option.getD_some, W.hlast]

/-- The triple of a chord that the program reads. -/
theorem chd_of_matches {pc : LetterCrossChordDet} {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {W : LetterChord M f Ω} (h : pc.Matches W) :
    (pc.i1, pc.i2, pc.Φ) = (W.i₁, W.i₂, W.Φ.map Fin.val) := by
  rw [h.1, h.2.2.1, h.2.2.2]

/-! ## 2. The flag at which a far side is pasted -/

/-- The flag `k` steps along the sealing face of a cut of the program (the flags `xA`, `xR` of
`letterCrossHostDet` and the local `rot` of `letterHandleHostDet`). -/
def lhcRot (pl : NodeMap × List ℕ × List ℕ × ℕ) (k : ℕ) : ℕ :=
  if h : pl.2.2.2 < pl.1.F then (pl.1.faceStep^[k] ⟨pl.2.2.2, h⟩).1 else 0

/-- The flag `k` steps along the sealing face of a cut, read in the program's numbering. -/
theorem lhcRot_eq {Fm : NodeMap} {pl : NodeMap × List ℕ × List ℕ × ℕ} (ψ : NodeMapIso Fm pl.1)
    {z : Fin Fm.F} (hz : (ψ.e z).1 = pl.2.2.2) (k : ℕ) :
    lhcRot pl k = (ψ.e (Fm.faceStep^[k] z)).1 := by
  have h : pl.2.2.2 < pl.1.F := hz ▸ (ψ.e z).2
  unfold lhcRot
  rw [dite_eq_left h, ← ψ.map_faceStep_iter,
    show (⟨pl.2.2.2, h⟩ : Fin pl.1.F) = ψ.e z from Fin.ext hz.symm]

/-! ## 3. The near side -/

variable {G : Graph} {n : ℕ}

variable (sph : BandSphere G n)

/-- The cut of the sphere of the program along its top trace, toward its outside face. -/
noncomputable abbrev peelN : NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet sph.M (sph.Γ (BandSphere.top n)) sph.fOut

/-- The flag at which the program pastes the near side: on the face of the cut at the outside
face, the flag that starts at the node `a` and goes on to the node `b`. -/
noncomputable def nearFlag (a b : ℕ) : ℕ :=
  if h : (peelN sph).2.2.1.getD sph.fOut.1 0 < (peelN sph).1.F then
    lcAlignFlag (peelN sph).1 ⟨_, h⟩ a b else 0

/-- The cut of the sphere `sph` along its top trace, toward its outside face, as the proof cuts it
(`NodeMap.splitSide`). -/
noncomputable abbrev nearOrig : NodeMap :=
  sph.M.splitSide sph.valid sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut

/-- The program reads the labels of the top trace as `sph.topList`. -/
theorem topNodes_eq :
    (lcFlagsFin sph.M ((sph.Γ (BandSphere.top n)).map Fin.val)).map (fun z => sph.M.labN z.1 - 1) =
      sph.topList := by
  rw [LetterKind.lcFlagsFin_map_val]
  unfold BandSphere.topList
  refine List.map_congr_left fun z _ => ?_
  rw [NodeMap.labN_val]
  cases sph.M.lab z <;> rfl

/-- The sealing face of the cut of `sph` reads the top list. -/
theorem nearOrig_bdry_app :
    (nearOrig sph).AppearsAround (sph.M.toMap.splitBdryFlag sph.valid.1 sph.sphere
      (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut) sph.topList := by
  refine NodeMap.splitSide_appearsAround_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
    sph.topList (by simp [BandSphere.topList]) fun i => ?_
  obtain ⟨v, _, hlv⟩ := sph.lab_of_trace (List.getElem_mem i.2)
  simp only [BandSphere.topList, List.getElem_map, Fin.getElem_fin, hlv, Option.getD_some]

variable {sph} {A : NodeMap}

/-- The cut of `sph` and the cut of the moved sphere have the same nodes, since `e` keeps the
labels, the sides of the top trace and the flags on it. -/
theorem nearOrig_isNode_iff (e : NodeMapIso sph.M A) (v : ℕ) :
    (nearOrig sph).IsNode v ↔ (nearOrig (sph.transportIso e)).IsNode v := by
  rw [NodeMap.splitSide_isNode_iff, NodeMap.splitSide_isNode_iff]
  constructor
  · rintro ⟨z, hz, hl⟩
    refine ⟨e.e z, ?_, (e.map_lab z).trans hl⟩
    rcases hz with h | h
    · exact Or.inl ((e.sameFaceSide_iff _ z sph.fOut).mpr h)
    · exact Or.inr ((e.onCycle_iff _ z).mpr h)
  · rintro ⟨z, hz, hl⟩
    obtain ⟨z, rfl⟩ := e.e.surjective z
    refine ⟨z, ?_, (e.map_lab z).symm.trans hl⟩
    rcases hz with h | h
    · exact Or.inl ((e.sameFaceSide_iff _ z sph.fOut).mp h)
    · exact Or.inr ((e.onCycle_iff _ z).mp h)

/-- A flag of the moved sphere on the outside of its top trace comes from a flag of `sph` on the
outside of its top trace. -/
theorem near_side_symm {e : NodeMapIso sph.M A} {f : Fin A.F}
    (h : onChosenSide A.toMap ((sph.Γ (BandSphere.top n)).map e.e) (e.e sph.fOut) f) :
    onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (e.e.symm f) :=
  (e.sameFaceSide_iff _ _ _).mp (by rw [Equiv.apply_symm_apply]; exact h)

theorem near_ne_symm {e : NodeMapIso sph.M A} {f : Fin A.F} (h : ¬ A.SameFace (e.e sph.fOut) f) :
    ¬ sph.M.SameFace sph.fOut (e.e.symm f) := fun hsf =>
  h (by simpa using (e.sameFace_iff _ _).mpr hsf)

theorem near_sameFace_symm (e : NodeMapIso sph.M A) (f₁ f₂ : Fin A.F) :
    sph.M.SameFace (e.e.symm f₁) (e.e.symm f₂) ↔ A.SameFace f₁ f₂ := by
  rw [← e.sameFace_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The outside face of the moved sphere reads the labels of the outside face of `sph`. -/
theorem faceLabs_fOut_orig (e : NodeMapIso sph.M A) {L : List ℕ}
    (hL : ∃ r, (sph.transportIso e).M.faceLabs (sph.transportIso e).fOut = (L.rotate r).map some ∨
      (sph.transportIso e).M.faceLabs (sph.transportIso e).fOut = (L.rotate r).reverse.map some) :
    ∃ r, sph.M.faceLabs sph.fOut = (L.rotate r).map some ∨
      sph.M.faceLabs sph.fOut = (L.rotate r).reverse.map some := by
  obtain ⟨r, h⟩ := hL
  exact ⟨r, by rw [← e.faceLabs_eq sph.fOut]; exact h⟩

/-- A list that a simple face reads, in one of two directions, has no repeated entry. -/
theorem nodup_of_fOut {L : List ℕ} (hS : sph.M.IsSimpleFace sph.fOut)
    (hL : ∃ r, sph.M.faceLabs sph.fOut = (L.rotate r).map some ∨
      sph.M.faceLabs sph.fOut = (L.rotate r).reverse.map some) : L.Nodup := by
  obtain ⟨r, hr | hr⟩ := hL
  · exact List.nodup_rotate.mp (letterFaceLabs_nodup sph.valid hS hr)
  · exact List.nodup_rotate.mp (List.nodup_reverse.mp (letterFaceLabs_nodup sph.valid hS hr))

/-- **The face of the near side at the outside face** (as in `exists_fOut_aligned`): it is simple
and reads the labels of the outside face of `sph`, when the outside face of `sph` is simple and
reads a list `L`. -/
theorem nearOrig_out {L : List ℕ} (hS : sph.M.IsSimpleFace sph.fOut)
    (hL : ∃ r, sph.M.faceLabs sph.fOut = (L.rotate r).map some ∨
      sph.M.faceLabs sph.fOut = (L.rotate r).reverse.map some) :
    (nearOrig sph).IsSimpleFace (sph.M.toMap.splitIn sph.valid.1 sph.sphere
        (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut
        (Or.inl (Relation.EqvGen.refl _))) ∧
    (nearOrig sph).faceLabs (sph.M.toMap.splitIn sph.valid.1 sph.sphere
        (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut
        (Or.inl (Relation.EqvGen.refl _))) = sph.M.faceLabs sph.fOut := by
  let e' := letterSplitLift sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
  have hOut_in : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut sph.fOut :=
    Relation.EqvGen.refl _
  have hf_eq : e'.f sph.fOut =
      sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl hOut_in) := by
    apply Map.splitOut_injective sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n))
    rw [Map.splitOut_splitIn]
    exact letterSplitIn_out sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut hOut_in
  -- every flag around the outside face carries a label, since the face reads `L`
  have hlab_all : ∀ m : ℕ, ∃ v, sph.M.lab (sph.M.faceStep^[m] sph.fOut) = some v := by
    intro m
    have hfl := sph.valid.1.faceLength_pos sph.fOut
    have hmem : sph.M.lab (sph.M.faceStep^[m % sph.M.faceLength sph.fOut] sph.fOut) ∈
        sph.M.faceLabs sph.fOut := by
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      unfold Map.faceFlags
      exact List.mem_ofFn.mpr ⟨⟨m % sph.M.faceLength sph.fOut, Nat.mod_lt _ hfl⟩, rfl⟩
    rw [sph.M.toMap.faceStep_iterate_mod_faceLength] at hmem
    obtain ⟨r, hr | hr⟩ := hL
    · rw [hr] at hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; exact ⟨v, hv.symm⟩
    · rw [hr] at hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; exact ⟨v, hv.symm⟩
  have hfOut_simple : (nearOrig sph).IsSimpleFace (e'.f sph.fOut) := by
    refine e'.isSimpleFace sph.valid
      (NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)))
      (not_not.mpr hOut_in) hS hlab_all ?_
    intro b hab hU hsf
    have hb_in : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut b :=
      (Map.onChosenSide_of_sameFace hab).mp hOut_in
    have hbdry := letterSplitLift_t2_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
      sph.fOut hb_in hU
    exact letterSplitLift_not_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
      hOut_in (hbdry.trans hsf.symm)
  rw [← hf_eq]
  exact ⟨hfOut_simple, e'.faceLabs_eq (not_not.mpr hOut_in)⟩

/-- **The flag at which the program pastes the near side.** Let the outside face of `sph` be
simple and read a list `L` in one of two directions, and let the opening face of the skeleton
read `T`, which is `L` backwards from some place. Then the flag `nearFlag sph` at the first two
entries of `T` reads `T`, and lies on the face of the cut at the outside face. -/
theorem exists_nearFlag {L T : List ℕ} (hS : sph.M.IsSimpleFace sph.fOut)
    (hL : ∃ r, sph.M.faceLabs sph.fOut = (L.rotate r).map some ∨
      sph.M.faceLabs sph.fOut = (L.rotate r).reverse.map some)
    (hT : ∃ s, T = L.reverse.rotate s) (h3 : 3 ≤ T.length)
    (ψ : NodeMapIso (nearOrig sph) (peelN sph).1)
    (hψ : (ψ.e (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
      (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl (Relation.EqvGen.refl _)))).1 =
        (peelN sph).2.2.1.getD sph.fOut.1 0) :
    ∃ x : Fin (peelN sph).1.F, x.1 = nearFlag sph (T.getD 0 0) (T.getD 1 0) ∧
      (peelN sph).1.SameFace (ψ.e (sph.M.toMap.splitIn sph.valid.1 sph.sphere
        (sph.Γ (BandSphere.top n)) (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut
        (Or.inl (Relation.EqvGen.refl _)))) x ∧
      (peelN sph).1.IsSimpleFace x ∧ (peelN sph).1.faceLabs x = T.map some := by
  obtain ⟨hSo, hLo⟩ := nearOrig_out hS hL
  have h3L : 3 ≤ L.length := by
    obtain ⟨s, rfl⟩ := hT
    simpa using h3
  generalize sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl (Relation.EqvGen.refl _)) = z0
    at hψ hSo hLo ⊢
  have hM : (peelN sph).1.IsValid :=
    ψ.isValid_of (NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)))
  have hz : (∃ r, (peelN sph).1.faceLabs (ψ.e z0) = (L.rotate r).map some) ∨
      ∃ r, (peelN sph).1.faceLabs (ψ.e z0) = ((L.rotate r).reverse).map some := by
    rw [ψ.faceLabs_eq z0, hLo]
    obtain ⟨r, hr | hr⟩ := hL
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨r, hr⟩
  obtain ⟨x, hx, hsf, hxS, hxL⟩ := lcAlignFlag_spec hM ((ψ.isSimpleFace_iff z0).mpr hSo)
    (nodup_of_fOut hS hL) h3L hz hT
  refine ⟨x, ?_, hsf, hxS, hxL⟩
  have h : (peelN sph).2.2.1.getD sph.fOut.1 0 < (peelN sph).1.F := hψ ▸ (ψ.e z0).2
  rw [hx]
  unfold nearFlag
  rw [dite_eq_left h, show (⟨_, h⟩ : Fin (peelN sph).1.F) = ψ.e z0 from Fin.ext hψ.symm]

/-- A cell of `sph` whose first face is on the outside of the top trace, read in the moved
sphere and moved back. -/
theorem near_cell_app {e : NodeMapIso sph.M A} {P : NodeMap} (ψ : NodeMapIso (nearOrig sph) P)
    (t : Fin sph.cells.length)
    (h : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut
      (e.e.symm (e.e (sph.refs t).faceA))) :
    P.AppearsAround (ψ.e (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
      (sph.Γ_cyc (BandSphere.top n)) sph.fOut (e.e.symm (e.e (sph.refs t).faceA)) (Or.inl h)))
      sph.cells[t].ports := by
  have h' : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA := by
    simpa using h
  rw [splitIn_congr (Equiv.symm_apply_apply _ _) _ (Or.inl h')]
  exact (ψ.appearsAround_iff _ _).mpr (NodeMap.splitSide_cell_appearsAround sph.valid sph.sphere
    (sph.Γ_cyc (BandSphere.top n)) (sph.refs t) (sph.cell_ord _ (List.getElem_mem t.2))
    (sph.cell_nd _ (List.getElem_mem t.2)).1 h')

end

end MinorDecomp.LetterHostCert
