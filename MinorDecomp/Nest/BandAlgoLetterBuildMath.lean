module

public import MinorDecomp.Nest.Lemma107LetterGivenCross
public import MinorDecomp.Nest.Lemma107LetterGivenHandle
public import MinorDecomp.Nest.BandAlgoCropMath
public import MinorDecomp.Surface.PasteWords
public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Wall.Lemma131PeelMath
import all MinorDecomp.Maps.PasteFace
import all MinorDecomp.Surface.PasteWords
import all MinorDecomp.Wall.Lemma131PeelMath
import all MinorDecomp.Nest.CycleSplit
import all MinorDecomp.Nest.Lemma107Full
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Math and Item 1 Bridge for the letter build (`BandAlgoLetterBuildMath`)

Provides the pure deterministic constructions and isomorphism bridges for the letter build of Lemma
10.7 (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026)):

1. **Simple-face paste functoriality & concrete renumbering (`pasteSimpleFace_iso_congr`,
   `pasteN_iso`):** proves that `NodeMap.pasteN` (whose encoding is
   `NodeMap.pasteWords`, emitted verbatim by `pcEmitMap`) is `NodeMapIso` to
   `NodeMap.pasteSimpleFace`, and functorial under `NodeMapIso` on both arguments.
2. **Concrete cycle-side peeling isomorphism (`peelMapDetIso`):** proves
   `NodeMapIso (concretePeelMap M C' kept) (M.splitSide ...)`, bridging `Wall.peelMapSide`
   directly to the mathematical `splitSide` used in the prism pieces and host splits.
3. **In-place host hole fill (`letterFillHostDet`, `letterHostFillDet_spec`):** for a letter
   (`m = 0`, `Z₂ = ∅`, one opening `o₀`), updates `H.host.cells[H.hole]` in place with
   `(V_hole, E_hole)` and sets `center := H.hole.1`, certifying `d.HostFill 0 ∅ (fun _ => some o₀)`
   without adding a free zero-terminal face.
4. **Item 1 → `IsLemma107Answer` bridge (`letterBuildOut_isLemma107Answer`):** connects any
   `BandSphereData` built by Item 1 (`letterCrossData_of_given` or `letterHandleData_of_given`),
   our concrete `letterFillHostDet`, and a child cylinder `ch : d.ChildOf ... o₀` (compacted by
   P1's `compactSocietyDet`) to
   `IsLemma107Answer wallBandStepD idx (lemma107Words Zl B_det vEmb eEmb cyl')`.
-/

namespace MinorDecomp

public section

/-! ## 1. Functoriality of `NodeMap.pasteSimpleFace` and `NodeMap.pasteN` -/

private theorem iso_sameFace_faceBij {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂')
    (u : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    e₂.e (Map.faceBij h1 h2 x₁ x₂ hL u).1 =
      (Map.faceBij h1' h2' x₁' x₂' hL' ⟨e₁.e u.1,
        hx₁ ▸ e₁.toMapIso.sameFace_iff.mp u.2⟩).1 := by
  obtain ⟨⟨i, b⟩, hib⟩ := (Map.faceFlagsEquiv h1 x₁).surjective u
  rw [← hib]
  have hlen1 : M₁'.faceLength x₁' = M₁.faceLength x₁ := hx₁ ▸ e₁.faceLength_eq x₁
  cases b with
  | false =>
    have hv : (Map.faceFlagsEquiv h1 x₁ (i, false)).1 = M₁.faceStep^[i.1] x₁ := rfl
    have hLval := Map.faceBij_apply_false h1 h2 x₁ x₂ hL i
    have hlhs : (Map.faceBij h1 h2 x₁ x₂ hL (Map.faceFlagsEquiv h1 x₁ (i, false))).1 =
        M₂.faceStep^[i.1] x₂ := by
      have : Map.faceFlagsEquiv h1 x₁ (i, false) =
          ⟨M₁.faceStep^[i.1] x₁, M₁.sameFace_faceStep_iterate x₁ i.1⟩ := Subtype.ext hv
      rw [this]; exact hLval
    rw [hlhs, ← e₂.map_faceStep_iter, hx₂]
    have hRval := Map.faceBij_apply_false h1' h2' x₁' x₂' hL' ⟨i.1, by rw [hlen1]; exact i.2⟩
    have harg : (⟨e₁.e (Map.faceFlagsEquiv h1 x₁ (i, false)).1,
        hx₁ ▸ e₁.toMapIso.sameFace_iff.mp (Map.faceFlagsEquiv h1 x₁ (i, false)).2⟩ :
        { z : Fin M₁'.F // M₁'.SameFace x₁' z }) =
        ⟨M₁'.faceStep^[i.1] x₁', M₁'.sameFace_faceStep_iterate x₁' i.1⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hv, ← e₁.map_faceStep_iter, hx₁]
    rw [harg, hRval]
  | true =>
    have hv : (Map.faceFlagsEquiv h1 x₁ (i, true)).1 = M₁.t0 (M₁.faceStep^[i.1] x₁) := rfl
    have hLval := Map.faceBij_apply_true h1 h2 x₁ x₂ hL i
    have hlhs : (Map.faceBij h1 h2 x₁ x₂ hL (Map.faceFlagsEquiv h1 x₁ (i, true))).1 =
        M₂.t0 (M₂.faceStep^[i.1] x₂) := by
      have : Map.faceFlagsEquiv h1 x₁ (i, true) =
          ⟨M₁.t0 (M₁.faceStep^[i.1] x₁),
            (M₁.sameFace_faceStep_iterate x₁ i.1).trans (M₁.sameFace_t0 _)⟩ := Subtype.ext hv
      rw [this]; exact hLval
    rw [hlhs, ← e₂.map_t0, ← e₂.map_faceStep_iter, hx₂]
    have hRval := Map.faceBij_apply_true h1' h2' x₁' x₂' hL' ⟨i.1, by rw [hlen1]; exact i.2⟩
    have harg : (⟨e₁.e (Map.faceFlagsEquiv h1 x₁ (i, true)).1,
        hx₁ ▸ e₁.toMapIso.sameFace_iff.mp (Map.faceFlagsEquiv h1 x₁ (i, true)).2⟩ :
        { z : Fin M₁'.F // M₁'.SameFace x₁' z }) =
        ⟨M₁'.t0 (M₁'.faceStep^[i.1] x₁'),
          (M₁'.sameFace_faceStep_iterate x₁' i.1).trans (M₁'.sameFace_t0 _)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hv, ← e₁.map_t0, ← e₁.map_faceStep_iter, hx₁]
    rw [harg, hRval]

private theorem iso_sameFace_faceBij_symm {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂')
    (v : { z : Fin M₂.F // M₂.SameFace x₂ z }) :
    e₁.e ((Map.faceBij h1 h2 x₁ x₂ hL).symm v).1 =
      ((Map.faceBij h1' h2' x₁' x₂' hL').symm ⟨e₂.e v.1,
        hx₂ ▸ e₂.toMapIso.sameFace_iff.mp v.2⟩).1 := by
  let u := (Map.faceBij h1 h2 x₁ x₂ hL).symm v
  have hu : Map.faceBij h1 h2 x₁ x₂ hL u = v := (Map.faceBij h1 h2 x₁ x₂ hL).apply_symm_apply v
  have hfwd := iso_sameFace_faceBij e₁ e₂ h1 h2 h1' h2' hx₁ hx₂ hL hL' u
  rw [hu] at hfwd
  have hsub : Map.faceBij h1' h2' x₁' x₂' hL' ⟨e₁.e u.1, hx₁ ▸ e₁.toMapIso.sameFace_iff.mp u.2⟩ =
      ⟨e₂.e v.1, hx₂ ▸ e₂.toMapIso.sameFace_iff.mp v.2⟩ := Subtype.ext hfwd.symm
  have hsym := congrArg (fun p => ((Map.faceBij h1' h2' x₁' x₂' hL').symm p).1) hsub
  simp only [Equiv.symm_apply_apply] at hsym
  exact hsym

/-- **Functoriality of `NodeMap.pasteSimpleFace` under `NodeMapIso`.** Given isomorphisms
`e₁ : NodeMapIso M₁ M₁'` and `e₂ : NodeMapIso M₂ M₂'` mapping the pasted faces `x₁ ↦ x₁'` and
`x₂ ↦ x₂'`, produces a `NodeMapIso` between the two pasted maps. -/
noncomputable def pasteSimpleFace_iso_congr {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂')
    (hS₂ : M₂.IsSimpleFace x₂) (hS₂' : M₂'.IsSimpleFace x₂') :
    NodeMapIso (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂)
      (M₁'.pasteSimpleFace M₂' x₁' x₂' h1' h2' hL' hS₂') := by
  let sub1 : { z : Fin M₁.F // ¬ M₁.SameFace x₁ z } ≃ { z : Fin M₁'.F // ¬ M₁'.SameFace x₁' z } :=
    { toFun := fun p => ⟨e₁.e p.1, fun h => p.2 (e₁.toMapIso.sameFace_iff.mpr (hx₁.symm ▸ h))⟩
      invFun := fun p => ⟨e₁.e.symm p.1, fun h => p.2 (by
        have h' := e₁.toMapIso.sameFace_iff.mp h
        rw [hx₁, e₁.e.apply_symm_apply] at h'
        exact h')⟩
      left_inv := fun p => Subtype.ext (e₁.e.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (e₁.e.apply_symm_apply p.1) }
  let sub2 : { z : Fin M₂.F // ¬ M₂.SameFace x₂ z } ≃ { z : Fin M₂'.F // ¬ M₂'.SameFace x₂' z } :=
    { toFun := fun p => ⟨e₂.e p.1, fun h => p.2 (e₂.toMapIso.sameFace_iff.mpr (hx₂.symm ▸ h))⟩
      invFun := fun p => ⟨e₂.e.symm p.1, fun h => p.2 (by
        have h' := e₂.toMapIso.sameFace_iff.mp h
        rw [hx₂, e₂.e.apply_symm_apply] at h'
        exact h')⟩
      left_inv := fun p => Subtype.ext (e₂.e.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (e₂.e.apply_symm_apply p.1) }
  have hsub1 : ∀ p, (sub1 p).1 = e₁.e p.1 := fun _ => rfl
  have hsub2 : ∀ p, (sub2 p).1 = e₂.e p.1 := fun _ => rfl
  let eqP : Fin (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F ≃
      Fin (M₁'.pasteSimpleFace M₂' x₁' x₂' h1' h2' hL' hS₂').F :=
    (Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).trans
      ((Equiv.sumCongr sub1 sub2).trans (Map.pasteEquiv M₁'.toMap M₂'.toMap x₁' x₂').symm)
  exact {
    toMapIso := {
      equiv := eqP
      map_t0 := fun z => by
        simp only [eqP, Equiv.trans_apply, NodeMap.pasteSimpleFace, Map.pasteFace, Map.pasteT0,
          Equiv.apply_symm_apply]
        cases h : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
        | inl p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl]
          congr 1; apply congrArg Sum.inl; apply Subtype.ext; exact e₁.toMapIso.map_t0 p.1
        | inr p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr]
          congr 1; apply congrArg Sum.inr; apply Subtype.ext; exact e₂.toMapIso.map_t0 p.1
      map_t1 := fun z => by
        simp only [eqP, Equiv.trans_apply, NodeMap.pasteSimpleFace, Map.pasteFace, Map.pasteT1,
          Equiv.apply_symm_apply]
        cases h : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
        | inl p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl]
          congr 1; apply congrArg Sum.inl; apply Subtype.ext; exact e₁.toMapIso.map_t1 p.1
        | inr p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr]
          congr 1; apply congrArg Sum.inr; apply Subtype.ext; exact e₂.toMapIso.map_t1 p.1
      map_t2 := fun z => by
        classical
        simp only [eqP, Equiv.trans_apply, NodeMap.pasteSimpleFace, Map.pasteFace, Map.pasteT2,
          Equiv.apply_symm_apply]
        cases h : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
        | inl p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, hsub1]
          by_cases hm : M₁.SameFace x₁ (M₁.t2 p.1)
          · have hm' : M₁'.SameFace x₁' (M₁'.t2 (e₁.e p.1)) := by
              rw [← hx₁, e₁.map_t2]; exact e₁.toMapIso.sameFace_iff.mp hm
            rw [dite_eq_left hm, dite_eq_left hm']
            simp only [Sum.map_inr]
            congr 1; apply congrArg Sum.inr; apply Subtype.ext
            rw [hsub2, ← e₂.map_t2]
            have hfb := iso_sameFace_faceBij e₁ e₂ h1 h2 h1' h2' hx₁ hx₂ hL hL' ⟨M₁.t2 p.1, hm⟩
            rw [hfb]
            congr 1; apply congrArg Subtype.val; congr 1; apply Subtype.ext; exact e₁.toMapIso.map_t2 p.1
          · have hm' : ¬ M₁'.SameFace x₁' (M₁'.t2 (e₁.e p.1)) := fun h' => hm (by
              rw [← hx₁, e₁.map_t2] at h'; exact e₁.toMapIso.sameFace_iff.mpr h')
            rw [dite_eq_right hm, dite_eq_right hm']
            simp only [Sum.map_inl]
            congr 1; apply congrArg Sum.inl; apply Subtype.ext; rw [hsub1]; exact e₁.toMapIso.map_t2 p.1
        | inr p =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr, hsub2]
          by_cases hm : M₂.SameFace x₂ (M₂.t2 p.1)
          · have hm' : M₂'.SameFace x₂' (M₂'.t2 (e₂.e p.1)) := by
              rw [← hx₂, e₂.map_t2]; exact e₂.toMapIso.sameFace_iff.mp hm
            rw [dite_eq_left hm, dite_eq_left hm']
            let v := (Map.faceBij h1 h2 x₁ x₂ hL).symm ⟨M₂.t2 p.1, hm⟩
            let v' := (Map.faceBij h1' h2' x₁' x₂' hL').symm ⟨M₂'.t2 (e₂.e p.1), hm'⟩
            have hv_eq : e₁.e v.1 = v'.1 := by
              have hsym := iso_sameFace_faceBij_symm e₁ e₂ h1 h2 h1' h2' hx₁ hx₂ hL hL' ⟨M₂.t2 p.1, hm⟩
              rw [hsym]
              congr 2; apply Subtype.ext; exact e₂.toMapIso.map_t2 p.1
            by_cases hm2 : M₁.SameFace x₁ (M₁.t2 v.1)
            · have hm2' : M₁'.SameFace x₁' (M₁'.t2 v'.1) := by
                rw [← hv_eq, e₁.map_t2, ← hx₁]; exact e₁.toMapIso.sameFace_iff.mp hm2
              rw [dite_eq_left hm2, dite_eq_left hm2']
              simp only [Sum.map_inr]
              congr 1; apply congrArg Sum.inr; apply Subtype.ext
              rw [hsub2, ← e₂.map_t2]
              have hfb := iso_sameFace_faceBij e₁ e₂ h1 h2 h1' h2' hx₁ hx₂ hL hL' ⟨M₁.t2 v.1, hm2⟩
              rw [hfb]
              congr 1; apply congrArg Subtype.val; congr 1; apply Subtype.ext
              exact (e₁.toMapIso.map_t2 v.1).trans (congrArg M₁'.t2 hv_eq)
            · have hm2' : ¬ M₁'.SameFace x₁' (M₁'.t2 v'.1) := fun h' => hm2 (by
                rw [← hv_eq, e₁.map_t2, ← hx₁] at h'; exact e₁.toMapIso.sameFace_iff.mpr h')
              rw [dite_eq_right hm2, dite_eq_right hm2']
              simp only [Sum.map_inl]
              congr 1; apply congrArg Sum.inl; apply Subtype.ext
              rw [hsub1]; exact (e₁.toMapIso.map_t2 v.1).trans (congrArg M₁'.t2 hv_eq)
          · have hm' : ¬ M₂'.SameFace x₂' (M₂'.t2 (e₂.e p.1)) := fun h' => hm (by
              rw [← hx₂, e₂.map_t2] at h'; exact e₂.toMapIso.sameFace_iff.mpr h')
            rw [dite_eq_right hm, dite_eq_right hm']
            simp only [Sum.map_inr]
            congr 1; apply congrArg Sum.inr; apply Subtype.ext; rw [hsub2]; exact e₂.toMapIso.map_t2 p.1 }
    map_lab := fun z => by
      simp only [eqP, Equiv.trans_apply, NodeMap.pasteSimpleFace, Equiv.apply_symm_apply]
      cases h : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
      | inl p =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, hsub1]
        exact e₁.map_lab p.1
      | inr p =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, hsub2]
        exact e₂.map_lab p.1 }

theorem pasteSimpleFace_iso_congr_inL {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂')
    (hS₂ : M₂.IsSimpleFace x₂) (hS₂' : M₂'.IsSimpleFace x₂')
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (pasteSimpleFace_iso_congr e₁ e₂ hx₁ hx₂ h1 h2 h1' h2' hL hL' hS₂ hS₂').e
      (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz) =
    Map.pasteInL M₁'.toMap M₂'.toMap x₁' x₂' h1' h2' hL' hS₂' (e₁.e z)
      (fun h => hz (e₁.toMapIso.sameFace_iff.mpr (hx₁.symm ▸ h))) := by
  simp [pasteSimpleFace_iso_congr, Map.pasteInL_eq, NodeMapIso.e]

theorem pasteSimpleFace_iso_congr_inR {M₁ M₂ M₁' M₂' : NodeMap}
    (e₁ : NodeMapIso M₁ M₁') (e₂ : NodeMapIso M₂ M₂')
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} {x₁' : Fin M₁'.F} {x₂' : Fin M₂'.F}
    (hx₁ : e₁.e x₁ = x₁') (hx₂ : e₂.e x₂ = x₂')
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (h1' : M₁'.IsClosed) (h2' : M₂'.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hL' : M₁'.faceLength x₁' = M₂'.faceLength x₂')
    (hS₂ : M₂.IsSimpleFace x₂) (hS₂' : M₂'.IsSimpleFace x₂')
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    (pasteSimpleFace_iso_congr e₁ e₂ hx₁ hx₂ h1 h2 h1' h2' hL hL' hS₂ hS₂').e
      (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz) =
    Map.pasteInR M₁'.toMap M₂'.toMap x₁' x₂' h1' h2' hL' hS₂' (e₂.e z)
      (fun h => hz (e₂.toMapIso.sameFace_iff.mpr (hx₂.symm ▸ h))) := by
  simp [pasteSimpleFace_iso_congr, Map.pasteInR_eq, NodeMapIso.e]

/-- `NodeMap.pasteSimpleFace` is isomorphic via `NodeMapIso` to its increasing-order concrete
renumbering `NodeMap.pasteN`. -/
noncomputable def pasteN_iso (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    NodeMapIso (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂)
      (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂) := by
  unfold NodeMap.pasteN
  exact NodeMapIso.ofRenumber (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂)
    (NodeMap.pasteRenum M₁ M₂ x₁ x₂)

theorem pasteN_iso_inL (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    ((pasteN_iso M₁ M₂ x₁ x₂ h1 h2 hL hS₂).e
      (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz)).1 =
    NodeMap.pasteInLN M₁ x₁ z.1 := by
  unfold pasteN_iso
  exact NodeMap.pasteRenum_inL h1 h2 hL hS₂ z hz

theorem pasteN_iso_inR (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    ((pasteN_iso M₁ M₂ x₁ x₂ h1 h2 hL hS₂).e
      (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z hz)).1 =
    NodeMap.pasteInRN M₁ M₂ x₁ x₂ z.1 := by
  unfold pasteN_iso
  exact NodeMap.pasteRenum_inR h1 h2 hL hS₂ z hz

/-! ## 2. Concrete cycle-side peeling isomorphism (`peelMapDetIso`) -/

/-- The concrete peeled map `concretePeelMap M C' kept` emitted by `Wall.peelMapSide` is
`NodeMapIso` to `M.splitSide hM hχ C hC f_side`, mapping each kept flag `x` to `splitIn kept[x]`. -/
noncomputable def peelMapDetIso {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    NodeMapIso (concretePeelMap M C' kept) (M.splitSide hM hχ C hC f_side) := by
  classical
  intro C' kept
  have hC'_len : C'.length = C.length := M.toMap.alignCycleToSide_length C f_side
  have hC'_cyc : M.toMap.IsCycle C' := M.toMap.alignCycleToSide_isCycle hM.1 hC f_side
  have hC'_get : ∀ i : Fin C.length, C'[i.1]'(by rw [hC'_len]; exact i.2) = normCycleFlag M.toMap C f_side i := by
    intro i
    simp only [C', Map.alignCycleToSide, normCycleFlag, List.getElem_map, onChosenSide]
    by_cases h1 : M.SameFaceSide C f_side C[i.1]
    · have h1' : M.SameFaceSide C C[i.1] f_side := h1.symm
      simp [h1, h1']
    · have h1' : ¬ M.SameFaceSide C C[i.1] f_side := fun h => h1 h.symm
      simp [h1, h1']
  obtain ⟨hkept_nd, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  have hkept_iff : ∀ z : Fin M.F, z ∈ kept ↔ onChosenSide M.toMap C f_side z ∨ M.OnCycle C z := by
    intro z
    rw [hkept_mem0 z]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · by_cases hs : M.SameFaceSide C f_side z
        · exact Or.inl hs.symm
        · right
          by_contra hnot
          have hstep : M.SameFaceSide C (M.t2 z) z :=
            Relation.EqvGen.rel _ _ (Or.inr ⟨(hM.1.t2_t2 z).symm, fun hon =>
              hnot (by rcases hon with ⟨c, hc, hse⟩; exact ⟨c, hc, hse.trans (M.sameEdge_t2 z).symm⟩)⟩)
          exact hs (Relation.EqvGen.trans _ (M.t2 z) _ h hstep)
    · rintro (h | hon)
      · exact Or.inl h.symm
      · by_cases hs : onChosenSide M.toMap C f_side z
        · exact Or.inl hs.symm
        · obtain ⟨i, hi, _⟩ := mirror_classify (side := f_side) hM.1 hχ hC hs hon
          right
          rcases hi with rfl | rfl
          · rw [hM.1.t2_t2]
            exact (normCycleFlag_inSide (side := f_side) hM.1 hχ hC i).symm
          · rw [← (hM.1.2.2.2.1 _).1, hM.1.t2_t2]
            exact (onChosenSide_t0.mpr (normCycleFlag_inSide (side := f_side) hM.1 hχ hC i)).symm
  let eqP : Fin (concretePeelMap M C' kept).F ≃ Fin (M.splitSide hM hχ C hC f_side).F :=
    { toFun := fun x =>
        M.toMap.splitIn hM.1 hχ C hC f_side kept[x] ((hkept_iff _).mp (List.getElem_mem x.2))
      invFun := fun y =>
        ⟨kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side y),
          List.idxOf_lt_length_of_mem ((hkept_iff _).mpr (Map.splitOut_mem hM.1 hχ hC y))⟩
      left_inv := fun x => Fin.ext (by
        simp only [Map.splitOut_splitIn]
        exact List.Nodup.idxOf_getElem hkept_nd x.1 x.2)
      right_inv := fun y => by
        dsimp only
        have hget : kept[kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side y)]'(
            List.idxOf_lt_length_of_mem ((hkept_iff _).mpr (Map.splitOut_mem hM.1 hχ hC y))) =
            M.toMap.splitOut hM.1 hχ C hC f_side y := List.getElem_idxOf _
        have hsp := Map.splitIn_splitOut (side := f_side) hM.1 hχ hC y
        conv_rhs => rw [← hsp]
        congr 1 }
  have heq_out : ∀ x, M.toMap.splitOut hM.1 hχ C hC f_side (eqP x) = kept[x] := fun x =>
    Map.splitOut_splitIn hM.1 hχ hC kept[x] _
  have hkeep_t0 : ∀ x : Fin kept.length, M.t0 kept[x] ∈ kept := fun x => by
    rw [hkept_iff]
    rcases (hkept_iff kept[x]).mp (List.getElem_mem x.2) with h | h
    · exact Or.inl (onChosenSide_t0.mpr h)
    · exact Or.inr (onCycle_t0.mpr h)
  have hkeep_t2 : ∀ x : Fin kept.length, M.t2 kept[x] ∈ kept := fun x => by
    rw [hkept_mem0]
    rcases (hkept_mem0 kept[x]).mp (List.getElem_mem x.2) with h | h
    · exact Or.inr (by rwa [hM.1.t2_t2])
    · exact Or.inl h
  have hget_idx : ∀ (w : Fin M.F) (x : Fin kept.length) (hw : kept.idxOf w < kept.length),
      kept[(if hj : kept.idxOf w < kept.length then (⟨kept.idxOf w, hj⟩ : Fin kept.length) else x).1]'(by
        split_ifs; assumption) = w := fun w x hw => by
    simp [hw, List.getElem_idxOf]
  exact {
    toMapIso := {
      equiv := eqP
      map_t0 := fun x => by
        apply Map.splitOut_injective hM.1 hχ hC
        rw [heq_out]
        have hsp : M.toMap.splitOut hM.1 hχ C hC f_side ((M.toMap.splitSide hM.1 hχ C hC f_side).t0 (eqP x)) =
            M.t0 kept[x] := (Map.splitSide_t0_out hM.1 hχ hC (eqP x)).trans (congrArg M.t0 (heq_out x))
        refine Eq.trans ?_ hsp.symm
        exact hget_idx (M.t0 kept[x]) x (List.idxOf_lt_length_of_mem (hkeep_t0 x))
      map_t2 := fun x => by
        apply Map.splitOut_injective hM.1 hχ hC
        rw [heq_out]
        have hsp : M.toMap.splitOut hM.1 hχ C hC f_side ((M.toMap.splitSide hM.1 hχ C hC f_side).t2 (eqP x)) =
            M.t2 kept[x] := (Map.splitSide_t2_out hM.1 hχ hC (eqP x)).trans (congrArg M.t2 (heq_out x))
        refine Eq.trans ?_ hsp.symm
        exact hget_idx (M.t2 kept[x]) x (List.idxOf_lt_length_of_mem (hkeep_t2 x))
      map_t1 := fun x => by
        apply Map.splitOut_injective hM.1 hχ hC
        rw [heq_out]
        have ht1_spec := concretePeelT1Old_spec hM.1 hC'_cyc
        by_cases hs : onChosenSide M.toMap C f_side kept[x]
        · have hnot : ∀ c ∈ C', kept[x] ≠ M.t2 c ∧ kept[x] ≠ M.t0 (M.t2 c) := by
            intro c hc
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
            have hi : idx < C.length := hC'_len ▸ hidx
            rw [hC'_get ⟨idx, hi⟩]
            refine ⟨fun h => normCycleFlag_t2_not_inSide hM.1 hχ hC ⟨idx, hi⟩ (h ▸ hs),
              fun h => normCycleFlag_t2_not_inSide hM.1 hχ hC ⟨idx, hi⟩
                (onChosenSide_t0.mp (h ▸ hs))⟩
          have hval := ht1_spec.2.2 kept[x] hnot
          have hmem : concretePeelT1Old M.toMap C' kept[x] ∈ kept := by
            rw [hval, hkept_iff]; exact Or.inl (onChosenSide_t1.mpr hs)
          have hsp1 := Map.splitSide_t1_inSide hM.1 hχ hC (eqP x) (by rwa [heq_out])
          rw [heq_out] at hsp1
          refine Eq.trans ?_ hsp1.symm
          exact (hget_idx (concretePeelT1Old M.toMap C' kept[x]) x (List.idxOf_lt_length_of_mem hmem)).trans hval
        · have hon : M.OnCycle C kept[x] :=
            ((hkept_iff kept[x]).mp (List.getElem_mem x.2)).resolve_left hs
          obtain ⟨i, hi, _⟩ := mirror_classify (side := f_side) hM.1 hχ hC hs hon
          have hi' : i.1 < C'.length := hC'_len.symm ▸ i.2
          rcases hi with hkx | hkx
          · have hkx' : kept[x] = M.t2 C'[i.1] := hkx.trans (congrArg M.t2 (hC'_get i).symm)
            have hval := ht1_spec.2.1 ⟨i.1, hi'⟩
            rw [← hkx'] at hval
            have hj_idx : (i.1 + C'.length - 1) % C'.length =
                if i.1 = 0 then C.length - 1 else i.1 - 1 := by
              have := hC.1; have := i.2; rw [hC'_len]
              split_ifs with h0
              · rw [h0]; simp [Nat.mod_eq_of_lt (show C.length - 1 < C.length by wr_omega)]
              · rw [show i.1 + C.length - 1 = (i.1 - 1) + C.length by wr_omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
            have hC'j : C'[(i.1 + C'.length - 1) % C'.length]'(Nat.mod_lt _ hC'_cyc.1) =
                normCycleFlag M.toMap C f_side ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
                  have := hC.1; split_ifs <;> wr_omega⟩ := by
              have h1 := hC'_get ⟨if i.1 = 0 then C.length - 1 else i.1 - 1, by
                have := hC.1; split_ifs <;> wr_omega⟩
              rw [← h1]; congr 1
            have hval' : concretePeelT1Old M.toMap C' kept[x] =
                M.t0 (M.t2 (normCycleFlag M.toMap C f_side ⟨if i.1 = 0 then C.length - 1 else i.1 - 1,
                  by have := hC.1; split_ifs <;> wr_omega⟩)) := hval.trans (congrArg (M.t0 ∘ M.t2) hC'j)
            have hmem : concretePeelT1Old M.toMap C' kept[x] ∈ kept := by
              rw [hval', hkept_iff]
              exact Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle _)))
            have heq_in : eqP x = M.toMap.splitIn hM.1 hχ C hC f_side
                (M.t2 (normCycleFlag M.toMap C f_side i))
                (Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle i))) := by
              apply Map.splitOut_injective hM.1 hχ hC
              rw [heq_out, Map.splitOut_splitIn]; exact hkx
            have hsp1 := (congrArg (fun u => M.toMap.splitOut hM.1 hχ C hC f_side
              ((M.toMap.splitSide hM.1 hχ C hC f_side).t1 u)) heq_in).trans
              (Map.splitSide_t1_mirror_t2 hM.1 hχ hC i)
            refine Eq.trans ?_ hsp1.symm
            exact (hget_idx (concretePeelT1Old M.toMap C' kept[x]) x (List.idxOf_lt_length_of_mem hmem)).trans hval'
          · have hkx' : kept[x] = M.t0 (M.t2 C'[i.1]) :=
              hkx.trans (congrArg (M.t0 ∘ M.t2) (hC'_get i).symm)
            have hval := ht1_spec.1 ⟨i.1, hi'⟩
            rw [← hkx'] at hval
            have hC'j : C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hC'_cyc.1) =
                normCycleFlag M.toMap C f_side ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩ := by
              have h1 := hC'_get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩
              rw [← h1]; congr 1; simp [hC'_len]
            have hval' : concretePeelT1Old M.toMap C' kept[x] =
                M.t2 (normCycleFlag M.toMap C f_side ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hC.1⟩) :=
              hval.trans (congrArg M.t2 hC'j)
            have hmem : concretePeelT1Old M.toMap C' kept[x] ∈ kept := by
              rw [hval', hkept_iff]
              exact Or.inr (onCycle_t2.mpr (normCycleFlag_onCycle _))
            have heq_in : eqP x = M.toMap.splitIn hM.1 hχ C hC f_side
                (M.t0 (M.t2 (normCycleFlag M.toMap C f_side i)))
                (Or.inr (onCycle_t0.mpr (onCycle_t2.mpr (normCycleFlag_onCycle i)))) := by
              apply Map.splitOut_injective hM.1 hχ hC
              rw [heq_out, Map.splitOut_splitIn]; exact hkx
            have hsp1 := (congrArg (fun u => M.toMap.splitOut hM.1 hχ C hC f_side
              ((M.toMap.splitSide hM.1 hχ C hC f_side).t1 u)) heq_in).trans
              (Map.splitSide_t1_mirror_t0_t2 hM.1 hχ hC i)
            refine Eq.trans ?_ hsp1.symm
            exact (hget_idx (concretePeelT1Old M.toMap C' kept[x]) x (List.idxOf_lt_length_of_mem hmem)).trans hval' }
    map_lab := fun x => by
      change M.lab (M.toMap.splitOut hM.1 hχ C hC f_side (eqP x)) = M.lab kept[x]
      rw [heq_out] }

end

@[expose] public section

/-! ## 3. Deterministic in-place host hole fill (`letterFillHostDet`) -/

/-- Fill the vortex cell `holeIdx` of a letter host rendition `H` in place with `(V_hole, E_hole)`
and set `center := holeIdx`. No new map flags or faces are added (for a letter, `Vf = Ef = ∅`). -/
def letterFillHostDet (H : Rendition) (holeIdx : ℕ) (V_hole E_hole : List ℕ) : Rendition :=
  let c := H.cells.getD holeIdx ⟨[], [], [], 0⟩
  { map := H.map
    outer := H.outer
    cells := H.cells.set holeIdx ⟨c.ports, V_hole, E_hole, c.face⟩
    center := holeIdx }

theorem letterFillHostDet_cells_length (H : Rendition) (holeIdx : ℕ) (V_hole E_hole : List ℕ) :
    (letterFillHostDet H holeIdx V_hole E_hole).cells.length = H.cells.length := by
  simp [letterFillHostDet]

/-- For any letter `BandSphereData` `d` (with one opening `o₀`) and any lists `V_hole, E_hole`
matching `d.holeV 0 ∅ (fun _ => some o₀) o₀` and `d.holeE 0 ∅ (fun _ => some o₀) o₀`,
`letterFillHostDet d.host (d.hole o₀).1 V_hole E_hole` is a valid `d.HostFill 0 ∅ (fun _ => some o₀)`. -/
def letterHostFillDet_spec {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ} {ℓ : SurfaceLetter} {r : ℕ}
    {blk : Fin ((BandKind.letter ℓ).blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin (BandKind.letter ℓ).openings → ℕ}
    {gap : (o : Fin (BandKind.letter ℓ).openings) → Fin (nG o) → Fin K}
    (d : BandSphereData D p n T hR arcChoice hN P c (.letter ℓ) r blk L Gd gpairs nG gap)
    (V_hole E_hole : List ℕ)
    (hV_hole : ∀ v, v ∈ V_hole ↔ v ∈ d.holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hE_hole : ∀ e, e ∈ E_hole ↔ e ∈ d.holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) :
    d.HostFill 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) where
  B := letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 V_hole E_hole
  holes _ := ⟨(d.hole ⟨0, Nat.one_pos⟩).1, by simp [letterFillHostDet]⟩
  rend := by
    let o₀ : Fin (BandKind.letter ℓ).openings := ⟨0, Nat.one_pos⟩
    have ho : ∀ o : Fin (BandKind.letter ℓ).openings, o = o₀ := fun o =>
      Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
    let hIdx := (d.hole o₀).1
    have hIdx_lt : hIdx < d.host.cells.length := (d.hole o₀).2
    let B := letterFillHostDet d.host hIdx V_hole E_hole
    have hB_len : B.cells.length = d.host.cells.length := by simp [B, letterFillHostDet]
    let holes : Fin (BandKind.letter ℓ).openings → Fin B.cells.length :=
      fun _ => ⟨hIdx, hB_len.symm ▸ hIdx_lt⟩
    have hget_hole : B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt) =
        ⟨d.host.cells[d.hole o₀].ports, V_hole, E_hole, d.host.cells[d.hole o₀].face⟩ := by
      simp [B, letterFillHostDet, hIdx]
    have hget_ne : ∀ (i : Fin B.cells.length), i.1 ≠ hIdx →
        B.cells[i] = d.host.cells[i.1]'(hB_len ▸ i.2) := fun i hi => by
      show (d.host.cells.set hIdx _)[i.1]'i.2 = d.host.cells[i.1]'(hB_len ▸ i.2)
      exact List.getElem_set_ne (Ne.symm hi) i.2
    have hface_eq : ∀ (i : Fin B.cells.length), B.cells[i].face = (d.host.cells[i.1]'(hB_len ▸ i.2)).face := by
      intro i
      by_cases hi : i.1 = hIdx
      · have hbi : B.cells[i] = B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt) := by
          simp only [Fin.getElem_fin]; congr 1
        rw [hbi, hget_hole]; dsimp only
        have hce : d.host.cells[d.hole o₀] = d.host.cells[i.1]'(hB_len ▸ i.2) := by
          simp only [Fin.getElem_fin]; congr 1; exact hi.symm
        exact congrArg Cell.face hce
      · rw [hget_ne i hi]
    let V := {v | v < S.graph.n ∧ v ∉ d.Z ∪ ∅}
    let E := {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ d.Z ∪ ∅ ∧
      (S.graph.edge ⟨j, h⟩).2 ∉ d.Z ∪ ∅}
    let V₀ := bandHostV S.graph d.Z d.Vout d.sph
    let E₀ := bandHostE S.graph d.Z d.Eout d.sph
    let Vh := d.holeV 0 ∅ (fun _ => some o₀) o₀
    let Eh := d.holeE 0 ∅ (fun _ => some o₀) o₀
    have hm0 : (0 : ℕ) ≤ 3 * n := Nat.zero_le _
    have hA : d.IsAssign 0 ∅ (fun _ => some o₀) :=
      ⟨by simp, fun o _ _ => by rw [ho o], fun _ _ _ _ _ => rfl⟩
    have hcoreZ : ∀ x ∈ (d.sph o₀).coreV, x ∉ d.Z := fun x hx =>
      d.inside_not_Z ((d.sph o₀).coreV_sub_insideV hx)
    have hcoreN : ∀ x ∈ (d.sph o₀).coreV, x < S.graph.n := fun x hx =>
      (d.sph o₀).insideV_lt ((d.sph o₀).coreV_sub_insideV hx)
    have hholePorts : ∀ v, v ∈ d.host.cells[d.hole o₀].ports ↔ v ∈ (d.sph o₀).topList := by
      intro v
      rw [d.hole_ports o₀]
      split_ifs
      · exact List.mem_reverse
      · exact Iff.rfl
    have hVh_sub : ∀ v ∈ Vh, v ∈ V := by
      rintro v (⟨hC, _⟩ | ⟨hR', hz, _⟩)
      · exact ⟨hcoreN v hC, Finset.notMem_union.mpr ⟨hcoreZ v hC, Finset.notMem_empty v⟩⟩
      · obtain ⟨hn, hZ⟩ := d.regV_lt_Z hR'
        exact ⟨hn, Finset.notMem_union.mpr ⟨hZ, hz⟩⟩
    have hV₀_sub : ∀ v ∈ V₀, v ∈ V := fun v hv =>
      ⟨hv.1, Finset.notMem_union.mpr ⟨hv.2.1, Finset.notMem_empty v⟩⟩
    have hE₀_sub : ∀ e ∈ E₀, e ∈ E := fun e ⟨h, hz1, hz2, _, _⟩ =>
      ⟨h, Finset.notMem_union.mpr ⟨hz1, Finset.notMem_empty _⟩,
        Finset.notMem_union.mpr ⟨hz2, Finset.notMem_empty _⟩⟩
    have hVh_V₀ : ∀ v ∈ Vh, v ∈ V₀ → v ∈ d.host.cells[d.hole o₀].ports := by
      rintro v (⟨hC, _⟩ | ⟨hR', _, _⟩) hv0
      · exact (hholePorts v).mpr (hv0.2.2.2 o₀ hC)
      · exact (d.regV_not_host hm0 hR' hv0).elim
    have hports_Vh : ∀ v ∈ d.host.cells[d.hole o₀].ports, v ∈ Vh := fun v hv =>
      let ht := (hholePorts v).mp hv
      Or.inl ⟨d.topList_coreV ht, d.topList_not_regV hm0 ht⟩
    have hV_cov : ∀ v ∈ V, v ∈ V₀ ∨ v ∈ Vh := by
      intro v ⟨hn, hvZ⟩
      rw [Finset.mem_union, not_or] at hvZ
      by_cases hR' : v ∈ d.regV 0
      · exact Or.inr (Or.inr ⟨hR', hvZ.2, rfl⟩)
      · by_cases hcore : v ∈ (d.sph o₀).coreV ∧ v ∉ (d.sph o₀).topList
        · exact Or.inr (Or.inl ⟨hcore.1, hR'⟩)
        · left
          refine ⟨hn, hvZ.1, fun hV => hR' (Or.inl hV), fun o hC => ?_⟩
          rw [ho o] at hC ⊢
          by_contra ht
          exact hcore ⟨hC, ht⟩
    have hEh_spec : ∀ e ∈ Eh, ∃ h : e < S.graph.m, e ∈ E ∧
        (S.graph.edge ⟨e, h⟩).1 ∈ Vh ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vh := by
      rintro e (⟨hC, hR'⟩ | ⟨hR', h, hz1, hz2, _⟩)
      · obtain ⟨h, hc1, hc2⟩ := d.coreE_ends hC
        obtain ⟨ha1, hz1⟩ := d.core_end_hole hm0 hA hC hR' h (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨ha2, hz2⟩ := d.core_end_hole hm0 hA hC hR' h (Or.inr ⟨rfl, rfl⟩)
        refine ⟨h, ⟨h, Finset.notMem_union.mpr ⟨hcoreZ _ hc1, hz1⟩,
          Finset.notMem_union.mpr ⟨hcoreZ _ hc2, hz2⟩⟩, ha1, ha2⟩
      · obtain ⟨_, hr1, hr2⟩ := d.regE_ends hR'
        exact ⟨h, ⟨h, Finset.notMem_union.mpr ⟨(d.regV_lt_Z hr1).2, hz1⟩,
          Finset.notMem_union.mpr ⟨(d.regV_lt_Z hr2).2, hz2⟩⟩,
          Or.inr ⟨hr1, hz1, rfl⟩, Or.inr ⟨hr2, hz2, rfl⟩⟩
    have hEh_E₀ : ∀ e ∈ Eh, e ∉ E₀ := by
      rintro e (⟨hC, _⟩ | ⟨hR', _, _, _, _⟩) he0
      · exact he0.2.2.2.2 o₀ hC
      · exact d.regE_not_hostE hm0 hR' he0
    have hE_cov : ∀ e ∈ E, e ∈ E₀ ∨ e ∈ Eh := by
      intro e ⟨h, hz1, hz2⟩
      rw [Finset.mem_union, not_or] at hz1 hz2
      by_cases hR' : e ∈ d.regE 0
      · exact Or.inr (Or.inr ⟨hR', h, hz1.2, hz2.2, rfl⟩)
      · by_cases hcore : e ∈ (d.sph o₀).coreE
        · exact Or.inr (Or.inl ⟨hcore, hR'⟩)
        · exact Or.inl ⟨h, hz1.1, hz2.1, fun hE => hR' (Or.inl hE),
            fun o hc => by rw [ho o] at hc; exact absurd hc hcore⟩
    obtain ⟨hval, hnodeV, hout, hcellP, hcellO, hcellD, hcellE, hcovE, hcovV, hnp, hsh⟩ := d.host_rend
    refine ⟨hval, fun v hv => hV₀_sub v (hnodeV v hv), hout, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hci := hcellP _ (List.getElem_mem (hB_len ▸ hi))
      by_cases hih : i = hIdx
      · subst hih
        rw [hget_hole]
        exact ⟨hci.1, fun v hv => (hV_hole v).mpr (hports_Vh v hv),
          fun v hv => hVh_sub v ((hV_hole v).mp hv), hci.2.2.2⟩
      · rw [show B.cells[i]'hi = d.host.cells[i]'(hB_len ▸ hi) from hget_ne ⟨i, hi⟩ hih]
        exact ⟨hci.1, hci.2.1, fun v hv => hV₀_sub v (hci.2.2.1 v hv), hci.2.2.2⟩
    · intro c hc hcf hout'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hi_lt : i < d.host.cells.length := by simpa [B, letterFillHostDet] using hi
      have hfe := hface_eq ⟨i, hi⟩
      have hcf' : (d.host.cells[i]'hi_lt).face < d.host.map.F := hfe ▸ hcf
      have hflag : (⟨(B.cells[i]'hi).face, hcf⟩ : Fin d.host.map.F) = ⟨_, hcf'⟩ := Fin.ext hfe
      change ¬ d.host.map.SameFace ⟨(B.cells[i]'hi).face, hcf⟩ ⟨d.host.outer, hout'⟩
      rw [hflag]
      exact hcellO _ (List.getElem_mem hi_lt) hcf' hout'
    · intro i j hij hi hj
      have hi_lt : i.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using i.2
      have hj_lt : j.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using j.2
      have hfi := hface_eq i
      have hfj := hface_eq j
      have hi' : (d.host.cells[i.1]'hi_lt).face < d.host.map.F := hfi ▸ hi
      have hj' : (d.host.cells[j.1]'hj_lt).face < d.host.map.F := hfj ▸ hj
      have h1 : (⟨B.cells[i].face, hi⟩ : Fin d.host.map.F) = ⟨_, hi'⟩ := Fin.ext hfi
      have h2 : (⟨B.cells[j].face, hj⟩ : Fin d.host.map.F) = ⟨_, hj'⟩ := Fin.ext hfj
      change ¬ d.host.map.SameFace ⟨B.cells[i].face, hi⟩ ⟨B.cells[j].face, hj⟩
      rw [h1, h2]
      exact hcellD ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h))) hi' hj'
    · intro c hc e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hih : i = hIdx
      · subst hih
        rw [hget_hole] at he ⊢
        obtain ⟨h, hE, h1, h2⟩ := hEh_spec e ((hE_hole e).mp he)
        exact ⟨h, hE, (hV_hole _).mpr h1, (hV_hole _).mpr h2⟩
      · rw [show B.cells[i]'hi = d.host.cells[i]'(hB_len ▸ hi) from hget_ne ⟨i, hi⟩ hih] at he ⊢
        obtain ⟨h, hE0, h1, h2⟩ := hcellE _ (List.getElem_mem (hB_len ▸ hi)) e he
        exact ⟨h, hE₀_sub e hE0, h1, h2⟩
    · intro e he
      rcases hE_cov e he with he0 | heh
      · obtain ⟨i, hi_mem, hi_uniq⟩ := hcovE e he0
        have hne : i.1 ≠ hIdx := fun h => by
          have : i = d.hole o₀ := Fin.ext h
          rw [this, d.hole_edges o₀] at hi_mem; simp at hi_mem
        refine ⟨⟨i.1, hB_len.symm ▸ i.2⟩, ?_, fun j hj => ?_⟩
        · rw [hget_ne ⟨i.1, hB_len.symm ▸ i.2⟩ hne]; exact hi_mem
        · by_cases hjh : j.1 = hIdx
          · have hbj : B.cells[j] = B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt) := by
              simp only [Fin.getElem_fin]; congr 1
            rw [hbj, hget_hole] at hj
            exact absurd ((hE_hole e).mp hj) (fun h => hEh_E₀ e h he0)
          · have hj_lt : j.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using j.2
            rw [hget_ne j hjh] at hj
            exact Fin.ext (Fin.mk.inj (hi_uniq ⟨j.1, hj_lt⟩ hj))
      · refine ⟨holes o₀, ?_, fun j hj => ?_⟩
        · show e ∈ (B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt)).edges
          rw [hget_hole]
          exact (hE_hole e).mpr heh
        by_cases hjh : j.1 = hIdx
        · exact Fin.ext hjh
        · have hj_lt : j.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using j.2
          rw [hget_ne j hjh] at hj
          obtain ⟨_, hE0, _, _⟩ := hcellE _ (List.getElem_mem hj_lt) e hj
          exact absurd hE0 (hEh_E₀ e heh)
    · intro v hv
      rcases hV_cov v hv with hv0 | hvh
      · rcases hcovV v hv0 with hnode | ⟨c, hc, hvc⟩
        · exact Or.inl hnode
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          by_cases hih : i = hIdx
          · subst hih
            have hvport : v ∈ d.host.cells[d.hole o₀].ports := by
              rw [← d.hole_verts o₀]; exact hvc
            exact Or.inr ⟨B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt), List.getElem_mem _, by
              rw [hget_hole]; exact (hV_hole v).mpr (hports_Vh v hvport)⟩
          · exact Or.inr ⟨B.cells[i]'(hB_len.symm ▸ hi), List.getElem_mem _, by
              rw [show B.cells[i]'(hB_len.symm ▸ hi) = d.host.cells[i]'hi from
                hget_ne ⟨i, hB_len.symm ▸ hi⟩ hih]
              exact hvc⟩
      · exact Or.inr ⟨B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt), List.getElem_mem _, by
          rw [hget_hole]; exact (hV_hole v).mpr hvh⟩
    · intro c hc v hv hnode
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hih : i = hIdx
      · subst hih
        rw [hget_hole] at hv ⊢
        exact hVh_V₀ v ((hV_hole v).mp hv) (hnodeV v hnode)
      · rw [show B.cells[i]'hi = d.host.cells[i]'(hB_len ▸ hi) from hget_ne ⟨i, hi⟩ hih] at hv ⊢
        exact hnp _ (List.getElem_mem (hB_len ▸ hi)) v hv hnode
    · intro i j hij v hvi hvj
      by_cases hih : i.1 = hIdx
      · have hjh : j.1 ≠ hIdx := fun h => hij (Fin.ext (hih.trans h.symm))
        have hj_lt : j.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using j.2
        have hbi : B.cells[i] = B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt) := by
          simp only [Fin.getElem_fin]; congr 1
        rw [hbi, hget_hole] at hvi
        rw [hget_ne j hjh] at hvj
        have hv0 : v ∈ V₀ := (hcellP _ (List.getElem_mem hj_lt)).2.2.1 v hvj
        have hvp : v ∈ d.host.cells[d.hole o₀].ports := hVh_V₀ v ((hV_hole v).mp hvi) hv0
        have hv_old : v ∈ d.host.cells[d.hole o₀].verts := by rw [d.hole_verts o₀]; exact hvp
        exact hsh (d.hole o₀) ⟨j.1, hj_lt⟩ (fun h => hjh (congrArg Fin.val h).symm) v hv_old hvj
      · by_cases hjh : j.1 = hIdx
        · have hi_lt : i.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using i.2
          have hbj : B.cells[j] = B.cells[hIdx]'(hB_len.symm ▸ hIdx_lt) := by
            simp only [Fin.getElem_fin]; congr 1
          rw [hbj, hget_hole] at hvj
          rw [hget_ne i hih] at hvi
          have hv0 : v ∈ V₀ := (hcellP _ (List.getElem_mem hi_lt)).2.2.1 v hvi
          have hvp : v ∈ d.host.cells[d.hole o₀].ports := hVh_V₀ v ((hV_hole v).mp hvj) hv0
          have hv_old : v ∈ d.host.cells[d.hole o₀].verts := by rw [d.hole_verts o₀]; exact hvp
          exact hsh ⟨i.1, hi_lt⟩ (d.hole o₀) (fun h => hih (congrArg Fin.val h)) v hvi hv_old
        · have hi_lt : i.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using i.2
          have hj_lt : j.1 < d.host.cells.length := by simpa [B, letterFillHostDet] using j.2
          rw [hget_ne i hih] at hvi
          rw [hget_ne j hjh] at hvj
          exact hsh ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
            (fun h => hij (Fin.ext (Fin.mk.inj h))) v hvi hvj
  euler := rfl
  orient := Iff.rfl
  holes_inj a b _ := Fin.ext (by
    have ha : a.1 < 1 := a.2
    have hb : b.1 < 1 := b.2
    wr_omega)
  holes_disj o₁ o₂ h := absurd (Fin.ext (by
    have h1 : o₁.1 < 1 := o₁.2
    have h2 : o₂.1 < 1 := o₂.2
    wr_omega)) h
  ordinary i hi := by
    have hne : i.1 ≠ (d.hole ⟨0, Nat.one_pos⟩).1 := fun h => hi ⟨0, Nat.one_pos⟩ (Fin.ext h)
    have hi_lt : i.1 < d.host.cells.length := by simpa [letterFillHostDet] using i.2
    have hget : (letterFillHostDet d.host (d.hole ⟨0, Nat.one_pos⟩).1 V_hole E_hole).cells[i] =
        d.host.cells[i.1]'hi_lt := by
      show (d.host.cells.set (d.hole ⟨0, Nat.one_pos⟩).1 _)[i.1]'i.2 = d.host.cells[i.1]'hi_lt
      exact List.getElem_set_ne (Ne.symm hne) i.2
    rw [hget]
    exact d.host_ordinary ⟨i.1, hi_lt⟩ (fun o ho' => hne (by
      have := congrArg Fin.val ho'
      have ho : o = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
      rw [ho] at this; exact this))
  hole_verts o v := by
    have ho : o = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
    rw [ho]
    simp only [letterFillHostDet, Fin.getElem_fin, List.getElem_set_self]
    exact hV_hole v
  hole_edges o e := by
    have ho : o = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
    rw [ho]
    simp only [letterFillHostDet, Fin.getElem_fin, List.getElem_set_self]
    exact hE_hole e
  hole_ports o := by
    have ho : o = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
    rw [ho]
    simp only [letterFillHostDet, Fin.getElem_fin, List.getElem_set_self,
      List.getD_eq_getElem _ _ (d.hole ⟨0, Nat.one_pos⟩).2]

/-! ## 4. Bridge from Item 1 + `letterFillHostDet` + child cylinder to `IsLemma107Answer` -/

/-- **Complete P7 correctness theorem:** given any `BandSphereData` `d` for a letter `ℓ` (in
particular from Item 1's `letterCrossData_of_given` or `letterHandleData_of_given`), the in-place
filled host `B_det = letterFillHostDet d.host (d.hole o₀).1 V_hole E_hole`, and any child cylinder
`ch : d.ChildOf (m := 0) (q := 3 * idx.n) ... o₀` whose `vEmb, eEmb` lists match `ch.emb`, the
exact word list
`lemma107Words Zl B_det vEmb eEmb (encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c P')`
satisfies `IsLemma107Answer wallBandStepD idx out`. -/
theorem letterBuildOut_isLemma107Answer (idx : Lemma107Idx)
    (hn : 10 ≤ idx.n) (hCyl : idx.R.IsCylindrical) (hs : 0 < idx.s)
    (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hK : (BandKind.letter idx.ℓ).blocks * idx.r ≤ idx.K)
    (hgap : StrictMono idx.gap)
    (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
      (.letter idx.ℓ) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L [] []
      (fun _ => idx.n) (fun _ => idx.gap))
    (Zl : List ℕ) (hZl_nd : Zl.Nodup) (hZl_set : Zl.toFinset = d.Z)
    (V_hole E_hole : List ℕ)
    (hV_hole : ∀ v, v ∈ V_hole ↔ v ∈ d.holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (hE_hole : ∀ e, e ∈ E_hole ↔ e ∈ d.holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩)
    (ch : d.ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) ∅ (fun _ => some ⟨0, Nat.one_pos⟩)
      ⟨0, Nat.one_pos⟩) :
    let o₀ : Fin (BandKind.letter idx.ℓ).openings := ⟨0, Nat.one_pos⟩
    let B_det := letterFillHostDet d.host (d.hole o₀).1 V_hole E_hole
    let P' := d.childRay (hP := hP) (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) ch
    let vEmb := List.ofFn fun u : Fin ch.S_c.graph.n => ch.emb.vEmb u
    let eEmb := List.ofFn fun i : Fin ch.S_c.graph.m => ch.emb.eEmb i
    let cyl' := encodeCylinder ch.T_c ch.hR_c ch.arcChoice_c ch.hN_c P'
    IsLemma107Answer wallBandStepD idx (lemma107Words Zl B_det vEmb eEmb cyl') := by
  intro o₀ B_det P' vEmb eEmb cyl'
  have ho : ∀ o : Fin (BandKind.letter idx.ℓ).openings, o = o₀ := fun o =>
    Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
  have hA : d.IsAssign 0 ∅ (fun _ => some o₀) :=
    ⟨by simp, fun o _ _ => by rw [ho o], fun _ _ _ _ _ => rfl⟩
  let outFill := letterHostFillDet_spec d V_hole E_hole hV_hole hE_hole
  let bc := d.childrenOf hCyl hP (fun _ => hgap) (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)
    (by wr_omega : 0 < 3 * idx.n) hA outFill (fun o => by rw [ho o]; exact ch)
  have hB_center : B_det.center < B_det.cells.length := by
    show (d.hole o₀).1 < B_det.cells.length
    rw [letterFillHostDet_cells_length]
    exact (d.hole o₀).2
  have hray : ∀ k, (idx.P (idx.gap k)).IsPathIn idx.S.graph {v | v < idx.S.graph.n}
      {e | e < idx.S.graph.m} := fun k => (hP.1 (idx.gap k)).1.1
  let pic := d.toPicture hP
  have hcell_eq : bc.B.cells[bc.holes o₀] = B_det.cells[B_det.center]'hB_center := rfl
  have hverts_eq : bc.B.cells[bc.holes o₀].verts = (B_det.cells[B_det.center]'hB_center).verts :=
    congrArg Cell.verts hcell_eq
  have hedges_eq : bc.B.cells[bc.holes o₀].edges = (B_det.cells[B_det.center]'hB_center).edges :=
    congrArg Cell.edges hcell_eq
  have hports_eq : bc.B.cells[bc.holes o₀].ports = (B_det.cells[B_det.center]'hB_center).ports :=
    congrArg Cell.ports hcell_eq
  let emb' : SocietyEmbed (bc.S' o₀) idx.S.graph {v | v ∈ (B_det.cells[B_det.center]'hB_center).verts}
      {j | j ∈ (B_det.cells[B_det.center]'hB_center).edges} (B_det.cells[B_det.center]'hB_center).ports :=
    (bc.emb o₀).recast (fun v => Iff.of_eq (congrArg (fun l : List ℕ => v ∈ l) hverts_eq))
      (fun e => Iff.of_eq (congrArg (fun l : List ℕ => e ∈ l) hedges_eq)) hports_eq
  have hOut : Lemma107Out wallBandStepD idx.p hn idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
      idx.ℓ idx.r idx.L idx.gap pic.Z B_det hB_center pic.g pic.g_lt
      (bc.S' o₀) emb' (bc.R' o₀) (bc.T' o₀) (bc.hR' o₀) (bc.arcChoice' o₀)
      (bc.C' o₀) (bc.hN' o₀) (bc.P' o₀) pic.sel (fun k => pic.leg o₀ k) := by
    unfold Lemma107Out
    refine ⟨pic.Z_card, pic.Z_nonsociety, ?_, bc.B_euler, bc.B_orient, ?_, pic.crop_lt, pic.g_le,
      (bc.child_valid o₀).1, (bc.child_valid o₀).2.1, (bc.child_valid o₀).2.2, pic.sel_mono,
      ?_, ?_, ?_⟩
    · have hB := bc.B_rend
      rw [Finset.union_empty] at hB
      exact hB
    · intro i hi
      exact bc.ordinary i fun o hio => hi (by rw [hio, ho o]; rfl)
    · intro φ t v hv
      obtain ⟨hrv, _⟩ := pic.rail_avoid φ t
      obtain ⟨hvZ, hvV, hvo⟩ := hrv v hv
      refine ⟨hvZ, fun hvB => ?_, fun k hvk => ?_⟩
      · rcases (bc.hole_verts o₀ v).1 hvB with ⟨hin, _⟩ | ⟨hreg, _⟩
        · exact (hvo o₀).1 ((pic.core_sub o₀).2.2.1 v hin)
        · rcases hreg with hV | ⟨_, _, h0, _⟩
          · exact hvV hV
          · exact absurd h0 (lt_irrefl 0)
      · obtain ⟨hjc, hcl⟩ := pic.join_lt_cut o₀ k
        apply (hvo o₀).2 k
        change v ∈ ((idx.P (idx.gap k)).subpath 0 (pic.join o₀ k)).verts at hvk
        rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)] at hvk
        rw [Path.mem_subpath_verts_iff (Nat.zero_le _) hcl]
        obtain ⟨q, hq0, hq1, hq, hqv⟩ := hvk
        exact ⟨q, hq0, by wr_omega, hq, hqv⟩
    · intro k
      obtain ⟨hjc, hcl⟩ := pic.join_lt_cut o₀ k
      obtain ⟨hjr, hrc, _⟩ := bc.rayEnd_spec o₀ k
      change (d.toPicture hP).join o₀ k < bc.rayEnd o₀ k at hjr
      change bc.rayEnd o₀ k ≤ (d.toPicture hP).cut o₀ k at hrc
      have hjc' : (d.toPicture hP).join o₀ k < (d.toPicture hP).cut o₀ k := hjc
      have hcl' : (d.toPicture hP).cut o₀ k < (idx.P (idx.gap k)).verts.length := hcl
      refine ⟨Path.subpath_isPathIn (hray k) (Nat.zero_le _) (by wr_omega), ?_, ?_⟩
      · change ((idx.P (idx.gap k)).subpath 0 ((d.toPicture hP).join o₀ k)).first = _
        rw [Path.subpath_first (Nat.zero_le _) (by wr_omega),
          Path.first_eq_getElem_zero (by wr_omega)]
      · change ((idx.P (idx.gap k)).subpath 0 ((d.toPicture hP).join o₀ k)).last = _
        have hne : (bc.P' o₀ k).verts ≠ [] := ((bc.child_valid o₀).2.2.1 k).1.1.1
        have hrem : (bc.P' o₀ k).embed emb'.vEmb emb'.eEmb =
            (bc.P' o₀ k).embed (bc.emb o₀).vEmb (bc.emb o₀).eEmb := rfl
        rw [Path.subpath_last (Nat.zero_le _) (by wr_omega),
          ← Path.embed_first hne emb'.vEmb emb'.eEmb, hrem, bc.rays o₀ k,
          Path.subpath_first (by wr_omega) (by wr_omega)]
    · intro pairs' F hpm hreal hinner hsupp
      have hX := bc.extend_paths (fun _ => pairs') (fun _ => F) (fun o => by
        rw [ho o]; exact ⟨hpm, hreal, hinner, hsupp⟩)
      rw [ofFn_letter_openings idx.ℓ _ o₀, ofFn_letter_openings idx.ℓ _ o₀] at hX
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hX
      exact hX
  exact ⟨hn, pic.Z, B_det, hB_center, pic.g, pic.g_lt, bc.S' o₀, emb', bc.R' o₀, bc.T' o₀,
    bc.hR' o₀, bc.arcChoice' o₀, bc.C' o₀, bc.hN' o₀, bc.P' o₀, pic.sel,
    fun k => pic.leg o₀ k, Zl, hOut, hZl_nd, hZl_set, rfl⟩

end

end MinorDecomp
