module

public import MinorDecomp.Nest.Lemma107Layers
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Map Refinement Lifting and Seam 2-Colorings for Lemma 10.7 (`lem:band-step`)

This file provides the reusable topological building blocks needed to lift refined non-vortex cell
maps across `NodeMap.pasteSimpleFace` and prove cycle separation (`¬ M.SameFaceSide Γ f_open f_out`)
on all three installed band surfaces (`AA^R`, `AA`, `ABA^R B^R`) of **Lemma 10.7**
(`lem:band-step`):

1. **`MultiCellStep` untouched-face preservation:**
   Every untouched face `u` of `M` retains its exact `faceStep` iterates, `faceLength`, `faceLabs`,
   and `IsSimpleFace` under `exists_refine_ordinaryCells`.
2. **`CellRefinement.pasteL` / `CellRefinement.pasteR`:**
   Lifts non-vortex cell refinements cleanly across `NodeMap.pasteSimpleFace` (both sides),
   preserving `SameEdge` and disjointness of chords and shrunk faces.
3. **`sphere_chord_coloring`:**
   Given a simple internal path trace `P_tr` connecting two distinct corners `idx₁ ≠ idx₂` of a
   simple face `f` in a sphere map (`χ = 2`), closes `P_tr` along the complementary boundary arc of
   `f` to obtain a simple cycle `Γ_cl` and a face-invariant Boolean coloring flipping across `P_tr`
   and taking `true` on the forward boundary arc `[idx₁ .. idx₂)` and `false` on `[idx₂ .. idx₁)`.
-/

namespace MinorDecomp

/-! ## 1. Untouched-face preservation under `MultiCellStep` -/

public section

theorem MultiCellStep.untouched_faceStep_iterate {M : BaseMap} {cs : List Cell}
    (ms : MultiCellStep M cs) {u : Fin M.F}
    (hu : ∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) (k : ℕ) :
    ms.M'.faceStep^[k] ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ =
      ⟨(M.faceStep^[k] u).1, Nat.lt_of_lt_of_le (M.faceStep^[k] u).2 ms.hF⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact ms.untouched_faceStep (M.faceStep^[k] u) fun c hc hcf hsf =>
      hu c hc hcf (hsf.trans (M.toMap.sameFace_faceStep_iterate u k).symm)

theorem MultiCellStep.untouched_faceLength {M : BaseMap} {cs : List Cell}
    (ms : MultiCellStep M cs) {u : Fin M.F}
    (hu : ∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) :
    ms.M'.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ = M.faceLength u := by
  unfold Map.faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  change ms.M'.faceStep^[k] ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ = ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ ↔
    M.faceStep^[k] u = u
  rw [ms.untouched_faceStep_iterate hu k]
  exact ⟨fun h => Fin.ext (Fin.mk.inj h), fun h => Fin.ext (congrArg (Fin.val (n := M.F)) h)⟩

theorem MultiCellStep.untouched_faceLabs {M : BaseMap} {cs : List Cell}
    (ms : MultiCellStep M cs) {u : Fin M.F}
    (hu : ∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u) :
    ms.M'.toNodeMap.faceLabs ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ = M.toNodeMap.faceLabs u := by
  have hfl := ms.untouched_faceLength hu
  apply List.ext_getElem (by simp [NodeMap.faceLabs, Map.faceFlags, hfl])
  intro k hk1 hk2
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
  rw [ms.untouched_faceStep_iterate hu k, ms.lab_old]

theorem MultiCellStep.untouched_isSimpleFace {M : BaseMap} {cs : List Cell}
    (ms : MultiCellStep M cs) {u : Fin M.F}
    (hu : ∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u)
    (hS : M.IsSimpleFace u) :
    ms.M'.IsSimpleFace ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ := by
  have hfl := ms.untouched_faceLength hu
  refine ⟨fun z hz hzt2 => ?_, fun i j hij => ?_⟩
  · obtain ⟨w, rfl, hwu⟩ := ms.untouched_mem u hu z hz
    rw [ms.t2_old, ms.untouched_sameFace u hu (M.t2 w)] at hzt2
    exact hS.1 w hwu hzt2
  · rw [ms.untouched_faceStep_iterate hu i.1, ms.untouched_faceStep_iterate hu j.1,
        ms.sameVertex_old] at hij
    have heq := hS.2 ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ hij
    exact Fin.ext (Fin.mk.inj heq)

/-! ## 2. Lifting `CellRefinement` across `NodeMap.pasteSimpleFace` -/

theorem pasteFace_sameEdge_L {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂)
    {a b : Fin M₁.F} (ha : ¬ M₁.SameFace x₁ a) (hat : ¬ M₁.SameFace x₁ (M₁.t2 a))
    (hb : ¬ M₁.SameFace x₁ b) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    let inL := Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    P.SameEdge (inL a ha) (inL b hb) ↔ M₁.SameEdge a b := by
  intro P inL
  have hP := Map.pasteFace_isClosed h1 h2 hL hS₂
  have hL_inj : ∀ u hu v hv, inL u hu = inL v hv → u = v := fun u hu v hv h => by
    dsimp only [inL] at h
    rw [Map.pasteInL_eq, Map.pasteInL_eq] at h
    exact congrArg Subtype.val (Sum.inl.inj ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective h))
  have ht0 : P.t0 (inL a ha) = inL (M₁.t0 a) (fun h => ha (h.trans (M₁.sameFace_t0 a).symm)) :=
    Map.pasteFace_t0_L h1 h2 hL hS₂ a ha
  have ht2 : P.t2 (inL a ha) = inL (M₁.t2 a) hat :=
    Map.pasteFace_t2_L_out h1 h2 hL hS₂ a ha hat
  have ht02 : P.t0 (P.t2 (inL a ha)) = inL (M₁.t0 (M₁.t2 a)) (fun h => hat (h.trans (M₁.sameFace_t0 _).symm)) := by
    rw [ht2, Map.pasteFace_t0_L]
  rw [P.sameEdge_iff hP, M₁.sameEdge_iff h1, ht02, ht0, ht2]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (hL_inj _ _ _ _ h)
    · exact Or.inr (Or.inl (hL_inj _ _ _ _ h))
    · exact Or.inr (Or.inr (Or.inl (hL_inj _ _ _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (hL_inj _ _ _ _ h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem pasteFace_sameEdge_R {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂)
    {a b : Fin M₂.F} (ha : ¬ M₂.SameFace x₂ a) (hat : ¬ M₂.SameFace x₂ (M₂.t2 a))
    (hb : ¬ M₂.SameFace x₂ b) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    let inR := Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    P.SameEdge (inR a ha) (inR b hb) ↔ M₂.SameEdge a b := by
  intro P inR
  have hP := Map.pasteFace_isClosed h1 h2 hL hS₂
  have hR_inj : ∀ u hu v hv, inR u hu = inR v hv → u = v := fun u hu v hv h => by
    dsimp only [inR] at h
    rw [Map.pasteInR_eq, Map.pasteInR_eq] at h
    exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective h))
  have ht0 : P.t0 (inR a ha) = inR (M₂.t0 a) (fun h => ha (h.trans (M₂.sameFace_t0 a).symm)) :=
    Map.pasteFace_t0_R h1 h2 hL hS₂ a ha
  have ht2 : P.t2 (inR a ha) = inR (M₂.t2 a) hat :=
    Map.pasteFace_t2_R_out h1 h2 hL hS₂ a ha hat
  have ht02 : P.t0 (P.t2 (inR a ha)) = inR (M₂.t0 (M₂.t2 a)) (fun h => hat (h.trans (M₂.sameFace_t0 _).symm)) := by
    rw [ht2, Map.pasteFace_t0_R]
  rw [P.sameEdge_iff hP, M₂.sameEdge_iff h2, ht02, ht0, ht2]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (hR_inj _ _ _ _ h)
    · exact Or.inr (Or.inl (hR_inj _ _ _ _ h))
    · exact Or.inr (Or.inr (Or.inl (hR_inj _ _ _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (hR_inj _ _ _ _ h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem pasteFace_not_sameEdge_LR {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂)
    {a : Fin M₁.F} (ha : ¬ M₁.SameFace x₁ a) (hat : ¬ M₁.SameFace x₁ (M₁.t2 a))
    {b : Fin M₂.F} (hb : ¬ M₂.SameFace x₂ b) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    ¬ P.SameEdge (Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ a ha)
        (Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ b hb) := by
  intro P hse
  have hP := Map.pasteFace_isClosed h1 h2 hL hS₂
  have hne : ∀ (u : Fin M₁.F) (hu : ¬ M₁.SameFace x₁ u) (v : Fin M₂.F) (hv : ¬ M₂.SameFace x₂ v),
      Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ u hu ≠ Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ v hv := by
    intro u hu v hv h
    rw [Map.pasteInL_eq, Map.pasteInR_eq] at h
    exact Sum.inl_ne_inr ((Map.pasteEquiv M₁ M₂ x₁ x₂).symm.injective h)
  rw [P.sameEdge_iff hP, Map.pasteFace_t0_L, Map.pasteFace_t2_L_out h1 h2 hL hS₂ a ha hat,
      Map.pasteFace_t0_L] at hse
  rcases hse with h | h | h | h <;> exact hne _ _ _ _ h.symm

/-- Lift a `CellRefinement` from the left map `M₁` across `NodeMap.pasteSimpleFace`. -/
noncomputable def CellRefinement.pasteL {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₁ c)
    (hA : ¬ M₁.SameFace x₁ cr.faceA) (hB : ¬ M₁.SameFace x₁ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₁.SameFace x₁ (cr.chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 (cr.chord a b))) :
    CellRefinement (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂) c := by
  classical
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  obtain ⟨hSFL, _, hSFLR⟩ := pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂
  have hlabL : ∀ z hz, P.lab (inL z hz) = M₁.lab z := fun z hz => by
    simp [P, inL, Map.pasteInL_eq]
  have hmemL : ∀ (f : Fin M₁.F) (hf : ¬ M₁.SameFace x₁ f) (z : Fin P.F), P.SameFace (inL f hf) z →
      ∃ (w : Fin M₁.F) (hw : ¬ M₁.SameFace x₁ w), M₁.SameFace f w ∧ z = inL w hw := by
    intro f hf z hz
    rcases he : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with p | p
    · have hz' : z = inL p.1 p.2 := by dsimp only [inL]; rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact ⟨p.1, p.2, (hSFL f hf p.1 p.2).mp hz, hz'⟩
    · have hz' : z = Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ p.1 p.2 := by
        rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact absurd hz (hSFLR f hf p.1 p.2)
  let chP : ℕ → ℕ → Fin P.F := fun a b =>
    if h : ¬ M₁.SameFace x₁ (cr.chord a b) then inL (cr.chord a b) h else inL cr.faceA hA
  have hch_eq : ∀ a (ha : a ∈ c.ports) b (hb : b ∈ c.ports) (hab : a ≠ b),
      chP a b = inL (cr.chord a b) (hch a ha b hb hab).1 := fun a ha b hb hab => by
    dsimp only [chP]; exact dite_eq_left (hch a ha b hb hab).1
  exact
    { faceA := inL cr.faceA hA
      faceB := inL cr.faceB hB
      chord := chP
      faceB_eq_of_ne_two := fun h => by
        dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
        congr 1; exact congrArg Sum.inl (Subtype.ext (cr.faceB_eq_of_ne_two h))
      faceA_ne_faceB_of_two := fun h hsf =>
        cr.faceA_ne_faceB_of_two h ((hSFL cr.faceA hA cr.faceB hB).mp hsf)
      port_in_faceA := fun p hp => by
        obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceA p hp
        have hz : ¬ M₁.SameFace x₁ z := fun h => hA (h.trans hzf)
        exact ⟨inL z hz, (hSFL z hz cr.faceA hA).mpr hzf, (hlabL z hz).trans hzl⟩
      port_in_faceB := fun p hp => by
        obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceB p hp
        have hz : ¬ M₁.SameFace x₁ z := fun h => hB (h.trans hzf)
        exact ⟨inL z hz, (hSFL z hz cr.faceB hB).mpr hzf, (hlabL z hz).trans hzl⟩
      chord_lab := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t0_L, hlabL, hlabL]
        exact cr.chord_lab a ha b hb hab
      chord_t0 := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab, hch_eq b hb a ha hab.symm, Map.pasteFace_t0_L]
        have hct := cr.chord_t0 a ha b hb hab
        dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
        congr 1; exact congrArg Sum.inl (Subtype.ext hct)
      chord_sameFace_faceA := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab]
        exact (hSFL _ _ _ _).mpr (cr.chord_sameFace_faceA a ha b hb hab)
      chord_t2_faceB_of_two := fun hp2 a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ _ _ (hch a ha b hb hab).2]
        exact (hSFL _ _ _ _).mpr (cr.chord_t2_faceB_of_two hp2 a ha b hb hab)
      chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
        rw [hch_eq a ha b hb hab, hch_eq a' ha' b' hb' hab']
        exact (pasteFace_sameEdge_L h1.1 h2.1 hL hS₂ _ (hch a ha b hb hab).2 _).trans
          (cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
      tri_boundary := fun h3 z hz => by
        obtain ⟨w, hw, hsf, rfl⟩ := hmemL cr.faceA hA z hz.symm
        obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 w hsf.symm
        refine ⟨a, ha, b, hb, hab, ?_⟩
        rw [hch_eq a ha b hb hab]
        exact ((pasteFace_sameEdge_L h1.1 h2.1 hL hS₂ _ (hch a ha b hb hab).2 hw).mpr hse.symm).symm
      tri_t2_ne := fun h3 a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ _ _ (hch a ha b hb hab).2]
        exact fun hsf => cr.tri_t2_ne h3 a ha b hb hab ((hSFL _ _ _ _).mp hsf) }

/-- Lift a `CellRefinement` from the right map `M₂` across `NodeMap.pasteSimpleFace`. -/
noncomputable def CellRefinement.pasteR {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₂ c)
    (hA : ¬ M₂.SameFace x₂ cr.faceA) (hB : ¬ M₂.SameFace x₂ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₂.SameFace x₂ (cr.chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 (cr.chord a b))) :
    CellRefinement (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂) c := by
  classical
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  obtain ⟨_, hSFR, hSFLR⟩ := pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂
  have hlabR : ∀ z hz, P.lab (inR z hz) = M₂.lab z := fun z hz => by
    simp [P, inR, Map.pasteInR_eq]
  have hmemR : ∀ (f : Fin M₂.F) (hf : ¬ M₂.SameFace x₂ f) (z : Fin P.F), P.SameFace (inR f hf) z →
      ∃ (w : Fin M₂.F) (hw : ¬ M₂.SameFace x₂ w), M₂.SameFace f w ∧ z = inR w hw := by
    intro f hf z hz
    rcases he : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with p | p
    · have hz' : z = Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ p.1 p.2 := by
        rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact absurd hz.symm (hSFLR p.1 p.2 f hf)
    · have hz' : z = inR p.1 p.2 := by dsimp only [inR]; rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; exact ⟨p.1, p.2, (hSFR f hf p.1 p.2).mp hz, hz'⟩
  let chP : ℕ → ℕ → Fin P.F := fun a b =>
    if h : ¬ M₂.SameFace x₂ (cr.chord a b) then inR (cr.chord a b) h else inR cr.faceA hA
  have hch_eq : ∀ a (ha : a ∈ c.ports) b (hb : b ∈ c.ports) (hab : a ≠ b),
      chP a b = inR (cr.chord a b) (hch a ha b hb hab).1 := fun a ha b hb hab => by
    dsimp only [chP]; exact dite_eq_left (hch a ha b hb hab).1
  exact
    { faceA := inR cr.faceA hA
      faceB := inR cr.faceB hB
      chord := chP
      faceB_eq_of_ne_two := fun h => by
        dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
        congr 1; exact congrArg Sum.inr (Subtype.ext (cr.faceB_eq_of_ne_two h))
      faceA_ne_faceB_of_two := fun h hsf =>
        cr.faceA_ne_faceB_of_two h ((hSFR cr.faceA hA cr.faceB hB).mp hsf)
      port_in_faceA := fun p hp => by
        obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceA p hp
        have hz : ¬ M₂.SameFace x₂ z := fun h => hA (h.trans hzf)
        exact ⟨inR z hz, (hSFR z hz cr.faceA hA).mpr hzf, (hlabR z hz).trans hzl⟩
      port_in_faceB := fun p hp => by
        obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceB p hp
        have hz : ¬ M₂.SameFace x₂ z := fun h => hB (h.trans hzf)
        exact ⟨inR z hz, (hSFR z hz cr.faceB hB).mpr hzf, (hlabR z hz).trans hzl⟩
      chord_lab := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t0_R, hlabR, hlabR]
        exact cr.chord_lab a ha b hb hab
      chord_t0 := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab, hch_eq b hb a ha hab.symm, Map.pasteFace_t0_R]
        have hct := cr.chord_t0 a ha b hb hab
        dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
        congr 1; exact congrArg Sum.inr (Subtype.ext hct)
      chord_sameFace_faceA := fun a ha b hb hab => by
        rw [hch_eq a ha b hb hab]
        exact (hSFR _ _ _ _).mpr (cr.chord_sameFace_faceA a ha b hb hab)
      chord_t2_faceB_of_two := fun hp2 a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ _ _ (hch a ha b hb hab).2]
        exact (hSFR _ _ _ _).mpr (cr.chord_t2_faceB_of_two hp2 a ha b hb hab)
      chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
        rw [hch_eq a ha b hb hab, hch_eq a' ha' b' hb' hab']
        exact (pasteFace_sameEdge_R h1.1 h2.1 hL hS₂ _ (hch a ha b hb hab).2 _).trans
          (cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
      tri_boundary := fun h3 z hz => by
        obtain ⟨w, hw, hsf, rfl⟩ := hmemR cr.faceA hA z hz.symm
        obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 w hsf.symm
        refine ⟨a, ha, b, hb, hab, ?_⟩
        rw [hch_eq a ha b hb hab]
        exact ((pasteFace_sameEdge_R h1.1 h2.1 hL hS₂ _ (hch a ha b hb hab).2 hw).mpr hse.symm).symm
      tri_t2_ne := fun h3 a ha b hb hab => by
        rw [hch_eq a ha b hb hab, Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ _ _ (hch a ha b hb hab).2]
        exact fun hsf => cr.tri_t2_ne h3 a ha b hb hab ((hSFR _ _ _ _).mp hsf) }

theorem CellRefinement.pasteL_faceA {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₁ c)
    (hA : ¬ M₁.SameFace x₁ cr.faceA) (hB : ¬ M₁.SameFace x₁ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₁.SameFace x₁ (cr.chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 (cr.chord a b))) :
    (cr.pasteL h1 h2 hL hS₂ hA hB hch).faceA =
      Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ cr.faceA hA := by
  dsimp only [CellRefinement.pasteL]

theorem CellRefinement.pasteL_faceB {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₁ c)
    (hA : ¬ M₁.SameFace x₁ cr.faceA) (hB : ¬ M₁.SameFace x₁ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₁.SameFace x₁ (cr.chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 (cr.chord a b))) :
    (cr.pasteL h1 h2 hL hS₂ hA hB hch).faceB =
      Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ cr.faceB hB := by
  dsimp only [CellRefinement.pasteL]

theorem CellRefinement.pasteL_chord {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₁ c)
    (hA : ¬ M₁.SameFace x₁ cr.faceA) (hB : ¬ M₁.SameFace x₁ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₁.SameFace x₁ (cr.chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 (cr.chord a b)))
    {a b : ℕ} (ha : a ∈ c.ports) (hb : b ∈ c.ports) (hab : a ≠ b) :
    (cr.pasteL h1 h2 hL hS₂ hA hB hch).chord a b =
      Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ (cr.chord a b) (hch a ha b hb hab).1 := by
  dsimp only [CellRefinement.pasteL]; exact dite_eq_left (hch a ha b hb hab).1

theorem CellRefinement.pasteR_faceA {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₂ c)
    (hA : ¬ M₂.SameFace x₂ cr.faceA) (hB : ¬ M₂.SameFace x₂ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₂.SameFace x₂ (cr.chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 (cr.chord a b))) :
    (cr.pasteR h1 h2 hL hS₂ hA hB hch).faceA =
      Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ cr.faceA hA := by
  dsimp only [CellRefinement.pasteR]

theorem CellRefinement.pasteR_faceB {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₂ c)
    (hA : ¬ M₂.SameFace x₂ cr.faceA) (hB : ¬ M₂.SameFace x₂ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₂.SameFace x₂ (cr.chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 (cr.chord a b))) :
    (cr.pasteR h1 h2 hL hS₂ hA hB hch).faceB =
      Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ cr.faceB hB := by
  dsimp only [CellRefinement.pasteR]

theorem CellRefinement.pasteR_chord {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {c : Cell} (cr : CellRefinement M₂ c)
    (hA : ¬ M₂.SameFace x₂ cr.faceA) (hB : ¬ M₂.SameFace x₂ cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ¬ M₂.SameFace x₂ (cr.chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 (cr.chord a b)))
    {a b : ℕ} (ha : a ∈ c.ports) (hb : b ∈ c.ports) (hab : a ≠ b) :
    (cr.pasteR h1 h2 hL hS₂ hA hB hch).chord a b =
      Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ (cr.chord a b) (hch a ha b hb hab).1 := by
  dsimp only [CellRefinement.pasteR]; exact dite_eq_left (hch a ha b hb hab).1

/-! ## 3. Sphere chord coloring along a simple boundary face (`sphere_chord_coloring`) -/

/-- Given a simple internal path trace `P_tr` in a sphere map `M` (`χ = 2`) joining two distinct
corners `idx₁ ≠ idx₂` of a simple face `f`, closing `P_tr` with the complementary boundary arc of
`f` yields a simple cycle `Γ_cl` and a face-invariant Boolean coloring `col` that:
* flips across every edge of `P_tr`,
* is `t2`-invariant across every internal edge off `P_tr`, and
* takes `true` on `M.t2 (M.faceStep^[k] f)` iff `k` lies in the forward arc `[idx₁ .. idx₂)`
  (and `false` on `[idx₂ .. idx₁)`). -/
theorem sphere_chord_coloring {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {f : Fin M.F} (hSf : M.IsSimpleFace f)
    {idx₁ idx₂ : Fin (M.faceLength f)} (hidx_ne : idx₁ ≠ idx₂)
    (P_tr : List (Fin M.F)) (hP_ne : 0 < P_tr.length)
    (hP_off : ∀ c ∈ P_tr, ¬ M.SameFace f c ∧ ¬ M.SameFace f (M.t2 c))
    (hP_edge_nd : ∀ i j : Fin P_tr.length, i ≠ j → ¬ M.SameEdge P_tr[i] P_tr[j])
    (hP_vert_nd : ∀ i j : Fin P_tr.length, i ≠ j → ¬ M.SameVertex P_tr[i] P_tr[j])
    (hP_link : ∀ i : Fin P_tr.length, (hi : i.1 + 1 < P_tr.length) →
      M.SameVertex (M.t0 P_tr[i]) P_tr[i.1 + 1])
    (hP_start : M.SameVertex (P_tr[0]'hP_ne) (M.faceStep^[idx₁.1] f))
    (hP_end : M.SameVertex (M.t0 (P_tr[P_tr.length - 1]'(by omega))) (M.faceStep^[idx₂.1] f))
    (hP_inner_off_f : ∀ i : Fin P_tr.length, 0 < i.1 →
      ∀ z : Fin M.F, M.SameFace f z → ¬ M.SameVertex P_tr[i] z) :
    ∃ (col : Fin M.F → Bool),
      (∀ z, col (M.t0 z) = col z) ∧
      (∀ z, col (M.t1 z) = col z) ∧
      (∀ z, ¬ M.SameFace f z → ¬ M.SameFace f (M.t2 z) →
        (∀ c ∈ P_tr, ¬ M.SameEdge z c) → col (M.t2 z) = col z) ∧
      (∀ c ∈ P_tr, col c ≠ col (M.t2 c)) ∧
      (∀ k : Fin (M.faceLength f),
        col (M.t2 (M.faceStep^[k.1] f)) =
          decide ((k.1 + M.faceLength f - idx₁.1) % M.faceLength f <
            (idx₂.1 + M.faceLength f - idx₁.1) % M.faceLength f)) := by
  classical
  let L := M.faceLength f
  have hL : 0 < L := hM.faceLength_pos f
  have hne_val : idx₁.1 ≠ idx₂.1 := fun h => hidx_ne (Fin.ext h)
  let steps : ℕ := (idx₁.1 + L - idx₂.1) % L
  have hsteps_lt : steps < L := Nat.mod_lt _ hL
  have hsteps_pos : 0 < steps := by
    by_contra h0
    have hz : (idx₁.1 + L - idx₂.1) % L = 0 := by dsimp only [steps] at h0; omega
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : idx₁.1 + L - idx₂.1 < L := by omega
      rw [Nat.mod_eq_of_lt this] at hz; omega
    · have : idx₁.1 + L - idx₂.1 = L + (idx₁.1 - idx₂.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
  have hsteps_end : (idx₂.1 + steps) % L = idx₁.1 := by
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hs : steps = idx₁.1 + L - idx₂.1 := Nat.mod_eq_of_lt (by omega)
      rw [hs, show idx₂.1 + (idx₁.1 + L - idx₂.1) = idx₁.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt idx₁.2]
    · have hs : steps = idx₁.1 - idx₂.1 := by
        dsimp only [steps]
        rw [show idx₁.1 + L - idx₂.1 = L + (idx₁.1 - idx₂.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hs, show idx₂.1 + (idx₁.1 - idx₂.1) = idx₁.1 by omega, Nat.mod_eq_of_lt idx₁.2]
  have hsteps_comp : steps + (idx₂.1 + L - idx₁.1) % L = L := by
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have h1 : steps = idx₁.1 + L - idx₂.1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (idx₂.1 + L - idx₁.1) % L = idx₂.1 - idx₁.1 := by
        rw [show idx₂.1 + L - idx₁.1 = L + (idx₂.1 - idx₁.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : steps = idx₁.1 - idx₂.1 := by
        dsimp only [steps]
        rw [show idx₁.1 + L - idx₂.1 = L + (idx₁.1 - idx₂.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (idx₂.1 + L - idx₁.1) % L = idx₂.1 + L - idx₁.1 := Nat.mod_eq_of_lt (by omega)
      omega
  -- Boundary arc flags of `f` from `idx₂` to `idx₁`:
  let arcF : List (Fin M.F) := (List.range steps).map fun d => M.faceStep^[(idx₂.1 + d) % L] f
  have harc_len : arcF.length = steps := by simp [arcF]
  have harc_get : ∀ d (hd : d < steps),
      arcF[d]'(harc_len.symm ▸ hd) = M.faceStep^[(idx₂.1 + d) % L] f := fun d hd => by
    simp [arcF]
  let Γ : List (Fin M.F) := P_tr ++ arcF
  have hΓ_len : Γ.length = P_tr.length + steps := by simp [Γ, harc_len]
  -- Helper: modular cancellation `< L`:
  have hcancel : ∀ base x y, base < L → x < L → y < L → (base + x) % L = (base + y) % L → x = y := by
    intro base x y hb hx hy h
    have h1 : ((base + x) % L + (L - base)) % L = x := by
      rw [Nat.mod_add_mod, show base + x + (L - base) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have h2 : ((base + y) % L + (L - base)) % L = y := by
      rw [Nat.mod_add_mod, show base + y + (L - base) = y + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rw [← h1, h, h2]
  -- Helper: two boundary flags `M.faceStep^[a] f` and `M.faceStep^[b] f` (`a, b < L`) are on the same edge iff `a = b`:
  have hf_sameEdge_iff : ∀ a b : Fin L,
      M.SameEdge (M.faceStep^[a.1] f) (M.faceStep^[b.1] f) ↔ a = b := by
    intro a b; constructor
    · intro hse
      rcases (M.sameEdge_iff hM).mp hse with heq | heq | heq | heq
      · exact (hSf.2 b a (heq ▸ M.sameVertex_refl _)).symm
      · exfalso
        have ho1 : M.SameFaceOrbit f (M.faceStep^[b.1] f) := ⟨b.1, rfl⟩
        have ho2 : M.SameFaceOrbit (M.t0 f) (M.t0 (M.faceStep^[a.1] f)) :=
          hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨a.1, rfl⟩)
        exact hM.sameFaceOrbit_disjoint_t0 f _ ⟨ho1, heq ▸ ho2⟩
      · exact (hSf.1 _ (M.sameFace_faceStep_iterate f a.1) (heq ▸ M.sameFace_faceStep_iterate f b.1)).elim
      · have hsf : M.SameFace f (M.t2 (M.faceStep^[a.1] f)) :=
          (M.sameFace_faceStep_iterate f b.1).trans (heq ▸ (M.sameFace_t0 _).symm)
        exact (hSf.1 _ (M.sameFace_faceStep_iterate f a.1) hsf).elim
    · rintro rfl; exact M.sameEdge_refl _
  -- Helper: `P_tr` flags and `f`-flags are never on the same edge!
  have hP_not_sameEdge_f : ∀ c ∈ P_tr, ∀ z : Fin M.F, M.SameFace f z → ¬ M.SameEdge c z := by
    intro c hc z hz hse
    obtain ⟨h1, h2⟩ := hP_off c hc
    rcases (M.sameEdge_iff hM).mp hse with rfl | h | h | h
    · exact h1 hz
    · exact h1 (hz.trans (h ▸ (M.sameFace_t0 c).symm))
    · exact h2 (h ▸ hz)
    · have h3 : M.t2 c = M.t0 z := by rw [h, hM.t0_t0]
      exact h2 (hz.trans (h3 ▸ M.sameFace_t0 z))
  -- Prove `M.IsCycle Γ`:
  have hΓ_cyc : M.IsCycle Γ := by
    have hΓl : (P_tr ++ arcF).length = P_tr.length + steps := hΓ_len
    refine ⟨by omega, ?_, ?_, ?_⟩
    · -- Pairwise distinct vertices:
      intro i j hij
      by_cases hi : i.1 < P_tr.length <;> by_cases hj : j.1 < P_tr.length
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP_vert_nd ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_right (by omega : P_tr.length ≤ j.1)]
        rw [harc_get (j.1 - P_tr.length) (by omega)]
        by_cases hi0 : i.1 = 0
        · intro hsv
          have h0 : P_tr[i.1]'hi = P_tr[0]'hP_ne := by congr 1
          rw [h0] at hsv
          have h1 : M.SameVertex (M.faceStep^[idx₁.1] f) (M.faceStep^[(idx₂.1 + (j.1 - P_tr.length)) % L] f) :=
            hP_start.symm.trans hsv
          have heq := congrArg (Fin.val (n := L)) (hSf.2 idx₁ ⟨_, Nat.mod_lt _ hL⟩ h1)
          have hmod : (idx₂.1 + (j.1 - P_tr.length)) % L = (idx₂.1 + steps) % L := heq.symm.trans hsteps_end.symm
          have := hcancel idx₂.1 (j.1 - P_tr.length) steps idx₂.2 (by omega) hsteps_lt hmod
          omega
        · exact hP_inner_off_f ⟨i.1, hi⟩ (by dsimp only; omega) _ (M.sameFace_faceStep_iterate f _)
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_right (by omega : P_tr.length ≤ i.1), List.getElem_append_left hj]
        rw [harc_get (i.1 - P_tr.length) (by omega)]
        by_cases hj0 : j.1 = 0
        · intro hsv
          have h0 : P_tr[j.1]'hj = P_tr[0]'hP_ne := by congr 1
          rw [h0] at hsv
          have h1 : M.SameVertex (M.faceStep^[idx₁.1] f) (M.faceStep^[(idx₂.1 + (i.1 - P_tr.length)) % L] f) :=
            hP_start.symm.trans hsv.symm
          have heq := congrArg (Fin.val (n := L)) (hSf.2 idx₁ ⟨_, Nat.mod_lt _ hL⟩ h1)
          have hmod : (idx₂.1 + (i.1 - P_tr.length)) % L = (idx₂.1 + steps) % L := heq.symm.trans hsteps_end.symm
          have := hcancel idx₂.1 (i.1 - P_tr.length) steps idx₂.2 (by omega) hsteps_lt hmod
          omega
        · exact fun hsv => hP_inner_off_f ⟨j.1, hj⟩ (by dsimp only; omega) _ (M.sameFace_faceStep_iterate f _) hsv.symm
      · simp only [Γ, Fin.getElem_fin,
          List.getElem_append_right (by omega : P_tr.length ≤ i.1),
          List.getElem_append_right (by omega : P_tr.length ≤ j.1)]
        rw [harc_get (i.1 - P_tr.length) (by omega), harc_get (j.1 - P_tr.length) (by omega)]
        intro hsv
        have heq := congrArg (Fin.val (n := L)) (hSf.2 ⟨_, Nat.mod_lt _ hL⟩ ⟨_, Nat.mod_lt _ hL⟩ hsv)
        have hm := hcancel idx₂.1 (i.1 - P_tr.length) (j.1 - P_tr.length) idx₂.2 (by omega) (by omega) heq
        exact hij (Fin.ext (by omega))
    · -- Pairwise distinct edges:
      intro i j hij
      by_cases hi : i.1 < P_tr.length <;> by_cases hj : j.1 < P_tr.length
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP_edge_nd ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_right (by omega : P_tr.length ≤ j.1)]
        rw [harc_get (j.1 - P_tr.length) (by omega)]
        exact hP_not_sameEdge_f _ (List.getElem_mem hi) _ (M.sameFace_faceStep_iterate f _)
      · simp only [Γ, Fin.getElem_fin, List.getElem_append_right (by omega : P_tr.length ≤ i.1), List.getElem_append_left hj]
        rw [harc_get (i.1 - P_tr.length) (by omega)]
        exact fun h => hP_not_sameEdge_f _ (List.getElem_mem hj) _ (M.sameFace_faceStep_iterate f _) h.symm
      · simp only [Γ, Fin.getElem_fin,
          List.getElem_append_right (by omega : P_tr.length ≤ i.1),
          List.getElem_append_right (by omega : P_tr.length ≤ j.1)]
        rw [harc_get (i.1 - P_tr.length) (by omega), harc_get (j.1 - P_tr.length) (by omega)]
        intro hse
        have heq := (hf_sameEdge_iff ⟨_, Nat.mod_lt _ hL⟩ ⟨_, Nat.mod_lt _ hL⟩).mp hse
        have hm := hcancel idx₂.1 (i.1 - P_tr.length) (j.1 - P_tr.length) idx₂.2 (by omega) (by omega) (Fin.mk.inj heq)
        exact hij (Fin.ext (by omega))
    · -- Consecutive edge links `SameVertex (M.t0 Γ[i]) Γ[(i + 1) % Γ.length]`:
      intro ⟨i, hi⟩
      by_cases h1 : i + 1 < P_tr.length
      · have hmod : (i + 1) % (P_tr ++ arcF).length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [Γ, Fin.getElem_fin, List.getElem_append_left (by omega : i < P_tr.length)]
        have hidx : (P_tr ++ arcF)[(i + 1) % (P_tr ++ arcF).length]'(Nat.mod_lt _ (by omega)) = P_tr[i + 1]'h1 := by
          rw [List.getElem_append_left (by omega)]
          congr 1
        rw [hidx]
        exact hP_link ⟨i, by omega⟩ h1
      · by_cases h2 : i < P_tr.length
        · have hieq : i = P_tr.length - 1 := by omega
          have hmod : (i + 1) % (P_tr ++ arcF).length = P_tr.length := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [Γ, Fin.getElem_fin, List.getElem_append_left h2]
          have hidx : (P_tr ++ arcF)[(i + 1) % (P_tr ++ arcF).length]'(Nat.mod_lt _ (by omega)) =
              M.faceStep^[idx₂.1] f := by
            have hge : P_tr.length ≤ (i + 1) % (P_tr ++ arcF).length := by omega
            rw [List.getElem_append_right hge]
            have h0 : (i + 1) % (P_tr ++ arcF).length - P_tr.length = 0 := by omega
            have hget := harc_get 0 hsteps_pos
            simp only [Nat.add_zero] at hget
            rw [Nat.mod_eq_of_lt idx₂.2] at hget
            rw [← hget]; congr 1
          rw [hidx]
          have hpeq : P_tr[i]'h2 = P_tr[P_tr.length - 1]'(by omega) := by congr 1
          rw [hpeq]; exact hP_end
        · let d := i - P_tr.length
          have hd : d < steps := by omega
          have hget_i : Γ[i]'hi = M.faceStep^[(idx₂.1 + d) % L] f := by
            simp only [Γ, List.getElem_append_right (by omega : P_tr.length ≤ i)]
            exact harc_get d hd
          have ht0_next : M.SameVertex (M.t0 (M.faceStep^[(idx₂.1 + d) % L] f))
              (M.faceStep^[(idx₂.1 + (d + 1)) % L] f) := by
            have hfs : M.faceStep (M.faceStep^[(idx₂.1 + d) % L] f) =
                M.faceStep^[(idx₂.1 + (d + 1)) % L] f := by
              rw [← Function.iterate_succ_apply' M.faceStep,
                  ← M.faceStep_iterate_mod_faceLength f ((idx₂.1 + d) % L + 1),
                  Nat.mod_add_mod, Nat.add_assoc]
            rw [← hfs]; exact M.sameVertex_t1 _
          by_cases hd1 : d + 1 < steps
          · have hmod : (i + 1) % (P_tr ++ arcF).length = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hget_next : Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by omega)) =
                M.faceStep^[(idx₂.1 + (d + 1)) % L] f := by
              simp only [Γ]
              rw [List.getElem_append_right (by omega : P_tr.length ≤ (i + 1) % (P_tr ++ arcF).length)]
              have heq : (i + 1) % (P_tr ++ arcF).length - P_tr.length = d + 1 := by omega
              rw [← harc_get (d + 1) hd1]; congr 1
            change M.SameVertex (M.t0 (Γ[i]'hi)) (Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by omega)))
            rw [hget_i, hget_next]; exact ht0_next
          · have hdeq : d + 1 = steps := by omega
            have hmod : (i + 1) % (P_tr ++ arcF).length = 0 := by
              have : i + 1 = (P_tr ++ arcF).length := by omega
              rw [this, Nat.mod_self]
            have hget_next : Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by omega)) = P_tr[0]'hP_ne := by
              simp only [Γ]
              rw [List.getElem_append_left (by omega : (i + 1) % (P_tr ++ arcF).length < P_tr.length)]
              congr 1
            change M.SameVertex (M.t0 (Γ[i]'hi)) (Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by omega)))
            rw [hget_i, hget_next]
            have hstep_end : (idx₂.1 + (d + 1)) % L = idx₁.1 := by rw [hdeq]; exact hsteps_end
            rw [hstep_end] at ht0_next
            exact ht0_next.trans hP_start.symm
  -- Define `col z := decide (M.SameFaceSide Γ z f)` and verify all 5 properties!
  let col : Fin M.F → Bool := fun z => decide (M.SameFaceSide Γ z f)
  have hcol_t0 : ∀ z, col (M.t0 z) = col z := fun z => by
    simp only [col, decide_eq_decide]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) h,
      fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h⟩
  have hcol_t1 : ∀ z, col (M.t1 z) = col z := fun z => by
    simp only [col, decide_eq_decide]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h,
      fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))) h⟩
  have hnot_on_int : ∀ z, ¬ M.SameFace f z → ¬ M.SameFace f (M.t2 z) →
      (∀ c ∈ P_tr, ¬ M.SameEdge z c) → ¬ M.OnCycle Γ z := by
    intro z hz hzt hmiss ⟨c, hc, hse⟩
    rcases List.mem_append.mp hc with hP | hA
    · exact hmiss c hP hse.symm
    · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hA
      rw [harc_get d (harc_len ▸ hd)] at hse
      have hsf_d := M.sameFace_faceStep_iterate f ((idx₂.1 + d) % L)
      rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
      · exact hz (h ▸ hsf_d)
      · exact hz (hsf_d.trans (h ▸ M.sameFace_t0 _))
      · exact hzt (h ▸ (hM.t2_t2 _ ▸ hsf_d))
      · have h3 : M.t2 z = M.t0 (M.faceStep^[(idx₂.1 + d) % L] f) := by
          rw [h, ← hM.t0_t2, hM.t2_t2]
        exact hzt (hsf_d.trans (h3 ▸ M.sameFace_t0 _))
  obtain ⟨_, hnot_t2, hcov⟩ := M.cycle_two_sides hM hχ hΓ_cyc
  have hmod_add_sub : ∀ x < L, (idx₁.1 + (x + L - idx₁.1) % L) % L = x := by
    intro x hx
    rw [Nat.add_mod_mod]
    by_cases hle : idx₁.1 ≤ x
    · rw [show idx₁.1 + (x + L - idx₁.1) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [show idx₁.1 + (x + L - idx₁.1) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  refine ⟨col, hcol_t0, hcol_t1, ?_, ?_, ?_⟩
  · intro z hz hzt hmiss
    have hnot := hnot_on_int z hz hzt hmiss
    simp only [col, decide_eq_decide]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot⟩)) h,
      fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot⟩))) h⟩
  · intro c hc
    have hcΓ : c ∈ Γ := List.mem_append_left arcF hc
    have hopp : ¬ M.SameFaceSide Γ c (M.t2 c) := hnot_t2 c hcΓ
    have hc_cov := hcov c hcΓ f
    simp only [col]
    rcases hc_cov with h1 | h2
    · have hT : M.SameFaceSide Γ c f := Relation.EqvGen.symm _ _ h1
      have hF : ¬ M.SameFaceSide Γ (M.t2 c) f := fun h =>
        hopp (Relation.EqvGen.trans _ _ _ hT (Relation.EqvGen.symm _ _ h))
      simp [hT, hF]
    · have hT : M.SameFaceSide Γ (M.t2 c) f := Relation.EqvGen.symm _ _ h2
      have hF : ¬ M.SameFaceSide Γ c f := fun h =>
        hopp (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hT))
      simp [hT, hF]
  · intro k
    let w := M.faceStep^[k.1] f
    have hwf : M.SameFaceSide Γ w f :=
      (Map.sameFace_iff_eqvGen.mp (M.sameFace_faceStep_iterate f k.1).symm).mono fun _ _ hf => Or.inl hf
    by_cases hlt : (k.1 + L - idx₁.1) % L < (idx₂.1 + L - idx₁.1) % L
    · -- `k` is in the forward arc `[idx₁ .. idx₂)`, hence NOT in `arcF`, hence `¬ OnCycle Γ w`!
      have hnot_on : ¬ M.OnCycle Γ w := by
        rintro ⟨c, hc, hse⟩
        rcases List.mem_append.mp hc with hP | hA
        · exact hP_not_sameEdge_f c hP w (M.sameFace_faceStep_iterate f k.1) hse
        · obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hA
          have hd' : d < steps := harc_len ▸ hd
          rw [harc_get d hd'] at hse
          have heq := Fin.mk.inj ((hf_sameEdge_iff k ⟨_, Nat.mod_lt _ hL⟩).mp hse.symm)
          have hk_pos : (k.1 + L - idx₁.1) % L = (idx₂.1 + L - idx₁.1) % L + d := by
            have hsum : ((idx₂.1 + L - idx₁.1) % L + d) % L = (k.1 + L - idx₁.1) % L := by
              have h1 : (idx₁.1 + ((idx₂.1 + L - idx₁.1) % L + d)) % L = k.1 := by
                rw [← Nat.add_assoc, Nat.add_mod, hmod_add_sub idx₂.1 idx₂.2, Nat.add_mod_mod]
                exact heq.symm
              have h2 := hmod_add_sub k.1 k.2
              have hlt1 : ((idx₂.1 + L - idx₁.1) % L + d) % L < L := Nat.mod_lt _ hL
              have hlt2 : (k.1 + L - idx₁.1) % L < L := Nat.mod_lt _ hL
              exact hcancel idx₁.1 _ _ idx₁.2 hlt1 hlt2 (by rw [Nat.add_mod_mod, h1, h2])
            rw [← hsum, Nat.mod_eq_of_lt (by omega)]
          omega
      have hsfs : M.SameFaceSide Γ (M.t2 w) f :=
        Relation.EqvGen.trans _ w _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) hwf
      simp [col, w, L, hlt, hsfs]
    · -- `k` is in the complementary arc `[idx₂ .. idx₁)`, hence `w ∈ arcF ⊆ Γ`, so `t2 w` is on the opposite side!
      let d := (k.1 + L - idx₁.1) % L - (idx₂.1 + L - idx₁.1) % L
      have hd : d < steps := by
        have := Nat.mod_lt (k.1 + L - idx₁.1) hL; omega
      have hkeq : (idx₂.1 + d) % L = k.1 := by
        have h1 := hmod_add_sub idx₂.1 idx₂.2
        have h2 := hmod_add_sub k.1 k.2
        rw [← h1, Nat.mod_add_mod, Nat.add_assoc, show (idx₂.1 + L - idx₁.1) % L + d = (k.1 + L - idx₁.1) % L by omega]
        exact h2
      have hwΓ : w ∈ Γ := by
        refine List.mem_append_right P_tr ?_
        rw [← show arcF[d]'(harc_len.symm ▸ hd) = w from (harc_get d hd).trans (by dsimp only [w]; rw [hkeq])]
        exact List.getElem_mem _
      have hnot_sfs : ¬ M.SameFaceSide Γ (M.t2 w) f := fun h =>
        hnot_t2 w hwΓ (Relation.EqvGen.trans _ _ _ hwf (Relation.EqvGen.symm _ _ h))
      simp [col, w, L, hlt, hnot_sfs]

/-! ## 4. Mod-2 telescoping coloring for arbitrary simple internal paths -/

/-- Every cell chord produced by `MultiCellStep` lies strictly off both sides of every untouched
face `u` of `M`. -/
theorem MultiCellStep.chord_off_untouched {M : BaseMap} {cs : List Cell}
    (ms : MultiCellStep M cs) {u : Fin M.F}
    (hu : ∀ c ∈ cs, ∀ hc : c.face < M.F, ¬ M.SameFace ⟨c.face, hc⟩ u)
    (i : Fin cs.length) {a b : ℕ} (ha : a ∈ cs[i].ports) (hb : b ∈ cs[i].ports) (hab : a ≠ b) :
    ¬ ms.M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ ((ms.refs i).chord a b) ∧
    ¬ ms.M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ (ms.M'.t2 ((ms.refs i).chord a b)) := by
  constructor
  · intro hsf
    obtain ⟨w, hw, _⟩ := ms.untouched_mem u hu _ hsf
    exact ms.chord_not_sameEdge_old i _ ha _ hb hab w (hw ▸ ms.M'.toMap.sameEdge_refl _)
  · intro hsf
    obtain ⟨w, hw, _⟩ := ms.untouched_mem u hu _ hsf
    exact ms.chord_not_sameEdge_old i _ ha _ hb hab w
      (hw ▸ ms.M'.toMap.sameEdge_t2 ((ms.refs i).chord a b))

/-- Helper: cyclic shift equivalence `(k + L - a) % L = ((k + L - base) % L + L - (a + L - base) % L) % L`. -/
private lemma cyclic_sub_shift {L base a k : ℕ} (hL : 0 < L) (hb : base < L) (ha : a < L) (hk : k < L) :
    (k + L - a) % L = ((k + L - base) % L + L - (a + L - base) % L) % L := by
  have h1 : ∀ x < L, (base + (x + L - base) % L) % L = x := fun x hx => by
    rw [Nat.add_mod_mod, show base + (x + L - base) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hp : ∀ x < L, (x + L - base) % L < L := fun _ _ => Nat.mod_lt _ hL
  set pa := (a + L - base) % L
  set pk := (k + L - base) % L
  have hpa : pa < L := hp a ha
  have hpk : pk < L := hp k hk
  have hsum : (a + ((pk + L - pa) % L)) % L = k := by
    calc (a + ((pk + L - pa) % L)) % L
        = ((base + pa) % L + (pk + L - pa) % L) % L := by rw [h1 a ha]
      _ = (base + pa + (pk + L - pa)) % L := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
      _ = (base + pk + L) % L := by congr 1; omega
      _ = (base + pk) % L := Nat.add_mod_right _ L
      _ = k := h1 k hk
  have hsum2 : (a + (k + L - a) % L) % L = k := by
    rw [Nat.add_mod_mod, show a + (k + L - a) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hlt1 : (k + L - a) % L < L := Nat.mod_lt _ hL
  have hlt2 : (pk + L - pa) % L < L := Nat.mod_lt _ hL
  have hcancel : ∀ x y, x < L → y < L → (a + x) % L = (a + y) % L → x = y := fun x y hx hy heq => by
    have hx' : ((a + x) % L + (L - a)) % L = x := by
      rw [Nat.mod_add_mod, show a + x + (L - a) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hy' : ((a + y) % L + (L - a)) % L = y := by
      rw [Nat.mod_add_mod, show a + y + (L - a) = y + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rw [← hx', heq, hy']
  exact hcancel _ _ hlt1 hlt2 (hsum2.trans hsum.symm)

/-- Helper: normalizing the `sphere_chord_coloring` boundary indicator at `k_ref` produces the exact
telescoping XOR `decide (pos a ≤ pos k) ^^ decide (pos b ≤ pos k)` where `pos x = (x + L - (k_ref + 1) % L) % L`. -/
private lemma normalized_arc_indicator {L : ℕ} (hL : 0 < L) (k_ref a b k : Fin L) (hab : a ≠ b) :
    let base := (k_ref.1 + 1) % L
    let pos : Fin L → ℕ := fun x => (x.1 + L - base) % L
    xor (decide ((k.1 + L - a.1) % L < (b.1 + L - a.1) % L))
        (decide ((k_ref.1 + L - a.1) % L < (b.1 + L - a.1) % L)) =
    xor (decide (pos a ≤ pos k)) (decide (pos b ≤ pos k)) := by
  intro base pos
  have hbase : base < L := Nat.mod_lt _ hL
  have hpos_kref : pos k_ref = L - 1 := by
    dsimp only [pos, base]
    by_cases h1 : k_ref.1 + 1 < L
    · rw [Nat.mod_eq_of_lt h1, show k_ref.1 + L - (k_ref.1 + 1) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · have hkL : k_ref.1 + 1 = L := by have := k_ref.2; omega
      rw [hkL, Nat.mod_self, Nat.sub_zero, show k_ref.1 + L = (L - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hpos_lt : ∀ x : Fin L, pos x < L := fun _ => Nat.mod_lt _ hL
  have hpos_ne : pos a ≠ pos b := by
    intro heq
    have h1 : (base + pos a) % L = a.1 := by
      dsimp only [pos]; rw [Nat.add_mod_mod, show base + (a.1 + L - base) = a.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have h2 : (base + pos b) % L = b.1 := by
      dsimp only [pos]; rw [Nat.add_mod_mod, show base + (b.1 + L - base) = b.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
    exact hab (Fin.ext (h1.symm.trans ((congrArg (fun t => (base + t) % L) heq).trans h2)))
  rw [cyclic_sub_shift hL hbase a.2 k.2, cyclic_sub_shift hL hbase a.2 b.2,
      cyclic_sub_shift hL hbase a.2 k_ref.2]
  change xor (decide ((pos k + L - pos a) % L < (pos b + L - pos a) % L))
             (decide ((pos k_ref + L - pos a) % L < (pos b + L - pos a) % L)) =
         xor (decide (pos a ≤ pos k)) (decide (pos b ≤ pos k))
  rw [hpos_kref]
  have hpa := hpos_lt a; have hpb := hpos_lt b; have hpk := hpos_lt k
  have hmod_le : ∀ x y, x < L → y < L → x ≤ y → (y + L - x) % L = y - x := fun x y hx hy hle => by
    rw [show y + L - x = L + (y - x) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_gt : ∀ x y, x < L → y < L → y < x → (y + L - x) % L = y + L - x := fun x y hx hy hlt =>
    Nat.mod_eq_of_lt (by omega)
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · rw [hmod_le (pos a) (pos b) hpa hpb (le_of_lt hlt),
        hmod_le (pos a) (L - 1) hpa (by omega) (by omega)]
    have hkref_f : ¬ (L - 1 - pos a < pos b - pos a) := by omega
    simp only [hkref_f, decide_false, Bool.xor_false]
    by_cases h1 : pos k < pos a
    · rw [hmod_gt (pos a) (pos k) hpa hpk h1]
      have ha_f : ¬ (pos a ≤ pos k) := by omega
      have hb_f : ¬ (pos b ≤ pos k) := by omega
      have hc_f : ¬ (pos k + L - pos a < pos b - pos a) := by omega
      simp [ha_f, hb_f, hc_f]
    · rw [hmod_le (pos a) (pos k) hpa hpk (by omega)]
      by_cases h2 : pos k < pos b
      · have ha_t : pos a ≤ pos k := by omega
        have hb_f : ¬ (pos b ≤ pos k) := by omega
        have hc_t : pos k - pos a < pos b - pos a := by omega
        simp [ha_t, hb_f, hc_t]
      · have ha_t : pos a ≤ pos k := by omega
        have hb_t : pos b ≤ pos k := by omega
        have hc_f : ¬ (pos k - pos a < pos b - pos a) := by omega
        simp [ha_t, hb_t, hc_f]
  · rw [hmod_gt (pos a) (pos b) hpa hpb hgt,
        hmod_le (pos a) (L - 1) hpa (by omega) (by omega)]
    have hkref_t : L - 1 - pos a < pos b + L - pos a := by omega
    simp only [hkref_t, decide_true, Bool.xor_true]
    by_cases h1 : pos k < pos b
    · rw [hmod_gt (pos a) (pos k) hpa hpk (by omega)]
      have ha_f : ¬ (pos a ≤ pos k) := by omega
      have hb_f : ¬ (pos b ≤ pos k) := by omega
      have hc_t : pos k + L - pos a < pos b + L - pos a := by omega
      simp [ha_f, hb_f, hc_t]
    · by_cases h2 : pos k < pos a
      · rw [hmod_gt (pos a) (pos k) hpa hpk h2]
        have ha_f : ¬ (pos a ≤ pos k) := by omega
        have hb_t : pos b ≤ pos k := by omega
        have hc_f : ¬ (pos k + L - pos a < pos b + L - pos a) := by omega
        simp [ha_f, hb_t, hc_f]
      · rw [hmod_le (pos a) (pos k) hpa hpk (by omega)]
        have ha_t : pos a ≤ pos k := by omega
        have hb_t : pos b ≤ pos k := by omega
        have hc_t : pos k - pos a < pos b + L - pos a := by omega
        simp [ha_t, hb_t, hc_t]

/-- **Mod-2 telescoping sphere path coloring (Lemma 10.7):**
Given a closed sphere map `M` (`χ = 2`), a simple face `f`, a reference boundary edge index
`k_ref : Fin (M.faceLength f)`, and ANY simple internal path trace `P_tr` (all edges strictly off
`f`, pairwise distinct vertices including the final endpoint `t0 P_tr[last]`, pairwise distinct
edges, consecutive links) joining boundary corners `idx₁` and `idx₂` (allowing arbitrary
intermediate vertex visits to `f`), produces a face-invariant Boolean coloring `col : Fin M.F → Bool`
that is `t2`-invariant off `P_tr` and `f`, flips across every edge of `P_tr`, and satisfies on every
boundary edge `k` of `f`:
  `col (M.t2 (M.faceStep^[k.1] f)) = xor (decide (pos idx₁ ≤ pos k)) (decide (pos idx₂ ≤ pos k))`
where `pos x := (x.1 + L - (k_ref.1 + 1) % L) % L` (so `col = false` at `k_ref`). -/
public theorem sphere_path_telescoping_color {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {f : Fin M.F} (hSf : M.IsSimpleFace f)
    (k_ref : Fin (M.faceLength f)) :
    ∀ (len : ℕ) (P_tr : List (Fin M.F)) (idx₁ idx₂ : Fin (M.faceLength f)),
      P_tr.length = len →
      (hP_ne : 0 < P_tr.length) →
      (∀ c ∈ P_tr, ¬ M.SameFace f c ∧ ¬ M.SameFace f (M.t2 c)) →
      (∀ i j : Fin P_tr.length, i ≠ j → ¬ M.SameVertex P_tr[i] P_tr[j]) →
      (∀ i : Fin P_tr.length, ¬ M.SameVertex P_tr[i] (M.t0 (P_tr[P_tr.length - 1]'(by omega)))) →
      (∀ i j : Fin P_tr.length, i ≠ j → ¬ M.SameEdge P_tr[i] P_tr[j]) →
      (∀ i : Fin P_tr.length, ∀ hi : i.1 + 1 < P_tr.length, M.SameVertex (M.t0 P_tr[i]) (P_tr[i.1 + 1]'hi)) →
      M.SameVertex (P_tr[0]'hP_ne) (M.faceStep^[idx₁.1] f) →
      M.SameVertex (M.t0 (P_tr[P_tr.length - 1]'(by omega))) (M.faceStep^[idx₂.1] f) →
      let L := M.faceLength f
      let base := (k_ref.1 + 1) % L
      let pos : Fin L → ℕ := fun x => (x.1 + L - base) % L
      ∃ col : Fin M.F → Bool,
        (∀ z, col (M.t0 z) = col z) ∧
        (∀ z, col (M.t1 z) = col z) ∧
        (∀ z, ¬ M.SameFace f z → ¬ M.SameFace f (M.t2 z) → (∀ c ∈ P_tr, ¬ M.SameEdge z c) → col (M.t2 z) = col z) ∧
        (∀ c ∈ P_tr, col (M.t2 c) ≠ col c) ∧
        (∀ k : Fin L, col (M.t2 (M.faceStep^[k.1] f)) = xor (decide (pos idx₁ ≤ pos k)) (decide (pos idx₂ ≤ pos k))) := by
  classical
  let L := M.faceLength f
  have hL : 0 < L := hM.faceLength_pos f
  let base := (k_ref.1 + 1) % L
  let pos : Fin L → ℕ := fun x => (x.1 + L - base) % L
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro P_tr idx₁ idx₂ hlen hP_ne hP_off hP_vert_nd hP_end_nd hP_edge_nd hP_link hP_start hP_end
    have hidx_ne : idx₁ ≠ idx₂ := fun heq =>
      hP_end_nd ⟨0, hP_ne⟩ (hP_start.trans ((heq ▸ hP_end.symm)))
    -- Check if any interior vertex `0 < m < P_tr.length` touches face `f`:
    by_cases hhit : ∃ m : ℕ, 0 < m ∧ ∃ hm : m < P_tr.length, ∃ z : Fin M.F, M.SameFace f z ∧ M.SameVertex (P_tr[m]'hm) z
    · -- Split at the minimum interior hit `m`!
      let hits : Finset ℕ := (Finset.range P_tr.length).filter fun m =>
        0 < m ∧ ∃ hm : m < P_tr.length, ∃ z : Fin M.F, M.SameFace f z ∧ M.SameVertex (P_tr[m]'hm) z
      have hhits_ne : hits.Nonempty := by
        obtain ⟨m, hm0, hmlt, z, hzf, hsv⟩ := hhit
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt, hm0, hmlt, z, hzf, hsv⟩⟩
      let m := hits.min' hhits_ne
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)
      have hm0 : 0 < m := hm_mem.2.1
      have hmlt : m < P_tr.length := Finset.mem_range.mp hm_mem.1
      obtain ⟨_, zm, hzm_f, hzm_sv⟩ := hm_mem.2.2
      have hm_min : ∀ i : ℕ, 0 < i → (him : i < m) → ∀ z : Fin M.F, M.SameFace f z → ¬ M.SameVertex (P_tr[i]'(lt_trans him hmlt)) z := by
        intro i hi0 him z hzf hsv
        have hi_mem : i ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans him hmlt), hi0, lt_trans him hmlt, z, hzf, hsv⟩
        have hle := Finset.min'_le hits i hi_mem
        omega
      -- Locate the exact corner `idx_m : Fin L` of `f` matching `zm` (hence `P_tr[m]`):
      have hex_idx_m : ∃ idx_m : Fin L, M.SameVertex (P_tr[m]'hmlt) (M.faceStep^[idx_m.1] f) := by
        rcases hM.corner_orbit_split hzm_f with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
          exact ⟨⟨j, hj⟩, hzm_sv⟩
        · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
          refine ⟨⟨j, hj⟩, hzm_sv.trans ?_⟩
          have hstep : M.SameVertex zm (M.t1 zm) := M.sameVertex_t1 zm
          exact hjeq.symm ▸ hstep
      obtain ⟨idx_m, hidx_m⟩ := hex_idx_m
      let P₁ := P_tr.take m
      let P₂ := P_tr.drop m
      have hP1_len : P₁.length = m := by simp [P₁, Nat.min_eq_left (le_of_lt hmlt)]
      have hP2_len : P₂.length = P_tr.length - m := by simp [P₂]
      have hP1_get : ∀ i (hi : i < P₁.length), P₁[i]'hi = P_tr[i]'(by omega) := fun i hi => by
        simp [P₁]
      have hP2_get : ∀ i (hi : i < P₂.length), P₂[i]'hi = P_tr[m + i]'(by omega) := fun i hi => by
        simp [P₂]
      have hidx_1m : idx₁ ≠ idx_m := fun heq =>
        hP_vert_nd ⟨0, hP_ne⟩ ⟨m, hmlt⟩ (fun h => by have := Fin.mk.inj h; omega)
          (hP_start.trans (heq ▸ hidx_m.symm))
      -- Elementary chord coloring on `P₁`:
      obtain ⟨col1_raw, h1_t0, h1_t1, h1_t2, h1_flip, h1_bdry⟩ :=
        sphere_chord_coloring hM hχ hSf hidx_1m P₁ (by omega)
          (fun c hc => hP_off c (List.mem_of_mem_take hc))
          (fun i j hij => by
            simp only [Fin.getElem_fin]; rw [hP1_get i.1 i.2, hP1_get j.1 j.2]
            exact hP_edge_nd ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))))
          (fun i j hij => by
            simp only [Fin.getElem_fin]; rw [hP1_get i.1 i.2, hP1_get j.1 j.2]
            exact hP_vert_nd ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))))
          (fun i hi => by
            simp only [Fin.getElem_fin]; rw [hP1_get i.1 i.2, hP1_get (i.1 + 1) hi]
            exact hP_link ⟨i.1, by omega⟩ (by dsimp only; omega))
          (by rw [hP1_get 0 (by omega)]; exact hP_start)
          (by rw [hP1_get (P₁.length - 1) (by omega)]
              have hlk := hP_link ⟨m - 1, by omega⟩ (by dsimp only; omega)
              have heq1 : P_tr[P₁.length - 1]'(by omega) = P_tr[m - 1]'(by omega) := by congr 1; omega
              have heq2 : P_tr[m - 1 + 1]'(by omega) = P_tr[m]'hmlt := by congr 1; omega
              rw [heq1]; exact (heq2 ▸ hlk).trans hidx_m)
          (fun i hi0 z hzf => by
            simp only [Fin.getElem_fin]; rw [hP1_get i.1 i.2]
            exact hm_min i.1 hi0 (by omega) z hzf)
      let c1_ref := col1_raw (M.t2 (M.faceStep^[k_ref.1] f))
      let col1 : Fin M.F → Bool := fun z => xor (col1_raw z) c1_ref
      -- Recursive telescoping coloring on `P₂` (strictly shorter length `P_tr.length - m < len`):
      obtain ⟨col2, h2_t0, h2_t1, h2_t2, h2_flip, h2_bdry⟩ :=
        ih (P_tr.length - m) (by omega) P₂ idx_m idx₂ hP2_len (by omega)
          (fun c hc => hP_off c (List.mem_of_mem_drop hc))
          (fun i j hij => by
            simp only [Fin.getElem_fin]; rw [hP2_get i.1 i.2, hP2_get j.1 j.2]
            exact hP_vert_nd ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))))
          (fun i => by
            simp only [Fin.getElem_fin]; rw [hP2_get i.1 i.2, hP2_get (P₂.length - 1) (by omega)]
            have heq : P_tr[m + (P₂.length - 1)]'(by omega) = P_tr[P_tr.length - 1]'(by omega) := by congr 1; omega
            rw [heq]; exact hP_end_nd ⟨m + i.1, by omega⟩)
          (fun i j hij => by
            simp only [Fin.getElem_fin]; rw [hP2_get i.1 i.2, hP2_get j.1 j.2]
            exact hP_edge_nd ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))))
          (fun i hi => by
            simp only [Fin.getElem_fin]; rw [hP2_get i.1 i.2, hP2_get (i.1 + 1) hi]
            have hlk := hP_link ⟨m + i.1, by omega⟩ (by dsimp only; omega)
            have heq : P_tr[(⟨m + i.1, by omega⟩ : Fin P_tr.length).1 + 1]'(by dsimp only; omega) =
                P_tr[m + (i.1 + 1)]'(by omega) := by congr 1
            exact heq ▸ hlk)
          (by rw [hP2_get 0 (by omega)]
              have heq : P_tr[m + 0]'(by omega) = P_tr[m]'hmlt := by congr 1
              rw [heq]; exact hidx_m)
          (by rw [hP2_get (P₂.length - 1) (by omega)]
              have heq : P_tr[m + (P₂.length - 1)]'(by omega) = P_tr[P_tr.length - 1]'(by omega) := by congr 1; omega
              rw [heq]; exact hP_end)
      -- Combine `col z := xor (col1 z) (col2 z)`!
      refine ⟨fun z => xor (col1 z) (col2 z),
        fun z => by dsimp only; simp [col1, h1_t0 z, h2_t0 z],
        fun z => by dsimp only; simp [col1, h1_t1 z, h2_t1 z],
        fun z hzf hz2f hmiss => by
          dsimp only
          have h1 := h1_t2 z hzf hz2f (fun c hc => hmiss c (List.mem_of_mem_take hc))
          have h2 := h2_t2 z hzf hz2f (fun c hc => hmiss c (List.mem_of_mem_drop hc))
          simp [col1, h1, h2],
        fun c hc => ?_,
        fun k => ?_⟩
      · dsimp only
        have hsplit : P_tr = P₁ ++ P₂ := (List.take_append_drop m P_tr).symm
        obtain ⟨hzf, hz2f⟩ := hP_off c hc
        rcases List.mem_append.mp (hsplit ▸ hc) with hc1 | hc2
        · have hflip1 : col1 (M.t2 c) ≠ col1 c := by
            intro heq; apply h1_flip c hc1
            have := congrArg (fun b => xor b c1_ref) heq
            simpa [col1, Bool.xor_assoc] using this.symm
          have hinv2 : col2 (M.t2 c) = col2 c := h2_t2 c hzf hz2f fun c' hc' hse => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
            rw [hP1_get i hi, hP2_get j hj] at hse
            exact hP_edge_nd ⟨i, by omega⟩ ⟨m + j, by omega⟩ (fun h => by have := Fin.mk.inj h; omega) hse
          rw [hinv2]
          intro heq; apply hflip1
          have := congrArg (fun b => xor b (col2 c)) heq
          simpa [Bool.xor_assoc] using this
        · have hflip2 : col2 (M.t2 c) ≠ col2 c := h2_flip c hc2
          have hinv1 : col1 (M.t2 c) = col1 c := by
            have := h1_t2 c hzf hz2f fun c' hc' hse => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc2
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
              rw [hP2_get i hi, hP1_get j hj] at hse
              exact hP_edge_nd ⟨m + i, by omega⟩ ⟨j, by omega⟩ (fun h => by have := Fin.mk.inj h; omega) hse
            simp [col1, this]
          rw [hinv1]
          intro heq; apply hflip2
          have := congrArg (fun b => xor (col1 c) b) heq
          simpa [← Bool.xor_assoc] using this
      · dsimp only [col1, c1_ref]
        rw [h1_bdry k, h1_bdry k_ref, h2_bdry k, normalized_arc_indicator hL k_ref idx₁ idx_m k hidx_1m]
        cases decide (pos idx₁ ≤ pos k) <;> cases decide (pos idx_m ≤ pos k) <;> cases decide (pos idx₂ ≤ pos k) <;> rfl
    · -- Base case: NO interior vertex of `P_tr` touches `f`, so `sphere_chord_coloring` applies directly!
      have hinner_off : ∀ i : Fin P_tr.length, 0 < i.1 → ∀ z : Fin M.F, M.SameFace f z → ¬ M.SameVertex P_tr[i] z := by
        intro i hi0 z hzf hsv
        exact hhit ⟨i.1, hi0, i.2, z, hzf, hsv⟩
      obtain ⟨col_raw, h_t0, h_t1, h_t2, h_flip, h_bdry⟩ :=
        sphere_chord_coloring hM hχ hSf hidx_ne P_tr hP_ne hP_off hP_edge_nd hP_vert_nd hP_link hP_start hP_end hinner_off
      let c_ref := col_raw (M.t2 (M.faceStep^[k_ref.1] f))
      refine ⟨fun z => xor (col_raw z) c_ref,
        fun z => by dsimp only; rw [h_t0 z],
        fun z => by dsimp only; rw [h_t1 z],
        fun z hzf hz2f hmiss => by dsimp only; rw [h_t2 z hzf hz2f hmiss],
        fun c hc heq => h_flip c hc (by
          dsimp only at heq
          have := congrArg (fun b => xor b c_ref) heq
          simpa [Bool.xor_assoc] using this.symm),
        fun k => by
          dsimp only [c_ref]
          rw [h_bdry k, h_bdry k_ref]
          exact normalized_arc_indicator hL k_ref idx₁ idx₂ k hidx_ne⟩

/-! ## 5. Tracing a simple graph path through refined non-vortex cells -/

private theorem traceSimplePath_seg_match {M : NodeMap}
    {cs : List Cell} (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    {P : Path} (hP_el : P.edges.length + 1 = P.verts.length)
    (nodeIdxs : List (Fin P.verts.length))
    (hmem_idx : ∀ idx : Fin P.verts.length, idx ∈ nodeIdxs ↔ M.IsNode P.verts[idx])
    (hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b])
    (nds : List ℕ) (hnds_len : nds.length = nodeIdxs.length)
    (hnds_get : ∀ (k : ℕ) (hk : k < nodeIdxs.length), nds[k]'(hnds_len ▸ hk) = P.verts[nodeIdxs[k]'hk])
    (m : ℕ) (hm : m = nodeIdxs.length - 1)
    (cellOf : Fin m → Fin cs.length)
    (hcellOf : ∀ k : Fin m,
      (∃ heP : (nodeIdxs[k.1]'(by omega)).1 < P.edges.length,
        P.edges[(nodeIdxs[k.1]'(by omega)).1]'heP ∈ cs[cellOf k].edges) ∧
      P.verts[nodeIdxs[k.1]'(by omega)] ∈ cs[cellOf k].ports ∧
      P.verts[nodeIdxs[k.1 + 1]'(by omega)] ∈ cs[cellOf k].ports)
    (Φ : List (Fin M.F)) (hΦ_len : Φ.length = m)
    (hΦ_get : ∀ (k : ℕ) (hk : k < m),
      Φ[k]'(hΦ_len.symm ▸ hk) =
        (refs (cellOf ⟨k, hk⟩)).chord (nds[k]'(by omega)) (nds[k + 1]'(by omega)))
    (p q : ℕ) (hp : p < q) (hq : q < P.verts.length)
    (hp_n : M.IsNode (P.verts[p]'(by omega))) (hq_n : M.IsNode (P.verts[q]'hq))
    (hmid : ∀ t (ht : p < t) (htq : t < q), ¬ M.IsNode (P.verts[t]'(by omega)))
    (i : Fin cs.length) (hpe : P.edges[p]'(by omega) ∈ cs[i].edges) :
    P.verts[p]'(by omega) ∈ cs[i].ports ∧ P.verts[q]'hq ∈ cs[i].ports ∧
    ∃ k : Fin Φ.length, Φ[k] = (refs i).chord (P.verts[p]'(by omega)) (P.verts[q]'hq) := by
  have hp_mem : (⟨p, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := (hmem_idx _).mpr hp_n
  have hq_mem : (⟨q, hq⟩ : Fin P.verts.length) ∈ nodeIdxs := (hmem_idx _).mpr hq_n
  obtain ⟨kp, hkp, hkp_eq⟩ := List.mem_iff_getElem.mp hp_mem
  obtain ⟨kq, hkq, hkq_eq⟩ := List.mem_iff_getElem.mp hq_mem
  have hkp_lt : kp < kq := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt
    · have : p = q := congrArg Fin.val (hkp_eq.symm.trans hkq_eq); omega
    · have hgt := hsorted ⟨kq, hkq⟩ ⟨kp, hkp⟩ hlt
      change (nodeIdxs[kq]'hkq).1 < (nodeIdxs[kp]'hkp).1 at hgt
      rw [hkp_eq, hkq_eq] at hgt; dsimp only at hgt; omega
  have hkq_eq_succ : kq = kp + 1 := by
    by_contra hne
    have hmid_lt1 := hsorted ⟨kp, hkp⟩ ⟨kp + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self kp))
    have hmid_lt2 := hsorted ⟨kp + 1, by omega⟩ ⟨kq, hkq⟩ (Fin.mk_lt_mk.mpr (by omega))
    change (nodeIdxs[kp]'hkp).1 < (nodeIdxs[kp + 1]'(by omega)).1 at hmid_lt1
    change (nodeIdxs[kp + 1]'(by omega)).1 < (nodeIdxs[kq]'hkq).1 at hmid_lt2
    rw [hkp_eq] at hmid_lt1; rw [hkq_eq] at hmid_lt2; dsimp only at hmid_lt1 hmid_lt2
    exact hmid (nodeIdxs[kp + 1]'(by omega)).1 hmid_lt1 hmid_lt2 ((hmem_idx _).mp (List.getElem_mem _))
  have hidx_q : nodeIdxs[kp + 1]'(by omega) = ⟨q, hq⟩ := by subst hkq_eq_succ; exact hkq_eq
  have hkp_m : kp < m := by omega
  have hcell_eq : cellOf ⟨kp, hkp_m⟩ = i := by
    obtain ⟨⟨heP_lt, heP_mem⟩, _, _⟩ := hcellOf ⟨kp, hkp_m⟩
    have he_eq : P.edges[(nodeIdxs[kp]'hkp).1]'heP_lt = P.edges[p]'(by omega) := by
      congr 1; exact congrArg Fin.val hkp_eq
    have h0 : P.edges[p]'(by omega) ∈ cs[cellOf ⟨kp, hkp_m⟩].edges := he_eq ▸ heP_mem
    obtain ⟨i₀, _, huniq⟩ := hcells_cov _ ⟨cs[i], List.getElem_mem i.2, hpe⟩
    exact (huniq _ h0).trans (huniq _ hpe).symm
  have h1 : nds[kp]'(by omega) = P.verts[p]'(by omega) := by
    rw [hnds_get kp hkp, Fin.getElem_fin]; congr 1; exact congrArg Fin.val hkp_eq
  have h2 : nds[kp + 1]'(by omega) = P.verts[q]'hq := by
    rw [hnds_get (kp + 1) (by omega), Fin.getElem_fin]; congr 1; exact congrArg Fin.val hidx_q
  have hp_v : P.verts[nodeIdxs[kp]'hkp] = P.verts[p]'(by omega) := by
    rw [Fin.getElem_fin]; congr 1; exact congrArg Fin.val hkp_eq
  have hq_v : P.verts[nodeIdxs[kp + 1]'(by omega)] = P.verts[q]'hq := by
    rw [Fin.getElem_fin]; congr 1; exact congrArg Fin.val hidx_q
  have hcs : cs[cellOf ⟨kp, hkp_m⟩] = cs[i] := congrArg (fun j : Fin cs.length => cs[j]) hcell_eq
  have hp_port : P.verts[p]'(by omega) ∈ cs[i].ports := by
    have h0 := (hcellOf ⟨kp, hkp_m⟩).2.1
    rw [hcs, hp_v] at h0; exact h0
  have hq_port : P.verts[q]'hq ∈ cs[i].ports := by
    have h0 := (hcellOf ⟨kp, hkp_m⟩).2.2
    rw [hcs, hq_v] at h0; exact h0
  refine ⟨hp_port, hq_port, ⟨kp, hΦ_len.symm ▸ hkp_m⟩, ?_⟩
  have hΦk' := hΦ_get kp hkp_m
  have hch_eq : (refs (cellOf ⟨kp, hkp_m⟩)).chord (P.verts[p]'(by omega)) (P.verts[q]'hq) =
      (refs i).chord (P.verts[p]'(by omega)) (P.verts[q]'hq) :=
    congrArg (fun j : Fin cs.length => (refs j).chord (P.verts[p]'(by omega)) (P.verts[q]'hq)) hcell_eq
  rw [Fin.getElem_fin, hΦk', h1, h2, hch_eq]

/-- Trace a simple path `P` in `G` (starting and ending at nodes of a valid `NodeMap` `M`, with
`2 ≤ P.verts.length` and all edges owned by refined non-vortex cells `cs`) into a simple chord
flag-path `Φ` in `M` with exact endpoint labels, pairwise distinct vertices (including the final
endpoint `t0 Φ[last]`), pairwise distinct edges, and consecutive vertex links. -/
public theorem traceSimplePath_in_cells {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {cs : List Cell} (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_node_port : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (hchords_disj : ∀ i j : Fin cs.length, i ≠ j →
      ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs i).chord a b) ((refs j).chord a' b'))
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_len : 2 ≤ P.verts.length)
    (hfirst_node : M.IsNode P.first) (hlast_node : M.IsNode P.last)
    (hP_edges : ∀ e ∈ P.edges, ∃ c ∈ cs, e ∈ c.edges) :
    ∃ (Φ : List (Fin M.F)) (nds : List ℕ) (_hΦ_pos : 0 < Φ.length)
      (hnds_len : nds.length = Φ.length + 1),
      nds.Nodup ∧
      nds.head? = some P.first ∧
      nds.getLast? = some P.last ∧
      (∀ v, v ∈ nds ↔ v ∈ P.verts ∧ M.IsNode v) ∧
      (∀ k : Fin Φ.length,
        M.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
        M.lab (M.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
        ∃ i : Fin cs.length,
          (∃ e ∈ P.edges, e ∈ cs[i].edges) ∧
          nds[k.1]'(by omega) ∈ cs[i].ports ∧
          nds[k.1 + 1]'(by omega) ∈ cs[i].ports ∧
          Φ[k] = (refs i).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))) ∧
      (∀ a b : Fin Φ.length, a ≠ b → ¬ M.SameVertex Φ[a] Φ[b]) ∧
      (∀ a : Fin Φ.length, ¬ M.SameVertex Φ[a] (M.t0 (Φ[Φ.length - 1]'(by omega)))) ∧
      (∀ a b : Fin Φ.length, a ≠ b → ¬ M.SameEdge Φ[a] Φ[b]) ∧
      (∀ a : Fin Φ.length, ∀ ha : a.1 + 1 < Φ.length, M.SameVertex (M.t0 Φ[a]) (Φ[a.1 + 1]'ha)) ∧
      nds.Sublist P.verts ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P.verts.length),
        M.IsNode (P.verts[p]'(by omega)) → M.IsNode (P.verts[q]'hq) →
        (∀ t (ht : p < t) (htq : t < q), ¬ M.IsNode (P.verts[t]'(by omega))) →
        ∀ (i : Fin cs.length), P.edges[p]'(by have := hP.2.2.1; omega) ∈ cs[i].edges →
          P.verts[p]'(by omega) ∈ cs[i].ports ∧ P.verts[q]'hq ∈ cs[i].ports ∧
          ∃ k : Fin Φ.length, Φ[k] = (refs i).chord (P.verts[p]'(by omega)) (P.verts[q]'hq)) := by
  classical
  let nodeIdxs : List (Fin P.verts.length) :=
    (List.finRange P.verts.length).filter fun idx => decide (M.IsNode P.verts[idx])
  have hmem_idx : ∀ idx : Fin P.verts.length, idx ∈ nodeIdxs ↔ M.IsNode P.verts[idx] := fun idx => by
    simp [nodeIdxs]
  have h0_mem : (⟨0, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]
    have hf : P.verts[0]'(by omega) = P.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hf.symm ▸ hfirst_node
  have hlast_mem : (⟨P.verts.length - 1, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs := by
    rw [hmem_idx]
    have hl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hl.symm ▸ hlast_node
  have hsorted : ∀ a b : Fin nodeIdxs.length, a < b → nodeIdxs[a] < nodeIdxs[b] := by
    have hpw : (List.finRange P.verts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_n := hpw.sublist (List.filter_sublist : nodeIdxs.Sublist _)
    rw [List.pairwise_iff_getElem] at hpw_n
    intro a b hab; exact hpw_n a.1 b.1 a.2 b.2 hab
  have hlen2 : 2 ≤ nodeIdxs.length := by
    obtain ⟨i0, hi0, h0eq⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨il, hil, hleq⟩ := List.mem_iff_getElem.mp hlast_mem
    have hne : i0 ≠ il := by
      intro h; subst h
      have := h0eq.symm.trans hleq
      have : (0 : ℕ) = P.verts.length - 1 := congrArg Fin.val this
      omega
    omega
  have hfirst_idx : nodeIdxs[0]'(by omega) = ⟨0, by omega⟩ := by
    obtain ⟨i0, hi0, h0eq⟩ := List.mem_iff_getElem.mp h0_mem
    by_cases h0 : i0 = 0
    · subst h0; exact h0eq
    · have hlt := hsorted ⟨0, by omega⟩ ⟨i0, hi0⟩ (by exact Fin.mk_lt_mk.mpr (by omega))
      change (nodeIdxs[0]'(by omega)).1 < (nodeIdxs[i0]'hi0).1 at hlt
      rw [h0eq] at hlt; dsimp only at hlt; omega
  have hlast_idx : nodeIdxs[nodeIdxs.length - 1]'(by omega) = ⟨P.verts.length - 1, by omega⟩ := by
    obtain ⟨il, hil, hleq⟩ := List.mem_iff_getElem.mp hlast_mem
    by_cases hl : il = nodeIdxs.length - 1
    · subst hl; exact hleq
    · have hlt := hsorted ⟨il, hil⟩ ⟨nodeIdxs.length - 1, by omega⟩ (by exact Fin.mk_lt_mk.mpr (by omega))
      change (nodeIdxs[il]'hil).1 < (nodeIdxs[nodeIdxs.length - 1]'(by omega)).1 at hlt
      rw [hleq] at hlt; dsimp only at hlt
      have := (nodeIdxs[nodeIdxs.length - 1]'(by omega)).2; omega
  let nds : List ℕ := nodeIdxs.map fun idx => P.verts[idx]
  have hnds_len' : nds.length = nodeIdxs.length := List.length_map _
  have hnds_nd : nds.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have h1 : P.verts[nodeIdxs[a.1]'(hnds_len' ▸ a.2)] = P.verts[nodeIdxs[b.1]'(hnds_len' ▸ b.2)] := by
      simpa only [nds, List.getElem_map] using hab
    have h2 : (nodeIdxs[a.1]'(hnds_len' ▸ a.2)).1 = (nodeIdxs[b.1]'(hnds_len' ▸ b.2)).1 :=
      (List.Nodup.getElem_inj_iff hP.2.1).mp h1
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hsorted ⟨a.1, hnds_len' ▸ a.2⟩ ⟨b.1, hnds_len' ▸ b.2⟩ hlt
      change (nodeIdxs[a.1]'(hnds_len' ▸ a.2)).1 < (nodeIdxs[b.1]'(hnds_len' ▸ b.2)).1 at this; omega
    · have := hsorted ⟨b.1, hnds_len' ▸ b.2⟩ ⟨a.1, hnds_len' ▸ a.2⟩ hgt
      change (nodeIdxs[b.1]'(hnds_len' ▸ b.2)).1 < (nodeIdxs[a.1]'(hnds_len' ▸ a.2)).1 at this; omega
  -- Between consecutive node indices `p = nodeIdxs[k]` and `q = nodeIdxs[k + 1]`, all edges share one cell!
  have hseg_cell : ∀ k (hk : k + 1 < nodeIdxs.length),
      ∃ i : Fin cs.length,
        (∃ (heP : (nodeIdxs[k]'(by omega)).1 < P.edges.length), P.edges[(nodeIdxs[k]'(by omega)).1]'heP ∈ cs[i].edges) ∧
        P.verts[nodeIdxs[k]'(by omega)] ∈ cs[i].ports ∧
        P.verts[nodeIdxs[k + 1]'hk] ∈ cs[i].ports := by
    intro k hk
    let p := (nodeIdxs[k]'(by omega)).1
    let q := (nodeIdxs[k + 1]'hk).1
    have hpq : p < q := hsorted ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hq_lt : q < P.verts.length := (nodeIdxs[k + 1]'hk).2
    have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
    have hp_e : p < P.edges.length := by omega
    obtain ⟨i, hi_mem, hi_uniq⟩ := hcells_cov (P.edges[p]'hp_e) (hP_edges _ (List.getElem_mem hp_e))
    -- Induction on `t` with `p ≤ t < q`: every edge `P.edges[t]` belongs to `cs[i]`!
    have hall_t : ∀ d (hd : p + d < q), P.edges[p + d]'(by omega) ∈ cs[i].edges := by
      intro d
      induction d with
      | zero => intro _; simpa using hi_mem
      | succ d ihd =>
        intro hd
        have he_prev := ihd (by omega)
        have hlt_cur : p + d + 1 < P.edges.length := by omega
        obtain ⟨i', hi'_mem, _⟩ := hcells_cov (P.edges[p + d + 1]'hlt_cur) (hP_edges _ (List.getElem_mem hlt_cur))
        by_cases hsame : i' = i
        · exact hsame ▸ hi'_mem
        · exfalso
          obtain ⟨hlt1, hv1a, hv1b⟩ := hcells_edges _ (List.getElem_mem i.2) _ he_prev
          obtain ⟨hlt2, hv2a, hv2b⟩ := hcells_edges _ (List.getElem_mem i'.2) _ hi'_mem
          obtain ⟨_, _, hJ1⟩ := hP.2.2.2.2 ⟨p + d, by omega⟩
          obtain ⟨_, _, hJ2⟩ := hP.2.2.2.2 ⟨p + d + 1, hlt_cur⟩
          simp only [Fin.getElem_fin] at hJ1 hJ2
          rw [List.getD_eq_getElem _ _ (by omega : p + d < P.verts.length),
              List.getD_eq_getElem _ _ (by omega : p + d + 1 < P.verts.length)] at hJ1
          rw [List.getD_eq_getElem _ _ (by omega : p + d + 1 < P.verts.length),
              List.getD_eq_getElem _ _ (by omega : p + d + 1 + 1 < P.verts.length)] at hJ2
          have hw_i : P.verts[p + d + 1]'(by omega) ∈ cs[i].verts := by
            rcases hJ1 with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hv1b; exact h1 ▸ hv1a
          have hw_i' : P.verts[p + d + 1]'(by omega) ∈ cs[i'].verts := by
            rcases hJ2 with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv2a; exact h2 ▸ hv2b
          have hw_node : M.IsNode (P.verts[p + d + 1]'(by omega)) :=
            hcells_shared i' i hsame _ hw_i' hw_i
          have hw_in : (⟨p + d + 1, by omega⟩ : Fin P.verts.length) ∈ nodeIdxs :=
            (hmem_idx _).mpr hw_node
          obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hw_in
          by_cases hrk : r ≤ k
          · rcases eq_or_lt_of_le hrk with rfl | hlt
            · have : p + d + 1 = p := congrArg Fin.val hreq.symm; omega
            · have hlt' := hsorted ⟨r, hr⟩ ⟨k, by omega⟩ hlt
              change (nodeIdxs[r]'hr).1 < p at hlt'
              rw [hreq] at hlt'; dsimp only at hlt'; omega
          · by_cases hrk1 : r = k + 1
            · subst hrk1; have : p + d + 1 = q := congrArg Fin.val hreq.symm; omega
            · have hlt' := hsorted ⟨k + 1, hk⟩ ⟨r, hr⟩ (Fin.mk_lt_mk.mpr (by omega))
              change q < (nodeIdxs[r]'hr).1 at hlt'
              rw [hreq] at hlt'; dsimp only at hlt'; omega
    -- First vertex `P.verts[p]` is in `cs[i].ports` and last vertex `P.verts[q]` is in `cs[i].ports`:
    have hp_vert : P.verts[p]'(by omega) ∈ cs[i].verts := by
      obtain ⟨_, hv1, hv2⟩ := hcells_edges _ (List.getElem_mem i.2) _ hi_mem
      obtain ⟨_, _, hJ⟩ := hP.2.2.2.2 ⟨p, hp_e⟩
      simp only [Fin.getElem_fin] at hJ
      rw [List.getD_eq_getElem _ _ (by omega : p < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : p + 1 < P.verts.length)] at hJ
      rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv1; exact h2 ▸ hv2
    have hq_vert : P.verts[q]'hq_lt ∈ cs[i].verts := by
      have he_last := hall_t (q - 1 - p) (by omega)
      have heq_idx : p + (q - 1 - p) = q - 1 := by omega
      obtain ⟨_, hv1, hv2⟩ := hcells_edges _ (List.getElem_mem i.2) _ he_last
      obtain ⟨_, _, hJ⟩ := hP.2.2.2.2 ⟨p + (q - 1 - p), by omega⟩
      simp only [Fin.getElem_fin] at hJ
      rw [List.getD_eq_getElem _ _ (by omega : p + (q - 1 - p) < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : p + (q - 1 - p) + 1 < P.verts.length)] at hJ
      have hqv : P.verts[p + (q - 1 - p) + 1]'(by omega) = P.verts[q]'hq_lt := by congr 1; omega
      rw [hqv] at hJ
      rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hv2; exact h1 ▸ hv1
    have hp_node : M.IsNode P.verts[nodeIdxs[k]'(by omega)] := (hmem_idx _).mp (List.getElem_mem _)
    have hq_node : M.IsNode P.verts[nodeIdxs[k + 1]'hk] := (hmem_idx _).mp (List.getElem_mem _)
    exact ⟨i, ⟨hp_e, hi_mem⟩,
      hcells_node_port _ (List.getElem_mem i.2) _ hp_vert hp_node,
      hcells_node_port _ (List.getElem_mem i.2) _ hq_vert hq_node⟩
  -- Build `Φ` of length `nodeIdxs.length - 1`:
  let m := nodeIdxs.length - 1
  have hm_pos : 0 < m := by omega
  have hcellOf_exists : ∃ cellOf : Fin m → Fin cs.length,
      ∀ k : Fin m,
        (∃ (heP : (nodeIdxs[k.1]'(by omega)).1 < P.edges.length), P.edges[(nodeIdxs[k.1]'(by omega)).1]'heP ∈ cs[cellOf k].edges) ∧
        P.verts[nodeIdxs[k.1]'(by omega)] ∈ cs[cellOf k].ports ∧
        P.verts[nodeIdxs[k.1 + 1]'(by omega)] ∈ cs[cellOf k].ports :=
    ⟨fun k => (hseg_cell k.1 (by omega)).choose, fun k => (hseg_cell k.1 (by omega)).choose_spec⟩
  obtain ⟨cellOf, hcellOf⟩ := hcellOf_exists
  let Φ : List (Fin M.F) := List.ofFn fun k : Fin m =>
    (refs (cellOf k)).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega))
  have hΦ_len : Φ.length = m := List.length_ofFn
  have hΦ_props : ∀ k : Fin Φ.length,
      M.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
      M.lab (M.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)) ∧
      ∃ i : Fin cs.length,
        (∃ e ∈ P.edges, e ∈ cs[i].edges) ∧
        nds[k.1]'(by omega) ∈ cs[i].ports ∧
        nds[k.1 + 1]'(by omega) ∈ cs[i].ports ∧
        Φ[k] = (refs i).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega)) := by
    intro k
    have hk' : k.1 < m := hΦ_len ▸ k.2
    let kf : Fin m := ⟨k.1, hk'⟩
    obtain ⟨⟨heP_lt, heP_mem⟩, ha_p0, hb_p0⟩ := hcellOf kf
    have ha_eq : nds[k.1]'(by omega) = P.verts[nodeIdxs[k.1]'(by omega)] := by simp [nds]
    have hb_eq : nds[k.1 + 1]'(by omega) = P.verts[nodeIdxs[k.1 + 1]'(by omega)] := by simp [nds]
    have ha_p : nds[k.1]'(by omega) ∈ cs[cellOf kf].ports := ha_eq.symm ▸ ha_p0
    have hb_p : nds[k.1 + 1]'(by omega) ∈ cs[cellOf kf].ports := hb_eq.symm ▸ hb_p0
    have hne : nds[k.1]'(by omega) ≠ nds[k.1 + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; omega
    have hΦk : Φ[k] = (refs (cellOf kf)).chord (nds[k.1]'(by omega)) (nds[k.1 + 1]'(by omega)) := by
      simp [Φ, kf]
    have hlab := (refs (cellOf kf)).chord_lab _ ha_p _ hb_p hne
    exact ⟨hΦk ▸ hlab.1, hΦk ▸ hlab.2, cellOf kf, ⟨_, List.getElem_mem heP_lt, heP_mem⟩, ha_p, hb_p, hΦk⟩
  refine ⟨Φ, nds, by omega, by omega, hnds_nd, ?_, ?_, ?_, hΦ_props, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < nds.length)]
    congr 1; simp only [nds, List.getElem_map, hfirst_idx]
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : nds.length - 1 < nds.length)]
    congr 1; simp only [nds, List.getElem_map, List.length_map, hlast_idx]
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  · intro v; constructor
    · intro hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv
      exact ⟨List.getElem_mem idx.2, (hmem_idx idx).mp hidx⟩
    · rintro ⟨hvP, hvN⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hvP
      exact List.mem_map.mpr ⟨⟨q, hq⟩, (hmem_idx ⟨q, hq⟩).mpr hvN, rfl⟩
  · intro a b hab hsv
    have h1 := (hΦ_props a).1
    have h2 := (hΦ_props b).1
    have hlab_eq := h1.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans h2)
    exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hnds_nd).mp (Option.some.inj hlab_eq)))
  · intro a hsv
    have h1 := (hΦ_props a).1
    have h2 := (hΦ_props ⟨Φ.length - 1, by omega⟩).2.1
    have hlab_eq := h1.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans h2)
    have heq := (List.Nodup.getElem_inj_iff hnds_nd).mp (Option.some.inj hlab_eq)
    dsimp only at heq; omega
  · intro a b hab hse
    obtain ⟨_, _, ia, _, ha1, ha2, hΦa⟩ := hΦ_props a
    obtain ⟨_, _, ib, _, hb1, hb2, hΦb⟩ := hΦ_props b
    have hnea : nds[a.1]'(by omega) ≠ nds[a.1 + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; omega
    have hneb : nds[b.1]'(by omega) ≠ nds[b.1 + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; omega
    rw [hΦa, hΦb] at hse
    by_cases hci : ia = ib
    · subst hci
      rcases ((refs ia).chord_sameEdge_iff _ ha1 _ ha2 hnea _ hb1 _ hb2 hneb).mp hse with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hnds_nd).mp h1))
      · have he1 := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
        have he2 := (List.Nodup.getElem_inj_iff hnds_nd).mp h2
        omega
    · exact hchords_disj ia ib hci _ ha1 _ ha2 hnea _ hb1 _ hb2 hneb hse
  · intro a ha
    have h1 := (hΦ_props a).2.1
    have h2 := (hΦ_props ⟨a.1 + 1, ha⟩).1
    exact hM.2.2 _ _ _ h1 h2
  · have hfin : (List.finRange P.verts.length).map (fun idx => P.verts[idx]) = P.verts :=
      List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
    rw [← hfin]
    exact (List.filter_sublist : nodeIdxs.Sublist _).map _
  · exact fun p q hp hq hp_n hq_n hmid i hpe =>
      traceSimplePath_seg_match refs hcells_cov hP.2.2.1 nodeIdxs hmem_idx hsorted
        nds hnds_len' (fun k hk => by simp [nds]) m rfl cellOf hcellOf Φ hΦ_len
        (fun k hk => by simp [Φ]) p q hp hq hp_n hq_n hmid i hpe

end

end MinorDecomp
