module

public import MinorDecomp.Nest.ChildCylinder
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lifting `CellRefinement`s and inner cycles across `NodeMap.splitSide` (`SplitCellRef`)

Provides reusable primitives for cutting a sphere `NodeMap` along a simple cycle `Γ` via
`NodeMap.splitSide` (used by `Lemma107PlanarSplit`, `Lemma107Crosscap`, `Lemma107Handle`, and
`Lemma108`):

1. `Map.onChosenSide_of_sameFace` and `Map.splitSide_sameEdge_iff`.
2. `CellRefinement.splitSide`: lifts any `CellRefinement M c` whose `faceA` and `faceB` both lie
   on `onChosenSide M.toMap Γ side` into `M.splitSide hM hχ Γ hΓ side`.
3. `NodeMap.splitSide_cell_appearsAround`: certifies `AppearsAround` for any `≤ 3`-terminal cell
   whose `faceA` lies on `onChosenSide M.toMap Γ side` (including 2-terminal boundary cells whose
   `faceB` was cut away).
4. `NodeMap.splitSide_liftCycle_props`: lifts a simple cycle `Γ'` strictly inside
   `onChosenSide M.toMap Γ side` to a simple cycle `ΓS` in `M.splitSide`, preserving `IsCycle`,
   `OnCycle`, `SameFaceSide`, labels, and boundary-face side.
-/

namespace MinorDecomp

public section

/-- `onChosenSide M C side` is invariant under `M.SameFace`. -/
theorem Map.onChosenSide_of_sameFace {M : Map} {C : List (Fin M.F)} {side a b : Fin M.F}
    (hsf : M.SameFace a b) :
    onChosenSide M C side a ↔ onChosenSide M C side b := by
  have hsfs : M.SameFaceSide C a b := (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
  exact ⟨fun ha => Relation.EqvGen.trans _ a _ hsfs.symm ha,
    fun hb => Relation.EqvGen.trans _ b _ hsfs hb⟩

/-- `SameEdge` in `M.splitSide` corresponds exactly to `SameEdge` on `splitOut` in `M`. -/
theorem Map.splitSide_sameEdge_iff {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {side : Fin M.F}
    (a b : Fin (M.splitSide hM hχ C hC side).F) :
    (M.splitSide hM hχ C hC side).SameEdge a b ↔
      M.SameEdge (M.splitOut hM hχ C hC side a) (M.splitOut hM hχ C hC side b) := by
  have hS := Map.splitSide_isClosed (side := side) hM hχ hC
  rw [(M.splitSide hM hχ C hC side).sameEdge_iff hS, M.sameEdge_iff hM]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Map.splitSide_t0_out hM hχ hC a))
    · exact Or.inr (Or.inr (Or.inl (Map.splitSide_t2_out hM hχ hC a)))
    · rw [Map.splitSide_t0_out, Map.splitSide_t2_out]; exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h | h | h | h)
    · exact Or.inl (Map.splitOut_injective hM hχ hC h)
    · exact Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t0_out hM hχ hC a).symm)))
    · exact Or.inr (Or.inr (Or.inl (Map.splitOut_injective hM hχ hC (h.trans (Map.splitSide_t2_out hM hχ hC a).symm))))
    · exact Or.inr (Or.inr (Or.inr (Map.splitOut_injective hM hχ hC
        (h.trans (by rw [Map.splitSide_t0_out, Map.splitSide_t2_out])))))

/-- Any `≤ 3`-terminal cell whose `faceA` lies on `onChosenSide M.toMap Γ side` satisfies
`AppearsAround` at `splitIn ref.faceA` in `M.splitSide` (even if `faceB` is on the other side,
which happens for 2-terminal boundary cells). -/
theorem NodeMap.splitSide_cell_appearsAround {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c)
    (hle : c.ports.length ≤ 3) (hnd : c.ports.Nodup)
    (hA : onChosenSide M.toMap Γ side ref.faceA) :
    (M.splitSide hM hχ Γ hΓ side).AppearsAround
      (M.toMap.splitIn hM.1 hχ Γ hΓ side ref.faceA (Or.inl hA)) c.ports := by
  have hS := NodeMap.splitSide_isValid (side := side) hM hχ hΓ
  refine NodeMap.appearsAround_of_ports_le_three hS hle hnd fun p hp => ?_
  obtain ⟨z, hfz, hlz⟩ := ref.port_in_faceA p hp
  have hz_in : onChosenSide M.toMap Γ side z := (Map.onChosenSide_of_sameFace hfz).mpr hA
  refine ⟨M.toMap.splitIn hM.1 hχ Γ hΓ side z (Or.inl hz_in), ?_, ?_⟩
  · exact (Map.splitSide_sameFace_inSide hM.1 hχ hΓ
      (by rw [Map.splitOut_splitIn]; exact hA)).mpr
      (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hfz.symm)
  · change M.lab (M.toMap.splitOut hM.1 hχ Γ hΓ side (M.toMap.splitIn hM.1 hχ Γ hΓ side z (Or.inl hz_in))) = some p
    rw [Map.splitOut_splitIn]; exact hlz

/-- Lift a `CellRefinement M c` into `M.splitSide hM hχ Γ hΓ side` whenever both `faceA` and
`faceB` lie on `onChosenSide M.toMap Γ side`. -/
noncomputable def CellRefinement.splitSide {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c)
    (hA : onChosenSide M.toMap Γ side ref.faceA)
    (hB : onChosenSide M.toMap Γ side ref.faceB) :
    CellRefinement (M.splitSide hM hχ Γ hΓ side) c := by
  let S := M.splitSide hM hχ Γ hΓ side
  let inS := M.toMap.splitIn hM.1 hχ Γ hΓ side
  let outS := M.toMap.splitOut hM.1 hχ Γ hΓ side
  let fA : Fin S.F := inS ref.faceA (Or.inl hA)
  let fB : Fin S.F := inS ref.faceB (Or.inl hB)
  have hch_in : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → onChosenSide M.toMap Γ side (ref.chord a b) :=
    fun a ha b hb hab => (Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA
  classical
  let ch : ℕ → ℕ → Fin S.F := fun a b =>
    if h : a ∈ c.ports ∧ b ∈ c.ports ∧ a ≠ b then
      inS (ref.chord a b) (Or.inl (hch_in a h.1 b h.2.1 h.2.2))
    else fA
  refine {
    faceA := fA
    faceB := fB
    chord := ch
    faceB_eq_of_ne_two := fun hne => by
      apply Map.splitOut_injective hM.1 hχ hΓ
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn]
      exact ref.faceB_eq_of_ne_two hne
    faceA_ne_faceB_of_two := fun h2 hsf => by
      have hsfM := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ
        (by rw [Map.splitOut_splitIn]; exact hA)).mp hsf
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsfM
      exact ref.faceA_ne_faceB_of_two h2 hsfM
    port_in_faceA := fun p hp => by
      obtain ⟨z, hfz, hlz⟩ := ref.port_in_faceA p hp
      have hz_in : onChosenSide M.toMap Γ side z := (Map.onChosenSide_of_sameFace hfz).mpr hA
      refine ⟨inS z (Or.inl hz_in), ?_, ?_⟩
      · exact (Map.splitSide_sameFace_inSide hM.1 hχ hΓ
          (by rw [Map.splitOut_splitIn]; exact hz_in)).mpr
          (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hfz)
      · change M.lab (outS (inS z (Or.inl hz_in))) = some p
        exact (congrArg M.lab (Map.splitOut_splitIn hM.1 hχ hΓ z (Or.inl hz_in))).trans hlz
    port_in_faceB := fun p hp => by
      obtain ⟨z, hfz, hlz⟩ := ref.port_in_faceB p hp
      have hz_in : onChosenSide M.toMap Γ side z := (Map.onChosenSide_of_sameFace hfz).mpr hB
      refine ⟨inS z (Or.inl hz_in), ?_, ?_⟩
      · exact (Map.splitSide_sameFace_inSide hM.1 hχ hΓ
          (by rw [Map.splitOut_splitIn]; exact hz_in)).mpr
          (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hfz)
      · change M.lab (outS (inS z (Or.inl hz_in))) = some p
        exact (congrArg M.lab (Map.splitOut_splitIn hM.1 hχ hΓ z (Or.inl hz_in))).trans hlz
    chord_lab := fun a ha b hb hab => by
      have hcond : a ∈ c.ports ∧ b ∈ c.ports ∧ a ≠ b := ⟨ha, hb, hab⟩
      have hch_eq : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left hcond
      have hlab := ref.chord_lab a ha b hb hab
      constructor
      · change M.lab (outS (ch a b)) = some a
        exact (congrArg M.lab (hch_eq ▸ Map.splitOut_splitIn hM.1 hχ hΓ _ _)).trans hlab.1
      · change M.lab (outS (S.t0 (ch a b))) = some b
        exact (congrArg M.lab ((Map.splitSide_t0_out hM.1 hχ hΓ _).trans
          (congrArg M.t0 (hch_eq ▸ Map.splitOut_splitIn hM.1 hχ hΓ _ _)))).trans hlab.2
    chord_t0 := fun a ha b hb hab => by
      have heq1 : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left ⟨ha, hb, hab⟩
      have heq2 : ch b a = inS (ref.chord b a) (Or.inl (hch_in b hb a ha hab.symm)) := dite_eq_left ⟨hb, ha, hab.symm⟩
      apply Map.splitOut_injective hM.1 hχ hΓ
      have ht0_out : M.toMap.splitOut hM.1 hχ Γ hΓ side ((M.splitSide hM hχ Γ hΓ side).t0 (ch a b)) =
          M.t0 (M.toMap.splitOut hM.1 hχ Γ hΓ side (ch a b)) := Map.splitSide_t0_out hM.1 hχ hΓ (ch a b)
      rw [ht0_out, heq1, heq2, Map.splitOut_splitIn, Map.splitOut_splitIn]
      exact ref.chord_t0 a ha b hb hab
    chord_sameFace_faceA := fun a ha b hb hab => by
      have hcond : a ∈ c.ports ∧ b ∈ c.ports ∧ a ≠ b := ⟨ha, hb, hab⟩
      have hch_eq : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left hcond
      rw [hch_eq]
      exact (Map.splitSide_sameFace_inSide hM.1 hχ hΓ
        (by rw [Map.splitOut_splitIn]; exact hch_in a ha b hb hab)).mpr
        (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact ref.chord_sameFace_faceA a ha b hb hab)
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      have hcond : a ∈ c.ports ∧ b ∈ c.ports ∧ a ≠ b := ⟨ha, hb, hab⟩
      have hch_eq : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left hcond
      have hsfM := ref.chord_t2_faceB_of_two h2 a ha b hb hab
      have ht2_in : onChosenSide M.toMap Γ side (M.t2 (ref.chord a b)) :=
        (Map.onChosenSide_of_sameFace hsfM).mpr hB
      have ht2_out : M.toMap.splitOut hM.1 hχ Γ hΓ side
          ((M.splitSide hM hχ Γ hΓ side).t2 (inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)))) =
          M.t2 (ref.chord a b) :=
        (Map.splitSide_t2_out hM.1 hχ hΓ _).trans (congrArg M.t2 (Map.splitOut_splitIn hM.1 hχ hΓ _ _))
      have hfB_out : M.toMap.splitOut hM.1 hχ Γ hΓ side fB = ref.faceB := Map.splitOut_splitIn hM.1 hχ hΓ _ _
      rw [hch_eq]
      exact (Map.splitSide_sameFace_inSide hM.1 hχ hΓ (ht2_out.symm ▸ ht2_in)).mpr
        (ht2_out.symm ▸ hfB_out.symm ▸ hsfM)
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
      have heq1 : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left ⟨ha, hb, hab⟩
      have heq2 : ch a' b' = inS (ref.chord a' b') (Or.inl (hch_in a' ha' b' hb' hab')) := dite_eq_left ⟨ha', hb', hab'⟩
      rw [heq1, heq2]
      change (M.toMap.splitSide hM.1 hχ Γ hΓ side).SameEdge _ _ ↔ _
      rw [Map.splitSide_sameEdge_iff hM.1 hχ hΓ, Map.splitOut_splitIn, Map.splitOut_splitIn]
      exact ref.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab'
    tri_boundary := fun h3 z hsf => by
      have hfA_out : M.toMap.splitOut hM.1 hχ Γ hΓ side fA = ref.faceA := Map.splitOut_splitIn hM.1 hχ hΓ _ _
      have hsfM := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ (hfA_out.symm ▸ hA)).mp hsf.symm
      rw [hfA_out] at hsfM
      obtain ⟨a, ha, b, hb, hab, hse⟩ := ref.tri_boundary h3 (outS z) hsfM.symm
      have heq1 : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left ⟨ha, hb, hab⟩
      refine ⟨a, ha, b, hb, hab, ?_⟩
      rw [heq1]
      exact (Map.splitSide_sameEdge_iff hM.1 hχ hΓ z _).mpr (by rw [Map.splitOut_splitIn]; exact hse)
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      have heq1 : ch a b = inS (ref.chord a b) (Or.inl (hch_in a ha b hb hab)) := dite_eq_left ⟨ha, hb, hab⟩
      have hfA_out : M.toMap.splitOut hM.1 hχ Γ hΓ side fA = ref.faceA := Map.splitOut_splitIn hM.1 hχ hΓ _ _
      have ht2_out : M.toMap.splitOut hM.1 hχ Γ hΓ side
          ((M.splitSide hM hχ Γ hΓ side).t2 (ch a b)) = M.t2 (ref.chord a b) :=
        (Map.splitSide_t2_out hM.1 hχ hΓ _).trans (congrArg M.t2 (heq1 ▸ Map.splitOut_splitIn hM.1 hχ hΓ _ _))
      have hsfM := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ (hfA_out.symm ▸ hA)).mp hsf.symm
      rw [hfA_out, ht2_out] at hsfM
      exact ref.tri_t2_ne h3 a ha b hb hab hsfM.symm
  }

theorem CellRefinement.splitSide_faceA {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c)
    (hA : onChosenSide M.toMap Γ side ref.faceA)
    (hB : onChosenSide M.toMap Γ side ref.faceB) :
    (ref.splitSide hM hχ hΓ hA hB).faceA = M.toMap.splitIn hM.1 hχ Γ hΓ side ref.faceA (Or.inl hA) := by
  rfl

theorem CellRefinement.splitSide_faceB {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c)
    (hA : onChosenSide M.toMap Γ side ref.faceA)
    (hB : onChosenSide M.toMap Γ side ref.faceB) :
    (ref.splitSide hM hχ hΓ hA hB).faceB = M.toMap.splitIn hM.1 hχ Γ hΓ side ref.faceB (Or.inl hB) := by
  rfl

theorem CellRefinement.splitSide_chord {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c)
    (hA : onChosenSide M.toMap Γ side ref.faceA)
    (hB : onChosenSide M.toMap Γ side ref.faceB)
    {a b : ℕ} (ha : a ∈ c.ports) (hb : b ∈ c.ports) (hab : a ≠ b) :
    (ref.splitSide hM hχ hΓ hA hB).chord a b =
      M.toMap.splitIn hM.1 hχ Γ hΓ side (ref.chord a b)
        (Or.inl ((Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA)) := by
  dsimp only [CellRefinement.splitSide]
  exact dite_eq_left ⟨ha, hb, hab⟩

/-- Lifting a simple cycle `Γ'` whose flags and mirror flags all lie on `onChosenSide M.toMap Γ side`
into `S := M.splitSide hM hχ Γ hΓ side`: preserves `IsCycle`, `OnCycle`, `SameFaceSide`, labels,
and connects the cut boundary face `splitBdryFlag` to `normCycleFlag 0` off `ΓS`. -/
theorem NodeMap.splitSide_liftCycle_props {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {side : Fin M.F}
    {Γ' : List (Fin M.F)} (hΓ' : M.IsCycle Γ')
    (hIn : ∀ c ∈ Γ', onChosenSide M.toMap Γ side c ∧ onChosenSide M.toMap Γ side (M.t2 c)) :
    let S := M.splitSide hM hχ Γ hΓ side
    let ΓS : List (Fin S.F) :=
      Γ'.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ hΓ side c (Or.inl (hIn c hc).1)) (fun _ h => h)
    S.IsCycle ΓS ∧
    (ΓS.map S.lab = Γ'.map M.lab) ∧
    (∀ z : Fin S.F, S.OnCycle ΓS z ↔ M.OnCycle Γ' (M.toMap.splitOut hM.1 hχ Γ hΓ side z)) ∧
    (∀ (a b : Fin M.F) (ha : onChosenSide M.toMap Γ side a) (hb : onChosenSide M.toMap Γ side b),
      S.SameFaceSide ΓS (M.toMap.splitIn hM.1 hχ Γ hΓ side a (Or.inl ha))
        (M.toMap.splitIn hM.1 hχ Γ hΓ side b (Or.inl hb)) ↔ M.SameFaceSide Γ' a b) ∧
    (∀ (c0 : Fin M.F) (hc0_in : onChosenSide M.toMap Γ side c0),
      M.toMap.splitOut hM.1 hχ Γ hΓ side (M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side) = M.t2 c0 →
      S.SameFaceSide ΓS (M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side)
        (M.toMap.splitIn hM.1 hχ Γ hΓ side c0 (Or.inl hc0_in))) := by
  intro S ΓS
  have hS := NodeMap.splitSide_isValid (side := side) hM hχ hΓ
  have hlen : ΓS.length = Γ'.length := List.length_pmap
  have hget : ∀ (k : ℕ) (hk : k < Γ'.length),
      ΓS[k]'(hlen.symm ▸ hk) = M.toMap.splitIn hM.1 hχ Γ hΓ side (Γ'[k]'hk) (Or.inl (hIn _ (List.getElem_mem hk)).1) := by
    intro k hk; exact List.getElem_pmap ..
  have hcyc : S.IsCycle ΓS := by
    refine ⟨by have := hΓ'.1; omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < Γ'.length := hlen ▸ i.2
      have hj : j.1 < Γ'.length := hlen ▸ j.2
      simp only [Fin.getElem_fin] at hsv
      rw [hget i.1 hi, hget j.1 hj] at hsv
      have hsvM := (Map.splitSide_sameVertex_iff hM.1 hχ hΓ _ _).mp hsv
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsvM
      exact hΓ'.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsvM
    · intro i j hij hse
      have hi : i.1 < Γ'.length := hlen ▸ i.2
      have hj : j.1 < Γ'.length := hlen ▸ j.2
      simp only [Fin.getElem_fin] at hse
      rw [hget i.1 hi, hget j.1 hj] at hse
      have hseM := (Map.splitSide_sameEdge_iff hM.1 hχ hΓ _ _).mp hse
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hseM
      exact hΓ'.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hseM
    · intro i
      have hi : i.1 < Γ'.length := hlen ▸ i.2
      have hnext : (i.1 + 1) % ΓS.length = (i.1 + 1) % Γ'.length :=
        congrArg (fun n => (i.1 + 1) % n) hlen
      have hget_next : ΓS[(i.1 + 1) % ΓS.length]'(Nat.mod_lt _ (by omega)) =
          M.toMap.splitIn hM.1 hχ Γ hΓ side (Γ'[(i.1 + 1) % Γ'.length]'(Nat.mod_lt _ hΓ'.1))
            (Or.inl (hIn _ (List.getElem_mem (Nat.mod_lt _ hΓ'.1))).1) := by
        have h1 := hget ((i.1 + 1) % Γ'.length) (Nat.mod_lt _ hΓ'.1)
        simpa [hnext] using h1
      simp only [Fin.getElem_fin]
      rw [hget i.1 hi, hget_next]
      apply (Map.splitSide_sameVertex_iff hM.1 hχ hΓ _ _).mpr
      change M.SameVertex (M.toMap.splitOut hM.1 hχ Γ hΓ side ((M.toMap.splitSide hM.1 hχ Γ hΓ side).t0 _)) _
      rw [Map.splitSide_t0_out, Map.splitOut_splitIn, Map.splitOut_splitIn]
      exact hΓ'.2.2.2 ⟨i.1, hi⟩
  have hmap_lab : ΓS.map S.lab = Γ'.map M.lab := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    have hk : k < Γ'.length := by simpa using hk2
    simp only [List.getElem_map]
    rw [hget k hk]
    change M.lab (M.toMap.splitOut hM.1 hχ Γ hΓ side _) = M.lab (Γ'[k]'hk)
    rw [Map.splitOut_splitIn]
  have hon : ∀ z : Fin S.F, S.OnCycle ΓS z ↔ M.OnCycle Γ' (M.toMap.splitOut hM.1 hχ Γ hΓ side z) := by
    intro z; constructor
    · rintro ⟨cS, hcS, hse⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hcS
      refine ⟨c, hc, ?_⟩
      have := (Map.splitSide_sameEdge_iff hM.1 hχ hΓ _ z).mp hse
      rwa [Map.splitOut_splitIn] at this
    · rintro ⟨c, hc, hse⟩
      refine ⟨M.toMap.splitIn hM.1 hχ Γ hΓ side c (Or.inl (hIn c hc).1), List.mem_pmap.mpr ⟨c, hc, rfl⟩, ?_⟩
      exact (Map.splitSide_sameEdge_iff hM.1 hχ hΓ _ z).mpr (by rwa [Map.splitOut_splitIn])
  have hsfs : ∀ (a b : Fin M.F) (ha : onChosenSide M.toMap Γ side a) (hb : onChosenSide M.toMap Γ side b),
      S.SameFaceSide ΓS (M.toMap.splitIn hM.1 hχ Γ hΓ side a (Or.inl ha))
        (M.toMap.splitIn hM.1 hχ Γ hΓ side b (Or.inl hb)) ↔ M.SameFaceSide Γ' a b :=
    fun a b ha hb =>
      ⟨splitSide_sameFaceSide_inSide hM.1 hχ hΓ side hIn ha hb,
       splitSide_sameFaceSide_inSide_of hM.1 hχ hΓ side hIn ha hb⟩
  have hbdry : ∀ (c0 : Fin M.F) (hc0_in : onChosenSide M.toMap Γ side c0),
      M.toMap.splitOut hM.1 hχ Γ hΓ side (M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side) = M.t2 c0 →
      S.SameFaceSide ΓS (M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side)
        (M.toMap.splitIn hM.1 hχ Γ hΓ side c0 (Or.inl hc0_in)) := by
    intro c0 hc0_in hbout
    let b := M.toMap.splitBdryFlag hM.1 hχ Γ hΓ side
    have hb_not_on : ¬ S.OnCycle ΓS b := by
      rw [hon b, hbout]
      rintro ⟨c, hc, hse⟩
      have hnot_in : ¬ onChosenSide M.toMap Γ side (M.t2 c0) := by
        rw [← hbout]; exact (Map.splitSide_bdryFace_iff hM.1 hχ hΓ b).mp (S.toMap.sameFace_refl b)
      have ht0_side : ∀ u : Fin M.F, onChosenSide M.toMap Γ side u → onChosenSide M.toMap Γ side (M.t0 u) :=
        fun u hu => (Map.onChosenSide_of_sameFace (M.toMap.sameFace_t0 u)).mp hu
      rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
      · exact hnot_in (h ▸ (hIn c hc).1)
      · exact hnot_in (h ▸ ht0_side c (hIn c hc).1)
      · exact hnot_in (h ▸ (hIn c hc).2)
      · exact hnot_in (h ▸ ht0_side (M.t2 c) (hIn c hc).2)
    have ht2_eq : S.t2 b = M.toMap.splitIn hM.1 hχ Γ hΓ side c0 (Or.inl hc0_in) := by
      apply Map.splitOut_injective hM.1 hχ hΓ
      change M.toMap.splitOut hM.1 hχ Γ hΓ side ((M.toMap.splitSide hM.1 hχ Γ hΓ side).t2 b) = _
      rw [Map.splitSide_t2_out, hbout, hM.1.t2_t2, Map.splitOut_splitIn]
    rw [← ht2_eq]
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hb_not_on⟩)
  exact ⟨hcyc, hmap_lab, hon, hsfs, hbdry⟩

/-- Helper: extract a flag `c0` with `onChosenSide M.toMap Γ side c0` and
`splitOut (splitBdryFlag) = M.t2 c0` (namely `normCycleFlag M.toMap Γ side ⟨0, hΓ.1⟩`). -/
theorem Map.splitSide_bdry_mirror_flag {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) (side : Fin M.F) :
    ∃ c0 : Fin M.F,
      (c0 = Γ[0]'hΓ.1 ∨ c0 = M.t2 (Γ[0]'hΓ.1)) ∧
      onChosenSide M Γ side c0 ∧
      M.splitOut hM hχ Γ hΓ side (M.splitBdryFlag hM hχ Γ hΓ side) = M.t2 c0 := by
  let c0 := normCycleFlag M Γ side ⟨0, hΓ.1⟩
  have h0_or : c0 = Γ[0]'hΓ.1 ∨ c0 = M.t2 (Γ[0]'hΓ.1) := by
    classical unfold c0 normCycleFlag; split_ifs <;> simp
  have h0_in : onChosenSide M Γ side c0 := by
    classical
    obtain ⟨_, _, hcov⟩ := M.cycle_two_sides hM hχ hΓ
    unfold c0 normCycleFlag; split_ifs with h
    · exact h
    · rcases hcov (Γ[0]'hΓ.1) (List.getElem_mem hΓ.1) side with h1 | h2
      · exact absurd h1.symm h
      · exact h2.symm
  have hbout : M.splitOut hM hχ Γ hΓ side (M.splitBdryFlag hM hχ Γ hΓ side) = M.t2 c0 := by
    have h := Map.splitSide_bdryFace_iterate (side := side) hM hχ hΓ 0
    simpa [c0, Nat.zero_mod] using h
  exact ⟨c0, h0_or, h0_in, hbout⟩

end

end MinorDecomp
