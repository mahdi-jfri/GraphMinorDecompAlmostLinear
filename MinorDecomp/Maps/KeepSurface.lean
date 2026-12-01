module

public import MinorDecomp.Maps.Faces

/-!
# Surface-preserving map operations

This file defines the four local operations on a closed map `M` that keep the surface unchanged
(preserving `Map.IsClosed`, `Map.eulerChar` and `Map.IsOrientable`):

- `Map.addEdge M x y`: add an edge inside a face between two distinct corners `x` and `y` in the
  same `faceStep`-orbit (`V' = V`, `E' = E + 1`, `F' = F + 1`; the face splits into two faces of
  lengths `k + 1` and `L - k + 1`).
- `Map.subdivideEdge M x`: subdivide the edge of `x` by inserting a degree-2 vertex (`V' = V + 1`,
  `E' = E + 1`, `F' = F`).
- `Map.addLeaf M x`: add a new degree-1 vertex inside the face of `x`, joined to corner `x`
  (`V' = V + 1`, `E' = E + 1`, `F' = F`; the face length increases by `2`).
- `Map.addLoop M x`: add an untwisted loop at corner `x` inside its face (`V' = V`, `E' = E + 1`,
  `F' = F + 1`; a new monogon face of length `1` is split off, and the old face length increases
  by `1`).
-/

namespace MinorDecomp

public section

namespace Map

/-! ## Flag indexing helpers for adding 4 flags -/

/-- Embed an old flag `z : Fin M.F` into `Fin (M.F + 4)`. -/
@[expose] def oldFlag (M : Map) (z : Fin M.F) : Fin (M.F + 4) := ⟨z.1, by omega⟩

/-- The first new flag `M.F` in `Fin (M.F + 4)`. -/
@[expose] def newFlag0 (M : Map) : Fin (M.F + 4) := ⟨M.F, by omega⟩

/-- The second new flag `M.F + 1` in `Fin (M.F + 4)`. -/
@[expose] def newFlag1 (M : Map) : Fin (M.F + 4) := ⟨M.F + 1, by omega⟩

/-- The third new flag `M.F + 2` in `Fin (M.F + 4)`. -/
@[expose] def newFlag2 (M : Map) : Fin (M.F + 4) := ⟨M.F + 2, by omega⟩

/-- The fourth new flag `M.F + 3` in `Fin (M.F + 4)`. -/
@[expose] def newFlag3 (M : Map) : Fin (M.F + 4) := ⟨M.F + 3, by omega⟩

theorem oldFlag_injective (M : Map) : Function.Injective M.oldFlag := by
  intro a b h; exact Fin.ext (by simpa [oldFlag] using congrArg Fin.val h)

@[simp] theorem oldFlag_inj (M : Map) {a b : Fin M.F} :
    M.oldFlag a = M.oldFlag b ↔ a = b :=
  M.oldFlag_injective.eq_iff

theorem oldFlag_ne_newFlag0 (M : Map) (z : Fin M.F) : M.oldFlag z ≠ M.newFlag0 := by
  intro h; have := congrArg Fin.val h; simp [oldFlag, newFlag0] at this; omega

theorem oldFlag_ne_newFlag1 (M : Map) (z : Fin M.F) : M.oldFlag z ≠ M.newFlag1 := by
  intro h; have := congrArg Fin.val h; simp [oldFlag, newFlag1] at this; omega

theorem oldFlag_ne_newFlag2 (M : Map) (z : Fin M.F) : M.oldFlag z ≠ M.newFlag2 := by
  intro h; have := congrArg Fin.val h; simp [oldFlag, newFlag2] at this; omega

theorem oldFlag_ne_newFlag3 (M : Map) (z : Fin M.F) : M.oldFlag z ≠ M.newFlag3 := by
  intro h; have := congrArg Fin.val h; simp [oldFlag, newFlag3] at this; omega

/-- Every flag in `Fin (M.F + 4)` is either an old flag or one of the four new flags. -/
theorem cases_add4 (M : Map) (z : Fin (M.F + 4)) :
    (∃ u : Fin M.F, z = M.oldFlag u) ∨ z = M.newFlag0 ∨ z = M.newFlag1 ∨
      z = M.newFlag2 ∨ z = M.newFlag3 := by
  by_cases h : z.1 < M.F
  · exact Or.inl ⟨⟨z.1, h⟩, Fin.ext rfl⟩
  · have hcases : z.1 = M.F ∨ z.1 = M.F + 1 ∨ z.1 = M.F + 2 ∨ z.1 = M.F + 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact Or.inr (Or.inl (Fin.ext h0))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h3))))

/-- Standard `τ₀` extension for adding a single new edge `{a₀, a₁, a₂, a₃}` (`a₀ ↔ a₁`, `a₂ ↔ a₃`). -/
@[expose] def extT0 (M : Map) (z : Fin (M.F + 4)) : Fin (M.F + 4) :=
  if h : z.1 < M.F then M.oldFlag (M.t0 ⟨z.1, h⟩)
  else if z.1 = M.F then M.newFlag1
  else if z.1 = M.F + 1 then M.newFlag0
  else if z.1 = M.F + 2 then M.newFlag3
  else M.newFlag2

/-- Standard `τ₂` extension for adding a single new edge `{a₀, a₁, a₂, a₃}` (`a₀ ↔ a₂`, `a₁ ↔ a₃`). -/
@[expose] def extT2 (M : Map) (z : Fin (M.F + 4)) : Fin (M.F + 4) :=
  if h : z.1 < M.F then M.oldFlag (M.t2 ⟨z.1, h⟩)
  else if z.1 = M.F then M.newFlag2
  else if z.1 = M.F + 1 then M.newFlag3
  else if z.1 = M.F + 2 then M.newFlag0
  else M.newFlag1

@[simp] theorem extT0_old (M : Map) (z : Fin M.F) : M.extT0 (M.oldFlag z) = M.oldFlag (M.t0 z) := by
  simp [extT0, oldFlag, z.2]

@[simp] theorem extT0_new0 (M : Map) : M.extT0 M.newFlag0 = M.newFlag1 := by simp [extT0, newFlag0]
@[simp] theorem extT0_new1 (M : Map) : M.extT0 M.newFlag1 = M.newFlag0 := by simp [extT0, newFlag1]
@[simp] theorem extT0_new2 (M : Map) : M.extT0 M.newFlag2 = M.newFlag3 := by simp [extT0, newFlag2]
@[simp] theorem extT0_new3 (M : Map) : M.extT0 M.newFlag3 = M.newFlag2 := by simp [extT0, newFlag3]

@[simp] theorem extT2_old (M : Map) (z : Fin M.F) : M.extT2 (M.oldFlag z) = M.oldFlag (M.t2 z) := by
  simp [extT2, oldFlag, z.2]

@[simp] theorem extT2_new0 (M : Map) : M.extT2 M.newFlag0 = M.newFlag2 := by simp [extT2, newFlag0]
@[simp] theorem extT2_new1 (M : Map) : M.extT2 M.newFlag1 = M.newFlag3 := by simp [extT2, newFlag1]
@[simp] theorem extT2_new2 (M : Map) : M.extT2 M.newFlag2 = M.newFlag0 := by simp [extT2, newFlag2]
@[simp] theorem extT2_new3 (M : Map) : M.extT2 M.newFlag3 = M.newFlag1 := by simp [extT2, newFlag3]

private theorem vRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.vStep a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem vRel_t2 {A : Map} {a b : Fin A.F} (h : A.t2 a = b) : Relation.EqvGen A.vStep a b :=
  Relation.EqvGen.rel _ _ (Or.inr h.symm)

private theorem fRel_t0 {A : Map} {a b : Fin A.F} (h : A.t0 a = b) : Relation.EqvGen A.fStep a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem fRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.fStep a b :=
  Relation.EqvGen.rel _ _ (Or.inr h.symm)

private theorem sRel_t0 {A : Map} {a b : Fin A.F} (h : A.t0 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem sRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl h.symm))

private theorem sRel_t2 {A : Map} {a b : Fin A.F} (h : A.t2 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr h.symm))

private theorem extT0_extT0 {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) :
    M.extT0 (M.extT0 z) = z := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [hM.t0_t0]

private theorem extT2_extT2 {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) :
    M.extT2 (M.extT2 z) = z := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [hM.t2_t2]

private theorem extT0_ne {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) : M.extT0 z ≠ z := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
  · simp [hM.t0_ne]
  all_goals intro h; have := congrArg Fin.val h; simp [extT0, newFlag0, newFlag1, newFlag2, newFlag3] at this

private theorem extT2_ne {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) : M.extT2 z ≠ z := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
  · simp [hM.t2_ne]
  all_goals intro h; have := congrArg Fin.val h; simp [extT2, newFlag0, newFlag1, newFlag2, newFlag3] at this

private theorem extT0_extT2 {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) :
    M.extT0 (M.extT2 z) = M.extT2 (M.extT0 z) := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [hM.t0_t2]

private theorem extT0_ne_extT2 {M : Map} (hM : M.IsClosed) (z : Fin (M.F + 4)) :
    M.extT0 z ≠ M.extT2 z := by
  rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
  · simp [hM.t0_ne_t2]
  all_goals intro h; have := congrArg Fin.val h; simp [extT0, extT2, newFlag0, newFlag1, newFlag2, newFlag3] at this

/-- Any closed map with `M.F + 4` flags has `E' = E + 1`. -/
theorem card_eStep_add4 {M M' : Map} (hM : M.IsClosed) (hM' : M'.IsClosed)
    (hF : M'.F = M.F + 4) :
    Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) + 1 := by
  have h1 := M.F_eq_four_mul_edges hM
  have h2 := M'.F_eq_four_mul_edges hM'
  omega

/-! ## 1. Adding an edge inside a face (`addEdge`) -/

/-- Add an edge inside the face of `x` and `y` between corners `x` and `y`. When `x` and `y` are
distinct flags in the same `faceStep`-orbit of a closed map, the resulting map is closed, keeps
the Euler characteristic and orientability, and splits the face into two faces. -/
abbrev addEdge (M : Map) (x y : Fin M.F) : Map where
  F := M.F + 4
  t0 := M.extT0
  t1 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then M.newFlag0
      else if u = M.t1 x then M.newFlag2
      else if u = y then M.newFlag3
      else if u = M.t1 y then M.newFlag1
      else M.oldFlag (M.t1 u)
    else if z.1 = M.F then M.oldFlag x
    else if z.1 = M.F + 1 then M.oldFlag (M.t1 y)
    else if z.1 = M.F + 2 then M.oldFlag (M.t1 x)
    else M.oldFlag y
  t2 := M.extT2

section AddEdge

variable {M : Map} {x y : Fin M.F}

private theorem addEdge_corners_distinct (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    x ≠ M.t1 x ∧ x ≠ M.t1 y ∧ M.t1 x ≠ y ∧ M.t1 x ≠ M.t1 y ∧ y ≠ M.t1 y := by
  have hx1 : x ≠ M.t1 x := (hM.t1_ne x).symm
  have hy1 : y ≠ M.t1 y := (hM.t1_ne y).symm
  have ht1ne : M.t1 x ≠ M.t1 y := fun h => hne (hM.t1_injective h)
  have hx_t1y : x ≠ M.t1 y := by
    intro h
    have h1 : M.SameFaceOrbit (M.t0 x) (M.t1 y) := by
      have ht0 : M.SameFaceOrbit (M.t0 x) (M.t0 y) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hxy)
      exact sameFaceOrbit_trans ht0 (hM.sameFaceOrbit_t0_t1 y)
    rw [← h] at h1
    exact hM.sameFaceOrbit_disjoint_t0 x x ⟨M.sameFaceOrbit_refl x, h1⟩
  have ht1x_y : M.t1 x ≠ y := by
    intro h
    rw [← h] at hxy
    exact hM.not_sameFaceOrbit_t1 x hxy
  exact ⟨hx1, hx_t1y, ht1x_y, ht1ne, hy1⟩

private theorem addEdge_t1_x (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag x) = M.newFlag0 := by
  simp [addEdge, oldFlag, x.2]

private theorem addEdge_t1_t1x (hM : M.IsClosed) (x y : Fin M.F) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
  simp [addEdge, oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem addEdge_t1_y (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag y) = M.newFlag3 := by
  have hd := addEdge_corners_distinct hM hxy hne
  simp [addEdge, oldFlag, y.2, hne.symm, hd.2.2.1.symm]

private theorem addEdge_t1_t1y (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
  have hd := addEdge_corners_distinct hM hxy hne
  simp [addEdge, oldFlag, (M.t1 y).2, hd.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.symm]

private theorem addEdge_t1_other (M : Map) (x y z : Fin M.F)
    (h1 : z ≠ x) (h2 : z ≠ M.t1 x) (h3 : z ≠ y) (h4 : z ≠ M.t1 y) :
    (M.addEdge x y).t1 (M.oldFlag z) = M.oldFlag (M.t1 z) := by
  simp [addEdge, oldFlag, z.2, h1, h2, h3, h4]

theorem addEdge_t1_new0 (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 M.newFlag0 = M.oldFlag x := by simp [addEdge, newFlag0]

theorem addEdge_t1_new1 (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 M.newFlag1 = M.oldFlag (M.t1 y) := by simp [addEdge, newFlag1]

theorem addEdge_t1_new2 (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 M.newFlag2 = M.oldFlag (M.t1 x) := by simp [addEdge, newFlag2]

theorem addEdge_t1_new3 (M : Map) (x y : Fin M.F) :
    (M.addEdge x y).t1 M.newFlag3 = M.oldFlag y := by simp [addEdge, newFlag3]

private theorem addEdge_vStep_old_t1 (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    (u : Fin M.F) :
    Relation.EqvGen (M.addEdge x y).vStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  by_cases h1 : u = x
  · subst h1
    exact Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t1 (addEdge_t1_x M u y))
      (Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t2 (M.extT2_new0))
        (vRel_t1 (addEdge_t1_new2 M u y)))
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]
      exact Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t1 (addEdge_t1_t1x hM x y))
        (Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t2 (M.extT2_new2))
          (vRel_t1 (addEdge_t1_new0 M x y)))
    · by_cases h3 : u = y
      · subst h3
        exact Relation.EqvGen.trans _ M.newFlag3 _ (vRel_t1 (addEdge_t1_y hM hxy hne))
          (Relation.EqvGen.trans _ M.newFlag1 _ (vRel_t2 (M.extT2_new3))
            (vRel_t1 (addEdge_t1_new1 M x u)))
      · by_cases h4 : u = M.t1 y
        · subst h4; rw [hM.t1_t1]
          exact Relation.EqvGen.trans _ M.newFlag1 _ (vRel_t1 (addEdge_t1_t1y hM hxy hne))
            (Relation.EqvGen.trans _ M.newFlag3 _ (vRel_t2 (M.extT2_new1))
              (vRel_t1 (addEdge_t1_new3 M x y)))
        · exact vRel_t1 (addEdge_t1_other M x y u h1 h2 h3 h4)

theorem addEdge_isClosed (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).IsClosed := by
  refine ⟨by dsimp [addEdge]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨extT0_extT0 hM z, ?_, extT2_extT2 hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [addEdge_t1_x, addEdge_t1_new0]
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [addEdge_t1_t1x hM, addEdge_t1_new2]
        · by_cases h3 : u = y
          · subst h3; rw [addEdge_t1_y hM hxy hne, addEdge_t1_new3]
          · by_cases h4 : u = M.t1 y
            · subst h4; rw [addEdge_t1_t1y hM hxy hne, addEdge_t1_new1]
            · rw [addEdge_t1_other M x y u h1 h2 h3 h4,
                  addEdge_t1_other M x y (M.t1 u)
                    (fun h => h2 (by rw [← h, hM.t1_t1]))
                    (fun h => h1 (hM.t1_injective h))
                    (fun h => h4 (by rw [← h, hM.t1_t1]))
                    (fun h => h3 (hM.t1_injective h)), hM.t1_t1]
    · rw [addEdge_t1_new0, addEdge_t1_x]
    · rw [addEdge_t1_new1, addEdge_t1_t1y hM hxy hne]
    · rw [addEdge_t1_new2, addEdge_t1_t1x hM]
    · rw [addEdge_t1_new3, addEdge_t1_y hM hxy hne]
  · intro z
    refine ⟨extT0_ne hM z, ?_, extT2_ne hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [addEdge_t1_x]; exact (M.oldFlag_ne_newFlag0 u).symm
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [addEdge_t1_t1x hM]; exact (M.oldFlag_ne_newFlag2 _).symm
        · by_cases h3 : u = y
          · subst h3; rw [addEdge_t1_y hM hxy hne]; exact (M.oldFlag_ne_newFlag3 _).symm
          · by_cases h4 : u = M.t1 y
            · subst h4; rw [addEdge_t1_t1y hM hxy hne]; exact (M.oldFlag_ne_newFlag1 _).symm
            · rw [addEdge_t1_other M x y u h1 h2 h3 h4]
              exact M.oldFlag_injective.ne (hM.t1_ne u)
    · rw [addEdge_t1_new0]; exact M.oldFlag_ne_newFlag0 _
    · rw [addEdge_t1_new1]; exact M.oldFlag_ne_newFlag1 _
    · rw [addEdge_t1_new2]; exact M.oldFlag_ne_newFlag2 _
    · rw [addEdge_t1_new3]; exact M.oldFlag_ne_newFlag3 _
  · intro z; exact ⟨extT0_extT2 hM z, extT0_ne_extT2 hM z⟩
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.addEdge x y).step (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (M.extT0_old a)
        · exact (addEdge_vStep_old_t1 hM hxy hne a).mono (fun _ _ hr => by
            rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (M.extT2_old a)) (hM.connected u v)
    have hto : ∀ z : Fin (M.addEdge x y).F,
        Relation.EqvGen (M.addEdge x y).step z (M.oldFlag x) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u x
      · exact sRel_t1 (addEdge_t1_new0 M x y)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t1 y)) _ (sRel_t1 (addEdge_t1_new1 M x y)) (hold _ x)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (addEdge_t1_new2 M x y)) (hold _ x)
      · exact Relation.EqvGen.trans _ (M.oldFlag y) _ (sRel_t1 (addEdge_t1_new3 M x y)) (hold _ x)
    exact Relation.EqvGen.trans _ (M.oldFlag x) _ (hto z₁) (hto z₂).symm

/-- Adding an edge inside a face preserves the number of vertices (`V' = V`). -/
theorem card_vStep_addEdge (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    Nat.card (Quot (M.addEdge x y).vStep) = Nat.card (Quot M.vStep) := by
  let cls : Fin (M.addEdge x y).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then Quot.mk M.vStep x
    else Quot.mk M.vStep y
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.vStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addEdge x y).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [addEdge_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [addEdge_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameVertex_t1 x).symm
          · by_cases h3 : u = y
            · subst h3; rw [addEdge_t1_y hM hxy hne, hcls_old]; simp [cls, newFlag3]
            · by_cases h4 : u = M.t1 y
              · subst h4; rw [addEdge_t1_t1y hM hxy hne, hcls_old]; simp [cls, newFlag1]; exact (M.sameVertex_t1 y).symm
              · rw [addEdge_t1_other M x y u h1 h2 h3 h4, hcls_old, hcls_old]; exact M.sameVertex_t1 u
      · rw [addEdge_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [addEdge_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameVertex_t1 y
      · rw [addEdge_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameVertex_t1 x
      · rw [addEdge_t1_new3, hcls_old]; simp [cls, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT2 (M.oldFlag u))
        rw [extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 u
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameVertex u v →
      Relation.EqvGen (M.addEdge x y).vStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact addEdge_vStep_old_t1 hM hxy hne a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.addEdge x y).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.vStep u ∧ Relation.EqvGen (M.addEdge x y).vStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], vRel_t1 (addEdge_t1_new0 M x y)⟩
    · exact ⟨M.t1 y, by simp [cls, newFlag1]; exact M.sameVertex_t1 y, vRel_t1 (addEdge_t1_new1 M x y)⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag2]; exact M.sameVertex_t1 x, vRel_t1 (addEdge_t1_new2 M x y)⟩
    · exact ⟨y, by simp [cls, newFlag3], vRel_t1 (addEdge_t1_new3 M x y)⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addEdge x y).vStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem sameVertex_addEdge_old_iff (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {u v : Fin M.F} :
    (M.addEdge x y).SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v := by
  let cls : Fin (M.addEdge x y).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then Quot.mk M.vStep x
    else Quot.mk M.vStep y
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.vStep w := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have hcls_eqv : ∀ a b, Relation.EqvGen (M.addEdge x y).vStep a b → cls a = cls b := by
      intro a b hab
      induction hab with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab =>
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [addEdge_t1_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t1 x
              · subst h2; rw [addEdge_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameVertex_t1 x).symm
              · by_cases h3 : w = y
                · subst h3; rw [addEdge_t1_y hM hxy hne, hcls_old]; simp [cls, newFlag3]
                · by_cases h4 : w = M.t1 y
                  · subst h4; rw [addEdge_t1_t1y hM hxy hne, hcls_old]; simp [cls, newFlag1]; exact (M.sameVertex_t1 y).symm
                  · rw [addEdge_t1_other M x y w h1 h2 h3 h4, hcls_old, hcls_old]; exact M.sameVertex_t1 w
          · rw [addEdge_t1_new0, hcls_old]; simp [cls, newFlag0]
          · rw [addEdge_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameVertex_t1 y
          · rw [addEdge_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameVertex_t1 x
          · rw [addEdge_t1_new3, hcls_old]; simp [cls, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 w
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3]
    have heq := hcls_eqv _ _ (sameVertex_iff_eqvGen.mp h)
    rwa [hcls_old, hcls_old] at heq
  · intro h
    rw [sameVertex_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact addEdge_vStep_old_t1 hM hxy hne a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp h)

/-- Helper tracing the `faceStep` iterates of the two halves of the split face in `M.addEdge x y`. -/
theorem addEdge_faceStep_prefix (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {k : ℕ} (hk : k < M.faceLength x) (hky : M.faceStep^[k] x = y) :
    (∀ j ≤ k - 1, (M.addEdge x y).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x)) ∧
    (M.addEdge x y).faceStep^[k] (M.oldFlag x) = M.newFlag1 ∧
    (M.addEdge x y).faceStep^[k + 1] (M.oldFlag x) = M.oldFlag x ∧
    (∀ j ≤ M.faceLength x - k - 1,
      (M.addEdge x y).faceStep^[j] (M.oldFlag y) = M.oldFlag (M.faceStep^[k + j] x)) ∧
    (M.addEdge x y).faceStep^[M.faceLength x - k] (M.oldFlag y) = M.newFlag2 ∧
    (M.addEdge x y).faceStep^[M.faceLength x - k + 1] (M.oldFlag y) = M.oldFlag y := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hne (by simpa [hk0] using hky)
  have hstep_mid : ∀ m < M.faceLength x, m ≠ k - 1 → m ≠ M.faceLength x - 1 →
      (M.addEdge x y).faceStep (M.oldFlag (M.faceStep^[m] x)) = M.oldFlag (M.faceStep^[m + 1] x) := by
    intro m hm hmk hmL
    change (M.addEdge x y).t1 (M.extT0 (M.oldFlag (M.faceStep^[m] x))) = _
    rw [extT0_old]
    have hne1 : M.t0 (M.faceStep^[m] x) ≠ x := by
      intro heq
      exact hM.not_sameFaceOrbit_t0 x ⟨m, hM.t0_injective (by rw [heq, hM.t0_t0])⟩
    have hne2 : M.t0 (M.faceStep^[m] x) ≠ M.t1 x := by
      intro heq
      have h1 : M.faceStep^[m + 1] x = x := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [heq, hM.t1_t1]
      have hlt : m + 1 < M.faceLength x := by omega
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt (hM.faceLength_pos x)).mp h1
      omega
    have hne3 : M.t0 (M.faceStep^[m] x) ≠ y := by
      intro heq
      have h1 : M.faceStep^[m] x = M.t0 y := hM.t0_injective (by rw [heq, hM.t0_t0])
      have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 y) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hxy)
      exact hM.sameFaceOrbit_disjoint_t0 x (M.t0 y) ⟨⟨m, h1⟩, h2⟩
    have hne4 : M.t0 (M.faceStep^[m] x) ≠ M.t1 y := by
      intro heq
      have h1 : M.faceStep^[m + 1] x = y := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = y; rw [heq, hM.t1_t1]
      have hlt : m + 1 < M.faceLength x := by omega
      rw [← hky] at h1
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt hk).mp h1
      omega
    rw [addEdge_t1_other M x y _ hne1 hne2 hne3 hne4, Function.iterate_succ_apply']
    rfl
  have hpref1 : ∀ j ≤ k - 1,
      (M.addEdge x y).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hstep_mid j (by omega) (by omega) (by omega)
  have hk_step : (M.addEdge x y).faceStep^[k] (M.oldFlag x) = M.newFlag1 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_succ_apply', hpref1 (k - 1) (le_refl _)]
    change (M.addEdge x y).t1 (M.extT0 (M.oldFlag (M.faceStep^[k - 1] x))) = M.newFlag1
    rw [extT0_old]
    have ht0 : M.t0 (M.faceStep^[k - 1] x) = M.t1 y := by
      have h1 : M.faceStep^[k - 1 + 1] x = y := by rw [← hk_eq]; exact hky
      rw [Function.iterate_succ_apply'] at h1
      change M.t1 (M.t0 _) = y at h1
      rw [← h1, hM.t1_t1]
    rw [ht0, addEdge_t1_t1y hM hxy hne]
  have hk1_step : (M.addEdge x y).faceStep^[k + 1] (M.oldFlag x) = M.oldFlag x := by
    rw [Function.iterate_succ_apply', hk_step]
    change (M.addEdge x y).t1 (M.extT0 M.newFlag1) = M.oldFlag x
    rw [extT0_new1, addEdge_t1_new0]
  have hpref2 : ∀ j ≤ M.faceLength x - k - 1,
      (M.addEdge x y).faceStep^[j] (M.oldFlag y) = M.oldFlag (M.faceStep^[k + j] x) := by
    intro j hj
    induction j with
    | zero => simp [hky]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have heq : k + (j + 1) = (k + j) + 1 := by omega
      rw [heq]
      exact hstep_mid (k + j) (by omega) (by omega) (by omega)
  have hLk_step : (M.addEdge x y).faceStep^[M.faceLength x - k] (M.oldFlag y) = M.newFlag2 := by
    have hsplit : M.faceLength x - k = (M.faceLength x - k - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [Function.iterate_succ_apply', hpref2 (M.faceLength x - k - 1) (le_refl _)]
    have hidx : k + (M.faceLength x - k - 1) = M.faceLength x - 1 := by omega
    rw [hidx]
    change (M.addEdge x y).t1 (M.extT0 (M.oldFlag (M.faceStep^[M.faceLength x - 1] x))) = M.newFlag2
    rw [extT0_old]
    have ht0 : M.t0 (M.faceStep^[M.faceLength x - 1] x) = M.t1 x := by
      set L := M.faceLength x
      have hLpos : 0 < L := hM.faceLength_pos x
      have hL1 : L - 1 + 1 = L := by omega
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0, addEdge_t1_t1x hM]
  have hLk1_step : (M.addEdge x y).faceStep^[M.faceLength x - k + 1] (M.oldFlag y) = M.oldFlag y := by
    rw [Function.iterate_succ_apply', hLk_step]
    change (M.addEdge x y).t1 (M.extT0 M.newFlag2) = M.oldFlag y
    rw [extT0_new2, addEdge_t1_new3]
  exact ⟨hpref1, hk_step, hk1_step, hpref2, hLk_step, hLk1_step⟩

/-- The two new faces created by `addEdge` are distinct, and the total number of faces increases
by `1`. -/
theorem card_fStep_addEdge (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    Nat.card (Quot (M.addEdge x y).fStep) = Nat.card (Quot M.fStep) + 1 ∧
    ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag y) := by
  classical
  obtain ⟨k, hk, hky⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit hxy
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hne (by simpa [hk0] using hky)
  have hM' := addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := IsClosed.sameFace_of_sameFaceOrbit hxy
  have ⟨hpref1, hk_step, _, hpref2, hLk_step, _⟩ :=
    addEdge_faceStep_prefix hM hxy hne hk hky
  let L := M.faceLength x
  let inLeft (z : Fin (M.addEdge x y).F) : Prop :=
    (∃ j < k, z = M.oldFlag (M.faceStep^[j] x) ∨ z = M.oldFlag (M.t0 (M.faceStep^[j] x))) ∨
    z = M.newFlag0 ∨ z = M.newFlag1
  have hinLeft_x : inLeft (M.oldFlag x) := Or.inl ⟨0, hkpos, Or.inl rfl⟩
  have hnot_inLeft_y : ¬ inLeft (M.oldFlag y) := by
    rintro (⟨j, hj, h | h⟩ | h | h)
    · have hy : y = M.faceStep^[j] x := M.oldFlag_injective h
      rw [← hky] at hy
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk (lt_trans hj hk)).mp hy
      omega
    · have hy : y = M.t0 (M.faceStep^[j] x) := M.oldFlag_injective h
      have h1 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[j] x)) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨j, rfl⟩)
      rw [← hy] at h1
      exact hM.sameFaceOrbit_disjoint_t0 x y ⟨hxy, h1⟩
    · exact M.oldFlag_ne_newFlag0 y h
    · exact M.oldFlag_ne_newFlag1 y h
  have hinLeft_t0 : ∀ z, inLeft z → inLeft ((M.addEdge x y).t0 z) := by
    rintro z (⟨j, hj, rfl | rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨j, hj, Or.inr (M.extT0_old _)⟩
    · exact Or.inl ⟨j, hj, Or.inl (by change M.extT0 _ = _; rw [extT0_old, hM.t0_t0])⟩
    · exact Or.inr (Or.inr M.extT0_new0)
    · exact Or.inr (Or.inl M.extT0_new1)
  have ht0_km1 : M.t0 (M.faceStep^[k - 1] x) = M.t1 y := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have h1 : M.faceStep^[k - 1 + 1] x = y := by rw [← hk_eq]; exact hky
    rw [Function.iterate_succ_apply'] at h1
    change M.t1 (M.t0 _) = y at h1
    rw [← h1, hM.t1_t1]
  have hinLeft_t1 : ∀ z, inLeft z → inLeft ((M.addEdge x y).t1 z) := by
    rintro z (⟨j, hj, rfl | rfl⟩ | rfl | rfl)
    · cases j with
      | zero => exact Or.inr (Or.inl (addEdge_t1_x M x y))
      | succ j' =>
        have hj' : j' < k := by omega
        have hne1 : M.faceStep^[j' + 1] x ≠ x := by
          intro h
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j' + 1 < L) (hM.faceLength_pos x)).mp h
          omega
        have hne2 : M.faceStep^[j' + 1] x ≠ M.t1 x := fun h => hM.not_sameFaceOrbit_t1 x ⟨j' + 1, h⟩
        have hne3 : M.faceStep^[j' + 1] x ≠ y := by
          intro h; rw [← hky] at h
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j' + 1 < L) hk).mp h; omega
        have hne4 : M.faceStep^[j' + 1] x ≠ M.t1 y := by
          intro h
          have h1 : M.SameFaceOrbit (M.t0 x) (M.t1 y) :=
            sameFaceOrbit_trans (hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hxy))
              (hM.sameFaceOrbit_t0_t1 y)
          rw [← h] at h1
          exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨⟨j' + 1, rfl⟩, h1⟩
        rw [addEdge_t1_other M x y _ hne1 hne2 hne3 hne4, Function.iterate_succ_apply']
        change inLeft (M.oldFlag (M.t1 (M.t1 (M.t0 _))))
        rw [hM.t1_t1]
        exact Or.inl ⟨j', hj', Or.inr rfl⟩
    · by_cases hjk : j = k - 1
      · subst hjk
        rw [ht0_km1, addEdge_t1_t1y hM hxy hne]
        exact Or.inr (Or.inr rfl)
      · have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
          intro h; exact hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
        have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
          intro h
          have h1 : M.faceStep^[j + 1] x = x := by
            rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) (hM.faceLength_pos x)).mp h1
          omega
        have hne3 : M.t0 (M.faceStep^[j] x) ≠ y := by
          intro h
          have h1 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[j] x)) :=
            hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨j, rfl⟩)
          rw [h] at h1
          exact hM.sameFaceOrbit_disjoint_t0 x y ⟨hxy, h1⟩
        have hne4 : M.t0 (M.faceStep^[j] x) ≠ M.t1 y := by
          intro h
          have h1 : M.faceStep^[j + 1] x = y := by
            rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = y; rw [h, hM.t1_t1]
          rw [← hky] at h1
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hk).mp h1
          omega
        rw [addEdge_t1_other M x y _ hne1 hne2 hne3 hne4]
        exact Or.inl ⟨j + 1, by omega, Or.inl (by rw [Function.iterate_succ_apply']; rfl)⟩
    · rw [addEdge_t1_new0]; exact hinLeft_x
    · rw [addEdge_t1_new1, ← ht0_km1]
      exact Or.inl ⟨k - 1, by omega, Or.inr rfl⟩
  have hinLeft_eqv : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inLeft a ↔ inLeft b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨hinLeft_t0 u, fun h => by have := hinLeft_t0 _ h; rwa [hM'.t0_t0] at this⟩
      · exact ⟨hinLeft_t1 u, fun h => by have := hinLeft_t1 _ h; rwa [hM'.t1_t1] at this⟩
  have hnot_same : ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag y) := by
    intro h
    exact hnot_inLeft_y ((hinLeft_eqv _ _ (sameFace_iff_eqvGen.mp h)).mp hinLeft_x)
  have hleft_conn : ∀ z, inLeft z → (M.addEdge x y).SameFace (M.oldFlag x) z := by
    rintro z (⟨j, hj, rfl | rfl⟩ | rfl | rfl)
    · rw [← hpref1 j (by omega)]
      exact (M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag x) j
    · rw [← M.extT0_old, ← hpref1 j (by omega)]
      exact ((M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag x) j).trans
        ((M.addEdge x y).sameFace_t0 _)
    · rw [← M.extT0_new1, ← hk_step]
      exact ((M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag x) k).trans
        ((M.addEdge x y).sameFace_t0 _)
    · rw [← hk_step]
      exact (M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag x) k
  have hright_conn : ∀ z, ¬ inLeft z →
      (z = M.newFlag2 ∨ z = M.newFlag3 ∨ ∃ u : Fin M.F, z = M.oldFlag u ∧ M.SameFace x u) →
      (M.addEdge x y).SameFace (M.oldFlag y) z := by
    intro z hnot hcase
    rcases hcase with rfl | rfl | ⟨u, rfl, hfu⟩
    · rw [← hLk_step]
      exact (M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag y) (L - k)
    · rw [← M.extT0_new2, ← hLk_step]
      exact ((M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag y) (L - k)).trans
        ((M.addEdge x y).sameFace_t0 _)
    · rcases hM.sameFace_iff_orbits.mp hfu with ho1 | ho2
      · obtain ⟨j, hjL, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
        have hjk : k ≤ j := by
          by_contra hlt; exact hnot (Or.inl ⟨j, by omega, Or.inl rfl⟩)
        have hstep := hpref2 (j - k) (by omega)
        rw [Nat.add_sub_of_le hjk] at hstep
        rw [← hstep]
        exact (M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag y) (j - k)
      · have ho1 : M.SameFaceOrbit x (M.t0 u) := hM.sameFaceOrbit_t0_iff.mp ho2
        obtain ⟨j, hjL, hj⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
        have hu : u = M.t0 (M.faceStep^[j] x) := by rw [hj, hM.t0_t0]
        have hjk : k ≤ j := by
          by_contra hlt; exact hnot (Or.inl ⟨j, by omega, Or.inr (by rw [hu])⟩)
        have hstep := hpref2 (j - k) (by omega)
        rw [Nat.add_sub_of_le hjk] at hstep
        rw [hu]
        change (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag (M.t0 (M.faceStep^[j] x)))
        rw [← M.extT0_old, ← hstep]
        exact ((M.addEdge x y).sameFace_faceStep_iterate (M.oldFlag y) (j - k)).trans
          ((M.addEdge x y).sameFace_t0 _)
  let cls : Fin (M.addEdge x y).F → Option (Quot M.fStep) := fun z =>
    if inLeft z then some (Quot.mk M.fStep x)
    else if h : z.1 < M.F then
      if M.SameFace x ⟨z.1, h⟩ then none else some (Quot.mk M.fStep ⟨z.1, h⟩)
    else none
  have hcls_old : ∀ u : Fin M.F, ¬ inLeft (M.oldFlag u) →
      cls (M.oldFlag u) = if M.SameFace x u then none else some (Quot.mk M.fStep u) := by
    intro u hnu
    have hlt : (M.oldFlag u).1 < M.F := u.2
    simp only [cls, hnu, ↓reduceIte, hlt, ↓reduceDIte]
    have heta : (⟨(M.oldFlag u).1, hlt⟩ : Fin M.F) = u := Fin.ext rfl
    rw [heta]
  have hcls_new2 : ¬ inLeft M.newFlag2 → cls M.newFlag2 = none := fun hn => by
    simp only [cls, hn, ↓reduceIte]; simp [newFlag2]
  have hcls_new3 : ¬ inLeft M.newFlag3 → cls M.newFlag3 = none := fun hn => by
    simp only [cls, hn, ↓reduceIte]; simp [newFlag3]
  have hsurj : Function.Surjective cls := by
    rintro (none | q)
    · exact ⟨M.oldFlag y, by rw [hcls_old y hnot_inLeft_y]; simp only [hsfxy, ↓reduceIte]⟩
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q
      by_cases hfu : M.SameFace x u
      · exact ⟨M.oldFlag x, by simp [cls, hinLeft_x]; exact hfu⟩
      · have hnot : ¬ inLeft (M.oldFlag u) := by
          intro h
          rcases h with ⟨j, _, h1 | h1⟩ | h1 | h1
          · exact hfu (by rw [M.oldFlag_injective h1]; exact M.sameFace_faceStep_iterate x j)
          · exact hfu (by rw [M.oldFlag_injective h1]; exact (M.sameFace_faceStep_iterate x j).trans (M.sameFace_t0 _))
          · exact M.oldFlag_ne_newFlag0 u h1
          · exact M.oldFlag_ne_newFlag1 u h1
        exact ⟨M.oldFlag u, by rw [hcls_old u hnot]; simp only [hfu, ↓reduceIte]⟩
  have hinv : ∀ a b, (M.addEdge x y).fStep a b → cls a = cls b := by
    intro a b hab
    have hLiff : inLeft a ↔ inLeft b := hinLeft_eqv a b (Relation.EqvGen.rel _ _ hab)
    by_cases ha : inLeft a
    · have hb : inLeft b := hLiff.mp ha
      simp [cls, ha, hb]
    · have hb : ¬ inLeft b := fun h => ha (hLiff.mpr h)
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · have h0 : (M.addEdge x y).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) := M.extT0_old u
          rw [h0] at hb ⊢
          rw [hcls_old u ha, hcls_old (M.t0 u) hb]
          have hs : M.SameFace x u ↔ M.SameFace x (M.t0 u) :=
            ⟨fun h => h.trans (M.sameFace_t0 u), fun h => h.trans (M.sameFace_t0 u).symm⟩
          by_cases hfu : M.SameFace x u
          · simp only [hfu, hs.mp hfu, ↓reduceIte]
          · simp only [hfu, mt hs.mpr hfu, ↓reduceIte]; exact congrArg some (M.sameFace_t0 u)
        · exact absurd (Or.inr (Or.inl rfl)) ha
        · exact absurd (Or.inr (Or.inr rfl)) ha
        · have h0 : (M.addEdge x y).t0 M.newFlag2 = M.newFlag3 := M.extT0_new2
          rw [h0] at hb ⊢; rw [hcls_new2 ha, hcls_new3 hb]
        · have h0 : (M.addEdge x y).t0 M.newFlag3 = M.newFlag2 := M.extT0_new3
          rw [h0] at hb ⊢; rw [hcls_new3 ha, hcls_new2 hb]
      · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · by_cases h1 : u = x
          · subst h1; exact absurd hinLeft_x ha
          · by_cases h2 : u = M.t1 x
            · subst h2; rw [addEdge_t1_t1x hM] at hb ⊢
              rw [hcls_old (M.t1 x) ha, hcls_new2 hb]; simp only [M.sameFace_t1 x, ↓reduceIte]
            · by_cases h3 : u = y
              · subst h3; rw [addEdge_t1_y hM hxy hne] at hb ⊢
                rw [hcls_old u ha, hcls_new3 hb]; simp only [hsfxy, ↓reduceIte]
              · by_cases h4 : u = M.t1 y
                · subst h4; rw [addEdge_t1_t1y hM hxy hne] at hb
                  exact absurd (Or.inr (Or.inr rfl)) hb
                · rw [addEdge_t1_other M x y u h1 h2 h3 h4] at hb ⊢
                  rw [hcls_old u ha, hcls_old (M.t1 u) hb]
                  have hs : M.SameFace x u ↔ M.SameFace x (M.t1 u) :=
                    ⟨fun h => h.trans (M.sameFace_t1 u), fun h => h.trans (M.sameFace_t1 u).symm⟩
                  by_cases hfu : M.SameFace x u
                  · simp only [hfu, hs.mp hfu, ↓reduceIte]
                  · simp only [hfu, mt hs.mpr hfu, ↓reduceIte]; exact congrArg some (M.sameFace_t1 u)
        · exact absurd (Or.inr (Or.inl rfl)) ha
        · exact absurd (Or.inr (Or.inr rfl)) ha
        · rw [addEdge_t1_new2] at hb ⊢
          rw [hcls_old (M.t1 x) hb, hcls_new2 ha]; simp only [M.sameFace_t1 x, ↓reduceIte]
        · rw [addEdge_t1_new3] at hb ⊢
          rw [hcls_old y hb, hcls_new3 ha]; simp only [hsfxy, ↓reduceIte]
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addEdge x y).fStep a b := by
    intro a b hab
    by_cases ha : inLeft a
    · have hb : inLeft b := by
        by_contra hnb
        simp only [cls, ha, hnb, ↓reduceIte] at hab
        by_cases hbF : b.1 < M.F
        · simp only [hbF, ↓reduceDIte] at hab
          by_cases hfb : M.SameFace x ⟨b.1, hbF⟩
          · simp [hfb] at hab
          · simp only [hfb, ↓reduceIte, Option.some.injEq] at hab
            exact hfb hab
        · simp [hbF] at hab
      exact sameFace_iff_eqvGen.mp ((hleft_conn a ha).symm.trans (hleft_conn b hb))
    · have hb : ¬ inLeft b := by
        intro hlb
        simp only [cls, ha, hlb, ↓reduceIte] at hab
        by_cases haF : a.1 < M.F
        · simp only [haF, ↓reduceDIte] at hab
          by_cases hfa : M.SameFace x ⟨a.1, haF⟩
          · simp [hfa] at hab
          · simp only [hfa, ↓reduceIte, Option.some.injEq] at hab
            exact hfa hab.symm
        · simp [haF] at hab
      have hright_prop : ∀ z, ¬ inLeft z → cls z = none →
          (M.addEdge x y).SameFace (M.oldFlag y) z := by
        intro z hnz hcz
        apply hright_conn z hnz
        rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · right; right; refine ⟨u, rfl, ?_⟩
          rw [hcls_old u hnz] at hcz
          by_contra hnf; simp [hnf] at hcz
        · exact absurd (Or.inr (Or.inl rfl)) hnz
        · exact absurd (Or.inr (Or.inr rfl)) hnz
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      by_cases hnone : cls a = none
      · exact sameFace_iff_eqvGen.mp
          ((hright_prop a ha hnone).symm.trans (hright_prop b hb (hab.symm.trans hnone)))
      · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · rcases M.cases_add4 b with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [hcls_old u ha] at hab hnone
            rw [hcls_old v hb] at hab
            have hnu : ¬ M.SameFace x u := fun h => hnone (by simp [h])
            have hnv : ¬ M.SameFace x v := fun h => by simp [hnu, h] at hab
            simp only [hnu, hnv, ↓reduceIte] at hab
            have huv : M.SameFace u v := Option.some.inj hab
            have hstep_untouched : ∀ w₁ w₂ : Fin M.F, ¬ M.SameFace x w₁ → M.fStep w₁ w₂ →
                (M.addEdge x y).fStep (M.oldFlag w₁) (M.oldFlag w₂) := by
              intro w₁ w₂ hnw hw
              rcases hw with rfl | rfl
              · exact Or.inl (M.extT0_old w₁).symm
              · refine Or.inr (addEdge_t1_other M x y w₁ ?_ ?_ ?_ ?_).symm
                · intro h; exact hnw (by rw [h]; exact M.sameFace_refl x)
                · intro h; exact hnw (by rw [h]; exact M.sameFace_t1 x)
                · intro h; exact hnw (by rw [h]; exact hsfxy)
                · intro h; exact hnw (by rw [h]; exact hsfxy.trans (M.sameFace_t1 y))
            have hwalk : ∀ w₁ w₂ : Fin M.F, Relation.EqvGen M.fStep w₁ w₂ → ¬ M.SameFace x w₁ →
                Relation.EqvGen (M.addEdge x y).fStep (M.oldFlag w₁) (M.oldFlag w₂) := by
              intro w₁ w₂ hw
              induction hw with
              | refl _ => intro _; exact Relation.EqvGen.refl _
              | rel c d hcd => intro hnc; exact Relation.EqvGen.rel _ _ (hstep_untouched c d hnc hcd)
              | symm c d hcd ih =>
                intro hnd
                exact (ih (fun hc => hnd (hc.trans (Quot.eqvGen_sound hcd)))).symm
              | trans c d e hcd _ ih1 ih2 =>
                intro hnc
                exact Relation.EqvGen.trans _ _ _ (ih1 hnc)
                  (ih2 (fun hd => hnc (hd.trans (Quot.eqvGen_sound hcd).symm)))
            exact hwalk u v (sameFace_iff_eqvGen.mp huv) hnu
          · exact absurd (Or.inr (Or.inl rfl)) hb
          · exact absurd (Or.inr (Or.inr rfl)) hb
          · exact absurd (hab.trans (hcls_new2 hb)) hnone
          · exact absurd (hab.trans (hcls_new3 hb)) hnone
        · exact absurd (Or.inr (Or.inl rfl)) ha
        · exact absurd (Or.inr (Or.inr rfl)) ha
        · exact absurd (hcls_new2 ha) hnone
        · exact absurd (hcls_new3 ha) hnone
  refine ⟨?_, hnot_same⟩
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_option_eq]

/-- Adding an edge inside a face preserves the Euler characteristic. -/
theorem eulerChar_addEdge (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).eulerChar = M.eulerChar := by
  have hM' := addEdge_isClosed hM hxy hne
  unfold eulerChar
  rw [card_vStep_addEdge hM hxy hne, card_eStep_add4 hM hM' rfl, (card_fStep_addEdge hM hxy hne).1]
  omega

/-- Adding an edge inside a face preserves orientability. -/
theorem isOrientable_addEdge_iff (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (M.oldFlag u), fun u => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := (hc (M.oldFlag u)).1; rwa [show (M.addEdge x y).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u] at h
    · by_cases h1 : u = x
      · subst h1
        have ha := (hc (M.oldFlag u)).2.1; rw [addEdge_t1_x] at ha
        have hb := (hc M.newFlag0).2.2; rw [show (M.addEdge u y).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hb
        have hd := (hc M.newFlag2).2.1; rw [addEdge_t1_new2] at hd
        exact bool_ne3 ha hb hd
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [hM.t1_t1]
          have ha := (hc (M.oldFlag x)).2.1; rw [addEdge_t1_x] at ha
          have hb := (hc M.newFlag0).2.2; rw [show (M.addEdge x y).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hb
          have hd := (hc M.newFlag2).2.1; rw [addEdge_t1_new2] at hd
          exact (bool_ne3 ha hb hd).symm
        · by_cases h3 : u = y
          · subst h3
            have ha := (hc (M.oldFlag u)).2.1; rw [addEdge_t1_y hM hxy hne] at ha
            have hb := (hc M.newFlag3).2.2; rw [show (M.addEdge x u).t2 M.newFlag3 = M.newFlag1 from M.extT2_new3] at hb
            have hd := (hc M.newFlag1).2.1; rw [addEdge_t1_new1] at hd
            exact bool_ne3 ha hb hd
          · by_cases h4 : u = M.t1 y
            · subst h4; rw [hM.t1_t1]
              have ha := (hc (M.oldFlag y)).2.1; rw [addEdge_t1_y hM hxy hne] at ha
              have hb := (hc M.newFlag3).2.2; rw [show (M.addEdge x y).t2 M.newFlag3 = M.newFlag1 from M.extT2_new3] at hb
              have hd := (hc M.newFlag1).2.1; rw [addEdge_t1_new1] at hd
              exact (bool_ne3 ha hb hd).symm
            · have h := (hc (M.oldFlag u)).2.1
              rwa [addEdge_t1_other M x y u h1 h2 h3 h4] at h
    · have h := (hc (M.oldFlag u)).2.2; rwa [show (M.addEdge x y).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u] at h
  · rintro ⟨c, hc⟩
    have hcy : c y = c x := by
      have hiter : ∀ k, c (M.faceStep^[k] x) = c x := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (bool_ne2 (hc (M.faceStep^[k] x)).1 (hc (M.t0 (M.faceStep^[k] x))).2.1).trans ih
      obtain ⟨k, rfl⟩ := hxy
      exact hiter k
    let c' : Fin (M.addEdge x y).F → Bool := fun z =>
      if h : z.1 < M.F then c ⟨z.1, h⟩
      else if z.1 = M.F ∨ z.1 = M.F + 3 then !c x
      else c x
    have hc'_old : ∀ u : Fin M.F, c' (M.oldFlag u) = c u := fun u => by simp [c', oldFlag, u.2]
    refine ⟨c', fun z => ?_⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 (M.oldFlag u)) ≠ _; rw [extT0_old, hc'_old, hc'_old]; exact (hc u).1
      · by_cases h1 : u = x
        · subst h1; rw [addEdge_t1_x, hc'_old]; simp [c', newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [addEdge_t1_t1x hM, hc'_old]
            have := (hc x).2.1; simp [c', newFlag2]; exact this.symm
          · by_cases h3 : u = y
            · subst h3; rw [addEdge_t1_y hM hxy hne, hc'_old]; simp [c', newFlag3, hcy]
            · by_cases h4 : u = M.t1 y
              · subst h4; rw [addEdge_t1_t1y hM hxy hne, hc'_old]
                have := (hc y).2.1; simp [c', newFlag1, ← hcy]; exact this.symm
              · rw [addEdge_t1_other M x y u h1 h2 h3 h4, hc'_old, hc'_old]; exact (hc u).2.1
      · change c' (M.extT2 (M.oldFlag u)) ≠ _; rw [extT2_old, hc'_old, hc'_old]; exact (hc u).2.2
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag0) ≠ _; rw [extT0_new0]; simp [c', newFlag0, newFlag1]
      · rw [addEdge_t1_new0, hc'_old]; simp [c', newFlag0]
      · change c' (M.extT2 M.newFlag0) ≠ _; rw [extT2_new0]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag1) ≠ _; rw [extT0_new1]; simp [c', newFlag0, newFlag1]
      · rw [addEdge_t1_new1, hc'_old]; simp [c', newFlag1]; rw [← hcy]; exact (hc y).2.1
      · change c' (M.extT2 M.newFlag1) ≠ _; rw [extT2_new1]; simp [c', newFlag1, newFlag3]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag2) ≠ _; rw [extT0_new2]; simp [c', newFlag2, newFlag3]
      · rw [addEdge_t1_new2, hc'_old]; simp [c', newFlag2]; exact (hc x).2.1
      · change c' (M.extT2 M.newFlag2) ≠ _; rw [extT2_new2]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag3) ≠ _; rw [extT0_new3]; simp [c', newFlag2, newFlag3]
      · rw [addEdge_t1_new3, hc'_old]; simp [c', newFlag3, hcy]
      · change c' (M.extT2 M.newFlag3) ≠ _; rw [extT2_new3]; simp [c', newFlag1, newFlag3]

/-- Face lengths of the two faces produced by `addEdge`. -/
theorem faceLength_addEdge (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {k : ℕ} (hk : k < M.faceLength x) (hky : M.faceStep^[k] x = y) :
    (M.addEdge x y).faceLength (M.oldFlag x) = k + 1 ∧
    (M.addEdge x y).faceLength (M.oldFlag y) = M.faceLength x - k + 1 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => hne (by simpa [hk0] using hky)
  have hM' := addEdge_isClosed hM hxy hne
  have ⟨hpref1, hk_step, hk1_step, hpref2, hLk_step, hLk1_step⟩ :=
    addEdge_faceStep_prefix hM hxy hne hk hky
  constructor
  · have hle : (M.addEdge x y).faceLength (M.oldFlag x) ≤ k + 1 :=
      Function.IsPeriodicPt.minimalPeriod_le (by omega) hk1_step
    by_contra hneL
    set p := (M.addEdge x y).faceLength (M.oldFlag x)
    have hp_pos : 0 < p := hM'.faceLength_pos (M.oldFlag x)
    have hp_lt : p < k + 1 := by omega
    have hper : (M.addEdge x y).faceStep^[p] (M.oldFlag x) = M.oldFlag x :=
      (M.addEdge x y).faceStep_iterate_faceLength (M.oldFlag x)
    by_cases hpk : p = k
    · rw [hpk, hk_step] at hper
      exact M.oldFlag_ne_newFlag1 x hper.symm
    · rw [hpref1 p (by omega)] at hper
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p < M.faceLength x)
        (hM.faceLength_pos x)).mp (M.oldFlag_injective hper)
      omega
  · have hle : (M.addEdge x y).faceLength (M.oldFlag y) ≤ M.faceLength x - k + 1 :=
      Function.IsPeriodicPt.minimalPeriod_le (by omega) hLk1_step
    by_contra hneL
    set p := (M.addEdge x y).faceLength (M.oldFlag y)
    have hp_pos : 0 < p := hM'.faceLength_pos (M.oldFlag y)
    have hp_lt : p < M.faceLength x - k + 1 := by omega
    have hper : (M.addEdge x y).faceStep^[p] (M.oldFlag y) = M.oldFlag y :=
      (M.addEdge x y).faceStep_iterate_faceLength (M.oldFlag y)
    by_cases hpLk : p = M.faceLength x - k
    · rw [hpLk, hLk_step] at hper
      exact M.oldFlag_ne_newFlag2 y hper.symm
    · rw [hpref2 p (by omega)] at hper
      have hy_eq : M.faceStep^[k + p] x = M.faceStep^[k] x :=
        (M.oldFlag_injective hper).trans hky.symm
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : k + p < M.faceLength x) hk).mp hy_eq
      omega

/-- Faces other than the face of `x` have the exact same `faceStep` and `faceLength` after
`addEdge`. -/
theorem addEdge_faceStep_untouched (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y)
    {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addEdge x y).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u) := by
  have hsfxy : M.SameFace x y := IsClosed.sameFace_of_sameFaceOrbit hxy
  change (M.addEdge x y).t1 (M.extT0 (M.oldFlag u)) = M.oldFlag (M.t1 (M.t0 u))
  rw [extT0_old]
  refine addEdge_t1_other M x y (M.t0 u) ?_ ?_ ?_ ?_
  · intro h; exact hu (by rw [← hM.t0_t0 u, h]; exact M.sameFace_t0 x)
  · intro h; exact hu (by rw [← hM.t0_t0 u, h]; exact (M.sameFace_t1 x).trans (M.sameFace_t0 _))
  · intro h; exact hu (by rw [← hM.t0_t0 u, h]; exact hsfxy.trans (M.sameFace_t0 y))
  · intro h; exact hu (by rw [← hM.t0_t0 u, h]; exact (hsfxy.trans (M.sameFace_t1 y)).trans (M.sameFace_t0 _))

theorem addEdge_faceLength_untouched (hM : M.IsClosed) (hxy : M.SameFaceOrbit x y)
    {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addEdge x y).faceLength (M.oldFlag u) = M.faceLength u := by
  have hiter : ∀ n, (M.addEdge x y).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact addEdge_faceStep_untouched hM hxy
        (fun h => hu (h.trans (M.sameFace_faceStep_iterate u n).symm))
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.addEdge x y).faceStep^[n] (M.oldFlag u) = M.oldFlag u ↔ M.faceStep^[n] u = u
  rw [hiter n, oldFlag_inj]

end AddEdge

/-! ## 2. Subdividing an edge (`subdivideEdge`) -/

/-- Subdivide the edge of `x` by inserting a new vertex of degree two (`a₀, a₁, a₂, a₃`). -/
abbrev subdivideEdge (M : Map) (x : Fin M.F) : Map where
  F := M.F + 4
  t0 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then M.newFlag0
      else if u = M.t0 x then M.newFlag1
      else if u = M.t2 x then M.newFlag2
      else if u = M.t0 (M.t2 x) then M.newFlag3
      else M.oldFlag (M.t0 u)
    else if z.1 = M.F then M.oldFlag x
    else if z.1 = M.F + 1 then M.oldFlag (M.t0 x)
    else if z.1 = M.F + 2 then M.oldFlag (M.t2 x)
    else M.oldFlag (M.t0 (M.t2 x))
  t1 z :=
    if h : z.1 < M.F then M.oldFlag (M.t1 ⟨z.1, h⟩)
    else if z.1 = M.F then M.newFlag1
    else if z.1 = M.F + 1 then M.newFlag0
    else if z.1 = M.F + 2 then M.newFlag3
    else M.newFlag2
  t2 := M.extT2

section SubdivideEdge

variable {M : Map} {x : Fin M.F}

private theorem sub_t0_x (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).t0 (M.oldFlag x) = M.newFlag0 := by simp [subdivideEdge, oldFlag, x.2]

private theorem sub_t0_t0x (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).t0 (M.oldFlag (M.t0 x)) = M.newFlag1 := by
  simp [subdivideEdge, oldFlag, (M.t0 x).2, hM.t0_ne x]

private theorem sub_t0_t2x (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).t0 (M.oldFlag (M.t2 x)) = M.newFlag2 := by
  simp [subdivideEdge, oldFlag, (M.t2 x).2, hM.t2_ne x, hM.t2_ne_t0 x]

private theorem sub_t0_t0t2x (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).t0 (M.oldFlag (M.t0 (M.t2 x))) = M.newFlag3 := by
  have h1 : M.t0 (M.t2 x) ≠ x := hM.t0_t2_ne x
  have h2 : M.t0 (M.t2 x) ≠ M.t0 x := fun h => hM.t2_ne x (hM.t0_injective h)
  have h3 : M.t0 (M.t2 x) ≠ M.t2 x := hM.t0_ne (M.t2 x)
  simp [subdivideEdge, oldFlag, (M.t0 (M.t2 x)).2, h1, h2, h3]

private theorem sub_t0_other (M : Map) (x u : Fin M.F)
    (h1 : u ≠ x) (h2 : u ≠ M.t0 x) (h3 : u ≠ M.t2 x) (h4 : u ≠ M.t0 (M.t2 x)) :
    (M.subdivideEdge x).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) := by
  simp [subdivideEdge, oldFlag, u.2, h1, h2, h3, h4]

private theorem sub_t0_new0 (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).t0 M.newFlag0 = M.oldFlag x := by simp [subdivideEdge, newFlag0]

private theorem sub_t0_new1 (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).t0 M.newFlag1 = M.oldFlag (M.t0 x) := by simp [subdivideEdge, newFlag1]

private theorem sub_t0_new2 (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).t0 M.newFlag2 = M.oldFlag (M.t2 x) := by simp [subdivideEdge, newFlag2]

private theorem sub_t0_new3 (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).t0 M.newFlag3 = M.oldFlag (M.t0 (M.t2 x)) := by simp [subdivideEdge, newFlag3]

private theorem sub_t1_old (M : Map) (x u : Fin M.F) :
    (M.subdivideEdge x).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
  simp [subdivideEdge, oldFlag, u.2]

private theorem sub_t1_new0 (M : Map) (x : Fin M.F) : (M.subdivideEdge x).t1 M.newFlag0 = M.newFlag1 := by
  simp [subdivideEdge, newFlag0]
private theorem sub_t1_new1 (M : Map) (x : Fin M.F) : (M.subdivideEdge x).t1 M.newFlag1 = M.newFlag0 := by
  simp [subdivideEdge, newFlag1]
private theorem sub_t1_new2 (M : Map) (x : Fin M.F) : (M.subdivideEdge x).t1 M.newFlag2 = M.newFlag3 := by
  simp [subdivideEdge, newFlag2]
private theorem sub_t1_new3 (M : Map) (x : Fin M.F) : (M.subdivideEdge x).t1 M.newFlag3 = M.newFlag2 := by
  simp [subdivideEdge, newFlag3]

private theorem sub_fStep_old_t0 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.subdivideEdge x).fStep (M.oldFlag u) (M.oldFlag (M.t0 u)) := by
  by_cases h1 : u = x
  · subst h1
    exact Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t0 (sub_t0_x M u))
      (Relation.EqvGen.trans _ M.newFlag1 _ (fRel_t1 (sub_t1_new0 M u)) (fRel_t0 (sub_t0_new1 M u)))
  · by_cases h2 : u = M.t0 x
    · subst h2; rw [hM.t0_t0]
      exact Relation.EqvGen.trans _ M.newFlag1 _ (fRel_t0 (sub_t0_t0x hM x))
        (Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t1 (sub_t1_new1 M x)) (fRel_t0 (sub_t0_new0 M x)))
    · by_cases h3 : u = M.t2 x
      · subst h3
        exact Relation.EqvGen.trans _ M.newFlag2 _ (fRel_t0 (sub_t0_t2x hM x))
          (Relation.EqvGen.trans _ M.newFlag3 _ (fRel_t1 (sub_t1_new2 M x)) (fRel_t0 (sub_t0_new3 M x)))
      · by_cases h4 : u = M.t0 (M.t2 x)
        · subst h4; rw [hM.t0_t0]
          exact Relation.EqvGen.trans _ M.newFlag3 _ (fRel_t0 (sub_t0_t0t2x hM x))
            (Relation.EqvGen.trans _ M.newFlag2 _ (fRel_t1 (sub_t1_new3 M x)) (fRel_t0 (sub_t0_new2 M x)))
        · exact fRel_t0 (sub_t0_other M x u h1 h2 h3 h4)

theorem subdivideEdge_isClosed (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).IsClosed := by
  refine ⟨by dsimp [subdivideEdge]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, extT2_extT2 hM z⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [sub_t0_x, sub_t0_new0]
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [sub_t0_t0x hM, sub_t0_new1]
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [sub_t0_t2x hM, sub_t0_new2]
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4; rw [sub_t0_t0t2x hM, sub_t0_new3]
              · rw [sub_t0_other M x u h1 h2 h3 h4,
                    sub_t0_other M x (M.t0 u)
                      (fun h => h2 (by rw [← h, hM.t0_t0]))
                      (fun h => h1 (hM.t0_injective h))
                      (fun h => h4 (by rw [← h, hM.t0_t0]))
                      (fun h => h3 (hM.t0_injective h)), hM.t0_t0]
      · rw [sub_t0_new0, sub_t0_x]
      · rw [sub_t0_new1, sub_t0_t0x hM]
      · rw [sub_t0_new2, sub_t0_t2x hM]
      · rw [sub_t0_new3, sub_t0_t0t2x hM]
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t1_old, sub_t1_old, hM.t1_t1]
      · rw [sub_t1_new0, sub_t1_new1]
      · rw [sub_t1_new1, sub_t1_new0]
      · rw [sub_t1_new2, sub_t1_new3]
      · rw [sub_t1_new3, sub_t1_new2]
  · intro z
    refine ⟨?_, ?_, extT2_ne hM z⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [sub_t0_x]; exact (M.oldFlag_ne_newFlag0 _).symm
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [sub_t0_t0x hM]; exact (M.oldFlag_ne_newFlag1 _).symm
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [sub_t0_t2x hM]; exact (M.oldFlag_ne_newFlag2 _).symm
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4; rw [sub_t0_t0t2x hM]; exact (M.oldFlag_ne_newFlag3 _).symm
              · rw [sub_t0_other M x u h1 h2 h3 h4]; exact M.oldFlag_injective.ne (hM.t0_ne u)
      · rw [sub_t0_new0]; exact M.oldFlag_ne_newFlag0 _
      · rw [sub_t0_new1]; exact M.oldFlag_ne_newFlag1 _
      · rw [sub_t0_new2]; exact M.oldFlag_ne_newFlag2 _
      · rw [sub_t0_new3]; exact M.oldFlag_ne_newFlag3 _
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t1_old]; exact M.oldFlag_injective.ne (hM.t1_ne u)
      · rw [sub_t1_new0]; intro h; have := congrArg Fin.val h; simp [newFlag0, newFlag1] at this
      · rw [sub_t1_new1]; intro h; have := congrArg Fin.val h; simp [newFlag0, newFlag1] at this
      · rw [sub_t1_new2]; intro h; have := congrArg Fin.val h; simp [newFlag2, newFlag3] at this
      · rw [sub_t1_new3]; intro h; have := congrArg Fin.val h; simp [newFlag2, newFlag3] at this
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.subdivideEdge x).t0 (M.extT2 (M.oldFlag u)) = M.extT2 ((M.subdivideEdge x).t0 (M.oldFlag u))
        rw [extT2_old]
        by_cases h1 : u = x
        · subst h1; rw [sub_t0_t2x hM, sub_t0_x, extT2_new0]
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [← hM.t0_t2, sub_t0_t0t2x hM, sub_t0_t0x hM, extT2_new1]
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [hM.t2_t2, sub_t0_x, sub_t0_t2x hM, extT2_new2]
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4
                have h22 : M.t2 (M.t0 (M.t2 x)) = M.t0 x := by rw [hM.t0_t2, hM.t2_t2]
                rw [h22, sub_t0_t0x hM, sub_t0_t0t2x hM, extT2_new3]
              · rw [sub_t0_other M x u h1 h2 h3 h4, extT2_old,
                    sub_t0_other M x (M.t2 u)
                      (fun h => h3 (by rw [← h, hM.t2_t2]))
                      (fun h => h4 (by
                        have h' := congrArg M.t2 h
                        rw [hM.t2_t2, ← hM.t0_t2] at h'; exact h'))
                      (fun h => h1 (hM.t2_injective h))
                      (fun h => h2 (hM.t2_injective (by rw [← hM.t0_t2]; exact h))), hM.t0_t2]
      · change (M.subdivideEdge x).t0 (M.extT2 M.newFlag0) = M.extT2 ((M.subdivideEdge x).t0 M.newFlag0)
        rw [extT2_new0, sub_t0_new2, sub_t0_new0, extT2_old]
      · change (M.subdivideEdge x).t0 (M.extT2 M.newFlag1) = M.extT2 ((M.subdivideEdge x).t0 M.newFlag1)
        rw [extT2_new1, sub_t0_new3, sub_t0_new1, extT2_old, hM.t0_t2]
      · change (M.subdivideEdge x).t0 (M.extT2 M.newFlag2) = M.extT2 ((M.subdivideEdge x).t0 M.newFlag2)
        rw [extT2_new2, sub_t0_new0, sub_t0_new2, extT2_old, hM.t2_t2]
      · change (M.subdivideEdge x).t0 (M.extT2 M.newFlag3) = M.extT2 ((M.subdivideEdge x).t0 M.newFlag3)
        rw [extT2_new3, sub_t0_new1, sub_t0_new3, extT2_old, hM.t0_t2, hM.t2_t2]
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change (M.subdivideEdge x).t0 (M.oldFlag u) ≠ M.extT2 (M.oldFlag u)
        rw [extT2_old]
        by_cases h1 : u = x
        · subst h1; rw [sub_t0_x]; exact (M.oldFlag_ne_newFlag0 _).symm
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [sub_t0_t0x hM]; exact (M.oldFlag_ne_newFlag1 _).symm
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [sub_t0_t2x hM]; exact (M.oldFlag_ne_newFlag2 _).symm
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4; rw [sub_t0_t0t2x hM]; exact (M.oldFlag_ne_newFlag3 _).symm
              · rw [sub_t0_other M x u h1 h2 h3 h4]; exact M.oldFlag_injective.ne (hM.t0_ne_t2 u)
      · change (M.subdivideEdge x).t0 M.newFlag0 ≠ M.extT2 M.newFlag0
        rw [sub_t0_new0, extT2_new0]; exact M.oldFlag_ne_newFlag2 _
      · change (M.subdivideEdge x).t0 M.newFlag1 ≠ M.extT2 M.newFlag1
        rw [sub_t0_new1, extT2_new1]; exact M.oldFlag_ne_newFlag3 _
      · change (M.subdivideEdge x).t0 M.newFlag2 ≠ M.extT2 M.newFlag2
        rw [sub_t0_new2, extT2_new2]; exact M.oldFlag_ne_newFlag0 _
      · change (M.subdivideEdge x).t0 M.newFlag3 ≠ M.extT2 M.newFlag3
        rw [sub_t0_new3, extT2_new3]; exact M.oldFlag_ne_newFlag1 _
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.subdivideEdge x).step (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact (sub_fStep_old_t0 hM x a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t1 (sub_t1_old M x a)
        · exact sRel_t2 (M.extT2_old a)) (hM.connected u v)
    have hto : ∀ z : Fin (M.subdivideEdge x).F,
        Relation.EqvGen (M.subdivideEdge x).step z (M.oldFlag x) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u x
      · exact sRel_t0 (sub_t0_new0 M x)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t0 x)) _ (sRel_t0 (sub_t0_new1 M x)) (hold _ x)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t2 x)) _ (sRel_t0 (sub_t0_new2 M x)) (hold _ x)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t0 (M.t2 x))) _ (sRel_t0 (sub_t0_new3 M x)) (hold _ x)
    exact Relation.EqvGen.trans _ (M.oldFlag x) _ (hto z₁) (hto z₂).symm

theorem card_vStep_subdivideEdge (M : Map) (x : Fin M.F) :
    Nat.card (Quot (M.subdivideEdge x).vStep) = Nat.card (Quot M.vStep) + 1 := by
  let cls : Fin (M.subdivideEdge x).F → Option (Quot M.vStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.vStep ⟨z.1, h⟩) else none
  have hsurj : Function.Surjective cls := by
    rintro (none | q)
    · exact ⟨M.newFlag0, by simp [cls, newFlag0]⟩
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q
      exact ⟨M.oldFlag u, by simp [cls, oldFlag, u.2]⟩
  have hinv : ∀ a b, (M.subdivideEdge x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t1_old]; simp [cls, oldFlag, u.2, (M.t1 u).2]; exact M.sameVertex_t1 u
      · rw [sub_t1_new0]; simp [cls, newFlag0, newFlag1]
      · rw [sub_t1_new1]; simp [cls, newFlag0, newFlag1]
      · rw [sub_t1_new2]; simp [cls, newFlag2, newFlag3]
      · rw [sub_t1_new3]; simp [cls, newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT2 (M.oldFlag u))
        rw [extT2_old]; simp [cls, oldFlag, u.2, (M.t2 u).2]; exact M.sameVertex_t2 u
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3]
  have hnew_conn : ∀ z : Fin (M.subdivideEdge x).F, ¬ z.1 < M.F →
      Relation.EqvGen (M.subdivideEdge x).vStep z M.newFlag0 := by
    intro z hz
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact absurd u.2 hz
    · exact Relation.EqvGen.refl _
    · exact vRel_t1 (sub_t1_new1 M x)
    · exact vRel_t2 M.extT2_new2
    · exact Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t1 (sub_t1_new3 M x)) (vRel_t2 M.extT2_new2)
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.subdivideEdge x).vStep a b := by
    intro a b hab
    by_cases ha : a.1 < M.F <;> by_cases hb : b.1 < M.F
    · simp only [cls, ha, hb, ↓reduceDIte, Option.some.injEq] at hab
      exact eqvGen_map M.oldFlag (fun u v huv => by
        rcases huv with rfl | rfl
        · exact Or.inl (sub_t1_old M x u).symm
        · exact Or.inr (M.extT2_old u).symm) (sameVertex_iff_eqvGen.mp hab)
    · simp [cls, ha, hb] at hab
    · simp [cls, ha, hb] at hab
    · exact Relation.EqvGen.trans _ M.newFlag0 _ (hnew_conn a ha) (hnew_conn b hb).symm
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_option_eq]

theorem card_eStep_subdivideEdge (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.subdivideEdge x).eStep) = Nat.card (Quot M.eStep) + 1 :=
  card_eStep_add4 hM (subdivideEdge_isClosed hM x) rfl

theorem card_fStep_subdivideEdge (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.subdivideEdge x).fStep) = Nat.card (Quot M.fStep) := by
  let cls : Fin (M.subdivideEdge x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 1 then Quot.mk M.fStep x
    else Quot.mk M.fStep (M.t2 x)
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.fStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.subdivideEdge x).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [sub_t0_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [sub_t0_t0x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameFace_t0 x).symm
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [sub_t0_t2x hM, hcls_old]; simp [cls, newFlag2]
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4; rw [sub_t0_t0t2x hM, hcls_old]; simp [cls, newFlag3]; exact (M.sameFace_t0 (M.t2 x)).symm
              · rw [sub_t0_other M x u h1 h2 h3 h4, hcls_old, hcls_old]; exact M.sameFace_t0 u
      · rw [sub_t0_new0, hcls_old]; simp [cls, newFlag0]
      · rw [sub_t0_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameFace_t0 x
      · rw [sub_t0_new2, hcls_old]; simp [cls, newFlag2]
      · rw [sub_t0_new3, hcls_old]; simp [cls, newFlag3]; exact M.sameFace_t0 (M.t2 x)
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t1_old, hcls_old, hcls_old]; exact M.sameFace_t1 u
      · rw [sub_t1_new0]; simp [cls, newFlag0, newFlag1]
      · rw [sub_t1_new1]; simp [cls, newFlag0, newFlag1]
      · rw [sub_t1_new2]; simp [cls, newFlag2, newFlag3]
      · rw [sub_t1_new3]; simp [cls, newFlag2, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameFace u v →
      Relation.EqvGen (M.subdivideEdge x).fStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact sub_fStep_old_t0 hM x a
      · exact fRel_t1 (sub_t1_old M x a)) (sameFace_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.subdivideEdge x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.fStep u ∧ Relation.EqvGen (M.subdivideEdge x).fStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], fRel_t0 (sub_t0_new0 M x)⟩
    · exact ⟨M.t0 x, by simp [cls, newFlag1]; exact M.sameFace_t0 x, fRel_t0 (sub_t0_new1 M x)⟩
    · exact ⟨M.t2 x, by simp [cls, newFlag2], fRel_t0 (sub_t0_new2 M x)⟩
    · exact ⟨M.t0 (M.t2 x), by simp [cls, newFlag3]; exact M.sameFace_t0 (M.t2 x), fRel_t0 (sub_t0_new3 M x)⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.subdivideEdge x).fStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem eulerChar_subdivideEdge (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).eulerChar = M.eulerChar := by
  unfold eulerChar
  rw [card_vStep_subdivideEdge, card_eStep_subdivideEdge hM, card_fStep_subdivideEdge hM]
  omega

theorem isOrientable_subdivideEdge_iff (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (M.oldFlag u), fun u => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : u = x
      · subst h1
        have ha := (hc (M.oldFlag u)).1; rw [sub_t0_x] at ha
        have hb := (hc M.newFlag0).2.1; rw [sub_t1_new0] at hb
        have hd := (hc M.newFlag1).1; rw [sub_t0_new1] at hd
        exact bool_ne3 ha hb hd
      · by_cases h2 : u = M.t0 x
        · subst h2; rw [hM.t0_t0]
          have ha := (hc (M.oldFlag x)).1; rw [sub_t0_x] at ha
          have hb := (hc M.newFlag0).2.1; rw [sub_t1_new0] at hb
          have hd := (hc M.newFlag1).1; rw [sub_t0_new1] at hd
          exact (bool_ne3 ha hb hd).symm
        · by_cases h3 : u = M.t2 x
          · subst h3
            have ha := (hc (M.oldFlag (M.t2 x))).1; rw [sub_t0_t2x hM] at ha
            have hb := (hc M.newFlag2).2.1; rw [sub_t1_new2] at hb
            have hd := (hc M.newFlag3).1; rw [sub_t0_new3] at hd
            exact bool_ne3 ha hb hd
          · by_cases h4 : u = M.t0 (M.t2 x)
            · subst h4; rw [hM.t0_t0]
              have ha := (hc (M.oldFlag (M.t2 x))).1; rw [sub_t0_t2x hM] at ha
              have hb := (hc M.newFlag2).2.1; rw [sub_t1_new2] at hb
              have hd := (hc M.newFlag3).1; rw [sub_t0_new3] at hd
              exact (bool_ne3 ha hb hd).symm
            · have h := (hc (M.oldFlag u)).1; rwa [sub_t0_other M x u h1 h2 h3 h4] at h
    · have h := (hc (M.oldFlag u)).2.1; rwa [sub_t1_old] at h
    · have h := (hc (M.oldFlag u)).2.2; rwa [show (M.subdivideEdge x).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u] at h
  · rintro ⟨c, hc⟩
    let c' : Fin (M.subdivideEdge x).F → Bool := fun z =>
      if h : z.1 < M.F then c ⟨z.1, h⟩
      else if z.1 = M.F then !c x
      else if z.1 = M.F + 1 then c x
      else if z.1 = M.F + 2 then c x
      else !c x
    have hc'_old : ∀ u : Fin M.F, c' (M.oldFlag u) = c u := fun u => by simp [c', oldFlag, u.2]
    have hct0 : c (M.t0 x) = !c x := by
      have h := (hc x).1; cases hx : c x <;> cases ht : c (M.t0 x) <;> simp_all
    have hct2 : c (M.t2 x) = !c x := by
      have h := (hc x).2.2; cases hx : c x <;> cases ht : c (M.t2 x) <;> simp_all
    have hct02 : c (M.t0 (M.t2 x)) = c x :=
      bool_ne2 (hc x).2.2 (hc (M.t2 x)).1
    refine ⟨c', fun z => ?_⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · by_cases h1 : u = x
        · subst h1; rw [sub_t0_x, hc'_old]; simp [c', newFlag0]
        · by_cases h2 : u = M.t0 x
          · subst h2; rw [sub_t0_t0x hM, hc'_old, hct0]; simp [c', newFlag1]
          · by_cases h3 : u = M.t2 x
            · subst h3; rw [sub_t0_t2x hM, hc'_old, hct2]; simp [c', newFlag2]
            · by_cases h4 : u = M.t0 (M.t2 x)
              · subst h4; rw [sub_t0_t0t2x hM, hc'_old, hct02]; simp [c', newFlag3]
              · rw [sub_t0_other M x u h1 h2 h3 h4, hc'_old, hc'_old]; exact (hc u).1
      · rw [sub_t1_old, hc'_old, hc'_old]; exact (hc u).2.1
      · change c' (M.extT2 (M.oldFlag u)) ≠ _; rw [extT2_old, hc'_old, hc'_old]; exact (hc u).2.2
    · refine ⟨?_, ?_, ?_⟩
      · rw [sub_t0_new0, hc'_old]; simp [c', newFlag0]
      · rw [sub_t1_new0]; simp [c', newFlag0, newFlag1]
      · change c' (M.extT2 M.newFlag0) ≠ _; rw [extT2_new0]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · rw [sub_t0_new1, hc'_old, hct0]; simp [c', newFlag1]
      · rw [sub_t1_new1]; simp [c', newFlag0, newFlag1]
      · change c' (M.extT2 M.newFlag1) ≠ _; rw [extT2_new1]; simp [c', newFlag1, newFlag3]
    · refine ⟨?_, ?_, ?_⟩
      · rw [sub_t0_new2, hc'_old, hct2]; simp [c', newFlag2]
      · rw [sub_t1_new2]; simp [c', newFlag2, newFlag3]
      · change c' (M.extT2 M.newFlag2) ≠ _; rw [extT2_new2]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · rw [sub_t0_new3, hc'_old, hct02]; simp [c', newFlag3]
      · rw [sub_t1_new3]; simp [c', newFlag2, newFlag3]
      · change c' (M.extT2 M.newFlag3) ≠ _; rw [extT2_new3]; simp [c', newFlag1, newFlag3]

/-- The newly inserted vertex of `subdivideEdge` has degree two (period 2 under `vertexStep`). -/
theorem subdivideEdge_newVertex_deg2 (M : Map) (x : Fin M.F) :
    Function.minimalPeriod (M.subdivideEdge x).vertexStep M.newFlag0 = 2 := by
  have h1 : (M.subdivideEdge x).vertexStep M.newFlag0 = M.newFlag3 := by
    change M.extT2 ((M.subdivideEdge x).t1 M.newFlag0) = M.newFlag3
    rw [sub_t1_new0, extT2_new1]
  have h2 : (M.subdivideEdge x).vertexStep M.newFlag3 = M.newFlag0 := by
    change M.extT2 ((M.subdivideEdge x).t1 M.newFlag3) = M.newFlag0
    rw [sub_t1_new3, extT2_new2]
  have hper : Function.IsPeriodicPt (M.subdivideEdge x).vertexStep 2 M.newFlag0 := by
    show (M.subdivideEdge x).vertexStep ((M.subdivideEdge x).vertexStep M.newFlag0) = M.newFlag0
    rw [h1, h2]
  have hle : Function.minimalPeriod (M.subdivideEdge x).vertexStep M.newFlag0 ≤ 2 :=
    hper.minimalPeriod_le (by omega)
  have hpos : 0 < Function.minimalPeriod (M.subdivideEdge x).vertexStep M.newFlag0 :=
    hper.minimalPeriod_pos (by omega)
  have hne1 : Function.minimalPeriod (M.subdivideEdge x).vertexStep M.newFlag0 ≠ 1 := by
    intro h
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    change (M.subdivideEdge x).vertexStep M.newFlag0 = M.newFlag0 at h
    rw [h1] at h
    have := congrArg Fin.val h; simp [newFlag0, newFlag3] at this
  omega

theorem sameVertex_subdivideEdge_old_iff (M : Map) (x : Fin M.F) {u v : Fin M.F} :
    (M.subdivideEdge x).SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v := by
  let cls : Fin (M.subdivideEdge x).F → Option (Quot M.vStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.vStep ⟨z.1, h⟩) else none
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [sub_t1_old]; simp [cls, oldFlag, w.2, (M.t1 w).2]; exact M.sameVertex_t1 w
          · rw [sub_t1_new0]; simp [cls, newFlag0, newFlag1]
          · rw [sub_t1_new1]; simp [cls, newFlag0, newFlag1]
          · rw [sub_t1_new2]; simp [cls, newFlag2, newFlag3]
          · rw [sub_t1_new3]; simp [cls, newFlag2, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [extT2_old]; simp [cls, oldFlag, w.2, (M.t2 w).2]; exact M.sameVertex_t2 w
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3])
        (sameVertex_iff_eqvGen.mp h)
    simp only [cls, oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    rw [sameVertex_iff_eqvGen]
    exact eqvGen_map M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (sub_t1_old M x a).symm
      · exact Or.inr (M.extT2_old a).symm) (sameVertex_iff_eqvGen.mp h)

theorem sameFace_subdivideEdge_old_iff (hM : M.IsClosed) (x : Fin M.F) {u v : Fin M.F} :
    (M.subdivideEdge x).SameFace (M.oldFlag u) (M.oldFlag v) ↔ M.SameFace u v := by
  let cls : Fin (M.subdivideEdge x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 1 then Quot.mk M.fStep x
    else Quot.mk M.fStep (M.t2 x)
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.fStep w := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [sub_t0_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t0 x
              · subst h2; rw [sub_t0_t0x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameFace_t0 x).symm
              · by_cases h3 : w = M.t2 x
                · subst h3; rw [sub_t0_t2x hM, hcls_old]; simp [cls, newFlag2]
                · by_cases h4 : w = M.t0 (M.t2 x)
                  · subst h4; rw [sub_t0_t0t2x hM, hcls_old]; simp [cls, newFlag3]; exact (M.sameFace_t0 (M.t2 x)).symm
                  · rw [sub_t0_other M x w h1 h2 h3 h4, hcls_old, hcls_old]; exact M.sameFace_t0 w
          · rw [sub_t0_new0, hcls_old]; simp [cls, newFlag0]
          · rw [sub_t0_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameFace_t0 x
          · rw [sub_t0_new2, hcls_old]; simp [cls, newFlag2]
          · rw [sub_t0_new3, hcls_old]; simp [cls, newFlag3]; exact M.sameFace_t0 (M.t2 x)
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [sub_t1_old, hcls_old, hcls_old]; exact M.sameFace_t1 w
          · rw [sub_t1_new0]; simp [cls, newFlag0, newFlag1]
          · rw [sub_t1_new1]; simp [cls, newFlag0, newFlag1]
          · rw [sub_t1_new2]; simp [cls, newFlag2, newFlag3]
          · rw [sub_t1_new3]; simp [cls, newFlag2, newFlag3])
        (sameFace_iff_eqvGen.mp h)
    rwa [hcls_old, hcls_old] at heq
  · intro h
    rw [sameFace_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact sub_fStep_old_t0 hM x a
      · exact fRel_t1 (sub_t1_old M x a)) (sameFace_iff_eqvGen.mp h)

theorem subdivideEdge_faceStep_untouched (M : Map) (x : Fin M.F)
    {u : Fin M.F} (hu1 : ¬ M.SameFace x u) (hu2 : ¬ M.SameFace (M.t2 x) u) :
    (M.subdivideEdge x).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u) := by
  unfold faceStep
  rw [sub_t0_other M x u
    (fun h => hu1 (by rw [h]; exact M.sameFace_refl x))
    (fun h => hu1 (by rw [h]; exact M.sameFace_t0 x))
    (fun h => hu2 (by rw [h]; exact M.sameFace_refl (M.t2 x)))
    (fun h => hu2 (by rw [h]; exact M.sameFace_t0 (M.t2 x))), sub_t1_old]

theorem subdivideEdge_faceLength_untouched (M : Map) (x : Fin M.F)
    {u : Fin M.F} (hu1 : ¬ M.SameFace x u) (hu2 : ¬ M.SameFace (M.t2 x) u) :
    (M.subdivideEdge x).faceLength (M.oldFlag u) = M.faceLength u := by
  have hiter : ∀ n, (M.subdivideEdge x).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact subdivideEdge_faceStep_untouched M x
        (fun h => hu1 (h.trans (M.sameFace_faceStep_iterate u n).symm))
        (fun h => hu2 (h.trans (M.sameFace_faceStep_iterate u n).symm))
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.subdivideEdge x).faceStep^[n] (M.oldFlag u) = M.oldFlag u ↔ M.faceStep^[n] u = u
  rw [hiter n, oldFlag_inj]

end SubdivideEdge

/-! ## 3. Adding a new leaf vertex inside a face (`addLeaf`) -/

/-- Add a new vertex of degree one inside the face of `x`, joined by a new edge to corner `x`. -/
abbrev addLeaf (M : Map) (x : Fin M.F) : Map where
  F := M.F + 4
  t0 := M.extT0
  t1 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then M.newFlag0
      else if u = M.t1 x then M.newFlag2
      else M.oldFlag (M.t1 u)
    else if z.1 = M.F then M.oldFlag x
    else if z.1 = M.F + 1 then M.newFlag3
    else if z.1 = M.F + 2 then M.oldFlag (M.t1 x)
    else M.newFlag1
  t2 := M.extT2

section AddLeaf

variable {M : Map} {x : Fin M.F}

private theorem leaf_t1_x (M : Map) (x : Fin M.F) :
    (M.addLeaf x).t1 (M.oldFlag x) = M.newFlag0 := by simp [addLeaf, oldFlag, x.2]

private theorem leaf_t1_t1x (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLeaf x).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
  simp [addLeaf, oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem leaf_t1_other (M : Map) (x u : Fin M.F) (h1 : u ≠ x) (h2 : u ≠ M.t1 x) :
    (M.addLeaf x).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
  simp [addLeaf, oldFlag, u.2, h1, h2]

private theorem leaf_t1_new0 (M : Map) (x : Fin M.F) : (M.addLeaf x).t1 M.newFlag0 = M.oldFlag x := by
  simp [addLeaf, newFlag0]
private theorem leaf_t1_new1 (M : Map) (x : Fin M.F) : (M.addLeaf x).t1 M.newFlag1 = M.newFlag3 := by
  simp [addLeaf, newFlag1]
private theorem leaf_t1_new2 (M : Map) (x : Fin M.F) : (M.addLeaf x).t1 M.newFlag2 = M.oldFlag (M.t1 x) := by
  simp [addLeaf, newFlag2]
private theorem leaf_t1_new3 (M : Map) (x : Fin M.F) : (M.addLeaf x).t1 M.newFlag3 = M.newFlag1 := by
  simp [addLeaf, newFlag3]

private theorem leaf_vStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addLeaf x).vStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  by_cases h1 : u = x
  · subst h1
    exact Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t1 (leaf_t1_x M u))
      (Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t2 M.extT2_new0) (vRel_t1 (leaf_t1_new2 M u)))
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]
      exact Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t1 (leaf_t1_t1x hM x))
        (Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t2 M.extT2_new2) (vRel_t1 (leaf_t1_new0 M x)))
    · exact vRel_t1 (leaf_t1_other M x u h1 h2)

private theorem leaf_fStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addLeaf x).fStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addLeaf x).fStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
    Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t1 (leaf_t1_x M x))
      (Relation.EqvGen.trans _ M.newFlag1 _ (fRel_t0 M.extT0_new0)
        (Relation.EqvGen.trans _ M.newFlag3 _ (fRel_t1 (leaf_t1_new1 M x))
          (Relation.EqvGen.trans _ M.newFlag2 _ (fRel_t0 M.extT0_new3) (fRel_t1 (leaf_t1_new2 M x)))))
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact fRel_t1 (leaf_t1_other M x u h1 h2)

theorem addLeaf_isClosed (hM : M.IsClosed) (x : Fin M.F) : (M.addLeaf x).IsClosed := by
  refine ⟨by dsimp [addLeaf]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨extT0_extT0 hM z, ?_, extT2_extT2 hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [leaf_t1_x, leaf_t1_new0]
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [leaf_t1_t1x hM, leaf_t1_new2]
        · rw [leaf_t1_other M x u h1 h2,
              leaf_t1_other M x (M.t1 u) (fun h => h2 (by rw [← h, hM.t1_t1]))
                (fun h => h1 (hM.t1_injective h)), hM.t1_t1]
    · rw [leaf_t1_new0, leaf_t1_x]
    · rw [leaf_t1_new1, leaf_t1_new3]
    · rw [leaf_t1_new2, leaf_t1_t1x hM]
    · rw [leaf_t1_new3, leaf_t1_new1]
  · intro z
    refine ⟨extT0_ne hM z, ?_, extT2_ne hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [leaf_t1_x]; exact (M.oldFlag_ne_newFlag0 _).symm
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [leaf_t1_t1x hM]; exact (M.oldFlag_ne_newFlag2 _).symm
        · rw [leaf_t1_other M x u h1 h2]; exact M.oldFlag_injective.ne (hM.t1_ne u)
    · rw [leaf_t1_new0]; exact M.oldFlag_ne_newFlag0 _
    · rw [leaf_t1_new1]; intro h; have := congrArg Fin.val h; simp [newFlag1, newFlag3] at this
    · rw [leaf_t1_new2]; exact M.oldFlag_ne_newFlag2 _
    · rw [leaf_t1_new3]; intro h; have := congrArg Fin.val h; simp [newFlag1, newFlag3] at this
  · intro z; exact ⟨extT0_extT2 hM z, extT0_ne_extT2 hM z⟩
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.addLeaf x).step (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (M.extT0_old a)
        · exact (leaf_vStep_old_t1 hM x a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (M.extT2_old a)) (hM.connected u v)
    have hto : ∀ z : Fin (M.addLeaf x).F,
        Relation.EqvGen (M.addLeaf x).step z (M.oldFlag x) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u x
      · exact sRel_t1 (leaf_t1_new0 M x)
      · exact Relation.EqvGen.trans _ M.newFlag0 _ (sRel_t0 M.extT0_new1) (sRel_t1 (leaf_t1_new0 M x))
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (leaf_t1_new2 M x)) (hold _ x)
      · exact Relation.EqvGen.trans _ M.newFlag2 _ (sRel_t0 M.extT0_new3)
          (Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (leaf_t1_new2 M x)) (hold _ x))
    exact Relation.EqvGen.trans _ (M.oldFlag x) _ (hto z₁) (hto z₂).symm

theorem card_vStep_addLeaf (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addLeaf x).vStep) = Nat.card (Quot M.vStep) + 1 := by
  let cls : Fin (M.addLeaf x).F → Option (Quot M.vStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.vStep ⟨z.1, h⟩)
    else if z.1 = M.F ∨ z.1 = M.F + 2 then some (Quot.mk M.vStep x)
    else none
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = some (Quot.mk M.vStep u) := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := by
    rintro (none | q)
    · exact ⟨M.newFlag1, by simp [cls, newFlag1]⟩
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q
      exact ⟨M.oldFlag u, hcls_old u⟩
  have hinv : ∀ a b, (M.addLeaf x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [leaf_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [leaf_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameVertex_t1 x).symm
          · rw [leaf_t1_other M x u h1 h2, hcls_old, hcls_old]; congr 1; exact M.sameVertex_t1 u
      · rw [leaf_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [leaf_t1_new1]; simp [cls, newFlag1, newFlag3]
      · rw [leaf_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameVertex_t1 x
      · rw [leaf_t1_new3]; simp [cls, newFlag1, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT2 (M.oldFlag u))
        rw [extT2_old, hcls_old, hcls_old]; congr 1; exact M.sameVertex_t2 u
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameVertex u v →
      Relation.EqvGen (M.addLeaf x).vStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact leaf_vStep_old_t1 hM x a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp huv)
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addLeaf x).vStep a b := by
    intro a b hab
    have hnone : ∀ z, cls z = none → Relation.EqvGen (M.addLeaf x).vStep z M.newFlag1 := by
      intro z hz
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · simp [cls, oldFlag, u.2] at hz
      · simp [cls, newFlag0] at hz
      · exact Relation.EqvGen.refl _
      · simp [cls, newFlag2] at hz
      · exact vRel_t1 (leaf_t1_new3 M x)
    have hsome : ∀ z q, cls z = some q →
        ∃ u : Fin M.F, Quot.mk M.vStep u = q ∧ Relation.EqvGen (M.addLeaf x).vStep z (M.oldFlag u) := by
      intro z q hz
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hcls_old] at hz; exact ⟨u, Option.some.inj hz, Relation.EqvGen.refl _⟩
      · simp only [cls, newFlag0, lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte, Option.some.injEq] at hz
        exact ⟨x, hz, vRel_t1 (leaf_t1_new0 M x)⟩
      · simp [cls, newFlag1] at hz
      · simp only [cls, newFlag2, show ¬ M.F + 2 < M.F by omega, ↓reduceDIte, or_true, ↓reduceIte,
          Option.some.injEq] at hz
        exact ⟨M.t1 x, (M.sameVertex_t1 x).symm.trans hz, vRel_t1 (leaf_t1_new2 M x)⟩
      · simp [cls, newFlag3] at hz
    cases hca : cls a with
    | none => exact Relation.EqvGen.trans _ M.newFlag1 _ (hnone a hca) (hnone b (hab.symm.trans hca)).symm
    | some q =>
      obtain ⟨u, hu, hau⟩ := hsome a q hca
      obtain ⟨v, hv, hbv⟩ := hsome b q (hab.symm.trans hca)
      exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
        (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.trans hv.symm)) hbv.symm)
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_option_eq]

theorem card_fStep_addLeaf (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addLeaf x).fStep) = Nat.card (Quot M.fStep) := by
  let cls : Fin (M.addLeaf x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩ else Quot.mk M.fStep x
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.fStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addLeaf x).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT0 (M.oldFlag u))
        rw [extT0_old, hcls_old, hcls_old]; exact M.sameFace_t0 u
      · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [extT0_new0]; simp [cls, newFlag0, newFlag1]
      · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [extT0_new1]; simp [cls, newFlag0, newFlag1]
      · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [extT0_new2]; simp [cls, newFlag2, newFlag3]
      · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [extT0_new3]; simp [cls, newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [leaf_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [leaf_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameFace_t1 x).symm
          · rw [leaf_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameFace_t1 u
      · rw [leaf_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [leaf_t1_new1]; simp [cls, newFlag1, newFlag3]
      · rw [leaf_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameFace_t1 x
      · rw [leaf_t1_new3]; simp [cls, newFlag1, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameFace u v →
      Relation.EqvGen (M.addLeaf x).fStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (M.extT0_old a)
      · exact leaf_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.addLeaf x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.fStep u ∧ Relation.EqvGen (M.addLeaf x).fStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], fRel_t1 (leaf_t1_new0 M x)⟩
    · exact ⟨x, by simp [cls, newFlag1],
        Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t0 M.extT0_new1) (fRel_t1 (leaf_t1_new0 M x))⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag2]; exact M.sameFace_t1 x, fRel_t1 (leaf_t1_new2 M x)⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag3]; exact M.sameFace_t1 x,
        Relation.EqvGen.trans _ M.newFlag2 _ (fRel_t0 M.extT0_new3) (fRel_t1 (leaf_t1_new2 M x))⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addLeaf x).fStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem eulerChar_addLeaf (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLeaf x).eulerChar = M.eulerChar := by
  have hM' := addLeaf_isClosed hM x
  unfold eulerChar
  rw [card_vStep_addLeaf hM, card_eStep_add4 hM hM' rfl, card_fStep_addLeaf hM]
  omega

theorem isOrientable_addLeaf_iff (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLeaf x).IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (M.oldFlag u), fun u => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := (hc (M.oldFlag u)).1; rwa [show (M.addLeaf x).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u] at h
    · by_cases h1 : u = x
      · subst h1
        have ha := (hc (M.oldFlag u)).2.1; rw [leaf_t1_x] at ha
        have hb := (hc M.newFlag0).2.2; rw [show (M.addLeaf u).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hb
        have hd := (hc M.newFlag2).2.1; rw [leaf_t1_new2] at hd
        exact bool_ne3 ha hb hd
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [hM.t1_t1]
          have ha := (hc (M.oldFlag x)).2.1; rw [leaf_t1_x] at ha
          have hb := (hc M.newFlag0).2.2; rw [show (M.addLeaf x).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hb
          have hd := (hc M.newFlag2).2.1; rw [leaf_t1_new2] at hd
          exact (bool_ne3 ha hb hd).symm
        · have h := (hc (M.oldFlag u)).2.1; rwa [leaf_t1_other M x u h1 h2] at h
    · have h := (hc (M.oldFlag u)).2.2; rwa [show (M.addLeaf x).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u] at h
  · rintro ⟨c, hc⟩
    let c' : Fin (M.addLeaf x).F → Bool := fun z =>
      if h : z.1 < M.F then c ⟨z.1, h⟩
      else if z.1 = M.F ∨ z.1 = M.F + 3 then !c x
      else c x
    have hc'_old : ∀ u : Fin M.F, c' (M.oldFlag u) = c u := fun u => by simp [c', oldFlag, u.2]
    refine ⟨c', fun z => ?_⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 (M.oldFlag u)) ≠ _; rw [extT0_old, hc'_old, hc'_old]; exact (hc u).1
      · by_cases h1 : u = x
        · subst h1; rw [leaf_t1_x, hc'_old]; simp [c', newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [leaf_t1_t1x hM, hc'_old]; simp [c', newFlag2]; exact (hc x).2.1.symm
          · rw [leaf_t1_other M x u h1 h2, hc'_old, hc'_old]; exact (hc u).2.1
      · change c' (M.extT2 (M.oldFlag u)) ≠ _; rw [extT2_old, hc'_old, hc'_old]; exact (hc u).2.2
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag0) ≠ _; rw [extT0_new0]; simp [c', newFlag0, newFlag1]
      · rw [leaf_t1_new0, hc'_old]; simp [c', newFlag0]
      · change c' (M.extT2 M.newFlag0) ≠ _; rw [extT2_new0]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag1) ≠ _; rw [extT0_new1]; simp [c', newFlag0, newFlag1]
      · rw [leaf_t1_new1]; simp [c', newFlag1, newFlag3]
      · change c' (M.extT2 M.newFlag1) ≠ _; rw [extT2_new1]; simp [c', newFlag1, newFlag3]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag2) ≠ _; rw [extT0_new2]; simp [c', newFlag2, newFlag3]
      · rw [leaf_t1_new2, hc'_old]; simp [c', newFlag2]; exact (hc x).2.1
      · change c' (M.extT2 M.newFlag2) ≠ _; rw [extT2_new2]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag3) ≠ _; rw [extT0_new3]; simp [c', newFlag2, newFlag3]
      · rw [leaf_t1_new3]; simp [c', newFlag1, newFlag3]
      · change c' (M.extT2 M.newFlag3) ≠ _; rw [extT2_new3]; simp [c', newFlag1, newFlag3]

theorem sameVertex_addLeaf_old_iff (hM : M.IsClosed) (x : Fin M.F) {u v : Fin M.F} :
    (M.addLeaf x).SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v := by
  let cls : Fin (M.addLeaf x).F → Option (Quot M.vStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.vStep ⟨z.1, h⟩)
    else if z.1 = M.F ∨ z.1 = M.F + 2 then some (Quot.mk M.vStep x)
    else none
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = some (Quot.mk M.vStep w) := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [leaf_t1_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t1 x
              · subst h2; rw [leaf_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameVertex_t1 x).symm
              · rw [leaf_t1_other M x w h1 h2, hcls_old, hcls_old]; congr 1; exact M.sameVertex_t1 w
          · rw [leaf_t1_new0, hcls_old]; simp [cls, newFlag0]
          · rw [leaf_t1_new1]; simp [cls, newFlag1, newFlag3]
          · rw [leaf_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameVertex_t1 x
          · rw [leaf_t1_new3]; simp [cls, newFlag1, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [extT2_old, hcls_old, hcls_old]; congr 1; exact M.sameVertex_t2 w
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3])
        (sameVertex_iff_eqvGen.mp h)
    rw [hcls_old, hcls_old] at heq
    exact Option.some.inj heq
  · intro h
    rw [sameVertex_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact leaf_vStep_old_t1 hM x a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp h)

theorem sameFace_addLeaf_old_iff (hM : M.IsClosed) (x : Fin M.F) {u v : Fin M.F} :
    (M.addLeaf x).SameFace (M.oldFlag u) (M.oldFlag v) ↔ M.SameFace u v := by
  let cls : Fin (M.addLeaf x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩ else Quot.mk M.fStep x
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.fStep w := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
            rw [extT0_old, hcls_old, hcls_old]; exact M.sameFace_t0 w
          · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [extT0_new0]; simp [cls, newFlag0, newFlag1]
          · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [extT0_new1]; simp [cls, newFlag0, newFlag1]
          · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [extT0_new2]; simp [cls, newFlag2, newFlag3]
          · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [extT0_new3]; simp [cls, newFlag2, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [leaf_t1_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t1 x
              · subst h2; rw [leaf_t1_t1x hM, hcls_old]; simp [cls, newFlag2]; exact (M.sameFace_t1 x).symm
              · rw [leaf_t1_other M x w h1 h2, hcls_old, hcls_old]; exact M.sameFace_t1 w
          · rw [leaf_t1_new0, hcls_old]; simp [cls, newFlag0]
          · rw [leaf_t1_new1]; simp [cls, newFlag1, newFlag3]
          · rw [leaf_t1_new2, hcls_old]; simp [cls, newFlag2]; exact M.sameFace_t1 x
          · rw [leaf_t1_new3]; simp [cls, newFlag1, newFlag3])
        (sameFace_iff_eqvGen.mp h)
    rwa [hcls_old, hcls_old] at heq
  · intro h
    rw [sameFace_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (M.extT0_old a)
      · exact leaf_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp h)

theorem addLeaf_faceStep_untouched (M : Map) (x : Fin M.F) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addLeaf x).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u) := by
  change (M.addLeaf x).t1 (M.extT0 (M.oldFlag u)) = M.oldFlag (M.t1 (M.t0 u))
  rw [extT0_old]
  refine leaf_t1_other M x (M.t0 u) ?_ ?_
  · intro h; exact hu ((M.sameFace_t0 u).trans (by rw [h]) |>.symm)
  · intro h; exact hu ((M.sameFace_t1 x).trans (by rw [← h]; exact (M.sameFace_t0 u).symm))

theorem addLeaf_faceLength_untouched (M : Map) (x : Fin M.F) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addLeaf x).faceLength (M.oldFlag u) = M.faceLength u := by
  have hiter : ∀ n, (M.addLeaf x).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact addLeaf_faceStep_untouched M x (fun h => hu (h.trans (M.sameFace_faceStep_iterate u n).symm))
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.addLeaf x).faceStep^[n] (M.oldFlag u) = M.oldFlag u ↔ M.faceStep^[n] u = u
  rw [hiter n, oldFlag_inj]

/-- Adding a leaf increases the length of the face of `x` by `2`. -/
theorem faceLength_addLeaf (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLeaf x).faceLength (M.oldFlag x) = M.faceLength x + 2 := by
  have hM' := addLeaf_isClosed hM x
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  have hpref : ∀ j ≤ L - 1, (M.addLeaf x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[j] x))) = M.oldFlag (M.faceStep^[j + 1] x)
      rw [extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
        intro h; exact hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      rw [leaf_t1_other M x _ hne1 hne2, Function.iterate_succ_apply']; rfl
  have hL0 : (M.addLeaf x).faceStep^[L] (M.oldFlag x) = M.newFlag2 := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    rw [Function.iterate_succ_apply', hpref (L - 1) (le_refl _)]
    change (M.addLeaf x).t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] x))) = M.newFlag2
    rw [extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0, leaf_t1_t1x hM]
  have hL1 : (M.addLeaf x).faceStep^[L + 1] (M.oldFlag x) = M.newFlag1 := by
    rw [Function.iterate_succ_apply', hL0]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag2) = M.newFlag1
    rw [extT0_new2, leaf_t1_new3]
  have hL2 : (M.addLeaf x).faceStep^[L + 2] (M.oldFlag x) = M.oldFlag x := by
    rw [Function.iterate_succ_apply', hL1]
    change (M.addLeaf x).t1 (M.extT0 M.newFlag1) = M.oldFlag x
    rw [extT0_new1, leaf_t1_new0]
  have hle : (M.addLeaf x).faceLength (M.oldFlag x) ≤ L + 2 :=
    Function.IsPeriodicPt.minimalPeriod_le (by omega) hL2
  by_contra hne
  set p := (M.addLeaf x).faceLength (M.oldFlag x)
  have hp_pos : 0 < p := hM'.faceLength_pos (M.oldFlag x)
  have hper : (M.addLeaf x).faceStep^[p] (M.oldFlag x) = M.oldFlag x :=
    (M.addLeaf x).faceStep_iterate_faceLength (M.oldFlag x)
  by_cases hpL : p = L
  · rw [hpL, hL0] at hper; exact M.oldFlag_ne_newFlag2 x hper.symm
  · by_cases hpL1 : p = L + 1
    · rw [hpL1, hL1] at hper; exact M.oldFlag_ne_newFlag1 x hper.symm
    · rw [hpref p (by omega)] at hper
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p < L) hLpos).mp (M.oldFlag_injective hper)
      omega

end AddLeaf

/-! ## 4. Adding a loop at a corner inside a face (`addLoop`) -/

/-- Add an untwisted loop at corner `x` inside its face. The new loop cuts off a monogon face
`{newFlag2, newFlag3}` of length `1`, and increases the length of the face of `x` by `1`. -/
abbrev addLoop (M : Map) (x : Fin M.F) : Map where
  F := M.F + 4
  t0 := M.extT0
  t1 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then M.newFlag0
      else if u = M.t1 x then M.newFlag1
      else M.oldFlag (M.t1 u)
    else if z.1 = M.F then M.oldFlag x
    else if z.1 = M.F + 1 then M.oldFlag (M.t1 x)
    else if z.1 = M.F + 2 then M.newFlag3
    else M.newFlag2
  t2 := M.extT2

section AddLoop

variable {M : Map} {x : Fin M.F}

private theorem loop_t1_x (M : Map) (x : Fin M.F) :
    (M.addLoop x).t1 (M.oldFlag x) = M.newFlag0 := by simp [addLoop, oldFlag, x.2]

private theorem loop_t1_t1x (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLoop x).t1 (M.oldFlag (M.t1 x)) = M.newFlag1 := by
  simp [addLoop, oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem loop_t1_other (M : Map) (x u : Fin M.F) (h1 : u ≠ x) (h2 : u ≠ M.t1 x) :
    (M.addLoop x).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
  simp [addLoop, oldFlag, u.2, h1, h2]

private theorem loop_t1_new0 (M : Map) (x : Fin M.F) : (M.addLoop x).t1 M.newFlag0 = M.oldFlag x := by
  simp [addLoop, newFlag0]
private theorem loop_t1_new1 (M : Map) (x : Fin M.F) : (M.addLoop x).t1 M.newFlag1 = M.oldFlag (M.t1 x) := by
  simp [addLoop, newFlag1]
private theorem loop_t1_new2 (M : Map) (x : Fin M.F) : (M.addLoop x).t1 M.newFlag2 = M.newFlag3 := by
  simp [addLoop, newFlag2]
private theorem loop_t1_new3 (M : Map) (x : Fin M.F) : (M.addLoop x).t1 M.newFlag3 = M.newFlag2 := by
  simp [addLoop, newFlag3]

private theorem loop_vStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addLoop x).vStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addLoop x).vStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
    Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t1 (loop_t1_x M x))
      (Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t2 M.extT2_new0)
        (Relation.EqvGen.trans _ M.newFlag3 _ (vRel_t1 (loop_t1_new2 M x))
          (Relation.EqvGen.trans _ M.newFlag1 _ (vRel_t2 M.extT2_new3) (vRel_t1 (loop_t1_new1 M x)))))
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact vRel_t1 (loop_t1_other M x u h1 h2)

private theorem loop_fStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addLoop x).fStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addLoop x).fStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
    Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t1 (loop_t1_x M x))
      (Relation.EqvGen.trans _ M.newFlag1 _ (fRel_t0 M.extT0_new0) (fRel_t1 (loop_t1_new1 M x)))
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact fRel_t1 (loop_t1_other M x u h1 h2)

theorem addLoop_isClosed (hM : M.IsClosed) (x : Fin M.F) : (M.addLoop x).IsClosed := by
  refine ⟨by dsimp [addLoop]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨extT0_extT0 hM z, ?_, extT2_extT2 hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [loop_t1_x, loop_t1_new0]
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [loop_t1_t1x hM, loop_t1_new1]
        · rw [loop_t1_other M x u h1 h2,
              loop_t1_other M x (M.t1 u) (fun h => h2 (by rw [← h, hM.t1_t1]))
                (fun h => h1 (hM.t1_injective h)), hM.t1_t1]
    · rw [loop_t1_new0, loop_t1_x]
    · rw [loop_t1_new1, loop_t1_t1x hM]
    · rw [loop_t1_new2, loop_t1_new3]
    · rw [loop_t1_new3, loop_t1_new2]
  · intro z
    refine ⟨extT0_ne hM z, ?_, extT2_ne hM z⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [loop_t1_x]; exact (M.oldFlag_ne_newFlag0 _).symm
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [loop_t1_t1x hM]; exact (M.oldFlag_ne_newFlag1 _).symm
        · rw [loop_t1_other M x u h1 h2]; exact M.oldFlag_injective.ne (hM.t1_ne u)
    · rw [loop_t1_new0]; exact M.oldFlag_ne_newFlag0 _
    · rw [loop_t1_new1]; exact M.oldFlag_ne_newFlag1 _
    · rw [loop_t1_new2]; intro h; have := congrArg Fin.val h; simp [newFlag2, newFlag3] at this
    · rw [loop_t1_new3]; intro h; have := congrArg Fin.val h; simp [newFlag2, newFlag3] at this
  · intro z; exact ⟨extT0_extT2 hM z, extT0_ne_extT2 hM z⟩
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.addLoop x).step (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (M.extT0_old a)
        · exact (loop_vStep_old_t1 hM x a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (M.extT2_old a)) (hM.connected u v)
    have hto : ∀ z : Fin (M.addLoop x).F,
        Relation.EqvGen (M.addLoop x).step z (M.oldFlag x) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u x
      · exact sRel_t1 (loop_t1_new0 M x)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (loop_t1_new1 M x)) (hold _ x)
      · exact Relation.EqvGen.trans _ M.newFlag0 _ (sRel_t2 M.extT2_new2) (sRel_t1 (loop_t1_new0 M x))
      · exact Relation.EqvGen.trans _ M.newFlag1 _ (sRel_t2 M.extT2_new3)
          (Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (loop_t1_new1 M x)) (hold _ x))
    exact Relation.EqvGen.trans _ (M.oldFlag x) _ (hto z₁) (hto z₂).symm

theorem card_vStep_addLoop (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addLoop x).vStep) = Nat.card (Quot M.vStep) := by
  let cls : Fin (M.addLoop x).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩ else Quot.mk M.vStep x
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.vStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addLoop x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [loop_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [loop_t1_t1x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameVertex_t1 x).symm
          · rw [loop_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 u
      · rw [loop_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [loop_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameVertex_t1 x
      · rw [loop_t1_new2]; simp [cls, newFlag2, newFlag3]
      · rw [loop_t1_new3]; simp [cls, newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT2 (M.oldFlag u))
        rw [extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 u
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameVertex u v →
      Relation.EqvGen (M.addLoop x).vStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact loop_vStep_old_t1 hM x a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.addLoop x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.vStep u ∧ Relation.EqvGen (M.addLoop x).vStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], vRel_t1 (loop_t1_new0 M x)⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag1]; exact M.sameVertex_t1 x, vRel_t1 (loop_t1_new1 M x)⟩
    · exact ⟨x, by simp [cls, newFlag2],
        Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t2 M.extT2_new2) (vRel_t1 (loop_t1_new0 M x))⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag3]; exact M.sameVertex_t1 x,
        Relation.EqvGen.trans _ M.newFlag1 _ (vRel_t2 M.extT2_new3) (vRel_t1 (loop_t1_new1 M x))⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addLoop x).vStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem card_fStep_addLoop (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addLoop x).fStep) = Nat.card (Quot M.fStep) + 1 := by
  let cls : Fin (M.addLoop x).F → Option (Quot M.fStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.fStep ⟨z.1, h⟩)
    else if z.1 = M.F ∨ z.1 = M.F + 1 then some (Quot.mk M.fStep x)
    else none
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = some (Quot.mk M.fStep u) := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := by
    rintro (none | q)
    · exact ⟨M.newFlag2, by simp [cls, newFlag2]⟩
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q; exact ⟨M.oldFlag u, hcls_old u⟩
  have hinv : ∀ a b, (M.addLoop x).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT0 (M.oldFlag u))
        rw [extT0_old, hcls_old, hcls_old]; congr 1; exact M.sameFace_t0 u
      · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [extT0_new0]; simp [cls, newFlag0, newFlag1]
      · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [extT0_new1]; simp [cls, newFlag0, newFlag1]
      · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [extT0_new2]; simp [cls, newFlag2, newFlag3]
      · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [extT0_new3]; simp [cls, newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [loop_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [loop_t1_t1x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameFace_t1 x).symm
          · rw [loop_t1_other M x u h1 h2, hcls_old, hcls_old]; congr 1; exact M.sameFace_t1 u
      · rw [loop_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [loop_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameFace_t1 x
      · rw [loop_t1_new2]; simp [cls, newFlag2, newFlag3]
      · rw [loop_t1_new3]; simp [cls, newFlag2, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameFace u v →
      Relation.EqvGen (M.addLoop x).fStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (M.extT0_old a)
      · exact loop_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp huv)
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addLoop x).fStep a b := by
    intro a b hab
    have hnone : ∀ z, cls z = none → Relation.EqvGen (M.addLoop x).fStep z M.newFlag2 := by
      intro z hz
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · simp [cls, oldFlag, u.2] at hz
      · simp [cls, newFlag0] at hz
      · simp [cls, newFlag1] at hz
      · exact Relation.EqvGen.refl _
      · exact fRel_t1 (loop_t1_new3 M x)
    have hsome : ∀ z q, cls z = some q →
        ∃ u : Fin M.F, Quot.mk M.fStep u = q ∧ Relation.EqvGen (M.addLoop x).fStep z (M.oldFlag u) := by
      intro z q hz
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hcls_old] at hz; exact ⟨u, Option.some.inj hz, Relation.EqvGen.refl _⟩
      · simp only [cls, newFlag0, lt_self_iff_false, ↓reduceDIte, true_or, ↓reduceIte, Option.some.injEq] at hz
        exact ⟨x, hz, fRel_t1 (loop_t1_new0 M x)⟩
      · simp only [cls, newFlag1, show ¬ M.F + 1 < M.F by omega, ↓reduceDIte, or_true, ↓reduceIte,
          Option.some.injEq] at hz
        exact ⟨M.t1 x, (M.sameFace_t1 x).symm.trans hz, fRel_t1 (loop_t1_new1 M x)⟩
      · simp [cls, newFlag2] at hz
      · simp [cls, newFlag3] at hz
    cases hca : cls a with
    | none => exact Relation.EqvGen.trans _ M.newFlag2 _ (hnone a hca) (hnone b (hab.symm.trans hca)).symm
    | some q =>
      obtain ⟨u, hu, hau⟩ := hsome a q hca
      obtain ⟨v, hv, hbv⟩ := hsome b q (hab.symm.trans hca)
      exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
        (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.trans hv.symm)) hbv.symm)
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_option_eq]

theorem eulerChar_addLoop (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLoop x).eulerChar = M.eulerChar := by
  have hM' := addLoop_isClosed hM x
  unfold eulerChar
  rw [card_vStep_addLoop hM, card_eStep_add4 hM hM' rfl, card_fStep_addLoop hM]
  omega

theorem isOrientable_addLoop_iff (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLoop x).IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (M.oldFlag u), fun u => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := (hc (M.oldFlag u)).1; rwa [show (M.addLoop x).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u] at h
    · by_cases h1 : u = x
      · subst h1
        have ha := (hc (M.oldFlag u)).2.1; rw [loop_t1_x] at ha
        have hb := (hc M.newFlag0).1; rw [show (M.addLoop u).t0 M.newFlag0 = M.newFlag1 from M.extT0_new0] at hb
        have hd := (hc M.newFlag1).2.1; rw [loop_t1_new1] at hd
        exact bool_ne3 ha hb hd
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [hM.t1_t1]
          have ha := (hc (M.oldFlag x)).2.1; rw [loop_t1_x] at ha
          have hb := (hc M.newFlag0).1; rw [show (M.addLoop x).t0 M.newFlag0 = M.newFlag1 from M.extT0_new0] at hb
          have hd := (hc M.newFlag1).2.1; rw [loop_t1_new1] at hd
          exact (bool_ne3 ha hb hd).symm
        · have h := (hc (M.oldFlag u)).2.1; rwa [loop_t1_other M x u h1 h2] at h
    · have h := (hc (M.oldFlag u)).2.2; rwa [show (M.addLoop x).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u] at h
  · rintro ⟨c, hc⟩
    let c' : Fin (M.addLoop x).F → Bool := fun z =>
      if h : z.1 < M.F then c ⟨z.1, h⟩
      else if z.1 = M.F ∨ z.1 = M.F + 3 then !c x
      else c x
    have hc'_old : ∀ u : Fin M.F, c' (M.oldFlag u) = c u := fun u => by simp [c', oldFlag, u.2]
    refine ⟨c', fun z => ?_⟩
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 (M.oldFlag u)) ≠ _; rw [extT0_old, hc'_old, hc'_old]; exact (hc u).1
      · by_cases h1 : u = x
        · subst h1; rw [loop_t1_x, hc'_old]; simp [c', newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [loop_t1_t1x hM, hc'_old]; simp [c', newFlag1]; exact (hc x).2.1.symm
          · rw [loop_t1_other M x u h1 h2, hc'_old, hc'_old]; exact (hc u).2.1
      · change c' (M.extT2 (M.oldFlag u)) ≠ _; rw [extT2_old, hc'_old, hc'_old]; exact (hc u).2.2
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag0) ≠ _; rw [extT0_new0]; simp [c', newFlag0, newFlag1]
      · rw [loop_t1_new0, hc'_old]; simp [c', newFlag0]
      · change c' (M.extT2 M.newFlag0) ≠ _; rw [extT2_new0]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag1) ≠ _; rw [extT0_new1]; simp [c', newFlag0, newFlag1]
      · rw [loop_t1_new1, hc'_old]; simp [c', newFlag1]; exact (hc x).2.1
      · change c' (M.extT2 M.newFlag1) ≠ _; rw [extT2_new1]; simp [c', newFlag1, newFlag3]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag2) ≠ _; rw [extT0_new2]; simp [c', newFlag2, newFlag3]
      · rw [loop_t1_new2]; simp [c', newFlag2, newFlag3]
      · change c' (M.extT2 M.newFlag2) ≠ _; rw [extT2_new2]; simp [c', newFlag0, newFlag2]
    · refine ⟨?_, ?_, ?_⟩
      · change c' (M.extT0 M.newFlag3) ≠ _; rw [extT0_new3]; simp [c', newFlag2, newFlag3]
      · rw [loop_t1_new3]; simp [c', newFlag2, newFlag3]
      · change c' (M.extT2 M.newFlag3) ≠ _; rw [extT2_new3]; simp [c', newFlag1, newFlag3]

/-- The new face `{newFlag2, newFlag3}` cut off by `addLoop` is a monogon of length `1`. -/
theorem faceLength_addLoop_monogon (M : Map) (x : Fin M.F) :
    (M.addLoop x).faceLength M.newFlag2 = 1 := by
  unfold faceLength
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
  change (M.addLoop x).t1 (M.extT0 M.newFlag2) = M.newFlag2
  rw [extT0_new2, loop_t1_new3]

/-- The length of the face of `x` increases by `1` under `addLoop`. -/
theorem faceLength_addLoop (hM : M.IsClosed) (x : Fin M.F) :
    (M.addLoop x).faceLength (M.oldFlag x) = M.faceLength x + 1 := by
  have hM' := addLoop_isClosed hM x
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  have hpref : ∀ j ≤ L - 1, (M.addLoop x).faceStep^[j] (M.oldFlag x) = M.oldFlag (M.faceStep^[j] x) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change (M.addLoop x).t1 (M.extT0 (M.oldFlag (M.faceStep^[j] x))) = M.oldFlag (M.faceStep^[j + 1] x)
      rw [extT0_old]
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := by
        intro h; exact hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      rw [loop_t1_other M x _ hne1 hne2, Function.iterate_succ_apply']; rfl
  have hL0 : (M.addLoop x).faceStep^[L] (M.oldFlag x) = M.newFlag1 := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    rw [Function.iterate_succ_apply', hpref (L - 1) (le_refl _)]
    change (M.addLoop x).t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] x))) = M.newFlag1
    rw [extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
      have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0, loop_t1_t1x hM]
  have hL1 : (M.addLoop x).faceStep^[L + 1] (M.oldFlag x) = M.oldFlag x := by
    rw [Function.iterate_succ_apply', hL0]
    change (M.addLoop x).t1 (M.extT0 M.newFlag1) = M.oldFlag x
    rw [extT0_new1, loop_t1_new0]
  have hle : (M.addLoop x).faceLength (M.oldFlag x) ≤ L + 1 :=
    Function.IsPeriodicPt.minimalPeriod_le (by omega) hL1
  by_contra hne
  set p := (M.addLoop x).faceLength (M.oldFlag x)
  have hp_pos : 0 < p := hM'.faceLength_pos (M.oldFlag x)
  have hper : (M.addLoop x).faceStep^[p] (M.oldFlag x) = M.oldFlag x :=
    (M.addLoop x).faceStep_iterate_faceLength (M.oldFlag x)
  by_cases hpL : p = L
  · rw [hpL, hL0] at hper; exact M.oldFlag_ne_newFlag1 x hper.symm
  · rw [hpref p (by omega)] at hper
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p < L) hLpos).mp (M.oldFlag_injective hper)
    omega

theorem sameVertex_addLoop_old_iff (hM : M.IsClosed) (x : Fin M.F) {u v : Fin M.F} :
    (M.addLoop x).SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v := by
  let cls : Fin (M.addLoop x).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩ else Quot.mk M.vStep x
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.vStep w := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [loop_t1_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t1 x
              · subst h2; rw [loop_t1_t1x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameVertex_t1 x).symm
              · rw [loop_t1_other M x w h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 w
          · rw [loop_t1_new0, hcls_old]; simp [cls, newFlag0]
          · rw [loop_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameVertex_t1 x
          · rw [loop_t1_new2]; simp [cls, newFlag2, newFlag3]
          · rw [loop_t1_new3]; simp [cls, newFlag2, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
            rw [extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 w
          · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [extT2_new0]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [extT2_new1]; simp [cls, newFlag1, newFlag3]
          · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [extT2_new2]; simp [cls, newFlag0, newFlag2]
          · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [extT2_new3]; simp [cls, newFlag1, newFlag3])
        (sameVertex_iff_eqvGen.mp h)
    rwa [hcls_old, hcls_old] at heq
  · intro h
    rw [sameVertex_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact loop_vStep_old_t1 hM x a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp h)

theorem sameFace_addLoop_old_iff (hM : M.IsClosed) (x : Fin M.F) {u v : Fin M.F} :
    (M.addLoop x).SameFace (M.oldFlag u) (M.oldFlag v) ↔ M.SameFace u v := by
  let cls : Fin (M.addLoop x).F → Option (Quot M.fStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.fStep ⟨z.1, h⟩)
    else if z.1 = M.F ∨ z.1 = M.F + 1 then some (Quot.mk M.fStep x)
    else none
  have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = some (Quot.mk M.fStep w) := fun w => by
    simp [cls, oldFlag, w.2]
  constructor
  · intro h
    have heq : cls (M.oldFlag u) = cls (M.oldFlag v) :=
      eqvGen_cls_eq cls (fun a b hab => by
        rcases hab with rfl | rfl
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
            rw [extT0_old, hcls_old, hcls_old]; congr 1; exact M.sameFace_t0 w
          · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [extT0_new0]; simp [cls, newFlag0, newFlag1]
          · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [extT0_new1]; simp [cls, newFlag0, newFlag1]
          · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [extT0_new2]; simp [cls, newFlag2, newFlag3]
          · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [extT0_new3]; simp [cls, newFlag2, newFlag3]
        · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · by_cases h1 : w = x
            · subst h1; rw [loop_t1_x, hcls_old]; simp [cls, newFlag0]
            · by_cases h2 : w = M.t1 x
              · subst h2; rw [loop_t1_t1x hM, hcls_old]; simp [cls, newFlag1]; exact (M.sameFace_t1 x).symm
              · rw [loop_t1_other M x w h1 h2, hcls_old, hcls_old]; congr 1; exact M.sameFace_t1 w
          · rw [loop_t1_new0, hcls_old]; simp [cls, newFlag0]
          · rw [loop_t1_new1, hcls_old]; simp [cls, newFlag1]; exact M.sameFace_t1 x
          · rw [loop_t1_new2]; simp [cls, newFlag2, newFlag3]
          · rw [loop_t1_new3]; simp [cls, newFlag2, newFlag3])
        (sameFace_iff_eqvGen.mp h)
    rw [hcls_old, hcls_old] at heq
    exact Option.some.inj heq
  · intro h
    rw [sameFace_iff_eqvGen]
    exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (M.extT0_old a)
      · exact loop_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp h)

theorem addLoop_faceStep_untouched (M : Map) (x : Fin M.F) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addLoop x).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u) := by
  change (M.addLoop x).t1 (M.extT0 (M.oldFlag u)) = M.oldFlag (M.t1 (M.t0 u))
  rw [extT0_old]
  refine loop_t1_other M x (M.t0 u) ?_ ?_
  · intro h; exact hu ((M.sameFace_t0 u).trans (by rw [h]) |>.symm)
  · intro h; exact hu ((M.sameFace_t1 x).trans (by rw [← h]; exact (M.sameFace_t0 u).symm))

theorem addLoop_faceLength_untouched (M : Map) (x : Fin M.F) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addLoop x).faceLength (M.oldFlag u) = M.faceLength u := by
  have hiter : ∀ n, (M.addLoop x).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact addLoop_faceStep_untouched M x (fun h => hu (h.trans (M.sameFace_faceStep_iterate u n).symm))
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.addLoop x).faceStep^[n] (M.oldFlag u) = M.oldFlag u ↔ M.faceStep^[n] u = u
  rw [hiter n, oldFlag_inj]

end AddLoop

end Map

end

end MinorDecomp
