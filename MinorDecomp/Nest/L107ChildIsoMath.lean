module

public import MinorDecomp.Nest.CycleSplit
public import MinorDecomp.Nest.SphereSplitHost
public import MinorDecomp.Wall.Lemma131PeelMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# `NodeMap` Isomorphisms and `concretePeelMap ≃ M.splitSide` (`L107ChildIsoMath`)

Defines `L107NodeMapIso` (a `Map.Iso` preserving `lab`), proves transfer lemmas for `IsValid`,
`eulerChar`, `IsNode`, `AppearsAround`, `IsCycle`, `OnCycle`, `SameFaceSide`, `CellRefinement`,
and `IsRenditionOn`, and constructs the explicit isomorphism `l107ChildPeelIsoSplit` between
`M.splitSide` and the concrete monotone-reindexed map `concretePeelMap` computed by Word-RAM
`peelMapBuild`.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. `L107NodeMapIso`: isomorphism of `NodeMap`s -/

@[expose] public section

/-- An isomorphism of `NodeMap`s: a `Map.Iso` on the underlying `Map`s that preserves vertex
labels. -/
structure L107NodeMapIso (M₁ M₂ : NodeMap) where
  toIso : Map.Iso M₁.toMap M₂.toMap
  map_lab : ∀ z : Fin M₁.F, M₂.lab (toIso.equiv z) = M₁.lab z

namespace L107NodeMapIso

/-- The underlying flag bijection `Fin M₁.F ≃ Fin M₂.F`. -/
abbrev equiv {M₁ M₂ : NodeMap} (e : L107NodeMapIso M₁ M₂) : Fin M₁.F ≃ Fin M₂.F :=
  e.toIso.equiv

/-- Inverse `NodeMap` isomorphism. -/
def symm {M₁ M₂ : NodeMap} (e : L107NodeMapIso M₁ M₂) : L107NodeMapIso M₂ M₁ where
  toIso := e.toIso.symm
  map_lab y := by
    have h := e.map_lab (e.equiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

end L107NodeMapIso

end

public section

namespace L107NodeMapIso

variable {M₁ M₂ : NodeMap} (e : L107NodeMapIso M₁ M₂)

theorem isValid_iff (e : L107NodeMapIso M₁ M₂) : M₁.IsValid ↔ M₂.IsValid := by
  suffices ∀ {A B : NodeMap} (f : L107NodeMapIso A B), A.IsValid → B.IsValid from
    ⟨this e, this e.symm⟩
  intro A B f hA
  have hcl : B.toMap.IsClosed := f.toIso.isClosed_iff.mp hA.1
  refine ⟨hcl, fun z => ?_, fun a b v ha hb => ?_⟩
  · obtain ⟨x, rfl⟩ := f.equiv.surjective z
    have h1 : B.t1 (f.equiv x) = f.equiv (A.t1 x) := (f.toIso.map_t1 x).symm
    have h2 : B.t2 (f.equiv x) = f.equiv (A.t2 x) := (f.toIso.map_t2 x).symm
    rw [h1, h2, f.map_lab, f.map_lab, f.map_lab]
    exact hA.2.1 x
  · obtain ⟨x, rfl⟩ := f.equiv.surjective a
    obtain ⟨y, rfl⟩ := f.equiv.surjective b
    rw [f.map_lab] at ha hb
    exact f.toIso.sameVertex_iff.mp (hA.2.2 x y v ha hb)

theorem eulerChar_eq (e : L107NodeMapIso M₁ M₂) : M₁.eulerChar = M₂.eulerChar :=
  e.toIso.eulerChar_eq

theorem isNode_iff (e : L107NodeMapIso M₁ M₂) (v : ℕ) : M₂.IsNode v ↔ M₁.IsNode v := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.equiv.symm y, (e.symm.map_lab y).trans hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨e.equiv x, (e.map_lab x).trans hx⟩

theorem appearsAround_iff {f : Fin M₁.F} {ω : List ℕ} :
    M₂.AppearsAround (e.equiv f) ω ↔ M₁.AppearsAround f ω := by
  suffices ∀ {A B : NodeMap} (φ : L107NodeMapIso A B) {x : Fin A.F} {l : List ℕ},
      A.AppearsAround x l → B.AppearsAround (φ.equiv x) l from
    ⟨fun h => by
        have h' := this e.symm h
        have hf : e.symm.equiv (e.equiv f) = f := e.equiv.symm_apply_apply f
        rw [hf] at h'; exact h',
     this e⟩
  rintro A B φ x l ⟨r, hfr, pos, hsm, hlt, hlab⟩
  refine ⟨φ.equiv r, φ.toIso.sameFace_iff.mp hfr, pos, hsm,
    fun i => by rw [← φ.toIso.faceLength_eq r]; exact hlt i,
    fun i => by rw [← φ.toIso.map_faceStep_iterate (pos i) r, φ.map_lab]; exact hlab i⟩

theorem isCycle_iff {Γ : List (Fin M₁.F)} :
    M₂.toMap.IsCycle (Γ.map e.equiv) ↔ M₁.toMap.IsCycle Γ := by
  constructor
  · rintro ⟨hlen, hv, he, hlink⟩
    have hlen' : 0 < Γ.length := by simpa using hlen
    refine ⟨hlen', ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hmi : (Γ.map e.equiv)[(⟨i.1, by simp [i.2]⟩ : Fin (Γ.map e.equiv).length)] = e.equiv Γ[i] :=
        List.getElem_map _
      have hmj : (Γ.map e.equiv)[(⟨j.1, by simp [j.2]⟩ : Fin (Γ.map e.equiv).length)] = e.equiv Γ[j] :=
        List.getElem_map _
      apply hv ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      rw [hmi, hmj]; exact e.toIso.sameVertex_iff.mp hsv
    · intro i j hij hse
      have hmi : (Γ.map e.equiv)[(⟨i.1, by simp [i.2]⟩ : Fin (Γ.map e.equiv).length)] = e.equiv Γ[i] :=
        List.getElem_map _
      have hmj : (Γ.map e.equiv)[(⟨j.1, by simp [j.2]⟩ : Fin (Γ.map e.equiv).length)] = e.equiv Γ[j] :=
        List.getElem_map _
      apply he ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      rw [hmi, hmj]; exact e.toIso.sameEdge_iff.mp hse
    · intro i
      have h := hlink ⟨i.1, by simp [i.2]⟩
      have hmi : (Γ.map e.equiv)[(⟨i.1, by simp [i.2]⟩ : Fin (Γ.map e.equiv).length)] = e.equiv Γ[i] :=
        List.getElem_map _
      have hmn : (Γ.map e.equiv)[(i.1 + 1) % (Γ.map e.equiv).length]'(Nat.mod_lt _ hlen) =
          e.equiv (Γ[(i.1 + 1) % Γ.length]'(Nat.mod_lt _ hlen')) := by
        simp only [List.length_map, List.getElem_map]
      rw [hmi, hmn, ← e.toIso.map_t0] at h
      exact e.toIso.sameVertex_iff.mpr h
  · rintro ⟨hlen, hv, he, hlink⟩
    refine ⟨by simpa using hlen, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < Γ.length := by simpa using i.2
      have hj : j.1 < Γ.length := by simpa using j.2
      have hmi : (Γ.map e.equiv)[i] = e.equiv Γ[i.1] := List.getElem_map _
      have hmj : (Γ.map e.equiv)[j] = e.equiv Γ[j.1] := List.getElem_map _
      rw [hmi, hmj] at hsv
      exact hv ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (e.toIso.sameVertex_iff.mpr hsv)
    · intro i j hij hse
      have hi : i.1 < Γ.length := by simpa using i.2
      have hj : j.1 < Γ.length := by simpa using j.2
      have hmi : (Γ.map e.equiv)[i] = e.equiv Γ[i.1] := List.getElem_map _
      have hmj : (Γ.map e.equiv)[j] = e.equiv Γ[j.1] := List.getElem_map _
      rw [hmi, hmj] at hse
      exact he ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (e.toIso.sameEdge_iff.mpr hse)
    · intro i
      have hi : i.1 < Γ.length := by simpa using i.2
      have hmi : (Γ.map e.equiv)[i] = e.equiv Γ[i.1] := List.getElem_map _
      have hmn : (Γ.map e.equiv)[(i.1 + 1) % (Γ.map e.equiv).length]'(Nat.mod_lt _ (by simpa using hlen)) =
          e.equiv (Γ[(i.1 + 1) % Γ.length]'(Nat.mod_lt _ hlen)) := by
        simp only [List.length_map, List.getElem_map]
      rw [hmi, hmn, ← e.toIso.map_t0]
      exact e.toIso.sameVertex_iff.mp (hlink ⟨i.1, hi⟩)

theorem onCycle_iff {Γ : List (Fin M₁.F)} (z : Fin M₁.F) :
    M₂.toMap.OnCycle (Γ.map e.equiv) (e.equiv z) ↔ M₁.toMap.OnCycle Γ z := by
  constructor
  · rintro ⟨c', hc', hse⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact ⟨c, hc, e.toIso.sameEdge_iff.mpr hse⟩
  · rintro ⟨c, hc, hse⟩
    exact ⟨e.equiv c, List.mem_map_of_mem hc, e.toIso.sameEdge_iff.mp hse⟩

theorem sameFaceSide_iff {Γ : List (Fin M₁.F)} (a b : Fin M₁.F) :
    M₂.toMap.SameFaceSide (Γ.map e.equiv) (e.equiv a) (e.equiv b) ↔
      M₁.toMap.SameFaceSide Γ a b := by
  have hfwd : ∀ {A B : NodeMap} (φ : L107NodeMapIso A B) (C : List (Fin A.F)) (u v : Fin A.F),
      A.toMap.SameFaceSide C u v →
        B.toMap.SameFaceSide (C.map φ.equiv) (φ.equiv u) (φ.equiv v) := by
    intro A B φ C u v h
    induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel x y hxy =>
      rcases hxy with (rfl | rfl) | ⟨rfl, hnot⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl (φ.toIso.map_t0 x)))
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (φ.toIso.map_t1 x)))
      · exact Relation.EqvGen.rel _ _
          (Or.inr ⟨φ.toIso.map_t2 x, fun hc => hnot ((φ.onCycle_iff x).mp hc)⟩)
  constructor
  · intro h
    have h' := hfwd e.symm (Γ.map e.equiv) (e.equiv a) (e.equiv b) h
    have hmap : (Γ.map e.equiv).map e.symm.equiv = Γ := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id Γ]
      exact List.map_congr_left fun x _ => e.equiv.symm_apply_apply x
    have ha : e.symm.equiv (e.equiv a) = a := e.equiv.symm_apply_apply a
    have hb : e.symm.equiv (e.equiv b) = b := e.equiv.symm_apply_apply b
    rw [hmap, ha, hb] at h'
    exact h'
  · exact hfwd e Γ a b

/-- Transport a `CellRefinement` across `L107NodeMapIso`, updating only `c.face` to `f'`. -/
def mapCellRefinement {c : Cell} (ref : CellRefinement M₁ c) (f' : ℕ) :
    CellRefinement M₂ ⟨c.ports, c.verts, c.edges, f'⟩ where
  faceA := e.equiv ref.faceA
  faceB := e.equiv ref.faceB
  chord a b := e.equiv (ref.chord a b)
  faceB_eq_of_ne_two h := congrArg e.equiv (ref.faceB_eq_of_ne_two h)
  faceA_ne_faceB_of_two h hsf := ref.faceA_ne_faceB_of_two h (e.toIso.sameFace_iff.mpr hsf)
  port_in_faceA p hp := by
    obtain ⟨z, hzf, hlz⟩ := ref.port_in_faceA p hp
    exact ⟨e.equiv z, e.toIso.sameFace_iff.mp hzf, (e.map_lab z).trans hlz⟩
  port_in_faceB p hp := by
    obtain ⟨z, hzf, hlz⟩ := ref.port_in_faceB p hp
    exact ⟨e.equiv z, e.toIso.sameFace_iff.mp hzf, (e.map_lab z).trans hlz⟩
  chord_lab a ha b hb hab := by
    obtain ⟨h1, h2⟩ := ref.chord_lab a ha b hb hab
    exact ⟨(e.map_lab _).trans h1,
      by rw [← e.toIso.map_t0]; exact (e.map_lab _).trans h2⟩
  chord_t0 a ha b hb hab := by
    rw [← e.toIso.map_t0]; exact congrArg e.equiv (ref.chord_t0 a ha b hb hab)
  chord_sameFace_faceA a ha b hb hab :=
    e.toIso.sameFace_iff.mp (ref.chord_sameFace_faceA a ha b hb hab)
  chord_t2_faceB_of_two h2 a ha b hb hab := by
    rw [← e.toIso.map_t2]
    exact e.toIso.sameFace_iff.mp (ref.chord_t2_faceB_of_two h2 a ha b hb hab)
  chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab' :=
    e.toIso.sameEdge_iff.symm.trans (ref.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
  tri_boundary h3 z hz := by
    obtain ⟨w, rfl⟩ := e.equiv.surjective z
    obtain ⟨a, ha, b, hb, hab, hse⟩ := ref.tri_boundary h3 w (e.toIso.sameFace_iff.mpr hz)
    exact ⟨a, ha, b, hb, hab, e.toIso.sameEdge_iff.mp hse⟩
  tri_t2_ne h3 a ha b hb hab hsf := by
    rw [← e.toIso.map_t2] at hsf
    exact ref.tri_t2_ne h3 a ha b hb hab (e.toIso.sameFace_iff.mpr hsf)

@[simp] theorem mapCellRefinement_faceA {c : Cell} (ref : CellRefinement M₁ c) (f' : ℕ) :
    (e.mapCellRefinement ref f').faceA = e.equiv ref.faceA := by rfl

@[simp] theorem mapCellRefinement_faceB {c : Cell} (ref : CellRefinement M₁ c) (f' : ℕ) :
    (e.mapCellRefinement ref f').faceB = e.equiv ref.faceB := by rfl

@[simp] theorem mapCellRefinement_chord {c : Cell} (ref : CellRefinement M₁ c) (f' : ℕ) (a b : ℕ) :
    (e.mapCellRefinement ref f').chord a b = e.equiv (ref.chord a b) := by rfl

private def l107IdxMap {n₁ n₂ : ℕ} (σ : Fin n₂ ≃ Fin n₁) : Fin (n₂ + 1) ≃ Fin (n₁ + 1) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv := Fin.cases rfl (fun k => by simp)
  right_inv := Fin.cases rfl (fun k => by simp)

/-- Transport `Rendition.IsRenditionOn` across `L107NodeMapIso` and any bijection `σ` reordering the
non-vortex cells (`cells₂[0]` corresponds to `cells₁[0]`). -/
theorem isRenditionOn_transport {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {outer₁ : Fin M₁.F} {c_ctr₁ : Cell} {ord₁ : List Cell}
    (hR : (Rendition.mk M₁ outer₁.1 (c_ctr₁ :: ord₁) 0).IsRenditionOn G V E Ω)
    {c_ctr₂ : Cell} (hctr_p : c_ctr₂.ports = c_ctr₁.ports)
    (hctr_v : c_ctr₂.verts = c_ctr₁.verts) (hctr_e : c_ctr₂.edges = c_ctr₁.edges)
    (hctr_f : ∀ hf : c_ctr₁.face < M₁.F, c_ctr₂.face = (e.equiv ⟨c_ctr₁.face, hf⟩).1)
    {ord₂ : List Cell} (σ : Fin ord₂.length ≃ Fin ord₁.length)
    (hord_p : ∀ j : Fin ord₂.length, ord₂[j].ports = ord₁[σ j].ports)
    (hord_v : ∀ j : Fin ord₂.length, ord₂[j].verts = ord₁[σ j].verts)
    (hord_e : ∀ j : Fin ord₂.length, ord₂[j].edges = ord₁[σ j].edges)
    (hord_f : ∀ j : Fin ord₂.length, ∀ hf : ord₁[σ j].face < M₁.F,
      ord₂[j].face = (e.equiv ⟨ord₁[σ j].face, hf⟩).1) :
    (Rendition.mk M₂ (e.equiv outer₁).1 (c_ctr₂ :: ord₂) 0).IsRenditionOn G V E Ω := by
  have hM₂ : M₂.IsValid := e.isValid_iff.mp hR.1
  have hχ₂ : M₂.eulerChar = 2 := e.eulerChar_eq.symm.trans hR.2.1
  have hctr_lt : c_ctr₁.face < M₁.F := (hR.2.2.2.2.1 c_ctr₁ List.mem_cons_self).2.2.2.1
  have hord_lt : ∀ k : Fin ord₁.length, ord₁[k].face < M₁.F := fun k =>
    (hR.2.2.2.2.1 ord₁[k] (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.2.1
  let idxMap : Fin (c_ctr₂ :: ord₂).length ≃ Fin (c_ctr₁ :: ord₁).length := l107IdxMap σ
  have hcell_eq : ∀ i : Fin (c_ctr₂ :: ord₂).length,
      (c_ctr₂ :: ord₂)[i].ports = (c_ctr₁ :: ord₁)[idxMap i].ports ∧
      (c_ctr₂ :: ord₂)[i].verts = (c_ctr₁ :: ord₁)[idxMap i].verts ∧
      (c_ctr₂ :: ord₂)[i].edges = (c_ctr₁ :: ord₁)[idxMap i].edges ∧
      ∃ hf : (c_ctr₁ :: ord₁)[idxMap i].face < M₁.F,
        (c_ctr₂ :: ord₂)[i].face = (e.equiv ⟨(c_ctr₁ :: ord₁)[idxMap i].face, hf⟩).1 :=
    Fin.cases
      ⟨hctr_p, hctr_v, hctr_e, hctr_lt, hctr_f hctr_lt⟩
      (fun k => ⟨hord_p k, hord_v k, hord_e k, hord_lt (σ k), hord_f k (hord_lt (σ k))⟩)
  have hface_fin : ∀ (i : Fin (c_ctr₂ :: ord₂).length) (hf₂ : (c_ctr₂ :: ord₂)[i].face < M₂.F)
      (hf₁ : (c_ctr₁ :: ord₁)[idxMap i].face < M₁.F),
      (⟨(c_ctr₂ :: ord₂)[i].face, hf₂⟩ : Fin M₂.F) =
        e.equiv ⟨(c_ctr₁ :: ord₁)[idxMap i].face, hf₁⟩ := fun i _ hf₁ => by
    obtain ⟨_, _, _, hf₁', heq⟩ := hcell_eq i
    exact Fin.ext heq
  refine ⟨hM₂, hχ₂, fun v hv => hR.2.2.1 v ((e.isNode_iff v).mp hv),
    ⟨(e.equiv outer₁).2, e.appearsAround_iff.mpr hR.2.2.2.1.2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    dsimp only at hc ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hp, hv, _, hf₁, hfeq⟩ := hcell_eq ⟨i, hi⟩
    have hP := hR.2.2.2.2.1 _ (List.getElem_mem (idxMap ⟨i, hi⟩).2)
    have hflt : (c_ctr₂ :: ord₂)[i].face < M₂.F := by
      change (c_ctr₂ :: ord₂)[(⟨i, hi⟩ : Fin (c_ctr₂ :: ord₂).length)].face < M₂.F
      rw [hfeq]; exact (e.equiv _).2
    refine ⟨hp ▸ hP.1, fun v hvp => hv ▸ hP.2.1 v (hp ▸ hvp), fun v hvv => hP.2.2.1 v (hv ▸ hvv),
      ⟨hflt, ?_⟩⟩
    have hfe : (⟨(c_ctr₂ :: ord₂)[i].face, hflt⟩ : Fin M₂.F) =
        e.equiv ⟨(c_ctr₁ :: ord₁)[idxMap ⟨i, hi⟩].face, hP.2.2.2.1⟩ := Fin.ext hfeq
    change M₂.AppearsAround _ (c_ctr₂ :: ord₂)[(⟨i, hi⟩ : Fin (c_ctr₂ :: ord₂).length)].ports
    rw [hfe, hp]
    exact e.appearsAround_iff.mpr hP.2.2.2.2
  · intro c hc hcf _
    dsimp only at hc hcf ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, _, hf₁, _⟩ := hcell_eq ⟨i, hi⟩
    have hfe : (⟨(c_ctr₂ :: ord₂)[i].face, hcf⟩ : Fin M₂.F) =
        e.equiv ⟨(c_ctr₁ :: ord₁)[idxMap ⟨i, hi⟩].face, hf₁⟩ := hface_fin ⟨i, hi⟩ hcf hf₁
    rw [hfe]
    intro hsf
    exact hR.2.2.2.2.2.1 _ (List.getElem_mem (idxMap ⟨i, hi⟩).2) hf₁ outer₁.2
      (e.toIso.sameFace_iff.mpr hsf)
  · intro a b hab ha hb
    dsimp only at ha hb ⊢
    obtain ⟨_, _, _, ha₁, _⟩ := hcell_eq a
    obtain ⟨_, _, _, hb₁, _⟩ := hcell_eq b
    rw [hface_fin a ha ha₁, hface_fin b hb hb₁]
    intro hsf
    exact hR.2.2.2.2.2.2.1 (idxMap a) (idxMap b) (fun h => hab (idxMap.injective h)) ha₁ hb₁
      (e.toIso.sameFace_iff.mpr hsf)
  · intro c hc j hj
    dsimp only at hc ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, hv, he, _, _⟩ := hcell_eq ⟨i, hi⟩
    obtain ⟨h, hE, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem (idxMap ⟨i, hi⟩).2) j (he ▸ hj)
    exact ⟨h, hE, hv ▸ h1, hv ▸ h2⟩
  · intro j hj
    obtain ⟨i₁, hi₁, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 j hj
    let i₂ : Fin (c_ctr₂ :: ord₂).length := idxMap.symm i₁
    refine ⟨i₂, ?_, fun i' hi' => ?_⟩
    · dsimp only
      have hce : (c_ctr₂ :: ord₂)[i₂].edges = (c_ctr₁ :: ord₁)[i₁].edges := by
        simpa [i₂] using (hcell_eq i₂).2.2.1
      rw [hce]; exact hi₁
    · have hce := (hcell_eq i').2.2.1
      have := huniq (idxMap i') (hce ▸ hi')
      exact idxMap.injective (this.trans (Equiv.apply_symm_apply idxMap i₁).symm)
  · intro v hv
    dsimp only
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with hn | ⟨c, hc, hvc⟩
    · exact Or.inl ((e.isNode_iff v).mpr hn)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      let i₂ : Fin (c_ctr₂ :: ord₂).length := idxMap.symm ⟨i, hi⟩
      refine Or.inr ⟨(c_ctr₂ :: ord₂)[i₂], List.getElem_mem i₂.2, ?_⟩
      have hce : (c_ctr₂ :: ord₂)[i₂].verts = (c_ctr₁ :: ord₁)[i].verts := by
        simpa [i₂] using (hcell_eq i₂).2.1
      rw [hce]; exact hvc
  · intro c hc v hv hn
    dsimp only at hc hn ⊢
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hp, hv', _, _, _⟩ := hcell_eq ⟨i, hi⟩
    change v ∈ (c_ctr₂ :: ord₂)[(⟨i, hi⟩ : Fin (c_ctr₂ :: ord₂).length)].ports
    rw [hp]
    exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem (idxMap ⟨i, hi⟩).2) v (hv' ▸ hv)
      ((e.isNode_iff v).mp hn)
  · intro a b hab v hva hvb
    obtain ⟨_, hva', _, _, _⟩ := hcell_eq a
    obtain ⟨_, hvb', _, _, _⟩ := hcell_eq b
    exact (e.isNode_iff v).mpr
      (hR.2.2.2.2.2.2.2.2.2.2.2 (idxMap a) (idxMap b) (fun h => hab (idxMap.injective h))
        v (hva' ▸ hva) (hvb' ▸ hvb))

end L107NodeMapIso

/-! ## 2. Explicit isomorphism `M.splitSide ≃ concretePeelMap` -/

/-- The concrete monotone-reindexed peeled map `concretePeelMap` computed by Word-RAM
`peelMapBuild` is isomorphic as a `NodeMap` to `M.splitSide`, with the bijection given by
`kept.idxOf ∘ splitOut`. -/
noncomputable def l107ChildPeelIsoSplit {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    let M_split := M.splitSide hM hχ C hC f_side
    let M_peel := concretePeelMap M C' kept
    { iso : L107NodeMapIso M_split M_peel //
      (∀ (z : Fin M.F) (hz : onChosenSide M.toMap C f_side z ∨ M.toMap.OnCycle C z),
        (iso.equiv (M.toMap.splitIn hM.1 hχ C hC f_side z hz)).1 = kept.idxOf z) ∧
      (∀ (x : Fin M_peel.F),
        M.toMap.splitOut hM.1 hχ C hC f_side (iso.equiv.symm x) = kept[x]) ∧
      (iso.equiv (M.toMap.splitBdryFlag hM.1 hχ C hC f_side)).1 =
        kept.idxOf (M.t2 (C'[0]'(by rw [Map.alignCycleToSide_length]; exact hC.1))) } := by
  intro C' kept M_split M_peel
  have hC'_len : C'.length = C.length := M.toMap.alignCycleToSide_length C f_side
  have hC'_cyc : M.toMap.IsCycle C' := M.toMap.alignCycleToSide_isCycle hM.1 hC f_side
  have hC'_side : ∀ c ∈ C', M.toMap.SameFaceSide C' f_side c :=
    M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  obtain ⟨hkept_nd, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  -- Equality of kept predicates:
  have hkeep_iff : ∀ z : Fin M.F,
      (onChosenSide M.toMap C f_side z ∨ M.toMap.OnCycle C z) ↔ z ∈ kept := by
    intro z
    rw [hkept_mem0 z]
    constructor
    · rintro (h | ⟨c, hc, hse⟩)
      · exact Or.inl h.symm
      · obtain ⟨_, _, hcov⟩ := M.toMap.cycle_two_sides hM.1 hχ hC
        rcases (M.toMap.sameEdge_iff hM.1).mp hse with h1 | h1 | h1 | h1
        · rw [h1]; exact hcov c hc f_side
        · subst h1
          rcases hcov c hc f_side with hs1 | hs2
          · exact Or.inl (Relation.EqvGen.trans _ c _ hs1 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
          · refine Or.inr ?_
            rw [← hM.1.t0_t2]
            exact Relation.EqvGen.trans _ (M.t2 c) _ hs2 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        · subst h1
          rcases hcov c hc f_side with hs1 | hs2
          · refine Or.inr ?_; rw [hM.1.t2_t2]; exact hs1
          · exact Or.inl hs2
        · subst h1
          rcases hcov c hc f_side with hs1 | hs2
          · refine Or.inr ?_
            rw [← hM.1.t0_t2, hM.1.t2_t2]
            exact Relation.EqvGen.trans _ c _ hs1 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          · exact Or.inl (Relation.EqvGen.trans _ (M.t2 c) _ hs2
              (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
    · rintro (h | h)
      · exact Or.inl h.symm
      · by_cases hon : M.toMap.OnCycle C z
        · exact Or.inr hon
        · have hon2 : ¬ M.toMap.OnCycle C (M.t2 z) := fun ⟨c, hc, hs⟩ =>
            hon ⟨c, hc, hs.trans (M.toMap.sameEdge_t2 z).symm⟩
          exact Or.inl (Relation.EqvGen.trans _ (M.t2 z) _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(hM.1.t2_t2 z).symm, hon2⟩))) h.symm)
  -- `normCycleFlag M C f_side i = C'[i]`:
  have hnorm_eq : ∀ i : Fin C.length,
      normCycleFlag M.toMap C f_side i = C'[i.1]'(hC'_len.symm ▸ i.2) := by
    intro i
    have hget : C'[i.1]'(hC'_len.symm ▸ i.2) =
        if M.toMap.SameFaceSide C f_side C[i.1] then C[i.1] else M.t2 C[i.1] :=
      List.getElem_map _
    rw [hget]
    dsimp only [normCycleFlag]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  -- Underlying bijection `Fin M_split.F ≃ Fin M_peel.F`:
  let eqv : Fin M_split.F ≃ Fin M_peel.F :=
    { toFun := fun x =>
        let z := M.toMap.splitOut hM.1 hχ C hC f_side x
        have hz := M.toMap.splitOut_mem hM.1 hχ hC x
        ⟨kept.idxOf z, List.idxOf_lt_length_of_mem ((hkeep_iff z).mp hz)⟩
      invFun := fun y =>
        M.toMap.splitIn hM.1 hχ C hC f_side kept[y] ((hkeep_iff kept[y]).mpr (List.getElem_mem y.2))
      left_inv := fun x => by
        dsimp only
        have hget : kept[kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side x)]'(
            List.idxOf_lt_length_of_mem ((hkeep_iff _).mp (M.toMap.splitOut_mem hM.1 hχ hC x))) =
            M.toMap.splitOut hM.1 hχ C hC f_side x := List.getElem_idxOf _
        exact Map.splitOut_injective hM.1 hχ hC ((Map.splitOut_splitIn ..).trans hget)
      right_inv := fun y => by
        apply Fin.ext
        show kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side
          (M.toMap.splitIn hM.1 hχ C hC f_side kept[y] _)) = y.1
        rw [Map.splitOut_splitIn]
        exact List.Nodup.idxOf_getElem hkept_nd y.1 y.2 }
  have hpeel_spec := concretePeelMap_spec hM hχ hC f_side side hside
  have hpeel_valid : M_peel.IsValid := by
    obtain ⟨_, _, _, _, _, hv, _⟩ := hpeel_spec; exact hv
  have hsplit_valid : M_split.IsValid := NodeMap.splitSide_isValid hM hχ hC
  have heqv_out : ∀ x : Fin M_split.F, kept[eqv x] = M.toMap.splitOut hM.1 hχ C hC f_side x := fun x =>
    List.getElem_idxOf _
  have hmap_t0 : ∀ x : Fin M_split.F, eqv (M_split.t0 x) = M_peel.t0 (eqv x) := by
    intro x
    have hmem : M.t0 (M.toMap.splitOut hM.1 hχ C hC f_side x) ∈ kept :=
      (hkeep_iff _).mp (by
        rw [← Map.splitSide_t0_out hM.1 hχ hC x]
        exact M.toMap.splitOut_mem hM.1 hχ hC (M_split.t0 x))
    have hlt : kept.idxOf (M.t0 kept[eqv x]) < kept.length := by
      rw [heqv_out x]; exact List.idxOf_lt_length_of_mem hmem
    apply Fin.ext
    have hL : (eqv (M_split.t0 x)).1 = kept.idxOf (M.t0 (M.toMap.splitOut hM.1 hχ C hC f_side x)) :=
      congrArg (fun z => kept.idxOf z) (Map.splitSide_t0_out hM.1 hχ hC x)
    have hR : (M_peel.t0 (eqv x)).1 = kept.idxOf (M.t0 kept[eqv x]) := by
      show (if hj : kept.idxOf (M.t0 kept[eqv x]) < kept.length then
        ⟨kept.idxOf (M.t0 kept[eqv x]), hj⟩ else eqv x).1 = _
      rw [dite_eq_left hlt]
    rw [hL, hR, heqv_out x]
  have hmap_t2 : ∀ x : Fin M_split.F, eqv (M_split.t2 x) = M_peel.t2 (eqv x) := by
    intro x
    have hmem : M.t2 (M.toMap.splitOut hM.1 hχ C hC f_side x) ∈ kept :=
      (hkeep_iff _).mp (by
        rw [← Map.splitSide_t2_out hM.1 hχ hC x]
        exact M.toMap.splitOut_mem hM.1 hχ hC (M_split.t2 x))
    have hlt : kept.idxOf (M.t2 kept[eqv x]) < kept.length := by
      rw [heqv_out x]; exact List.idxOf_lt_length_of_mem hmem
    apply Fin.ext
    have hL : (eqv (M_split.t2 x)).1 = kept.idxOf (M.t2 (M.toMap.splitOut hM.1 hχ C hC f_side x)) :=
      congrArg (fun z => kept.idxOf z) (Map.splitSide_t2_out hM.1 hχ hC x)
    have hR : (M_peel.t2 (eqv x)).1 = kept.idxOf (M.t2 kept[eqv x]) := by
      show (if hj : kept.idxOf (M.t2 kept[eqv x]) < kept.length then
        ⟨kept.idxOf (M.t2 kept[eqv x]), hj⟩ else eqv x).1 = _
      rw [dite_eq_left hlt]
    rw [hL, hR, heqv_out x]
  have hmap_t1 : ∀ x : Fin M_split.F, eqv (M_split.t1 x) = M_peel.t1 (eqv x) := by
    intro x
    obtain ⟨e_p, f_p, hep_val, hep_symm, hfp_val, hMv_p, _, _, ht0_p, _, _, _, hfl_p, hiter_p, hface_p⟩ :=
      hpeel_spec
    -- Notice `eqv x = e_p ⟨splitOut x, _⟩`:
    have heqv_ep : ∀ (w : Fin M_split.F),
        ∃ hw, eqv w = e_p ⟨M.toMap.splitOut hM.1 hχ C hC f_side w, hw⟩ := fun w => by
      have hmw : M.toMap.splitOut hM.1 hχ C hC f_side w ∈ kept :=
        (hkeep_iff _).mp (M.toMap.splitOut_mem hM.1 hχ hC w)
      have hw : M.toMap.SameFaceSide C' f_side (M.toMap.splitOut hM.1 hχ C hC f_side w) ∨
          M.toMap.SameFaceSide C' f_side (M.t2 (M.toMap.splitOut hM.1 hχ C hC f_side w)) :=
        ((hkept_mem0 _).mp hmw).imp (hC'_sfs _ _).mpr (hC'_sfs _ _).mpr
      exact ⟨hw, Fin.ext (hep_val ⟨_, hw⟩).symm⟩
    by_cases hin : onChosenSide M.toMap C f_side (M.toMap.splitOut hM.1 hχ C hC f_side x)
    · -- Interior flag: both `M_split.t1` and `M_peel.t1` act as `M.t1`!
      have ht1_s : M.toMap.splitOut hM.1 hχ C hC f_side (M_split.t1 x) =
          M.t1 (M.toMap.splitOut hM.1 hχ C hC f_side x) :=
        Map.splitSide_t1_inSide hM.1 hχ hC x hin
      have hfs_t0 : M.toMap.SameFaceSide C' f_side (M.t0 (M.toMap.splitOut hM.1 hχ C hC f_side x)) :=
        (hC'_sfs _ _).mpr (Relation.EqvGen.trans _ _ _ hin.symm
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
      obtain ⟨hf0, _, hiter0, _, _, _⟩ := hface_p _ hfs_t0
      have h1 := hiter0 1
      simp only [Function.iterate_one] at h1
      have ht0_eq : M_peel.t0 (eqv x) = e_p ⟨M.t0 (M.toMap.splitOut hM.1 hχ C hC f_side x), hf0⟩ := by
        rw [← hmap_t0 x]
        apply Fin.ext
        rw [hep_val]
        show kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side (M_split.t0 x)) =
            kept.idxOf (M.t0 (M.toMap.splitOut hM.1 hχ C hC f_side x))
        exact congrArg (fun z => kept.idxOf z) (Map.splitSide_t0_out hM.1 hχ hC x)
      have ht1_p : (e_p.symm (M_peel.t1 (eqv x))).1 = M.t1 (M.toMap.splitOut hM.1 hχ C hC f_side x) := by
        have hstep : M_peel.t1 (eqv x) = M_peel.faceStep (M_peel.t0 (eqv x)) := by
          change _ = M_peel.t1 (M_peel.t0 (M_peel.t0 (eqv x))); rw [hpeel_valid.1.t0_t0]
        rw [hstep, ht0_eq, h1]
        change M.t1 (M.t0 (M.t0 _)) = _
        rw [hM.1.t0_t0]
      apply Fin.ext
      have h2 := hep_val (e_p.symm (M_peel.t1 (eqv x)))
      rw [Equiv.apply_symm_apply, ht1_p] at h2
      show kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side (M_split.t1 x)) = (M_peel.t1 (eqv x)).1
      rw [ht1_s, h2]
    · -- Boundary face flag: both `M_split` and `M_peel` traverse `M.t2 (C'[i])` in the same order!
      let bdry : Fin M_split.F := M.toMap.splitBdryFlag hM.1 hχ C hC f_side
      have hsf_b : M_split.toMap.SameFace bdry x :=
        (Map.splitSide_bdryFace_iff hM.1 hχ hC x).mpr hin
      have hbdry_eq : ∀ i : Fin C.length,
          eqv (M_split.toMap.faceStep^[i.1] bdry) = M_peel.toMap.faceStep^[i.1] f_p := by
        intro i
        have hs := Map.splitSide_bdryFace_iterate hM.1 hχ hC (side := f_side) i.1
        have hmod : i.1 % C.length = i.1 := Nat.mod_eq_of_lt i.2
        have hp := (hiter_p ⟨i.1, hC'_len.symm ▸ i.2⟩).1
        apply Fin.ext
        have h1 : (eqv (M_split.toMap.faceStep^[i.1] bdry)).1 =
            kept.idxOf (M.t2 (C'[i.1]'(hC'_len.symm ▸ i.2))) := by
          have hni : normCycleFlag M.toMap C f_side ⟨i.1 % C.length, Nat.mod_lt _ hC.1⟩ =
              normCycleFlag M.toMap C f_side i := by congr 1; exact Fin.ext hmod
          have hstep : M.toMap.splitOut hM.1 hχ C hC f_side (M_split.toMap.faceStep^[i.1] bdry) =
              M.t2 (C'[i.1]'(hC'_len.symm ▸ i.2)) :=
            hs.trans (congrArg M.t2 (hni.trans (hnorm_eq i)))
          exact congrArg (fun z => kept.idxOf z) hstep
        have h2 : (M_peel.toMap.faceStep^[i.1] f_p).1 =
            kept.idxOf (M.t2 (C'[i.1]'(hC'_len.symm ▸ i.2))) := by
          have := hep_val (e_p.symm (M_peel.toMap.faceStep^[i.1] f_p))
          rw [Equiv.apply_symm_apply, hp] at this
          exact this
        exact h1.trans h2.symm
      have hfl_s : M_split.toMap.faceLength bdry = C.length :=
        Map.splitSide_bdryFace_length hM.1 hχ hC
      have hfl_p' : M_peel.toMap.faceLength f_p = C.length := hfl_p.trans hC'_len
      rcases hsplit_valid.1.sameFace_iff_orbits.mp hsf_b with horb | horb
      · -- `x = M_split.faceStep^[i] bdry`: `t1 x = t0 (faceStep^[(i + L - 1) % L] bdry)`!
        obtain ⟨i, hiL, hxi⟩ := hsplit_valid.1.exists_lt_faceLength_of_sameFaceOrbit horb
        rw [hfl_s] at hiL
        let ip : Fin C.length := ⟨(i + C.length - 1) % C.length, Nat.mod_lt _ hC.1⟩
        have hip_nxt : (ip.1 + 1) % C.length = i := by
          dsimp only [ip]
          rw [Nat.mod_add_mod, show i + C.length - 1 + 1 = i + C.length by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
        have hx_step_s : M_split.toMap.faceStep (M_split.toMap.faceStep^[ip.1] bdry) = x := by
          rw [(Function.iterate_succ_apply' M_split.toMap.faceStep ip.1 bdry).symm,
            Nat.succ_eq_add_one, ← M_split.toMap.faceStep_iterate_mod_faceLength bdry (ip.1 + 1),
            hfl_s, hip_nxt, hxi]
        have hx_step_p : M_peel.toMap.faceStep (M_peel.toMap.faceStep^[ip.1] f_p) = eqv x := by
          rw [← hxi, hbdry_eq ⟨i, hiL⟩,
            (Function.iterate_succ_apply' M_peel.toMap.faceStep ip.1 f_p).symm,
            Nat.succ_eq_add_one, ← M_peel.toMap.faceStep_iterate_mod_faceLength f_p (ip.1 + 1),
            hfl_p', hip_nxt]
        have ht1_s' : M_split.t1 x = M_split.t0 (M_split.toMap.faceStep^[ip.1] bdry) := by
          rw [← hx_step_s]; change M_split.t1 (M_split.t1 (M_split.t0 _)) = _; rw [hsplit_valid.1.t1_t1]
        have ht1_p' : M_peel.t1 (eqv x) = M_peel.t0 (M_peel.toMap.faceStep^[ip.1] f_p) := by
          rw [← hx_step_p]; change M_peel.t1 (M_peel.t1 (M_peel.t0 _)) = _; rw [hpeel_valid.1.t1_t1]
        rw [ht1_s', ht1_p', hmap_t0, hbdry_eq ip]
      · -- `M_split.t0 x = M_split.faceStep^[i] bdry`: `t1 x = faceStep^[(i + 1) % L] bdry`!
        have horb' : M_split.toMap.SameFaceOrbit bdry (M_split.t0 x) :=
          hsplit_valid.1.sameFaceOrbit_t0_iff.mp horb
        obtain ⟨i, hiL, hxi⟩ := hsplit_valid.1.exists_lt_faceLength_of_sameFaceOrbit horb'
        rw [hfl_s] at hiL
        let inxt : Fin C.length := ⟨(i + 1) % C.length, Nat.mod_lt _ hC.1⟩
        have ht1_s' : M_split.t1 x = M_split.toMap.faceStep^[inxt.1] bdry := by
          have h1 : M_split.t1 x = M_split.toMap.faceStep (M_split.t0 x) := by
            change _ = M_split.t1 (M_split.t0 (M_split.t0 x)); rw [hsplit_valid.1.t0_t0]
          rw [h1, ← hxi, (Function.iterate_succ_apply' M_split.toMap.faceStep i bdry).symm,
            Nat.succ_eq_add_one, ← M_split.toMap.faceStep_iterate_mod_faceLength bdry (i + 1), hfl_s]
        have ht1_p' : M_peel.t1 (eqv x) = M_peel.toMap.faceStep^[inxt.1] f_p := by
          have h1 : M_peel.t1 (eqv x) = M_peel.toMap.faceStep (M_peel.t0 (eqv x)) := by
            change _ = M_peel.t1 (M_peel.t0 (M_peel.t0 (eqv x))); rw [hpeel_valid.1.t0_t0]
          rw [h1, ← hmap_t0 x, ← hxi, hbdry_eq ⟨i, hiL⟩,
            (Function.iterate_succ_apply' M_peel.toMap.faceStep i f_p).symm,
            Nat.succ_eq_add_one, ← M_peel.toMap.faceStep_iterate_mod_faceLength f_p (i + 1), hfl_p']
        rw [ht1_s', ht1_p', hbdry_eq inxt]
  let iso : L107NodeMapIso M_split M_peel :=
    { toIso := ⟨eqv, hmap_t0, hmap_t1, hmap_t2⟩
      map_lab := fun x => by
        change M.lab kept[eqv x] = M.lab (M.toMap.splitOut hM.1 hχ C hC f_side x)
        rw [heqv_out x] }
  refine ⟨iso, fun z hz => ?_, fun y => ?_, ?_⟩
  · show kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side
        (M.toMap.splitIn hM.1 hχ C hC f_side z hz)) = kept.idxOf z
    rw [Map.splitOut_splitIn]
  · show M.toMap.splitOut hM.1 hχ C hC f_side
        (M.toMap.splitIn hM.1 hχ C hC f_side kept[y] _) = kept[y]
    rw [Map.splitOut_splitIn]
  · show kept.idxOf (M.toMap.splitOut hM.1 hχ C hC f_side
        (M.toMap.splitBdryFlag hM.1 hχ C hC f_side)) = _
    have h0 := Map.splitSide_bdryFace_iterate hM.1 hχ hC (side := f_side) 0
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod] at h0
    rw [h0, hnorm_eq ⟨0, hC.1⟩]

end

end MinorDecomp
