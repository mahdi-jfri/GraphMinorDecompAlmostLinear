module

public import MinorDecomp.Maps.PasteFace
public import MinorDecomp.Society.Peel
public import MinorDecomp.Statement.Society
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Disk renditions, face pasting, and disks with two holes (Lemmas 10.2 and 10.8)

This file formalizes the disk-rendition notions and the face pasting used by **Lemma 10.2**
(`lem:classify-disk`, Section 10, especially paragraph `par:separate-terminal-disks`) and **Lemma
10.8** (`lem:disk-split`):

* `Rendition.breadth`: the number of vortex cells (`4 ≤ c.ports.length`).
* `Rendition.ClosedVortexDisksDisjoint`: distinct vortex cells have vertex-disjoint face boundaries
  in `R.map` (hence pairwise disjoint closed vortex disks).
* `Rendition.IsRenditionOn S V E Ω R`: `R` is a disk rendition of the subgraph `(V, E)` of `S.graph`
  on boundary `Ω` (in particular, `Rendition.IsRenditionAfterDelete S Z R` is the case of `G - Z`
  on `S.sites`, and `IsRenditionAfterDelete S ∅ R ↔ R.IsRendition S`).
* `NodeMap.pasteSimpleFace`: glues two valid `NodeMap`s `M₁, M₂` along simple faces `x₁, x₂` of
  equal length carrying the same duplicate-free boundary sequence `ω` (with no other shared node
  labels), preserving `IsValid`, Euler characteristic `χ₁ + χ₂ - 2`, all untouched faces, and
  vertex-disjointness of faces.
* `TwoHoleDisk`: the ordinary part of a disk with two vertex-disjoint closed holes, into which
  Lemmas 10.2 and 10.8 paste two child disk renditions.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Breadth, disjoint closed vortex disks, and subgraph renditions -/

namespace Rendition

/-- The breadth of a disk rendition: its number of vortex cells (cells with at least four
terminals). -/
def breadth (R : Rendition) : ℕ :=
  (R.cells.filter fun c => decide (4 ≤ c.ports.length)).length

/-- The closed vortex disks of `R` are pairwise disjoint: for any two distinct vortex cells
(`4 ≤ ports.length`), their faces in `R.map` share no map vertex. -/
def ClosedVortexDisksDisjoint (R : Rendition) : Prop :=
  ∀ i j : Fin R.cells.length, i ≠ j →
    4 ≤ R.cells[i].ports.length → 4 ≤ R.cells[j].ports.length →
    ∀ (hi : R.cells[i].face < R.map.F) (hj : R.cells[j].face < R.map.F)
      (z₁ z₂ : Fin R.map.F),
      R.map.SameFace ⟨R.cells[i].face, hi⟩ z₁ →
      R.map.SameFace ⟨R.cells[j].face, hj⟩ z₂ →
      ¬ R.map.SameVertex z₁ z₂

/-- `R` is a disk rendition of the subgraph `(V, E)` of `G` on boundary cyclic order `Ω`.
Every vertex/node lies in `V`, every cell edge lies in `E`, every edge of `E` is in a unique cell,
every vertex of `V` is a node or in some cell, every node in a cell is a terminal, and every vertex
in two cells is a node. -/
def IsRenditionOn (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (R : Rendition) : Prop :=
  R.map.IsValid ∧ R.map.eulerChar = 2 ∧ (∀ v, R.map.IsNode v → v ∈ V) ∧
  (∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ Ω) ∧
  (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v ∈ V) ∧
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
  (∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
    ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩) ∧
  (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
    (hj : R.cells[j].face < R.map.F),
    ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) ∧
  (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < G.m, j ∈ E ∧
    (G.edge ⟨j, h⟩).1 ∈ c.verts ∧ (G.edge ⟨j, h⟩).2 ∈ c.verts) ∧
  (∀ j ∈ E, ∃ i : Fin R.cells.length, j ∈ R.cells[i].edges ∧
    ∀ i' : Fin R.cells.length, j ∈ R.cells[i'].edges → i' = i) ∧
  (∀ v ∈ V, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
  (∀ c ∈ R.cells, ∀ v ∈ c.verts, R.map.IsNode v → v ∈ c.ports) ∧
  ∀ i j : Fin R.cells.length, i ≠ j →
    ∀ v ∈ R.cells[i].verts, v ∈ R.cells[j].verts → R.map.IsNode v

/-- `R` is a disk rendition of `S` after deleting the vertex set `Z : Finset ℕ`, on the original
boundary `S.sites`. -/
def IsRenditionAfterDelete (S : Society) (Z : Finset ℕ) (R : Rendition) : Prop :=
  R.IsRenditionOn S.graph {v | v < S.graph.n ∧ v ∉ Z}
    {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z}
    S.sites

/-- Depth at most `d` for a rendition of a subgraph of `G`: every vortex cell (`4 ≤ ports.length`)
has no transaction of order `> d` in `G` on its own vertices, edges, and terminals. -/
def DepthAtMostOn (G : Graph) (R : Rendition) (d : ℕ) : Prop :=
  ∀ c ∈ R.cells, 4 ≤ c.ports.length → ∀ T : Transaction,
    T.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports → T.paths.length ≤ d

end Rendition

end

public section

namespace Rendition

end Rendition

/-! ## 2. Pasting two valid `NodeMap`s along simple faces with matching boundary labels -/

section PasteNodeMap

variable {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}

/-- Glue two valid `NodeMap`s along faces `x₁` and `x₂` of equal length (with `x₂` simple), keeping
node labels from `M₁` on `M₁ \ x₁` and from `M₂` on `M₂ \ x₂`. -/
noncomputable abbrev NodeMap.pasteSimpleFace (M₁ M₂ : NodeMap)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) : NodeMap where
  toMap := M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1 h2 hL hS₂
  lab z :=
    match Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with
    | Sum.inl p => M₁.lab p.1
    | Sum.inr p => M₂.lab p.1

private lemma pasteFace_faceBij_lab {h1 : M₁.IsValid} {h2 : M₂.IsValid}
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hmatch : ∀ i : Fin (M₁.faceLength x₁),
      M₁.lab (M₁.faceStep^[i.1] x₁) = M₂.lab (M₂.faceStep^[i.1] x₂))
    (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    M₁.lab w.1 = M₂.lab (Map.faceBij h1.1 h2.1 x₁ x₂ hL w).1 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (Map.faceFlagsEquiv h1.1 x₁).surjective w
  rw [Map.faceBij_apply_equiv]
  cases b
  · rw [Map.faceFlagsEquiv_apply_false, Map.faceFlagsEquiv_apply_false]
    exact hmatch i
  · rw [Map.faceFlagsEquiv_apply_true, Map.faceFlagsEquiv_apply_true]
    have hLpos : 0 < M₁.faceLength x₁ := h1.1.faceLength_pos x₁
    let j : Fin (M₁.faceLength x₁) := ⟨(i.1 + 1) % M₁.faceLength x₁, Nat.mod_lt _ hLpos⟩
    have h1j : M₁.t1 (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₁.faceStep^[j.1] x₁ := by
      rw [show M₁.t1 (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₁.faceStep^[i.1 + 1] x₁ from
        (Function.iterate_succ_apply' M₁.faceStep i.1 x₁).symm]
      exact (M₁.toMap.faceStep_iterate_mod_faceLength x₁ (i.1 + 1)).symm
    have h2j : M₂.t1 (M₂.t0 (M₂.faceStep^[i.1] x₂)) = M₂.faceStep^[j.1] x₂ := by
      rw [show M₂.t1 (M₂.t0 (M₂.faceStep^[i.1] x₂)) = M₂.faceStep^[i.1 + 1] x₂ from
        (Function.iterate_succ_apply' M₂.faceStep i.1 x₂).symm]
      have hmod : (i.1 + 1) % M₂.faceLength x₂ = j.1 := by dsimp only [j]; congr 1; exact hL.symm
      rw [← hmod]
      exact (M₂.toMap.faceStep_iterate_mod_faceLength x₂ (i.1 + 1)).symm
    simp only [finCongr_apply, Fin.val_cast]
    rw [← (h1.2.1 _).1, h1j, ← (h2.2.1 _).1, h2j]
    exact hmatch j

private lemma simpleFace_corner_of_sameFace {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    {z : Fin M.F} (hz : M.SameFace x z) :
    ∃ i : Fin (M.faceLength x), M.SameVertex (M.faceStep^[i.1] x) z := by
  rcases hM.corner_orbit_split hz with ⟨ho1, _⟩ | ⟨_, ho2⟩
  · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
    exact ⟨⟨j, hj⟩, M.sameVertex_refl _⟩
  · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
    exact ⟨⟨j, hj⟩, by rw [hjeq]; exact (M.sameVertex_t1 z).symm⟩

private lemma pasteFace_eqvGen_cls {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private lemma pasteFace_eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hstep _ _ hr)

/-- Vertex-class invariant for `Map.pasteFace` when BOTH faces `x₁` and `x₂` are simple:
* `SameVertex` on `M₁ \ x₁` is exact (`↔ M₁.SameVertex`),
* `SameVertex` on `M₂ \ x₂` is exact (`↔ M₂.SameVertex`),
* `inL z₁` and `inR z₂` are at the same vertex iff they meet at a common boundary corner `i`. -/
theorem pasteFace_sameVertex_characterization {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    let inL := Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    let inR := Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    (∀ a ha b hb, P.SameVertex (inL a ha) (inL b hb) ↔ M₁.SameVertex a b) ∧
    (∀ a ha b hb, P.SameVertex (inR a ha) (inR b hb) ↔ M₂.SameVertex a b) ∧
    (∀ a ha b hb, P.SameVertex (inL a ha) (inR b hb) ↔
      ∃ i : Fin (M₁.faceLength x₁),
        M₁.SameVertex (M₁.faceStep^[i.1] x₁) a ∧ M₂.SameVertex (M₂.faceStep^[i.1] x₂) b) := by
  classical
  intro P inL inR
  let ψ := Map.faceBij h1 h2 x₁ x₂ hL
  let e := Map.pasteEquiv M₁ M₂ x₁ x₂
  have hL_eq : ∀ a ha, inL a ha = e.symm (Sum.inl ⟨a, ha⟩) := Map.pasteInL_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hR_eq : ∀ b hb, inR b hb = e.symm (Sum.inr ⟨b, hb⟩) := Map.pasteInR_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  let cls : Fin P.F → Quot M₁.vStep ⊕ Quot M₂.vStep := fun z =>
    match e z with
    | Sum.inl p => Sum.inl (Quot.mk M₁.vStep p.1)
    | Sum.inr p =>
      if h : ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) p.1 then
        Sum.inl (Quot.mk M₁.vStep (M₁.faceStep^[h.choose.1] x₁))
      else Sum.inr (Quot.mk M₂.vStep p.1)
  have hcls_L : ∀ a ha, cls (inL a ha) = Sum.inl (Quot.mk M₁.vStep a) := fun a ha => by
    simp [cls, hL_eq]
  have hcls_R_bdry : ∀ b hb (i : Fin (M₁.faceLength x₁)),
      M₂.SameVertex (M₂.faceStep^[i.1] x₂) b →
      cls (inR b hb) = Sum.inl (Quot.mk M₁.vStep (M₁.faceStep^[i.1] x₁)) := by
    intro b hb i hi
    have hex : ∃ j : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[j.1] x₂) b := ⟨i, hi⟩
    simp only [cls, hR_eq, Equiv.apply_symm_apply, hex, ↓reduceDIte]
    have hEq := hS₂.2 ⟨hex.choose.1, hL ▸ hex.choose.2⟩ ⟨i.1, hL ▸ i.2⟩ (hex.choose_spec.trans hi.symm)
    have hval : hex.choose.1 = i.1 := Fin.mk.inj hEq
    rw [hval]
  have hcls_R_int : ∀ b hb,
      (¬ ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) b) →
      cls (inR b hb) = Sum.inr (Quot.mk M₂.vStep b) := by
    intro b hb hno
    simp only [cls, hR_eq, Equiv.apply_symm_apply, hno, ↓reduceDIte]
  have hψ_sameV : ∀ (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) (i : Fin (M₁.faceLength x₁)),
      M₁.SameVertex (M₁.faceStep^[i.1] x₁) w.1 ↔
      M₂.SameVertex (M₂.faceStep^[i.1] x₂) (ψ w).1 := by
    intro w i
    obtain ⟨⟨k, b⟩, rfl⟩ := (Map.faceFlagsEquiv h1 x₁).surjective w
    rw [Map.faceBij_apply_equiv]
    cases b
    · rw [Map.faceFlagsEquiv_apply_false, Map.faceFlagsEquiv_apply_false]
      simp only [finCongr_apply, Fin.val_cast]
      constructor
      · intro h
        have hEq := hS₁.2 i k h
        have hval : i.1 = k.1 := congrArg Fin.val hEq
        rw [hval]; exact M₂.sameVertex_refl _
      · intro h
        have hEq := hS₂.2 ⟨i.1, hL ▸ i.2⟩ ⟨k.1, hL ▸ k.2⟩ h
        have hval : i.1 = k.1 := Fin.mk.inj hEq
        rw [hval]; exact M₁.sameVertex_refl _
    · rw [Map.faceFlagsEquiv_apply_true, Map.faceFlagsEquiv_apply_true]
      simp only [finCongr_apply, Fin.val_cast]
      have hLpos : 0 < M₁.faceLength x₁ := h1.faceLength_pos x₁
      let k' : Fin (M₁.faceLength x₁) := ⟨(k.1 + 1) % M₁.faceLength x₁, Nat.mod_lt _ hLpos⟩
      have h1k : M₁.SameVertex (M₁.t0 (M₁.faceStep^[k.1] x₁)) (M₁.faceStep^[k'.1] x₁) := by
        have hstep : M₁.t1 (M₁.t0 (M₁.faceStep^[k.1] x₁)) = M₁.faceStep^[k'.1] x₁ := by
          rw [show M₁.t1 (M₁.t0 (M₁.faceStep^[k.1] x₁)) = M₁.faceStep^[k.1 + 1] x₁ from
            (Function.iterate_succ_apply' M₁.faceStep k.1 x₁).symm]
          exact (M₁.faceStep_iterate_mod_faceLength x₁ (k.1 + 1)).symm
        rw [← hstep]; exact M₁.sameVertex_t1 _
      have h2k : M₂.SameVertex (M₂.t0 (M₂.faceStep^[k.1] x₂)) (M₂.faceStep^[k'.1] x₂) := by
        have hstep : M₂.t1 (M₂.t0 (M₂.faceStep^[k.1] x₂)) = M₂.faceStep^[k'.1] x₂ := by
          rw [show M₂.t1 (M₂.t0 (M₂.faceStep^[k.1] x₂)) = M₂.faceStep^[k.1 + 1] x₂ from
            (Function.iterate_succ_apply' M₂.faceStep k.1 x₂).symm]
          have hmod : (k.1 + 1) % M₂.faceLength x₂ = k'.1 := by dsimp only [k']; congr 1; exact hL.symm
          rw [← hmod]; exact (M₂.faceStep_iterate_mod_faceLength x₂ (k.1 + 1)).symm
        rw [← hstep]; exact M₂.sameVertex_t1 _
      constructor
      · intro h
        have hEq := hS₁.2 i k' (h.trans h1k)
        have hval : i.1 = k'.1 := congrArg Fin.val hEq
        rw [hval]; exact h2k.symm
      · intro h
        have hEq := hS₂.2 ⟨i.1, hL ▸ i.2⟩ ⟨k'.1, hL ▸ k'.2⟩ (h.trans h2k)
        have hval : i.1 = k'.1 := Fin.mk.inj hEq
        rw [hval]; exact h1k.symm
  have hcls_inv : ∀ a b : Fin P.F, P.vStep a b → cls a = cls b := by
    rintro a _ (rfl | rfl)
    · rcases he : e a with p | p
      · have ha : a = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t1_L, hcls_L, hcls_L]
        exact congrArg Sum.inl (M₁.sameVertex_t1 p.1)
      · have ha : a = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t1_R]
        by_cases h : ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) p.1
        · obtain ⟨i, hi⟩ := h
          rw [hcls_R_bdry p.1 p.2 i hi, hcls_R_bdry _ _ i (hi.trans (M₂.sameVertex_t1 p.1))]
        · rw [hcls_R_int p.1 p.2 h, hcls_R_int _ _ (fun ⟨i, hi⟩ => h ⟨i, hi.trans (M₂.sameVertex_t1 p.1).symm⟩)]
          exact congrArg Sum.inr (M₂.sameVertex_t1 p.1)
    · rcases he : e a with p | p
      · have ha : a = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
        rw [ha]
        by_cases hf : M₁.SameFace x₁ (M₁.t2 p.1)
        · rw [Map.pasteFace_t2_L_in h1 h2 hL hS₂ p.1 p.2 hf, hcls_L]
          obtain ⟨i, hi⟩ := simpleFace_corner_of_sameFace h1 hf
          have hi2 : M₂.SameVertex (M₂.faceStep^[i.1] x₂) (M₂.t2 (ψ ⟨M₁.t2 p.1, hf⟩).1) :=
            ((hψ_sameV ⟨M₁.t2 p.1, hf⟩ i).mp hi).trans (M₂.sameVertex_t2 _)
          rw [hcls_R_bdry _ _ i hi2]
          exact congrArg Sum.inl (hi.trans (M₁.sameVertex_t2 p.1).symm).symm
        · rw [Map.pasteFace_t2_L_out h1 h2 hL hS₂ p.1 p.2 hf, hcls_L, hcls_L]
          exact congrArg Sum.inl (M₁.sameVertex_t2 p.1)
      · have ha : a = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
        rw [ha]
        by_cases hf : M₂.SameFace x₂ (M₂.t2 p.1)
        · let v := ψ.symm ⟨M₂.t2 p.1, hf⟩
          have hv_not : ¬ M₁.SameFace x₁ (M₁.t2 v.1) := hS₁.1 v.1 v.2
          rw [Map.pasteFace_t2_R_toL h1 h2 hL hS₂ p.1 p.2 hf hv_not, hcls_L]
          obtain ⟨i, hi⟩ := simpleFace_corner_of_sameFace h1 v.2
          have hi2 : M₂.SameVertex (M₂.faceStep^[i.1] x₂) p.1 := by
            have h1' := (hψ_sameV v i).mp hi
            dsimp only [v] at h1'
            rw [Equiv.apply_symm_apply] at h1'
            exact h1'.trans (M₂.sameVertex_t2 p.1).symm
          rw [hcls_R_bdry p.1 p.2 i hi2]
          exact congrArg Sum.inl (hi.trans (M₁.sameVertex_t2 v.1))
        · rw [Map.pasteFace_t2_R_out h1 h2 hL hS₂ p.1 p.2 hf]
          by_cases h : ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) p.1
          · obtain ⟨i, hi⟩ := h
            rw [hcls_R_bdry p.1 p.2 i hi, hcls_R_bdry _ _ i (hi.trans (M₂.sameVertex_t2 p.1))]
          · rw [hcls_R_int p.1 p.2 h, hcls_R_int _ _ (fun ⟨i, hi⟩ => h ⟨i, hi.trans (M₂.sameVertex_t2 p.1).symm⟩)]
            exact congrArg Sum.inr (M₂.sameVertex_t2 p.1)
  have hbridge : ∀ (i : Fin (M₁.faceLength x₁)),
      P.SameVertex (inL (M₁.t2 (M₁.faceStep^[i.1] x₁)) (hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1)))
        (inR (M₂.t2 (M₂.faceStep^[i.1] x₂)) (hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ i.1))) := by
    intro i
    have ht2 := Map.pasteFace_t2_L_in h1 h2 hL hS₂ (M₁.t2 (M₁.faceStep^[i.1] x₁))
      (hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1))
      (by rw [h1.t2_t2]; exact M₁.sameFace_faceStep_iterate x₁ i.1)
    have hψi : (ψ ⟨M₁.t2 (M₁.t2 (M₁.faceStep^[i.1] x₁)), by rw [h1.t2_t2]; exact M₁.sameFace_faceStep_iterate x₁ i.1⟩).1 =
        M₂.faceStep^[i.1] x₂ := by
      have hsub : (⟨M₁.t2 (M₁.t2 (M₁.faceStep^[i.1] x₁)), by rw [h1.t2_t2]; exact M₁.sameFace_faceStep_iterate x₁ i.1⟩ :
          { z : Fin M₁.F // M₁.SameFace x₁ z }) =
          ⟨M₁.faceStep^[i.1] x₁, M₁.sameFace_faceStep_iterate x₁ i.1⟩ := Subtype.ext (h1.t2_t2 _)
      rw [hsub]
      exact Map.faceBij_apply_false h1 h2 x₁ x₂ hL i
    have hEq : P.t2 (inL (M₁.t2 (M₁.faceStep^[i.1] x₁)) (hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1))) =
        inR (M₂.t2 (M₂.faceStep^[i.1] x₂)) (hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ i.1)) := by
      rw [show P.t2 (inL (M₁.t2 (M₁.faceStep^[i.1] x₁)) (hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1))) =
        _ from ht2]
      dsimp only [inR]
      rw [Map.pasteInR_eq, Map.pasteInR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (congrArg M₂.t2 hψi))
    rw [← hEq]; exact P.sameVertex_t2 _
  have houtside_chain : ∀ {M : Map} (hM : M.IsClosed) {x : Fin M.F} (hS : M.IsSimpleFace x)
      (a b : Fin M.F) (ha : ¬ M.SameFace x a) (hb : ¬ M.SameFace x b),
      M.SameVertex a b →
      Relation.EqvGen (fun u v : { z : Fin M.F // ¬ M.SameFace x z } =>
        v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro M hM x hS a b ha hb hsv
    by_cases htouch : ∃ w : Fin M.F, M.SameFace x w ∧ M.SameVertex a w
    · obtain ⟨w, hwf, hwv⟩ := htouch
      obtain ⟨i, hi⟩ := simpleFace_corner_of_sameFace hM hwf
      let u := M.faceStep^[i.1] x
      let R := { z : Fin M.F // ¬ M.SameFace x z }
      let rStep : R → R → Prop := fun p q => q.1 = M.t1 p.1 ∨ q.1 = M.t2 p.1
      have huf : M.SameFace x u := M.sameFace_faceStep_iterate x i.1
      have hu2 : ¬ M.SameFace x (M.t2 u) := hS.1 u huf
      let d := Function.minimalPeriod M.vertexStep u
      have hd_pos : 0 < d := hM.vertexStep_pos_period u
      have hnot_in_x : ∀ z : Fin M.F, M.SameFace x z → M.SameVertex u z →
          z = u ∨ z = M.t1 u := by
        intro z hzf hzv
        rcases hM.corner_orbit_split hzf with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
          have hEq := hS.2 i ⟨j, hj⟩ hzv
          have hval : i.1 = j := congrArg Fin.val hEq
          subst hval; exact Or.inl rfl
        · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
          have hEq := hS.2 i ⟨j, hj⟩ (hzv.trans (hjeq ▸ M.sameVertex_t1 z))
          have hval : i.1 = j := congrArg Fin.val hEq
          subst hval; exact Or.inr (hM.t1_injective (by rw [hM.t1_t1]; exact hjeq.symm))
      have hv_iter : ∀ j, M.SameVertex u (M.vertexStep^[j] u) := by
        intro j; induction j with
        | zero => exact M.sameVertex_refl u
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          unfold Map.vertexStep
          exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
      have hR1 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.vertexStep^[j] u) := by
        intro j hj1 hjd hzf
        rcases hnot_in_x _ hzf (hv_iter j) with h1 | h2
        · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h1; omega
        · exact hM.not_sameVertexOrbit_t1 u ⟨j, h2⟩
      have hR2 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.t1 (M.vertexStep^[j] u)) := by
        intro j hj1 hjd hzf
        rcases hnot_in_x _ hzf ((hv_iter j).trans (M.sameVertex_t1 _)) with h1 | h2
        · exact hM.not_sameVertexOrbit_t1 u ⟨j, hM.t1_injective (by rw [h1, hM.t1_t1])⟩
        · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp (hM.t1_injective h2); omega
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt; have hd1 : d = 1 := by omega
        have hper : M.vertexStep^[1] u = u := hd1 ▸ Function.iterate_minimalPeriod
        have ht2 : M.t2 u = M.t1 u := hM.t2_injective (by rw [hM.t2_t2]; exact hper.symm)
        exact hu2 (ht2 ▸ huf.trans (M.sameFace_t1 u))
      have hpath : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
          Relation.EqvGen rStep ⟨M.vertexStep^[1] u, hR1 1 le_rfl (by omega)⟩ ⟨M.vertexStep^[j] u, hR1 j hj1 hjd⟩ := by
        intro j; induction j with
        | zero => intro h; omega
        | succ j ih =>
          intro hj1 hjd
          by_cases hj0 : j = 0
          · subst hj0; exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega))
              (Relation.EqvGen.trans _ ⟨M.t1 (M.vertexStep^[j] u), hR2 j (by omega) (by omega)⟩ _
                (Relation.EqvGen.rel _ _ (Or.inl rfl))
                (Relation.EqvGen.rel _ _ (Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl))))
      have hto_start : ∀ p : R, M.SameVertex u p.1 →
          Relation.EqvGen rStep ⟨M.vertexStep^[1] u, hR1 1 le_rfl (by omega)⟩ p := by
        have hv_conj : ∀ j z, M.vertexStep^[j] (M.t1 (M.vertexStep^[j] z)) = M.t1 z := by
          intro j; induction j with
          | zero => intro z; rfl
          | succ j ih =>
            intro z
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
            have h1step : M.vertexStep (M.t1 (M.vertexStep (M.vertexStep^[j] z))) = M.t1 (M.vertexStep^[j] z) := by
              unfold Map.vertexStep; rw [hM.t1_t1, hM.t2_t2]
            rw [h1step]; exact ih z
        have hmul : ∀ q, M.vertexStep^[d * q] u = u := by
          intro q; induction q with
          | zero => rfl
          | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]; exact Function.iterate_minimalPeriod
        have hper_t1 : M.vertexStep^[d] (M.t1 u) = M.t1 u := by
          have := hv_conj d u; rwa [show M.vertexStep^[d] u = u from Function.iterate_minimalPeriod] at this
        have hmul_t1 : ∀ q, M.vertexStep^[d * q] (M.t1 u) = M.t1 u := by
          intro q; induction q with
          | zero => rfl
          | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]; exact hper_t1
        rintro ⟨z, hz⟩ hzv
        rcases hM.sameVertex_iff_orbits.mp hzv with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hr : k % d < d := Nat.mod_lt k hd_pos
          have heq : M.vertexStep^[k] u = M.vertexStep^[k % d] u := by
            conv_lhs => rw [← Nat.div_add_mod k d, add_comm, Function.iterate_add_apply, hmul]
          by_cases hr0 : k % d = 0
          · exfalso; rw [heq, hr0] at hz; exact hz huf
          · have hsub : (⟨M.vertexStep^[k % d] u, hR1 (k % d) (by omega) hr⟩ : R) = ⟨M.vertexStep^[k] u, hz⟩ :=
              Subtype.ext heq.symm
            exact hsub ▸ hpath (k % d) (by omega) hr
        · have hr : k % d < d := Nat.mod_lt k hd_pos
          have heq : M.vertexStep^[k] (M.t1 u) = M.vertexStep^[k % d] (M.t1 u) := by
            conv_lhs => rw [← Nat.div_add_mod k d, add_comm, Function.iterate_add_apply, hmul_t1]
          by_cases hr0 : k % d = 0
          · exfalso; rw [heq, hr0] at hz; exact hz (huf.trans (M.sameFace_t1 u))
          · let m := d - k % d
            have hm1 : 1 ≤ m := by omega
            have hmd : m < d := by omega
            have heq_m : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[m] u) := by
              rw [heq]
              have hsum : M.vertexStep^[k % d] (M.vertexStep^[m] u) = u := by
                rw [← Function.iterate_add_apply, show k % d + m = d by omega]
                exact Function.iterate_minimalPeriod
              have := hv_conj (k % d) (M.vertexStep^[m] u)
              rwa [hsum] at this
            exact Relation.EqvGen.trans _ ⟨M.vertexStep^[m] u, hR1 m hm1 hmd⟩ _
              (hpath m hm1 hmd)
              (Relation.EqvGen.rel _ _ (Or.inl heq_m))
      have hua : M.SameVertex u a := hi.trans hwv.symm
      have hub : M.SameVertex u b := hua.trans hsv
      exact Relation.EqvGen.trans _ _ _ (hto_start ⟨a, ha⟩ hua).symm (hto_start ⟨b, hb⟩ hub)
    · have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.vStep u v →
          M.SameVertex a u → ∀ (hu : ¬ M.SameFace x u) (hv : ¬ M.SameFace x v),
          Relation.EqvGen (fun p q : { z : Fin M.F // ¬ M.SameFace x z } =>
            q.1 = M.t1 p.1 ∨ q.1 = M.t2 p.1) ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v hw
        induction hw with
        | refl _ => intros; exact Relation.EqvGen.refl _
        | symm c d hcd ih => intro hac hc hd; exact (ih (hac.trans (Quot.eqvGen_sound hcd).symm) hd hc).symm
        | trans c d g hcd _ ih1 ih2 =>
          intro hac hc hg
          have had : M.SameVertex a d := hac.trans (Quot.eqvGen_sound hcd)
          have hd : ¬ M.SameFace x d := fun hf => htouch ⟨d, hf, had⟩
          exact Relation.EqvGen.trans _ _ _ (ih1 hac hc hd) (ih2 had hd hg)
        | rel c d hcd => intro _ _ _; exact Relation.EqvGen.rel _ _ hcd
      exact hwalk a b (Map.sameVertex_iff_eqvGen.mp hsv) (M.sameVertex_refl a) ha hb
  have hliftL : ∀ a ha b hb, M₁.SameVertex a b → P.SameVertex (inL a ha) (inL b hb) := by
    intro a ha b hb hsv
    apply Map.sameVertex_iff_eqvGen.mpr
    exact pasteFace_eqvGen_map (fun p : { z : Fin M₁.F // ¬ M₁.SameFace x₁ z } => inL p.1 p.2)
      (fun u v huv => by
        rcases huv with h1' | h2'
        · have hEq : inL v.1 v.2 = P.t1 (inL u.1 u.2) := by
            rw [show P.t1 (inL u.1 u.2) = _ from Map.pasteFace_t1_L h1 h2 hL hS₂ u.1 u.2]
            dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
            congr 1; exact congrArg Sum.inl (Subtype.ext h1')
          exact Or.inl hEq
        · have hnotf : ¬ M₁.SameFace x₁ (M₁.t2 u.1) := h2' ▸ v.2
          have hEq : inL v.1 v.2 = P.t2 (inL u.1 u.2) := by
            rw [show P.t2 (inL u.1 u.2) = _ from Map.pasteFace_t2_L_out h1 h2 hL hS₂ u.1 u.2 hnotf]
            dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
            congr 1; exact congrArg Sum.inl (Subtype.ext h2')
          exact Or.inr hEq)
      (houtside_chain h1 hS₁ a b ha hb hsv)
  have hliftR : ∀ a ha b hb, M₂.SameVertex a b → P.SameVertex (inR a ha) (inR b hb) := by
    intro a ha b hb hsv
    apply Map.sameVertex_iff_eqvGen.mpr
    exact pasteFace_eqvGen_map (fun p : { z : Fin M₂.F // ¬ M₂.SameFace x₂ z } => inR p.1 p.2)
      (fun u v huv => by
        rcases huv with h1' | h2'
        · have hEq : inR v.1 v.2 = P.t1 (inR u.1 u.2) := by
            rw [show P.t1 (inR u.1 u.2) = _ from Map.pasteFace_t1_R h1 h2 hL hS₂ u.1 u.2]
            dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
            congr 1; exact congrArg Sum.inr (Subtype.ext h1')
          exact Or.inl hEq
        · have hnotf : ¬ M₂.SameFace x₂ (M₂.t2 u.1) := h2' ▸ v.2
          have hEq : inR v.1 v.2 = P.t2 (inR u.1 u.2) := by
            rw [show P.t2 (inR u.1 u.2) = _ from Map.pasteFace_t2_R_out h1 h2 hL hS₂ u.1 u.2 hnotf]
            dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
            congr 1; exact congrArg Sum.inr (Subtype.ext h2')
          exact Or.inr hEq)
      (houtside_chain h2 hS₂ a b ha hb hsv)
  refine ⟨fun a ha b hb => ⟨fun h => ?_, hliftL a ha b hb⟩,
          fun a ha b hb => ⟨fun h => ?_, hliftR a ha b hb⟩,
          fun a ha b hb => ⟨fun h => ?_, fun ⟨i, hi1, hi2⟩ => ?_⟩⟩
  · have hc := pasteFace_eqvGen_cls cls hcls_inv (Map.sameVertex_iff_eqvGen.mp h)
    rw [hcls_L, hcls_L] at hc
    exact Sum.inl.inj hc
  · have hc := pasteFace_eqvGen_cls cls hcls_inv (Map.sameVertex_iff_eqvGen.mp h)
    by_cases ha_b : ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) a <;>
    by_cases hb_b : ∃ j : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[j.1] x₂) b
    · obtain ⟨i, hi⟩ := ha_b; obtain ⟨j, hj⟩ := hb_b
      rw [hcls_R_bdry a ha i hi, hcls_R_bdry b hb j hj] at hc
      have hij := hS₁.2 i j (Sum.inl.inj hc)
      rw [hij] at hi; exact hi.symm.trans hj
    · obtain ⟨i, hi⟩ := ha_b
      rw [hcls_R_bdry a ha i hi, hcls_R_int b hb hb_b] at hc; cases hc
    · obtain ⟨j, hj⟩ := hb_b
      rw [hcls_R_int a ha ha_b, hcls_R_bdry b hb j hj] at hc; cases hc
    · rw [hcls_R_int a ha ha_b, hcls_R_int b hb hb_b] at hc
      exact Sum.inr.inj hc
  · have hc := pasteFace_eqvGen_cls cls hcls_inv (Map.sameVertex_iff_eqvGen.mp h)
    rw [hcls_L] at hc
    by_cases hb_b : ∃ i : Fin (M₁.faceLength x₁), M₂.SameVertex (M₂.faceStep^[i.1] x₂) b
    · obtain ⟨i, hi⟩ := hb_b
      rw [hcls_R_bdry b hb i hi] at hc
      exact ⟨i, (Sum.inl.inj hc).symm, hi⟩
    · rw [hcls_R_int b hb hb_b] at hc; cases hc
  · exact (hliftL a ha (M₁.t2 (M₁.faceStep^[i.1] x₁)) (hS₁.1 _ (M₁.sameFace_faceStep_iterate x₁ i.1))
        (hi1.symm.trans (M₁.sameVertex_t2 _))).trans
      ((hbridge i).trans
        (hliftR (M₂.t2 (M₂.faceStep^[i.1] x₂)) (hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ i.1)) b hb
          ((M₂.sameVertex_t2 _).symm.trans hi2)))

theorem pasteFace_sameFace_characterization {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    let inL := Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    let inR := Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
    (∀ a ha b hb, P.SameFace (inL a ha) (inL b hb) ↔ M₁.SameFace a b) ∧
    (∀ a ha b hb, P.SameFace (inR a ha) (inR b hb) ↔ M₂.SameFace a b) ∧
    (∀ a ha b hb, ¬ P.SameFace (inL a ha) (inR b hb)) := by
  intro P inL inR
  let e := Map.pasteEquiv M₁ M₂ x₁ x₂
  have hL_eq : ∀ a ha, inL a ha = e.symm (Sum.inl ⟨a, ha⟩) := Map.pasteInL_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  have hR_eq : ∀ b hb, inR b hb = e.symm (Sum.inr ⟨b, hb⟩) := Map.pasteInR_eq M₁ M₂ x₁ x₂ h1 h2 hL hS₂
  let cls : Fin P.F → Quot M₁.fStep ⊕ Quot M₂.fStep := fun z =>
    match e z with
    | Sum.inl p => Sum.inl (Quot.mk M₁.fStep p.1)
    | Sum.inr p => Sum.inr (Quot.mk M₂.fStep p.1)
  have hinv : ∀ a b : Fin P.F, P.fStep a b → cls a = cls b := by
    rintro a _ (rfl | rfl)
    · rcases he : e a with p | p
      · have ha : a = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t0_L]; simp only [cls, hL_eq, Map.pasteInL_eq, e, Equiv.apply_symm_apply]
        exact congrArg Sum.inl (M₁.sameFace_t0 p.1)
      · have ha : a = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t0_R]; simp only [cls, hR_eq, Map.pasteInR_eq, e, Equiv.apply_symm_apply]
        exact congrArg Sum.inr (M₂.sameFace_t0 p.1)
    · rcases he : e a with p | p
      · have ha : a = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t1_L]; simp only [cls, hL_eq, Map.pasteInL_eq, e, Equiv.apply_symm_apply]
        exact congrArg Sum.inl (M₁.sameFace_t1 p.1)
      · have ha : a = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
        rw [ha, Map.pasteFace_t1_R]; simp only [cls, hR_eq, Map.pasteInR_eq, e, Equiv.apply_symm_apply]
        exact congrArg Sum.inr (M₂.sameFace_t1 p.1)
  have hliftL : ∀ a b : Fin M₁.F, Relation.EqvGen M₁.fStep a b →
      ∀ (ha : ¬ M₁.SameFace x₁ a) (hb : ¬ M₁.SameFace x₁ b),
      Relation.EqvGen P.fStep (inL a ha) (inL b hb) := by
    intro a b hw
    induction hw with
    | refl _ => intros; exact Relation.EqvGen.refl _
    | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
    | trans c d g hcd _ ih1 ih2 =>
      intro hc hg
      have hd : ¬ M₁.SameFace x₁ d := fun hf => hc (hf.trans (Quot.eqvGen_sound hcd).symm)
      exact Relation.EqvGen.trans _ _ _ (ih1 hc hd) (ih2 hd hg)
    | rel c d hcd =>
      intro hc hd
      rcases hcd with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Map.pasteFace_t0_L h1 h2 hL hS₂ c hc).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Map.pasteFace_t1_L h1 h2 hL hS₂ c hc).symm)
  have hliftR : ∀ a b : Fin M₂.F, Relation.EqvGen M₂.fStep a b →
      ∀ (ha : ¬ M₂.SameFace x₂ a) (hb : ¬ M₂.SameFace x₂ b),
      Relation.EqvGen P.fStep (inR a ha) (inR b hb) := by
    intro a b hw
    induction hw with
    | refl _ => intros; exact Relation.EqvGen.refl _
    | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
    | trans c d g hcd _ ih1 ih2 =>
      intro hc hg
      have hd : ¬ M₂.SameFace x₂ d := fun hf => hc (hf.trans (Quot.eqvGen_sound hcd).symm)
      exact Relation.EqvGen.trans _ _ _ (ih1 hc hd) (ih2 hd hg)
    | rel c d hcd =>
      intro hc hd
      rcases hcd with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Map.pasteFace_t0_R h1 h2 hL hS₂ c hc).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Map.pasteFace_t1_R h1 h2 hL hS₂ c hc).symm)
  refine ⟨fun a ha b hb => ⟨fun h => ?_, fun h => Map.sameFace_iff_eqvGen.mpr (hliftL a b (Map.sameFace_iff_eqvGen.mp h) ha hb)⟩,
          fun a ha b hb => ⟨fun h => ?_, fun h => Map.sameFace_iff_eqvGen.mpr (hliftR a b (Map.sameFace_iff_eqvGen.mp h) ha hb)⟩,
          fun a ha b hb h => ?_⟩
  · have hc := pasteFace_eqvGen_cls cls hinv (Map.sameFace_iff_eqvGen.mp h)
    simp only [cls, hL_eq, Equiv.apply_symm_apply] at hc
    exact Sum.inl.inj hc
  · have hc := pasteFace_eqvGen_cls cls hinv (Map.sameFace_iff_eqvGen.mp h)
    simp only [cls, hR_eq, Equiv.apply_symm_apply] at hc
    exact Sum.inr.inj hc
  · have hc := pasteFace_eqvGen_cls cls hinv (Map.sameFace_iff_eqvGen.mp h)
    simp only [cls, hL_eq, hR_eq, Equiv.apply_symm_apply] at hc
    cases hc

theorem NodeMap.pasteSimpleFace_isValid (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hmatch : ∀ i : Fin (M₁.faceLength x₁),
      M₁.lab (M₁.faceStep^[i.1] x₁) = M₂.lab (M₂.faceStep^[i.1] x₂))
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v →
      ∃ i : Fin (M₁.faceLength x₁), M₁.lab (M₁.faceStep^[i.1] x₁) = some v) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂).IsValid := by
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
  let e := Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hL_eq : ∀ a ha, inL a ha = e.symm (Sum.inl ⟨a, ha⟩) := Map.pasteInL_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hR_eq : ∀ b hb, inR b hb = e.symm (Sum.inr ⟨b, hb⟩) := Map.pasteInR_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hlabL : ∀ a ha, P.lab (inL a ha) = M₁.lab a := fun a ha => by
    simp [P, hL_eq, e]
  have hlabR : ∀ a ha, P.lab (inR a ha) = M₂.lab a := fun a ha => by
    simp [P, hR_eq, e]
  obtain ⟨hsvL, hsvR, hsvLR⟩ := pasteFace_sameVertex_characterization h1.1 h2.1 hL hS₁ hS₂
  refine ⟨Map.pasteFace_isClosed h1.1 h2.1 hL hS₂, fun z => ⟨?_, ?_⟩, fun a b v ha hb => ?_⟩
  · rcases he : e z with p | p
    · have hz : z = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz]; change P.lab ((M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂).t1 (inL p.1 p.2)) = P.lab (inL p.1 p.2)
      rw [Map.pasteFace_t1_L, hlabL, hlabL]; exact (h1.2.1 p.1).1
    · have hz : z = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz]; change P.lab ((M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂).t1 (inR p.1 p.2)) = P.lab (inR p.1 p.2)
      rw [Map.pasteFace_t1_R, hlabR, hlabR]; exact (h2.2.1 p.1).1
  · rcases he : e z with p | p
    · have hz : z = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz]; change P.lab ((M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂).t2 (inL p.1 p.2)) = P.lab (inL p.1 p.2)
      by_cases hf : M₁.SameFace x₁ (M₁.t2 p.1)
      · rw [Map.pasteFace_t2_L_in h1.1 h2.1 hL hS₂ p.1 p.2 hf, hlabR, hlabL, (h2.2.1 _).2,
          ← pasteFace_faceBij_lab (h1 := h1) (h2 := h2) hL hmatch ⟨M₁.t2 p.1, hf⟩, (h1.2.1 p.1).2]
      · rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ p.1 p.2 hf, hlabL, hlabL]; exact (h1.2.1 p.1).2
    · have hz : z = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz]; change P.lab ((M₁.toMap.pasteFace M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂).t2 (inR p.1 p.2)) = P.lab (inR p.1 p.2)
      by_cases hf : M₂.SameFace x₂ (M₂.t2 p.1)
      · let v := (Map.faceBij h1.1 h2.1 x₁ x₂ hL).symm ⟨M₂.t2 p.1, hf⟩
        have hv_not : ¬ M₁.SameFace x₁ (M₁.t2 v.1) := hS₁.1 v.1 v.2
        rw [Map.pasteFace_t2_R_toL h1.1 h2.1 hL hS₂ p.1 p.2 hf hv_not, hlabL, hlabR, (h1.2.1 v.1).2,
          pasteFace_faceBij_lab (h1 := h1) (h2 := h2) hL hmatch v]
        dsimp only [v]; rw [Equiv.apply_symm_apply]; exact (h2.2.1 p.1).2
      · rw [Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ p.1 p.2 hf, hlabR, hlabR]; exact (h2.2.1 p.1).2
  · rcases hea : e a with pa | pa <;> rcases heb : e b with pb | pb
    · have ha' : a = inL pa.1 pa.2 := by rw [hL_eq, ← hea, Equiv.symm_apply_apply]
      have hb' : b = inL pb.1 pb.2 := by rw [hL_eq, ← heb, Equiv.symm_apply_apply]
      rw [ha'] at ha ⊢; rw [hb'] at hb ⊢
      change P.lab (inL pa.1 pa.2) = some v at ha
      change P.lab (inL pb.1 pb.2) = some v at hb
      rw [hlabL] at ha hb
      exact (hsvL pa.1 pa.2 pb.1 pb.2).mpr (h1.2.2 pa.1 pb.1 v ha hb)
    · have ha' : a = inL pa.1 pa.2 := by rw [hL_eq, ← hea, Equiv.symm_apply_apply]
      have hb' : b = inR pb.1 pb.2 := by rw [hR_eq, ← heb, Equiv.symm_apply_apply]
      rw [ha'] at ha ⊢; rw [hb'] at hb ⊢
      change P.lab (inL pa.1 pa.2) = some v at ha
      change P.lab (inR pb.1 pb.2) = some v at hb
      rw [hlabL] at ha; rw [hlabR] at hb
      obtain ⟨i, hi⟩ := hdisj_nodes v ⟨pa.1, ha⟩ ⟨pb.1, hb⟩
      exact (hsvLR pa.1 pa.2 pb.1 pb.2).mpr ⟨i, h1.2.2 _ _ v hi ha, h2.2.2 _ _ v ((hmatch i).symm.trans hi) hb⟩
    · have ha' : a = inR pa.1 pa.2 := by rw [hR_eq, ← hea, Equiv.symm_apply_apply]
      have hb' : b = inL pb.1 pb.2 := by rw [hL_eq, ← heb, Equiv.symm_apply_apply]
      rw [ha'] at ha ⊢; rw [hb'] at hb ⊢
      change P.lab (inR pa.1 pa.2) = some v at ha
      change P.lab (inL pb.1 pb.2) = some v at hb
      rw [hlabR] at ha; rw [hlabL] at hb
      obtain ⟨i, hi⟩ := hdisj_nodes v ⟨pb.1, hb⟩ ⟨pa.1, ha⟩
      exact ((hsvLR pb.1 pb.2 pa.1 pa.2).mpr ⟨i, h1.2.2 _ _ v hi hb, h2.2.2 _ _ v ((hmatch i).symm.trans hi) ha⟩).symm
    · have ha' : a = inR pa.1 pa.2 := by rw [hR_eq, ← hea, Equiv.symm_apply_apply]
      have hb' : b = inR pb.1 pb.2 := by rw [hR_eq, ← heb, Equiv.symm_apply_apply]
      rw [ha'] at ha ⊢; rw [hb'] at hb ⊢
      change P.lab (inR pa.1 pa.2) = some v at ha
      change P.lab (inR pb.1 pb.2) = some v at hb
      rw [hlabR] at ha hb
      exact (hsvR pa.1 pa.2 pb.1 pb.2).mpr (h2.2.2 pa.1 pb.1 v ha hb)

theorem NodeMap.pasteSimpleFace_isNode_iff (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (v : ℕ) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂).IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v := by
  let e := Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hL_eq : ∀ a ha, inL a ha = e.symm (Sum.inl ⟨a, ha⟩) := Map.pasteInL_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hR_eq : ∀ b hb, inR b hb = e.symm (Sum.inr ⟨b, hb⟩) := Map.pasteInR_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  constructor
  · rintro ⟨z, hz⟩
    rcases he : e z with p | p
    · have hz' : z = inL p.1 p.2 := by rw [hL_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; simp only [hL_eq, e, Equiv.apply_symm_apply] at hz
      exact Or.inl ⟨p.1, hz⟩
    · have hz' : z = inR p.1 p.2 := by rw [hR_eq, ← he, Equiv.symm_apply_apply]
      rw [hz'] at hz; simp only [hR_eq, e, Equiv.apply_symm_apply] at hz
      exact Or.inr ⟨p.1, hz⟩
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · by_cases hf : M₁.SameFace x₁ z
      · refine ⟨inL (M₁.t2 z) (hS₁.1 z hf), ?_⟩
        simp only [hL_eq, e, Equiv.apply_symm_apply, (h1.2.1 z).2, hz]
      · exact ⟨inL z hf, by simp only [hL_eq, e, Equiv.apply_symm_apply, hz]⟩
    · by_cases hf : M₂.SameFace x₂ z
      · refine ⟨inR (M₂.t2 z) (hS₂.1 z hf), ?_⟩
        simp only [hR_eq, e, Equiv.apply_symm_apply, (h2.2.1 z).2, hz]
      · exact ⟨inR z hf, by simp only [hR_eq, e, Equiv.apply_symm_apply, hz]⟩

theorem NodeMap.pasteSimpleFace_appearsAround_L (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    {f : Fin M₁.F} (hf : ¬ M₁.SameFace x₁ f) {ω : List ℕ} (h : M₁.AppearsAround f ω) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).AppearsAround
      (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ f hf) ω := by
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂
  let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
  have hL_eq := Map.pasteInL_eq M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := h
  have hr : ¬ M₁.SameFace x₁ r := fun h' => hf (h'.trans hsf.symm)
  have hiter : ∀ n, P.faceStep^[n] (inL r hr) =
      inL (M₁.faceStep^[n] r) (fun h' => hr (h'.trans (M₁.toMap.sameFace_faceStep_iterate r n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Map.pasteFace_faceStep_L]
      dsimp only [inL]; rw [Map.pasteInL_eq, Map.pasteInL_eq]
      congr 1; exact congrArg Sum.inl (Subtype.ext (Function.iterate_succ_apply' M₁.faceStep n r).symm)
  refine ⟨inL r hr, (pasteFace_sameFace_characterization h1 h2 hL hS₂).1 f hf r hr |>.mpr hsf,
    pos, hsm, ?_, ?_⟩
  · intro i; rw [Map.pasteFace_faceLength_L h1 h2 hL hS₂ r hr]; exact hlt i
  · intro i; rw [hiter (pos i)]; simp only [inL, hL_eq, Equiv.apply_symm_apply, hlab i]

theorem NodeMap.pasteSimpleFace_appearsAround_R (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    {f : Fin M₂.F} (hf : ¬ M₂.SameFace x₂ f) {ω : List ℕ} (h : M₂.AppearsAround f ω) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).AppearsAround
      (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ f hf) ω := by
  let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂
  let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
  have hR_eq := Map.pasteInR_eq M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := h
  have hr : ¬ M₂.SameFace x₂ r := fun h' => hf (h'.trans hsf.symm)
  have hstepR : ∀ z hz, P.faceStep (inR z hz) =
      inR (M₂.faceStep z) (fun h' => hz (h'.trans (M₂.toMap.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiter : ∀ n, P.faceStep^[n] (inR r hr) =
      inR (M₂.faceStep^[n] r) (fun h' => hr (h'.trans (M₂.toMap.sameFace_faceStep_iterate r n).symm)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstepR]
      dsimp only [inR]; rw [Map.pasteInR_eq, Map.pasteInR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' M₂.faceStep n r).symm)
  have hflR : P.faceLength (inR r hr) = M₂.faceLength r := by
    unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; change P.faceStep^[n] (inR r hr) = inR r hr ↔ M₂.faceStep^[n] r = r
    rw [hiter n]
    constructor
    · intro hEq
      dsimp only [inR] at hEq
      rw [hR_eq, hR_eq] at hEq
      exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).symm.injective hEq))
    · intro hEq; congr 1
  refine ⟨inR r hr, (pasteFace_sameFace_characterization h1 h2 hL hS₂).2.1 f hf r hr |>.mpr hsf,
    pos, hsm, ?_, ?_⟩
  · intro i; rw [hflR]; exact hlt i
  · intro i; rw [hiter (pos i)]; simp only [inR, hR_eq, Equiv.apply_symm_apply, hlab i]

end PasteNodeMap

/-! ## 3. `TwoHoleDisk` (Lemmas 10.2 and 10.8) -/

/-- The ordinary part of a disk with two disjoint closed holes (Lemma 10.8):
a sphere `NodeMap` with an outer face carrying `Ω`, two vertex-disjoint hole faces `hole₁, hole₂`
carrying child boundaries `Ω₁, Ω₂` (each of length `≥ 4`), and non-vortex cells (`≤ 3` terminals)
covering the surviving graph outside the two child subgraphs `(V₁, E₁)` and `(V₂, E₂)`. -/
structure TwoHoleDisk (G : Graph) (V E : Set ℕ) (Ω : List ℕ)
    (V₁ E₁ : Set ℕ) (Ω₁ : List ℕ) (V₂ E₂ : Set ℕ) (Ω₂ : List ℕ) where
  map : NodeMap
  outer : Fin map.F
  hole₁ : Fin map.F
  hole₂ : Fin map.F
  cells : List Cell
  hvalid : map.IsValid
  heuler : map.eulerChar = 2
  hnodes : ∀ v, map.IsNode v → v ∈ V
  houter : map.AppearsAround outer Ω
  hhole₁ : map.AppearsAround hole₁ Ω₁
  hhole₂ : map.AppearsAround hole₂ Ω₂
  hΩ₁_len : 4 ≤ Ω₁.length
  hΩ₁_nd : Ω₁.Nodup
  hΩ₂_len : 4 ≤ Ω₂.length
  hΩ₂_nd : Ω₂.Nodup
  houter_ne_h1 : ¬ map.SameFace outer hole₁
  houter_ne_h2 : ¬ map.SameFace outer hole₂
  hh1_ne_h2 : ¬ map.SameFace hole₁ hole₂
  hholes_disj : ∀ z₁ z₂ : Fin map.F, map.SameFace hole₁ z₁ → map.SameFace hole₂ z₂ →
    ¬ map.SameVertex z₁ z₂
  hord : ∀ c ∈ cells, c.ports.length ≤ 3
  hcells : ∀ c ∈ cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v ∈ V) ∧
    ∃ h : c.face < map.F, map.AppearsAround ⟨c.face, h⟩ c.ports
  hcell_ne_outer : ∀ c ∈ cells, ∀ hc : c.face < map.F, ¬ map.SameFace ⟨c.face, hc⟩ outer
  hcell_ne_h1 : ∀ c ∈ cells, ∀ hc : c.face < map.F, ¬ map.SameFace ⟨c.face, hc⟩ hole₁
  hcell_ne_h2 : ∀ c ∈ cells, ∀ hc : c.face < map.F, ¬ map.SameFace ⟨c.face, hc⟩ hole₂
  hcell_disj : ∀ i j : Fin cells.length, i ≠ j →
    ∀ (hi : cells[i].face < map.F) (hj : cells[j].face < map.F),
    ¬ map.SameFace ⟨cells[i].face, hi⟩ ⟨cells[j].face, hj⟩
  hV1_sub : V₁ ⊆ V
  hV2_sub : V₂ ⊆ V
  hV12_disj : Disjoint V₁ V₂
  hE1_sub : E₁ ⊆ E
  hE2_sub : E₂ ⊆ E
  hE12_disj : Disjoint E₁ E₂
  hΩ1_sub : ∀ v ∈ Ω₁, v ∈ V₁
  hΩ2_sub : ∀ v ∈ Ω₂, v ∈ V₂
  hnode_V1 : ∀ v ∈ V₁, map.IsNode v → v ∈ Ω₁
  hnode_V2 : ∀ v ∈ V₂, map.IsNode v → v ∈ Ω₂
  hcell_V1 : ∀ c ∈ cells, ∀ v ∈ c.verts, v ∈ V₁ → v ∈ Ω₁
  hcell_V2 : ∀ c ∈ cells, ∀ v ∈ c.verts, v ∈ V₂ → v ∈ Ω₂
  hcell_edges : ∀ c ∈ cells, ∀ j ∈ c.edges, ∃ h : j < G.m, j ∈ E ∧ j ∉ E₁ ∧ j ∉ E₂ ∧
    (G.edge ⟨j, h⟩).1 ∈ c.verts ∧ (G.edge ⟨j, h⟩).2 ∈ c.verts
  hedge_cov : ∀ j ∈ E, j ∉ E₁ → j ∉ E₂ →
    ∃ i : Fin cells.length, j ∈ cells[i].edges ∧ ∀ i' : Fin cells.length, j ∈ cells[i'].edges → i' = i
  hvert_cov : ∀ v ∈ V, map.IsNode v ∨ (∃ c ∈ cells, v ∈ c.verts) ∨ v ∈ V₁ ∨ v ∈ V₂
  hcell_node_port : ∀ c ∈ cells, ∀ v ∈ c.verts, map.IsNode v → v ∈ c.ports
  hcell_shared : ∀ i j : Fin cells.length, i ≠ j →
    ∀ v ∈ cells[i].verts, v ∈ cells[j].verts → map.IsNode v

end

end MinorDecomp
