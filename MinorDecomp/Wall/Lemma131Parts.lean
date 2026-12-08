module

public import MinorDecomp.Wall.WallLayerNest
public import MinorDecomp.Rendition.Surface
public import MinorDecomp.Bridge.GM13Wall
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere rendition and working cylinder construction for Lemma 13.1

This file provides the map-peeling, edge-lifting, and rendition-building components of
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `NodeMap.filterLabels`: erasing vertex labels outside a predicate while preserving `IsValid`,
  `eulerChar`, and `AppearsAround` (on filtered terminal lists).
* `TracedMap.sameFaceSide_of_sameVertex_not_trackNode`: any node outside a simple track `Γ` has
  all its incident flags on the same side of `Γ`.
* `Wall.layer_on_outer_side_of_deeper`: every layer `1 ≤ ℓ₁ < ℓ₂ ≤ σ + 6` has all its vertices,
  flags, and incident cells on the outer (`T.outerFlag`) side of `Γ ℓ₂`.
* `Rendition.ordinaryAnnulusShadow`: given any cylindrical rendition `R` with `R.center = 0` and
  traced map `T`, removes the edges and terminals of cell `0` to obtain an vortex-free disk
  rendition `(S_ann, R_ann, T_ann)` sharing the exact same `T.map`, `outerFlag`, `centerFlag`, and
  `cellData` for every `i ≠ 0`.
-/

namespace MinorDecomp

@[expose] public section

/-- Erase all vertex labels of `M` that do not satisfy `P`, keeping the underlying combinatorial
map `M.toMap` untouched. -/
def NodeMap.filterLabels (M : NodeMap) (P : ℕ → Prop) [DecidablePred P] : NodeMap where
  toMap := M.toMap
  lab := fun z => match M.lab z with
    | some v => if P v then some v else none
    | none => none

end

/-! ## Section 1: Basic `NodeMap` and `Map` helpers -/

private lemma nodeMap_lab_of_sameVertex {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hsv : M.SameVertex x y) : M.lab x = M.lab y :=
  eqvGen_cls_eq M.lab (fun a b hab => by
    rcases hab with rfl | rfl
    · exact (hM.2.1 a).1.symm
    · exact (hM.2.1 a).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

private lemma map_sameEdge_four_cases {M : Map} (hM : M.IsClosed) {x c : Fin M.F}
    (hse : M.SameEdge x c) :
    x = c ∨ x = M.t0 c ∨ x = M.t2 c ∨ x = M.t0 (M.t2 c) := by
  have hinv : ∀ a b : Fin M.F, M.eStep a b →
      ((a = c ∨ a = M.t0 c ∨ a = M.t2 c ∨ a = M.t0 (M.t2 c)) ↔
       (b = c ∨ b = M.t0 c ∨ b = M.t2 c ∨ b = M.t0 (M.t2 c))) := by
    intro a b hab
    rcases hab with rfl | rfl
    · constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hM.t0_t0 c)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (hM.t0_t0 _)))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl (by rw [← hM.t0_t0 a, h]))
        · exact Or.inl (by rw [← hM.t0_t0 a, h, hM.t0_t0])
        · exact Or.inr (Or.inr (Or.inr (by rw [← hM.t0_t0 a, h])))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hM.t0_t0 a, h, hM.t0_t0])))
    · constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (hM.t0_t2 c).symm))
        · exact Or.inl (hM.t2_t2 c)
        · exact Or.inr (Or.inl (by rw [hM.t0_t2, hM.t2_t2]))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl (by rw [← hM.t2_t2 a, h])))
        · exact Or.inr (Or.inr (Or.inr (by rw [← hM.t2_t2 a, h, ← hM.t0_t2])))
        · exact Or.inl (by rw [← hM.t2_t2 a, h, hM.t2_t2])
        · exact Or.inr (Or.inl (by rw [← hM.t2_t2 a, h, hM.t0_t2, hM.t2_t2]))
  have heqv := eqvGen_cls_eq (fun a => a = c ∨ a = M.t0 c ∨ a = M.t2 c ∨ a = M.t0 (M.t2 c))
    (fun a b hab => propext (hinv a b hab)) (Map.sameEdge_iff_eqvGen.mp hse)
  exact heqv.symm ▸ Or.inl rfl

private lemma map_sameEdge_sameVertex_ends {M : Map} (hM : M.IsClosed) {x c : Fin M.F}
    (hse : M.SameEdge x c) : M.SameVertex x c ∨ M.SameVertex x (M.t0 c) := by
  rcases map_sameEdge_four_cases hM hse with rfl | rfl | rfl | rfl
  · exact Or.inl (M.sameVertex_refl _)
  · exact Or.inr (M.sameVertex_refl _)
  · exact Or.inl (M.sameVertex_t2 c).symm
  · exact Or.inr (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 c)).symm)

public section

lemma NodeMap.filterLabels_isValid {M : NodeMap} (hM : M.IsValid) (P : ℕ → Prop) [DecidablePred P] :
    (M.filterLabels P).IsValid := by
  refine ⟨hM.1, ?_, ?_⟩
  · intro x
    simp only [filterLabels, (hM.2.1 x).1, (hM.2.1 x).2, and_self]
  · intro x y v hx hy
    simp only [filterLabels] at hx hy
    cases h1 : M.lab x <;> rw [h1] at hx
    · cases hx
    · dsimp only at hx; split_ifs at hx with hp1
      cases h2 : M.lab y <;> rw [h2] at hy
      · cases hy
      · dsimp only at hy; split_ifs at hy with hp2
        exact hM.2.2 x y v (by rw [h1]; exact hx) (by rw [h2]; exact hy)

lemma NodeMap.filterLabels_lab_of_pred {M : NodeMap} {P : ℕ → Prop} [DecidablePred P]
    {z : Fin M.F} {v : ℕ} (h : M.lab z = some v) (hp : P v) :
    (M.filterLabels P).lab z = some v := by
  simp [filterLabels, h, hp]

/-! ## Section 2: Compass-to-`G` edge embedding and disjointness from `Z` -/

lemma Wall.compassVerts_disjoint_deleteVerts {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (B : Wall G h r) {Z : Finset ℕ} (hdisjZ : Disjoint B.verts (Z : Set ℕ)) :
    let B_Z := B.toDeleteVerts hdisjZ
    ∀ v ∈ B_Z.compassVerts, v < G.n ∧ v ∉ Z := by
  intro B_Z v hv
  have hlt : v < G.n := B_Z.compassVerts_lt hh hr hv
  refine ⟨hlt, ?_⟩
  rcases hv with hper | ⟨_, _, u, hu_in, hreach⟩
  · have hsub : v ∈ B.verts := by
      have := B_Z.perimeterVerts_subset_verts hh hr hper
      rwa [B.toDeleteVerts_verts hdisjZ] at this
    exact fun hvZ => Set.disjoint_left.mp hdisjZ hsub hvZ
  · induction hreach with
    | refl =>
      have huB : u ∈ B.verts := by
        have := hu_in.1
        rwa [B.toDeleteVerts_verts hdisjZ] at this
      exact fun huZ => Set.disjoint_left.mp hdisjZ huB huZ
    | tail _ hstep _ =>
      rcases hstep.2.2.2.2 with ⟨_, e, he, hjoins⟩
      simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at he
      rcases hjoins with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact he.2.2
      · exact he.2.1

/-! ## Section 3: Side-consistency and outer-side placement of shallower layers -/

private lemma not_onCycle_of_lab_not_trackNode {S : Society} {R : Rendition}
    (T : TracedMap S R) {Γ : List (Fin T.map.F)} (hΓ : T.map.toMap.IsCycle Γ)
    {u : ℕ} (hu : u ∉ T.trackNodes Γ) {z : Fin T.map.F} (hzl : T.map.lab z = some u) :
    ¬ T.map.toMap.OnCycle Γ z := by
  rintro ⟨c, hc, hse⟩
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  rcases map_sameEdge_sameVertex_ends T.valid.1 hse.symm with hsv | hsv
  · have hl : T.map.lab (Γ[i]'hi) = some u := (nodeMap_lab_of_sameVertex T.valid hsv).symm.trans hzl
    exact hu ⟨Γ[i]'hi, List.getElem_mem hi, hl⟩
  · have hsv' : T.map.SameVertex z (Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) :=
      hsv.trans (hΓ.2.2.2 ⟨i, hi⟩)
    have hl : T.map.lab (Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) = some u :=
      (nodeMap_lab_of_sameVertex T.valid hsv').symm.trans hzl
    exact hu ⟨Γ[(i + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega)), List.getElem_mem _, hl⟩

lemma TracedMap.sameFaceSide_of_sameVertex_not_trackNode {S : Society} {R : Rendition}
    (T : TracedMap S R) {Γ : List (Fin T.map.F)} (hΓ : T.map.toMap.IsCycle Γ)
    {u : ℕ} (hu : u ∉ T.trackNodes Γ) {z₁ z₂ : Fin T.map.F}
    (h1 : T.map.lab z₁ = some u) (h2 : T.map.lab z₂ = some u) :
    T.map.toMap.SameFaceSide Γ z₁ z₂ := by
  have hsv : T.map.SameVertex z₁ z₂ := T.valid.2.2 z₁ z₂ u h1 h2
  have heqv := Map.sameVertex_iff_eqvGen.mp hsv
  have hgen : ∀ a b : Fin T.map.F, Relation.EqvGen T.map.vStep a b →
      T.map.lab a = some u → T.map.toMap.SameFaceSide Γ a b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hxl
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, not_onCycle_of_lab_not_trackNode T hΓ hu hxl⟩)
    | refl _ => intro _; exact .refl _
    | symm x y hxy ih =>
      intro hyl
      have hxl : T.map.lab x = some u :=
        (nodeMap_lab_of_sameVertex T.valid (Map.sameVertex_iff_eqvGen.mpr hxy)).trans hyl
      exact .symm _ _ (ih hxl)
    | trans x y z hxy _ ih1 ih2 =>
      intro hxl
      have hyl : T.map.lab y = some u :=
        (nodeMap_lab_of_sameVertex T.valid (Map.sameVertex_iff_eqvGen.mpr hxy)).symm.trans hxl
      exact .trans _ _ _ (ih1 hxl) (ih2 hyl)
  exact hgen z₁ z₂ heqv h1

/-- Every shallower layer `1 ≤ ℓ₁ < ℓ₂ ≤ σ + 6` lies completely on the outer (`T.outerFlag`)
side of `Γ ℓ₂` (all vertices, flags, and incident cells). -/
lemma Wall.layer_on_outer_side_of_deeper {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition B.compassSociety) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap B.compassSociety R_cyl)
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ σ + 6)
    {C₁ C₂ : Cycle}
    (hC1_v : C₁.verts = (B.layerCycle ℓ₁).verts) (hC1_c : C₁.IsCycleIn B.compassGraph)
    (hC2_v : C₂.verts = (B.layerCycle ℓ₂).verts)
    (hG₂ : Rendition.IsGrounded B.compassSociety R_cyl C₂)
    (hAv₂ : Rendition.AvoidsCenter R_cyl C₂) :
    let Γ₂ := T.fullTrace hR_cyl hG₂ hAv₂
    ∀ v ∈ C₁.verts, v ∉ T.trackNodes Γ₂ ∧
      (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide Γ₂ z) ∧
      (∀ arcChoice (c : Fin R_cyl.cells.length), v ∈ R_cyl.cells[c].verts →
        T.onOuterSide Γ₂ (T.shrunkFace arcChoice c)) := by
  dsimp only
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by wr_omega
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1', _⟩ => by wr_omega, fun ⟨h1', _⟩ => by wr_omega⟩
  have hnc_row0 : ∀ c, c + 1 < 2 * h → isElemWallCorner h h 0 c = false := by
    intro c _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨_, h2'⟩ => by wr_omega, fun ⟨h1', _⟩ => by wr_omega⟩
  wr_set Γ₂ := T.fullTrace hR_cyl hG₂ hAv₂
  have hΓ₂_cyc := T.fullTrace_isCycle hR_cyl hG₂ hAv₂
  have hcorner0_site : B.corner 0 ∈ B.compassSociety.sites := by simp [Wall.compassSociety, Wall.cornerList]
  obtain ⟨z_out, hz_out_sf, hz_out_lab⟩ :
      ∃ z : Fin T.map.F, T.map.SameFace z T.outerFlag ∧ T.map.lab z = some (B.corner 0) := by
    rcases T.outer_appears with ⟨f0, hf0, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hcorner0_site with ⟨k, hk, hk_eq⟩
    exact ⟨T.map.faceStep^[idx ⟨k, hk⟩] f0,
      T.map.sameFace_trans (T.map.sameFace_faceStep_iterate _ _).symm hf0.symm, hk_eq ▸ hstep ⟨k, hk⟩⟩
  wr_set c0 := 2 * (σ + 7) + 2
  have hc0_ev : c0 % 2 = 0 := by wr_omega
  let row0cs : List (ℕ × ℕ) := (List.range (c0 + 1)).map fun k => (0, k)
  have hrow0_valid : ∀ p ∈ row0cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; simp only [row0cs, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩; exact ⟨by wr_omega, by wr_omega, hnc_row0 k (by wr_omega)⟩
  have hrow0_step : ∀ k (hk : k + 1 < row0cs.length), elemStep (row0cs[k]'(by wr_omega)) (row0cs[k + 1]'hk) := by
    intro k hk; simp only [row0cs, List.getElem_map, List.getElem_range]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  obtain ⟨Q0, _, hQ0_in, hQ0_f, hQ0_l, hQ0_v⟩ := lift_coords_to_compass hh2 B row0cs (0, 0) (0, c0)
    (by simp [row0cs]) (by simp [row0cs, List.range_succ_eq_map])
    (by have hne : row0cs ≠ [] := by simp [row0cs]
        have hgl2 : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
          intro l; induction l with
          | nil => intro h; exact (h rfl).elim
          | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
        rw [hgl2 _ hne, List.getLast_eq_getElem hne]; simp [row0cs])
    (List.nodup_range.map fun x y hxy => by injection hxy) hrow0_valid hrow0_step
  have hzdS := zigDown_spec c0 0 ℓ₁ h1 hc0_ev
  have hzd_valid : ∀ p ∈ zigDown c0 0 ℓ₁, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hzdS.2.2.2.2.1 p hp
    refine ⟨by wr_omega, by wr_omega, ?_⟩
    by_cases hp0 : p.1 = 0
    · rw [hp0]; exact hnc_row0 p.2 (by wr_omega)
    · exact hnc_int p.1 p.2 (by wr_omega) (by wr_omega) (by wr_omega)
  obtain ⟨Q1, _, hQ1_in, hQ1_f, hQ1_l, hQ1_v⟩ := lift_coords_to_compass hh2 B (zigDown c0 0 ℓ₁)
    (0, c0) (ℓ₁, c0 + (ℓ₁ - 1) % 2)
    hzdS.1 (by simpa using hzdS.2.1) (by simpa using hzdS.2.2.1)
    hzdS.2.2.2.1 hzd_valid hzdS.2.2.2.2.2
  have hrow_lt_not_L2 : ∀ p : ℕ × ℕ, p.1 < ℓ₂ → p ∉ elemWallLayerCoords h ℓ₂ := by
    intro p hp hpL
    unfold elemWallLayerCoords at hpL
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hpL
    rcases hpL with ((⟨k, _, heq⟩ | ⟨k, _, heq⟩) | ⟨k, _, heq⟩) | ⟨k, _, heq⟩
    · cases heq; wr_omega
    · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
        rcases heq with rfl | rfl <;> wr_omega
    · cases heq; wr_omega
    · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
        rcases heq with rfl | rfl <;> wr_omega
  have hQ0_nt : ∀ x ∈ Q0.verts, x ∉ T.trackNodes Γ₂ := fun x hx htr => by
    have hmem : x ∈ (B.layerCycle ℓ₂).verts := hC2_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₂ hAv₂ htr
    rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ₂ + 2 < h) B row0cs hrow0_valid hrow0_step
        hQ0_v hx hmem with ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
    · simp only [row0cs, List.mem_map, List.mem_range] at hp; rcases hp with ⟨_, _, rfl⟩
      exact hrow_lt_not_L2 _ (by wr_omega) hpL
    · have hm := List.getElem_mem (show k < row0cs.length by wr_omega)
      simp only [row0cs, List.mem_map, List.mem_range] at hm; rcases hm with ⟨_, _, hEq⟩
      exact hrow_lt_not_L2 _ (by rw [← hEq]; wr_omega) hp1
  have hQ1_nt : ∀ x ∈ Q1.verts, x ∉ T.trackNodes Γ₂ := fun x hx htr => by
    have hmem : x ∈ (B.layerCycle ℓ₂).verts := hC2_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₂ hAv₂ htr
    rcases lifted_path_inter_layerCycle hodd (by wr_omega : 2 * ℓ₂ + 2 < h) B _ hzd_valid hzdS.2.2.2.2.2
        hQ1_v hx hmem with ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
    · have hm := hzdS.2.2.2.2.1 p hp; exact hrow_lt_not_L2 p (by wr_omega) hpL
    · have hm := hzdS.2.2.2.2.1 _ (List.getElem_mem (show k < (zigDown c0 0 ℓ₁).length by wr_omega))
      exact hrow_lt_not_L2 _ (by wr_omega) hp1
  have hC1_nt : ∀ x ∈ C₁.verts, x ∉ T.trackNodes Γ₂ := fun x hx htr =>
    Set.disjoint_left.mp (B.layerCycle_disjoint hodd (by wr_omega : 2 * ℓ₁ + 2 < h) (by wr_omega : 2 * ℓ₂ + 2 < h) (by wr_omega))
      (hC1_v ▸ hx) (hC2_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₂ hAv₂ htr)
  have hmid_C1 : B.subdiv.vertMap (gridVertex (2 * h) ℓ₁ (c0 + (ℓ₁ - 1) % 2)) ∈ C₁.verts := by
    rw [hC1_v, (B.layerCycle_spec hodd (by wr_omega : 2 * ℓ₁ + 2 < h)).2.1]
    exact Or.inl ⟨gridVertex (2 * h) ℓ₁ (c0 + (ℓ₁ - 1) % 2),
      List.mem_map.mpr ⟨(ℓ₁, c0 + (ℓ₁ - 1) % 2), elemWallLayerCoords_mem_top (by wr_omega) (by wr_omega) (by wr_omega), rfl⟩, rfl⟩
  have hreach0 : Relation.ReflTransGen (AdjAvoid T Γ₂) (B.corner 0)
      (B.subdiv.vertMap (gridVertex (2 * h) 0 c0)) := by
    have hf : Q0.verts[0]'(List.length_pos_of_ne_nil hQ0_in.1) = B.corner 0 :=
      (path_verts_getElem_zero' hQ0_in.1).trans hQ0_f
    have hl : Q0.verts[Q0.verts.length - 1]'(by have := List.length_pos_of_ne_nil hQ0_in.1; wr_omega) =
        B.subdiv.vertMap (gridVertex (2 * h) 0 c0) := (path_verts_getElem_last' hQ0_in.1).trans hQ0_l
    rw [← hf, ← hl]; exact adjAvoid_of_path T hQ0_in hQ0_nt _ _
  have hreach1 : Relation.ReflTransGen (AdjAvoid T Γ₂) (B.subdiv.vertMap (gridVertex (2 * h) 0 c0))
      (B.subdiv.vertMap (gridVertex (2 * h) ℓ₁ (c0 + (ℓ₁ - 1) % 2))) := by
    have hf : Q1.verts[0]'(List.length_pos_of_ne_nil hQ1_in.1) = B.subdiv.vertMap (gridVertex (2 * h) 0 c0) :=
      (path_verts_getElem_zero' hQ1_in.1).trans hQ1_f
    have hl : Q1.verts[Q1.verts.length - 1]'(by have := List.length_pos_of_ne_nil hQ1_in.1; wr_omega) =
        B.subdiv.vertMap (gridVertex (2 * h) ℓ₁ (c0 + (ℓ₁ - 1) % 2)) :=
      (path_verts_getElem_last' hQ1_in.1).trans hQ1_l
    rw [← hf, ← hl]; exact adjAvoid_of_path T hQ1_in hQ1_nt _ _
  have hcor0_nt : B.corner 0 ∉ T.trackNodes Γ₂ := by
    have h0 : B.corner 0 ∈ Q0.verts := by
      have hf : Q0.verts[0]'(List.length_pos_of_ne_nil hQ0_in.1) = B.corner 0 :=
        (path_verts_getElem_zero' hQ0_in.1).trans hQ0_f
      rw [← hf]; exact List.getElem_mem _
    exact hQ0_nt _ h0
  intro v hv
  have hreach := (hreach0.trans hreach1).trans (adjAvoid_of_cycle T hC1_c hC1_nt hmid_C1 hv)
  have hres := fun arcChoice => reach_avoids_track_on_side hR_cyl hCyl T hΓ₂_cyc arcChoice
    hcor0_nt hz_out_lab ((Map.sameFace_iff_eqvGen.mp hz_out_sf.symm).mono fun _ _ h => Or.inl h) hreach
  exact ⟨(hres fun _ => false).1, fun z hlz => ((hres fun _ => false).2.1 z hlz).symm,
    fun arcChoice c hvc => ((hres arcChoice).2.2 c hvc).symm⟩

/-! ## Section 4: Helper on `filterMap` of cycle labels -/

private lemma filterMap_lab_length {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) :
    (l.filterMap M.lab).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
    simp only [List.filterMap_cons, hv, List.length_cons]
    exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private lemma filterMap_lab_getElem {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) (i : ℕ) (hi : i < l.length) :
    M.lab (l[i]'hi) = some ((l.filterMap M.lab)[i]'(by rw [filterMap_lab_length l hl]; exact hi)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
    cases i with
    | zero => simp [hv]
    | succ m =>
      have hcons : (a :: t).filterMap M.lab = v :: t.filterMap M.lab := by simp [hv]
      have hm : m < t.length := by simpa using hi
      have h1 := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) m hm
      simpa [hcons] using h1

/-! ## Section 5: Sphere rendition `R_sph` and working cylinder `(S_work, R_work)` -/

/-- Bundles the sphere rendition `R_sph` of `G - Z` and the working cylindrical rendition
`(S_work, R_work)` constructed from the flat subwall compass in Lemma 13.1. -/
structure WallSphereData {G : Graph} {σ : ℕ} (Z : Finset ℕ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition} (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (Γ_e Γ_work : List (Fin T.map.F)) where
  R_sph : SurfaceRendition
  hR_sph : R_sph.IsRenditionOff G Z
  hR_sph_sphere : R_sph.map.eulerChar = 2
  Γ_work_sph : List (Fin R_sph.map.F)
  hΓ_work_cyc : R_sph.map.toMap.IsCycle Γ_work_sph
  Ω_work : List ℕ
  hΩ_work_eq : Ω_work = Γ_work_sph.filterMap R_sph.map.lab
  hΩ_work_T : Ω_work = Γ_work.filterMap T.map.lab
  Ω_e : List ℕ
  hΩ_e_T : Ω_e = Γ_e.filterMap T.map.lab
  f_e : Fin R_sph.map.F
  f_ext : Fin R_sph.map.F
  hf_sep : ¬ R_sph.map.toMap.SameFaceSide Γ_work_sph f_e f_ext
  hext_ord : ∀ c ∈ R_sph.cells, ∀ hc : c.face < R_sph.map.F,
    R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary
  hext_cell_of : ∀ i : Fin R_cyl.cells.length,
    T.onDiskSide Γ_work (T.shrunkFace (fun _ => false) i) →
    ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
      R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧
      (∀ v ∈ R_cyl.cells[i].ports, v ∈ (B.toDeleteVerts hdisjZ).compassVerts → v ∈ c.ports)
  S_work : Society
  R_work : Rendition
  hR_work : R_work.IsRendition S_work
  hCyl_work : R_work.IsCylindrical
  hcenter_zero : R_work.center = 0
  vs_work : List ℕ
  hvs_work_nd : vs_work.Nodup
  hvs_work_mem : ∀ v ∈ vs_work, v ∈ Finset.range G.n \ Z
  hS_work_n : S_work.graph.n = vs_work.length
  edges_work : List (Fin G.m)
  hedges_work_nd : edges_work.Nodup
  hS_work_edges : S_work.graph.edges =
    edges_work.map fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2)
  hS_work_sites : S_work.sites = Ω_work.map vs_work.idxOf
  hcenter_ports : (R_work.cells[0]'(by rw [← hcenter_zero]; exact hCyl_work.1)).ports =
    Ω_e.map vs_work.idxOf
  annEdgeMap : Fin (B.toDeleteVerts hdisjZ).compassGraph.m → ℕ
  hannEdgeMap_spec : ∀ (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m),
    let i := Rendition.cellOfEdge hR_cyl j.2
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
    T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) i) →
    ∃ hk : annEdgeMap j < S_work.graph.m,
      ((B.toDeleteVerts hdisjZ).compassGraph.edge j).1 ∈ vs_work ∧
      ((B.toDeleteVerts hdisjZ).compassGraph.edge j).2 ∈ vs_work ∧
      S_work.graph.edge ⟨annEdgeMap j, hk⟩ =
        (vs_work.idxOf ((B.toDeleteVerts hdisjZ).compassGraph.edge j).1,
         vs_work.idxOf ((B.toDeleteVerts hdisjZ).compassGraph.edge j).2) ∧
      annEdgeMap j ∉ (R_work.cells[0]'(by rw [← hcenter_zero]; exact hCyl_work.1)).edges
  hannEdgeMap_inj : ∀ (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (j₁ j₂ : Fin (B.toDeleteVerts hdisjZ).compassGraph.m),
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₁.2)) →
    T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₁.2)) →
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₂.2)) →
    T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₂.2)) →
    annEdgeMap j₁ = annEdgeMap j₂ → j₁ = j₂
  hannEdgeMap_diff_cell : ∀ (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (j₁ j₂ : Fin (B.toDeleteVerts hdisjZ).compassGraph.m),
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₁.2)) →
    T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₁.2)) →
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₂.2)) →
    T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) (Rendition.cellOfEdge hR_cyl j₂.2)) →
    Rendition.cellOfEdge hR_cyl j₁.2 ≠ Rendition.cellOfEdge hR_cyl j₂.2 →
    ∀ (hk₁ : annEdgeMap j₁ < S_work.graph.m) (hk₂ : annEdgeMap j₂ < S_work.graph.m),
      Rendition.cellOfEdge hR_work hk₁ ≠ Rendition.cellOfEdge hR_work hk₂
  hannNode_iff : ∀ v ∈ (B.toDeleteVerts hdisjZ).compassVerts,
    (∃ i : Fin R_cyl.cells.length,
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
      T.onOuterSide Γ_work (T.shrunkFace (fun _ => false) i) ∧
      v ∈ R_cyl.cells[i].verts) →
    v ∈ vs_work ∧ (R_work.map.IsNode (vs_work.idxOf v) ↔ R_cyl.map.IsNode v)

/-- Intermediate bundle holding the peeled sphere rendition `R_sph` and the embedded working
boundary `Γ_work_sph` before the second peel. -/
public structure SphereStepData {G : Graph} {σ : ℕ} (Z : Finset ℕ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition} (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (Γ_e Γ_w : List (Fin T.map.F)) where
  edgeToG : Fin (B.toDeleteVerts hdisjZ).compassGraph.m → Fin G.m
  hedgeToG_inj : Function.Injective edgeToG
  hedgeToG_eq : ∀ j, G.edge (edgeToG j) = (B.toDeleteVerts hdisjZ).compassGraph.edge j
  hedgeToG_comp : ∀ j, (G.edge (edgeToG j)).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts ∧
    (G.edge (edgeToG j)).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts
  M_sph : NodeMap
  hMs_v : M_sph.IsValid
  hMs_χ : M_sph.eulerChar = 2
  hMs_node_comp : ∀ v, M_sph.IsNode v → v ∈ (B.toDeleteVerts hdisjZ).compassVerts
  hMs_node_T : ∀ v, M_sph.IsNode v → T.map.IsNode v
  f_e : Fin M_sph.F
  f_ext : Fin M_sph.F
  Ω_e : List ℕ
  hΩe_eq : Ω_e = Γ_e.filterMap T.map.lab
  hΩe_nd : Ω_e.Nodup
  hΩe_comp : ∀ v ∈ Ω_e, v ∈ (B.toDeleteVerts hdisjZ).compassVerts
  hΩe_app : M_sph.AppearsAround f_e Ω_e
  hΩe_node : ∀ v ∈ Ω_e, M_sph.IsNode v
  keptSphIdxs : List (Fin R_cyl.cells.length)
  hkeptSphIdxs_nd : keptSphIdxs.Nodup
  hmem_keptSphIdxs : ∀ i, i ∈ keptSphIdxs ↔ T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i)
  cellFace₁ : Fin R_cyl.cells.length → Fin M_sph.F
  cellPorts₁ : Fin R_cyl.cells.length → List ℕ
  hcellPorts₁_spec : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
    (cellPorts₁ i).Nodup ∧ (cellPorts₁ i).length ≤ 3 ∧
    (∀ v, v ∈ cellPorts₁ i ↔ v ∈ R_cyl.cells[i].ports ∧ v ∈ (B.toDeleteVerts hdisjZ).compassVerts) ∧
    M_sph.AppearsAround (cellFace₁ i) (cellPorts₁ i)
  hcellFace₁_ne_fe : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) → ¬ M_sph.SameFace (cellFace₁ i) f_e
  hcellFace₁_disj : ∀ ia ib, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) ia) →
    T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) ib) → ia ≠ ib →
    ¬ M_sph.SameFace (cellFace₁ ia) (cellFace₁ ib)
  hkept_port_node : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
    ∀ v ∈ R_cyl.cells[i].ports, v ∈ (B.toDeleteVerts hdisjZ).compassVerts → M_sph.IsNode v
  c_e : Cell
  mkSphCell : Fin R_cyl.cells.length → Cell
  hce_face : c_e.face = f_e.1
  hce_ports : c_e.ports = Ω_e
  hce_verts_iff : ∀ v, v ∈ c_e.verts ↔
    v ∈ Finset.range G.n \ Z ∧ (v ∈ Ω_e ∨ ¬ (M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ (mkSphCell i).verts))
  hce_edges_iff : ∀ e : ℕ, e ∈ c_e.edges ↔
    ∃ he : e < G.m, (G.edge ⟨e, he⟩).1 ∈ Finset.range G.n \ Z ∧ (G.edge ⟨e, he⟩).2 ∈ Finset.range G.n \ Z ∧
      ∀ i ∈ keptSphIdxs, e ∉ (mkSphCell i).edges
  hmkSph_ports : ∀ i, (mkSphCell i).ports = cellPorts₁ i
  hmkSph_verts : ∀ i, (mkSphCell i).verts =
    R_cyl.cells[i].verts.filter (fun v => letI := Classical.decPred (· ∈ (B.toDeleteVerts hdisjZ).compassVerts); decide (v ∈ (B.toDeleteVerts hdisjZ).compassVerts))
  hmkSph_edge_iff : ∀ i e, e ∈ (mkSphCell i).edges ↔
    ∃ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, j.1 ∈ R_cyl.cells[i].edges ∧ (edgeToG j).1 = e
  hmkSph_face : ∀ i, (mkSphCell i).face = (cellFace₁ i).1
  R_sph : SurfaceRendition
  hR_sph_eq : R_sph = { map := M_sph, cells := c_e :: keptSphIdxs.map mkSphCell }
  hR_sph : R_sph.IsRenditionOff G Z
  Γ_work_sph : List (Fin M_sph.F)
  hΓws_cyc : M_sph.toMap.IsCycle Γ_work_sph
  hΓws_lab_ex : ∀ c ∈ Γ_work_sph, ∃ v, M_sph.lab c = some v
  Ω_work : List ℕ
  hΩw_eq : Ω_work = Γ_work_sph.filterMap M_sph.lab
  hΩw_T : Ω_work = Γ_w.filterMap T.map.lab
  hf_sep : ¬ M_sph.toMap.SameFaceSide Γ_work_sph f_e f_ext
  hcell_side_iff : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
    (M_sph.toMap.SameFaceSide Γ_work_sph f_e (cellFace₁ i) ↔ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) ∧
    (M_sph.toMap.SameFaceSide Γ_work_sph f_ext (cellFace₁ i) ↔ T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i))
  hext_ord : ∀ c ∈ R_sph.cells, ∀ hc : c.face < M_sph.F,
    M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary
  hext_cell_of : ∀ i : Fin R_cyl.cells.length,
    T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i) →
    ∃ c ∈ R_sph.cells, ∃ hc : c.face < M_sph.F,
      M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧
      (∀ v ∈ R_cyl.cells[i].ports, v ∈ (B.toDeleteVerts hdisjZ).compassVerts → v ∈ c.ports)

private lemma cell_faces_disjoint_cons_map {α : Type*} {M : NodeMap}
    (c0 : Cell) (xs : List α) (f : α → Cell) (f0 : Fin M.F) (ff : α → Fin M.F)
    (hnd : xs.Nodup) (hc0 : c0.face = f0.1) (hf : ∀ x, (f x).face = (ff x).1)
    (hne0 : ∀ x ∈ xs, ¬ M.SameFace (ff x) f0)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ¬ M.SameFace (ff x) (ff y)) :
    ∀ a b : Fin (c0 :: xs.map f).length, a ≠ b →
      ∀ (ha : (c0 :: xs.map f)[a].face < M.F) (hb : (c0 :: xs.map f)[b].face < M.F),
      ¬ M.SameFace ⟨(c0 :: xs.map f)[a].face, ha⟩ ⟨(c0 :: xs.map f)[b].face, hb⟩ := by
  intro a b hab ha hb hsf
  have hlen : (c0 :: xs.map f).length = xs.length + 1 := by simp
  cases ha0 : a.1 with
  | zero =>
    have hfa_v : (c0 :: xs.map f)[a].face = f0.1 := by
      change ((c0 :: xs.map f)[a.1]'a.2).face = f0.1
      simp only [ha0, List.getElem_cons_zero, hc0]
    have hfa : (⟨(c0 :: xs.map f)[a].face, ha⟩ : Fin M.F) = f0 := Fin.ext hfa_v
    cases hb0 : b.1 with
    | zero => exact hab (Fin.ext (ha0.trans hb0.symm))
    | succ kb =>
      have hkb : kb < xs.length := by have := b.2; wr_omega
      have hfb_v : (c0 :: xs.map f)[b].face = (ff (xs[kb]'hkb)).1 := by
        change ((c0 :: xs.map f)[b.1]'b.2).face = (ff (xs[kb]'hkb)).1
        simp only [hb0, List.getElem_cons_succ, List.getElem_map, hf]
      have hfb : (⟨(c0 :: xs.map f)[b].face, hb⟩ : Fin M.F) = ff (xs[kb]'hkb) := Fin.ext hfb_v
      rw [hfa, hfb] at hsf
      exact hne0 _ (List.getElem_mem hkb) hsf.symm
  | succ ka =>
    have hka : ka < xs.length := by have := a.2; wr_omega
    have hfa_v : (c0 :: xs.map f)[a].face = (ff (xs[ka]'hka)).1 := by
      change ((c0 :: xs.map f)[a.1]'a.2).face = (ff (xs[ka]'hka)).1
      simp only [ha0, List.getElem_cons_succ, List.getElem_map, hf]
    have hfa : (⟨(c0 :: xs.map f)[a].face, ha⟩ : Fin M.F) = ff (xs[ka]'hka) := Fin.ext hfa_v
    cases hb0 : b.1 with
    | zero =>
      have hfb_v : (c0 :: xs.map f)[b].face = f0.1 := by
        change ((c0 :: xs.map f)[b.1]'b.2).face = f0.1
        simp only [hb0, List.getElem_cons_zero, hc0]
      have hfb : (⟨(c0 :: xs.map f)[b].face, hb⟩ : Fin M.F) = f0 := Fin.ext hfb_v
      rw [hfa, hfb] at hsf
      exact hne0 _ (List.getElem_mem hka) hsf
    | succ kb =>
      have hkb : kb < xs.length := by have := b.2; wr_omega
      have hfb_v : (c0 :: xs.map f)[b].face = (ff (xs[kb]'hkb)).1 := by
        change ((c0 :: xs.map f)[b.1]'b.2).face = (ff (xs[kb]'hkb)).1
        simp only [hb0, List.getElem_cons_succ, List.getElem_map, hf]
      have hfb : (⟨(c0 :: xs.map f)[b].face, hb⟩ : Fin M.F) = ff (xs[kb]'hkb) := Fin.ext hfb_v
      have hne_i : xs[ka]'hka ≠ xs[kb]'hkb := fun h =>
        hab (Fin.ext (by rw [ha0, hb0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hnd).mp h)))
      rw [hfa, hfb] at hsf
      exact hdisj _ (List.getElem_mem hka) _ (List.getElem_mem hkb) hne_i hsf

private lemma sameFaceSide_dichotomy {M : Map} (hM : M.IsClosed) (hS : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {u v : Fin M.F} (hsep : ¬ M.SameFaceSide Γ u v)
    (z : Fin M.F) : M.SameFaceSide Γ u z ∨ M.SameFaceSide Γ v z := by
  rcases Map.cycle_two_sides hM hS hΓ with ⟨_, _, htwo⟩
  have hc0 : Γ[0]'hΓ.1 ∈ Γ := List.getElem_mem _
  rcases htwo _ hc0 u with hu | hu <;> rcases htwo _ hc0 v with hv | hv <;> rcases htwo _ hc0 z with hz | hz
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact Or.inl (Relation.EqvGen.trans _ _ _ hu hz.symm)
  · exact Or.inr (Relation.EqvGen.trans _ _ _ hv hz.symm)
  · exact Or.inr (Relation.EqvGen.trans _ _ _ hv hz.symm)
  · exact Or.inl (Relation.EqvGen.trans _ _ _ hu hz.symm)
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim

private lemma sameFace_eq_faceStep_or_t0 {M : Map} (hM : M.IsClosed) (f₀ z : Fin M.F)
    (hsf : M.SameFace f₀ z) :
    ∃ n < M.faceLength f₀, z = M.faceStep^[n] f₀ ∨ z = M.t0 (M.faceStep^[n] f₀) := by
  rcases hM.sameFace_iff_orbits.mp hsf with h1 | h2
  · obtain ⟨n, hn, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit h1
    exact ⟨n, hn, Or.inl rfl⟩
  · have ht1 : M.SameFaceOrbit (M.t1 f₀) z :=
      Map.sameFaceOrbit_trans (hM.sameFaceOrbit_symm (hM.sameFaceOrbit_t0_t1 f₀)) h2
    rcases ht1 with ⟨m, hm⟩
    have hinv : M.faceStepInv^[m] f₀ = M.t1 z := by
      have := congrArg M.t1 hm
      rw [hM.faceStep_iterate_t1, hM.t1_t1] at this
      exact this
    have horb : M.SameFaceOrbit f₀ (M.t1 z) :=
      hM.sameFaceOrbit_symm ⟨m, by rw [← hinv, hM.faceStep_iterate_faceStepInv]⟩
    have horb2 : M.SameFaceOrbit f₀ (M.t0 z) :=
      Map.sameFaceOrbit_trans horb
        (hM.sameFaceOrbit_symm ⟨1, by simp [Map.faceStep, hM.t0_t0]⟩)
    obtain ⟨n, hn, hfn⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb2
    exact ⟨n, hn, Or.inr (by rw [hfn, hM.t0_t0])⟩

public lemma prove_sphere_isRenditionOff {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (Γ_e : List (Fin T.map.F)) (hΓe_cyc : T.map.toMap.IsCycle Γ_e)
    (hsep_e : T.SeparatesCenter Γ_e)
    (edgeToG : Fin (B.toDeleteVerts hdisjZ).compassGraph.m → Fin G.m)
    (hedgeToG_inj : Function.Injective edgeToG)
    (hedgeToG_eq : ∀ j, G.edge (edgeToG j) = (B.toDeleteVerts hdisjZ).compassGraph.edge j)
    (hedgeToG_comp : ∀ j, (G.edge (edgeToG j)).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts ∧
      (G.edge (edgeToG j)).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts)
    (hedgeToG_surj : ∀ e : Fin G.m, (G.edge e).1 ∈ (B.toDeleteVerts hdisjZ).compassVerts →
      (G.edge e).2 ∈ (B.toDeleteVerts hdisjZ).compassVerts → ∃ j, edgeToG j = e)
    (M_sph : NodeMap) (hMs_v : M_sph.IsValid)
    (hMs_node_comp : ∀ v, M_sph.IsNode v → v ∈ (B.toDeleteVerts hdisjZ).compassVerts)
    (hMs_node_T : ∀ v, M_sph.IsNode v → T.map.IsNode v)
    (f_e : Fin M_sph.F) (Ω_e : List ℕ)
    (hΩe_mem_iff : ∀ v, v ∈ Ω_e ↔ v ∈ T.trackNodes Γ_e)
    (hΩe_nd : Ω_e.Nodup)
    (hΩe_comp : ∀ v ∈ Ω_e, v ∈ (B.toDeleteVerts hdisjZ).compassVerts)
    (hΩe_app : M_sph.AppearsAround f_e Ω_e)
    (hΩe_node : ∀ v ∈ Ω_e, M_sph.IsNode v)
    (keptSphIdxs : List (Fin R_cyl.cells.length))
    (hkeptSphIdxs_nd : keptSphIdxs.Nodup)
    (hmem_keptSphIdxs : ∀ i, i ∈ keptSphIdxs ↔ T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i))
    (cellFace₁ : Fin R_cyl.cells.length → Fin M_sph.F)
    (cellPorts₁ : Fin R_cyl.cells.length → List ℕ)
    (hcellPorts₁_spec : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
      (cellPorts₁ i).Nodup ∧ (cellPorts₁ i).length ≤ 3 ∧
      (∀ v, v ∈ cellPorts₁ i ↔ v ∈ R_cyl.cells[i].ports ∧ v ∈ (B.toDeleteVerts hdisjZ).compassVerts) ∧
      M_sph.AppearsAround (cellFace₁ i) (cellPorts₁ i))
    (hcellFace₁_ne_fe : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) → ¬ M_sph.SameFace (cellFace₁ i) f_e)
    (hcellFace₁_disj : ∀ ia ib, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) ia) →
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) ib) → ia ≠ ib →
      ¬ M_sph.SameFace (cellFace₁ ia) (cellFace₁ ib))
    (hkept_port_face₁ : ∀ i, T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) →
      ∀ v ∈ R_cyl.cells[i].ports, v ∈ (B.toDeleteVerts hdisjZ).compassVerts →
        ∃ z : Fin M_sph.F, M_sph.SameFace z (cellFace₁ i) ∧ M_sph.lab z = some v)
    (hMs_node_side_or_Om : ∀ u, M_sph.IsNode u → u ∈ Ω_e ∨
      ∀ z : Fin T.map.F, T.map.lab z = some u → T.onDiskSide Γ_e z)
    (hcomp_off : ∀ v ∈ (B.toDeleteVerts hdisjZ).compassVerts, v ∈ Finset.range G.n \ Z)
    (mkSphCell : Fin R_cyl.cells.length → Cell)
    (hmkSph_ports : ∀ i, (mkSphCell i).ports = cellPorts₁ i)
    (hmkSph_verts : ∀ i, ∀ v, v ∈ (mkSphCell i).verts ↔
      v ∈ R_cyl.cells[i].verts ∧ v ∈ (B.toDeleteVerts hdisjZ).compassVerts)
    (hmkSph_edge_iff : ∀ i e, e ∈ (mkSphCell i).edges ↔
      ∃ j : Fin (B.toDeleteVerts hdisjZ).compassGraph.m, j.1 ∈ R_cyl.cells[i].edges ∧ (edgeToG j).1 = e)
    (hmkSph_face : ∀ i, (mkSphCell i).face = (cellFace₁ i).1)
    (hper_not_kept : ∀ v ∈ (B.toDeleteVerts hdisjZ).perimeterVerts,
      ¬ M_sph.IsNode v ∧ ∀ i ∈ keptSphIdxs, v ∉ (mkSphCell i).verts)
    (c_e : Cell) (hce_ports : c_e.ports = Ω_e) (hce_face : c_e.face = f_e.1)
    (hce_verts_iff : ∀ v, v ∈ c_e.verts ↔
      v ∈ Finset.range G.n \ Z ∧ (v ∈ Ω_e ∨ ¬ (M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ (mkSphCell i).verts)))
    (hce_edges_iff : ∀ e : ℕ, e ∈ c_e.edges ↔
      ∃ he : e < G.m, (G.edge ⟨e, he⟩).1 ∈ Finset.range G.n \ Z ∧
        (G.edge ⟨e, he⟩).2 ∈ Finset.range G.n \ Z ∧ ∀ i ∈ keptSphIdxs, e ∉ (mkSphCell i).edges) :
    ({ map := M_sph, cells := c_e :: keptSphIdxs.map mkSphCell } : SurfaceRendition).IsRenditionOff G Z := by
  let B_Z := B.toDeleteVerts hdisjZ
  let V_off : Finset ℕ := Finset.range G.n \ Z
  let arcChoice : Fin R_cyl.cells.length → Bool := fun _ => false
  let keptSph : Fin R_cyl.cells.length → Prop := fun i => T.onDiskSide Γ_e (T.shrunkFace arcChoice i)
  let R_sph : SurfaceRendition := { map := M_sph, cells := c_e :: keptSphIdxs.map mkSphCell }
  refine ⟨hMs_v, fun v hv => hcomp_off v (hMs_node_comp v hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [R_sph, List.mem_cons, List.mem_map] at hc
    rcases hc with hceq | ⟨i, hi_mem, rfl⟩
    · rw [hceq]
      refine ⟨hce_ports ▸ hΩe_nd, fun v hv => (hce_verts_iff v).mpr ⟨hcomp_off v (hΩe_comp v (hce_ports ▸ hv)), Or.inl (hce_ports ▸ hv)⟩,
        fun v hv => ((hce_verts_iff v).mp hv).1, hce_face ▸ f_e.2, by
          have hf : (⟨c_e.face, hce_face ▸ f_e.2⟩ : Fin M_sph.F) = f_e := Fin.ext hce_face
          rw [hf, hce_ports]; exact hΩe_app⟩
    · have hi := (hmem_keptSphIdxs i).mp hi_mem
      obtain ⟨hnd, _, hpm, happ⟩ := hcellPorts₁_spec i hi
      refine ⟨(hmkSph_ports i).symm ▸ hnd, fun v hv => by
          rw [hmkSph_ports i] at hv
          obtain ⟨hvp, hvc⟩ := (hpm v).mp hv
          exact (hmkSph_verts i v).mpr ⟨(hR_cyl.cell_props (List.getElem_mem i.2)).2.1 v hvp, hvc⟩,
        fun v hv => hcomp_off v ((hmkSph_verts i v).mp hv).2, (hmkSph_face i).symm ▸ (cellFace₁ i).2, by
          have hf : (⟨(mkSphCell i).face, (hmkSph_face i).symm ▸ (cellFace₁ i).2⟩ : Fin M_sph.F) = cellFace₁ i :=
            Fin.ext (hmkSph_face i)
          rw [hf, hmkSph_ports i]; exact happ⟩
  · exact cell_faces_disjoint_cons_map c_e keptSphIdxs mkSphCell f_e cellFace₁
      hkeptSphIdxs_nd hce_face hmkSph_face
      (fun x hx => hcellFace₁_ne_fe x ((hmem_keptSphIdxs x).mp hx))
      (fun x hx y hy hxy => hcellFace₁_disj x y ((hmem_keptSphIdxs x).mp hx) ((hmem_keptSphIdxs y).mp hy) hxy)
  · intro c hc e he
    simp only [R_sph, List.mem_cons, List.mem_map] at hc
    rcases hc with hceq | ⟨i, hi_mem, rfl⟩
    · rw [hceq] at he ⊢
      obtain ⟨heG, h1off, h2off, hnot_kept⟩ := (hce_edges_iff e).mp he
      have hboth : ∀ u w : ℕ, ((G.edge ⟨e, heG⟩).1 = u ∧ (G.edge ⟨e, heG⟩).2 = w) ∨
          ((G.edge ⟨e, heG⟩).1 = w ∧ (G.edge ⟨e, heG⟩).2 = u) →
          u ∈ V_off → w ∈ V_off → u ∈ c_e.verts := by
        intro u w hpair huoff hwoff
        rw [hce_verts_iff]
        refine ⟨huoff, ?_⟩
        by_cases hOm : u ∈ Ω_e
        · exact Or.inl hOm
        · right; intro hbad
          have hnt : u ∉ T.trackNodes Γ_e := fun h => hOm ((hΩe_mem_iff u).mpr h)
          have hu_comp : u ∈ B_Z.compassVerts := by
            rcases hbad with hnd | ⟨i, _, hui⟩
            · exact hMs_node_comp u hnd
            · exact ((hmkSph_verts i u).mp hui).2
          have hu_nper : u ∉ B_Z.perimeterVerts := by
            intro hper
            rcases hbad with hnd | ⟨i, hi, hui⟩
            · exact (hper_not_kept u hper).1 hnd
            · exact (hper_not_kept u hper).2 i hi hui
          have hw_comp : w ∈ B_Z.compassVerts := by
            by_cases hwp : w ∈ B_Z.perimeterVerts
            · exact Or.inl hwp
            · rcases hu_comp with hup | ⟨_, _, u0, hu0_in, hreach⟩
              · exact (hu_nper hup).elim
              · right
                refine ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp hwoff).1, hwp, u0, hu0_in, ?_⟩
                by_cases huw : u = w
                · exact huw ▸ hreach
                · refine hreach.tail ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp huoff).1,
                    Finset.mem_range.mp (Finset.mem_sdiff.mp hwoff).1, hu_nper, hwp, ?_⟩
                  have he_del : G.edge ⟨e, heG⟩ ∈ (deleteVertsGraph G Z).edges := by
                    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
                      Bool.or_eq_false_iff, decide_eq_false_iff_not]
                    exact ⟨List.getElem_mem heG, (Finset.mem_sdiff.mp h1off).2, (Finset.mem_sdiff.mp h2off).2⟩
                  exact ⟨huw, G.edge ⟨e, heG⟩, he_del, hpair⟩
          have h1c : (G.edge ⟨e, heG⟩).1 ∈ B_Z.compassVerts := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h2c : (G.edge ⟨e, heG⟩).2 ∈ B_Z.compassVerts := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          obtain ⟨j, hjeq⟩ := hedgeToG_surj ⟨e, heG⟩ h1c h2c
          let i0 := Rendition.cellOfEdge hR_cyl j.2
          have hi0_not_kept : ¬ keptSph i0 := fun hk =>
            hnot_kept i0 ((hmem_keptSphIdxs i0).mpr hk)
              ((hmkSph_edge_iff i0 e).mpr ⟨j, Rendition.cellOfEdge_mem hR_cyl j.2, congrArg Fin.val hjeq⟩)
          have hi0_out : T.onOuterSide Γ_e (T.shrunkFace arcChoice i0) := by
            rcases sameFaceSide_dichotomy T.valid.1 T.sphere hΓe_cyc hsep_e (T.shrunkFace arcChoice i0) with hd | ho
            · exact (hi0_not_kept hd.symm).elim
            · exact ho.symm
          have hu_in_i0 : u ∈ R_cyl.cells[i0].verts := by
            obtain ⟨_, h1v, h2v⟩ := hR_cyl.edge_ends_in_cell (List.getElem_mem i0.2) (Rendition.cellOfEdge_mem hR_cyl j.2)
            change (B_Z.compassGraph.edge j).1 ∈ R_cyl.cells[i0].verts at h1v
            change (B_Z.compassGraph.edge j).2 ∈ R_cyl.cells[i0].verts at h2v
            rw [← hedgeToG_eq j, hjeq] at h1v h2v
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact h1v
            · exact h2v
          rcases hbad with hnd | ⟨i1, hi1_mem, hu_in_i1⟩
          · have hu_port_i0 : u ∈ R_cyl.cells[i0].ports :=
              hR_cyl.node_in_cell_is_port (List.getElem_mem i0.2) hu_in_i0 ((T.isNode_iff u).mp (hMs_node_T u hnd))
            obtain ⟨z0, hz0_sf, hz0_lab⟩ := T.port_in_shrunkFace hCyl arcChoice i0 hu_port_i0
            have hz0_out : T.onOuterSide Γ_e z0 :=
              Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hz0_sf).mono fun _ _ h => Or.inl h) hi0_out
            rcases hMs_node_side_or_Om u hnd with hOm' | hall
            · exact hOm hOm'
            · exact hsep_e (Relation.EqvGen.trans _ _ _ (hall z0 hz0_lab).symm hz0_out)
          · have hi1 := (hmem_keptSphIdxs i1).mp hi1_mem
            have hne : i1 ≠ i0 := fun h => hi0_not_kept (h ▸ hi1)
            have hu_node : R_cyl.map.IsNode u :=
              hR_cyl.shared_vert_is_node hne ((hmkSph_verts i1 u).mp hu_in_i1).1 hu_in_i0
            have hu_p0 : u ∈ R_cyl.cells[i0].ports :=
              hR_cyl.node_in_cell_is_port (List.getElem_mem i0.2) hu_in_i0 hu_node
            have hu_p1 : u ∈ R_cyl.cells[i1].ports :=
              hR_cyl.node_in_cell_is_port (List.getElem_mem i1.2) ((hmkSph_verts i1 u).mp hu_in_i1).1 hu_node
            obtain ⟨z0, hz0_sf, hz0_lab⟩ := T.port_in_shrunkFace hCyl arcChoice i0 hu_p0
            obtain ⟨z1, hz1_sf, hz1_lab⟩ := T.port_in_shrunkFace hCyl arcChoice i1 hu_p1
            have hz0_out : T.onOuterSide Γ_e z0 :=
              Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hz0_sf).mono fun _ _ h => Or.inl h) hi0_out
            have hz1_in : T.onDiskSide Γ_e z1 :=
              Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hz1_sf).mono fun _ _ h => Or.inl h) hi1
            exact hsep_e (Relation.EqvGen.trans _ _ _ hz1_in.symm
              (Relation.EqvGen.trans _ _ _
                (T.sameFaceSide_of_sameVertex_not_trackNode hΓe_cyc hnt hz1_lab hz0_lab) hz0_out))
      exact ⟨heG, hboth _ _ (Or.inl ⟨rfl, rfl⟩) h1off h2off, hboth _ _ (Or.inr ⟨rfl, rfl⟩) h2off h1off⟩
    · obtain ⟨j, hj_in, rfl⟩ := (hmkSph_edge_iff i e).mp he
      obtain ⟨_, h1v, h2v⟩ := hR_cyl.edge_ends_in_cell (List.getElem_mem i.2) hj_in
      change (B_Z.compassGraph.edge j).1 ∈ R_cyl.cells[i].verts at h1v
      change (B_Z.compassGraph.edge j).2 ∈ R_cyl.cells[i].verts at h2v
      rw [← hedgeToG_eq j] at h1v h2v
      exact ⟨(edgeToG j).2, (hmkSph_verts i _).mpr ⟨h1v, (hedgeToG_comp j).1⟩,
        (hmkSph_verts i _).mpr ⟨h2v, (hedgeToG_comp j).2⟩⟩
  · intro e h1off h2off
    have hlen : R_sph.cells.length = keptSphIdxs.length + 1 := by simp [R_sph]
    by_cases hex : ∃ i ∈ keptSphIdxs, e.1 ∈ (mkSphCell i).edges
    · obtain ⟨i, hi_mem, he_i⟩ := hex
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi_mem
      refine ⟨⟨k + 1, by simp [R_sph]; wr_omega⟩, by simpa [R_sph, hkeq] using he_i, ?_⟩
      intro a' ha'
      have ha'_lt := a'.2
      cases ha0 : a'.1 with
      | zero =>
        have h0 : e.1 ∈ c_e.edges := by simpa [R_sph, ha0] using ha'
        exact ((hce_edges_iff e.1).mp h0).2.2.2 i hi_mem he_i |>.elim
      | succ k' =>
        have hk' : k' < keptSphIdxs.length := by simp [R_sph] at ha'_lt; wr_omega
        have he_k' : e.1 ∈ (mkSphCell (keptSphIdxs[k']'hk')).edges := by simpa [R_sph, ha0] using ha'
        obtain ⟨j1, hj1_in, hj1_eq⟩ := (hmkSph_edge_iff i e.1).mp he_i
        obtain ⟨j2, hj2_in, hj2_eq⟩ := (hmkSph_edge_iff (keptSphIdxs[k']'hk') e.1).mp he_k'
        have hj12 : j1 = j2 := hedgeToG_inj (Fin.ext (hj1_eq.trans hj2_eq.symm))
        subst hj12
        have hi_eq : keptSphIdxs[k']'hk' = keptSphIdxs[k]'hk := by
          rw [hkeq]
          exact (Rendition.cellOfEdge_unique hR_cyl j1.2 hj2_in).trans
            (Rendition.cellOfEdge_unique hR_cyl j1.2 hj1_in).symm
        exact Fin.ext (by rw [ha0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hkeptSphIdxs_nd).mp hi_eq))
    · push Not at hex
      refine ⟨⟨0, by simp [R_sph]⟩, (hce_edges_iff e.1).mpr ⟨e.2, h1off, h2off, hex⟩, ?_⟩
      intro a' ha'
      have ha'_lt := a'.2
      cases ha0 : a'.1 with
      | zero => exact Fin.ext ha0
      | succ k' =>
        have hk' : k' < keptSphIdxs.length := by simp [R_sph] at ha'_lt; wr_omega
        have he_k' : e.1 ∈ (mkSphCell (keptSphIdxs[k']'hk')).edges := by simpa [R_sph, ha0] using ha'
        exact (hex _ (List.getElem_mem hk') he_k').elim
  · intro v hv
    by_cases hcov : M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ (mkSphCell i).verts
    · rcases hcov with hnd | ⟨i, hi, hvi⟩
      · exact Or.inl hnd
      · exact Or.inr ⟨mkSphCell i, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩), hvi⟩
    · exact Or.inr ⟨c_e, List.mem_cons_self .., (hce_verts_iff v).mpr ⟨hv, Or.inr hcov⟩⟩
  · intro c hc v hv hnd
    simp only [R_sph, List.mem_cons, List.mem_map] at hc
    rcases hc with hceq | ⟨i, hi_mem, rfl⟩
    · rw [hceq] at hv ⊢
      rcases ((hce_verts_iff v).mp hv).2 with hOm | hnot
      · exact hce_ports ▸ hOm
      · exact (hnot (Or.inl hnd)).elim
    · have hi := (hmem_keptSphIdxs i).mp hi_mem
      have hv1 := (hmkSph_verts i v).mp hv
      have hp := hR_cyl.node_in_cell_is_port (List.getElem_mem i.2) hv1.1 ((T.isNode_iff v).mp (hMs_node_T v hnd))
      rw [hmkSph_ports i]
      exact ((hcellPorts₁_spec i hi).2.2.1 v).mpr ⟨hp, hv1.2⟩
  · intro a b hab v hva hvb
    have ha_lt := a.2; have hb_lt := b.2
    simp only [List.length_cons, List.length_map] at ha_lt hb_lt
    cases ha0 : a.1 with
    | zero =>
      cases hb0 : b.1 with
      | zero => exact (hab (Fin.ext (ha0.trans hb0.symm))).elim
      | succ kb =>
        have hkb : kb < keptSphIdxs.length := by wr_omega
        have hv0 : v ∈ c_e.verts := by simpa [R_sph, ha0] using hva
        have hvk : v ∈ (mkSphCell (keptSphIdxs[kb]'hkb)).verts := by simpa [R_sph, hb0] using hvb
        rcases ((hce_verts_iff v).mp hv0).2 with hOm | hnot
        · exact hΩe_node v hOm
        · exact (hnot (Or.inr ⟨keptSphIdxs[kb]'hkb, List.getElem_mem hkb, hvk⟩)).elim
    | succ ka =>
      have hka : ka < keptSphIdxs.length := by wr_omega
      cases hb0 : b.1 with
      | zero =>
        have hvk : v ∈ (mkSphCell (keptSphIdxs[ka]'hka)).verts := by simpa [R_sph, ha0] using hva
        have hv0 : v ∈ c_e.verts := by simpa [R_sph, hb0] using hvb
        rcases ((hce_verts_iff v).mp hv0).2 with hOm | hnot
        · exact hΩe_node v hOm
        · exact (hnot (Or.inr ⟨keptSphIdxs[ka]'hka, List.getElem_mem hka, hvk⟩)).elim
      | succ kb =>
        have hkb : kb < keptSphIdxs.length := by wr_omega
        have hne_i : keptSphIdxs[ka]'hka ≠ keptSphIdxs[kb]'hkb := fun h =>
          hab (Fin.ext (by rw [ha0, hb0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hkeptSphIdxs_nd).mp h)))
        have hva' : v ∈ (mkSphCell (keptSphIdxs[ka]'hka)).verts := by simpa [R_sph, ha0] using hva
        have hvb' : v ∈ (mkSphCell (keptSphIdxs[kb]'hkb)).verts := by simpa [R_sph, hb0] using hvb
        have hvn : R_cyl.map.IsNode v :=
          hR_cyl.shared_vert_is_node hne_i ((hmkSph_verts _ v).mp hva').1 ((hmkSph_verts _ v).mp hvb').1
        have hvp : v ∈ R_cyl.cells[keptSphIdxs[ka]'hka].ports :=
          hR_cyl.node_in_cell_is_port (List.getElem_mem _) ((hmkSph_verts _ v).mp hva').1 hvn
        obtain ⟨z, _, hzl⟩ := hkept_port_face₁ _ ((hmem_keptSphIdxs _).mp (List.getElem_mem hka)) v hvp
          ((hmkSph_verts _ v).mp hva').2
        exact ⟨z, hzl⟩

public lemma prove_sphere_work_boundary {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    {C_e C_work : Cycle}
    (hCe_v : C_e.verts = ((B.toDeleteVerts hdisjZ).layerCycle 2).verts)
    (hCe_c : C_e.IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph)
    (hCw_v : C_work.verts = ((B.toDeleteVerts hdisjZ).layerCycle (σ + 5)).verts)
    (hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_e)
    (hAve : Rendition.AvoidsCenter R_cyl C_e)
    (hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_work)
    (hAvw : Rendition.AvoidsCenter R_cyl C_work)
    (hlab_e : ∀ c ∈ T.fullTrace hR_cyl hGe hAve, ∃ v, T.map.lab c = some v)
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hlab_w : ∀ c ∈ T.fullTrace hR_cyl hGw hAvw, ∃ v, T.map.lab c = some v)
    (hCw_in_e : ∀ z ∈ T.fullTrace hR_cyl hGw hAvw, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (M_sph0 : NodeMap)
    (e₁ : {z : Fin T.map.F // T.map.toMap.SameFaceSide (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag) T.centerFlag z ∨
      T.map.toMap.SameFaceSide (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag) T.centerFlag (T.map.t2 z)} ≃ Fin M_sph0.F)
    (f_e : Fin M_sph0.F) (hMs0_v : M_sph0.IsValid) (hMs0_χ : M_sph0.eulerChar = 2)
    (hMs0_lab : ∀ a, M_sph0.lab (e₁ a) = T.map.lab a.1)
    (hMs0_t0 : ∀ a, (e₁.symm (M_sph0.t0 (e₁ a))).1 = T.map.t0 a.1)
    (hMs0_t2 : ∀ a, (e₁.symm (M_sph0.t2 (e₁ a))).1 = T.map.t2 a.1)
    (hMs0_sv : ∀ a b, M_sph0.SameVertex (e₁ a) (e₁ b) ↔ T.map.SameVertex a.1 b.1)
    (hMs0_se : ∀ a b, M_sph0.SameEdge (e₁ a) (e₁ b) ↔ T.map.SameEdge a.1 b.1)
    (hMs0_felen : M_sph0.faceLength f_e = (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag).length)
    (hMs0_festep : ∀ k : Fin (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag).length,
      (e₁.symm (M_sph0.faceStep^[k.1] f_e)).1 = T.map.t2 ((T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag)[k]) ∧
      M_sph0.lab (M_sph0.faceStep^[k.1] f_e) = T.map.lab ((T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag)[k]))
    (hMs0_unt : ∀ f : Fin T.map.F,
      T.map.toMap.SameFaceSide (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag) T.centerFlag f →
      ∃ hf : T.map.toMap.SameFaceSide (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag) T.centerFlag f ∨
        T.map.toMap.SameFaceSide (T.map.toMap.alignCycleToSide (T.fullTrace hR_cyl hGe hAve) T.centerFlag) T.centerFlag (T.map.t2 f),
        ¬ M_sph0.SameFace f_e (e₁ ⟨f, hf⟩) ∧
        (∀ n, (e₁.symm (M_sph0.faceStep^[n] (e₁ ⟨f, hf⟩))).1 = T.map.faceStep^[n] f) ∧
        M_sph0.faceLength (e₁ ⟨f, hf⟩) = T.map.faceLength f ∧
        (∀ w, M_sph0.SameFace (e₁ ⟨f, hf⟩) (e₁ w) ↔ T.map.SameFace f w.1) ∧
        (∀ ω, T.map.AppearsAround f ω → M_sph0.AppearsAround (e₁ ⟨f, hf⟩) ω))
    (keptSphIdxs : List (Fin R_cyl.cells.length))
    (hmem_keptSphIdxs : ∀ i, i ∈ keptSphIdxs ↔ T.onDiskSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace (fun _ => false) i))
    (cellFace₁ : Fin R_cyl.cells.length → Fin M_sph0.F)
    (hcellFace₁_val : ∀ i, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace (fun _ => false) i) →
      (e₁.symm (cellFace₁ i)).1 = T.shrunkFace (fun _ => false) i)
    (cellPorts₁ : Fin R_cyl.cells.length → List ℕ)
    (decComp : DecidablePred (· ∈ (B.toDeleteVerts hdisjZ).compassVerts))
    (hcellPorts₁_spec : ∀ i, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace (fun _ => false) i) →
      (cellPorts₁ i).Nodup ∧ (cellPorts₁ i).length ≤ 3 ∧
      (∀ v, v ∈ cellPorts₁ i ↔ v ∈ R_cyl.cells[i].ports ∧ v ∈ (B.toDeleteVerts hdisjZ).compassVerts) ∧
      (@NodeMap.filterLabels M_sph0 (· ∈ (B.toDeleteVerts hdisjZ).compassVerts) decComp).AppearsAround (cellFace₁ i) (cellPorts₁ i))
    (c_e : Cell) (hce_face : c_e.face = f_e.1)
    (mkSphCell : Fin R_cyl.cells.length → Cell)
    (hmkSph_ports : ∀ i, (mkSphCell i).ports = cellPorts₁ i)
    (hmkSph_face : ∀ i, (mkSphCell i).face = (cellFace₁ i).1) :
    let B_Z := B.toDeleteVerts hdisjZ
    let M_sph : NodeMap := @NodeMap.filterLabels M_sph0 (· ∈ B_Z.compassVerts) decComp
    let R_sph : SurfaceRendition := { map := M_sph, cells := c_e :: keptSphIdxs.map mkSphCell }
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    ∃ (Γ_work_sph : List (Fin M_sph.F)) (f_ext : Fin M_sph.F),
      M_sph.toMap.IsCycle Γ_work_sph ∧
      (∀ c ∈ Γ_work_sph, ∃ v, M_sph.lab c = some v) ∧
      Γ_work_sph.filterMap M_sph.lab = Γ_w.filterMap T.map.lab ∧
      ¬ M_sph.toMap.SameFaceSide Γ_work_sph f_e f_ext ∧
      (∀ i, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) (T.shrunkFace (fun _ => false) i) →
        (M_sph.toMap.SameFaceSide Γ_work_sph f_e (cellFace₁ i) ↔ T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) ∧
        (M_sph.toMap.SameFaceSide Γ_work_sph f_ext (cellFace₁ i) ↔ T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i))) ∧
      (∀ c ∈ R_sph.cells, ∀ hc : c.face < M_sph.F,
        M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary) ∧
      (∀ i : Fin R_cyl.cells.length,
        T.onDiskSide Γ_w (T.shrunkFace (fun _ => false) i) →
        ∃ c ∈ R_sph.cells, ∃ hc : c.face < M_sph.F,
          M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧
          (∀ v ∈ R_cyl.cells[i].ports, v ∈ B_Z.compassVerts → v ∈ c.ports)) ∧
      (∃ hΓlen : Γ_work_sph.length = Γ_w.length,
        (∀ i (hi : i < Γ_w.length), (e₁.symm (Γ_work_sph[i]'(hΓlen.symm ▸ hi))).1 = Γ_w[i]'hi)) ∧
      (e₁.symm f_ext).1 = T.centerFlag := by
  letI := decComp
  intro B_Z M_sph R_sph Γ_w
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  let arcChoice : Fin R_cyl.cells.length → Bool := fun _ => false
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  have hΓe_cyc := T.fullTrace_isCycle hR_cyl hGe hAve
  have hΓw_cyc := T.fullTrace_isCycle hR_cyl hGw hAvw
  let Γ_e' := T.map.toMap.alignCycleToSide Γ_e T.centerFlag
  have hΓe'_side := T.map.toMap.alignCycleToSide_on_side T.valid.1 T.sphere hΓe_cyc T.centerFlag
  have hΓe'_sfs := T.map.toMap.alignCycleToSide_sameFaceSide_iff Γ_e T.centerFlag
  have hΓe'_len : Γ_e'.length = Γ_e.length := T.map.toMap.alignCycleToSide_length Γ_e T.centerFlag
  have hΓe'_lab : ∀ i (hi : i < Γ_e'.length), T.map.lab (Γ_e'[i]'hi) = T.map.lab (Γ_e[i]'(hΓe'_len ▸ hi)) :=
    fun i hi => T.map.alignCycleToSide_lab T.valid Γ_e T.centerFlag i hi
  have hMs_v : M_sph.IsValid := M_sph0.filterLabels_isValid hMs0_v _
  have hMs_χ : M_sph.eulerChar = 2 := hMs0_χ
  have hΓw_keep : ∀ c ∈ Γ_w, T.map.toMap.SameFaceSide Γ_e' T.centerFlag c :=
    fun c hc => (hΓe'_sfs _ _).mpr (hCw_in_e c hc).symm
  let Γ_work_sph : List (Fin M_sph.F) := Γ_w.pmap (fun c hc => e₁ ⟨c, Or.inl hc⟩) hΓw_keep
  have hΓws_len : Γ_work_sph.length = Γ_w.length := List.length_pmap
  have hΓws_get : ∀ i (hi : i < Γ_w.length),
      Γ_work_sph[i]'(hΓws_len ▸ hi) = e₁ ⟨Γ_w[i]'hi, Or.inl (hΓw_keep _ (List.getElem_mem hi))⟩ := by
    intro i hi
    exact @List.getElem_pmap _ _ _ (fun c hc => e₁ ⟨c, Or.inl hc⟩) Γ_w hΓw_keep i (hΓws_len ▸ hi)
  have hΓws_cyc : M_sph.toMap.IsCycle Γ_work_sph := by
    refine ⟨by rw [hΓws_len]; exact hΓw_cyc.1, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < Γ_w.length := hΓws_len ▸ i.2
      have hj : j.1 < Γ_w.length := hΓws_len ▸ j.2
      have hsv' : M_sph0.SameVertex (Γ_work_sph[i.1]'i.2) (Γ_work_sph[j.1]'j.2) := hsv
      rw [hΓws_get i.1 hi, hΓws_get j.1 hj, hMs0_sv] at hsv'
      exact hΓw_cyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsv'
    · intro i j hij hse
      have hi : i.1 < Γ_w.length := hΓws_len ▸ i.2
      have hj : j.1 < Γ_w.length := hΓws_len ▸ j.2
      have hse' : M_sph0.SameEdge (Γ_work_sph[i.1]'i.2) (Γ_work_sph[j.1]'j.2) := hse
      rw [hΓws_get i.1 hi, hΓws_get j.1 hj, hMs0_se] at hse'
      exact hΓw_cyc.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hse'
    · intro i
      have hi : i.1 < Γ_w.length := hΓws_len ▸ i.2
      have hin : (i.1 + 1) % Γ_w.length < Γ_w.length := Nat.mod_lt _ (by wr_omega)
      have ht0_eq : M_sph0.t0 (e₁ ⟨Γ_w[i.1]'hi, Or.inl (hΓw_keep _ (List.getElem_mem hi))⟩) =
          e₁ ⟨T.map.t0 (Γ_w[i.1]'hi), by
            have := hMs0_t0 ⟨Γ_w[i.1]'hi, Or.inl (hΓw_keep _ (List.getElem_mem hi))⟩
            rw [← this]; exact (e₁.symm _).2⟩ := by
        apply e₁.symm.injective; rw [e₁.symm_apply_apply]; exact Subtype.ext (hMs0_t0 _)
      have hnext : Γ_work_sph[(i.1 + 1) % Γ_work_sph.length]'(Nat.mod_lt _ (by wr_omega)) =
          Γ_work_sph[(i.1 + 1) % Γ_w.length]'(hΓws_len ▸ hin) := by
        congr 1; exact congrArg ((i.1 + 1) % ·) hΓws_len
      change M_sph0.SameVertex (M_sph0.t0 (Γ_work_sph[i.1]'i.2))
        (Γ_work_sph[(i.1 + 1) % Γ_work_sph.length]'(Nat.mod_lt _ (by wr_omega)))
      rw [hnext, hΓws_get i.1 hi, ht0_eq, hΓws_get ((i.1 + 1) % Γ_w.length) hin, hMs0_sv]
      exact hΓw_cyc.2.2.2 ⟨i.1, hi⟩
  have hΓws_lab_eq : ∀ i (hi : i < Γ_w.length),
      M_sph.lab (Γ_work_sph[i]'(hΓws_len ▸ hi)) = T.map.lab (Γ_w[i]'hi) := by
    intro i hi
    obtain ⟨v, hv⟩ := hlab_w _ (List.getElem_mem hi)
    have hvc : v ∈ B_Z.compassVerts := by
      have hvC : v ∈ C_work.verts := T.trackNodes_fullTrace_subset hR_cyl hGw hAvw ⟨Γ_w[i]'hi, List.getElem_mem hi, hv⟩
      rw [hCw_v] at hvC
      exact B_Z.verts_subset_compassVerts (B_Z.layerCycle_verts_subset hodd (by wr_omega : 2 * (σ + 5) + 2 < h) hvC)
    rw [hΓws_get i hi, hv]
    exact M_sph0.filterLabels_lab_of_pred ((hMs0_lab _).trans hv) hvc
  have hΓws_lab_ex : ∀ c ∈ Γ_work_sph, ∃ v, M_sph.lab c = some v := by
    intro c hc
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hi' : i < Γ_w.length := hΓws_len ▸ hi
    rw [hΓws_lab_eq i hi']; exact hlab_w _ (List.getElem_mem hi')
  have hΩw_eq_T : Γ_work_sph.filterMap M_sph.lab = Γ_w.filterMap T.map.lab := by
    apply List.ext_getElem
    · rw [filterMap_lab_length _ hΓws_lab_ex, filterMap_lab_length _ hlab_w, hΓws_len]
    · intro i h1 h2
      have hi : i < Γ_w.length := by rw [filterMap_lab_length _ hlab_w] at h2; exact h2
      have hA := filterMap_lab_getElem Γ_work_sph hΓws_lab_ex i (hΓws_len ▸ hi)
      have hB := filterMap_lab_getElem Γ_w hlab_w i hi
      rw [hΓws_lab_eq i hi, hB] at hA
      exact Option.some.inj hA.symm
  let f_ext : Fin M_sph.F := e₁ ⟨T.centerFlag, Or.inl (.refl _)⟩
  have hCe_out_w := Wall.layer_on_outer_side_of_deeper hσ B_Z hR_cyl hCyl T (by wr_omega : 1 ≤ 2)
    (by wr_omega : 2 < σ + 5) (by wr_omega) hCe_v hCe_c hCw_v hGw hAvw
  have hΓe'_out_w : ∀ c ∈ Γ_e', T.onOuterSide Γ_w c ∧ ¬ T.map.toMap.OnCycle Γ_w c ∧
      T.onOuterSide Γ_w (T.map.t2 c) ∧ T.onOuterSide Γ_w (T.map.t0 (T.map.t2 c)) := by
    intro c hc
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hi' : i < Γ_e.length := hΓe'_len ▸ hi
    obtain ⟨v, hv⟩ := hlab_e _ (List.getElem_mem hi')
    have hvC : v ∈ C_e.verts := T.trackNodes_fullTrace_subset hR_cyl hGe hAve ⟨Γ_e[i]'hi', List.getElem_mem hi', hv⟩
    have hlab_c : T.map.lab (Γ_e'[i]'hi) = some v := (hΓe'_lab i hi).trans hv
    have hc_out : T.onOuterSide Γ_w (Γ_e'[i]'hi) := (hCe_out_w v hvC).2.1 _ hlab_c
    have hnot_on : ¬ T.map.toMap.OnCycle Γ_w (Γ_e'[i]'hi) :=
      not_onCycle_of_lab_not_trackNode T hΓw_cyc (hCe_out_w v hvC).1 hlab_c
    have hstep1 : T.map.toMap.SameFaceSide Γ_w (Γ_e'[i]'hi) (T.map.t2 (Γ_e'[i]'hi)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
    have ht2_out : T.onOuterSide Γ_w (T.map.t2 (Γ_e'[i]'hi)) := Relation.EqvGen.trans _ _ _ hstep1.symm hc_out
    have hstep2 : T.map.toMap.SameFaceSide Γ_w (T.map.t2 (Γ_e'[i]'hi)) (T.map.t0 (T.map.t2 (Γ_e'[i]'hi))) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have ht02_out : T.onOuterSide Γ_w (T.map.t0 (T.map.t2 (Γ_e'[i]'hi))) := Relation.EqvGen.trans _ _ _ hstep2.symm ht2_out
    exact ⟨hc_out, hnot_on, ht2_out, ht02_out⟩
  have hon_Γe_out_w : ∀ x : Fin T.map.F, T.map.toMap.OnCycle Γ_e x → T.onOuterSide Γ_w x := by
    rintro x ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
    have hkc_out := hΓe'_out_w (Γ_e'[k]'(hΓe'_len.symm ▸ hk)) (List.getElem_mem _)
    have hse' : T.map.SameEdge x (Γ_e'[k]'(hΓe'_len.symm ▸ hk)) :=
      hse.symm.trans (T.map.toMap.alignCycleToSide_sameEdge Γ_e T.centerFlag k (hΓe'_len.symm ▸ hk)).symm
    rcases map_sameEdge_four_cases T.valid.1 hse' with rfl | rfl | rfl | rfl
    · exact hkc_out.1
    · have hs : T.map.toMap.SameFaceSide Γ_w (Γ_e'[k]'(hΓe'_len.symm ▸ hk)) (T.map.t0 (Γ_e'[k]'(hΓe'_len.symm ▸ hk))) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ hs.symm hkc_out.1
    · exact hkc_out.2.2.1
    · exact hkc_out.2.2.2
  have hfe_mem_out : ∀ z : Fin M_sph.F, M_sph.SameFace f_e z → T.onOuterSide Γ_w (e₁.symm z).1 := by
    intro z hsf
    obtain ⟨n, hn, hz_eq⟩ := sameFace_eq_faceStep_or_t0 hMs0_v.1 f_e z hsf
    rw [hMs0_felen] at hn
    rcases hz_eq with rfl | rfl
    · rw [(hMs0_festep ⟨n, hn⟩).1]; exact (hΓe'_out_w _ (List.getElem_mem hn)).2.2.1
    · have h2 := hMs0_t0 (e₁.symm (M_sph0.faceStep^[n] f_e))
      rw [e₁.apply_symm_apply, (hMs0_festep ⟨n, hn⟩).1] at h2
      rw [h2]; exact (hΓe'_out_w _ (List.getElem_mem hn)).2.2.2
  have hP_inv : ∀ a b : Fin M_sph.F, M_sph.toMap.SameFaceSide Γ_work_sph a b →
      (T.onOuterSide Γ_w (e₁.symm a).1 ↔ T.onOuterSide Γ_w (e₁.symm b).1) := by
    have hstep : ∀ a b : Fin M_sph.F,
        (M_sph.fStep a b ∨ (b = M_sph.t2 a ∧ ¬ M_sph.toMap.OnCycle Γ_work_sph a)) →
        (T.onOuterSide Γ_w (e₁.symm a).1 ↔ T.onOuterSide Γ_w (e₁.symm b).1) := by
      intro a b hab
      rcases hab with (rfl | rfl) | ⟨rfl, hnot_on⟩
      · have ht0 : (e₁.symm (M_sph.t0 a)).1 = T.map.t0 (e₁.symm a).1 := by
          have h := hMs0_t0 (e₁.symm a)
          rw [show e₁ (e₁.symm a) = a from e₁.apply_symm_apply a] at h; exact h
        rw [ht0]
        have hs : T.map.toMap.SameFaceSide Γ_w (e₁.symm a).1 (T.map.t0 (e₁.symm a).1) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        exact ⟨fun h => Relation.EqvGen.trans _ _ _ hs.symm h, fun h => Relation.EqvGen.trans _ _ _ hs h⟩
      · by_cases hfa : M_sph.SameFace f_e a
        · exact ⟨fun _ => hfe_mem_out _ (hfa.trans (M_sph.sameFace_t1 a)), fun _ => hfe_mem_out a hfa⟩
        · have ha_side : T.map.toMap.SameFaceSide Γ_e' T.centerFlag (e₁.symm a).1 := by
            by_contra hnot_s1
            have h2 : T.map.toMap.SameFaceSide Γ_e' T.centerFlag (T.map.t2 (e₁.symm a).1) :=
              (e₁.symm a).2.resolve_left hnot_s1
            have hon : T.map.toMap.OnCycle Γ_e' (e₁.symm a).1 := by
              by_contra hno
              exact hnot_s1 (Relation.EqvGen.trans _ _ _ h2
                (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))))
            rcases hon with ⟨c, hc, hse⟩
            rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
            rcases map_sameEdge_four_cases T.valid.1 hse.symm with h | h | h | h
            · exact hnot_s1 (h.symm ▸ hΓe'_side _ (List.getElem_mem hk))
            · exact hnot_s1 (h.symm ▸ Relation.EqvGen.trans _ _ _ (hΓe'_side _ (List.getElem_mem hk))
                (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
            · have ha_eq : a = M_sph0.faceStep^[k] f_e := by
                apply e₁.symm.injective; exact Subtype.ext (h.trans (hMs0_festep ⟨k, hk⟩).1.symm)
              exact hfa (ha_eq ▸ M_sph0.sameFace_faceStep_iterate f_e k)
            · have ha_eq : a = M_sph0.t0 (M_sph0.faceStep^[k] f_e) := by
                apply e₁.symm.injective
                have ht0 := hMs0_t0 (e₁.symm (M_sph0.faceStep^[k] f_e))
                rw [e₁.apply_symm_apply, (hMs0_festep ⟨k, hk⟩).1] at ht0
                exact Subtype.ext (h.trans ht0.symm)
              exact hfa (ha_eq ▸ (M_sph0.sameFace_faceStep_iterate f_e k).trans (M_sph0.sameFace_t0 _))
          have hsfT : T.map.SameFace (e₁.symm a).1 (e₁.symm (M_sph.t1 a)).1 := by
            have hu := (hMs0_unt _ ha_side).choose_spec.2.2.2.1 (e₁.symm (M_sph.t1 a))
            have hsub : (⟨(e₁.symm a).1, (hMs0_unt _ ha_side).choose⟩ : _) = e₁.symm a := Subtype.ext rfl
            have h1 : e₁ ⟨(e₁.symm a).1, (hMs0_unt _ ha_side).choose⟩ = a := by
              rw [hsub]; exact e₁.apply_symm_apply a
            have h2 : e₁ (e₁.symm (M_sph.t1 a)) = M_sph.t1 a := e₁.apply_symm_apply _
            rw [h1, h2] at hu
            exact hu.mp (M_sph0.sameFace_t1 a)
          have hs : T.map.toMap.SameFaceSide Γ_w (e₁.symm a).1 (e₁.symm (M_sph.t1 a)).1 :=
            (Map.sameFace_iff_eqvGen.mp hsfT).mono fun _ _ h => Or.inl h
          exact ⟨fun h => Relation.EqvGen.trans _ _ _ hs.symm h, fun h => Relation.EqvGen.trans _ _ _ hs h⟩
      · have ht2 : (e₁.symm (M_sph.t2 a)).1 = T.map.t2 (e₁.symm a).1 := by
          have h := hMs0_t2 (e₁.symm a)
          rw [show e₁ (e₁.symm a) = a from e₁.apply_symm_apply a] at h; exact h
        have hnot_onT : ¬ T.map.toMap.OnCycle Γ_w (e₁.symm a).1 := by
          rintro ⟨c, hc, hse⟩
          rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
          apply hnot_on
          refine ⟨Γ_work_sph[k]'(hΓws_len ▸ hk), List.getElem_mem _, ?_⟩
          have hse' : M_sph0.SameEdge (Γ_work_sph[k]'(hΓws_len ▸ hk)) a := by
            rw [hΓws_get k hk, ← e₁.apply_symm_apply a, hMs0_se]; exact hse
          exact hse'
        rw [ht2]
        have hs : T.map.toMap.SameFaceSide Γ_w (e₁.symm a).1 (T.map.t2 (e₁.symm a).1) :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onT⟩)
        exact ⟨fun h => Relation.EqvGen.trans _ _ _ hs.symm h, fun h => Relation.EqvGen.trans _ _ _ hs h⟩
    intro a b hab
    exact (eqvGen_cls_eq (fun z => T.onOuterSide Γ_w (e₁.symm z).1)
      (fun x y hxy => propext (hstep x y hxy)) hab).to_iff
  have hP_fe : T.onOuterSide Γ_w (e₁.symm f_e).1 := hfe_mem_out f_e (M_sph.sameFace_refl f_e)
  have hf_sep : ¬ M_sph.toMap.SameFaceSide Γ_work_sph f_e f_ext := by
    intro hsf
    have h1 := (hP_inv f_e f_ext hsf).mp hP_fe
    simp only [f_ext, e₁.symm_apply_apply] at h1
    exact hsep_w h1
  have hcell_side_iff : ∀ i (hi : T.onDiskSide Γ_e (T.shrunkFace arcChoice i)),
      (M_sph.toMap.SameFaceSide Γ_work_sph f_e (cellFace₁ i) ↔ T.onOuterSide Γ_w (T.shrunkFace arcChoice i)) ∧
      (M_sph.toMap.SameFaceSide Γ_work_sph f_ext (cellFace₁ i) ↔ T.onDiskSide Γ_w (T.shrunkFace arcChoice i)) := by
    intro i hi
    have hinv_i := hP_inv f_e (cellFace₁ i)
    have hval_i : (e₁.symm (cellFace₁ i)).1 = T.shrunkFace arcChoice i := hcellFace₁_val i hi
    constructor
    · constructor
      · intro h; have := (hinv_i h).mp hP_fe; rwa [hval_i] at this
      · intro h
        rcases sameFaceSide_dichotomy hMs_v.1 hMs_χ hΓws_cyc hf_sep (cellFace₁ i) with hfe | hfex
        · exact hfe
        · have h1 := (hP_inv f_ext (cellFace₁ i) hfex).mpr (by rwa [hval_i])
          simp only [f_ext, e₁.symm_apply_apply] at h1
          exact (hsep_w h1).elim
    · constructor
      · intro h
        rcases sameFaceSide_dichotomy T.valid.1 T.sphere hΓw_cyc hsep_w (T.shrunkFace arcChoice i) with hd | ho
        · exact hd.symm
        · have h1 := (hP_inv f_ext (cellFace₁ i) h).mpr (by rw [hval_i]; exact ho.symm)
          simp only [f_ext, e₁.symm_apply_apply] at h1
          exact (hsep_w h1).elim
      · intro h
        rcases sameFaceSide_dichotomy hMs_v.1 hMs_χ hΓws_cyc hf_sep (cellFace₁ i) with hfe | hfex
        · have h1 := (hinv_i hfe).mp hP_fe
          rw [hval_i] at h1
          exact (hsep_w (Relation.EqvGen.trans _ _ _ h.symm h1)).elim
        · exact hfex
  have hext_ord : ∀ c ∈ R_sph.cells, ∀ hc : c.face < M_sph.F,
      M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary := by
    intro c hc hcf hsf
    simp only [R_sph, List.mem_cons, List.mem_map] at hc
    rcases hc with hceq | ⟨i, hi_mem, rfl⟩
    · have hfe_v : c.face = f_e.1 := by rw [hceq]; exact hce_face
      have hfe_eq : (⟨c.face, hcf⟩ : Fin M_sph.F) = f_e := Fin.ext hfe_v
      rw [hfe_eq] at hsf; exact (hf_sep hsf.symm).elim
    · unfold Cell.IsOrdinary; rw [hmkSph_ports i]; exact (hcellPorts₁_spec i ((hmem_keptSphIdxs i).mp hi_mem)).2.1
  have hext_cell_of : ∀ i : Fin R_cyl.cells.length,
      T.onDiskSide Γ_w (T.shrunkFace arcChoice i) →
      ∃ c ∈ R_sph.cells, ∃ hc : c.face < M_sph.F,
        M_sph.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧ c.IsOrdinary ∧
        (∀ v ∈ R_cyl.cells[i].ports, v ∈ B_Z.compassVerts → v ∈ c.ports) := by
    intro i hi_w
    have hi_e : T.onDiskSide Γ_e (T.shrunkFace arcChoice i) := by
      have hinv : ∀ p q, (T.map.fStep p q ∨ (q = T.map.t2 p ∧ ¬ T.map.toMap.OnCycle Γ_w p)) →
          ((T.onDiskSide Γ_w p ∧ T.onDiskSide Γ_e p) ↔ (T.onDiskSide Γ_w q ∧ T.onDiskSide Γ_e q)) := by
        intro p q hpq
        have hsw : T.map.toMap.SameFaceSide Γ_w p q := Relation.EqvGen.rel _ _ hpq
        constructor <;> rintro ⟨hpw, hpe⟩
        · refine ⟨Relation.EqvGen.trans _ _ _ hsw.symm hpw, ?_⟩
          rcases hpq with (rfl | rfl) | ⟨rfl, _⟩
          · have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t0 p) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
            exact Relation.EqvGen.trans _ _ _ hs.symm hpe
          · have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t1 p) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
            exact Relation.EqvGen.trans _ _ _ hs.symm hpe
          · have hne : ¬ T.map.toMap.OnCycle Γ_e p := fun hon =>
              hsep_w (Relation.EqvGen.trans _ _ _ hpw.symm (hon_Γe_out_w p hon))
            have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t2 p) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hne⟩)
            exact Relation.EqvGen.trans _ _ _ hs.symm hpe
        · refine ⟨Relation.EqvGen.trans _ _ _ hsw hpw, ?_⟩
          rcases hpq with (rfl | rfl) | ⟨rfl, _⟩
          · have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t0 p) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
            exact Relation.EqvGen.trans _ _ _ hs hpe
          · have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t1 p) := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
            exact Relation.EqvGen.trans _ _ _ hs hpe
          · have hne : ¬ T.map.toMap.OnCycle Γ_e p := fun hon =>
              hsep_w (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hsw hpw).symm (hon_Γe_out_w p hon))
            have hs : T.map.toMap.SameFaceSide Γ_e p (T.map.t2 p) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hne⟩)
            exact Relation.EqvGen.trans _ _ _ hs hpe
      have heq := (eqvGen_cls_eq (fun z => T.onDiskSide Γ_w z ∧ T.onDiskSide Γ_e z)
        (fun p q hpq => propext (hinv p q hpq)) hi_w).to_iff
      exact (heq.mpr ⟨.refl _, .refl _⟩).2
    refine ⟨mkSphCell i, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (hmem_keptSphIdxs i).mpr hi_e, rfl⟩),
      (hmkSph_face i).symm ▸ (cellFace₁ i).2, ?_,
      by unfold Cell.IsOrdinary; rw [hmkSph_ports i]; exact (hcellPorts₁_spec i hi_e).2.1,
      fun v hvp hvc => by rw [hmkSph_ports i]; exact ((hcellPorts₁_spec i hi_e).2.2.1 v).mpr ⟨hvp, hvc⟩⟩
    have hf : (⟨(mkSphCell i).face, (hmkSph_face i).symm ▸ (cellFace₁ i).2⟩ : Fin M_sph.F) = cellFace₁ i :=
      Fin.ext (hmkSph_face i)
    rw [hf]; exact (hcell_side_iff i hi_e).2.mpr hi_w
  exact ⟨Γ_work_sph, f_ext, hΓws_cyc, hΓws_lab_ex, hΩw_eq_T, hf_sep, hcell_side_iff, hext_ord, hext_cell_of,
    ⟨hΓws_len, fun i hi => by rw [hΓws_get i hi, e₁.symm_apply_apply]⟩, by simp [f_ext]⟩

public lemma prove_work_isRendition {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    (Γ_e Γ_w : List (Fin T.map.F))
    (S : SphereStepData Z B hdisjZ T Γ_e Γ_w)
    (hcomp_off : ∀ v ∈ (B.toDeleteVerts hdisjZ).compassVerts, v ∈ Finset.range G.n \ Z)
    (M_work0 : NodeMap) (hMw0_v : M_work0.IsValid) (hMw0_χ : M_work0.eulerChar = 2)
    (f_work : Fin M_work0.F) (hΩw_app0 : M_work0.AppearsAround f_work S.Ω_work)
    (hMw0_node_sph : ∀ v, M_work0.IsNode v → S.M_sph.IsNode v)
    (annCell : Fin R_cyl.cells.length → Prop)
    (hannCell_fst : ∀ i, annCell i → T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i))
    (annIdxs : List (Fin R_cyl.cells.length)) (hannIdxs_nd : annIdxs.Nodup)
    (hmem_annIdxs : ∀ i, i ∈ annIdxs ↔ annCell i)
    (f_e_work : Fin M_work0.F) (hfe_work_ne_fw : ¬ M_work0.SameFace f_e_work f_work)
    (hfe_work_app : M_work0.AppearsAround f_e_work S.Ω_e)
    (cellFace₂ : Fin R_cyl.cells.length → Fin M_work0.F)
    (hcellFace₂_app : ∀ i, annCell i → M_work0.AppearsAround (cellFace₂ i) (S.cellPorts₁ i))
    (hcellFace₂_ne_fw : ∀ i, annCell i → ¬ M_work0.SameFace (cellFace₂ i) f_work)
    (hcellFace₂_ne_fe : ∀ i, annCell i → ¬ M_work0.SameFace (cellFace₂ i) f_e_work)
    (hcellFace₂_disj : ∀ ia ib, annCell ia → annCell ib → ia ≠ ib →
      ¬ M_work0.SameFace (cellFace₂ ia) (cellFace₂ ib))
    (vs_work : List ℕ) (hvs_nd : vs_work.Nodup)
    (hmem_vs : ∀ v, v ∈ vs_work ↔
      v ∈ Finset.range G.n \ Z ∧ (M_work0.IsNode v ∨ v ∈ S.c_e.verts ∨ ∃ i ∈ annIdxs, v ∈ (S.mkSphCell i).verts))
    (hMw0_node_vs : ∀ v, M_work0.IsNode v → v ∈ vs_work)
    (hce_v_vs : ∀ v ∈ S.c_e.verts, v ∈ vs_work)
    (hann_v_vs : ∀ i, annCell i → ∀ v ∈ (S.mkSphCell i).verts, v ∈ vs_work)
    (edges_work : List (Fin G.m))
    (hmem_ew : ∀ e : Fin G.m, e ∈ edges_work ↔ e.1 ∈ S.c_e.edges ∨ ∃ i ∈ annIdxs, e.1 ∈ (S.mkSphCell i).edges) :
    let relabel : ℕ → ℕ := fun v => vs_work.idxOf v
    let S_work : Society :=
      { graph := { n := vs_work.length, edges := edges_work.map fun e => (relabel (G.edge e).1, relabel (G.edge e).2) }
        sites := S.Ω_work.map relabel }
    let mkWorkCenter : Cell :=
      { ports := S.Ω_e.map relabel
        verts := S.c_e.verts.map relabel
        edges := ((List.finRange edges_work.length).filter fun k =>
          decide ((edges_work[k]).1 ∈ S.c_e.edges)).map Fin.val
        face := f_e_work.1 }
    let mkWorkCell (i : Fin R_cyl.cells.length) : Cell :=
      { ports := (S.cellPorts₁ i).map relabel
        verts := (S.mkSphCell i).verts.map relabel
        edges := ((List.finRange edges_work.length).filter fun k =>
          decide ((edges_work[k]).1 ∈ (S.mkSphCell i).edges)).map Fin.val
        face := (cellFace₂ i).1 }
    let R_work : Rendition :=
      { map := M_work0.relabelNodes relabel
        outer := f_work.1
        cells := mkWorkCenter :: annIdxs.map mkWorkCell
        center := 0 }
    R_work.IsRendition S_work := by
  classical
  intro relabel S_work mkWorkCenter mkWorkCell R_work
  have hrel_lt : ∀ {v}, v ∈ vs_work → relabel v < vs_work.length := fun hv => List.idxOf_lt_length_iff.mpr hv
  have hrel_inj : ∀ {u v}, u ∈ vs_work → v ∈ vs_work → relabel u = relabel v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (hrel_lt hu)
    have h2 := List.getElem_idxOf (hrel_lt hv)
    rw [← h1, ← h2]; congr 1
  have hR_sph_cells : S.R_sph.cells = S.c_e :: S.keptSphIdxs.map S.mkSphCell := congrArg SurfaceRendition.cells S.hR_sph_eq
  have hR_sph_map : S.R_sph.map = S.M_sph := congrArg SurfaceRendition.map S.hR_sph_eq
  have hSw_m : S_work.graph.m = edges_work.length := List.length_map _
  have hvalid : R_work.map.IsValid :=
    M_work0.relabelNodes_isValid hMw0_v fun u v hu hv heq =>
      hrel_inj (hMw0_node_vs u hu) (hMw0_node_vs v hv) heq
  refine ⟨hvalid, hMw0_χ, ?_, ⟨f_work.2, M_work0.relabelNodes_appearsAround hΩw_app0 relabel⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (M_work0.relabelNodes_isNode_iff relabel v).mp hv
    exact hrel_lt (hMw0_node_vs u hu)
  · intro c hc
    simp only [R_work, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, hi_mem, rfl⟩
    · refine ⟨S.hΩe_nd.map_on fun a ha b hb heq =>
          hrel_inj (hce_v_vs a ((S.hce_verts_iff a).mpr ⟨hcomp_off a (S.hΩe_comp a ha), Or.inl ha⟩))
            (hce_v_vs b ((S.hce_verts_iff b).mpr ⟨hcomp_off b (S.hΩe_comp b hb), Or.inl hb⟩)) heq,
        fun v hv => by
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact List.mem_map.mpr ⟨u, (S.hce_verts_iff u).mpr ⟨hcomp_off u (S.hΩe_comp u hu), Or.inl hu⟩, rfl⟩,
        fun v hv => by
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact hrel_lt (hce_v_vs u hu),
        f_e_work.2, M_work0.relabelNodes_appearsAround hfe_work_app relabel⟩
    · have hi := (hmem_annIdxs i).mp hi_mem
      obtain ⟨hnd, _, hpm, _⟩ := S.hcellPorts₁_spec i (hannCell_fst i hi)
      have hpsub : ∀ u ∈ S.cellPorts₁ i, u ∈ (S.mkSphCell i).verts := fun u hu => by
        obtain ⟨h1, h2⟩ := (hpm u).mp hu
        rw [S.hmkSph_verts i]
        exact List.mem_filter.mpr ⟨(hR_cyl.cell_props (List.getElem_mem i.2)).2.1 u h1, decide_eq_true h2⟩
      refine ⟨hnd.map_on fun a ha b hb heq =>
          hrel_inj (hann_v_vs i hi a (hpsub a ha)) (hann_v_vs i hi b (hpsub b hb)) heq,
        fun v hv => by
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact List.mem_map.mpr ⟨u, hpsub u hu, rfl⟩,
        fun v hv => by
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact hrel_lt (hann_v_vs i hi u hu),
        (cellFace₂ i).2, M_work0.relabelNodes_appearsAround (hcellFace₂_app i hi) relabel⟩
  · intro c hc hcf hof hsf
    simp only [R_work, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, hi_mem, rfl⟩
    · exact hfe_work_ne_fw hsf
    · exact hcellFace₂_ne_fw i ((hmem_annIdxs i).mp hi_mem) hsf
  · exact cell_faces_disjoint_cons_map mkWorkCenter annIdxs mkWorkCell f_e_work cellFace₂
      hannIdxs_nd rfl (fun _ => rfl)
      (fun x hx => hcellFace₂_ne_fe x ((hmem_annIdxs x).mp hx))
      (fun x hx y hy hxy => hcellFace₂_disj x y ((hmem_annIdxs x).mp hx) ((hmem_annIdxs y).mp hy) hxy)
  · intro c hc j hj
    simp only [R_work, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, hi_mem, rfl⟩
    · simp only [mkWorkCenter, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      rcases hj with ⟨k, hk_in, rfl⟩
      have hkm : k.1 < S_work.graph.m := hSw_m.symm ▸ k.2
      obtain ⟨_, h1v, h2v⟩ := S.hR_sph.2.2.2.2.1 S.c_e (by rw [hR_sph_cells]; exact List.mem_cons_self ..) _ hk_in
      refine ⟨hkm, ?_, ?_⟩
      · simp only [S_work, Graph.edge, List.getElem_map, mkWorkCenter, List.mem_map]
        exact ⟨(G.edge edges_work[k]).1, h1v, rfl⟩
      · simp only [S_work, Graph.edge, List.getElem_map, mkWorkCenter, List.mem_map]
        exact ⟨(G.edge edges_work[k]).2, h2v, rfl⟩
    · simp only [mkWorkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      rcases hj with ⟨k, hk_in, rfl⟩
      have hkm : k.1 < S_work.graph.m := hSw_m.symm ▸ k.2
      have hi := (hmem_annIdxs i).mp hi_mem
      obtain ⟨_, h1v, h2v⟩ := S.hR_sph.2.2.2.2.1 (S.mkSphCell i)
        (by rw [hR_sph_cells]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (S.hmem_keptSphIdxs i).mpr (hannCell_fst i hi), rfl⟩)) _ hk_in
      refine ⟨hkm, ?_, ?_⟩
      · simp only [S_work, Graph.edge, List.getElem_map, mkWorkCell, List.mem_map]
        exact ⟨(G.edge edges_work[k]).1, h1v, rfl⟩
      · simp only [S_work, Graph.edge, List.getElem_map, mkWorkCell, List.mem_map]
        exact ⟨(G.edge edges_work[k]).2, h2v, rfl⟩
  · intro j hj
    have hj' : j < edges_work.length := hSw_m ▸ hj
    let eG := edges_work[j]'hj'
    have hlen : R_work.cells.length = annIdxs.length + 1 := by simp [R_work]
    rcases (hmem_ew eG).mp (List.getElem_mem hj') with hce | ⟨i, hi_mem, he_i⟩
    · refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
      · simp only [R_work, Fin.getElem_fin, List.getElem_cons_zero, mkWorkCenter, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨⟨j, hj'⟩, hce, rfl⟩
      · intro a' ha'
        cases ha0 : a'.1 with
        | zero => exact Fin.ext ha0
        | succ k' =>
          have hk' : k' < annIdxs.length := by wr_omega
          have ha'' : j ∈ (mkWorkCell (annIdxs[k']'hk')).edges := by simpa [R_work, ha0] using ha'
          simp only [mkWorkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha''
          rcases ha'' with ⟨k2, hk2_in, hk2_eq⟩
          have hk2f : k2 = ⟨j, hj'⟩ := Fin.ext hk2_eq; subst hk2f
          have hi_sph : annIdxs[k']'hk' ∈ S.keptSphIdxs :=
            (S.hmem_keptSphIdxs _).mpr (hannCell_fst _ ((hmem_annIdxs _).mp (List.getElem_mem hk')))
          exact (((S.hce_edges_iff eG.1).mp hce).2.2.2 _ hi_sph hk2_in).elim
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi_mem
      refine ⟨⟨k + 1, by wr_omega⟩, ?_, ?_⟩
      · simp only [R_work, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_map, hkeq, mkWorkCell,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨⟨j, hj'⟩, he_i, rfl⟩
      · intro a' ha'
        cases ha0 : a'.1 with
        | zero =>
          have h0 : j ∈ mkWorkCenter.edges := by simpa [R_work, ha0] using ha'
          simp only [mkWorkCenter, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h0
          rcases h0 with ⟨k2, hk2_in, hk2_eq⟩
          have hk2f : k2 = ⟨j, hj'⟩ := Fin.ext hk2_eq; subst hk2f
          exact (((S.hce_edges_iff eG.1).mp hk2_in).2.2.2 i ((S.hmem_keptSphIdxs i).mpr (hannCell_fst i ((hmem_annIdxs i).mp hi_mem))) he_i).elim
        | succ k' =>
          have hk' : k' < annIdxs.length := by wr_omega
          have ha'' : j ∈ (mkWorkCell (annIdxs[k']'hk')).edges := by simpa [R_work, ha0] using ha'
          simp only [mkWorkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha''
          rcases ha'' with ⟨k2, hk2_in, hk2_eq⟩
          have hk2f : k2 = ⟨j, hj'⟩ := Fin.ext hk2_eq; subst hk2f
          obtain ⟨j1, hj1_in, hj1_eq⟩ := (S.hmkSph_edge_iff i eG.1).mp he_i
          obtain ⟨j2, hj2_in, hj2_eq⟩ := (S.hmkSph_edge_iff (annIdxs[k']'hk') eG.1).mp hk2_in
          have hj12 : j1 = j2 := S.hedgeToG_inj (Fin.ext (hj1_eq.trans hj2_eq.symm))
          subst hj12
          have hi_eq : annIdxs[k']'hk' = annIdxs[k]'hk := by
            rw [hkeq]
            exact (Rendition.cellOfEdge_unique hR_cyl j1.2 hj2_in).trans
              (Rendition.cellOfEdge_unique hR_cyl j1.2 hj1_in).symm
          exact Fin.ext (by rw [ha0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hannIdxs_nd).mp hi_eq))
  · intro v hv
    let u := vs_work[v]'hv
    have hru : relabel u = v := List.Nodup.idxOf_getElem hvs_nd v hv
    rcases ((hmem_vs u).mp (List.getElem_mem hv)).2 with hnd | hce | ⟨i, hi_mem, hui⟩
    · exact Or.inl ((M_work0.relabelNodes_isNode_iff relabel v).mpr ⟨u, hnd, hru⟩)
    · exact Or.inr ⟨mkWorkCenter, List.mem_cons_self .., List.mem_map.mpr ⟨u, hce, hru⟩⟩
    · exact Or.inr ⟨mkWorkCell i, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi_mem, rfl⟩),
        List.mem_map.mpr ⟨u, hui, hru⟩⟩
  · intro c hc v hv hnd
    obtain ⟨w, hw, hw_eq⟩ := (M_work0.relabelNodes_isNode_iff relabel v).mp hnd
    simp only [R_work, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, hi_mem, rfl⟩
    · rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      have huw : w = u := hrel_inj (hMw0_node_vs w hw) (hce_v_vs u hu) hw_eq
      rw [huw] at hw
      have hOm : u ∈ S.Ω_e := by
        have := S.hR_sph.2.2.2.2.2.2.2.1 S.c_e (by rw [hR_sph_cells]; exact List.mem_cons_self ..) u hu
          (by rw [hR_sph_map]; exact hMw0_node_sph u hw)
        rwa [S.hce_ports] at this
      exact List.mem_map.mpr ⟨u, hOm, rfl⟩
    · have hi := (hmem_annIdxs i).mp hi_mem
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      have huw : w = u := hrel_inj (hMw0_node_vs w hw) (hann_v_vs i hi u hu) hw_eq
      rw [huw] at hw
      have hp : u ∈ S.cellPorts₁ i := by
        have := S.hR_sph.2.2.2.2.2.2.2.1 (S.mkSphCell i)
          (by rw [hR_sph_cells]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (S.hmem_keptSphIdxs i).mpr (hannCell_fst i hi), rfl⟩))
          u hu (by rw [hR_sph_map]; exact hMw0_node_sph u hw)
        rwa [S.hmkSph_ports i] at this
      exact List.mem_map.mpr ⟨u, hp, rfl⟩
  · intro a b hab v hva hvb
    have hlen : R_work.cells.length = annIdxs.length + 1 := by simp [R_work]
    have hnode_of_ann : ∀ (i : Fin R_cyl.cells.length) (hi : annCell i) (u : ℕ),
        u ∈ (S.mkSphCell i).verts → S.M_sph.IsNode u → M_work0.IsNode u := by
      intro i hi u hu hns
      have hup : u ∈ S.cellPorts₁ i := by
        have := S.hR_sph.2.2.2.2.2.2.2.1 (S.mkSphCell i)
          (by rw [hR_sph_cells]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, (S.hmem_keptSphIdxs i).mpr (hannCell_fst i hi), rfl⟩))
          u hu (by rw [hR_sph_map]; exact hns)
        rwa [S.hmkSph_ports i] at this
      rcases hcellFace₂_app i hi with ⟨f0, _, idx, _, _, hstep⟩
      rcases List.mem_iff_getElem.mp hup with ⟨k, hk, rfl⟩
      exact ⟨M_work0.faceStep^[idx ⟨k, hk⟩] f0, hstep ⟨k, hk⟩⟩
    cases ha0 : a.1 with
    | zero =>
      cases hb0 : b.1 with
      | zero => exact (hab (Fin.ext (ha0.trans hb0.symm))).elim
      | succ kb =>
        have hkb : kb < annIdxs.length := by wr_omega
        have hva' : v ∈ mkWorkCenter.verts := by simpa [R_work, ha0] using hva
        have hvb' : v ∈ (mkWorkCell (annIdxs[kb]'hkb)).verts := by simpa [R_work, hb0] using hvb
        rcases List.mem_map.mp hva' with ⟨ua, hua, rfl⟩
        rcases List.mem_map.mp hvb' with ⟨ub, hub, hrel_eq⟩
        have huab : ub = ua := hrel_inj (hann_v_vs _ ((hmem_annIdxs _).mp (List.getElem_mem hkb)) ub hub)
          (hce_v_vs ua hua) hrel_eq
        rw [huab] at hub
        have hns : S.M_sph.IsNode ua := by
          rcases ((S.hce_verts_iff ua).mp hua).2 with hOm | hnot
          · exact S.hΩe_node ua hOm
          · exact (hnot (Or.inr ⟨annIdxs[kb]'hkb, (S.hmem_keptSphIdxs _).mpr (hannCell_fst _ ((hmem_annIdxs _).mp (List.getElem_mem hkb))), hub⟩)).elim
        exact (M_work0.relabelNodes_isNode_iff relabel _).mpr
          ⟨ua, hnode_of_ann _ ((hmem_annIdxs _).mp (List.getElem_mem hkb)) ua hub hns, rfl⟩
    | succ ka =>
      have hka : ka < annIdxs.length := by wr_omega
      cases hb0 : b.1 with
      | zero =>
        have hva' : v ∈ (mkWorkCell (annIdxs[ka]'hka)).verts := by simpa [R_work, ha0] using hva
        have hvb' : v ∈ mkWorkCenter.verts := by simpa [R_work, hb0] using hvb
        rcases List.mem_map.mp hva' with ⟨ua, hua, rfl⟩
        rcases List.mem_map.mp hvb' with ⟨ub, hub, hrel_eq⟩
        have huab : ub = ua := hrel_inj (hce_v_vs ub hub)
          (hann_v_vs _ ((hmem_annIdxs _).mp (List.getElem_mem hka)) ua hua) hrel_eq
        rw [huab] at hub
        have hns : S.M_sph.IsNode ua := by
          rcases ((S.hce_verts_iff ua).mp hub).2 with hOm | hnot
          · exact S.hΩe_node ua hOm
          · exact (hnot (Or.inr ⟨annIdxs[ka]'hka, (S.hmem_keptSphIdxs _).mpr (hannCell_fst _ ((hmem_annIdxs _).mp (List.getElem_mem hka))), hua⟩)).elim
        exact (M_work0.relabelNodes_isNode_iff relabel _).mpr
          ⟨ua, hnode_of_ann _ ((hmem_annIdxs _).mp (List.getElem_mem hka)) ua hua hns, rfl⟩
      | succ kb =>
        have hkb : kb < annIdxs.length := by wr_omega
        have hva' : v ∈ (mkWorkCell (annIdxs[ka]'hka)).verts := by simpa [R_work, ha0] using hva
        have hvb' : v ∈ (mkWorkCell (annIdxs[kb]'hkb)).verts := by simpa [R_work, hb0] using hvb
        rcases List.mem_map.mp hva' with ⟨ua, hua, rfl⟩
        rcases List.mem_map.mp hvb' with ⟨ub, hub, hrel_eq⟩
        have huab : ub = ua := hrel_inj (hann_v_vs _ ((hmem_annIdxs _).mp (List.getElem_mem hkb)) ub hub)
          (hann_v_vs _ ((hmem_annIdxs _).mp (List.getElem_mem hka)) ua hua) hrel_eq
        rw [huab] at hub
        have hne_i : annIdxs[ka]'hka ≠ annIdxs[kb]'hkb := fun h =>
          hab (Fin.ext (by rw [ha0, hb0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hannIdxs_nd).mp h)))
        have hua_f := hua; rw [S.hmkSph_verts _] at hua_f
        have hub_f := hub; rw [S.hmkSph_verts _] at hub_f
        have hvn : R_cyl.map.IsNode ua :=
          hR_cyl.shared_vert_is_node hne_i (List.mem_filter.mp hua_f).1 (List.mem_filter.mp hub_f).1
        have hvp : ua ∈ R_cyl.cells[annIdxs[ka]'hka].ports :=
          hR_cyl.node_in_cell_is_port (List.getElem_mem _) (List.mem_filter.mp hua_f).1 hvn
        have hns : S.M_sph.IsNode ua := S.hkept_port_node _ (hannCell_fst _ ((hmem_annIdxs _).mp (List.getElem_mem hka)))
          ua hvp (of_decide_eq_true (List.mem_filter.mp hua_f).2)
        exact (M_work0.relabelNodes_isNode_iff relabel _).mpr
          ⟨ua, hnode_of_ann _ ((hmem_annIdxs _).mp (List.getElem_mem hka)) ua hua hns, rfl⟩

/-! ## Section 6: Ordinary annulus shadow `(S_ann, R_ann, T_ann)` -/

/-- Bundles the vortex-free disk rendition `(S_ann, R_ann, T_ann)` obtained from a cylindrical
rendition `(S, R, T)` with `R.center = 0` by emptying cell `0`'s edges and terminals while keeping
the exact same map `T.map`, `outerFlag`, `centerFlag`, and `fullTrace` on every cycle avoiding cell
`0`. -/
structure OrdinaryAnnulusShadow (S : Society) (R : Rendition) (hR : R.IsRendition S)
    (hCyl : R.IsCylindrical) (h0 : R.center = 0) (T : TracedMap S R) where
  S_ann : Society
  R_ann : Rendition
  hR_ann : R_ann.IsRendition S_ann
  hCyl_ann : R_ann.IsCylindrical
  hOrd_ann : R_ann.IsOrdinary
  T_ann : TracedMap S_ann R_ann
  edgeLift : Fin S.graph.m → ℕ
  hSn : S_ann.graph.n = S.graph.n
  hSites : S_ann.sites = S.sites
  hRmap : R_ann.map = R.map
  hRcenter : R_ann.center = 0
  hTmap : T_ann.map = T.map
  hTouter : hTmap ▸ T_ann.outerFlag = T.outerFlag
  hTcenter : hTmap ▸ T_ann.centerFlag = T.centerFlag
  hedgeLift_spec : ∀ (j : Fin S.graph.m), j.1 ∉ (R.cells[0]'(by rw [← h0]; exact hCyl.1)).edges →
    ∃ hk : edgeLift j < S_ann.graph.m, S_ann.graph.edge ⟨edgeLift j, hk⟩ = S.graph.edge j
  hedgeLift_inj : ∀ (j₁ j₂ : Fin S.graph.m),
    j₁.1 ∉ (R.cells[0]'(by rw [← h0]; exact hCyl.1)).edges →
    j₂.1 ∉ (R.cells[0]'(by rw [← h0]; exact hCyl.1)).edges →
    edgeLift j₁ = edgeLift j₂ → j₁ = j₂
  hfullTrace_eq : ∀ (C : Cycle) (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C),
    let C' : Cycle :=
      { verts := C.verts
        edges := C.edges.map fun e => if he : e < S.graph.m then edgeLift ⟨e, he⟩ else 0 }
    ∃ (hG' : Rendition.IsGrounded S_ann R_ann C') (hAv' : Rendition.AvoidsCenter R_ann C'),
      (T_ann.fullTrace hR_ann hG' hAv').map (fun z => hTmap ▸ z) = T.fullTrace hR hG hAv

/-- Construct the ordinary annulus shadow of `(S, R, T)` (`R.center = 0`). -/
theorem Rendition.ordinaryAnnulusShadow {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (h0 : R.center = 0)
    (T : TracedMap S R) : Nonempty (OrdinaryAnnulusShadow S R hR hCyl h0 T) := by
  classical
  have h0_lt : 0 < R.cells.length := by rw [← h0]; exact hCyl.1
  let c0 := R.cells[0]'h0_lt
  let keptE : List (Fin S.graph.m) := (List.finRange S.graph.m).filter fun j => decide (j.1 ∉ c0.edges)
  have hkeptE_nd : keptE.Nodup := (List.nodup_finRange S.graph.m).sublist List.filter_sublist
  have hmem_keptE : ∀ j : Fin S.graph.m, j ∈ keptE ↔ j.1 ∉ c0.edges := fun j => by simp [keptE]
  let S_ann : Society :=
    { graph := { n := S.graph.n, edges := keptE.map fun j => S.graph.edge j }
      sites := S.sites }
  let c0_ann : Cell :=
    { ports := []
      verts := c0.verts.filter fun v => !decide (R.map.IsNode v)
      edges := []
      face := c0.face }
  let mkCellAnn (i : Fin R.cells.length) : Cell :=
    if i.1 = 0 then c0_ann
    else
      { ports := R.cells[i].ports
        verts := R.cells[i].verts
        edges := ((List.finRange keptE.length).filter fun k =>
          decide ((keptE[k]).1 ∈ R.cells[i].edges)).map Fin.val
        face := R.cells[i].face }
  let R_ann : Rendition :=
    { map := R.map
      outer := R.outer
      cells := (List.finRange R.cells.length).map mkCellAnn
      center := 0 }
  have hRann_len : R_ann.cells.length = R.cells.length := by simp [R_ann]
  have hRann_get : ∀ i : Fin R.cells.length, R_ann.cells[i.1]'(hRann_len.symm ▸ i.2) = mkCellAnn i := by
    intro i; simp [R_ann]
  have hface_eq : ∀ i : Fin R.cells.length, (mkCellAnn i).face = R.cells[i].face := by
    intro i; dsimp only [mkCellAnn]; split_ifs with hi0
    · simp [c0_ann, c0, hi0]
    · rfl
  have hSann_m : S_ann.graph.m = keptE.length := List.length_map _
  have hR_ann : R_ann.IsRendition S_ann := by
    refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [R_ann, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, rfl⟩
      dsimp only [mkCellAnn]; split_ifs with hi0
      · refine ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
          fun v hv => (hR.cell_props (List.getElem_mem h0_lt)).2.2.1 v (List.mem_filter.mp hv).1,
          (hR.cell_props (List.getElem_mem h0_lt)).2.2.2.choose,
          ⟨⟨c0.face, (hR.cell_props (List.getElem_mem h0_lt)).2.2.2.choose⟩, R.map.sameFace_refl _,
            Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩
      · have hp := hR.cell_props (List.getElem_mem i.2)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · intro c hc hcf hof
      simp only [R_ann, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, rfl⟩
      have hfc : (⟨(mkCellAnn i).face, hcf⟩ : Fin R.map.F) = ⟨R.cells[i].face, hface_eq i ▸ hcf⟩ :=
        Fin.ext (hface_eq i)
      rw [hfc]
      exact hR.2.2.2.2.2.1 R.cells[i] (List.getElem_mem i.2) _ hof
    · intro a b hab ha hb
      have ha' : a.1 < R.cells.length := hRann_len ▸ a.2
      have hb' : b.1 < R.cells.length := hRann_len ▸ b.2
      have hfa_val : R_ann.cells[a].face = (R.cells[a.1]'ha').face := by
        rw [Fin.getElem_fin, hRann_get ⟨a.1, ha'⟩]; exact hface_eq ⟨a.1, ha'⟩
      have hfb_val : R_ann.cells[b].face = (R.cells[b.1]'hb').face := by
        rw [Fin.getElem_fin, hRann_get ⟨b.1, hb'⟩]; exact hface_eq ⟨b.1, hb'⟩
      have hfa : (⟨R_ann.cells[a].face, ha⟩ : Fin R.map.F) = ⟨(R.cells[a.1]'ha').face, hfa_val ▸ ha⟩ :=
        Fin.ext hfa_val
      have hfb : (⟨R_ann.cells[b].face, hb⟩ : Fin R.map.F) = ⟨(R.cells[b.1]'hb').face, hfb_val ▸ hb⟩ :=
        Fin.ext hfb_val
      rw [hfa, hfb]
      exact hR.2.2.2.2.2.2.1 ⟨a.1, ha'⟩ ⟨b.1, hb'⟩
        (fun h => hab (Fin.ext (Fin.mk.inj h))) _ _
    · intro c hc j hj
      simp only [R_ann, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, rfl⟩
      dsimp only [mkCellAnn] at hj ⊢; split_ifs at hj with hi0
      · simp [c0_ann] at hj
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        rcases hj with ⟨k, hk_in, rfl⟩
        have hends := hR.edge_ends_in_cell (List.getElem_mem i.2) hk_in
        refine ⟨hSann_m.symm ▸ k.2, ?_, ?_⟩
        · simp only [S_ann, Graph.edge, List.getElem_map, hi0, ↓reduceIte]; exact hends.2.1
        · simp only [S_ann, Graph.edge, List.getElem_map, hi0, ↓reduceIte]; exact hends.2.2
    · intro j hj
      have hj' : j < keptE.length := hSann_m ▸ hj
      let origJ := keptE[j]'hj'
      let i := Rendition.cellOfEdge hR origJ.2
      have hi0 : i.1 ≠ 0 := by
        intro h
        have hm : origJ.1 ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR origJ.2
        have hceq : R.cells[i] = c0 := by change R.cells[i.1]'i.2 = R.cells[0]'h0_lt; congr 1
        exact (hmem_keptE origJ).mp (List.getElem_mem hj') (hceq ▸ hm)
      refine ⟨⟨i.1, hRann_len.symm ▸ i.2⟩, ?_, ?_⟩
      · rw [Fin.getElem_fin, hRann_get i]; simp only [mkCellAnn, hi0, ↓reduceIte,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨⟨j, hj'⟩, Rendition.cellOfEdge_mem hR origJ.2, rfl⟩
      · intro a' ha'
        have ha'_lt : a'.1 < R.cells.length := hRann_len ▸ a'.2
        rw [Fin.getElem_fin, hRann_get ⟨a'.1, ha'_lt⟩] at ha'
        dsimp only [mkCellAnn] at ha'; split_ifs at ha' with h0'
        · simp [c0_ann] at ha'
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha'
          rcases ha' with ⟨k, hk_in, hk_eq⟩
          have hkf : k = ⟨j, hj'⟩ := Fin.ext hk_eq; subst hkf
          have hieq : (⟨a'.1, ha'_lt⟩ : Fin R.cells.length) = i := Rendition.cellOfEdge_unique hR origJ.2 hk_in
          have hval : a'.1 = i.1 := congrArg Fin.val hieq
          exact Fin.ext hval
    · intro v hv
      rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with hnd | ⟨c, hc, hvc⟩
      · exact Or.inl hnd
      · rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · by_cases hnd : R.map.IsNode v
          · exact Or.inl hnd
          · refine Or.inr ⟨mkCellAnn ⟨0, h0_lt⟩, List.mem_map.mpr ⟨⟨0, h0_lt⟩, List.mem_finRange _, rfl⟩, ?_⟩
            simp only [mkCellAnn, ↓reduceIte, c0_ann, List.mem_filter, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨by simpa [c0, hi0] using hvc, hnd⟩
        · refine Or.inr ⟨mkCellAnn ⟨i, hi⟩, List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩, ?_⟩
          simp [mkCellAnn, hi0, hvc]
    · intro c hc v hv hnd
      simp only [R_ann, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, rfl⟩
      dsimp only [mkCellAnn] at hv ⊢; split_ifs at hv ⊢ with hi0
      · simp only [c0_ann, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
        exact (hv.2 hnd).elim
      · exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv hnd
    · intro a b hab v hva hvb
      have ha' : a.1 < R.cells.length := hRann_len ▸ a.2
      have hb' : b.1 < R.cells.length := hRann_len ▸ b.2
      rw [Fin.getElem_fin, hRann_get ⟨a.1, ha'⟩] at hva
      rw [Fin.getElem_fin, hRann_get ⟨b.1, hb'⟩] at hvb
      dsimp only [mkCellAnn] at hva hvb
      have hv_orig : ∀ (idx : Fin R.cells.length), v ∈ (if idx.1 = 0 then c0_ann else
          { ports := R.cells[idx].ports, verts := R.cells[idx].verts,
            edges := ((List.finRange keptE.length).filter fun k =>
              decide ((keptE[k]).1 ∈ R.cells[idx].edges)).map Fin.val,
            face := R.cells[idx].face }).verts → v ∈ R.cells[idx].verts := by
        intro idx h; split_ifs at h with h0'
        · exact by simpa [c0, h0'] using (List.mem_filter.mp h).1
        · exact h
      exact hR.shared_vert_is_node (fun h => hab (Fin.ext (Fin.mk.inj h)))
        (hv_orig ⟨a.1, ha'⟩ hva) (hv_orig ⟨b.1, hb'⟩ hvb)
  have hports_eq : ∀ (i : Fin R_ann.cells.length) (hi : i.1 ≠ 0),
      R_ann.cells[i].ports = (R.cells[i.1]'(hRann_len ▸ i.2)).ports := fun i hi => by
    rw [Fin.getElem_fin, hRann_get ⟨i.1, hRann_len ▸ i.2⟩]
    simp [mkCellAnn, hi]
  have hCyl_ann : R_ann.IsCylindrical := by
    refine ⟨hRann_len.symm ▸ h0_lt, fun i hi => ?_⟩
    rw [hports_eq i hi]
    exact hCyl.2 ⟨i.1, hRann_len ▸ i.2⟩ (by rw [h0]; exact hi)
  have hOrd_ann : R_ann.IsOrdinary := by
    intro c hc
    simp only [R_ann, List.mem_map, List.mem_finRange, true_and] at hc
    rcases hc with ⟨i, rfl⟩
    dsimp only [mkCellAnn]; split_ifs with hi0
    · simp [c0_ann]
    · exact hCyl.2 i (by rw [h0]; exact hi0)
  let T_ann : TracedMap S_ann R_ann :=
    { map := T.map
      valid := T.valid
      sphere := T.sphere
      hF := T.hF
      lab_old := T.lab_old
      isNode_iff := T.isNode_iff
      outerFlag := T.outerFlag
      outer_appears := T.outer_appears
      centerFlag := T.centerFlag
      center_appears := fun h => by
        have h0p : R_ann.cells[R_ann.center].ports = [] := by
          change (R_ann.cells[0]'h).ports = []
          rw [hRann_get ⟨0, h0_lt⟩]; simp [mkCellAnn, c0_ann]
        rw [h0p]
        exact ⟨T.centerFlag, T.map.sameFace_refl _, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      outer_ne_center := T.outer_ne_center
      cellData := fun i hi => by
        have hi' : i.1 ≠ R.center := by rw [h0]; exact hi
        let cd := T.cellData ⟨i.1, hRann_len ▸ i.2⟩ hi'
        exact
          { faceA := cd.faceA
            faceB := cd.faceB
            chord := cd.chord
            faceB_eq_of_ne_two := by rw [hports_eq i hi]; exact cd.faceB_eq_of_ne_two
            faceA_ne_faceB_of_two := by rw [hports_eq i hi]; exact cd.faceA_ne_faceB_of_two
            port_in_faceA := by rw [hports_eq i hi]; exact cd.port_in_faceA
            port_in_faceB := by rw [hports_eq i hi]; exact cd.port_in_faceB
            chord_lab := by rw [hports_eq i hi]; exact cd.chord_lab
            chord_t0 := by rw [hports_eq i hi]; exact cd.chord_t0
            chord_sameFace_faceA := by rw [hports_eq i hi]; exact cd.chord_sameFace_faceA
            chord_t2_faceB_of_two := by rw [hports_eq i hi]; exact cd.chord_t2_faceB_of_two
            chord_sameEdge_iff := by rw [hports_eq i hi]; exact cd.chord_sameEdge_iff
            tri_boundary := by rw [hports_eq i hi]; exact cd.tri_boundary
            tri_t2_ne := by rw [hports_eq i hi]; exact cd.tri_t2_ne }
      cell_ne_outer := fun i hi => T.cell_ne_outer ⟨i.1, hRann_len ▸ i.2⟩ (by rw [h0]; exact hi)
      cell_ne_center := fun i hi => T.cell_ne_center ⟨i.1, hRann_len ▸ i.2⟩ (by rw [h0]; exact hi)
      cells_face_disjoint := fun i j hi hj hne =>
        T.cells_face_disjoint ⟨i.1, hRann_len ▸ i.2⟩ ⟨j.1, hRann_len ▸ j.2⟩
          (by rw [h0]; exact hi) (by rw [h0]; exact hj)
          (fun h => hne (Fin.ext (Fin.mk.inj h)))
      chords_disjoint_cells := fun i j hi hj hne a ha b hb hab a' ha' b' hb' hab' => by
        rw [hports_eq i hi] at ha hb
        rw [hports_eq j hj] at ha' hb'
        exact T.chords_disjoint_cells ⟨i.1, hRann_len ▸ i.2⟩ ⟨j.1, hRann_len ▸ j.2⟩
          (by rw [h0]; exact hi) (by rw [h0]; exact hj)
          (fun h => hne (Fin.ext (Fin.mk.inj h)))
          a ha b hb hab a' ha' b' hb' hab' }
  let edgeLift : Fin S.graph.m → ℕ := fun j => keptE.idxOf j
  refine ⟨{
    S_ann := S_ann
    R_ann := R_ann
    hR_ann := hR_ann
    hCyl_ann := hCyl_ann
    hOrd_ann := hOrd_ann
    T_ann := T_ann
    edgeLift := edgeLift
    hSn := rfl
    hSites := rfl
    hRmap := rfl
    hRcenter := rfl
    hTmap := rfl
    hTouter := rfl
    hTcenter := rfl
    hedgeLift_spec := fun j hj => by
      have hlt : edgeLift j < keptE.length := List.idxOf_lt_length_iff.mpr ((hmem_keptE j).mpr hj)
      refine ⟨hSann_m.symm ▸ hlt, ?_⟩
      change (keptE.map fun j' => S.graph.edge j')[edgeLift j]'(by simp [hlt]) = S.graph.edge j
      rw [List.getElem_map, List.getElem_idxOf hlt]
    hedgeLift_inj := fun j₁ j₂ h1 h2 heq => by
      have hlt1 := List.idxOf_lt_length_iff.mpr ((hmem_keptE j₁).mpr h1)
      have hlt2 := List.idxOf_lt_length_iff.mpr ((hmem_keptE j₂).mpr h2)
      have h1' := List.getElem_idxOf hlt1
      have h2' := List.getElem_idxOf hlt2
      rw [← h1', ← h2']; congr 1
    hfullTrace_eq := fun C hG hAv => by
      dsimp only
      wr_set C' : Cycle :=
        { verts := C.verts
          edges := C.edges.map fun e => if he : e < S.graph.m then edgeLift ⟨e, he⟩ else 0 }
      have hC := hG.1
      have hAv0 : ∀ e ∈ C.edges, e ∉ c0.edges := fun e he => by
        have := hAv hCyl.1 e he; simpa [c0, h0] using this
      have hC'_cyc : C'.IsCycleIn S_ann.graph := by
        refine ⟨hC.1, by simp [C', hC.2.1], hC.2.2.1, ?_, hC.2.2.2.2.1, ?_⟩
        · rw [List.nodup_iff_injective_getElem]
          intro a b hab
          have ha : a.1 < C.edges.length := by simpa [C'] using a.2
          have hb : b.1 < C.edges.length := by simpa [C'] using b.2
          have hea : C.edges[a.1]'ha < S.graph.m := (hC.2.2.2.2.2 ⟨a.1, ha⟩).choose
          have heb : C.edges[b.1]'hb < S.graph.m := (hC.2.2.2.2.2 ⟨b.1, hb⟩).choose
          have hna : C.edges[a.1]'ha ∉ c0.edges := hAv0 _ (List.getElem_mem ha)
          have hnb : C.edges[b.1]'hb ∉ c0.edges := hAv0 _ (List.getElem_mem hb)
          simp only [C', List.getElem_map, hea, heb, ↓reduceDIte] at hab
          have hlt1 := List.idxOf_lt_length_iff.mpr ((hmem_keptE ⟨_, hea⟩).mpr hna)
          have hlt2 := List.idxOf_lt_length_iff.mpr ((hmem_keptE ⟨_, heb⟩).mpr hnb)
          have heq_e : (⟨C.edges[a.1]'ha, hea⟩ : Fin S.graph.m) = ⟨C.edges[b.1]'hb, heb⟩ := by
            rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; congr 1
          exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.2.1).mp (congrArg Fin.val heq_e))
        · intro k
          have hk' : k.1 < C.edges.length := by simpa [C'] using k.2
          have hek : C.edges[k.1]'hk' < S.graph.m := (hC.2.2.2.2.2 ⟨k.1, hk'⟩).choose
          have hnk : C.edges[k.1]'hk' ∉ c0.edges := hAv0 _ (List.getElem_mem hk')
          have hlt : edgeLift ⟨_, hek⟩ < keptE.length := List.idxOf_lt_length_iff.mpr ((hmem_keptE ⟨_, hek⟩).mpr hnk)
          have hk_val : C'.edges[k] = edgeLift ⟨_, hek⟩ := by rw [Fin.getElem_fin]; simp [C', hek]
          refine ⟨by rw [hk_val]; exact hSann_m.symm ▸ hlt, ?_⟩
          have hedge : S_ann.graph.edge ⟨C'.edges[k], by rw [hk_val]; exact hSann_m.symm ▸ hlt⟩ =
              S.graph.edge ⟨C.edges[k.1]'hk', hek⟩ := by
            have hfin : (⟨C'.edges[k], by rw [hk_val]; exact hSann_m.symm ▸ hlt⟩ : Fin S_ann.graph.m) =
                ⟨edgeLift ⟨_, hek⟩, hSann_m.symm ▸ hlt⟩ := Fin.ext hk_val
            rw [hfin]
            change (keptE.map fun j' => S.graph.edge j')[edgeLift ⟨_, hek⟩]'(by simp [hlt]) = _
            rw [List.getElem_map, List.getElem_idxOf hlt]
          change Joins (S_ann.graph.edge _) _ _
          rw [hedge]
          exact (hC.2.2.2.2.2 ⟨k.1, hk'⟩).choose_spec
      have hcell_eq : ∀ k (hk : k < C.edges.length),
          (Rendition.cycleCellAt hR_ann hC'_cyc k).1 = (Rendition.cycleCellAt hR hC k).1 := by
        intro k hk
        have hkm : C.edges[k]'hk < S.graph.m := (hC.2.2.2.2.2 ⟨k, hk⟩).choose
        have hnk : C.edges[k]'hk ∉ c0.edges := hAv0 _ (List.getElem_mem hk)
        have hkv : k < C.verts.length := hC.2.1 ▸ hk
        have hkC' : k < C'.edges.length := by simpa [C'] using hk
        let i0 := Rendition.cycleCellAt hR hC k
        have hi0_eq : i0 = Rendition.cellOfEdge hR (hC.edge_lt ⟨k, hk⟩) :=
          Rendition.cycleCellAt_eq_of_lt hR hC hkv
        have hi0_mem : C.edges[k]'hk ∈ R.cells[i0].edges := by
          have hm := Rendition.cellOfEdge_mem hR (hC.edge_lt ⟨k, hk⟩)
          exact (congrArg (fun x => C.edges[k]'hk ∈ R.cells[x].edges) hi0_eq).mpr hm
        have hi0_ne0 : i0.1 ≠ 0 := fun h => by
          have h0eq : R.cells[i0.1]'i0.2 = c0 := by change R.cells[i0.1]'i0.2 = R.cells[0]'h0_lt; congr 1
          exact hnk (h0eq ▸ (show C.edges[k]'hk ∈ (R.cells[i0.1]'i0.2).edges from hi0_mem))
        have hlt : edgeLift ⟨_, hkm⟩ < keptE.length := List.idxOf_lt_length_iff.mpr ((hmem_keptE ⟨_, hkm⟩).mpr hnk)
        have hk_val : C'.edges[k]'hkC' = edgeLift ⟨_, hkm⟩ := by simp [C', hkm]
        have hmem_ann : C'.edges[k]'hkC' ∈ (R_ann.cells[i0.1]'(hRann_len.symm ▸ i0.2)).edges := by
          rw [hRann_get i0]; simp only [mkCellAnn, hi0_ne0, ↓reduceIte,
            List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          refine ⟨⟨edgeLift ⟨_, hkm⟩, hlt⟩, ?_, hk_val.symm⟩
          change (keptE[edgeLift ⟨_, hkm⟩]'hlt).1 ∈ R.cells[i0].edges
          rw [List.getElem_idxOf hlt]; exact hi0_mem
        have hce' := Rendition.cycleCellAt_eq_of_lt hR_ann hC'_cyc (show k < C'.verts.length from hkv)
        have hmem_ann' : C'.edges[(⟨k, hkC'⟩ : Fin C'.edges.length)] ∈
            R_ann.cells[(⟨i0.1, hRann_len.symm ▸ i0.2⟩ : Fin R_ann.cells.length)].edges := by
          rw [Fin.getElem_fin, Fin.getElem_fin]; exact hmem_ann
        have heq := Rendition.cellOfEdge_unique hR_ann (hC'_cyc.edge_lt ⟨k, hkC'⟩) hmem_ann'
        rw [hce']; exact (congrArg Fin.val heq).symm
      have hG' : Rendition.IsGrounded S_ann R_ann C' := by
        refine ⟨hC'_cyc, fun _ _ c hc _ => hOrd_ann c hc, ?_⟩
        obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
        rcases List.mem_iff_getElem.mp he₁ with ⟨k1, hk1, rfl⟩
        rcases List.mem_iff_getElem.mp he₂ with ⟨k2, hk2, rfl⟩
        have heq1 : Rendition.cycleCellAt hR hC k1 = i₁ := by
          rw [Rendition.cycleCellAt_eq_of_lt hR hC (hC.2.1 ▸ hk1)]
          exact (Rendition.cellOfEdge_unique hR (hC.edge_lt ⟨k1, hk1⟩) hc₁).symm
        have heq2 : Rendition.cycleCellAt hR hC k2 = i₂ := by
          rw [Rendition.cycleCellAt_eq_of_lt hR hC (hC.2.1 ▸ hk2)]
          exact (Rendition.cellOfEdge_unique hR (hC.edge_lt ⟨k2, hk2⟩) hc₂).symm
        have hne' : Rendition.cycleCellAt hR_ann hC'_cyc k1 ≠ Rendition.cycleCellAt hR_ann hC'_cyc k2 := fun h =>
          hi12 (Fin.ext (by
            have := congrArg Fin.val h
            rw [hcell_eq k1 hk1, hcell_eq k2 hk2, heq1, heq2] at this; exact this))
        have hk1' : k1 < C'.edges.length := by simpa [C'] using hk1
        have hk2' : k2 < C'.edges.length := by simpa [C'] using hk2
        refine ⟨Rendition.cycleCellAt hR_ann hC'_cyc k1, Rendition.cycleCellAt hR_ann hC'_cyc k2, hne',
          ⟨C'.edges[k1]'hk1', List.getElem_mem _, ?_⟩,
          ⟨C'.edges[k2]'hk2', List.getElem_mem _, ?_⟩⟩
        · rw [Rendition.cycleCellAt_eq_of_lt hR_ann hC'_cyc (hC'_cyc.2.1 ▸ hk1')]
          exact Rendition.cellOfEdge_mem hR_ann (hC'_cyc.edge_lt ⟨k1, hk1'⟩)
        · rw [Rendition.cycleCellAt_eq_of_lt hR_ann hC'_cyc (hC'_cyc.2.1 ▸ hk2')]
          exact Rendition.cellOfEdge_mem hR_ann (hC'_cyc.edge_lt ⟨k2, hk2'⟩)
      have hAv' : Rendition.AvoidsCenter R_ann C' := fun _ e _ he0 => by
        have h0e : R_ann.cells[R_ann.center].edges = [] := by
          change (R_ann.cells[0]'(hRann_len.symm ▸ h0_lt)).edges = []
          rw [hRann_get ⟨0, h0_lt⟩]; simp [mkCellAnn, c0_ann]
        rw [h0e] at he0; exact List.not_mem_nil he0
      refine ⟨hG', hAv', ?_⟩
      have hlen_t : (T_ann.fullTrace hR_ann hG' hAv').length = (T.fullTrace hR hG hAv).length := by
        rw [T_ann.fullTrace_length, T.fullTrace_length]; rfl
      apply List.ext_getElem
      · rw [List.length_map, hlen_t]
      · intro k hk1 hk2
        have hk1' : k < (T_ann.fullTrace hR_ann hG' hAv').length := by simpa using hk1
        simp only [List.getElem_map]
        have hnp : nodePositions R_ann C' = nodePositions R C := rfl
        have hcell_pos : ∀ p (hp : p < C.verts.length),
            (Rendition.cycleCellAt hR_ann hC'_cyc p).1 = (Rendition.cycleCellAt hR hC p).1 :=
          fun p hp => hcell_eq p (hC.2.1 ▸ hp)
        have hk_np1 : k < (nodePositions R_ann C').length := by
          have := hk1'; unfold TracedMap.fullTrace at this; rwa [List.length_ofFn] at this
        have hk_np2 : k < (nodePositions R C).length := by
          have := hk2; unfold TracedMap.fullTrace at this; rwa [List.length_ofFn] at this
        have hpos_lt : ((nodePositions R C)[k]'hk_np2).1 < C.verts.length :=
          ((nodePositions R C)[k]'hk_np2).2
        wr_set cAnn := Rendition.cycleCellAt hR_ann hC'_cyc ((nodePositions R_ann C')[k]'hk_np1).1
        have hci : cAnn.1 = (Rendition.cycleCellAt hR hC ((nodePositions R C)[k]'hk_np2).1).1 :=
          hcell_pos _ hpos_lt
        have hfin_eq : (⟨cAnn.1, hRann_len ▸ cAnn.2⟩ : Fin R.cells.length) =
            Rendition.cycleCellAt hR hC ((nodePositions R C)[k]'hk_np2).1 :=
          Fin.ext hci
        have hcd : ∀ (i₁ i₂ : Fin R.cells.length) (hi₁ : i₁.1 ≠ R.center) (hi₂ : i₂.1 ≠ R.center),
            i₁ = i₂ → ∀ a b, (T.cellData i₁ hi₁).chord a b = (T.cellData i₂ hi₂).chord a b := by
          intro i₁ i₂ _ _ heq; subst heq; intro _ _; rfl
        have hcAnn_ne : cAnn.1 ≠ R_ann.center := by
          intro hctr
          have hpos_e : ((nodePositions R_ann C')[k]'hk_np1).1 < C'.edges.length :=
            hC'_cyc.2.1.symm ▸ ((nodePositions R_ann C')[k]'hk_np1).2
          have hm := Rendition.cellOfEdge_mem hR_ann (hC'_cyc.edge_lt ⟨_, hpos_e⟩)
          have hce : Rendition.cellOfEdge hR_ann (hC'_cyc.edge_lt ⟨_, hpos_e⟩) = ⟨R_ann.center, hctr ▸ cAnn.2⟩ :=
            ((Rendition.cycleCellAt_eq_of_lt hR_ann hC'_cyc ((nodePositions R_ann C')[k]'hk_np1).2).symm).trans (Fin.ext hctr)
          have hm' : C'.edges[((nodePositions R_ann C')[k]'hk_np1).1]'hpos_e ∈
              R_ann.cells[(⟨R_ann.center, hctr ▸ cAnn.2⟩ : Fin R_ann.cells.length)].edges :=
            (congrArg (fun x : Fin R_ann.cells.length =>
              C'.edges[((nodePositions R_ann C')[k]'hk_np1).1]'hpos_e ∈ R_ann.cells[x].edges) hce).mp hm
          exact hAv' (hctr ▸ cAnn.2) _ (List.getElem_mem hpos_e) hm'
        have hcOrig_ne : (Rendition.cycleCellAt hR hC ((nodePositions R C)[k]'hk_np2).1).1 ≠ R.center := by
          rw [h0, ← hci]; exact hcAnn_ne
        have hL : (T_ann.fullTrace hR_ann hG' hAv')[k]'hk1' =
            (T_ann.cellData cAnn hcAnn_ne).chord
              (C'.verts[((nodePositions R_ann C')[k]'hk_np1).1]'((nodePositions R_ann C')[k]'hk_np1).2)
              (C'.verts[((nodePositions R_ann C')[(k + 1) % (nodePositions R_ann C').length]'(Nat.mod_lt _ (by wr_omega))).1]'
                ((nodePositions R_ann C')[(k + 1) % (nodePositions R_ann C').length]'(Nat.mod_lt _ (by wr_omega))).2) := by
          unfold TracedMap.fullTrace; exact List.getElem_ofFn (h := hk1')
        have hR' : (T.fullTrace hR hG hAv)[k]'hk2 =
            (T.cellData (Rendition.cycleCellAt hR hC ((nodePositions R C)[k]'hk_np2).1) hcOrig_ne).chord
              (C.verts[((nodePositions R C)[k]'hk_np2).1]'((nodePositions R C)[k]'hk_np2).2)
              (C.verts[((nodePositions R C)[(k + 1) % (nodePositions R C).length]'(Nat.mod_lt _ (by wr_omega))).1]'
                ((nodePositions R C)[(k + 1) % (nodePositions R C).length]'(Nat.mod_lt _ (by wr_omega))).2) := by
          unfold TracedMap.fullTrace; exact List.getElem_ofFn (h := hk2)
        rw [hL, hR']
        exact hcd _ _ _ _ hfin_eq _ _
  }⟩

end

end MinorDecomp
