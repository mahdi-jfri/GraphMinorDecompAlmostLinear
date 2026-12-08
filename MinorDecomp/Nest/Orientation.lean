module

public import MinorDecomp.Nest.Claim10A
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Crooked.CyclicOrder
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere orientation and cyclic-order preservation across an annulus

This file develops the planar orientation and cyclic-order machinery needed for Part 2 of
**Lemma 10.3** (Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

## Main definitions
* `Map.IsOrientation M col`: a 2-coloring of flags reversed by each of `τ₀, τ₁, τ₂`.
* `Map.alignOrient col Γ`: replace each flag `g ∈ Γ` by `g` or `M.t2 g` so every flag has
  `col g = true`, preserving vertices, edges, direction, and `SameFaceSide`.
* `Map.reverseCycle M Γ`: reverse a cycle via `g ↦ M.t2 (M.t0 g)`, preserving `col = true` while
  swapping the two sides of `Γ`.
* `TracedMap.outerCorner`, `TracedMap.orient`: the unique sphere orientation on `T.map` assigning
  `true` to the `faceStep`-orbit of `outerFlag` along which `S.sites` appears.
* `TracedMap.IsPositivelyOriented`, `TracedMap.posTrace`, `TracedMap.orientedVerts`: the unique
  direction of a separating cycle whose `orient = true` flags lie on `onOuterSide` (consistent with
  the society orientation on `S.sites`).
* `Map.FlagPath M u v Q`: a simple directed path of flags from vertex `u` to vertex `v` (possibly
  empty when `u = v`).

## Main results
* `Map.cycle_orientation_constancy`: in a closed orientable map, all flags of a simple cycle
  aligned to `col = true` lie in the same `SameFaceSide`-class.
* `TracedMap.annulus_three_paths_order`: three pairwise vertex-disjoint `FlagPath`s from society
  corners in positive order to distinct vertices of a positively oriented separating cycle `Γ`,
  staying on `onOuterSide Γ`, hit `Γ` in the same cyclic order (proved by adding a single chord
  inside `outerFlag` via `Map.addEdge` and applying `Map.cycle_two_sides` +
  `Map.cycle_orientation_constancy`).
* `cyclicSublist_of_triple_order`: lifting triple cyclic order to `CyclicSublist` for arbitrary `k`.
* `TracedMap.annulus_paths_cyclicSublist`: any family of pairwise vertex-disjoint `FlagPath`s from
  a `CyclicSublist` of `S.sites` to distinct vertices of a positively oriented separating cycle `Γ`
  hits `Γ` in a `CyclicSublist` of the positively oriented vertices of `Γ`.
-/

namespace MinorDecomp

/-! ## 1. Orientation 2-colorings and constancy along a cycle -/

@[expose] public section

namespace Map

/-- A 2-coloring of the flags of `M` reversed by each of `τ₀, τ₁, τ₂`. -/
def IsOrientation (M : Map) (col : Fin M.F → Bool) : Prop :=
  ∀ z : Fin M.F, col (M.t0 z) ≠ col z ∧ col (M.t1 z) ≠ col z ∧ col (M.t2 z) ≠ col z

/-- Align every flag of `Γ` to `col = true` by replacing `g` with `M.t2 g` when `col g = false`. -/
def alignOrient {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F)) : List (Fin M.F) :=
  Γ.map fun g => if col g then g else M.t2 g

/-- Reverse a directed cycle `Γ` using `g ↦ M.t2 (M.t0 g)`, which reverses direction and swaps
sides while keeping `col = true`. -/
def reverseCycle (M : Map) (Γ : List (Fin M.F)) : List (Fin M.F) :=
  Γ.reverse.map fun g => M.t2 (M.t0 g)

/-- A simple directed path of flags `Q` in `M` from vertex `u` to vertex `v` (empty iff `u = v`). -/
def FlagPath (M : Map) (u v : Quot M.vStep) (Q : List (Fin M.F)) : Prop :=
  (Q = [] ∧ u = v) ∨
  (∃ hpos : 0 < Q.length,
    Quot.mk M.vStep (Q[0]'hpos) = u ∧
    Quot.mk M.vStep (M.t0 (Q[Q.length - 1]'(by omega))) = v ∧
    (∀ i : Fin Q.length, ∀ hi : i.1 + 1 < Q.length,
      M.SameVertex (M.t0 Q[i]) (Q[i.1 + 1]'hi)) ∧
    (∀ i j : Fin Q.length, i ≠ j → ¬ M.SameVertex Q[i] Q[j]) ∧
    (∀ i : Fin Q.length, Quot.mk M.vStep Q[i] ≠ v))

end Map

end

public section

namespace Map

theorem IsOrientation.col_t0_eq_not {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.t0 z) = !(col z) := by
  have := (h z).1; cases ha : col z <;> cases hb : col (M.t0 z) <;> simp_all

theorem IsOrientation.col_t1_eq_not {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.t1 z) = !(col z) := by
  have := (h z).2.1; cases ha : col z <;> cases hb : col (M.t1 z) <;> simp_all

theorem IsOrientation.col_t2_eq_not {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.t2 z) = !(col z) := by
  have := (h z).2.2; cases ha : col z <;> cases hb : col (M.t2 z) <;> simp_all

theorem IsOrientation.col_faceStep {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.faceStep z) = col z := by
  unfold faceStep
  rw [h.col_t1_eq_not, h.col_t0_eq_not, Bool.not_not]

theorem IsOrientation.col_faceStep_iterate {M : Map} {col : Fin M.F → Bool}
    (h : M.IsOrientation col) (z : Fin M.F) (k : ℕ) : col (M.faceStep^[k] z) = col z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.col_faceStep, ih]

theorem IsOrientation.col_vertexStep {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.vertexStep z) = col z := by
  unfold vertexStep
  rw [h.col_t2_eq_not, h.col_t1_eq_not, Bool.not_not]

theorem IsOrientation.col_vertexStep_iterate {M : Map} {col : Fin M.F → Bool}
    (h : M.IsOrientation col) (z : Fin M.F) (k : ℕ) : col (M.vertexStep^[k] z) = col z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.col_vertexStep, ih]

theorem IsOrientation.col_t1_t2 {M : Map} {col : Fin M.F → Bool} (h : M.IsOrientation col)
    (z : Fin M.F) : col (M.t1 (M.t2 z)) = col z := by
  rw [h.col_t1_eq_not, h.col_t2_eq_not, Bool.not_not]

theorem IsOrientation.col_t1_t2_iterate {M : Map} {col : Fin M.F → Bool}
    (h : M.IsOrientation col) (z : Fin M.F) (k : ℕ) :
    col ((fun w => M.t1 (M.t2 w))^[k] z) = col z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.col_t1_t2, ih]

/-- **Orientation constancy along a cycle**: in any closed orientable map `(M, col)`, if every flag
of a simple cycle `Γ` has `col g = true`, then all flags of `Γ` lie in the same
`SameFaceSide Γ`-class. -/
theorem cycle_orientation_constancy {M : Map} (hM : M.IsClosed) {col : Fin M.F → Bool}
    (hcol : M.IsOrientation col) {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ)
    (halign : ∀ g ∈ Γ, col g = true) :
    ∀ g₁ ∈ Γ, ∀ g₂ ∈ Γ, M.SameFaceSide Γ g₁ g₂ := by
  have hstep_adj : ∀ idx : Fin Γ.length,
      M.SameFaceSide Γ Γ[idx] (Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx))) := by
    intro idx
    by_cases hlen1 : Γ.length = 1
    · have h0 : (idx.1 + 1) % Γ.length = idx.1 := by
        have hi := idx.2
        have hi0 : idx.1 = 0 := by omega
        rw [hi0, hlen1]
      have heq : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[idx] := by
        congr 1
      rw [heq]
      exact Relation.EqvGen.refl _
    · have hlen2 : 2 ≤ Γ.length := by have := hΓ.1; omega
      let g := Γ[idx]
      let idx' : Fin Γ.length := ⟨(idx.1 + 1) % Γ.length, Nat.mod_lt _ (Fin.pos idx)⟩
      let h := Γ[idx']
      have hne_idx : idx ≠ idx' := by
        intro heq
        have hv : idx.1 = (idx.1 + 1) % Γ.length := congrArg Fin.val heq
        by_cases hlast : idx.1 + 1 = Γ.length
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_edge : ¬ M.SameEdge g h := hΓ.2.2.1 idx idx' hne_idx
      have hcol_g : col g = true := halign g (List.getElem_mem idx.2)
      have hcol_h : col h = true := halign h (List.getElem_mem idx'.2)
      let g₀ := M.t0 g
      let x₀ := M.t1 g₀
      have hcol_g0 : col g₀ = false := by rw [hcol.col_t0_eq_not, hcol_g]; rfl
      have hcol_x0 : col x₀ = true := by rw [hcol.col_t1_eq_not, hcol_g0]; rfl
      have hsv_g0_h : M.SameVertex g₀ h := hΓ.2.2.2 idx
      have hsv_x0_h : M.SameVertex x₀ h := (M.sameVertex_t1 g₀).symm.trans hsv_g0_h
      let stepV : Fin M.F → Fin M.F := fun w => M.t1 (M.t2 w)
      have hstepV_inj : Function.Injective stepV :=
        fun a b hab => hM.t2_injective (hM.t1_injective hab)
      -- `h` is in the `vertexStep`-orbit of `x₀` (the `t1 x₀`-orbit has `col = false ≠ true`).
      have horb_vs : ∃ k, M.vertexStep^[k] x₀ = h := by
        rcases hM.sameVertex_iff_orbits.mp hsv_x0_h with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k, hk⟩
        · exfalso
          have h1 := hcol.col_vertexStep_iterate (M.t1 x₀) k
          rw [hk, hcol_h, hcol.col_t1_eq_not, hcol_x0] at h1
          exact Bool.noConfusion h1
      obtain ⟨k, hk⟩ := horb_vs
      obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t2_involutive hM.t1_involutive x₀ k
      have hstep_m : stepV^[m] x₀ = h := hm.trans hk
      let d := Function.minimalPeriod stepV x₀
      have hd_pos : 0 < d := DihedralPair.minimalPeriod_pos hM.t2_involutive hM.t1_involutive x₀
      let m' := m % d
      have hm'_lt : m' < d := Nat.mod_lt m hd_pos
      have hm'_eq : stepV^[m'] x₀ = h :=
        (Function.iterate_mod_minimalPeriod_eq (f := stepV) (x := x₀) (n := m)).trans hstep_m
      have hlast_eq : stepV^[d - 1] x₀ = M.t2 g₀ := by
        apply hstepV_inj
        have h1 : stepV (stepV^[d - 1] x₀) = x₀ := by
          rw [← Function.iterate_succ_apply' stepV (d - 1) x₀, show (d - 1).succ = d by omega]
          exact Function.iterate_minimalPeriod
        have h2 : stepV (M.t2 g₀) = x₀ := by
          dsimp only [stepV, x₀]; rw [hM.t2_t2]
        exact h1.trans h2.symm
      have hne_t2g0 : h ≠ M.t2 g₀ := fun heq =>
        hne_edge ((M.sameEdge_t0 g).trans ((M.sameEdge_t2 g₀).trans (heq ▸ M.sameEdge_refl h)))
      have hm'_lt_d1 : m' < d - 1 := by
        by_contra hge
        have heq : m' = d - 1 := by omega
        rw [heq, hlast_eq] at hm'_eq
        exact hne_t2g0 hm'_eq.symm
      have hstep_sv : ∀ j, M.SameVertex x₀ (stepV^[j] x₀) := fun j => by
        induction j with
        | zero => exact M.sameVertex_refl x₀
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans ((M.sameVertex_t2 _).trans (M.sameVertex_t1 _))
      have hnot_on : ∀ j < m', ¬ M.OnCycle Γ (stepV^[j] x₀) := by
        intro j hj ⟨c, hc, hse⟩
        rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
        have hcol_j : col (stepV^[j] x₀) = true := (hcol.col_t1_t2_iterate x₀ j).trans hcol_x0
        have hcol_r : col (Γ[r]'hr) = true := halign _ (List.getElem_mem hr)
        rcases (M.sameEdge_iff hM).mp hse with heq | heq | heq | heq
        · have hsv_rh : M.SameVertex (Γ[r]'hr) h := by
            rw [← heq]; exact (hstep_sv j).symm.trans hsv_x0_h
          have hr_eq : (⟨r, hr⟩ : Fin Γ.length) = idx' := by
            by_contra hne
            exact hΓ.2.1 ⟨r, hr⟩ idx' hne hsv_rh
          have heq_h : stepV^[j] x₀ = h := heq.trans (congrArg (fun k : Fin Γ.length => Γ[k]) hr_eq)
          rw [← hm'_eq] at heq_h
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (lt_trans hj hm'_lt) hm'_lt).mp heq_h
          omega
        · rw [heq, hcol.col_t0_eq_not, hcol_r] at hcol_j; exact Bool.noConfusion hcol_j
        · rw [heq, hcol.col_t2_eq_not, hcol_r] at hcol_j; exact Bool.noConfusion hcol_j
        · let r' : Fin Γ.length := ⟨(r + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩
          have hsv_r' : M.SameVertex (M.t0 (M.t2 (Γ[r]'hr))) Γ[r'] := by
            rw [hM.t0_t2]
            exact (M.sameVertex_t2 _).symm.trans (hΓ.2.2.2 ⟨r, hr⟩)
          have hsv_eq : M.SameVertex Γ[r'] h :=
            hsv_r'.symm.trans ((heq ▸ (hstep_sv j).symm).trans hsv_x0_h)
          have hr'_eq : r' = idx' := by
            by_contra hne
            exact hΓ.2.1 r' idx' hne hsv_eq
          have hr_eq : r = idx.1 := by
            have hmod : (r + 1) % Γ.length = (idx.1 + 1) % Γ.length := congrArg Fin.val hr'_eq
            by_cases h1 : r + 1 < Γ.length <;> by_cases h2 : idx.1 + 1 < Γ.length
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
            · have h2' : idx.1 + 1 = Γ.length := by omega
              rw [Nat.mod_eq_of_lt h1, h2', Nat.mod_self] at hmod; omega
            · have h1' : r + 1 = Γ.length := by omega
              rw [h1', Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
            · omega
          have hc_eq : Γ[r]'hr = g := by
            have : (⟨r, hr⟩ : Fin Γ.length) = idx := Fin.ext hr_eq
            exact congrArg (fun k : Fin Γ.length => Γ[k]) this
          rw [hc_eq, hM.t0_t2] at heq
          have heq_last : stepV^[j] x₀ = stepV^[d - 1] x₀ := heq.trans hlast_eq.symm
          have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
            (lt_trans hj (lt_trans hm'_lt_d1 (by omega))) (by omega : d - 1 < d)).mp heq_last
          omega
      have hwalk : ∀ j ≤ m', M.SameFaceSide Γ g (stepV^[j] x₀) := by
        intro j hj
        induction j with
        | zero =>
          have h1 : M.SameFaceSide Γ g g₀ := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
          have h2 : M.SameFaceSide Γ g₀ x₀ := Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          exact Relation.EqvGen.trans _ g₀ _ h1 h2
        | succ j ih =>
          have hprev := ih (by omega)
          have hno := hnot_on j (by omega)
          have h1 : M.SameFaceSide Γ (stepV^[j] x₀) (M.t2 (stepV^[j] x₀)) :=
            Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)
          have h2 : M.SameFaceSide Γ (M.t2 (stepV^[j] x₀)) (stepV^[j + 1] x₀) := by
            rw [Function.iterate_succ_apply']
            exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
          exact Relation.EqvGen.trans _ (stepV^[j] x₀) _ hprev (Relation.EqvGen.trans _ _ _ h1 h2)
      have hres := hwalk m' (le_refl _)
      rwa [hm'_eq] at hres
  have hfrom0 : ∀ k (hk : k < Γ.length), M.SameFaceSide Γ (Γ[0]'hΓ.1) (Γ[k]'hk) := by
    intro k hk
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep := hstep_adj ⟨k, by omega⟩
      have hmod : (k + 1) % Γ.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [Fin.getElem_fin, hmod] at hstep
      exact Relation.EqvGen.trans _ (Γ[k]'(by omega)) _ hprev hstep
  intro g₁ hg₁ g₂ hg₂
  rcases List.mem_iff_getElem.mp hg₁ with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hg₂ with ⟨j, hj, rfl⟩
  exact Relation.EqvGen.trans _ (Γ[0]'hΓ.1) _ (hfrom0 i hi).symm (hfrom0 j hj)

/-! ## 2. Properties of `alignOrient` and `reverseCycle` -/

theorem alignOrient_length {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F)) :
    (alignOrient col Γ).length = Γ.length := by
  simp [alignOrient]

theorem alignOrient_col {M : Map} {col : Fin M.F → Bool} (hcol : M.IsOrientation col)
    (Γ : List (Fin M.F)) : ∀ g ∈ alignOrient col Γ, col g = true := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
  cases hx : col x
  · simp [hcol.col_t2_eq_not, hx]
  · simp [hx]

theorem alignOrient_sameVertex {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F))
    (i : ℕ) (hi : i < Γ.length) :
    M.SameVertex ((alignOrient col Γ)[i]'(by simp [alignOrient, hi])) (Γ[i]'hi) := by
  simp only [alignOrient, List.getElem_map]
  split_ifs
  · exact M.sameVertex_refl _
  · exact (M.sameVertex_t2 _).symm

theorem alignOrient_sameVertex_t0 {M : Map} (hM : M.IsClosed) (col : Fin M.F → Bool)
    (Γ : List (Fin M.F)) (i : ℕ) (hi : i < Γ.length) :
    M.SameVertex (M.t0 ((alignOrient col Γ)[i]'(by simp [alignOrient, hi]))) (M.t0 (Γ[i]'hi)) := by
  simp only [alignOrient, List.getElem_map]
  split_ifs
  · exact M.sameVertex_refl _
  · rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm

theorem alignOrient_sameEdge {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F))
    (i : ℕ) (hi : i < Γ.length) :
    M.SameEdge ((alignOrient col Γ)[i]'(by simp [alignOrient, hi])) (Γ[i]'hi) := by
  simp only [alignOrient, List.getElem_map]
  split_ifs
  · exact M.sameEdge_refl _
  · exact (M.sameEdge_t2 _).symm

theorem alignOrient_isCycle {M : Map} (hM : M.IsClosed) (col : Fin M.F → Bool)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) : M.IsCycle (alignOrient col Γ) := by
  refine ⟨by rw [alignOrient_length]; exact hΓ.1, ?_, ?_, ?_⟩
  · intro i j hij hsv
    have hi : i.1 < Γ.length := by simpa [alignOrient_length] using i.2
    have hj : j.1 < Γ.length := by simpa [alignOrient_length] using j.2
    have h1 := alignOrient_sameVertex col Γ i.1 hi
    have h2 := alignOrient_sameVertex col Γ j.1 hj
    exact hΓ.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      (h1.symm.trans (hsv.trans h2))
  · intro i j hij hse
    have hi : i.1 < Γ.length := by simpa [alignOrient_length] using i.2
    have hj : j.1 < Γ.length := by simpa [alignOrient_length] using j.2
    have h1 := alignOrient_sameEdge col Γ i.1 hi
    have h2 := alignOrient_sameEdge col Γ j.1 hj
    exact hΓ.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      (h1.symm.trans (hse.trans h2))
  · intro i
    have hi : i.1 < Γ.length := by simpa [alignOrient_length] using i.2
    have h1 := alignOrient_sameVertex_t0 hM col Γ i.1 hi
    have hnext := hΓ.2.2.2 ⟨i.1, hi⟩
    have hmod : (i.1 + 1) % (alignOrient col Γ).length = (i.1 + 1) % Γ.length :=
      congrArg (fun n => (i.1 + 1) % n) (alignOrient_length col Γ)
    have h2 := alignOrient_sameVertex col Γ ((i.1 + 1) % Γ.length) (Nat.mod_lt _ hΓ.1)
    have hge : (alignOrient col Γ)[(i.1 + 1) % (alignOrient col Γ).length]'(Nat.mod_lt _ (Fin.pos i)) =
        (alignOrient col Γ)[(i.1 + 1) % Γ.length]'(by
          have hlen := alignOrient_length col Γ
          have hlt := Nat.mod_lt (i.1 + 1) hΓ.1; omega) := by
      congr 1
    change M.SameVertex (M.t0 ((alignOrient col Γ)[i.1]'i.2)) _
    rw [hge]
    exact h1.trans (hnext.trans h2.symm)

theorem alignOrient_onCycle_iff {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F))
    (z : Fin M.F) : M.OnCycle (alignOrient col Γ) z ↔ M.OnCycle Γ z := by
  constructor
  · rintro ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hi' : i < Γ.length := by simpa [alignOrient_length] using hi
    exact ⟨Γ[i]'hi', List.getElem_mem hi', (alignOrient_sameEdge col Γ i hi').symm.trans hse⟩
  · rintro ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    exact ⟨(alignOrient col Γ)[i]'(by simp [alignOrient, hi]), List.getElem_mem _,
      (alignOrient_sameEdge col Γ i hi).trans hse⟩

theorem alignOrient_sameFaceSide_iff {M : Map} (col : Fin M.F → Bool) (Γ : List (Fin M.F))
    (a b : Fin M.F) : M.SameFaceSide (alignOrient col Γ) a b ↔ M.SameFaceSide Γ a b := by
  have hEq : M.OnCycle (alignOrient col Γ) = M.OnCycle Γ :=
    funext fun z => propext (alignOrient_onCycle_iff col Γ z)
  simp [SameFaceSide, hEq]

theorem reverseCycle_length (M : Map) (Γ : List (Fin M.F)) :
    (M.reverseCycle Γ).length = Γ.length := by
  simp [reverseCycle]

theorem reverseCycle_getElem (M : Map) (Γ : List (Fin M.F)) (r : ℕ) (hr : r < Γ.length) :
    (M.reverseCycle Γ)[r]'(by simp [reverseCycle, hr]) =
      M.t2 (M.t0 (Γ[Γ.length - 1 - r]'(by omega))) := by
  simp [reverseCycle, List.getElem_reverse]

theorem reverseCycle_col {M : Map} {col : Fin M.F → Bool} (hcol : M.IsOrientation col)
    {Γ : List (Fin M.F)} (halign : ∀ g ∈ Γ, col g = true) :
    ∀ g ∈ M.reverseCycle Γ, col g = true := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
  rw [hcol.col_t2_eq_not, hcol.col_t0_eq_not, Bool.not_not]
  exact halign x (List.mem_reverse.mp hx)

theorem reverseCycle_isCycle {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) :
    M.IsCycle (M.reverseCycle Γ) := by
  refine ⟨by rw [reverseCycle_length]; exact hΓ.1, ?_, ?_, ?_⟩
  · intro i j hij hsv
    have hi : i.1 < Γ.length := by simpa [reverseCycle_length] using i.2
    have hj : j.1 < Γ.length := by simpa [reverseCycle_length] using j.2
    change M.SameVertex ((M.reverseCycle Γ)[i.1]'i.2) ((M.reverseCycle Γ)[j.1]'j.2) at hsv
    rw [reverseCycle_getElem M Γ i.1 hi, reverseCycle_getElem M Γ j.1 hj] at hsv
    let i' : Fin Γ.length := ⟨(Γ.length - 1 - i.1 + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩
    let j' : Fin Γ.length := ⟨(Γ.length - 1 - j.1 + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩
    have h1 : M.SameVertex (M.t2 (M.t0 (Γ[Γ.length - 1 - i.1]'(by omega)))) Γ[i'] :=
      (M.sameVertex_t2 _).symm.trans (hΓ.2.2.2 ⟨Γ.length - 1 - i.1, by omega⟩)
    have h2 : M.SameVertex (M.t2 (M.t0 (Γ[Γ.length - 1 - j.1]'(by omega)))) Γ[j'] :=
      (M.sameVertex_t2 _).symm.trans (hΓ.2.2.2 ⟨Γ.length - 1 - j.1, by omega⟩)
    have hne : i' ≠ j' := by
      intro heq
      have hmod : (Γ.length - 1 - i.1 + 1) % Γ.length = (Γ.length - 1 - j.1 + 1) % Γ.length :=
        congrArg Fin.val heq
      have hcalc : ∀ r < Γ.length, (Γ.length - 1 - r + 1) % Γ.length = if r = 0 then 0 else Γ.length - r := by
        intro r hr
        by_cases hr0 : r = 0
        · subst hr0; simp [Nat.sub_add_cancel hΓ.1]
        · have : Γ.length - 1 - r + 1 = Γ.length - r := by omega
          rw [this, ite_eq_right_iff.mpr (fun h => (hr0 h).elim), Nat.mod_eq_of_lt (by omega)]
      rw [hcalc i.1 hi, hcalc j.1 hj] at hmod
      apply hij; apply Fin.ext; split_ifs at hmod <;> omega
    exact hΓ.2.1 i' j' hne (h1.symm.trans (hsv.trans h2))
  · intro i j hij hse
    have hi : i.1 < Γ.length := by simpa [reverseCycle_length] using i.2
    have hj : j.1 < Γ.length := by simpa [reverseCycle_length] using j.2
    change M.SameEdge ((M.reverseCycle Γ)[i.1]'i.2) ((M.reverseCycle Γ)[j.1]'j.2) at hse
    rw [reverseCycle_getElem M Γ i.1 hi, reverseCycle_getElem M Γ j.1 hj] at hse
    have h1 : M.SameEdge (Γ[Γ.length - 1 - i.1]'(by omega))
        (M.t2 (M.t0 (Γ[Γ.length - 1 - i.1]'(by omega)))) :=
      (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)
    have h2 : M.SameEdge (Γ[Γ.length - 1 - j.1]'(by omega))
        (M.t2 (M.t0 (Γ[Γ.length - 1 - j.1]'(by omega)))) :=
      (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)
    exact hΓ.2.2.1 ⟨Γ.length - 1 - i.1, by omega⟩ ⟨Γ.length - 1 - j.1, by omega⟩
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      (h1.trans (hse.trans h2.symm))
  · intro i
    have hi : i.1 < Γ.length := by simpa [reverseCycle_length] using i.2
    have hmod : (i.1 + 1) % (M.reverseCycle Γ).length = (i.1 + 1) % Γ.length :=
      congrArg (fun n => (i.1 + 1) % n) (reverseCycle_length M Γ)
    change M.SameVertex (M.t0 ((M.reverseCycle Γ)[i.1]'i.2))
      ((M.reverseCycle Γ)[(i.1 + 1) % (M.reverseCycle Γ).length]'_)
    rw [reverseCycle_getElem M Γ i.1 hi]
    have hge_rc : (M.reverseCycle Γ)[(i.1 + 1) % (M.reverseCycle Γ).length]'(Nat.mod_lt _ (Fin.pos i)) =
        (M.reverseCycle Γ)[(i.1 + 1) % Γ.length]'(by
          have hlen := reverseCycle_length M Γ
          have hlt := Nat.mod_lt (i.1 + 1) hΓ.1; omega) := by
      congr 1
    rw [hge_rc, reverseCycle_getElem M Γ ((i.1 + 1) % Γ.length) (Nat.mod_lt _ hΓ.1)]
    have hLHS : M.t0 (M.t2 (M.t0 (Γ[Γ.length - 1 - i.1]'(by omega)))) =
        M.t2 (Γ[Γ.length - 1 - i.1]'(by omega)) := by
      rw [hM.t0_t2, hM.t0_t0]
    rw [hLHS]
    have hstep := hΓ.2.2.2 ⟨Γ.length - 1 - (i.1 + 1) % Γ.length, by omega⟩
    have hidx : (Γ.length - 1 - (i.1 + 1) % Γ.length + 1) % Γ.length = Γ.length - 1 - i.1 := by
      by_cases hlast : i.1 + 1 = Γ.length
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel hΓ.1, Nat.mod_self]; omega
      · have hlt : i.1 + 1 < Γ.length := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : Γ.length - 1 - (i.1 + 1) + 1 = Γ.length - 1 - i.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hnext_eq : Γ[(Γ.length - 1 - (i.1 + 1) % Γ.length + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1) =
        Γ[Γ.length - 1 - i.1]'(by omega) := by congr 1
    rw [Fin.getElem_fin] at hstep
    rw [hnext_eq] at hstep
    exact (M.sameVertex_t2 _).symm.trans (hstep.symm.trans (M.sameVertex_t2 _))

theorem reverseCycle_onCycle_iff (M : Map) (Γ : List (Fin M.F)) (z : Fin M.F) :
    M.OnCycle (M.reverseCycle Γ) z ↔ M.OnCycle Γ z := by
  constructor
  · rintro ⟨c, hc, hse⟩
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    exact ⟨x, List.mem_reverse.mp hx, ((M.sameEdge_t0 x).trans (M.sameEdge_t2 _)).trans hse⟩
  · rintro ⟨c, hc, hse⟩
    exact ⟨M.t2 (M.t0 c), List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩,
      ((M.sameEdge_t0 c).trans (M.sameEdge_t2 _)).symm.trans hse⟩

theorem reverseCycle_sameFaceSide_iff (M : Map) (Γ : List (Fin M.F)) (a b : Fin M.F) :
    M.SameFaceSide (M.reverseCycle Γ) a b ↔ M.SameFaceSide Γ a b := by
  have hEq : M.OnCycle (M.reverseCycle Γ) = M.OnCycle Γ :=
    funext fun z => propext (reverseCycle_onCycle_iff M Γ z)
  simp [SameFaceSide, hEq]

theorem reverseCycle_flag_sameFace_t2 {M : Map} (hM : M.IsClosed) (g : Fin M.F) :
    M.SameFace (M.t2 g) (M.t2 (M.t0 g)) := by
  rw [← hM.t0_t2]
  exact M.sameFace_t0 (M.t2 g)

/-! ## 3. Simple flag paths and lifting to `Map.addEdge` -/

theorem FlagPath.sameFaceSide_avoiding {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (hC : M.IsCycle C) {u v : Quot M.vStep} {Q : List (Fin M.F)}
    (hQ : M.FlagPath u v Q)
    (havoid : ∀ f ∈ Q, ∀ c ∈ C, ¬ M.SameVertex c f)
    (havoid_v : ∀ c ∈ C, Quot.mk M.vStep c ≠ v)
    {fu fv : Fin M.F} (hfu : Quot.mk M.vStep fu = u) (hfv : Quot.mk M.vStep fv = v) :
    M.SameFaceSide C fu fv := by
  rcases hQ with ⟨rfl, rfl⟩ | ⟨hpos, h0, hlast, hchain, _, _⟩
  · exact sameFaceSide_of_sameVertex_not_on_cycle hM hC
      (fun c hc h => havoid_v c hc (h.trans hfu)) (hfu.trans hfv.symm)
  · have hstep : ∀ k (hk : k < Q.length), M.SameFaceSide C fu (M.t0 (Q[k]'hk)) := by
      intro k hk
      induction k with
      | zero =>
        have hav0 : ∀ c ∈ C, ¬ M.SameVertex c fu := fun c hc h =>
          havoid _ (List.getElem_mem hpos) c hc (h.trans (hfu.trans h0.symm))
        have h1 := sameFaceSide_of_sameVertex_not_on_cycle hM hC hav0 (hfu.trans h0.symm)
        have h2 : M.SameFaceSide C (Q[0]'hpos) (M.t0 (Q[0]'hpos)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        exact Relation.EqvGen.trans _ _ _ h1 h2
      | succ k ih =>
        have hprev := ih (by omega)
        have hsv : M.SameVertex (M.t0 (Q[k]'(by omega))) (Q[k + 1]'hk) :=
          hchain ⟨k, by omega⟩ hk
        have hav : ∀ c ∈ C, ¬ M.SameVertex c (M.t0 (Q[k]'(by omega))) := fun c hc h =>
          havoid _ (List.getElem_mem hk) c hc (h.trans hsv)
        have h1 := sameFaceSide_of_sameVertex_not_on_cycle hM hC hav hsv
        have h2 : M.SameFaceSide C (Q[k + 1]'hk) (M.t0 (Q[k + 1]'hk)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ h1 h2)
    have hend := hstep (Q.length - 1) (by omega)
    have hav_end : ∀ c ∈ C, ¬ M.SameVertex c (M.t0 (Q[Q.length - 1]'(by omega))) := fun c hc h =>
      havoid_v c hc (h.trans hlast)
    have hfin := sameFaceSide_of_sameVertex_not_on_cycle hM hC hav_end (hlast.trans hfv.symm)
    exact Relation.EqvGen.trans _ _ _ hend hfin

/-- Every flag of a `FlagPath` whose non-final vertices avoid `C` and whose edges avoid `C` lies on
the same side of `C` as any flag at its start vertex `u`. -/
theorem FlagPath.flags_sameFaceSide_start {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (hC : M.IsCycle C) {u v : Quot M.vStep} {Q : List (Fin M.F)}
    (hQ : M.FlagPath u v Q)
    (havoid : ∀ f ∈ Q, ∀ c ∈ C, ¬ M.SameVertex c f)
    {fu : Fin M.F} (hfu : Quot.mk M.vStep fu = u) :
    ∀ f ∈ Q, M.SameFaceSide C fu f := by
  rcases hQ with ⟨rfl, _⟩ | ⟨hpos, h0, _, hchain, _, _⟩
  · intro f hf; simp at hf
  · have hstep : ∀ k (hk : k < Q.length), M.SameFaceSide C fu (Q[k]'hk) := by
      intro k hk
      induction k with
      | zero =>
        have hav0 : ∀ c ∈ C, ¬ M.SameVertex c fu := fun c hc h =>
          havoid _ (List.getElem_mem hpos) c hc (h.trans (hfu.trans h0.symm))
        exact sameFaceSide_of_sameVertex_not_on_cycle hM hC hav0 (hfu.trans h0.symm)
      | succ k ih =>
        have hprev := ih (by omega)
        have h1 : M.SameFaceSide C (Q[k]'(by omega)) (M.t0 (Q[k]'(by omega))) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have hsv : M.SameVertex (M.t0 (Q[k]'(by omega))) (Q[k + 1]'hk) :=
          hchain ⟨k, by omega⟩ hk
        have hav : ∀ c ∈ C, ¬ M.SameVertex c (M.t0 (Q[k]'(by omega))) := fun c hc h =>
          havoid _ (List.getElem_mem hk) c hc (h.trans hsv)
        have h2 := sameFaceSide_of_sameVertex_not_on_cycle hM hC hav hsv
        exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ h1 h2)
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨k, hk, rfl⟩
    exact hstep k hk

end Map

end

/-! ## 4. Standard orientation and positive orientation on `TracedMap` -/

@[expose] public section

namespace TracedMap

/-- A chosen corner flag on `outerFlag`'s face whose `faceStep`-orbit carries `S.sites` in order. -/
noncomputable def outerCorner {S : Society} {R : Rendition} (T : TracedMap S R) : Fin T.map.F :=
  Classical.choose T.outer_appears

/-- The society-compatible sphere orientation on `T.map`: an orientation 2-coloring assigning `true`
to `T.outerCorner` (and hence to every corner of `T.outerCorner`'s `faceStep`-orbit). -/
noncomputable def orient {S : Society} {R : Rendition} (T : TracedMap S R) : Fin T.map.F → Bool :=
  let c := Classical.choose (Map.isOrientable_of_eulerChar_eq_two T.valid.1 T.sphere)
  fun z => if c T.outerCorner then c z else !(c z)

/-- A separating cycle `Γ` is *positively oriented* when aligning its flags to `T.orient = true`
places them on the outer side of `Γ` (matching the orientation of `S.sites` around `outerFlag`). -/
def IsPositivelyOriented {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) : Prop :=
  ∀ g ∈ Map.alignOrient T.orient Γ, T.onOuterSide Γ g

/-- The positively oriented, `T.orient`-aligned copy of a separating cycle `Γ`. -/
noncomputable def posTrace {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) : List (Fin T.map.F) := by
  classical
  exact if T.IsPositivelyOriented Γ then Map.alignOrient T.orient Γ
    else T.map.toMap.reverseCycle (Map.alignOrient T.orient Γ)

/-- The vertex list of a grounded cycle `C`, oriented to match `T.posTrace (T.fullTrace ...)`:
`C.verts` if `fullTrace C` is positively oriented, and `C.verts.reverse` otherwise. -/
noncomputable def orientedVerts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) : List ℕ := by
  classical
  exact if T.IsPositivelyOriented (T.fullTrace hR hG hAv) then C.verts else C.verts.reverse

end TracedMap

end

public section

namespace TracedMap

theorem outerCorner_spec {S : Society} {R : Rendition} (T : TracedMap S R) :
    T.map.SameFace T.outerFlag T.outerCorner ∧
    ∃ pos : Fin S.sites.length → ℕ, StrictMono pos ∧
      (∀ i, pos i < T.map.faceLength T.outerCorner) ∧
      ∀ i, T.map.lab (T.map.faceStep^[pos i] T.outerCorner) = some S.sites[i] :=
  Classical.choose_spec T.outer_appears

theorem orient_isOrientation {S : Society} {R : Rendition} (T : TracedMap S R) :
    T.map.toMap.IsOrientation T.orient := by
  have hc := Classical.choose_spec (Map.isOrientable_of_eulerChar_eq_two T.valid.1 T.sphere)
  intro z
  unfold orient
  cases h0 : Classical.choose (Map.isOrientable_of_eulerChar_eq_two T.valid.1 T.sphere) T.outerCorner
  · have ⟨h1, h2, h3⟩ := hc z
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => h1 (Bool.not_inj h), fun h => h2 (Bool.not_inj h), fun h => h3 (Bool.not_inj h)⟩
  · simp only [↓reduceIte]
    exact hc z

theorem orient_outerCorner {S : Society} {R : Rendition} (T : TracedMap S R) :
    T.orient T.outerCorner = true := by
  unfold orient
  cases h0 : Classical.choose (Map.isOrientable_of_eulerChar_eq_two T.valid.1 T.sphere) T.outerCorner <;> simp

theorem posTrace_isCycle {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) :
    T.map.IsCycle (T.posTrace Γ) := by
  classical
  unfold posTrace
  split_ifs
  · exact Map.alignOrient_isCycle T.valid.1 T.orient hΓ
  · exact Map.reverseCycle_isCycle T.valid.1 (Map.alignOrient_isCycle T.valid.1 T.orient hΓ)

theorem posTrace_orient {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) :
    ∀ g ∈ T.posTrace Γ, T.orient g = true := by
  classical
  unfold posTrace
  split_ifs
  · exact Map.alignOrient_col T.orient_isOrientation Γ
  · exact Map.reverseCycle_col T.orient_isOrientation (Map.alignOrient_col T.orient_isOrientation Γ)

theorem posTrace_onCycle_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) (z : Fin T.map.F) :
    T.map.OnCycle (T.posTrace Γ) z ↔ T.map.OnCycle Γ z := by
  classical
  unfold posTrace
  split_ifs
  · exact Map.alignOrient_onCycle_iff T.orient Γ z
  · exact (Map.reverseCycle_onCycle_iff T.map.toMap _ z).trans (Map.alignOrient_onCycle_iff T.orient Γ z)

theorem posTrace_sameFaceSide_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) (a b : Fin T.map.F) :
    T.map.SameFaceSide (T.posTrace Γ) a b ↔ T.map.SameFaceSide Γ a b := by
  have hEq : T.map.OnCycle (T.posTrace Γ) = T.map.OnCycle Γ :=
    funext fun z => propext (T.posTrace_onCycle_iff Γ z)
  simp [Map.SameFaceSide, hEq]

theorem posTrace_onOuterSide {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ) :
    ∀ g ∈ T.posTrace Γ, T.onOuterSide (T.posTrace Γ) g ∧ T.onDiskSide (T.posTrace Γ) (T.map.t2 g) := by
  classical
  have hAl_cyc := Map.alignOrient_isCycle T.valid.1 T.orient hΓ
  have hAl_col := Map.alignOrient_col T.orient_isOrientation Γ
  have hAl_const := Map.cycle_orientation_constancy T.valid.1 T.orient_isOrientation hAl_cyc hAl_col
  have hside_iff := T.posTrace_sameFaceSide_iff Γ
  have hsep_pos : T.SeparatesCenter (T.posTrace Γ) := fun h => hsep ((hside_iff _ _).mp h)
  have hpos_cyc := T.posTrace_isCycle hΓ
  obtain ⟨_, hsep_e, _⟩ := Map.cycle_two_sides T.valid.1 T.sphere hpos_cyc
  have hmain : ∀ g ∈ T.posTrace Γ, T.onOuterSide Γ g := by
    unfold posTrace
    split_ifs with hpos
    · exact hpos
    · intro g hg
      rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
      have hx' : x ∈ Map.alignOrient T.orient Γ := List.mem_reverse.mp hx
      -- Since `¬ IsPositivelyOriented Γ`, some `y ∈ alignOrient Γ` is NOT on `onOuterSide Γ`,
      -- hence on `onDiskSide Γ`; by constancy, ALL `x ∈ alignOrient Γ` are on `onDiskSide Γ`!
      have hx_disk : T.onDiskSide Γ x := by
        have hnotall : ∃ y ∈ Map.alignOrient T.orient Γ, ¬ T.onOuterSide Γ y := by
          by_contra hall; push Not at hall; exact hpos hall
        obtain ⟨y, hy, hny⟩ := hnotall
        have hy_disk : T.onDiskSide Γ y := (T.two_sides_dichotomy hΓ hsep y).1.resolve_right hny
        have hxy : T.map.SameFaceSide Γ x y :=
          (Map.alignOrient_sameFaceSide_iff T.orient Γ x y).mp (hAl_const x hx' y hy)
        exact Relation.EqvGen.trans _ y _ hxy hy_disk
      -- `t2 (t0 x)` is `SameFace` to `t2 x`, which is on the opposite side of `Γ` from `x`!
      have hsf : T.map.SameFaceSide Γ (T.map.t2 (T.map.t0 x)) (T.map.t2 x) :=
        (Map.sameFace_iff_eqvGen.mp (Map.reverseCycle_flag_sameFace_t2 T.valid.1 x).symm).mono
          fun _ _ h => Or.inl h
      rcases (T.two_sides_dichotomy hΓ hsep (T.map.t2 x)).1 with hd | ho
      · exfalso
        obtain ⟨_, hsep_al, _⟩ := Map.cycle_two_sides T.valid.1 T.sphere hAl_cyc
        exact hsep_al x hx' ((Map.alignOrient_sameFaceSide_iff T.orient Γ x (T.map.t2 x)).mpr
          (Relation.EqvGen.trans _ T.centerFlag _ hx_disk hd.symm))
      · exact Relation.EqvGen.trans _ (T.map.t2 x) _ hsf ho
  intro g hg
  have ho : T.onOuterSide (T.posTrace Γ) g := (hside_iff _ _).mpr (hmain g hg)
  refine ⟨ho, ?_⟩
  rcases (T.two_sides_dichotomy hpos_cyc hsep_pos (T.map.t2 g)).1 with hd | ho2
  · exact hd
  · exfalso
    exact hsep_e g hg (Relation.EqvGen.trans _ T.outerFlag _ ho ho2.symm)

theorem orientedVerts_nodup {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.orientedVerts hR hG hAv).Nodup := by
  classical
  unfold orientedVerts
  split_ifs
  · exact hG.1.2.2.1
  · exact List.nodup_reverse.mpr hG.1.2.2.1

theorem mem_orientedVerts_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) (v : ℕ) :
    v ∈ T.orientedVerts hR hG hAv ↔ v ∈ C.verts := by
  classical
  unfold orientedVerts
  split_ifs
  · rfl
  · exact List.mem_reverse

/-- The vertex labels of `T.posTrace (T.fullTrace hR hG hAv)` appear in cyclic order along
`T.orientedVerts hR hG hAv`. -/
theorem posTrace_fullTrace_verts_cyclicSublist {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    ∃ vs : List ℕ, (T.posTrace (T.fullTrace hR hG hAv)).map T.map.lab = vs.map some ∧
      CyclicSublist vs (T.orientedVerts hR hG hAv) := by
  classical
  let F := T.fullTrace hR hG hAv
  have hFlabs := T.fullTrace_labs hR hG hAv
  have hAl_labs : (Map.alignOrient T.orient F).map T.map.lab = (Rendition.cycleNodes R C).map some := by
    rw [← hFlabs.1]
    apply List.ext_getElem
    · simp [Map.alignOrient, F]
    · intro i h1 h2
      have hi : i < F.length := by simpa [Map.alignOrient] using h1
      simp only [List.getElem_map]
      exact T.valid.lab_eq_of_sameVertex (Map.alignOrient_sameVertex T.orient F i hi)
  unfold posTrace orientedVerts
  split_ifs with hpos
  · refine ⟨Rendition.cycleNodes R C, hAl_labs,
      CyclicSublist.of_sublist (Rendition.cycleNodes_sublist_verts R C)⟩
  · -- `reverseCycle` rotates `(cycleNodes R C).reverse` by `1`!
    let cn := Rendition.cycleNodes R C
    have hcn_len : cn.length = F.length := (T.fullTrace_length hR hG hAv).symm
    have hcn_pos : 0 < cn.length := by
      have := hG.cycleNodes_length_ge_two hR; dsimp only [cn]; omega
    let vs := cn.reverse.rotate (cn.length - 1)
    have hvs_cyc : CyclicSublist vs C.verts.reverse :=
      (CyclicSublist.of_sublist (List.reverse_sublist.mpr (Rendition.cycleNodes_sublist_verts R C))).rotate _
    refine ⟨vs, ?_, hvs_cyc⟩
    apply List.ext_getElem
    · simp [vs, Map.reverseCycle, Map.alignOrient, hcn_len, F]
    · intro r h1 h2
      have hr : r < F.length := by simpa [Map.reverseCycle, Map.alignOrient, F] using h1
      simp only [List.getElem_map]
      rw [Map.reverseCycle_getElem T.map.toMap (Map.alignOrient T.orient F) r
        (by simpa [Map.alignOrient_length] using hr)]
      have hlen_al : (Map.alignOrient T.orient F).length = F.length := Map.alignOrient_length _ _
      let k := F.length - 1 - r
      have hk : k < F.length := by omega
      have hlab1 : T.map.lab (T.map.t2 (T.map.t0 ((Map.alignOrient T.orient F)[k]'(hlen_al ▸ hk)))) =
          T.map.lab (T.map.t0 (F[k]'hk)) := by
        have hsv : T.map.SameVertex (T.map.t2 (T.map.t0 ((Map.alignOrient T.orient F)[k]'(hlen_al ▸ hk))))
            (T.map.t0 (F[k]'hk)) :=
          (T.map.toMap.sameVertex_t2 _).symm.trans (Map.alignOrient_sameVertex_t0 T.valid.1 T.orient F k hk)
        exact T.valid.lab_eq_of_sameVertex hsv
      have hlab_next := hFlabs.2 ⟨k, hk⟩
      simp only [Fin.getElem_fin] at hlab_next
      have hF_lab : ∀ m (hm : m < F.length), T.map.lab (F[m]'hm) = some (cn[m]'(hcn_len.symm ▸ hm)) := by
        intro m hm
        have h := congrArg (fun l => l[m]?) hFlabs.1
        change (F.map T.map.lab)[m]? = (cn.map some)[m]? at h
        rw [List.getElem?_eq_getElem (by simp [hm]),
          List.getElem?_eq_getElem (by simp [hcn_len, hm])] at h
        simpa [List.getElem_map] using Option.some.inj h
      have hget_al : (Map.alignOrient T.orient F)[(Map.alignOrient T.orient F).length - 1 - r]'(by omega) =
          (Map.alignOrient T.orient F)[k]'(hlen_al ▸ hk) := by congr 1; omega
      rw [hget_al, hlab1]
      change T.map.lab (T.map.t0 ((T.fullTrace hR hG hAv)[k]'hk)) = _
      rw [hlab_next]
      change T.map.lab (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))) = _
      rw [hF_lab ((k + 1) % F.length) (Nat.mod_lt _ (by omega))]
      congr 1
      -- Show `cn[(k + 1) % F.length] = vs[r]`.
      dsimp only [vs]
      rw [List.getElem_rotate, List.getElem_reverse]
      congr 1
      have hr_cn : r < cn.length := hcn_len.symm ▸ hr
      by_cases hr0 : r = 0
      · subst hr0
        have hk_eq : k + 1 = F.length := by omega
        rw [hk_eq, Nat.mod_self, List.length_reverse]
        have : (0 + (cn.length - 1)) % cn.length = cn.length - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
      · have hmod1 : (k + 1) % F.length = F.length - r := by
          have : k + 1 = F.length - r := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (r + (cn.length - 1)) % cn.length = r - 1 := by
          have : r + (cn.length - 1) = (r - 1) + cn.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [List.length_reverse, hmod1, hmod2]; omega

end TracedMap

end

/-! ## 5. Annulus three-path cyclic-order theorem -/

section AnnulusThreePaths

/-- Helper: in `M.addEdge x y`, `oldFlag` preserves `SameEdge`. -/
private theorem addEdge_sameEdge_old_iff {M : Map} (x y u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b →
        (if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) =
        (if hb : b.1 < M.F then some (Quot.mk M.eStep ⟨b.1, hb⟩) else none) := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
          simp only [Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
        · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
          simp only [Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
        · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
        · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
        · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
    have heq := eqvGen_cls_eq (fun a : Fin M'.F =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none) hinv
      (Map.sameEdge_iff_eqvGen.mp h)
    simp only [Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    exact Quot.eqvGen_sound (eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old a).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm))
      (Map.sameEdge_iff_eqvGen.mp h))

/-- In `M.addEdge x y`, `newFlag1` is not `SameEdge` to any `oldFlag u`. -/
private theorem addEdge_not_sameEdge_new1_old {M : Map} (x y u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge M.newFlag1 (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b →
      decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
        simp [Map.oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
        simp [Map.oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  have heq := eqvGen_cls_eq (fun a : Fin M'.F => decide (a.1 < M.F)) hinv
    (Map.sameEdge_iff_eqvGen.mp h)
  simp [Map.newFlag1, Map.oldFlag, u.2] at heq

/-- Explicit orientation extension across `M.addEdge x y` when `col x = true`. -/
private def extendOrient {M : Map} {x y : Fin M.F} (col : Fin M.F → Bool) : Fin (M.addEdge x y).F → Bool :=
  fun z =>
    if h : z.1 < M.F then col ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 3 then false
    else true

private theorem extendOrient_isOrientation {M : Map} (hM : M.IsClosed) {col : Fin M.F → Bool}
    (hcol : M.IsOrientation col) {x y : Fin M.F} (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    (hcx : col x = true) :
    (M.addEdge x y).IsOrientation (extendOrient (x := x) (y := y) col) := by
  have hM' : (M.addEdge x y).IsClosed := Map.addEdge_isClosed hM hxy hne
  have hcy : col y = true := by
    obtain ⟨k, rfl⟩ := hxy
    exact (hcol.col_faceStep_iterate x k).trans hcx
  have hct1x : col (M.t1 x) = false := by rw [hcol.col_t1_eq_not, hcx]; rfl
  have hct1y : col (M.t1 y) = false := by rw [hcol.col_t1_eq_not, hcy]; rfl
  have ht1_x : (M.addEdge x y).t1 (M.oldFlag x) = M.newFlag0 := by
    rw [← Map.addEdge_t1_new0 M x y, hM'.t1_t1]
  have ht1_t1x : (M.addEdge x y).t1 (M.oldFlag (M.t1 x)) = M.newFlag2 := by
    rw [← Map.addEdge_t1_new2 M x y, hM'.t1_t1]
  have ht1_y : (M.addEdge x y).t1 (M.oldFlag y) = M.newFlag3 := by
    rw [← Map.addEdge_t1_new3 M x y, hM'.t1_t1]
  have ht1_t1y : (M.addEdge x y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
    rw [← Map.addEdge_t1_new1 M x y, hM'.t1_t1]
  have ht1_other : ∀ u : Fin M.F, u ≠ x → u ≠ M.t1 x → u ≠ y → u ≠ M.t1 y →
      (M.addEdge x y).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := fun u h1 h2 h3 h4 => by
    simp [Map.addEdge, Map.oldFlag, u.2, h1, h2, h3, h4]
  have hc_old : ∀ u : Fin M.F, extendOrient (x := x) (y := y) col (M.oldFlag u) = col u := fun u => by
    simp [extendOrient, Map.oldFlag, u.2]
  have hc0 : extendOrient (x := x) (y := y) col M.newFlag0 = false := by
    simp [extendOrient, Map.newFlag0]
  have hc1 : extendOrient (x := x) (y := y) col M.newFlag1 = true := by
    simp [extendOrient, Map.newFlag1]
  have hc2 : extendOrient (x := x) (y := y) col M.newFlag2 = true := by
    simp [extendOrient, Map.newFlag2]
  have hc3 : extendOrient (x := x) (y := y) col M.newFlag3 = false := by
    simp [extendOrient, Map.newFlag3]
  intro z
  refine ⟨?_, ?_, ?_⟩
  · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [show (M.addEdge x y).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) from M.extT0_old u,
        hc_old, hc_old]
      exact (hcol u).1
    · rw [show (M.addEdge x y).t0 M.newFlag0 = M.newFlag1 from M.extT0_new0, hc1, hc0]; decide
    · rw [show (M.addEdge x y).t0 M.newFlag1 = M.newFlag0 from M.extT0_new1, hc0, hc1]; decide
    · rw [show (M.addEdge x y).t0 M.newFlag2 = M.newFlag3 from M.extT0_new2, hc3, hc2]; decide
    · rw [show (M.addEdge x y).t0 M.newFlag3 = M.newFlag2 from M.extT0_new3, hc2, hc3]; decide
  · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = x
      · subst h1; rw [ht1_x, hc0, hc_old, hcx]; decide
      · by_cases h2 : u = M.t1 x
        · subst h2; rw [ht1_t1x, hc2, hc_old, hct1x]; decide
        · by_cases h3 : u = y
          · subst h3; rw [ht1_y, hc3, hc_old, hcy]; decide
          · by_cases h4 : u = M.t1 y
            · subst h4; rw [ht1_t1y, hc1, hc_old, hct1y]; decide
            · rw [ht1_other u h1 h2 h3 h4, hc_old, hc_old]
              exact (hcol u).2.1
    · rw [Map.addEdge_t1_new0, hc_old, hc0, hcx]; decide
    · rw [Map.addEdge_t1_new1, hc_old, hc1, hct1y]; decide
    · rw [Map.addEdge_t1_new2, hc_old, hc2, hct1x]; decide
    · rw [Map.addEdge_t1_new3, hc_old, hc3, hcy]; decide
  · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [show (M.addEdge x y).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) from M.extT2_old u,
        hc_old, hc_old]
      exact (hcol u).2.2
    · rw [show (M.addEdge x y).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0, hc2, hc0]; decide
    · rw [show (M.addEdge x y).t2 M.newFlag1 = M.newFlag3 from M.extT2_new1, hc3, hc1]; decide
    · rw [show (M.addEdge x y).t2 M.newFlag2 = M.newFlag0 from M.extT2_new2, hc0, hc2]; decide
    · rw [show (M.addEdge x y).t2 M.newFlag3 = M.newFlag1 from M.extT2_new3, hc1, hc3]; decide

/-- Reverse a `FlagPath` from `u` to `v` into a `FlagPath` from `v` to `u`, using `g ↦ M.t2 (M.t0 g)`. -/
private def reverseFlagPath (M : Map) (Q : List (Fin M.F)) : List (Fin M.F) :=
  Q.reverse.map fun g => M.t2 (M.t0 g)

private theorem reverseFlagPath_isFlagPath {M : Map} (hM : M.IsClosed) {u v : Quot M.vStep}
    {Q : List (Fin M.F)} (hQ : M.FlagPath u v Q) :
    M.FlagPath v u (reverseFlagPath M Q) := by
  rcases hQ with ⟨rfl, rfl⟩ | ⟨hpos, h0, hlast, hchain, hnd, hnev⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    have hlen : (reverseFlagPath M Q).length = Q.length := by simp [reverseFlagPath]
    have hget : ∀ r (hr : r < Q.length),
        (reverseFlagPath M Q)[r]'(hlen.symm ▸ hr) = M.t2 (M.t0 (Q[Q.length - 1 - r]'(by omega))) := by
      intro r hr; simp [reverseFlagPath, List.getElem_reverse]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hget 0 hpos]
      exact (M.sameVertex_t2 _).symm.trans hlast
    · have hl : (reverseFlagPath M Q).length - 1 = Q.length - 1 := by omega
      have hidx : (reverseFlagPath M Q)[(reverseFlagPath M Q).length - 1]'(by omega) =
          (reverseFlagPath M Q)[Q.length - 1]'(by omega) := by congr 1
      rw [hidx, hget (Q.length - 1) (by omega), hM.t0_t2, hM.t0_t0]
      have h0eq : Q[Q.length - 1 - (Q.length - 1)]'(by omega) = Q[0]'hpos := by congr 1; omega
      rw [h0eq]
      exact (M.sameVertex_t2 _).symm.trans h0
    · intro i hi
      have hiQ : i.1 < Q.length := by omega
      have hi1Q : i.1 + 1 < Q.length := by omega
      change M.SameVertex (M.t0 ((reverseFlagPath M Q)[i.1]'i.2))
        ((reverseFlagPath M Q)[i.1 + 1]'hi)
      rw [hget i.1 hiQ, hget (i.1 + 1) hi1Q, hM.t0_t2, hM.t0_t0]
      have hprev := hchain ⟨Q.length - 1 - (i.1 + 1), by omega⟩ (by dsimp only; omega)
      have heq : Q.length - 1 - (i.1 + 1) + 1 = Q.length - 1 - i.1 := by omega
      have hget_eq : Q[Q.length - 1 - (i.1 + 1) + 1]'(by omega) = Q[Q.length - 1 - i.1]'(by omega) := by
        congr 1
      rw [hget_eq] at hprev
      exact (M.sameVertex_t2 _).symm.trans (hprev.symm.trans (M.sameVertex_t2 _))
    · intro i j hij hsv
      have hiQ : i.1 < Q.length := by omega
      have hjQ : j.1 < Q.length := by omega
      change M.SameVertex ((reverseFlagPath M Q)[i.1]'i.2) ((reverseFlagPath M Q)[j.1]'j.2) at hsv
      rw [hget i.1 hiQ, hget j.1 hjQ] at hsv
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
        have h1 : M.SameVertex (M.t2 (M.t0 (Q[Q.length - 1 - i.1]'(by omega))))
            (M.t0 (Q[Q.length - 1]'(by omega))) := by
          have hq : Q[Q.length - 1 - i.1]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
          rw [hq]; exact (M.sameVertex_t2 _).symm
        have h2 := hchain ⟨Q.length - 1 - j.1, by omega⟩ (by dsimp only; omega)
        have hv_eq : Quot.mk M.vStep (Q[Q.length - 1 - j.1 + 1]'(by omega)) = v :=
          (h2.symm.trans ((M.sameVertex_t2 _).trans (hsv.symm.trans h1))).trans hlast
        exact hnev ⟨Q.length - 1 - j.1 + 1, by omega⟩ hv_eq
      · by_cases hj0 : j.1 = 0
        · have h1 : M.SameVertex (M.t2 (M.t0 (Q[Q.length - 1 - j.1]'(by omega))))
              (M.t0 (Q[Q.length - 1]'(by omega))) := by
            have hq : Q[Q.length - 1 - j.1]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
            rw [hq]; exact (M.sameVertex_t2 _).symm
          have h2 := hchain ⟨Q.length - 1 - i.1, by omega⟩ (by dsimp only; omega)
          have hv_eq : Quot.mk M.vStep (Q[Q.length - 1 - i.1 + 1]'(by omega)) = v :=
            (h2.symm.trans ((M.sameVertex_t2 _).trans (hsv.trans h1))).trans hlast
          exact hnev ⟨Q.length - 1 - i.1 + 1, by omega⟩ hv_eq
        · have h1 := hchain ⟨Q.length - 1 - i.1, by omega⟩ (by dsimp only; omega)
          have h2 := hchain ⟨Q.length - 1 - j.1, by omega⟩ (by dsimp only; omega)
          have hsame : M.SameVertex (Q[Q.length - 1 - i.1 + 1]'(by omega))
              (Q[Q.length - 1 - j.1 + 1]'(by omega)) :=
            h1.symm.trans ((M.sameVertex_t2 _).trans (hsv.trans ((M.sameVertex_t2 _).symm.trans h2)))
          exact hnd ⟨Q.length - 1 - i.1 + 1, by omega⟩ ⟨Q.length - 1 - j.1 + 1, by omega⟩
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
            hsame
    · intro i heq
      have hiQ : i.1 < Q.length := by omega
      change Quot.mk M.vStep ((reverseFlagPath M Q)[i.1]'i.2) = u at heq
      rw [hget i.1 hiQ] at heq
      by_cases hi0 : i.1 = 0
      · have h1 : Q.length - 1 - i.1 = Q.length - 1 := by omega
        have hlast' : Quot.mk M.vStep (M.t0 (Q[Q.length - 1 - i.1]'(by omega))) = v := by
          simpa [h1] using hlast
        have huv : u = v := heq.symm.trans ((M.sameVertex_t2 _).symm.trans hlast')
        exact hnev ⟨0, hpos⟩ (h0.trans huv)
      · have h1 := hchain ⟨Q.length - 1 - i.1, by omega⟩ (by dsimp only; omega)
        have hsame : M.SameVertex (Q[Q.length - 1 - i.1 + 1]'(by omega)) (Q[0]'hpos) :=
          h1.symm.trans ((M.sameVertex_t2 _).trans (heq.trans h0.symm))
        exact hnd ⟨Q.length - 1 - i.1 + 1, by omega⟩ ⟨0, hpos⟩
          (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          hsame

/-- Helper: build the backward subarc along a simple cycle `Γ` from index `p₀` to `p₁` (`p₀ ≠ p₁`),
using `g ↦ M.t2 (M.t0 g)`. Its length is the backward cyclic distance `d = (p₀ + L - p₁) % L > 0`,
and its `r`-th flag is `M.t2 (M.t0 Γ[(p₀ + L - 1 - r) % L])`. -/
private def backwardCycleArc (M : Map) (Γ : List (Fin M.F)) (p₀ p₁ : Fin Γ.length) :
    List (Fin M.F) :=
  let L := Γ.length
  let d := (p₀.1 + L - p₁.1) % L
  List.ofFn fun r : Fin d =>
    M.t2 (M.t0 (Γ[(p₀.1 + L - 1 - r.1) % L]'(Nat.mod_lt _ (Fin.pos p₀))))

private theorem backwardCycleArc_props {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)}
    (hΓ : M.IsCycle Γ) {p₀ p₁ : Fin Γ.length} (hne : p₀ ≠ p₁) :
    let A := backwardCycleArc M Γ p₀ p₁
    let d := (p₀.1 + Γ.length - p₁.1) % Γ.length
    0 < d ∧ A.length = d ∧
    (∀ r (hr : r < d), A[r]'(by simp [A, d, backwardCycleArc, hr]) =
      M.t2 (M.t0 (Γ[(p₀.1 + Γ.length - 1 - r) % Γ.length]'(Nat.mod_lt _ hΓ.1)))) ∧
    (∀ r (hr : r < d), M.SameVertex (A[r]'(by simp [A, d, backwardCycleArc, hr]))
      (Γ[(p₀.1 + Γ.length - r) % Γ.length]'(Nat.mod_lt _ hΓ.1))) ∧
    (∀ hd0 : 0 < A.length, M.SameVertex (A[0]'hd0) Γ[p₀]) ∧
    (∀ hdl : d - 1 < A.length, M.SameVertex (M.t0 (A[d - 1]'hdl)) Γ[p₁]) ∧
    (∀ r (hr : r + 1 < d),
      M.SameVertex (M.t0 (A[r]'(by simp [A, d, backwardCycleArc]; omega)))
        (A[r + 1]'(by simp [A, d, backwardCycleArc, hr]))) ∧
    (∀ i j : Fin d, i ≠ j →
      ¬ M.SameVertex (A[i.1]'(by simp [A, d, backwardCycleArc, i.2]))
        (A[j.1]'(by simp [A, d, backwardCycleArc, j.2]))) ∧
    (∀ i j : Fin d, i ≠ j →
      ¬ M.SameEdge (A[i.1]'(by simp [A, d, backwardCycleArc, i.2]))
        (A[j.1]'(by simp [A, d, backwardCycleArc, j.2]))) ∧
    (∀ r (hr : r < d), ¬ M.SameVertex (A[r]'(by simp [A, d, backwardCycleArc, hr])) Γ[p₁]) ∧
    (∀ f ∈ A, ∃ g ∈ Γ, f = M.t2 (M.t0 g)) := by
  intro A d
  have hL : 0 < Γ.length := hΓ.1
  have hd_pos : 0 < d := by
    dsimp only [d]
    by_cases hle : p₁.1 ≤ p₀.1
    · have : p₀.1 + Γ.length - p₁.1 = (p₀.1 - p₁.1) + Γ.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : p₀.1 ≠ p₁.1 := fun h => hne (Fin.ext h)
      omega
    · have := p₀.2; have := p₁.2
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd_lt : d < Γ.length := Nat.mod_lt _ hL
  have hd_eq : d = if p₁.1 ≤ p₀.1 then p₀.1 - p₁.1 else p₀.1 + Γ.length - p₁.1 := by
    dsimp only [d]
    split_ifs with hle
    · have : p₀.1 + Γ.length - p₁.1 = (p₀.1 - p₁.1) + Γ.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have := p₀.2; have := p₁.2
      exact Nat.mod_eq_of_lt (by omega)
  have hlen : A.length = d := by simp [A, d, backwardCycleArc]
  have hget : ∀ r (hr : r < d), A[r]'(by simp [A, d, backwardCycleArc, hr]) =
      M.t2 (M.t0 (Γ[(p₀.1 + Γ.length - 1 - r) % Γ.length]'(Nat.mod_lt _ hL))) := fun r hr => by
    simp [A, backwardCycleArc]
  have hmod_step : ∀ r < d, ((p₀.1 + Γ.length - 1 - r) % Γ.length + 1) % Γ.length = (p₀.1 + Γ.length - r) % Γ.length := by
    intro r hr
    rw [Nat.mod_add_mod]
    have : p₀.1 + Γ.length - 1 - r + 1 = p₀.1 + Γ.length - r := by omega
    rw [this]
  have hsv_at : ∀ r (hr : r < d), M.SameVertex (A[r]'(by simp [A, d, backwardCycleArc, hr]))
      (Γ[(p₀.1 + Γ.length - r) % Γ.length]'(Nat.mod_lt _ hL)) := by
    intro r hr
    rw [hget r hr]
    have hstep := hΓ.2.2.2 ⟨(p₀.1 + Γ.length - 1 - r) % Γ.length, Nat.mod_lt _ hL⟩
    have hidx : ((p₀.1 + Γ.length - 1 - r) % Γ.length + 1) % Γ.length = (p₀.1 + Γ.length - r) % Γ.length := hmod_step r hr
    have hge : Γ[((p₀.1 + Γ.length - 1 - r) % Γ.length + 1) % Γ.length]'(Nat.mod_lt _ hL) =
        Γ[(p₀.1 + Γ.length - r) % Γ.length]'(Nat.mod_lt _ hL) := by congr 1
    rw [Fin.getElem_fin] at hstep
    rw [hge] at hstep
    exact (M.sameVertex_t2 _).symm.trans hstep
  have hinj_mod : ∀ a b : ℕ, a ≤ d → b ≤ d → a < Γ.length → b < Γ.length →
      (p₀.1 + Γ.length - a) % Γ.length = (p₀.1 + Γ.length - b) % Γ.length → a = b := by
    intro a b _ _ ha hb heq
    have hcalc : ∀ t < Γ.length, (p₀.1 + Γ.length - t) % Γ.length = if t ≤ p₀.1 then p₀.1 - t else p₀.1 + Γ.length - t := by
      intro t ht
      split_ifs with hle
      · have : p₀.1 + Γ.length - t = (p₀.1 - t) + Γ.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hcalc a ha, hcalc b hb] at heq
    split_ifs at heq <;> omega
  have hmod_end : (p₀.1 + Γ.length - d) % Γ.length = p₁.1 := by
    rw [hd_eq]
    split_ifs with hle
    · have : p₀.1 + Γ.length - (p₀.1 - p₁.1) = p₁.1 + Γ.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p₁.2]
    · have : p₀.1 + Γ.length - (p₀.1 + Γ.length - p₁.1) = p₁.1 := by omega
      rw [this, Nat.mod_eq_of_lt p₁.2]
  refine ⟨hd_pos, hlen, hget, hsv_at, fun _ => ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hsv_at 0 hd_pos
    have hmod0 : (p₀.1 + Γ.length - 0) % Γ.length = p₀.1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p₀.2]
    have hge : Γ[(p₀.1 + Γ.length - 0) % Γ.length]'(Nat.mod_lt _ hL) = Γ[p₀] := by congr 1
    exact h0.trans (hge ▸ M.sameVertex_refl _)
  · rw [hget (d - 1) (by omega), hM.t0_t2, hM.t0_t0]
    have hsub : p₀.1 + Γ.length - 1 - (d - 1) = p₀.1 + Γ.length - d := by omega
    have hge : Γ[(p₀.1 + Γ.length - 1 - (d - 1)) % Γ.length]'(Nat.mod_lt _ hL) = Γ[p₁] := by
      congr 1; rw [hsub, hmod_end]
    exact (M.sameVertex_t2 _).symm.trans (hge ▸ M.sameVertex_refl _)
  · intro r hr
    rw [hget r (by omega), hM.t0_t2, hM.t0_t0]
    have hsub : p₀.1 + Γ.length - 1 - r = p₀.1 + Γ.length - (r + 1) := by omega
    have hge : Γ[(p₀.1 + Γ.length - 1 - r) % Γ.length]'(Nat.mod_lt _ hL) =
        Γ[(p₀.1 + Γ.length - (r + 1)) % Γ.length]'(Nat.mod_lt _ hL) := by congr 1; rw [hsub]
    exact ((M.sameVertex_t2 _).symm.trans (hge ▸ M.sameVertex_refl _)).trans (hsv_at (r + 1) hr).symm
  · intro i j hij hsv
    have h1 := hsv_at i.1 i.2
    have h2 := hsv_at j.1 j.2
    have hne_fin : (⟨(p₀.1 + Γ.length - i.1) % Γ.length, Nat.mod_lt _ hL⟩ : Fin Γ.length) ≠
        ⟨(p₀.1 + Γ.length - j.1) % Γ.length, Nat.mod_lt _ hL⟩ := by
      intro heq
      exact hij (Fin.ext (hinj_mod i.1 j.1 (le_of_lt i.2) (le_of_lt j.2)
        (lt_trans i.2 hd_lt) (lt_trans j.2 hd_lt) (congrArg Fin.val heq)))
    exact hΓ.2.1 _ _ hne_fin (h1.symm.trans (hsv.trans h2))
  · intro i j hij hse
    rw [hget i.1 i.2, hget j.1 j.2] at hse
    have h1 : M.SameEdge (Γ[(p₀.1 + Γ.length - 1 - i.1) % Γ.length]'(Nat.mod_lt _ hL))
        (M.t2 (M.t0 (Γ[(p₀.1 + Γ.length - 1 - i.1) % Γ.length]'(Nat.mod_lt _ hL)))) :=
      (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)
    have h2 : M.SameEdge (Γ[(p₀.1 + Γ.length - 1 - j.1) % Γ.length]'(Nat.mod_lt _ hL))
        (M.t2 (M.t0 (Γ[(p₀.1 + Γ.length - 1 - j.1) % Γ.length]'(Nat.mod_lt _ hL)))) :=
      (M.sameEdge_t0 _).trans (M.sameEdge_t2 _)
    have hne_fin : (⟨(p₀.1 + Γ.length - 1 - i.1) % Γ.length, Nat.mod_lt _ hL⟩ : Fin Γ.length) ≠
        ⟨(p₀.1 + Γ.length - 1 - j.1) % Γ.length, Nat.mod_lt _ hL⟩ := by
      intro heq
      have hmod := congrArg Fin.val heq; dsimp only at hmod
      have hsub1 : p₀.1 + Γ.length - 1 - i.1 = p₀.1 + Γ.length - (i.1 + 1) := by omega
      have hsub2 : p₀.1 + Γ.length - 1 - j.1 = p₀.1 + Γ.length - (j.1 + 1) := by omega
      rw [hsub1, hsub2] at hmod
      have heq1 := hinj_mod (i.1 + 1) (j.1 + 1) i.2 j.2 (by omega) (by omega) hmod
      exact hij (Fin.ext (by omega))
    exact hΓ.2.2.1 _ _ hne_fin (h1.trans (hse.trans h2.symm))
  · intro r hr hsv
    have h1 := hsv_at r hr
    have hne_fin : (⟨(p₀.1 + Γ.length - r) % Γ.length, Nat.mod_lt _ hL⟩ : Fin Γ.length) ≠ p₁ := by
      intro heq
      have hmod : (p₀.1 + Γ.length - r) % Γ.length = (p₀.1 + Γ.length - d) % Γ.length := (congrArg Fin.val heq).trans hmod_end.symm
      have := hinj_mod r d (le_of_lt hr) (le_refl d) (lt_trans hr hd_lt) hd_lt hmod
      omega
    exact hΓ.2.1 _ _ hne_fin (h1.symm.trans hsv)
  · intro f hf
    rcases List.mem_ofFn.mp hf with ⟨r, rfl⟩
    exact ⟨Γ[(p₀.1 + Γ.length - 1 - r.1) % Γ.length]'(Nat.mod_lt _ hL), List.getElem_mem _, rfl⟩

/-- When `CyclicBetween p₀ p₁ p₂`, `p₂` is avoided by every vertex of `backwardCycleArc M Γ p₀ p₁`. -/
private theorem backwardCycleArc_avoids_of_cyclicBetween {M : Map} (hM : M.IsClosed)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {p₀ p₁ p₂ : Fin Γ.length}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (hcb : CyclicBetween p₀.1 p₁.1 p₂.1) :
    let A := backwardCycleArc M Γ p₀ p₁
    ∀ f ∈ A, ¬ M.SameVertex f Γ[p₂] := by
  intro A f hf hsv
  rcases List.mem_iff_getElem.mp hf with ⟨r, hr, rfl⟩
  let L := Γ.length
  let d := (p₀.1 + L - p₁.1) % L
  have hL : 0 < L := hΓ.1
  have hr' : r < d := by simpa [A, backwardCycleArc] using hr
  have hprops := backwardCycleArc_props hM hΓ h01
  have hsv_r := hprops.2.2.2.1 r hr'
  have hidx_eq : (p₀.1 + L - r) % L = p₂.1 := by
    by_contra hne
    exact hΓ.2.1 ⟨(p₀.1 + L - r) % L, Nat.mod_lt _ hL⟩ p₂ (fun h => hne (congrArg Fin.val h))
      (hsv_r.symm.trans hsv)
  have hd_lt : d < L := Nat.mod_lt _ hL
  have hcb_mod := (cyclicBetween_iff_mod p₀.2 p₁.2 p₂.2 (fun h => h01 (Fin.ext h))).mp hcb
  -- Compute `(p₂ + L - p₀) % L` and `(p₁ + L - p₀) % L` vs `r` and `d`!
  have hd_val : d = if p₁.1 ≤ p₀.1 then p₀.1 - p₁.1 else p₀.1 + L - p₁.1 := by
    dsimp only [d]
    split_ifs with hle
    · have : p₀.1 + L - p₁.1 = (p₀.1 - p₁.1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hr_val : (p₀.1 + L - r) % L = if r ≤ p₀.1 then p₀.1 - r else p₀.1 + L - r := by
    split_ifs with hle
    · have : p₀.1 + L - r = (p₀.1 - r) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have h02' : p₀.1 ≠ p₂.1 := fun h => h02 (Fin.ext h)
  have h12' : p₁.1 ≠ p₂.1 := fun h => h12 (Fin.ext h)
  have h01' : p₀.1 ≠ p₁.1 := fun h => h01 (Fin.ext h)
  rw [hr_val] at hidx_eq
  unfold CyclicBetween at hcb
  split_ifs at hcb hd_val hidx_eq <;> omega

/-- Helper: in `M' := M.addEdge x y`, if `P` is a simple cycle `Γ'` built from `newFlag1` plus
three old-flag chains `L₁` (`s₀ → t₀`), `L₂` (`t₀ → t₁`), `L₃` (`t₁ → s₁`), prove `M'.IsCycle Γ'`. -/
private theorem isCycle_of_concat_four {M : Map} (_hM : M.IsClosed)
    (e0 : Fin M.F) (L₁ L₂ L₃ : List (Fin M.F))
    (hL2_pos : 0 < L₂.length)
    (h1_v : ∀ i : Fin L₁.length, ∀ hi : i.1 + 1 < L₁.length, M.SameVertex (M.t0 L₁[i]) (L₁[i.1 + 1]'hi))
    (h2_v : ∀ i : Fin L₂.length, ∀ hi : i.1 + 1 < L₂.length, M.SameVertex (M.t0 L₂[i]) (L₂[i.1 + 1]'hi))
    (h3_v : ∀ i : Fin L₃.length, ∀ hi : i.1 + 1 < L₃.length, M.SameVertex (M.t0 L₃[i]) (L₃[i.1 + 1]'hi))
    (h_e0_end : ∀ h1 : 0 < L₁.length, M.SameVertex (M.t0 e0) (L₁[0]'h1))
    (h_e0_to2 : L₁ = [] → M.SameVertex (M.t0 e0) (L₂[0]'hL2_pos))
    (h_1_to2 : ∀ h1 : 0 < L₁.length, M.SameVertex (M.t0 (L₁[L₁.length - 1]'(by omega))) (L₂[0]'hL2_pos))
    (h_2_to3 : ∀ h3 : 0 < L₃.length, M.SameVertex (M.t0 (L₂[L₂.length - 1]'(by omega))) (L₃[0]'h3))
    (h_2_toe0 : L₃ = [] → M.SameVertex (M.t0 (L₂[L₂.length - 1]'(by omega))) e0)
    (h_3_toe0 : ∀ h3 : 0 < L₃.length, M.SameVertex (M.t0 (L₃[L₃.length - 1]'(by omega))) e0)
    (hnd_v : (e0 :: (L₁ ++ L₂ ++ L₃)).Pairwise (fun a b => ¬ M.SameVertex a b))
    (hnd_e : (e0 :: (L₁ ++ L₂ ++ L₃)).Pairwise (fun a b => ¬ M.SameEdge a b)) :
    M.IsCycle (e0 :: (L₁ ++ L₂ ++ L₃)) := by
  let Γ := e0 :: (L₁ ++ L₂ ++ L₃)
  have hpw_to_ne : ∀ {R : Fin M.F → Fin M.F → Prop} (_ : ∀ a b, R a b → R b a),
      Γ.Pairwise (fun a b => ¬ R a b) →
      ∀ i j : Fin Γ.length, i ≠ j → ¬ R Γ[i] Γ[j] := by
    intro R hsym hpw i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
    · exact fun h => List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hgt (hsym _ _ h)
  refine ⟨by simp [Γ], hpw_to_ne (fun _ _ h => h.symm) hnd_v,
    hpw_to_ne (fun _ _ h => h.symm) hnd_e, ?_⟩
  intro idx
  have hΓ_len : Γ.length = 1 + L₁.length + L₂.length + L₃.length := by
    simp [Γ]; omega
  -- Helper getElem lemmas on `Γ = e0 :: (L₁ ++ L₂ ++ L₃)`.
  have hget0 : Γ[0]'(by omega) = e0 := rfl
  have hget1 : ∀ k (hk : k < L₁.length), Γ[1 + k]'(by omega) = L₁[k]'hk := fun k hk => by
    have h1 : 1 + k = k + 1 := by omega
    have hge : Γ[1 + k]'(by omega) = Γ[k + 1]'(by omega) := by congr 1
    rw [hge]
    simp only [Γ, List.getElem_cons_succ, List.append_assoc, List.getElem_append_left hk]
  have hget2 : ∀ k (hk : k < L₂.length), Γ[1 + L₁.length + k]'(by omega) = L₂[k]'hk := fun k hk => by
    have h1 : 1 + L₁.length + k = (L₁.length + k) + 1 := by omega
    have hge : Γ[1 + L₁.length + k]'(by omega) = Γ[(L₁.length + k) + 1]'(by omega) := by congr 1
    rw [hge]
    simp only [Γ, List.getElem_cons_succ, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : L₁.length + k - L₁.length = k := by omega
    simp only [hsub, List.getElem_append_left hk]
  have hget3 : ∀ k (hk : k < L₃.length), Γ[1 + L₁.length + L₂.length + k]'(by omega) = L₃[k]'hk := fun k hk => by
    have h1 : 1 + L₁.length + L₂.length + k = (L₁.length + L₂.length + k) + 1 := by omega
    have hge : Γ[1 + L₁.length + L₂.length + k]'(by omega) = Γ[(L₁.length + L₂.length + k) + 1]'(by omega) := by congr 1
    rw [hge]
    simp only [Γ, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    have hsub : L₁.length + L₂.length + k - (L₁ ++ L₂).length = k := by simp
    simp only [hsub]
  by_cases hi0 : idx.1 = 0
  · have hmod : (idx.1 + 1) % Γ.length = 1 := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hg_i : Γ[idx] = e0 := by
      have h : Γ[idx.1]'idx.2 = Γ[0]'(by omega) := by congr 1
      exact h
    have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[1]'(by omega) := by congr 1
    rw [hg_i, hg_n]
    by_cases hL1 : L₁.length = 0
    · have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero hL1
      have h1_eq : Γ[1]'(by omega) = L₂[0]'hL2_pos := by
        have := hget2 0 hL2_pos; simpa [hL1] using this
      rw [h1_eq]; exact h_e0_to2 hnil
    · have h1pos : 0 < L₁.length := by omega
      have h1_eq : Γ[1]'(by omega) = L₁[0]'h1pos := hget1 0 h1pos
      rw [h1_eq]; exact h_e0_end h1pos
  · by_cases hi1 : idx.1 < 1 + L₁.length
    · let k := idx.1 - 1
      have hk : k < L₁.length := by omega
      have hg_i : Γ[idx] = L₁[k]'hk := by
        have h : Γ[idx.1]'idx.2 = Γ[1 + k]'(by omega) := by congr 1; omega
        exact h.trans (hget1 k hk)
      have hmod : (idx.1 + 1) % Γ.length = idx.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = Γ[idx.1 + 1]'(by omega) := by congr 1
      rw [hg_i, hg_n]
      by_cases hlast1 : k + 1 < L₁.length
      · have heq : Γ[idx.1 + 1]'(by omega) = L₁[k + 1]'hlast1 := by
          have : idx.1 + 1 = 1 + (k + 1) := by omega
          have h := hget1 (k + 1) hlast1; simpa only [← this] using h
        rw [heq]; exact h1_v ⟨k, hk⟩ hlast1
      · have hk_end : k = L₁.length - 1 := by omega
        have heq : Γ[idx.1 + 1]'(by omega) = L₂[0]'hL2_pos := by
          have : idx.1 + 1 = 1 + L₁.length + 0 := by omega
          have h := hget2 0 hL2_pos; simpa only [← this] using h
        rw [heq]
        have hLk : L₁[k]'hk = L₁[L₁.length - 1]'(by omega) := by congr 1
        rw [hLk]; exact h_1_to2 (by omega)
    · by_cases hi2 : idx.1 < 1 + L₁.length + L₂.length
      · let k := idx.1 - (1 + L₁.length)
        have hk : k < L₂.length := by omega
        have hg_i : Γ[idx] = L₂[k]'hk := by
          have h : Γ[idx.1]'idx.2 = Γ[1 + L₁.length + k]'(by omega) := by congr 1; omega
          exact h.trans (hget2 k hk)
        rw [hg_i]
        by_cases hlast2 : k + 1 < L₂.length
        · have hmod : (idx.1 + 1) % Γ.length = 1 + L₁.length + (k + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = L₂[k + 1]'hlast2 := by
            have h := hget2 (k + 1) hlast2; simpa only [← hmod] using h
          rw [hg_n]; exact h2_v ⟨k, hk⟩ hlast2
        · have hk_end : k = L₂.length - 1 := by omega
          have hLk : L₂[k]'hk = L₂[L₂.length - 1]'(by omega) := by congr 1
          rw [hLk]
          by_cases hL3 : L₃.length = 0
          · have hnil : L₃ = [] := List.eq_nil_of_length_eq_zero hL3
            have hmod : (idx.1 + 1) % Γ.length = 0 := by
              have : idx.1 + 1 = Γ.length := by omega
              rw [this, Nat.mod_self]
            have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = e0 := by
              simpa only [← hmod] using hget0
            rw [hg_n]; exact h_2_toe0 hnil
          · have h3pos : 0 < L₃.length := by omega
            have hmod : (idx.1 + 1) % Γ.length = 1 + L₁.length + L₂.length + 0 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = L₃[0]'h3pos := by
              have h := hget3 0 h3pos; simpa only [← hmod] using h
            rw [hg_n]; exact h_2_to3 h3pos
      · -- `idx` is inside `L₃`!
        let k := idx.1 - (1 + L₁.length + L₂.length)
        have hk : k < L₃.length := by
          have := idx.2
          simp only [List.length_cons, List.length_append] at this
          omega
        have hg_i : Γ[idx] = L₃[k]'hk := by
          have h : Γ[idx.1]'idx.2 = Γ[1 + L₁.length + L₂.length + k]'(by omega) := by congr 1; omega
          exact h.trans (hget3 k hk)
        rw [hg_i]
        by_cases hlast3 : k + 1 < L₃.length
        · have hmod : (idx.1 + 1) % Γ.length = 1 + L₁.length + L₂.length + (k + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = L₃[k + 1]'hlast3 := by
            have h := hget3 (k + 1) hlast3; simpa only [← hmod] using h
          rw [hg_n]; exact h3_v ⟨k, hk⟩ hlast3
        · have hk_end : k = L₃.length - 1 := by omega
          have hLk : L₃[k]'hk = L₃[L₃.length - 1]'(by omega) := by congr 1
          have hmod : (idx.1 + 1) % Γ.length = 0 := by
            have : idx.1 + 1 = Γ.length := by omega
            rw [this, Nat.mod_self]
          have hg_n : Γ[(idx.1 + 1) % Γ.length]'(Nat.mod_lt _ (Fin.pos idx)) = e0 := by
            simpa only [← hmod] using hget0
          rw [hLk, hg_n]; exact h_3_toe0 (by omega)

/-- In a `FlagPath` with distinct vertices and avoiding `v`, all edges are distinct. -/
private theorem flagPath_edges_disjoint {M : Map} (hM : M.IsClosed) {u v : Quot M.vStep}
    {Q : List (Fin M.F)} (hQ : M.FlagPath u v Q) :
    ∀ i j : Fin Q.length, i ≠ j → ¬ M.SameEdge Q[i] Q[j] := by
  intro i j hij hse
  rcases hQ with ⟨rfl, _⟩ | ⟨_, _, hlast, hchain, hnd, hnev⟩
  · exact Fin.elim0 i
  · rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · exact hnd i j hij (h ▸ M.sameVertex_refl _)
    · by_cases hi1 : i.1 + 1 < Q.length
      · have h1 := hchain i hi1
        by_cases hj1 : j.1 = i.1 + 1
        · have htj : M.t0 Q[j] = Q[i] := by rw [h, hM.t0_t0]
          by_cases hj2 : j.1 + 1 < Q.length
          · exact hnd ⟨j.1 + 1, hj2⟩ i (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega)
              ((hchain j hj2).symm.trans (htj ▸ M.sameVertex_refl _))
          · have hjl : j.1 = Q.length - 1 := by omega
            have hvl : Quot.mk M.vStep (M.t0 Q[j]) = v := by
              have : Q[j.1]'j.2 = Q[Q.length - 1]'(by omega) := by congr 1
              simpa only [Fin.getElem_fin, this] using hlast
            exact hnev i (htj ▸ hvl)
        · exact hnd ⟨i.1 + 1, hi1⟩ j (fun heq => hj1 (congrArg Fin.val heq).symm)
            (h1.symm.trans (h ▸ M.sameVertex_refl _))
      · have hil : i.1 = Q.length - 1 := by omega
        have hvl : Quot.mk M.vStep (M.t0 Q[i]) = v := by
          have : Q[i.1]'i.2 = Q[Q.length - 1]'(by omega) := by congr 1
          simpa only [Fin.getElem_fin, this] using hlast
        exact hnev j (h ▸ hvl)
    · exact hnd i j hij (h ▸ M.sameVertex_t2 _)
    · have ht02 : M.SameVertex (M.t0 Q[i]) (M.t0 (M.t2 Q[i])) := by
        rw [hM.t0_t2]; exact M.sameVertex_t2 _
      by_cases hi1 : i.1 + 1 < Q.length
      · have h1 := hchain i hi1
        by_cases hj1 : j.1 = i.1 + 1
        · have htj : M.SameVertex (M.t0 Q[j]) Q[i] := by
            rw [h, hM.t0_t0]; exact (M.sameVertex_t2 _).symm
          by_cases hj2 : j.1 + 1 < Q.length
          · exact hnd ⟨j.1 + 1, hj2⟩ i (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega)
              ((hchain j hj2).symm.trans htj)
          · have hjl : j.1 = Q.length - 1 := by omega
            have hvl : Quot.mk M.vStep (M.t0 Q[j]) = v := by
              have : Q[j.1]'j.2 = Q[Q.length - 1]'(by omega) := by congr 1
              simpa only [Fin.getElem_fin, this] using hlast
            exact hnev i (htj.symm.trans hvl)
        · exact hnd ⟨i.1 + 1, hi1⟩ j (fun heq => hj1 (congrArg Fin.val heq).symm)
            (h1.symm.trans (h ▸ ht02))
      · have hil : i.1 = Q.length - 1 := by omega
        have hvl : Quot.mk M.vStep (M.t0 Q[i]) = v := by
          have : Q[i.1]'i.2 = Q[Q.length - 1]'(by omega) := by congr 1
          simpa only [Fin.getElem_fin, this] using hlast
        exact hnev j ((h ▸ ht02.symm).trans hvl)

end AnnulusThreePaths

public section

namespace TracedMap

set_option maxHeartbeats 800000 in
/-- **Annulus three-path cyclic-order theorem**: let `Γ` be a positively oriented separating cycle
in `T.map` (`∀ g ∈ Γ, T.orient g = true ∧ T.onOuterSide Γ g ∧ T.onDiskSide Γ (T.map.t2 g)`).
Let `0 ≤ j₀ < j₁ < j₂ < T.map.faceLength T.outerCorner` be three corners around `outerFlag`, with
`x_r := T.map.faceStep^[j_r] T.outerCorner` at pairwise distinct vertices, and let `Q₀, Q₁, Q₂` be
three pairwise vertex-disjoint `FlagPath`s from `x_r` to `Γ[p_r]` (for distinct `p₀, p₁, p₂`)
whose non-final vertices avoid `Γ` and whose edges avoid `OnCycle Γ`.
Then `p₀, p₁, p₂` appear in the same cyclic order on `Γ`, i.e., `¬ CyclicBetween p₀.1 p₁.1 p₂.1`. -/
theorem annulus_three_paths_order {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (hΓ_orient : ∀ g ∈ Γ, T.orient g = true)
    (hΓ_outer : ∀ g ∈ Γ, T.onOuterSide Γ g ∧ T.onDiskSide Γ (T.map.t2 g))
    {j₀ j₁ j₂ : ℕ} (hj01 : j₀ < j₁) (hj12 : j₁ < j₂)
    (hj2L : j₂ < T.map.faceLength T.outerCorner)
    {p₀ p₁ p₂ : Fin Γ.length} (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    {Q₀ Q₁ Q₂ : List (Fin T.map.F)}
    (hQ₀ : T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.map.faceStep^[j₀] T.outerCorner))
      (Quot.mk T.map.vStep Γ[p₀]) Q₀)
    (hQ₁ : T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.map.faceStep^[j₁] T.outerCorner))
      (Quot.mk T.map.vStep Γ[p₁]) Q₁)
    (hQ₂ : T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.map.faceStep^[j₂] T.outerCorner))
      (Quot.mk T.map.vStep Γ[p₂]) Q₂)
    (hQ₀_av : ∀ f ∈ Q₀, ∀ c ∈ Γ, ¬ T.map.SameVertex c f)
    (hQ₁_av : ∀ f ∈ Q₁, ∀ c ∈ Γ, ¬ T.map.SameVertex c f)
    (hQ₂_av : ∀ f ∈ Q₂, ∀ c ∈ Γ, ¬ T.map.SameVertex c f)
    (hQ₀_e : ∀ f ∈ Q₀, ¬ T.map.OnCycle Γ f)
    (hQ₁_e : ∀ f ∈ Q₁, ¬ T.map.OnCycle Γ f)
    (hdisj01_v : ∀ f₀ ∈ Q₀, ∀ f₁ ∈ Q₁, ¬ T.map.SameVertex f₀ f₁)
    (hdisj01_end0 : ∀ f₀ ∈ Q₀, ¬ T.map.SameVertex f₀ Γ[p₁])
    (hdisj01_end1 : ∀ f₁ ∈ Q₁, ¬ T.map.SameVertex f₁ Γ[p₀])
    (hdisj02_v : ∀ f₀ ∈ Q₀, ∀ f₂ ∈ Q₂, ¬ T.map.SameVertex f₀ f₂)
    (hdisj02_end0 : ∀ f₀ ∈ Q₀, ¬ T.map.SameVertex f₀ Γ[p₂])
    (hdisj02_end2 : ∀ f₂ ∈ Q₂, ¬ T.map.SameVertex f₂ Γ[p₀])
    (hdisj12_v : ∀ f₁ ∈ Q₁, ∀ f₂ ∈ Q₂, ¬ T.map.SameVertex f₁ f₂)
    (hdisj12_end1 : ∀ f₁ ∈ Q₁, ¬ T.map.SameVertex f₁ Γ[p₂])
    (hdisj12_end2 : ∀ f₂ ∈ Q₂, ¬ T.map.SameVertex f₂ Γ[p₁])
    (hs01 : ¬ T.map.SameVertex (T.map.faceStep^[j₀] T.outerCorner) (T.map.faceStep^[j₁] T.outerCorner))
    (hs02 : ¬ T.map.SameVertex (T.map.faceStep^[j₀] T.outerCorner) (T.map.faceStep^[j₂] T.outerCorner))
    (hs12 : ¬ T.map.SameVertex (T.map.faceStep^[j₁] T.outerCorner) (T.map.faceStep^[j₂] T.outerCorner)) :
    ¬ CyclicBetween p₀.1 p₁.1 p₂.1 := by
  intro hcb
  let M := T.map.toMap
  have hM : M.IsClosed := T.valid.1
  let x_out := T.outerCorner
  let x₀ := M.faceStep^[j₀] x_out
  let x₁ := M.faceStep^[j₁] x_out
  let x₂ := M.faceStep^[j₂] x_out
  have hL_eq : M.faceLength x₀ = M.faceLength x_out := by
    have hsf : M.SameFace x_out x₀ := M.sameFace_faceStep_iterate x_out j₀
    exact hM.faceLength_eq_of_sameFace hsf
  have hx01_orb : M.SameFaceOrbit x₀ x₁ := ⟨j₁ - j₀, by
    dsimp only [x₀, x₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hj01)]⟩
  have hx01_ne : x₀ ≠ x₁ := fun h => hs01 (by rw [show T.map.faceStep^[j₀] T.outerCorner = x₀ from rfl,
    show T.map.faceStep^[j₁] T.outerCorner = x₁ from rfl, h]; exact M.sameVertex_refl x₁)
  have hk01_lt : j₁ - j₀ < M.faceLength x₀ := by
    rw [hL_eq]; change j₁ - j₀ < T.map.faceLength T.outerCorner; omega
  have hk01_eq : M.faceStep^[j₁ - j₀] x₀ = x₁ := by
    dsimp only [x₀, x₁]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hj01)]
  -- Build the extended sphere map `M' := M.addEdge x₀ x₁` with extended orientation `c'`.
  let M' := M.addEdge x₀ x₁
  have hM' : M'.IsClosed := Map.addEdge_isClosed hM hx01_orb hx01_ne
  have hχ' : M'.eulerChar = 2 := (Map.eulerChar_addEdge hM hx01_orb hx01_ne).trans T.sphere
  have hcol_x0 : T.orient x₀ = true :=
    (T.orient_isOrientation.col_faceStep_iterate x_out j₀).trans T.orient_outerCorner
  let c' := extendOrient (x := x₀) (y := x₁) T.orient
  have hc'_orient : M'.IsOrientation c' :=
    extendOrient_isOrientation hM T.orient_isOrientation hx01_orb hx01_ne hcol_x0
  have hc'_old : ∀ u : Fin M.F, c' (M.oldFlag u) = T.orient u := fun u => by
    simp [c', extendOrient, Map.oldFlag, u.2]
  have hc'_new1 : c' M.newFlag1 = true := by simp [c', extendOrient, Map.newFlag1]
  have hsv_old : ∀ u v : Fin M.F, M'.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v :=
    fun u v => Map.sameVertex_addEdge_old_iff hM hx01_orb hx01_ne
  have hse_old : ∀ u v : Fin M.F, M'.SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v :=
    fun u v => addEdge_sameEdge_old_iff x₀ x₁ u v
  have hnew1_v : M'.SameVertex M.newFlag1 (M.oldFlag x₁) := by
    have h1 : M'.SameVertex M.newFlag1 (M.oldFlag (M.t1 x₁)) := by
      rw [← Map.addEdge_t1_new1 M x₀ x₁]; exact M'.sameVertex_t1 M.newFlag1
    exact h1.trans ((hsv_old _ _).mpr (M.sameVertex_t1 x₁).symm)
  have hnew1_t0_v : M'.SameVertex (M'.t0 M.newFlag1) (M.oldFlag x₀) := by
    rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]
    rw [← Map.addEdge_t1_new0 M x₀ x₁]; exact M'.sameVertex_t1 M.newFlag0
  -- Construct `A_back` in `M`, and lift/align `Q₀`, `A_back`, `Q₁.rev` into `M'`!
  let A_back := backwardCycleArc M Γ p₀ p₁
  have hAb := backwardCycleArc_props hM hΓ hp01
  have hAb_av2 := backwardCycleArc_avoids_of_cyclicBetween hM hΓ hp01 hp02 hp12 hcb
  let Q₁_rev := reverseFlagPath M Q₁
  have hQ₁_rev := reverseFlagPath_isFlagPath hM hQ₁
  let L₁ := Map.alignOrient (M := M') c' (Q₀.map M.oldFlag)
  let L₂ := A_back.map M.oldFlag
  let L₃ := Map.alignOrient (M := M') c' (Q₁_rev.map M.oldFlag)
  let Γ' : List (Fin M'.F) := M.newFlag1 :: (L₁ ++ L₂ ++ L₃)
  -- Check helper properties for `L₁`, `L₂`, `L₃`:
  have hL1_len : L₁.length = Q₀.length := by simp [L₁, Map.alignOrient]
  have hL2_len : L₂.length = A_back.length := by simp [L₂]
  have hL3_len : L₃.length = Q₁_rev.length := by simp [L₃, Map.alignOrient]
  have hL1_sv : ∀ i (hi : i < Q₀.length), M'.SameVertex (L₁[i]'(by omega)) (M.oldFlag (Q₀[i]'hi)) := by
    intro i hi
    have h := Map.alignOrient_sameVertex (M := M') c' (Q₀.map M.oldFlag) i (by simp [hi])
    simpa [L₁] using h
  have hL1_sv_t0 : ∀ i (hi : i < Q₀.length),
      M'.SameVertex (M'.t0 (L₁[i]'(by omega))) (M.oldFlag (M.t0 (Q₀[i]'hi))) := by
    intro i hi
    have h := Map.alignOrient_sameVertex_t0 (M := M') hM' c' (Q₀.map M.oldFlag) i (by simp [hi])
    simpa [L₁, show M'.t0 (M.oldFlag (Q₀[i]'hi)) = M.oldFlag (M.t0 (Q₀[i]'hi)) from M.extT0_old _] using h
  have hL1_se : ∀ i (hi : i < Q₀.length), M'.SameEdge (L₁[i]'(by omega)) (M.oldFlag (Q₀[i]'hi)) := by
    intro i hi
    have h := Map.alignOrient_sameEdge (M := M') c' (Q₀.map M.oldFlag) i (by simp [hi])
    simpa [L₁] using h
  have hL3_sv : ∀ i (hi : i < Q₁_rev.length), M'.SameVertex (L₃[i]'(by omega)) (M.oldFlag (Q₁_rev[i]'hi)) := by
    intro i hi
    have h := Map.alignOrient_sameVertex (M := M') c' (Q₁_rev.map M.oldFlag) i (by simp [hi])
    simpa [L₃] using h
  have hL3_sv_t0 : ∀ i (hi : i < Q₁_rev.length),
      M'.SameVertex (M'.t0 (L₃[i]'(by omega))) (M.oldFlag (M.t0 (Q₁_rev[i]'hi))) := by
    intro i hi
    have h := Map.alignOrient_sameVertex_t0 (M := M') hM' c' (Q₁_rev.map M.oldFlag) i (by simp [hi])
    simpa [L₃, show M'.t0 (M.oldFlag (Q₁_rev[i]'hi)) = M.oldFlag (M.t0 (Q₁_rev[i]'hi)) from M.extT0_old _] using h
  have hL3_se : ∀ i (hi : i < Q₁_rev.length), M'.SameEdge (L₃[i]'(by omega)) (M.oldFlag (Q₁_rev[i]'hi)) := by
    intro i hi
    have h := Map.alignOrient_sameEdge (M := M') c' (Q₁_rev.map M.oldFlag) i (by simp [hi])
    simpa [L₃] using h
  -- Note: every vertex of `Q₁_rev` is either `Γ[p₁]` (index 0) or some vertex of `Q₁` (index > 0)!
  have hQ1rev_vert : ∀ f ∈ Q₁_rev,
      M.SameVertex f Γ[p₁] ∨ ∃ q ∈ Q₁, M.SameVertex f q := by
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨r, hr, rfl⟩
    rcases hQ₁ with ⟨rfl, _⟩ | ⟨hpos, _, hlast, hchain, _, _⟩
    · simp [Q₁_rev, reverseFlagPath] at hr
    · have hr' : r < Q₁.length := by simpa [Q₁_rev, reverseFlagPath] using hr
      have hget : Q₁_rev[r]'hr = M.t2 (M.t0 (Q₁[Q₁.length - 1 - r]'(by omega))) := by
        simp [Q₁_rev, reverseFlagPath, List.getElem_reverse]
      rw [hget]
      by_cases hr0 : r = 0
      · left
        have hsub : Q₁.length - 1 - r = Q₁.length - 1 := by omega
        have hge : Q₁[Q₁.length - 1 - r]'(by omega) = Q₁[Q₁.length - 1]'(by omega) := by congr 1
        rw [hge]
        exact (M.sameVertex_t2 _).symm.trans hlast
      · right
        refine ⟨Q₁[Q₁.length - 1 - r + 1]'(by omega), List.getElem_mem _, ?_⟩
        exact (M.sameVertex_t2 _).symm.trans (hchain ⟨Q₁.length - 1 - r, by omega⟩ (by dsimp only; omega))
  have hQ1rev_edge : ∀ f ∈ Q₁_rev, ∃ q ∈ Q₁, M.SameEdge f q := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
    exact ⟨q, List.mem_reverse.mp hq, ((M.sameEdge_t0 q).trans (M.sameEdge_t2 _)).symm⟩
  -- Every flag of `Q₀` and `Q₁` is on `T.onOuterSide Γ`, and `¬ OnCycle Γ`!
  have hx0_outer : T.onOuterSide Γ x₀ :=
    (Map.sameFace_iff_eqvGen.mp (T.outerCorner_spec.1.trans (M.sameFace_faceStep_iterate x_out j₀)).symm).mono
      fun _ _ h => Or.inl h
  have hx1_outer : T.onOuterSide Γ x₁ :=
    (Map.sameFace_iff_eqvGen.mp (T.outerCorner_spec.1.trans (M.sameFace_faceStep_iterate x_out j₁)).symm).mono
      fun _ _ h => Or.inl h
  have hQ0_outer : ∀ f ∈ Q₀, T.onOuterSide Γ f := fun f hf =>
    Relation.EqvGen.trans _ x₀ _ (hQ₀.flags_sameFaceSide_start hM hΓ hQ₀_av rfl f hf).symm hx0_outer
  have hQ1_outer : ∀ f ∈ Q₁, T.onOuterSide Γ f := fun f hf =>
    Relation.EqvGen.trans _ x₁ _ (hQ₁.flags_sameFaceSide_start hM hΓ hQ₁_av rfl f hf).symm hx1_outer
  -- Prove `Γ'` has every flag with `c' = true`!
  have hΓ'_col : ∀ g ∈ Γ', c' g = true := by
    intro g hg
    simp only [Γ', List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | ((h1 | h2) | h3)
    · exact hc'_new1
    · exact Map.alignOrient_col hc'_orient _ g h1
    · rcases List.mem_map.mp h2 with ⟨a, ha, rfl⟩
      rw [hc'_old]
      obtain ⟨c, hc, rfl⟩ := hAb.2.2.2.2.2.2.2.2.2.2 a ha
      rw [T.orient_isOrientation.col_t2_eq_not, T.orient_isOrientation.col_t0_eq_not, Bool.not_not]
      exact hΓ_orient c hc
    · exact Map.alignOrient_col hc'_orient _ g h3
  -- Prove `M'.IsCycle Γ'` using `isCycle_of_concat_four`!
  have hΓ'_cyc : M'.IsCycle Γ' := by
    apply isCycle_of_concat_four hM' M.newFlag1 L₁ L₂ L₃ (by rw [hL2_len, hAb.2.1]; exact hAb.1)
    · -- `L₁` internal steps
      intro i hi
      rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, _, _, hchain, _, _⟩
      · simp [L₁, Map.alignOrient] at hi
      · have hi' : i.1 < Q₀.length := hL1_len ▸ i.2
        have hi1' : i.1 + 1 < Q₀.length := hL1_len ▸ hi
        exact (hL1_sv_t0 i.1 hi').trans (((hsv_old _ _).mpr (hchain ⟨i.1, hi'⟩ hi1')).trans (hL1_sv (i.1 + 1) hi1').symm)
    · -- `L₂` internal steps
      intro i hi
      have hi' : i.1 < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact i.2
      have hi1' : i.1 + 1 < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
      have hg1 : L₂[i] = M.oldFlag (A_back[i.1]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
      have hg2 : L₂[i.1 + 1]'hi = M.oldFlag (A_back[i.1 + 1]'(by rw [hAb.2.1]; exact hi1')) := by simp [L₂]
      rw [hg1, hg2, show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
      exact (hsv_old _ _).mpr (hAb.2.2.2.2.2.2.1 i.1 hi1')
    · -- `L₃` internal steps
      intro i hi
      rcases hQ₁_rev with ⟨hnil_r, _⟩ | ⟨_, _, _, hchain, _, _⟩
      · have h0 : Q₁_rev.length = 0 := congrArg List.length hnil_r
        omega
      · have hi' : i.1 < Q₁_rev.length := hL3_len ▸ i.2
        have hi1' : i.1 + 1 < Q₁_rev.length := hL3_len ▸ hi
        exact (hL3_sv_t0 i.1 hi').trans (((hsv_old _ _).mpr (hchain ⟨i.1, hi'⟩ hi1')).trans (hL3_sv (i.1 + 1) hi1').symm)
    · -- `newFlag1` to `L₁[0]`
      intro h1
      have h1' : 0 < Q₀.length := hL1_len ▸ h1
      rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, h0, _, _, _, _⟩
      · simp at h1'
      · exact hnew1_t0_v.trans (((hsv_old _ _).mpr h0.symm).trans (hL1_sv 0 h1').symm)
    · -- `newFlag1` to `L₂[0]` when `L₁ = []`
      intro hnil
      have hQ0_nil : Q₀ = [] := List.eq_nil_of_length_eq_zero (by rw [← hL1_len, hnil]; rfl)
      rcases hQ₀ with ⟨_, hx0_p0⟩ | ⟨hpos, _, _, _, _, _⟩
      · have hg0 : L₂[0]'(by rw [hL2_len, hAb.2.1]; exact hAb.1) =
            M.oldFlag (A_back[0]'(by rw [hAb.2.1]; exact hAb.1)) := by simp [L₂]
        rw [hg0]
        exact hnew1_t0_v.trans ((hsv_old _ _).mpr (hx0_p0.trans (hAb.2.2.2.2.1 _).symm))
      · rw [hQ0_nil] at hpos; simp at hpos
    · -- `L₁` last to `L₂[0]`
      intro h1
      have h1' : 0 < Q₀.length := hL1_len ▸ h1
      rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, _, hlast, _, _, _⟩
      · simp at h1'
      · have hidx : L₁[L₁.length - 1]'(by omega) = L₁[Q₀.length - 1]'(by omega) := by congr 1; omega
        have hg0 : L₂[0]'(by rw [hL2_len, hAb.2.1]; exact hAb.1) =
            M.oldFlag (A_back[0]'(by rw [hAb.2.1]; exact hAb.1)) := by simp [L₂]
        rw [hidx, hg0]
        exact (hL1_sv_t0 (Q₀.length - 1) (by omega)).trans
          ((hsv_old _ _).mpr (hlast.trans (hAb.2.2.2.2.1 _).symm))
    · -- `L₂` last to `L₃[0]`
      intro h3
      have h3' : 0 < Q₁_rev.length := hL3_len ▸ h3
      rcases hQ₁_rev with ⟨hnil_r, _⟩ | ⟨_, h0, _, _, _, _⟩
      · have h0 : Q₁_rev.length = 0 := congrArg List.length hnil_r; omega
      · have hd_pos : 0 < (p₀.1 + Γ.length - p₁.1) % Γ.length := hAb.1
        have hAb_len : A_back.length = (p₀.1 + Γ.length - p₁.1) % Γ.length := hAb.2.1
        have hgl : L₂[L₂.length - 1]'(by omega) =
            M.oldFlag (A_back[(p₀.1 + Γ.length - p₁.1) % Γ.length - 1]'(by omega)) := by
          simp [L₂, hAb_len]
        rw [hgl, show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
        exact ((hsv_old _ _).mpr ((hAb.2.2.2.2.2.1 _).trans h0.symm)).trans (hL3_sv 0 h3').symm
    · -- `L₂` last to `newFlag1` when `L₃ = []`
      intro hnil
      have hQ1r_nil : Q₁_rev = [] := List.eq_nil_of_length_eq_zero (by rw [← hL3_len, hnil]; rfl)
      rcases hQ₁_rev with ⟨_, hp1_x1⟩ | ⟨hpos, _, _, _, _, _⟩
      · have hd_pos : 0 < (p₀.1 + Γ.length - p₁.1) % Γ.length := hAb.1
        have hAb_len : A_back.length = (p₀.1 + Γ.length - p₁.1) % Γ.length := hAb.2.1
        have hgl : L₂[L₂.length - 1]'(by omega) =
            M.oldFlag (A_back[(p₀.1 + Γ.length - p₁.1) % Γ.length - 1]'(by omega)) := by
          simp [L₂, hAb_len]
        rw [hgl, show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
        exact ((hsv_old _ _).mpr ((hAb.2.2.2.2.2.1 _).trans hp1_x1)).trans hnew1_v.symm
      · have h0 : (reverseFlagPath M Q₁).length = 0 := congrArg List.length hQ1r_nil; omega
    · -- `L₃` last to `newFlag1`
      intro h3
      have h3' : 0 < Q₁_rev.length := hL3_len ▸ h3
      rcases hQ₁_rev with ⟨hnil_r, _⟩ | ⟨_, _, hlast, _, _, _⟩
      · have h0 : Q₁_rev.length = 0 := congrArg List.length hnil_r; omega
      · have hidx : L₃[L₃.length - 1]'(by omega) = L₃[Q₁_rev.length - 1]'(by omega) := by congr 1; omega
        rw [hidx]
        exact (hL3_sv_t0 (Q₁_rev.length - 1) (by omega)).trans
          (((hsv_old _ _).mpr hlast).trans hnew1_v.symm)
    · -- Pairwise distinct vertices of `newFlag1 :: (L₁ ++ L₂ ++ L₃)`!
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · -- `newFlag1` (at `x₁`) is distinct from every vertex in `L₁`, `L₂`, `L₃`.
        intro g hg hsv
        have hsv_x1 : M'.SameVertex (M.oldFlag x₁) g := hnew1_v.symm.trans hsv
        simp only [List.mem_append] at hg
        rcases hg with (hg1 | hg2) | hg3
        · rcases List.mem_iff_getElem.mp hg1 with ⟨i, hi, rfl⟩
          have hi' : i < Q₀.length := hL1_len ▸ hi
          have h := (hsv_old _ _).mp (hsv_x1.trans (hL1_sv i hi'))
          rcases hQ₁ with ⟨rfl, hx1_p1⟩ | ⟨hpos1, h01, _, _, _, _⟩
          · exact hdisj01_end0 _ (List.getElem_mem hi') (h.symm.trans hx1_p1)
          · exact hdisj01_v _ (List.getElem_mem hi') _ (List.getElem_mem hpos1) (h.symm.trans h01.symm)
        · rcases List.mem_iff_getElem.mp hg2 with ⟨i, hi, rfl⟩
          have hi' : i < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
          have hgl : L₂[i]'hi = M.oldFlag (A_back[i]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
          rw [hgl] at hsv_x1
          have h := (hsv_old _ _).mp hsv_x1
          rcases hQ₁ with ⟨rfl, hx1_p1⟩ | ⟨hpos1, h01, _, _, _, _⟩
          · exact hAb.2.2.2.2.2.2.2.2.2.1 i hi' (h.symm.trans hx1_p1)
          · exact hQ₁_av _ (List.getElem_mem hpos1) _ (List.getElem_mem _)
              ((hAb.2.2.2.1 i hi').symm.trans (h.symm.trans h01.symm))
        · rcases List.mem_iff_getElem.mp hg3 with ⟨i, hi, rfl⟩
          have hi' : i < Q₁_rev.length := hL3_len ▸ hi
          have h := (hsv_old _ _).mp (hsv_x1.trans (hL3_sv i hi'))
          rcases hQ₁_rev with ⟨hnil_r, _⟩ | ⟨_, _, _, _, _, hne_u⟩
          · have h0 : Q₁_rev.length = 0 := congrArg List.length hnil_r; omega
          · exact hne_u ⟨i, hi'⟩ h.symm
      · -- `L₁ ++ L₂ ++ L₃` pairwise distinct vertices.
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · -- `L₁` pairwise distinct
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hsv
          have hi' : i < Q₀.length := hL1_len ▸ hi
          have hj' : j < Q₀.length := hL1_len ▸ hj
          rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, _, _, _, hnd0, _⟩
          · simp at hi'
          · exact hnd0 ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              ((hsv_old _ _).mp ((hL1_sv i hi').symm.trans (hsv.trans (hL1_sv j hj'))))
        · -- `L₂` pairwise distinct
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hsv
          have hi' : i < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
          have hj' : j < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hj
          have hgi : L₂[i]'hi = M.oldFlag (A_back[i]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
          have hgj : L₂[j]'hj = M.oldFlag (A_back[j]'(by rw [hAb.2.1]; exact hj')) := by simp [L₂]
          rw [hgi, hgj] at hsv
          exact hAb.2.2.2.2.2.2.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            ((hsv_old _ _).mp hsv)
        · -- `L₁` vs `L₂`
          intro a ha b hb hsv
          rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
          have hi' : i < Q₀.length := hL1_len ▸ hi
          have hj' : j < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hj
          have hgj : L₂[j]'hj = M.oldFlag (A_back[j]'(by rw [hAb.2.1]; exact hj')) := by simp [L₂]
          rw [hgj] at hsv
          have h := (hsv_old _ _).mp ((hL1_sv i hi').symm.trans hsv)
          exact hQ₀_av _ (List.getElem_mem hi') _ (List.getElem_mem _) ((hAb.2.2.2.1 j hj').symm.trans h.symm)
        · -- `L₃` pairwise distinct
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hsv
          have hi' : i < Q₁_rev.length := hL3_len ▸ hi
          have hj' : j < Q₁_rev.length := hL3_len ▸ hj
          rcases hQ₁_rev with ⟨hnil_r, _⟩ | ⟨_, _, _, _, hnd3, _⟩
          · have h0 : Q₁_rev.length = 0 := congrArg List.length hnil_r; omega
          · exact hnd3 ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
              ((hsv_old _ _).mp ((hL3_sv i hi').symm.trans (hsv.trans (hL3_sv j hj'))))
        · -- `L₁ ++ L₂` vs `L₃`
          intro a ha b hb hsv
          rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
          have hj' : j < Q₁_rev.length := hL3_len ▸ hj
          simp only [List.mem_append] at ha
          rcases ha with ha1 | ha2
          · rcases List.mem_iff_getElem.mp ha1 with ⟨i, hi, rfl⟩
            have hi' : i < Q₀.length := hL1_len ▸ hi
            have h := (hsv_old _ _).mp ((hL1_sv i hi').symm.trans (hsv.trans (hL3_sv j hj')))
            rcases hQ1rev_vert _ (List.getElem_mem hj') with hp1 | ⟨q, hq, hfq⟩
            · exact hdisj01_end0 _ (List.getElem_mem hi') (h.trans hp1)
            · exact hdisj01_v _ (List.getElem_mem hi') q hq (h.trans hfq)
          · rcases List.mem_iff_getElem.mp ha2 with ⟨i, hi, rfl⟩
            have hi' : i < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
            have hgi : L₂[i]'hi = M.oldFlag (A_back[i]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
            rw [hgi] at hsv
            have h := (hsv_old _ _).mp (hsv.trans (hL3_sv j hj'))
            rcases hQ1rev_vert _ (List.getElem_mem hj') with hp1 | ⟨q, hq, hfq⟩
            · exact hAb.2.2.2.2.2.2.2.2.2.1 i hi' (h.trans hp1)
            · exact hQ₁_av q hq _ (List.getElem_mem _) ((hAb.2.2.2.1 i hi').symm.trans (h.trans hfq))
    · -- Pairwise distinct edges of `newFlag1 :: (L₁ ++ L₂ ++ L₃)`!
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · -- `newFlag1` is not `SameEdge` to any old flag!
        intro g hg hse
        simp only [List.mem_append] at hg
        rcases hg with (hg1 | hg2) | hg3
        · rcases List.mem_iff_getElem.mp hg1 with ⟨i, hi, rfl⟩
          exact addEdge_not_sameEdge_new1_old x₀ x₁ _ (hse.trans (hL1_se i (hL1_len ▸ hi)))
        · rcases List.mem_map.mp hg2 with ⟨a, _, rfl⟩
          exact addEdge_not_sameEdge_new1_old x₀ x₁ a hse
        · rcases List.mem_iff_getElem.mp hg3 with ⟨i, hi, rfl⟩
          exact addEdge_not_sameEdge_new1_old x₀ x₁ _ (hse.trans (hL3_se i (hL3_len ▸ hi)))
      · rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hse
          have hi' : i < Q₀.length := hL1_len ▸ hi
          have hj' : j < Q₀.length := hL1_len ▸ hj
          exact flagPath_edges_disjoint hM hQ₀ ⟨i, hi'⟩ ⟨j, hj'⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            ((hse_old _ _).mp ((hL1_se i hi').symm.trans (hse.trans (hL1_se j hj'))))
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hse
          have hi' : i < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
          have hj' : j < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hj
          have hgi : L₂[i]'hi = M.oldFlag (A_back[i]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
          have hgj : L₂[j]'hj = M.oldFlag (A_back[j]'(by rw [hAb.2.1]; exact hj')) := by simp [L₂]
          rw [hgi, hgj] at hse
          exact hAb.2.2.2.2.2.2.2.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            ((hse_old _ _).mp hse)
        · -- `L₁` vs `L₂` edges (`Q₀` avoids `OnCycle Γ`!)
          intro a ha b hb hse
          rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
          rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
          have hi' : i < Q₀.length := hL1_len ▸ hi
          obtain ⟨c, hc, rfl⟩ := hAb.2.2.2.2.2.2.2.2.2.2 x hx
          have h := (hse_old _ _).mp ((hL1_se i hi').symm.trans hse)
          exact hQ₀_e _ (List.getElem_mem hi') ⟨c, hc, ((M.sameEdge_t0 c).trans (M.sameEdge_t2 _)).trans h.symm⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij hse
          have hi' : i < Q₁_rev.length := hL3_len ▸ hi
          have hj' : j < Q₁_rev.length := hL3_len ▸ hj
          exact flagPath_edges_disjoint hM hQ₁_rev ⟨i, hi'⟩ ⟨j, hj'⟩
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
            ((hse_old _ _).mp ((hL3_se i hi').symm.trans (hse.trans (hL3_se j hj'))))
        · -- `L₁ ++ L₂` vs `L₃` edges
          intro a ha b hb hse
          rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
          have hj' : j < Q₁_rev.length := hL3_len ▸ hj
          obtain ⟨q₁, hq₁, hq₁_se⟩ := hQ1rev_edge _ (List.getElem_mem hj')
          simp only [List.mem_append] at ha
          rcases ha with ha1 | ha2
          · rcases List.mem_iff_getElem.mp ha1 with ⟨i, hi, rfl⟩
            have hi' : i < Q₀.length := hL1_len ▸ hi
            have h := (hse_old _ _).mp ((hL1_se i hi').symm.trans (hse.trans (hL3_se j hj')))
            have hse01 : M.SameEdge (Q₀[i]'hi') q₁ := h.trans hq₁_se
            -- Same edge between `Q₀[i]` and `q₁ ∈ Q₁` forces a shared vertex between `Q₀` and `Q₁`!
            rcases (M.sameEdge_iff hM).mp hse01 with heq | heq | heq | heq
            · exact hdisj01_v _ (List.getElem_mem hi') q₁ hq₁ (heq ▸ M.sameVertex_refl _)
            · rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, _, hlast0, hchain0, _, _⟩
              · simp at hi'
              · by_cases hi1 : i + 1 < Q₀.length
                · exact hdisj01_v _ (List.getElem_mem hi1) q₁ hq₁ ((hchain0 ⟨i, hi'⟩ hi1).symm.trans (heq ▸ M.sameVertex_refl _))
                · have hil : i = Q₀.length - 1 := by omega
                  have hge : Q₀[i]'hi' = Q₀[Q₀.length - 1]'(by omega) := by congr 1
                  exact hdisj01_end1 q₁ hq₁ ((heq ▸ hge ▸ hlast0))
            · exact hdisj01_v _ (List.getElem_mem hi') q₁ hq₁ (heq ▸ M.sameVertex_t2 _)
            · have ht02 : M.SameVertex (M.t0 (Q₀[i]'hi')) (M.t0 (M.t2 (Q₀[i]'hi'))) := by
                rw [hM.t0_t2]; exact M.sameVertex_t2 _
              rcases hQ₀ with ⟨rfl, _⟩ | ⟨_, _, hlast0, hchain0, _, _⟩
              · simp at hi'
              · by_cases hi1 : i + 1 < Q₀.length
                · exact hdisj01_v _ (List.getElem_mem hi1) q₁ hq₁ ((hchain0 ⟨i, hi'⟩ hi1).symm.trans (heq ▸ ht02))
                · have hil : i = Q₀.length - 1 := by omega
                  have hge : Q₀[i]'hi' = Q₀[Q₀.length - 1]'(by omega) := by congr 1
                  exact hdisj01_end1 q₁ hq₁ ((heq ▸ ht02.symm).trans (hge ▸ hlast0))
          · rcases List.mem_map.mp ha2 with ⟨x, hx, rfl⟩
            obtain ⟨c, hc, rfl⟩ := hAb.2.2.2.2.2.2.2.2.2.2 x hx
            have h := (hse_old _ _).mp (hse.trans (hL3_se j hj'))
            exact hQ₁_e q₁ hq₁ ⟨c, hc, ((M.sameEdge_t0 c).trans (M.sameEdge_t2 _)).trans (h.trans hq₁_se)⟩
  -- NOW DERIVE THE CONTRADICTION!
  -- Step 1: By `cycle_orientation_constancy`, `newFlag1` and `f_back := L₂[0]` are on the SAME side of `Γ'`.
  let g_back := A_back[0]'(by rw [hAb.2.1]; exact hAb.1)
  have hf_back_mem : M.oldFlag g_back ∈ Γ' := by
    simp only [Γ', List.mem_cons, List.mem_append, L₂]
    exact Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨g_back, List.getElem_mem _, rfl⟩)))
  have hnew1_mem : M.newFlag1 ∈ Γ' := List.mem_cons_self
  have hside_const : M'.SameFaceSide Γ' M.newFlag1 (M.oldFlag g_back) :=
    Map.cycle_orientation_constancy hM' hc'_orient hΓ'_cyc hΓ'_col M.newFlag1 hnew1_mem _ hf_back_mem
  -- Step 2 (Path A): `M'.t2 newFlag1` is on the same side of `Γ'` as `oldFlag (M.t2 Γ[p₂])`!
  have hpath_A : M'.SameFaceSide Γ' (M'.t2 M.newFlag1) (M.oldFlag (M.t2 Γ[p₂])) := by
    -- (A1) `M'.t2 newFlag1 = newFlag3` is `SameFace` to `oldFlag x₂` via `addEdge_faceStep_prefix`!
    have hpref := Map.addEdge_faceStep_prefix hM hx01_orb hx01_ne hk01_lt hk01_eq
    have hnew3_sf_x2 : M'.SameFace (M'.t2 M.newFlag1) (M.oldFlag x₂) := by
      have ht2 : M'.t2 M.newFlag1 = M.newFlag3 := M.extT2_new1
      rw [ht2]
      have h32 : M'.SameFace M.newFlag3 M.newFlag2 := (M'.sameFace_t0 M.newFlag3).trans
        (by rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3])
      have h2y : M'.SameFace M.newFlag2 (M.oldFlag x₁) := by
        rw [← hpref.2.2.2.2.1]
        exact (M'.sameFace_faceStep_iterate (M.oldFlag x₁) (M.faceLength x₀ - (j₁ - j₀))).symm
      have hyx2 : M'.SameFace (M.oldFlag x₁) (M.oldFlag x₂) := by
        have hj_le : j₂ - j₁ ≤ M.faceLength x₀ - (j₁ - j₀) - 1 := by
          rw [hL_eq]; change j₂ - j₁ ≤ T.map.faceLength T.outerCorner - (j₁ - j₀) - 1; omega
        have hstep := hpref.2.2.2.1 (j₂ - j₁) hj_le
        have hsum : (j₁ - j₀) + (j₂ - j₁) = j₂ - j₀ := by omega
        have hx2_eq : M.faceStep^[j₁ - j₀ + (j₂ - j₁)] x₀ = x₂ := by
          dsimp only [x₀, x₂]; rw [← Function.iterate_add_apply]
          have : j₁ - j₀ + (j₂ - j₁) + j₀ = j₂ := by omega
          rw [this]
        rw [hx2_eq] at hstep
        rw [← hstep]
        exact M'.sameFace_faceStep_iterate (M.oldFlag x₁) (j₂ - j₁)
      exact h32.trans (h2y.trans hyx2)
    have hA1 : M'.SameFaceSide Γ' (M'.t2 M.newFlag1) (M.oldFlag x₂) :=
      (Map.sameFace_iff_eqvGen.mp hnew3_sf_x2).mono fun _ _ h => Or.inl h
    -- (A2) Lift `Q₂` to `M'` via `oldFlag`, avoiding ALL vertices of `Γ'`!
    have hQ2_av_Γ' : ∀ f ∈ Q₂, ∀ c ∈ Γ', ¬ M'.SameVertex c (M.oldFlag f) := by
      intro f hf c hc hsv
      simp only [Γ', List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | ((hc1 | hc2) | hc3)
      · have h := (hsv_old _ _).mp (hnew1_v.symm.trans hsv)
        rcases hQ₁ with ⟨rfl, hx1_p1⟩ | ⟨hpos1, h01, _, _, _, _⟩
        · exact hdisj12_end2 f hf (h.symm.trans hx1_p1)
        · exact hdisj12_v _ (List.getElem_mem hpos1) f hf (h01.trans h)
      · rcases List.mem_iff_getElem.mp hc1 with ⟨i, hi, rfl⟩
        have hi' : i < Q₀.length := hL1_len ▸ hi
        exact hdisj02_v _ (List.getElem_mem hi') f hf ((hsv_old _ _).mp ((hL1_sv i hi').symm.trans hsv))
      · rcases List.mem_iff_getElem.mp hc2 with ⟨i, hi, rfl⟩
        have hi' : i < (p₀.1 + Γ.length - p₁.1) % Γ.length := by rw [← hAb.2.1, ← hL2_len]; exact hi
        have hgi : L₂[i]'hi = M.oldFlag (A_back[i]'(by rw [hAb.2.1]; exact hi')) := by simp [L₂]
        rw [hgi] at hsv
        exact hQ₂_av f hf _ (List.getElem_mem _) ((hAb.2.2.2.1 i hi').symm.trans ((hsv_old _ _).mp hsv))
      · rcases List.mem_iff_getElem.mp hc3 with ⟨i, hi, rfl⟩
        have hi' : i < Q₁_rev.length := hL3_len ▸ hi
        have h := (hsv_old _ _).mp ((hL3_sv i hi').symm.trans hsv)
        rcases hQ1rev_vert _ (List.getElem_mem hi') with hp1 | ⟨q, hq, hfq⟩
        · exact hdisj12_end2 f hf (h.symm.trans hp1)
        · exact hdisj12_v q hq f hf (hfq.symm.trans h)
    have hp2_av_Γ' : ∀ c ∈ Γ', ¬ M'.SameVertex c (M.oldFlag Γ[p₂]) := by
      intro c hc hsv
      simp only [Γ', List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | ((hc1 | hc2) | hc3)
      · have h := (hsv_old _ _).mp (hnew1_v.symm.trans hsv)
        rcases hQ₁ with ⟨rfl, hx1_p1⟩ | ⟨hpos1, h01, _, _, _, _⟩
        · exact hp12 (by by_contra hne; exact hΓ.2.1 p₁ p₂ hne (hx1_p1.symm.trans h))
        · exact hQ₁_av _ (List.getElem_mem hpos1) _ (List.getElem_mem p₂.2) (h.symm.trans h01.symm)
      · rcases List.mem_iff_getElem.mp hc1 with ⟨i, hi, rfl⟩
        have hi' : i < Q₀.length := hL1_len ▸ hi
        exact hdisj02_end0 _ (List.getElem_mem hi') ((hsv_old _ _).mp ((hL1_sv i hi').symm.trans hsv))
      · rcases List.mem_map.mp hc2 with ⟨a, ha, rfl⟩
        exact hAb_av2 a ha ((hsv_old _ _).mp hsv)
      · rcases List.mem_iff_getElem.mp hc3 with ⟨i, hi, rfl⟩
        have hi' : i < Q₁_rev.length := hL3_len ▸ hi
        have h := (hsv_old _ _).mp ((hL3_sv i hi').symm.trans hsv)
        rcases hQ1rev_vert _ (List.getElem_mem hi') with hp1 | ⟨q, hq, hfq⟩
        · exact hp12 (by by_contra hne; exact hΓ.2.1 p₁ p₂ hne (hp1.symm.trans h))
        · exact hdisj12_end1 q hq (hfq.symm.trans h)
    have hQ2_lift : M'.FlagPath (Quot.mk M'.vStep (M.oldFlag x₂))
        (Quot.mk M'.vStep (M.oldFlag Γ[p₂])) (Q₂.map M.oldFlag) := by
      rcases hQ₂ with ⟨rfl, hx2_p2⟩ | ⟨hpos2, h02', hlast2, hchain2, hnd2, hnev2⟩
      · exact Or.inl ⟨rfl, (hsv_old _ _).mpr hx2_p2⟩
      · right
        refine ⟨by simp [hpos2], ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.getElem_map]; exact (hsv_old _ _).mpr h02'
        · simp only [List.length_map, List.getElem_map,
            show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
          exact (hsv_old _ _).mpr hlast2
        · intro i hi
          have hi' : i.1 < Q₂.length := by simpa using i.2
          have hi1' : i.1 + 1 < Q₂.length := by simpa using hi
          simp only [Fin.getElem_fin, List.getElem_map,
            show M'.t0 (M.oldFlag _) = M.oldFlag (M.t0 _) from M.extT0_old _]
          exact (hsv_old _ _).mpr (hchain2 ⟨i.1, hi'⟩ hi1')
        · intro i j hij hsv
          have hi' : i.1 < Q₂.length := by simpa using i.2
          have hj' : j.1 < Q₂.length := by simpa using j.2
          simp only [Fin.getElem_fin, List.getElem_map] at hsv
          exact hnd2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin Q₂.length => x.1) h)))
            ((hsv_old _ _).mp hsv)
        · intro i heq
          have hi' : i.1 < Q₂.length := by simpa using i.2
          simp only [Fin.getElem_fin, List.getElem_map] at heq
          exact hnev2 ⟨i.1, hi'⟩ ((hsv_old _ _).mp heq)
    have hA2 : M'.SameFaceSide Γ' (M.oldFlag x₂) (M.oldFlag Γ[p₂]) :=
      hQ2_lift.sameFaceSide_avoiding hM' hΓ'_cyc
        (fun f hf c hc => by
          rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
          exact hQ2_av_Γ' q hq c hc)
        (fun c hc => hp2_av_Γ' c hc) rfl rfl
    -- (A3) `oldFlag Γ[p₂]` is NOT on `OnCycle Γ'`, so we cross to `oldFlag (M.t2 Γ[p₂])`!
    have hnot_on_p2 : ¬ M'.OnCycle Γ' (M.oldFlag Γ[p₂]) := by
      rintro ⟨c, hc, hse⟩
      rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
      rcases (M'.sameEdge_iff hM').mp hse with h | h | h | h
      · exact hp2_av_Γ' _ (List.getElem_mem hr) (h ▸ M'.sameVertex_refl _)
      · exact hp2_av_Γ' _ (List.getElem_mem (Nat.mod_lt _ hΓ'_cyc.1))
          ((hΓ'_cyc.2.2.2 ⟨r, hr⟩).symm.trans (h ▸ M'.sameVertex_refl _))
      · exact hp2_av_Γ' _ (List.getElem_mem hr) (h ▸ M'.sameVertex_t2 _)
      · have ht02 : M'.SameVertex (M'.t0 (Γ'[r]'hr)) (M'.t0 (M'.t2 (Γ'[r]'hr))) := by
          rw [hM'.t0_t2]; exact M'.sameVertex_t2 _
        exact hp2_av_Γ' _ (List.getElem_mem (Nat.mod_lt _ hΓ'_cyc.1))
          ((hΓ'_cyc.2.2.2 ⟨r, hr⟩).symm.trans (h ▸ ht02))
    have hA3 : M'.SameFaceSide Γ' (M.oldFlag Γ[p₂]) (M.oldFlag (M.t2 Γ[p₂])) := by
      rw [← M.extT2_old Γ[p₂]]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_p2⟩)
    exact Relation.EqvGen.trans _ (M.oldFlag x₂) _ hA1 (Relation.EqvGen.trans _ (M.oldFlag Γ[p₂]) _ hA2 hA3)
  -- Step 3 (Path B): lift the `faceStepOff (OnCycle Γ)`-chain on `onDiskSide Γ` from `g_back` to
  -- `M.t2 Γ[p₂]` directly to a `faceStepOff (OnCycle Γ')`-chain in `M'`!
  have hpath_B : M'.SameFaceSide Γ' (M.oldFlag g_back) (M.oldFlag (M.t2 Γ[p₂])) := by
    have hg_back_disk : T.onDiskSide Γ g_back := by
      obtain ⟨c, hc, heq⟩ := hAb.2.2.2.2.2.2.2.2.2.2 g_back (List.getElem_mem _)
      have hsf : M.SameFaceSide Γ g_back (M.t2 c) := by
        rw [heq]
        exact (Map.sameFace_iff_eqvGen.mp (Map.reverseCycle_flag_sameFace_t2 hM c).symm).mono
          fun _ _ h => Or.inl h
      exact Relation.EqvGen.trans _ (M.t2 c) _ hsf (hΓ_outer c hc).2
    have hp2_disk : T.onDiskSide Γ (M.t2 Γ[p₂]) := (hΓ_outer Γ[p₂] (List.getElem_mem p₂.2)).2
    have hchain_M : M.SameFaceSide Γ g_back (M.t2 Γ[p₂]) :=
      Relation.EqvGen.trans _ T.centerFlag _ hg_back_disk hp2_disk.symm
    -- Every `faceStepOff (OnCycle Γ)` step between flags on `onDiskSide Γ` lifts to `M'`!
    have hlift_step : ∀ a b : Fin M.F, T.onDiskSide Γ a → M.faceStepOff (M.OnCycle Γ) a b →
        M'.faceStepOff (M'.OnCycle Γ') (M.oldFlag a) (M.oldFlag b) := by
      intro a b ha_disk hab
      rcases hab with hf | ⟨rfl, hnot_on⟩
      · left
        rcases hf with rfl | rfl
        · exact Or.inl (M.extT0_old a).symm
        · right
          -- `a ∉ {x₀, t1 x₀, x₁, t1 x₁}` since all four are on `outerFlag`'s face (`onOuterSide Γ`)!
          have hnot_out : ∀ w : Fin M.F, M.SameFace T.outerFlag w → a ≠ w := by
            intro w hw heq
            subst heq
            have ho : T.onOuterSide Γ a :=
              (Map.sameFace_iff_eqvGen.mp hw.symm).mono fun _ _ h => Or.inl h
            exact (T.two_sides_dichotomy hΓ hsep a).2 ⟨ha_disk, ho⟩
          have hfx0 : M.SameFace T.outerFlag x₀ :=
            T.outerCorner_spec.1.trans (M.sameFace_faceStep_iterate x_out j₀)
          have hfx1 : M.SameFace T.outerFlag x₁ :=
            T.outerCorner_spec.1.trans (M.sameFace_faceStep_iterate x_out j₁)
          have h1 := hnot_out x₀ hfx0
          have h2 := hnot_out (M.t1 x₀) (hfx0.trans (M.sameFace_t1 x₀))
          have h3 := hnot_out x₁ hfx1
          have h4 := hnot_out (M.t1 x₁) (hfx1.trans (M.sameFace_t1 x₁))
          have ht1_eq : M'.t1 (M.oldFlag a) = M.oldFlag (M.t1 a) := by
            simp [M', Map.addEdge, Map.oldFlag, a.2, h1, h2, h3, h4]
          exact ht1_eq.symm
      · right
        refine ⟨(M.extT2_old a).symm, ?_⟩
        -- Could `oldFlag a` lie on `OnCycle Γ'`?
        rintro ⟨c, hc, hse⟩
        simp only [Γ', List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | ((hc1 | hc2) | hc3)
        · exact addEdge_not_sameEdge_new1_old x₀ x₁ a hse
        · rcases List.mem_iff_getElem.mp hc1 with ⟨i, hi, rfl⟩
          have hi' : i < Q₀.length := hL1_len ▸ hi
          have hse_M := (hse_old _ _).mp ((hL1_se i hi').symm.trans hse)
          -- All 4 flags of `a`'s edge are on `onDiskSide Γ` (since `¬ OnCycle Γ a`), contradicting `hQ0_outer`!
          have hdisk_all : T.onDiskSide Γ (Q₀[i]'hi') := by
            rcases (M.sameEdge_iff hM).mp hse_M.symm with h | h | h | h
            · exact h ▸ ha_disk
            · exact Relation.EqvGen.trans _ a _
                (h ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) ha_disk
            · exact Relation.EqvGen.trans _ a _
                (h ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) ha_disk
            · have h1 : M.SameFaceSide Γ (M.t0 (M.t2 a)) (M.t2 a) :=
                Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
              have h2 : M.SameFaceSide Γ (M.t2 a) a :=
                Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
              exact Relation.EqvGen.trans _ a _ (h ▸ Relation.EqvGen.trans _ _ _ h1 h2) ha_disk
          exact (T.two_sides_dichotomy hΓ hsep (Q₀[i]'hi')).2 ⟨hdisk_all, hQ0_outer _ (List.getElem_mem hi')⟩
        · rcases List.mem_map.mp hc2 with ⟨x, hx, rfl⟩
          obtain ⟨d, hd, rfl⟩ := hAb.2.2.2.2.2.2.2.2.2.2 x hx
          have hse_M := (hse_old _ _).mp hse
          exact hnot_on ⟨d, hd, ((M.sameEdge_t0 d).trans (M.sameEdge_t2 _)).trans hse_M⟩
        · rcases List.mem_iff_getElem.mp hc3 with ⟨i, hi, rfl⟩
          have hi' : i < Q₁_rev.length := hL3_len ▸ hi
          obtain ⟨q₁, hq₁, hq₁_se⟩ := hQ1rev_edge _ (List.getElem_mem hi')
          have hse_M := hq₁_se.symm.trans ((hse_old _ _).mp ((hL3_se i hi').symm.trans hse))
          have hdisk_all : T.onDiskSide Γ q₁ := by
            rcases (M.sameEdge_iff hM).mp hse_M.symm with h | h | h | h
            · exact h ▸ ha_disk
            · exact Relation.EqvGen.trans _ a _
                (h ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) ha_disk
            · exact Relation.EqvGen.trans _ a _
                (h ▸ Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) ha_disk
            · have h1 : M.SameFaceSide Γ (M.t0 (M.t2 a)) (M.t2 a) :=
                Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
              have h2 : M.SameFaceSide Γ (M.t2 a) a :=
                Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
              exact Relation.EqvGen.trans _ a _ (h ▸ Relation.EqvGen.trans _ _ _ h1 h2) ha_disk
          exact (T.two_sides_dichotomy hΓ hsep q₁).2 ⟨hdisk_all, hQ1_outer q₁ hq₁⟩
    -- Induct on `hchain_M : Relation.EqvGen (M.faceStepOff (M.OnCycle Γ)) g_back (M.t2 Γ[p₂])`!
    have hlift_eqv : ∀ a b : Fin M.F, M.SameFaceSide Γ a b → T.onDiskSide Γ a →
        M'.SameFaceSide Γ' (M.oldFlag a) (M.oldFlag b) := by
      intro a b hab
      induction hab with
      | refl x => intro _; exact Relation.EqvGen.refl _
      | rel x y hxy =>
        intro hx
        exact Relation.EqvGen.rel _ _ (hlift_step x y hx hxy)
      | symm x y hxy ih =>
        intro hy
        have hx : T.onDiskSide Γ x := Relation.EqvGen.trans _ y _ hxy hy
        exact (ih hx).symm
      | trans x y z hxy hyz ih1 ih2 =>
        intro hx
        have hy : T.onDiskSide Γ y := Relation.EqvGen.trans _ x _ hxy.symm hx
        exact Relation.EqvGen.trans _ (M.oldFlag y) _ (ih1 hx) (ih2 hy)
    exact hlift_eqv g_back (M.t2 Γ[p₂]) hchain_M hg_back_disk
  -- Combine Steps 1, 2, 3 to contradict `Map.cycle_two_sides` on `(M', Γ')`!
  obtain ⟨_, hsep_M', _⟩ := Map.cycle_two_sides hM' hχ' hΓ'_cyc
  exact hsep_M' M.newFlag1 hnew1_mem
    (Relation.EqvGen.trans _ (M.oldFlag g_back) _ hside_const
      (Relation.EqvGen.trans _ (M.oldFlag (M.t2 Γ[p₂])) _ hpath_B hpath_A.symm))

end TracedMap

/-! ## 6. Lifting triple cyclic order to `CyclicSublist` for arbitrary `k` -/

/-- `L.idxOf (L[i]) ≤ i`. -/
private theorem idxOf_le_of_getElem {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.idxOf (L[i]'hi) ≤ i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ]
      by_cases h : a = rest[i']'(by simp at hi; omega)
      · rw [← h, List.idxOf_cons_self]; exact Nat.zero_le _
      · rw [List.idxOf_cons_ne _ h]
        exact Nat.succ_le_succ (ih (by simp at hi; omega))

/-- A list whose indices in `L` are strictly increasing is a `Sublist` of `L`. -/
private theorem sublist_of_strictMono_idxOf {xs L : List ℕ}
    (hsub : ∀ x ∈ xs, x ∈ L)
    (hmono : ∀ (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length), a < b →
      L.idxOf (xs[a]'ha) < L.idxOf (xs[b]'hb)) :
    xs.Sublist L := by
  induction xs generalizing L with
  | nil => exact List.nil_sublist L
  | cons x rest ih =>
    have hxL : x ∈ L := hsub x List.mem_cons_self
    have hidx_lt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
    let L₁ := L.take (L.idxOf x)
    let L₂ := L.drop (L.idxOf x + 1)
    have hsplit : L = L₁ ++ x :: L₂ := by
      have h1 := List.take_append_drop (L.idxOf x) L
      have hdrop : L.drop (L.idxOf x) = x :: L₂ := by
        rw [List.drop_eq_getElem_cons hidx_lt, List.getElem_idxOf]
      rw [← hdrop]; exact h1.symm
    have hrest_sub : ∀ y ∈ rest, y ∈ L₂ := by
      intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
      have hlt := hmono 0 (k + 1) (by simp) (by simp [hk]) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      have hy_lt : L.idxOf (rest[k]'hk) < L.length :=
        List.idxOf_lt_length_iff.mpr (hsub _ (List.mem_cons_of_mem x hy))
      have hget : L₂[L.idxOf (rest[k]'hk) - (L.idxOf x + 1)]'(by simp [L₂]; omega) = rest[k]'hk := by
        simp only [L₂, List.getElem_drop]
        have : L.idxOf x + 1 + (L.idxOf (rest[k]'hk) - (L.idxOf x + 1)) = L.idxOf (rest[k]'hk) := by omega
        simp only [this, List.getElem_idxOf]
      rw [← hget]; exact List.getElem_mem _
    have hidx_L2 : ∀ y ∈ rest, L₂.idxOf y + (L.idxOf x + 1) = L.idxOf y := by
      intro y hy
      have hy2 : y ∈ L₂ := hrest_sub y hy
      have hy_lt2 : L₂.idxOf y < L₂.length := List.idxOf_lt_length_iff.mpr hy2
      have hlt_y : L.idxOf x < L.idxOf y := by
        rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
        have h := hmono 0 (k + 1) (by simp) (by simp [hk]) (by omega)
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h
      have hle1 : L.idxOf y ≤ L₂.idxOf y + (L.idxOf x + 1) := by
        have hlen2 : L₂.length = L.length - (L.idxOf x + 1) := List.length_drop
        have hx_lt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr (hsub x List.mem_cons_self)
        have hlt_len : L₂.idxOf y + (L.idxOf x + 1) < L.length := by omega
        have hget : L[L₂.idxOf y + (L.idxOf x + 1)]'hlt_len = y := by
          have h1 := List.getElem_idxOf hy_lt2
          have h2 : L₂[L₂.idxOf y]'hy_lt2 = L[L.idxOf x + 1 + L₂.idxOf y]'(by omega) :=
            List.getElem_drop
          have h3 : L[L₂.idxOf y + (L.idxOf x + 1)]'hlt_len = L[L.idxOf x + 1 + L₂.idxOf y]'(by omega) := by
            congr 1; omega
          exact h3.trans (h2.symm.trans h1)
        have hle := idxOf_le_of_getElem (L := L) hlt_len
        rwa [hget] at hle
      have hle2 : L₂.idxOf y + (L.idxOf x + 1) ≤ L.idxOf y := by
        have hy_lt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr (hsub y (List.mem_cons_of_mem x hy))
        have hget : L₂[L.idxOf y - (L.idxOf x + 1)]'(by simp [L₂]; omega) = y := by
          simp only [L₂, List.getElem_drop]
          have : L.idxOf x + 1 + (L.idxOf y - (L.idxOf x + 1)) = L.idxOf y := by omega
          simp only [this, List.getElem_idxOf]
        have := idxOf_le_of_getElem (L := L₂) (i := L.idxOf y - (L.idxOf x + 1)) (by simp [L₂]; omega)
        rw [hget] at this
        omega
      omega
    have hrest_sl : rest.Sublist L₂ := ih hrest_sub fun a b ha hb hab => by
      have hm := hmono (a + 1) (b + 1) (by simp [ha]) (by simp [hb]) (by omega)
      simp only [List.getElem_cons_succ] at hm
      have ha' := hidx_L2 (rest[a]'ha) (List.getElem_mem ha)
      have hb' := hidx_L2 (rest[b]'hb) (List.getElem_mem hb)
      omega
    rw [hsplit]
    exact (List.Sublist.cons_cons x hrest_sl).trans (List.sublist_append_right L₁ (x :: L₂))

/-- If `xs` is a duplicate-free list of elements of a duplicate-free list `Ω` whose triples all
respect the cyclic order of `Ω` (`¬ CyclicBetween (Ω.idxOf xs[a]) (Ω.idxOf xs[b]) (Ω.idxOf xs[c])`
for `a < b < c`), then `CyclicSublist xs Ω`. -/
theorem cyclicSublist_of_triple_order {xs Ω : List ℕ} (hΩ : Ω.Nodup) (hxs : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ Ω)
    (htri : ∀ (a b c : ℕ) (ha : a < xs.length) (hb : b < xs.length) (hc : c < xs.length),
      a < b → b < c →
      ¬ CyclicBetween (Ω.idxOf (xs[a]'ha)) (Ω.idxOf (xs[b]'hb)) (Ω.idxOf (xs[c]'hc))) :
    CyclicSublist xs Ω := by
  cases hxs_eq : xs with
  | nil => exact ⟨0, List.nil_sublist _⟩
  | cons x₀ rest =>
    subst hxs_eq
    let r := Ω.idxOf x₀
    refine ⟨r, sublist_of_strictMono_idxOf (fun y hy => List.mem_rotate.mpr (hsub y hy)) ?_⟩
    have hx0_mem : x₀ ∈ Ω := hsub x₀ List.mem_cons_self
    have hr_lt : r < Ω.length := List.idxOf_lt_length_iff.mpr hx0_mem
    have h0_idx : (Ω.rotate r).idxOf x₀ = 0 := by
      rw [CyclicSublist.idxOf_rotate hΩ r hx0_mem]
      have : r % Ω.length = r := Nat.mod_eq_of_lt hr_lt
      rw [this]
      have : r + (Ω.length - r) = Ω.length := by omega
      rw [this, Nat.mod_self]
    have hrot_get0 : (Ω.rotate r)[0]'(by rw [List.length_rotate]; omega) = x₀ := by
      have hx0_rot : x₀ ∈ Ω.rotate r := List.mem_rotate.mpr hx0_mem
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx0_rot)
      simp only [h0_idx] at h; exact h
    have hidx_ne_zero : ∀ {y : ℕ}, y ∈ Ω → y ≠ x₀ → (Ω.rotate r).idxOf y ≠ 0 := by
      intro y hy hyne h0
      have hy_rot : y ∈ Ω.rotate r := List.mem_rotate.mpr hy
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy_rot)
      simp only [h0] at h
      exact hyne (h.symm.trans hrot_get0)
    intro a b ha hb hab
    have ha_mem : (x₀ :: rest)[a]'ha ∈ Ω := hsub _ (List.getElem_mem ha)
    have hb_mem : (x₀ :: rest)[b]'hb ∈ Ω := hsub _ (List.getElem_mem hb)
    have hab_ne : (x₀ :: rest)[a]'ha ≠ (x₀ :: rest)[b]'hb :=
      fun heq => by have := (List.Nodup.getElem_inj_iff hxs).mp heq; omega
    cases a with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [h0_idx]
      have hne0 := hidx_ne_zero hb_mem (fun h => hab_ne h.symm)
      omega
    | succ a' =>
      have hntri := htri 0 (a' + 1) b (by simp) ha hb (by omega) hab
      have hcb_rot : ¬ CyclicBetween ((Ω.rotate r).idxOf x₀)
          ((Ω.rotate r).idxOf ((x₀ :: rest)[a' + 1]'ha))
          ((Ω.rotate r).idxOf ((x₀ :: rest)[b]'hb)) := by
        rw [CyclicSublist.idxOf_rotate hΩ r hx0_mem,
            CyclicSublist.idxOf_rotate hΩ r ha_mem,
            CyclicSublist.idxOf_rotate hΩ r hb_mem,
            cyclicBetween_add_mod hr_lt (List.idxOf_lt_length_iff.mpr ha_mem)
              (List.idxOf_lt_length_iff.mpr hb_mem)]
        simpa only [List.getElem_cons_zero] using hntri
      rw [h0_idx] at hcb_rot
      have hne_a0 := hidx_ne_zero ha_mem (fun heq => by
        have := (List.Nodup.getElem_inj_iff hxs).mp (show (x₀ :: rest)[a' + 1]'ha = (x₀ :: rest)[0]'(by simp) from heq)
        omega)
      have hne_b0 := hidx_ne_zero hb_mem (fun heq => by
        have := (List.Nodup.getElem_inj_iff hxs).mp (show (x₀ :: rest)[b]'hb = (x₀ :: rest)[0]'(by simp) from heq)
        omega)
      have hne_ab : (Ω.rotate r).idxOf ((x₀ :: rest)[a' + 1]'ha) ≠
          (Ω.rotate r).idxOf ((x₀ :: rest)[b]'hb) := by
        intro heq
        have ha_rot : (x₀ :: rest)[a' + 1]'ha ∈ Ω.rotate r := List.mem_rotate.mpr ha_mem
        have hb_rot : (x₀ :: rest)[b]'hb ∈ Ω.rotate r := List.mem_rotate.mpr hb_mem
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha_rot)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb_rot)
        simp_all
      unfold CyclicBetween at hcb_rot
      split_ifs at hcb_rot <;> omega

namespace TracedMap

/-- **Annulus `k`-path cyclic-order theorem**: given `k` pairwise vertex-disjoint `FlagPath`s from
a `CyclicSublist` `[s_0, …, s_{k-1}]` of `S.sites` to distinct vertices `[t_0, …, t_{k-1}]` of a
positively oriented separating cycle `Γ` (whose vertex labels are `vs`, `vs.Nodup`), staying on
`onOuterSide Γ` and avoiding `Γ` before their endpoints, `[t_0, …, t_{k-1}]` is a `CyclicSublist`
of `vs`. -/
theorem annulus_paths_cyclicSublist {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS_nd : S.sites.Nodup)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (hΓ_orient : ∀ g ∈ Γ, T.orient g = true)
    (hΓ_outer : ∀ g ∈ Γ, T.onOuterSide Γ g ∧ T.onDiskSide Γ (T.map.t2 g))
    {vs : List ℕ} (hvs_labs : Γ.map T.map.lab = vs.map some) (hvs_nd : vs.Nodup)
    {k : ℕ} (s t : Fin k → ℕ) (p : Fin k → Fin Γ.length)
    (Q : Fin k → List (Fin T.map.F))
    (hs_cyc : CyclicSublist (List.ofFn s) S.sites)
    (ht_eq : ∀ r : Fin k, T.map.lab Γ[p r] = some (t r))
    (hp_inj : Function.Injective p)
    (hQ : ∀ r : Fin k, ∃ fs : Fin T.map.F, T.map.lab fs = some (s r) ∧
      T.map.toMap.FlagPath (Quot.mk T.map.vStep fs) (Quot.mk T.map.vStep Γ[p r]) (Q r))
    (hQ_av : ∀ r : Fin k, ∀ f ∈ Q r, ∀ c ∈ Γ, ¬ T.map.SameVertex c f)
    (hQ_e : ∀ r : Fin k, ∀ f ∈ Q r, ¬ T.map.OnCycle Γ f)
    (hQ_disj_v : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ f₁ ∈ Q r₁, ∀ f₂ ∈ Q r₂, ¬ T.map.SameVertex f₁ f₂)
    (hQ_disj_end : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ f₁ ∈ Q r₁, ¬ T.map.SameVertex f₁ Γ[p r₂]) :
    CyclicSublist (List.ofFn t) vs := by
  have hvs_len : vs.length = Γ.length := by
    have h := congrArg List.length hvs_labs; simpa using h.symm
  have hvs_get : ∀ i : Fin Γ.length, T.map.lab Γ[i] = some (vs[i.1]'(hvs_len.symm ▸ i.2)) := by
    intro i
    have h := congrArg (fun l => l[i.1]?) hvs_labs
    rw [List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by simp [hvs_len])] at h
    simpa [List.getElem_map] using Option.some.inj h
  have ht_val : ∀ r : Fin k, t r = vs[(p r).1]'(hvs_len.symm ▸ (p r).2) := fun r =>
    Option.some.inj ((ht_eq r).symm.trans (hvs_get (p r)))
  have ht_mem : ∀ x ∈ List.ofFn t, x ∈ vs := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
    rw [ht_val r]; exact List.getElem_mem _
  have ht_nd : (List.ofFn t).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < k := by simpa using ha
    have hb' : b < k := by simpa using hb
    simp only [List.getElem_ofFn] at heq
    rw [ht_val ⟨a, ha'⟩, ht_val ⟨b, hb'⟩] at heq
    have hp_eq := Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp heq)
    exact Fin.ext (show a = b from congrArg Fin.val (hp_inj hp_eq))
  have hs_nd : (List.ofFn s).Nodup := hs_cyc.nodup hS_nd
  have hs_inj : Function.Injective s := fun a b hab => by
    have hget : (List.ofFn s)[a.1]'(by simp) = (List.ofFn s)[b.1]'(by simp) := by simpa using hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp hget)
  -- Obtain the corner positions `pos : Fin S.sites.length → ℕ` along `T.outerCorner`.
  obtain ⟨_, pos, hpos_mono, hpos_lt, hpos_lab⟩ := T.outerCorner_spec
  -- Helper: given 3 indices `a, b, c : Fin k` with `pos(s a) < pos(s b) < pos(s c)`, apply `annulus_three_paths_order`.
  have horder_of_pos : ∀ a b c : Fin k,
      let ia := S.sites.idxOf (s a)
      let ib := S.sites.idxOf (s b)
      let ic := S.sites.idxOf (s c)
      (ha_m : ia < S.sites.length) → (hb_m : ib < S.sites.length) → (hc_m : ic < S.sites.length) →
      pos ⟨ia, ha_m⟩ < pos ⟨ib, hb_m⟩ → pos ⟨ib, hb_m⟩ < pos ⟨ic, hc_m⟩ →
      ¬ CyclicBetween (p a).1 (p b).1 (p c).1 := by
    intro a b c ia ib ic ha_m hb_m hc_m hlt1 hlt2
    have hne_ab : a ≠ b := fun h => by
      subst h; exact ne_of_lt hlt1 rfl
    have hne_ac : a ≠ c := fun h => by
      subst h; exact ne_of_lt (lt_trans hlt1 hlt2) rfl
    have hne_bc : b ≠ c := fun h => by
      subst h; exact ne_of_lt hlt2 rfl
    have hlab_pos : ∀ (r : Fin k) (hm : S.sites.idxOf (s r) < S.sites.length),
        T.map.lab (T.map.faceStep^[pos ⟨S.sites.idxOf (s r), hm⟩] T.outerCorner) = some (s r) := by
      intro r hm
      rw [hpos_lab ⟨S.sites.idxOf (s r), hm⟩]
      congr 1; exact List.getElem_idxOf hm
    have hQ_at : ∀ (r : Fin k) (hm : S.sites.idxOf (s r) < S.sites.length),
        T.map.toMap.FlagPath (Quot.mk T.map.vStep (T.map.faceStep^[pos ⟨S.sites.idxOf (s r), hm⟩] T.outerCorner))
          (Quot.mk T.map.vStep Γ[p r]) (Q r) := by
      intro r hm
      obtain ⟨fs, hfs, hfp⟩ := hQ r
      have hsv : T.map.SameVertex (T.map.faceStep^[pos ⟨S.sites.idxOf (s r), hm⟩] T.outerCorner) fs :=
        T.valid.2.2 _ _ _ (hlab_pos r hm) hfs
      rwa [hsv]
    have hs_sv_ne : ∀ (r₁ r₂ : Fin k) (hm₁ : S.sites.idxOf (s r₁) < S.sites.length)
        (hm₂ : S.sites.idxOf (s r₂) < S.sites.length), r₁ ≠ r₂ →
        ¬ T.map.SameVertex (T.map.faceStep^[pos ⟨S.sites.idxOf (s r₁), hm₁⟩] T.outerCorner)
          (T.map.faceStep^[pos ⟨S.sites.idxOf (s r₂), hm₂⟩] T.outerCorner) := by
      intro r₁ r₂ hm₁ hm₂ hne hsv
      have heq := (hlab_pos r₁ hm₁).symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans (hlab_pos r₂ hm₂))
      exact hne (hs_inj (Option.some.inj heq))
    exact T.annulus_three_paths_order hΓ hsep hΓ_orient hΓ_outer hlt1 hlt2 (hpos_lt ⟨ic, hc_m⟩)
      (hp_inj.ne hne_ab) (hp_inj.ne hne_ac) (hp_inj.ne hne_bc)
      (hQ_at a ha_m) (hQ_at b hb_m) (hQ_at c hc_m)
      (hQ_av a) (hQ_av b) (hQ_av c) (hQ_e a) (hQ_e b)
      (hQ_disj_v a b hne_ab) (hQ_disj_end a b hne_ab) (hQ_disj_end b a hne_ab.symm)
      (hQ_disj_v a c hne_ac) (hQ_disj_end a c hne_ac) (hQ_disj_end c a hne_ac.symm)
      (hQ_disj_v b c hne_bc) (hQ_disj_end b c hne_bc) (hQ_disj_end c b hne_bc.symm)
      (hs_sv_ne a b ha_m hb_m hne_ab) (hs_sv_ne a c ha_m hc_m hne_ac) (hs_sv_ne b c hb_m hc_m hne_bc)
  -- Apply `cyclicSublist_of_triple_order`!
  apply cyclicSublist_of_triple_order hvs_nd ht_nd ht_mem
  intro a b c ha hb hc hab hbc
  simp only [List.length_ofFn] at ha hb hc
  simp only [List.getElem_ofFn]
  let ha' : Fin k := ⟨a, ha⟩
  let hb' : Fin k := ⟨b, hb⟩
  let hc' : Fin k := ⟨c, hc⟩
  have hidx_t : ∀ r : Fin k, vs.idxOf (t r) = (p r).1 := fun r => by
    rw [ht_val r]
    exact List.Nodup.idxOf_getElem hvs_nd (p r).1 (hvs_len.symm ▸ (p r).2)
  rw [hidx_t ha', hidx_t hb', hidx_t hc']
  -- Since `CyclicSublist (List.ofFn s) S.sites`, `CyclicBetween (S.sites.idxOf s a) (S.sites.idxOf s c) (S.sites.idxOf s b)`!
  have hma : S.sites.idxOf (s ha') < S.sites.length :=
    List.idxOf_lt_length_iff.mpr (hs_cyc.subset _ (List.mem_ofFn.mpr ⟨ha', rfl⟩))
  have hmb : S.sites.idxOf (s hb') < S.sites.length :=
    List.idxOf_lt_length_iff.mpr (hs_cyc.subset _ (List.mem_ofFn.mpr ⟨hb', rfl⟩))
  have hmc : S.sites.idxOf (s hc') < S.sites.length :=
    List.idxOf_lt_length_iff.mpr (hs_cyc.subset _ (List.mem_ofFn.mpr ⟨hc', rfl⟩))
  have hcb_s : CyclicBetween (S.sites.idxOf (s ha')) (S.sites.idxOf (s hc')) (S.sites.idxOf (s hb')) := by
    rw [← hs_cyc.cyclicBetween_iff hS_nd (List.mem_ofFn.mpr ⟨ha', rfl⟩)
      (List.mem_ofFn.mpr ⟨hc', rfl⟩) (List.mem_ofFn.mpr ⟨hb', rfl⟩)]
    have hia : (List.ofFn s).idxOf (s ha') = a := by
      have h := List.Nodup.idxOf_getElem hs_nd a (by simp [ha]); simpa using h
    have hib : (List.ofFn s).idxOf (s hb') = b := by
      have h := List.Nodup.idxOf_getElem hs_nd b (by simp [hb]); simpa using h
    have hic : (List.ofFn s).idxOf (s hc') = c := by
      have h := List.Nodup.idxOf_getElem hs_nd c (by simp [hc]); simpa using h
    rw [hia, hib, hic]
    unfold CyclicBetween; split_ifs <;> omega
  -- Split into the 3 cyclic orderings of `ia, ib, ic` satisfying `CyclicBetween ia ic ib`!
  set ia := S.sites.idxOf (s ha')
  set ib := S.sites.idxOf (s hb')
  set ic := S.sites.idxOf (s hc')
  have hia_ic : ia ≠ ic := by
    intro heq
    have h1 := List.getElem_idxOf hma
    have h2 := List.getElem_idxOf hmc
    have hs_eq : s ha' = s hc' := by rw [← h1, ← h2]; congr 1
    have hfin := hs_inj hs_eq
    simp [ha', hc'] at hfin; omega
  have hcases : (ia < ib ∧ ib < ic) ∨ (ib < ic ∧ ic < ia) ∨ (ic < ia ∧ ia < ib) := by
    unfold CyclicBetween at hcb_s
    split_ifs at hcb_s <;> omega
  have hne_ab : (p ha').1 ≠ (p hb').1 := fun h => by have := hp_inj (Fin.ext h); simp [ha', hb'] at this; omega
  have hne_ac : (p ha').1 ≠ (p hc').1 := fun h => by have := hp_inj (Fin.ext h); simp [ha', hc'] at this; omega
  have hne_bc : (p hb').1 ≠ (p hc').1 := fun h => by have := hp_inj (Fin.ext h); simp [hb', hc'] at this; omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact horder_of_pos ha' hb' hc' hma hmb hmc
      (hpos_mono (Fin.mk_lt_mk.mpr h1)) (hpos_mono (Fin.mk_lt_mk.mpr h2))
  · have hno := horder_of_pos hb' hc' ha' hmb hmc hma
      (hpos_mono (Fin.mk_lt_mk.mpr h1)) (hpos_mono (Fin.mk_lt_mk.mpr h2))
    intro hcb; apply hno; unfold CyclicBetween at hcb ⊢; split_ifs at hcb ⊢ <;> omega
  · have hno := horder_of_pos hc' ha' hb' hmc hma hmb
      (hpos_mono (Fin.mk_lt_mk.mpr h1)) (hpos_mono (Fin.mk_lt_mk.mpr h2))
    intro hcb; apply hno; unfold CyclicBetween at hcb ⊢; split_ifs at hcb ⊢ <;> omega

end TracedMap

end

end MinorDecomp

