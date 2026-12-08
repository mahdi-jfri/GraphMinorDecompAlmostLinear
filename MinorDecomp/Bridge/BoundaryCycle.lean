module

public import GraphMinor.GM09.RuralClean
public import GraphMinor.GM09.Section2e
public import GraphMinor.Surface.ArcTools
public import MinorDecomp.Bridge.Society
import MinorDecomp.Wram.FastArithHook

/-!
# Boundary cycle subdivision of an `O`-arc (Step C1 helper)

Given an `O`-arc `C ⊆ X` parameterized by `φ : Circle ≃ₜ C`, a cyclic permutation `Ω` of a finite
subset of `ℕ` listed in cyclic order by a duplicate-free list `ω : List ℕ`, and an injective
embedding `pt : ℕ → X` of `Ω.bar` into `C` agreeing with `φ`, this file subdivides `C` into a
simple cycle of `k ≥ 3` topological arcs `e 0, …, e (k - 1)` meeting only at their shared
endpoints `v 0, …, v (k - 1)` such that the points `pt ω[j]` appear at strictly increasing
indices `idx j : Fin k`.
-/

@[expose] public section

namespace MinorDecomp

open Set Topology GraphMinor.Surface GraphMinor.GM09 unitInterval

/-! ## Circle arcs and `IsLineWithEnds` -/

/-- The parameterized arc on `C` from angle `a` to angle `b` via `φ : Circle ≃ₜ C`. -/
noncomputable def circleArcMap {X : Type*} [TopologicalSpace X] {C : Set X} (φ : Circle ≃ₜ C)
    (a b : ℝ) (u : unitInterval) : X :=
  (φ (Circle.exp (a + (u : ℝ) * (b - a)))).1

/-- The image of `circleArcMap φ a b`. -/
noncomputable def circleArc {X : Type*} [TopologicalSpace X] {C : Set X} (φ : Circle ≃ₜ C) (a b : ℝ) : Set X :=
  range (circleArcMap φ a b)

theorem circleArc_eq_image_Icc {X : Type*} [TopologicalSpace X] {C : Set X} (φ : Circle ≃ₜ C)
    {a b : ℝ} (hab : a < b) :
    circleArc φ a b = (fun t : ℝ => (φ (Circle.exp t)).1) '' Icc a b := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨a + (u : ℝ) * (b - a), ⟨?_, ?_⟩, rfl⟩
    · have : 0 ≤ (u : ℝ) * (b - a) := mul_nonneg u.2.1 (by wr_linarith)
      wr_linarith
    · have : (u : ℝ) * (b - a) ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right u.2.2 (by wr_linarith)
      wr_linarith
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    have hd : 0 < b - a := sub_pos.mpr hab
    refine ⟨⟨(t - a) / (b - a), div_nonneg (by wr_linarith) hd.le, (div_le_one hd).mpr (by wr_linarith)⟩, ?_⟩
    simp only [circleArcMap]
    exact congrArg (fun r => (φ (Circle.exp r)).1) (by rw [div_mul_cancel₀ _ hd.ne']; ring)

theorem circleArc_subset {X : Type*} [TopologicalSpace X] {C : Set X} (φ : Circle ≃ₜ C)
    (a b : ℝ) : circleArc φ a b ⊆ C := by
  rintro _ ⟨u, rfl⟩
  exact (φ _).2

theorem circle_exp_injOn_Ico {a : ℝ} : InjOn Circle.exp (Ico a (a + 2 * Real.pi)) := by
  intro s hs t ht heq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm_lt : (m : ℝ) < 1 := by wr_nlinarith [hm, hs.1, hs.2, ht.1, ht.2]
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by wr_nlinarith [hm, hs.1, hs.2, ht.1, ht.2]
  have hm0 : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast hm_lt
    have h2' : -1 < m := by exact_mod_cast hm_gt
    wr_omega
  subst hm0
  simp at hm
  wr_linarith

theorem circle_exp_injOn_Icc {a b : ℝ} (hlt : b - a < 2 * Real.pi) :
    InjOn Circle.exp (Icc a b) := by
  intro s hs t ht heq
  exact circle_exp_injOn_Ico (a := a) ⟨hs.1, by wr_linarith [hs.2]⟩ ⟨ht.1, by wr_linarith [ht.2]⟩ heq

theorem isLineWithEnds_circleArc {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (φ : Circle ≃ₜ C) {a b : ℝ} (hab : a < b) (hlt : b - a < 2 * Real.pi) :
    IsLineWithEnds (circleArc φ a b) (φ (Circle.exp a)).1 (φ (Circle.exp b)).1 := by
  have harc : IsArcMap (circleArcMap φ a b) := by
    refine ⟨?_, ?_⟩
    · refine continuous_subtype_val.comp (φ.continuous.comp (Circle.exp.continuous.comp ?_))
      exact continuous_const.add (continuous_subtype_val.mul continuous_const)
    · intro u v heq
      have hφ := φ.injective (Subtype.ext heq)
      have hu : a + (u : ℝ) * (b - a) ∈ Icc a b :=
        ⟨by wr_nlinarith [u.2.1], by wr_nlinarith [u.2.2]⟩
      have hv : a + (v : ℝ) * (b - a) ∈ Icc a b :=
        ⟨by wr_nlinarith [v.2.1], by wr_nlinarith [v.2.2]⟩
      have hlin := circle_exp_injOn_Icc hlt hu hv hφ
      have hmul : (u : ℝ) * (b - a) = (v : ℝ) * (b - a) := by wr_linarith
      exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hab).ne' hmul)
  have hL := harc.isLineWithEnds
  have h0 : circleArcMap φ a b 0 = (φ (Circle.exp a)).1 := by
    simp [circleArcMap]
  have h1 : circleArcMap φ a b 1 = (φ (Circle.exp b)).1 := by
    simp [circleArcMap]
  rwa [h0, h1] at hL

/-! ## Orbit-list helpers for `CyclicPerm` -/

/-- Any triple `(L[i], L[j], L[l])` with `i < j < l` in an orbit list of `Ω` is clockwise. -/
theorem isClockwise3_of_isOrbitList {α : Type*} {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l < L.length) :
    Ω.IsClockwise3 (L[i]'(by wr_omega)) (L[j]'(by wr_omega)) (L[l]'hl) := by
  have hi : i < L.length := by wr_omega
  have hj : j < L.length := by wr_omega
  have hmem := CyclicPerm.isOrbitList_mem_interval_of_lt hL hij hjl hl
  exact hmem.2

/-- For a nonempty nodup list `Ω : List ℕ`, `Ω` is an orbit list of `sitesToCyclicPerm Ω hΩ`. -/
theorem sitesToCyclicPerm_isOrbitList {Ω : List ℕ} (hΩ : Ω.Nodup) (hne : Ω ≠ []) :
    (sitesToCyclicPerm Ω hΩ).IsOrbitList Ω := by
  refine ⟨hΩ, hne, rfl, fun i hi => ?_⟩
  have h1 := sitesToCyclicPerm_iterate Ω hΩ 1 (List.getElem_mem hi)
  rw [Function.iterate_one, List.Nodup.idxOf_getElem hΩ i hi] at h1
  exact h1

/-- Strictly increasing triples in `Ω : List ℕ` are clockwise in `sitesToCyclicPerm Ω hΩ`. -/
theorem sitesToCyclicPerm_isClockwise3_of_lt {Ω : List ℕ} (hΩ : Ω.Nodup)
    {i j l : ℕ} (hi : i < Ω.length) (hj : j < Ω.length) (hl : l < Ω.length)
    (hij : i < j) (hjl : j < l) :
    (sitesToCyclicPerm Ω hΩ).IsClockwise3 (Ω[i]'hi) (Ω[j]'hj) (Ω[l]'hl) := by
  have hne : Ω ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  exact isClockwise3_of_isOrbitList (sitesToCyclicPerm_isOrbitList hΩ hne) hij hjl hl

/-! ## Subdividing `C` into a simple `k`-cycle (`k ≥ 3`) -/

/-- A subdivision of an `O`-arc `C` (parameterized by `φ : Circle ≃ₜ C`) into a simple cycle of
`k ≥ 3` arcs meeting only at their endpoints, carrying a list `ω` of vertices at strictly
increasing indices `idx`. -/
structure BoundaryCycleData {X : Type*} [TopologicalSpace X] (C : Set X) (φ : Circle ≃ₜ C)
    (ω : List ℕ) (pt : ℕ → X) where
  /-- Number of vertices / edges of the cycle. -/
  k : ℕ
  /-- At least `3` vertices so the cycle is simple. -/
  hk : 3 ≤ k
  /-- Cycle vertices on `C`. -/
  v : Fin k → X
  /-- Distinctness of cycle vertices. -/
  hv_inj : Function.Injective v
  /-- Every cycle vertex lies on `C`. -/
  hv_mem : ∀ i : Fin k, v i ∈ C
  /-- Cycle edges (arcs on `C`). -/
  e : Fin k → Set X
  /-- Each edge is a line connecting `v i` to `v ((i + 1) % k)`. -/
  he_line : ∀ i : Fin k, IsLineWithEnds (e i) (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩)
  /-- Every edge lies in `C`. -/
  he_sub : ∀ i : Fin k, e i ⊆ C
  /-- The edges cover `C`. -/
  hcover : (⋃ i : Fin k, e i) = C
  /-- Each edge meets `range v` precisely in its two endpoints. -/
  he_inter_V : ∀ i : Fin k,
    e i ∩ range v = {v i, v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩}
  /-- Distinct edges meet only at cycle vertices. -/
  he_disj : ∀ i j : Fin k, i ≠ j → e i ∩ e j ⊆ range v
  /-- Strictly increasing placement of `ω` among the cycle vertices. -/
  idx : Fin ω.length → Fin k
  /-- `idx` is strictly monotone. -/
  hmono : StrictMono idx
  /-- `v (idx j) = pt ω[j]` for every `j`. -/
  hpt : ∀ j : Fin ω.length, v (idx j) = pt ω[j]

/-- Build a `BoundaryCycleData` from any strictly increasing sequence of `k ≥ 3` angles
`θ : Fin k → ℝ` spanning strictly less than `2π` and a strictly monotone `idx`. -/
theorem boundaryCycleData_of_angles {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (φ : Circle ≃ₜ C) {ω : List ℕ} {pt : ℕ → X} {k : ℕ} (hk : 3 ≤ k)
    (θ : Fin k → ℝ) (hθ_mono : StrictMono θ)
    (hθ_span : θ ⟨k - 1, by wr_omega⟩ < θ ⟨0, by wr_omega⟩ + 2 * Real.pi)
    (idx : Fin ω.length → Fin k) (hmono : StrictMono idx)
    (hpt : ∀ j : Fin ω.length, (φ (Circle.exp (θ (idx j)))).1 = pt ω[j]) :
    Nonempty (BoundaryCycleData C φ ω pt) := by
  let z0 : Fin k := ⟨0, by wr_omega⟩
  let zLast : Fin k := ⟨k - 1, by wr_omega⟩
  have hθ_ge0 : ∀ i : Fin k, θ z0 ≤ θ i := fun i =>
    hθ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hθ_leLast : ∀ i : Fin k, θ i ≤ θ zLast := fun i =>
    hθ_mono.monotone (Fin.mk_le_mk.mpr (by wr_omega))
  have hθ_lt2pi : ∀ i : Fin k, θ i < θ z0 + 2 * Real.pi := fun i =>
    lt_of_le_of_lt (hθ_leLast i) hθ_span
  let θNext : Fin k → ℝ := fun i =>
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ else θ z0 + 2 * Real.pi
  have hθ_lt_next : ∀ i : Fin k, θ i < θNext i := by
    intro i
    dsimp only [θNext]
    split_ifs with h
    · exact hθ_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    · exact hθ_lt2pi i
  have hθ_gap : ∀ i : Fin k, θNext i - θ i < 2 * Real.pi := by
    intro i
    dsimp only [θNext]
    split_ifs with h
    · have h1 := hθ_lt2pi ⟨i.1 + 1, h⟩
      have h2 := hθ_ge0 i
      wr_linarith
    · have hi_pos : (0 : ℕ) < i.1 := by wr_omega
      have h1 : θ z0 < θ i := hθ_mono (Fin.mk_lt_mk.mpr hi_pos)
      wr_linarith
  have hθNext_exp : ∀ i : Fin k,
      Circle.exp (θNext i) = Circle.exp (θ ⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩) := by
    intro i
    dsimp only [θNext]
    split_ifs with h
    · congr 1; apply congrArg θ; apply Fin.ext; exact (Nat.mod_eq_of_lt h).symm
    · have hi : i.1 + 1 = k := by wr_omega
      have hfin : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩ : Fin k) = z0 := by
        apply Fin.ext; dsimp only [z0]; rw [hi, Nat.mod_self]
      rw [hfin]
      exact Circle.exp_eq_exp.mpr ⟨1, by ring⟩
  let v : Fin k → X := fun i => (φ (Circle.exp (θ i))).1
  let e : Fin k → Set X := fun i => circleArc φ (θ i) (θNext i)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hφ := φ.injective (Subtype.ext hij)
    have hθeq := circle_exp_injOn_Ico (a := θ z0)
      ⟨hθ_ge0 i, hθ_lt2pi i⟩ ⟨hθ_ge0 j, hθ_lt2pi j⟩ hφ
    exact hθ_mono.injective hθeq
  have he_eq_Icc : ∀ i : Fin k,
      e i = (fun t : ℝ => (φ (Circle.exp t)).1) '' Icc (θ i) (θNext i) :=
    fun i => circleArc_eq_image_Icc φ (hθ_lt_next i)
  -- Key uniqueness of angle in `[θ 0, θ 0 + 2π]` modulo endpoints
  have hIcc_eq_mod : ∀ {s t : ℝ}, θ z0 ≤ s → s ≤ θ z0 + 2 * Real.pi →
      θ z0 ≤ t → t ≤ θ z0 + 2 * Real.pi →
      Circle.exp s = Circle.exp t →
      s = t ∨ (s = θ z0 ∧ t = θ z0 + 2 * Real.pi) ∨ (s = θ z0 + 2 * Real.pi ∧ t = θ z0) := by
    intro s t hs0 hs1 ht0 ht1 heq
    by_cases hs' : s = θ z0 + 2 * Real.pi
    · by_cases ht' : t = θ z0 + 2 * Real.pi
      · left; wr_linarith
      · right; right
        refine ⟨hs', ?_⟩
        have hs0' : Circle.exp (θ z0) = Circle.exp t := by
          rw [← heq, hs']; exact Circle.exp_eq_exp.mpr ⟨-1, by ring⟩
        exact (circle_exp_injOn_Ico (a := θ z0) ⟨le_rfl, by wr_linarith [Real.pi_pos]⟩
          ⟨ht0, lt_of_le_of_ne ht1 ht'⟩ hs0').symm
    · by_cases ht' : t = θ z0 + 2 * Real.pi
      · right; left
        refine ⟨?_, ht'⟩
        have ht0' : Circle.exp s = Circle.exp (θ z0) := by
          rw [heq, ht']; exact Circle.exp_eq_exp.mpr ⟨1, by ring⟩
        exact circle_exp_injOn_Ico (a := θ z0) ⟨hs0, lt_of_le_of_ne hs1 hs'⟩
          ⟨le_rfl, by wr_linarith [Real.pi_pos]⟩ ht0'
      · left
        exact circle_exp_injOn_Ico (a := θ z0) ⟨hs0, lt_of_le_of_ne hs1 hs'⟩
          ⟨ht0, lt_of_le_of_ne ht1 ht'⟩ heq
  have hθNext_le : ∀ i : Fin k, θNext i ≤ θ z0 + 2 * Real.pi := by
    intro i; dsimp only [θNext]; split_ifs with h
    · exact (hθ_lt2pi ⟨i.1 + 1, h⟩).le
    · exact le_rfl
  refine ⟨⟨k, hk, v, hv_inj, fun i => (φ _).2, e, ?_, fun i => circleArc_subset φ _ _, ?_, ?_, ?_,
    idx, hmono, hpt⟩⟩
  · -- `he_line`
    intro i
    have hL := isLineWithEnds_circleArc φ (hθ_lt_next i) (hθ_gap i)
    rwa [hθNext_exp i] at hL
  · -- `hcover`
    refine Subset.antisymm (iUnion_subset fun i => circleArc_subset φ _ _) fun x hx => ?_
    let z : Circle := φ.symm ⟨x, hx⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let t : ℝ := toIcoMod h2pi (θ z0) (Complex.arg (z : ℂ))
    have ht_mem : t ∈ Ico (θ z0) (θ z0 + 2 * Real.pi) :=
      toIcoMod_mem_Ico h2pi (θ z0) (Complex.arg (z : ℂ))
    have ht_exp : Circle.exp t = z := by
      rw [← Circle.exp_arg z]
      refine Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi (θ z0) (Complex.arg (z : ℂ)), ?_⟩
      have hdiv := toIcoMod_add_toIcoDiv_mul h2pi (θ z0) (Complex.arg (z : ℂ))
      dsimp only [t]; push_cast; wr_linarith
    have ht_pt : (φ (Circle.exp t)).1 = x := by
      rw [ht_exp]; simp [z]
    -- Find largest `i` with `θ i ≤ t`!
    let S_idx : Finset (Fin k) := Finset.univ.filter (fun i => θ i ≤ t)
    have hSne : S_idx.Nonempty := ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_mem.1⟩⟩
    let i := S_idx.max' hSne
    have hi_le : θ i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_idx hSne)).2
    have ht_le : t ≤ θNext i := by
      dsimp only [θNext]
      split_ifs with h
      · by_contra hgt
        push Not at hgt
        have hmem : (⟨i.1 + 1, h⟩ : Fin k) ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := Finset.le_max' S_idx _ hmem
        have : i.1 + 1 ≤ i.1 := hle
        wr_omega
      · exact ht_mem.2.le
    rw [mem_iUnion]
    refine ⟨i, ?_⟩
    rw [he_eq_Icc i]
    exact ⟨t, ⟨hi_le, ht_le⟩, ht_pt⟩
  · -- `he_inter_V`
    intro i
    ext x
    constructor
    · rintro ⟨hxe, ⟨j, rfl⟩⟩
      rw [he_eq_Icc i] at hxe
      obtain ⟨s, ⟨hs1, hs2⟩, hseq⟩ := hxe
      have hφ := φ.injective (Subtype.ext hseq)
      have hs0 : θ z0 ≤ s := (hθ_ge0 i).trans hs1
      have hs_top : s ≤ θ z0 + 2 * Real.pi := hs2.trans (hθNext_le i)
      rcases hIcc_eq_mod hs0 hs_top (hθ_ge0 j) (hθ_lt2pi j).le hφ with rfl | ⟨_, hjtop⟩ | ⟨hstop, hj0⟩
      · -- `θ i ≤ θ j ≤ θNext i`
        by_cases hij : j = i
        · left; rw [hij]
        · right
          dsimp only [θNext] at hs2
          split_ifs at hs2 with hi1
          · have h1 : i.1 < j.1 := lt_of_le_of_ne (hθ_mono.le_iff_le.mp hs1)
              (fun h => hij (Fin.ext h.symm))
            have h2 : j.1 ≤ i.1 + 1 := hθ_mono.le_iff_le.mp hs2
            have hj_eq : j = ⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩ := by
              apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt hi1]; wr_omega
            rw [hj_eq]; rfl
          · exfalso
            have hi_last : i.1 = k - 1 := by wr_omega
            have h1 : i.1 ≤ j.1 := hθ_mono.le_iff_le.mp hs1
            have : j.1 < k := j.2
            exact hij (Fin.ext (by wr_omega))
      · wr_linarith [hθ_lt2pi j]
      · -- `s = θ z0 + 2π` and `θ j = θ z0`, so `j = z0` and `i = zLast`!
        have hjz0 : j = z0 := hθ_mono.injective hj0
        have hi_last : ¬ i.1 + 1 < k := by
          intro h
          simp only [θNext, h, ↓reduceDIte] at hs2
          wr_linarith [hθ_lt2pi ⟨i.1 + 1, h⟩]
        have hfin : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by wr_omega)⟩ : Fin k) = z0 := by
          apply Fin.ext; dsimp only [z0]; rw [show i.1 + 1 = k by wr_omega, Nat.mod_self]
        right; rw [hjz0, hfin]; rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, ⟨i, rfl⟩⟩
        rw [he_eq_Icc i]; exact ⟨θ i, ⟨le_rfl, (hθ_lt_next i).le⟩, rfl⟩
      · refine ⟨?_, ⟨_, rfl⟩⟩
        rw [he_eq_Icc i]
        refine ⟨θNext i, ⟨(hθ_lt_next i).le, le_rfl⟩, ?_⟩
        dsimp only [v]
        rw [hθNext_exp i]
  · -- `he_disj`
    intro i j hij x ⟨hxi, hxj⟩
    rw [he_eq_Icc i] at hxi
    rw [he_eq_Icc j] at hxj
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hxi
    obtain ⟨t, ⟨ht1, ht2⟩, hteq⟩ := hxj
    have hφ := φ.injective (Subtype.ext hteq)
    rcases hIcc_eq_mod ((hθ_ge0 j).trans ht1) (ht2.trans (hθNext_le j))
        ((hθ_ge0 i).trans hs1) (hs2.trans (hθNext_le i)) hφ with rfl | ⟨ht0, hs_top⟩ | ⟨ht_top, hs0⟩
    · -- `t ∈ Icc (θ i) (θNext i) ∩ Icc (θ j) (θNext j)` with `i ≠ j`!
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · -- `i < j`, so `θNext i ≤ θ j ≤ t ≤ θNext i`, hence `t = θ j`!
        have hi1 : i.1 + 1 < k := by wr_omega
        have hle : θNext i ≤ θ j := by
          simp only [θNext, hi1, ↓reduceDIte]
          exact hθ_mono.monotone (Fin.mk_le_mk.mpr (by wr_omega))
        have ht_eq : t = θ j := le_antisymm (hs2.trans hle) ht1
        exact ⟨j, by rw [ht_eq]⟩
      · -- `j < i`, so `θNext j ≤ θ i ≤ t ≤ θNext j`, hence `t = θ i`!
        have hj1 : j.1 + 1 < k := by wr_omega
        have hle : θNext j ≤ θ i := by
          simp only [θNext, hj1, ↓reduceDIte]
          exact hθ_mono.monotone (Fin.mk_le_mk.mpr (by wr_omega))
        have ht_eq : t = θ i := le_antisymm (ht2.trans hle) hs1
        exact ⟨i, by rw [ht_eq]⟩
    · exact ⟨z0, by rw [hs_top]; dsimp only [v]; rw [Circle.exp_add, Circle.exp_two_pi, mul_one]⟩
    · exact ⟨z0, by rw [hs0]⟩

/-- **Main boundary subdivision theorem:** given `φ : Circle ≃ₜ C`, a clockwise-ordered duplicate-free
list `ω` enumerating `Ω.bar`, and an injective point assignment `pt : ℕ → X` into `C` agreeing with
`φ` on clockwise triples of `Ω`, there exists a `BoundaryCycleData C φ ω pt`. -/
theorem exists_boundaryCycleData {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (φ : Circle ≃ₜ C) {Ω : CyclicPerm ℕ} {ω : List ℕ}
    (hω_nodup : ω.Nodup) (hω_bar : {w | w ∈ ω} = Ω.bar)
    (hω_cw : ∀ (i j l : ℕ) (hi : i < ω.length) (hj : j < ω.length) (hl : l < ω.length),
      i < j → j < l → Ω.IsClockwise3 (ω[i]'hi) (ω[j]'hj) (ω[l]'hl))
    {pt : ℕ → X} (hpt_inj : InjOn pt Ω.bar) (hpt_mem : ∀ w ∈ Ω.bar, pt w ∈ C)
    (hag : ∀ v₁ v₂ v₃ : ℕ, Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = pt v₁ ∧
        (φ (Circle.exp t₂)).1 = pt v₂ ∧
        (φ (Circle.exp t₃)).1 = pt v₃) :
    Nonempty (BoundaryCycleData C φ ω pt) := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Helper: get a canonical angle in `[a, a + 2π)` for any `w ∈ Ω.bar`
  have hang : ∀ (a : ℝ) (w : ℕ), w ∈ Ω.bar →
      ∃ t : ℝ, a ≤ t ∧ t < a + 2 * Real.pi ∧ (φ (Circle.exp t)).1 = pt w := by
    intro a w hw
    let z : Circle := φ.symm ⟨pt w, hpt_mem w hw⟩
    let t : ℝ := toIcoMod h2pi a (Complex.arg (z : ℂ))
    have ht_mem := toIcoMod_mem_Ico h2pi a (Complex.arg (z : ℂ))
    have ht_exp : Circle.exp t = z := by
      rw [← Circle.exp_arg z]
      refine Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi a (Complex.arg (z : ℂ)), ?_⟩
      have hdiv := toIcoMod_add_toIcoDiv_mul h2pi a (Complex.arg (z : ℂ))
      dsimp only [t]; push_cast; wr_linarith
    exact ⟨t, ht_mem.1, ht_mem.2, by rw [ht_exp]; simp [z]⟩
  have hmem_bar : ∀ j : Fin ω.length, ω[j] ∈ Ω.bar := fun j =>
    hω_bar ▸ List.getElem_mem j.2
  by_cases hlen : 3 ≤ ω.length
  · -- Case `ω.length ≥ 3`: use `k = ω.length`, `idx = id`, no dummy vertices!
    obtain ⟨t₀, -, -, ht₀⟩ := hang 0 (ω[0]'(by wr_omega)) (hmem_bar ⟨0, by wr_omega⟩)
    choose α hα_ge hα_lt hα_pt using fun j : Fin ω.length => hang t₀ ω[j] (hmem_bar j)
    have hα0 : α ⟨0, by wr_omega⟩ = t₀ := by
      have hφ : Circle.exp (α ⟨0, by wr_omega⟩) = Circle.exp t₀ :=
        φ.injective (Subtype.ext ((hα_pt ⟨0, by wr_omega⟩).trans ht₀.symm))
      exact circle_exp_injOn_Ico (a := t₀) ⟨hα_ge _, hα_lt _⟩ ⟨le_rfl, by wr_linarith⟩ hφ
    have hα_pos : ∀ j : Fin ω.length, 0 < j.1 → t₀ < α j := by
      intro j hj
      refine lt_of_le_of_ne (hα_ge j) (fun heq => ?_)
      have hpteq : pt (ω[j.1]'j.2) = pt (ω[0]'(by wr_omega)) :=
        (hα_pt j).symm.trans (by rw [← heq, ht₀])
      have hweq := hpt_inj (hmem_bar j) (hmem_bar ⟨0, by wr_omega⟩) hpteq
      have hidx : j.1 = 0 := (List.Nodup.getElem_inj_iff hω_nodup).mp hweq
      wr_omega
    have hα_mono : StrictMono α := by
      intro i j hij
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by wr_omega⟩ := Fin.ext hi0
        rw [hi_eq, hα0]
        exact hα_pos j (by wr_omega)
      · have hcw := hω_cw 0 i.1 j.1 (by wr_omega) i.2 j.2 (by wr_omega) hij
        obtain ⟨s₀, s₁, s₂, h01, h12, h20, hs₀, hs₁, hs₂⟩ := hag _ _ _ hcw
        have hφ0 : Circle.exp t₀ = Circle.exp s₀ :=
          φ.injective (Subtype.ext (ht₀.trans hs₀.symm))
        let s₁' := s₁ + (t₀ - s₀)
        let s₂' := s₂ + (t₀ - s₀)
        have hδ_exp : ∀ x : ℝ, Circle.exp (x + (t₀ - s₀)) = Circle.exp x := by
          intro x
          rw [Circle.exp_add, Circle.exp_sub, hφ0, div_self', mul_one]
        have hs₁_range : s₁' ∈ Ico t₀ (t₀ + 2 * Real.pi) :=
          ⟨by dsimp only [s₁']; wr_linarith, by dsimp only [s₁']; wr_linarith⟩
        have hs₂_range : s₂' ∈ Ico t₀ (t₀ + 2 * Real.pi) :=
          ⟨by dsimp only [s₂']; wr_linarith, by dsimp only [s₂']; wr_linarith⟩
        have hs₁_eq : α i = s₁' := by
          have hφ1 : Circle.exp (α i) = Circle.exp s₁' := by
            rw [hδ_exp s₁]
            exact φ.injective (Subtype.ext ((hα_pt i).trans hs₁.symm))
          exact circle_exp_injOn_Ico (a := t₀) ⟨hα_ge i, hα_lt i⟩ hs₁_range hφ1
        have hs₂_eq : α j = s₂' := by
          have hφ2 : Circle.exp (α j) = Circle.exp s₂' := by
            rw [hδ_exp s₂]
            exact φ.injective (Subtype.ext ((hα_pt j).trans hs₂.symm))
          exact circle_exp_injOn_Ico (a := t₀) ⟨hα_ge j, hα_lt j⟩ hs₂_range hφ2
        rw [hs₁_eq, hs₂_eq]; dsimp only [s₁', s₂']; wr_linarith
    exact boundaryCycleData_of_angles φ hlen α hα_mono
      (by rw [hα0]; exact hα_lt ⟨ω.length - 1, by wr_omega⟩) id strictMono_id hα_pt
  · -- Case `ω.length < 3`: `k = 3`, pad with `3 - ω.length` dummy angles!
    have hlt3 : ω.length = 0 ∨ ω.length = 1 ∨ ω.length = 2 := by wr_omega
    rcases hlt3 with h0 | h1 | h2
    · let θ : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
      refine boundaryCycleData_of_angles φ (le_refl 3) θ ?_ ?_
        (fun j => (by have := j.2; wr_omega : False).elim)
        (fun j => (by have := j.2; wr_omega : False).elim)
        (fun j => (by have := j.2; wr_omega : False).elim)
      · intro i j hij; fin_cases i <;> fin_cases j <;> (simp_all [θ]; try wr_linarith)
      · simp [θ]; wr_linarith
    · obtain ⟨t₀, -, -, ht₀⟩ := hang 0 (ω[0]'(by wr_omega)) (hmem_bar ⟨0, by wr_omega⟩)
      let θ : Fin 3 → ℝ := ![t₀, t₀ + 2 * Real.pi / 3, t₀ + 4 * Real.pi / 3]
      refine boundaryCycleData_of_angles φ (le_refl 3) θ ?_ ?_
        (fun j => ⟨j.1, by wr_omega⟩) (fun _ _ h => h) ?_
      · intro i j hij; fin_cases i <;> fin_cases j <;> (simp_all [θ]; try wr_linarith)
      · simp [θ]; wr_linarith
      · intro j
        have hj : j.1 = 0 := by wr_omega
        have hj' : j = ⟨0, by wr_omega⟩ := Fin.ext hj
        rw [hj']; simpa [θ] using ht₀
    · obtain ⟨t₀, -, -, ht₀⟩ := hang 0 (ω[0]'(by wr_omega)) (hmem_bar ⟨0, by wr_omega⟩)
      obtain ⟨t₁, ht₁_ge, ht₁_lt, ht₁⟩ := hang t₀ (ω[1]'(by wr_omega)) (hmem_bar ⟨1, by wr_omega⟩)
      have ht01 : t₀ < t₁ := by
        refine lt_of_le_of_ne ht₁_ge (fun heq => ?_)
        have hpteq : pt (ω[1]'(by wr_omega)) = pt (ω[0]'(by wr_omega)) := by
          rw [← ht₁, ← heq, ht₀]
        have hweq := hpt_inj (hmem_bar ⟨1, by wr_omega⟩) (hmem_bar ⟨0, by wr_omega⟩) hpteq
        have hidx : (1 : ℕ) = 0 := (List.Nodup.getElem_inj_iff hω_nodup).mp hweq
        wr_omega
      let t₂ : ℝ := (t₁ + (t₀ + 2 * Real.pi)) / 2
      let θ : Fin 3 → ℝ := ![t₀, t₁, t₂]
      refine boundaryCycleData_of_angles φ (le_refl 3) θ ?_ ?_
        (fun j => ⟨j.1, by wr_omega⟩) (fun _ _ h => h) ?_
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [θ, t₂] <;> wr_linarith
      · simp [θ, t₂]; wr_linarith
      · intro j
        have hj : j.1 = 0 ∨ j.1 = 1 := by wr_omega
        rcases hj with hj0 | hj1
        · have hj' : j = ⟨0, by wr_omega⟩ := Fin.ext hj0
          rw [hj']; simpa [θ] using ht₀
        · have hj' : j = ⟨1, by wr_omega⟩ := Fin.ext hj1
          rw [hj']; simpa [θ] using ht₁

end MinorDecomp
