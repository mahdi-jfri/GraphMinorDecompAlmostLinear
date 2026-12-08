module

public import MinorDecomp.Nest.CutPaste
public import MinorDecomp.Planar.BookGrid
public import MinorDecomp.Planar.OriMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Embedding a cut-and-paste disk map into a cylindrical surface mesh

This file proves the geometric-combinatorial bridge needed for **Lemma 10.9**
(`lem:surface-constants`, "Cylindrical grids with prescribed pairings", Section 10):

Given any nonempty `SurfaceWord W` and a `CutData M (surfaceWordToPaired W)` (produced by
`exists_surfaceWord_cutData` in `MinorDecomp/Nest/CutPaste.lean`), the underlying graph
`graphOfMap M` is a minor of `surfaceMesh W M_ord` for every sufficiently large mesh order
`M_ord ≥ M₀` (`cutData_hasMinor_surfaceMesh`).

## Proof overview

1. **Extended 2-page book layout (`bookGrid_extended`):** Embeds a 2-page book graph on `N`
   vertices with upper chords `Elo` satisfying `L' ≤ a < b < N` and lower chords `Eup` into
   `grid N (N + 1)` so that `Elo` occupies the upper triangle (`L' ≤ i < j < N`), `Eup` occupies
   the lower triangle (`i > j`), each `k ≤ L'` extends straight upward along column `k` to
   `(0, k)`, and vertex `N - 1` extends right to `(N - 1, N)` and straight upward along column `N`
   to `(0, N)`.
2. **Boundary-preserving spanning tree (`disk_oriMap_book_data`):** Converts the slit sphere map
   `D = C.slitMap` into a planar `OriMap`, deletes the single wrap-around outer-face edge
   `e_{L-1}`, extends the remaining outer path `P` of length `L - 1` to a spanning tree `T ⊇ P`,
   and shifts its unique face cycle by `1` so that `v_1, …, v_{L-1}` appear at `0, …, L - 2`,
   `v_0` appears at `N - 1`, and every exterior chord satisfies `L - 2 ≤ a < b < N`.
3. **Row-0 surface-word interval layout & L-path routing (`row0Owner`, `cutData_hasMinor_surfaceMesh`):**
   Partitions cycle `0` of `surfaceMesh W M_ord` into `L` cyclically contiguous intervals
   `I_0, …, I_{L-1}` aligned with the surface-word matching `surfaceWordPairs W M_ord`, routes
   the `L` boundary vertices from the top of the shifted `grid N (N + 1)` across rows `1 .. L`
   by pairwise disjoint 3-segment L-paths, and glues boundary vertices sharing an `M`-vertex
   along the matching edges of `surfaceWordPairs W M_ord`.
-/

namespace MinorDecomp

/-! ## 1. Extended 2-page book embedding in `grid N (N + 1)` -/

section ExtendedBook

private def rMax (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  E.foldl (fun acc e => if e.1 = v then max acc e.2 else acc) v

private def uMin (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  E.foldl (fun acc e => if e.2 = v then min acc e.1 else acc) v

private lemma foldl_rMax_spec (E : List (ℕ × ℕ)) (v acc : ℕ) :
    acc ≤ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc ∧
    (∀ e ∈ E, e.1 = v → e.2 ≤ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc) ∧
    (E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc = acc ∨
      ∃ b, (v, b) ∈ E ∧ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc = b) := by
  induction E generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
  | cons e E ih =>
    simp only [List.foldl_cons]
    by_cases h1 : e.1 = v
    · simp only [h1, ↓reduceIte]
      rcases ih (max acc e.2) with ⟨hle, hmem, hor⟩
      refine ⟨(le_max_left _ _).trans hle, ?_, ?_⟩
      · intro e' he' h1'
        rcases List.mem_cons.mp he' with rfl | he'E
        · exact (le_max_right _ _).trans hle
        · exact hmem e' he'E h1'
      · rcases hor with heq | ⟨b, hbE, heq⟩
        · rcases le_total acc e.2 with hle2 | hle2
          · right; refine ⟨e.2, List.mem_cons_self |> fun hm => by rwa [← h1], by rw [heq, max_eq_right hle2]⟩
          · left; rw [heq, max_eq_left hle2]
        · right; exact ⟨b, List.mem_cons_of_mem e hbE, heq⟩
    · simp only [h1, ↓reduceIte]
      rcases ih acc with ⟨hle, hmem, hor⟩
      refine ⟨hle, ?_, ?_⟩
      · intro e' he' h1'
        rcases List.mem_cons.mp he' with rfl | he'E
        · exact absurd h1' h1
        · exact hmem e' he'E h1'
      · rcases hor with heq | ⟨b, hbE, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨b, List.mem_cons_of_mem e hbE, heq⟩

private lemma foldl_uMin_spec (E : List (ℕ × ℕ)) (v acc : ℕ) :
    E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc ≤ acc ∧
    (∀ e ∈ E, e.2 = v → E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc ≤ e.1) ∧
    (E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc = acc ∨
      ∃ a, (a, v) ∈ E ∧ E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc = a) := by
  induction E generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
  | cons e E ih =>
    simp only [List.foldl_cons]
    by_cases h2 : e.2 = v
    · simp only [h2, ↓reduceIte]
      rcases ih (min acc e.1) with ⟨hle, hmem, hor⟩
      refine ⟨hle.trans (min_le_left _ _), ?_, ?_⟩
      · intro e' he' h2'
        rcases List.mem_cons.mp he' with rfl | he'E
        · exact hle.trans (min_le_right _ _)
        · exact hmem e' he'E h2'
      · rcases hor with heq | ⟨a, haE, heq⟩
        · rcases le_total acc e.1 with hle1 | hle1
          · left; rw [heq, min_eq_left hle1]
          · right; refine ⟨e.1, List.mem_cons_self |> fun hm => by rwa [← h2], by rw [heq, min_eq_right hle1]⟩
        · right; exact ⟨a, List.mem_cons_of_mem e haE, heq⟩
    · simp only [h2, ↓reduceIte]
      rcases ih acc with ⟨hle, hmem, hor⟩
      refine ⟨hle, ?_, ?_⟩
      · intro e' he' h2'
        rcases List.mem_cons.mp he' with rfl | he'E
        · exact absurd h2' h2
        · exact hmem e' he'E h2'
      · rcases hor with heq | ⟨a, haE, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨a, List.mem_cons_of_mem e haE, heq⟩

private lemma le_rMax (E : List (ℕ × ℕ)) (v : ℕ) : v ≤ rMax E v :=
  (foldl_rMax_spec E v v).1

private lemma le_rMax_of_mem {E : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ E) : b ≤ rMax E a :=
  (foldl_rMax_spec E a a).2.1 (a, b) h rfl

private lemma mem_of_lt_rMax {E : List (ℕ × ℕ)} {v : ℕ} (h : v < rMax E v) : (v, rMax E v) ∈ E := by
  rcases (foldl_rMax_spec E v v).2.2 with heq | ⟨b, hb, heq⟩
  · unfold rMax at h; omega
  · unfold rMax; rwa [heq]

private lemma rMax_lt {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E) {v : ℕ} (hv : v < N) :
    rMax E v < N := by
  rcases Nat.eq_or_lt_of_le (le_rMax E v) with heq | hlt
  · omega
  · exact (hNC.1 _ (mem_of_lt_rMax hlt)).2

private lemma uMin_le (E : List (ℕ × ℕ)) (v : ℕ) : uMin E v ≤ v :=
  (foldl_uMin_spec E v v).1

private lemma uMin_le_of_mem {E : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ E) : uMin E b ≤ a :=
  (foldl_uMin_spec E b b).2.1 (a, b) h rfl

private lemma mem_of_uMin_lt {E : List (ℕ × ℕ)} {v : ℕ} (h : uMin E v < v) : (uMin E v, v) ∈ E := by
  rcases (foldl_uMin_spec E v v).2.2 with heq | ⟨a, ha, heq⟩
  · unfold uMin at h; omega
  · unfold uMin; rwa [heq]

private def hHi (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if rMax E v = v then v
  else if uMin E (rMax E v) = v then rMax E v
  else rMax E v - 1

private def vLo (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if uMin E v = v then v else uMin E v + 1

private lemma le_hHi (E : List (ℕ × ℕ)) (v : ℕ) : v ≤ hHi E v := by
  unfold hHi; have := le_rMax E v; split_ifs <;> omega

private lemma hHi_lt {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E) {v : ℕ} (hv : v < N) :
    hHi E v < N := by
  unfold hHi; have := rMax_lt hNC hv; split_ifs <;> omega

private lemma vLo_le (E : List (ℕ × ℕ)) (v : ℕ) : vLo E v ≤ v := by
  unfold vLo; have := uMin_le E v; split_ifs <;> omega

private lemma oneSide_disj' {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E)
    {v w i j : ℕ} (hvw : v ≠ w)
    (hv : (i = v ∧ v ≤ j ∧ j ≤ hHi E v) ∨ (j = v ∧ vLo E v ≤ i ∧ i ≤ v))
    (hw : (i = w ∧ w ≤ j ∧ j ≤ hHi E w) ∨ (j = w ∧ vLo E w ≤ i ∧ i ≤ w)) :
    False := by
  have hcross : ∀ {a b : ℕ}, a ≠ b → a ≤ b → b ≤ hHi E a → vLo E b ≤ a → False := by
    intro a b hab h1 h2 h3
    have hlt : a < b := by omega
    have hu_lt : uMin E b < a := by
      unfold vLo at h3; have := uMin_le E b; split_ifs at h3 <;> omega
    have hb_lt : b < rMax E a := by
      unfold hHi at h2; have := le_rMax E a
      split_ifs at h2 with h_eq h_up
      · omega
      · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt'
        · omega
        · exact hlt'
      · omega
    exact hNC.2 _ (mem_of_uMin_lt (by omega)) _ (mem_of_lt_rMax (by omega)) ⟨hu_lt, hlt, hb_lt⟩
  rcases hv with ⟨rfl, hv1, hv2⟩ | ⟨rfl, hv1, hv2⟩ <;>
    rcases hw with ⟨hw0, hw1, hw2⟩ | ⟨hw0, hw1, hw2⟩
  · exact hvw hw0
  · subst hw0; exact hcross hvw hv1 hv2 hw1
  · subst hw0; exact hcross hvw.symm hw1 hw2 hv1
  · exact hvw hw0

/-- Extended book branch cells in `(row, col) ∈ Fin N × Fin (N + 1)`:
- `Elo` lives in the upper triangle `i < j` (every chord `(a, b) ∈ Elo` has `L' ≤ a < b < N`),
- `Eup` lives in the lower triangle `i > j`,
- each `v ≤ L'` gets the upward vertical column `(0, v), …, (v, v)`,
- vertex `N - 1` gets column `N` `(0, N), …, (N - 1, N)`. -/
private def extBookCells (N L' : ℕ) (Elo Eup : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  -- Upper triangle (`Elo`): horizontal `(v, v .. hHi Elo v)` and vertical `(vLo Elo v .. v, v)`
  ((List.range (hHi Elo v + 1 - v)).map fun d => (v, v + d)) ++
  ((List.range (v + 1 - vLo Elo v)).map fun d => (vLo Elo v + d, v)) ++
  -- Lower triangle (`Eup`): vertical `(v .. hHi Eup v, v)` and horizontal `(v, vLo Eup v .. v)`
  ((List.range (hHi Eup v + 1 - v)).map fun d => (v + d, v)) ++
  ((List.range (v + 1 - vLo Eup v)).map fun d => (v, vLo Eup v + d)) ++
  -- Upward strip for `v ≤ L'`: `(0 .. v, v)`
  (if v ≤ L' then (List.range (v + 1)).map fun i => (i, v) else []) ++
  -- Right+upward column `N` for `v = N - 1`: `(0 .. N - 1, N)`
  (if v = N - 1 then (List.range N).map fun i => (i, N) else [])

private lemma mem_extBookCells_iff {N L' : ℕ} {Elo Eup : List (ℕ × ℕ)}
    (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup) {v : ℕ} (hv : v < N) (i j : ℕ) :
    (i, j) ∈ extBookCells N L' Elo Eup v ↔
      (i = v ∧ v ≤ j ∧ j ≤ hHi Elo v) ∨
      (j = v ∧ vLo Elo v ≤ i ∧ i ≤ v) ∨
      (j = v ∧ v ≤ i ∧ i ≤ hHi Eup v) ∨
      (i = v ∧ vLo Eup v ≤ j ∧ j ≤ v) ∨
      (v ≤ L' ∧ j = v ∧ i ≤ v) ∨
      (v = N - 1 ∧ j = N ∧ i < N) := by
  have h1 := le_hHi Elo v; have h2 := vLo_le Elo v
  have h3 := le_hHi Eup v; have h4 := vLo_le Eup v
  simp only [extBookCells, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (((((⟨d, hd, hEq⟩ | ⟨d, hd, hEq⟩) | ⟨d, hd, hEq⟩) | ⟨d, hd, hEq⟩) | h5) | h6)
    · cases hEq; exact Or.inl ⟨rfl, by omega, by omega⟩
    · cases hEq; exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    · cases hEq; exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    · cases hEq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
    · split_ifs at h5 with hle
      · simp only [List.mem_map, List.mem_range] at h5
        rcases h5 with ⟨r, hr, hEq⟩; cases hEq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hle, rfl, by omega⟩))))
      · simp at h5
    · split_ifs at h6 with heq
      · simp only [List.mem_map, List.mem_range] at h6
        rcases h6 with ⟨r, hr, hEq⟩; cases hEq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heq, rfl, hr⟩))))
      · simp at h6
  · rintro (⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ |
      ⟨hle, rfl, hi⟩ | ⟨heq, rfl, hi⟩)
    · left; left; left; left; left; exact ⟨j - i, by omega, Prod.ext rfl (by omega)⟩
    · left; left; left; left; right; exact ⟨i - vLo Elo j, by omega, Prod.ext (by omega) rfl⟩
    · left; left; left; right; exact ⟨i - j, by omega, Prod.ext (by omega) rfl⟩
    · left; left; right; exact ⟨j - vLo Eup i, by omega, Prod.ext rfl (by omega)⟩
    · left; right; simp only [hle, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨i, by omega, rfl⟩
    · right; simp only [heq, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩

/-- Every cell `(i, j) ∈ extBookCells N L' Elo Eup v` lies in `[0, N) × [0, N + 1)`. -/
private lemma extBookCells_bounds {N L' : ℕ} {Elo Eup : List (ℕ × ℕ)}
    (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup)
    {v : ℕ} (hv : v < N) {i j : ℕ} (hmem : (i, j) ∈ extBookCells N L' Elo Eup v) :
    i < N ∧ j < N + 1 := by
  rw [mem_extBookCells_iff hNC_lo hNC_up hv] at hmem
  have h1 := hHi_lt hNC_lo hv; have h2 := hHi_lt hNC_up hv
  rcases hmem with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    omega

/-- When every `Elo` chord has `L' ≤ a < b < N`, distinct vertices `v ≠ w` have disjoint
`extBookCells`. -/
private lemma extBookCells_disjoint {N L' : ℕ} {Elo Eup : List (ℕ × ℕ)}
    (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup)
    (hElo_ge : ∀ e ∈ Elo, L' ≤ e.1)
    {v w : ℕ} (hv : v < N) (hw : w < N) (hvw : v ≠ w)
    {i j : ℕ} (hmv : (i, j) ∈ extBookCells N L' Elo Eup v)
    (hmw : (i, j) ∈ extBookCells N L' Elo Eup w) : False := by
  -- Helper: if `x < L'`, `hHi Elo x = x` and `vLo Elo x = x`; if `x ≥ L'` and `vLo Elo x < x`, `L' < vLo Elo x`.
  have hHi_of_lt : ∀ x, x < L' → hHi Elo x = x := fun x hx => by
    have hrm : rMax Elo x = x := by
      rcases Nat.eq_or_lt_of_le (le_rMax Elo x) with h | h
      · exact h.symm
      · exfalso; have := hElo_ge _ (mem_of_lt_rMax h); dsimp at this; omega
    simp [hHi, hrm]
  have hvLo_of_le : ∀ x, x ≤ L' → vLo Elo x = x := fun x hx => by
    have hum : uMin Elo x = x := by
      rcases Nat.eq_or_lt_of_le (uMin_le Elo x) with h | h
      · exact h
      · exfalso
        have hm := mem_of_uMin_lt h
        have h1 := hElo_ge _ hm; have h2 := (hNC_lo.1 _ hm).1; dsimp at h1 h2; omega
    simp [vLo, hum]
  have hElo_ge_row : ∀ x, (i = x ∧ x ≤ j ∧ j ≤ hHi Elo x) ∨ (j = x ∧ vLo Elo x ≤ i ∧ i ≤ x) →
      i < j → L' ≤ i := by
    intro x hx hij
    rcases hx with ⟨rfl, _, h2⟩ | ⟨rfl, h1, _⟩
    · by_contra hlt; rw [hHi_of_lt i (by omega)] at h2; omega
    · by_contra hlt
      by_cases hj : j ≤ L'
      · rw [hvLo_of_le j hj] at h1; omega
      · unfold vLo at h1
        split_ifs at h1 with hu
        · omega
        · have hm := mem_of_uMin_lt (E := Elo) (v := j) (by have := uMin_le Elo j; omega)
          have := hElo_ge _ hm; dsimp at this; omega
  rw [mem_extBookCells_iff hNC_lo hNC_up hv] at hmv
  rw [mem_extBookCells_iff hNC_lo hNC_up hw] at hmw
  -- First separate column `j = N` from `j < N`.
  have hj_lt_of : ∀ x, x < N →
      ((i = x ∧ x ≤ j ∧ j ≤ hHi Elo x) ∨ (j = x ∧ vLo Elo x ≤ i ∧ i ≤ x) ∨
       (j = x ∧ x ≤ i ∧ i ≤ hHi Eup x) ∨ (i = x ∧ vLo Eup x ≤ j ∧ j ≤ x) ∨
       (x ≤ L' ∧ j = x ∧ i ≤ x)) → j < N := by
    intro x hx h
    have h1 := hHi_lt hNC_lo hx
    rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hmv_split : ((i = v ∧ v ≤ j ∧ j ≤ hHi Elo v) ∨ (j = v ∧ vLo Elo v ≤ i ∧ i ≤ v) ∨
      (j = v ∧ v ≤ i ∧ i ≤ hHi Eup v) ∨ (i = v ∧ vLo Eup v ≤ j ∧ j ≤ v) ∨
      (v ≤ L' ∧ j = v ∧ i ≤ v)) ∨ (v = N - 1 ∧ j = N ∧ i < N) := by
    rcases hmv with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr h
  have hmw_split : ((i = w ∧ w ≤ j ∧ j ≤ hHi Elo w) ∨ (j = w ∧ vLo Elo w ≤ i ∧ i ≤ w) ∨
      (j = w ∧ w ≤ i ∧ i ≤ hHi Eup w) ∨ (i = w ∧ vLo Eup w ≤ j ∧ j ≤ w) ∨
      (w ≤ L' ∧ j = w ∧ i ≤ w)) ∨ (w = N - 1 ∧ j = N ∧ i < N) := by
    rcases hmw with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr h
  rcases hmv_split with hmv5 | ⟨rfl, rfl, _⟩
  · rcases hmw_split with hmw5 | ⟨rfl, rfl, _⟩
    · -- Both in `j < N`. Compare `i` vs `j`.
      rcases lt_trichotomy i j with hij | rfl | hij
      · -- `i < j`: only upper-triangle arms or upward strip can hit `(i, j)`.
        have hv_up : ((i = v ∧ v ≤ j ∧ j ≤ hHi Elo v) ∨ (j = v ∧ vLo Elo v ≤ i ∧ i ≤ v)) ∨
            (v ≤ L' ∧ j = v ∧ i ≤ v) := by
          rcases hmv5 with h | h | ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · omega
          · omega
          · exact Or.inr h
        have hw_up : ((i = w ∧ w ≤ j ∧ j ≤ hHi Elo w) ∨ (j = w ∧ vLo Elo w ≤ i ∧ i ≤ w)) ∨
            (w ≤ L' ∧ j = w ∧ i ≤ w) := by
          rcases hmw5 with h | h | ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · omega
          · omega
          · exact Or.inr h
        rcases hv_up with hv1 | ⟨hvle, rfl, _⟩ <;> rcases hw_up with hw1 | ⟨hwle, rfl, _⟩
        · exact oneSide_disj' hNC_lo hvw hv1 hw1
        · have := hElo_ge_row v hv1 hij; omega
        · have := hElo_ge_row w hw1 hij; omega
        · exact hvw rfl
      · -- `i = j`: every clause forces `v = i` and `w = i`.
        have hvi : v = i := by
          rcases hmv5 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ <;> rfl
        have hwi : w = i := by
          rcases hmw5 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ <;> rfl
        exact hvw (hvi.trans hwi.symm)
      · -- `j < i`: only lower-triangle `Eup` arms can hit `(i, j)`.
        have hv_lo : (j = v ∧ v ≤ i ∧ i ≤ hHi Eup v) ∨ (i = v ∧ vLo Eup v ≤ j ∧ j ≤ v) := by
          rcases hmv5 with ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ | h | h | ⟨_, rfl, h2⟩
          · omega
          · omega
          · exact Or.inl h
          · exact Or.inr h
          · omega
        have hw_lo : (j = w ∧ w ≤ i ∧ i ≤ hHi Eup w) ∨ (i = w ∧ vLo Eup w ≤ j ∧ j ≤ w) := by
          rcases hmw5 with ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ | h | h | ⟨_, rfl, h2⟩
          · omega
          · omega
          · exact Or.inl h
          · exact Or.inr h
          · omega
        exact oneSide_disj' hNC_up hvw (by tauto) (by tauto)
    · have := hj_lt_of v hv hmv5; omega
  · rcases hmw_split with hmw5 | ⟨rfl, _, _⟩
    · have := hj_lt_of w hw hmw5; omega
    · exact hvw rfl

/-- Helper: union of two connected sets sharing a vertex is connected. -/
private lemma isConnectedSet_union_pt {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T) {x : ℕ} (hxS : x ∈ S) (hxT : x ∈ T) :
    G.IsConnectedSet (S ∪ T) := by
  have hlift : ∀ {A B : Set ℕ} (hAB : A ⊆ B) {u v : A},
      (G.adj.induce A).Reachable u v →
      (G.adj.induce B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
    intro A B hAB u v hr
    rcases hr with ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have hab' : (G.adj.induce B).Adj ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := hab
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hab') ih
  refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x, Or.inl hxS⟩⟩ }
  have ha_x : (G.adj.induce (S ∪ T)).Reachable ⟨a, ha⟩ ⟨x, Or.inl hxS⟩ := by
    rcases ha with haS | haT
    · exact hlift Set.subset_union_left (hS.preconnected ⟨a, haS⟩ ⟨x, hxS⟩)
    · exact hlift Set.subset_union_right (hT.preconnected ⟨a, haT⟩ ⟨x, hxT⟩)
  have hb_x : (G.adj.induce (S ∪ T)).Reachable ⟨b, hb⟩ ⟨x, Or.inl hxS⟩ := by
    rcases hb with hbS | hbT
    · exact hlift Set.subset_union_left (hS.preconnected ⟨b, hbS⟩ ⟨x, hxS⟩)
    · exact hlift Set.subset_union_right (hT.preconnected ⟨b, hbT⟩ ⟨x, hxT⟩)
  exact ha_x.trans hb_x.symm

/-- Union of two connected sets bridged by an edge is connected. -/
private lemma isConnectedSet_union_edge {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T)
    {a b : ℕ} (haS : a ∈ S) (hbT : b ∈ T) (hab : G.adj.Adj a b) :
    G.IsConnectedSet (S ∪ T) := by
  have hlift : ∀ {A B : Set ℕ} (hAB : A ⊆ B) {u v : A},
      (G.adj.induce A).Reachable u v →
      (G.adj.induce B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
    intro A B hAB u v hr
    rcases hr with ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u' v' w' huv _ ih =>
      have huv' : (G.adj.induce B).Adj ⟨u'.1, hAB u'.2⟩ ⟨v'.1, hAB v'.2⟩ := huv
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable huv') ih
  have bridge : (G.adj.induce (S ∪ T)).Reachable ⟨a, Or.inl haS⟩ ⟨b, Or.inr hbT⟩ :=
    SimpleGraph.Adj.reachable hab
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := ⟨⟨a, Or.inl haS⟩⟩ }
  have hto : ∀ {w : ℕ} (hw : w ∈ S ∪ T),
      (G.adj.induce (S ∪ T)).Reachable ⟨w, hw⟩ ⟨a, Or.inl haS⟩ := by
    intro w hw
    rcases hw with hwS | hwT
    · exact hlift Set.subset_union_left (hS.preconnected ⟨w, hwS⟩ ⟨a, haS⟩)
    · exact (hlift Set.subset_union_right (hT.preconnected ⟨w, hwT⟩ ⟨b, hbT⟩)).trans bridge.symm
  exact (hto hu).trans (hto hv).symm

/-- Adjacency in `cylGridWithMatching` from a horizontal step `(r, c) — (r, c + 1)`. -/
private lemma cylGrid_adj_horiz {h k : ℕ} {pairs : List (ℕ × ℕ)}
    {r c : ℕ} (hr : r < h) (hc : c + 1 < k) :
    (cylGridWithMatching h k pairs).adj.Adj (gridVertex k r c) (gridVertex k r (c + 1)) := by
  refine ⟨by unfold gridVertex; omega, (gridVertex k r c, gridVertex k r ((c + 1) % k)), ?_, ?_⟩
  · simp only [cylGridWithMatching, List.mem_append]
    left; rw [mem_cylGrid_edges_iff]; left
    exact ⟨r, hr, c, by omega, rfl⟩
  · rw [Nat.mod_eq_of_lt hc]; exact Or.inl ⟨rfl, rfl⟩

/-- Adjacency in `cylGridWithMatching` from the cyclic wrap-around `(r, k - 1) — (r, 0)` (`2 ≤ k`). -/
private lemma cylGrid_adj_wrap {h k : ℕ} {pairs : List (ℕ × ℕ)}
    {r : ℕ} (hr : r < h) (hk : 2 ≤ k) :
    (cylGridWithMatching h k pairs).adj.Adj (gridVertex k r (k - 1)) (gridVertex k r 0) := by
  refine ⟨by unfold gridVertex; omega, (gridVertex k r (k - 1), gridVertex k r ((k - 1 + 1) % k)), ?_, ?_⟩
  · simp only [cylGridWithMatching, List.mem_append]
    left; rw [mem_cylGrid_edges_iff]; left
    exact ⟨r, hr, k - 1, by omega, rfl⟩
  · have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod]; exact Or.inl ⟨rfl, rfl⟩

/-- Adjacency in `cylGridWithMatching` from a vertical step `(r, c) — (r + 1, c)`. -/
private lemma cylGrid_adj_vert {h k : ℕ} {pairs : List (ℕ × ℕ)}
    {r c : ℕ} (hr : r + 1 < h) (hc : c < k) :
    (cylGridWithMatching h k pairs).adj.Adj (gridVertex k r c) (gridVertex k (r + 1) c) := by
  refine ⟨by unfold gridVertex; intro h; rw [Nat.add_mul, Nat.one_mul] at h; omega,
    (gridVertex k r c, gridVertex k (r + 1) c), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [cylGridWithMatching, List.mem_append]
  left; rw [mem_cylGrid_edges_iff]; right
  exact ⟨r, hr, c, hc, rfl⟩

/-- A horizontal interval `{gridVertex k r c | a ≤ c ≤ b}` (`a ≤ b < k`, `r < h`) is connected
in `cylGridWithMatching h k pairs`. -/
private lemma cylGrid_horiz_seg_conn {h k : ℕ} {pairs : List (ℕ × ℕ)}
    {r a b : ℕ} (hr : r < h) (hab : a ≤ b) (hb : b < k) :
    (cylGridWithMatching h k pairs).IsConnectedSet
      { v | ∃ c, a ≤ c ∧ c ≤ b ∧ v = gridVertex k r c } := by
  suffices hd : ∀ d, a + d < k →
      (cylGridWithMatching h k pairs).IsConnectedSet
        { v | ∃ c, a ≤ c ∧ c ≤ a + d ∧ v = gridVertex k r c } by
    have h := hd (b - a) (by omega)
    have hset : { v | ∃ c, a ≤ c ∧ c ≤ a + (b - a) ∧ v = gridVertex k r c } =
        { v | ∃ c, a ≤ c ∧ c ≤ b ∧ v = gridVertex k r c } := by
      ext v; constructor <;> (rintro ⟨c, h1, h2, rfl⟩; exact ⟨c, h1, by omega, rfl⟩)
    rwa [hset] at h
  intro d
  induction d with
  | zero =>
    intro _
    refine { preconnected := ?_, nonempty := ⟨⟨gridVertex k r a, a, le_rfl, le_rfl, rfl⟩⟩ }
    rintro ⟨x, cx, h1, h2, rfl⟩ ⟨y, cy, h3, h4, rfl⟩
    have hcx : cx = a := by omega
    have hcy : cy = a := by omega
    subst hcx; subst hcy; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hsing : (cylGridWithMatching h k pairs).IsConnectedSet {gridVertex k r (a + d + 1)} := by
      refine { preconnected := ?_, nonempty := ⟨⟨gridVertex k r (a + d + 1), rfl⟩⟩ }
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Set.mem_singleton_iff] at hx hy
      subst hx; subst hy; exact SimpleGraph.Reachable.refl _
    have hun := isConnectedSet_union_edge hprev hsing
      ⟨a + d, by omega, le_rfl, rfl⟩ rfl (cylGrid_adj_horiz hr (by omega))
    have hset : { v | ∃ c, a ≤ c ∧ c ≤ a + d ∧ v = gridVertex k r c } ∪
        {gridVertex k r (a + d + 1)} =
        { v | ∃ c, a ≤ c ∧ c ≤ a + (d + 1) ∧ v = gridVertex k r c } := by
      ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨c, h1, h2, rfl⟩ | rfl)
        · exact ⟨c, h1, by omega, rfl⟩
        · exact ⟨a + d + 1, by omega, by omega, rfl⟩
      · rintro ⟨c, h1, h2, rfl⟩
        by_cases hc : c ≤ a + d
        · exact Or.inl ⟨c, h1, hc, rfl⟩
        · right; congr 1; omega
    rwa [hset] at hun

/-- A vertical interval `{gridVertex k r c | a ≤ r ≤ b}` (`a ≤ b < h`, `c < k`) is connected
in `cylGridWithMatching h k pairs`. -/
private lemma cylGrid_vert_seg_conn {h k : ℕ} {pairs : List (ℕ × ℕ)}
    {c a b : ℕ} (hc : c < k) (hab : a ≤ b) (hb : b < h) :
    (cylGridWithMatching h k pairs).IsConnectedSet
      { v | ∃ r, a ≤ r ∧ r ≤ b ∧ v = gridVertex k r c } := by
  suffices hd : ∀ d, a + d < h →
      (cylGridWithMatching h k pairs).IsConnectedSet
        { v | ∃ r, a ≤ r ∧ r ≤ a + d ∧ v = gridVertex k r c } by
    have h := hd (b - a) (by omega)
    have hset : { v | ∃ r, a ≤ r ∧ r ≤ a + (b - a) ∧ v = gridVertex k r c } =
        { v | ∃ r, a ≤ r ∧ r ≤ b ∧ v = gridVertex k r c } := by
      ext v; constructor <;> (rintro ⟨r, h1, h2, rfl⟩; exact ⟨r, h1, by omega, rfl⟩)
    rwa [hset] at h
  intro d
  induction d with
  | zero =>
    intro _
    refine { preconnected := ?_, nonempty := ⟨⟨gridVertex k a c, a, le_rfl, le_rfl, rfl⟩⟩ }
    rintro ⟨x, rx, h1, h2, rfl⟩ ⟨y, ry, h3, h4, rfl⟩
    have hrx : rx = a := by omega
    have hry : ry = a := by omega
    subst hrx; subst hry; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hsing : (cylGridWithMatching h k pairs).IsConnectedSet {gridVertex k (a + d + 1) c} := by
      refine { preconnected := ?_, nonempty := ⟨⟨gridVertex k (a + d + 1) c, rfl⟩⟩ }
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Set.mem_singleton_iff] at hx hy
      subst hx; subst hy; exact SimpleGraph.Reachable.refl _
    have hun := isConnectedSet_union_edge hprev hsing
      ⟨a + d, by omega, le_rfl, rfl⟩ rfl (cylGrid_adj_vert (by omega) hc)
    have hset : { v | ∃ r, a ≤ r ∧ r ≤ a + d ∧ v = gridVertex k r c } ∪
        {gridVertex k (a + d + 1) c} =
        { v | ∃ r, a ≤ r ∧ r ≤ a + (d + 1) ∧ v = gridVertex k r c } := by
      ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨r, h1, h2, rfl⟩ | rfl)
        · exact ⟨r, h1, by omega, rfl⟩
        · exact ⟨a + d + 1, by omega, by omega, rfl⟩
      · rintro ⟨r, h1, h2, rfl⟩
        by_cases hr : r ≤ a + d
        · exact Or.inl ⟨r, h1, hr, rfl⟩
        · right; congr 1; omega
    rwa [hset] at hun

/-- Each `extBookCells` branch set, shifted by row offset `off` into `cylGridWithMatching h k pairs`
(`off + N ≤ h`, `N + 1 ≤ k`), is connected in `cylGridWithMatching h k pairs`. -/
private lemma extBookCells_connected {N L' h k off : ℕ} {Elo Eup : List (ℕ × ℕ)}
    {pairs : List (ℕ × ℕ)} (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup)
    (hoff : off + N ≤ h) (hk : N + 1 ≤ k) {v : ℕ} (hv : v < N) :
    (cylGridWithMatching h k pairs).IsConnectedSet
      { u | ∃ p ∈ extBookCells N L' Elo Eup v, u = gridVertex k (off + p.1) p.2 } := by
  let G := cylGridWithMatching h k pairs
  let S1 : Set ℕ := { u | ∃ c, v ≤ c ∧ c ≤ hHi Elo v ∧ u = gridVertex k (off + v) c }
  let S2 : Set ℕ := { u | ∃ r, off + vLo Elo v ≤ r ∧ r ≤ off + v ∧ u = gridVertex k r v }
  let S3 : Set ℕ := { u | ∃ r, off + v ≤ r ∧ r ≤ off + hHi Eup v ∧ u = gridVertex k r v }
  let S4 : Set ℕ := { u | ∃ c, vLo Eup v ≤ c ∧ c ≤ v ∧ u = gridVertex k (off + v) c }
  have h1 := le_hHi Elo v; have h2 := vLo_le Elo v
  have h3 := le_hHi Eup v; have h4 := vLo_le Eup v
  have h1lt := hHi_lt hNC_lo hv; have h3lt := hHi_lt hNC_up hv
  have hS1 : G.IsConnectedSet S1 := cylGrid_horiz_seg_conn (by omega) h1 (by omega)
  have hS2 : G.IsConnectedSet S2 := cylGrid_vert_seg_conn (by omega) (by omega) (by omega)
  have hS3 : G.IsConnectedSet S3 := cylGrid_vert_seg_conn (by omega) (by omega) (by omega)
  have hS4 : G.IsConnectedSet S4 := cylGrid_horiz_seg_conn (by omega) h4 (by omega)
  have hd1 : gridVertex k (off + v) v ∈ S1 := ⟨v, le_rfl, h1, rfl⟩
  have hd2 : gridVertex k (off + v) v ∈ S2 := ⟨off + v, by omega, le_rfl, rfl⟩
  have hd3 : gridVertex k (off + v) v ∈ S3 := ⟨off + v, le_rfl, by omega, rfl⟩
  have hd4 : gridVertex k (off + v) v ∈ S4 := ⟨v, h4, le_rfl, rfl⟩
  have h1234 : G.IsConnectedSet (((S1 ∪ S2) ∪ S3) ∪ S4) :=
    isConnectedSet_union_pt
      (isConnectedSet_union_pt (isConnectedSet_union_pt hS1 hS2 hd1 hd2) hS3 (Or.inl hd1) hd3)
      hS4 (Or.inl (Or.inl hd1)) hd4
  let S5 : Set ℕ :=
    if v ≤ L' then { u | ∃ r, off ≤ r ∧ r ≤ off + v ∧ u = gridVertex k r v } else ∅
  have h12345 : G.IsConnectedSet ((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) := by
    by_cases hle : v ≤ L'
    · have hS5 : G.IsConnectedSet S5 := by
        simp only [S5, hle, ↓reduceIte]
        exact cylGrid_vert_seg_conn (by omega) (by omega) (by omega)
      have hd5 : gridVertex k (off + v) v ∈ S5 := by
        simp only [S5, hle, ↓reduceIte]; exact ⟨off + v, by omega, le_rfl, rfl⟩
      exact isConnectedSet_union_pt h1234 hS5 (Or.inl (Or.inl (Or.inl hd1))) hd5
    · simp only [S5, hle, ↓reduceIte, Set.union_empty]; exact h1234
  let S6 : Set ℕ :=
    if v = N - 1 then { u | ∃ r, off ≤ r ∧ r ≤ off + (N - 1) ∧ u = gridVertex k r N } else ∅
  have hfull : G.IsConnectedSet (((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) := by
    by_cases heq : v = N - 1
    · have hS6 : G.IsConnectedSet S6 := by
        simp only [S6, heq, ↓reduceIte]
        exact cylGrid_vert_seg_conn (by omega) (by omega) (by omega)
      have hdiag : gridVertex k (off + v) v ∈ (((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5 :=
        Or.inl (Or.inl (Or.inl (Or.inl hd1)))
      have htop : gridVertex k (off + v) N ∈ S6 := by
        simp only [S6, heq, ↓reduceIte]; exact ⟨off + (N - 1), by omega, le_rfl, rfl⟩
      have hadj : G.adj.Adj (gridVertex k (off + v) v) (gridVertex k (off + v) N) := by
        have hstep : v + 1 = N := by omega
        rw [← hstep]
        exact cylGrid_adj_horiz (by omega) (by omega)
      exact isConnectedSet_union_edge h12345 hS6 hdiag htop hadj
    · simp only [S6, heq, ↓reduceIte, Set.union_empty]; exact h12345
  -- Show the set equals the target set!
  have hset : (((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) =
      { u | ∃ p ∈ extBookCells N L' Elo Eup v, u = gridVertex k (off + p.1) p.2 } := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (((((⟨c, hc1, hc2, rfl⟩ | ⟨r, hr1, hr2, rfl⟩) | ⟨r, hr1, hr2, rfl⟩) |
        ⟨c, hc1, hc2, rfl⟩) | h5) | h6)
      · exact ⟨(v, c), (mem_extBookCells_iff hNC_lo hNC_up hv v c).mpr (Or.inl ⟨rfl, hc1, hc2⟩), rfl⟩
      · exact ⟨(r - off, v), (mem_extBookCells_iff hNC_lo hNC_up hv (r - off) v).mpr
          (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)), by congr 1; omega⟩
      · exact ⟨(r - off, v), (mem_extBookCells_iff hNC_lo hNC_up hv (r - off) v).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))), by congr 1; omega⟩
      · exact ⟨(v, c), (mem_extBookCells_iff hNC_lo hNC_up hv v c).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc1, hc2⟩)))), rfl⟩
      · by_cases hle : v ≤ L'
        · simp only [S5, hle, ↓reduceIte, Set.mem_ofPred_eq] at h5
          rcases h5 with ⟨r, hr1, hr2, rfl⟩
          exact ⟨(r - off, v), (mem_extBookCells_iff hNC_lo hNC_up hv (r - off) v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hle, rfl, by omega⟩))))), by congr 1; omega⟩
        · simp only [S5, hle, ↓reduceIte, Set.mem_empty_iff_false] at h5
      · by_cases heq : v = N - 1
        · simp only [S6, heq, ↓reduceIte, Set.mem_ofPred_eq] at h6
          rcases h6 with ⟨r, hr1, hr2, rfl⟩
          exact ⟨(r - off, N), (mem_extBookCells_iff hNC_lo hNC_up hv (r - off) N).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heq, rfl, by omega⟩))))), by congr 1; omega⟩
        · simp only [S6, heq, ↓reduceIte, Set.mem_empty_iff_false] at h6
    · rintro ⟨⟨i, j⟩, hmem, rfl⟩
      rw [mem_extBookCells_iff hNC_lo hNC_up hv i j] at hmem
      rcases hmem with ⟨rfl, hA, hB⟩ | ⟨rfl, hA, hB⟩ | ⟨rfl, hA, hB⟩ | ⟨rfl, hA, hB⟩ |
          ⟨hle, rfl, hi⟩ | ⟨heq, rfl, hi⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hA, hB, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨off + i, by omega, by omega, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨off + i, by omega, by omega, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨j, hA, hB, rfl⟩))
      · refine Or.inl (Or.inr ?_)
        simp only [S5, hle, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨off + i, by omega, by omega, rfl⟩
      · refine Or.inr ?_
        simp only [S6, heq, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨off + i, by omega, by omega, rfl⟩
  rwa [hset] at hfull

/-- Every chord `(a, b) ∈ Elo` (`a < b < N`) yields an edge between `extBookCells ... a` and
`extBookCells ... b` in the shifted grid inside `cylGridWithMatching h k pairs`. -/
private lemma extBookCells_adj_Elo {N L' h k off : ℕ} {Elo Eup : List (ℕ × ℕ)}
    {pairs : List (ℕ × ℕ)} (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup)
    (hoff : off + N ≤ h) (hk : N + 1 ≤ k) {a b : ℕ} (he : (a, b) ∈ Elo) :
    ∃ p ∈ extBookCells N L' Elo Eup a, ∃ q ∈ extBookCells N L' Elo Eup b,
      (cylGridWithMatching h k pairs).adj.Adj
        (gridVertex k (off + p.1) p.2) (gridVertex k (off + q.1) q.2) := by
  have hab : a < b := (hNC_lo.1 (a, b) he).1
  have hb : b < N := (hNC_lo.1 (a, b) he).2
  have ha : a < N := by omega
  have hr : b ≤ rMax Elo a := le_rMax_of_mem he
  have hu : uMin Elo b ≤ a := uMin_le_of_mem he
  by_cases hlt_r : b < rMax Elo a
  · -- `(a, b)` is in `a`'s horizontal arm and `(a + 1, b)` is in `b`'s vertical arm!
    have hhi_a : b ≤ hHi Elo a := by unfold hHi; split_ifs <;> omega
    have hvlo_b : vLo Elo b ≤ a + 1 := by unfold vLo; split_ifs <;> omega
    refine ⟨(a, b), (mem_extBookCells_iff hNC_lo hNC_up ha a b).mpr (Or.inl ⟨rfl, by omega, hhi_a⟩),
      (a + 1, b), (mem_extBookCells_iff hNC_lo hNC_up hb (a + 1) b).mpr
        (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)), ?_⟩
    simpa [Nat.add_assoc] using cylGrid_adj_vert (h := h) (k := k) (pairs := pairs)
      (r := off + a) (c := b) (by omega) (by omega)
  · by_cases hlt_u : uMin Elo b < a
    · -- `(a, b - 1)` is in `a`'s horizontal arm and `(a, b)` is in `b`'s vertical arm!
      have hhi_a : b - 1 ≤ hHi Elo a := by unfold hHi; split_ifs <;> omega
      have hvlo_b : vLo Elo b ≤ a := by unfold vLo; split_ifs <;> omega
      refine ⟨(a, b - 1), (mem_extBookCells_iff hNC_lo hNC_up ha a (b - 1)).mpr
          (Or.inl ⟨rfl, by omega, hhi_a⟩),
        (a, b), (mem_extBookCells_iff hNC_lo hNC_up hb a b).mpr
          (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)), ?_⟩
      have hstep : b - 1 + 1 = b := by omega
      simpa [hstep] using cylGrid_adj_horiz (h := h) (k := k) (pairs := pairs)
        (r := off + a) (c := b - 1) (by omega) (by omega)
    · -- `b = rMax Elo a` and `a = uMin Elo b`, so `(a, b)` is in `a`'s horizontal arm and `(a + 1, b)` is in `b`'s vertical arm!
      have hhi_a : b ≤ hHi Elo a := by
        unfold hHi
        have hrm : rMax Elo a = b := by omega
        have hum : uMin Elo b = a := by omega
        rw [hrm]; split_ifs <;> omega
      have hvlo_b : vLo Elo b ≤ a + 1 := by unfold vLo; split_ifs <;> omega
      refine ⟨(a, b), (mem_extBookCells_iff hNC_lo hNC_up ha a b).mpr (Or.inl ⟨rfl, by omega, hhi_a⟩),
        (a + 1, b), (mem_extBookCells_iff hNC_lo hNC_up hb (a + 1) b).mpr
          (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)), ?_⟩
      simpa [Nat.add_assoc] using cylGrid_adj_vert (h := h) (k := k) (pairs := pairs)
        (r := off + a) (c := b) (by omega) (by omega)

/-- Every chord `(a, b) ∈ Eup` (`a < b < N`) yields an edge between `extBookCells ... a` and
`extBookCells ... b` in the shifted grid inside `cylGridWithMatching h k pairs`. -/
private lemma extBookCells_adj_Eup {N L' h k off : ℕ} {Elo Eup : List (ℕ × ℕ)}
    {pairs : List (ℕ × ℕ)} (hNC_lo : IsNonCrossing N Elo) (hNC_up : IsNonCrossing N Eup)
    (hoff : off + N ≤ h) (hk : N + 1 ≤ k) {a b : ℕ} (he : (a, b) ∈ Eup) :
    ∃ p ∈ extBookCells N L' Elo Eup a, ∃ q ∈ extBookCells N L' Elo Eup b,
      (cylGridWithMatching h k pairs).adj.Adj
        (gridVertex k (off + p.1) p.2) (gridVertex k (off + q.1) q.2) := by
  have hab : a < b := (hNC_up.1 (a, b) he).1
  have hb : b < N := (hNC_up.1 (a, b) he).2
  have ha : a < N := by omega
  have hr : b ≤ rMax Eup a := le_rMax_of_mem he
  have hu : uMin Eup b ≤ a := uMin_le_of_mem he
  by_cases hlt_r : b < rMax Eup a
  · have hhi_a : b ≤ hHi Eup a := by unfold hHi; split_ifs <;> omega
    have hvlo_b : vLo Eup b ≤ a + 1 := by unfold vLo; split_ifs <;> omega
    refine ⟨(b, a), (mem_extBookCells_iff hNC_lo hNC_up ha b a).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hhi_a⟩))),
      (b, a + 1), (mem_extBookCells_iff hNC_lo hNC_up hb b (a + 1)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)))), ?_⟩
    exact cylGrid_adj_horiz (h := h) (k := k) (pairs := pairs)
      (r := off + b) (c := a) (by omega) (by omega)
  · by_cases hlt_u : uMin Eup b < a
    · have hhi_a : b - 1 ≤ hHi Eup a := by unfold hHi; split_ifs <;> omega
      have hvlo_b : vLo Eup b ≤ a := by unfold vLo; split_ifs <;> omega
      refine ⟨(b - 1, a), (mem_extBookCells_iff hNC_lo hNC_up ha (b - 1) a).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hhi_a⟩))),
        (b, a), (mem_extBookCells_iff hNC_lo hNC_up hb b a).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)))), ?_⟩
      have hstep : off + (b - 1) + 1 = off + b := by omega
      simpa [hstep] using cylGrid_adj_vert (h := h) (k := k) (pairs := pairs)
        (r := off + (b - 1)) (c := a) (by omega) (by omega)
    · have hhi_a : b ≤ hHi Eup a := by
        unfold hHi
        have hrm : rMax Eup a = b := by omega
        have hum : uMin Eup b = a := by omega
        rw [hrm]; split_ifs <;> omega
      have hvlo_b : vLo Eup b ≤ a + 1 := by unfold vLo; split_ifs <;> omega
      refine ⟨(b, a), (mem_extBookCells_iff hNC_lo hNC_up ha b a).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hhi_a⟩))),
        (b, a + 1), (mem_extBookCells_iff hNC_lo hNC_up hb b (a + 1)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvlo_b, by omega⟩)))), ?_⟩
      exact cylGrid_adj_horiz (h := h) (k := k) (pairs := pairs)
        (r := off + b) (c := a) (by omega) (by omega)

end ExtendedBook

/-! ## 2. Boundary-preserving spanning tree and shifted 2-page book data on a planar `OriMap` -/

section DiskBook

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Extend an `α`-closed forest `S` (where every edge in `S` joins distinct `S`-components, i.e.,
`S.card / 2 + #(vertex components of S) = M.V`) to a spanning tree `T ⊇ S` of a connected
`OriMap M` (`MT.IsConnected`, `MT.V = M.V`, `MT.E + 1 = M.V`, `∀ x, ∃ t ∈ T, M.σ.SameCycle x t`). -/
private def vRelOfSet (M : OriMap D) (S : Finset D) (u v : Quot (permStep M.σ)) : Prop :=
  ∃ d ∈ S, Quot.mk (permStep M.σ) d = u ∧ Quot.mk (permStep M.σ) (M.α d) = v

private lemma eqvGen_map_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ (hf _ _ hab)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Adding an edge `{d, M.α d}` joining two distinct `vRelOfSet M S`-components decreases the
number of components by `1`. -/
private lemma card_quot_vRel_insert (M : OriMap D) (S : Finset D)
    {d : D} (hdiff : ¬ Relation.EqvGen (vRelOfSet M S)
      (Quot.mk (permStep M.σ) d) (Quot.mk (permStep M.σ) (M.α d))) :
    Nat.card (Quot (vRelOfSet M (insert d (insert (M.α d) S)))) + 1 =
      Nat.card (Quot (vRelOfSet M S)) := by
  classical
  let S' := insert d (insert (M.α d) S)
  let r := vRelOfSet M S
  let r' := vRelOfSet M S'
  let qA : Quot r := Quot.mk r (Quot.mk (permStep M.σ) d)
  let qB : Quot r := Quot.mk r (Quot.mk (permStep M.σ) (M.α d))
  have hAB : qA ≠ qB := fun h => hdiff (Quot.eq.mp h)
  -- Quotient of `Quot r` identifying `qA` and `qB` is equivalent to `Quot r'`.
  let mapQ : { q : Quot r // q ≠ qB } → Quot r' := fun x =>
    Quot.lift (fun v => Quot.mk r' v)
      (fun u v huv => Quot.sound (by
        rcases huv with ⟨e, he, h1, h2⟩
        exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he), h1, h2⟩)) x.1
  have hrel_merge : ∀ u v, Relation.EqvGen r' u v ↔
      Relation.EqvGen r u v ∨
      (Relation.EqvGen r u (Quot.mk (permStep M.σ) d) ∧
        Relation.EqvGen r (Quot.mk (permStep M.σ) (M.α d)) v) ∨
      (Relation.EqvGen r u (Quot.mk (permStep M.σ) (M.α d)) ∧
        Relation.EqvGen r (Quot.mk (permStep M.σ) d) v) := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl _ => exact Or.inl (Relation.EqvGen.refl _)
      | symm _ _ _ ih =>
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
      | rel a b hab =>
        rcases hab with ⟨e, he, rfl, rfl⟩
        simp only [S', Finset.mem_insert] at he
        rcases he with rfl | rfl | heS
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
        · rw [M.α_inv]; exact Or.inr (Or.inr ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, heS, rfl, rfl⟩)
    · have hmono : ∀ a b, Relation.EqvGen r a b → Relation.EqvGen r' a b := fun a b h =>
        eqvGen_map_rel (s := r') id (fun _ _ ⟨e, he, h1, h2⟩ =>
          ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he), h1, h2⟩) h
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hmono _ _ h
      · have hd' : Relation.EqvGen r' (Quot.mk (permStep M.σ) d) (Quot.mk (permStep M.σ) (M.α d)) :=
          Relation.EqvGen.rel _ _ ⟨d, Finset.mem_insert_self d _, rfl, rfl⟩
        exact Relation.EqvGen.trans _ _ _ (hmono _ _ h1) (Relation.EqvGen.trans _ _ _ hd' (hmono _ _ h2))
      · have hd' : Relation.EqvGen r' (Quot.mk (permStep M.σ) (M.α d)) (Quot.mk (permStep M.σ) d) :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨d, Finset.mem_insert_self d _, rfl, rfl⟩)
        exact Relation.EqvGen.trans _ _ _ (hmono _ _ h1) (Relation.EqvGen.trans _ _ _ hd' (hmono _ _ h2))
  have hbij : Function.Bijective mapQ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
      induction x using Quot.ind with
      | _ u =>
        induction y using Quot.ind with
        | _ v =>
          change Quot.mk r' u = Quot.mk r' v at heq
          have hr' := (hrel_merge u v).mp (Quot.eq.mp heq)
          apply Subtype.ext
          rcases hr' with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Quot.eq.mpr h
          · exact absurd (Quot.eq.mpr (Relation.EqvGen.symm _ _ h2)) hy
          · exact absurd (Quot.eq.mpr h1) hx
    · intro q
      induction q using Quot.ind with
      | _ u =>
        by_cases hu : Quot.mk r u = qB
        · refine ⟨⟨qA, hAB⟩, ?_⟩
          change Quot.mk r' (Quot.mk (permStep M.σ) d) = Quot.mk r' u
          apply Quot.eq.mpr
          rw [hrel_merge]
          exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.symm _ _ (Quot.eq.mp hu)⟩)
        · exact ⟨⟨Quot.mk r u, hu⟩, rfl⟩
  have hcard1 : Nat.card { q : Quot r // q ≠ qB } = Nat.card (Quot r') :=
    Nat.card_congr (Equiv.ofBijective mapQ hbij)
  have hcard2 : Nat.card { q : Quot r // q ≠ qB } + 1 = Nat.card (Quot r) := by
    have e : Option { q : Quot r // q ≠ qB } ≃ Quot r :=
      { toFun := fun o => match o with | none => qB | some x => x.1
        invFun := fun q => if h : q = qB then none else some ⟨q, h⟩
        left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
        right_inv := fun q => by by_cases h : q = qB <;> simp [h] }
    have := Nat.card_congr e
    rwa [card_option_eq] at this
  exact hcard1 ▸ hcard2

/-- Greedily extend an `α`-closed subset `P` with `|P| / 2 + #(vertex components of P) = M.V` to a
spanning tree `T ⊇ P` of a connected `OriMap M` (`2 ≤ M.V`). -/
private theorem exists_spanningTree_containing (M : OriMap D) (hconn : M.IsConnected)
    (hV2 : 2 ≤ M.V) (P : Finset D) (hP : ∀ x ∈ P, M.α x ∈ P)
    (hP_inv : P.card + 2 * Nat.card (Quot (vRelOfSet M P)) = 2 * M.V) :
    ∃ (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T),
      P ⊆ T ∧ (M.restrictSub T hT).IsConnected ∧ (M.restrictSub T hT).V = M.V ∧
      (M.restrictSub T hT).E + 1 = M.V ∧ T.card = 2 * M.V - 2 ∧
      (∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) := by
  classical
  suffices h : ∀ (k : ℕ) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S),
      P ⊆ S → Nat.card (Quot (vRelOfSet M S)) = k →
      S.card + 2 * k = 2 * M.V →
      ∃ (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T),
        P ⊆ T ∧ (M.restrictSub T hT).IsConnected ∧ (M.restrictSub T hT).V = M.V ∧
        (M.restrictSub T hT).E + 1 = M.V ∧ T.card = 2 * M.V - 2 ∧
        (∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) by
    exact h (Nat.card (Quot (vRelOfSet M P))) P hP (Finset.Subset.refl P) rfl hP_inv
  intro k
  induction k with
  | zero =>
    intro S _ _ hk _
    obtain ⟨x₀⟩ := hconn.1
    have : 0 < Nat.card (Quot (vRelOfSet M S)) :=
      @Nat.card_pos _ ⟨Quot.mk _ (Quot.mk (permStep M.σ) x₀)⟩ _
    omega
  | succ k ih =>
    intro S hS hPS hk hinv
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- `Nat.card (Quot (vRelOfSet M S)) = 1`: all vertices are in one `S`-component!
      have hsub : Subsingleton (Quot (vRelOfSet M S)) :=
        Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hall : ∀ u v : Quot (permStep M.σ), Relation.EqvGen (vRelOfSet M S) u v := fun u v =>
        Quot.eq.mp (Subsingleton.elim _ _)
      have hScard : S.card = 2 * M.V - 2 := by omega
      -- Every vertex `u` is touched by some dart in `S` (since `M.V ≥ 2`, `u` has a path in `S` to another vertex).
      have hcov : ∀ x : D, ∃ t ∈ S, M.σ.SameCycle x t := by
        intro x
        have hex_other : ∃ y : D, ¬ M.σ.SameCycle x y := by
          by_contra hno; push Not at hno
          have hsub_v : Subsingleton (Quot (permStep M.σ)) := ⟨fun a b => by
            induction a using Quot.ind with
            | _ u => induction b using Quot.ind with
              | _ v => exact quot_permStep_eq_iff.mpr ((hno u).symm.trans (hno v))⟩
          have hle : M.V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub_v
          omega
        obtain ⟨y, hxy⟩ := hex_other
        have hpath := hall (Quot.mk (permStep M.σ) x) (Quot.mk (permStep M.σ) y)
        have hboth : ∀ u v, Relation.EqvGen (vRelOfSet M S) u v → u ≠ v →
            (∃ d ∈ S, Quot.mk (permStep M.σ) d = u) ∧ (∃ d ∈ S, Quot.mk (permStep M.σ) d = v) := by
          intro u v hp
          induction hp with
          | refl _ => intro h; exact absurd rfl h
          | rel a b hab =>
            intro _; rcases hab with ⟨d, hd, rfl, rfl⟩
            exact ⟨⟨d, hd, rfl⟩, ⟨M.α d, hS d hd, rfl⟩⟩
          | symm a b _ ih => intro hne; exact (ih hne.symm).symm
          | trans a b c _ _ ih1 ih2 =>
            intro hne
            by_cases hab : a = b
            · subst hab; exact ih2 hne
            · by_cases hbc : b = c
              · subst hbc; exact ih1 hne
              · exact ⟨(ih1 hab).1, (ih2 hbc).2⟩
        have hne : Quot.mk (permStep M.σ) x ≠ Quot.mk (permStep M.σ) y := fun h =>
          hxy (quot_permStep_eq_iff.mp h)
        obtain ⟨⟨t, htS, htq⟩, _⟩ := hboth _ _ hpath hne
        exact ⟨t, htS, (quot_permStep_eq_iff.mp htq).symm⟩
      -- Show `M.restrictSub S hS` is connected, `V = M.V`, and `E + 1 = M.V`!
      let MS := M.restrictSub S hS
      have hMS_conn : MS.IsConnected := by
        obtain ⟨x₀⟩ := hconn.1
        obtain ⟨t₀, ht₀, _⟩ := hcov x₀
        refine ⟨⟨⟨t₀, ht₀⟩⟩, fun a b => ?_⟩
        have hσ_reach : ∀ u v : {x : D // x ∈ S}, M.σ.SameCycle u.1 v.1 →
            Relation.EqvGen MS.step u v := fun u v huv =>
          eqvGen_map_rel (s := MS.step) id (fun _ _ h => Or.inl h)
            (sameCycle_iff_eqvGen.mp ((OriMap.restrictPerm_sameCycle_iff M.σ S u v).mpr huv))
        have hlift : ∀ u v : Quot (permStep M.σ), Relation.EqvGen (vRelOfSet M S) u v →
            ∀ (a' b' : {x : D // x ∈ S}),
              Quot.mk (permStep M.σ) a'.1 = u → Quot.mk (permStep M.σ) b'.1 = v →
              Relation.EqvGen MS.step a' b' := by
          intro u v hp
          induction hp with
          | refl _ =>
            intro a' b' ha hb
            exact hσ_reach a' b' (quot_permStep_eq_iff.mp (ha.trans hb.symm))
          | symm _ _ _ ih =>
            intro a' b' ha hb; exact Relation.EqvGen.symm _ _ (ih b' a' hb ha)
          | trans x y z _ _ ih1 ih2 =>
            intro a' b' ha hb
            obtain ⟨ry, hry⟩ := Quot.exists_rep y
            obtain ⟨ty, htyS, hty⟩ := hcov ry
            have hty_q : Quot.mk (permStep M.σ) ty = y :=
              (quot_permStep_eq_iff.mpr hty.symm).trans hry
            exact Relation.EqvGen.trans _ _ _ (ih1 a' ⟨ty, htyS⟩ ha hty_q) (ih2 ⟨ty, htyS⟩ b' hty_q hb)
          | rel x y hxy =>
            intro a' b' ha hb
            rcases hxy with ⟨d, hdS, rfl, rfl⟩
            have h1 := hσ_reach a' ⟨d, hdS⟩ (quot_permStep_eq_iff.mp ha)
            have h2 : Relation.EqvGen MS.step ⟨d, hdS⟩ ⟨M.α d, hS d hdS⟩ :=
              Relation.EqvGen.rel _ _ (Or.inr rfl)
            have h3 := hσ_reach ⟨M.α d, hS d hdS⟩ b' (quot_permStep_eq_iff.mp hb.symm)
            exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
        exact hlift _ _ (hall _ _) a b rfl rfl
      have hMS_V : MS.V = M.V := by
        unfold OriMap.V numCycles
        refine Nat.card_congr ?_
        refine Equiv.ofBijective
          (Quot.lift (fun a : {x : D // x ∈ S} => Quot.mk (permStep M.σ) a.1)
            (fun a b hab => quot_permStep_eq_iff.mpr
              ((OriMap.restrictPerm_sameCycle_iff M.σ S a b).mp
                (sameCycle_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hab)))))
          ⟨?_, ?_⟩
        · intro q₁ q₂ heq
          induction q₁ using Quot.ind with
          | _ a => induction q₂ using Quot.ind with
            | _ b =>
              change Quot.mk (permStep M.σ) a.1 = Quot.mk (permStep M.σ) b.1 at heq
              rw [quot_permStep_eq_iff] at heq ⊢
              exact (OriMap.restrictPerm_sameCycle_iff M.σ S a b).mpr heq
        · intro q
          induction q using Quot.ind with
          | _ x =>
            obtain ⟨t, htS, hxt⟩ := hcov x
            exact ⟨Quot.mk _ ⟨t, htS⟩, quot_permStep_eq_iff.mpr hxt.symm⟩
      have hMS_E : MS.E + 1 = M.V := by
        have h2 := MS.two_mul_E
        rw [Fintype.card_coe] at h2; omega
      exact ⟨S, hS, hPS, hMS_conn, hMS_V, hMS_E, hScard, hcov⟩
    · -- `k + 1 ≥ 2`: find an edge `{d, M.α d}` crossing between two distinct `S`-components!
      have hex_cross : ∃ d : D, ¬ Relation.EqvGen (vRelOfSet M S)
          (Quot.mk (permStep M.σ) d) (Quot.mk (permStep M.σ) (M.α d)) := by
        by_contra hno; push Not at hno
        have hsub : Subsingleton (Quot (vRelOfSet M S)) := ⟨fun a b => by
          induction a using Quot.ind with
          | _ u => induction b using Quot.ind with
            | _ v =>
              obtain ⟨x, rfl⟩ := Quot.exists_rep u
              obtain ⟨y, rfl⟩ := Quot.exists_rep v
              apply Quot.eq.mpr
              have hstep : ∀ p q : D, M.step p q →
                  Relation.EqvGen (vRelOfSet M S)
                    (Quot.mk (permStep M.σ) p) (Quot.mk (permStep M.σ) q) := by
                intro p q hpq
                rcases hpq with rfl | rfl
                · rw [quot_permStep_eq_iff.mpr (sameCycle_step M.σ p)]
                  exact Relation.EqvGen.refl _
                · exact hno p
              have hwalk : ∀ p q : D, Relation.EqvGen M.step p q →
                  Relation.EqvGen (vRelOfSet M S)
                    (Quot.mk (permStep M.σ) p) (Quot.mk (permStep M.σ) q) := by
                intro p q hpq
                induction hpq with
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                | rel p q h => exact hstep p q h
              exact hwalk x y (hconn.2 x y)⟩
        have hle : Nat.card (Quot (vRelOfSet M S)) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨d, hdiff⟩ := hex_cross
      have hd_notS : d ∉ S := fun hdS =>
        hdiff (Relation.EqvGen.rel _ _ ⟨d, hdS, rfl, rfl⟩)
      have hd'_notS : M.α d ∉ S := fun h => hd_notS (by simpa [M.α_inv] using hS (M.α d) h)
      let S' := insert d (insert (M.α d) S)
      have hS' : ∀ x ∈ S', M.α x ∈ S' := by
        intro x hx; simp only [S', Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hxS
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (M.α_inv d)
        · exact Or.inr (Or.inr (hS x hxS))
      have hS'_card : S'.card = S.card + 2 := by
        have h1 : d ∉ insert (M.α d) S := by simp [(M.α_ne d).symm, hd_notS]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hd'_notS]
      have hq' := card_quot_vRel_insert M S hdiff
      change Nat.card (Quot (vRelOfSet M S')) + 1 = Nat.card (Quot (vRelOfSet M S)) at hq'
      exact ih S' hS' (hPS.trans (fun x hx => by simp [S', hx])) (by omega) (by omega)

/-- Any `α`-closed superset `S ⊇ T` of a spanning tree `T` induces a connected submap. -/
private lemma restrictSub_conn_sup (M : OriMap D) {T S : Finset D}
    (hT : ∀ x ∈ T, M.α x ∈ T) (hS : ∀ x ∈ S, M.α x ∈ S) (hTS : T ⊆ S)
    (hT_conn : (M.restrictSub T hT).IsConnected)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) :
    (M.restrictSub S hS).IsConnected := by
  let MT := M.restrictSub T hT
  let MS := M.restrictSub S hS
  obtain ⟨t₀⟩ := hT_conn.1
  refine ⟨⟨⟨t₀.1, hTS t₀.2⟩⟩, fun a b => ?_⟩
  have hσ_path : ∀ u v : {x : D // x ∈ S}, M.σ.SameCycle u.1 v.1 →
      Relation.EqvGen MS.step u v := fun u v huv =>
    eqvGen_map_rel (s := MS.step) id (fun _ _ h => Or.inl h)
      (sameCycle_iff_eqvGen.mp ((OriMap.restrictPerm_sameCycle_iff M.σ S u v).mpr huv))
  let emb : {x : D // x ∈ T} → {x : D // x ∈ S} := fun t => ⟨t.1, hTS t.2⟩
  have hemb_step : ∀ u v : {x : D // x ∈ T}, MT.step u v →
      Relation.EqvGen MS.step (emb u) (emb v) := by
    intro u v huv
    rcases huv with rfl | rfl
    · exact hσ_path (emb u) (emb (MT.σ u))
        ((OriMap.restrictPerm_sameCycle_iff M.σ T u (MT.σ u)).mp (sameCycle_step MT.σ u))
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  obtain ⟨ta, htaT, hta⟩ := hT_cov a.1
  obtain ⟨tb, htbT, htb⟩ := hT_cov b.1
  have hlift : ∀ p q : {x : D // x ∈ T}, Relation.EqvGen MT.step p q →
      Relation.EqvGen MS.step (emb p) (emb q) := by
    intro p q hpq
    induction hpq with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel p q h => exact hemb_step p q h
  exact Relation.EqvGen.trans _ _ _ (hσ_path a (emb ⟨ta, htaT⟩) hta)
    (Relation.EqvGen.trans _ _ _ (hlift ⟨ta, htaT⟩ ⟨tb, htbT⟩ (hT_conn.2 _ _))
      (hσ_path (emb ⟨tb, htbT⟩) b htb.symm))

/-- Every `α`-closed superset `S ⊇ T` of a spanning tree `T` in a planar `OriMap` has
`eulerChar = 2` and `V = M.V`, and every edge in `S \ T` is a non-bridge of `M.restrictSub S`. -/
private theorem restrictSub_sup_planar (M : OriMap D) (hχ : M.eulerChar = 2)
    {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_conn : (M.restrictSub T hT).IsConnected) (hT_card : 2 ≤ T.card)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) :
    ∀ (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S), T ⊆ S →
      (M.restrictSub S hS).IsConnected ∧
      (M.restrictSub S hS).V = M.V ∧
      (M.restrictSub S hS).eulerChar = 2 ∧
      (∀ d (hd : d ∈ S), d ∉ T →
        ¬ (M.restrictSub S hS).φ.SameCycle ⟨d, hd⟩ ((M.restrictSub S hS).α ⟨d, hd⟩)) := by
  have hmain : ∀ (k : ℕ) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S),
      T ⊆ S → (Finset.univ \ S).card = k →
      (M.restrictSub S hS).V = M.V ∧ (M.restrictSub S hS).eulerChar = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hTS hk
      by_cases huniv : S = Finset.univ
      · subst huniv
        have hiso := OriMap.iso_invariants (M₁ := M)
          (M₂ := M.restrictSub Finset.univ hS)
          M.restrictSubUnivEquiv M.restrictSub_univ_α M.restrictSub_univ_σ
        exact ⟨hiso.2.1.symm, hiso.2.2.2.2.1.symm.trans hχ⟩
      · have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [Finset.sdiff_eq_empty_iff_subset] at hempty
          exact huniv (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
        obtain ⟨d, hd_diff⟩ := hne
        have hd_notS : d ∉ S := (Finset.mem_sdiff.mp hd_diff).2
        have hd'_notS : M.α d ∉ S := fun h => hd_notS (by simpa [M.α_inv] using hS (M.α d) h)
        let Sup := insert d (insert (M.α d) S)
        have hSup : ∀ x ∈ Sup, M.α x ∈ Sup := by
          intro x hx; simp only [Sup, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | hxS
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (M.α_inv d)
          · exact Or.inr (Or.inr (hS x hxS))
        have hTSup : T ⊆ Sup := hTS.trans (fun x hx => by simp [Sup, hx])
        have hlt : (Finset.univ \ Sup).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sup, Finset.mem_insert,
              not_or] at hx ⊢
            exact hx.2.2
          · intro heq; have hmem : d ∈ Finset.univ \ Sup := heq ▸ hd_diff; simp [Sup] at hmem
        have ⟨hSup_V, hSup_χ⟩ := ih (Finset.univ \ Sup).card hlt Sup hSup hTSup rfl
        have hSup_conn := restrictSub_conn_sup M hT hSup hTSup hT_conn hT_cov
        have hd_Sup : d ∈ Sup := Finset.mem_insert_self d _
        have hcard_Sup : 2 < Fintype.card {x : D // x ∈ Sup} := by
          rw [Fintype.card_coe]
          have hsub : T ⊂ Sup := Finset.ssubset_iff_subset_ne.mpr ⟨hTSup, fun h => hd_notS (hTS (h ▸ hd_Sup))⟩
          have := Finset.card_lt_card hsub; omega
        have hσ_ne : ∀ z (hz : z ∈ Sup), z ∉ T → (M.restrictSub Sup hSup).σ ⟨z, hz⟩ ≠ ⟨z, hz⟩ := by
          intro z hz hz_notT hfix
          obtain ⟨t, htT, hzt⟩ := hT_cov z
          have hsc : (M.restrictSub Sup hSup).σ.SameCycle ⟨z, hz⟩ ⟨t, hTSup htT⟩ :=
            (OriMap.restrictPerm_sameCycle_iff M.σ Sup ⟨z, hz⟩ ⟨t, hTSup htT⟩).mpr hzt
          obtain ⟨n, hn⟩ := sameCycle_nat hsc
          have hiter : ∀ m, ((M.restrictSub Sup hSup).σ)^[m] ⟨z, hz⟩ = ⟨z, hz⟩ := fun m => by
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
          rw [hiter] at hn
          have hzt_eq : z = t := congrArg Subtype.val hn
          exact hz_notT (hzt_eq ▸ htT)
        have hSup_erase : (Sup.erase d).erase (M.α d) = S := by
          ext x; simp only [Finset.mem_erase, Sup, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2, h3 | h4 | h5⟩
            · exact absurd h3 h2
            · exact absurd h4 h1
            · exact h5
          · intro hx; exact ⟨fun h => hd'_notS (h ▸ hx), fun h => hd_notS (h ▸ hx), Or.inr (Or.inr hx)⟩
        have hiso_raw := M.restrictSub_deleteEdge_iso Sup hSup hd_Sup
        have hdel_conn : ((M.restrictSub Sup hSup).deleteEdge ⟨d, hd_Sup⟩).IsConnected := by
          have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv Sup hSup hd_Sup) hiso_raw.1 hiso_raw.2.1
          rw [hiso.1]; exact restrictSub_conn_sup M hT _ (hSup_erase ▸ hTS) hT_conn hT_cov
        have hnb := OriMap.deleteEdge_bridge_impossible hSup_conn hSup_χ hcard_Sup
          (hσ_ne d hd_Sup (fun h => hd_notS (hTS h)))
          (hσ_ne (M.α d) (hSup d hd_Sup) (fun h => hd'_notS (hTS h))) hdel_conn
        have hdel := OriMap.deleteEdge_nonbridge_spec hSup_conn hnb hcard_Sup
        have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv Sup hSup hd_Sup) hiso_raw.1 hiso_raw.2.1
        let eEq : {x : D // x ∈ (Sup.erase d).erase (M.α d)} ≃ {x : D // x ∈ S} :=
          { toFun := fun a => ⟨a.1, hSup_erase ▸ a.2⟩
            invFun := fun b => ⟨b.1, hSup_erase.symm ▸ b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hσe : ∀ a, eEq ((M.restrictSub _ (M.erase_edge_alpha_closed hSup d)).σ a) =
            (M.restrictSub S hS).σ (eEq a) := by
          intro a; apply Subtype.ext
          have hstep : OriMap.nextStep M.σ ((Sup.erase d).erase (M.α d)) a =
              OriMap.nextStep M.σ S (eEq a) := by
            refine OriMap.nextStep_eq_of_spec M.σ _ a (OriMap.nextStep_pos M.σ S (eEq a)) ?_ ?_
            · exact (Finset.ext_iff.mp hSup_erase _).mpr (OriMap.nextStep_mem M.σ S (eEq a))
            · intro j hj1 hj2 hmem
              exact OriMap.nextStep_min M.σ S (eEq a) hj1 hj2 ((Finset.ext_iff.mp hSup_erase _).mp hmem)
          change M.σ^[OriMap.nextStep M.σ _ a] a.1 = M.σ^[OriMap.nextStep M.σ S (eEq a)] a.1
          rw [hstep]
        have hi := OriMap.iso_invariants eEq (fun _ => rfl) hσe
        exact ⟨hi.2.1.symm.trans (hiso.2.1.symm.trans (hdel.2.1.trans hSup_V)),
          hi.2.2.2.2.1.symm.trans (hiso.2.2.2.2.1.symm.trans (hdel.2.2.2.2.1.trans hSup_χ))⟩
  intro S hS hTS
  have hS_conn := restrictSub_conn_sup M hT hS hTS hT_conn hT_cov
  obtain ⟨hS_V, hS_χ⟩ := hmain (Finset.univ \ S).card S hS hTS rfl
  refine ⟨hS_conn, hS_V, hS_χ, fun d hd hd_notT => ?_⟩
  have hd'_notT : M.α d ∉ T := fun h => hd_notT (by simpa [M.α_inv] using hT (M.α d) h)
  have hcard_S : 2 < Fintype.card {x : D // x ∈ S} := by
    rw [Fintype.card_coe]
    have hsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun h => hd_notT (h ▸ hd)⟩
    have := Finset.card_lt_card hsub; omega
  have hσ_ne : ∀ z (hz : z ∈ S), z ∉ T → (M.restrictSub S hS).σ ⟨z, hz⟩ ≠ ⟨z, hz⟩ := by
    intro z hz hz_notT hfix
    obtain ⟨t, htT, hzt⟩ := hT_cov z
    have hsc : (M.restrictSub S hS).σ.SameCycle ⟨z, hz⟩ ⟨t, hTS htT⟩ :=
      (OriMap.restrictPerm_sameCycle_iff M.σ S ⟨z, hz⟩ ⟨t, hTS htT⟩).mpr hzt
    obtain ⟨n, hn⟩ := sameCycle_nat hsc
    have hiter : ∀ m, ((M.restrictSub S hS).σ)^[m] ⟨z, hz⟩ = ⟨z, hz⟩ := fun m => by
      induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
    rw [hiter] at hn
    have hzt_eq : z = t := congrArg Subtype.val hn
    exact hz_notT (hzt_eq ▸ htT)
  have hTS' : T ⊆ (S.erase d).erase (M.α d) := fun t ht =>
    Finset.mem_erase.mpr ⟨fun h => hd'_notT (h ▸ ht), Finset.mem_erase.mpr ⟨fun h => hd_notT (h ▸ ht), hTS ht⟩⟩
  have hiso_raw := M.restrictSub_deleteEdge_iso S hS hd
  have hdel_conn : ((M.restrictSub S hS).deleteEdge ⟨d, hd⟩).IsConnected := by
    have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv S hS hd) hiso_raw.1 hiso_raw.2.1
    rw [hiso.1]; exact restrictSub_conn_sup M hT _ hTS' hT_conn hT_cov
  exact OriMap.deleteEdge_bridge_impossible hS_conn hS_χ hcard_S
    (hσ_ne d hd hd_notT) (hσ_ne (M.α d) (hS d hd) hd'_notT) hdel_conn

/-- Cyclic enumeration of a finite type under a permutation with a single cycle. -/
private lemma singleCycle_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (h1 : numCycles π = 1) (x₀ : α) :
    ∃ cyc : Fin (Fintype.card α) ≃ α,
      cyc ⟨0, Fintype.card_pos_iff.mpr ⟨x₀⟩⟩ = x₀ ∧
      ∀ k : Fin (Fintype.card α),
        π (cyc k) = cyc ⟨(k.1 + 1) % Fintype.card α, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨x₀⟩)⟩ := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hsub : Subsingleton (Quot (permStep π)) :=
    Finite.card_le_one_iff_subsingleton.mp (by unfold numCycles at h1; omega)
  have hall : ∀ y : α, π.SameCycle x₀ y := fun y => quot_permStep_eq_iff.mp (Subsingleton.elim _ _)
  have hfin : ∃ p : ℕ, 0 < p ∧ π^[p] x₀ = x₀ :=
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let p := Nat.find hfin
  have hp_spec : 0 < p ∧ π^[p] x₀ = x₀ := Nat.find_spec hfin
  have hp_min : ∀ j, 0 < j → j < p → π^[j] x₀ ≠ x₀ := fun j hj1 hj2 => by
    have := Nat.find_min hfin hj2; push Not at this; exact this hj1
  let f : Fin p → α := fun k => π^[k.1] x₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hlt : a.1 < b.1 ∨ b.1 < a.1 := by have : a.1 ≠ b.1 := fun h => hne (Fin.ext h); omega
    have hcancel : ∀ {i j : ℕ}, i < j → j < p → π^[i] x₀ = π^[j] x₀ → False := by
      intro i j hij hjp heq
      have hsub_eq : π^[j - i] x₀ = x₀ := by
        have h1 : π^[i] (π^[j - i] x₀) = π^[i] x₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact heq.symm
        exact (Equiv.bijective (π ^ i)).1 (by simpa [Equiv.Perm.coe_pow] using h1)
      exact hp_min (j - i) (by omega) (by omega) hsub_eq
    rcases hlt with h1 | h2
    · exact hcancel h1 b.2 hab
    · exact hcancel h2 a.2 hab.symm
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := sameCycle_nat (hall y)
    have hmod : π^[n] x₀ = π^[n % p] x₀ := by
      conv_lhs => rw [← Nat.div_add_mod n p, Nat.add_comm]
      rw [Function.iterate_add_apply]
      have hmul : ∀ q, π^[p * q] x₀ = x₀ := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp_spec.2, ih]
      rw [hmul]
    exact ⟨⟨n % p, Nat.mod_lt n hp_spec.1⟩, hmod.symm⟩
  let e : Fin p ≃ α := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hp_card : p = Fintype.card α := by simpa using Fintype.card_congr e
  let cyc : Fin (Fintype.card α) ≃ α := (finCongr hp_card.symm).trans e
  refine ⟨cyc, rfl, fun k => ?_⟩
  change π (π^[k.1] x₀) = π^[(k.1 + 1) % Fintype.card α] x₀
  rw [← Function.iterate_succ_apply' π k.1 x₀]
  by_cases hlast : k.1 + 1 < Fintype.card α
  · rw [Nat.mod_eq_of_lt hlast]
  · have heq : k.1 + 1 = Fintype.card α := by omega
    have hfin_eq : π^[Fintype.card α] x₀ = x₀ := by
      have : Fintype.card α = p := hp_card.symm; rw [this]; exact hp_spec.2
    rw [Nat.succ_eq_add_one, heq, Nat.mod_self, Function.iterate_zero_apply]
    exact hfin_eq

private lemma afterT_ex' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    ∃ k : ℕ, 0 < k ∧ M.σ^[k] z ∈ T := by
  obtain ⟨t, htT, hzt⟩ := hT_cov z
  obtain ⟨n, hn⟩ := sameCycle_nat hzt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨orderOf M.σ, orderOf_pos M.σ, by
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simpa [← hn] using htT⟩
  · exact ⟨n, hpos, hn ▸ htT⟩

private noncomputable def afterTStep' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : ℕ :=
  Nat.find (afterT_ex' M T hT_cov z)

private noncomputable def afterT' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : {x : D // x ∈ T} :=
  ⟨M.σ^[afterTStep' M T hT_cov z] z, (Nat.find_spec (afterT_ex' M T hT_cov z)).2⟩

private lemma afterTStep'_pos (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    0 < afterTStep' M T hT_cov z :=
  (Nat.find_spec (afterT_ex' M T hT_cov z)).1

private lemma afterTStep'_min (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D)
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < afterTStep' M T hT_cov z) :
    M.σ^[j] z ∉ T := by
  have := Nat.find_min (afterT_ex' M T hT_cov z) hj2; push Not at this; exact this hj1

private lemma afterT'_sameCycle (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    M.σ.SameCycle z (afterT' M T hT_cov z).1 :=
  sameCycle_of_iterate rfl

private lemma beforeT_ex' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    ∃ k : ℕ, 0 < k ∧ (M.σ.symm)^[k] z ∈ T := by
  obtain ⟨t, htT, hzt⟩ := hT_cov z
  have hsc : (M.σ⁻¹ : Equiv.Perm D).SameCycle z t := by
    obtain ⟨i, hi⟩ := hzt; exact ⟨-i, by simpa [inv_zpow] using hi⟩
  obtain ⟨n, hn⟩ := sameCycle_nat hsc
  have hn' : (M.σ.symm)^[n] z = t := hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨orderOf (M.σ⁻¹ : Equiv.Perm D), orderOf_pos _, by
      have h1 : (M.σ⁻¹ : Equiv.Perm D)^[orderOf (M.σ⁻¹ : Equiv.Perm D)] z = z := by
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
      change (M.σ⁻¹ : Equiv.Perm D)^[_] z ∈ T; rw [h1]
      exact (show z = t from hn') ▸ htT⟩
  · exact ⟨n, hpos, hn' ▸ htT⟩

private noncomputable def beforeTStep' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : ℕ :=
  Nat.find (beforeT_ex' M T hT_cov z)

private noncomputable def beforeT' (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : {x : D // x ∈ T} :=
  ⟨(M.σ.symm)^[beforeTStep' M T hT_cov z] z, (Nat.find_spec (beforeT_ex' M T hT_cov z)).2⟩

private lemma beforeTStep'_pos (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    0 < beforeTStep' M T hT_cov z :=
  (Nat.find_spec (beforeT_ex' M T hT_cov z)).1

private lemma beforeTStep'_min (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D)
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < beforeTStep' M T hT_cov z) :
    (M.σ.symm)^[j] z ∉ T := by
  have := Nat.find_min (beforeT_ex' M T hT_cov z) hj2; push Not at this; exact this hj1

private lemma σ_iter_symm_cancel' (π : Equiv.Perm D) (x : D) :
    ∀ {k j : ℕ}, j ≤ k → π^[j] ((π.symm)^[k] x) = (π.symm)^[k - j] x := by
  intro k j hjk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [hk, Function.iterate_succ_apply', Equiv.apply_symm_apply]

private lemma restrictSub_σ_beforeT' (M : OriMap D) (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) {z : D} (hz : z ∉ T) :
    (M.restrictSub T hT).σ (beforeT' M T hT_cov z) = afterT' M T hT_cov z ∧
    OriMap.nextStep M.σ T (beforeT' M T hT_cov z) =
      beforeTStep' M T hT_cov z + afterTStep' M T hT_cov z := by
  set kb := beforeTStep' M T hT_cov z
  set ka := afterTStep' M T hT_cov z
  have hstep : OriMap.nextStep M.σ T (beforeT' M T hT_cov z) = kb + ka := by
    refine OriMap.nextStep_eq_of_spec M.σ T (beforeT' M T hT_cov z)
      (by have := beforeTStep'_pos M T hT_cov z; omega) ?_ ?_
    · rw [Nat.add_comm, Function.iterate_add_apply]
      have h1 : M.σ^[kb] (beforeT' M T hT_cov z).1 = z := by
        change M.σ^[kb] ((M.σ.symm)^[kb] z) = z
        rw [σ_iter_symm_cancel' M.σ z le_rfl]; simp
      rw [h1]; exact (afterT' M T hT_cov z).2
    · intro j hj1 hj2
      rcases lt_trichotomy j kb with hlt | rfl | hgt
      · change M.σ^[j] ((M.σ.symm)^[kb] z) ∉ T
        rw [σ_iter_symm_cancel' M.σ z hlt.le]
        exact beforeTStep'_min M T hT_cov z (by omega) (by omega)
      · change M.σ^[kb] ((M.σ.symm)^[kb] z) ∉ T
        rw [σ_iter_symm_cancel' M.σ z le_rfl]; simpa using hz
      · have hshift : M.σ^[j] (beforeT' M T hT_cov z).1 = M.σ^[j - kb] z := by
          calc M.σ^[j] (beforeT' M T hT_cov z).1
              = M.σ^[(j - kb) + kb] (beforeT' M T hT_cov z).1 := by rw [Nat.sub_add_cancel hgt.le]
            _ = M.σ^[j - kb] (M.σ^[kb] ((M.σ.symm)^[kb] z)) := Function.iterate_add_apply _ _ _ _
            _ = M.σ^[j - kb] z := by rw [σ_iter_symm_cancel' M.σ z le_rfl]; simp
        rw [hshift]; exact afterTStep'_min M T hT_cov z (by omega) (by omega)
  refine ⟨Subtype.ext ?_, hstep⟩
  change M.σ^[OriMap.nextStep M.σ T (beforeT' M T hT_cov z)] (beforeT' M T hT_cov z).1 = M.σ^[ka] z
  rw [hstep, Nat.add_comm, Function.iterate_add_apply]
  have h1 : M.σ^[kb] (beforeT' M T hT_cov z).1 = z := by
    change M.σ^[kb] ((M.σ.symm)^[kb] z) = z
    rw [σ_iter_symm_cancel' M.σ z le_rfl]; simp
  rw [h1]

/-- Adding one non-loop chord outside `T` splits the tree face cycle `cyc` into two arcs. -/
private lemma single_chord_arcs' (M : OriMap D) {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t)
    (cyc : Fin T.card ≃ {x : D // x ∈ T})
    (hcyc : ∀ k : Fin T.card,
      (M.restrictSub T hT).φ (cyc k) =
        cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k)))⟩)
    {y : D} (hy : y ∉ T) (hnl : ¬ M.σ.SameCycle y (M.α y))
    (S₁ : Finset D) (hS₁_eq : S₁ = insert y (insert (M.α y) T))
    (hS₁ : ∀ x ∈ S₁, M.α x ∈ S₁)
    (hnb : ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
      ⟨y, by rw [hS₁_eq]; simp⟩ ⟨M.α y, by rw [hS₁_eq]; simp⟩) :
    let p₁ := cyc.symm (afterT' M T hT_cov y)
    let p₂ := cyc.symm (afterT' M T hT_cov (M.α y))
    ∀ a b : Fin T.card,
      p₁.1 < p₂.1 → p₁.1 ≤ a.1 → a.1 < p₂.1 → (b.1 < p₁.1 ∨ p₂.1 ≤ b.1) →
        ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
            ⟨(cyc a).1, by rw [hS₁_eq]; simp [(cyc a).2]⟩
            ⟨(cyc b).1, by rw [hS₁_eq]; simp [(cyc b).2]⟩ := by
  let MT := M.restrictSub T hT
  let M₁ := M.restrictSub S₁ hS₁
  have hy' : M.α y ∉ T := fun h => hy (by simpa [M.α_inv] using hT (M.α y) h)
  have hy_S₁ : y ∈ S₁ := by rw [hS₁_eq]; simp
  have hy'_S₁ : M.α y ∈ S₁ := by rw [hS₁_eq]; simp
  have hTS₁ : T ⊆ S₁ := fun t ht => by rw [hS₁_eq]; simp [ht]
  set p₁ := cyc.symm (afterT' M T hT_cov y)
  set p₂ := cyc.symm (afterT' M T hT_cov (M.α y))
  have hσ_out : ∀ z (hz : z ∈ S₁), (z = y ∨ z = M.α y) →
      M₁.σ ⟨z, hz⟩ = ⟨(afterT' M T hT_cov z).1, hTS₁ (afterT' M T hT_cov z).2⟩ := by
    intro z hz hz_or; apply Subtype.ext
    set ka := afterTStep' M T hT_cov z
    have hstep : OriMap.nextStep M.σ S₁ ⟨z, hz⟩ = ka := by
      refine OriMap.nextStep_eq_of_spec M.σ S₁ ⟨z, hz⟩ (afterTStep'_pos M T hT_cov z)
        (hTS₁ (afterT' M T hT_cov z).2) ?_
      intro j hj1 hj2 hmem
      dsimp only at hmem; rw [hS₁_eq] at hmem; simp only [Finset.mem_insert] at hmem
      rcases hmem with hzy | hzy' | hzT
      · rcases hz_or with hzeq | hzeq
        · subst z
          have : M.σ^[ka - j] y ∈ T := by
            have h1 : M.σ^[ka - j] (M.σ^[j] y) = M.σ^[ka] y := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
            rw [hzy] at h1; rw [h1]; exact (afterT' M T hT_cov y).2
          exact afterTStep'_min M T hT_cov y (by omega) (by omega) this
        · subst z; exact hnl (sameCycle_of_iterate hzy).symm
      · rcases hz_or with hzeq | hzeq
        · subst z; exact hnl (sameCycle_of_iterate hzy')
        · subst z
          have : M.σ^[ka - j] (M.α y) ∈ T := by
            have h1 : M.σ^[ka - j] (M.σ^[j] (M.α y)) = M.σ^[ka] (M.α y) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
            rw [hzy'] at h1; rw [h1]; exact (afterT' M T hT_cov (M.α y)).2
          exact afterTStep'_min M T hT_cov (M.α y) (by omega) (by omega) this
      · exact afterTStep'_min M T hT_cov z hj1 hj2 hzT
    change M.σ^[OriMap.nextStep M.σ S₁ ⟨z, hz⟩] z = M.σ^[ka] z; rw [hstep]
  have hσ_T_other : ∀ t : {x : D // x ∈ T},
      t ≠ beforeT' M T hT_cov y → t ≠ beforeT' M T hT_cov (M.α y) →
      M₁.σ ⟨t.1, hTS₁ t.2⟩ = ⟨(MT.σ t).1, hTS₁ (MT.σ t).2⟩ := by
    intro t ht1 ht2; apply Subtype.ext
    set kt := OriMap.nextStep M.σ T t
    have hstep : OriMap.nextStep M.σ S₁ ⟨t.1, hTS₁ t.2⟩ = kt := by
      refine OriMap.nextStep_eq_of_spec M.σ S₁ ⟨t.1, hTS₁ t.2⟩ (OriMap.nextStep_pos M.σ T t)
        (hTS₁ (OriMap.nextStep_mem M.σ T t)) ?_
      intro j hj1 hj2 hmem
      dsimp only at hmem; rw [hS₁_eq] at hmem; simp only [Finset.mem_insert] at hmem
      have hnot_z : ∀ z, t ≠ beforeT' M T hT_cov z → M.σ^[j] t.1 ≠ z := by
        intro z htz hEq
        have hback : ∀ r ≤ j, (M.σ.symm)^[r] z = M.σ^[j - r] t.1 := by
          intro r hrj; rw [← hEq]
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr (by omega)]
            have : j - r = (j - (r + 1)) + 1 := by omega
            rw [this, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        have hkb : beforeTStep' M T hT_cov z = j := by
          have hle1 : beforeTStep' M T hT_cov z ≤ j :=
            Nat.find_min' _ ⟨hj1, by rw [hback j le_rfl]; simp [t.2]⟩
          by_contra hne
          have hmemT : (M.σ.symm)^[beforeTStep' M T hT_cov z] z ∈ T := (beforeT' M T hT_cov z).2
          rw [hback _ (by omega)] at hmemT
          exact OriMap.nextStep_min M.σ T t (by have := beforeTStep'_pos M T hT_cov z; omega) (by omega) hmemT
        apply htz; apply Subtype.ext
        change t.1 = (M.σ.symm)^[beforeTStep' M T hT_cov z] z
        rw [hkb, hback j le_rfl]; simp
      rcases hmem with heq | heq | htT
      · exact hnot_z y ht1 heq
      · exact hnot_z (M.α y) ht2 heq
      · exact OriMap.nextStep_min M.σ T t hj1 hj2 htT
    change M.σ^[OriMap.nextStep M.σ S₁ ⟨t.1, hTS₁ t.2⟩] t.1 = M.σ^[kt] t.1; rw [hstep]
  have hφ_y' : M₁.φ ⟨M.α y, hy'_S₁⟩ = ⟨(cyc p₁).1, hTS₁ (cyc p₁).2⟩ := by
    have hα : M₁.α ⟨M.α y, hy'_S₁⟩ = ⟨y, hy_S₁⟩ := Subtype.ext (M.α_inv y)
    change M₁.σ (M₁.α ⟨M.α y, hy'_S₁⟩) = _; rw [hα, hσ_out y hy_S₁ (Or.inl rfl)]; simp [p₁]
  have hφ_y : M₁.φ ⟨y, hy_S₁⟩ = ⟨(cyc p₂).1, hTS₁ (cyc p₂).2⟩ := by
    change M₁.σ ⟨M.α y, hy'_S₁⟩ = _; rw [hσ_out (M.α y) hy'_S₁ (Or.inr rfl)]; simp [p₂]
  have hφ_step : ∀ k : Fin T.card, (k.1 + 1) % T.card ≠ p₁.1 → (k.1 + 1) % T.card ≠ p₂.1 →
      M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
        ⟨(cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k)))⟩).1,
          hTS₁ (cyc _).2⟩ := by
    intro k hne1 hne2
    have hα_ne1 : MT.α (cyc k) ≠ beforeT' M T hT_cov y := fun h => by
      have h1 : MT.φ (cyc k) = afterT' M T hT_cov y := by
        change MT.σ (MT.α (cyc k)) = _; rw [h]; exact (restrictSub_σ_beforeT' M T hT hT_cov hy).1
      rw [hcyc k] at h1
      have h2 := congrArg (fun u => (cyc.symm u).1) h1
      simp only [Equiv.symm_apply_apply] at h2; exact hne1 h2
    have hα_ne2 : MT.α (cyc k) ≠ beforeT' M T hT_cov (M.α y) := fun h => by
      have h1 : MT.φ (cyc k) = afterT' M T hT_cov (M.α y) := by
        change MT.σ (MT.α (cyc k)) = _; rw [h]; exact (restrictSub_σ_beforeT' M T hT hT_cov hy').1
      rw [hcyc k] at h1
      have h2 := congrArg (fun u => (cyc.symm u).1) h1
      simp only [Equiv.symm_apply_apply] at h2; exact hne2 h2
    change M₁.σ ⟨(MT.α (cyc k)).1, hTS₁ (MT.α (cyc k)).2⟩ = _
    rw [hσ_T_other (MT.α (cyc k)) hα_ne1 hα_ne2]
    exact Subtype.ext (congrArg (fun u : {x : D // x ∈ T} => u.1) (hcyc k))
  dsimp only
  intro a b hlt ha1 ha2 hb
  have hNpos : 0 < T.card := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ a))
  have ha_cyc : M₁.φ.SameCycle ⟨M.α y, hy'_S₁⟩ ⟨(cyc a).1, hTS₁ (cyc a).2⟩ := by
    suffices h : ∀ d (hd : p₁.1 + d < p₂.1),
        M₁.φ.SameCycle ⟨M.α y, hy'_S₁⟩
          ⟨(cyc ⟨p₁.1 + d, by omega⟩).1, hTS₁ (cyc ⟨p₁.1 + d, by omega⟩).2⟩ by
      have heq : (⟨p₁.1 + (a.1 - p₁.1), by omega⟩ : Fin T.card) = a := Fin.ext (by dsimp; omega)
      simpa [heq] using h (a.1 - p₁.1) (by omega)
    intro d; induction d with
    | zero => intro _; simpa [show (⟨p₁.1 + 0, by omega⟩ : Fin T.card) = p₁ from Fin.ext (Nat.add_zero _)] using
        (hφ_y' ▸ sameCycle_step M₁.φ ⟨M.α y, hy'_S₁⟩)
    | succ d ih =>
      intro hd
      let k : Fin T.card := ⟨p₁.1 + d, by omega⟩
      have hk1 : k.1 = p₁.1 + d := rfl
      have hmod : (k.1 + 1) % T.card = p₁.1 + d + 1 := Nat.mod_eq_of_lt (by omega)
      have hst := hφ_step k (by omega) (by omega)
      have hnext : M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
          ⟨(cyc ⟨p₁.1 + (d + 1), by omega⟩).1, hTS₁ (cyc ⟨p₁.1 + (d + 1), by omega⟩).2⟩ := by
        rw [hst]; exact Subtype.ext (congrArg (fun x => (cyc x).1) (Fin.ext hmod))
      exact (ih (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
  have hb_cyc : M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc b).1, hTS₁ (cyc b).2⟩ := by
    have hge : ∀ d (hd : p₂.1 + d < T.card),
        M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc ⟨p₂.1 + d, hd⟩).1, hTS₁ (cyc ⟨p₂.1 + d, hd⟩).2⟩ := by
      intro d; induction d with
      | zero => intro hd; simpa [show (⟨p₂.1 + 0, hd⟩ : Fin T.card) = p₂ from Fin.ext (Nat.add_zero _)] using
          (hφ_y ▸ sameCycle_step M₁.φ ⟨y, hy_S₁⟩)
      | succ d ih =>
        intro hd
        let k : Fin T.card := ⟨p₂.1 + d, by omega⟩
        have hk1 : k.1 = p₂.1 + d := rfl
        have hmod : (k.1 + 1) % T.card = p₂.1 + d + 1 := Nat.mod_eq_of_lt (by omega)
        have hst := hφ_step k (by omega) (by omega)
        have hnext : M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
            ⟨(cyc ⟨p₂.1 + (d + 1), hd⟩).1, hTS₁ (cyc ⟨p₂.1 + (d + 1), hd⟩).2⟩ := by
          rw [hst]; exact Subtype.ext (congrArg (fun x => (cyc x).1) (Fin.ext hmod))
        exact (ih (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
    rcases hb with hblt | hbge
    · have hlast := hge (T.card - 1 - p₂.1) (by omega)
      let klast : Fin T.card := ⟨T.card - 1, by omega⟩
      have hklast_eq : (⟨p₂.1 + (T.card - 1 - p₂.1), by omega⟩ : Fin T.card) = klast :=
        Fin.ext (by dsimp [klast]; omega)
      rw [hklast_eq] at hlast
      have hwrap_mod : (klast.1 + 1) % T.card = 0 := by
        show (T.card - 1 + 1) % T.card = 0; rw [Nat.sub_add_cancel hNpos, Nat.mod_self]
      have hwrap_st := hφ_step klast (by omega) (by omega)
      have h0 : M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc ⟨0, hNpos⟩).1, hTS₁ (cyc ⟨0, hNpos⟩).2⟩ := by
        have hnext : M₁.φ ⟨(cyc klast).1, hTS₁ (cyc klast).2⟩ =
            ⟨(cyc ⟨0, hNpos⟩).1, hTS₁ (cyc ⟨0, hNpos⟩).2⟩ := by
          rw [hwrap_st]; exact Subtype.ext (congrArg (fun x => (cyc x).1) (Fin.ext hwrap_mod))
        exact hlast.trans (hnext ▸ sameCycle_step M₁.φ _)
      suffices hlt_ind : ∀ m (hm : m < p₁.1),
          M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc ⟨m, by omega⟩).1, hTS₁ (cyc ⟨m, by omega⟩).2⟩ by
        exact hlt_ind b.1 hblt
      intro m; induction m with
      | zero => intro _; exact h0
      | succ m ihm =>
        intro hm
        let km : Fin T.card := ⟨m, by omega⟩
        have hkm1 : km.1 = m := rfl
        have hmod : (km.1 + 1) % T.card = m + 1 := Nat.mod_eq_of_lt (by omega)
        have hst := hφ_step km (by omega) (by omega)
        have hnext : M₁.φ ⟨(cyc km).1, hTS₁ (cyc km).2⟩ =
            ⟨(cyc ⟨m + 1, by omega⟩).1, hTS₁ (cyc ⟨m + 1, by omega⟩).2⟩ := by
          rw [hst]; exact Subtype.ext (congrArg (fun x => (cyc x).1) (Fin.ext hmod))
        exact (ihm (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
    · have heq : (⟨p₂.1 + (b.1 - p₂.1), by omega⟩ : Fin T.card) = b := Fin.ext (by dsimp; omega)
      simpa [heq] using hge (b.1 - p₂.1) (by omega)
  intro hab; exact hnb ((hb_cyc.trans hab.symm).trans ha_cyc.symm)

/-- Non-crossing exterior chords for any planar `OriMap` with spanning tree `T`. -/
private theorem ext_chords_nonCrossing' (M : OriMap D) (hχ : M.eulerChar = 2)
    {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_conn : (M.restrictSub T hT).IsConnected) (hT_card : 2 ≤ T.card)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t)
    (cyc : Fin T.card ≃ {x : D // x ∈ T})
    (hcyc : ∀ k : Fin T.card,
      (M.restrictSub T hT).φ (cyc k) =
        cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k)))⟩)
    {y₁ y₂ : D} (hy₁ : y₁ ∉ T) (hy₂ : y₂ ∉ T)
    (hnl₁ : ¬ M.σ.SameCycle y₁ (M.α y₁)) (hnl₂ : ¬ M.σ.SameCycle y₂ (M.α y₂)) :
    let c1a := (cyc.symm (afterT' M T hT_cov y₁)).1
    let c1b := (cyc.symm (afterT' M T hT_cov (M.α y₁))).1
    let c2a := (cyc.symm (afterT' M T hT_cov y₂)).1
    let c2b := (cyc.symm (afterT' M T hT_cov (M.α y₂))).1
    ¬ (min c1a c1b < min c2a c2b ∧ min c2a c2b < max c1a c1b ∧ max c1a c1b < max c2a c2b) := by
  dsimp only; rintro ⟨h12, h21, h12'⟩
  have hmain : ∀ (z₁ z₂ : D), z₁ ∉ T → z₂ ∉ T →
      ¬ M.σ.SameCycle z₁ (M.α z₁) → ¬ M.σ.SameCycle z₂ (M.α z₂) →
      (cyc.symm (afterT' M T hT_cov z₁)).1 < (cyc.symm (afterT' M T hT_cov z₂)).1 →
      (cyc.symm (afterT' M T hT_cov z₂)).1 < (cyc.symm (afterT' M T hT_cov (M.α z₁))).1 →
      (cyc.symm (afterT' M T hT_cov (M.α z₁))).1 < (cyc.symm (afterT' M T hT_cov (M.α z₂))).1 →
      False := by
    intro z₁ z₂ hz₁ hz₂ hnlz₁ hnlz₂ hlt1 hlt2 hlt3
    have hz₁' : M.α z₁ ∉ T := fun h => hz₁ (by simpa [M.α_inv] using hT (M.α z₁) h)
    have hz₂' : M.α z₂ ∉ T := fun h => hz₂ (by simpa [M.α_inv] using hT (M.α z₂) h)
    have hdisj1 : z₂ ≠ z₁ := fun h => by rw [h] at hlt1; omega
    have hdisj2 : z₂ ≠ M.α z₁ := fun h => by rw [h] at hlt2; omega
    have hdisj3 : M.α z₂ ≠ z₁ := fun h => by rw [h] at hlt3; omega
    have hdisj4 : M.α z₂ ≠ M.α z₁ := fun h => by rw [h] at hlt3; omega
    let S₁ : Finset D := insert z₁ (insert (M.α z₁) T)
    let S₂ : Finset D := insert z₂ (insert (M.α z₂) S₁)
    have hS₁ : ∀ x ∈ S₁, M.α x ∈ S₁ := by
      intro x hx; simp only [S₁, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxT
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (M.α_inv z₁)
      · exact Or.inr (Or.inr (hT x hxT))
    have hS₂ : ∀ x ∈ S₂, M.α x ∈ S₂ := by
      intro x hx; simp only [S₂, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxS₁
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (M.α_inv z₂)
      · exact Or.inr (Or.inr (hS₁ x hxS₁))
    have hTS₁ : T ⊆ S₁ := fun t ht => by simp [S₁, ht]
    have hTS₂ : T ⊆ S₂ := hTS₁.trans (fun t ht => by simp [S₂, ht])
    have hsup₁ := restrictSub_sup_planar M hχ hT hT_conn hT_card hT_cov S₁ hS₁ hTS₁
    have hsup₂ := restrictSub_sup_planar M hχ hT hT_conn hT_card hT_cov S₂ hS₂ hTS₂
    have hdiff_M₁ : ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
        ⟨(afterT' M T hT_cov z₂).1, hTS₁ (afterT' M T hT_cov z₂).2⟩
        ⟨(afterT' M T hT_cov (M.α z₂)).1, hTS₁ (afterT' M T hT_cov (M.α z₂)).2⟩ := by
      have h := single_chord_arcs' M hT hT_cov cyc hcyc hz₁ hnlz₁ S₁ rfl hS₁
        (hsup₁.2.2.2 z₁ (by simp [S₁]) hz₁)
        (cyc.symm (afterT' M T hT_cov z₂)) (cyc.symm (afterT' M T hT_cov (M.α z₂)))
        (by omega) (by omega) hlt2 (Or.inr (by omega))
      simpa using h
    have hσ₂_eq : ∀ w (hw : w ∈ S₂), (w = z₂ ∨ w = M.α z₂) →
        (M.restrictSub S₂ hS₂).σ ⟨w, hw⟩ = ⟨(afterT' M T hT_cov w).1, hTS₂ (afterT' M T hT_cov w).2⟩ := by
      intro w hw hw_or; apply Subtype.ext
      set ka := afterTStep' M T hT_cov w
      have hstep : OriMap.nextStep M.σ S₂ ⟨w, hw⟩ = ka := by
        refine OriMap.nextStep_eq_of_spec M.σ S₂ ⟨w, hw⟩ (afterTStep'_pos M T hT_cov w)
          (hTS₂ (afterT' M T hT_cov w).2) ?_
        intro j hj1 hj2 hmem
        have hcorner_eq : ∀ u, M.σ^[j] w = u → afterT' M T hT_cov u = afterT' M T hT_cov w := by
          intro u hwu; apply Subtype.ext
          have hstep_u : afterTStep' M T hT_cov u = ka - j := by
            have hmem_T : M.σ^[ka - j] u ∈ T := by
              rw [← hwu, ← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              exact (afterT' M T hT_cov w).2
            have hle1 : afterTStep' M T hT_cov u ≤ ka - j := Nat.find_min' _ ⟨by omega, hmem_T⟩
            by_contra hne
            have hmem' : M.σ^[afterTStep' M T hT_cov u + j] w ∈ T := by
              rw [Function.iterate_add_apply, hwu]; exact (afterT' M T hT_cov u).2
            exact afterTStep'_min M T hT_cov w (by have := afterTStep'_pos M T hT_cov u; omega) (by omega) hmem'
          change M.σ^[afterTStep' M T hT_cov u] u = M.σ^[ka] w
          rw [hstep_u, ← hwu, ← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
        simp only [S₂, S₁, Finset.mem_insert] at hmem
        rcases hmem with hw2 | hw2' | hw1 | hw1' | hwT
        · rcases hw_or with hweq | hweq
          · subst w
            have : M.σ^[ka - j] z₂ ∈ T := by
              have h1 : M.σ^[ka - j] (M.σ^[j] z₂) = M.σ^[ka] z₂ := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              rw [hw2] at h1; rw [h1]; exact (afterT' M T hT_cov z₂).2
            exact afterTStep'_min M T hT_cov z₂ (by omega) (by omega) this
          · subst w; exact hnlz₂ (sameCycle_of_iterate hw2).symm
        · rcases hw_or with hweq | hweq
          · subst w; exact hnlz₂ (sameCycle_of_iterate hw2')
          · subst w
            have : M.σ^[ka - j] (M.α z₂) ∈ T := by
              have h1 : M.σ^[ka - j] (M.σ^[j] (M.α z₂)) = M.σ^[ka] (M.α z₂) := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              rw [hw2'] at h1; rw [h1]; exact (afterT' M T hT_cov (M.α z₂)).2
            exact afterTStep'_min M T hT_cov (M.α z₂) (by omega) (by omega) this
        · have heq := congrArg (fun t => (cyc.symm t).1) (hcorner_eq z₁ hw1)
          rcases hw_or with hweq | hweq <;> subst w <;> omega
        · have heq := congrArg (fun t => (cyc.symm t).1) (hcorner_eq (M.α z₁) hw1')
          rcases hw_or with hweq | hweq <;> subst w <;> omega
        · exact afterTStep'_min M T hT_cov w hj1 hj2 hwT
      change M.σ^[OriMap.nextStep M.σ S₂ ⟨w, hw⟩] w = M.σ^[ka] w; rw [hstep]
    have hz₂_S₂ : z₂ ∈ S₂ := by simp [S₂]
    have hz₂'_S₂ : M.α z₂ ∈ S₂ := by simp [S₂]
    have hcard₂ : 2 < Fintype.card {x : D // x ∈ S₂} := by
      rw [Fintype.card_coe]
      have hsub : T ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hTS₂, fun h => hz₂ (h ▸ hz₂_S₂)⟩
      have := Finset.card_lt_card hsub; omega
    have hdel₂ := OriMap.deleteEdge_nonbridge_spec hsup₂.1 (hsup₂.2.2.2 z₂ hz₂_S₂ hz₂) hcard₂
    let u₂ : (M.restrictSub S₂ hS₂).DelDart ⟨z₂, hz₂_S₂⟩ :=
      ⟨⟨(afterT' M T hT_cov z₂).1, hTS₂ (afterT' M T hT_cov z₂).2⟩,
        fun h => hz₂ ((show (afterT' M T hT_cov z₂).1 = z₂ from congrArg Subtype.val h) ▸ (afterT' M T hT_cov z₂).2),
        fun h => hz₂' ((show (afterT' M T hT_cov z₂).1 = M.α z₂ from congrArg Subtype.val h) ▸ (afterT' M T hT_cov z₂).2)⟩
    let v₂ : (M.restrictSub S₂ hS₂).DelDart ⟨z₂, hz₂_S₂⟩ :=
      ⟨⟨(afterT' M T hT_cov (M.α z₂)).1, hTS₂ (afterT' M T hT_cov (M.α z₂)).2⟩,
        fun h => hz₂ ((show (afterT' M T hT_cov (M.α z₂)).1 = z₂ from congrArg Subtype.val h) ▸ (afterT' M T hT_cov (M.α z₂)).2),
        fun h => hz₂' ((show (afterT' M T hT_cov (M.α z₂)).1 = M.α z₂ from congrArg Subtype.val h) ▸ (afterT' M T hT_cov (M.α z₂)).2)⟩
    have hφ_u₂ : (M.restrictSub S₂ hS₂).φ ((M.restrictSub S₂ hS₂).α ⟨z₂, hz₂_S₂⟩) = u₂.1 := by
      change (M.restrictSub S₂ hS₂).σ ((M.restrictSub S₂ hS₂).α ((M.restrictSub S₂ hS₂).α ⟨z₂, hz₂_S₂⟩)) = _
      rw [(M.restrictSub S₂ hS₂).α_inv]; exact hσ₂_eq z₂ hz₂_S₂ (Or.inl rfl)
    have hφ_v₂ : (M.restrictSub S₂ hS₂).φ ⟨z₂, hz₂_S₂⟩ = v₂.1 := hσ₂_eq (M.α z₂) hz₂'_S₂ (Or.inr rfl)
    have hsame_del : ((M.restrictSub S₂ hS₂).deleteEdge ⟨z₂, hz₂_S₂⟩).φ.SameCycle u₂ v₂ := by
      rw [hdel₂.2.2.2.2.2.2]; exact Or.inr (Or.inr ⟨hφ_u₂ ▸ sameCycle_step _ _, hφ_v₂ ▸ sameCycle_step _ _⟩)
    have hS₂_erase : (S₂.erase z₂).erase (M.α z₂) = S₁ := by
      ext x; simp only [Finset.mem_erase, S₂, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3 | h4 | h5⟩
        · exact absurd h3 h2
        · exact absurd h4 h1
        · exact h5
      · intro hx
        have hnot1 : z₂ ∉ S₁ := by simp [S₁, hdisj1, hdisj2, hz₂]
        have hnot2 : M.α z₂ ∉ S₁ := by simp [S₁, hdisj3, hdisj4, hz₂']
        exact ⟨fun h => hnot2 (h ▸ hx), fun h => hnot1 (h ▸ hx), Or.inr (Or.inr hx)⟩
    have hiso_raw := M.restrictSub_deleteEdge_iso S₂ hS₂ hz₂_S₂
    have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv S₂ hS₂ hz₂_S₂) hiso_raw.1 hiso_raw.2.1
    have hsame_er := (hiso.2.2.2.2.2.2 u₂ v₂).mp hsame_del
    let eEq : {x : D // x ∈ (S₂.erase z₂).erase (M.α z₂)} ≃ {x : D // x ∈ S₁} :=
      { toFun := fun a => ⟨a.1, hS₂_erase ▸ a.2⟩
        invFun := fun b => ⟨b.1, hS₂_erase.symm ▸ b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hσe : ∀ a, eEq ((M.restrictSub _ (M.erase_edge_alpha_closed hS₂ z₂)).σ a) =
        (M.restrictSub S₁ hS₁).σ (eEq a) := by
      intro a; apply Subtype.ext
      have hstep : OriMap.nextStep M.σ ((S₂.erase z₂).erase (M.α z₂)) a =
          OriMap.nextStep M.σ S₁ (eEq a) := by
        refine OriMap.nextStep_eq_of_spec M.σ _ a (OriMap.nextStep_pos M.σ S₁ (eEq a)) ?_ ?_
        · exact (Finset.ext_iff.mp hS₂_erase _).mpr (OriMap.nextStep_mem M.σ S₁ (eEq a))
        · intro j hj1 hj2 hmem
          exact OriMap.nextStep_min M.σ S₁ (eEq a) hj1 hj2 ((Finset.ext_iff.mp hS₂_erase _).mp hmem)
      change M.σ^[OriMap.nextStep M.σ _ a] a.1 = M.σ^[OriMap.nextStep M.σ S₁ (eEq a)] a.1; rw [hstep]
    exact hdiff_M₁ (((OriMap.iso_invariants eEq (fun _ => rfl) hσe).2.2.2.2.2.2 _ _).mp hsame_er)
  have hy₁' : M.α y₁ ∉ T := fun h => hy₁ (by simpa [M.α_inv] using hT (M.α y₁) h)
  have hy₂' : M.α y₂ ∉ T := fun h => hy₂ (by simpa [M.α_inv] using hT (M.α y₂) h)
  have hnl₁' : ¬ M.σ.SameCycle (M.α y₁) (M.α (M.α y₁)) := by rw [M.α_inv]; exact fun h => hnl₁ h.symm
  have hnl₂' : ¬ M.σ.SameCycle (M.α y₂) (M.α (M.α y₂)) := by rw [M.α_inv]; exact fun h => hnl₂ h.symm
  rcases le_total (cyc.symm (afterT' M T hT_cov y₁)).1 (cyc.symm (afterT' M T hT_cov (M.α y₁))).1 with h1 | h1 <;>
  rcases le_total (cyc.symm (afterT' M T hT_cov y₂)).1 (cyc.symm (afterT' M T hT_cov (M.α y₂))).1 with h2 | h2
  · simp only [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at h12 h21 h12'
    exact hmain y₁ y₂ hy₁ hy₂ hnl₁ hnl₂ h12 h21 h12'
  · simp only [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at h12 h21 h12'
    exact hmain y₁ (M.α y₂) hy₁ hy₂' hnl₁ hnl₂' h12 h21 (by simpa [M.α_inv] using h12')
  · simp only [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at h12 h21 h12'
    exact hmain (M.α y₁) y₂ hy₁' hy₂ hnl₁' hnl₂ h12 (by simpa [M.α_inv] using h21) (by simpa [M.α_inv] using h12')
  · simp only [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at h12 h21 h12'
    exact hmain (M.α y₁) (M.α y₂) hy₁' hy₂' hnl₁' hnl₂' h12 (by simpa [M.α_inv] using h21) (by simpa [M.α_inv] using h12')

private lemma nonAlt_shift' {N : ℕ} {α : Type*} (f : Fin N → α) (s : ℕ)
    (h : ∀ i j k l : Fin N, i.1 < j.1 → j.1 < k.1 → k.1 < l.1 → f i = f k → f j = f l → f i = f j) :
    ∀ i j k l : Fin N, i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
      f ⟨(i.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(k.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ →
      f ⟨(j.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(l.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ →
      f ⟨(i.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(j.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ := by
  intro i j k l hij hjk hkl hik hjl
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  set r := s % N; have hr : r < N := Nat.mod_lt s hN
  let sh : Fin N → Fin N := fun x => ⟨(x.1 + r) % N, Nat.mod_lt _ hN⟩
  have hsh : ∀ x : Fin N, (⟨(x.1 + s) % N, Nat.mod_lt _ hN⟩ : Fin N) = sh x := fun x =>
    Fin.ext (by dsimp [sh, r]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
  rw [hsh i, hsh k] at hik; rw [hsh j, hsh l] at hjl; rw [hsh i, hsh j]
  by_cases hl : l.1 + r < N
  · exact h (sh i) (sh j) (sh k) (sh l)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) hik hjl
  · by_cases hk : k.1 + r < N
    · have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
      have hsj : (sh j).1 = j.1 + r := Nat.mod_eq_of_lt (by omega)
      have hsk : (sh k).1 = k.1 + r := Nat.mod_eq_of_lt (by omega)
      have hsl : (sh l).1 = l.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact (h (sh l) (sh i) (sh j) (sh k) (by omega) (by omega) (by omega) hjl.symm hik).symm.trans hjl.symm
    · by_cases hj : j.1 + r < N
      · have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
        have hsj : (sh j).1 = j.1 + r := Nat.mod_eq_of_lt (by omega)
        have hsk : (sh k).1 = k.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsl : (sh l).1 = l.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hik.trans ((h (sh k) (sh l) (sh i) (sh j) (by omega) (by omega) (by omega) hik.symm hjl.symm).trans hjl.symm)
      · by_cases hi : i.1 + r < N
        · have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
          have hsj : (sh j).1 = j.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsk : (sh k).1 = k.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsl : (sh l).1 = l.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact ((h (sh j) (sh k) (sh l) (sh i) (by omega) (by omega) (by omega) hjl hik.symm).trans hik.symm).symm
        · have hsi : (sh i).1 = i.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsj : (sh j).1 = j.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsk : (sh k).1 = k.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsl : (sh l).1 = l.1 + r - N := by dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact h (sh i) (sh j) (sh k) (sh l) (by omega) (by omega) (by omega) hik hjl

private lemma exists_leaf_tree' (M : OriMap D) (hV : M.V = M.E + 1) : ∃ d : D, M.σ d = d := by
  classical
  by_contra hno; push Not at hno
  have : Fintype (Quot (permStep M.σ)) := Fintype.ofFinite _
  have hfib : ∀ q : Quot (permStep M.σ),
      2 ≤ (Finset.univ.filter fun x : D => Quot.mk (permStep M.σ) x = q).card := by
    intro q; induction q using Quot.ind with
    | _ x =>
      have hsub : ({x, M.σ x} : Finset D) ⊆
          Finset.univ.filter fun y : D => Quot.mk (permStep M.σ) y = Quot.mk (permStep M.σ) x := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, quot_permStep_eq_iff]
        rcases hy with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact (sameCycle_step M.σ x).symm
      have := Finset.card_le_card hsub; rw [Finset.card_pair (hno x).symm] at this; exact this
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : D => Quot.mk (permStep M.σ) x) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  have hge : 2 * Fintype.card (Quot (permStep M.σ)) ≤
      ∑ q : Quot (permStep M.σ), (Finset.univ.filter fun x : D => Quot.mk (permStep M.σ) x = q).card :=
    calc 2 * Fintype.card (Quot (permStep M.σ)) = ∑ _q : Quot (permStep M.σ), 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun q _ => hfib q)
  rw [← hsum, ← Nat.card_eq_fintype_card (α := Quot (permStep M.σ))] at hge
  have h2E := M.two_mul_E; change 2 * M.V ≤ Fintype.card D at hge; omega

/-- Non-alternation of vertices around the unique face cycle of a connected 1-face orientable tree. -/
private theorem tree_nonAlternating' :
    ∀ (e : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : OriMap D),
      M.E = e → (hconn : M.IsConnected) → M.F = 1 → M.V = M.E + 1 →
      ∀ (cyc : Fin (Fintype.card D) ≃ D),
        (∀ k : Fin (Fintype.card D),
          M.φ (cyc k) = cyc ⟨(k.1 + 1) % Fintype.card D, Nat.mod_lt _ (Fintype.card_pos_iff.mpr hconn.1)⟩) →
        ∀ i j k l : Fin (Fintype.card D), i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
          M.σ.SameCycle (cyc i) (cyc k) → M.σ.SameCycle (cyc j) (cyc l) →
          M.σ.SameCycle (cyc i) (cyc j) := by
  intro e; induction e with
  | zero => intro D _ _ M hE _ _ _ _ _ i; have := M.two_mul_E; omega
  | succ e ih =>
    intro D _ _ M hE hconn hF1 hV cyc hcyc
    have hN : Fintype.card D = 2 * (e + 1) := by have := M.two_mul_E; omega
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · intro i j k l _ _ _; omega
    · obtain ⟨d, hσd⟩ := exists_leaf_tree' M hV
      set d' := M.α d
      have hd_ne : d ≠ d' := (M.α_ne d).symm
      have hnl : ¬ M.σ.SameCycle d d' := fun h => by
        obtain ⟨n, hn⟩ := sameCycle_nat h
        have hfix : ∀ m, M.σ^[m] d = d := fun m => by
          induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
        rw [hfix] at hn; exact hd_ne hn
      have hσd'_ne : M.σ d' ≠ d' := fun hσd' => by
        have hiff : ∀ a b, Relation.EqvGen M.step a b → ((a = d ∨ a = d') ↔ (b = d ∨ b = d')) := by
          intro a b hab; induction hab with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel a b hst =>
            rcases hst with rfl | rfl
            · constructor
              · rintro (rfl | rfl); exact Or.inl hσd; exact Or.inr hσd'
              · rintro (h | h)
                · exact Or.inl (M.σ.injective (h.trans hσd.symm))
                · exact Or.inr (M.σ.injective (h.trans hσd'.symm))
            · constructor
              · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_inv d)
              · rintro (h | h)
                · exact Or.inr (M.α.injective (h.trans (M.α_inv d).symm))
                · exact Or.inl (M.α.injective h)
        have hsub : (Finset.univ : Finset D) ⊆ {d, d'} := fun x _ => by
          simpa using (hiff d x (hconn.2 d x)).mp (Or.inl rfl)
        have hle := Finset.card_le_card hsub; have h2le : ({d, d'} : Finset D).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ] at hle; omega
      have hspec := OriMap.contractEdge_nonloop_spec hconn hnl (by omega)
      let M' := M.contractEdge d
      have hE' : M'.E = e := by have h1 : M'.E + 1 = M.E := hspec.2.2.1; omega
      have hF' : M'.F = 1 := hspec.2.2.2.1.trans hF1
      have hV' : M'.V = M'.E + 1 := by have h1 : M'.V + 1 = M.V := hspec.2.1; omega
      have hcard' : Fintype.card (M.DelDart d) = Fintype.card D - 2 := by
        have := M.two_mul_E; have := M'.two_mul_E; omega
      have hσ'_iff : ∀ a b : M.DelDart d, M'.σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 := by
        intro a b; rw [hspec.2.2.2.2.2.1]
        have hnot_d : ∀ u : M.DelDart d, ¬ M.σ.SameCycle d u.1 := fun u hu => by
          obtain ⟨n, hn⟩ := sameCycle_nat hu
          have hfix : ∀ m, M.σ^[m] d = d := fun m => by
            induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
          rw [hfix] at hn; exact u.2.1 hn.symm
        simp [hnot_d a, hnot_d b]
      let t₀ : M.DelDart d := ⟨M.σ d', fun h => hd_ne (M.σ.injective (h.trans hσd.symm)).symm, hσd'_ne⟩
      have hφ_d' : M.φ d' = d := by change M.σ (M.α (M.α d)) = d; rw [M.α_inv, hσd]
      have hφ_d : M.φ d = t₀.1 := rfl
      obtain ⟨cyc', hcyc'0, hcyc'⟩ := singleCycle_equiv M'.φ hF' t₀
      have hφ'_step : ∀ u : M.DelDart d, M.φ u.1 ≠ d' → (M'.φ u).1 = M.φ u.1 := by
        intro u hu
        have hφ_eq : M'.φ = (M.dual.deleteEdge d).σ := OriMap.dual_φ (M.dual.deleteEdge d)
        rw [hφ_eq]; change M.dual.delSigmaFull d u.1 = M.φ u.1; unfold OriMap.delSigmaFull
        have hφ_symm_d : M.dual.σ.symm d = d' := M.φ.injective (by simpa [OriMap.dual] using hφ_d'.symm)
        set σ₁ := M.dual.σ * Equiv.swap d (M.dual.σ.symm d)
        have hσ₁_eq : σ₁ = M.φ * Equiv.swap d d' := by dsimp [σ₁]; rw [hφ_symm_d]; rfl
        have hσ₁_u : σ₁ u.1 = M.φ u.1 := by
          rw [hσ₁_eq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne u.2.1 u.2.2]
        have hu_ne_symm : u.1 ≠ σ₁.symm (M.dual.α d) := fun h => by
          have := congrArg σ₁ h; rw [hσ₁_u, Equiv.apply_symm_apply] at this; exact hu this
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hu_ne_d' : u.1 ≠ M.dual.α d := u.2.2
        rw [Equiv.swap_apply_of_ne_of_ne hu_ne_d' hu_ne_symm]; exact hσ₁_u
      obtain ⟨cyc₀, hcyc₀0, hcyc₀⟩ := singleCycle_equiv M.φ hF1 t₀.1
      have hposD : 0 < Fintype.card D := by omega
      have hcyc₀_last : cyc₀ ⟨Fintype.card D - 1, by omega⟩ = d := by
        apply M.φ.injective; rw [hcyc₀]
        have hmod : (Fintype.card D - 1 + 1) % Fintype.card D = 0 := by rw [Nat.sub_add_cancel hposD, Nat.mod_self]
        rw [show (⟨(Fintype.card D - 1 + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) = ⟨0, hposD⟩ from Fin.ext hmod,
          hcyc₀0, hφ_d]
      have hcyc₀_penult : cyc₀ ⟨Fintype.card D - 2, by omega⟩ = d' := by
        apply M.φ.injective; rw [hcyc₀, hφ_d']
        have hmod : (Fintype.card D - 2 + 1) % Fintype.card D = Fintype.card D - 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [show (⟨(Fintype.card D - 2 + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
          ⟨Fintype.card D - 1, by omega⟩ from Fin.ext hmod, hcyc₀_last]
      have hagree : ∀ (r : ℕ) (hr : r < Fintype.card (M.DelDart d)),
          (cyc' ⟨r, hr⟩).1 = cyc₀ ⟨r, by omega⟩ := by
        intro r; induction r with
        | zero => intro _; rw [hcyc'0, hcyc₀0]
        | succ r ihr =>
          intro hr
          have hr1 : r < Fintype.card (M.DelDart d) := by omega
          have hstep' := hcyc' ⟨r, hr1⟩
          rw [show (⟨(r + 1) % Fintype.card (M.DelDart d), Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card (M.DelDart d))) =
            ⟨r + 1, hr⟩ from Fin.ext (Nat.mod_eq_of_lt hr)] at hstep'
          have hne_d' : M.φ (cyc' ⟨r, hr1⟩).1 ≠ d' := by
            rw [ihr hr1, hcyc₀]
            rw [show (⟨(r + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
              ⟨r + 1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)), ← hcyc₀_penult]
            intro h; have := congrArg Fin.val (cyc₀.injective h); dsimp at this; omega
          have hstep0 := hcyc₀ ⟨r, by omega⟩
          rw [show (⟨(r + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
            ⟨r + 1, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))] at hstep0
          rw [← congrArg Subtype.val hstep', hφ'_step _ hne_d', ihr hr1, hstep0]
      have hna₀ : ∀ i j k l : Fin (Fintype.card D), i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
          Quot.mk (permStep M.σ) (cyc₀ i) = Quot.mk (permStep M.σ) (cyc₀ k) →
          Quot.mk (permStep M.σ) (cyc₀ j) = Quot.mk (permStep M.σ) (cyc₀ l) →
          Quot.mk (permStep M.σ) (cyc₀ i) = Quot.mk (permStep M.σ) (cyc₀ j) := by
        intro i j k l hij hjk hkl hik hjl
        rw [quot_permStep_eq_iff] at hik hjl ⊢
        have hl_ne_last : l.1 ≠ Fintype.card D - 1 := fun hlast => by
          rw [show l = ⟨Fintype.card D - 1, by omega⟩ from Fin.ext hlast, hcyc₀_last] at hjl
          obtain ⟨n, hn⟩ := sameCycle_nat hjl.symm
          have hfix : ∀ m, M.σ^[m] d = d := fun m => by
            induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
          rw [hfix] at hn
          have := congrArg Fin.val (cyc₀.injective (hn.symm.trans hcyc₀_last.symm)); dsimp at this; omega
        by_cases hl_lt : l.1 < Fintype.card D - 2
        · let i' : Fin (Fintype.card (M.DelDart d)) := ⟨i.1, by omega⟩
          let j' : Fin (Fintype.card (M.DelDart d)) := ⟨j.1, by omega⟩
          let k' : Fin (Fintype.card (M.DelDart d)) := ⟨k.1, by omega⟩
          let l' : Fin (Fintype.card (M.DelDart d)) := ⟨l.1, by omega⟩
          have hih := ih M' hE' hspec.1 hF' hV' cyc' hcyc' i' j' k' l' hij hjk hkl
            ((hσ'_iff _ _).mpr (by rw [hagree i.1 i'.2, hagree k.1 k'.2]; exact hik))
            ((hσ'_iff _ _).mpr (by rw [hagree j.1 j'.2, hagree l.1 l'.2]; exact hjl))
          have hres := (hσ'_iff _ _).mp hih
          rwa [hagree i.1 i'.2, hagree j.1 j'.2] at hres
        · have hl_eq : l = ⟨Fintype.card D - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hl_eq, hcyc₀_penult] at hjl
          have h0_l : M.σ.SameCycle (cyc₀ ⟨0, hposD⟩) d' := by
            rw [hcyc₀0]; exact (sameCycle_step M.σ d').symm
          have h0_j : M.σ.SameCycle (cyc₀ ⟨0, hposD⟩) (cyc₀ j) := h0_l.trans hjl.symm
          by_cases hi0 : i.1 = 0
          · rw [show i = ⟨0, hposD⟩ from Fin.ext hi0]; exact h0_j
          · let z' : Fin (Fintype.card (M.DelDart d)) := ⟨0, by omega⟩
            let i' : Fin (Fintype.card (M.DelDart d)) := ⟨i.1, by omega⟩
            let j' : Fin (Fintype.card (M.DelDart d)) := ⟨j.1, by omega⟩
            let k' : Fin (Fintype.card (M.DelDart d)) := ⟨k.1, by omega⟩
            have hih := ih M' hE' hspec.1 hF' hV' cyc' hcyc' z' i' j' k' (by dsimp [z', i']; omega) hij hjk
              ((hσ'_iff _ _).mpr (by rw [hagree 0 z'.2, hagree j.1 j'.2]; exact h0_j))
              ((hσ'_iff _ _).mpr (by rw [hagree i.1 i'.2, hagree k.1 k'.2]; exact hik))
            have hres := (hσ'_iff _ _).mp hih
            rw [hagree 0 z'.2, hagree i.1 i'.2] at hres
            exact hres.symm.trans h0_j
      set s := (cyc₀.symm (cyc ⟨0, hposD⟩)).1
      have hcyc_shift : ∀ r : Fin (Fintype.card D),
          cyc r = cyc₀ ⟨(r.1 + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ := by
        intro r
        suffices h_ind : ∀ m (hm : m < Fintype.card D),
            cyc ⟨m, hm⟩ = cyc₀ ⟨(m + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ from h_ind r.1 r.2
        intro m; induction m with
        | zero =>
          intro _
          have hmod : (0 + s) % Fintype.card D = s := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (cyc₀.symm _).2]
          have heq : (⟨(0 + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
              cyc₀.symm (cyc ⟨0, hposD⟩) := Fin.ext hmod
          rw [heq, Equiv.apply_symm_apply]
        | succ m ihm =>
          intro hm
          have h1 := hcyc ⟨m, by omega⟩
          rw [show (⟨(m + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
            ⟨m + 1, hm⟩ from Fin.ext (Nat.mod_eq_of_lt hm)] at h1
          rw [← h1, ihm (by omega), hcyc₀]
          congr 1; apply Fin.ext
          show ((m + s) % Fintype.card D + 1) % Fintype.card D = (m + 1 + s) % Fintype.card D
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      intro i j k l hij hjk hkl hik hjl
      rw [← quot_permStep_eq_iff] at hik hjl ⊢
      rw [hcyc_shift i, hcyc_shift k] at hik
      rw [hcyc_shift j, hcyc_shift l] at hjl
      rw [hcyc_shift i, hcyc_shift j]
      exact nonAlt_shift' (fun x => Quot.mk (permStep M.σ) (cyc₀ x)) s hna₀ i j k l hij hjk hkl hik hjl

private def consecPairs' : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecPairs' (b :: rest)

private lemma consecPairs'_spec {L : List ℕ} (hsorted : L.Pairwise (· < ·)) :
    ∀ e ∈ consecPairs' L, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 < e.2 ∧ ∀ x ∈ L, ¬ (e.1 < x ∧ x < e.2) := by
  induction L with
  | nil => simp [consecPairs']
  | cons a rest ih =>
    cases rest with
    | nil => simp [consecPairs']
    | cons b tail =>
      simp only [List.pairwise_cons] at hsorted
      intro e he; simp only [consecPairs', List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨by simp, by simp, hsorted.1 b (by simp), fun x hx ⟨h1, h2⟩ => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hxtail
        · omega
        · omega
        · have := hsorted.2.1 x hxtail; omega
      · obtain ⟨h1, h2, hlt, hno⟩ := ih (List.pairwise_cons.mpr hsorted.2) e he'
        refine ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, hlt, fun x hx ⟨hx1, hx2⟩ => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxrest
        · have := hsorted.1 e.1 h1; omega
        · exact hno x hxrest ⟨hx1, hx2⟩

open Classical in
/-- Packaged 2-page book decomposition of a planar `OriMap` with a simple outer face `d : Fin L → D`
(`L ≥ 2`): `N = 2 * O.V - 2` slots, `v_1, …, v_{L-1}` at `0, …, L - 2`, `v_0` at `N - 1`,
non-crossing `Elo` with `L - 2 ≤ a < b < N` covering every non-outer non-loop edge, and
non-crossing `Eup` connecting consecutive slots of each vertex. -/
private structure DiskBookData (O : OriMap D) (L : ℕ) (hL : 2 ≤ L) (d : Fin L → D) where
  N : ℕ
  hN_ge : L ≤ N
  vOf : Fin N → Quot (permStep O.σ)
  hvOf_surj : Function.Surjective vOf
  hvOf_bdry : ∀ k : Fin (L - 1), vOf ⟨k.1, by omega⟩ = Quot.mk (permStep O.σ) (d ⟨k.1 + 1, by omega⟩)
  hvOf_zero : vOf ⟨N - 1, by omega⟩ = Quot.mk (permStep O.σ) (d ⟨0, by omega⟩)
  Elo : List (ℕ × ℕ)
  Eup : List (ℕ × ℕ)
  hNC_lo : IsNonCrossing N Elo
  hNC_up : IsNonCrossing N Eup
  hElo_ge : ∀ e ∈ Elo, L - 2 ≤ e.1
  hEup_same : ∀ e ∈ Eup, ∃ ha : e.1 < N, ∃ hb : e.2 < N, vOf ⟨e.1, ha⟩ = vOf ⟨e.2, hb⟩
  hEup_conn : ∀ v : Quot (permStep O.σ),
    let L_v := (List.range N).filter fun k => decide (∃ hk : k < N, vOf ⟨k, hk⟩ = v)
    L_v ≠ [] ∧ ∀ e ∈ consecPairs' L_v, e ∈ Eup
  hEdge_cov : ∀ x : D, ¬ O.σ.SameCycle x (O.α x) →
    (∃ m : Fin L, (O.σ.SameCycle x (d m) ∧ O.σ.SameCycle (O.α x) (d ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∨
                  (O.σ.SameCycle (O.α x) (d m) ∧ O.σ.SameCycle x (d ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))) ∨
    (∃ e ∈ Elo, ∃ ha : e.1 < N, ∃ hb : e.2 < N,
      (vOf ⟨e.1, ha⟩ = Quot.mk (permStep O.σ) x ∧ vOf ⟨e.2, hb⟩ = Quot.mk (permStep O.σ) (O.α x)) ∨
      (vOf ⟨e.1, ha⟩ = Quot.mk (permStep O.σ) (O.α x) ∧ vOf ⟨e.2, hb⟩ = Quot.mk (permStep O.σ) x))

/-- Construct `DiskBookData` for any connected planar `OriMap O` with simple outer face
`d : Fin L → D` (`2 ≤ L`). -/
private theorem buildDiskBookData (O : OriMap D) (hconn : O.IsConnected)
    (hχ : O.eulerChar = 2) {L : ℕ} (hL : 2 ≤ L) (d : Fin L → D)
    (hd_step : ∀ i : Fin L, O.φ (d i) = d ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
    (hd_vdist : ∀ i j : Fin L, O.σ.SameCycle (d i) (d j) → i = j)
    (hd_nobridge : ∀ i j : Fin L, O.α (d i) ≠ d j) :
    Nonempty (DiskBookData O L hL d) := by
  classical
  have hd_inj : Function.Injective d := fun i j h => hd_vdist i j (h ▸ Equiv.Perm.SameCycle.refl _ _)
  -- Step 1: Delete edge `dLast := d ⟨L - 1, by omega⟩` from `O` to get `O'`.
  let dLast : D := d ⟨L - 1, by omega⟩
  have hnb_last : ¬ O.φ.SameCycle dLast (O.α dLast) := by
    intro hsc
    obtain ⟨m, hm⟩ := sameCycle_nat hsc
    have hiter : ∀ k, O.φ^[k] dLast = d ⟨(L - 1 + k) % L, Nat.mod_lt _ (by omega)⟩ := fun k => by
      induction k with
      | zero => simp [dLast, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hd_step]
        congr 1; apply Fin.ext
        show ((L - 1 + k) % L + 1) % L = (L - 1 + (k + 1)) % L
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hiter] at hm
    exact hd_nobridge ⟨L - 1, by omega⟩ ⟨(L - 1 + m) % L, Nat.mod_lt _ (by omega)⟩ hm.symm
  have hV_ge_L : L ≤ O.V := by
    have hinj : Function.Injective (fun i : Fin L => Quot.mk (permStep O.σ) (d i)) := fun i j h =>
      hd_vdist i j (quot_permStep_eq_iff.mp h)
    have := Nat.card_le_card_of_injective _ hinj
    simpa [OriMap.V, numCycles, Nat.card_fin] using this
  have hcard_gt2 : 2 < Fintype.card D := by
    have h1 : Fintype.card D ≥ 2 * L := by
      have hsub : (Finset.univ.image d ∪ Finset.univ.image (fun i => O.α (d i))).card ≤ Fintype.card D :=
        Finset.card_le_univ _
      have hdisj : Disjoint (Finset.univ.image d) (Finset.univ.image (fun i => O.α (d i))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨j, _, rfl⟩ := hx1; obtain ⟨i, _, hi⟩ := hx2
        exact hd_nobridge i j hi
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hd_inj,
        Finset.card_image_of_injective _ (fun i j h => hd_inj (O.α.injective h)),
        Finset.card_univ, Fintype.card_fin] at hsub
      omega
    omega
  have hdel := OriMap.deleteEdge_nonbridge_spec hconn hnb_last hcard_gt2
  let O' := O.deleteEdge dLast
  have hO'_conn : O'.IsConnected := hdel.1
  have hO'_V : O'.V = O.V := hdel.2.1
  have hO'_χ : O'.eulerChar = 2 := hdel.2.2.2.2.1.trans hχ
  have hO'_σ_iff : ∀ a b : O.DelDart dLast, O'.σ.SameCycle a b ↔ O.σ.SameCycle a.1 b.1 :=
    hdel.2.2.2.2.2.1
  -- Surviving boundary darts `d' i` (`i < L - 1`) and their partners `αd' i`.
  have hd_surv : ∀ i : Fin (L - 1), d ⟨i.1, by omega⟩ ≠ dLast ∧ d ⟨i.1, by omega⟩ ≠ O.α dLast := fun i =>
    ⟨fun h => by have := congrArg Fin.val (hd_inj h); dsimp at this; omega,
     fun h => (hd_nobridge ⟨L - 1, by omega⟩ ⟨i.1, by omega⟩) h.symm⟩
  have hαd_surv : ∀ i : Fin (L - 1), O.α (d ⟨i.1, by omega⟩) ≠ dLast ∧ O.α (d ⟨i.1, by omega⟩) ≠ O.α dLast := fun i =>
    ⟨hd_nobridge ⟨i.1, by omega⟩ ⟨L - 1, by omega⟩,
     fun h => by have := congrArg Fin.val (hd_inj (O.α.injective h)); dsimp at this; omega⟩
  let d' : Fin (L - 1) → O.DelDart dLast := fun i => ⟨d ⟨i.1, by omega⟩, hd_surv i⟩
  have hα_d' : ∀ i : Fin (L - 1), (O'.α (d' i)).1 = O.α (d ⟨i.1, by omega⟩) := fun i =>
    O.delAlphaFull_other dLast _ (hd_surv i).1 (hd_surv i).2
  -- Step 2: Check `O'.σ (O'.α (d' i)) = d' (i + 1)` for `i + 1 < L - 1`!
  have hO'_φ_step : ∀ (i : ℕ) (hi : i + 1 < L - 1),
      O'.σ (O'.α (d' ⟨i, by omega⟩)) = d' ⟨i + 1, hi⟩ := by
    intro i hi
    apply Subtype.ext
    have hO_step : O.σ (O.α (d ⟨i, by omega⟩)) = d ⟨i + 1, by omega⟩ := by
      have h := hd_step ⟨i, by omega⟩
      have hmod : (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod] at h; exact h
    -- Evaluate `O.delSigmaFull dLast (O.α (d i))`:
    change O.delSigmaFull dLast (O'.α (d' ⟨i, by omega⟩)).1 = d ⟨i + 1, by omega⟩
    rw [hα_d']
    set x := O.α (d ⟨i, by omega⟩)
    have hx1 : x ≠ dLast := (hαd_surv ⟨i, by omega⟩).1
    have hx2 : x ≠ O.α dLast := (hαd_surv ⟨i, by omega⟩).2
    have hx3 : x ≠ O.σ.symm dLast := fun h => by
      have := congrArg O.σ h; rw [hO_step, Equiv.apply_symm_apply] at this
      have := congrArg Fin.val (hd_inj this); dsimp at this; omega
    unfold OriMap.delSigmaFull
    set σ₁ := O.σ * Equiv.swap dLast (O.σ.symm dLast)
    have hσ₁_x : σ₁ x = d ⟨i + 1, by omega⟩ := by
      simp only [σ₁, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx3]
      exact hO_step
    have hx4 : x ≠ σ₁.symm (O.α dLast) := fun h => by
      have := congrArg σ₁ h; rw [hσ₁_x, Equiv.apply_symm_apply] at this
      exact (hd_nobridge ⟨L - 1, by omega⟩ ⟨i + 1, by omega⟩) this.symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx2 hx4]
    exact hσ₁_x
  -- Step 3: Build path `P := {d' i, O'.α (d' i) | i < L - 1}` and verify `|P| + 2 * #(comps P) = 2 * O'.V`.
  let P : Finset (O.DelDart dLast) :=
    Finset.univ.image d' ∪ Finset.univ.image (fun i => O'.α (d' i))
  have hP_α : ∀ x ∈ P, O'.α x ∈ P := by
    intro x hx; simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (O'.α_inv (d' i)).symm⟩
  -- Prove `P.card + 2 * Nat.card (Quot (vRelOfSet O' P)) = 2 * O'.V` by induction on `m ≤ L - 1`!
  have hP_inv : P.card + 2 * Nat.card (Quot (vRelOfSet O' P)) = 2 * O'.V := by
    let Pm : ℕ → Finset (O.DelDart dLast) := fun m =>
      (Finset.univ.filter fun i : Fin (L - 1) => i.1 < m).image d' ∪
      (Finset.univ.filter fun i : Fin (L - 1) => i.1 < m).image (fun i => O'.α (d' i))
    have hPm_eq' : Pm (L - 1) = P := by ext x; simp [Pm, P]
    -- Map every `O'.σ`-vertex to its `O.σ`-vertex (`vProj`)
    have hv_αd' : ∀ i : Fin (L - 1), O.σ.SameCycle (O'.α (d' i)).1 (d ⟨i.1 + 1, by omega⟩) := fun i => by
      rw [hα_d']
      have h := hd_step ⟨i.1, by omega⟩
      have hmod : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod] at h
      exact h ▸ sameCycle_step O.σ (O.α (d ⟨i.1, by omega⟩))
    have hspec_m : ∀ (m : ℕ) (hmL : m ≤ L - 1),
        (Pm m).card + 2 * Nat.card (Quot (vRelOfSet O' (Pm m))) = 2 * O'.V ∧
        ∀ u v : Quot (permStep O'.σ), Relation.EqvGen (vRelOfSet O' (Pm m)) u v →
          u = v ∨
          ((∃ i : Fin (m + 1), ∀ a : O.DelDart dLast, Quot.mk (permStep O'.σ) a = u →
              O.σ.SameCycle a.1 (d ⟨i.1, by omega⟩)) ∧
           (∃ j : Fin (m + 1), ∀ b : O.DelDart dLast, Quot.mk (permStep O'.σ) b = v →
              O.σ.SameCycle b.1 (d ⟨j.1, by omega⟩))) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hPm0 : Pm 0 = ∅ := by ext x; simp [Pm]
        rw [hPm0, Finset.card_empty, Nat.zero_add]
        have hrel0 : ∀ u v, ¬ vRelOfSet O' ∅ u v := fun _ _ ⟨_, h, _⟩ => Finset.notMem_empty _ h
        have hEq0 : ∀ u v, Relation.EqvGen (vRelOfSet O' ∅) u v → u = v := by
          intro u v h; induction h with
          | refl _ => rfl
          | rel _ _ h => exact absurd h (hrel0 _ _)
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        have hcard0 : Nat.card (Quot (vRelOfSet O' ∅)) = O'.V := by
          unfold OriMap.V numCycles
          refine (Nat.card_congr (Equiv.ofBijective (Quot.mk (vRelOfSet O' ∅)) ⟨?_, ?_⟩)).symm
          · intro a b hab; exact hEq0 a b (Quot.eq.mp hab)
          · intro q; induction q using Quot.ind with | _ a => exact ⟨a, rfl⟩
        exact ⟨by omega, fun u v h => Or.inl (hEq0 u v h)⟩
      | succ m ih =>
        intro hm
        obtain ⟨hcard_m, hcomp_m⟩ := ih (by omega)
        let dm : O.DelDart dLast := d' ⟨m, by omega⟩
        have hPm_succ : Pm (m + 1) = insert dm (insert (O'.α dm) (Pm m)) := by
          ext x
          simp only [Pm, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert]
          constructor
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · by_cases him : i.1 = m
              · left; exact congrArg d' (Fin.ext him)
              · right; right; left; exact ⟨i, by omega, rfl⟩
            · by_cases him : i.1 = m
              · right; left; exact congrArg (fun j => O'.α (d' j)) (Fin.ext him)
              · right; right; right; exact ⟨i, by omega, rfl⟩
          · rintro (rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · left; exact ⟨⟨m, by omega⟩, by show m < m + 1; omega, rfl⟩
            · right; exact ⟨⟨m, by omega⟩, by show m < m + 1; omega, rfl⟩
            · left; exact ⟨i, by omega, rfl⟩
            · right; exact ⟨i, by omega, rfl⟩
        have hdiff_m : ¬ Relation.EqvGen (vRelOfSet O' (Pm m))
            (Quot.mk (permStep O'.σ) dm) (Quot.mk (permStep O'.σ) (O'.α dm)) := by
          intro h
          rcases hcomp_m _ _ h with heq | ⟨_, ⟨j, hj⟩⟩
          · have hsc := (hO'_σ_iff dm (O'.α dm)).mp (quot_permStep_eq_iff.mp heq)
            have hsc2 := hsc.trans (hv_αd' ⟨m, by omega⟩)
            have := congrArg Fin.val (hd_vdist ⟨m, by omega⟩ ⟨m + 1, by omega⟩ hsc2)
            dsimp at this; omega
          · have hsc1 := hj (O'.α dm) rfl
            have hsc2 := (hv_αd' ⟨m, by omega⟩).symm.trans hsc1
            have := congrArg Fin.val (hd_vdist ⟨m + 1, by omega⟩ ⟨j.1, by omega⟩ hsc2)
            dsimp at this; omega
        have hdm_not : dm ∉ Pm m := fun h => hdiff_m (Relation.EqvGen.rel _ _ ⟨dm, h, rfl, rfl⟩)
        have hαdm_not : O'.α dm ∉ Pm m := fun h => by
          have : O'.α (O'.α dm) = dm := O'.α_inv dm
          exact hdiff_m (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨O'.α dm, h, rfl, by rw [this]⟩))
        have hcard_succ : (Pm (m + 1)).card = (Pm m).card + 2 := by
          rw [hPm_succ, Finset.card_insert_of_notMem (by simp [(O'.α_ne dm).symm, hdm_not]),
            Finset.card_insert_of_notMem hαdm_not]
        have hq_succ := card_quot_vRel_insert O' (Pm m) hdiff_m
        rw [← hPm_succ] at hq_succ
        refine ⟨by omega, fun u v hp => ?_⟩
        induction hp with
        | refl _ => exact Or.inl rfl
        | symm _ _ _ ihp =>
          rcases ihp with rfl | ⟨h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, h1⟩
        | trans a b c _ _ ih1 ih2 =>
          rcases ih1 with rfl | ⟨ha, _⟩ <;> rcases ih2 with rfl | ⟨_, hc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨by assumption, hc⟩
          · exact Or.inr ⟨ha, by assumption⟩
          · exact Or.inr ⟨ha, hc⟩
        | rel a b hab =>
          rcases hab with ⟨e, he, rfl, rfl⟩
          rw [hPm_succ, Finset.mem_insert, Finset.mem_insert] at he
          rcases he with rfl | rfl | hePm
          · refine Or.inr ⟨⟨⟨m, by omega⟩, fun z hz => (hO'_σ_iff z dm).mp (quot_permStep_eq_iff.mp hz)⟩,
              ⟨⟨m + 1, by omega⟩, fun z hz =>
                ((hO'_σ_iff z (O'.α dm)).mp (quot_permStep_eq_iff.mp hz)).trans (hv_αd' ⟨m, by omega⟩)⟩⟩
          · rw [O'.α_inv]
            refine Or.inr ⟨⟨⟨m + 1, by omega⟩, fun z hz =>
                ((hO'_σ_iff z (O'.α dm)).mp (quot_permStep_eq_iff.mp hz)).trans (hv_αd' ⟨m, by omega⟩)⟩,
              ⟨⟨m, by omega⟩, fun z hz => (hO'_σ_iff z dm).mp (quot_permStep_eq_iff.mp hz)⟩⟩
          · rcases hcomp_m _ _ (Relation.EqvGen.rel _ _ ⟨e, hePm, rfl, rfl⟩) with heq | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
            · exact Or.inl heq
            · exact Or.inr ⟨⟨⟨i.1, by omega⟩, hi⟩, ⟨⟨j.1, by omega⟩, hj⟩⟩
    rw [← hPm_eq']; exact (hspec_m (L - 1) le_rfl).1
  -- Step 4: Extend `P` to a spanning tree `T ⊇ P` of `O'`, get `MT.F = 1`, and build shifted cycle `cyc_s`!
  obtain ⟨T, hT, hPT, hMT_conn, hMT_V, hMT_E, hT_card, hT_cov⟩ :=
    exists_spanningTree_containing O' hO'_conn (by omega) P hP_α hP_inv
  let MT := O'.restrictSub T hT
  have hMT_V' : MT.V = O'.V := hMT_V
  have hMT_E' : MT.E + 1 = O'.V := hMT_E
  have hT_card2 : 2 ≤ T.card := by omega
  have hMT_sup := restrictSub_sup_planar O' hO'_χ hT hMT_conn hT_card2 hT_cov T hT (Finset.Subset.refl T)
  have hMT_χ : MT.eulerChar = 2 := hMT_sup.2.2.1
  have hMT_F : MT.F = 1 := by unfold OriMap.eulerChar at hMT_χ; omega
  have hd'0_T : d' ⟨0, by omega⟩ ∈ T := hPT (by simp [P])
  obtain ⟨cyc0, hcyc0_0, hcyc0_step⟩ := singleCycle_equiv MT.φ hMT_F ⟨d' ⟨0, by omega⟩, hd'0_T⟩
  have hcard_T : Fintype.card {x : O.DelDart dLast // x ∈ T} = T.card := Fintype.card_coe T
  let N := T.card
  have hN_pos : 0 < N := by omega
  have hN_ge : L ≤ N := by omega
  let cyc : Fin N ≃ {x : O.DelDart dLast // x ∈ T} := (finCongr hcard_T.symm).trans cyc0
  have hcyc_0 : cyc ⟨0, hN_pos⟩ = ⟨d' ⟨0, by omega⟩, hd'0_T⟩ := hcyc0_0
  have hcyc_step : ∀ k : Fin N,
      MT.φ (cyc k) = cyc ⟨(k.1 + 1) % N, Nat.mod_lt _ hN_pos⟩ := fun k => by
    have h := hcyc0_step (finCongr hcard_T.symm k)
    simpa [cyc, N, hcard_T] using h
  -- Prove `cyc i = d' i` for all `i < L - 1`!
  have hcyc_bdry : ∀ (i : ℕ) (hi : i < L - 1), cyc ⟨i, by omega⟩ = ⟨d' ⟨i, hi⟩, hPT (by simp [P])⟩ := by
    intro i; induction i with
    | zero => intro _; exact hcyc_0
    | succ i ih =>
      intro hi
      have hst := hcyc_step ⟨i, by omega⟩
      have hmod : (⟨(i + 1) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = ⟨i + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod, ih (by omega)] at hst
      rw [← hst]; apply Subtype.ext
      -- `MT.φ ⟨d' i, _⟩ = MT.σ (O'.α (d' i))` and `O'.σ (O'.α (d' i)) = d' (i + 1) ∈ T`!
      have hα_T : O'.α (d' ⟨i, by omega⟩) ∈ T := hT _ (hPT (by simp [P]))
      have hnext1 : OriMap.nextStep O'.σ T ⟨O'.α (d' ⟨i, by omega⟩), hα_T⟩ = 1 :=
        OriMap.nextStep_eq_of_spec O'.σ T _ (by omega)
          (by simpa [hO'_φ_step i hi] using hPT (show d' ⟨i + 1, hi⟩ ∈ P by simp [P]))
          (fun j hj1 hj2 => by omega)
      change O'.σ^[OriMap.nextStep O'.σ T ⟨O'.α (d' ⟨i, by omega⟩), hα_T⟩] (O'.α (d' ⟨i, by omega⟩)) = d' ⟨i + 1, hi⟩
      rw [hnext1, Function.iterate_one]; exact hO'_φ_step i hi
  -- Shifted cycle `cyc_s k := cyc ((k + 1) % N)`!
  let shiftEquiv : Fin N ≃ Fin N :=
    { toFun := fun k => ⟨(k.1 + 1) % N, Nat.mod_lt _ hN_pos⟩
      invFun := fun k => ⟨(k.1 + N - 1) % N, Nat.mod_lt _ hN_pos⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        by_cases hlast : k.1 + 1 < N
        · rw [Nat.mod_eq_of_lt hlast, show k.1 + 1 + N - 1 = k.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        · have hk : k.1 = N - 1 := by omega
          rw [show k.1 + 1 = N by omega, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : N - 1 < N), hk])
      right_inv := fun k => Fin.ext (by
        dsimp only
        by_cases h0 : k.1 = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
            Nat.sub_add_cancel hN_pos, Nat.mod_self]
        · rw [show k.1 + N - 1 = (k.1 - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.1 - 1 < N), Nat.sub_add_cancel (by omega),
            Nat.mod_eq_of_lt k.2]) }
  let cyc_s : Fin N ≃ {x : O.DelDart dLast // x ∈ T} := shiftEquiv.trans cyc
  have hcyc_s_step : ∀ k : Fin N,
      MT.φ (cyc_s k) = cyc_s ⟨(k.1 + 1) % N, Nat.mod_lt _ hN_pos⟩ := fun k => by
    change MT.φ (cyc (shiftEquiv k)) = cyc (shiftEquiv ⟨(k.1 + 1) % N, _⟩)
    rw [hcyc_step]; rfl
  -- Vertex projection `vOf : Fin N → Quot (permStep O.σ)`!
  let vOf : Fin N → Quot (permStep O.σ) := fun k => Quot.mk (permStep O.σ) (cyc_s k).1.1
  have hvOf_surj : Function.Surjective vOf := fun q => by
    induction q using Quot.ind with
    | _ x =>
      -- Every `O.σ`-cycle has a representative in `O.DelDart dLast` (since `O'.V = O.V`!)
      have hex_del : ∃ y : O.DelDart dLast, O.σ.SameCycle x y.1 := by
        by_cases hx : x ≠ dLast ∧ x ≠ O.α dLast
        · exact ⟨⟨x, hx⟩, Equiv.Perm.SameCycle.refl _ _⟩
        · have hx' : x = dLast ∨ x = O.α dLast := by tauto
          rcases hx' with rfl | rfl
          · refine ⟨O'.α (d' ⟨L - 2, by omega⟩), ?_⟩
            have h := hd_step ⟨L - 2, by omega⟩
            have hmod : (⟨(L - 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
              Fin.ext (by dsimp only; rw [show L - 2 + 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)])
            rw [hmod] at h; rw [hα_d']
            change O.σ (O.α (d ⟨L - 2, by omega⟩)) = dLast at h
            rw [← h]; exact (sameCycle_step O.σ _).symm
          · refine ⟨d' ⟨0, by omega⟩, ?_⟩
            have h := hd_step ⟨L - 1, by omega⟩
            have hmod : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
            rw [hmod] at h
            change O.σ (O.α dLast) = (d' ⟨0, by omega⟩).1 at h
            rw [← h]; exact sameCycle_step O.σ (O.α dLast)
      obtain ⟨y, hxy⟩ := hex_del
      obtain ⟨t, htT, hyt⟩ := hT_cov y
      refine ⟨cyc_s.symm ⟨t, htT⟩, ?_⟩
      dsimp only [vOf]; rw [Equiv.apply_symm_apply, quot_permStep_eq_iff]
      exact (((hO'_σ_iff y t).mp hyt).symm.trans hxy.symm)
  have hvOf_bdry : ∀ k : Fin (L - 1),
      vOf ⟨k.1, by omega⟩ = Quot.mk (permStep O.σ) (d ⟨k.1 + 1, by omega⟩) := by
    intro k
    by_cases hk : k.1 < L - 2
    · have h1 : cyc_s ⟨k.1, by omega⟩ = cyc ⟨k.1 + 1, by omega⟩ := by
        change cyc ⟨(k.1 + 1) % N, _⟩ = _; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp only [vOf]; rw [h1, hcyc_bdry (k.1 + 1) (by omega)]
    · have hkeq : k.1 = L - 2 := by omega
      have h1 : cyc_s ⟨k.1, by omega⟩ = MT.φ (cyc ⟨L - 2, by omega⟩) := by
        rw [hcyc_step]
        change cyc ⟨(k.1 + 1) % N, _⟩ = cyc ⟨(L - 2 + 1) % N, _⟩
        congr 1; exact Fin.ext (by rw [hkeq])
      dsimp only [vOf]; rw [h1, hcyc_bdry (L - 2) (by omega), quot_permStep_eq_iff]
      have hsc_MT : MT.σ.SameCycle (MT.φ ⟨d' ⟨L - 2, by omega⟩, hPT (by simp [P])⟩)
          (MT.α ⟨d' ⟨L - 2, by omega⟩, hPT (by simp [P])⟩) :=
        (sameCycle_step MT.σ _).symm
      have hsc_O' := (OriMap.restrictPerm_sameCycle_iff O'.σ T _ _).mp hsc_MT
      have hsc_O := (hO'_σ_iff _ _).mp hsc_O'
      have hα_end : O.σ.SameCycle (O'.α (d' ⟨L - 2, by omega⟩)).1 (d ⟨k.1 + 1, by omega⟩) := by
        rw [hα_d']
        have h := hd_step ⟨L - 2, by omega⟩
        have hmod : (⟨(L - 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨k.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hmod] at h; exact h ▸ sameCycle_step O.σ _
      exact hsc_O.trans hα_end
  have hvOf_zero : vOf ⟨N - 1, by omega⟩ = Quot.mk (permStep O.σ) (d ⟨0, by omega⟩) := by
    have h1 : cyc_s ⟨N - 1, by omega⟩ = cyc ⟨0, hN_pos⟩ := by
      change cyc ⟨(N - 1 + 1) % N, _⟩ = _
      congr 1; exact Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hN_pos, Nat.mod_self])
    dsimp only [vOf]; rw [h1, hcyc_0]
  -- Step 5: Every non-`T` dart `y ∈ O' \ T` has `L - 2 ≤ (cyc_s.symm (afterT' O' T hT_cov y)).1`!
  have hafterT_ge : ∀ y : O.DelDart dLast, y ∉ T → L - 2 ≤ (cyc_s.symm (afterT' O' T hT_cov y)).1 := by
    intro y hy
    by_contra hlt
    push Not at hlt
    set p := cyc_s.symm (afterT' O' T hT_cov y)
    have hp_lt : p.1 < L - 2 := hlt
    have hafter_eq : afterT' O' T hT_cov y = ⟨d' ⟨p.1 + 1, by omega⟩, hPT (by simp [P])⟩ := by
      have h1 : afterT' O' T hT_cov y = cyc_s p := (Equiv.apply_symm_apply cyc_s _).symm
      rw [h1]
      have h2 : cyc_s p = cyc ⟨p.1 + 1, by omega⟩ := by
        change cyc ⟨(p.1 + 1) % N, _⟩ = _; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h2, hcyc_bdry (p.1 + 1) (by omega)]
    have ⟨hσ_bef, hstep_bef⟩ := restrictSub_σ_beforeT' O' T hT hT_cov hy
    -- Also `MT.σ ⟨O'.α (d' p), _⟩ = ⟨d' (p + 1), _⟩`!
    let prevT : {x : O.DelDart dLast // x ∈ T} := ⟨O'.α (d' ⟨p.1, by omega⟩), hT _ (hPT (by simp [P]))⟩
    have hnext_prev : OriMap.nextStep O'.σ T prevT = 1 :=
      OriMap.nextStep_eq_of_spec O'.σ T prevT (by omega)
        (by simpa [prevT, hO'_φ_step p.1 (by omega)] using hPT (show d' ⟨p.1 + 1, by omega⟩ ∈ P by simp [P]))
        (fun j hj1 hj2 => by omega)
    have hσ_prev : MT.σ prevT = afterT' O' T hT_cov y := by
      rw [hafter_eq]; apply Subtype.ext
      change O'.σ^[OriMap.nextStep O'.σ T prevT] prevT.1 = d' ⟨p.1 + 1, by omega⟩
      rw [hnext_prev, Function.iterate_one]; exact hO'_φ_step p.1 (by omega)
    have hbef_eq : beforeT' O' T hT_cov y = prevT := MT.σ.injective (hσ_bef.trans hσ_prev.symm)
    rw [hbef_eq, hnext_prev] at hstep_bef
    have h1 := beforeTStep'_pos O' T hT_cov y
    have h2 := afterTStep'_pos O' T hT_cov y
    omega
  -- Step 6: Build `Elo` = tree steps `(k, k + 1)` for `L - 2 ≤ k < N - 1`, PLUS exterior chords!
  let treeSteps : List (ℕ × ℕ) :=
    (List.range (N - 1)).filterMap fun k => if L - 2 ≤ k then some (k, k + 1) else none
  let extChords : List (ℕ × ℕ) :=
    (Finset.univ.val.toList).filterMap fun y : O.DelDart dLast =>
      if h : y ∉ T ∧ ¬ O'.σ.SameCycle y (O'.α y) then
        let c1 := (cyc_s.symm (afterT' O' T hT_cov y)).1
        let c2 := (cyc_s.symm (afterT' O' T hT_cov (O'.α y))).1
        if c1 < c2 then some (c1, c2) else none
      else none
  let Elo := treeSteps ++ extChords
  have hElo_mem_tree : ∀ e ∈ treeSteps, L - 2 ≤ e.1 ∧ e.2 = e.1 + 1 ∧ e.2 < N := by
    intro e he; simp only [treeSteps, List.mem_filterMap, List.mem_range] at he
    obtain ⟨k, hk, hEq⟩ := he; split_ifs at hEq with hge
    cases hEq; exact ⟨hge, rfl, by omega⟩
  have hElo_mem_ext : ∀ e ∈ extChords,
      ∃ y : O.DelDart dLast, y ∉ T ∧ ¬ O'.σ.SameCycle y (O'.α y) ∧
        e.1 = (cyc_s.symm (afterT' O' T hT_cov y)).1 ∧
        e.2 = (cyc_s.symm (afterT' O' T hT_cov (O'.α y))).1 ∧ e.1 < e.2 ∧ e.2 < N := by
    intro e he; simp only [extChords, List.mem_filterMap] at he
    obtain ⟨y, _, hEq⟩ := he; split_ifs at hEq with h1 h2
    cases hEq; exact ⟨y, h1.1, h1.2, rfl, rfl, h2, (cyc_s.symm _).2⟩
  have hElo_ge : ∀ e ∈ Elo, L - 2 ≤ e.1 := by
    intro e he; simp only [Elo, List.mem_append] at he
    rcases he with ht | hx
    · exact (hElo_mem_tree e ht).1
    · obtain ⟨y, hy, _, h1, _, _, _⟩ := hElo_mem_ext e hx
      rw [h1]; exact hafterT_ge y hy
  have hNC_lo : IsNonCrossing N Elo := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ ⟨h1, h2, h3⟩ => ?_⟩
    · simp only [Elo, List.mem_append] at he
      rcases he with ht | hx
      · have := hElo_mem_tree e ht; omega
      · obtain ⟨_, _, _, _, _, hlt, hltN⟩ := hElo_mem_ext e hx; exact ⟨hlt, hltN⟩
    · simp only [Elo, List.mem_append] at he₁ he₂
      rcases he₁ with ht₁ | hx₁
      · have := hElo_mem_tree e₁ ht₁; omega
      · rcases he₂ with ht₂ | hx₂
        · have := hElo_mem_tree e₂ ht₂; omega
        · obtain ⟨y₁, hy₁, hnl₁, ha₁, hb₁, hlt₁, _⟩ := hElo_mem_ext e₁ hx₁
          obtain ⟨y₂, hy₂, hnl₂, ha₂, hb₂, hlt₂, _⟩ := hElo_mem_ext e₂ hx₂
          have hnc := ext_chords_nonCrossing' O' hO'_χ hT hMT_conn hT_card2 hT_cov cyc_s hcyc_s_step
            hy₁ hy₂ hnl₁ hnl₂
          dsimp only at hnc
          rw [← ha₁, ← hb₁, ← ha₂, ← hb₂, min_eq_left hlt₁.le, max_eq_right hlt₁.le,
            min_eq_left hlt₂.le, max_eq_right hlt₂.le] at hnc
          exact hnc ⟨h1, h2, h3⟩
  -- Step 7: Build `Eup` = consecutive pairs for each vertex `v : Quot (permStep O.σ)`!
  let slotsOf : Quot (permStep O.σ) → List ℕ := fun v =>
    (List.range N).filter fun k => decide (∃ hk : k < N, vOf ⟨k, hk⟩ = v)
  have hslots_sorted : ∀ v, (slotsOf v).Pairwise (· < ·) := fun v =>
    List.pairwise_lt_range.filter _
  have hslots_mem : ∀ v k, k ∈ slotsOf v ↔ ∃ hk : k < N, vOf ⟨k, hk⟩ = v := fun v k => by
    simp only [slotsOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨hk, hv⟩; exact ⟨hk, hk, hv⟩
  let allVerts : List (Quot (permStep O.σ)) := (List.range N).map fun k =>
    if hk : k < N then vOf ⟨k, hk⟩ else Quot.mk (permStep O.σ) (d ⟨0, by omega⟩)
  let Eup := allVerts.flatMap fun v => consecPairs' (slotsOf v)
  have hEup_mem : ∀ e ∈ Eup, ∃ v, e ∈ consecPairs' (slotsOf v) := fun e he => by
    simp only [Eup, List.mem_flatMap] at he; obtain ⟨v, _, hv⟩ := he; exact ⟨v, hv⟩
  have hEup_same : ∀ e ∈ Eup, ∃ ha : e.1 < N, ∃ hb : e.2 < N, vOf ⟨e.1, ha⟩ = vOf ⟨e.2, hb⟩ := by
    intro e he; obtain ⟨v, hv⟩ := hEup_mem e he
    have hs := consecPairs'_spec (hslots_sorted v) e hv
    obtain ⟨ha, hva⟩ := (hslots_mem v e.1).mp hs.1
    obtain ⟨hb, hvb⟩ := (hslots_mem v e.2).mp hs.2.1
    exact ⟨ha, hb, hva.trans hvb.symm⟩
  have hNC_up : IsNonCrossing N Eup := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ ⟨h1, h2, h3⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := hEup_mem e he
      have hs := consecPairs'_spec (hslots_sorted v) e hv
      obtain ⟨_, _⟩ := (hslots_mem v e.1).mp hs.1
      obtain ⟨hb, _⟩ := (hslots_mem v e.2).mp hs.2.1
      exact ⟨hs.2.2.1, hb⟩
    · obtain ⟨v₁, hv₁⟩ := hEup_mem e₁ he₁
      obtain ⟨v₂, hv₂⟩ := hEup_mem e₂ he₂
      have hs₁ := consecPairs'_spec (hslots_sorted v₁) e₁ hv₁
      have hs₂ := consecPairs'_spec (hslots_sorted v₂) e₂ hv₂
      obtain ⟨ha₁, hva₁⟩ := (hslots_mem v₁ e₁.1).mp hs₁.1
      obtain ⟨hb₁, hvb₁⟩ := (hslots_mem v₁ e₁.2).mp hs₁.2.1
      obtain ⟨ha₂, hva₂⟩ := (hslots_mem v₂ e₂.1).mp hs₂.1
      obtain ⟨hb₂, hvb₂⟩ := (hslots_mem v₂ e₂.2).mp hs₂.2.1
      have hna := tree_nonAlternating' MT.E MT rfl hMT_conn hMT_F (by omega)
        ((finCongr hcard_T).trans cyc_s) (fun k => by
          have h := hcyc_s_step (finCongr hcard_T k)
          simpa [N, hcard_T] using h)
        ⟨e₁.1, by omega⟩ ⟨e₂.1, by omega⟩ ⟨e₁.2, by omega⟩ ⟨e₂.2, by omega⟩ h1 h2 h3
        ((OriMap.restrictPerm_sameCycle_iff O'.σ T _ _).mpr
          ((hO'_σ_iff _ _).mpr (quot_permStep_eq_iff.mp (hva₁.trans hvb₁.symm))))
        ((OriMap.restrictPerm_sameCycle_iff O'.σ T _ _).mpr
          ((hO'_σ_iff _ _).mpr (quot_permStep_eq_iff.mp (hva₂.trans hvb₂.symm))))
      have hsame_v : v₁ = v₂ :=
        hva₁.symm.trans ((quot_permStep_eq_iff.mpr
          ((hO'_σ_iff _ _).mp ((OriMap.restrictPerm_sameCycle_iff O'.σ T _ _).mp hna))).trans hva₂)
      subst hsame_v
      exact hs₁.2.2.2 e₂.1 ((hslots_mem v₁ e₂.1).mpr ⟨ha₂, hva₂⟩) ⟨h1, h2⟩
  have hEup_conn : ∀ v : Quot (permStep O.σ), slotsOf v ≠ [] ∧ ∀ e ∈ consecPairs' (slotsOf v), e ∈ Eup := by
    intro v
    obtain ⟨k, hk⟩ := hvOf_surj v
    refine ⟨fun hnil => by
      have hm : k.1 ∈ slotsOf v := (hslots_mem v k.1).mpr ⟨k.2, hk⟩
      rw [hnil] at hm; simp at hm, fun e he => ?_⟩
    simp only [Eup, List.mem_flatMap]
    refine ⟨v, ?_, he⟩
    simp only [allVerts, List.mem_map, List.mem_range]
    exact ⟨k.1, k.2, by simp [k.2, hk]⟩
  -- Step 8: Edge coverage!
  have hEdge_cov : ∀ x : D, ¬ O.σ.SameCycle x (O.α x) →
      (∃ m : Fin L, (O.σ.SameCycle x (d m) ∧ O.σ.SameCycle (O.α x) (d ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∨
                    (O.σ.SameCycle (O.α x) (d m) ∧ O.σ.SameCycle x (d ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))) ∨
      (∃ e ∈ Elo, ∃ ha : e.1 < N, ∃ hb : e.2 < N,
        (vOf ⟨e.1, ha⟩ = Quot.mk (permStep O.σ) x ∧ vOf ⟨e.2, hb⟩ = Quot.mk (permStep O.σ) (O.α x)) ∨
        (vOf ⟨e.1, ha⟩ = Quot.mk (permStep O.σ) (O.α x) ∧ vOf ⟨e.2, hb⟩ = Quot.mk (permStep O.σ) x)) := by
    intro x hnl
    by_cases hlast : x = dLast ∨ x = O.α dLast
    · left; refine ⟨⟨L - 1, by omega⟩, ?_⟩
      have hwrap : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
      rw [hwrap]
      have hα_end : O.σ.SameCycle (O.α dLast) (d ⟨0, by omega⟩) := by
        have h := hd_step ⟨L - 1, by omega⟩
        rw [hwrap] at h
        exact h ▸ sameCycle_step O.σ (O.α dLast)
      rcases hlast with rfl | rfl
      · exact Or.inl ⟨Equiv.Perm.SameCycle.refl _ _, hα_end⟩
      · rw [O.α_inv]; exact Or.inr ⟨Equiv.Perm.SameCycle.refl _ _, hα_end⟩
    · push Not at hlast
      let y : O.DelDart dLast := ⟨x, hlast.1, hlast.2⟩
      have hy_α : (O'.α y).1 = O.α x := O.delAlphaFull_other dLast x hlast.1 hlast.2
      by_cases hyP : y ∈ P
      · left
        simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hyP
        rcases hyP with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hx_eq : x = d ⟨i.1, by omega⟩ := (congrArg Subtype.val hi).symm
          refine ⟨⟨i.1, by omega⟩, Or.inl ⟨by rw [hx_eq], ?_⟩⟩
          rw [hx_eq]
          have h := hd_step ⟨i.1, by omega⟩
          exact h ▸ sameCycle_step O.σ (O.α (d ⟨i.1, by omega⟩))
        · have hx_eq : x = O.α (d ⟨i.1, by omega⟩) := (congrArg Subtype.val hi).symm.trans (hα_d' i)
          refine ⟨⟨i.1, by omega⟩, Or.inr ⟨by rw [hx_eq, O.α_inv], ?_⟩⟩
          rw [hx_eq]
          have h := hd_step ⟨i.1, by omega⟩
          exact h ▸ sameCycle_step O.σ (O.α (d ⟨i.1, by omega⟩))
      · right
        by_cases hyT : y ∈ T
        · -- Non-`P` tree edge! Its index `k = (cyc_s.symm ⟨y, hyT⟩).1` satisfies `L - 2 ≤ k < N - 1`!
          set k := cyc_s.symm ⟨y, hyT⟩
          have hk_ge : L - 2 ≤ k.1 := by
            by_contra hlt; push Not at hlt
            have h1 : cyc_s k = cyc ⟨k.1 + 1, by omega⟩ := by
              change cyc ⟨(k.1 + 1) % N, _⟩ = _; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [Equiv.apply_symm_apply, hcyc_bdry (k.1 + 1) (by omega)] at h1
            have hy_eq : y = d' ⟨k.1 + 1, by omega⟩ := congrArg Subtype.val h1
            exact hyP (by rw [hy_eq]; simp [P])
          have hk_lt : k.1 < N - 1 := by
            by_contra hge; have hkeq : k.1 = N - 1 := by omega
            have h1 : cyc_s k = cyc ⟨0, hN_pos⟩ := by
              change cyc ⟨(k.1 + 1) % N, _⟩ = _
              congr 1; exact Fin.ext (by dsimp only; rw [hkeq, Nat.sub_add_cancel hN_pos, Nat.mod_self])
            rw [Equiv.apply_symm_apply, hcyc_0] at h1
            have hy_eq : y = d' ⟨0, by omega⟩ := congrArg Subtype.val h1
            exact hyP (by rw [hy_eq]; simp [P])
          refine ⟨(k.1, k.1 + 1), ?_, k.2, by omega, Or.inl ⟨?_, ?_⟩⟩
          · simp only [Elo, List.mem_append]; left
            simp only [treeSteps, List.mem_filterMap, List.mem_range]
            exact ⟨k.1, by omega, by simp [hk_ge]⟩
          · dsimp only [vOf]; rw [show cyc_s ⟨k.1, k.2⟩ = ⟨y, hyT⟩ from Equiv.apply_symm_apply cyc_s _]
          · have hst := hcyc_s_step k
            have hmod : (⟨(k.1 + 1) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = ⟨k.1 + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hmod, Equiv.apply_symm_apply] at hst
            dsimp only [vOf]; rw [← hst, quot_permStep_eq_iff]
            have hsc_MT : MT.σ.SameCycle (MT.φ ⟨y, hyT⟩) (MT.α ⟨y, hyT⟩) := (sameCycle_step MT.σ _).symm
            have hsc_O := (hO'_σ_iff _ _).mp ((OriMap.restrictPerm_sameCycle_iff O'.σ T _ _).mp hsc_MT)
            exact hy_α ▸ hsc_O
        · -- Non-tree edge `y ∉ T`!
          have hnl' : ¬ O'.σ.SameCycle y (O'.α y) := fun h => hnl (hy_α ▸ (hO'_σ_iff y (O'.α y)).mp h)
          set c1 := cyc_s.symm (afterT' O' T hT_cov y)
          set c2 := cyc_s.symm (afterT' O' T hT_cov (O'.α y))
          have hc12 : c1 ≠ c2 := fun h => by
            have h1 := cyc_s.symm.injective h
            have hsc := (afterT'_sameCycle O' T hT_cov y).trans (h1 ▸ (afterT'_sameCycle O' T hT_cov (O'.α y)).symm)
            exact hnl' hsc
          have hv1 : vOf c1 = Quot.mk (permStep O.σ) x := by
            dsimp only [vOf, c1]; rw [Equiv.apply_symm_apply, quot_permStep_eq_iff]
            exact ((hO'_σ_iff _ _).mp (afterT'_sameCycle O' T hT_cov y)).symm
          have hv2 : vOf c2 = Quot.mk (permStep O.σ) (O.α x) := by
            dsimp only [vOf, c2]; rw [Equiv.apply_symm_apply, quot_permStep_eq_iff]
            exact hy_α ▸ ((hO'_σ_iff _ _).mp (afterT'_sameCycle O' T hT_cov (O'.α y))).symm
          rcases lt_or_gt_of_ne (fun h => hc12 (Fin.ext h)) with hlt | hlt
          · refine ⟨(c1.1, c2.1), ?_, c1.2, c2.2, Or.inl ⟨hv1, hv2⟩⟩
            simp only [Elo, List.mem_append]; right
            simp only [extChords, List.mem_filterMap]
            refine ⟨y, Finset.mem_univ y |> fun h => by simpa using h, ?_⟩
            simp [hyT, hnl', c1, c2, hlt]
          · have hy'T : O'.α y ∉ T := fun h => hyT (by simpa [O'.α_inv] using hT _ h)
            refine ⟨(c2.1, c1.1), ?_, c2.2, c1.2, Or.inr ⟨hv2, hv1⟩⟩
            simp only [Elo, List.mem_append]; right
            simp only [extChords, List.mem_filterMap]
            refine ⟨O'.α y, Finset.mem_univ (O'.α y) |> fun h => by simpa using h, ?_⟩
            simp [hy'T, O'.α_inv, c1, c2, hlt, show ¬ O'.σ.SameCycle (O'.α y) y from fun h => hnl' h.symm]
  exact ⟨⟨N, hN_ge, vOf, hvOf_surj, hvOf_bdry, hvOf_zero, Elo, Eup, hNC_lo, hNC_up,
    hElo_ge, hEup_same, hEup_conn, hEdge_cov⟩⟩

end DiskBook

/-! ## 3. Row-0 surface-word interval layout and matching alignment -/

section SurfaceWordLayout

private lemma surfaceWordToPairedAux_length (W : SurfaceWord) (k : ℕ) :
    (surfaceWordToPairedAux W k).length = W.blockCount := by
  induction W generalizing k with
  | nil => simp [surfaceWordToPairedAux, SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
  | cons l rest ih =>
    cases l <;> simp [surfaceWordToPairedAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps, List.count_cons, ih] <;> omega

private lemma surfaceWordToPaired_length (W : SurfaceWord) :
    (surfaceWordToPaired W).length = W.blockCount :=
  surfaceWordToPairedAux_length W 0

private lemma surfaceWord_blockCount_ge_two {W : SurfaceWord} (hW : W ≠ []) :
    2 ≤ W.blockCount := by
  rcases List.exists_cons_of_ne_nil hW with ⟨l, rest, rfl⟩
  cases l <;> simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps, List.count_cons] <;> omega

private lemma list_getElem_eq_of_eq {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

private lemma list_getElem_cons2 {α : Type*} (a b : α) (l : List α) {n : ℕ}
    (hn : n < (a :: b :: l).length) (h2 : ¬ n < 2) :
    (a :: b :: l)[n]'hn = l[n - 2]'(by simp at hn; omega) := by
  match n, h2 with
  | m + 2, _ => rfl

private lemma list_getElem_cons4 {α : Type*} (a b c d : α) (l : List α) {n : ℕ}
    (hn : n < (a :: b :: c :: d :: l).length) (h4 : ¬ n < 4) :
    (a :: b :: c :: d :: l)[n]'hn = l[n - 4]'(by simp at hn; omega) := by
  match n, h4 with
  | m + 4, _ => rfl

/-- Every matching pair `(c₁, c₂) ∈ surfaceWordPairsAux W M off` comes from either a crosscap
block pair `(s, s + 1)` with `j < M` (`c₁ = off + s*M + j`, `c₂ = off + (s+1)*M + j`, same sign `true`)
or a handle block pair `(s, s + 2)` with `j < M` (`c₁ = off + s*M + j`, `c₂ = off + (s+2)*M + (M - 1 - j)`,
opposite signs `true`/`false`), and conversely every block pair of `surfaceWordToPairedAux W k` produces
those exact pairs. -/
private lemma surfaceWordPairsAux_iff (W : SurfaceWord) (M k off : ℕ) (hM : 1 ≤ M) :
    ∀ p : ℕ × ℕ, p ∈ surfaceWordPairsAux W M off ↔
      ∃ (s₁ s₂ : Fin (surfaceWordToPairedAux W k).length), s₁ < s₂ ∧
        ((surfaceWordToPairedAux W k)[s₁.1]'s₁.2).1 = ((surfaceWordToPairedAux W k)[s₂.1]'s₂.2).1 ∧
        ∃ j < M,
          (((surfaceWordToPairedAux W k)[s₁.1]'s₁.2).2 = ((surfaceWordToPairedAux W k)[s₂.1]'s₂.2).2 ∧
            p = (off + s₁.1 * M + j, off + s₂.1 * M + j)) ∨
          (((surfaceWordToPairedAux W k)[s₁.1]'s₁.2).2 ≠ ((surfaceWordToPairedAux W k)[s₂.1]'s₂.2).2 ∧
            p = (off + s₁.1 * M + j, off + s₂.1 * M + (M - 1 - j))) := by
  -- Helper: labels in `surfaceWordToPairedAux rest k'` are all `≥ k'`.
  have hlab_ge : ∀ (W' : SurfaceWord) (k' : ℕ) (x : PLetter), x ∈ surfaceWordToPairedAux W' k' → k' ≤ x.1 := by
    intro W'; induction W' with
    | nil => intro _ _ h; simp [surfaceWordToPairedAux] at h
    | cons l rest ih =>
      intro k' x hx; cases l
      · simp only [surfaceWordToPairedAux, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · omega
        · omega
        · omega
        · omega
        · have := ih (k' + 2) x hx; omega
      · simp only [surfaceWordToPairedAux, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · omega
        · omega
        · have := ih (k' + 1) x hx; omega
  induction W generalizing k off with
  | nil =>
    intro p; simp [surfaceWordPairsAux, surfaceWordToPairedAux]
  | cons l rest ih =>
    intro p
    cases l with
    | crosscap =>
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range]
      rw [ih (k + 1) (off + 2 * M) p]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨s₁, s₂, hlt, hlab, j, hj, hcase⟩)
        · refine ⟨⟨0, by simp [surfaceWordToPairedAux]⟩, ⟨1, by simp [surfaceWordToPairedAux]⟩,
            Fin.mk_lt_mk.mpr (by omega), by simp [surfaceWordToPairedAux], j, hj,
            Or.inl ⟨by simp [surfaceWordToPairedAux], ?_⟩⟩
          exact Prod.ext (by simp) (by simp)
        · refine ⟨⟨s₁.1 + 2, by simp [surfaceWordToPairedAux]⟩,
            ⟨s₂.1 + 2, by simp [surfaceWordToPairedAux]⟩,
            Fin.mk_lt_mk.mpr (by have : s₁.1 < s₂.1 := hlt; omega),
            by simpa [surfaceWordToPairedAux] using hlab, j, hj, ?_⟩
          rcases hcase with ⟨hs, hp⟩ | ⟨hs, hp⟩
          · left; refine ⟨by simpa [surfaceWordToPairedAux] using hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; rw [Nat.add_mul]; omega) (by dsimp only; rw [Nat.add_mul]; omega)
          · right; refine ⟨by simpa [surfaceWordToPairedAux] using hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; rw [Nat.add_mul]; omega) (by dsimp only; rw [Nat.add_mul]; omega)
      · rintro ⟨s₁, s₂, hlt, hlab, j, hj, hcase⟩
        have hlt' : s₁.1 < s₂.1 := hlt
        by_cases h1 : s₁.1 < 2
        · by_cases h2 : s₂.1 < 2
          · have hs1 : s₁.1 = 0 := by omega
            have hs2 : s₂.1 = 1 := by omega
            rcases hcase with ⟨_, hp⟩ | ⟨hneq, _⟩
            · left; refine ⟨j, hj, ?_⟩; rw [hp, hs1, hs2]; exact Prod.ext (by omega) (by omega)
            · exfalso; simp [surfaceWordToPairedAux, hs1, hs2] at hneq
          · exfalso
            have h1_eq : ((surfaceWordToPairedAux (.crosscap :: rest) k)[s₁.1]'s₁.2).1 = k := by
              have : s₁.1 = 0 ∨ s₁.1 = 1 := by omega
              rcases this with h | h <;> simp [surfaceWordToPairedAux, h]
            have h2_ge : k + 1 ≤ ((surfaceWordToPairedAux (.crosscap :: rest) k)[s₂.1]'s₂.2).1 := by
              have hmem : (surfaceWordToPairedAux (.crosscap :: rest) k)[s₂.1]'s₂.2 ∈
                  surfaceWordToPairedAux rest (k + 1) := by
                have h2' : s₂.1 - 2 < (surfaceWordToPairedAux rest (k + 1)).length := by
                  have := s₂.2; simp [surfaceWordToPairedAux] at this; omega
                have hget : (surfaceWordToPairedAux (.crosscap :: rest) k)[s₂.1]'s₂.2 =
                    (surfaceWordToPairedAux rest (k + 1))[s₂.1 - 2]'h2' :=
                  list_getElem_cons2 _ _ _ s₂.2 h2
                rw [hget]; exact List.getElem_mem h2'
              exact hlab_ge rest (k + 1) _ hmem
            omega
        · right
          have h1' : s₁.1 - 2 < (surfaceWordToPairedAux rest (k + 1)).length := by
            have := s₁.2; simp [surfaceWordToPairedAux] at this; omega
          have h2' : s₂.1 - 2 < (surfaceWordToPairedAux rest (k + 1)).length := by
            have := s₂.2; simp [surfaceWordToPairedAux] at this; omega
          have hget1 : (surfaceWordToPairedAux (.crosscap :: rest) k)[s₁.1]'s₁.2 =
              (surfaceWordToPairedAux rest (k + 1))[s₁.1 - 2]'h1' :=
            list_getElem_cons2 _ _ _ s₁.2 h1
          have hget2 : (surfaceWordToPairedAux (.crosscap :: rest) k)[s₂.1]'s₂.2 =
              (surfaceWordToPairedAux rest (k + 1))[s₂.1 - 2]'h2' :=
            list_getElem_cons2 _ _ _ s₂.2 (by omega)
          have hmul1 : s₁.1 * M = 2 * M + (s₁.1 - 2) * M := by
            conv_lhs => rw [show s₁.1 = (s₁.1 - 2) + 2 by omega]
            rw [Nat.add_mul]; omega
          have hmul2 : s₂.1 * M = 2 * M + (s₂.1 - 2) * M := by
            conv_lhs => rw [show s₂.1 = (s₂.1 - 2) + 2 by omega]
            rw [Nat.add_mul]; omega
          refine ⟨⟨s₁.1 - 2, h1'⟩, ⟨s₂.1 - 2, h2'⟩, Fin.mk_lt_mk.mpr (by omega),
            by rw [← hget1, ← hget2]; exact hlab, j, hj, ?_⟩
          rcases hcase with ⟨hs, hp⟩ | ⟨hs, hp⟩
          · left; refine ⟨by rw [← hget1, ← hget2]; exact hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
          · right; refine ⟨by rw [← hget1, ← hget2]; exact hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    | handle =>
      simp only [surfaceWordPairsAux, List.mem_append, List.mem_map, List.mem_range]
      rw [ih (k + 2) (off + 4 * M) p]
      constructor
      · rintro ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨s₁, s₂, hlt, hlab, j, hj, hcase⟩)
        · refine ⟨⟨0, by simp [surfaceWordToPairedAux]⟩, ⟨2, by simp [surfaceWordToPairedAux]⟩,
            Fin.mk_lt_mk.mpr (by omega), by simp [surfaceWordToPairedAux], j, hj,
            Or.inr ⟨by simp [surfaceWordToPairedAux], ?_⟩⟩
          exact Prod.ext (by simp) (by simp; omega)
        · refine ⟨⟨1, by simp [surfaceWordToPairedAux]⟩, ⟨3, by simp [surfaceWordToPairedAux]⟩,
            Fin.mk_lt_mk.mpr (by omega), by simp [surfaceWordToPairedAux], j, hj,
            Or.inr ⟨by simp [surfaceWordToPairedAux], ?_⟩⟩
          exact Prod.ext (by simp) (by simp; omega)
        · refine ⟨⟨s₁.1 + 4, by simp [surfaceWordToPairedAux]⟩,
            ⟨s₂.1 + 4, by simp [surfaceWordToPairedAux]⟩,
            Fin.mk_lt_mk.mpr (by have : s₁.1 < s₂.1 := hlt; omega),
            by simpa [surfaceWordToPairedAux] using hlab, j, hj, ?_⟩
          rcases hcase with ⟨hs, hp⟩ | ⟨hs, hp⟩
          · left; refine ⟨by simpa [surfaceWordToPairedAux] using hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; rw [Nat.add_mul]; omega) (by dsimp only; rw [Nat.add_mul]; omega)
          · right; refine ⟨by simpa [surfaceWordToPairedAux] using hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; rw [Nat.add_mul]; omega) (by dsimp only; rw [Nat.add_mul]; omega)
      · rintro ⟨s₁, s₂, hlt, hlab, j, hj, hcase⟩
        have hlt' : s₁.1 < s₂.1 := hlt
        by_cases h1 : s₁.1 < 4
        · by_cases h2 : s₂.1 < 4
          · have hcases : (s₁.1 = 0 ∧ s₂.1 = 2) ∨ (s₁.1 = 1 ∧ s₂.1 = 3) := by
              have h14 : s₁.1 = 0 ∨ s₁.1 = 1 ∨ s₁.1 = 2 ∨ s₁.1 = 3 := by omega
              have h24 : s₂.1 = 0 ∨ s₂.1 = 1 ∨ s₂.1 = 2 ∨ s₂.1 = 3 := by omega
              rcases h14 with h1' | h1' | h1' | h1' <;> rcases h24 with h2' | h2' | h2' | h2' <;>
                simp [surfaceWordToPairedAux, h1', h2'] at hlab <;> omega
            rcases hcases with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
            · rcases hcase with ⟨heq, _⟩ | ⟨_, hp⟩
              · exfalso; simp [surfaceWordToPairedAux, hs1, hs2] at heq
              · left; left; refine ⟨j, hj, ?_⟩; rw [hp, hs1, hs2]; exact Prod.ext (by omega) (by omega)
            · rcases hcase with ⟨heq, _⟩ | ⟨_, hp⟩
              · exfalso; simp [surfaceWordToPairedAux, hs1, hs2] at heq
              · left; right; refine ⟨j, hj, ?_⟩; rw [hp, hs1, hs2]; exact Prod.ext (by omega) (by omega)
          · exfalso
            have h1_le : ((surfaceWordToPairedAux (.handle :: rest) k)[s₁.1]'s₁.2).1 ≤ k + 1 := by
              have : s₁.1 = 0 ∨ s₁.1 = 1 ∨ s₁.1 = 2 ∨ s₁.1 = 3 := by omega
              rcases this with h | h | h | h <;> simp [surfaceWordToPairedAux, h]
            have h2_ge : k + 2 ≤ ((surfaceWordToPairedAux (.handle :: rest) k)[s₂.1]'s₂.2).1 := by
              have h2' : s₂.1 - 4 < (surfaceWordToPairedAux rest (k + 2)).length := by
                have := s₂.2; simp [surfaceWordToPairedAux] at this; omega
              have hget : (surfaceWordToPairedAux (.handle :: rest) k)[s₂.1]'s₂.2 =
                  (surfaceWordToPairedAux rest (k + 2))[s₂.1 - 4]'h2' :=
                list_getElem_cons4 _ _ _ _ _ s₂.2 h2
              exact hlab_ge rest (k + 2) _ (hget ▸ List.getElem_mem h2')
            omega
        · right
          have h1' : s₁.1 - 4 < (surfaceWordToPairedAux rest (k + 2)).length := by
            have := s₁.2; simp [surfaceWordToPairedAux] at this; omega
          have h2' : s₂.1 - 4 < (surfaceWordToPairedAux rest (k + 2)).length := by
            have := s₂.2; simp [surfaceWordToPairedAux] at this; omega
          have hget1 : (surfaceWordToPairedAux (.handle :: rest) k)[s₁.1]'s₁.2 =
              (surfaceWordToPairedAux rest (k + 2))[s₁.1 - 4]'h1' :=
            list_getElem_cons4 _ _ _ _ _ s₁.2 h1
          have hget2 : (surfaceWordToPairedAux (.handle :: rest) k)[s₂.1]'s₂.2 =
              (surfaceWordToPairedAux rest (k + 2))[s₂.1 - 4]'h2' :=
            list_getElem_cons4 _ _ _ _ _ s₂.2 (by omega)
          have hmul1 : s₁.1 * M = 4 * M + (s₁.1 - 4) * M := by
            conv_lhs => rw [show s₁.1 = (s₁.1 - 4) + 4 by omega]
            rw [Nat.add_mul]; omega
          have hmul2 : s₂.1 * M = 4 * M + (s₂.1 - 4) * M := by
            conv_lhs => rw [show s₂.1 = (s₂.1 - 4) + 4 by omega]
            rw [Nat.add_mul]; omega
          refine ⟨⟨s₁.1 - 4, h1'⟩, ⟨s₂.1 - 4, h2'⟩, Fin.mk_lt_mk.mpr (by omega),
            by rw [← hget1, ← hget2]; exact hlab, j, hj, ?_⟩
          rcases hcase with ⟨hs, hp⟩ | ⟨hs, hp⟩
          · left; refine ⟨by rw [← hget1, ← hget2]; exact hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
          · right; refine ⟨by rw [← hget1, ← hget2]; exact hs, ?_⟩
            rw [hp]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- Prefix length sum of the first `s` arcs of `arcs`. -/
private def arcPref {α : Type*} (arcs : List (List α)) (s : ℕ) : ℕ :=
  (arcs.take s).flatten.length

private lemma arcPref_zero {α : Type*} (arcs : List (List α)) : arcPref arcs 0 = 0 := rfl

private lemma arcPref_succ {α : Type*} (arcs : List (List α)) {s : ℕ} (hs : s < arcs.length) :
    arcPref arcs (s + 1) = arcPref arcs s + (arcs[s]'hs).length := by
  unfold arcPref
  rw [List.take_succ_eq_append_getElem hs, List.flatten_append, List.flatten_singleton,
    List.length_append]

private lemma arcPref_all {α : Type*} (arcs : List (List α)) :
    arcPref arcs arcs.length = arcs.flatten.length := by
  simp [arcPref]

private lemma arcPref_mono {α : Type*} (arcs : List (List α)) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    arcPref arcs s₁ ≤ arcPref arcs s₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hlt : m < arcs.length
    · rw [arcPref_succ arcs hlt]; omega
    · have h1 : arcs.take (m + 1) = arcs := List.take_of_length_le (by omega)
      have h2 : arcs.take m = arcs := List.take_of_length_le (by omega)
      unfold arcPref at ih ⊢; rw [h1]; rw [h2] at ih; exact ih

private lemma flatten_getElem_of_arc {α : Type*} (arcs : List (List α)) {s j : ℕ}
    (hs : s < arcs.length) (hj : j < (arcs[s]'hs).length) :
    ∃ hlt : arcPref arcs s + j < arcs.flatten.length,
      arcs.flatten[arcPref arcs s + j]'hlt = (arcs[s]'hs)[j]'hj := by
  have hsplit : arcs = arcs.take s ++ arcs[s]'hs :: arcs.drop (s + 1) := by
    have h1 := List.take_append_drop s arcs
    have h2 : arcs.drop s = arcs[s]'hs :: arcs.drop (s + 1) := List.drop_eq_getElem_cons hs
    rw [← h2]; exact h1.symm
  have hfl : arcs.flatten = (arcs.take s).flatten ++ (arcs[s]'hs ++ (arcs.drop (s + 1)).flatten) := by
    conv_lhs => rw [hsplit, List.flatten_append, List.flatten_cons]
  have hlt : arcPref arcs s + j < arcs.flatten.length := by
    rw [hfl, List.length_append, List.length_append]; unfold arcPref; omega
  refine ⟨hlt, ?_⟩
  have hget : arcs.flatten[arcPref arcs s + j]'hlt =
      ((arcs.take s).flatten ++ (arcs[s]'hs ++ (arcs.drop (s + 1)).flatten))[arcPref arcs s + j]'(by rw [← hfl]; exact hlt) := by
    congr 1
  rw [hget, List.getElem_append_right (by unfold arcPref; omega)]
  have hsub : arcPref arcs s + j - (arcs.take s).flatten.length = j := by unfold arcPref; omega
  simp only [hsub, List.getElem_append_left hj]

/-- Every index `m < arcs.flatten.length` lies in a unique arc `s < arcs.length` with
`arcPref arcs s ≤ m < arcPref arcs (s + 1)`. -/
private lemma exists_arc_of_idx {α : Type*} (arcs : List (List α)) {m : ℕ} (hm : m < arcs.flatten.length) :
    ∃ (s : ℕ) (hs : s < arcs.length), arcPref arcs s ≤ m ∧ m < arcPref arcs s + (arcs[s]'hs).length := by
  induction arcs generalizing m with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [List.flatten_cons, List.length_append] at hm
    by_cases h1 : m < a.length
    · exact ⟨0, by simp, by simp [arcPref], by simpa [arcPref] using h1⟩
    · obtain ⟨s, hs, hle, hlt⟩ := ih (m := m - a.length) (by omega)
      refine ⟨s + 1, by simp; omega, ?_, ?_⟩
      · simp only [arcPref, List.take_succ_cons, List.flatten_cons, List.length_append] at hle ⊢; omega
      · simp only [arcPref, List.take_succ_cons, List.flatten_cons, List.length_append,
          List.getElem_cons_succ] at hlt ⊢; omega

/-- Row-0 owner boundary vertex `∈ {0, …, L - 1}` of column `c < U.length * M_ord`
(where `U = surfaceWordToPaired W`, `C : CutData M U`, `L = C.bCycle.length`, `L + 2 ≤ M_ord`). -/
private def row0Owner {M : Map} {U : List PLetter} (C : CutData M U) (M_ord c : ℕ) : ℕ :=
  let s := c / M_ord
  let j := c % M_ord
  let L := C.bCycle.length
  if hs : s < U.length then
    let ps := arcPref C.arcs s
    let ls := (C.arcs[s]'(C.harcs_len.symm ▸ hs)).length
    if (U[s]'hs).2 then
      if j < ls then ps + j else (ps + ls) % L
    else
      if j < M_ord - ls then ps
      else if j < M_ord - 1 then ps + (j + ls + 1 - M_ord)
      else (ps + ls) % L
  else 0

/-- Representative column in `[0, U.length * M_ord)` for each boundary vertex `m < L`:
- for `m = 0`, `U.length * M_ord - 1`;
- for `1 ≤ m < L`, the unique column of `m` inside its own block `s`. -/
private noncomputable def colRep {M : Map} {U : List PLetter} (C : CutData M U) (M_ord : ℕ)
    (m : ℕ) (hm : m < C.bCycle.length) : ℕ :=
  if m = 0 then U.length * M_ord - 1
  else
    let h := exists_arc_of_idx C.arcs hm
    let s := h.choose
    let hs : s < U.length := C.harcs_len ▸ h.choose_spec.choose
    let ps := arcPref C.arcs s
    let ls := (C.arcs[s]'(C.harcs_len.symm ▸ hs)).length
    let r := m - ps
    if (U[s]'hs).2 then s * M_ord + r
    else if r = 0 then s * M_ord else s * M_ord + (M_ord - ls + r - 1)

/-- In `surfaceWordToPaired W`, the 0-th block of any nonempty word is forward (`true`). -/
private lemma surfaceWordToPaired_head_true {W : SurfaceWord} (hW : W ≠ []) :
    ((surfaceWordToPaired W)[0]'(by rw [surfaceWordToPaired_length]; have := surfaceWord_blockCount_ge_two hW; omega)).2 = true := by
  rcases List.exists_cons_of_ne_nil hW with ⟨l, rest, rfl⟩
  cases l <;> rfl

/-- Core properties of `row0Owner` and `colRep` for `C : CutData M (surfaceWordToPaired W)`. -/
private lemma row0Owner_spec {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {M_ord : ℕ}
    (hM_ord : C.bCycle.length + 2 ≤ M_ord) :
    let U := surfaceWordToPaired W
    let B := U.length
    let L := C.bCycle.length
    let K := B * M_ord
    (∀ c < K, row0Owner C M_ord c < L) ∧
    (∀ c < K,
      row0Owner C M_ord ((c + 1) % K) = row0Owner C M_ord c ∨
      row0Owner C M_ord ((c + 1) % K) = (row0Owner C M_ord c + 1) % L) ∧
    (∀ (m : ℕ) (hm : m < L), colRep C M_ord m hm < K ∧ row0Owner C M_ord (colRep C M_ord m hm) = m) ∧
    (∀ (m₁ : ℕ) (h₁ : m₁ < L) (m₂ : ℕ) (h₂ : m₂ < L),
      1 ≤ m₁ → m₁ < m₂ → 1 ≤ colRep C M_ord m₁ h₁ ∧ colRep C M_ord m₁ h₁ < colRep C M_ord m₂ h₂ ∧
      colRep C M_ord m₂ h₂ < K - 1) ∧
    (∀ (m : ℕ) (hm : m < L), 1 ≤ m → 1 ≤ colRep C M_ord m hm ∧ colRep C M_ord m hm < K - 1) ∧
    (∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ < K →
      row0Owner C M_ord c₁ = row0Owner C M_ord c₂ →
      (∀ c, c₁ ≤ c → c ≤ c₂ → row0Owner C M_ord c = row0Owner C M_ord c₁) ∨
      (row0Owner C M_ord c₁ = 0 ∧
        (∀ c, c ≤ c₁ → row0Owner C M_ord c = 0) ∧
        (∀ c, c₂ ≤ c → c < K → row0Owner C M_ord c = 0))) := by
  intro U B L K
  have hB_def : B = U.length := rfl
  have hL_def : L = C.arcs.flatten.length := rfl
  have hK_def : K = B * M_ord := rfl
  have harcs_B : C.arcs.length = B := C.harcs_len
  have hB2 : 2 ≤ B := by simpa [B, U, surfaceWordToPaired_length] using surfaceWord_blockCount_ge_two hW
  have hL_ge_B : B ≤ L := by
    have hsum : ∀ (l : List (List (Fin M.F))), (∀ A ∈ l, 1 ≤ A.length) → l.length ≤ l.flatten.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h; simp only [List.length_cons, List.flatten_cons, List.length_append]
        have h1 := h a (by simp)
        have h2 := ih (fun A hA => h A (List.mem_cons_of_mem a hA)); omega
    have hne1 : ∀ A ∈ C.arcs, 1 ≤ A.length := fun A hA => List.length_pos_of_ne_nil (C.harcs_ne A hA)
    have := hsum C.arcs hne1
    omega
  have hL_pos : 0 < L := by omega
  have hM_pos : 0 < M_ord := by omega
  have hK_pos : 0 < K := Nat.mul_pos (by omega) hM_pos
  have hls_pos : ∀ (s : ℕ) (hs : s < B), 1 ≤ (C.arcs[s]'(harcs_B.symm ▸ hs)).length := fun s hs =>
    List.length_pos_of_ne_nil (C.harcs_ne _ (List.getElem_mem _))
  have hps_add_le : ∀ (s : ℕ) (hs : s < B), arcPref C.arcs s + (C.arcs[s]'(harcs_B.symm ▸ hs)).length ≤ L := by
    intro s hs
    rw [← arcPref_succ C.arcs (harcs_B.symm ▸ hs)]
    have hle := arcPref_mono C.arcs (s₁ := s + 1) (s₂ := C.arcs.length) (by omega)
    rw [arcPref_all] at hle; omega
  -- Helper: exact value of `row0Owner` at `s * M_ord + j` (`s < B, j < M_ord`).
  have hval : ∀ (s : ℕ) (hs : s < B) (j : ℕ) (hj : j < M_ord),
      row0Owner C M_ord (s * M_ord + j) =
        let ps := arcPref C.arcs s
        let ls := (C.arcs[s]'(harcs_B.symm ▸ hs)).length
        if (U[s]'hs).2 then
          if j < ls then ps + j else (ps + ls) % L
        else
          if j < M_ord - ls then ps
          else if j < M_ord - 1 then ps + (j + ls + 1 - M_ord)
          else (ps + ls) % L := by
    intro s hs j hj
    have hdiv : (s * M_ord + j) / M_ord = s := by
      rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (s * M_ord + j) % M_ord = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hsU : s < (surfaceWordToPaired W).length := hs
    simp only [row0Owner, hdiv, hmod, hsU, ↓reduceDIte]; rfl
  -- 1. Bound `< L`.
  have hltL : ∀ c < K, row0Owner C M_ord c < L := by
    intro c hc
    have hs : c / M_ord < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
    have hj : c % M_ord < M_ord := Nat.mod_lt c hM_pos
    have hc_eq : c = (c / M_ord) * M_ord + c % M_ord := by rw [Nat.mul_comm]; exact (Nat.div_add_mod c M_ord).symm
    rw [hc_eq, hval _ hs _ hj]
    have h1 := hls_pos (c / M_ord) hs; have h2 := hps_add_le (c / M_ord) hs
    dsimp only
    split_ifs <;> first | exact Nat.mod_lt _ hL_pos | omega
  -- Helper: non-decreasing on `[0, K - 1]` except where `(ps + ls) % L = 0` (which happens ONLY at `s = B - 1`!).
  have hps_lt_L : ∀ (s : ℕ) (hs : s < B), arcPref C.arcs s < L := fun s hs => by
    have h1 := hls_pos s hs; have h2 := hps_add_le s hs; omega
  have hps_add_eq_L_iff : ∀ (s : ℕ) (hs : s < B),
      arcPref C.arcs s + (C.arcs[s]'(harcs_B.symm ▸ hs)).length = L ↔ s = B - 1 := by
    intro s hs; constructor
    · intro heq
      by_contra hne
      have hs1 : s + 1 < B := by omega
      have h1 := hls_pos (s + 1) hs1; have h2 := hps_add_le (s + 1) hs1
      have hsucc := arcPref_succ C.arcs (harcs_B.symm ▸ hs)
      omega
    · intro hse
      rw [← arcPref_succ C.arcs (harcs_B.symm ▸ hs), show s + 1 = C.arcs.length by omega,
        arcPref_all]
  -- 2. Step property `row0Owner ((c + 1) % K) ∈ {row0Owner c, (row0Owner c + 1) % L}`!
  have hBM_sub : (B - 1) * M_ord + M_ord = K := by
    have h1 : (B - 1) * M_ord + M_ord = ((B - 1) + 1) * M_ord := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1, Nat.sub_add_cancel (by omega)]
  have hstep : ∀ c < K,
      row0Owner C M_ord ((c + 1) % K) = row0Owner C M_ord c ∨
      row0Owner C M_ord ((c + 1) % K) = (row0Owner C M_ord c + 1) % L := by
    intro c hc
    set s := c / M_ord; set j := c % M_ord
    have hs : s < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
    have hj : j < M_ord := Nat.mod_lt c hM_pos
    have hc_eq : c = s * M_ord + j := by rw [Nat.mul_comm]; exact (Nat.div_add_mod c M_ord).symm
    have h1 := hls_pos s hs; have h2 := hps_add_le s hs
    by_cases hj1 : j + 1 < M_ord
    · have hltK1 : c + 1 < K := by
        have hmul : s * M_ord + M_ord ≤ B * M_ord := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord hs
        omega
      have hc1 : (c + 1) % K = s * M_ord + (j + 1) := by
        rw [Nat.mod_eq_of_lt hltK1, hc_eq, Nat.add_assoc]
      rw [hc1, hc_eq, hval s hs j hj, hval s hs (j + 1) hj1]
      dsimp only
      split_ifs <;>
        first
        | (left; rfl)
        | (right; congr 1; omega)
        | (right; symm; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        | omega
    · -- `j = M_ord - 1`: end of block `s` → start of block `(s + 1) % B`!
      have hjeq : j = M_ord - 1 := by omega
      have hc_val : row0Owner C M_ord c = (arcPref C.arcs s + (C.arcs[s]'(harcs_B.symm ▸ hs)).length) % L := by
        rw [hc_eq, hval s hs j hj]; dsimp only; split_ifs <;> omega
      left
      by_cases hs_last : s + 1 < B
      · have hc1 : (c + 1) % K = (s + 1) * M_ord + 0 := by
          have hltK1 : c + 1 < K := by
            have hmul : (s + 1) * M_ord + M_ord ≤ B * M_ord := by
              rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord hs_last
            rw [Nat.add_one_mul] at hmul; omega
          rw [Nat.mod_eq_of_lt hltK1, hc_eq, hjeq, Nat.add_zero, Nat.add_one_mul]; omega
        rw [hc1, hval (s + 1) hs_last 0 hM_pos, hc_val]
        have h1' := hls_pos (s + 1) hs_last; have h2' := hps_add_le (s + 1) hs_last
        have hsucc := arcPref_succ C.arcs (harcs_B.symm ▸ hs)
        rw [← hsucc, Nat.mod_eq_of_lt (hps_lt_L (s + 1) hs_last)]
        dsimp only; split_ifs <;> omega
      · have hseq : s = B - 1 := by omega
        have hc1 : (c + 1) % K = 0 * M_ord + 0 := by
          have : c + 1 = K := by rw [hc_eq, hjeq, hseq]; omega
          rw [this, Nat.mod_self]; simp
        rw [hc1, hval 0 (by omega) 0 hM_pos, hc_val]
        have heqL := (hps_add_eq_L_iff s hs).mpr hseq
        rw [heqL, Nat.mod_self, arcPref_zero]
        have h1' := hls_pos 0 (by omega); have h2' := hps_add_le 0 (by omega)
        dsimp only; split_ifs <;> omega
  -- 3. `colRep` spec and strict monotonicity!
  have hcolRep_pos : ∀ (m : ℕ) (hm : m < L) (hm1 : 1 ≤ m),
      let h := exists_arc_of_idx C.arcs hm
      let s := h.choose
      let hs : s < B := harcs_B ▸ h.choose_spec.choose
      let ps := arcPref C.arcs s
      let ls := (C.arcs[s]'(harcs_B.symm ▸ hs)).length
      let r := m - ps
      1 ≤ colRep C M_ord m hm ∧ colRep C M_ord m hm < K - 1 ∧
      colRep C M_ord m hm = s * M_ord + (if (U[s]'hs).2 then r else if r = 0 then 0 else M_ord - ls + r - 1) ∧
      (if (U[s]'hs).2 then r else if r = 0 then 0 else M_ord - ls + r - 1) < M_ord - 1 ∧
      row0Owner C M_ord (colRep C M_ord m hm) = m := by
    intro m hm hm1
    set h := exists_arc_of_idx C.arcs hm
    set s := h.choose
    have hs : s < B := harcs_B ▸ h.choose_spec.choose
    have hps_le : arcPref C.arcs s ≤ m := h.choose_spec.choose_spec.1
    have hps_lt : m < arcPref C.arcs s + (C.arcs[s]'(harcs_B.symm ▸ hs)).length := h.choose_spec.choose_spec.2
    set ps := arcPref C.arcs s
    set ls := (C.arcs[s]'(harcs_B.symm ▸ hs)).length
    set r := m - ps
    have hr_lt : r < ls := by omega
    have h1 := hls_pos s hs; have h2 := hps_add_le s hs
    have hne0 : m ≠ 0 := by omega
    have hdef : colRep C M_ord m hm =
        s * M_ord + (if (U[s]'hs).2 then r else if r = 0 then 0 else M_ord - ls + r - 1) := by
      unfold colRep; simp only [hne0, ↓reduceIte]
      change (if (U[s]'hs).2 then s * M_ord + r
        else if r = 0 then s * M_ord else s * M_ord + (M_ord - ls + r - 1)) = _
      split_ifs <;> omega
    have hj_lt : (if (U[s]'hs).2 then r else if r = 0 then 0 else M_ord - ls + r - 1) < M_ord - 1 := by
      split_ifs <;> omega
    have hge1 : 1 ≤ colRep C M_ord m hm := by
      rw [hdef]
      by_cases hs0 : s = 0
      · have hhead : (U[s]'hs).2 = true := by
          have := surfaceWordToPaired_head_true hW
          simpa [U, hs0] using this
        have hps0 : ps = 0 := by simp [ps, hs0, arcPref]
        simp only [hhead, ↓reduceIte]; omega
      · have : M_ord ≤ s * M_ord := Nat.le_mul_of_pos_left M_ord (by omega)
        omega
    have hltK1 : colRep C M_ord m hm < K - 1 := by
      rw [hdef]
      have : s * M_ord + M_ord ≤ B * M_ord := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord hs
      omega
    have hown : row0Owner C M_ord (colRep C M_ord m hm) = m := by
      rw [hdef, hval s hs _ (by omega)]
      dsimp only
      split_ifs <;> omega
    exact ⟨hge1, hltK1, hdef, hj_lt, hown⟩
  have hcolRep_all : ∀ (m : ℕ) (hm : m < L), colRep C M_ord m hm < K ∧ row0Owner C M_ord (colRep C M_ord m hm) = m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have hdef : colRep C M_ord 0 hm = K - 1 := by simp [colRep, K, B, U]
      rw [hdef]
      refine ⟨by omega, ?_⟩
      have hK1 : K - 1 = (B - 1) * M_ord + (M_ord - 1) := by omega
      rw [hK1, hval (B - 1) (by omega) (M_ord - 1) (by omega)]
      have h1 := hls_pos (B - 1) (by omega); have h2 := hps_add_le (B - 1) (by omega)
      have heqL := (hps_add_eq_L_iff (B - 1) (by omega)).mpr rfl
      dsimp only; split_ifs <;> first | omega | rw [heqL, Nat.mod_self]
    · have h := hcolRep_pos m hm (by omega)
      exact ⟨by omega, h.2.2.2.2⟩
  have hcolRep_mono : ∀ (m₁ : ℕ) (h₁ : m₁ < L) (m₂ : ℕ) (h₂ : m₂ < L),
      1 ≤ m₁ → m₁ < m₂ → 1 ≤ colRep C M_ord m₁ h₁ ∧ colRep C M_ord m₁ h₁ < colRep C M_ord m₂ h₂ ∧
      colRep C M_ord m₂ h₂ < K - 1 := by
    intro m₁ h₁ m₂ h₂ hm1 h12
    set hA := exists_arc_of_idx C.arcs h₁
    set hB := exists_arc_of_idx C.arcs h₂
    set s₁ := hA.choose; set s₂ := hB.choose
    have hs1 : s₁ < B := harcs_B ▸ hA.choose_spec.choose
    have hs2 : s₂ < B := harcs_B ▸ hB.choose_spec.choose
    have hps1_le : arcPref C.arcs s₁ ≤ m₁ := hA.choose_spec.choose_spec.1
    have hps1_lt : m₁ < arcPref C.arcs s₁ + (C.arcs[s₁]'(harcs_B.symm ▸ hs1)).length := hA.choose_spec.choose_spec.2
    have hps2_le : arcPref C.arcs s₂ ≤ m₂ := hB.choose_spec.choose_spec.1
    have hps2_lt : m₂ < arcPref C.arcs s₂ + (C.arcs[s₂]'(harcs_B.symm ▸ hs2)).length := hB.choose_spec.choose_spec.2
    have hp1 := hcolRep_pos m₁ h₁ hm1
    have hp2 := hcolRep_pos m₂ h₂ (by omega)
    refine ⟨hp1.1, ?_, hp2.2.1⟩
    rw [hp1.2.2.1, hp2.2.2.1]
    change s₁ * M_ord + (if (U[s₁]'hs1).2 then m₁ - arcPref C.arcs s₁ else if m₁ - arcPref C.arcs s₁ = 0 then 0 else M_ord - (C.arcs[s₁]'(harcs_B.symm ▸ hs1)).length + (m₁ - arcPref C.arcs s₁) - 1) <
      s₂ * M_ord + (if (U[s₂]'hs2).2 then m₂ - arcPref C.arcs s₂ else if m₂ - arcPref C.arcs s₂ = 0 then 0 else M_ord - (C.arcs[s₂]'(harcs_B.symm ▸ hs2)).length + (m₂ - arcPref C.arcs s₂) - 1)
    by_cases hs_eq : s₁ = s₂
    · have h1 := hls_pos s₁ hs1; have h2 := hps_add_le s₁ hs1
      have hls_eq : (C.arcs[s₁]'(harcs_B.symm ▸ hs1)).length = (C.arcs[s₂]'(harcs_B.symm ▸ hs2)).length := by
        congr 1; exact list_getElem_eq_of_eq _ _ hs_eq
      have hU_eq : (U[s₁]'hs1).2 = (U[s₂]'hs2).2 := by congr 1; exact list_getElem_eq_of_eq _ _ hs_eq
      have hps_eq : arcPref C.arcs s₁ = arcPref C.arcs s₂ := by rw [hs_eq]
      have hmul_eq : s₁ * M_ord = s₂ * M_ord := by rw [hs_eq]
      rw [← hU_eq, ← hls_eq, ← hps_eq]
      split_ifs <;> omega
    · have hs_lt : s₁ < s₂ := by
        by_contra hge
        have hle : s₂ + 1 ≤ s₁ := by omega
        have hmono := arcPref_mono C.arcs hle
        rw [arcPref_succ C.arcs (harcs_B.symm ▸ hs2)] at hmono
        omega
      have hmul : s₁ * M_ord + M_ord ≤ s₂ * M_ord := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord hs_lt
      have hj1 : (if (U[s₁]'hs1).2 then m₁ - arcPref C.arcs s₁ else if m₁ - arcPref C.arcs s₁ = 0 then 0 else M_ord - (C.arcs[s₁]'(harcs_B.symm ▸ hs1)).length + (m₁ - arcPref C.arcs s₁) - 1) < M_ord - 1 := hp1.2.2.2.1
      omega
  -- 4. Cyclic-interval characterization of fibers of `row0Owner`!
  -- First find the unique cutoff `cCut := (B - 1) * M_ord + (if (U[B-1]).2 then ls_{B-1} else M_ord - 1)`
  -- where `row0Owner` drops to `0` at the end of block `B - 1`, and is weakly increasing on `[0, cCut - 1]` and `= 0` on `[cCut, K - 1]`!
  have hfib : ∀ (c₁ c₂ : ℕ), c₁ < c₂ → c₂ < K →
      row0Owner C M_ord c₁ = row0Owner C M_ord c₂ →
      (∀ c, c₁ ≤ c → c ≤ c₂ → row0Owner C M_ord c = row0Owner C M_ord c₁) ∨
      (row0Owner C M_ord c₁ = 0 ∧
        (∀ c, c ≤ c₁ → row0Owner C M_ord c = 0) ∧
        (∀ c, c₂ ≤ c → c < K → row0Owner C M_ord c = 0)) := by
    let lastPos : ℕ := (B - 1) * M_ord +
      (if (U[B - 1]'(by omega)).2 then (C.arcs[B - 1]'(by omega)).length else M_ord - 1)
    have hlastPos_lt : lastPos < K := by
      have h1 := hls_pos (B - 1) (by omega); have h2 := hps_add_le (B - 1) (by omega)
      dsimp only [lastPos]; split_ifs <;> omega
    -- On `[lastPos, K - 1]`, `row0Owner = 0`.
    have htail0 : ∀ c, lastPos ≤ c → c < K → row0Owner C M_ord c = 0 := by
      intro c hc1 hc2
      have h1 := hls_pos (B - 1) (by omega); have h2 := hps_add_le (B - 1) (by omega)
      have heqL := (hps_add_eq_L_iff (B - 1) (by omega)).mpr rfl
      let j := c - (B - 1) * M_ord
      have hj : j < M_ord := by omega
      have hc_eq : c = (B - 1) * M_ord + j := by omega
      rw [hc_eq, hval (B - 1) (by omega) j hj]
      dsimp only [lastPos] at hc1; dsimp only
      split_ifs at hc1 ⊢ <;> first | omega | rw [heqL, Nat.mod_self]
    -- On `[0, lastPos - 1]`, `row0Owner` is weakly monotone (`c + 1 < lastPos → row0Owner c ≤ row0Owner (c + 1)`).
    have hstep_mono : ∀ c, c + 1 < lastPos → row0Owner C M_ord c ≤ row0Owner C M_ord (c + 1) := by
      intro c hc
      have hltK : c < K := by omega
      have hlt_c1 : c + 1 < K := by omega
      rcases hstep c hltK with h | h
      · rw [Nat.mod_eq_of_lt hlt_c1] at h; omega
      · rw [Nat.mod_eq_of_lt hlt_c1] at h
        -- Could `row0Owner c = L - 1` and `row0Owner (c + 1) = 0`? Only if `c + 1 ≥ lastPos`!
        have hnot_wrap : row0Owner C M_ord c + 1 < L := by
          by_contra hge
          have heq : row0Owner C M_ord c = L - 1 := by have := hltL c hltK; omega
          have h0 : row0Owner C M_ord (c + 1) = 0 := by
            rw [h, heq, Nat.sub_add_cancel hL_pos, Nat.mod_self]
          -- Show `row0Owner x = 0` for `x < lastPos` implies `x = 0`!
          have hzero_only_0 : ∀ x < lastPos, row0Owner C M_ord x = 0 → x = 0 := by
            intro x hx hx0
            set s := x / M_ord; set j := x % M_ord
            have hs : s < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have hj : j < M_ord := Nat.mod_lt x hM_pos
            have hx_eq : x = s * M_ord + j := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x M_ord).symm
            have h1 := hls_pos s hs; have h2 := hps_add_le s hs
            rw [hx_eq, hval s hs j hj] at hx0; dsimp only at hx0
            have hps_pos_of_gt : 0 < s → 0 < arcPref C.arcs s := fun hspos => by
              have hmono := arcPref_mono C.arcs (s₁ := 1) (s₂ := s) hspos
              rw [arcPref_succ C.arcs (by omega), arcPref_zero] at hmono
              have := hls_pos 0 (by omega); omega
            by_cases hs_last : s = B - 1
            · have heqL := (hps_add_eq_L_iff s hs).mpr hs_last
              have hps_pos := hps_pos_of_gt (by omega)
              have hU_eq : (U[s]'hs).2 = (U[B - 1]'(by omega)).2 := by congr 1; exact list_getElem_eq_of_eq _ _ hs_last
              have hls_eq : (C.arcs[s]'(harcs_B.symm ▸ hs)).length = (C.arcs[B - 1]'(by omega)).length := by
                congr 1; exact list_getElem_eq_of_eq _ _ hs_last
              dsimp only [lastPos] at hx
              rw [hU_eq, hls_eq] at hx0
              rw [hx_eq, hs_last] at hx
              split_ifs at hx hx0 <;> omega
            · have hlt_sum : arcPref C.arcs s + (C.arcs[s]'(harcs_B.symm ▸ hs)).length < L := by
                have := (hps_add_eq_L_iff s hs).not.mpr hs_last; omega
              rw [Nat.mod_eq_of_lt hlt_sum] at hx0
              by_cases hs0 : s = 0
              · have hhead : (U[s]'hs).2 = true := by
                  have := surfaceWordToPaired_head_true hW
                  simpa [U, hs0] using this
                have hps0 : arcPref C.arcs s = 0 := by rw [hs0]; rfl
                rw [hs0, Nat.zero_mul, Nat.zero_add] at hx_eq
                simp only [hhead, ↓reduceIte, hps0, Nat.zero_add] at hx0
                split_ifs at hx0 <;> omega
              · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
                have hps_pos := hps_pos_of_gt hs_pos
                split_ifs at hx0 <;> omega
          have := hzero_only_0 (c + 1) hc h0; omega
        rw [h, Nat.mod_eq_of_lt hnot_wrap]; omega
    have hmono_le : ∀ a b, a ≤ b → b < lastPos → row0Owner C M_ord a ≤ row0Owner C M_ord b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact le_rfl
      | @step m hm ih => intro hlt; exact (ih (by omega)).trans (hstep_mono m hlt)
    -- Also show `row0Owner x = 0` for `x < lastPos` implies `x = 0`!
    have hzero_le : ∀ x < lastPos, row0Owner C M_ord x = 0 → ∀ c ≤ x, row0Owner C M_ord c = 0 := by
      intro x hx hx0 c hcx
      have := hmono_le c x hcx hx; omega
    intro c₁ c₂ h12 h2K heq
    by_cases h2_lt : c₂ < lastPos
    · left; intro c hc1 hc2
      have hA := hmono_le c₁ c hc1 (by omega)
      have hB := hmono_le c c₂ hc2 h2_lt
      omega
    · have h0_2 : row0Owner C M_ord c₂ = 0 := htail0 c₂ (by omega) h2K
      have h0_1 : row0Owner C M_ord c₁ = 0 := heq.trans h0_2
      by_cases h1_lt : c₁ < lastPos
      · right; exact ⟨h0_1, hzero_le c₁ h1_lt h0_1, fun c hc1 hc2 => htail0 c (by omega) hc2⟩
      · left; intro c hc1 hc2; rw [h0_1]; exact htail0 c (by omega) (by omega)
  exact ⟨hltL, hstep, hcolRep_all, hcolRep_mono, fun m hm hm1 => ⟨(hcolRep_pos m hm hm1).1, (hcolRep_pos m hm hm1).2.1⟩, hfib⟩

/-- In `surfaceWordToPaired W`, the earlier occurrence `s₁ < s₂` of every label has sign `true`. -/
private lemma surfaceWordToPaired_fst_true (W : SurfaceWord)
    (s₁ s₂ : Fin (surfaceWordToPaired W).length) (hlt : s₁ < s₂)
    (hlab : ((surfaceWordToPaired W)[s₁.1]'s₁.2).1 = ((surfaceWordToPaired W)[s₂.1]'s₂.2).1) :
    ((surfaceWordToPaired W)[s₁.1]'s₁.2).2 = true := by
  have hge_lab : ∀ (W'' : SurfaceWord) (k'' : ℕ) (x : PLetter),
      x ∈ surfaceWordToPairedAux W'' k'' → k'' ≤ x.1 := by
    intro W''; induction W'' with
    | nil => intro _ _ h; simp [surfaceWordToPairedAux] at h
    | cons l' r' ih' =>
      intro k'' x hx; cases l' <;> simp only [surfaceWordToPairedAux, List.mem_cons] at hx
      · rcases hx with rfl | rfl | rfl | rfl | hx <;> first | omega | (have := ih' (k'' + 2) x hx; omega)
      · rcases hx with rfl | rfl | hx <;> first | omega | (have := ih' (k'' + 1) x hx; omega)
  have haux : ∀ (W' : SurfaceWord) (k' : ℕ) (a b : Fin (surfaceWordToPairedAux W' k').length),
      a < b → ((surfaceWordToPairedAux W' k')[a.1]'a.2).1 = ((surfaceWordToPairedAux W' k')[b.1]'b.2).1 →
      ((surfaceWordToPairedAux W' k')[a.1]'a.2).2 = true := by
    intro W'; induction W' with
    | nil => intro _ a; exact Fin.elim0 a
    | cons l rest ih =>
      intro k' a b hab hlb
      have hlt' : a.1 < b.1 := hab
      cases l with
      | crosscap =>
        by_cases ha : a.1 < 2
        · have : a.1 = 0 ∨ a.1 = 1 := by omega
          rcases this with h | h <;> simp [surfaceWordToPairedAux, h]
        · have ha' : a.1 - 2 < (surfaceWordToPairedAux rest (k' + 1)).length := by
            have := a.2; simp [surfaceWordToPairedAux] at this; omega
          have hb' : b.1 - 2 < (surfaceWordToPairedAux rest (k' + 1)).length := by
            have := b.2; simp [surfaceWordToPairedAux] at this; omega
          have hga := list_getElem_cons2 _ _ (surfaceWordToPairedAux rest (k' + 1)) a.2 ha
          have hgb := list_getElem_cons2 _ _ (surfaceWordToPairedAux rest (k' + 1)) b.2 (by omega)
          change (surfaceWordToPairedAux (.crosscap :: rest) k')[a.1]'a.2 = _ at hga
          change (surfaceWordToPairedAux (.crosscap :: rest) k')[b.1]'b.2 = _ at hgb
          rw [hga] at hlb ⊢; rw [hgb] at hlb
          exact ih (k' + 1) ⟨a.1 - 2, ha'⟩ ⟨b.1 - 2, hb'⟩ (Fin.mk_lt_mk.mpr (by omega)) hlb
      | handle =>
        by_cases ha : a.1 < 4
        · by_cases hb : b.1 < 4
          · have : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
            have : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by omega
            rcases ‹a.1 = 0 ∨ _› with h1 | h1 | h1 | h1 <;> rcases ‹b.1 = 0 ∨ _› with h2 | h2 | h2 | h2 <;>
              simp [surfaceWordToPairedAux, h1, h2] at hlb ⊢ <;> omega
          · exfalso
            have h1 : ((surfaceWordToPairedAux (.handle :: rest) k')[a.1]'a.2).1 ≤ k' + 1 := by
              have : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
              rcases this with h | h | h | h <;> simp [surfaceWordToPairedAux, h]
            have hb' : b.1 - 4 < (surfaceWordToPairedAux rest (k' + 2)).length := by
              have := b.2; simp [surfaceWordToPairedAux] at this; omega
            have hgb := list_getElem_cons4 _ _ _ _ (surfaceWordToPairedAux rest (k' + 2)) b.2 hb
            change (surfaceWordToPairedAux (.handle :: rest) k')[b.1]'b.2 = _ at hgb
            have h2 := hge_lab rest (k' + 2) _ (hgb ▸ List.getElem_mem hb')
            omega
        · have ha' : a.1 - 4 < (surfaceWordToPairedAux rest (k' + 2)).length := by
            have := a.2; simp [surfaceWordToPairedAux] at this; omega
          have hb' : b.1 - 4 < (surfaceWordToPairedAux rest (k' + 2)).length := by
            have := b.2; simp [surfaceWordToPairedAux] at this; omega
          have hga := list_getElem_cons4 _ _ _ _ (surfaceWordToPairedAux rest (k' + 2)) a.2 ha
          have hgb := list_getElem_cons4 _ _ _ _ (surfaceWordToPairedAux rest (k' + 2)) b.2 (by omega)
          change (surfaceWordToPairedAux (.handle :: rest) k')[a.1]'a.2 = _ at hga
          change (surfaceWordToPairedAux (.handle :: rest) k')[b.1]'b.2 = _ at hgb
          rw [hga] at hlb ⊢; rw [hgb] at hlb
          exact ih (k' + 2) ⟨a.1 - 4, ha'⟩ ⟨b.1 - 4, hb'⟩ (Fin.mk_lt_mk.mpr (by omega)) hlb
  exact haux W 0 s₁ s₂ hlt hlab

/-- Every index `s` in `surfaceWordToPaired W` has a distinct partner `s' ≠ s` with the same label. -/
private lemma surfaceWordToPaired_partner (W : SurfaceWord)
    (s : Fin (surfaceWordToPaired W).length) :
    ∃ s' : Fin (surfaceWordToPaired W).length, s' ≠ s ∧
      ((surfaceWordToPaired W)[s.1]'s.2).1 = ((surfaceWordToPaired W)[s'.1]'s'.2).1 := by
  let U := surfaceWordToPaired W
  have hpaired : IsPaired U := surfaceWordToPaired_isPaired W
  have hcnt := hpaired (U[s.1]'s.2).1
  have hpos : 0 < countLab U (U[s.1]'s.2).1 := countLab_pos_of_mem (List.getElem_mem s.2)
  have h2 : countLab U (U[s.1]'s.2).1 = 2 := by omega
  have hcard : (Finset.univ.filter fun t : Fin U.length => (U[t.1]'t.2).1 = (U[s.1]'s.2).1).card = 2 := by
    have hcount_eq : ∀ (l : List PLetter) (lab : ℕ),
        countLab l lab = (Finset.univ.filter fun t : Fin l.length => (l[t.1]'t.2).1 = lab).card := by
      intro l lab; induction l with
      | nil => simp [countLab]
      | cons x rest ihr =>
        rw [countLab_cons, ihr]
        have heq : (Finset.univ.filter fun t : Fin (x :: rest).length => ((x :: rest)[t.1]'t.2).1 = lab).card =
            (if x.1 = lab then 1 else 0) +
            (Finset.univ.filter fun t : Fin rest.length => (rest[t.1]'t.2).1 = lab).card := by
          let f : Option (Fin rest.length) ≃ Fin (x :: rest).length :=
            { toFun := fun o => match o with | none => ⟨0, by simp⟩ | some t => ⟨t.1 + 1, by simp⟩
              invFun := fun t => if h0 : t.1 = 0 then none else some ⟨t.1 - 1, by have := t.2; simp at this; omega⟩
              left_inv := fun o => by cases o <;> simp
              right_inv := fun t => by by_cases h0 : t.1 = 0 <;> (ext; simp [h0]; try omega) }
          have hbij := Finset.card_bij (s := (Finset.univ.filter fun o : Option (Fin rest.length) =>
              ((x :: rest)[(f o).1]'(f o).2).1 = lab))
            (t := Finset.univ.filter fun t : Fin (x :: rest).length => ((x :: rest)[t.1]'t.2).1 = lab)
            (i := fun o _ => f o) (fun o ho => by simpa using ho) (fun a _ b _ h => f.injective h)
            (fun t ht => ⟨f.symm t, by simpa using ht, by simp⟩)
          rw [← hbij]
          have hsplit : (Finset.univ.filter fun o : Option (Fin rest.length) =>
              ((x :: rest)[(f o).1]'(f o).2).1 = lab) =
              (if x.1 = lab then {none} else ∅) ∪
              (Finset.univ.filter fun t : Fin rest.length => (rest[t.1]'t.2).1 = lab).map
                ⟨some, Option.some_injective _⟩ := by
            ext o
            cases o with
            | none => simp [f]; split_ifs <;> simp [*]
            | some t => simp [f]; split_ifs <;> simp
          rw [hsplit, Finset.card_union_of_disjoint (by split_ifs <;> simp)]
          simp [Finset.card_map]; split_ifs <;> simp
        rw [heq]
    rw [← hcount_eq U (U[s.1]'s.2).1, h2]
  have hs_mem : s ∈ Finset.univ.filter fun t : Fin U.length => (U[t.1]'t.2).1 = (U[s.1]'s.2).1 := by simp
  have hne_er : ((Finset.univ.filter fun t : Fin U.length => (U[t.1]'t.2).1 = (U[s.1]'s.2).1).erase s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hs_mem, hcard]; omega
  obtain ⟨s', hs'⟩ := hne_er
  rw [Finset.mem_erase, Finset.mem_filter] at hs'
  exact ⟨s', hs'.1, hs'.2.2.symm⟩

/-- Exact formula for `row0Owner` at `s * M_ord + j` (`s < U.length`, `j < M_ord`). -/
private lemma row0Owner_at {M : Map} {U : List PLetter} (C : CutData M U) {M_ord : ℕ}
    (s : Fin U.length) {j : ℕ} (hj : j < M_ord) :
    row0Owner C M_ord (s.1 * M_ord + j) =
      let ps := arcPref C.arcs s.1
      let ls := (C.arcs[s.1]'(C.harcs_len.symm ▸ s.2)).length
      if (U[s.1]'s.2).2 then (if j < ls then ps + j else (ps + ls) % C.bCycle.length)
      else (if j < M_ord - ls then ps
        else if j < M_ord - 1 then ps + (j + ls + 1 - M_ord)
        else (ps + ls) % C.bCycle.length) := by
  have hdiv : (s.1 * M_ord + j) / M_ord = s.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (s.1 * M_ord + j) % M_ord = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [row0Owner, hdiv, hmod, s.2, ↓reduceDIte]

/-- For every cut-graph flag `w` (`C.K w = true`), `slitInl w` and `slitInl (M.t2 w)` lie at
boundary vertices of `C.slitMap` realized by a matched pair of columns in `surfaceWordPairs W M_ord`. -/
private lemma cutData_K_bdry_match {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {M_ord : ℕ}
    (hM_ord : C.bCycle.length + 2 ≤ M_ord) (w : Fin M.F) (hw : C.K w = true) :
    let U := surfaceWordToPaired W
    let D := C.slitMap
    let L := C.bCycle.length
    let inrAt : Fin L → Fin D.F := fun i =>
      slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[i.1]'i.2, C.hcycle_K _ (List.getElem_mem i.2)⟩
    ∃ (s : Fin U.length) (j : ℕ) (_hj : j < M_ord) (hm1 : row0Owner C M_ord (s.1 * M_ord + j) < L),
      D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 w)
        (inrAt ⟨row0Owner C M_ord (s.1 * M_ord + j), hm1⟩) ∧
      ∃ (s' : Fin U.length) (j' : ℕ) (_hj' : j' < M_ord) (hm2 : row0Owner C M_ord (s'.1 * M_ord + j') < L),
        D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 w))
          (inrAt ⟨row0Owner C M_ord (s'.1 * M_ord + j'), hm2⟩) ∧
        ((s.1 * M_ord + j, s'.1 * M_ord + j') ∈ surfaceWordPairs W M_ord ∨
         (s'.1 * M_ord + j', s.1 * M_ord + j) ∈ surfaceWordPairs W M_ord) ∧
        s.1 * M_ord + j ≠ s'.1 * M_ord + j' := by
  intro U D L inrAt
  have hB2 : 2 ≤ U.length := by simpa [U, surfaceWordToPaired_length] using surfaceWord_blockCount_ge_two hW
  have harcs_U : C.arcs.length = U.length := C.harcs_len
  have hL_def : L = C.arcs.flatten.length := rfl
  have hL_pos : 0 < L := by
    have h0 : 0 < C.arcs.length := by omega
    have hne := C.harcs_ne (C.arcs[0]'h0) (List.getElem_mem h0)
    have hlen : 1 ≤ (C.arcs[0]'h0).length := List.length_pos_of_ne_nil hne
    have hle := arcPref_mono C.arcs (s₁ := 1) (s₂ := C.arcs.length) (by omega)
    rw [arcPref_succ C.arcs h0, arcPref_zero, arcPref_all] at hle; omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) hM_ord
  have hcol_lt_U : ∀ (s : Fin U.length) {j : ℕ}, j < M_ord → s.1 * M_ord + j < U.length * M_ord := fun s _ hj => by
    have : s.1 * M_ord + M_ord ≤ U.length * M_ord := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord s.2
    omega
  have hmatch_pair : ∀ (s₁ s₂ : Fin U.length), s₁ < s₂ → (U[s₁.1]'s₁.2).1 = (U[s₂.1]'s₂.2).1 →
      ∀ j < M_ord,
        let c₁ := s₁.1 * M_ord + j
        let c₂ := if (U[s₁.1]'s₁.2).2 = (U[s₂.1]'s₂.2).2 then s₂.1 * M_ord + j else s₂.1 * M_ord + (M_ord - 1 - j)
        (c₁, c₂) ∈ surfaceWordPairs W M_ord ∧ c₁ ≠ c₂ := by
    intro s₁ s₂ hlt hlab j hj c₁ c₂
    refine ⟨?_, ?_⟩
    · rw [surfaceWordPairs, surfaceWordPairsAux_iff W M_ord 0 0 (by omega)]
      refine ⟨s₁, s₂, hlt, hlab, j, hj, ?_⟩
      by_cases hs : (U[s₁.1]'s₁.2).2 = (U[s₂.1]'s₂.2).2
      · left; exact ⟨hs, by simp [c₁, c₂, hs]⟩
      · right; exact ⟨hs, by simp [c₁, c₂, hs]⟩
    · have : s₁.1 < s₂.1 := hlt
      have : s₁.1 * M_ord + M_ord ≤ s₂.1 * M_ord := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord this
      dsimp only [c₁, c₂]; split_ifs <;> omega
  have hsame_inl_inr : ∀ (u : Fin M.F) (hu : C.K u = true),
      D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 u) (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨u, hu⟩) := fun u hu => by
    rw [← slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 hu]; exact D.sameVertex_t2 _
  have hsame_inl_t0 : ∀ (i : ℕ) (hi : i < L),
      D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (C.bCycle[i]'hi)))
        (inrAt ⟨(i + 1) % L, Nat.mod_lt _ hL_pos⟩) := fun i hi => by
    have huK : C.K (C.bCycle[i]'hi) = true := C.hcycle_K _ (List.getElem_mem hi)
    have ht0K : C.K (M.t0 (C.bCycle[i]'hi)) = true := by rw [C.hKt0]; exact huK
    have h1 := hsame_inl_inr (M.t0 (C.bCycle[i]'hi)) ht0K
    have h2 : D.SameVertex (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨M.t0 (C.bCycle[i]'hi), ht0K⟩)
        (inrAt ⟨(i + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
      have hst := C.hcycle_step ⟨i, hi⟩
      change D.t1 (D.t0 (inrAt ⟨i, hi⟩)) = inrAt ⟨(i + 1) % L, Nat.mod_lt _ hL_pos⟩ at hst
      rw [slit_t0_inr] at hst
      rw [← hst]; exact D.sameVertex_t1 _
    exact h1.trans h2
  have hpair_match : ∀ (s₁ s₂ : Fin U.length) (hlt : s₁ < s₂)
      (hlab : (U[s₁.1]'s₁.2).1 = (U[s₂.1]'s₂.2).1)
      (r : ℕ) (hr : r < (C.arcs[s₁.1]'(C.harcs_len.symm ▸ s₁.2)).length),
      let hs1 := C.harcs_len.symm ▸ s₁.2
      let u := (C.arcs[s₁.1]'hs1)[r]'hr
      let sameS := (U[s₁.1]'s₁.2).2 = (U[s₂.1]'s₂.2).2
      let j1 := r
      let j2 := if sameS then r else M_ord - 1 - r
      let j1' := r + 1
      let j2' := if sameS then r + 1 else M_ord - 1 - (r + 1)
      have hA1_le : (C.arcs[s₁.1]'hs1).length ≤ L := by
        have h := arcPref_mono C.arcs (s₁ := s₁.1 + 1) (s₂ := C.arcs.length) (by have := C.harcs_len; omega)
        rw [arcPref_succ C.arcs hs1, arcPref_all] at h; omega
      (D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 u)
          (inrAt ⟨row0Owner C M_ord (s₁.1 * M_ord + j1), hrow_spec.1 _ (hcol_lt_U s₁ (by omega))⟩) ∧
       D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 u))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + j2), hrow_spec.1 _ (hcol_lt_U s₂ (by dsimp [j2]; split_ifs <;> omega))⟩) ∧
       (s₁.1 * M_ord + j1, s₂.1 * M_ord + j2) ∈ surfaceWordPairs W M_ord ∧
       s₁.1 * M_ord + j1 ≠ s₂.1 * M_ord + j2) ∧
      (D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 u))
          (inrAt ⟨row0Owner C M_ord (s₁.1 * M_ord + j1'), hrow_spec.1 _ (hcol_lt_U s₁ (by omega))⟩) ∧
       D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (M.t0 u)))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + j2'), hrow_spec.1 _ (hcol_lt_U s₂ (by dsimp [j2']; split_ifs <;> omega))⟩) ∧
       (s₁.1 * M_ord + j1', s₂.1 * M_ord + j2') ∈ surfaceWordPairs W M_ord ∧
       s₁.1 * M_ord + j1' ≠ s₂.1 * M_ord + j2') := by
    intro s₁ s₂ hlt hlab r hr
    have hs1 : s₁.1 < C.arcs.length := C.harcs_len.symm ▸ s₁.2
    have hs2 : s₂.1 < C.arcs.length := C.harcs_len.symm ▸ s₂.2
    set A₁ := C.arcs[s₁.1]'hs1; set A₂ := C.arcs[s₂.1]'hs2
    have hA1_le_L : A₁.length ≤ L := by
      have h := arcPref_mono C.arcs (s₁ := s₁.1 + 1) (s₂ := C.arcs.length) (by omega)
      rw [arcPref_succ C.arcs hs1, arcPref_all] at h; dsimp only [A₁]; omega
    have hrM : r < M_ord := by omega
    have hr1M : r + 1 < M_ord := by omega
    have hm1 := hmatch_pair s₁ s₂ hlt hlab r hrM
    have hm2 := hmatch_pair s₁ s₂ hlt hlab (r + 1) hr1M
    have hs1_true : ((surfaceWordToPaired W)[s₁.1]'s₁.2).2 = true := surfaceWordToPaired_fst_true W s₁ s₂ hlt hlab
    obtain ⟨hidx_r, hget_r⟩ := flatten_getElem_of_arc C.arcs hs1 hr
    have huK : C.K (A₁[r]'hr) = true := hget_r ▸ C.hcycle_K _ (List.getElem_mem hidx_r)
    have ht0uK : C.K (M.t0 (A₁[r]'hr)) = true := by rw [C.hKt0]; exact huK
    have ht2uK : C.K (M.t2 (A₁[r]'hr)) = true := by rw [C.hKt2]; exact huK
    have ht2t0uK : C.K (M.t2 (M.t0 (A₁[r]'hr))) = true := by rw [C.hKt2]; exact ht0uK
    have ho_s1_r : row0Owner C M_ord (s₁.1 * M_ord + r) = arcPref C.arcs s₁.1 + r := by
      rw [row0Owner_at C s₁ hrM]; dsimp only; rw [hs1_true, if_pos rfl, if_pos hr]
    have hL1 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (A₁[r]'hr))
        (inrAt ⟨row0Owner C M_ord (s₁.1 * M_ord + r), hrow_spec.1 _ (hcol_lt_U s₁ hrM)⟩) := by
      refine (hsame_inl_inr (A₁[r]'hr) huK).trans ?_
      apply congrArg (Quot.mk D.vStep); congr 1; apply Subtype.ext
      exact hget_r.symm.trans (list_getElem_eq_of_eq hidx_r _ ho_s1_r.symm)
    have ho_s1_r1 : row0Owner C M_ord (s₁.1 * M_ord + (r + 1)) = (arcPref C.arcs s₁.1 + r + 1) % L := by
      rw [row0Owner_at C s₁ hr1M]; dsimp only; rw [hs1_true, if_pos rfl]
      by_cases hr1 : r + 1 < A₁.length
      · rw [if_pos hr1]; symm; exact Nat.mod_eq_of_lt (by
          have h := arcPref_mono C.arcs (s₁ := s₁.1 + 1) (s₂ := C.arcs.length) (by omega)
          rw [arcPref_succ C.arcs hs1, arcPref_all] at h; dsimp only [A₁] at hr1; omega)
      · rw [if_neg hr1]; congr 1; dsimp only [A₁] at hr1 ⊢; omega
    have hL2 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (A₁[r]'hr)))
        (inrAt ⟨row0Owner C M_ord (s₁.1 * M_ord + (r + 1)), hrow_spec.1 _ (hcol_lt_U s₁ hr1M)⟩) := by
      have h1 := hsame_inl_t0 (arcPref C.arcs s₁.1 + r) hidx_r
      rw [hget_r] at h1
      exact h1.trans (congrArg (Quot.mk D.vStep) (congrArg inrAt (Fin.ext ho_s1_r1.symm)))
    by_cases hsign : (U[s₁.1]'s₁.2).2 = (U[s₂.1]'s₂.2).2
    · have hA2_eq : A₂ = A₁.map M.t2 := (C.hpair s₁ s₂ hlt hlab).1 hsign
      have hA2_len : A₂.length = A₁.length := by rw [hA2_eq, List.length_map]
      have hs2_true : ((surfaceWordToPaired W)[s₂.1]'s₂.2).2 = true := hsign.symm.trans hs1_true
      obtain ⟨hidx2_r, hget2_r⟩ := flatten_getElem_of_arc C.arcs hs2 (hA2_len.symm ▸ hr)
      have hA2r : A₂[r]'(hA2_len.symm ▸ hr) = M.t2 (A₁[r]'hr) := by simp only [hA2_eq, List.getElem_map]
      have ho_s2_r : row0Owner C M_ord (s₂.1 * M_ord + r) = arcPref C.arcs s₂.1 + r := by
        rw [row0Owner_at C s₂ hrM]; dsimp only; rw [hs2_true, if_pos rfl, if_pos (hA2_len.symm ▸ hr)]
      have ho_s2_r1 : row0Owner C M_ord (s₂.1 * M_ord + (r + 1)) = (arcPref C.arcs s₂.1 + r + 1) % L := by
        rw [row0Owner_at C s₂ hr1M]; dsimp only; rw [hs2_true, if_pos rfl]
        have hA2_len' : (C.arcs[s₂.1]'hs2).length = A₁.length := hA2_len
        by_cases hr1 : r + 1 < A₁.length
        · rw [if_pos (by omega)]; symm; exact Nat.mod_eq_of_lt (by
            have h := arcPref_mono C.arcs (s₁ := s₂.1 + 1) (s₂ := C.arcs.length) (by omega)
            rw [arcPref_succ C.arcs hs2, arcPref_all] at h; omega)
        · rw [if_neg (by omega)]; congr 1; omega
      have hR1 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (A₁[r]'hr)))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + r), hrow_spec.1 _ (hcol_lt_U s₂ hrM)⟩) := by
        refine (hsame_inl_inr _ ht2uK).trans ?_
        apply congrArg (Quot.mk D.vStep); congr 1; apply Subtype.ext
        exact hA2r.symm.trans (hget2_r.symm.trans (list_getElem_eq_of_eq hidx2_r _ ho_s2_r.symm))
      have hR2 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (M.t0 (A₁[r]'hr))))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + (r + 1)), hrow_spec.1 _ (hcol_lt_U s₂ hr1M)⟩) := by
        have h1 := hsame_inl_t0 (arcPref C.arcs s₂.1 + r) hidx2_r
        rw [hget2_r, hA2r, C.hM.t0_t2] at h1
        exact h1.trans (congrArg (Quot.mk D.vStep) (congrArg inrAt (Fin.ext ho_s2_r1.symm)))
      refine ⟨⟨hL1, ?_, ?_, ?_⟩, ⟨hL2, ?_, ?_, ?_⟩⟩
      · simpa [hsign] using hR1
      · simpa [hsign] using hm1.1
      · simpa [hsign] using hm1.2
      · simpa [hsign] using hR2
      · simpa [hsign] using hm2.1
      · simpa [hsign] using hm2.2
    · have hA2_eq : A₂ = (A₁.map (fun z => M.t0 (M.t2 z))).reverse := (C.hpair s₁ s₂ hlt hlab).2 hsign
      have hA2_len : A₂.length = A₁.length := by rw [hA2_eq, List.length_reverse, List.length_map]
      have hA2_len' : (C.arcs[s₂.1]'hs2).length = A₁.length := hA2_len
      have hs2_false : ((surfaceWordToPaired W)[s₂.1]'s₂.2).2 = false := by
        cases h : ((surfaceWordToPaired W)[s₂.1]'s₂.2).2
        · rfl
        · exact absurd (hs1_true.trans h.symm) hsign
      obtain ⟨hidx2_k, hget2_k⟩ := flatten_getElem_of_arc C.arcs hs2 (j := A₁.length - 1 - r) (by omega)
      have hA2k : A₂[A₁.length - 1 - r]'(by omega) = M.t0 (M.t2 (A₁[r]'hr)) := by
        simp only [hA2_eq, List.getElem_reverse, List.getElem_map, List.length_map]
        congr 2; exact list_getElem_eq_of_eq _ _ (by omega)
      have ho_s2_r : row0Owner C M_ord (s₂.1 * M_ord + (M_ord - 1 - r)) =
          (arcPref C.arcs s₂.1 + (A₁.length - 1 - r) + 1) % L := by
        rw [row0Owner_at C s₂ (by omega)]; dsimp only; rw [hs2_false, if_neg (by decide)]
        by_cases hr0 : r = 0
        · rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
        · rw [if_neg (by omega), if_pos (by omega)]
          symm; rw [Nat.mod_eq_of_lt (by
            have h := arcPref_mono C.arcs (s₁ := s₂.1 + 1) (s₂ := C.arcs.length) (by omega)
            rw [arcPref_succ C.arcs hs2, arcPref_all] at h; omega)]
          omega
      have ho_s2_r1 : row0Owner C M_ord (s₂.1 * M_ord + (M_ord - 1 - (r + 1))) =
          arcPref C.arcs s₂.1 + (A₁.length - 1 - r) := by
        rw [row0Owner_at C s₂ (by omega)]; dsimp only; rw [hs2_false, if_neg (by decide)]
        by_cases hr1 : r + 1 < A₁.length
        · rw [if_neg (by omega), if_pos (by omega)]; omega
        · rw [if_pos (by omega)]; omega
      have hR1 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (A₁[r]'hr)))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + (M_ord - 1 - r)), hrow_spec.1 _ (hcol_lt_U s₂ (by omega))⟩) := by
        have h1 := hsame_inl_t0 (arcPref C.arcs s₂.1 + (A₁.length - 1 - r)) hidx2_k
        rw [hget2_k, hA2k, C.hM.t0_t0] at h1
        exact h1.trans (congrArg (Quot.mk D.vStep) (congrArg inrAt (Fin.ext ho_s2_r.symm)))
      have hR2 : D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (M.t0 (A₁[r]'hr))))
          (inrAt ⟨row0Owner C M_ord (s₂.1 * M_ord + (M_ord - 1 - (r + 1))), hrow_spec.1 _ (hcol_lt_U s₂ (by omega))⟩) := by
        refine (hsame_inl_inr _ ht2t0uK).trans ?_
        apply congrArg (Quot.mk D.vStep); congr 1; apply Subtype.ext
        dsimp only
        rw [← C.hM.t0_t2]
        exact hA2k.symm.trans (hget2_k.symm.trans (list_getElem_eq_of_eq hidx2_k _ ho_s2_r1.symm))
      refine ⟨⟨hL1, ?_, ?_, ?_⟩, ⟨hL2, ?_, ?_, ?_⟩⟩
      · simpa [hsign] using hR1
      · simpa [hsign] using hm1.1
      · simpa [hsign] using hm1.2
      · simpa [hsign] using hR2
      · simpa [hsign] using hm2.1
      · simpa [hsign] using hm2.2
  have hfrom_mem : ∀ (u : Fin M.F), u ∈ C.bCycle →
      (∃ (s : Fin U.length) (j : ℕ) (_hj : j < M_ord) (hm1 : row0Owner C M_ord (s.1 * M_ord + j) < L),
        D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 u) (inrAt ⟨row0Owner C M_ord (s.1 * M_ord + j), hm1⟩) ∧
        ∃ (s' : Fin U.length) (j' : ℕ) (_hj' : j' < M_ord) (hm2 : row0Owner C M_ord (s'.1 * M_ord + j') < L),
          D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 u)) (inrAt ⟨row0Owner C M_ord (s'.1 * M_ord + j'), hm2⟩) ∧
          ((s.1 * M_ord + j, s'.1 * M_ord + j') ∈ surfaceWordPairs W M_ord ∨
           (s'.1 * M_ord + j', s.1 * M_ord + j) ∈ surfaceWordPairs W M_ord) ∧
          s.1 * M_ord + j ≠ s'.1 * M_ord + j') ∧
      (∃ (s : Fin U.length) (j : ℕ) (_hj : j < M_ord) (hm1 : row0Owner C M_ord (s.1 * M_ord + j) < L),
        D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 u)) (inrAt ⟨row0Owner C M_ord (s.1 * M_ord + j), hm1⟩) ∧
        ∃ (s' : Fin U.length) (j' : ℕ) (_hj' : j' < M_ord) (hm2 : row0Owner C M_ord (s'.1 * M_ord + j') < L),
          D.SameVertex (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 (M.t0 u))) (inrAt ⟨row0Owner C M_ord (s'.1 * M_ord + j'), hm2⟩) ∧
          ((s.1 * M_ord + j, s'.1 * M_ord + j') ∈ surfaceWordPairs W M_ord ∨
           (s'.1 * M_ord + j', s.1 * M_ord + j) ∈ surfaceWordPairs W M_ord) ∧
          s.1 * M_ord + j ≠ s'.1 * M_ord + j') := by
    intro u hu_mem
    obtain ⟨idx, hidx, hget_u⟩ := List.mem_iff_getElem.mp hu_mem
    obtain ⟨s0, hs0, hle, hlt_s0⟩ := exists_arc_of_idx C.arcs hidx
    let r := idx - arcPref C.arcs s0
    have hr : r < (C.arcs[s0]'hs0).length := by omega
    obtain ⟨hidx', hget'⟩ := flatten_getElem_of_arc C.arcs hs0 hr
    have hu_eq : (C.arcs[s0]'hs0)[r]'hr = u := by
      rw [← hget', list_getElem_eq_of_eq hidx' hidx (by omega)]; exact hget_u
    let s : Fin U.length := ⟨s0, C.harcs_len ▸ hs0⟩
    obtain ⟨s', hs'_ne, hlab⟩ := surfaceWordToPaired_partner W s
    have hlen_le : (C.arcs[s0]'hs0).length ≤ L := by
      have h := arcPref_mono C.arcs (s₁ := s0 + 1) (s₂ := C.arcs.length) (by omega)
      rw [arcPref_succ C.arcs hs0, arcPref_all] at h; omega
    rcases lt_or_gt_of_ne (fun h => hs'_ne (Fin.ext h.symm)) with hlt | hlt
    · have hp := hpair_match s s' hlt hlab r hr
      dsimp only at hp
      have hu_eq' : (C.arcs[s.1]'(C.harcs_len.symm ▸ s.2))[r]'hr = u := hu_eq
      rw [hu_eq'] at hp
      refine ⟨⟨s, r, by omega, _, hp.1.1, s', _, by split_ifs <;> omega, _, hp.1.2.1, Or.inl hp.1.2.2.1, hp.1.2.2.2⟩,
        ⟨s, r + 1, by omega, _, hp.2.1, s', _, by split_ifs <;> omega, _, hp.2.2.1, Or.inl hp.2.2.2.1, hp.2.2.2.2⟩⟩
    · have hs'0 : s'.1 < C.arcs.length := C.harcs_len.symm ▸ s'.2
      by_cases hsign : (U[s'.1]'s'.2).2 = (U[s.1]'s.2).2
      · have hA_eq := (C.hpair s' s hlt hlab.symm).1 hsign
        have hA_len : (C.arcs[s'.1]'hs'0).length = (C.arcs[s0]'hs0).length := by
          have := congrArg List.length hA_eq; simpa using this.symm
        have hp := hpair_match s' s hlt hlab.symm r (hA_len.symm ▸ hr)
        have hu'_eq : M.t2 ((C.arcs[s'.1]'hs'0)[r]'(hA_len.symm ▸ hr)) = u := by
          rw [← hu_eq]; change M.t2 _ = (C.arcs[s.1]'(C.harcs_len.symm ▸ s.2))[r]'hr
          simp only [hA_eq, List.getElem_map]
        have hu''_eq : (C.arcs[s'.1]'hs'0)[r]'(hA_len.symm ▸ hr) = M.t2 u := by
          rw [← hu'_eq, C.hM.t2_t2]
        simp only [hsign, ↓reduceIte] at hp
        rw [hu'_eq, hu''_eq, C.hM.t0_t2, C.hM.t2_t2] at hp
        exact ⟨⟨s, r, by omega, _, hp.1.2.1, s', r, by omega, _, hp.1.1, Or.inr hp.1.2.2.1, hp.1.2.2.2.symm⟩,
          ⟨s, r + 1, by omega, _, hp.2.2.1, s', r + 1, by omega, _, hp.2.1, Or.inr hp.2.2.2.1, hp.2.2.2.2.symm⟩⟩
      · have hA_eq := (C.hpair s' s hlt hlab.symm).2 hsign
        have hA_len : (C.arcs[s'.1]'hs'0).length = (C.arcs[s0]'hs0).length := by
          have := congrArg List.length hA_eq; simpa using this.symm
        let r' := (C.arcs[s'.1]'hs'0).length - 1 - r
        have hr' : r' < (C.arcs[s'.1]'hs'0).length := by omega
        have hp := hpair_match s' s hlt hlab.symm r' hr'
        have hu'_eq : M.t0 (M.t2 ((C.arcs[s'.1]'hs'0)[r']'hr')) = u := by
          rw [← hu_eq]; change M.t0 (M.t2 _) = (C.arcs[s.1]'(C.harcs_len.symm ▸ s.2))[r]'hr
          simp only [hA_eq, List.getElem_reverse, List.getElem_map, List.length_map]
          have hidx_eq : (C.arcs[s'.1]'hs'0).length - 1 - r = r' := rfl
          exact congrArg (fun x => M.t0 (M.t2 x)) (list_getElem_eq_of_eq _ _ hidx_eq).symm
        have ht2_1 : M.t2 (M.t0 ((C.arcs[s'.1]'hs'0)[r']'hr')) = u := by
          rw [← C.hM.t0_t2]; exact hu'_eq
        have ht0_1 : M.t0 ((C.arcs[s'.1]'hs'0)[r']'hr') = M.t2 u := by
          rw [← ht2_1, C.hM.t2_t2]
        have ht2_2 : M.t2 ((C.arcs[s'.1]'hs'0)[r']'hr') = M.t0 u := by
          rw [← hu'_eq, C.hM.t0_t0]
        have ht2_3 : (C.arcs[s'.1]'hs'0)[r']'hr' = M.t2 (M.t0 u) := by
          rw [← ht2_2, C.hM.t2_t2]
        simp only [hsign, ↓reduceIte] at hp
        rw [ht2_1, ht0_1, ht2_2, ht2_3] at hp
        exact ⟨⟨s, M_ord - 1 - (r' + 1), by omega, _, hp.2.2.1, s', r' + 1, by omega, _, hp.2.1, Or.inr hp.2.2.2.1, hp.2.2.2.2.symm⟩,
          ⟨s, M_ord - 1 - r', by omega, _, hp.1.2.1, s', r', by omega, _, hp.1.1, Or.inr hp.1.2.2.1, hp.1.2.2.2.symm⟩⟩
  rcases C.hcycle_cover w hw with ⟨hw_mem, _⟩ | ⟨_, ht0_mem⟩
  · exact (hfrom_mem w hw_mem).1
  · have h := (hfrom_mem (M.t0 w) ht0_mem).2
    rwa [C.hM.t0_t0] at h

/-- Row-0 cell list for boundary vertex `m < C.bCycle.length` in `surfaceMesh W M_ord`. -/
private def row0CellsOf {M : Map} {W : SurfaceWord} (C : CutData M (surfaceWordToPaired W))
    (M_ord : ℕ) (m : Fin C.bCycle.length) : List ℕ :=
  let K := W.blockCount * M_ord
  ((List.range K).filter fun c => row0Owner C M_ord c == m.1).map (gridVertex K 0)

private lemma mem_row0CellsOf {M : Map} {W : SurfaceWord} (C : CutData M (surfaceWordToPaired W))
    (M_ord : ℕ) (m : Fin C.bCycle.length) (u : ℕ) :
    u ∈ row0CellsOf C M_ord m ↔
      ∃ c < W.blockCount * M_ord, row0Owner C M_ord c = m.1 ∧ u = gridVertex (W.blockCount * M_ord) 0 c := by
  simp only [row0CellsOf, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨c, ⟨hc, hm⟩, rfl⟩; exact ⟨c, hc, hm, rfl⟩
  · rintro ⟨c, hc, hm, rfl⟩; exact ⟨c, ⟨hc, hm⟩, rfl⟩

private lemma row0CellsOf_connected {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {M_ord : ℕ}
    (hM_ord : C.bCycle.length + 2 ≤ M_ord) (m : Fin C.bCycle.length) :
    (surfaceMesh W M_ord).IsConnectedSet { u | u ∈ row0CellsOf C M_ord m } := by
  let G := surfaceMesh W M_ord
  let K := W.blockCount * M_ord
  have hK_eq_U : (surfaceWordToPaired W).length * M_ord = K := by
    dsimp only [K]; rw [surfaceWordToPaired_length]
  have hB2 : 2 ≤ W.blockCount := surfaceWord_blockCount_ge_two hW
  have hM_pos : 0 < M_ord := by omega
  have hK2 : 2 ≤ K := by
    have : 2 * M_ord ≤ W.blockCount * M_ord := Nat.mul_le_mul_right M_ord hB2
    dsimp only [K]; omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) hM_ord
  let c₀ := colRep C M_ord m.1 m.2
  have hc₀_lt : c₀ < K := by simpa [hK_eq_U] using (hrow_spec.2.2.1 m.1 m.2).1
  have hc₀_own : row0Owner C M_ord c₀ = m.1 := (hrow_spec.2.2.1 m.1 m.2).2
  have hmem0 : gridVertex K 0 c₀ ∈ row0CellsOf C M_ord m :=
    (mem_row0CellsOf C M_ord m _).mpr ⟨c₀, hc₀_lt, hc₀_own, rfl⟩
  refine { preconnected := ?_, nonempty := ⟨⟨gridVertex K 0 c₀, hmem0⟩⟩ }
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨cu, hcu, hmu, rfl⟩ := (mem_row0CellsOf C M_ord m u).mp hu
  obtain ⟨cv, hcv, hmv, rfl⟩ := (mem_row0CellsOf C M_ord m v).mp hv
  have hreach_interval : ∀ (a b : ℕ) (hab : a ≤ b) (hbK : b < K)
      (hall : ∀ c, a ≤ c → c ≤ b → row0Owner C M_ord c = m.1),
      (G.adj.induce { w | w ∈ row0CellsOf C M_ord m }).Reachable
        ⟨gridVertex K 0 a, (mem_row0CellsOf C M_ord m _).mpr ⟨a, lt_of_le_of_lt hab hbK, hall a le_rfl hab, rfl⟩⟩
        ⟨gridVertex K 0 b, (mem_row0CellsOf C M_ord m _).mpr ⟨b, hbK, hall b hab le_rfl, rfl⟩⟩ := by
    intro a b hab
    induction hab with
    | refl => intro _ _; exact SimpleGraph.Reachable.refl _
    | @step x hax ih =>
      intro hxK hall
      have hr1 := ih (by omega) (fun c h1 h2 => hall c h1 (by omega))
      have hadj : G.adj.Adj (gridVertex K 0 x) (gridVertex K 0 (x + 1)) :=
        cylGrid_adj_horiz (by omega) hxK
      exact hr1.trans (SimpleGraph.Adj.reachable hadj)
  have hreach_pair : ∀ (a b : ℕ) (hab : a < b) (hbK : b < K)
      (ha : row0Owner C M_ord a = m.1) (hb : row0Owner C M_ord b = m.1),
      (G.adj.induce { w | w ∈ row0CellsOf C M_ord m }).Reachable
        ⟨gridVertex K 0 a, (mem_row0CellsOf C M_ord m _).mpr ⟨a, lt_trans hab hbK, ha, rfl⟩⟩
        ⟨gridVertex K 0 b, (mem_row0CellsOf C M_ord m _).mpr ⟨b, hbK, hb, rfl⟩⟩ := by
    intro a b hab hbK ha hb
    rcases hrow_spec.2.2.2.2.2 a b hab (hK_eq_U.symm ▸ hbK) (ha.trans hb.symm) with hmid | ⟨h0, hpre, hsuf⟩
    · exact hreach_interval a b hab.le hbK (fun c h1 h2 => (hmid c h1 h2).trans ha)
    · have hm0 : m.1 = 0 := ha.symm.trans h0
      have hr1 := hreach_interval 0 a (Nat.zero_le a) (lt_trans hab hbK) (fun c _ h2 => (hpre c h2).trans hm0.symm)
      have hK1_lt_K : K - 1 < K := by omega
      have hK1_lt_U : K - 1 < (surfaceWordToPaired W).length * M_ord := hK_eq_U.symm ▸ hK1_lt_K
      have hr2 := hreach_interval b (K - 1) (by omega) hK1_lt_K
        (fun c h1 h2 => (hsuf c h1 (hK_eq_U.symm ▸ (by omega : c < K))).trans hm0.symm)
      have hwrap : (G.adj.induce { w | w ∈ row0CellsOf C M_ord m }).Adj
          ⟨gridVertex K 0 (K - 1), (mem_row0CellsOf C M_ord m _).mpr ⟨K - 1, hK1_lt_K, (hsuf (K - 1) (by omega) hK1_lt_U).trans hm0.symm, rfl⟩⟩
          ⟨gridVertex K 0 0, (mem_row0CellsOf C M_ord m _).mpr ⟨0, by omega, (hpre 0 (Nat.zero_le a)).trans hm0.symm, rfl⟩⟩ :=
        cylGrid_adj_wrap (by omega) hK2
      exact hr1.symm.trans ((SimpleGraph.Adj.reachable hwrap).symm.trans hr2.symm)
  rcases lt_trichotomy cu cv with hlt | rfl | hgt
  · exact hreach_pair cu cv hlt hcv hmu hmv
  · exact SimpleGraph.Reachable.refl _
  · exact (hreach_pair cv cu hgt hcu hmv hmu).symm

private lemma row0CellsOf_adj {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {M_ord : ℕ}
    (hL_ge2 : 2 ≤ C.bCycle.length) (hM_ord : C.bCycle.length + 2 ≤ M_ord)
    (m : Fin C.bCycle.length) :
    ∃ a ∈ row0CellsOf C M_ord m,
      ∃ b ∈ row0CellsOf C M_ord ⟨(m.1 + 1) % C.bCycle.length, Nat.mod_lt _ (by omega)⟩,
        (surfaceMesh W M_ord).adj.Adj a b := by
  let L := C.bCycle.length
  let K := W.blockCount * M_ord
  have hL_pos : 0 < L := by omega
  have hK_eq_U : (surfaceWordToPaired W).length * M_ord = K := by
    dsimp only [K]; rw [surfaceWordToPaired_length]
  have hB2 : 2 ≤ W.blockCount := surfaceWord_blockCount_ge_two hW
  have hK2 : 2 ≤ K := by
    have : 2 * M_ord ≤ W.blockCount * M_ord := Nat.mul_le_mul_right M_ord hB2
    dsimp only [K]; omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) hM_ord
  have hex_chg : ∃ c < K, row0Owner C M_ord c = m.1 ∧ row0Owner C M_ord ((c + 1) % K) ≠ m.1 := by
    by_contra hall; push Not at hall
    have hconst : ∀ d, row0Owner C M_ord ((colRep C M_ord m.1 m.2 + d) % K) = m.1 := by
      intro d; induction d with
      | zero =>
        have h := hrow_spec.2.2.1 m.1 m.2
        rw [Nat.add_zero, Nat.mod_eq_of_lt (hK_eq_U ▸ h.1)]; exact h.2
      | succ d ih =>
        have hlt : (colRep C M_ord m.1 m.2 + d) % K < K := Nat.mod_lt _ (by omega)
        have hnext := hall _ hlt ih
        rwa [show ((colRep C M_ord m.1 m.2 + d) % K + 1) % K = (colRep C M_ord m.1 m.2 + (d + 1)) % K by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]] at hnext
    let m' : Fin L := ⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
    have hm'_ne : m'.1 ≠ m.1 := by
      dsimp only [m']; by_cases h : m.1 + 1 < L
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show m.1 + 1 = L by omega, Nat.mod_self]; omega
    have h1 := hrow_spec.2.2.1 m'.1 m'.2
    have hc1 : colRep C M_ord m.1 m.2 < K := hK_eq_U ▸ (hrow_spec.2.2.1 m.1 m.2).1
    have hc2 : colRep C M_ord m'.1 m'.2 < K := hK_eq_U ▸ h1.1
    let d := (colRep C M_ord m'.1 m'.2 + K - colRep C M_ord m.1 m.2) % K
    have hd_eq : (colRep C M_ord m.1 m.2 + d) % K = colRep C M_ord m'.1 m'.2 := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show colRep C M_ord m.1 m.2 + (colRep C M_ord m'.1 m'.2 + K - colRep C M_ord m.1 m.2) =
          colRep C M_ord m'.1 m'.2 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc2]
    have hcontra := hconst d; rw [hd_eq, h1.2] at hcontra; exact hm'_ne hcontra
  obtain ⟨c, hcK, hcm, hcnext⟩ := hex_chg
  have hstep_c := hrow_spec.2.1 c (hK_eq_U.symm ▸ hcK)
  have hown_next : row0Owner C M_ord ((c + 1) % K) = (m.1 + 1) % L := by
    rcases hstep_c with h | h
    · rw [hK_eq_U, hcm] at h; exact absurd h hcnext
    · rw [hK_eq_U, hcm] at h; exact h
  refine ⟨gridVertex K 0 c, (mem_row0CellsOf C M_ord m _).mpr ⟨c, hcK, hcm, rfl⟩,
    gridVertex K 0 ((c + 1) % K),
    (mem_row0CellsOf C M_ord ⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ _).mpr
      ⟨(c + 1) % K, Nat.mod_lt _ (by omega), hown_next, rfl⟩, ?_⟩
  by_cases hlast : c + 1 < K
  · rw [Nat.mod_eq_of_lt hlast]; exact cylGrid_adj_horiz (by omega) hlast
  · have hceq : c = K - 1 := by omega
    rw [hceq, show (K - 1 + 1) % K = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
    exact cylGrid_adj_wrap (by omega) hK2

/-- 3-segment L-path in rows `1 .. L` connecting `(1, cTop k)` to `(L, jTop k)` in `surfaceMesh W M_ord`. -/
private noncomputable def lPathOf {M : Map} {W : SurfaceWord} (C : CutData M (surfaceWordToPaired W))
    (M_ord N : ℕ) (hL_pos : 0 < C.bCycle.length) (k : Fin C.bCycle.length) : List (ℕ × ℕ) :=
  let L := C.bCycle.length
  let jTop := if k.1 < L - 1 then k.1 else N
  let cTop := colRep C M_ord ((k.1 + 1) % L) (Nat.mod_lt _ hL_pos)
  ((List.range (k.1 + 1)).map fun r => (r + 1, cTop)) ++
  ((List.range (cTop + 1 - jTop)).map fun d => (k.1 + 1, jTop + d)) ++
  ((List.range (L - k.1)).map fun d => (k.1 + 1 + d, jTop))

private lemma lPathOf_spec {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {M_ord N : ℕ}
    (hL_pos : 0 < C.bCycle.length) (hN_ge : C.bCycle.length ≤ N)
    (hM_ge : C.bCycle.length + N + 2 ≤ M_ord) :
    let L := C.bCycle.length
    let K := W.blockCount * M_ord
    let jTop : ℕ → ℕ := fun k => if k < L - 1 then k else N
    let cTop : Fin L → ℕ := fun k => colRep C M_ord ((k.1 + 1) % L) (Nat.mod_lt _ hL_pos)
    (∀ k : Fin L, jTop k.1 ≤ cTop k ∧ cTop k < K) ∧
    (∀ (k : Fin L) (r c : ℕ), (r, c) ∈ lPathOf C M_ord N hL_pos k ↔
      (1 ≤ r ∧ r ≤ k.1 + 1 ∧ c = cTop k) ∨
      (r = k.1 + 1 ∧ jTop k.1 ≤ c ∧ c ≤ cTop k) ∨
      (k.1 + 1 ≤ r ∧ r ≤ L ∧ c = jTop k.1)) ∧
    (∀ (k : Fin L) {r c : ℕ}, (r, c) ∈ lPathOf C M_ord N hL_pos k → 1 ≤ r ∧ r ≤ L ∧ c < K) ∧
    (∀ (k₁ k₂ : Fin L), k₁ ≠ k₂ → ∀ r c, (r, c) ∈ lPathOf C M_ord N hL_pos k₁ → (r, c) ∈ lPathOf C M_ord N hL_pos k₂ → False) ∧
    (∀ k : Fin L, (surfaceMesh W M_ord).IsConnectedSet
      { u | ∃ p ∈ lPathOf C M_ord N hL_pos k, u = gridVertex K p.1 p.2 }) := by
  intro L K jTop cTop
  let G := surfaceMesh W M_ord
  have hK_eq_U : (surfaceWordToPaired W).length * M_ord = K := by
    dsimp only [K]; rw [surfaceWordToPaired_length]
  have hB2' : 2 ≤ W.blockCount := surfaceWord_blockCount_ge_two hW
  have hK_ge : N + 1 < K := by
    have : 2 * M_ord ≤ W.blockCount * M_ord := Nat.mul_le_mul_right M_ord hB2'
    dsimp only [K]; omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) (by omega)
  have hcolRep_zero : ∀ (m : ℕ) (hm : m < L), m = 0 → colRep C M_ord m hm = K - 1 := by
    intro m hm hm0; subst hm0; simp [colRep, hK_eq_U]
  have hj_lt_c : ∀ k : Fin L, jTop k.1 ≤ cTop k := by
    intro k
    by_cases hk : k.1 < L - 1
    · simp only [jTop, hk, ↓reduceIte, cTop, Nat.mod_eq_of_lt (by omega : k.1 + 1 < L)]
      suffices hinc : ∀ m (hm : m < L), 1 ≤ m → m ≤ colRep C M_ord m hm by
        have := hinc (k.1 + 1) (by omega) (by omega); omega
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm _
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact (hrow_spec.2.2.2.2.1 1 hm le_rfl).1
        · have h1 := ih (by omega) hmpos
          have h2 := (hrow_spec.2.2.2.1 m (by omega) (m + 1) hm hmpos (by omega)).2.1
          omega
    · have hkeq : k.1 = L - 1 := by omega
      have hmod0 : (k.1 + 1) % L = 0 := by rw [hkeq, Nat.sub_add_cancel hL_pos, Nat.mod_self]
      have hc_eq : cTop k = K - 1 := hcolRep_zero _ _ hmod0
      simp only [jTop, hk, ↓reduceIte, hc_eq]; omega
  have hc_lt_K : ∀ k : Fin L, cTop k < K := fun k =>
    hK_eq_U ▸ (hrow_spec.2.2.1 ((k.1 + 1) % L) (Nat.mod_lt _ hL_pos)).1
  have hj_strict : ∀ k₁ k₂ : Fin L, k₁.1 < k₂.1 → jTop k₁.1 < jTop k₂.1 := by
    intro k₁ k₂ h12; dsimp only [jTop]; split_ifs <;> omega
  have hc_strict : ∀ k₁ k₂ : Fin L, k₁.1 < k₂.1 → cTop k₁ < cTop k₂ := by
    intro k₁ k₂ h12
    by_cases hk2 : k₂.1 < L - 1
    · dsimp only [cTop]
      have h1 : (k₁.1 + 1) % L = k₁.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (k₂.1 + 1) % L = k₂.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hmono := (hrow_spec.2.2.2.1 (k₁.1 + 1) (by omega) (k₂.1 + 1) (by omega) (by omega) (by omega)).2.1
      simpa [h1, h2] using hmono
    · have hk2_eq : k₂.1 = L - 1 := by omega
      have hmod2 : (k₂.1 + 1) % L = 0 := by rw [hk2_eq, Nat.sub_add_cancel hL_pos, Nat.mod_self]
      have hc2 : cTop k₂ = K - 1 := hcolRep_zero _ _ hmod2
      have h1 : (k₁.1 + 1) % L = k₁.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hlt : colRep C M_ord (k₁.1 + 1) (by omega) < K - 1 :=
        hK_eq_U ▸ (hrow_spec.2.2.2.2.1 (k₁.1 + 1) (by omega) (by omega)).2
      rw [hc2]; dsimp only [cTop]; simpa [h1] using hlt
  have hmem_lPath : ∀ (k : Fin L) (r c : ℕ), (r, c) ∈ lPathOf C M_ord N hL_pos k ↔
      (1 ≤ r ∧ r ≤ k.1 + 1 ∧ c = cTop k) ∨
      (r = k.1 + 1 ∧ jTop k.1 ≤ c ∧ c ≤ cTop k) ∨
      (k.1 + 1 ≤ r ∧ r ≤ L ∧ c = jTop k.1) := by
    intro k r c; have hjc := hj_lt_c k
    dsimp only [jTop, cTop, L] at hjc ⊢
    simp only [lPathOf, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro ((⟨a, ha, hEq⟩ | ⟨a, ha, hEq⟩) | ⟨a, ha, hEq⟩)
      · cases hEq; exact Or.inl ⟨by omega, by omega, rfl⟩
      · cases hEq; exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · cases hEq; exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)
    · rintro (⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩)
      · left; left; exact ⟨r - 1, by omega, Prod.ext (by omega) rfl⟩
      · left; right; exact ⟨c - (if k.1 < C.bCycle.length - 1 then k.1 else N), by omega, Prod.ext rfl (by omega)⟩
      · right; exact ⟨r - (k.1 + 1), by omega, Prod.ext (by omega) rfl⟩
  have hlPath_bounds : ∀ (k : Fin L) {r c : ℕ}, (r, c) ∈ lPathOf C M_ord N hL_pos k → 1 ≤ r ∧ r ≤ L ∧ c < K := by
    intro k r c hm; rw [hmem_lPath] at hm
    have hck := hc_lt_K k; have hjc := hj_lt_c k
    rcases hm with ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩ <;> omega
  have hlPath_disj : ∀ (k₁ k₂ : Fin L), k₁ ≠ k₂ → ∀ r c, (r, c) ∈ lPathOf C M_ord N hL_pos k₁ →
      (r, c) ∈ lPathOf C M_ord N hL_pos k₂ → False := by
    intro k₁ k₂ hne r c h1 h2
    have hord : ∀ (a b : Fin L), a.1 < b.1 → (r, c) ∈ lPathOf C M_ord N hL_pos a →
        (r, c) ∈ lPathOf C M_ord N hL_pos b → False := by
      intro a b hab ha hb
      rw [hmem_lPath] at ha hb
      have hj := hj_strict a b hab; have hc := hc_strict a b hab
      have hja := hj_lt_c a; have hjb := hj_lt_c b
      rcases ha with ⟨_, _, rfl⟩ | ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ <;>
        rcases hb with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hord k₁ k₂ hlt h1 h2
    · exact hord k₂ k₁ hlt h2 h1
  have hlPath_conn : ∀ k : Fin L, G.IsConnectedSet { u | ∃ p ∈ lPathOf C M_ord N hL_pos k, u = gridVertex K p.1 p.2 } := by
    intro k
    have hjc := hj_lt_c k; have hck := hc_lt_K k
    have hjk : jTop k.1 < K := by omega
    let A1 : Set ℕ := { u | ∃ r, 1 ≤ r ∧ r ≤ k.1 + 1 ∧ u = gridVertex K r (cTop k) }
    let A2 : Set ℕ := { u | ∃ c, jTop k.1 ≤ c ∧ c ≤ cTop k ∧ u = gridVertex K (k.1 + 1) c }
    let A3 : Set ℕ := { u | ∃ r, k.1 + 1 ≤ r ∧ r ≤ L ∧ u = gridVertex K r (jTop k.1) }
    have hA1 : G.IsConnectedSet A1 := cylGrid_vert_seg_conn hck (by omega) (by omega)
    have hA2 : G.IsConnectedSet A2 := cylGrid_horiz_seg_conn (by omega) hjc hck
    have hA3 : G.IsConnectedSet A3 := cylGrid_vert_seg_conn hjk (by omega) (by omega)
    have h12 : G.IsConnectedSet (A1 ∪ A2) :=
      isConnectedSet_union_pt hA1 hA2 ⟨k.1 + 1, by omega, le_rfl, rfl⟩ ⟨cTop k, hjc, le_rfl, rfl⟩
    have h123 : G.IsConnectedSet ((A1 ∪ A2) ∪ A3) :=
      isConnectedSet_union_pt h12 hA3 (Or.inr ⟨jTop k.1, le_rfl, hjc, rfl⟩) ⟨k.1 + 1, le_rfl, by omega, rfl⟩
    have hset : (A1 ∪ A2) ∪ A3 = { u | ∃ p ∈ lPathOf C M_ord N hL_pos k, u = gridVertex K p.1 p.2 } := by
      ext u; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ((⟨r, h1, h2, rfl⟩ | ⟨c, h1, h2, rfl⟩) | ⟨r, h1, h2, rfl⟩)
        · exact ⟨(r, cTop k), (hmem_lPath k r (cTop k)).mpr (Or.inl ⟨h1, h2, rfl⟩), rfl⟩
        · exact ⟨(k.1 + 1, c), (hmem_lPath k (k.1 + 1) c).mpr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)), rfl⟩
        · exact ⟨(r, jTop k.1), (hmem_lPath k r (jTop k.1)).mpr (Or.inr (Or.inr ⟨h1, h2, rfl⟩)), rfl⟩
      · rintro ⟨⟨r, c⟩, hm, rfl⟩; rw [hmem_lPath] at hm
        rcases hm with ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩
        · exact Or.inl (Or.inl ⟨r, h1, h2, rfl⟩)
        · exact Or.inl (Or.inr ⟨c, h1, h2, rfl⟩)
        · exact Or.inr ⟨r, h1, h2, rfl⟩
    rwa [hset] at h123
  exact ⟨fun k => ⟨hj_lt_c k, hc_lt_K k⟩, hmem_lPath, hlPath_bounds, hlPath_disj, hlPath_conn⟩

end SurfaceWordLayout

private noncomputable def diskBranchOf {M : Map} {W : SurfaceWord}
    (C : CutData M (surfaceWordToPaired W)) {D_dart : Type} [Fintype D_dart] [DecidableEq D_dart]
    (O : OriMap D_dart) (hL_ge2 : 2 ≤ C.bCycle.length) (d : Fin C.bCycle.length → D_dart)
    (BD : DiskBookData O C.bCycle.length hL_ge2 d) (M_ord : ℕ)
    (vD : Quot (permStep O.σ)) : List ℕ := by
  classical
  let L := C.bCycle.length
  let K := W.blockCount * M_ord
  let hL_pos : 0 < L := by omega
  let bdryIdxOf (m : Fin L) : Fin L := ⟨(m.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
  exact
    ((List.finRange BD.N).filter fun k => decide (BD.vOf k = vD)).flatMap (fun k =>
      (extBookCells BD.N (L - 2) BD.Elo BD.Eup k.1).map fun p => gridVertex K (L + 1 + p.1) p.2) ++
    ((List.finRange L).filter fun m => decide (Quot.mk (permStep O.σ) (d m) = vD)).flatMap (fun m =>
      row0CellsOf C M_ord m ++ (lPathOf C M_ord BD.N hL_pos (bdryIdxOf m)).map fun p => gridVertex K p.1 p.2)

private lemma diskBranchOf_spec {M : Map} {W : SurfaceWord} (hW : W ≠ [])
    (C : CutData M (surfaceWordToPaired W)) {D_dart : Type} [Fintype D_dart] [DecidableEq D_dart]
    (O : OriMap D_dart) (hL_ge2 : 2 ≤ C.bCycle.length) (d : Fin C.bCycle.length → D_dart)
    (hd_vdist : ∀ i j : Fin C.bCycle.length, O.σ.SameCycle (d i) (d j) → i = j)
    (BD : DiskBookData O C.bCycle.length hL_ge2 d) {M_ord : ℕ}
    (hM_ge : C.bCycle.length + BD.N + 2 ≤ M_ord) :
    let G := surfaceMesh W M_ord
    (∀ vD, ∀ u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD, u < G.n) ∧
    (∀ v₁ v₂ : Quot (permStep O.σ), v₁ ≠ v₂ →
      Disjoint { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord v₁ }
        { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord v₂ }) ∧
    (∀ vD : Quot (permStep O.σ), G.IsConnectedSet { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD }) := by
  classical
  intro G
  let L := C.bCycle.length
  let N := BD.N
  let K := W.blockCount * M_ord
  have hL_pos : 0 < L := by omega
  have hN_ge : L ≤ N := BD.hN_ge
  have hB2' : 2 ≤ W.blockCount := surfaceWord_blockCount_ge_two hW
  have hK_ge : N + 1 < K := by
    have : 2 * M_ord ≤ W.blockCount * M_ord := Nat.mul_le_mul_right M_ord hB2'
    dsimp only [K]; omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) (by omega)
  let jTop : ℕ → ℕ := fun k => if k < L - 1 then k else N
  let cTop : Fin L → ℕ := fun k => colRep C M_ord ((k.1 + 1) % L) (Nat.mod_lt _ hL_pos)
  let lPath := lPathOf C M_ord N hL_pos
  have ⟨hl_jc, hmem_lPath, hlPath_bounds, hlPath_disj, hlPath_conn⟩ :=
    lPathOf_spec hW C hL_pos hN_ge hM_ge
  have hj_lt_c : ∀ k : Fin L, jTop k.1 ≤ cTop k := fun k => (hl_jc k).1
  have hc_lt_K : ∀ k : Fin L, cTop k < K := fun k => (hl_jc k).2
  let row0Cells := row0CellsOf C M_ord
  have hmem_row0 : ∀ (m : Fin L) (u : ℕ), u ∈ row0Cells m ↔
      ∃ c < K, row0Owner C M_ord c = m.1 ∧ u = gridVertex K 0 c := mem_row0CellsOf C M_ord
  have hrow0_conn : ∀ m : Fin L, G.IsConnectedSet { u | u ∈ row0Cells m } :=
    row0CellsOf_connected hW C (by omega)
  let bdryIdxOf (m : Fin L) : Fin L := ⟨(m.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
  have hbdryIdx_step : ∀ m : Fin L, ((bdryIdxOf m).1 + 1) % L = m.1 := fun m => by
    dsimp only [bdryIdxOf]
    by_cases hm0 : m.1 = 0
    · rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel hL_pos, Nat.mod_self]
    · rw [show m.1 + L - 1 = (m.1 - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m.1 - 1 < L), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt m.2]
  have hbdryIdx_inj : Function.Injective bdryIdxOf := fun m₁ m₂ h => by
    have h1 := hbdryIdx_step m₁; have h2 := hbdryIdx_step m₂
    rw [h] at h1; exact Fin.ext (h1.symm.trans h2)
  have hdiskBranch_lt : ∀ vD, ∀ u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD, u < G.n := by
    intro vD u hu
    simp only [diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, List.mem_map] at hu
    rcases hu with ⟨k, _, p, hp, rfl⟩ | ⟨m, _, hu'⟩
    · have ⟨h1, h2⟩ := extBookCells_bounds BD.hNC_lo BD.hNC_up k.2 hp
      exact gridVertex_lt (by omega) (by omega)
    · rcases hu' with h0 | ⟨p, hp, rfl⟩
      · obtain ⟨c, hc, _, rfl⟩ := (hmem_row0 m u).mp h0
        exact gridVertex_lt (by omega) hc
      · have ⟨_, h2, h3⟩ := hlPath_bounds (bdryIdxOf m) hp
        exact gridVertex_lt (by omega) h3
  have hdiskBranch_disj : ∀ v₁ v₂ : Quot (permStep O.σ), v₁ ≠ v₂ →
      Disjoint { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord v₁ }
        { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord v₂ } := by
    intro v₁ v₂ hne
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_ofPred_eq, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map] at hu1 hu2
    rcases hu1 with ⟨k₁, hk1, p₁, hp1, rfl⟩ | ⟨m₁, hm1, hu1'⟩
    · have ⟨hr1, hc1⟩ := extBookCells_bounds BD.hNC_lo BD.hNC_up k₁.2 hp1
      rcases hu2 with ⟨k₂, hk2, p₂, hp2, hEq⟩ | ⟨m₂, _, hu2'⟩
      · have ⟨hr2, hc2⟩ := extBookCells_bounds BD.hNC_lo BD.hNC_up k₂.2 hp2
        have ⟨hreq, hceq⟩ := gridVertex_inj (by omega) (by omega) hEq
        have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne (hk1.symm.trans ((congrArg BD.vOf (Fin.ext h)).trans hk2))
        have hp_eq : p₁ = p₂ := Prod.ext (by omega) hceq.symm
        exact extBookCells_disjoint BD.hNC_lo BD.hNC_up BD.hElo_ge k₁.2 k₂.2 hk_ne hp1 (hp_eq ▸ hp2)
      · rcases hu2' with h0 | ⟨p₂, hp2, hEq⟩
        · obtain ⟨c₂, hc2, _, hEq⟩ := (hmem_row0 m₂ _).mp h0
          have ⟨hreq, _⟩ := gridVertex_inj (by omega) hc2 hEq; omega
        · have ⟨_, hr2, hc2⟩ := hlPath_bounds (bdryIdxOf m₂) hp2
          have ⟨hreq, _⟩ := gridVertex_inj hc2 (by omega) hEq; omega
    · rcases hu1' with h01 | ⟨p₁, hp1, rfl⟩
      · obtain ⟨c₁, hc1, hown1, rfl⟩ := (hmem_row0 m₁ u).mp h01
        rcases hu2 with ⟨k₂, _, p₂, hp2, hEq⟩ | ⟨m₂, hm2, hu2'⟩
        · have ⟨_, hc2⟩ := extBookCells_bounds BD.hNC_lo BD.hNC_up k₂.2 hp2
          have ⟨hreq, _⟩ := gridVertex_inj (by omega) hc1 hEq; omega
        · rcases hu2' with h02 | ⟨p₂, hp2, hEq⟩
          · obtain ⟨c₂, hc2, hown2, hEq⟩ := (hmem_row0 m₂ _).mp h02
            have ⟨_, hceq⟩ := gridVertex_inj hc1 hc2 hEq
            have hm_eq : m₁ = m₂ := Fin.ext (hown1.symm.trans (hceq ▸ hown2))
            exact hne (hm1.symm.trans (hm_eq ▸ hm2))
          · have ⟨hr2, _, hc2⟩ := hlPath_bounds (bdryIdxOf m₂) hp2
            have ⟨hreq, _⟩ := gridVertex_inj hc2 hc1 hEq; omega
      · have ⟨hr1a, hr1b, hc1⟩ := hlPath_bounds (bdryIdxOf m₁) hp1
        rcases hu2 with ⟨k₂, _, p₂, hp2, hEq⟩ | ⟨m₂, hm2, hu2'⟩
        · have ⟨_, hc2⟩ := extBookCells_bounds BD.hNC_lo BD.hNC_up k₂.2 hp2
          have ⟨hreq, _⟩ := gridVertex_inj (by omega) hc1 hEq; omega
        · rcases hu2' with h02 | ⟨p₂, hp2, hEq⟩
          · obtain ⟨c₂, hc2, _, hEq⟩ := (hmem_row0 m₂ _).mp h02
            have ⟨hreq, _⟩ := gridVertex_inj hc1 hc2 hEq; omega
          · have ⟨_, _, hc2⟩ := hlPath_bounds (bdryIdxOf m₂) hp2
            have ⟨hreq, hceq⟩ := gridVertex_inj hc2 hc1 hEq
            have hm_ne : m₁ ≠ m₂ := fun h => hne (hm1.symm.trans (h ▸ hm2))
            have hp_eq : p₁ = p₂ := Prod.ext hreq.symm hceq.symm
            exact hlPath_disj (bdryIdxOf m₁) (bdryIdxOf m₂) (fun h => hm_ne (hbdryIdx_inj h))
              p₁.1 p₁.2 hp1 (hp_eq ▸ hp2)
  have hdiskBranch_conn : ∀ vD : Quot (permStep O.σ), G.IsConnectedSet { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD } := by
    intro vD
    let slotList := (List.range N).filter fun k => decide (∃ hk : k < N, BD.vOf ⟨k, hk⟩ = vD)
    have ⟨hslot_ne, hslot_Eup⟩ := BD.hEup_conn vD
    let cellSet (k : ℕ) : Set ℕ :=
      { u | ∃ p ∈ extBookCells N (L - 2) BD.Elo BD.Eup k, u = gridVertex K (L + 1 + p.1) p.2 }
    have hbook_list_conn : ∀ (l : List ℕ), l ≠ [] → (∀ k ∈ l, k < N) →
        (∀ e ∈ consecPairs' l, e ∈ BD.Eup) →
        G.IsConnectedSet { u | ∃ k ∈ l, u ∈ cellSet k } := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a rest ih =>
        intro _ hlt hcp
        cases rest with
        | nil =>
          have hset : { u | ∃ k ∈ [a], u ∈ cellSet k } = cellSet a := by ext u; simp
          rw [hset]
          exact extBookCells_connected (L' := L - 2) (h := M_ord) (k := K) (off := L + 1)
            (pairs := surfaceWordPairs W M_ord) BD.hNC_lo BD.hNC_up (by omega) (by omega) (hlt a (by simp))
        | cons b tail =>
          have hSa := extBookCells_connected (L' := L - 2) (h := M_ord) (k := K) (off := L + 1)
            (pairs := surfaceWordPairs W M_ord) BD.hNC_lo BD.hNC_up (by omega) (by omega) (hlt a (by simp))
          have hSrest := ih (by simp) (fun k hk => hlt k (List.mem_cons_of_mem a hk))
            (fun e he => hcp e (by simp [consecPairs', he]))
          obtain ⟨pa, hpa, pb, hpb, hadj⟩ := extBookCells_adj_Eup (L' := L - 2) (h := M_ord) (k := K)
            (off := L + 1) (pairs := surfaceWordPairs W M_ord) BD.hNC_lo BD.hNC_up (by omega) (by omega)
            (hcp (a, b) (by simp [consecPairs']))
          have hun := isConnectedSet_union_edge hSa hSrest ⟨pa, hpa, rfl⟩ ⟨b, by simp, pb, hpb, rfl⟩ hadj
          have hset : cellSet a ∪ { u | ∃ k ∈ b :: tail, u ∈ cellSet k } =
              { u | ∃ k ∈ a :: b :: tail, u ∈ cellSet k } := by
            ext u; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
            constructor
            · rintro (h | ⟨k, hk, h⟩)
              · exact ⟨a, Or.inl rfl, h⟩
              · exact ⟨k, Or.inr hk, h⟩
            · rintro ⟨k, rfl | hk, h⟩
              · exact Or.inl h
              · exact Or.inr ⟨k, hk, h⟩
          rwa [hset] at hun
    have hSbook_conn : G.IsConnectedSet { u | ∃ k ∈ slotList, u ∈ cellSet k } :=
      hbook_list_conn slotList hslot_ne (fun k hk => by simp [slotList] at hk; exact hk.1) hslot_Eup
    by_cases hbdry : ∃ m : Fin L, Quot.mk (permStep O.σ) (d m) = vD
    · obtain ⟨m, hm⟩ := hbdry
      have hm_uniq : ∀ m' : Fin L, Quot.mk (permStep O.σ) (d m') = vD ↔ m' = m := fun m' => by
        constructor
        · intro h; exact hd_vdist m' m (quot_permStep_eq_iff.mp (h.trans hm.symm))
        · rintro rfl; exact hm
      let kB := bdryIdxOf m
      have h0_to_lp : G.IsConnectedSet ({ u | u ∈ row0Cells m } ∪ { u | ∃ p ∈ lPath kB, u = gridVertex K p.1 p.2 }) := by
        have h1 := hrow0_conn m
        have h2 := hlPath_conn kB
        have hmemA : gridVertex K 0 (cTop kB) ∈ row0Cells m := by
          rw [hmem_row0]; refine ⟨cTop kB, hc_lt_K kB, ?_, rfl⟩
          have h := (hrow_spec.2.2.1 ((kB.1 + 1) % L) (Nat.mod_lt _ hL_pos)).2
          exact h.trans (hbdryIdx_step m)
        have hmemB : gridVertex K 1 (cTop kB) ∈ { u | ∃ p ∈ lPath kB, u = gridVertex K p.1 p.2 } :=
          ⟨(1, cTop kB), (hmem_lPath kB 1 (cTop kB)).mpr (Or.inl ⟨le_rfl, by omega, rfl⟩), rfl⟩
        exact isConnectedSet_union_edge h1 h2 hmemA hmemB (cylGrid_adj_vert (by omega) (hc_lt_K kB))
      have htop_book : gridVertex K (L + 1) (jTop kB.1) ∈ { u | ∃ k ∈ slotList, u ∈ cellSet k } := by
        by_cases hk : kB.1 < L - 1
        · have hslot_mem : kB.1 ∈ slotList := by
            simp only [slotList, List.mem_filter, List.mem_range, decide_eq_true_eq]
            refine ⟨by omega, by omega, ?_⟩
            rw [BD.hvOf_bdry ⟨kB.1, hk⟩, ← hm]
            have hst := hbdryIdx_step m
            rw [Nat.mod_eq_of_lt (by omega : kB.1 + 1 < L)] at hst
            congr 1; exact congrArg d (Fin.ext hst)
          refine ⟨kB.1, hslot_mem, (0, kB.1), ?_, by simp [jTop, hk]⟩
          rw [mem_extBookCells_iff BD.hNC_lo BD.hNC_up (by omega : kB.1 < N)]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, Nat.zero_le _⟩))))
        · have hk_eq : kB.1 = L - 1 := by omega
          have hm0 : m.1 = 0 := by
            have hst := hbdryIdx_step m
            rw [hk_eq, Nat.sub_add_cancel hL_pos, Nat.mod_self] at hst; exact hst.symm
          have hslot_mem : N - 1 ∈ slotList := by
            simp only [slotList, List.mem_filter, List.mem_range, decide_eq_true_eq]
            refine ⟨by omega, by omega, ?_⟩
            rw [BD.hvOf_zero, ← hm]; congr 1; exact congrArg d (Fin.ext hm0.symm)
          refine ⟨N - 1, hslot_mem, (0, N), ?_, by simp [jTop, hk]⟩
          rw [mem_extBookCells_iff BD.hNC_lo BD.hNC_up (by omega : N - 1 < N)]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))))
      have hlp_bot : gridVertex K L (jTop kB.1) ∈ { u | ∃ p ∈ lPath kB, u = gridVertex K p.1 p.2 } :=
        ⟨(L, jTop kB.1), (hmem_lPath kB L (jTop kB.1)).mpr (Or.inr (Or.inr ⟨by omega, le_rfl, rfl⟩)), rfl⟩
      have hun := isConnectedSet_union_edge hSbook_conn h0_to_lp htop_book (Or.inr hlp_bot)
        (cylGrid_adj_vert (h := M_ord) (k := K) (pairs := surfaceWordPairs W M_ord)
          (r := L) (c := jTop kB.1) (by omega) (by have := hj_lt_c kB; have := hc_lt_K kB; omega)).symm
      have hset : ({ u | ∃ k ∈ slotList, u ∈ cellSet k } ∪
          ({ u | u ∈ row0Cells m } ∪ { u | ∃ p ∈ lPath kB, u = gridVertex K p.1 p.2 })) =
          { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD } := by
        ext u
        simp only [Set.mem_union, Set.mem_ofPred_eq, diskBranchOf, List.mem_append, List.mem_flatMap,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map, slotList,
          List.mem_range, cellSet]
        constructor
        · rintro (⟨k, ⟨hk, _, hvk⟩, p, hp, rfl⟩ | h0 | ⟨p, hp, rfl⟩)
          · exact Or.inl ⟨⟨k, hk⟩, hvk, p, hp, rfl⟩
          · exact Or.inr ⟨m, hm, Or.inl h0⟩
          · exact Or.inr ⟨m, hm, Or.inr ⟨p, hp, rfl⟩⟩
        · rintro (⟨k, hk, p, hp, rfl⟩ | ⟨m', hm', h0 | ⟨p, hp, rfl⟩⟩)
          · exact Or.inl ⟨k.1, ⟨k.2, k.2, hk⟩, p, hp, rfl⟩
          · have hmeq := (hm_uniq m').mp hm'; subst hmeq; exact Or.inr (Or.inl h0)
          · have hmeq := (hm_uniq m').mp hm'; subst hmeq; exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
      rwa [hset] at hun
    · have hset : { u | ∃ k ∈ slotList, u ∈ cellSet k } =
          { u | u ∈ diskBranchOf C O hL_ge2 d BD M_ord vD } := by
        ext u
        simp only [Set.mem_ofPred_eq, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map, slotList, List.mem_range, cellSet]
        constructor
        · rintro ⟨k, ⟨hk, _, hvk⟩, p, hp, rfl⟩; exact Or.inl ⟨⟨k, hk⟩, hvk, p, hp, rfl⟩
        · rintro (⟨k, hk, p, hp, rfl⟩ | ⟨m', hm', _⟩)
          · exact ⟨k.1, ⟨k.2, k.2, hk⟩, p, hp, rfl⟩
          · exact absurd ⟨m', hm'⟩ hbdry
      rwa [hset] at hSbook_conn
  exact ⟨hdiskBranch_lt, hdiskBranch_disj, hdiskBranch_conn⟩

/-! ## 4. Main theorem: `cutData_hasMinor_surfaceMesh` -/

public section

/-- **Disk-to-surface-mesh embedding (Lemma 10.9 core):**
For every nonempty `SurfaceWord W` and every `CutData M (surfaceWordToPaired W)`, there exists
`M₀ ≥ 4` such that for every mesh order `M_ord ≥ M₀`, `graphOfMap M` is a minor of
`surfaceMesh W M_ord`. -/
theorem cutData_hasMinor_surfaceMesh {M : Map} {W : SurfaceWord}
    (hW : W ≠ []) (C : CutData M (surfaceWordToPaired W)) :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M_ord ≥ M₀, (graphOfMap M).HasMinor (surfaceMesh W M_ord) := by
  classical
  let U := surfaceWordToPaired W
  let D := C.slitMap
  let L := C.bCycle.length
  have hL_def : L = C.arcs.flatten.length := rfl
  have hB2 : 2 ≤ U.length := by simpa [U, surfaceWordToPaired_length] using surfaceWord_blockCount_ge_two hW
  have hL_ge2 : 2 ≤ L := by
    have hsum : ∀ (l : List (List (Fin M.F))), (∀ A ∈ l, 1 ≤ A.length) → l.length ≤ l.flatten.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h; simp only [List.length_cons, List.flatten_cons, List.length_append]
        have := h a (by simp); have := ih (fun A hA => h A (List.mem_cons_of_mem a hA)); omega
    have := hsum C.arcs (fun A hA => List.length_pos_of_ne_nil (C.harcs_ne A hA))
    have hlen : C.arcs.length = U.length := C.harcs_len; omega
  have hL_pos : 0 < L := by omega
  -- Step 1: Convert `D = C.slitMap` into a connected planar `OriMap O` with outer face `d : Fin L → D_dart`.
  have hD_ori : D.IsOrientable := Map.isOrientable_of_eulerChar_eq_two C.hS_closed C.hS_chi
  obtain ⟨c₀, hc₀⟩ := hD_ori
  let inrAt : Fin L → Fin D.F := fun i =>
    slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨C.bCycle[i.1]'i.2, C.hcycle_K _ (List.getElem_mem i.2)⟩
  let col : Fin D.F → Bool := fun z => if c₀ (inrAt ⟨0, hL_pos⟩) then c₀ z else !c₀ z
  have hcol : ∀ x, col (D.t0 x) ≠ col x ∧ col (D.t1 x) ≠ col x ∧ col (D.t2 x) ≠ col x := by
    intro x; have hx := hc₀ x; dsimp only [col]
    cases c₀ (inrAt ⟨0, hL_pos⟩) <;> simp [hx.1, hx.2.1, hx.2.2]
  have hcol_inr0 : col (inrAt ⟨0, hL_pos⟩) = true := by
    dsimp only [col]; cases c₀ (inrAt ⟨0, hL_pos⟩) <;> simp
  have hiter_bCycle : ∀ k : ℕ, D.faceStep^[k] (inrAt ⟨0, hL_pos⟩) =
      inrAt ⟨k % L, Nat.mod_lt k hL_pos⟩ := fun k => by
    have h := C.faceStep_iter_bCycle ⟨0, hL_pos⟩ k
    simpa [inrAt, D, L] using h
  have hcol_inr : ∀ i : Fin L, col (inrAt i) = true := by
    intro i
    have hiter : D.faceStep^[i.1] (inrAt ⟨0, hL_pos⟩) = inrAt i := by
      rw [hiter_bCycle i.1]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
    have hpres : ∀ m z, col (D.faceStep^[m] z) = col z := fun m z => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        change col (D.t1 (D.t0 _)) = col z
        have h1 := (hcol (D.faceStep^[m] z)).1
        have h2 := (hcol (D.t0 (D.faceStep^[m] z))).2.1
        rw [← ih]
        cases h0 : col (D.faceStep^[m] z) <;> cases h1' : col (D.t0 (D.faceStep^[m] z)) <;>
          cases h2' : col (D.t1 (D.t0 (D.faceStep^[m] z))) <;> simp_all
    have h1 := hpres i.1 (inrAt ⟨0, hL_pos⟩)
    rw [hiter] at h1
    exact h1.trans hcol_inr0
  let D_dart := { x : Fin D.F // col x = true }
  let O := D.toOriMap C.hS_closed col hcol
  have hO := D.toOriMap_spec C.hS_closed col hcol
  let d : Fin L → D_dart := fun i => ⟨inrAt i, hcol_inr i⟩
  have hd_step : ∀ i : Fin L, O.φ (d i) = d ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := by
    intro i; apply Subtype.ext
    change D.t1 (D.t2 (D.t0 (D.t2 (inrAt i)))) = inrAt ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
    rw [← C.hS_closed.t0_t2, C.hS_closed.t2_t2]
    exact C.hcycle_step i
  have hSimple := slit_isSimpleFace_inr C.hM C.K C.hKt0 C.hKt2 C.hS_closed
    ⟨C.bCycle[0]'hL_pos, C.hcycle_K _ (List.getElem_mem hL_pos)⟩
  have hfaceLen : D.faceLength (inrAt ⟨0, hL_pos⟩) = L := by
    unfold Map.faceLength
    have hper : Function.IsPeriodicPt D.faceStep L (inrAt ⟨0, hL_pos⟩) := by
      change D.faceStep^[L] (inrAt ⟨0, hL_pos⟩) = inrAt ⟨0, hL_pos⟩
      rw [hiter_bCycle L]; congr 1; exact Fin.ext (Nat.mod_self L)
    apply Nat.le_antisymm (hper.minimalPeriod_le hL_pos)
    by_contra hlt
    push Not at hlt
    have hmp_pos : 0 < Function.minimalPeriod D.faceStep (inrAt ⟨0, hL_pos⟩) :=
      Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨L, hL_pos, hper⟩)
    have heq : D.faceStep^[Function.minimalPeriod D.faceStep (inrAt ⟨0, hL_pos⟩)] (inrAt ⟨0, hL_pos⟩) =
        inrAt ⟨0, hL_pos⟩ := Function.iterate_minimalPeriod
    have h : D.faceStep^[Function.minimalPeriod D.faceStep (inrAt ⟨0, hL_pos⟩)] (inrAt ⟨0, hL_pos⟩) =
        inrAt ⟨Function.minimalPeriod D.faceStep (inrAt ⟨0, hL_pos⟩), hlt⟩ := by
      rw [hiter_bCycle]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [h] at heq
    have hsub := congrArg Subtype.val ((slitInr_inj C.hM C.K C.hKt0 C.hKt2).mp heq)
    have hinj := List.nodup_iff_injective_getElem.mp C.hcycle_nd
      (a₁ := ⟨Function.minimalPeriod D.faceStep (inrAt ⟨0, hL_pos⟩), hlt⟩) (a₂ := ⟨0, hL_pos⟩) hsub
    have := congrArg Fin.val hinj; dsimp at this; omega
  have hd_vdist : ∀ i j : Fin L, O.σ.SameCycle (d i) (d j) → i = j := by
    intro i j hsc
    rw [hO.2.2.2.2.2.1] at hsc
    have hi : D.faceStep^[i.1] (inrAt ⟨0, hL_pos⟩) = inrAt i := by
      rw [hiter_bCycle i.1]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
    have hj : D.faceStep^[j.1] (inrAt ⟨0, hL_pos⟩) = inrAt j := by
      rw [hiter_bCycle j.1]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.2)
    have h1 : D.SameVertex (D.faceStep^[i.1] (inrAt ⟨0, hL_pos⟩)) (D.faceStep^[j.1] (inrAt ⟨0, hL_pos⟩)) := by
      rwa [hi, hj]
    have hfin := hSimple.2 ⟨i.1, hfaceLen.symm ▸ i.2⟩ ⟨j.1, hfaceLen.symm ▸ j.2⟩ h1
    exact Fin.ext (Fin.mk.inj hfin)
  have hd_nobridge : ∀ i j : Fin L, O.α (d i) ≠ d j := by
    intro i j heq
    have hval := congrArg Subtype.val heq
    change D.t0 (D.t2 (inrAt i)) = inrAt j at hval
    have hsf : D.SameFace (inrAt ⟨0, hL_pos⟩) (D.t2 (inrAt i)) := by
      have h1 : D.SameFace (inrAt ⟨0, hL_pos⟩) (inrAt j) := C.single_inr_face _ _
      rw [← hval] at h1
      exact h1.trans (D.sameFace_t0 _).symm
    exact hSimple.1 (inrAt i) (C.single_inr_face _ _) hsf
  -- Step 2: Build the shifted 2-page book data on `O`!
  obtain ⟨BD⟩ := buildDiskBookData O hO.1 (hO.2.2.2.2.1.trans C.hS_chi) hL_ge2 d hd_step hd_vdist hd_nobridge
  let N := BD.N
  have hN_ge : L ≤ N := BD.hN_ge
  -- Choose `M₀ := max 4 (L + N + 2)`!
  refine ⟨max 4 (L + N + 2), le_max_left _ _, fun M_ord hM_ord => ?_⟩
  have hM_ge : L + N + 2 ≤ M_ord := le_trans (le_max_right _ _) hM_ord
  have hM_ge4 : 4 ≤ M_ord := le_trans (le_max_left _ _) hM_ord
  let G := surfaceMesh W M_ord
  let B := W.blockCount
  let K := B * M_ord
  have hB_eq : B = U.length := (surfaceWordToPaired_length W).symm
  have hB2' : 2 ≤ B := surfaceWord_blockCount_ge_two hW
  have hK_ge : N + 1 < K := by
    have : 2 * M_ord ≤ B * M_ord := Nat.mul_le_mul_right M_ord hB2'
    dsimp only [K]; omega
  have hK2 : 2 ≤ K := by omega
  have hrow_spec := row0Owner_spec hW C (M_ord := M_ord) (by omega)
  -- Steps 3–6: Disk branch sets `diskBranch vD` via `diskBranchOf_spec`!
  let row0Cells := row0CellsOf C M_ord
  have hmem_row0 : ∀ (m : Fin L) (u : ℕ), u ∈ row0Cells m ↔
      ∃ c < K, row0Owner C M_ord c = m.1 ∧ u = gridVertex K 0 c := mem_row0CellsOf C M_ord
  let diskBranch : Quot (permStep O.σ) → List ℕ := diskBranchOf C O hL_ge2 d BD M_ord
  have ⟨hdiskBranch_lt, hdiskBranch_disj, hdiskBranch_conn⟩ :=
    diskBranchOf_spec hW C O hL_ge2 d hd_vdist BD hM_ge
  -- Step 7: Project each `D`-vertex `vD : Quot (permStep O.σ)` to its `M`-vertex `projV vD : Fin (graphOfMap M).n`!
  -- Every flag of `D` is `inl x` or `inr ⟨x, _⟩`; both project to `mapVertOf M x`!
  let flagToM : Fin D.F → Fin M.F := fun z =>
    match (slitEquiv M C.K) z with
    | Sum.inl x => x
    | Sum.inr x => x.1
  have hflagToM_inl : ∀ x, flagToM (slitInl M C.hM C.K C.hKt0 C.hKt2 x) = x := fun x => by
    simp [flagToM, slitInl]
  have hflagToM_inr : ∀ x, flagToM (slitInr M C.hM C.K C.hKt0 C.hKt2 x) = x.1 := fun x => by
    simp [flagToM, slitInr]
  have hvertexStep_sameV : ∀ (n : ℕ) (x : Fin M.F), M.SameVertex x (M.vertexStep^[n] x) := fun n x => by
    induction n with
    | zero => exact M.sameVertex_refl x
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
  have hflagToM_vStep : ∀ a b : Fin D.F, D.vStep a b → M.SameVertex (flagToM a) (flagToM b) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases slit_cases C.hM C.K C.hKt0 C.hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [slit_t1_inl, hflagToM_inl, hflagToM_inl]; exact M.sameVertex_t1 u
      · rw [slit_t1_inr, hflagToM_inr, hflagToM_inr]
        exact (hvertexStep_sameV _ u.1).trans (M.sameVertex_t1 _)
    · rcases slit_cases C.hM C.K C.hKt0 C.hKt2 a with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · by_cases hu : C.K u = true
        · rw [slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 hu, hflagToM_inl, hflagToM_inr]
          exact M.sameVertex_refl u
        · rw [slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 (Bool.eq_false_iff.mpr hu), hflagToM_inl, hflagToM_inl]
          exact M.sameVertex_t2 u
      · rw [slit_t2_inr, hflagToM_inr, hflagToM_inl]; exact M.sameVertex_refl u.1
  have hflagToM_sameV : ∀ a b : Fin D.F, D.SameVertex a b → M.SameVertex (flagToM a) (flagToM b) := by
    have heqv : ∀ x y : Fin M.F, Relation.EqvGen M.SameVertex x y → M.SameVertex x y := fun x y h => by
      induction h with
      | refl _ => exact M.sameVertex_refl _
      | rel _ _ h => exact h
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    intro a b h
    exact heqv _ _ (eqvGen_map_rel (s := M.SameVertex) flagToM hflagToM_vStep (Map.sameVertex_iff_eqvGen.mp h))
  let projV : Quot (permStep O.σ) → Fin (graphOfMap M).n :=
    Quot.lift (fun a : D_dart => mapVertOf M (flagToM a.1)) (fun a b hab => by
      have h1 : D.SameVertex a.1 b.1 :=
        (hO.2.2.2.2.2.1 a b).mp (sameCycle_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hab))
      exact (mapVertOf_eq_iff M _ _).mpr (hflagToM_sameV a.1 b.1 h1))
  -- Helper: project any flag `x : Fin M.F` to a `D_dart` at the same `D`-vertex as `slitInl x`!
  let toDart : Fin D.F → D_dart := fun z =>
    if hz : col z = true then ⟨z, hz⟩
    else ⟨D.t2 z, by have := (hcol z).2.2; cases h : col z <;> simp_all⟩
  have htoDart_sameV : ∀ z : Fin D.F, D.SameVertex (toDart z).1 z := fun z => by
    by_cases hz : col z = true
    · dsimp only [toDart]; rw [dif_pos hz]; exact D.sameVertex_refl _
    · dsimp only [toDart]; rw [dif_neg hz]; exact (D.sameVertex_t2 z).symm
  have hprojV_toDart : ∀ z : Fin D.F, projV (Quot.mk (permStep O.σ) (toDart z)) = mapVertOf M (flagToM z) := fun z =>
    (mapVertOf_eq_iff M _ _).mpr (hflagToM_sameV _ _ (htoDart_sameV z))
  -- Step 8: Build `M`-branch sets `BM v := ⋃_{projV vD = v} diskBranch vD` and verify `exists_minorModel_of_branches`!
  let allVD : List (Quot (permStep O.σ)) := (List.finRange N).map BD.vOf
  let BM (v : Fin (graphOfMap M).n) : List ℕ :=
    (allVD.filter fun vD => decide (projV vD = v)).flatMap diskBranch
  have hmem_BM : ∀ (v : Fin (graphOfMap M).n) (u : ℕ), u ∈ BM v ↔
      ∃ vD : Quot (permStep O.σ), projV vD = v ∧ u ∈ diskBranch vD := by
    intro v u; simp only [BM, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨vD, ⟨_, hvD⟩, hu⟩; exact ⟨vD, hvD, hu⟩
    · rintro ⟨vD, hvD, hu⟩
      obtain ⟨k, hk⟩ := BD.hvOf_surj vD
      exact ⟨vD, ⟨by simp only [allVD, List.mem_map, List.mem_finRange, true_and]; exact ⟨k, hk⟩, hvD⟩, hu⟩
  -- Helper: any `z` with `C.K z = true` has `diskBranch (toDart (inl z))` and `diskBranch (toDart (inl (M.t2 z)))`
  -- bridged by a matching edge in `surfaceWordPairs W M_ord` (via `cutData_K_bdry_match`)!
  have hcol_lt_U : ∀ (s : Fin U.length) {j : ℕ}, j < M_ord → s.1 * M_ord + j < U.length * M_ord := fun s _ hj => by
    have : s.1 * M_ord + M_ord ≤ U.length * M_ord := by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M_ord s.2
    omega
  have ht2_bridge : ∀ (z : Fin M.F), C.K z = true →
      let v1 := Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 z))
      let v2 := Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 z)))
      v1 = v2 ∨ ∃ a ∈ diskBranch v1, ∃ b ∈ diskBranch v2, G.adj.Adj a b := by
    intro z hKz v1 v2
    have hM_ord_L : C.bCycle.length + 2 ≤ M_ord := by dsimp only [L] at hM_ge; omega
    obtain ⟨s, j, hj, hm1, hsv1, s', j', hj', hm2, hsv2, hmem_p, hne_c⟩ :=
      cutData_K_bdry_match hW C hM_ord_L z hKz
    right
    set c1 := s.1 * M_ord + j; set c2 := s'.1 * M_ord + j'
    have hc1_lt : c1 < K := by simpa [K, hB_eq] using hcol_lt_U s hj
    have hc2_lt : c2 < K := by simpa [K, hB_eq] using hcol_lt_U s' hj'
    let m1 : Fin L := ⟨row0Owner C M_ord c1, hm1⟩
    let m2 : Fin L := ⟨row0Owner C M_ord c2, hm2⟩
    have hv1_eq : v1 = Quot.mk (permStep O.σ) (d m1) :=
      quot_permStep_eq_iff.mpr ((hO.2.2.2.2.2.1 _ _).mpr ((htoDart_sameV _).trans hsv1))
    have hv2_eq : v2 = Quot.mk (permStep O.σ) (d m2) :=
      quot_permStep_eq_iff.mpr ((hO.2.2.2.2.2.1 _ _).mpr ((htoDart_sameV _).trans hsv2))
    have hm1_mem : gridVertex K 0 c1 ∈ diskBranch v1 := by
      simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      right; refine ⟨m1, hv1_eq.symm, Or.inl ?_⟩
      exact (hmem_row0 m1 _).mpr ⟨c1, hc1_lt, rfl, rfl⟩
    have hm2_mem : gridVertex K 0 c2 ∈ diskBranch v2 := by
      simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      right; refine ⟨m2, hv2_eq.symm, Or.inl ?_⟩
      exact (hmem_row0 m2 _).mpr ⟨c2, hc2_lt, rfl, rfl⟩
    refine ⟨gridVertex K 0 c1, hm1_mem, gridVertex K 0 c2, hm2_mem, ?_⟩
    refine ⟨fun h => hne_c (gridVertex_inj hc1_lt hc2_lt h).2, ?_⟩
    rcases hmem_p with hp | hp
    · refine ⟨(gridVertex K 0 c1, gridVertex K 0 c2), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [G, surfaceMesh, cylGridWithMatching, List.mem_append, List.mem_map]
      right; exact ⟨(c1, c2), hp, rfl⟩
    · refine ⟨(gridVertex K 0 c2, gridVertex K 0 c1), ?_, Or.inr ⟨rfl, rfl⟩⟩
      simp only [G, surfaceMesh, cylGridWithMatching, List.mem_append, List.mem_map]
      right; exact ⟨(c2, c1), hp, rfl⟩
  -- Step 10: Prove each `BM v` is connected, bounded, pairwise disjoint, and realizes all edges of `graphOfMap M`!
  have hBM_conn : ∀ v : Fin (graphOfMap M).n, G.IsConnectedSet { u | u ∈ BM v } := by
    intro v
    obtain ⟨x₀, hx₀⟩ := Quot.exists_rep (mapVertEquiv M v)
    let vD₀ := Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x₀))
    have hvD₀ : projV vD₀ = v := by
      dsimp only [vD₀]; rw [hprojV_toDart, hflagToM_inl, mapVertOf, hx₀]
      exact (mapVertEquiv M).symm_apply_apply v
    obtain ⟨⟨u₀, hu₀⟩⟩ := (hdiskBranch_conn vD₀).nonempty
    have hu₀_BM : u₀ ∈ BM v := (hmem_BM v u₀).mpr ⟨vD₀, hvD₀, hu₀⟩
    refine { preconnected := ?_, nonempty := ⟨⟨u₀, hu₀_BM⟩⟩ }
    -- Helper: lift reachability within `diskBranch vD` (`projV vD = v`) into `BM v`.
    have hlift_vD : ∀ (vD : Quot (permStep O.σ)) (hvD : projV vD = v) (a b : ℕ)
        (ha : a ∈ diskBranch vD) (hb : b ∈ diskBranch vD),
        (G.adj.induce { w | w ∈ BM v }).Reachable
          ⟨a, (hmem_BM v a).mpr ⟨vD, hvD, ha⟩⟩ ⟨b, (hmem_BM v b).mpr ⟨vD, hvD, hb⟩⟩ := by
      intro vD hvD a b ha hb
      obtain ⟨w⟩ := (hdiskBranch_conn vD).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      suffices hwalk : ∀ (p q : { u | u ∈ diskBranch vD }),
          (G.adj.induce { u | u ∈ diskBranch vD }).Walk p q →
          (G.adj.induce { w | w ∈ BM v }).Reachable
            ⟨p.1, (hmem_BM v p.1).mpr ⟨vD, hvD, p.2⟩⟩
            ⟨q.1, (hmem_BM v q.1).mpr ⟨vD, hvD, q.2⟩⟩ from hwalk ⟨a, ha⟩ ⟨b, hb⟩ w
      intro p q walk
      induction walk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p' q' _ hpq _ ihw =>
        have hpq' : (G.adj.induce { w | w ∈ BM v }).Adj
            ⟨p'.1, (hmem_BM v p'.1).mpr ⟨vD, hvD, p'.2⟩⟩
            ⟨q'.1, (hmem_BM v q'.1).mpr ⟨vD, hvD, q'.2⟩⟩ := hpq
        exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hpq') ihw
    -- Helper: for any two flags `x, y : Fin M.F` at vertex `v`, `diskBranch (toDart (inl x))`
    -- can reach `diskBranch (toDart (inl y))` inside `BM v`!
    have hflag_reach : ∀ (x y : Fin M.F) (hxv : mapVertOf M x = v) (hxy : M.SameVertex x y)
        (a : ℕ) (ha : a ∈ diskBranch (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x))))
        (b : ℕ) (hb : b ∈ diskBranch (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 y)))),
        (G.adj.induce { w | w ∈ BM v }).Reachable
          ⟨a, (hmem_BM v a).mpr ⟨Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x)),
            by rw [hprojV_toDart, hflagToM_inl]; exact hxv, ha⟩⟩
          ⟨b, (hmem_BM v b).mpr ⟨Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 y)),
            by rw [hprojV_toDart, hflagToM_inl, (mapVertOf_eq_iff M _ _).mpr hxy.symm]; exact hxv, hb⟩⟩ := by
      intro x y hxv hxy
      have hsteps := Map.sameVertex_iff_eqvGen.mp hxy
      induction hsteps with
      | refl z =>
        intro a ha b hb
        exact hlift_vD _ (by rw [hprojV_toDart, hflagToM_inl]; exact hxv) a b ha hb
      | symm x' y' h' ih =>
        intro a ha b hb
        have hx'v : mapVertOf M x' = v :=
          ((mapVertOf_eq_iff M x' y').mpr (Map.sameVertex_iff_eqvGen.mpr h')).trans hxv
        exact (ih hx'v (Map.sameVertex_iff_eqvGen.mpr h') b hb a ha).symm
      | trans x' y' z' h1 h2 ih1 ih2 =>
        intro a ha b hb
        have hy'v : mapVertOf M y' = v := ((mapVertOf_eq_iff M y' x').mpr (Map.sameVertex_iff_eqvGen.mpr h1.symm)).trans hxv
        obtain ⟨⟨c, hc⟩⟩ := (hdiskBranch_conn (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 y')))).nonempty
        exact (ih1 hxv (Map.sameVertex_iff_eqvGen.mpr h1) a ha c hc).trans
          (ih2 hy'v (Map.sameVertex_iff_eqvGen.mpr h2) c hc b hb)
      | rel x' y' hrel =>
        intro a ha b hb
        rcases hrel with rfl | rfl
        · -- `t1` step: `slitInl x'` and `slitInl (M.t1 x')` are in the SAME `D`-vertex!
          have heq_vD : Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x')) =
              Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t1 x'))) := by
            rw [quot_permStep_eq_iff, hO.2.2.2.2.2.1]
            exact ((htoDart_sameV _).trans (by rw [← slit_t1_inl]; exact D.sameVertex_t1 _)).trans (htoDart_sameV _).symm
          have hb' : b ∈ diskBranch (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x'))) :=
            heq_vD ▸ hb
          exact hlift_vD _ (by rw [hprojV_toDart, hflagToM_inl]; exact hxv) a b ha hb'
        · -- `t2` step: if `K x' = false`, same `D`-vertex; if `K x' = true`, bridged by `ht2_bridge`!
          by_cases hK : C.K x' = true
          · rcases ht2_bridge x' hK with heq_vD | ⟨a', ha', b', hb', hadj⟩
            · have hb' : b ∈ diskBranch (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x'))) :=
                heq_vD ▸ hb
              exact hlift_vD _ (by rw [hprojV_toDart, hflagToM_inl]; exact hxv) a b ha hb'
            · have hv1 : projV (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x'))) = v := by
                rw [hprojV_toDart, hflagToM_inl]; exact hxv
              have hv2 : projV (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 x')))) = v := by
                rw [hprojV_toDart, hflagToM_inl, (mapVertOf_eq_iff M _ _).mpr (M.sameVertex_t2 x').symm]; exact hxv
              have hadj' : (G.adj.induce { w | w ∈ BM v }).Adj
                  ⟨a', (hmem_BM v a').mpr ⟨_, hv1, ha'⟩⟩
                  ⟨b', (hmem_BM v b').mpr ⟨_, hv2, hb'⟩⟩ := hadj
              exact (hlift_vD _ hv1 a a' ha ha').trans
                ((SimpleGraph.Adj.reachable hadj').trans (hlift_vD _ hv2 b' b hb' hb))
          · have heq_vD : Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x')) =
                Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 x'))) := by
              rw [quot_permStep_eq_iff, hO.2.2.2.2.2.1]
              exact ((htoDart_sameV _).trans (by
                rw [← slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 (Bool.eq_false_iff.mpr hK)]; exact D.sameVertex_t2 _)).trans
                (htoDart_sameV _).symm
            have hb' : b ∈ diskBranch (Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x'))) :=
              heq_vD ▸ hb
            exact hlift_vD _ (by rw [hprojV_toDart, hflagToM_inl]; exact hxv) a b ha hb'
    -- Any `a ∈ BM v` lies in `diskBranch vD` with `projV vD = v`; every `vD` is `toDart (slitInl x)` for some `x`!
    have hvD_of_inl : ∀ vD : Quot (permStep O.σ), ∃ x : Fin M.F,
        vD = Quot.mk (permStep O.σ) (toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x)) := by
      intro vD; induction vD using Quot.ind with
      | _ a =>
        rcases slit_cases C.hM C.K C.hKt0 C.hKt2 a.1 with ⟨x, hx⟩ | ⟨x, hx⟩
        · refine ⟨x, quot_permStep_eq_iff.mpr ((hO.2.2.2.2.2.1 _ _).mpr ?_)⟩
          rw [hx]; exact (htoDart_sameV _).symm
        · refine ⟨x.1, quot_permStep_eq_iff.mpr ((hO.2.2.2.2.2.1 _ _).mpr ?_)⟩
          rw [hx]; exact ((slit_t2_inr C.hM C.K C.hKt0 C.hKt2 x) ▸ D.sameVertex_t2 _).trans (htoDart_sameV _).symm
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨vDa, hva, hau⟩ := (hmem_BM v a).mp ha
    obtain ⟨vDb, hvb, hbu⟩ := (hmem_BM v b).mp hb
    obtain ⟨xa, rfl⟩ := hvD_of_inl vDa
    obtain ⟨xb, rfl⟩ := hvD_of_inl vDb
    have hxa : mapVertOf M xa = v := by rwa [hprojV_toDart, hflagToM_inl] at hva
    have hxb : mapVertOf M xb = v := by rwa [hprojV_toDart, hflagToM_inl] at hvb
    exact hflag_reach xa xb hxa ((mapVertOf_eq_iff M xa xb).mp (hxa.trans hxb.symm)) a hau b hbu
  -- Step 11: Apply `exists_minorModel_of_branches`!
  obtain ⟨mod, hmod, _⟩ := exists_minorModel_of_branches (G := G) (graphOfMap_isValid M) BM
    (fun v u hu => by obtain ⟨vD, _, huD⟩ := (hmem_BM v u).mp hu; exact hdiskBranch_lt vD u huD)
    hBM_conn
    (fun v₁ v₂ hne => by
      rw [Set.disjoint_left]; intro u hu1 hu2
      obtain ⟨vD1, hv1, huD1⟩ := (hmem_BM v₁ u).mp hu1
      obtain ⟨vD2, hv2, huD2⟩ := (hmem_BM v₂ u).mp hu2
      have hneD : vD1 ≠ vD2 := fun h => hne (hv1.symm.trans (h ▸ hv2))
      exact Set.disjoint_left.mp (hdiskBranch_disj vD1 vD2 hneD) huD1 huD2)
    (fun j => by
      have he := List.getElem_mem j.2
      simp only [graphOfMap, List.mem_filterMap, List.mem_finRange, true_and] at he
      obtain ⟨je, hje⟩ := he
      set x := (Quot.exists_rep (mapEdgeEquiv M je)).choose
      split_ifs at hje with hne_uv
      have hj_eq : (graphOfMap M).edge j = ((mapVertOf M x).1, (mapVertOf M (M.t0 x)).1) :=
        (Option.some.inj hje).symm
      rw [hj_eq]
      have hu_lt : (mapVertOf M x).1 < (graphOfMap M).n := (mapVertOf M x).2
      have hv_lt : (mapVertOf M (M.t0 x)).1 < (graphOfMap M).n := (mapVertOf M (M.t0 x)).2
      refine ⟨hu_lt, hv_lt, ?_⟩
      -- Look at the dart `dx := toDart (slitInl x)` in `O`!
      let dx : D_dart := toDart (slitInl M C.hM C.K C.hKt0 C.hKt2 x)
      have hdx_v : projV (Quot.mk (permStep O.σ) dx) = mapVertOf M x := by
        dsimp only [dx]; rw [hprojV_toDart, hflagToM_inl]
      have hαdx_v : projV (Quot.mk (permStep O.σ) (O.α dx)) = mapVertOf M (M.t0 x) := by
        -- `O.α dx = ⟨D.t0 (D.t2 dx.1), _⟩` has `flagToM = M.t0 x` (since `dx.1` is `slitInl x` or `D.t2 (slitInl x)`!)
        have hsame_e : D.SameVertex (O.α dx).1 (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 x)) := by
          change D.SameVertex (D.t0 (D.t2 dx.1)) _
          by_cases hc : col (slitInl M C.hM C.K C.hKt0 C.hKt2 x) = true
          · dsimp only [dx, toDart]; rw [dif_pos hc, C.hS_closed.t0_t2]
            exact (D.sameVertex_t2 _).symm.trans (by rw [slit_t0_inl])
          · dsimp only [dx, toDart]; rw [dif_neg hc, C.hS_closed.t2_t2, slit_t0_inl]; exact D.sameVertex_refl _
        exact ((mapVertOf_eq_iff M _ _).mpr (hflagToM_sameV _ _ hsame_e)).trans (by rw [hflagToM_inl])
      have hnl_O : ¬ O.σ.SameCycle dx (O.α dx) := fun hsc => by
        have h1 : projV (Quot.mk (permStep O.σ) dx) = projV (Quot.mk (permStep O.σ) (O.α dx)) :=
          congrArg projV (quot_permStep_eq_iff.mpr hsc)
        rw [hdx_v, hαdx_v] at h1
        exact hne_uv (congrArg Fin.val h1)
      -- Use `BD.hEdge_cov dx hnl_O` and `row0CellsOf_adj`!
      have hM_ord_L : C.bCycle.length + 2 ≤ M_ord := by dsimp only [L] at hM_ge; omega
      rcases BD.hEdge_cov dx hnl_O with ⟨m, hbm | hbm⟩ | ⟨e, he, ha, hb, hbe | hbe⟩
      · obtain ⟨a, ha, b, hb, hadj⟩ := row0CellsOf_adj hW C hL_ge2 hM_ord_L m
        have hdm1 : Quot.mk (permStep O.σ) (d m) = Quot.mk (permStep O.σ) dx :=
          quot_permStep_eq_iff.mpr hbm.1.symm
        have hdm2 : Quot.mk (permStep O.σ) (d ⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩) =
            Quot.mk (permStep O.σ) (O.α dx) := quot_permStep_eq_iff.mpr hbm.2.symm
        have ha_mem : a ∈ BM (mapVertOf M x) := (hmem_BM _ a).mpr ⟨_, hdx_v, by
          simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact Or.inr ⟨m, hdm1, Or.inl ha⟩⟩
        have hb_mem : b ∈ BM (mapVertOf M (M.t0 x)) := (hmem_BM _ b).mpr ⟨_, hαdx_v, by
          simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact Or.inr ⟨⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩, hdm2, Or.inl hb⟩⟩
        exact ⟨a, ha_mem, b, hb_mem, hadj⟩
      · obtain ⟨a, ha, b, hb, hadj⟩ := row0CellsOf_adj hW C hL_ge2 hM_ord_L m
        have hdm1 : Quot.mk (permStep O.σ) (d m) = Quot.mk (permStep O.σ) (O.α dx) :=
          quot_permStep_eq_iff.mpr hbm.1.symm
        have hdm2 : Quot.mk (permStep O.σ) (d ⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩) =
            Quot.mk (permStep O.σ) dx := quot_permStep_eq_iff.mpr hbm.2.symm
        have ha_mem : a ∈ BM (mapVertOf M (M.t0 x)) := (hmem_BM _ a).mpr ⟨_, hαdx_v, by
          simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact Or.inr ⟨m, hdm1, Or.inl ha⟩⟩
        have hb_mem : b ∈ BM (mapVertOf M x) := (hmem_BM _ b).mpr ⟨_, hdx_v, by
          simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact Or.inr ⟨⟨(m.1 + 1) % L, Nat.mod_lt _ hL_pos⟩, hdm2, Or.inl hb⟩⟩
        exact ⟨b, hb_mem, a, ha_mem, hadj.symm⟩
      · obtain ⟨pa, hpa, pb, hpb, hadj⟩ := extBookCells_adj_Elo (L' := L - 2) (h := M_ord) (k := K)
          (off := L + 1) (pairs := surfaceWordPairs W M_ord) BD.hNC_lo BD.hNC_up (by omega) (by omega) he
        have ha_mem : gridVertex K (L + 1 + pa.1) pa.2 ∈ BM (mapVertOf M x) :=
          (hmem_BM _ _).mpr ⟨_, hdx_v, by
            simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, List.mem_map]
            exact Or.inl ⟨⟨e.1, ha⟩, hbe.1, pa, hpa, rfl⟩⟩
        have hb_mem : gridVertex K (L + 1 + pb.1) pb.2 ∈ BM (mapVertOf M (M.t0 x)) :=
          (hmem_BM _ _).mpr ⟨_, hαdx_v, by
            simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, List.mem_map]
            exact Or.inl ⟨⟨e.2, hb⟩, hbe.2, pb, hpb, rfl⟩⟩
        exact ⟨_, ha_mem, _, hb_mem, hadj⟩
      · obtain ⟨pa, hpa, pb, hpb, hadj⟩ := extBookCells_adj_Elo (L' := L - 2) (h := M_ord) (k := K)
          (off := L + 1) (pairs := surfaceWordPairs W M_ord) BD.hNC_lo BD.hNC_up (by omega) (by omega) he
        have ha_mem : gridVertex K (L + 1 + pa.1) pa.2 ∈ BM (mapVertOf M (M.t0 x)) :=
          (hmem_BM _ _).mpr ⟨_, hαdx_v, by
            simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, List.mem_map]
            exact Or.inl ⟨⟨e.1, ha⟩, hbe.1, pa, hpa, rfl⟩⟩
        have hb_mem : gridVertex K (L + 1 + pb.1) pb.2 ∈ BM (mapVertOf M x) :=
          (hmem_BM _ _).mpr ⟨_, hdx_v, by
            simp only [diskBranch, diskBranchOf, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, List.mem_map]
            exact Or.inl ⟨⟨e.2, hb⟩, hbe.2, pb, hpb, rfl⟩⟩
        exact ⟨_, hb_mem, _, ha_mem, hadj.symm⟩)
  exact ⟨mod, hmod⟩

end

end MinorDecomp
