module

public import MinorDecomp.Grid.Basic
public import MinorDecomp.Planar.Statement
import MinorDecomp.Wram.FastArithHook

/-!
# Two-page book graphs are minors of square grids

This file proves the combinatorial heart of Robertson, Seymour, and Thomas's planar-graph-in-grid
embedding (`[RST94, (1.4)]`, used in Leaf and Seymour `5.2`):

Every **2-page book graph** on `N` vertices (`0, …, N - 1`) — whose edges split into two
non-crossing chord lists `Eup` and `Elo` on `{0, …, N - 1}` — is a minor of the `N × N` grid
`grid N N` (`bookGraph_hasMinor_grid`). Note that path edges `(i, i + 1)` and the wrap-around
edge `(0, N - 1)` never cross any chord, so every Hamiltonian graph with non-crossing chords on
both sides of the cycle is covered directly.

## Proof (L-shape triangle layout)

Place vertex `v ∈ Fin N` at the diagonal cell `(v, v)` of `grid N N`.
- In the strict upper triangle (`i < j`), give `v` a horizontal arm rightward along row `v` up to
  its rightmost upper neighbor `r = rightMax Eup v` (stopping at `r - 1` unless `upMin Eup r = v`,
  in which case `v` also takes `(v, r)`), and a vertical arm upward along column `v` from
  `upMin Eup v + 1` to `v`.
- Non-crossing of `Eup` guarantees that no horizontal arm of `v` meets any vertical arm of `w ≠ v`
  (an intersection at `(v, w)` with `v < w` would witness `upMin Eup w < v < w < rightMax Eup v`,
  a crossing pair in `Eup`).
- Every chord `(a, b) ∈ Eup` (`a < b`) is realized by an edge incident to `(a, b)`:
  - if `b < rightMax Eup a`, `(a, b) ∈ B_a` is adjacent to `(a + 1, b) ∈ B_b`;
  - if `upMin Eup b < a`, `(a, b) ∈ B_b` is adjacent to `(a, b - 1) ∈ B_a`;
  - otherwise `b = rightMax Eup a` and `a = upMin Eup b`, so `(a, b) ∈ B_a` is adjacent to
    `(a + 1, b) ∈ B_b`.
- In the strict lower triangle (`i > j`), apply the transposed layout for `Elo`. The four arms of
  each vertex meet at `(v, v)`, so each branch set is connected and branch sets are pairwise
  disjoint.

The file also proves `grid_hasMinor_of_le` (`r₁ ≤ r₂ → c₁ ≤ c₂ → (grid r₁ c₁).HasMinor (grid r₂ c₂)`).
-/

namespace MinorDecomp

@[expose] public section

/-- A list of directed chords `E` on `{0, …, N - 1}` is *non-crossing* when every chord `(a, b)`
satisfies `a < b < N` and no two chords strictly interleave (`a₁ < a₂ < b₁ < b₂`). -/
def IsNonCrossing (N : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ E, e.1 < e.2 ∧ e.2 < N) ∧
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)

/-- A 2-page book graph on `N` vertices (`0, …, N - 1`) with upper chords `Eup` and lower chords
`Elo`. -/
def bookGraph (N : ℕ) (Eup Elo : List (ℕ × ℕ)) : Graph where
  n := N
  edges := Eup ++ Elo

end

/-! ## Rightmost and topmost neighbor indices -/

private def rightMax (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  E.foldl (fun acc e => if e.1 = v then max acc e.2 else acc) v

private def upMin (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  E.foldl (fun acc e => if e.2 = v then min acc e.1 else acc) v

private lemma foldl_rightMax_spec (E : List (ℕ × ℕ)) (v acc : ℕ) :
    acc ≤ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc ∧
    (∀ e ∈ E, e.1 = v → e.2 ≤ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc) ∧
    (E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc = acc ∨
      ∃ b, (v, b) ∈ E ∧ E.foldl (fun a e => if e.1 = v then max a e.2 else a) acc = b) := by
  induction E generalizing acc with
  | nil =>
    exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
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
          · right
            refine ⟨e.2, List.mem_cons_self |> fun hm => by rwa [← h1], ?_⟩
            rw [heq, max_eq_right hle2]
          · left
            rw [heq, max_eq_left hle2]
        · right
          exact ⟨b, List.mem_cons_of_mem e hbE, heq⟩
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

private lemma foldl_upMin_spec (E : List (ℕ × ℕ)) (v acc : ℕ) :
    E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc ≤ acc ∧
    (∀ e ∈ E, e.2 = v → E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc ≤ e.1) ∧
    (E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc = acc ∨
      ∃ a, (a, v) ∈ E ∧ E.foldl (fun a e => if e.2 = v then min a e.1 else a) acc = a) := by
  induction E generalizing acc with
  | nil =>
    exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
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
          · left
            rw [heq, min_eq_left hle1]
          · right
            refine ⟨e.1, List.mem_cons_self |> fun hm => by rwa [← h2], ?_⟩
            rw [heq, min_eq_right hle1]
        · right
          exact ⟨a, List.mem_cons_of_mem e haE, heq⟩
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

private lemma le_rightMax (E : List (ℕ × ℕ)) (v : ℕ) : v ≤ rightMax E v :=
  (foldl_rightMax_spec E v v).1

private lemma le_rightMax_of_mem {E : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ E) :
    b ≤ rightMax E a :=
  (foldl_rightMax_spec E a a).2.1 (a, b) h rfl

private lemma exists_mem_of_lt_rightMax {E : List (ℕ × ℕ)} {v : ℕ} (h : v < rightMax E v) :
    (v, rightMax E v) ∈ E := by
  rcases (foldl_rightMax_spec E v v).2.2 with heq | ⟨b, hb, heq⟩
  · unfold rightMax at h; omega
  · unfold rightMax; rwa [heq]

private lemma rightMax_lt {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E)
    {v : ℕ} (hv : v < N) : rightMax E v < N := by
  rcases Nat.eq_or_lt_of_le (le_rightMax E v) with heq | hlt
  · omega
  · exact (hNC.1 _ (exists_mem_of_lt_rightMax hlt)).2

private lemma upMin_le (E : List (ℕ × ℕ)) (v : ℕ) : upMin E v ≤ v :=
  (foldl_upMin_spec E v v).1

private lemma upMin_le_of_mem {E : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ E) :
    upMin E b ≤ a :=
  (foldl_upMin_spec E b b).2.1 (a, b) h rfl

private lemma exists_mem_of_upMin_lt {E : List (ℕ × ℕ)} {v : ℕ} (h : upMin E v < v) :
    (upMin E v, v) ∈ E := by
  rcases (foldl_upMin_spec E v v).2.2 with heq | ⟨a, ha, heq⟩
  · unfold upMin at h; omega
  · unfold upMin; rwa [heq]

/-! ## Arm bounds and L-shape branch lists -/

private def horizHi (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if rightMax E v = v then v
  else if upMin E (rightMax E v) = v then rightMax E v
  else rightMax E v - 1

private def vertLo (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if upMin E v = v then v else upMin E v + 1

private lemma v_le_horizHi (E : List (ℕ × ℕ)) (v : ℕ) : v ≤ horizHi E v := by
  unfold horizHi
  have hr := le_rightMax E v
  split_ifs <;> omega

private lemma horizHi_lt {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E)
    {v : ℕ} (hv : v < N) : horizHi E v < N := by
  unfold horizHi
  have hr := rightMax_lt hNC hv
  split_ifs <;> omega

private lemma vertLo_le (E : List (ℕ × ℕ)) (v : ℕ) : vertLo E v ≤ v := by
  unfold vertLo
  have hu := upMin_le E v
  split_ifs <;> omega

/-- Every cell `(i, j)` in a one-sided L-shape satisfies either `i = j = v`, or `i = v < j` with
`j ≤ horizHi E v`, or `j = v` with `vertLo E v ≤ i < v`. Two distinct vertices' one-sided
L-shapes are disjoint when `E` is non-crossing. -/
private lemma oneSide_disjoint {N : ℕ} {E : List (ℕ × ℕ)} (hNC : IsNonCrossing N E)
    {v w i j : ℕ} (hvw : v ≠ w)
    (hv : (i = v ∧ v ≤ j ∧ j ≤ horizHi E v) ∨ (j = v ∧ vertLo E v ≤ i ∧ i ≤ v))
    (hw : (i = w ∧ w ≤ j ∧ j ≤ horizHi E w) ∨ (j = w ∧ vertLo E w ≤ i ∧ i ≤ w)) :
    False := by
  have hdiag_v : i ≤ j := by
    rcases hv with ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ <;> omega
  -- Helper: horizontal arm of `a` cannot meet vertical arm of `b` with `a ≠ b`.
  have hcross : ∀ {a b : ℕ}, a ≠ b →
      a ≤ b → b ≤ horizHi E a → vertLo E b ≤ a → a ≤ b → False := by
    intro a b hab h1 h2 h3 _
    have hlt : a < b := by omega
    have hu_lt : upMin E b < a := by
      unfold vertLo at h3
      have hu := upMin_le E b
      split_ifs at h3 with h
      · omega
      · omega
    have hb_lt_r : b < rightMax E a := by
      unfold horizHi at h2
      have hr := le_rightMax E a
      split_ifs at h2 with h_eq h_up
      · omega
      · -- `upMin E (rightMax E a) = a` and `b ≤ rightMax E a`
        rcases Nat.eq_or_lt_of_le h2 with rfl | hlt'
        · omega
        · exact hlt'
      · omega
    have he1 : (upMin E b, b) ∈ E := exists_mem_of_upMin_lt (by omega)
    have he2 : (a, rightMax E a) ∈ E := exists_mem_of_lt_rightMax (by omega)
    exact hNC.2 _ he1 _ he2 ⟨hu_lt, hlt, hb_lt_r⟩
  rcases hv with ⟨rfl, hv1, hv2⟩ | ⟨rfl, hv1, hv2⟩ <;>
    rcases hw with ⟨hw0, hw1, hw2⟩ | ⟨hw0, hw1, hw2⟩
  · exact hvw hw0
  · subst hw0; exact hcross hvw hv1 hv2 hw1 hw2
  · subst hw0; exact hcross hvw.symm hw1 hw2 hv1 hv2
  · exact hvw hw0

/-- Helper: union of two connected sets sharing a vertex is connected. -/
private lemma isConnectedSet_union_of_mem {G : Graph} {S T : Set ℕ}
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
      have hstep : (G.adj.induce B).Adj ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := hab
      exact hstep.reachable.trans ih
  refine { preconnected := ?_, nonempty := ⟨⟨x, Or.inl hxS⟩⟩ }
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu_to_x : (G.adj.induce (S ∪ T)).Reachable ⟨u, hu⟩ ⟨x, Or.inl hxS⟩ := by
    rcases hu with hu | hu
    · exact hlift Set.subset_union_left (hS.preconnected ⟨u, hu⟩ ⟨x, hxS⟩)
    · exact hlift Set.subset_union_right (hT.preconnected ⟨u, hu⟩ ⟨x, hxT⟩)
  have hv_to_x : (G.adj.induce (S ∪ T)).Reachable ⟨v, hv⟩ ⟨x, Or.inl hxS⟩ := by
    rcases hv with hv | hv
    · exact hlift Set.subset_union_left (hS.preconnected ⟨v, hv⟩ ⟨x, hxS⟩)
    · exact hlift Set.subset_union_right (hT.preconnected ⟨v, hv⟩ ⟨x, hxT⟩)
  exact hu_to_x.trans hv_to_x.symm

public section

/-- **Every 2-page book graph on `N` vertices is a minor of the `N × N` grid.**

Given two non-crossing chord lists `Eup` and `Elo` on `{0, …, N - 1}`, `(bookGraph N Eup Elo)`
admits a minor model in `grid N N`. -/
theorem bookGraph_hasMinor_grid {N : ℕ} {Eup Elo : List (ℕ × ℕ)}
    (hUp : IsNonCrossing N Eup) (hLo : IsNonCrossing N Elo) :
    (bookGraph N Eup Elo).HasMinor (grid N N) := by
  have hvalid : (bookGraph N Eup Elo).IsValid := by
    intro e he
    simp only [bookGraph, List.mem_append] at he
    rcases he with he | he
    · have := hUp.1 e he; exact ⟨by change e.1 < N; omega, this.2⟩
    · have := hLo.1 e he; exact ⟨by change e.1 < N; omega, this.2⟩
  -- For each vertex `v : Fin N`, build its 4 arms meeting at `(v, v)`.
  let B : Fin N → List ℕ := fun v =>
    rowSeg N v.1 v.1 (horizHi Eup v.1) ++
    colSeg N v.1 (vertLo Eup v.1) v.1 ++
    colSeg N v.1 v.1 (horizHi Elo v.1) ++
    rowSeg N v.1 (vertLo Elo v.1) v.1
  have hmem_B : ∀ (v : Fin N) (i j : ℕ), i < N → j < N →
      (gridVertex N i j ∈ B v ↔
        (i = v.1 ∧ v.1 ≤ j ∧ j ≤ horizHi Eup v.1) ∨
        (j = v.1 ∧ vertLo Eup v.1 ≤ i ∧ i ≤ v.1) ∨
        (j = v.1 ∧ v.1 ≤ i ∧ i ≤ horizHi Elo v.1) ∨
        (i = v.1 ∧ vertLo Elo v.1 ≤ j ∧ j ≤ v.1)) := by
    intro v i j hi hj
    simp only [B, List.mem_append, mem_rowSeg_iff (v_le_horizHi Eup v.1),
      mem_colSeg_iff (vertLo_le Eup v.1), mem_colSeg_iff (v_le_horizHi Elo v.1),
      mem_rowSeg_iff (vertLo_le Elo v.1)]
    constructor
    · rintro (((⟨j', h1, h2, hEq⟩ | ⟨i', h1, h2, hEq⟩) | ⟨i', h1, h2, hEq⟩) | ⟨j', h1, h2, hEq⟩)
      · have hj' : j' < N := lt_of_le_of_lt h2 (horizHi_lt hUp v.2)
        obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj' hEq
        exact Or.inl ⟨rfl, h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := gridVertex_inj hj v.2 hEq
        exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
      · obtain ⟨rfl, rfl⟩ := gridVertex_inj hj v.2 hEq
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))
      · have hj' : j' < N := lt_of_le_of_lt h2 v.2
        obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj' hEq
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨j, h1, h2, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨i, h1, h2, rfl⟩))
      · exact Or.inl (Or.inr ⟨i, h1, h2, rfl⟩)
      · exact Or.inr ⟨j, h1, h2, rfl⟩
  have hcoord : ∀ (v : Fin N) (u : ℕ), u ∈ B v →
      ∃ i < N, ∃ j < N, u = gridVertex N i j := by
    intro v u hu
    simp only [B, List.mem_append, mem_rowSeg_iff (v_le_horizHi Eup v.1),
      mem_colSeg_iff (vertLo_le Eup v.1), mem_colSeg_iff (v_le_horizHi Elo v.1),
      mem_rowSeg_iff (vertLo_le Elo v.1)] at hu
    rcases hu with ((⟨j, _, h2, rfl⟩ | ⟨i, _, h2, rfl⟩) | ⟨i, _, h2, rfl⟩) | ⟨j, _, h2, rfl⟩
    · exact ⟨v.1, v.2, j, lt_of_le_of_lt h2 (horizHi_lt hUp v.2), rfl⟩
    · exact ⟨i, lt_of_le_of_lt h2 v.2, v.1, v.2, rfl⟩
    · exact ⟨i, lt_of_le_of_lt h2 (horizHi_lt hLo v.2), v.1, v.2, rfl⟩
    · exact ⟨v.1, v.2, j, lt_of_le_of_lt h2 v.2, rfl⟩
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := grid N N) hvalid B
    (fun v u hu => by
      obtain ⟨i, hi, j, hj, rfl⟩ := hcoord v u hu
      exact gridVertex_lt hi hj)
    (fun v => by
      have h1 := isConnectedSet_rowSeg (r := N) (c := N) v.2 (v_le_horizHi Eup v.1)
        (horizHi_lt hUp v.2)
      have h2 := isConnectedSet_colSeg (r := N) (c := N) (vertLo_le Eup v.1) v.2 v.2
      have h3 := isConnectedSet_colSeg (r := N) (c := N) (v_le_horizHi Elo v.1)
        (horizHi_lt hLo v.2) v.2
      have h4 := isConnectedSet_rowSeg (r := N) (c := N) v.2 (vertLo_le Elo v.1) v.2
      have hm1 : gridVertex N v.1 v.1 ∈ {x | x ∈ rowSeg N v.1 v.1 (horizHi Eup v.1)} :=
        (mem_rowSeg_iff (v_le_horizHi Eup v.1)).mpr ⟨v.1, le_rfl, v_le_horizHi Eup v.1, rfl⟩
      have hm2 : gridVertex N v.1 v.1 ∈ {x | x ∈ colSeg N v.1 (vertLo Eup v.1) v.1} :=
        (mem_colSeg_iff (vertLo_le Eup v.1)).mpr ⟨v.1, vertLo_le Eup v.1, le_rfl, rfl⟩
      have hm3 : gridVertex N v.1 v.1 ∈ {x | x ∈ colSeg N v.1 v.1 (horizHi Elo v.1)} :=
        (mem_colSeg_iff (v_le_horizHi Elo v.1)).mpr ⟨v.1, le_rfl, v_le_horizHi Elo v.1, rfl⟩
      have hm4 : gridVertex N v.1 v.1 ∈ {x | x ∈ rowSeg N v.1 (vertLo Elo v.1) v.1} :=
        (mem_rowSeg_iff (vertLo_le Elo v.1)).mpr ⟨v.1, vertLo_le Elo v.1, le_rfl, rfl⟩
      have h12 := isConnectedSet_union_of_mem h1 h2 hm1 hm2
      have h123 := isConnectedSet_union_of_mem h12 h3 (Or.inl hm1) hm3
      have h1234 := isConnectedSet_union_of_mem h123 h4 (Or.inl (Or.inl hm1)) hm4
      have hset : {x | x ∈ B v} =
          ((({x | x ∈ rowSeg N v.1 v.1 (horizHi Eup v.1)} ∪
            {x | x ∈ colSeg N v.1 (vertLo Eup v.1) v.1}) ∪
            {x | x ∈ colSeg N v.1 v.1 (horizHi Elo v.1)}) ∪
            {x | x ∈ rowSeg N v.1 (vertLo Elo v.1) v.1}) := by
        ext x; simp [B, or_assoc]
      rw [hset]
      exact h1234)
    (fun v w hvw => by
      refine Set.disjoint_left.mpr fun u huv huw => ?_
      change u ∈ B v at huv
      change u ∈ B w at huw
      obtain ⟨i, hi, j, hj, rfl⟩ := hcoord v u huv
      have hcv := (hmem_B v i j hi hj).mp huv
      have hcw := (hmem_B w i j hi hj).mp huw
      have hne : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · -- Strict upper triangle `i < j`: only upper arms can contain `(i, j)`.
        have hcv' : (i = v.1 ∧ v.1 ≤ j ∧ j ≤ horizHi Eup v.1) ∨
            (j = v.1 ∧ vertLo Eup v.1 ≤ i ∧ i ≤ v.1) := by
          rcases hcv with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · omega
          · omega
        have hcw' : (i = w.1 ∧ w.1 ≤ j ∧ j ≤ horizHi Eup w.1) ∨
            (j = w.1 ∧ vertLo Eup w.1 ≤ i ∧ i ≤ w.1) := by
          rcases hcw with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · omega
          · omega
        exact oneSide_disjoint hUp hne hcv' hcw'
      · -- Diagonal `i = j`: must have `i = v.1` and `i = w.1`.
        have hv_eq : i = v.1 := by rcases hcv with h | h | h | h <;> omega
        have hw_eq : i = w.1 := by rcases hcw with h | h | h | h <;> omega
        exact hne (hv_eq.symm.trans hw_eq)
      · -- Strict lower triangle `j < i`: swap `(i, j)` and apply `oneSide_disjoint hLo`.
        have hcv' : (j = v.1 ∧ v.1 ≤ i ∧ i ≤ horizHi Elo v.1) ∨
            (i = v.1 ∧ vertLo Elo v.1 ≤ j ∧ j ≤ v.1) := by
          rcases hcv with h | h | h | h
          · omega
          · omega
          · exact Or.inl h
          · exact Or.inr h
        have hcw' : (j = w.1 ∧ w.1 ≤ i ∧ i ≤ horizHi Elo w.1) ∨
            (i = w.1 ∧ vertLo Elo w.1 ≤ j ∧ j ≤ w.1) := by
          rcases hcw with h | h | h | h
          · omega
          · omega
          · exact Or.inl h
          · exact Or.inr h
        exact oneSide_disjoint hLo hne hcv' hcw')
    (fun idx => by
      let e := (bookGraph N Eup Elo).edge idx
      have he_mem : e ∈ Eup ++ Elo := List.getElem_mem idx.2
      rw [List.mem_append] at he_mem
      rcases he_mem with heUp | heLo
      · -- Upper chord `e = (a, b) ∈ Eup` (`a < b < N`).
        have hab := hUp.1 e heUp
        have ha : e.1 < N := by omega
        have hb : e.2 < N := hab.2
        have hbr : e.2 ≤ rightMax Eup e.1 := le_rightMax_of_mem heUp
        have hua : upMin Eup e.2 ≤ e.1 := upMin_le_of_mem heUp
        refine ⟨ha, hb, ?_⟩
        by_cases hcase1 : e.2 ≤ horizHi Eup e.1
        · -- `(a, b) ∈ B_a` is vertically adjacent to `(a + 1, b) ∈ B_b`.
          refine ⟨gridVertex N e.1 e.2, ?_, gridVertex N (e.1 + 1) e.2, ?_,
            grid_adj_vert (r := N) (c := N) (i := e.1) (by omega) hb⟩
          · exact (hmem_B ⟨e.1, ha⟩ e.1 e.2 ha hb).mpr (Or.inl ⟨rfl, by dsimp; omega, hcase1⟩)
          · have hvlo : vertLo Eup e.2 ≤ e.1 + 1 := by
              unfold vertLo; split_ifs <;> omega
            exact (hmem_B ⟨e.2, hb⟩ (e.1 + 1) e.2 (by omega) hb).mpr
              (Or.inr (Or.inl ⟨rfl, hvlo, by dsimp; omega⟩))
        · -- Then `e.2 = rightMax Eup e.1` and `upMin Eup e.2 < e.1`, so
          -- `(a, b - 1) ∈ B_a` is horizontally adjacent to `(a, b) ∈ B_b`.
          have hhi_a : e.2 - 1 ≤ horizHi Eup e.1 := by
            unfold horizHi at hcase1 ⊢
            split_ifs at hcase1 ⊢ <;> omega
          have hvlo_b : vertLo Eup e.2 ≤ e.1 := by
            unfold horizHi at hcase1
            unfold vertLo
            split_ifs at hcase1 with h1 h2
            · omega
            · omega
            · have heq : rightMax Eup e.1 = e.2 := by omega
              rw [heq] at h2
              split_ifs <;> omega
          refine ⟨gridVertex N e.1 (e.2 - 1), ?_, gridVertex N e.1 e.2, ?_, ?_⟩
          · exact (hmem_B ⟨e.1, ha⟩ e.1 (e.2 - 1) ha (by omega)).mpr
              (Or.inl ⟨rfl, by dsimp; omega, hhi_a⟩)
          · exact (hmem_B ⟨e.2, hb⟩ e.1 e.2 ha hb).mpr
              (Or.inr (Or.inl ⟨rfl, hvlo_b, by dsimp; omega⟩))
          · have hstep : e.2 - 1 + 1 = e.2 := by omega
            simpa [hstep] using grid_adj_horiz (r := N) (c := N) ha (j := e.2 - 1) (by omega)
      · -- Lower chord `e = (a, b) ∈ Elo` (`a < b < N`): transposed coordinates.
        have hab := hLo.1 e heLo
        have ha : e.1 < N := by omega
        have hb : e.2 < N := hab.2
        have hbr : e.2 ≤ rightMax Elo e.1 := le_rightMax_of_mem heLo
        have hua : upMin Elo e.2 ≤ e.1 := upMin_le_of_mem heLo
        refine ⟨ha, hb, ?_⟩
        by_cases hcase1 : e.2 ≤ horizHi Elo e.1
        · -- `(b, a) ∈ B_a` is horizontally adjacent to `(b, a + 1) ∈ B_b`.
          refine ⟨gridVertex N e.2 e.1, ?_, gridVertex N e.2 (e.1 + 1), ?_,
            grid_adj_horiz (r := N) (c := N) (j := e.1) hb (by omega)⟩
          · exact (hmem_B ⟨e.1, ha⟩ e.2 e.1 hb ha).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, hcase1⟩)))
          · have hvlo : vertLo Elo e.2 ≤ e.1 + 1 := by
              unfold vertLo; split_ifs <;> omega
            exact (hmem_B ⟨e.2, hb⟩ e.2 (e.1 + 1) hb (by omega)).mpr
              (Or.inr (Or.inr (Or.inr ⟨rfl, hvlo, by dsimp; omega⟩)))
        · -- `(b - 1, a) ∈ B_a` is vertically adjacent to `(b, a) ∈ B_b`.
          have hhi_a : e.2 - 1 ≤ horizHi Elo e.1 := by
            unfold horizHi at hcase1 ⊢
            split_ifs at hcase1 ⊢ <;> omega
          have hvlo_b : vertLo Elo e.2 ≤ e.1 := by
            unfold horizHi at hcase1
            unfold vertLo
            split_ifs at hcase1 with h1 h2
            · omega
            · omega
            · have heq : rightMax Elo e.1 = e.2 := by omega
              rw [heq] at h2
              split_ifs <;> omega
          refine ⟨gridVertex N (e.2 - 1) e.1, ?_, gridVertex N e.2 e.1, ?_, ?_⟩
          · exact (hmem_B ⟨e.1, ha⟩ (e.2 - 1) e.1 (by omega) ha).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, hhi_a⟩)))
          · exact (hmem_B ⟨e.2, hb⟩ e.2 e.1 hb ha).mpr
              (Or.inr (Or.inr (Or.inr ⟨rfl, hvlo_b, by dsimp; omega⟩)))
          · have hstep : e.2 - 1 + 1 = e.2 := by omega
            simpa [hstep] using grid_adj_vert (r := N) (c := N) (i := e.2 - 1) (by omega) ha)
  exact ⟨M, hM⟩

/-- Monotonicity of grids under minors: if `r₁ ≤ r₂` and `c₁ ≤ c₂`, then `grid r₁ c₁` is a minor
(in fact a subgraph) of `grid r₂ c₂`. -/
theorem grid_hasMinor_of_le {r₁ c₁ r₂ c₂ : ℕ} (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂) :
    (grid r₁ c₁).HasMinor (grid r₂ c₂) := by
  rcases Nat.eq_zero_or_pos c₁ with rfl | hc₁_pos
  · -- Empty grid `r₁ * 0 = 0`
    have hE : (grid r₁ 0).edges = [] := by
      simp [grid]
    refine ⟨⟨[], []⟩, by simp [grid], by simp [Graph.m, hE], ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [grid] at hx
    · intro x hx; simp [grid] at hx
    · intro x hx; simp [grid] at hx
    · intro j; simp [Graph.m, hE] at j; exact Fin.elim0 j
  · let B : Fin (grid r₁ c₁).n → List ℕ := fun x =>
      [gridVertex c₂ (x.1 / c₁) (x.1 % c₁)]
    have hdiv_lt : ∀ x : Fin (grid r₁ c₁).n, x.1 / c₁ < r₁ := fun x =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact x.2)
    have hmod_lt : ∀ x : Fin (grid r₁ c₁).n, x.1 % c₁ < c₁ := fun x =>
      Nat.mod_lt x.1 hc₁_pos
    obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := grid r₂ c₂) (grid_isValid r₁ c₁) B
      (fun x v hv => by
        simp only [B, List.mem_singleton] at hv; subst hv
        exact gridVertex_lt (lt_of_lt_of_le (hdiv_lt x) hr) (lt_of_lt_of_le (hmod_lt x) hc))
      (fun x => by
        refine { preconnected := ?_, nonempty := ⟨⟨gridVertex c₂ (x.1 / c₁) (x.1 % c₁), by simp [B]⟩⟩ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        change a ∈ B x at ha; change b ∈ B x at hb
        simp only [B, List.mem_singleton] at ha hb
        subst ha; subst hb
        exact SimpleGraph.Reachable.refl _)
      (fun x y hxy => by
        refine Set.disjoint_left.mpr fun v hvx hvy => ?_
        change v ∈ B x at hvx; change v ∈ B y at hvy
        simp only [B, List.mem_singleton] at hvx hvy
        have ⟨hd, hm⟩ := gridVertex_inj
          (lt_of_lt_of_le (hmod_lt x) hc) (lt_of_lt_of_le (hmod_lt y) hc) (hvx.symm.trans hvy)
        apply hxy
        apply Fin.ext
        have hx := Nat.div_add_mod x.1 c₁
        have hy := Nat.div_add_mod y.1 c₁
        rw [hd, hm] at hx
        omega)
      (fun j => by
        have he := mem_grid_edges_iff.mp (List.getElem_mem j.2)
        rcases he with ⟨i, hi, k, hk, hEq⟩ | ⟨i, hi, k, hk, hEq⟩
        · have h1 : ((grid r₁ c₁).edge j).1 = gridVertex c₁ i k := congrArg Prod.fst hEq
          have h2 : ((grid r₁ c₁).edge j).2 = gridVertex c₁ i (k + 1) := congrArg Prod.snd hEq
          have hlt1 : ((grid r₁ c₁).edge j).1 < r₁ * c₁ := h1 ▸ gridVertex_lt hi (by omega)
          have hlt2 : ((grid r₁ c₁).edge j).2 < r₁ * c₁ := h2 ▸ gridVertex_lt hi hk
          have hdiv1 : gridVertex c₁ i k / c₁ = i := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_div hc₁_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod1 : gridVertex c₁ i k % c₁ = k := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdiv2 : gridVertex c₁ i (k + 1) / c₁ = i := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_div hc₁_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
          have hmod2 : gridVertex c₁ i (k + 1) % c₁ = k + 1 := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          refine ⟨hlt1, hlt2, gridVertex c₂ i k, ?_, gridVertex c₂ i (k + 1), ?_,
            grid_adj_horiz (lt_of_lt_of_le hi hr) (lt_of_lt_of_le hk hc)⟩
          · simp [B, h1, hdiv1, hmod1]
          · simp [B, h2, hdiv2, hmod2]
        · have h1 : ((grid r₁ c₁).edge j).1 = gridVertex c₁ i k := congrArg Prod.fst hEq
          have h2 : ((grid r₁ c₁).edge j).2 = gridVertex c₁ (i + 1) k := congrArg Prod.snd hEq
          have hlt1 : ((grid r₁ c₁).edge j).1 < r₁ * c₁ := h1 ▸ gridVertex_lt (by omega) hk
          have hlt2 : ((grid r₁ c₁).edge j).2 < r₁ * c₁ := h2 ▸ gridVertex_lt hi hk
          have hdiv1 : gridVertex c₁ i k / c₁ = i := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_div hc₁_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
          have hmod1 : gridVertex c₁ i k % c₁ = k := by
            unfold gridVertex
            rw [Nat.mul_comm i c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          have hdiv2 : gridVertex c₁ (i + 1) k / c₁ = i + 1 := by
            unfold gridVertex
            rw [Nat.mul_comm (i + 1) c₁, Nat.mul_add_div hc₁_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
          have hmod2 : gridVertex c₁ (i + 1) k % c₁ = k := by
            unfold gridVertex
            rw [Nat.mul_comm (i + 1) c₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          refine ⟨hlt1, hlt2, gridVertex c₂ i k, ?_, gridVertex c₂ (i + 1) k, ?_,
            grid_adj_vert (lt_of_lt_of_le hi hr) (lt_of_lt_of_le hk hc)⟩
          · simp [B, h1, hdiv1, hmod1]
          · simp [B, h2, hdiv2, hmod2])
    exact ⟨M, hM⟩

end

end MinorDecomp
