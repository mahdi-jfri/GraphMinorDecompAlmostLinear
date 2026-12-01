module

public import MinorDecomp.Grid.Basic
public import MinorDecomp.Folio.GenericFolio
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Crossing-grid and grid-plus-matching clique minors (`[KTW18, Lemmas 3.2 and 4.3]`)

This file formalizes two results of Kawarabayashi, Thomas, and Wollan, *"A new proof of the flat
wall theorem"*, J. Combin. Theory Ser. B 129 (2018), pp. 204–238 (`arXiv:1207.6927`, Sections 3–4),
used both by `[KPS, Lemma 5.7]` (`MinorDecomp/Grid/ApexGrid.lean`) and by
`[KTW, Lemma 8.1 / Cor 8.2]`:

1. **`[KTW18, Lemma 3.2]` (= `[KTW, Lemma 8.1]`)**: for `t ≥ 2` and `r = t(t - 1)/2`, the
   `2r × 2r` crossing grid `crossGrid r` (`H^1_{2r}`: `grid (2r) (2r)` with the middle vertical
   edges between rows `r - 1` and `r` replaced by `r` pairwise disjoint `2 × 2` crossing pairs
   `(r - 1, 2k) - (r, 2k + 1)` and `(r - 1, 2k + 1) - (r, 2k)`) contains a `K_t` minor model `M`
   that is **grasped** by the underlying `2r × 2r` grid (`IsGraspedByGrid (2 * r) (2 * r) t M`:
   every branch meets at least `t` distinct rows and at least `t` distinct columns).
2. **`[KTW18, Lemma 4.3]`**: with explicit computable bounds `ktw18MatchingBound t`, `ktw18Margin t`,
   and `ktw18Spacing t`, any graph containing an `R × C` grid (via `GridEmbedding G R C`, and in
   particular any supergraph of `grid R C`) augmented with a matching of at least
   `ktw18MatchingBound t` edges whose endpoints all lie at margin `≥ ktw18Margin t` from the grid
   boundary and at pairwise `L_∞` distance `≥ ktw18Spacing t` contains `K_t` as a minor
   (`ktw18_lemma_4_3_embed`, `ktw18_lemma_4_3`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: The crossing grid `H^1_{2r}` and `[KTW18, Lemma 3.2]` -/

/-- The `2r × 2r` crossing grid `H^1_{2r}` (without vertical edges across the middle strip between
row `r - 1` and row `r`): vertices `gridVertex (2 * r) i j` for `i, j < 2 * r`, all horizontal
edges of `grid (2 * r) (2 * r)`, all vertical edges NOT crossing from `r - 1` to `r`, and for each
`k < r` the two crossing diagonal edges `(r - 1, 2k) - (r, 2k + 1)` and `(r - 1, 2k + 1) - (r, 2k)`. -/
def crossGrid (r : ℕ) : Graph where
  n := (2 * r) * (2 * r)
  edges :=
    (List.range (2 * r)).flatMap (fun i =>
      (List.range (2 * r - 1)).map (fun j =>
        (gridVertex (2 * r) i j, gridVertex (2 * r) i (j + 1)))) ++
    ((List.range (2 * r - 1)).filter (fun i => decide (i + 1 ≠ r))).flatMap (fun i =>
      (List.range (2 * r)).map (fun j =>
        (gridVertex (2 * r) i j, gridVertex (2 * r) (i + 1) j))) ++
    (List.range r).flatMap (fun k =>
      [(gridVertex (2 * r) (r - 1) (2 * k), gridVertex (2 * r) r (2 * k + 1)),
       (gridVertex (2 * r) (r - 1) (2 * k + 1), gridVertex (2 * r) r (2 * k))])

/-- A `K_t`-minor model `M` in a graph on vertex set `0 .. R * C - 1` (identified with `grid R C`)
is *grasped* by the `R × C` grid (`[KTW18, Section 2]` / `[KTW, Section 8]`) if every branch set
`M.branchSet x` (`x < t`) meets at least `t` distinct rows and at least `t` distinct columns. -/
def IsGraspedByGrid (R C t : ℕ) (M : MinorModel) : Prop :=
  open Classical in
  ∀ x < t,
    t ≤ ((Finset.range R).filter fun i => ∃ j < C, gridVertex C i j ∈ M.branchSet x).card ∧
    t ≤ ((Finset.range C).filter fun j => ∃ i < R, gridVertex C i j ∈ M.branchSet x).card

lemma crossGrid_isValid (r : ℕ) : (crossGrid r).IsValid := by
  intro e he
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (⟨i, hi, j, hj, rfl⟩ | ⟨i, ⟨hi, _⟩, j, hj, rfl⟩) | ⟨k, hk, rfl | rfl⟩
  · exact ⟨gridVertex_lt hi (by omega), gridVertex_lt hi (by omega)⟩
  · exact ⟨gridVertex_lt (by omega) hj, gridVertex_lt (by omega) hj⟩
  · exact ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega)⟩
  · exact ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega)⟩

lemma crossGrid_adj_horiz {r i j : ℕ} (hi : i < 2 * r) (hj : j + 1 < 2 * r) :
    (crossGrid r).adj.Adj (gridVertex (2 * r) i j) (gridVertex (2 * r) i (j + 1)) := by
  refine ⟨by unfold gridVertex; omega, (gridVertex (2 * r) i j, gridVertex (2 * r) i (j + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨i, hi, j, by omega, rfl⟩)

lemma crossGrid_adj_vert {r i j : ℕ} (hi : i + 1 < 2 * r) (hmid : i + 1 ≠ r) (hj : j < 2 * r) :
    (crossGrid r).adj.Adj (gridVertex (2 * r) i j) (gridVertex (2 * r) (i + 1) j) := by
  refine ⟨by unfold gridVertex; rw [Nat.add_mul, Nat.one_mul]; omega, (gridVertex (2 * r) i j, gridVertex (2 * r) (i + 1) j), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨i, ⟨by omega, hmid⟩, j, hj, rfl⟩)

lemma crossGrid_adj_diag1 {r k : ℕ} (hk : k < r) :
    (crossGrid r).adj.Adj (gridVertex (2 * r) (r - 1) (2 * k)) (gridVertex (2 * r) r (2 * k + 1)) := by
  refine ⟨by
    unfold gridVertex
    have hr : r * (2 * r) = (r - 1) * (2 * r) + 2 * r := by
      nth_rw 1 [show r = (r - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    rw [hr]; omega,
    (gridVertex (2 * r) (r - 1) (2 * k), gridVertex (2 * r) r (2 * k + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr ⟨k, hk, Or.inl rfl⟩

lemma crossGrid_adj_diag2 {r k : ℕ} (hk : k < r) :
    (crossGrid r).adj.Adj (gridVertex (2 * r) (r - 1) (2 * k + 1)) (gridVertex (2 * r) r (2 * k)) := by
  refine ⟨by
    unfold gridVertex
    have hr : r * (2 * r) = (r - 1) * (2 * r) + 2 * r := by
      nth_rw 1 [show r = (r - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    rw [hr]; omega,
    (gridVertex (2 * r) (r - 1) (2 * k + 1), gridVertex (2 * r) r (2 * k)), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr ⟨k, hk, Or.inr rfl⟩

/-- Vertical reflection `(i, j) ↦ (2r - 1 - i, j)` is an automorphism of `crossGrid r`. -/
private lemma crossGrid_adj_vreflect {r i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < 2 * r) (hj₁ : j₁ < 2 * r) (hi₂ : i₂ < 2 * r) (hj₂ : j₂ < 2 * r)
    (hadj : (crossGrid r).adj.Adj (gridVertex (2 * r) i₁ j₁) (gridVertex (2 * r) i₂ j₂)) :
    (crossGrid r).adj.Adj
      (gridVertex (2 * r) (2 * r - 1 - i₁) j₁) (gridVertex (2 * r) (2 * r - 1 - i₂) j₂) := by
  rcases hadj with ⟨hne, e, he, hjoin⟩
  have hcase : ∀ a₁ b₁ a₂ b₂, a₁ < 2 * r → b₁ < 2 * r → a₂ < 2 * r → b₂ < 2 * r →
      (gridVertex (2 * r) a₁ b₁, gridVertex (2 * r) a₂ b₂) ∈ (crossGrid r).edges →
      (crossGrid r).adj.Adj
        (gridVertex (2 * r) (2 * r - 1 - a₁) b₁) (gridVertex (2 * r) (2 * r - 1 - a₂) b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hmem
    simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (⟨i, hi, j, hj, heq⟩ | ⟨i, ⟨hi, hmid⟩, j, hj, heq⟩) | ⟨k, hk, heq | heq⟩
    · have h1 := gridVertex_inj hb₁ (by omega : j < 2 * r) (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj hb₂ (by omega : j + 1 < 2 * r) (Prod.mk.inj heq).2.symm
      rw [h1.1, h1.2, h2.1, h2.2]
      exact crossGrid_adj_horiz (by omega) (by omega)
    · have h1 := gridVertex_inj hb₁ hj (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj hb₂ hj (Prod.mk.inj heq).2.symm
      rw [h1.1, h1.2, h2.1, h2.2]
      have hstep : 2 * r - 1 - i = (2 * r - 1 - (i + 1)) + 1 := by omega
      rw [hstep]
      exact (crossGrid_adj_vert (by omega) (by omega) hj).symm
    · have h1 := gridVertex_inj (by omega : 2 * k < 2 * r) hb₁ (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj (by omega : 2 * k + 1 < 2 * r) hb₂ (Prod.mk.inj heq).2.symm
      rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]
      have ha : 2 * r - 1 - (r - 1) = r := by omega
      have hb : 2 * r - 1 - r = r - 1 := by omega
      rw [ha, hb]
      exact (crossGrid_adj_diag2 hk).symm
    · have h1 := gridVertex_inj (by omega : 2 * k + 1 < 2 * r) hb₁ (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj (by omega : 2 * k < 2 * r) hb₂ (Prod.mk.inj heq).2.symm
      rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]
      have ha : 2 * r - 1 - (r - 1) = r := by omega
      have hb : 2 * r - 1 - r = r - 1 := by omega
      rw [ha, hb]
      exact (crossGrid_adj_diag1 hk).symm
  rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he' : (e.1, e.2) ∈ (crossGrid r).edges := he
    rw [h1, h2] at he'; exact hcase i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ he'
  · have he' : (e.1, e.2) ∈ (crossGrid r).edges := he
    rw [h1, h2] at he'; exact (hcase i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ he').symm

/-- Embedding `crossGrid r'` into rows `s .. s + 2r' - 1`, cols `0 .. 2r' - 1` of `crossGrid (r' + s)`. -/
private lemma crossGrid_adj_embed {r' s i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ < 2 * r') (hj₁ : j₁ < 2 * r') (hi₂ : i₂ < 2 * r') (hj₂ : j₂ < 2 * r')
    (hadj : (crossGrid r').adj.Adj (gridVertex (2 * r') i₁ j₁) (gridVertex (2 * r') i₂ j₂)) :
    (crossGrid (r' + s)).adj.Adj
      (gridVertex (2 * (r' + s)) (s + i₁) j₁) (gridVertex (2 * (r' + s)) (s + i₂) j₂) := by
  rcases hadj with ⟨_, e, he, hjoin⟩
  have hcase : ∀ a₁ b₁ a₂ b₂, a₁ < 2 * r' → b₁ < 2 * r' → a₂ < 2 * r' → b₂ < 2 * r' →
      (gridVertex (2 * r') a₁ b₁, gridVertex (2 * r') a₂ b₂) ∈ (crossGrid r').edges →
      (crossGrid (r' + s)).adj.Adj
        (gridVertex (2 * (r' + s)) (s + a₁) b₁) (gridVertex (2 * (r' + s)) (s + a₂) b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hmem
    simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (⟨i, hi, j, hj, heq⟩ | ⟨i, ⟨hi, hmid⟩, j, hj, heq⟩) | ⟨k, hk, heq | heq⟩
    · have h1 := gridVertex_inj hb₁ (by omega : j < 2 * r') (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj hb₂ (by omega : j + 1 < 2 * r') (Prod.mk.inj heq).2.symm
      rw [h1.1, h1.2, h2.1, h2.2]
      exact crossGrid_adj_horiz (by omega) (by omega)
    · have h1 := gridVertex_inj hb₁ hj (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj hb₂ hj (Prod.mk.inj heq).2.symm
      rw [h1.1, h1.2, h2.1, h2.2, show s + (i + 1) = (s + i) + 1 by omega]
      exact crossGrid_adj_vert (by omega) (by omega) (by omega)
    · have h1 := gridVertex_inj (by omega : 2 * k < 2 * r') hb₁ (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj (by omega : 2 * k + 1 < 2 * r') hb₂ (Prod.mk.inj heq).2.symm
      rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]
      have ha : s + (r' - 1) = (r' + s) - 1 := by omega
      have hb : s + r' = r' + s := by omega
      rw [ha, hb]
      exact crossGrid_adj_diag1 (by omega)
    · have h1 := gridVertex_inj (by omega : 2 * k + 1 < 2 * r') hb₁ (Prod.mk.inj heq).1.symm
      have h2 := gridVertex_inj (by omega : 2 * k < 2 * r') hb₂ (Prod.mk.inj heq).2.symm
      rw [← h1.1, ← h1.2, ← h2.1, ← h2.2]
      have ha : s + (r' - 1) = (r' + s) - 1 := by omega
      have hb : s + r' = r' + s := by omega
      rw [ha, hb]
      exact crossGrid_adj_diag2 (by omega)
  rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he' : (e.1, e.2) ∈ (crossGrid r').edges := he
    rw [h1, h2] at he'; exact hcase i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ he'
  · have he' : (e.1, e.2) ∈ (crossGrid r').edges := he
    rw [h1, h2] at he'; exact (hcase i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ he').symm

/-- Inductive invariant for `[KTW18, Lemma 3.2]`: a `K_t` minor model on coordinates of `crossGrid r`
(`r = t * (t - 1) / 2`) where each branch meets `≥ t` rows, `≥ t` columns, AND meets row `0` at a
distinguished column `topCol a < 2 * r` with `topCol` strictly increasing. -/
private structure CrossCliqueModel (t : ℕ) where
  branch : Fin t → List (ℕ × ℕ)
  topCol : Fin t → ℕ
  inBounds : ∀ a : Fin t, ∀ p ∈ branch a, p.1 < t * (t - 1) ∧ p.2 < t * (t - 1)
  topCol_lt : ∀ a : Fin t, topCol a < t * (t - 1)
  topCol_mono : ∀ a b : Fin t, a.1 < b.1 → topCol a < topCol b
  topCol_mem : ∀ a : Fin t, (0, topCol a) ∈ branch a
  conn : ∀ a : Fin t, (crossGrid (t * (t - 1) / 2)).IsConnectedSet
    {v | ∃ p ∈ branch a, v = gridVertex (t * (t - 1)) p.1 p.2}
  disj : ∀ a b : Fin t, a ≠ b → ∀ p ∈ branch a, p ∉ branch b
  adj : ∀ a b : Fin t, a ≠ b → ∃ p ∈ branch a, ∃ q ∈ branch b,
    (crossGrid (t * (t - 1) / 2)).adj.Adj
      (gridVertex (t * (t - 1)) p.1 p.2) (gridVertex (t * (t - 1)) q.1 q.2)
  rows_ge : ∀ a : Fin t, t ≤ ((branch a).map Prod.fst).toFinset.card
  cols_ge : ∀ a : Fin t, t ≤ ((branch a).map Prod.snd).toFinset.card

private lemma two_mul_tri (t : ℕ) : 2 * (t * (t - 1) / 2) = t * (t - 1) := by
  have heven : Even (t * (t - 1)) := by
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩; simp; ring
  rcases heven with ⟨m, hm⟩
  omega

/-- Helper: connectivity of a set of vertices from a chain of adjacent points. -/
private lemma ktw_isConnectedSet_of_chain {G : Graph} {L : List ℕ} (hne : L ≠ [])
    (hchain : ∀ (i : ℕ) (hi : i + 1 < L.length), G.adj.Adj L[i] L[i + 1]) :
    G.IsConnectedSet {v | v ∈ L} := by
  have : Nonempty {v | v ∈ L} := ⟨⟨L.head hne, List.head_mem hne⟩⟩
  have hreach_from_zero : ∀ (i : ℕ) (hi : i < L.length),
      (G.adj.induce {v | v ∈ L}).Reachable ⟨L[0]'(List.length_pos_of_ne_nil hne), List.getElem_mem _⟩
        ⟨L[i]'hi, List.getElem_mem hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hchain i hi))
  exact SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    exact (hreach_from_zero ia hia).symm.trans (hreach_from_zero ib hib)

/-- Helper: union of two connected sets with an edge between them is connected. -/
private lemma ktw_isConnectedSet_union_of_adj {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ T) (hab : G.adj.Adj a b) :
    G.IsConnectedSet (S ∪ T) := by
  have : Nonempty (S ∪ T : Set ℕ) := ⟨⟨a, Or.inl ha⟩⟩
  let fS : G.adj.induce S →g G.adj.induce (S ∪ T) := ⟨fun z => ⟨z.1, Or.inl z.2⟩, id⟩
  let fT : G.adj.induce T →g G.adj.induce (S ∪ T) := ⟨fun z => ⟨z.1, Or.inr z.2⟩, id⟩
  have hsubS : ∀ x y : S, (G.adj.induce (S ∪ T)).Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := by
    intro x y
    obtain ⟨w⟩ := hS.preconnected x y
    exact ⟨w.map fS⟩
  have hsubT : ∀ x y : T, (G.adj.induce (S ∪ T)).Reachable ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ := by
    intro x y
    obtain ⟨w⟩ := hT.preconnected x y
    exact ⟨w.map fT⟩
  have hbridge : (G.adj.induce (S ∪ T)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ :=
    SimpleGraph.Adj.reachable hab
  exact SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hsubS ⟨x, hx⟩ ⟨y, hy⟩
    · exact (hsubS ⟨x, hx⟩ ⟨a, ha⟩).trans (hbridge.trans (hsubT ⟨b, hb⟩ ⟨y, hy⟩))
    · exact (hsubT ⟨x, hx⟩ ⟨b, hb⟩).trans (hbridge.symm.trans (hsubS ⟨a, ha⟩ ⟨y, hy⟩))
    · exact hsubT ⟨x, hx⟩ ⟨y, hy⟩

/-- Helper: union of two connected sets sharing a vertex is connected. -/
private lemma isConnectedSet_union_of_inter {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T)
    {a : ℕ} (haS : a ∈ S) (haT : a ∈ T) :
    G.IsConnectedSet (S ∪ T) := by
  have : Nonempty (S ∪ T : Set ℕ) := ⟨⟨a, Or.inl haS⟩⟩
  let fS : G.adj.induce S →g G.adj.induce (S ∪ T) := ⟨fun z => ⟨z.1, Or.inl z.2⟩, id⟩
  let fT : G.adj.induce T →g G.adj.induce (S ∪ T) := ⟨fun z => ⟨z.1, Or.inr z.2⟩, id⟩
  have hsubS : ∀ x y : S, (G.adj.induce (S ∪ T)).Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := by
    intro x y
    obtain ⟨w⟩ := hS.preconnected x y
    exact ⟨w.map fS⟩
  have hsubT : ∀ x y : T, (G.adj.induce (S ∪ T)).Reachable ⟨x.1, Or.inr x.2⟩ ⟨y.1, Or.inr y.2⟩ := by
    intro x y
    obtain ⟨w⟩ := hT.preconnected x y
    exact ⟨w.map fT⟩
  exact SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hsubS ⟨x, hx⟩ ⟨y, hy⟩
    · exact (hsubS ⟨x, hx⟩ ⟨a, haS⟩).trans (hsubT ⟨a, haT⟩ ⟨y, hy⟩)
    · exact (hsubT ⟨x, hx⟩ ⟨a, haT⟩).trans (hsubS ⟨a, haS⟩ ⟨y, hy⟩)
    · exact hsubT ⟨x, hx⟩ ⟨y, hy⟩

/-- Horizontal segment `(row, c₁ .. c₂)` in `crossGrid r` is connected. -/
private lemma crossGrid_rowSeg_conn {r row c₁ c₂ : ℕ} (hrow : row < 2 * r)
    (hle : c₁ ≤ c₂) (hc₂ : c₂ < 2 * r) :
    (crossGrid r).IsConnectedSet
      {v | ∃ p ∈ ((List.range (c₂ - c₁ + 1)).map fun d => (row, c₁ + d)),
        v = gridVertex (2 * r) p.1 p.2} := by
  have hset : {v | ∃ p ∈ ((List.range (c₂ - c₁ + 1)).map fun d => (row, c₁ + d)),
      v = gridVertex (2 * r) p.1 p.2} =
      {v | v ∈ (List.range (c₂ - c₁ + 1)).map fun d => gridVertex (2 * r) row (c₁ + d)} := by
    ext v; simp [eq_comm]
  rw [hset]
  apply ktw_isConnectedSet_of_chain (by simp)
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [show c₁ + (i + 1) = (c₁ + i) + 1 by omega]
  exact crossGrid_adj_horiz hrow (by omega)

/-- Vertical segment `(r₁ .. r₂, col)` in `crossGrid r`, completely above (`r₂ < r`) or completely
below (`r ≤ r₁`) the middle strip, is connected. -/
private lemma crossGrid_colSeg_conn {r r₁ r₂ col : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ < 2 * r)
    (hcol : col < 2 * r) (hside : r₂ < r ∨ r ≤ r₁) :
    (crossGrid r).IsConnectedSet
      {v | ∃ p ∈ ((List.range (r₂ - r₁ + 1)).map fun d => (r₁ + d, col)),
        v = gridVertex (2 * r) p.1 p.2} := by
  have hset : {v | ∃ p ∈ ((List.range (r₂ - r₁ + 1)).map fun d => (r₁ + d, col)),
      v = gridVertex (2 * r) p.1 p.2} =
      {v | v ∈ (List.range (r₂ - r₁ + 1)).map fun d => gridVertex (2 * r) (r₁ + d) col} := by
    ext v; simp [eq_comm]
  rw [hset]
  apply ktw_isConnectedSet_of_chain (by simp)
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [show r₁ + (i + 1) = (r₁ + i) + 1 by omega]
  exact crossGrid_adj_vert (by omega) (by omega) hcol

/-- Base case `t = 2` (`r = 1`, `2 × 2`): `B_0 = {(0,0), (1,1)}`, `B_1 = {(0,1), (1,0)}`. -/
private def crossCliqueModel_two : CrossCliqueModel 2 where
  branch a := if a.1 = 0 then [(0, 0), (1, 1)] else [(0, 1), (1, 0)]
  topCol a := a.1
  inBounds a p hp := by
    fin_cases a <;> simp at hp <;> rcases hp with rfl | rfl <;> omega
  topCol_lt a := by fin_cases a <;> omega
  topCol_mono a b h := h
  topCol_mem a := by fin_cases a <;> simp
  conn a := by
    fin_cases a
    · have hset : {v | ∃ p ∈ ([(0, 0), (1, 1)] : List (ℕ × ℕ)), v = gridVertex 2 p.1 p.2} =
          {v | v ∈ [gridVertex 2 0 0, gridVertex 2 1 1]} := by ext v; simp
      change (crossGrid 1).IsConnectedSet {v | ∃ p ∈ ([(0, 0), (1, 1)] : List (ℕ × ℕ)), v = gridVertex 2 p.1 p.2}
      rw [hset]
      apply ktw_isConnectedSet_of_chain (by simp)
      intro i hi; simp at hi; subst hi
      exact crossGrid_adj_diag1 (r := 1) (k := 0) (by omega)
    · have hset : {v | ∃ p ∈ ([(0, 1), (1, 0)] : List (ℕ × ℕ)), v = gridVertex 2 p.1 p.2} =
          {v | v ∈ [gridVertex 2 0 1, gridVertex 2 1 0]} := by ext v; simp
      change (crossGrid 1).IsConnectedSet {v | ∃ p ∈ ([(0, 1), (1, 0)] : List (ℕ × ℕ)), v = gridVertex 2 p.1 p.2}
      rw [hset]
      apply ktw_isConnectedSet_of_chain (by simp)
      intro i hi; simp at hi; subst hi
      exact crossGrid_adj_diag2 (r := 1) (k := 0) (by omega)
  disj a b hab p hp hq := by
    fin_cases a <;> fin_cases b <;> simp_all <;> rcases hp with rfl | rfl <;> rcases hq with h | h <;> cases h
  adj a b hab := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨(0, 0), by simp, (0, 1), by simp, crossGrid_adj_horiz (r := 1) (by omega) (by omega)⟩
    · exact ⟨(0, 1), by simp, (0, 0), by simp, (crossGrid_adj_horiz (r := 1) (by omega) (by omega)).symm⟩
    · exact absurd rfl hab
  rows_ge a := by fin_cases a <;> decide
  cols_ge a := by fin_cases a <;> decide

/-- Inductive step `t → t + 1` (`t ≥ 2`) for `[KTW18, Lemma 3.2]`:
embed `CrossCliqueModel t` (`r' = t(t-1)/2`) at rows `t .. t + 2r' - 1`, cols `0 .. 2r' - 1` of
`crossGrid r` (`r = r' + t = (t+1)t/2`), route old branches `a < t` up to row `a`, right to block
`k = t - 1 - a` (cols `2r' + 2k, 2r' + 2k + 1`), down across the alternating diagonal to row `2r - 1`,
build the new branch `t` as the alternating middle zigzag across all `t` blocks plus the vertical
leg down column `2r' + 1` from row `r` to row `2r - 1`, and reflect vertically `(i, j) ↦ (2r - 1 - i, j)`
so all `t + 1` branches meet row `0` at pairwise distinct columns! -/
private def crossCliqueModel_step {t : ℕ} (ht : 2 ≤ t) (prev : CrossCliqueModel t) :
    CrossCliqueModel (t + 1) := by
  let r' : ℕ := t * (t - 1) / 2
  let r : ℕ := (t + 1) * t / 2
  have h2r' : 2 * r' = t * (t - 1) := two_mul_tri t
  have h2r : 2 * r = (t + 1) * t := two_mul_tri (t + 1)
  have hr_eq : r = r' + t := by
    have hmul : (t + 1) * t = t * (t - 1) + 2 * t := by
      cases t with
      | zero => omega
      | succ n => simp; ring
    omega
  have hr'_pos : 1 ≤ r' := by
    have : 2 ≤ t * (t - 1) := by nlinarith
    omega
  have hr_ge : t + 1 ≤ r := by omega
  -- Helper: top-entry col and bottom-exit col of block `k < t` for old branch `a = t - 1 - k`
  let topC : ℕ → ℕ := fun k => if k % 2 = 0 then 2 * r' + 2 * k + 1 else 2 * r' + 2 * k
  let botC : ℕ → ℕ := fun k => if k % 2 = 0 then 2 * r' + 2 * k else 2 * r' + 2 * k + 1
  -- Unreflected branch list for old vertex `a < t` (`k = t - 1 - a`)
  let oldBr : Fin t → List (ℕ × ℕ) := fun a =>
    let k := t - 1 - a.1
    let ca := prev.topCol a
    let tc := topC k
    let bc := botC k
    ((prev.branch a).map fun p => (t + p.1, p.2)) ++
    ((List.range (t - a.1 + 1)).map fun d => (a.1 + d, ca)) ++
    ((List.range (tc - ca + 1)).map fun d => (a.1, ca + d)) ++
    ((List.range (r - 1 - a.1 + 1)).map fun d => (a.1 + d, tc)) ++
    ((List.range r).map fun d => (r + d, bc))
  -- Unreflected branch list for new vertex `t` (zigzag across `k = 0 .. t - 1` + leg down col `2r' + 1`)
  let zigzag : List (ℕ × ℕ) :=
    (List.range t).flatMap fun k =>
      if k % 2 = 0 then [(r - 1, 2 * r' + 2 * k), (r, 2 * r' + 2 * k + 1)]
      else [(r, 2 * r' + 2 * k), (r - 1, 2 * r' + 2 * k + 1)]
  let newBr : List (ℕ × ℕ) :=
    zigzag ++ (List.range r).map fun d => (r + d, 2 * r' + 1)
  -- Vertical reflection `i ↦ 2r - 1 - i` and reindexing into strictly increasing bottom-column order:
  -- index `0 ↦ oldBr (t - 1)` (bot col `2r'`), index `1 ↦ newBr` (bot col `2r' + 1`),
  -- index `j ≥ 2 ↦ oldBr (t - j)` (bot col `botC (j - 1)`).
  let refl : ℕ × ℕ → ℕ × ℕ := fun p => (2 * r - 1 - p.1, p.2)
  let rawBr : Fin (t + 1) → List (ℕ × ℕ) := fun idx =>
    if h0 : idx.1 = 0 then oldBr ⟨t - 1, by omega⟩
    else if h1 : idx.1 = 1 then newBr
    else oldBr ⟨t - idx.1, by omega⟩
  let br : Fin (t + 1) → List (ℕ × ℕ) := fun idx => (rawBr idx).map refl
  let tCol : Fin (t + 1) → ℕ := fun idx =>
    if idx.1 = 0 then botC 0
    else if idx.1 = 1 then 2 * r' + 1
    else botC (idx.1 - 1)
  have hold_bounds : ∀ (a : Fin t) (p : ℕ × ℕ), p ∈ oldBr a → p.1 < 2 * r ∧ p.2 < 2 * r := by
    intro a p hp
    dsimp only [oldBr] at hp
    have hca : prev.topCol a < 2 * r' := h2r' ▸ prev.topCol_lt a
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((((⟨q, hq, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
    · have hqb := prev.inBounds a q hq; omega
    · omega
    · dsimp only [topC] at hd ⊢; split_ifs at hd ⊢ <;> omega
    · dsimp only [topC] at hd ⊢; split_ifs at hd ⊢ <;> omega
    · dsimp only [botC] at hd ⊢; split_ifs at hd ⊢ <;> omega
  have hnew_bounds : ∀ p ∈ newBr, p.1 < 2 * r ∧ p.2 < 2 * r := by
    intro p hp
    dsimp only [newBr, zigzag] at hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, hmem⟩ | ⟨d, hd, rfl⟩
    · split_ifs at hmem <;> simp at hmem <;> rcases hmem with rfl | rfl <;> omega
    · omega
  have hraw_bounds : ∀ a : Fin (t + 1), ∀ p ∈ rawBr a, p.1 < 2 * r ∧ p.2 < 2 * r := by
    intro a p hp
    dsimp only [rawBr] at hp
    split_ifs at hp with h0 h1
    · exact hold_bounds _ p hp
    · exact hnew_bounds p hp
    · exact hold_bounds _ p hp
  -- Characterize points of `newBr` and `oldBr a`
  have hnew_char : ∀ p ∈ newBr,
      2 * r' ≤ p.2 ∧
      ((p.1 = r - 1 ∧ ∃ k < t, (k % 2 = 0 ∧ p.2 = 2 * r' + 2 * k) ∨ (k % 2 ≠ 0 ∧ p.2 = 2 * r' + 2 * k + 1)) ∨
       (p.1 = r ∧ ∃ k < t, (k % 2 = 0 ∧ p.2 = 2 * r' + 2 * k + 1) ∨ (k % 2 ≠ 0 ∧ p.2 = 2 * r' + 2 * k)) ∨
       (r ≤ p.1 ∧ p.2 = 2 * r' + 1)) := by
    intro p hp
    dsimp only [newBr, zigzag] at hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, hmem⟩ | ⟨d, hd, rfl⟩
    · split_ifs at hmem with hev
      · simp at hmem; rcases hmem with rfl | rfl
        · exact ⟨by omega, Or.inl ⟨rfl, k, hk, Or.inl ⟨hev, rfl⟩⟩⟩
        · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, k, hk, Or.inl ⟨hev, rfl⟩⟩)⟩
      · simp at hmem; rcases hmem with rfl | rfl
        · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, k, hk, Or.inr ⟨hev, rfl⟩⟩)⟩
        · exact ⟨by omega, Or.inl ⟨rfl, k, hk, Or.inr ⟨hev, rfl⟩⟩⟩
    · exact ⟨by omega, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
  have hold_char : ∀ (a : Fin t) (p : ℕ × ℕ), p ∈ oldBr a →
      let k := t - 1 - a.1
      (p.2 < 2 * r' ∧ t ≤ p.1 ∧ p.1 < t + 2 * r' ∧ (p.1 - t, p.2) ∈ prev.branch a) ∨
      (p.2 = prev.topCol a ∧ a.1 ≤ p.1 ∧ p.1 ≤ t) ∨
      (p.1 = a.1 ∧ prev.topCol a ≤ p.2 ∧ p.2 ≤ topC k) ∨
      (p.2 = topC k ∧ a.1 ≤ p.1 ∧ p.1 ≤ r - 1) ∨
      (p.2 = botC k ∧ r ≤ p.1 ∧ p.1 < 2 * r) := by
    intro a p hp
    dsimp only [oldBr] at hp
    have hca : prev.topCol a < 2 * r' := h2r' ▸ prev.topCol_lt a
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((((⟨q, hq, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
    · have hqb := prev.inBounds a q hq
      exact Or.inl ⟨by omega, by omega, by omega, by simpa using hq⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by dsimp only [topC] at hd ⊢; split_ifs at hd ⊢ <;> omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
  have hold_disj_new : ∀ (a : Fin t) (p : ℕ × ℕ), p ∈ oldBr a → p ∉ newBr := by
    intro a p hp1 hp2
    have h1 := hold_char a p hp1
    have h2 := hnew_char p hp2
    have hca : prev.topCol a < 2 * r' := h2r' ▸ prev.topCol_lt a
    rcases h1 with ⟨hlt, _⟩ | ⟨hc, _⟩ | ⟨hr0, _⟩ | ⟨hc, hr1, hr2⟩ | ⟨hc, hr1, hr2⟩
    · omega
    · omega
    · rcases h2.2 with ⟨hpr, _⟩ | ⟨hpr, _⟩ | ⟨hpr, _⟩ <;> omega
    · rcases h2.2 with ⟨_, k', hk', hcases⟩ | ⟨hpr, _⟩ | ⟨hpr, _⟩
      · dsimp only [topC] at hc; split_ifs at hc with hev <;> rcases hcases with ⟨he2, hcol⟩ | ⟨ho2, hcol⟩ <;> omega
      · omega
      · omega
    · rcases h2.2 with ⟨hpr, _⟩ | ⟨_, k', hk', hcases⟩ | ⟨_, hcol⟩
      · omega
      · dsimp only [botC] at hc; split_ifs at hc with hev <;> rcases hcases with ⟨he2, hcol⟩ | ⟨ho2, hcol⟩ <;> omega
      · dsimp only [botC] at hc; split_ifs at hc with hev <;> omega
  have hold_disj_old : ∀ (a b : Fin t), a ≠ b → ∀ p ∈ oldBr a, p ∉ oldBr b := by
    have hlt_case : ∀ (a b : Fin t), a.1 < b.1 → ∀ p ∈ oldBr a, p ∉ oldBr b := by
      intro a b hab p hp1 hp2
      have h1 := hold_char a p hp1
      have h2 := hold_char b p hp2
      have hca : prev.topCol a < 2 * r' := h2r' ▸ prev.topCol_lt a
      have hcb : prev.topCol b < 2 * r' := h2r' ▸ prev.topCol_lt b
      have hcol_lt : prev.topCol a < prev.topCol b := prev.topCol_mono a b hab
      have htopC_gt : topC (t - 1 - b.1) < topC (t - 1 - a.1) := by
        dsimp only [topC]; split_ifs <;> omega
      have hbotC_gt : botC (t - 1 - b.1) < botC (t - 1 - a.1) := by
        dsimp only [botC]; split_ifs <;> omega
      have htopCa_ge : 2 * r' ≤ topC (t - 1 - a.1) := by dsimp only [topC]; split_ifs <;> omega
      have htopCb_ge : 2 * r' ≤ topC (t - 1 - b.1) := by dsimp only [topC]; split_ifs <;> omega
      have hbotCa_ge : 2 * r' ≤ botC (t - 1 - a.1) := by dsimp only [botC]; split_ifs <;> omega
      have hbotCb_ge : 2 * r' ≤ botC (t - 1 - b.1) := by dsimp only [botC]; split_ifs <;> omega
      have hab_ne : a ≠ b := fun h => by subst h; omega
      rcases h1 with ⟨h1a, h1b, h1c, h1d⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
        rcases h2 with ⟨h2a, h2b, h2c, h2d⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩
      · exact prev.disj a b hab_ne (p.1 - t, p.2) h1d h2d
      · have hpt : p.1 = t := by omega
        have hq0 : (0, prev.topCol b) ∈ prev.branch a := by
          have : (p.1 - t, p.2) = (0, prev.topCol b) := Prod.ext (by omega) h2a
          exact this ▸ h1d
        exact prev.disj a b hab_ne (0, prev.topCol b) hq0 (prev.topCol_mem b)
      · omega
      · omega
      · omega
      · have hpt : p.1 = t := by omega
        have hq0 : (0, prev.topCol a) ∈ prev.branch b := by
          have : (p.1 - t, p.2) = (0, prev.topCol a) := Prod.ext (by omega) h1a
          exact this ▸ h2d
        exact prev.disj a b hab_ne (0, prev.topCol a) (prev.topCol_mem a) hq0
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    intro a b hab p hp1 hp2
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · exact hlt_case a b hlt p hp1 hp2
    · exact hlt_case b a hgt p hp2 hp1
  have hraw_disj : ∀ a b : Fin (t + 1), a ≠ b → ∀ p ∈ rawBr a, p ∉ rawBr b := by
    intro a b hab p hp1 hp2
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    dsimp only [rawBr] at hp1 hp2
    split_ifs at hp1 hp2 with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
    · omega
    · exact hold_disj_new _ p hp1 hp2
    · exact hold_disj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) p hp1 hp2
    · exact hold_disj_new _ p hp2 hp1
    · omega
    · exact hold_disj_new _ p hp2 hp1
    · exact hold_disj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) p hp1 hp2
    · exact hold_disj_new _ p hp1 hp2
    · exact hold_disj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) p hp1 hp2
  -- Connectivity of `oldBr a` and `newBr` in `crossGrid r`
  have hold_conn : ∀ a : Fin t, (crossGrid r).IsConnectedSet
      {v | ∃ p ∈ oldBr a, v = gridVertex (2 * r) p.1 p.2} := by
    intro a
    set k := t - 1 - a.1
    set ca := prev.topCol a
    set tc := topC k
    set bc := botC k
    have hca : ca < 2 * r' := h2r' ▸ prev.topCol_lt a
    have htc_ge : 2 * r' ≤ tc := by dsimp only [tc, topC]; split_ifs <;> omega
    have htc_lt : tc < 2 * r := by dsimp only [tc, topC]; split_ifs <;> omega
    have hbc_lt : bc < 2 * r := by dsimp only [bc, botC]; split_ifs <;> omega
    -- 5 connected pieces: embedded prev branch, up-leg, horiz-leg, down-top-leg, down-bot-leg
    let S1 : Set ℕ := {v | ∃ p ∈ ((prev.branch a).map fun q => (t + q.1, q.2)), v = gridVertex (2 * r) p.1 p.2}
    let S2 : Set ℕ := {v | ∃ p ∈ ((List.range (t - a.1 + 1)).map fun d => (a.1 + d, ca)), v = gridVertex (2 * r) p.1 p.2}
    let S3 : Set ℕ := {v | ∃ p ∈ ((List.range (tc - ca + 1)).map fun d => (a.1, ca + d)), v = gridVertex (2 * r) p.1 p.2}
    let S4 : Set ℕ := {v | ∃ p ∈ ((List.range (r - 1 - a.1 + 1)).map fun d => (a.1 + d, tc)), v = gridVertex (2 * r) p.1 p.2}
    let S5 : Set ℕ := {v | ∃ p ∈ ((List.range r).map fun d => (r + d, bc)), v = gridVertex (2 * r) p.1 p.2}
    have hS1 : (crossGrid r).IsConnectedSet S1 := by
      have hprev := prev.conn a
      have : Nonempty S1 := ⟨⟨gridVertex (2 * r) t ca, (t, ca),
        List.mem_map.mpr ⟨(0, ca), prev.topCol_mem a, by simp⟩, rfl⟩⟩
      exact SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => by
        rcases hu with ⟨_, hu_m, rfl⟩; rcases List.mem_map.mp hu_m with ⟨pu, hpu, rfl⟩
        rcases hv with ⟨_, hv_m, rfl⟩; rcases List.mem_map.mp hv_m with ⟨pv, hpv, rfl⟩
        obtain ⟨w⟩ := hprev.preconnected
          ⟨gridVertex (t * (t - 1)) pu.1 pu.2, pu, hpu, rfl⟩
          ⟨gridVertex (t * (t - 1)) pv.1 pv.2, pv, hpv, rfl⟩
        have hmap : ∀ {x y : {v | ∃ p ∈ prev.branch a, v = gridVertex (t * (t - 1)) p.1 p.2}},
            ((crossGrid r').adj.induce _).Walk x y →
            ∀ {px py : ℕ × ℕ} (hpx : px ∈ prev.branch a) (hpy : py ∈ prev.branch a),
              x.1 = gridVertex (t * (t - 1)) px.1 px.2 →
              y.1 = gridVertex (t * (t - 1)) py.1 py.2 →
              ((crossGrid r).adj.induce S1).Reachable
                ⟨gridVertex (2 * r) (t + px.1) px.2, (t + px.1, px.2), List.mem_map.mpr ⟨px, hpx, rfl⟩, rfl⟩
                ⟨gridVertex (2 * r) (t + py.1) py.2, (t + py.1, py.2), List.mem_map.mpr ⟨py, hpy, rfl⟩, rfl⟩ := by
          intro x y walk
          induction walk with
          | nil =>
            intro px py hpx hpy h1 h2
            have hb1 := prev.inBounds a px hpx
            have hb2 := prev.inBounds a py hpy
            have heq := gridVertex_inj hb1.2 hb2.2 (h1.symm.trans h2)
            have hp_eq : px = py := Prod.ext heq.1 heq.2
            subst hp_eq; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj rest ih =>
            intro px py hpx hpy h1 h2
            rcases x₂.2 with ⟨pm, hpm, hm⟩
            have hb1 := prev.inBounds a px hpx
            have hbm := prev.inBounds a pm hpm
            have hadj' : (crossGrid r').adj.Adj (gridVertex (2 * r') px.1 px.2) (gridVertex (2 * r') pm.1 pm.2) := by
              rw [h2r', ← h1, ← hm]; exact hadj
            have hstep : (crossGrid r).adj.Adj
                (gridVertex (2 * r) (t + px.1) px.2) (gridVertex (2 * r) (t + pm.1) pm.2) := by
              have := crossGrid_adj_embed (s := t) (by omega) (by omega) (by omega) (by omega) hadj'
              simpa only [← hr_eq] using this
            have hstep' : ((crossGrid r).adj.induce S1).Adj
                ⟨gridVertex (2 * r) (t + px.1) px.2, (t + px.1, px.2), List.mem_map.mpr ⟨px, hpx, rfl⟩, rfl⟩
                ⟨gridVertex (2 * r) (t + pm.1) pm.2, (t + pm.1, pm.2), List.mem_map.mpr ⟨pm, hpm, rfl⟩, rfl⟩ := hstep
            exact (SimpleGraph.Adj.reachable hstep').trans (ih hpm hpy hm h2)
        exact hmap w hpu hpv rfl rfl
    have hS2 : (crossGrid r).IsConnectedSet S2 :=
      crossGrid_colSeg_conn (r₁ := a.1) (r₂ := t) (col := ca) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hS3 : (crossGrid r).IsConnectedSet S3 :=
      crossGrid_rowSeg_conn (row := a.1) (c₁ := ca) (c₂ := tc) (by omega) (by omega) htc_lt
    have hS4 : (crossGrid r).IsConnectedSet S4 :=
      crossGrid_colSeg_conn (r₁ := a.1) (r₂ := r - 1) (col := tc) (by omega) (by omega) htc_lt (Or.inl (by omega))
    have hS5 : (crossGrid r).IsConnectedSet S5 := by
      have h := crossGrid_colSeg_conn (r := r) (r₁ := r) (r₂ := 2 * r - 1) (col := bc)
        (by omega) (by omega) hbc_lt (Or.inr (le_refl r))
      have heq : 2 * r - 1 - r + 1 = r := by omega
      rwa [heq] at h
    have h12 : (crossGrid r).IsConnectedSet (S1 ∪ S2) :=
      isConnectedSet_union_of_inter hS1 hS2 (a := gridVertex (2 * r) t ca)
        ⟨(t, ca), List.mem_map.mpr ⟨(0, ca), prev.topCol_mem a, by simp⟩, rfl⟩
        ⟨(t, ca), List.mem_map.mpr ⟨t - a.1, List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le (by omega : a.1 ≤ t)]⟩, rfl⟩
    have h123 : (crossGrid r).IsConnectedSet ((S1 ∪ S2) ∪ S3) :=
      isConnectedSet_union_of_inter h12 hS3 (a := gridVertex (2 * r) a.1 ca)
        (Or.inr ⟨(a.1, ca), List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩)
        ⟨(a.1, ca), List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩
    have h1234 : (crossGrid r).IsConnectedSet (((S1 ∪ S2) ∪ S3) ∪ S4) :=
      isConnectedSet_union_of_inter h123 hS4 (a := gridVertex (2 * r) a.1 tc)
        (Or.inr ⟨(a.1, tc), List.mem_map.mpr ⟨tc - ca, List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le (by omega : ca ≤ tc)]⟩, rfl⟩)
        ⟨(a.1, tc), List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩
    have hdiag : (crossGrid r).adj.Adj (gridVertex (2 * r) (r - 1) tc) (gridVertex (2 * r) r bc) := by
      dsimp only [tc, bc, topC, botC]
      have hk_lt : r' + k < r := by omega
      split_ifs with hev
      · have h1 := crossGrid_adj_diag2 (r := r) (k := r' + k) hk_lt
        simpa only [show 2 * (r' + k) + 1 = 2 * r' + 2 * k + 1 by omega,
          show 2 * (r' + k) = 2 * r' + 2 * k by omega] using h1
      · have h1 := crossGrid_adj_diag1 (r := r) (k := r' + k) hk_lt
        simpa only [show 2 * (r' + k) + 1 = 2 * r' + 2 * k + 1 by omega,
          show 2 * (r' + k) = 2 * r' + 2 * k by omega] using h1
    have h12345 : (crossGrid r).IsConnectedSet ((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) :=
      ktw_isConnectedSet_union_of_adj h1234 hS5
        (a := gridVertex (2 * r) (r - 1) tc) (b := gridVertex (2 * r) r bc)
        (Or.inr ⟨(r - 1, tc), List.mem_map.mpr ⟨r - 1 - a.1, List.mem_range.mpr (by omega),
          by simp [Nat.add_sub_of_le (by omega : a.1 ≤ r - 1)]⟩, rfl⟩)
        ⟨(r, bc), List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩
        hdiag
    have hset_eq : ((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) =
        {v | ∃ p ∈ oldBr a, v = gridVertex (2 * r) p.1 p.2} := by
      ext v
      simp only [S1, S2, S3, S4, S5, oldBr, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · intro h
        rcases h with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
        · exact ⟨p, Or.inl (Or.inl (Or.inl (Or.inl hp))), rfl⟩
        · exact ⟨p, Or.inl (Or.inl (Or.inl (Or.inr hp))), rfl⟩
        · exact ⟨p, Or.inl (Or.inl (Or.inr hp)), rfl⟩
        · exact ⟨p, Or.inl (Or.inr hp), rfl⟩
        · exact ⟨p, Or.inr hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        rcases hp with (((hp | hp) | hp) | hp) | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))
        · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
        · exact Or.inr ⟨p, hp, rfl⟩
    rwa [hset_eq] at h12345
  have hnew_conn : (crossGrid r).IsConnectedSet
      {v | ∃ p ∈ newBr, v = gridVertex (2 * r) p.1 p.2} := by
    let Sz : Set ℕ := {v | ∃ p ∈ zigzag, v = gridVertex (2 * r) p.1 p.2}
    let Sl : Set ℕ := {v | ∃ p ∈ ((List.range r).map fun d => (r + d, 2 * r' + 1)), v = gridVertex (2 * r) p.1 p.2}
    have hSz : (crossGrid r).IsConnectedSet Sz := by
      have hset : Sz = {v | v ∈ zigzag.map fun p => gridVertex (2 * r) p.1 p.2} := by
        ext v; simp [Sz, eq_comm]
      rw [hset]
      have hgo_len : ∀ m, ((List.range m).flatMap fun k =>
          if k % 2 = 0 then [(r - 1, 2 * r' + 2 * k), (r, 2 * r' + 2 * k + 1)]
          else [(r, 2 * r' + 2 * k), (r - 1, 2 * r' + 2 * k + 1)]).length = 2 * m := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihm, List.flatMap_singleton]
          split_ifs <;> simp <;> omega
      have hlen : zigzag.length = 2 * t := hgo_len t
      have hget : ∀ (j : ℕ) (hj : j < 2 * t),
          zigzag[j]'(by omega) =
            let k := j / 2
            if j % 2 = 0 then (if k % 2 = 0 then (r - 1, 2 * r' + 2 * k) else (r, 2 * r' + 2 * k))
            else (if k % 2 = 0 then (r, 2 * r' + 2 * k + 1) else (r - 1, 2 * r' + 2 * k + 1)) := by
        have hgo : ∀ m (j : ℕ) (hj : j < 2 * m),
            ((List.range m).flatMap fun k =>
              if k % 2 = 0 then [(r - 1, 2 * r' + 2 * k), (r, 2 * r' + 2 * k + 1)]
              else [(r, 2 * r' + 2 * k), (r - 1, 2 * r' + 2 * k + 1)])[j]'(by rw [hgo_len m]; exact hj) =
              let k := j / 2
              if j % 2 = 0 then (if k % 2 = 0 then (r - 1, 2 * r' + 2 * k) else (r, 2 * r' + 2 * k))
              else (if k % 2 = 0 then (r, 2 * r' + 2 * k + 1) else (r - 1, 2 * r' + 2 * k + 1)) := by
          intro m; induction m with
          | zero => intro j hj; omega
          | succ m ihm =>
            intro j hj
            have hlen_m := hgo_len m
            simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            by_cases hjm : j < 2 * m
            · rw [List.getElem_append_left (by omega)]
              exact ihm j hjm
            · rw [List.getElem_append_right (by omega)]
              have hk : j / 2 = m := by omega
              rcases Nat.eq_or_lt_of_le (show 2 * m ≤ j by omega) with rfl | hgt
              · have hev : (2 * m) % 2 = 0 := by omega
                simp only [hk, hev, ↓reduceIte, hlen_m, Nat.sub_self]
                split_ifs <;> rfl
              · have hjeq : j = 2 * m + 1 := by omega
                subst hjeq
                have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
                simp only [hk, hodd, ↓reduceIte, hlen_m, show 2 * m + 1 - 2 * m = 1 by omega]
                split_ifs <;> rfl
        exact hgo t
      apply ktw_isConnectedSet_of_chain (by intro h; have := congrArg List.length h; simp [hlen] at this; omega)
      intro j hj
      simp only [List.length_map, hlen] at hj
      simp only [List.getElem_map]
      rw [hget j (by omega), hget (j + 1) hj]
      by_cases hje : j % 2 = 0
      · have hj1 : (j + 1) % 2 ≠ 0 := by omega
        have hdiv : (j + 1) / 2 = j / 2 := by omega
        have hk_lt : r' + j / 2 < r := by omega
        simp only [hje, hj1, hdiv, ↓reduceIte]
        split_ifs with hke
        · simpa only [show 2 * (r' + j / 2) = 2 * r' + 2 * (j / 2) by omega,
            show 2 * (r' + j / 2) + 1 = 2 * r' + 2 * (j / 2) + 1 by omega] using
            crossGrid_adj_diag1 (r := r) (k := r' + j / 2) hk_lt
        · simpa only [show 2 * (r' + j / 2) = 2 * r' + 2 * (j / 2) by omega,
            show 2 * (r' + j / 2) + 1 = 2 * r' + 2 * (j / 2) + 1 by omega] using
            (crossGrid_adj_diag2 (r := r) (k := r' + j / 2) hk_lt).symm
      · have hj1 : (j + 1) % 2 = 0 := by omega
        have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
        simp only [hje, hj1, hdiv, ↓reduceIte]
        by_cases hke : (j / 2) % 2 = 0
        · have hke1 : (j / 2 + 1) % 2 ≠ 0 := by omega
          simp only [hke, hke1, ↓reduceIte]
          have hstep : 2 * r' + 2 * (j / 2 + 1) = (2 * r' + 2 * (j / 2) + 1) + 1 := by omega
          rw [hstep]; exact crossGrid_adj_horiz (by omega) (by omega)
        · have hke1 : (j / 2 + 1) % 2 = 0 := by omega
          simp only [hke, hke1, ↓reduceIte]
          have hstep : 2 * r' + 2 * (j / 2 + 1) = (2 * r' + 2 * (j / 2) + 1) + 1 := by omega
          rw [hstep]; exact crossGrid_adj_horiz (by omega) (by omega)
    have hSl : (crossGrid r).IsConnectedSet Sl := by
      have h := crossGrid_colSeg_conn (r := r) (r₁ := r) (r₂ := 2 * r - 1) (col := 2 * r' + 1)
        (by omega) (by omega) (by omega) (Or.inr (le_refl r))
      have heq : 2 * r - 1 - r + 1 = r := by omega
      rwa [heq] at h
    have hU := isConnectedSet_union_of_inter hSz hSl (a := gridVertex (2 * r) r (2 * r' + 1))
      ⟨(r, 2 * r' + 1), List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩
      ⟨(r, 2 * r' + 1), List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩
    have hset_eq : Sz ∪ Sl = {v | ∃ p ∈ newBr, v = gridVertex (2 * r) p.1 p.2} := by
      ext v
      simp only [Sz, Sl, newBr, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨p, Or.inl hp, rfl⟩
        · exact ⟨p, Or.inr hp, rfl⟩
      · rintro ⟨p, hp | hp, rfl⟩
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr ⟨p, hp, rfl⟩
    rwa [hset_eq] at hU
  -- Adjacencies between all pairs of `rawBr`
  have hold_adj_old : ∀ a b : Fin t, a ≠ b →
      ∃ p ∈ oldBr a, ∃ q ∈ oldBr b,
        (crossGrid r).adj.Adj (gridVertex (2 * r) p.1 p.2) (gridVertex (2 * r) q.1 q.2) := by
    intro a b hab
    obtain ⟨p, hp, q, hq, hadj⟩ := prev.adj a b hab
    have hpb := prev.inBounds a p hp
    have hqb := prev.inBounds b q hq
    refine ⟨(t + p.1, p.2), ?_, (t + q.1, q.2), ?_, ?_⟩
    · simp only [oldBr, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    · simp only [oldBr, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    · have hadj' : (crossGrid r').adj.Adj (gridVertex (2 * r') p.1 p.2) (gridVertex (2 * r') q.1 q.2) := by
        rwa [h2r']
      have h1 := crossGrid_adj_embed (s := t) (by omega) (by omega) (by omega) (by omega) hadj'
      simpa only [← hr_eq] using h1
  have hold_adj_new : ∀ a : Fin t,
      ∃ p ∈ oldBr a, ∃ q ∈ newBr,
        (crossGrid r).adj.Adj (gridVertex (2 * r) p.1 p.2) (gridVertex (2 * r) q.1 q.2) := by
    intro a
    set k := t - 1 - a.1
    by_cases hev : k % 2 = 0
    · -- `k` even: `(r - 1, 2r' + 2k + 1) ∈ oldBr a` is adjacent to `(r - 1, 2r' + 2k) ∈ newBr`!
      have hev' : (t - 1 - a.1) % 2 = 0 := hev
      refine ⟨(r - 1, 2 * r' + 2 * k + 1), ?_, (r - 1, 2 * r' + 2 * k), ?_, ?_⟩
      · simp only [oldBr, topC, hev', ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨r - 1 - a.1, by omega, by simp [Nat.add_sub_of_le (by omega : a.1 ≤ r - 1), k]⟩)
      · simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl ⟨k, by omega, by simp [hev]⟩
      · exact (crossGrid_adj_horiz (r := r) (by omega) (by omega)).symm
    · -- `k` odd: `(r, 2r' + 2k + 1) ∈ oldBr a` is adjacent to `(r, 2r' + 2k) ∈ newBr`!
      have hne' : (t - 1 - a.1) % 2 ≠ 0 := hev
      refine ⟨(r, 2 * r' + 2 * k + 1), ?_, (r, 2 * r' + 2 * k), ?_, ?_⟩
      · simp only [oldBr, botC, hne', ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨0, by omega, by simp [k]⟩
      · simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl ⟨k, by omega, by simp [hev]⟩
      · exact (crossGrid_adj_horiz (r := r) (by omega) (by omega)).symm
  -- Assemble reflected `CrossCliqueModel (t + 1)`
  have hsub1 : t + 1 - 1 = t := Nat.add_sub_cancel t 1
  refine
    { branch := br
      topCol := tCol
      inBounds := fun a p hp => by
        simp only [hsub1]
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hb := hraw_bounds a q hq
        dsimp only [refl]; rw [← h2r]; exact ⟨by omega, hb.2⟩
      topCol_lt := fun a => by
        simp only [hsub1]
        rw [← h2r]; dsimp only [tCol, botC]; split_ifs <;> omega
      topCol_mono := fun a b hab => by
        dsimp only [tCol, botC]
        split_ifs <;> omega
      topCol_mem := fun a => by
        simp only [br, List.mem_map]
        refine ⟨(2 * r - 1, tCol a), ?_, by simp [refl]⟩
        dsimp only [rawBr, tCol]
        split_ifs with h0 h1
        · simp only [oldBr, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨r - 1, by omega, by simp [show r + (r - 1) = 2 * r - 1 by omega]⟩
        · simp only [newBr, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨r - 1, by omega, by simp [show r + (r - 1) = 2 * r - 1 by omega]⟩
        · simp only [oldBr, List.mem_append, List.mem_map, List.mem_range]
          have hidx : t - 1 - (t - a.1) = a.1 - 1 := by omega
          exact Or.inr ⟨r - 1, by omega, by simp [hidx, show r + (r - 1) = 2 * r - 1 by omega]⟩
      conn := fun a => by
        simp only [hsub1]
        have hconn_raw : (crossGrid r).IsConnectedSet
            {v | ∃ p ∈ rawBr a, v = gridVertex (2 * r) p.1 p.2} := by
          dsimp only [rawBr]; split_ifs with h0 h1
          · exact hold_conn _
          · exact hnew_conn
          · exact hold_conn _
        have hnonempty : ({v | ∃ p ∈ br a, v = gridVertex ((t + 1) * t) p.1 p.2} : Set ℕ).Nonempty := by
          obtain ⟨⟨u, pu, hpu, rfl⟩⟩ := hconn_raw.nonempty
          exact ⟨gridVertex ((t + 1) * t) (refl pu).1 (refl pu).2, refl pu, List.mem_map.mpr ⟨pu, hpu, rfl⟩, rfl⟩
        have : Nonempty {v | ∃ p ∈ br a, v = gridVertex ((t + 1) * t) p.1 p.2} := hnonempty.to_subtype
        exact SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => by
          rcases hu with ⟨_, hu_m, rfl⟩; rcases List.mem_map.mp hu_m with ⟨pu, hpu, rfl⟩
          rcases hv with ⟨_, hv_m, rfl⟩; rcases List.mem_map.mp hv_m with ⟨pv, hpv, rfl⟩
          obtain ⟨w⟩ := hconn_raw.preconnected
            ⟨gridVertex (2 * r) pu.1 pu.2, pu, hpu, rfl⟩
            ⟨gridVertex (2 * r) pv.1 pv.2, pv, hpv, rfl⟩
          have hmap : ∀ {x y : {v | ∃ p ∈ rawBr a, v = gridVertex (2 * r) p.1 p.2}},
              ((crossGrid r).adj.induce _).Walk x y →
              ∀ {px py : ℕ × ℕ} (hpx : px ∈ rawBr a) (hpy : py ∈ rawBr a),
                x.1 = gridVertex (2 * r) px.1 px.2 →
                y.1 = gridVertex (2 * r) py.1 py.2 →
                ((crossGrid r).adj.induce {v | ∃ p ∈ br a, v = gridVertex ((t + 1) * t) p.1 p.2}).Reachable
                  ⟨gridVertex ((t + 1) * t) (refl px).1 (refl px).2, refl px, List.mem_map.mpr ⟨px, hpx, rfl⟩, rfl⟩
                  ⟨gridVertex ((t + 1) * t) (refl py).1 (refl py).2, refl py, List.mem_map.mpr ⟨py, hpy, rfl⟩, rfl⟩ := by
            intro x y walk
            induction walk with
            | nil =>
              intro px py hpx hpy h1 h2
              have hb1 := hraw_bounds a px hpx
              have hb2 := hraw_bounds a py hpy
              have heq := gridVertex_inj hb1.2 hb2.2 (h1.symm.trans h2)
              have hp_eq : px = py := Prod.ext heq.1 heq.2
              subst hp_eq; exact SimpleGraph.Reachable.refl _
            | @cons x₁ x₂ _ hadj _ ih =>
              intro px py hpx hpy h1 h2
              rcases x₂.2 with ⟨pm, hpm, hm⟩
              have hb1 := hraw_bounds a px hpx
              have hbm := hraw_bounds a pm hpm
              have hadj' : (crossGrid r).adj.Adj (gridVertex (2 * r) px.1 px.2) (gridVertex (2 * r) pm.1 pm.2) := by
                rw [← h1, ← hm]; exact hadj
              have hstep := crossGrid_adj_vreflect hb1.1 hb1.2 hbm.1 hbm.2 hadj'
              have hstep' : ((crossGrid r).adj.induce {v | ∃ p ∈ br a, v = gridVertex ((t + 1) * t) p.1 p.2}).Adj
                  ⟨gridVertex ((t + 1) * t) (refl px).1 (refl px).2, refl px, List.mem_map.mpr ⟨px, hpx, rfl⟩, rfl⟩
                  ⟨gridVertex ((t + 1) * t) (refl pm).1 (refl pm).2, refl pm, List.mem_map.mpr ⟨pm, hpm, rfl⟩, rfl⟩ := by
                show (crossGrid r).adj.Adj (gridVertex ((t + 1) * t) (refl px).1 (refl px).2)
                  (gridVertex ((t + 1) * t) (refl pm).1 (refl pm).2)
                simpa only [refl, ← h2r] using hstep
              exact (SimpleGraph.Adj.reachable hstep').trans (ih hpm hpy hm h2)
          exact hmap w hpu hpv rfl rfl
      disj := fun a b hab p hp hq => by
        rcases List.mem_map.mp hp with ⟨pu, hpu, rfl⟩
        rcases List.mem_map.mp hq with ⟨pv, hpv, heq⟩
        have hb1 := hraw_bounds a pu hpu
        have hb2 := hraw_bounds b pv hpv
        have hpeq : pu = pv := Prod.ext (by have := congrArg Prod.fst heq; dsimp only [refl] at this; omega)
          (congrArg Prod.snd heq).symm
        exact hraw_disj a b hab pu hpu (hpeq ▸ hpv)
      adj := fun a b hab => by
        simp only [hsub1]
        have hraw_adj : ∃ p ∈ rawBr a, ∃ q ∈ rawBr b,
            (crossGrid r).adj.Adj (gridVertex (2 * r) p.1 p.2) (gridVertex (2 * r) q.1 q.2) := by
          have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
          dsimp only [rawBr]
          split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
          · omega
          · exact hold_adj_new _
          · exact hold_adj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          · obtain ⟨p, hp, q, hq, h⟩ := hold_adj_new _; exact ⟨q, hq, p, hp, h.symm⟩
          · omega
          · obtain ⟨p, hp, q, hq, h⟩ := hold_adj_new _; exact ⟨q, hq, p, hp, h.symm⟩
          · exact hold_adj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          · exact hold_adj_new _
          · exact hold_adj_old _ _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        obtain ⟨p, hp, q, hq, hadj⟩ := hraw_adj
        have hpb := hraw_bounds a p hp
        have hqb := hraw_bounds b q hq
        have hrefl := crossGrid_adj_vreflect hpb.1 hpb.2 hqb.1 hqb.2 hadj
        refine ⟨refl p, List.mem_map.mpr ⟨p, hp, rfl⟩, refl q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        dsimp only [refl]
        have hdiv2 : 2 * r / 2 = r := Nat.mul_div_cancel_left r (by omega)
        simpa only [← h2r, hdiv2] using hrefl
      rows_ge := fun a => by
        -- `((rawBr a).map refl |>.map Prod.fst).toFinset` has the same card as `((rawBr a).map Prod.fst).toFinset`
        have hcard_refl : ((br a).map Prod.fst).toFinset.card = ((rawBr a).map Prod.fst).toFinset.card := by
          have himg : ((br a).map Prod.fst).toFinset =
              ((rawBr a).map Prod.fst).toFinset.image (fun i => 2 * r - 1 - i) := by
            ext x; simp [br, refl]
          rw [himg, Finset.card_image_of_injOn]
          intro x hx y hy hxy
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx hy
          rcases hx with ⟨px, hpx, rfl⟩; rcases hy with ⟨py, hpy, rfl⟩
          have hbx := hraw_bounds a px hpx; have hby := hraw_bounds a py hpy
          dsimp only at hxy; omega
        rw [hcard_refl]
        have hold_rows : ∀ x : Fin t, t + 1 ≤ ((oldBr x).map Prod.fst).toFinset.card := by
          intro x
          let prevRows := ((prev.branch x).map Prod.fst).toFinset
          have hsub : insert x.1 (prevRows.image (t + ·)) ⊆ ((oldBr x).map Prod.fst).toFinset := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_image, prevRows, List.mem_toFinset, List.mem_map] at hy ⊢
            rcases hy with rfl | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            · exact ⟨(x.1, prev.topCol x), by simp [oldBr], rfl⟩
            · exact ⟨(t + q.1, q.2), by simp only [oldBr, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩))), rfl⟩
          have hnot : x.1 ∉ prevRows.image (t + ·) := by
            simp only [Finset.mem_image]; rintro ⟨z, _, hz⟩; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => by omega)] at hle
          have hpr := prev.rows_ge x; change t ≤ prevRows.card at hpr; omega
        have hnew_rows : t + 1 ≤ ((newBr).map Prod.fst).toFinset.card := by
          have hsub : insert (r - 1) ((Finset.range r).image (r + ·)) ⊆ (newBr.map Prod.fst).toFinset := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map] at hy ⊢
            rcases hy with rfl | ⟨d, hd, rfl⟩
            · exact ⟨(r - 1, 2 * r'), by simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]; exact Or.inl ⟨0, by omega, by simp⟩, rfl⟩
            · exact ⟨(r + d, 2 * r' + 1), by simp only [newBr, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨d, hd, rfl⟩, rfl⟩
          have hnot : r - 1 ∉ (Finset.range r).image (r + ·) := by
            simp only [Finset.mem_image]; rintro ⟨d, _, hd⟩; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun _ _ h => by omega),
            Finset.card_range] at hle
          omega
        dsimp only [rawBr]; split_ifs
        · exact hold_rows _
        · exact hnew_rows
        · exact hold_rows _
      cols_ge := fun a => by
        have hcols_eq : ((br a).map Prod.snd) = (rawBr a).map Prod.snd := by
          simp [br, refl, List.map_map, Function.comp_def]
        rw [hcols_eq]
        have hold_cols : ∀ x : Fin t, t + 1 ≤ ((oldBr x).map Prod.snd).toFinset.card := by
          intro x
          let prevCols := ((prev.branch x).map Prod.snd).toFinset
          have hbc_ge : 2 * r' ≤ botC (t - 1 - x.1) := by dsimp only [botC]; split_ifs <;> omega
          have hsub : insert (botC (t - 1 - x.1)) prevCols ⊆ ((oldBr x).map Prod.snd).toFinset := by
            intro y hy
            simp only [Finset.mem_insert, prevCols, List.mem_toFinset, List.mem_map] at hy ⊢
            rcases hy with rfl | ⟨q, hq, rfl⟩
            · exact ⟨(r, botC (t - 1 - x.1)), by simp only [oldBr, List.mem_append, List.mem_map, List.mem_range]; exact Or.inr ⟨0, by omega, by simp⟩, rfl⟩
            · exact ⟨(t + q.1, q.2), by simp only [oldBr, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩))), rfl⟩
          have hnot : botC (t - 1 - x.1) ∉ prevCols := by
            simp only [prevCols, List.mem_toFinset, List.mem_map]; rintro ⟨q, hq, hqeq⟩
            have := (prev.inBounds x q hq).2; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hle
          have hpc := prev.cols_ge x; change t ≤ prevCols.card at hpc; omega
        have hnew_cols : t + 1 ≤ (newBr.map Prod.snd).toFinset.card := by
          have hsub : (Finset.range (2 * t)).image (2 * r' + ·) ⊆ (newBr.map Prod.snd).toFinset := by
            intro y hy
            simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map] at hy ⊢
            rcases hy with ⟨d, hd, rfl⟩
            by_cases hde : d % 2 = 0
            · by_cases hke : (d / 2) % 2 = 0
              · exact ⟨(r - 1, 2 * r' + d), by
                  simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨d / 2, by omega, by simp [hke, show 2 * (d / 2) = d by omega]⟩, rfl⟩
              · exact ⟨(r, 2 * r' + d), by
                  simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨d / 2, by omega, by simp [hke, show 2 * (d / 2) = d by omega]⟩, rfl⟩
            · by_cases hke : (d / 2) % 2 = 0
              · exact ⟨(r, 2 * r' + d), by
                  simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨d / 2, by omega, by simp [hke, show 2 * r' + 2 * (d / 2) + 1 = 2 * r' + d by omega]⟩, rfl⟩
              · exact ⟨(r - 1, 2 * r' + d), by
                  simp only [newBr, zigzag, List.mem_append, List.mem_flatMap, List.mem_range]
                  exact Or.inl ⟨d / 2, by omega, by simp [hke, show 2 * r' + 2 * (d / 2) + 1 = 2 * r' + d by omega]⟩, rfl⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range] at hle
          omega
        dsimp only [rawBr]; split_ifs
        · exact hold_cols _
        · exact hnew_cols
        · exact hold_cols _ }

private def crossCliqueModel_of_ge_two : ∀ t ≥ 2, CrossCliqueModel t
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => crossCliqueModel_two
  | t + 3, _ => crossCliqueModel_step (by omega) (crossCliqueModel_of_ge_two (t + 2) (by omega))

/-- **`[KTW18, Lemma 3.2]` (= `[KTW, Lemma 8.1]`, general grasped form)**:
Kawarabayashi, Thomas, and Wollan, *"A new proof of the flat wall theorem"*, JCTB 129 (2018),
pp. 204–238 (`arXiv:1207.6927`, Lemma 3.2).

For every `t ≥ 2` and `r = t * (t - 1) / 2`, `crossGrid r` (`H^1_{2r}`) contains a `K_t` minor
model `M` that is **grasped** by the underlying `2r × 2r` grid (`IsGraspedByGrid (2 * r) (2 * r) t M`).
It is stated in general grasped form, which `[KTW, Cor 8.2]` uses. -/
theorem ktw18_lemma_3_2 {t : ℕ} (ht : 2 ≤ t) :
    let r := t * (t - 1) / 2
    ∃ M : MinorModel,
      M.IsModel (completeGraph t) (crossGrid r) ∧
      IsGraspedByGrid (2 * r) (2 * r) t M := by
  intro r
  have h2r : 2 * r = t * (t - 1) := two_mul_tri t
  let C := crossCliqueModel_of_ge_two t ht
  let B : Fin (completeGraph t).n → List ℕ := fun a =>
    (C.branch a).map fun p => gridVertex (2 * r) p.1 p.2
  have hvalid : (completeGraph t).IsValid := by
    intro e he
    simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    rcases he with ⟨a, ha, b, hb, hopt⟩
    split_ifs at hopt with hab
    simp only [Option.some.injEq] at hopt; subst hopt; exact ⟨ha, hb⟩
  obtain ⟨M, hMod, hBr⟩ := exists_minorModel_of_branches (H := completeGraph t) (G := crossGrid r)
    hvalid B
    (fun a v hv => by
      rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
      have hb := C.inBounds a p hp
      exact gridVertex_lt (by omega) (by omega))
    (fun a => by
      have hset : {v | v ∈ B a} = {v | ∃ p ∈ C.branch a, v = gridVertex (t * (t - 1)) p.1 p.2} := by
        ext v; simp [B, h2r, eq_comm]
      rw [hset]; exact C.conn a)
    (fun a b hab => by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨q, hq, heq⟩
      have hpb := C.inBounds a p hp
      have hqb := C.inBounds b q hq
      have hpq := gridVertex_inj (by omega) (by omega) heq.symm
      exact C.disj a b hab p hp ((Prod.ext hpq.1 hpq.2) ▸ hq))
    (fun j => by
      have hj := hvalid ((completeGraph t).edge j) (List.getElem_mem j.2)
      have hne : ((completeGraph t).edge j).1 ≠ ((completeGraph t).edge j).2 := by
        have hmem := List.getElem_mem j.2
        change (completeGraph t).edge j ∈ (completeGraph t).edges at hmem
        simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
        rcases hmem with ⟨a, _, b, _, hopt⟩
        split_ifs at hopt with hab
        simp only [Option.some.injEq] at hopt
        have heq : (completeGraph t).edge j = (a, b) := hopt.symm
        rw [heq]; omega
      obtain ⟨p, hp, q, hq, hadj⟩ := C.adj ⟨_, hj.1⟩ ⟨_, hj.2⟩ (fun h => hne (congrArg Fin.val h))
      refine ⟨hj.1, hj.2, gridVertex (2 * r) p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩,
        gridVertex (2 * r) q.1 q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
      simpa only [h2r] using hadj)
  refine ⟨M, hMod, ?_⟩
  classical
  intro x hx
  have hbx : M.branchSet x = {v | v ∈ B ⟨x, hx⟩} := hBr ⟨x, hx⟩
  constructor
  · have hsub : ((C.branch ⟨x, hx⟩).map Prod.fst).toFinset ⊆
        (Finset.range (2 * r)).filter fun i => ∃ j < 2 * r, gridVertex (2 * r) i j ∈ M.branchSet x := by
      intro i hi
      rw [List.mem_toFinset, List.mem_map] at hi
      rcases hi with ⟨p, hp, rfl⟩
      have hpb := C.inBounds ⟨x, hx⟩ p hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, p.2, by omega, ?_⟩
      rw [hbx]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact le_trans (C.rows_ge ⟨x, hx⟩) (Finset.card_le_card hsub)
  · have hsub : ((C.branch ⟨x, hx⟩).map Prod.snd).toFinset ⊆
        (Finset.range (2 * r)).filter fun j => ∃ i < 2 * r, gridVertex (2 * r) i j ∈ M.branchSet x := by
      intro j hj
      rw [List.mem_toFinset, List.mem_map] at hj
      rcases hj with ⟨p, hp, rfl⟩
      have hpb := C.inBounds ⟨x, hx⟩ p hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, p.1, by omega, ?_⟩
      rw [hbx]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact le_trans (C.cols_ge ⟨x, hx⟩) (Finset.card_le_card hsub)

/-! ## Section 2: Transitivity of minors, grid embeddings, and `[KTW18, Lemma 4.3]` -/

/-! ### 2.1 Transitivity of `MinorModel.IsModel` -/

private lemma minorModel_adj_of_edge {H G : Graph} {M : MinorModel} (hM : M.IsModel H G)
    (hH : H.IsValid) (j : Fin H.m) (hne : (H.edge j).1 ≠ (H.edge j).2) :
    ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2, G.adj.Adj a b := by
  have hj := hH (H.edge j) (List.getElem_mem j.2)
  obtain ⟨hm, a, ha, b, hb, hjoins⟩ := hM.2.2.2.2.2 j
  have hab : a ≠ b := fun h => by
    subst h
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ hj.1 _ hj.2 hne) ha hb
  exact ⟨a, ha, b, hb, hab, G.edge ⟨M.edge.getD j.1 0, hm⟩, List.getElem_mem hm, hjoins⟩

private lemma minorModel_adj_of_adj {H G : Graph} {M : MinorModel} (hM : M.IsModel H G)
    (hH : H.IsValid) {u v : ℕ} (huv : H.adj.Adj u v) :
    ∃ a ∈ M.branchSet u, ∃ b ∈ M.branchSet v, G.adj.Adj a b := by
  rcases huv with ⟨hne, e, he, hjoins⟩
  rw [List.mem_iff_getElem] at he
  rcases he with ⟨j, hj, rfl⟩
  have hedge : H.edge ⟨j, hj⟩ = H.edges[j]'hj := rfl
  have hne' : (H.edge ⟨j, hj⟩).1 ≠ (H.edge ⟨j, hj⟩).2 := by
    rw [hedge]
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq <;> exact hne (by omega)
  obtain ⟨a, ha, b, hb, hadj⟩ := minorModel_adj_of_edge hM hH ⟨j, hj⟩ hne'
  rw [hedge] at ha hb
  rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, h1 ▸ ha, b, h2 ▸ hb, hadj⟩
  · exact ⟨b, h2 ▸ hb, a, h1 ▸ ha, hadj.symm⟩

/-- Transitivity of minor models: if `H₁` is a minor of `H₂` and `H₂` is a minor of `G`
(with `H₁` valid and loopless, and `H₂` valid), then `H₁` is a minor of `G`. -/
theorem hasMinor_trans {H₁ H₂ G : Graph}
    (hH₁ : H₁.IsValid) (hH₁_nl : ∀ e ∈ H₁.edges, e.1 ≠ e.2) (hH₂ : H₂.IsValid)
    (h12 : H₁.HasMinor H₂) (h23 : H₂.HasMinor G) : H₁.HasMinor G := by
  obtain ⟨M₁, hM₁⟩ := h12
  obtain ⟨M₂, hM₂⟩ := h23
  let B : Fin H₁.n → List ℕ := fun x =>
    (M₁.branch.getD x.1 []).flatMap (fun y => M₂.branch.getD y [])
  have hmem_B : ∀ (x : Fin H₁.n) (v : ℕ),
      v ∈ B x ↔ ∃ y ∈ M₁.branchSet x.1, v ∈ M₂.branchSet y := by
    intro x v
    simp only [B, List.mem_flatMap, MinorModel.branchSet, Set.mem_ofPred_eq]
  obtain ⟨M, hMod, _⟩ := exists_minorModel_of_branches hH₁ B
    (fun x v hv => by
      rw [hmem_B] at hv
      rcases hv with ⟨y, hy, hv'⟩
      exact hM₂.2.2.1 y (hM₁.2.2.1 x.1 x.2 y hy) v hv')
    (fun x => by
      have hconn₁ := hM₁.2.2.2.1 x.1 x.2
      obtain ⟨⟨y₀, hy₀⟩⟩ := hconn₁.nonempty
      have hconn_y₀ := hM₂.2.2.2.1 y₀ (hM₁.2.2.1 x.1 x.2 y₀ hy₀)
      obtain ⟨⟨v₀, hv₀⟩⟩ := hconn_y₀.nonempty
      have hsub_reach : ∀ (y : ℕ) (hy : y ∈ M₁.branchSet x.1)
          (u : ℕ) (hu : u ∈ M₂.branchSet y) (v : ℕ) (hv : v ∈ M₂.branchSet y),
          (G.adj.induce {w | w ∈ B x}).Reachable
            ⟨u, (hmem_B x u).mpr ⟨y, hy, hu⟩⟩ ⟨v, (hmem_B x v).mpr ⟨y, hy, hv⟩⟩ := by
        intro y hy u hu v hv
        have hc := hM₂.2.2.2.1 y (hM₁.2.2.1 x.1 x.2 y hy)
        obtain ⟨w⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
        let f : G.adj.induce (M₂.branchSet y) →g G.adj.induce {w | w ∈ B x} :=
          ⟨fun z => ⟨z.1, (hmem_B x z.1).mpr ⟨y, hy, z.2⟩⟩, fun h => h⟩
        exact ⟨w.map f⟩
      have hstep : ∀ (y₁ y₂ : M₁.branchSet x.1),
          (H₂.adj.induce (M₁.branchSet x.1)).Adj y₁ y₂ →
          ∀ (u : ℕ) (hu : u ∈ M₂.branchSet y₁.1) (v : ℕ) (hv : v ∈ M₂.branchSet y₂.1),
            (G.adj.induce {w | w ∈ B x}).Reachable
              ⟨u, (hmem_B x u).mpr ⟨y₁.1, y₁.2, hu⟩⟩ ⟨v, (hmem_B x v).mpr ⟨y₂.1, y₂.2, hv⟩⟩ := by
        intro y₁ y₂ hadj u hu v hv
        obtain ⟨a, ha, b, hb, hab⟩ := minorModel_adj_of_adj hM₂ hH₂ hadj
        have h1 := hsub_reach y₁.1 y₁.2 u hu a ha
        have h2 : (G.adj.induce {w | w ∈ B x}).Reachable
            ⟨a, (hmem_B x a).mpr ⟨y₁.1, y₁.2, ha⟩⟩ ⟨b, (hmem_B x b).mpr ⟨y₂.1, y₂.2, hb⟩⟩ :=
          SimpleGraph.Adj.reachable hab
        have h3 := hsub_reach y₂.1 y₂.2 b hb v hv
        exact h1.trans (h2.trans h3)
      have hwalk_reach : ∀ (a b : M₁.branchSet x.1),
          (H₂.adj.induce (M₁.branchSet x.1)).Walk a b →
          ∀ (u : ℕ) (hu : u ∈ M₂.branchSet a.1) (v : ℕ) (hv : v ∈ M₂.branchSet b.1),
            (G.adj.induce {w | w ∈ B x}).Reachable
              ⟨u, (hmem_B x u).mpr ⟨a.1, a.2, hu⟩⟩ ⟨v, (hmem_B x v).mpr ⟨b.1, b.2, hv⟩⟩ := by
        intro a b w
        induction w with
        | @nil y => intro u hu v hv; exact hsub_reach y.1 y.2 u hu v hv
        | @cons y₁ y₂ y₃ hadj _ ih =>
          intro u hu v hv
          have hconn₂ := hM₂.2.2.2.1 y₂.1 (hM₁.2.2.1 x.1 x.2 y₂.1 y₂.2)
          obtain ⟨⟨u₂, hu₂⟩⟩ := hconn₂.nonempty
          exact (hstep y₁ y₂ hadj u hu u₂ hu₂).trans (ih u₂ hu₂ v hv)
      refine { preconnected := ?_, nonempty := ⟨⟨v₀, (hmem_B x v₀).mpr ⟨y₀, hy₀, hv₀⟩⟩⟩ }
      intro ⟨u, hu⟩ ⟨v, hv⟩
      rcases (hmem_B x u).mp hu with ⟨yu, hyu, hu'⟩
      rcases (hmem_B x v).mp hv with ⟨yv, hyv, hv'⟩
      obtain ⟨w⟩ := hconn₁.preconnected ⟨yu, hyu⟩ ⟨yv, hyv⟩
      exact hwalk_reach ⟨yu, hyu⟩ ⟨yv, hyv⟩ w u hu' v hv')
    (fun x₁ x₂ hne => by
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases (hmem_B x₁ v).mp hv₁ with ⟨y₁, hy₁, hv₁'⟩
      rcases (hmem_B x₂ v).mp hv₂ with ⟨y₂, hy₂, hv₂'⟩
      have hyne : y₁ ≠ y₂ := fun h => by
        subst h
        exact Set.disjoint_left.mp (hM₁.2.2.2.2.1 x₁.1 x₁.2 x₂.1 x₂.2 (fun he => hne (Fin.ext he))) hy₁ hy₂
      exact Set.disjoint_left.mp
        (hM₂.2.2.2.2.1 y₁ (hM₁.2.2.1 x₁.1 x₁.2 y₁ hy₁) y₂ (hM₁.2.2.1 x₂.1 x₂.2 y₂ hy₂) hyne)
        hv₁' hv₂')
    (fun j => by
      have hj := hH₁ (H₁.edge j) (List.getElem_mem j.2)
      have hne := hH₁_nl (H₁.edge j) (List.getElem_mem j.2)
      obtain ⟨y₁, hy₁, y₂, hy₂, hyadj⟩ := minorModel_adj_of_edge hM₁ hH₁ j hne
      obtain ⟨a, ha, b, hb, hadj⟩ := minorModel_adj_of_adj hM₂ hH₂ hyadj
      exact ⟨hj.1, hj.2, a, (hmem_B ⟨_, hj.1⟩ a).mpr ⟨y₁, hy₁, ha⟩,
        b, (hmem_B ⟨_, hj.2⟩ b).mpr ⟨y₂, hy₂, hb⟩, hadj⟩)
  exact ⟨M, hMod⟩

/-! ### 2.2 Grid embeddings and symmetry operations -/

/-- Natural-number distance `|a - b|`. -/
def natDist (a b : ℕ) : ℕ :=
  max (a - b) (b - a)

/-- An injective embedding of the `R × C` grid into a graph `G`. -/
structure GridEmbedding (G : Graph) (R C : ℕ) where
  toVert : ℕ → ℕ → ℕ
  lt_n : ∀ {i j}, i < R → j < C → toVert i j < G.n
  inj : ∀ {i₁ j₁ i₂ j₂}, i₁ < R → j₁ < C → i₂ < R → j₂ < C →
    toVert i₁ j₁ = toVert i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂
  adj_horiz : ∀ {i j}, i < R → j + 1 < C → G.adj.Adj (toVert i j) (toVert i (j + 1))
  adj_vert : ∀ {i j}, i + 1 < R → j < C → G.adj.Adj (toVert i j) (toVert (i + 1) j)

namespace GridEmbedding

/-- Canonical `GridEmbedding` of `grid R C` inside any graph `G` with `G.n = R * C` containing
all edges of `grid R C`. -/
def ofGrid {G : Graph} {R C : ℕ} (hn : G.n = R * C)
    (hsub : ∀ u v, (grid R C).adj.Adj u v → G.adj.Adj u v) : GridEmbedding G R C where
  toVert i j := gridVertex C i j
  lt_n hi hj := hn ▸ gridVertex_lt hi hj
  inj _ hj₁ _ hj₂ h := gridVertex_inj hj₁ hj₂ h
  adj_horiz hi hj := hsub _ _ (grid_adj_horiz hi hj)
  adj_vert hi hj := hsub _ _ (grid_adj_vert hi hj)

/-- Restrict a `GridEmbedding` to its top `R'` rows (`R' ≤ R`). -/
def restrictRows {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) (R' : ℕ) (hR' : R' ≤ R) :
    GridEmbedding G R' C where
  toVert := E.toVert
  lt_n hi hj := E.lt_n (lt_of_lt_of_le hi hR') hj
  inj hi₁ hj₁ hi₂ hj₂ h := E.inj (lt_of_lt_of_le hi₁ hR') hj₁ (lt_of_lt_of_le hi₂ hR') hj₂ h
  adj_horiz hi hj := E.adj_horiz (lt_of_lt_of_le hi hR') hj
  adj_vert hi hj := E.adj_vert (lt_of_lt_of_le hi hR') hj

/-- Transpose a `GridEmbedding` (swapping rows and columns). -/
def transpose {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) : GridEmbedding G C R where
  toVert i j := E.toVert j i
  lt_n hi hj := E.lt_n hj hi
  inj hi₁ hj₁ hi₂ hj₂ h := (E.inj hj₁ hi₁ hj₂ hi₂ h).symm
  adj_horiz hi hj := E.adj_vert hj hi
  adj_vert hi hj := E.adj_horiz hj hi

/-- Vertically flip a `GridEmbedding` (`i ↦ R - 1 - i`). -/
def flipVert {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) : GridEmbedding G R C where
  toVert i j := E.toVert (R - 1 - i) j
  lt_n hi hj := E.lt_n (by omega) hj
  inj hi₁ hj₁ hi₂ hj₂ h := by
    have ⟨h1, h2⟩ := E.inj (by omega) hj₁ (by omega) hj₂ h
    exact ⟨by omega, h2⟩
  adj_horiz hi hj := E.adj_horiz (by omega) hj
  adj_vert {i j} hi hj := by
    have hstep : R - 1 - i = (R - 1 - (i + 1)) + 1 := by omega
    rw [hstep]
    exact (E.adj_vert (by omega) hj).symm

/-- Horizontal segment `E.toVert i lo, ..., E.toVert i hi`. -/
def rowSeg {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) (i lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (fun d => E.toVert i (lo + d))

/-- Vertical segment `E.toVert lo j, ..., E.toVert hi j`. -/
def colSeg {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) (j lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (fun d => E.toVert (lo + d) j)

lemma mem_rowSeg_iff {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) {i lo hi v : ℕ} (h : lo ≤ hi) :
    v ∈ E.rowSeg i lo hi ↔ ∃ j, lo ≤ j ∧ j ≤ hi ∧ v = E.toVert i j := by
  simp only [rowSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨lo + d, by omega, by omega, rfl⟩
  · rintro ⟨j, hlo, hhi, rfl⟩; exact ⟨j - lo, by omega, by congr 1; omega⟩

lemma mem_colSeg_iff {G : Graph} {R C : ℕ} (E : GridEmbedding G R C) {j lo hi v : ℕ} (h : lo ≤ hi) :
    v ∈ E.colSeg j lo hi ↔ ∃ i, lo ≤ i ∧ i ≤ hi ∧ v = E.toVert i j := by
  simp only [colSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨lo + d, by omega, by omega, rfl⟩
  · rintro ⟨i, hlo, hhi, rfl⟩; exact ⟨i - lo, by omega, by congr 1; omega⟩

lemma isConnectedSet_rowSeg {G : Graph} {R C : ℕ} (E : GridEmbedding G R C)
    {i lo hi : ℕ} (hi_R : i < R) (hlo : lo ≤ hi) (hhi : hi < C) :
    G.IsConnectedSet {v | v ∈ E.rowSeg i lo hi} := by
  apply isConnectedSet_of_chain
  · intro hnil; have := congrArg List.length hnil; simp [rowSeg] at this; omega
  · intro k hk
    simp only [rowSeg, List.length_map, List.length_range] at hk
    simp only [rowSeg, List.getElem_map, List.getElem_range]
    have hs : lo + (k + 1) = (lo + k) + 1 := by omega
    rw [hs]
    exact E.adj_horiz hi_R (by omega)

lemma isConnectedSet_colSeg {G : Graph} {R C : ℕ} (E : GridEmbedding G R C)
    {j lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < R) (hj : j < C) :
    G.IsConnectedSet {v | v ∈ E.colSeg j lo hi} := by
  apply isConnectedSet_of_chain
  · intro hnil; have := congrArg List.length hnil; simp [colSeg] at this; omega
  · intro k hk
    simp only [colSeg, List.length_map, List.length_range] at hk
    simp only [colSeg, List.getElem_map, List.getElem_range]
    have hs : lo + (k + 1) = (lo + k) + 1 := by omega
    rw [hs]
    exact E.adj_vert (by omega) hj

end GridEmbedding

/-! ### 2.3 Combinatorial lemmas: Erdős–Szekeres, interval dichotomy, bucket pigeonhole -/

/-- **Erdős–Szekeres theorem**: every injective sequence `f : Fin n → ℕ` with `n ≥ a * b`
(`a, b ≥ 1`) contains either a strictly increasing subsequence of length `a` or a strictly
decreasing subsequence of length `b`. -/
private lemma erdos_szekeres {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : a * b ≤ n)
    (f : Fin n → ℕ) (hf : Function.Injective f) :
    (∃ s : Fin a → Fin n, StrictMono s ∧ StrictMono (f ∘ s)) ∨
    (∃ s : Fin b → Fin n, StrictMono s ∧ StrictAnti (f ∘ s)) := by
  classical
  -- Restrict to `Fin (a * b)`.
  let g : Fin (a * b) → ℕ := fun i => f ⟨i.1, lt_of_lt_of_le i.2 hn⟩
  have hg : Function.Injective g := fun i j h =>
    Fin.ext (by simpa [Fin.ext_iff] using hf h)
  -- For each `i : Fin (a * b)`, let `incSet i` be lengths `k ≤ i.1 + 1` of strictly increasing
  -- chains ending at `i`, and similarly `decSet i`.
  let hasInc : ℕ → Fin (a * b) → Prop := fun k i =>
    ∃ c : Fin k → Fin (a * b), StrictMono c ∧ StrictMono (g ∘ c) ∧
      ∀ h : 0 < k, c ⟨k - 1, by omega⟩ = i
  let hasDec : ℕ → Fin (a * b) → Prop := fun k i =>
    ∃ c : Fin k → Fin (a * b), StrictMono c ∧ StrictAnti (g ∘ c) ∧
      ∀ h : 0 < k, c ⟨k - 1, by omega⟩ = i
  by_cases hI : ∃ i, hasInc a i
  · obtain ⟨_, c, hc_m, hc_g, _⟩ := hI
    exact Or.inl ⟨fun j => ⟨(c j).1, lt_of_lt_of_le (c j).2 hn⟩,
      fun i j hij => hc_m hij, fun i j hij => hc_g hij⟩
  by_cases hD : ∃ i, hasDec b i
  · obtain ⟨_, c, hc_m, hc_g, _⟩ := hD
    exact Or.inr ⟨fun j => ⟨(c j).1, lt_of_lt_of_le (c j).2 hn⟩,
      fun i j hij => hc_m hij, fun i j hij => hc_g hij⟩
  exfalso
  -- Define `incLen i` = largest `k < a` with `hasInc (k + 1) i` (exists since `hasInc 1 i`).
  have hInc1 : ∀ i, hasInc 1 i := fun i =>
    ⟨fun _ => i, fun x y h => by omega, fun x y h => by omega, fun _ => rfl⟩
  have hDec1 : ∀ i, hasDec 1 i := fun i =>
    ⟨fun _ => i, fun x y h => by omega, fun x y h => by omega, fun _ => rfl⟩
  let incFin : Fin (a * b) → Finset ℕ := fun i => (Finset.range a).filter (fun k => hasInc (k + 1) i)
  let decFin : Fin (a * b) → Finset ℕ := fun i => (Finset.range b).filter (fun k => hasDec (k + 1) i)
  have hIncNE : ∀ i, (incFin i).Nonempty := fun i =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hInc1 i⟩⟩
  have hDecNE : ∀ i, (decFin i).Nonempty := fun i =>
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hDec1 i⟩⟩
  let incMax : Fin (a * b) → Fin a := fun i =>
    ⟨(incFin i).max' (hIncNE i), Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩
  let decMax : Fin (a * b) → Fin b := fun i =>
    ⟨(decFin i).max' (hDecNE i), Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    subst ha1
    have h0 : 0 < 1 * b := by omega
    exact hI ⟨⟨0, h0⟩, hInc1 ⟨0, h0⟩⟩
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 1 := by omega
    subst hb1
    have h0 : 0 < a * 1 := by omega
    exact hD ⟨⟨0, h0⟩, hDec1 ⟨0, h0⟩⟩
  have hIncLt : ∀ i, (incMax i).1 < a - 1 := by
    intro i
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem (incFin i) (hIncNE i))).2
    have hlt := (incMax i).2
    by_contra hge
    have heq : (incMax i).1 + 1 = a := by omega
    rw [heq] at hmem
    exact hI ⟨i, hmem⟩
  have hDecLt : ∀ i, (decMax i).1 < b - 1 := by
    intro i
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem (decFin i) (hDecNE i))).2
    have hlt := (decMax i).2
    by_contra hge
    have heq : (decMax i).1 + 1 = b := by omega
    rw [heq] at hmem
    exact hD ⟨i, hmem⟩
  let phi : Fin (a * b) → Fin (a - 1) × Fin (b - 1) := fun i =>
    (⟨(incMax i).1, hIncLt i⟩, ⟨(decMax i).1, hDecLt i⟩)
  have hcard : Fintype.card (Fin (a - 1) × Fin (b - 1)) < Fintype.card (Fin (a * b)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : (a - 1) * (b - 1) + a + b = a * b + 1 := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; ring
    omega
  obtain ⟨i, j, hij_ne, hphi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt phi hcard
  wlog hij : i < j generalizing i j
  · exact this j i (Ne.symm hij_ne) hphi_eq.symm (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hij_ne))
  have hinc_eq : (incMax i).1 = (incMax j).1 := congrArg (fun p => p.1.1) hphi_eq
  have hdec_eq : (decMax i).1 = (decMax j).1 := congrArg (fun p => p.2.1) hphi_eq
  have hgne : g i ≠ g j := fun h => hij_ne (hg h)
  rcases lt_or_gt_of_ne hgne with hlt | hgt
  · -- Extend the chain ending at `i` by `j`, contradicting maximality of `incMax j`.
    have hci : hasInc ((incMax i).1 + 1) i :=
      (Finset.mem_filter.mp (Finset.max'_mem (incFin i) (hIncNE i))).2
    rcases hci with ⟨c, hc_m, hc_g, hc_end⟩
    let k := (incMax i).1 + 1
    let c' : Fin (k + 1) → Fin (a * b) := fun x =>
      if hx : x.1 < k then c ⟨x.1, hx⟩ else j
    have hc'_has : hasInc (k + 1) j := by
      refine ⟨c', ?_, ?_, fun _ => ?_⟩
      · intro x y hxy
        dsimp only [c']
        split_ifs with hx hy hy
        · exact hc_m (show (⟨x.1, hx⟩ : Fin k) < ⟨y.1, hy⟩ from hxy)
        · have hxle : c ⟨x.1, hx⟩ ≤ c ⟨k - 1, by omega⟩ :=
            hc_m.monotone (show (⟨x.1, hx⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt hx)
          rw [hc_end (by omega)] at hxle
          exact lt_of_le_of_lt hxle hij
        · omega
        · omega
      · intro x y hxy
        dsimp only [Function.comp, c']
        split_ifs with hx hy hy
        · exact hc_g (show (⟨x.1, hx⟩ : Fin k) < ⟨y.1, hy⟩ from hxy)
        · have hxle : g (c ⟨x.1, hx⟩) ≤ g (c ⟨k - 1, by omega⟩) :=
            hc_g.monotone (show (⟨x.1, hx⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt hx)
          rw [hc_end (by omega)] at hxle
          exact lt_of_le_of_lt hxle hlt
        · omega
        · omega
      · dsimp only [c']
        exact dite_eq_right_iff.mpr (fun h => by omega)
    have hmem_k : k ∈ incFin j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hIncLt i; omega), hc'_has⟩
    have hle := Finset.le_max' (incFin j) k hmem_k
    change k ≤ (incMax j).1 at hle
    omega
  · -- Extend the decreasing chain ending at `i` by `j`.
    have hci : hasDec ((decMax i).1 + 1) i :=
      (Finset.mem_filter.mp (Finset.max'_mem (decFin i) (hDecNE i))).2
    rcases hci with ⟨c, hc_m, hc_g, hc_end⟩
    let k := (decMax i).1 + 1
    let c' : Fin (k + 1) → Fin (a * b) := fun x =>
      if hx : x.1 < k then c ⟨x.1, hx⟩ else j
    have hc'_has : hasDec (k + 1) j := by
      refine ⟨c', ?_, ?_, fun _ => ?_⟩
      · intro x y hxy
        dsimp only [c']
        by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
        · simp only [hx, hy, ↓reduceDIte]
          exact hc_m (show (⟨x.1, hx⟩ : Fin k) < ⟨y.1, hy⟩ from hxy)
        · simp only [hx, hy, ↓reduceDIte]
          have hxle : c ⟨x.1, hx⟩ ≤ c ⟨k - 1, by omega⟩ :=
            hc_m.monotone (show (⟨x.1, hx⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt hx)
          rw [hc_end (by omega)] at hxle
          exact lt_of_le_of_lt hxle hij
        · omega
        · omega
      · intro x y hxy
        dsimp only [Function.comp, c']
        by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
        · simp only [hx, hy, ↓reduceDIte]
          exact hc_g (show (⟨x.1, hx⟩ : Fin k) < ⟨y.1, hy⟩ from hxy)
        · simp only [hx, hy, ↓reduceDIte]
          have hxge : g (c ⟨k - 1, by omega⟩) ≤ g (c ⟨x.1, hx⟩) :=
            hc_g.antitone (show (⟨x.1, hx⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt hx)
          rw [hc_end (by omega)] at hxge
          exact lt_of_lt_of_le hgt hxge
        · omega
        · omega
      · dsimp only [c']
        exact dite_eq_right_iff.mpr (fun h => by omega)
    have hmem_k : k ∈ decFin j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hDecLt i; omega), hc'_has⟩
    have hle := Finset.le_max' (decFin j) k hmem_k
    change k ≤ (decMax j).1 at hle
    omega

/-- **Interval dichotomy**: among `n ≥ a * b` closed intervals `[L m, R m]` (`L m ≤ R m`) with
`a, b ≥ 1`, either there are `a` pairwise strictly separated intervals (`R (s i) < L (s (i + 1))`),
or some point `x*` belongs to at least `b` intervals. -/
private lemma interval_disj_or_pierce {a b : ℕ} (hb : 1 ≤ b) :
    ∀ {n : ℕ} (L R : Fin n → ℕ) (_hLR : ∀ m, L m ≤ R m) (_hn : a * b ≤ n),
      (∃ s : Fin a → Fin n, ∀ i : Fin a, ∀ j : Fin a, i < j → R (s i) < L (s j)) ∨
      (∃ x : ℕ, ∃ s : Fin b → Fin n, Function.Injective s ∧ ∀ i, L (s i) ≤ x ∧ x ≤ R (s i)) := by
  classical
  induction a with
  | zero =>
    intro n L R _ _
    exact Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ a ih =>
    intro n L R hLR hn
    have hn_pos : 0 < n := by
      have : 1 ≤ (a + 1) * b := by nlinarith
      omega
    have hU_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨m₀, _, hm₀_min⟩ := Finset.exists_min_image Finset.univ R hU_ne
    let x := R m₀
    let hit : Finset (Fin n) := Finset.univ.filter (fun m => L m ≤ x)
    let rem : Finset (Fin n) := Finset.univ.filter (fun m => x < L m)
    by_cases hhit : b ≤ hit.card
    · right
      let l := hit.toList
      have hlen : b ≤ l.length := by simpa [l] using hhit
      have hnd : l.Nodup := Finset.nodup_toList hit
      refine ⟨x, fun i => l[i.1]'(lt_of_lt_of_le i.2 hlen), ?_, ?_⟩
      · intro i j hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      · intro i
        have hmem : l[i.1]'(lt_of_lt_of_le i.2 hlen) ∈ hit :=
          Finset.mem_toList.mp (List.getElem_mem _)
        have hL : L (l[i.1]'(lt_of_lt_of_le i.2 hlen)) ≤ x := (Finset.mem_filter.mp hmem).2
        have hR : x ≤ R (l[i.1]'(lt_of_lt_of_le i.2 hlen)) := hm₀_min _ (Finset.mem_univ _)
        exact ⟨hL, hR⟩
    · have hpart : hit.card + rem.card = n := by
        have hdisj : Disjoint hit rem := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hunion : hit ∪ rem = Finset.univ := by
          ext m; simp only [hit, rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hrem_ge : a * b ≤ rem.card := by
        have : (a + 1) * b = a * b + b := by ring
        omega
      let l := rem.toList
      have hlen : rem.card = l.length := (Finset.length_toList rem).symm
      have hnd : l.Nodup := Finset.nodup_toList rem
      let emb : Fin l.length → Fin n := fun i => l[i.1]'i.2
      have hemb_inj : Function.Injective emb := fun i j h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hemb_gt : ∀ i, x < L (emb i) := fun i =>
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem i.2))).2
      rcases ih (fun i => L (emb i)) (fun i => R (emb i)) (fun i => hLR (emb i))
          (hlen ▸ hrem_ge) with ⟨s, hs⟩ | ⟨y, s, hs_inj, hs_in⟩
      · left
        let s' : Fin (a + 1) → Fin n := fun i =>
          if h0 : i.1 = 0 then m₀ else emb (s ⟨i.1 - 1, by omega⟩)
        refine ⟨s', fun i j hij => ?_⟩
        dsimp only [s']
        split_ifs with hi hj hj
        · omega
        · exact hemb_gt (s ⟨j.1 - 1, by omega⟩)
        · omega
        · exact hs ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by show i.1 - 1 < j.1 - 1; omega)
      · right
        exact ⟨y, emb ∘ s, hemb_inj.comp hs_inj, hs_in⟩

/-- Strict pairwise ordering of `s.sort (· ≤ ·)` for any linear order. -/
private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  exact (hle.and hnd).imp (fun {a b} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)

/-- **Width-3 bucket pigeonhole**: given `f : Fin n → ℕ` with `n ≥ 2 * a * b` (`a, b ≥ 1`),
either there are `a` indices `s : Fin a → Fin n` with `f (s i) + 3 ≤ f (s j)` for all `i < j`,
or there is a bucket `B` and `b` distinct indices all mapping into `[3 * B, 3 * B + 2]`. -/
private lemma bucket_pigeonhole {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 * a * b ≤ n)
    (f : Fin n → ℕ) :
    (∃ s : Fin a → Fin n, ∀ i j : Fin a, i < j → f (s i) + 3 ≤ f (s j)) ∨
    (∃ B : ℕ, ∃ s : Fin b → Fin n, Function.Injective s ∧
      ∀ i, 3 * B ≤ f (s i) ∧ f (s i) ≤ 3 * B + 2) := by
  classical
  let img : Finset ℕ := Finset.univ.image (fun m : Fin n => f m / 3)
  by_cases hbig : 2 * a ≤ img.card
  · left
    let sorted := img.sort (· ≤ ·)
    have hlen : sorted.length = img.card := Finset.length_sort _
    have hsorted : sorted.Pairwise (· < ·) := finset_sort_pairwise_lt img
    have hchoose : ∀ i : Fin a, ∃ m : Fin n, f m / 3 = sorted[2 * i.1]'(by omega) := by
      intro i
      have hmem : sorted[2 * i.1]'(by omega) ∈ img :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
      exact ⟨m, hm⟩
    choose s hs using hchoose
    refine ⟨s, fun i j hij => ?_⟩
    have hlt1 : sorted[2 * i.1]'(by omega) < sorted[2 * i.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsorted (2 * i.1) (2 * i.1 + 1) (by omega) (by omega) (by omega)
    have hlt2 : sorted[2 * i.1 + 1]'(by omega) < sorted[2 * j.1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsorted (2 * i.1 + 1) (2 * j.1) (by omega) (by omega) (by omega)
    have h1 := hs i
    have h2 := hs j
    omega
  · right
    have hcard_lt : img.card * (b - 1) < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : img.card ≤ 2 * a - 1 := by omega
      have h2 : (2 * a - 1) * (b - 1) < 2 * a * b := by
        zify [show 1 ≤ 2 * a by omega, hb]; nlinarith
      have h3 : img.card * (b - 1) ≤ (2 * a - 1) * (b - 1) := Nat.mul_le_mul_right _ h1
      omega
    have hexB : ∃ B ∈ img, b ≤ (Finset.univ.filter (fun m : Fin n => f m / 3 = B)).card := by
      by_contra hno
      push Not at hno
      have hsum : (Finset.univ : Finset (Fin n)).card =
          ∑ B ∈ img, (Finset.univ.filter (fun m : Fin n => f m / 3 = B)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun m : Fin n => f m / 3)
          (fun m _ => Finset.mem_image_of_mem _ (Finset.mem_univ m))]
      have hle : ∑ B ∈ img, (Finset.univ.filter (fun m : Fin n => f m / 3 = B)).card ≤
          ∑ _B ∈ img, (b - 1) := Finset.sum_le_sum (fun B hB => by have := hno B hB; omega)
      rw [Finset.sum_const, smul_eq_mul] at hle
      omega
    obtain ⟨B, _, hfib_ge⟩ := hexB
    let fib := Finset.univ.filter (fun m : Fin n => f m / 3 = B)
    let l := fib.toList
    have hlen : b ≤ l.length := by simpa [l] using hfib_ge
    have hnd : l.Nodup := Finset.nodup_toList fib
    refine ⟨B, fun i => l[i.1]'(lt_of_lt_of_le i.2 hlen), ?_, ?_⟩
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    · intro i
      have hmem : l[i.1]'(lt_of_lt_of_le i.2 hlen) ∈ fib :=
        Finset.mem_toList.mp (List.getElem_mem _)
      have hdiv : f (l[i.1]'(lt_of_lt_of_le i.2 hlen)) / 3 = B := (Finset.mem_filter.mp hmem).2
      dsimp only
      omega

/-! ### 2.4 Core Gadget A: `r` row-band-disjoint jumps yield a `crossGrid r` minor -/

/-- **`Gadget A`**: if a graph `G` has an `R' × C'` grid embedding `E` and `r ≥ 1` jump connectors
between `(x m, y m)` and `(x' m, y' m)` whose padded row intervals `[x m - 1, x' m + 1]` are
strictly increasing and pairwise disjoint, with `x m + 2 ≤ x' m`, `r ≤ y m, y' m`, and
`y m + r + 3, y' m + r + 3 ≤ C'`, and pairwise disjoint interior vertex lists `J m` outside `E`,
then `crossGrid r` is a minor of `G`. -/
private theorem crossGrid_minor_of_rowDisj_jumps {G : Graph} {R' C' r : ℕ} (hr : 1 ≤ r)
    (E : GridEmbedding G R' C')
    (x y x' y' : Fin r → ℕ)
    (hx_lo : ∀ m, 1 ≤ x m)
    (hx_gap : ∀ m, x m + 2 ≤ x' m)
    (hx'_hi : ∀ m, x' m + 1 < R')
    (hrow_sep : ∀ m : Fin r, ∀ h : m.1 + 1 < r, x' m + 1 < x ⟨m.1 + 1, h⟩ - 1)
    (hy_lo : ∀ m, r ≤ y m) (hy_hi : ∀ m, y m + r + 3 ≤ C')
    (hy'_lo : ∀ m, r ≤ y' m) (hy'_hi : ∀ m, y' m + r + 3 ≤ C')
    (J : Fin r → List ℕ)
    (hJ_lt : ∀ m, ∀ v ∈ J m, v < G.n)
    (hJ_out : ∀ m, ∀ v ∈ J m, ∀ i < R', ∀ j < C', v ≠ E.toVert i j)
    (hJ_disj : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ v, v ∈ J m₁ → v ∉ J m₂)
    (hJ_conn : ∀ m, G.IsConnectedSet ({E.toVert (x m) (y m), E.toVert (x' m) (y' m)} ∪ {v | v ∈ J m})) :
    (crossGrid r).HasMinor G := by
  -- Useful column positions:
  -- `cL = r - 1 < r ≤ y m, y' m ≤ C' - r - 3 < cMid1 = C' - r - 2 < cMid2 = C' - r - 1 < cR = C' - r`.
  have hC'_ge : 2 * r + 3 ≤ C' := by
    have h1 := hy_lo ⟨0, hr⟩
    have h2 := hy_hi ⟨0, hr⟩
    omega
  have hR'_ge : 4 ≤ R' := by
    have h1 := hx_lo ⟨0, hr⟩
    have h2 := hx_gap ⟨0, hr⟩
    have h3 := hx'_hi ⟨0, hr⟩
    omega
  let cL := r - 1
  let cMid1 := C' - r - 2
  let cMid2 := C' - r - 1
  let cR := C' - r
  -- For `m₁ < m₂`, `x' m₁ + 1 < x m₂ - 1`.
  have hrow_sep_lt : ∀ m₁ m₂ : Fin r, m₁ < m₂ → x' m₁ + 1 < x m₂ - 1 := by
    intro m₁ m₂ hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    induction d generalizing m₂ with
    | zero =>
      have hm₂_lt := m₂.2
      have hm₂ : m₂ = ⟨m₁.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hm₂]
      exact hrow_sep m₁ (by omega)
    | succ d ih =>
      have hm₂_lt := m₂.2
      have hmid_lt : m₁.1 + 1 + d < r := by omega
      have h1 := ih ⟨m₁.1 + 1 + d, hmid_lt⟩ (by show m₁.1 < m₁.1 + 1 + d; omega) (by show m₁.1 + 1 + d = m₁.1 + d + 1; omega)
      have h2 := hrow_sep ⟨m₁.1 + 1 + d, hmid_lt⟩ (by show m₁.1 + 1 + d + 1 < r; omega)
      have h3 := hx_gap ⟨m₁.1 + 1 + d, hmid_lt⟩
      have hm₂ : (⟨m₁.1 + 1 + d + 1, by omega⟩ : Fin r) = m₂ := Fin.ext (by show m₁.1 + 1 + d + 1 = m₂.1; omega)
      dsimp only at h2
      rw [hm₂] at h2
      omega
  -- Row starts for the `2 * r` rows of transposed `crossGrid r`:
  -- `rowStart (2m) = x m - 1`, `rowStart (2m + 1) = x m + 1`.
  let rowStart : ℕ → ℕ := fun a =>
    if h : a / 2 < r then
      if a % 2 = 0 then x ⟨a / 2, h⟩ - 1 else x ⟨a / 2, h⟩ + 1
    else R'
  have hrowStart_even : ∀ (m : Fin r), rowStart (2 * m.1) = x m - 1 := by
    intro m
    have hdiv : 2 * m.1 / 2 = m.1 := by omega
    have hmod : 2 * m.1 % 2 = 0 := by omega
    simp only [rowStart, hdiv, m.2, ↓reduceDIte, hmod, ↓reduceIte]
  have hrowStart_odd : ∀ (m : Fin r), rowStart (2 * m.1 + 1) = x m + 1 := by
    intro m
    have hdiv : (2 * m.1 + 1) / 2 = m.1 := by omega
    have hmod : (2 * m.1 + 1) % 2 = 1 := by omega
    simp only [rowStart, hdiv, m.2, ↓reduceDIte, hmod, one_ne_zero, ↓reduceIte]
  have hrowStart_strict : ∀ a, a < 2 * r → rowStart a < rowStart (a + 1) := by
    intro a ha
    have hm : a / 2 < r := by omega
    rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm' : m < r := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m, hrowStart_even ⟨m, hm'⟩, hrowStart_odd ⟨m, hm'⟩]
      have := hx_lo ⟨m, hm'⟩; omega
    · have hm' : m < r := by omega
      rw [hrowStart_odd ⟨m, hm'⟩]
      by_cases hm1 : m + 1 < r
      · have h2m1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [h2m1, hrowStart_even ⟨m + 1, hm1⟩]
        have h1 := hx_gap ⟨m, hm'⟩
        have h2 := hrow_sep ⟨m, hm'⟩ hm1
        dsimp only at h2
        omega
      · have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        simp only [rowStart, hdiv, hm1, ↓reduceDIte]
        have h1 := hx_gap ⟨m, hm'⟩
        have h2 := hx'_hi ⟨m, hm'⟩
        omega
  have hrowStart_mono : ∀ a b, a ≤ b → b ≤ 2 * r → rowStart a ≤ rowStart b := by
    intro a b hab hb
    induction b with
    | zero => simp [show a = 0 by omega]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hrowStart_strict b (by omega)))
  have hrowStart_end : rowStart (2 * r) = R' := by
    have hdiv : 2 * r / 2 = r := by omega
    simp only [rowStart, hdiv, lt_irrefl, ↓reduceDIte]
  have hrowStart_lt_R' : ∀ a, a < 2 * r → rowStart a < R' := by
    intro a ha
    have h1 := hrowStart_strict a ha
    have h2 := hrowStart_mono (a + 1) (2 * r) (by omega) (le_refl _)
    rw [hrowStart_end] at h2
    omega
  -- Column assigned to column index `b < 2 * r` of transposed `crossGrid r`:
  -- `b < r ↦ b`; `r ≤ b < 2 * r ↦ C' - 2 * r + b`.
  let colOf : ℕ → ℕ := fun b => if b < r then b else C' - 2 * r + b
  have hcolOf_lt : ∀ b, b < 2 * r → colOf b < C' := by
    intro b hb; dsimp only [colOf]; split_ifs <;> omega
  -- Internal crossing paths `P m` (attached to `(2m, r - 1)`) and `Q m` (attached to `(2m + 1, r - 1)`).
  let P_list : Fin r → List ℕ := fun m =>
    E.rowSeg (x m - 1) (cL + 1) (y m) ++
    [E.toVert (x m) (y m), E.toVert (x' m) (y' m)] ++
    J m ++
    E.rowSeg (x' m + 1) (y' m) cMid2 ++
    E.colSeg cMid2 (x m + 1) (x' m)
  let Q_list : Fin r → List ℕ := fun m =>
    E.rowSeg (x m + 1) (cL + 1) cMid1 ++
    [E.toVert (x m) cMid1, E.toVert (x m - 1) cMid1, E.toVert (x m - 1) cMid2]
  -- Branch list for vertex `z` of `crossGrid r`, where `z = gridVertex (2 * r) b a` (`b, a < 2 * r`):
  -- Notice we transpose `crossGrid r` indices: `b = z / (2 * r)` is the column index in `E`,
  -- and `a = z % (2 * r)` is the row index in `E`.
  let branchAt : ℕ → ℕ → List ℕ := fun b a =>
    let base := E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1)
    if b = r - 1 then
      if h : a / 2 < r then
        if a % 2 = 0 then base ++ P_list ⟨a / 2, h⟩
        else base ++ Q_list ⟨a / 2, h⟩
      else base
    else base
  let B : Fin (crossGrid r).n → List ℕ := fun z =>
    branchAt (z.1 / (2 * r)) (z.1 % (2 * r))
  -- Helper: coordinates of `gridVertex (2 * r) b a`.
  have hgv_div : ∀ {b a}, b < 2 * r → a < 2 * r →
      gridVertex (2 * r) b a / (2 * r) = b ∧ gridVertex (2 * r) b a % (2 * r) = a := by
    intro b a _ ha
    unfold gridVertex
    have h2r : 0 < 2 * r := by omega
    rw [Nat.mul_comm b (2 * r), Nat.mul_add_div h2r, Nat.div_eq_of_lt ha, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    exact ⟨rfl, rfl⟩
  -- Membership characterization for `P_list m` and `Q_list m`.
  have hP_coords : ∀ (m : Fin r) (v : ℕ), v ∈ P_list m →
      v ∈ J m ∨ ∃ i j, i < R' ∧ j < C' ∧ v = E.toVert i j ∧
        x m - 1 ≤ i ∧ i ≤ x' m + 1 ∧ cL < j ∧ j < cR ∧
        ((i = x m - 1 ∧ j ≤ y m) ∨
         (i = x m ∧ j = y m) ∨
         (i = x' m ∧ j = y' m) ∨
         (i = x' m + 1 ∧ y' m ≤ j ∧ j ≤ cMid2) ∨
         (x m + 1 ≤ i ∧ i ≤ x' m ∧ j = cMid2)) := by
    intro m v hv
    have hx1 := hx_lo m; have hxg := hx_gap m; have hxh := hx'_hi m
    have hyl := hy_lo m; have hyh := hy_hi m; have hy'l := hy'_lo m; have hy'h := hy'_hi m
    simp only [P_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((((h1 | (rfl | rfl)) | hJ) | h4) | h5)
    · rw [E.mem_rowSeg_iff (by omega)] at h1
      rcases h1 with ⟨j, hj1, hj2, rfl⟩
      exact Or.inr ⟨x m - 1, j, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inl ⟨rfl, hj2⟩⟩
    · exact Or.inr ⟨x m, y m, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨x' m, y' m, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inl hJ
    · rw [E.mem_rowSeg_iff (by omega)] at h4
      rcases h4 with ⟨j, hj1, hj2, rfl⟩
      exact Or.inr ⟨x' m + 1, j, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj1, hj2⟩)))⟩
    · rw [E.mem_colSeg_iff (by omega)] at h5
      rcases h5 with ⟨i, hi1, hi2, rfl⟩
      exact Or.inr ⟨i, cMid2, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hi1, hi2, rfl⟩)))⟩
  have hQ_coords : ∀ (m : Fin r) (v : ℕ), v ∈ Q_list m →
      ∃ i j, i < R' ∧ j < C' ∧ v = E.toVert i j ∧
        x m - 1 ≤ i ∧ i ≤ x' m + 1 ∧ cL < j ∧ j < cR ∧
        ((i = x m + 1 ∧ j ≤ cMid1) ∨
         (i = x m ∧ j = cMid1) ∨
         (i = x m - 1 ∧ (j = cMid1 ∨ j = cMid2))) := by
    intro m v hv
    have hx1 := hx_lo m; have hxg := hx_gap m; have hxh := hx'_hi m
    have hyl := hy_lo m; have hyh := hy_hi m
    simp only [Q_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | rfl | rfl | rfl
    · rw [E.mem_rowSeg_iff (by omega)] at h1
      rcases h1 with ⟨j, hj1, hj2, rfl⟩
      exact ⟨x m + 1, j, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inl ⟨rfl, hj2⟩⟩
    · exact ⟨x m, cMid1, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨x m - 1, cMid1, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨x m - 1, cMid2, by omega, by omega, rfl, by omega, by omega, by omega, by omega,
        Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
  -- Build the minor model via `exists_minorModel_of_branches` using four clean sub-proofs.
  have hB_bound : ∀ z : Fin (crossGrid r).n, ∀ v ∈ B z, v < G.n := by
    intro z v hv
    have hb : z.1 / (2 * r) < 2 * r := Nat.div_lt_of_lt_mul (by simpa [crossGrid] using z.2)
    have ha : z.1 % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
    dsimp only [B, branchAt] at hv
    have hbase : ∀ w ∈ E.colSeg (colOf (z.1 / (2 * r))) (rowStart (z.1 % (2 * r)))
        (rowStart (z.1 % (2 * r) + 1) - 1), w < G.n := by
      intro w hw
      have hlt := hrowStart_strict _ ha
      have hle := hrowStart_mono (z.1 % (2 * r) + 1) (2 * r) (by omega) (le_refl _)
      rw [hrowStart_end] at hle
      rw [E.mem_colSeg_iff (by omega)] at hw
      rcases hw with ⟨i, hi1, hi2, rfl⟩
      exact E.lt_n (by omega) (hcolOf_lt _ hb)
    split_ifs at hv with h1 h2 h3
    · rw [List.mem_append] at hv
      rcases hv with hw | hw
      · exact hbase _ hw
      · rcases hP_coords ⟨_, h2⟩ _ hw with hJ | ⟨i, j, hi, hj, rfl, _⟩
        · exact hJ_lt _ _ hJ
        · exact E.lt_n hi hj
    · rw [List.mem_append] at hv
      rcases hv with hw | hw
      · exact hbase _ hw
      · rcases hQ_coords ⟨_, h2⟩ _ hw with ⟨i, j, hi, hj, rfl, _⟩
        exact E.lt_n hi hj
    · exact hbase _ hv
    · exact hbase _ hv
  have hB_conn : ∀ z : Fin (crossGrid r).n, G.IsConnectedSet {v | v ∈ B z} := by
    intro z
    let b := z.1 / (2 * r)
    let a := z.1 % (2 * r)
    have hb : b < 2 * r := Nat.div_lt_of_lt_mul (by simpa [crossGrid] using z.2)
    have ha : a < 2 * r := Nat.mod_lt _ (by omega)
    have hlt := hrowStart_strict a ha
    have hle := hrowStart_mono (a + 1) (2 * r) (by omega) (le_refl _)
    rw [hrowStart_end] at hle
    have hbase_conn : G.IsConnectedSet
        {v | v ∈ E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1)} :=
      E.isConnectedSet_colSeg (by omega) (by omega) (hcolOf_lt b hb)
    change G.IsConnectedSet {v | v ∈ branchAt b a}
    dsimp only [branchAt]
    split_ifs with h1 h2 h3
    · -- `b = r - 1`, `a = 2m` (even): `base ++ P_list m`.
      let m : Fin r := ⟨a / 2, h2⟩
      have ha_eq : a = 2 * m.1 := by dsimp only [m]; omega
      have hx1 := hx_lo m; have hxg := hx_gap m; have hxh := hx'_hi m
      have hyl := hy_lo m; have hyh := hy_hi m; have hy'l := hy'_lo m; have hy'h := hy'_hi m
      have hcol_eq : colOf b = cL := by dsimp only [colOf, cL]; rw [ite_eq_left_iff.mpr (fun h => by omega)]; exact h1
      have hrow_eq : rowStart a = x m - 1 := by rw [ha_eq]; exact hrowStart_even m
      have hS1 : G.IsConnectedSet {v | v ∈ E.rowSeg (x m - 1) (cL + 1) (y m)} :=
        E.isConnectedSet_rowSeg (by omega) (by omega) (by omega)
      have hS2 : G.IsConnectedSet ({E.toVert (x m) (y m), E.toVert (x' m) (y' m)} ∪ {v | v ∈ J m}) :=
        hJ_conn m
      have hS3 : G.IsConnectedSet {v | v ∈ E.rowSeg (x' m + 1) (y' m) cMid2} :=
        E.isConnectedSet_rowSeg (by omega) (by omega) (by omega)
      have hS4 : G.IsConnectedSet {v | v ∈ E.colSeg cMid2 (x m + 1) (x' m)} :=
        E.isConnectedSet_colSeg (by omega) (by omega) (by omega)
      have hU1 : G.IsConnectedSet
          ({v | v ∈ E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1)} ∪
           {v | v ∈ E.rowSeg (x m - 1) (cL + 1) (y m)}) :=
        isConnectedSet_union_of_adj hbase_conn hS1
          (a := E.toVert (x m - 1) cL)
          (by rw [Set.mem_ofPred_eq, E.mem_colSeg_iff (by omega)]; exact ⟨x m - 1, by omega, by omega, by rw [hcol_eq]⟩)
          (b := E.toVert (x m - 1) (cL + 1))
          (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨cL + 1, le_refl _, by omega, rfl⟩)
          (E.adj_horiz (by omega) (by omega))
      have hU2 : G.IsConnectedSet
          (({v | v ∈ E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1)} ∪
            {v | v ∈ E.rowSeg (x m - 1) (cL + 1) (y m)}) ∪
           ({E.toVert (x m) (y m), E.toVert (x' m) (y' m)} ∪ {v | v ∈ J m})) :=
        isConnectedSet_union_of_adj hU1 hS2
          (a := E.toVert (x m - 1) (y m))
          (Or.inr (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨y m, by omega, le_refl _, rfl⟩))
          (b := E.toVert (x m) (y m))
          (Or.inl (Or.inl rfl))
          (by
            have hs : x m = (x m - 1) + 1 := by omega
            rw [hs]; exact E.adj_vert (by omega) (by omega))
      have hU3 : G.IsConnectedSet
          ((({v | v ∈ E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1)} ∪
             {v | v ∈ E.rowSeg (x m - 1) (cL + 1) (y m)}) ∪
            ({E.toVert (x m) (y m), E.toVert (x' m) (y' m)} ∪ {v | v ∈ J m})) ∪
           {v | v ∈ E.rowSeg (x' m + 1) (y' m) cMid2}) :=
        isConnectedSet_union_of_adj hU2 hS3
          (a := E.toVert (x' m) (y' m))
          (Or.inr (Or.inl (Or.inr rfl)))
          (b := E.toVert (x' m + 1) (y' m))
          (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨y' m, le_refl _, by omega, rfl⟩)
          (E.adj_vert (by omega) (by omega))
      have hU4 := isConnectedSet_union_of_adj hU3 hS4
          (a := E.toVert (x' m + 1) cMid2)
          (Or.inr (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨cMid2, by omega, le_refl _, rfl⟩))
          (b := E.toVert (x' m) cMid2)
          (by rw [Set.mem_ofPred_eq, E.mem_colSeg_iff (by omega)]; exact ⟨x' m, by omega, le_refl _, rfl⟩)
          (E.adj_vert (by omega) (by omega)).symm
      convert hU4 using 1
      ext v
      simp only [m, P_list, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    · -- `b = r - 1`, `a = 2m + 1` (odd): `base ++ Q_list m`.
      let m : Fin r := ⟨a / 2, h2⟩
      have ha_eq : a = 2 * m.1 + 1 := by dsimp only [m]; omega
      have hx1 := hx_lo m; have hxg := hx_gap m; have hxh := hx'_hi m
      have hcol_eq : colOf b = cL := by dsimp only [colOf, cL]; rw [ite_eq_left_iff.mpr (fun h => by omega)]; exact h1
      have hrow_eq : rowStart a = x m + 1 := by rw [ha_eq]; exact hrowStart_odd m
      have hS1 : G.IsConnectedSet {v | v ∈ E.rowSeg (x m + 1) (cL + 1) cMid1} :=
        E.isConnectedSet_rowSeg (by omega) (by omega) (by omega)
      have hS2 : G.IsConnectedSet {v | v ∈ [E.toVert (x m) cMid1, E.toVert (x m - 1) cMid1, E.toVert (x m - 1) cMid2]} := by
        apply isConnectedSet_of_chain (by simp)
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hs : x m = (x m - 1) + 1 := by omega
          rw [hs]; exact (E.adj_vert (by omega) (by omega)).symm
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hs : cMid2 = cMid1 + 1 := by omega
          rw [hs]; exact E.adj_horiz (by omega) (by omega)
      have hU1 := isConnectedSet_union_of_adj hbase_conn hS1
        (a := E.toVert (x m + 1) cL)
        (by rw [Set.mem_ofPred_eq, E.mem_colSeg_iff (by omega)]; exact ⟨x m + 1, by omega, by omega, by rw [hcol_eq]⟩)
        (b := E.toVert (x m + 1) (cL + 1))
        (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨cL + 1, le_refl _, by omega, rfl⟩)
        (E.adj_horiz (by omega) (by omega))
      have hU2 := isConnectedSet_union_of_adj hU1 hS2
        (a := E.toVert (x m + 1) cMid1)
        (Or.inr (by rw [Set.mem_ofPred_eq, E.mem_rowSeg_iff (by omega)]; exact ⟨cMid1, by omega, le_refl _, rfl⟩))
        (b := E.toVert (x m) cMid1)
        (by simp)
        (E.adj_vert (by omega) (by omega)).symm
      convert hU2 using 1
      ext v
      simp only [m, Q_list, Set.mem_ofPred_eq, Set.mem_union, List.mem_append, or_assoc]
    · exact hbase_conn
    · exact hbase_conn
  have hB_disj : ∀ z₁ z₂ : Fin (crossGrid r).n, z₁ ≠ z₂ → Disjoint {v | v ∈ B z₁} {v | v ∈ B z₂} := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    let b₁ := z₁.1 / (2 * r); let a₁ := z₁.1 % (2 * r)
    let b₂ := z₂.1 / (2 * r); let a₂ := z₂.1 % (2 * r)
    have hb₁ : b₁ < 2 * r := Nat.div_lt_of_lt_mul (by simpa [crossGrid] using z₁.2)
    have ha₁ : a₁ < 2 * r := Nat.mod_lt _ (by omega)
    have hb₂ : b₂ < 2 * r := Nat.div_lt_of_lt_mul (by simpa [crossGrid] using z₂.2)
    have ha₂ : a₂ < 2 * r := Nat.mod_lt _ (by omega)
    have hba_ne : b₁ ≠ b₂ ∨ a₁ ≠ a₂ := by
      by_contra h
      push Not at h
      have h1 := Nat.div_add_mod z₁.1 (2 * r)
      have h2 := Nat.div_add_mod z₂.1 (2 * r)
      have hval : z₁.1 = z₂.1 := by
        calc z₁.1 = 2 * r * b₁ + a₁ := h1.symm
          _ = 2 * r * b₂ + a₂ := by rw [h.1, h.2]
          _ = z₂.1 := h2
      exact hne (Fin.ext hval)
    -- Helper to classify any `v ∈ branchAt b a`.
    have hclassify : ∀ (b a : ℕ), b < 2 * r → a < 2 * r → v ∈ branchAt b a →
        (∃ i, rowStart a ≤ i ∧ i < rowStart (a + 1) ∧ i < R' ∧ v = E.toVert i (colOf b)) ∨
        (b = r - 1 ∧ ∃ hm : a / 2 < r, a % 2 = 0 ∧ v ∈ P_list ⟨a / 2, hm⟩) ∨
        (b = r - 1 ∧ ∃ hm : a / 2 < r, a % 2 = 1 ∧ v ∈ Q_list ⟨a / 2, hm⟩) := by
      intro b a hb ha hv
      have hlt := hrowStart_strict a ha
      have hle := hrowStart_mono (a + 1) (2 * r) (by omega) (le_refl _)
      rw [hrowStart_end] at hle
      dsimp only [branchAt] at hv
      split_ifs at hv with h1 h2 h3
      · rw [List.mem_append] at hv
        rcases hv with hbase | hp
        · rw [E.mem_colSeg_iff (by omega)] at hbase
          rcases hbase with ⟨i, hi1, hi2, rfl⟩
          exact Or.inl ⟨i, hi1, by omega, by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, hp⟩)
      · rw [List.mem_append] at hv
        rcases hv with hbase | hq
        · rw [E.mem_colSeg_iff (by omega)] at hbase
          rcases hbase with ⟨i, hi1, hi2, rfl⟩
          exact Or.inl ⟨i, hi1, by omega, by omega, rfl⟩
        · exact Or.inr (Or.inr ⟨h1, h2, by omega, hq⟩)
      · rw [E.mem_colSeg_iff (by omega)] at hv
        rcases hv with ⟨i, hi1, hi2, rfl⟩
        exact Or.inl ⟨i, hi1, by omega, by omega, rfl⟩
      · rw [E.mem_colSeg_iff (by omega)] at hv
        rcases hv with ⟨i, hi1, hi2, rfl⟩
        exact Or.inl ⟨i, hi1, by omega, by omega, rfl⟩
    have hcol_out : ∀ b, b < 2 * r → colOf b ≤ cL ∨ cR ≤ colOf b := by
      intro b hb; dsimp only [colOf, cL, cR]; split_ifs <;> omega
    have hcol_inj : ∀ b₁ b₂, b₁ < 2 * r → b₂ < 2 * r → colOf b₁ = colOf b₂ → b₁ = b₂ := by
      intro b₁ b₂ hb₁ hb₂ h; dsimp only [colOf] at h; split_ifs at h <;> omega
    have hP_ne_base : ∀ (m : Fin r) (b i : ℕ), b < 2 * r → i < R' →
        v ∈ P_list m → v = E.toVert i (colOf b) → False := by
      intro m b i hb hi hp heq
      rcases hP_coords m v hp with hJ | ⟨i', j', hi', hj', heq', _, _, hjlo, hjhi, _⟩
      · exact hJ_out m v hJ i hi (colOf b) (hcolOf_lt b hb) heq
      · have ⟨_, hj_eq⟩ := E.inj hi (hcolOf_lt b hb) hi' hj' (heq.symm.trans heq')
        rcases hcol_out b hb with hc | hc <;> omega
    have hQ_ne_base : ∀ (m : Fin r) (b i : ℕ), b < 2 * r → i < R' →
        v ∈ Q_list m → v = E.toVert i (colOf b) → False := by
      intro m b i hb hi hq heq
      rcases hQ_coords m v hq with ⟨i', j', hi', hj', heq', _, _, hjlo, hjhi, _⟩
      have ⟨_, hj_eq⟩ := E.inj hi (hcolOf_lt b hb) hi' hj' (heq.symm.trans heq')
      rcases hcol_out b hb with hc | hc <;> omega
    have hband_ne : ∀ (m₁ m₂ : Fin r) (i₁ j₁ i₂ j₂ : ℕ), m₁ ≠ m₂ →
        i₁ < R' → j₁ < C' → i₂ < R' → j₂ < C' → E.toVert i₁ j₁ = E.toVert i₂ j₂ →
        x m₁ - 1 ≤ i₁ → i₁ ≤ x' m₁ + 1 → x m₂ - 1 ≤ i₂ → i₂ ≤ x' m₂ + 1 → False := by
      intro m₁ m₂ i₁ j₁ i₂ j₂ hne hi₁ hj₁ hi₂ hj₂ heq h1 h2 h3 h4
      have ⟨hi_eq, _⟩ := E.inj hi₁ hj₁ hi₂ hj₂ heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hrow_sep_lt m₁ m₂ hlt; omega
      · have := hrow_sep_lt m₂ m₁ hgt; omega
    have hPQ_disj : ∀ (m : Fin r), v ∈ P_list m → v ∈ Q_list m → False := by
      intro m hp hq
      have hx1 := hx_lo m; have hxg := hx_gap m
      have hyh := hy_hi m; have hy'h := hy'_hi m
      rcases hQ_coords m v hq with ⟨iq, jq, hiq, hjq, heqq, _, _, _, _, hqcase⟩
      rcases hP_coords m v hp with hJ | ⟨ip, jp, hip, hjp, heqp, _, _, _, _, hpcase⟩
      · exact hJ_out m v hJ iq hiq jq hjq heqq
      · have ⟨hi_eq, hj_eq⟩ := E.inj hip hjp hiq hjq (heqp.symm.trans heqq)
        subst hi_eq; subst hj_eq
        rcases hpcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rcases hqcase with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2 | q2⟩ <;> omega
    rcases hclassify b₁ a₁ hb₁ ha₁ hv₁ with
      ⟨i₁, hi₁_lo, hi₁_hi, hi₁_R, heq₁⟩ | ⟨hb₁_eq, hm₁, hmod₁, hp₁⟩ | ⟨hb₁_eq, hm₁, hmod₁, hq₁⟩ <;>
    rcases hclassify b₂ a₂ hb₂ ha₂ hv₂ with
      ⟨i₂, hi₂_lo, hi₂_hi, hi₂_R, heq₂⟩ | ⟨hb₂_eq, hm₂, hmod₂, hp₂⟩ | ⟨hb₂_eq, hm₂, hmod₂, hq₂⟩
    · have ⟨hi_eq, hj_eq⟩ := E.inj hi₁_R (hcolOf_lt b₁ hb₁) hi₂_R (hcolOf_lt b₂ hb₂) (heq₁.symm.trans heq₂)
      have hbeq := hcol_inj b₁ b₂ hb₁ hb₂ hj_eq
      rcases hba_ne with hbn | han
      · exact hbn hbeq
      · rcases lt_or_gt_of_ne han with hlt | hgt
        · have := hrowStart_mono (a₁ + 1) a₂ (by omega) (by omega); omega
        · have := hrowStart_mono (a₂ + 1) a₁ (by omega) (by omega); omega
    · exact hP_ne_base ⟨_, hm₂⟩ b₁ i₁ hb₁ hi₁_R hp₂ heq₁
    · exact hQ_ne_base ⟨_, hm₂⟩ b₁ i₁ hb₁ hi₁_R hq₂ heq₁
    · exact hP_ne_base ⟨_, hm₁⟩ b₂ i₂ hb₂ hi₂_R hp₁ heq₂
    · have hmne : (⟨a₁ / 2, hm₁⟩ : Fin r) ≠ ⟨a₂ / 2, hm₂⟩ := by
        intro h; have hdiv : a₁ / 2 = a₂ / 2 := congrArg Fin.val h
        rcases hba_ne with hbn | han
        · exact hbn (hb₁_eq.trans hb₂_eq.symm)
        · exact han (by omega)
      rcases hP_coords ⟨_, hm₁⟩ v hp₁ with hJ₁ | ⟨i₁, j₁, hi₁, hj₁, heq₁, h1, h2, _⟩ <;>
      rcases hP_coords ⟨_, hm₂⟩ v hp₂ with hJ₂ | ⟨i₂, j₂, hi₂, hj₂, heq₂, h3, h4, _⟩
      · exact hJ_disj _ _ hmne v hJ₁ hJ₂
      · exact hJ_out _ v hJ₁ i₂ hi₂ j₂ hj₂ heq₂
      · exact hJ_out _ v hJ₂ i₁ hi₁ j₁ hj₁ heq₁
      · exact hband_ne _ _ i₁ j₁ i₂ j₂ hmne hi₁ hj₁ hi₂ hj₂ (heq₁.symm.trans heq₂) h1 h2 h3 h4
    · by_cases hmeq : (⟨a₁ / 2, hm₁⟩ : Fin r) = ⟨a₂ / 2, hm₂⟩
      · rw [hmeq] at hp₁; exact hPQ_disj _ hp₁ hq₂
      · rcases hQ_coords ⟨_, hm₂⟩ v hq₂ with ⟨i₂, j₂, hi₂, hj₂, heq₂, h3, h4, _⟩
        rcases hP_coords ⟨_, hm₁⟩ v hp₁ with hJ₁ | ⟨i₁, j₁, hi₁, hj₁, heq₁, h1, h2, _⟩
        · exact hJ_out _ v hJ₁ i₂ hi₂ j₂ hj₂ heq₂
        · exact hband_ne _ _ i₁ j₁ i₂ j₂ hmeq hi₁ hj₁ hi₂ hj₂ (heq₁.symm.trans heq₂) h1 h2 h3 h4
    · exact hQ_ne_base ⟨_, hm₁⟩ b₂ i₂ hb₂ hi₂_R hq₁ heq₂
    · by_cases hmeq : (⟨a₁ / 2, hm₁⟩ : Fin r) = ⟨a₂ / 2, hm₂⟩
      · rw [hmeq] at hq₁; exact hPQ_disj _ hp₂ hq₁
      · rcases hQ_coords ⟨_, hm₁⟩ v hq₁ with ⟨i₁, j₁, hi₁, hj₁, heq₁, h1, h2, _⟩
        rcases hP_coords ⟨_, hm₂⟩ v hp₂ with hJ₂ | ⟨i₂, j₂, hi₂, hj₂, heq₂, h3, h4, _⟩
        · exact hJ_out _ v hJ₂ i₁ hi₁ j₁ hj₁ heq₁
        · exact hband_ne _ _ i₁ j₁ i₂ j₂ hmeq hi₁ hj₁ hi₂ hj₂ (heq₁.symm.trans heq₂) h1 h2 h3 h4
    · have hmne : (⟨a₁ / 2, hm₁⟩ : Fin r) ≠ ⟨a₂ / 2, hm₂⟩ := by
        intro h; have hdiv : a₁ / 2 = a₂ / 2 := congrArg Fin.val h
        rcases hba_ne with hbn | han
        · exact hbn (hb₁_eq.trans hb₂_eq.symm)
        · exact han (by omega)
      rcases hQ_coords ⟨_, hm₁⟩ v hq₁ with ⟨i₁, j₁, hi₁, hj₁, heq₁, h1, h2, _⟩
      rcases hQ_coords ⟨_, hm₂⟩ v hq₂ with ⟨i₂, j₂, hi₂, hj₂, heq₂, h3, h4, _⟩
      exact hband_ne _ _ i₁ j₁ i₂ j₂ hmne hi₁ hj₁ hi₂ hj₂ (heq₁.symm.trans heq₂) h1 h2 h3 h4
  have hB_edge : ∀ j : Fin (crossGrid r).m,
      let e := (crossGrid r).edge j
      ∃ h1 : e.1 < (crossGrid r).n, ∃ h2 : e.2 < (crossGrid r).n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, G.adj.Adj a b := by
    intro j
    have hmem := List.getElem_mem j.2
    change (crossGrid r).edge j ∈ (crossGrid r).edges at hmem
    simp only [crossGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hmem_base : ∀ {b a i : ℕ} (hb : b < 2 * r) (ha : a < 2 * r),
        rowStart a ≤ i → i < rowStart (a + 1) →
        E.toVert i (colOf b) ∈ B ⟨gridVertex (2 * r) b a, gridVertex_lt hb ha⟩ := by
      intro b a i hb ha hi1 hi2
      have ⟨hd, hm⟩ := hgv_div hb ha
      dsimp only [B, branchAt]; rw [hd, hm]
      have hlt := hrowStart_strict a ha
      have hin : E.toVert i (colOf b) ∈ E.colSeg (colOf b) (rowStart a) (rowStart (a + 1) - 1) :=
        (E.mem_colSeg_iff (by omega)).mpr ⟨i, hi1, by omega, rfl⟩
      split_ifs <;> simp [hin]
    rcases hmem with (⟨b, hb, a, ha, heq⟩ | ⟨b, ⟨hb, hmid⟩, a, ha, heq⟩) | ⟨m, hm, heq | heq⟩
    · have ha' : a + 1 < 2 * r := by omega
      have h1 : ((crossGrid r).edge j).1 = gridVertex (2 * r) b a := congrArg Prod.fst heq.symm
      have h2 : ((crossGrid r).edge j).2 = gridVertex (2 * r) b (a + 1) := congrArg Prod.snd heq.symm
      have hlt1 : gridVertex (2 * r) b a < (crossGrid r).n := gridVertex_lt hb (by omega)
      have hlt2 : gridVertex (2 * r) b (a + 1) < (crossGrid r).n := gridVertex_lt hb ha'
      refine ⟨h1 ▸ hlt1, h2 ▸ hlt2,
        E.toVert (rowStart (a + 1) - 1) (colOf b), ?_,
        E.toVert (rowStart (a + 1)) (colOf b), ?_, ?_⟩
      · have := hrowStart_strict a (by omega)
        simpa [h1] using hmem_base hb (by omega) (by omega) (by omega)
      · have := hrowStart_strict (a + 1) ha'
        simpa [h2] using hmem_base hb ha' (le_refl _) this
      · have h1' := hrowStart_strict a (by omega)
        have h2' := hrowStart_lt_R' (a + 1) ha'
        have hs : rowStart (a + 1) = (rowStart (a + 1) - 1) + 1 := by omega
        nth_rw 2 [hs]
        exact E.adj_vert (by omega) (hcolOf_lt b hb)
    · have hb' : b + 1 < 2 * r := by omega
      have h1 : ((crossGrid r).edge j).1 = gridVertex (2 * r) b a := congrArg Prod.fst heq.symm
      have h2 : ((crossGrid r).edge j).2 = gridVertex (2 * r) (b + 1) a := congrArg Prod.snd heq.symm
      have hlt1 : gridVertex (2 * r) b a < (crossGrid r).n := gridVertex_lt (by omega) ha
      have hlt2 : gridVertex (2 * r) (b + 1) a < (crossGrid r).n := gridVertex_lt hb' ha
      refine ⟨h1 ▸ hlt1, h2 ▸ hlt2,
        E.toVert (rowStart a) (colOf b), ?_,
        E.toVert (rowStart a) (colOf (b + 1)), ?_, ?_⟩
      · simpa [h1] using hmem_base (by omega) ha (le_refl _) (hrowStart_strict a ha)
      · simpa [h2] using hmem_base hb' ha (le_refl _) (hrowStart_strict a ha)
      · have hstep : colOf (b + 1) = colOf b + 1 := by dsimp only [colOf]; split_ifs <;> omega
        rw [hstep]
        exact E.adj_horiz (hrowStart_lt_R' a ha) (by rw [← hstep]; exact hcolOf_lt (b + 1) hb')
    · let mf : Fin r := ⟨m, hm⟩
      have h1 : ((crossGrid r).edge j).1 = gridVertex (2 * r) (r - 1) (2 * m) := congrArg Prod.fst heq
      have h2 : ((crossGrid r).edge j).2 = gridVertex (2 * r) r (2 * m + 1) := congrArg Prod.snd heq
      have hlt1 : gridVertex (2 * r) (r - 1) (2 * m) < (crossGrid r).n := gridVertex_lt (by omega) (by omega)
      have hlt2 : gridVertex (2 * r) r (2 * m + 1) < (crossGrid r).n := gridVertex_lt (by omega) (by omega)
      have hx1 := hx_lo mf; have hxg := hx_gap mf; have hxh := hx'_hi mf
      refine ⟨h1 ▸ hlt1, h2 ▸ hlt2,
        E.toVert (x mf + 1) cMid2, ?_,
        E.toVert (x mf + 1) cR, ?_, ?_⟩
      · have ⟨hd, hmo⟩ := hgv_div (b := r - 1) (a := 2 * m) (by omega) (by omega)
        have hfin_eq : (⟨((crossGrid r).edge j).1, h1 ▸ hlt1⟩ : Fin (crossGrid r).n) =
            ⟨gridVertex (2 * r) (r - 1) (2 * m), hlt1⟩ := Fin.ext h1
        rw [hfin_eq]
        dsimp only [B, branchAt]
        rw [hd, hmo]
        have hdiv : 2 * m / 2 = m := by omega
        have hmod : 2 * m % 2 = 0 := by omega
        simp only [↓reduceIte, hdiv, hm, ↓reduceDIte, hmod, List.mem_append]
        right
        simp only [P_list, List.mem_append]
        right
        dsimp only [mf] at hxg ⊢
        exact (E.mem_colSeg_iff (by omega)).mpr ⟨x ⟨m, hm⟩ + 1, le_refl _, by omega, rfl⟩
      · have hcolr : colOf r = cR := by dsimp only [colOf, cR]; rw [ite_eq_right_iff.mpr (fun h => by omega)]; omega
        have hrowo : rowStart (2 * m + 1) = x mf + 1 := hrowStart_odd mf
        have hfin_eq : (⟨((crossGrid r).edge j).2, h2 ▸ hlt2⟩ : Fin (crossGrid r).n) =
            ⟨gridVertex (2 * r) r (2 * m + 1), hlt2⟩ := Fin.ext h2
        rw [hfin_eq, ← hcolr, ← hrowo]
        exact hmem_base (by omega) (by omega) (le_refl _) (hrowStart_strict (2 * m + 1) (by omega))
      · have hs : cR = cMid2 + 1 := by omega
        rw [hs]
        exact E.adj_horiz (by omega) (by omega)
    · let mf : Fin r := ⟨m, hm⟩
      have h1 : ((crossGrid r).edge j).1 = gridVertex (2 * r) (r - 1) (2 * m + 1) := congrArg Prod.fst heq
      have h2 : ((crossGrid r).edge j).2 = gridVertex (2 * r) r (2 * m) := congrArg Prod.snd heq
      have hlt1 : gridVertex (2 * r) (r - 1) (2 * m + 1) < (crossGrid r).n := gridVertex_lt (by omega) (by omega)
      have hlt2 : gridVertex (2 * r) r (2 * m) < (crossGrid r).n := gridVertex_lt (by omega) (by omega)
      have hx1 := hx_lo mf; have hxg := hx_gap mf; have hxh := hx'_hi mf
      refine ⟨h1 ▸ hlt1, h2 ▸ hlt2,
        E.toVert (x mf - 1) cMid2, ?_,
        E.toVert (x mf - 1) cR, ?_, ?_⟩
      · have ⟨hd, hmo⟩ := hgv_div (b := r - 1) (a := 2 * m + 1) (by omega) (by omega)
        have hfin_eq : (⟨((crossGrid r).edge j).1, h1 ▸ hlt1⟩ : Fin (crossGrid r).n) =
            ⟨gridVertex (2 * r) (r - 1) (2 * m + 1), hlt1⟩ := Fin.ext h1
        rw [hfin_eq]
        dsimp only [B, branchAt]
        rw [hd, hmo]
        have hdiv : (2 * m + 1) / 2 = m := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        simp only [↓reduceIte, hdiv, hm, ↓reduceDIte, hmod, one_ne_zero, List.mem_append]
        right
        simp only [Q_list, List.mem_append, List.mem_cons]
        right; right; right; left; rfl
      · have hcolr : colOf r = cR := by dsimp only [colOf, cR]; rw [ite_eq_right_iff.mpr (fun h => by omega)]; omega
        have hrowe : rowStart (2 * m) = x mf - 1 := hrowStart_even mf
        have hfin_eq : (⟨((crossGrid r).edge j).2, h2 ▸ hlt2⟩ : Fin (crossGrid r).n) =
            ⟨gridVertex (2 * r) r (2 * m), hlt2⟩ := Fin.ext h2
        rw [hfin_eq, ← hcolr, ← hrowe]
        exact hmem_base (by omega) (by omega) (le_refl _) (hrowStart_strict (2 * m) (by omega))
      · have hs : cR = cMid2 + 1 := by omega
        rw [hs]
        exact E.adj_horiz (by omega) (by omega)
  obtain ⟨M, hMod, _⟩ := exists_minorModel_of_branches (crossGrid_isValid r) B hB_bound hB_conn hB_disj hB_edge
  exact ⟨M, hMod⟩

/-! ### 2.5 U-turn connectors in the bottom half (Wide & Tall) -/

/-- Union of two connected sets sharing a common vertex is connected. -/
private lemma isConnectedSet_union_of_mem {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T)
    {w : ℕ} (hwS : w ∈ S) (hwT : w ∈ T) :
    G.IsConnectedSet (S ∪ T) := by
  refine { preconnected := ?_, nonempty := ⟨⟨w, Or.inl hwS⟩⟩ }
  intro ⟨u, hu⟩ ⟨v, hv⟩
  let fL : G.adj.induce S →g G.adj.induce (S ∪ T) := ⟨fun p => ⟨p.1, Or.inl p.2⟩, fun h => h⟩
  let fR : G.adj.induce T →g G.adj.induce (S ∪ T) := ⟨fun p => ⟨p.1, Or.inr p.2⟩, fun h => h⟩
  have hL : ∀ z (hz : z ∈ S),
      (G.adj.induce (S ∪ T)).Reachable ⟨z, Or.inl hz⟩ ⟨w, Or.inl hwS⟩ := by
    intro z hz
    obtain ⟨wk⟩ := hS.preconnected ⟨z, hz⟩ ⟨w, hwS⟩
    exact ⟨wk.map fL⟩
  have hR : ∀ z (hz : z ∈ T),
      (G.adj.induce (S ∪ T)).Reachable ⟨z, Or.inr hz⟩ ⟨w, Or.inl hwS⟩ := by
    intro z hz
    obtain ⟨wk⟩ := hT.preconnected ⟨z, hz⟩ ⟨w, hwT⟩
    exact ⟨wk.map fR⟩
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hL u hu).trans (hL v hv).symm
  · exact (hL u hu).trans (hR v hv).symm
  · exact (hR u hu).trans (hL v hv).symm
  · exact (hR u hu).trans (hR v hv).symm

/-- Bottom U-turn connector for `2 * r` jumps with monotone well-spaced bottom columns
(`|y'_a - y'_b| ≥ 3`, either increasing or decreasing) and `x* + r + 3 ≤ x'_m < R`:
connects `(x'_{2m}, y'_{2m})` to `(x'_{2m+1}, y'_{2m+1})` inside rows `[x* + r + 3, R - 1]`. -/
private lemma bottom_wide_connectors {G : Graph} {R C r xStar : ℕ}
    (E : GridEmbedding G R C)
    (x y x' y' : Fin (2 * r) → ℕ)
    (hx'_lo : ∀ m, xStar + r + 3 ≤ x' m)
    (hx'_hi : ∀ m, x' m < R)
    (hy'_hi : ∀ m, y' m < C)
    (hmono : (∀ m₁ m₂ : Fin (2 * r), m₁ < m₂ → y' m₁ < y' m₂) ∨
             (∀ m₁ m₂ : Fin (2 * r), m₁ < m₂ → y' m₂ < y' m₁))
    (hadj : ∀ m, G.adj.Adj (E.toVert (x m) (y m)) (E.toVert (x' m) (y' m))) :
    ∃ J : Fin r → List ℕ,
      (∀ m, ∀ v ∈ J m, v < G.n) ∧
      (∀ m, ∀ v ∈ J m, ∀ i < xStar + r + 3, ∀ j < C, v ≠ E.toVert i j) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ v, v ∈ J m₁ → v ∉ J m₂) ∧
      (∀ m : Fin r, G.IsConnectedSet
        ({E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩),
          E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)} ∪
         {v | v ∈ J m})) := by
  let U : Fin r → List ℕ := fun m =>
    E.colSeg (y' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1, by omega⟩) (R - 1) ++
    E.rowSeg (R - 1) (min (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩))
      (max (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩)) ++
    E.colSeg (y' ⟨2 * m.1 + 1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩) (R - 1)
  have hU_coords : ∀ (m : Fin r) (v : ℕ), v ∈ U m →
      ∃ i j, xStar + r + 3 ≤ i ∧ i < R ∧
        min (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩) ≤ j ∧
        j ≤ max (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩) ∧
        j < C ∧ v = E.toVert i j := by
    intro m v hv
    have hxa := hx'_lo ⟨2 * m.1, by omega⟩; have hxa' := hx'_hi ⟨2 * m.1, by omega⟩; have hya := hy'_hi ⟨2 * m.1, by omega⟩
    have hxb := hx'_lo ⟨2 * m.1 + 1, by omega⟩; have hxb' := hx'_hi ⟨2 * m.1 + 1, by omega⟩; have hyb := hy'_hi ⟨2 * m.1 + 1, by omega⟩
    simp only [U, List.mem_append] at hv
    rcases hv with (h1 | h2) | h3
    · rw [E.mem_colSeg_iff (by omega)] at h1
      rcases h1 with ⟨i, hi1, hi2, rfl⟩
      exact ⟨i, y' ⟨2 * m.1, by omega⟩, by omega, by omega, Nat.min_le_left _ _, Nat.le_max_left _ _, hya, rfl⟩
    · rw [E.mem_rowSeg_iff (by omega)] at h2
      rcases h2 with ⟨j, hj1, hj2, rfl⟩
      exact ⟨R - 1, j, by omega, by omega, hj1, hj2, by omega, rfl⟩
    · rw [E.mem_colSeg_iff (by omega)] at h3
      rcases h3 with ⟨i, hi1, hi2, rfl⟩
      exact ⟨i, y' ⟨2 * m.1 + 1, by omega⟩, by omega, by omega, Nat.min_le_right _ _, Nat.le_max_right _ _, hyb, rfl⟩
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro m v hv
    rcases hU_coords m v hv with ⟨i, j, _, hi, _, _, hj, rfl⟩
    exact E.lt_n hi hj
  · intro m v hv i hi j hj heq
    rcases hU_coords m v hv with ⟨i', j', hi'1, hi'2, _, _, hj', heq'⟩
    have ⟨hieq, _⟩ := E.inj (by omega) hj hi'2 hj' (heq.symm.trans heq')
    omega
  · intro m₁ m₂ hne v hv₁ hv₂
    rcases hU_coords m₁ v hv₁ with ⟨i₁, j₁, _, hi₁, hj₁_lo, hj₁_hi, hj₁_C, heq₁⟩
    rcases hU_coords m₂ v hv₂ with ⟨i₂, j₂, _, hi₂, hj₂_lo, hj₂_hi, hj₂_C, heq₂⟩
    have ⟨_, hjeq⟩ := E.inj hi₁ hj₁_C hi₂ hj₂_C (heq₁.symm.trans heq₂)
    subst hjeq
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> rcases hmono with hinc | hdec
    · have h1 := hinc ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      have h2 := hinc ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1, by omega⟩ (by show 2 * m₁.1 + 1 < 2 * m₂.1; omega)
      have h3 := hinc ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      omega
    · have h1 := hdec ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      have h2 := hdec ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1, by omega⟩ (by show 2 * m₁.1 + 1 < 2 * m₂.1; omega)
      have h3 := hdec ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      omega
    · have h1 := hinc ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      have h2 := hinc ⟨2 * m₂.1 + 1, by omega⟩ ⟨2 * m₁.1, by omega⟩ (by show 2 * m₂.1 + 1 < 2 * m₁.1; omega)
      have h3 := hinc ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      omega
    · have h1 := hdec ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      have h2 := hdec ⟨2 * m₂.1 + 1, by omega⟩ ⟨2 * m₁.1, by omega⟩ (by show 2 * m₂.1 + 1 < 2 * m₁.1; omega)
      have h3 := hdec ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      omega
  · intro m
    have hxa' := hx'_hi ⟨2 * m.1, by omega⟩; have hya := hy'_hi ⟨2 * m.1, by omega⟩
    have hxb' := hx'_hi ⟨2 * m.1 + 1, by omega⟩; have hyb := hy'_hi ⟨2 * m.1 + 1, by omega⟩
    have hC1 : G.IsConnectedSet {v | v ∈ E.colSeg (y' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1, by omega⟩) (R - 1)} :=
      E.isConnectedSet_colSeg (by omega) (by omega) hya
    have hC2 : G.IsConnectedSet {v | v ∈ E.rowSeg (R - 1) (min (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩))
        (max (y' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩))} :=
      E.isConnectedSet_rowSeg (by omega) (by omega) (by omega)
    have hC3 : G.IsConnectedSet {v | v ∈ E.colSeg (y' ⟨2 * m.1 + 1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩) (R - 1)} :=
      E.isConnectedSet_colSeg (by omega) (by omega) hyb
    have hS12 := isConnectedSet_union_of_mem hC1 hC2 (w := E.toVert (R - 1) (y' ⟨2 * m.1, by omega⟩))
      ((E.mem_colSeg_iff (by omega)).mpr ⟨R - 1, by omega, le_refl _, rfl⟩)
      ((E.mem_rowSeg_iff (by omega)).mpr ⟨y' ⟨2 * m.1, by omega⟩, Nat.min_le_left _ _, Nat.le_max_left _ _, rfl⟩)
    have h123 := isConnectedSet_union_of_mem hS12 hC3 (w := E.toVert (R - 1) (y' ⟨2 * m.1 + 1, by omega⟩))
      (Or.inr ((E.mem_rowSeg_iff (by omega)).mpr ⟨y' ⟨2 * m.1 + 1, by omega⟩, Nat.min_le_right _ _, Nat.le_max_right _ _, rfl⟩))
      ((E.mem_colSeg_iff (by omega)).mpr ⟨R - 1, by omega, le_refl _, rfl⟩)
    have hUconn : G.IsConnectedSet {v | v ∈ U m} := by
      convert h123 using 1; ext v; simp only [U, Set.mem_ofPred_eq, Set.mem_union, List.mem_append, or_assoc]
    have hsing_a : G.IsConnectedSet ({E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)} : Set ℕ) :=
      { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
          rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨_, rfl⟩⟩ }
    have hsing_b : G.IsConnectedSet ({E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)} : Set ℕ) :=
      { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
          rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨_, rfl⟩⟩ }
    have hUa : G.IsConnectedSet ({v | v ∈ U m} ∪ {E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)}) :=
      isConnectedSet_union_of_adj hUconn hsing_a
        (a := E.toVert (x' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1, by omega⟩))
        (by simp only [U, Set.mem_ofPred_eq, List.mem_append]; left; left; exact (E.mem_colSeg_iff (by omega)).mpr ⟨x' ⟨2 * m.1, by omega⟩, le_refl _, by omega, rfl⟩)
        (b := E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)) rfl (hadj ⟨2 * m.1, by omega⟩).symm
    have hUab := isConnectedSet_union_of_adj hUa hsing_b
        (a := E.toVert (x' ⟨2 * m.1 + 1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩))
        (Or.inl (by simp only [U, Set.mem_ofPred_eq, List.mem_append]; right; exact (E.mem_colSeg_iff (by omega)).mpr ⟨x' ⟨2 * m.1 + 1, by omega⟩, le_refl _, by omega, rfl⟩))
        (b := E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)) rfl (hadj ⟨2 * m.1 + 1, by omega⟩).symm
    convert hUab using 1
    ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]; tauto

/-- Bottom U-turn connector for `2 * r` jumps with bottom endpoints in a single width-3 column
bucket `[Y_B, Y_B + 2]` (`Y_B + 3 < C`) and strictly monotone `x'_m ≥ rowBound`:
connects `(x'_{2m}, y'_{2m})` to `(x'_{2m+1}, y'_{2m+1})` via column `Y_B + 3` inside rows
`[rowBound, R - 1]`. -/
private lemma bottom_tall_connectors {G : Graph} {R C r rowBound YB : ℕ}
    (E : GridEmbedding G R C)
    (x y x' y' : Fin (2 * r) → ℕ)
    (hx'_lo : ∀ m, rowBound ≤ x' m)
    (hx'_hi : ∀ m, x' m < R)
    (hy'_in : ∀ m, YB ≤ y' m ∧ y' m ≤ YB + 2)
    (hYB : YB + 3 < C)
    (hmono : (∀ m₁ m₂ : Fin (2 * r), m₁ < m₂ → x' m₁ < x' m₂) ∨
             (∀ m₁ m₂ : Fin (2 * r), m₁ < m₂ → x' m₂ < x' m₁))
    (hadj : ∀ m, G.adj.Adj (E.toVert (x m) (y m)) (E.toVert (x' m) (y' m))) :
    ∃ J : Fin r → List ℕ,
      (∀ m, ∀ v ∈ J m, v < G.n) ∧
      (∀ m, ∀ v ∈ J m, ∀ i < rowBound, ∀ j < C, v ≠ E.toVert i j) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ v, v ∈ J m₁ → v ∉ J m₂) ∧
      (∀ m : Fin r, G.IsConnectedSet
        ({E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩),
          E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)} ∪
         {v | v ∈ J m})) := by
  let U : Fin r → List ℕ := fun m =>
    E.rowSeg (x' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1, by omega⟩) (YB + 3) ++
    E.colSeg (YB + 3) (min (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩))
      (max (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩)) ++
    E.rowSeg (x' ⟨2 * m.1 + 1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩) (YB + 3)
  have hU_coords : ∀ (m : Fin r) (v : ℕ), v ∈ U m →
      ∃ i j, rowBound ≤ i ∧
        min (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩) ≤ i ∧
        i ≤ max (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩) ∧ i < R ∧
        j < C ∧ v = E.toVert i j := by
    intro m v hv
    have hxa := hx'_lo ⟨2 * m.1, by omega⟩; have hxa' := hx'_hi ⟨2 * m.1, by omega⟩; have hya := hy'_in ⟨2 * m.1, by omega⟩
    have hxb := hx'_lo ⟨2 * m.1 + 1, by omega⟩; have hxb' := hx'_hi ⟨2 * m.1 + 1, by omega⟩; have hyb := hy'_in ⟨2 * m.1 + 1, by omega⟩
    simp only [U, List.mem_append] at hv
    rcases hv with (h1 | h2) | h3
    · rw [E.mem_rowSeg_iff (by omega)] at h1
      rcases h1 with ⟨j, hj1, hj2, rfl⟩
      exact ⟨x' ⟨2 * m.1, by omega⟩, j, hxa, Nat.min_le_left _ _, Nat.le_max_left _ _, hxa', by omega, rfl⟩
    · rw [E.mem_colSeg_iff (by omega)] at h2
      rcases h2 with ⟨i, hi1, hi2, rfl⟩
      exact ⟨i, YB + 3, by omega, hi1, hi2, by omega, hYB, rfl⟩
    · rw [E.mem_rowSeg_iff (by omega)] at h3
      rcases h3 with ⟨j, hj1, hj2, rfl⟩
      exact ⟨x' ⟨2 * m.1 + 1, by omega⟩, j, hxb, Nat.min_le_right _ _, Nat.le_max_right _ _, hxb', by omega, rfl⟩
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro m v hv
    rcases hU_coords m v hv with ⟨i, j, _, _, _, hi, hj, rfl⟩
    exact E.lt_n hi hj
  · intro m v hv i hi j hj heq
    rcases hU_coords m v hv with ⟨i', j', hi'1, _, _, hi'2, hj', heq'⟩
    have ⟨hieq, _⟩ := E.inj (by omega) hj hi'2 hj' (heq.symm.trans heq')
    omega
  · intro m₁ m₂ hne v hv₁ hv₂
    rcases hU_coords m₁ v hv₁ with ⟨i₁, j₁, _, hi₁_lo, hi₁_hi, hi₁_R, hj₁_C, heq₁⟩
    rcases hU_coords m₂ v hv₂ with ⟨i₂, j₂, _, hi₂_lo, hi₂_hi, hi₂_R, hj₂_C, heq₂⟩
    have ⟨hieq, _⟩ := E.inj hi₁_R hj₁_C hi₂_R hj₂_C (heq₁.symm.trans heq₂)
    subst hieq
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> rcases hmono with hinc | hdec
    · have h1 := hinc ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      have h2 := hinc ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1, by omega⟩ (by show 2 * m₁.1 + 1 < 2 * m₂.1; omega)
      have h3 := hinc ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      omega
    · have h1 := hdec ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      have h2 := hdec ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1, by omega⟩ (by show 2 * m₁.1 + 1 < 2 * m₂.1; omega)
      have h3 := hdec ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      omega
    · have h1 := hinc ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      have h2 := hinc ⟨2 * m₂.1 + 1, by omega⟩ ⟨2 * m₁.1, by omega⟩ (by show 2 * m₂.1 + 1 < 2 * m₁.1; omega)
      have h3 := hinc ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      omega
    · have h1 := hdec ⟨2 * m₂.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ (by show 2 * m₂.1 < 2 * m₂.1 + 1; omega)
      have h2 := hdec ⟨2 * m₂.1 + 1, by omega⟩ ⟨2 * m₁.1, by omega⟩ (by show 2 * m₂.1 + 1 < 2 * m₁.1; omega)
      have h3 := hdec ⟨2 * m₁.1, by omega⟩ ⟨2 * m₁.1 + 1, by omega⟩ (by show 2 * m₁.1 < 2 * m₁.1 + 1; omega)
      omega
  · intro m
    have hxa' := hx'_hi ⟨2 * m.1, by omega⟩; have hya := hy'_in ⟨2 * m.1, by omega⟩
    have hxb' := hx'_hi ⟨2 * m.1 + 1, by omega⟩; have hyb := hy'_in ⟨2 * m.1 + 1, by omega⟩
    have hC1 : G.IsConnectedSet {v | v ∈ E.rowSeg (x' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1, by omega⟩) (YB + 3)} :=
      E.isConnectedSet_rowSeg hxa' (by omega) hYB
    have hC2 : G.IsConnectedSet {v | v ∈ E.colSeg (YB + 3) (min (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩))
        (max (x' ⟨2 * m.1, by omega⟩) (x' ⟨2 * m.1 + 1, by omega⟩))} :=
      E.isConnectedSet_colSeg (by omega) (by omega) hYB
    have hC3 : G.IsConnectedSet {v | v ∈ E.rowSeg (x' ⟨2 * m.1 + 1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩) (YB + 3)} :=
      E.isConnectedSet_rowSeg hxb' (by omega) hYB
    have hS12 := isConnectedSet_union_of_mem hC1 hC2 (w := E.toVert (x' ⟨2 * m.1, by omega⟩) (YB + 3))
      ((E.mem_rowSeg_iff (by omega)).mpr ⟨YB + 3, by omega, le_refl _, rfl⟩)
      ((E.mem_colSeg_iff (by omega)).mpr ⟨x' ⟨2 * m.1, by omega⟩, Nat.min_le_left _ _, Nat.le_max_left _ _, rfl⟩)
    have h123 := isConnectedSet_union_of_mem hS12 hC3 (w := E.toVert (x' ⟨2 * m.1 + 1, by omega⟩) (YB + 3))
      (Or.inr ((E.mem_colSeg_iff (by omega)).mpr ⟨x' ⟨2 * m.1 + 1, by omega⟩, Nat.min_le_right _ _, Nat.le_max_right _ _, rfl⟩))
      ((E.mem_rowSeg_iff (by omega)).mpr ⟨YB + 3, by omega, le_refl _, rfl⟩)
    have hUconn : G.IsConnectedSet {v | v ∈ U m} := by
      convert h123 using 1; ext v; simp only [U, Set.mem_ofPred_eq, Set.mem_union, List.mem_append, or_assoc]
    have hsing_a : G.IsConnectedSet ({E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)} : Set ℕ) :=
      { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
          rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨_, rfl⟩⟩ }
    have hsing_b : G.IsConnectedSet ({E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)} : Set ℕ) :=
      { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
          rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨_, rfl⟩⟩ }
    have hUa : G.IsConnectedSet ({v | v ∈ U m} ∪ {E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)}) :=
      isConnectedSet_union_of_adj hUconn hsing_a
        (a := E.toVert (x' ⟨2 * m.1, by omega⟩) (y' ⟨2 * m.1, by omega⟩))
        (by simp only [U, Set.mem_ofPred_eq, List.mem_append]; left; left; exact (E.mem_rowSeg_iff (by omega)).mpr ⟨y' ⟨2 * m.1, by omega⟩, le_refl _, by omega, rfl⟩)
        (b := E.toVert (x ⟨2 * m.1, by omega⟩) (y ⟨2 * m.1, by omega⟩)) rfl (hadj ⟨2 * m.1, by omega⟩).symm
    have hUab := isConnectedSet_union_of_adj hUa hsing_b
        (a := E.toVert (x' ⟨2 * m.1 + 1, by omega⟩) (y' ⟨2 * m.1 + 1, by omega⟩))
        (Or.inl (by simp only [U, Set.mem_ofPred_eq, List.mem_append]; right; exact (E.mem_rowSeg_iff (by omega)).mpr ⟨y' ⟨2 * m.1 + 1, by omega⟩, le_refl _, by omega, rfl⟩))
        (b := E.toVert (x ⟨2 * m.1 + 1, by omega⟩) (y ⟨2 * m.1 + 1, by omega⟩)) rfl (hadj ⟨2 * m.1 + 1, by omega⟩).symm
    convert hUab using 1
    ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]; tauto

/-! ### 2.6 `[KTW18, Lemma 4.3]` -/

/-- Margin from the grid boundary required by `ktw18_lemma_4_3`. -/
def ktw18Margin (t : ℕ) : ℕ :=
  t * (t - 1) / 2 + 3

/-- Pairwise `L_∞` spacing between matching endpoints required by `ktw18_lemma_4_3`. -/
def ktw18Spacing (t : ℕ) : ℕ :=
  2 * (t * (t - 1) / 2) + 9

/-- Number of separated matching edges on a grid that forces a `K_t` minor (`[KTW18, Lemma 4.3]`). -/
def ktw18MatchingBound (t : ℕ) : ℕ :=
  let r := max 1 (t * (t - 1) / 2)
  let nBot := 4 * r * r
  let nTop := 2 * nBot * nBot
  let k2 := 2 * nTop * nTop
  4 * r * k2

/-- Case 2 core: `k2` jumps crossing a horizontal band `[xStar, xStar + r + 2]` yield a
`crossGrid r` minor. -/
private theorem crossGrid_minor_of_band_jumps {G : Graph} {R C r xStar k2 : ℕ} (hr : 1 ≤ r)
    (hk2 : 2 * (2 * (4 * r * r) * (4 * r * r)) * (2 * (4 * r * r) * (4 * r * r)) ≤ k2)
    (E : GridEmbedding G R C)
    (x y x' y' : Fin k2 → ℕ)
    (hx_lo : ∀ m, r + 3 ≤ x m) (hx_hi : ∀ m, x m < xStar)
    (hx'_lo : ∀ m, xStar + r + 3 ≤ x' m) (hx'_hi : ∀ m, x' m + r + 3 < R)
    (hy_lo : ∀ m, r + 3 ≤ y m) (hy_hi : ∀ m, y m + r + 3 < C)
    (hy'_lo : ∀ m, r + 3 ≤ y' m) (hy'_hi : ∀ m, y' m + r + 3 < C)
    (hsep_top : ∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ max (natDist (x m₁) (x m₂)) (natDist (y m₁) (y m₂)))
    (hsep_bot : ∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ max (natDist (x' m₁) (x' m₂)) (natDist (y' m₁) (y' m₂)))
    (hadj : ∀ m, G.adj.Adj (E.toVert (x m) (y m)) (E.toVert (x' m) (y' m))) :
    (crossGrid r).HasMinor G := by
  have hxStar_lt : xStar + r + 3 ≤ R := by
    have hk2_pos : 0 < k2 := by
      have : 1 ≤ 4 * r * r := by nlinarith
      have : 1 ≤ 2 * (4 * r * r) * (4 * r * r) := by nlinarith
      nlinarith
    have h1 := hx'_lo ⟨0, hk2_pos⟩; have h2 := hx'_hi ⟨0, hk2_pos⟩; omega
  let nBot := 4 * r * r
  let nTop := 2 * nBot * nBot
  have hnBot_pos : 1 ≤ nBot := by dsimp only [nBot]; nlinarith
  have hnTop_pos : 1 ≤ nTop := by dsimp only [nTop]; nlinarith
  -- Helper: from `s : Fin nTop → Fin k2` (top-wide: `y (s i) + 3 ≤ y (s j)` for `i < j`),
  -- finish using bottom `y'/3` pigeonhole + Erdős–Szekeres + `Gadget A` on transposed top subgrid.
  have hTopWide : ∀ (E' : GridEmbedding G R C) (x₁ y₁ x₁' y₁' : Fin nTop → ℕ) (xS : ℕ),
      xS + r + 3 ≤ R →
      (∀ m, r + 3 ≤ x₁ m) → (∀ m, x₁ m < xS) →
      (∀ m, xS + r + 3 ≤ x₁' m) → (∀ m, x₁' m + r + 3 < R) →
      (∀ m, r + 3 ≤ y₁ m) → (∀ m, y₁ m + r + 3 < C) →
      (∀ m, r + 3 ≤ y₁' m) → (∀ m, y₁' m + r + 3 < C) →
      (∀ m₁ m₂ : Fin nTop, m₁ < m₂ → y₁ m₁ + 3 ≤ y₁ m₂) →
      (∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ max (natDist (x₁' m₁) (x₁' m₂)) (natDist (y₁' m₁) (y₁' m₂))) →
      (∀ m, G.adj.Adj (E'.toVert (x₁ m) (y₁ m)) (E'.toVert (x₁' m) (y₁' m))) →
      (crossGrid r).HasMinor G := by
    intro E' x₁ y₁ x₁' y₁' xS hxS_le hx1_lo hx1_hi hx1'_lo hx1'_hi hy1_lo hy1_hi hy1'_lo hy1'_hi
      hy1_inc hsep1' hadj1
    rcases bucket_pigeonhole hnBot_pos hnBot_pos (le_refl nTop) y₁' with
      ⟨sb, hsb⟩ | ⟨YB, sb, hsb_inj, hsb_in⟩
    · -- Case 2.1: Top-Wide + Bot-Wide.
      -- Re-index by `sb` sorted in `Fin nTop` order (so `y₁` stays strictly increasing with gap ≥ 3).
      classical
      have hsb_inj : Function.Injective sb := fun i j hij => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hsb i j hlt; rw [hij] at this; omega
        · have := hsb j i hgt; rw [hij] at this; omega
      let S : Finset (Fin nTop) := Finset.univ.image sb
      have hS_card : S.card = nBot := by
        rw [Finset.card_image_of_injective _ hsb_inj, Finset.card_univ, Fintype.card_fin]
      let l := S.sort (· ≤ ·)
      have hl_len : l.length = nBot := by rw [Finset.length_sort, hS_card]
      have hl_lt : l.Pairwise (· < ·) := finset_sort_pairwise_lt S
      let idx : Fin nBot → Fin nTop := fun i => l[i.1]'(by omega)
      have hidx_mono : StrictMono idx := fun i j hij =>
        List.pairwise_iff_getElem.mp hl_lt i.1 j.1 (by omega) (by omega) hij
      have hy'_inj : Function.Injective (fun i => y₁' (idx i)) := by
        intro i j hij
        dsimp only at hij
        by_contra hne
        have hi_mem : idx i ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hj_mem : idx j ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rcases Finset.mem_image.mp hi_mem with ⟨ui, _, hui⟩
        rcases Finset.mem_image.mp hj_mem with ⟨uj, _, huj⟩
        have hune : ui ≠ uj := fun h => hne (hidx_mono.injective (hui.symm.trans (h ▸ huj)))
        rcases lt_or_gt_of_ne hune with hlt | hgt
        · have := hsb ui uj hlt; rw [hui, huj, hij] at this; omega
        · have := hsb uj ui hgt; rw [hui, huj, hij] at this; omega
      have hES := erdos_szekeres (a := 2 * r) (b := 2 * r) (by omega) (by omega)
        (by dsimp only [nBot]; nlinarith) (fun i => y₁' (idx i)) hy'_inj
      obtain ⟨es, hes_m, hes_mono⟩ : ∃ es : Fin (2 * r) → Fin nBot, StrictMono es ∧
          ((∀ i j, i < j → y₁' (idx (es i)) < y₁' (idx (es j))) ∨
           (∀ i j, i < j → y₁' (idx (es j)) < y₁' (idx (es i)))) := by
        rcases hES with ⟨es, h1, h2⟩ | ⟨es, h1, h2⟩
        · exact ⟨es, h1, Or.inl fun i j hij => h2 hij⟩
        · exact ⟨es, h1, Or.inr fun i j hij => h2 hij⟩
      let f : Fin (2 * r) → Fin nTop := fun m => idx (es m)
      have hf_mono : StrictMono f := hidx_mono.comp hes_m
      obtain ⟨J, hJ_lt, hJ_out, hJ_disj, hJ_conn⟩ := bottom_wide_connectors E'
        (fun m => x₁ (f m)) (fun m => y₁ (f m)) (fun m => x₁' (f m)) (fun m => y₁' (f m))
        (fun m => hx1'_lo (f m)) (fun m => by have := hx1'_hi (f m); omega)
        (fun m => by have := hy1'_hi (f m); omega) hes_mono (fun m => hadj1 (f m))
      let Etop : GridEmbedding G C (xS + r + 3) := (E'.restrictRows (xS + r + 3) hxS_le).transpose
      exact crossGrid_minor_of_rowDisj_jumps hr Etop
        (fun m => y₁ (f ⟨2 * m.1, by omega⟩))
        (fun m => x₁ (f ⟨2 * m.1, by omega⟩))
        (fun m => y₁ (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => x₁ (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => by have := hy1_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by
          have := hy1_inc _ _ (hf_mono (show (⟨2 * m.1, by omega⟩ : Fin (2 * r)) < ⟨2 * m.1 + 1, by omega⟩ by show 2 * m.1 < 2 * m.1 + 1; omega))
          omega)
        (fun m => by have := hy1_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m hm => by
          have := hy1_inc _ _ (hf_mono (show (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * r)) < ⟨2 * (m.1 + 1), by omega⟩ by show 2 * m.1 + 1 < 2 * (m.1 + 1); omega))
          dsimp only at this ⊢; omega)
        (fun m => by have := hx1_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hx1_hi (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hx1_lo (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m => by have := hx1_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        J hJ_lt
        (fun m v hv i hi j hj => hJ_out m v hv j hj i hi)
        hJ_disj hJ_conn
    · -- Case 2.2: Top-Wide + Bot-Tall.
      classical
      let S : Finset (Fin nTop) := Finset.univ.image sb
      have hS_card : S.card = nBot := by
        rw [Finset.card_image_of_injective _ hsb_inj, Finset.card_univ, Fintype.card_fin]
      let l := S.sort (· ≤ ·)
      have hl_len : l.length = nBot := by rw [Finset.length_sort, hS_card]
      have hl_lt : l.Pairwise (· < ·) := finset_sort_pairwise_lt S
      let idx : Fin nBot → Fin nTop := fun i => l[i.1]'(by omega)
      have hidx_mono : StrictMono idx := fun i j hij =>
        List.pairwise_iff_getElem.mp hl_lt i.1 j.1 (by omega) (by omega) hij
      have hidx_in : ∀ i, 3 * YB ≤ y₁' (idx i) ∧ y₁' (idx i) ≤ 3 * YB + 2 := by
        intro i
        have hmem : idx i ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        rw [← hu]; exact hsb_in u
      have hx'_inj : Function.Injective (fun i => x₁' (idx i)) := by
        intro i j hij
        by_contra hne
        have hsep := hsep1' (idx i) (idx j) (fun h => hne (hidx_mono.injective h))
        have h1 := hidx_in i; have h2 := hidx_in j
        simp only [natDist, hij, Nat.sub_self, max_self] at hsep
        omega
      have hES := erdos_szekeres (a := 2 * r) (b := 2 * r) (by omega) (by omega)
        (by dsimp only [nBot]; nlinarith) (fun i => x₁' (idx i)) hx'_inj
      obtain ⟨es, hes_m, hes_mono⟩ : ∃ es : Fin (2 * r) → Fin nBot, StrictMono es ∧
          ((∀ i j, i < j → x₁' (idx (es i)) < x₁' (idx (es j))) ∨
           (∀ i j, i < j → x₁' (idx (es j)) < x₁' (idx (es i)))) := by
        rcases hES with ⟨es, h1, h2⟩ | ⟨es, h1, h2⟩
        · exact ⟨es, h1, Or.inl fun i j hij => h2 hij⟩
        · exact ⟨es, h1, Or.inr fun i j hij => h2 hij⟩
      let f : Fin (2 * r) → Fin nTop := fun m => idx (es m)
      have hf_mono : StrictMono f := hidx_mono.comp hes_m
      have hYB_lt : 3 * YB + 3 < C := by
        have h1 := hidx_in (es ⟨0, by omega⟩)
        have h2 := hy1'_hi (f ⟨0, by omega⟩)
        dsimp only [f] at h2
        omega
      obtain ⟨J, hJ_lt, hJ_out, hJ_disj, hJ_conn⟩ := bottom_tall_connectors E'
        (rowBound := xS + r + 3) (YB := 3 * YB)
        (fun m => x₁ (f m)) (fun m => y₁ (f m)) (fun m => x₁' (f m)) (fun m => y₁' (f m))
        (fun m => hx1'_lo (f m)) (fun m => by have := hx1'_hi (f m); omega)
        (fun m => hidx_in (es m)) hYB_lt hes_mono (fun m => hadj1 (f m))
      let Etop : GridEmbedding G C (xS + r + 3) := (E'.restrictRows (xS + r + 3) hxS_le).transpose
      exact crossGrid_minor_of_rowDisj_jumps hr Etop
        (fun m => y₁ (f ⟨2 * m.1, by omega⟩))
        (fun m => x₁ (f ⟨2 * m.1, by omega⟩))
        (fun m => y₁ (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => x₁ (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => by have := hy1_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by
          have := hy1_inc _ _ (hf_mono (show (⟨2 * m.1, by omega⟩ : Fin (2 * r)) < ⟨2 * m.1 + 1, by omega⟩ by show 2 * m.1 < 2 * m.1 + 1; omega))
          omega)
        (fun m => by have := hy1_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m hm => by
          have := hy1_inc _ _ (hf_mono (show (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * r)) < ⟨2 * (m.1 + 1), by omega⟩ by show 2 * m.1 + 1 < 2 * (m.1 + 1); omega))
          dsimp only at this ⊢; omega)
        (fun m => by have := hx1_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hx1_hi (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hx1_lo (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m => by have := hx1_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        J hJ_lt
        (fun m v hv i hi j hj => hJ_out m v hv j hj i hi)
        hJ_disj hJ_conn
  -- Now apply `y/3` bucket pigeonhole to the top endpoints!
  rcases bucket_pigeonhole hnTop_pos hnTop_pos hk2 y with
    ⟨st, hst⟩ | ⟨YT, st, hst_inj, hst_in⟩
  · -- Top-Wide: apply `hTopWide` directly!
    have hst_inj : Function.Injective st := fun i j hij => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hst i j hlt; rw [hij] at this; omega
      · have := hst j i hgt; rw [hij] at this; omega
    exact hTopWide E (x ∘ st) (y ∘ st) (x' ∘ st) (y' ∘ st) xStar hxStar_lt
      (fun m => hx_lo (st m)) (fun m => hx_hi (st m))
      (fun m => hx'_lo (st m)) (fun m => hx'_hi (st m))
      (fun m => hy_lo (st m)) (fun m => hy_hi (st m))
      (fun m => hy'_lo (st m)) (fun m => hy'_hi (st m))
      hst (fun m₁ m₂ hne => hsep_bot (st m₁) (st m₂) (fun h => hne (hst_inj h)))
      (fun m => hadj (st m))
  · -- Top-Tall: split bottom endpoints by `y'/3` bucket pigeonhole.
    rcases bucket_pigeonhole hnBot_pos hnBot_pos (le_refl nTop) (y' ∘ st) with
      ⟨sb, hsb⟩ | ⟨YB, sb, hsb_inj, hsb_in⟩
    · -- Case 2.3: Top-Tall + Bot-Wide → vertically flip `E` and apply `hTopWide` (which only needs `nTop`?
      classical
      have hsb_inj : Function.Injective sb := fun i j hij => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hsb i j hlt; rw [hij] at this; omega
        · have := hsb j i hgt; rw [hij] at this; omega
      -- In `E.flipVert`: row `i` becomes `R - 1 - i`.
      -- New top endpoints: `(R - 1 - x' (st (sb i)), y' (st (sb i)))` — already strictly increasing in `y'` with gap ≥ 3!
      -- New bottom endpoints: `(R - 1 - x (st (sb i)), y (st (sb i)))` — all in column bucket `[3*YT, 3*YT + 2]`,
      -- and pairwise distinct in `x`!
      let Ef := E.flipVert
      let x1 : Fin nBot → ℕ := fun i => R - 1 - x' (st (sb i))
      let y1 : Fin nBot → ℕ := fun i => y' (st (sb i))
      let x1' : Fin nBot → ℕ := fun i => R - 1 - x (st (sb i))
      let y1' : Fin nBot → ℕ := fun i => y (st (sb i))
      let xSf := R - 1 - (xStar + r + 2)
      have hx1'_inj : Function.Injective x1' := by
        intro i j hij
        by_contra hne
        have hstne : st (sb i) ≠ st (sb j) := fun h => hne (hsb_inj (hst_inj h))
        have hsep := hsep_top (st (sb i)) (st (sb j)) hstne
        have h1 := hst_in (sb i); have h2 := hst_in (sb j)
        have hx1a := hx_hi (st (sb i)); have hx1b := hx_hi (st (sb j))
        have hx_eq : x (st (sb i)) = x (st (sb j)) := by
          dsimp only [x1'] at hij; omega
        simp only [natDist, hx_eq, Nat.sub_self, max_self] at hsep
        omega
      have hES := erdos_szekeres (a := 2 * r) (b := 2 * r) (by omega) (by omega)
        (by dsimp only [nBot]; nlinarith) x1' hx1'_inj
      obtain ⟨es, hes_m, hes_mono⟩ : ∃ es : Fin (2 * r) → Fin nBot, StrictMono es ∧
          ((∀ i j, i < j → x1' (es i) < x1' (es j)) ∨
           (∀ i j, i < j → x1' (es j) < x1' (es i))) := by
        rcases hES with ⟨es, h1, h2⟩ | ⟨es, h1, h2⟩
        · exact ⟨es, h1, Or.inl fun i j hij => h2 hij⟩
        · exact ⟨es, h1, Or.inr fun i j hij => h2 hij⟩
      have hYT_lt : 3 * YT + 3 < C := by
        have h1 := hst_in (sb (es ⟨0, by omega⟩))
        have h2 := hy_hi (st (sb (es ⟨0, by omega⟩)))
        omega
      have hxSf_le : xSf + r + 3 ≤ R := by
        have h1 := hx_lo (st (sb (es ⟨0, by omega⟩)))
        have h2 := hx_hi (st (sb (es ⟨0, by omega⟩)))
        omega
      have hadj_f : ∀ m : Fin (2 * r),
          G.adj.Adj (Ef.toVert (x1 (es m)) (y1 (es m))) (Ef.toVert (x1' (es m)) (y1' (es m))) := by
        intro m
        dsimp only [Ef, GridEmbedding.flipVert, x1, y1, x1', y1']
        have h1 := hx'_hi (st (sb (es m)))
        have h2 := hx_hi (st (sb (es m)))
        have heq1 : R - 1 - (R - 1 - x' (st (sb (es m)))) = x' (st (sb (es m))) := by omega
        have heq2 : R - 1 - (R - 1 - x (st (sb (es m)))) = x (st (sb (es m))) := by omega
        rw [heq1, heq2]
        exact (hadj (st (sb (es m)))).symm
      obtain ⟨J, hJ_lt, hJ_out, hJ_disj, hJ_conn⟩ := bottom_tall_connectors Ef
        (rowBound := xSf + r + 3) (YB := 3 * YT)
        (fun m => x1 (es m)) (fun m => y1 (es m)) (fun m => x1' (es m)) (fun m => y1' (es m))
        (fun m => by
          have := hx_hi (st (sb (es m)))
          dsimp only [x1', xSf]; omega)
        (fun m => by
          have := hx_lo (st (sb (es m)))
          have := hx_hi (st (sb (es m)))
          dsimp only [x1']; omega)
        (fun m => hst_in (sb (es m))) hYT_lt hes_mono hadj_f
      let Etop : GridEmbedding G C (xSf + r + 3) := (Ef.restrictRows (xSf + r + 3) hxSf_le).transpose
      exact crossGrid_minor_of_rowDisj_jumps hr Etop
        (fun m => y1 (es ⟨2 * m.1, by omega⟩))
        (fun m => x1 (es ⟨2 * m.1, by omega⟩))
        (fun m => y1 (es ⟨2 * m.1 + 1, by omega⟩))
        (fun m => x1 (es ⟨2 * m.1 + 1, by omega⟩))
        (fun m => by have := hy'_lo (st (sb (es ⟨2 * m.1, by omega⟩))); dsimp only [y1]; omega)
        (fun m => by
          have := hsb _ _ (hes_m (show (⟨2 * m.1, by omega⟩ : Fin (2 * r)) < ⟨2 * m.1 + 1, by omega⟩ by show 2 * m.1 < 2 * m.1 + 1; omega))
          dsimp only [y1, Function.comp] at this ⊢; omega)
        (fun m => by have := hy'_hi (st (sb (es ⟨2 * m.1 + 1, by omega⟩))); dsimp only [y1]; omega)
        (fun m hm => by
          have := hsb _ _ (hes_m (show (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * r)) < ⟨2 * (m.1 + 1), by omega⟩ by show 2 * m.1 + 1 < 2 * (m.1 + 1); omega))
          dsimp only [y1, Function.comp] at this ⊢; omega)
        (fun m => by have := hx'_hi (st (sb (es ⟨2 * m.1, by omega⟩))); dsimp only [x1]; omega)
        (fun m => by have := hx'_lo (st (sb (es ⟨2 * m.1, by omega⟩))); dsimp only [x1, xSf]; omega)
        (fun m => by have := hx'_hi (st (sb (es ⟨2 * m.1 + 1, by omega⟩))); dsimp only [x1]; omega)
        (fun m => by have := hx'_lo (st (sb (es ⟨2 * m.1 + 1, by omega⟩))); dsimp only [x1, xSf]; omega)
        J hJ_lt
        (fun m v hv i hi j hj => hJ_out m v hv j hj i hi)
        hJ_disj hJ_conn
    · -- Case 2.4: Top-Tall + Bot-Tall!
      -- Sort `sb` by `x (st (sb i))` (which is strictly separated by ≥ 3 since all `y ∈ [3*YT, 3*YT+2]`).
      classical
      have hx_sep_sb : ∀ i j : Fin nBot, i ≠ j → 3 ≤ natDist (x (st (sb i))) (x (st (sb j))) := by
        intro i j hne
        have hsep := hsep_top (st (sb i)) (st (sb j)) (fun h => hne (hsb_inj (hst_inj h)))
        have h1 := hst_in (sb i); have h2 := hst_in (sb j)
        simp only [natDist] at hsep ⊢
        omega
      have hx_inj : Function.Injective (fun i : Fin nBot => x (st (sb i))) := fun i j hij => by
        by_contra hne
        have := hx_sep_sb i j hne
        simp only [natDist, hij, Nat.sub_self, max_self] at this
        omega
      let Sx : Finset ℕ := Finset.univ.image (fun i : Fin nBot => x (st (sb i)))
      have hSx_card : Sx.card = nBot := by
        rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
      let lx := Sx.sort (· ≤ ·)
      have hlx_len : lx.length = nBot := by rw [Finset.length_sort, hSx_card]
      have hlx_lt : lx.Pairwise (· < ·) := finset_sort_pairwise_lt Sx
      have hchoose : ∀ i : Fin nBot, ∃ u : Fin nBot, x (st (sb u)) = lx[i.1]'(by omega) := by
        intro i
        have hmem : lx[i.1]'(by omega) ∈ Sx := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      choose ord hord using hchoose
      have hord_inc : ∀ i j : Fin nBot, i < j → x (st (sb (ord i))) + 3 ≤ x (st (sb (ord j))) := by
        intro i j hij
        have hlt : lx[i.1]'(by omega) < lx[j.1]'(by omega) :=
          List.pairwise_iff_getElem.mp hlx_lt i.1 j.1 (by omega) (by omega) hij
        rw [← hord i, ← hord j] at hlt
        have hne : ord i ≠ ord j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have hsep := hx_sep_sb (ord i) (ord j) hne
        simp only [natDist] at hsep
        omega
      have hord_inj : Function.Injective ord := fun i j hij => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hord_inc i j hlt; rw [hij] at this; omega
        · have := hord_inc j i hgt; rw [hij] at this; omega
      have hx'_inj : Function.Injective (fun i : Fin nBot => x' (st (sb (ord i)))) := by
        intro i j hij
        dsimp only at hij
        by_contra hne
        have hsep := hsep_bot (st (sb (ord i))) (st (sb (ord j)))
          (fun h => hne (hord_inj (hsb_inj (hst_inj h))))
        have h1 := hsb_in (ord i); have h2 := hsb_in (ord j)
        dsimp only [Function.comp] at h1 h2
        simp only [natDist, hij, Nat.sub_self, max_self] at hsep
        omega
      have hES := erdos_szekeres (a := 2 * r) (b := 2 * r) (by omega) (by omega)
        (by dsimp only [nBot]; nlinarith) (fun i => x' (st (sb (ord i)))) hx'_inj
      obtain ⟨es, hes_m, hes_mono⟩ : ∃ es : Fin (2 * r) → Fin nBot, StrictMono es ∧
          ((∀ i j, i < j → x' (st (sb (ord (es i)))) < x' (st (sb (ord (es j))))) ∨
           (∀ i j, i < j → x' (st (sb (ord (es j)))) < x' (st (sb (ord (es i)))))) := by
        rcases hES with ⟨es, h1, h2⟩ | ⟨es, h1, h2⟩
        · exact ⟨es, h1, Or.inl fun i j hij => h2 hij⟩
        · exact ⟨es, h1, Or.inr fun i j hij => h2 hij⟩
      let f : Fin (2 * r) → Fin k2 := fun m => st (sb (ord (es m)))
      have hYB_lt : 3 * YB + 3 < C := by
        have h1 := hsb_in (ord (es ⟨0, by omega⟩))
        have h2 := hy'_hi (f ⟨0, by omega⟩)
        dsimp only [f, Function.comp] at h1 h2
        omega
      obtain ⟨J, hJ_lt, hJ_out, hJ_disj, hJ_conn⟩ := bottom_tall_connectors E
        (rowBound := xStar + 1) (YB := 3 * YB)
        (fun m => x (f m)) (fun m => y (f m)) (fun m => x' (f m)) (fun m => y' (f m))
        (fun m => by have := hx'_lo (f m); omega)
        (fun m => by have := hx'_hi (f m); omega)
        (fun m => hsb_in (ord (es m))) hYB_lt hes_mono (fun m => hadj (f m))
      let Etop : GridEmbedding G (xStar + 1) C := E.restrictRows (xStar + 1) (by omega)
      exact crossGrid_minor_of_rowDisj_jumps hr Etop
        (fun m => x (f ⟨2 * m.1, by omega⟩))
        (fun m => y (f ⟨2 * m.1, by omega⟩))
        (fun m => x (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => y (f ⟨2 * m.1 + 1, by omega⟩))
        (fun m => by have := hx_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by
          have := hord_inc _ _ (hes_m (show (⟨2 * m.1, by omega⟩ : Fin (2 * r)) < ⟨2 * m.1 + 1, by omega⟩ by show 2 * m.1 < 2 * m.1 + 1; omega))
          dsimp only [f] at this ⊢; omega)
        (fun m => by have := hx_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m hm => by
          have := hord_inc _ _ (hes_m (show (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * r)) < ⟨2 * (m.1 + 1), by omega⟩ by show 2 * m.1 + 1 < 2 * (m.1 + 1); omega))
          dsimp only [f] at this ⊢; omega)
        (fun m => by have := hy_lo (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hy_hi (f ⟨2 * m.1, by omega⟩); omega)
        (fun m => by have := hy_lo (f ⟨2 * m.1 + 1, by omega⟩); omega)
        (fun m => by have := hy_hi (f ⟨2 * m.1 + 1, by omega⟩); omega)
        J hJ_lt hJ_out hJ_disj hJ_conn

/-- **`[KTW18, Lemma 4.3]`** (embedding form): any graph `G` with an `R × C` grid embedding `E`
and `k ≥ ktw18MatchingBound t` matching edges whose endpoints lie at margin `≥ ktw18Margin t` from
the boundary of `E` and at pairwise `L_∞` distance `≥ ktw18Spacing t` contains `K_t` as a minor. -/
theorem ktw18_lemma_4_3_embed {t R C k : ℕ} (ht : 2 ≤ t)
    (hk : ktw18MatchingBound t ≤ k)
    {G : Graph} (E : GridEmbedding G R C)
    (p q : Fin k → ℕ × ℕ)
    (hp_margin : ∀ m, ktw18Margin t ≤ (p m).1 ∧ (p m).1 + ktw18Margin t < R ∧
                      ktw18Margin t ≤ (p m).2 ∧ (p m).2 + ktw18Margin t < C)
    (hq_margin : ∀ m, ktw18Margin t ≤ (q m).1 ∧ (q m).1 + ktw18Margin t < R ∧
                      ktw18Margin t ≤ (q m).2 ∧ (q m).2 + ktw18Margin t < C)
    (hsep_pq : ∀ m₁ m₂,
      ktw18Spacing t ≤ max (natDist (p m₁).1 (q m₂).1) (natDist (p m₁).2 (q m₂).2))
    (hsep_pp : ∀ m₁ m₂, m₁ ≠ m₂ →
      ktw18Spacing t ≤ max (natDist (p m₁).1 (p m₂).1) (natDist (p m₁).2 (p m₂).2))
    (hsep_qq : ∀ m₁ m₂, m₁ ≠ m₂ →
      ktw18Spacing t ≤ max (natDist (q m₁).1 (q m₂).1) (natDist (q m₁).2 (q m₂).2))
    (hadj : ∀ m, G.adj.Adj (E.toVert (p m).1 (p m).2) (E.toVert (q m).1 (q m).2)) :
    (completeGraph t).HasMinor G := by
  let r := t * (t - 1) / 2
  have hr : 1 ≤ r := by
    have h2 : 2 ≤ t * (t - 1) := by
      have : 1 ≤ t - 1 := by omega
      nlinarith
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
  have hrmax : max 1 r = r := max_eq_right hr
  -- Show `(crossGrid r).HasMinor G`, then compose with `ktw18_lemma_3_2 ht`.
  suffices hcross : (crossGrid r).HasMinor G by
    obtain ⟨M_c, hM_c, _⟩ := ktw18_lemma_3_2 ht
    have hKt_val : (completeGraph t).IsValid := by
      intro e he
      simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
      rcases he with ⟨a, ha, b, hb, hopt⟩
      split_ifs at hopt with hab
      simp only [Option.some.injEq] at hopt; subst hopt; exact ⟨ha, hb⟩
    have hKt_nl : ∀ e ∈ (completeGraph t).edges, e.1 ≠ e.2 := by
      intro e he
      simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
      rcases he with ⟨a, _, b, _, hopt⟩
      split_ifs at hopt with hab
      simp only [Option.some.injEq] at hopt; subst hopt; omega
    exact hasMinor_trans hKt_val hKt_nl (crossGrid_isValid r) ⟨M_c, hM_c⟩ hcross
  -- Define the parameters.
  let nBot := 4 * r * r
  let nTop := 2 * nBot * nBot
  let k2 := 2 * nTop * nTop
  let k1 := 2 * r * k2
  have hk_ge : 2 * k1 ≤ k := by
    have hk' := hk
    dsimp only [ktw18MatchingBound] at hk'
    rw [show max 1 (t * (t - 1) / 2) = r from hrmax] at hk'
    have heq : 2 * k1 = 4 * r * k2 := by dsimp only [k1]; ring
    rw [heq]; exact hk'
  -- Helper: from `k1` vertically spanning jumps (with `x m + 2*r + 9 ≤ x' m`), build `crossGrid r`.
  have hVert : ∀ {R₀ C₀ : ℕ} (E₀ : GridEmbedding G R₀ C₀) (x y x' y' : Fin k1 → ℕ),
      (∀ m, r + 3 ≤ x m ∧ x m + (r + 3) < R₀ ∧ r + 3 ≤ y m ∧ y m + (r + 3) < C₀) →
      (∀ m, r + 3 ≤ x' m ∧ x' m + (r + 3) < R₀ ∧ r + 3 ≤ y' m ∧ y' m + (r + 3) < C₀) →
      (∀ m, x m + (2 * r + 9) ≤ x' m) →
      (∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ max (natDist (x m₁) (x m₂)) (natDist (y m₁) (y m₂))) →
      (∀ m₁ m₂, m₁ ≠ m₂ → 3 ≤ max (natDist (x' m₁) (x' m₂)) (natDist (y' m₁) (y' m₂))) →
      (∀ m, G.adj.Adj (E₀.toVert (x m) (y m)) (E₀.toVert (x' m) (y' m))) →
      (crossGrid r).HasMinor G := by
    intro R₀ C₀ E₀ x y x' y' hxm hx'm hspan hsep1 hsep2 hadj₀
    have hk2_pos : 1 ≤ 2 * k2 := by
      have : 1 ≤ nBot := by dsimp only [nBot]; nlinarith
      have : 1 ≤ nTop := by dsimp only [nTop]; nlinarith
      have : 1 ≤ k2 := by dsimp only [k2]; nlinarith
      omega
    rcases interval_disj_or_pierce (a := r) (b := 2 * k2) hk2_pos
        (fun m => x m - 1) (fun m => x' m + 1)
        (fun m => by have := hspan m; omega)
        (by dsimp only [k1]; ring_nf; exact le_refl _) with
      ⟨s, hs⟩ | ⟨xStar, s, hs_inj, hs_in⟩
    · -- Case 1: `r` jumps with pairwise disjoint padded row intervals `[x m - 1, x' m + 1]`!
      exact crossGrid_minor_of_rowDisj_jumps hr E₀
        (fun m => x (s m)) (fun m => y (s m)) (fun m => x' (s m)) (fun m => y' (s m))
        (fun m => by have := (hxm (s m)).1; omega)
        (fun m => by have := hspan (s m); omega)
        (fun m => by have := (hx'm (s m)).2.1; omega)
        (fun m hm => hs m ⟨m.1 + 1, hm⟩ (by show m.1 < m.1 + 1; omega))
        (fun m => by have := (hxm (s m)).2.2.1; omega)
        (fun m => by have := (hxm (s m)).2.2.2; omega)
        (fun m => by have := (hx'm (s m)).2.2.1; omega)
        (fun m => by have := (hx'm (s m)).2.2.2; omega)
        (fun _ => [])
        (fun _ _ h => nomatch h)
        (fun _ _ h => nomatch h)
        (fun _ _ _ _ h => nomatch h)
        (fun m => by
          have hpair : ({E₀.toVert (x (s m)) (y (s m)), E₀.toVert (x' (s m)) (y' (s m))} ∪
              {v | v ∈ ([] : List ℕ)}) =
              {v | v ∈ [E₀.toVert (x (s m)) (y (s m)), E₀.toVert (x' (s m)) (y' (s m))]} := by
            ext v; simp
          rw [hpair]
          apply isConnectedSet_of_chain (by simp)
          intro i hi
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact hadj₀ (s m))
    · -- Case 2: `2 * k2` jumps whose `[x m - 1, x' m + 1]` contain `xStar`.
      -- Split into Case A (`x (s i) + r + 5 ≤ xStar`) and Case B (`xStar < x (s i) + r + 5`).
      classical
      let setA : Finset (Fin (2 * k2)) := Finset.univ.filter (fun i => x (s i) + r + 5 ≤ xStar)
      let setB : Finset (Fin (2 * k2)) := Finset.univ.filter (fun i => xStar < x (s i) + r + 5)
      have hcard_sum : setA.card + setB.card = 2 * k2 := by
        have hdisj : Disjoint setA setB := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hun : setA ∪ setB = Finset.univ := by
          ext i; simp only [setA, setB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      by_cases hA : k2 ≤ setA.card
      · let l := setA.toList
        have hlen : k2 ≤ l.length := by simpa [l] using hA
        have hnd : l.Nodup := Finset.nodup_toList setA
        let g : Fin k2 → Fin k1 := fun i => s (l[i.1]'(lt_of_lt_of_le i.2 hlen))
        have hg_inj : Function.Injective g := fun i j hij =>
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hs_inj hij))
        have hg_A : ∀ i, x (g i) + r + 5 ≤ xStar := fun i => by
          have hmem : l[i.1]'(lt_of_lt_of_le i.2 hlen) ∈ setA := Finset.mem_toList.mp (List.getElem_mem _)
          exact (Finset.mem_filter.mp hmem).2
        have hg_in : ∀ i, x (g i) - 1 ≤ xStar ∧ xStar ≤ x' (g i) + 1 := fun i =>
          hs_in (l[i.1]'(lt_of_lt_of_le i.2 hlen))
        exact crossGrid_minor_of_band_jumps hr (le_refl k2) (xStar := xStar - (r + 4)) E₀
          (x ∘ g) (y ∘ g) (x' ∘ g) (y' ∘ g)
          (fun i => (hxm (g i)).1)
          (fun i => by have := hg_A i; dsimp only [Function.comp]; omega)
          (fun i => by have := hg_A i; have := (hg_in i).2; dsimp only [Function.comp]; omega)
          (fun i => (hx'm (g i)).2.1)
          (fun i => (hxm (g i)).2.2.1) (fun i => (hxm (g i)).2.2.2)
          (fun i => (hx'm (g i)).2.2.1) (fun i => (hx'm (g i)).2.2.2)
          (fun i j hne => hsep1 (g i) (g j) (fun h => hne (hg_inj h)))
          (fun i j hne => hsep2 (g i) (g j) (fun h => hne (hg_inj h)))
          (fun i => hadj₀ (g i))
      · have hB : k2 ≤ setB.card := by omega
        let l := setB.toList
        have hlen : k2 ≤ l.length := by simpa [l] using hB
        have hnd : l.Nodup := Finset.nodup_toList setB
        let g : Fin k2 → Fin k1 := fun i => s (l[i.1]'(lt_of_lt_of_le i.2 hlen))
        have hg_inj : Function.Injective g := fun i j hij =>
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hs_inj hij))
        have hg_B : ∀ i, xStar < x (g i) + r + 5 := fun i => by
          have hmem : l[i.1]'(lt_of_lt_of_le i.2 hlen) ∈ setB := Finset.mem_toList.mp (List.getElem_mem _)
          exact (Finset.mem_filter.mp hmem).2
        have hg_in : ∀ i, x (g i) - 1 ≤ xStar ∧ xStar ≤ x' (g i) + 1 := fun i =>
          hs_in (l[i.1]'(lt_of_lt_of_le i.2 hlen))
        exact crossGrid_minor_of_band_jumps hr (le_refl k2) (xStar := xStar + 2) E₀
          (x ∘ g) (y ∘ g) (x' ∘ g) (y' ∘ g)
          (fun i => (hxm (g i)).1)
          (fun i => by have := (hg_in i).1; dsimp only [Function.comp]; omega)
          (fun i => by have := hg_B i; have := hspan (g i); dsimp only [Function.comp]; omega)
          (fun i => (hx'm (g i)).2.1)
          (fun i => (hxm (g i)).2.2.1) (fun i => (hxm (g i)).2.2.2)
          (fun i => (hx'm (g i)).2.2.1) (fun i => (hx'm (g i)).2.2.2)
          (fun i j hne => hsep1 (g i) (g j) (fun h => hne (hg_inj h)))
          (fun i j hne => hsep2 (g i) (g j) (fun h => hne (hg_inj h)))
          (fun i => hadj₀ (g i))
  -- Split the `k` matching edges into vertically spanning vs horizontally spanning.
  classical
  let setV : Finset (Fin k) := Finset.univ.filter (fun m => 2 * r + 9 ≤ natDist (p m).1 (q m).1)
  let setH : Finset (Fin k) := Finset.univ.filter (fun m => 2 * r + 9 ≤ natDist (p m).2 (q m).2)
  have hcover : setV ∪ setH = Finset.univ := by
    ext m
    simp only [setV, setH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hsp := hsep_pq m m
    change 2 * r + 9 ≤ max (natDist (p m).1 (q m).1) (natDist (p m).2 (q m).2) at hsp
    exact le_max_iff.mp hsp
  have hcard_ge : 2 * k1 ≤ setV.card + setH.card := by
    have h1 := Finset.card_union_le setV setH
    rw [hcover, Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- Common separation helper for oriented pairs `(u m, v m) ∈ {(p m, q m), (q m, p m)}`.
  have hsep_any : ∀ {m₁ m₂ : Fin k} (a b : ℕ × ℕ), m₁ ≠ m₂ →
      (a = p m₁ ∨ a = q m₁) → (b = p m₂ ∨ b = q m₂) →
      3 ≤ max (natDist a.1 b.1) (natDist a.2 b.2) := by
    intro m₁ m₂ a b hne ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have := hsep_pp m₁ m₂ hne; dsimp only [ktw18Spacing] at this; omega
    · have := hsep_pq m₁ m₂; dsimp only [ktw18Spacing] at this; omega
    · have := hsep_pq m₂ m₁; dsimp only [ktw18Spacing, natDist] at this ⊢; omega
    · have := hsep_qq m₁ m₂ hne; dsimp only [ktw18Spacing] at this; omega
  by_cases hV : k1 ≤ setV.card
  · let l := setV.toList
    have hlen : k1 ≤ l.length := by simpa [l] using hV
    have hnd : l.Nodup := Finset.nodup_toList setV
    let idx : Fin k1 → Fin k := fun i => l[i.1]'(lt_of_lt_of_le i.2 hlen)
    have hidx_inj : Function.Injective idx := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    -- Orient each vertically spanning jump so `top.1 < bot.1`.
    let top : Fin k1 → ℕ × ℕ := fun i => if (p (idx i)).1 ≤ (q (idx i)).1 then p (idx i) else q (idx i)
    let bot : Fin k1 → ℕ × ℕ := fun i => if (p (idx i)).1 ≤ (q (idx i)).1 then q (idx i) else p (idx i)
    have htop_mem : ∀ i, top i = p (idx i) ∨ top i = q (idx i) := fun i => by
      dsimp only [top]; split_ifs <;> simp
    have hbot_mem : ∀ i, bot i = p (idx i) ∨ bot i = q (idx i) := fun i => by
      dsimp only [bot]; split_ifs <;> simp
    exact hVert E (fun i => (top i).1) (fun i => (top i).2) (fun i => (bot i).1) (fun i => (bot i).2)
      (fun i => by rcases htop_mem i with h | h <;> rw [h]; exact hp_margin _; exact hq_margin _)
      (fun i => by rcases hbot_mem i with h | h <;> rw [h]; exact hp_margin _; exact hq_margin _)
      (fun i => by
        have hmem := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem (lt_of_lt_of_le i.2 hlen)))).2
        dsimp only [top, bot, idx, natDist] at hmem ⊢
        split_ifs <;> omega)
      (fun i j hne => hsep_any _ _ (fun h => hne (hidx_inj h)) (htop_mem i) (htop_mem j))
      (fun i j hne => hsep_any _ _ (fun h => hne (hidx_inj h)) (hbot_mem i) (hbot_mem j))
      (fun i => by
        dsimp only [top, bot]; split_ifs
        · exact hadj (idx i)
        · exact (hadj (idx i)).symm)
  · have hH : k1 ≤ setH.card := by omega
    let l := setH.toList
    have hlen : k1 ≤ l.length := by simpa [l] using hH
    have hnd : l.Nodup := Finset.nodup_toList setH
    let idx : Fin k1 → Fin k := fun i => l[i.1]'(lt_of_lt_of_le i.2 hlen)
    have hidx_inj : Function.Injective idx := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    let top : Fin k1 → ℕ × ℕ := fun i => if (p (idx i)).2 ≤ (q (idx i)).2 then p (idx i) else q (idx i)
    let bot : Fin k1 → ℕ × ℕ := fun i => if (p (idx i)).2 ≤ (q (idx i)).2 then q (idx i) else p (idx i)
    have htop_mem : ∀ i, top i = p (idx i) ∨ top i = q (idx i) := fun i => by
      dsimp only [top]; split_ifs <;> simp
    have hbot_mem : ∀ i, bot i = p (idx i) ∨ bot i = q (idx i) := fun i => by
      dsimp only [bot]; split_ifs <;> simp
    exact hVert E.transpose
      (fun i => (top i).2) (fun i => (top i).1) (fun i => (bot i).2) (fun i => (bot i).1)
      (fun i => by
        rcases htop_mem i with h | h <;> rw [h]
        · have := hp_margin (idx i); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
        · have := hq_margin (idx i); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
      (fun i => by
        rcases hbot_mem i with h | h <;> rw [h]
        · have := hp_margin (idx i); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
        · have := hq_margin (idx i); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩)
      (fun i => by
        have hmem := (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem (lt_of_lt_of_le i.2 hlen)))).2
        dsimp only [top, bot, idx, natDist] at hmem ⊢
        split_ifs <;> omega)
      (fun i j hne => by
        have h := hsep_any _ _ (fun h => hne (hidx_inj h)) (htop_mem i) (htop_mem j)
        rw [max_comm]; exact h)
      (fun i j hne => by
        have h := hsep_any _ _ (fun h => hne (hidx_inj h)) (hbot_mem i) (hbot_mem j)
        rw [max_comm]; exact h)
      (fun i => by
        dsimp only [GridEmbedding.transpose, top, bot]; split_ifs
        · exact hadj (idx i)
        · exact (hadj (idx i)).symm)

/-- **`[KTW18, Lemma 4.3]`** (grid supergraph form): any supergraph `G` of `grid R C` (with
`G.n = R * C`) containing `k ≥ ktw18MatchingBound t` matching edges whose endpoints lie at margin
`≥ ktw18Margin t` from the grid boundary and at pairwise `L_∞` distance `≥ ktw18Spacing t`
contains `K_t` as a minor. -/
theorem ktw18_lemma_4_3 {t R C k : ℕ} (ht : 2 ≤ t)
    (hk : ktw18MatchingBound t ≤ k)
    {G : Graph} (hn : G.n = R * C)
    (hsub : ∀ u v, (grid R C).adj.Adj u v → G.adj.Adj u v)
    (p q : Fin k → ℕ × ℕ)
    (hp_margin : ∀ m, ktw18Margin t ≤ (p m).1 ∧ (p m).1 + ktw18Margin t < R ∧
                      ktw18Margin t ≤ (p m).2 ∧ (p m).2 + ktw18Margin t < C)
    (hq_margin : ∀ m, ktw18Margin t ≤ (q m).1 ∧ (q m).1 + ktw18Margin t < R ∧
                      ktw18Margin t ≤ (q m).2 ∧ (q m).2 + ktw18Margin t < C)
    (hsep_pq : ∀ m₁ m₂,
      ktw18Spacing t ≤ max (natDist (p m₁).1 (q m₂).1) (natDist (p m₁).2 (q m₂).2))
    (hsep_pp : ∀ m₁ m₂, m₁ ≠ m₂ →
      ktw18Spacing t ≤ max (natDist (p m₁).1 (p m₂).1) (natDist (p m₁).2 (p m₂).2))
    (hsep_qq : ∀ m₁ m₂, m₁ ≠ m₂ →
      ktw18Spacing t ≤ max (natDist (q m₁).1 (q m₂).1) (natDist (q m₁).2 (q m₂).2))
    (hadj : ∀ m, G.adj.Adj (gridVertex C (p m).1 (p m).2) (gridVertex C (q m).1 (q m).2)) :
    (completeGraph t).HasMinor G :=
  ktw18_lemma_4_3_embed ht hk (GridEmbedding.ofGrid hn hsub) p q
    hp_margin hq_margin hsep_pq hsep_pp hsep_qq hadj

end MinorDecomp
