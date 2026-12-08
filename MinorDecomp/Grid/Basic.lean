module

public import MinorDecomp.Statement.Graph
import MinorDecomp.Wram.FastArithHook

/-!
# Rectangular grids and grid paths

This file defines the `r × c` rectangular grid `grid r c` as a `Graph`
(`MinorDecomp/Statement/Graph.lean`), with the vertex of row `i` and column `j` numbered
`gridVertex c i j = i * c + j`, and proves that it is simple (`grid_isSimple`).

It also provides row and column segments (`rowSeg`, `colSeg`), grid paths (`IsGridPath`),
connectivity helpers for `Graph.IsConnectedSet`, and a helper `exists_minorModel_of_branches`
that builds a `MinorModel` from a family of branch lists.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Grid vertices and definition -/

/-- The vertex index of row `i` and column `j` in a grid with `c` columns. -/
def gridVertex (c i j : ℕ) : ℕ :=
  i * c + j

lemma gridVertex_lt {r c i j : ℕ} (hi : i < r) (hj : j < c) : gridVertex c i j < r * c := by
  unfold gridVertex
  calc
    i * c + j < i * c + c := Nat.add_lt_add_left hj (i * c)
    _ = (i + 1) * c := by rw [Nat.succ_mul]
    _ ≤ r * c := Nat.mul_le_mul_right c hi

lemma gridVertex_inj {c i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < c) (hj₂ : j₂ < c)
    (h : gridVertex c i₁ j₁ = gridVertex c i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold gridVertex at h
  have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le j₁) hj₁
  have hdiv : (c * i₁ + j₁) / c = (c * i₂ + j₂) / c := by
    rw [Nat.mul_comm c i₁, Nat.mul_comm c i₂, h]
  have hmod : (c * i₁ + j₁) % c = (c * i₂ + j₂) % c := by
    rw [Nat.mul_comm c i₁, Nat.mul_comm c i₂, h]
  rw [Nat.mul_add_div hc, Nat.mul_add_div hc, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  exact ⟨hdiv, hmod⟩

/-- The `r × c` rectangular grid: vertices `i * c + j` for `i < r`, `j < c`, with horizontal edges
between `(i, j)` and `(i, j + 1)` and vertical edges between `(i, j)` and `(i + 1, j)`. -/
def grid (r c : ℕ) : Graph where
  n := r * c
  edges :=
    (List.range r).flatMap (fun i =>
      (List.range (c - 1)).map (fun j => (gridVertex c i j, gridVertex c i (j + 1)))) ++
    (List.range (r - 1)).flatMap (fun i =>
      (List.range c).map (fun j => (gridVertex c i j, gridVertex c (i + 1) j)))

lemma mem_grid_edges_iff {r c : ℕ} {e : ℕ × ℕ} :
    e ∈ (grid r c).edges ↔
      (∃ i < r, ∃ j, j + 1 < c ∧ e = (gridVertex c i j, gridVertex c i (j + 1))) ∨
      (∃ i, i + 1 < r ∧ ∃ j < c, e = (gridVertex c i j, gridVertex c (i + 1) j)) := by
  simp only [grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl ⟨i, hi, j, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, j, hj, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl ⟨i, hi, j, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, j, hj, rfl⟩

lemma grid_isValid (r c : ℕ) : (grid r c).IsValid := by
  intro e he
  rw [mem_grid_edges_iff] at he
  rcases he with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact ⟨gridVertex_lt hi (by omega), gridVertex_lt hi hj⟩
  · exact ⟨gridVertex_lt (by omega) hj, gridVertex_lt hi hj⟩

private lemma sym2_eq_of_lt {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : s(a, b) = s(a', b')) : a = a' ∧ b = b' := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

/-- The `r × c` rectangular grid is simple. -/
theorem grid_isSimple (r c : ℕ) : (grid r c).IsSimple := by
  refine ⟨grid_isValid r c, ?_, ?_⟩
  · intro e he
    rw [mem_grid_edges_iff] at he
    rcases he with ⟨i, _, j, _, rfl⟩ | ⟨i, _, j, hj, rfl⟩
    · unfold gridVertex; omega
    · unfold gridVertex
      have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
      have : i * c + j < (i + 1) * c + j := by rw [Nat.succ_mul]; omega
      omega
  · -- Show `(edges.map fun e => s(e.1, e.2)).Nodup` by proving `edges.Nodup` and injectivity of
    -- `fun e => s(e.1, e.2)` on `edges` (since every edge satisfies `e.1 < e.2`).
    have hlt : ∀ e ∈ (grid r c).edges, e.1 < e.2 := by
      intro e he
      rw [mem_grid_edges_iff] at he
      rcases he with ⟨i, _, j, _, rfl⟩ | ⟨i, _, j, hj, rfl⟩
      · unfold gridVertex; omega
      · unfold gridVertex
        have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
        rw [Nat.succ_mul]; omega
    have hnodup_edges : (grid r c).edges.Nodup := by
      unfold grid
      dsimp only
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ => ?_, ?_⟩
        · exact (List.nodup_range).map (fun j₁ j₂ h => by
            have := congrArg Prod.fst h
            unfold gridVertex at this; omega)
        · exact List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne => by
            intro e he₁ he₂
            simp only [List.mem_map, List.mem_range] at he₁ he₂
            rcases he₁ with ⟨j₁, hj₁, rfl⟩
            rcases he₂ with ⟨j₂, hj₂, heq⟩
            have hfst := congrArg Prod.fst heq
            have ⟨hi, _⟩ := gridVertex_inj (by omega) (by omega) hfst.symm
            exact hne hi) List.nodup_range
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ => ?_, ?_⟩
        · exact (List.nodup_range).map (fun j₁ j₂ h => by
            have := congrArg Prod.fst h
            unfold gridVertex at this; omega)
        · exact List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne => by
            intro e he₁ he₂
            simp only [List.mem_map, List.mem_range] at he₁ he₂
            rcases he₁ with ⟨j₁, hj₁, rfl⟩
            rcases he₂ with ⟨j₂, hj₂, heq⟩
            have hfst := congrArg Prod.fst heq
            have ⟨hi, _⟩ := gridVertex_inj hj₁ hj₂ hfst.symm
            exact hne hi) List.nodup_range
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he₁ he₂
        rcases he₁ with ⟨i₁, _, j₁, hj₁, rfl⟩
        rcases he₂ with ⟨i₂, _, j₂, hj₂, heq⟩
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        unfold gridVertex at hfst hsnd
        rw [Nat.succ_mul] at hsnd
        omega
    exact List.nodup_map_iff_inj_on hnodup_edges |>.mpr (fun e₁ he₁ e₂ he₂ hs => by
      have ⟨h1, h2⟩ := sym2_eq_of_lt (hlt e₁ he₁) (hlt e₂ he₂) hs
      exact Prod.ext h1 h2)

/-! ## Adjacency in the grid -/

lemma grid_adj_horiz {r c i j : ℕ} (hi : i < r) (hj : j + 1 < c) :
    (grid r c).adj.Adj (gridVertex c i j) (gridVertex c i (j + 1)) := by
  refine ⟨by unfold gridVertex; omega, (gridVertex c i j, gridVertex c i (j + 1)), ?_,
    Or.inl ⟨rfl, rfl⟩⟩
  rw [mem_grid_edges_iff]
  exact Or.inl ⟨i, hi, j, hj, rfl⟩

lemma grid_adj_vert {r c i j : ℕ} (hi : i + 1 < r) (hj : j < c) :
    (grid r c).adj.Adj (gridVertex c i j) (gridVertex c (i + 1) j) := by
  refine ⟨?_, (gridVertex c i j, gridVertex c (i + 1) j), ?_, Or.inl ⟨rfl, rfl⟩⟩
  · unfold gridVertex
    have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
    rw [Nat.succ_mul]; omega
  · rw [mem_grid_edges_iff]
    exact Or.inr ⟨i, hi, j, hj, rfl⟩

lemma grid_adj_iff {r c i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ < r) (hj₁ : j₁ < c)
    (hi₂ : i₂ < r) (hj₂ : j₂ < c) :
    (grid r c).adj.Adj (gridVertex c i₁ j₁) (gridVertex c i₂ j₂) ↔
      (i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)) ∨
      (j₁ = j₂ ∧ (i₁ + 1 = i₂ ∨ i₂ + 1 = i₁)) := by
  constructor
  · rintro ⟨_, e, he, hjoins⟩
    rw [mem_grid_edges_iff] at he
    rcases he with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ⟨ha, hb⟩ := gridVertex_inj (by omega) hj₁ h1
        have ⟨hc, hd⟩ := gridVertex_inj hj hj₂ h2
        exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      · have ⟨ha, hb⟩ := gridVertex_inj (by omega) hj₂ h1
        have ⟨hc, hd⟩ := gridVertex_inj hj hj₁ h2
        exact Or.inl ⟨by omega, Or.inr (by omega)⟩
    · rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ⟨ha, hb⟩ := gridVertex_inj hj hj₁ h1
        have ⟨hc, hd⟩ := gridVertex_inj hj hj₂ h2
        exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · have ⟨ha, hb⟩ := gridVertex_inj hj hj₂ h1
        have ⟨hc, hd⟩ := gridVertex_inj hj hj₁ h2
        exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact grid_adj_horiz hi₁ hj₂
    · exact (grid_adj_horiz hi₁ hj₁).symm
    · exact grid_adj_vert hi₂ hj₁
    · exact (grid_adj_vert hi₁ hj₁).symm

/-! ## Connectivity helpers -/

/-- A nonempty list of vertices where consecutive entries are adjacent in `G` induces a connected
vertex set in `G`. -/
lemma isConnectedSet_of_chain {G : Graph} {L : List ℕ} (hne : L ≠ [])
    (hchain : ∀ (i : ℕ) (h : i + 1 < L.length), G.adj.Adj L[i] L[i + 1]) :
    G.IsConnectedSet {v | v ∈ L} := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hreach_from_zero : ∀ (k : ℕ) (hk : k < L.length),
      (G.adj.induce {v | v ∈ L}).Reachable
        ⟨L[0], List.getElem_mem hlen⟩ ⟨L[k], List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < L.length := Nat.lt_of_succ_lt hk
      exact (ih hk').trans (SimpleGraph.Adj.reachable (hchain k hk))
  refine { preconnected := ?_, nonempty := ⟨⟨L[0], List.getElem_mem hlen⟩⟩ }
  intro ⟨u, hu⟩ ⟨v, hv⟩
  change u ∈ L at hu
  change v ∈ L at hv
  rw [List.mem_iff_getElem] at hu hv
  rcases hu with ⟨i, hi, rfl⟩
  rcases hv with ⟨j, hj, rfl⟩
  exact (hreach_from_zero i hi).symm.trans (hreach_from_zero j hj)

private lemma reachable_induce_mono {G : SimpleGraph ℕ} {S T : Set ℕ} (hST : S ⊆ T)
    {u v : S} (h : (G.induce S).Reachable u v) :
    (G.induce T).Reachable ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u' v' _ hadj _ ih =>
    have hadj' : (G.induce T).Adj ⟨u'.1, hST u'.2⟩ ⟨v'.1, hST v'.2⟩ := hadj
    exact hadj'.reachable.trans ih

/-- The union of two connected sets joined by an edge is connected. -/
lemma isConnectedSet_union_of_adj {G : Graph} {S T : Set ℕ}
    (hS : G.IsConnectedSet S) (hT : G.IsConnectedSet T)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ T) (hadj : G.adj.Adj a b) :
    G.IsConnectedSet (S ∪ T) := by
  have hbridge : (G.adj.induce (S ∪ T)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ :=
    SimpleGraph.Adj.reachable hadj
  have hS_to_a : ∀ (u : ℕ) (hu : u ∈ S),
      (G.adj.induce (S ∪ T)).Reachable ⟨u, Or.inl hu⟩ ⟨a, Or.inl ha⟩ :=
    fun u hu => reachable_induce_mono Set.subset_union_left (hS.preconnected ⟨u, hu⟩ ⟨a, ha⟩)
  have hT_to_b : ∀ (v : ℕ) (hv : v ∈ T),
      (G.adj.induce (S ∪ T)).Reachable ⟨v, Or.inr hv⟩ ⟨b, Or.inr hb⟩ :=
    fun v hv => reachable_induce_mono Set.subset_union_right (hT.preconnected ⟨v, hv⟩ ⟨b, hb⟩)
  refine { preconnected := ?_, nonempty := ⟨⟨a, Or.inl ha⟩⟩ }
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hS_to_a u hu).trans (hS_to_a v hv).symm
  · exact (hS_to_a u hu).trans (hbridge.trans (hT_to_b v hv).symm)
  · exact (hT_to_b u hu).trans (hbridge.symm.trans (hS_to_a v hv).symm)
  · exact (hT_to_b u hu).trans (hT_to_b v hv).symm

/-- Attaching a list of connected sets, each joined by an edge to a connected base set `S`,
yields a connected set. -/
lemma isConnectedSet_union_list {G : Graph} {S : Set ℕ} (hS : G.IsConnectedSet S)
    (Ts : List (Set ℕ))
    (hTs : ∀ T ∈ Ts, G.IsConnectedSet T ∧ ∃ a ∈ S, ∃ b ∈ T, G.adj.Adj a b) :
    G.IsConnectedSet (S ∪ ⋃ T ∈ Ts, T) := by
  induction Ts with
  | nil =>
    simpa using hS
  | cons T Ts ih =>
    have hT := hTs T List.mem_cons_self
    have hrest := ih (fun T' hT' => hTs T' (List.mem_cons_of_mem T hT'))
    rcases hT with ⟨hTconn, a, ha, b, hb, hadj⟩
    have hEq : S ∪ ⋃ T' ∈ T :: Ts, T' = (S ∪ ⋃ T' ∈ Ts, T') ∪ T := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro (hx | ⟨T', rfl | hmem, hx⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr ⟨T', hmem, hx⟩)
      · rintro ((hx | ⟨T', hmem, hx⟩) | hx)
        · exact Or.inl hx
        · exact Or.inr ⟨T', Or.inr hmem, hx⟩
        · exact Or.inr ⟨T, Or.inl rfl, hx⟩
    rw [hEq]
    exact isConnectedSet_union_of_adj hrest hTconn (Or.inl ha) hb hadj

/-! ## Row segments, column segments, and grid paths -/

/-- The horizontal segment of vertices `(i, lo), …, (i, hi)` in row `i`. -/
def rowSeg (c i lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (fun d => gridVertex c i (lo + d))

lemma mem_rowSeg_iff {c i lo hi v : ℕ} (h : lo ≤ hi) :
    v ∈ rowSeg c i lo hi ↔ ∃ j, lo ≤ j ∧ j ≤ hi ∧ v = gridVertex c i j := by
  simp only [rowSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lo + d, by omega, by omega, rfl⟩
  · rintro ⟨j, hlo, hhi, rfl⟩
    exact ⟨j - lo, by omega, by congr 1; omega⟩

lemma isConnectedSet_rowSeg {r c i lo hi : ℕ} (hi_r : i < r) (hlo : lo ≤ hi) (hhi : hi < c) :
    (grid r c).IsConnectedSet {v | v ∈ rowSeg c i lo hi} := by
  apply isConnectedSet_of_chain
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [rowSeg] at hlen
    omega
  · intro k hk
    simp only [rowSeg, List.length_map, List.length_range] at hk
    simp only [rowSeg, List.getElem_map, List.getElem_range]
    have hstep : lo + (k + 1) = (lo + k) + 1 := by omega
    rw [hstep]
    exact grid_adj_horiz hi_r (by omega)

/-- The vertical segment of vertices `(lo, j), …, (hi, j)` in column `j`. -/
def colSeg (c j lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map (fun d => gridVertex c (lo + d) j)

lemma mem_colSeg_iff {c j lo hi v : ℕ} (h : lo ≤ hi) :
    v ∈ colSeg c j lo hi ↔ ∃ i, lo ≤ i ∧ i ≤ hi ∧ v = gridVertex c i j := by
  simp only [colSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lo + d, by omega, by omega, rfl⟩
  · rintro ⟨i, hlo, hhi, rfl⟩
    exact ⟨i - lo, by omega, by congr 1; omega⟩

lemma isConnectedSet_colSeg {r c j lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < r) (hj : j < c) :
    (grid r c).IsConnectedSet {v | v ∈ colSeg c j lo hi} := by
  apply isConnectedSet_of_chain
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [colSeg] at hlen
    omega
  · intro k hk
    simp only [colSeg, List.length_map, List.length_range] at hk
    simp only [colSeg, List.getElem_map, List.getElem_range]
    have hstep : lo + (k + 1) = (lo + k) + 1 := by omega
    rw [hstep]
    exact grid_adj_vert (by omega) hj

/-- A simple path in `grid r c`, given as a nonempty duplicate-free list of coordinates `(i, j)`
with consecutive coordinates adjacent in `grid r c`. -/
def IsGridPath (r c : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ p ∈ L, p.1 < r ∧ p.2 < c) ∧
    ∀ (i : ℕ) (h : i + 1 < L.length),
      (grid r c).adj.Adj (gridVertex c L[i].1 L[i].2) (gridVertex c L[i + 1].1 L[i + 1].2)

lemma IsGridPath.middle {r c : ℕ} {a b : ℕ × ℕ} {L : List (ℕ × ℕ)}
    (hP : IsGridPath r c (a :: L ++ [b])) (hne : L ≠ []) :
    IsGridPath r c L ∧
      (grid r c).adj.Adj (gridVertex c a.1 a.2)
        (gridVertex c (L.head hne).1 (L.head hne).2) ∧
      (grid r c).adj.Adj (gridVertex c (L.getLast hne).1 (L.getLast hne).2)
        (gridVertex c b.1 b.2) := by
  rcases hP with ⟨_, hnodup, hbounds, hchain⟩
  have hnodup_L : L.Nodup := by
    rw [List.cons_append, List.nodup_cons] at hnodup
    exact (List.nodup_append.mp hnodup.2).1
  have hbounds_L : ∀ p ∈ L, p.1 < r ∧ p.2 < c := fun p hp =>
    hbounds p (by simp [hp])
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hchain_L : ∀ (i : ℕ) (h : i + 1 < L.length),
      (grid r c).adj.Adj (gridVertex c L[i].1 L[i].2) (gridVertex c L[i + 1].1 L[i + 1].2) := by
    intro i hi
    have hidx : (i + 1) + 1 < (a :: L ++ [b]).length := by simp; omega
    have hadj := hchain (i + 1) hidx
    have h1 : (a :: L ++ [b])[i + 1]'(by omega) = L[i] := by
      simp only [List.cons_append, List.getElem_cons_succ]
      exact List.getElem_append_left (by omega)
    have h2 : (a :: L ++ [b])[i + 1 + 1]'hidx = L[i + 1] := by
      simp only [List.cons_append, List.getElem_cons_succ]
      exact List.getElem_append_left hi
    rwa [h1, h2] at hadj
  have hhead : (grid r c).adj.Adj (gridVertex c a.1 a.2)
      (gridVertex c (L.head hne).1 (L.head hne).2) := by
    have hidx : 0 + 1 < (a :: L ++ [b]).length := by simp
    have hadj := hchain 0 hidx
    have h0 : (a :: L ++ [b])[0]'(by omega) = a := rfl
    have h1 : (a :: L ++ [b])[1]'hidx = L.head hne := by
      simp [List.getElem_append_left hlen, List.head_eq_getElem_zero]
    rwa [h0, h1] at hadj
  have hlast : (grid r c).adj.Adj (gridVertex c (L.getLast hne).1 (L.getLast hne).2)
      (gridVertex c b.1 b.2) := by
    have hidx : L.length + 1 < (a :: L ++ [b]).length := by simp
    have hadj := hchain L.length hidx
    have h1 : (a :: L ++ [b])[L.length]'(by omega) = L.getLast hne := by
      have hpos : L.length ≠ 0 := by omega
      simp [List.getElem_cons, hpos, List.getElem_append_left (by omega : L.length - 1 < L.length),
        List.getLast_eq_getElem]
    have h2 : (a :: L ++ [b])[L.length + 1]'hidx = b := by
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    rwa [h1, h2] at hadj
  exact ⟨⟨hne, hnodup_L, hbounds_L, hchain_L⟩, hhead, hlast⟩

/-! ## Building a minor model from branch lists -/

/-- Build a `MinorModel` of `H` in `G` from a family of branch lists `B : Fin H.n → List ℕ`. -/
lemma exists_minorModel_of_branches {H G : Graph} (hH : H.IsValid)
    (B : Fin H.n → List ℕ)
    (hbound : ∀ x : Fin H.n, ∀ v ∈ B x, v < G.n)
    (hconn : ∀ x : Fin H.n, G.IsConnectedSet {v | v ∈ B x})
    (hdisj : ∀ x y : Fin H.n, x ≠ y → Disjoint {v | v ∈ B x} {v | v ∈ B y})
    (hedge : ∀ j : Fin H.m,
      let e := H.edge j
      ∃ h1 : e.1 < H.n, ∃ h2 : e.2 < H.n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, G.adj.Adj a b) :
    ∃ M : MinorModel, M.IsModel H G ∧ ∀ x : Fin H.n, M.branchSet x.1 = {v | v ∈ B x} := by
  have hchoose : ∀ j : Fin H.m, ∃ k : Fin G.m,
      ∃ a ∈ B ⟨(H.edge j).1, (hH (H.edge j) (List.getElem_mem j.2)).1⟩,
      ∃ b ∈ B ⟨(H.edge j).2, (hH (H.edge j) (List.getElem_mem j.2)).2⟩,
        Joins (G.edge k) a b := by
    intro j
    rcases hedge j with ⟨h1, h2, a, ha, b, hb, _, e', he', hjoins⟩
    rw [List.mem_iff_getElem] at he'
    rcases he' with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, a, ha, b, hb, hjoins⟩
  choose f hf using hchoose
  refine ⟨⟨List.ofFn B, List.ofFn (fun j => (f j).1)⟩, ?_, ?_⟩
  · have hbranch : ∀ x : Fin H.n,
        (MinorModel.mk (List.ofFn B) (List.ofFn (fun j => (f j).1))).branchSet x.1 =
          {v | v ∈ B x} := by
      intro x
      ext v
      simp [MinorModel.branchSet, List.getD_eq_getElem?_getD, x.2]
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      rw [hbranch ⟨x, hx⟩] at hv
      exact hbound ⟨x, hx⟩ v hv
    · intro x hx
      rw [hbranch ⟨x, hx⟩]
      exact hconn ⟨x, hx⟩
    · intro x hx y hy hne
      rw [hbranch ⟨x, hx⟩, hbranch ⟨y, hy⟩]
      exact hdisj ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (congrArg Fin.val h))
    · intro j
      have hget : (List.ofFn (fun j => (f j).1)).getD j.1 0 = (f j).1 := by
        simp [List.getD_eq_getElem?_getD, j.2]
      refine ⟨by rw [hget]; exact (f j).2, ?_⟩
      rcases hf j with ⟨a, ha, b, hb, hjoins⟩
      have h1 := (hH (H.edge j) (List.getElem_mem j.2)).1
      have h2 := (hH (H.edge j) (List.getElem_mem j.2)).2
      refine ⟨a, by rw [hbranch ⟨(H.edge j).1, h1⟩]; exact ha,
        b, by rw [hbranch ⟨(H.edge j).2, h2⟩]; exact hb, ?_⟩
      have hedge_eq : G.edge ⟨(List.ofFn fun j => (f j).1).getD j.1 0, by rw [hget]; exact (f j).2⟩ =
          G.edge (f j) := by
        congr 1
        exact Fin.ext hget
      rw [hedge_eq]
      exact hjoins
  · intro x
    ext v
    simp [MinorModel.branchSet, List.getD_eq_getElem?_getD, x.2]

end MinorDecomp
