module

public import MinorDecomp.Planar.Grill
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Section 3 of Leaf and Seymour (2015): `Z`-proper linkages

This file formalizes Section 3 of A. Leaf and P. Seymour, *Tree-width and planar minors*,
J. Combin. Theory Ser. B **111** (2015), 38–53, in the paper's logical order (`3.2`, `3.1`,
`3.3`, `3.4`, `3.5`):

- `ls15_3_2` (`3.2`): Given a valid graph `G` with an edge-essential `(A, B)`-linkage `𝒫` of
  size `m = |A| = |B|`, there is a maximal chain of order-`m` `(A, B)`-separations whose
  boundaries `L t ∩ R t` cover every vertex of `⋃ 𝒫`.
- `ls15_3_1` (`3.1`): In a graph excluding `grid g g` and `K_{h,h}`, given an `(A, B)`-linkage
  of size `m₁ = m₀ + n₀ (k - 1)` and `N₀ = 2 (n₀ - 1) m₁ + 1` pairwise vertex-disjoint connected
  sets `Q_j` disjoint from `A ∪ B`, some `Q_j` can be deleted while preserving an `(A, B)`-linkage
  of size `k`.
- `ls15_3_3` (`3.3`): Single-step multi-pair `Z`-proper path extraction.
- `ls15_3_4` (`3.4`): Inductive multi-pair `Z`-proper linkage extraction with explicit coefficients
  `ls15Coeff g h m i` satisfying `∑ i, ls15Coeff g h m i ≤ (2 * n₀ * (m₀ + n₀))^m`.
- `ls15_3_5` (`3.5`): Extraction of `m + 1` pairwise vertex-disjoint `Z`-proper paths joining
  prescribed subsets of a linked set `Z`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Parameters and recurrence for Section 3 -/

/-- Grill row threshold `m₀ = (2g + 1)(2h - 5) + 2` from `[LeafSeymour15, 2.1]`. -/
def ls15M0 (g h : ℕ) : ℕ := (2 * g + 1) * (2 * h - 5) + 2

/-- Grill column threshold `n₀ = h(2g + h - 2)` from `[LeafSeymour15, 2.1]`. -/
def ls15N0 (g h : ℕ) : ℕ := h * (2 * g + h - 2)

/-- Explicit linkage-size recurrence `c(m, i)` for `m + 1` pairs in `[LeafSeymour15, 3.4–3.5]`. -/
def ls15Coeff (g h : ℕ) : (m : ℕ) → Fin (m + 1) → ℕ
  | 0, _ => 1
  | m + 1, i =>
    if hi : i.1 < m + 1 then
      ls15M0 g h + ls15N0 g h * (ls15Coeff g h m ⟨i.1, hi⟩ - 1)
    else
      1 + ∑ j : Fin (m + 1),
        2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (ls15Coeff g h m j - 1))

/-- Delete all edges incident to a vertex set `W` (preserving `G.n`). -/
def deleteVertsGraph (G : Graph) (W : Finset ℕ) : Graph where
  n := G.n
  edges := G.edges.filter fun e => !(e.1 ∈ W || e.2 ∈ W)

/-- Restrict `G` to the induced subgraph on `V` (preserving `G.n`; vertices outside `V` are isolated). -/
def induceGraph (G : Graph) (V : Finset ℕ) : Graph where
  n := G.n
  edges := G.edges.filter fun e => e.1 ∈ V && e.2 ∈ V

/-- Delete the undirected edge `{u, v}` from `G` (preserving `G.n`). -/
def deleteEdgeGraph (G : Graph) (u v : ℕ) : Graph where
  n := G.n
  edges := G.edges.filter fun e => !((e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

end

/-! ## Elementary graph operations: edge deletion, vertex deletion, and edge contraction -/

/-- Merge vertex `v` into vertex `u` (leaving `v` isolated and dropping loops). -/
private def mergeVertex (G : Graph) (u v : ℕ) : Graph where
  n := G.n
  edges := (G.edges.map fun e =>
    (if e.1 = v then u else e.1, if e.2 = v then u else e.2)).filter fun e => e.1 != e.2

private lemma hasMinor_of_edges_subset {H G₁ G₂ : Graph}
    (hn : G₁.n = G₂.n) (hsub : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    (hmin : H.HasMinor G₁) : H.HasMinor G₂ := by
  classical
  have hadj : ∀ x y, G₁.adj.Adj x y → G₂.adj.Adj x y := fun x y ⟨hne, e, he, hdir⟩ =>
    ⟨hne, e, hsub e he, hdir⟩
  rcases hmin with ⟨M, hbl, hel, hbd, hconn, hdisj, hedge⟩
  have hmap_e : ∀ j : Fin H.m, ∃ k : ℕ, ∃ hk : k < G₂.m,
      ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
        Joins (G₂.edge ⟨k, hk⟩) a b := by
    intro j
    rcases hedge j with ⟨h1, a, ha, b, hb, hjoins⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem h1))
    exact ⟨k, hk, a, ha, b, hb, by change Joins (G₂.edges[k]'hk) a b; rw [heq]; exact hjoins⟩
  choose ef hef_lt hef_a hef_ha hef_b hef_hb hef_joins using hmap_e
  let M' : MinorModel := { branch := M.branch, edge := List.ofFn ef }
  refine ⟨M', hbl, by simp [M'], fun x hx v hv => hn ▸ hbd x hx v hv, fun x hx => ?_, hdisj, fun j => ?_⟩
  · have hc := hconn x hx
    refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨w⟩ := hc.preconnected a b
    let emb : G₁.adj.induce (M.branchSet x) →g G₂.adj.induce (M.branchSet x) :=
      ⟨id, fun h => hadj _ _ h⟩
    exact ⟨w.map emb⟩
  · have hget : M'.edge.getD j 0 = ef j := by
      simp [M', List.getD_eq_getElem?_getD, j.2]
    refine ⟨by rw [hget]; exact hef_lt j, hef_a j, hef_ha j, hef_b j, hef_hb j, ?_⟩
    have hedge_eq : G₂.edge ⟨M'.edge.getD j 0, by rw [hget]; exact hef_lt j⟩ =
        G₂.edge ⟨ef j, hef_lt j⟩ := congrArg G₂.edge (Fin.ext hget)
    rw [hedge_eq]
    exact hef_joins j

private lemma deleteEdgeGraph_isValid {G : Graph} (hG : G.IsValid) (u v : ℕ) :
    (deleteEdgeGraph G u v).IsValid :=
  fun e he => hG e (List.mem_of_mem_filter he)

private lemma deleteEdgeGraph_adj_iff {G : Graph} {u v x y : ℕ} :
    (deleteEdgeGraph G u v).adj.Adj x y ↔
      G.adj.Adj x y ∧ ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  constructor
  · rintro ⟨hne, e, he, hdir⟩
    have heG : e ∈ G.edges := List.mem_of_mem_filter he
    have hfilt := List.of_mem_filter he
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hfilt
    refine ⟨⟨hne, e, heG, hdir⟩, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfilt.1.elim (fun h => h rfl) (fun h => h rfl)
    · exact hfilt.2.elim (fun h => h rfl) (fun h => h rfl)
    · exact hfilt.2.elim (fun h => h rfl) (fun h => h rfl)
    · exact hfilt.1.elim (fun h => h rfl) (fun h => h rfl)
  · rintro ⟨⟨hne, e, heG, hdir⟩, hnot⟩
    refine ⟨hne, e, List.mem_filter.mpr ⟨heG, ?_⟩, hdir⟩
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    constructor
    · by_contra h; push Not at h
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (Or.inl h)
      · exact hnot (Or.inr ⟨h.2, h.1⟩)
    · by_contra h; push Not at h
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (Or.inr h)
      · exact hnot (Or.inl ⟨h.2, h.1⟩)

private lemma deleteEdgeGraph_edges_lt {G : Graph} {u v : ℕ} (hadj : G.adj.Adj u v) :
    (deleteEdgeGraph G u v).edges.length < G.edges.length := by
  rcases hadj with ⟨_, e, he, hdir⟩
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨e, he, ?_⟩
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma deleteEdgeGraph_hasMinor {H G : Graph} {u v : ℕ}
    (h : H.HasMinor (deleteEdgeGraph G u v)) : H.HasMinor G :=
  hasMinor_of_edges_subset (G₁ := deleteEdgeGraph G u v) rfl (fun _ he => List.mem_of_mem_filter he) h

public section

lemma deleteVertsGraph_isValid {G : Graph} (hG : G.IsValid) (W : Finset ℕ) :
    (deleteVertsGraph G W).IsValid := fun e he => hG e (List.mem_of_mem_filter he)

lemma deleteVertsGraph_adj_iff {G : Graph} {W : Finset ℕ} {x y : ℕ} :
    (deleteVertsGraph G W).adj.Adj x y ↔ G.adj.Adj x y ∧ x ∉ W ∧ y ∉ W := by
  constructor
  · rintro ⟨hne, e, he, hdir⟩
    have heG : e ∈ G.edges := List.mem_of_mem_filter he
    have hfilt := List.of_mem_filter he
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfilt
    refine ⟨⟨hne, e, heG, hdir⟩, ?_, ?_⟩ <;>
      (rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
  · rintro ⟨⟨hne, e, heG, hdir⟩, hx, hy⟩
    refine ⟨hne, e, List.mem_filter.mpr ⟨heG, ?_⟩, hdir⟩
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩

lemma deleteVertsGraph_hasMinor {H G : Graph} {W : Finset ℕ}
    (h : H.HasMinor (deleteVertsGraph G W)) : H.HasMinor G :=
  hasMinor_of_edges_subset (G₁ := deleteVertsGraph G W) rfl (fun _ he => List.mem_of_mem_filter he) h

lemma induceGraph_isValid {G : Graph} (hG : G.IsValid) (V : Finset ℕ) :
    (induceGraph G V).IsValid := fun e he => hG e (List.mem_of_mem_filter he)

lemma induceGraph_adj_iff {G : Graph} {V : Finset ℕ} {x y : ℕ} :
    (induceGraph G V).adj.Adj x y ↔ G.adj.Adj x y ∧ x ∈ V ∧ y ∈ V := by
  constructor
  · rintro ⟨hne, e, he, hdir⟩
    have heG : e ∈ G.edges := List.mem_of_mem_filter he
    have hfilt := List.of_mem_filter he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    refine ⟨⟨hne, e, heG, hdir⟩, ?_, ?_⟩ <;>
      (rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
  · rintro ⟨⟨hne, e, heG, hdir⟩, hx, hy⟩
    refine ⟨hne, e, List.mem_filter.mpr ⟨heG, ?_⟩, hdir⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩

lemma induceGraph_hasMinor {H G : Graph} {V : Finset ℕ}
    (h : H.HasMinor (induceGraph G V)) : H.HasMinor G :=
  hasMinor_of_edges_subset (G₁ := induceGraph G V) rfl (fun _ he => List.mem_of_mem_filter he) h

end

private lemma mergeVertex_isValid {G : Graph} (hG : G.IsValid) {u v : ℕ} (hu : u < G.n) :
    (mergeVertex G u v).IsValid := by
  intro e he
  rcases List.mem_map.mp (List.mem_of_mem_filter he) with ⟨e₀, he₀, rfl⟩
  have h1 : e₀.1 < G.n := (hG e₀ he₀).1
  have h2 : e₀.2 < G.n := (hG e₀ he₀).2
  change (if e₀.1 = v then u else e₀.1) < G.n ∧ (if e₀.2 = v then u else e₀.2) < G.n
  constructor <;> split_ifs <;> omega

private lemma mergeVertex_edges_lt {G : Graph} {u v : ℕ} (hadj : G.adj.Adj u v) :
    (mergeVertex G u v).edges.length < G.edges.length := by
  rcases hadj with ⟨_, e, he, hdir⟩
  unfold mergeVertex
  dsimp only
  have hmap_len : (G.edges.map fun e : ℕ × ℕ =>
      (if e.1 = v then u else e.1, if e.2 = v then u else e.2)).length = G.edges.length :=
    List.length_map _
  rw [← hmap_len]
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨(u, u), List.mem_map.mpr ⟨e, he, ?_⟩, by simp⟩
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma mergeVertex_adj_iff {G : Graph} {u v x y : ℕ} (huv : u ≠ v) :
    (mergeVertex G u v).adj.Adj x y ↔
      x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
      (G.adj.Adj x y ∨ (x = u ∧ G.adj.Adj v y) ∨ (y = u ∧ G.adj.Adj x v)) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun e => (if e.1 = v then u else e.1, if e.2 = v then u else e.2)
  have hpush : ∀ a b : ℕ, G.adj.Adj a b → (f (a, b)).1 ≠ (f (a, b)).2 →
      (mergeVertex G u v).adj.Adj (f (a, b)).1 (f (a, b)).2 := by
    intro a b ⟨_, e₀, he₀, hdir⟩ hne
    refine ⟨hne, f e₀, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e₀, he₀, rfl⟩, ?_⟩, ?_⟩
    · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [f, bne_iff_ne] using hne
      · simpa [f, bne_iff_ne] using hne.symm
    · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  constructor
  · rintro ⟨hne, e, he, hdir⟩
    rcases List.mem_map.mp (List.mem_of_mem_filter he) with ⟨e₀, he₀, rfl⟩
    have hno_v : ∀ z : ℕ, (if z = v then u else z) ≠ v := fun z => by
      split_ifs with hz; exact huv; exact hz
    have hxv : x ≠ v := by rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hno_v _
    have hyv : y ≠ v := by rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> exact hno_v _
    refine ⟨hne, hxv, hyv, ?_⟩
    have hcase : ∀ a b : ℕ, (a, b) ∈ G.edges →
        (if a = v then u else a) = x → (if b = v then u else b) = y →
        G.adj.Adj x y ∨ (x = u ∧ G.adj.Adj v y) ∨ (y = u ∧ G.adj.Adj x v) := by
      intro a b hab ha hb
      by_cases hav : a = v <;> by_cases hbv : b = v
      · simp [hav, hbv] at ha hb; exact absurd (ha.symm.trans hb) hne
      · simp [hav, hbv] at ha hb; subst ha; subst hb; subst hav
        exact Or.inr (Or.inl ⟨rfl, ⟨fun h => hyv h.symm, (a, b), hab, Or.inl ⟨rfl, rfl⟩⟩⟩)
      · simp [hav, hbv] at ha hb; subst ha; subst hb; subst hbv
        exact Or.inr (Or.inr ⟨rfl, ⟨fun h => hxv h, (a, b), hab, Or.inl ⟨rfl, rfl⟩⟩⟩)
      · simp [hav, hbv] at ha hb; subst ha; subst hb
        exact Or.inl ⟨hne, (a, b), hab, Or.inl ⟨rfl, rfl⟩⟩
    rcases hdir with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact hcase e₀.1 e₀.2 he₀ hx hy
    · have hcase2 : ∀ a b : ℕ, (a, b) ∈ G.edges →
          (if a = v then u else a) = y → (if b = v then u else b) = x →
          G.adj.Adj x y ∨ (x = u ∧ G.adj.Adj v y) ∨ (y = u ∧ G.adj.Adj x v) := by
        intro a b hab ha hb
        by_cases hav : a = v <;> by_cases hbv : b = v
        · simp [hav, hbv] at ha hb; exact absurd (hb.symm.trans ha) hne
        · simp [hav, hbv] at ha hb; subst ha; subst hb; subst hav
          exact Or.inr (Or.inr ⟨rfl, ⟨fun h => hxv h, (a, b), hab, Or.inr ⟨rfl, rfl⟩⟩⟩)
        · simp [hav, hbv] at ha hb; subst ha; subst hb; subst hbv
          exact Or.inr (Or.inl ⟨rfl, ⟨fun h => hyv h.symm, (a, b), hab, Or.inr ⟨rfl, rfl⟩⟩⟩)
        · simp [hav, hbv] at ha hb; subst ha; subst hb
          exact Or.inl ⟨hne, (a, b), hab, Or.inr ⟨rfl, rfl⟩⟩
      exact hcase2 e₀.1 e₀.2 he₀ hy hx
  · rintro ⟨hne, hxv, hyv, hcases⟩
    rcases hcases with hadj | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
    · have := hpush x y hadj (by simpa [f, hxv, hyv] using hne)
      simpa [f, hxv, hyv] using this
    · have := hpush v y hadj (by simpa [f, hyv] using hne)
      simpa [f, hyv] using this
    · have := hpush x v hadj (by simpa [f, hxv] using hne)
      simpa [f, hxv] using this

/-- Contracting an edge `(u, v)` of `G` via `mergeVertex G u v` produces a minor of `G` for every
loopless valid graph `H` without isolated vertices. -/
private lemma mergeVertex_hasMinor {H G : Graph} (hH : H.IsValid)
    (hloopless : ∀ e ∈ H.edges, e.1 ≠ e.2) (hG : G.IsValid)
    (hnoiso : ∀ x < H.n, ∃ y, H.adj.Adj x y)
    {u v : ℕ} (hadj_uv : G.adj.Adj u v)
    (hmin : H.HasMinor (mergeVertex G u v)) : H.HasMinor G := by
  classical
  have huv : u ≠ v := hadj_uv.ne
  have hv_lt : v < G.n := (hG.adj_lt hadj_uv).2
  rcases hmin with ⟨M, hbl, hel, hbd, hconn, hdisj, hedge⟩
  have hedge_adj : ∀ j : Fin H.m,
      ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
        (mergeVertex G u v).adj.Adj a b := by
    intro j
    rcases hedge j with ⟨hk, a, ha, b, hb, hjoins⟩
    have he := hH (H.edge j) (List.getElem_mem j.2)
    have hne_end : (H.edge j).1 ≠ (H.edge j).2 := hloopless (H.edge j) (List.getElem_mem j.2)
    have hab : a ≠ b := fun h => Set.disjoint_left.mp (hdisj _ he.1 _ he.2 hne_end) ha (h ▸ hb)
    exact ⟨a, ha, b, hb, hab, (mergeVertex G u v).edge ⟨M.edge.getD j 0, hk⟩, List.getElem_mem hk, hjoins⟩
  -- Since `v` is isolated in `mergeVertex G u v` and every vertex of `H` has a neighbor,
  -- no branch set of `M` contains `v`.
  have hno_v : ∀ x < H.n, v ∉ M.branchSet x := by
    intro x hx hvx
    obtain ⟨y, hxy⟩ := hnoiso x hx
    rcases hxy with ⟨_, e, he, hdir⟩
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
    rcases hedge_adj ⟨j, hj⟩ with ⟨a, ha, b, hb, hab⟩
    have heq' : H.edge ⟨j, hj⟩ = e := heq
    rw [heq'] at ha hb
    have hx_has_adj : ∃ z ∈ M.branchSet x, ∃ w, (mergeVertex G u v).adj.Adj z w := by
      rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h1] at ha; exact ⟨a, ha, b, hab⟩
      · rw [h2] at hb; exact ⟨b, hb, a, hab.symm⟩
    rcases hx_has_adj with ⟨z, hz, w, hzw⟩
    have hzv : z ≠ v := ((mergeVertex_adj_iff huv).mp hzw).2.1
    obtain ⟨p⟩ := (hconn x hx).preconnected ⟨v, hvx⟩ ⟨z, hz⟩
    cases p with
    | nil => exact hzv rfl
    | @cons _ b _ hvb _ => exact ((mergeVertex_adj_iff huv).mp hvb).2.1 rfl
  -- Expand the branch set containing `u` (if any) by adding `v`.
  let B : Fin H.n → List ℕ := fun x =>
    if u ∈ M.branchSet x.1 then v :: M.branch.getD x.1 [] else M.branch.getD x.1 []
  have hB_mem : ∀ (x : Fin H.n) (w : ℕ), w ∈ B x ↔
      w ∈ M.branchSet x.1 ∨ (u ∈ M.branchSet x.1 ∧ w = v) := by
    intro x w
    dsimp [B]
    split_ifs with hu
    · simp only [List.mem_cons, MinorModel.branchSet, Set.mem_ofPred_eq]
      exact ⟨fun h => by rcases h with rfl | h; exact Or.inr ⟨hu, rfl⟩; exact Or.inl h,
        fun h => by rcases h with h | ⟨_, rfl⟩; exact Or.inr h; exact Or.inl rfl⟩
    · simp only [MinorModel.branchSet, Set.mem_ofPred_eq]
      exact ⟨Or.inl, fun h => by rcases h with h | ⟨hu', _⟩; exact h; exact absurd hu' hu⟩
  obtain ⟨M', hM', _⟩ := exists_minorModel_of_branches (G := G) hH B
    (fun x w hw => by
      rcases (hB_mem x w).mp hw with h | ⟨_, rfl⟩
      · exact hbd x.1 x.2 w h
      · exact hv_lt)
    (fun x => by
      have hc := hconn x.1 x.2
      obtain ⟨⟨w₀, hw₀⟩⟩ := hc.nonempty
      refine { nonempty := ⟨⟨w₀, (hB_mem x w₀).mpr (Or.inl hw₀)⟩⟩, preconnected := ?_ }
      have hlift_step : ∀ {a b : ℕ} (ha : a ∈ M.branchSet x.1) (hb : b ∈ M.branchSet x.1),
          (mergeVertex G u v).adj.Adj a b →
          (G.adj.induce {z | z ∈ B x}).Reachable
            ⟨a, (hB_mem x a).mpr (Or.inl ha)⟩ ⟨b, (hB_mem x b).mpr (Or.inl hb)⟩ := by
        intro a b ha hb hab
        rcases ((mergeVertex_adj_iff huv).mp hab).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · exact SimpleGraph.Adj.reachable h1
        · have hvB : v ∈ B x := (hB_mem x v).mpr (Or.inr ⟨ha, rfl⟩)
          exact (SimpleGraph.Adj.reachable (G := G.adj.induce {z | z ∈ B x}) (u := ⟨a, _⟩)
            (v := ⟨v, hvB⟩) hadj_uv).trans (SimpleGraph.Adj.reachable h2)
        · have hvB : v ∈ B x := (hB_mem x v).mpr (Or.inr ⟨hb, rfl⟩)
          exact (SimpleGraph.Adj.reachable (G := G.adj.induce {z | z ∈ B x}) (u := ⟨a, _⟩)
            (v := ⟨v, hvB⟩) h3).trans (SimpleGraph.Adj.reachable hadj_uv.symm)
      have hlift_walk : ∀ {a b : {z // z ∈ M.branchSet x.1}},
          ((mergeVertex G u v).adj.induce (M.branchSet x.1)).Walk a b →
          (G.adj.induce {z | z ∈ B x}).Reachable
            ⟨a.1, (hB_mem x a.1).mpr (Or.inl a.2)⟩ ⟨b.1, (hB_mem x b.1).mpr (Or.inl b.2)⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c b hac _ ih => exact (hlift_step a.2 c.2 hac).trans ih
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hto_old : ∀ (z : ℕ) (hz : z ∈ B x), ∃ z' : {w // w ∈ M.branchSet x.1},
          (G.adj.induce {w | w ∈ B x}).Reachable ⟨z, hz⟩ ⟨z'.1, (hB_mem x z'.1).mpr (Or.inl z'.2)⟩ := by
        intro z hz
        rcases (hB_mem x z).mp hz with hzM | ⟨huM, rfl⟩
        · exact ⟨⟨z, hzM⟩, SimpleGraph.Reachable.refl _⟩
        · exact ⟨⟨u, huM⟩, SimpleGraph.Adj.reachable hadj_uv.symm⟩
      obtain ⟨a', ha'⟩ := hto_old a ha
      obtain ⟨b', hb'⟩ := hto_old b hb
      obtain ⟨p⟩ := hc.preconnected a' b'
      exact (ha'.trans (hlift_walk p)).trans hb'.symm)
    (fun x y hne => by
      refine Set.disjoint_left.mpr fun w hwx hwy => ?_
      change w ∈ B x at hwx; change w ∈ B y at hwy
      have hxy : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
      rcases (hB_mem x w).mp hwx with h1 | ⟨hu1, rfl⟩ <;>
        rcases (hB_mem y w).mp hwy with h2 | ⟨hu2, h2eq⟩
      · exact Set.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hxy) h1 h2
      · subst h2eq; exact hno_v x.1 x.2 h1
      · exact hno_v y.1 y.2 h2
      · exact Set.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hxy) hu1 hu2)
    (fun j => by
      have he := hH (H.edge j) (List.getElem_mem j.2)
      rcases hedge_adj j with ⟨a, ha, b, hb, hab⟩
      rcases ((mergeVertex_adj_iff huv).mp hab).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact ⟨he.1, he.2, a, (hB_mem _ a).mpr (Or.inl ha), b, (hB_mem _ b).mpr (Or.inl hb), h1⟩
      · exact ⟨he.1, he.2, v, (hB_mem _ v).mpr (Or.inr ⟨ha, rfl⟩), b, (hB_mem _ b).mpr (Or.inl hb), h2⟩
      · exact ⟨he.1, he.2, a, (hB_mem _ a).mpr (Or.inl ha), v, (hB_mem _ v).mpr (Or.inr ⟨hb, rfl⟩), h3⟩)
  exact ⟨M', hM'⟩

private lemma grid_no_isolated {g : ℕ} (hg : 2 ≤ g) :
    ∀ x < (grid g g).n, ∃ y, (grid g g).adj.Adj x y := by
  intro x hx
  have hxn : x < g * g := hx
  let r := x / g
  let c := x % g
  have hr : r < g := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc : c < g := Nat.mod_lt x (by omega)
  have hx_eq : x = gridVertex g r c := by
    unfold gridVertex r c
    have := Nat.div_add_mod x g
    rw [Nat.mul_comm] at this
    omega
  by_cases hc1 : c + 1 < g
  · refine ⟨gridVertex g r (c + 1), ?_⟩
    rw [hx_eq]
    exact grid_adj_horiz hr hc1
  · have hcpos : 0 < c := by omega
    refine ⟨gridVertex g r (c - 1), ?_⟩
    rw [hx_eq]
    have h1 : (grid g g).adj.Adj (gridVertex g r (c - 1)) (gridVertex g r (c - 1 + 1)) :=
      grid_adj_horiz hr (by omega)
    rw [show c - 1 + 1 = c by omega] at h1
    exact h1.symm

private lemma completeBipartite_no_isolated {h : ℕ} (hh : 1 ≤ h) :
    ∀ x < (completeBipartite h h).n, ∃ y, (completeBipartite h h).adj.Adj x y := by
  intro x hx
  have hxn : x < h + h := hx
  by_cases hlt : x < h
  · exact ⟨h + 0, completeBipartite_adj_lr hlt (by omega)⟩
  · have := completeBipartite_adj_lr (a := h) (b := h) (i := 0) (j := x - h) (by omega) (by omega)
    rw [show h + (x - h) = x by omega] at this
    exact ⟨0, this.symm⟩

/-! ## Closure of `Graph.HasAnchoredGrid` under edge/vertex deletion and edge contraction -/

public section

lemma hasAnchoredGrid_mono {G : Graph} {A₁ A₂ : Finset ℕ} {g : ℕ} (hsub : A₁ ⊆ A₂)
    (h : G.HasAnchoredGrid A₁ g) : G.HasAnchoredGrid A₂ g := by
  rcases h with ⟨M, P, hM, hP, hPdisj, hhit⟩
  exact ⟨M, P, hM, fun t => ⟨(hP t).1, let ⟨a, ha, hh⟩ := (hP t).2; ⟨a, hsub ha, hh⟩⟩, hPdisj, hhit⟩

lemma hasAnchoredGrid_of_edges_subset {G₁ G₂ : Graph} {A : Finset ℕ} {g : ℕ}
    (hn : G₁.n = G₂.n) (hsub : ∀ e ∈ G₁.edges, e ∈ G₂.edges)
    (h : G₁.HasAnchoredGrid A g) : G₂.HasAnchoredGrid A g := by
  classical
  have hadj : ∀ x y, G₁.adj.Adj x y → G₂.adj.Adj x y := fun x y ⟨hne, e, he, hdir⟩ =>
    ⟨hne, e, hsub e he, hdir⟩
  rcases h with ⟨M, P, ⟨hbl, hel, hbd, hconn, hdisj, hedge⟩, hP, hPdisj, hhit⟩
  have hmap_e : ∀ j : Fin (grid g g).m, ∃ k : ℕ, ∃ hk : k < G₂.m,
      ∃ a ∈ M.branchSet ((grid g g).edge j).1, ∃ b ∈ M.branchSet ((grid g g).edge j).2,
        Joins (G₂.edge ⟨k, hk⟩) a b := by
    intro j
    rcases hedge j with ⟨h1, a, ha, b, hb, hjoins⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem h1))
    exact ⟨k, hk, a, ha, b, hb, by change Joins (G₂.edges[k]'hk) a b; rw [heq]; exact hjoins⟩
  choose ef hef_lt hef_a hef_ha hef_b hef_hb hef_joins using hmap_e
  let M' : MinorModel := { branch := M.branch, edge := List.ofFn ef }
  refine ⟨M', P, ⟨hbl, by simp [M'], fun x hx v hv => hn ▸ hbd x hx v hv, fun x hx => ?_, hdisj, fun j => ?_⟩,
    fun t => ?_, hPdisj, hhit⟩
  · have hc := hconn x hx
    refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨w⟩ := hc.preconnected a b
    let emb : G₁.adj.induce (M.branchSet x) →g G₂.adj.induce (M.branchSet x) :=
      ⟨id, fun h => hadj _ _ h⟩
    exact ⟨w.map emb⟩
  · have hget : M'.edge.getD j 0 = ef j := by simp [M', List.getD_eq_getElem?_getD, j.2]
    refine ⟨by rw [hget]; exact hef_lt j, hef_a j, hef_ha j, hef_b j, hef_hb j, ?_⟩
    have hedge_eq : G₂.edge ⟨M'.edge.getD j 0, by rw [hget]; exact hef_lt j⟩ =
        G₂.edge ⟨ef j, hef_lt j⟩ := congrArg G₂.edge (Fin.ext hget)
    rw [hedge_eq]; exact hef_joins j
  · refine ⟨⟨(hP t).1.1, (hP t).1.2.1, fun v hv => hn ▸ (hP t).1.2.2.1 v hv,
      fun i hi => hadj _ _ ((hP t).1.2.2.2 i hi)⟩, (hP t).2⟩

lemma deleteEdgeGraph_hasAnchoredGrid {G : Graph} {A : Finset ℕ} {u v g : ℕ}
    (h : (deleteEdgeGraph G u v).HasAnchoredGrid A g) : G.HasAnchoredGrid A g :=
  hasAnchoredGrid_of_edges_subset (G₁ := deleteEdgeGraph G u v) rfl
    (fun _ he => List.mem_of_mem_filter he) h

lemma deleteVertsGraph_hasAnchoredGrid {G : Graph} {A W : Finset ℕ} {g : ℕ}
    (h : (deleteVertsGraph G W).HasAnchoredGrid A g) : G.HasAnchoredGrid A g :=
  hasAnchoredGrid_of_edges_subset (G₁ := deleteVertsGraph G W) rfl
    (fun _ he => List.mem_of_mem_filter he) h

lemma induceGraph_hasAnchoredGrid {G : Graph} {A V : Finset ℕ} {g : ℕ}
    (h : (induceGraph G V).HasAnchoredGrid A g) : G.HasAnchoredGrid A g :=
  hasAnchoredGrid_of_edges_subset (G₁ := induceGraph G V) rfl
    (fun _ he => List.mem_of_mem_filter he) h

end

/-- Lift a simple path `p` in `mergeVertex G u v` (avoiding `v`) to a simple path `p'` in `G`
preserving `head?`, keeping all vertices of `p \ {u}`, adding at most `v` (only when `u ∈ p`),
and retaining at least one of `{u, v}` whenever `u ∈ p`. -/
private lemma liftSimplePath_mergeVertex {G : Graph} (hG : G.IsValid) {u v : ℕ}
    (hadj_uv : G.adj.Adj u v) {p : List ℕ}
    (hp : (mergeVertex G u v).IsSimplePath p) (hv_not : v ∉ p) :
    ∃ p' : List ℕ, G.IsSimplePath p' ∧ p'.head? = p.head? ∧
      (∀ w ∈ p', w ∈ p ∨ (w = v ∧ u ∈ p)) ∧
      (∀ w ∈ p, w ≠ u → w ∈ p') ∧
      (u ∈ p → u ∈ p' ∨ v ∈ p') := by
  have huv : u ≠ v := hadj_uv.ne
  have hv_lt : v < G.n := (hG.adj_lt hadj_uv).2
  have hstep_G : ∀ {a b : ℕ}, (mergeVertex G u v).adj.Adj a b → a ≠ u → b ≠ u → G.adj.Adj a b := by
    intro a b hab hau hbu
    rcases ((mergeVertex_adj_iff huv).mp hab).2.2.2 with h1 | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · exact absurd rfl hau
    · exact absurd rfl hbu
  have hadj_of_sub : ∀ {l₁ l₂ : List ℕ}, p = l₁ ++ l₂ →
      ∀ (k : ℕ) (hk : k + 1 < l₁.length),
        (mergeVertex G u v).adj.Adj (l₁[k]'(by omega)) (l₁[k + 1]'hk) := by
    intro l₁ l₂ heq k hk
    have hk' : k + 1 < p.length := by rw [heq, List.length_append]; omega
    have h1 := hp.2.2.2 k hk'
    have hg1 : p[k]'(by omega) = l₁[k]'(by omega) := by
      subst heq; exact List.getElem_append_left (by omega)
    have hg2 : p[k + 1]'hk' = l₁[k + 1]'hk := by
      subst heq; exact List.getElem_append_left hk
    rwa [hg1, hg2] at h1
  have hadj_of_sub2 : ∀ {l₁ l₂ : List ℕ}, p = l₁ ++ l₂ →
      ∀ (k : ℕ) (hk : k + 1 < l₂.length),
        (mergeVertex G u v).adj.Adj (l₂[k]'(by omega)) (l₂[k + 1]'hk) := by
    intro l₁ l₂ heq k hk
    have hk' : (l₁.length + k) + 1 < p.length := by rw [heq, List.length_append]; omega
    have h1 := hp.2.2.2 (l₁.length + k) hk'
    have hg1 : p[l₁.length + k]'(by omega) = l₂[k]'(by omega) := by
      subst heq; rw [List.getElem_append_right (by omega)]; simp
    have hg2 : p[(l₁.length + k) + 1]'hk' = l₂[k + 1]'hk := by
      subst heq
      have h2 : (l₁ ++ l₂)[l₁.length + (k + 1)]'(by rw [← Nat.add_assoc]; exact hk') = l₂[k + 1]'hk := by
        rw [List.getElem_append_right (by omega)]; simp
      exact (by congr 1 : (l₁ ++ l₂)[(l₁.length + k) + 1]'hk' =
        (l₁ ++ l₂)[l₁.length + (k + 1)]'(by rw [← Nat.add_assoc]; exact hk')).trans h2
    rwa [hg1, hg2] at h1
  by_cases hu : u ∈ p
  · obtain ⟨pref, suff, hp_eq⟩ := List.append_of_mem hu
    have hnd_all := hp.2.1
    rw [hp_eq, List.nodup_append] at hnd_all
    have hnd_pref : pref.Nodup := hnd_all.1
    have hnd_cons : (u :: suff).Nodup := hnd_all.2.1
    rw [List.nodup_cons] at hnd_cons
    have hu_not_suff : u ∉ suff := hnd_cons.1
    have hnd_suff : suff.Nodup := hnd_cons.2
    have hu_not_pref : u ∉ pref := fun h => hnd_all.2.2 u h u (by simp) rfl
    have hdisj_ps : ∀ x ∈ pref, x ∉ suff := fun x hxp hxs =>
      hnd_all.2.2 x hxp x (List.mem_cons_of_mem u hxs) rfl
    have hv_not_pref : v ∉ pref := fun h => hv_not (hp_eq ▸ List.mem_append_left _ h)
    have hv_not_suff : v ∉ suff := fun h => hv_not (hp_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hpref_adj : ∀ k (hk : k + 1 < pref.length), G.adj.Adj (pref[k]'(by omega)) (pref[k + 1]'hk) :=
      fun k hk => hstep_G (hadj_of_sub hp_eq k hk)
        (fun h => hu_not_pref (h ▸ List.getElem_mem _)) (fun h => hu_not_pref (h ▸ List.getElem_mem _))
    have hsuff_adj : ∀ k (hk : k + 1 < suff.length), G.adj.Adj (suff[k]'(by omega)) (suff[k + 1]'hk) := by
      intro k hk
      have hp_eq2 : p = (pref ++ [u]) ++ suff := by simpa [List.append_assoc] using hp_eq
      exact hstep_G (hadj_of_sub2 hp_eq2 k hk)
        (fun h => hu_not_suff (h ▸ List.getElem_mem _)) (fun h => hu_not_suff (h ▸ List.getElem_mem _))
    -- Helper to assemble simple path `pref ++ mid ++ suff` given boundary adjacencies!
    have hbuild : ∀ (mid : List ℕ) (hmid_ne : mid ≠ []), mid.Nodup →
        (∀ w ∈ mid, w = u ∨ w = v) →
        (∀ k (hk : k + 1 < mid.length), G.adj.Adj (mid[k]'(by omega)) (mid[k + 1]'hk)) →
        (pref = [] → mid.head? = some u) →
        (∀ hne : pref ≠ [], G.adj.Adj (pref.getLast hne) (mid[0]'(List.length_pos_iff.mpr hmid_ne))) →
        (∀ hne : suff ≠ [], G.adj.Adj (mid.getLast hmid_ne) (suff[0]'(List.length_pos_iff.mpr hne))) →
        ∃ p' : List ℕ, G.IsSimplePath p' ∧ p'.head? = p.head? ∧
          (∀ w ∈ p', w ∈ p ∨ (w = v ∧ u ∈ p)) ∧
          (∀ w ∈ p, w ≠ u → w ∈ p') ∧
          (u ∈ p → u ∈ p' ∨ v ∈ p') := by
      intro mid hmid_ne hmid_nd hmid_uv hmid_adj hmid_head hjoinL hjoinR
      have hmid_pos : 0 < mid.length := List.length_pos_iff.mpr hmid_ne
      refine ⟨pref ++ mid ++ suff, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro hnil
        simp only [List.append_eq_nil_iff] at hnil
        exact hmid_ne hnil.1.2
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd_pref, hmid_nd, fun x hx y hy heq => ?_⟩, hnd_suff, fun x hx y hy heq => ?_⟩
        · subst heq; rcases hmid_uv x hy with rfl | rfl; exact hu_not_pref hx; exact hv_not_pref hx
        · subst heq
          rcases List.mem_append.mp hx with hxp | hxm
          · exact hdisj_ps x hxp hy
          · rcases hmid_uv x hxm with rfl | rfl; exact hu_not_suff hy; exact hv_not_suff hy
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · rcases List.mem_append.mp h1 with hxp | hxm
          · exact hp.2.2.1 w (hp_eq ▸ List.mem_append_left _ hxp)
          · rcases hmid_uv w hxm with rfl | rfl
            · exact hp.2.2.1 w hu
            · exact hv_lt
        · exact hp.2.2.1 w (hp_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      · intro k hk
        rw [List.length_append, List.length_append] at hk
        by_cases h1 : k + 1 < pref.length
        · have ga : (pref ++ mid ++ suff)[k]'(by simp; omega) = pref[k]'(by omega) := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
          have gb : (pref ++ mid ++ suff)[k + 1]'(by simp; omega) = pref[k + 1]'h1 := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
          rw [ga, gb]; exact hpref_adj k h1
        · by_cases h2 : k + 1 = pref.length
          · have hpne : pref ≠ [] := List.ne_nil_of_length_pos (by omega)
            have ga : (pref ++ mid ++ suff)[k]'(by simp; omega) = pref.getLast hpne := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
                List.getLast_eq_getElem]; congr 1; omega
            have gb : (pref ++ mid ++ suff)[k + 1]'(by simp; omega) = mid[0]'(List.length_pos_iff.mpr hmid_ne) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
              congr 1; omega
            rw [ga, gb]; exact hjoinL hpne
          · by_cases h3 : k + 1 < pref.length + mid.length
            · have ga : (pref ++ mid ++ suff)[k]'(by simp; omega) = mid[k - pref.length]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
              have gb : (pref ++ mid ++ suff)[k + 1]'(by simp; omega) = mid[k - pref.length + 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                congr 1; omega
              rw [ga, gb]; exact hmid_adj (k - pref.length) (by omega)
            · by_cases h4 : k + 1 = pref.length + mid.length
              · have hsne : suff ≠ [] := List.ne_nil_of_length_pos (by omega)
                have ga : (pref ++ mid ++ suff)[k]'(by simp; omega) = mid.getLast hmid_ne := by
                  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
                    List.getLast_eq_getElem]; congr 1; omega
                have gb : (pref ++ mid ++ suff)[k + 1]'(by simp; omega) = suff[0]'(List.length_pos_iff.mpr hsne) := by
                  rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
                rw [ga, gb]; exact hjoinR hsne
              · have ga : (pref ++ mid ++ suff)[k]'(by simp; omega) = suff[k - (pref.length + mid.length)]'(by omega) := by
                  rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
                have gb : (pref ++ mid ++ suff)[k + 1]'(by simp; omega) = suff[k - (pref.length + mid.length) + 1]'(by omega) := by
                  rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
                rw [ga, gb]; exact hsuff_adj (k - (pref.length + mid.length)) (by omega)
      · cases pref with
        | nil =>
          simp only [List.nil_append, hp_eq, List.head?_cons]
          rw [List.head?_append_of_ne_nil _ hmid_ne]; exact hmid_head rfl
        | cons a as => simp [hp_eq]
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · rcases List.mem_append.mp h1 with hxp | hxm
          · exact Or.inl (hp_eq ▸ List.mem_append_left _ hxp)
          · rcases hmid_uv w hxm with rfl | rfl
            · exact Or.inl hu
            · exact Or.inr ⟨rfl, hu⟩
        · exact Or.inl (hp_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      · intro w hwp hwu
        rw [hp_eq] at hwp
        rcases List.mem_append.mp hwp with hxp | hxs
        · exact List.mem_append_left _ (List.mem_append_left _ hxp)
        · rcases List.mem_cons.mp hxs with rfl | hxs'
          · exact absurd rfl hwu
          · exact List.mem_append_right _ hxs'
      · intro _
        have hne_pos : 0 < mid.length := List.length_pos_iff.mpr hmid_ne
        rcases hmid_uv (mid[0]'hne_pos) (List.getElem_mem hne_pos) with h0 | h0
        · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ (h0 ▸ List.getElem_mem hne_pos)))
        · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ (h0 ▸ List.getElem_mem hne_pos)))
    -- Now case split on whether `pref` and `suff` are empty and how they attach to `{u, v}`!
    have hadjL : ∀ hne : pref ≠ [], G.adj.Adj (pref.getLast hne) u ∨ G.adj.Adj (pref.getLast hne) v := by
      intro hne
      have hlen := List.length_pos_iff.mpr hne
      have hk : pref.length - 1 + 1 < p.length := by
        rw [hp_eq, List.length_append, List.length_cons]; omega
      have h1 := hp.2.2.2 (pref.length - 1) hk
      have hg1 : p[pref.length - 1]'(by omega) = pref.getLast hne := by
        have hstep : p[pref.length - 1]'(by omega) = (pref ++ u :: suff)[pref.length - 1]'(by rw [← hp_eq]; omega) := by
          congr 1
        rw [hstep, List.getElem_append_left (by omega), List.getLast_eq_getElem]
      have hg2 : p[pref.length - 1 + 1]'hk = u := by
        have hstep : p[pref.length - 1 + 1]'hk = (pref ++ u :: suff)[pref.length]'(by rw [← hp_eq]; omega) := by
          congr 1; omega
        rw [hstep, List.getElem_append_right le_rfl]; simp
      rw [hg1, hg2] at h1
      rcases ((mergeVertex_adj_iff huv).mp h1).2.2.2 with ha | ⟨h2, _⟩ | ⟨_, hb⟩
      · exact Or.inl ha
      · exact absurd h2 (fun heq => hu_not_pref (heq ▸ List.getLast_mem hne))
      · exact Or.inr hb
    have hadjR : ∀ hne : suff ≠ [], G.adj.Adj u (suff[0]'(List.length_pos_iff.mpr hne)) ∨
        G.adj.Adj v (suff[0]'(List.length_pos_iff.mpr hne)) := by
      intro hne
      have hlen := List.length_pos_iff.mpr hne
      have hk : pref.length + 1 < p.length := by
        rw [hp_eq, List.length_append, List.length_cons]; omega
      have h1 := hp.2.2.2 pref.length hk
      have hg1 : p[pref.length]'(by omega) = u := by
        have hstep : p[pref.length]'(by omega) = (pref ++ u :: suff)[pref.length]'(by rw [← hp_eq]; omega) := by
          congr 1
        rw [hstep, List.getElem_append_right le_rfl]; simp
      have hg2 : p[pref.length + 1]'hk = suff[0]'hlen := by
        have hstep : p[pref.length + 1]'hk = (pref ++ u :: suff)[pref.length + 1]'(by rw [← hp_eq]; omega) := by
          congr 1
        rw [hstep, List.getElem_append_right (by omega)]; simp
      rw [hg1, hg2] at h1
      rcases ((mergeVertex_adj_iff huv).mp h1).2.2.2 with ha | ⟨_, hb⟩ | ⟨h2, _⟩
      · exact Or.inl ha
      · exact Or.inr hb
      · exact absurd h2 (fun heq => hu_not_suff (heq ▸ List.getElem_mem hlen))
    by_cases hp_nil : pref = []
    · subst hp_nil
      by_cases hs_nil : suff = []
      · subst hs_nil
        exact hbuild [u] (by simp) (by simp) (by simp) (fun k hk => by simp at hk) (fun _ => rfl)
          (fun h => absurd rfl h) (fun h => absurd rfl h)
      · rcases hadjR hs_nil with huR | hvR
        · exact hbuild [u] (by simp) (by simp) (by simp) (fun k hk => by simp at hk) (fun _ => rfl)
            (fun h => absurd rfl h) (fun _ => huR)
        · exact hbuild [u, v] (by simp) (by simp [huv]) (by simp)
            (fun k hk => by
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0; exact hadj_uv)
            (fun _ => rfl) (fun h => absurd rfl h) (fun _ => hvR)
    · rcases hadjL hp_nil with huL | hvL
      · by_cases hs_nil : suff = []
        · subst hs_nil
          exact hbuild [u] (by simp) (by simp) (by simp) (fun k hk => by simp at hk)
            (fun h => absurd h hp_nil) (fun _ => huL) (fun h => absurd rfl h)
        · rcases hadjR hs_nil with huR | hvR
          · exact hbuild [u] (by simp) (by simp) (by simp) (fun k hk => by simp at hk)
              (fun h => absurd h hp_nil) (fun _ => huL) (fun _ => huR)
          · exact hbuild [u, v] (by simp) (by simp [huv]) (by simp)
              (fun k hk => by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; exact hadj_uv)
              (fun h => absurd h hp_nil) (fun _ => huL) (fun _ => hvR)
      · by_cases hs_nil : suff = []
        · subst hs_nil
          exact hbuild [v] (by simp) (by simp) (by simp) (fun k hk => by simp at hk)
            (fun h => absurd h hp_nil) (fun _ => hvL) (fun h => absurd rfl h)
        · rcases hadjR hs_nil with huR | hvR
          · exact hbuild [v, u] (by simp) (by simp [huv.symm]) (by simp)
              (fun k hk => by
                have hk0 : k = 0 := by simp at hk; omega
                subst hk0; exact hadj_uv.symm)
              (fun h => absurd h hp_nil) (fun _ => hvL) (fun _ => huR)
          · exact hbuild [v] (by simp) (by simp) (by simp) (fun k hk => by simp at hk)
              (fun h => absurd h hp_nil) (fun _ => hvL) (fun _ => hvR)
  · refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, fun k hk => hstep_G (hp.2.2.2 k hk)
      (fun h => hu (h ▸ List.getElem_mem _)) (fun h => hu (h ▸ List.getElem_mem _))⟩,
      rfl, fun w hw => Or.inl hw, fun w hw _ => hw, fun h => absurd h hu⟩

/-- Contracting an edge `(u, v)` with `v ∉ A` preserves `Graph.HasAnchoredGrid` for `g ≥ 2`. -/
private lemma mergeVertex_hasAnchoredGrid {G : Graph} {A : Finset ℕ} {g u v : ℕ}
    (hg : 2 ≤ g) (hG : G.IsValid) (hadj_uv : G.adj.Adj u v) (hv_notA : v ∉ A)
    (h : (mergeVertex G u v).HasAnchoredGrid A g) : G.HasAnchoredGrid A g := by
  classical
  have huv : u ≠ v := hadj_uv.ne
  have hv_lt : v < G.n := (hG.adj_lt hadj_uv).2
  rcases h with ⟨M, P, hM, hP, hPdisj, hhit⟩
  have hgrid_ll : ∀ e ∈ (grid g g).edges, e.1 ≠ e.2 := by
    intro e he
    rcases mem_grid_edges_iff.mp he with ⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩
    · dsimp [gridVertex]; omega
    · dsimp [gridVertex]; rw [Nat.add_mul, Nat.one_mul]; omega
  -- Lift `M` to `M'` in `G` (same branch expansion `B x := if u ∈ M.branchSet x then v :: ... else ...`).
  rcases hM with ⟨hbl, hel, hbd, hconn, hdisj, hedge⟩
  have hedge_adj : ∀ j : Fin (grid g g).m,
      ∃ a ∈ M.branchSet ((grid g g).edge j).1, ∃ b ∈ M.branchSet ((grid g g).edge j).2,
        (mergeVertex G u v).adj.Adj a b := by
    intro j
    rcases hedge j with ⟨hk, a, ha, b, hb, hjoins⟩
    have he := (grid_isValid g g) ((grid g g).edge j) (List.getElem_mem j.2)
    have hne_end := hgrid_ll ((grid g g).edge j) (List.getElem_mem j.2)
    have hab : a ≠ b := fun h => Set.disjoint_left.mp (hdisj _ he.1 _ he.2 hne_end) ha (h ▸ hb)
    exact ⟨a, ha, b, hb, hab, (mergeVertex G u v).edge ⟨M.edge.getD j 0, hk⟩, List.getElem_mem hk, hjoins⟩
  have hno_v_M : ∀ x < (grid g g).n, v ∉ M.branchSet x := by
    intro x hx hvx
    obtain ⟨y, hxy⟩ := grid_no_isolated hg x hx
    rcases hxy with ⟨_, e, he, hdir⟩
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
    rcases hedge_adj ⟨j, hj⟩ with ⟨a, ha, b, hb, hab⟩
    have heq' : (grid g g).edge ⟨j, hj⟩ = e := heq
    rw [heq'] at ha hb
    have hx_has_adj : ∃ z ∈ M.branchSet x, ∃ w, (mergeVertex G u v).adj.Adj z w := by
      rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h1] at ha; exact ⟨a, ha, b, hab⟩
      · rw [h2] at hb; exact ⟨b, hb, a, hab.symm⟩
    rcases hx_has_adj with ⟨z, hz, _, hzw⟩
    have hzv : z ≠ v := ((mergeVertex_adj_iff huv).mp hzw).2.1
    obtain ⟨p⟩ := (hconn x hx).preconnected ⟨v, hvx⟩ ⟨z, hz⟩
    cases p with
    | nil => exact hzv rfl
    | @cons _ b _ hvb _ => exact ((mergeVertex_adj_iff huv).mp hvb).2.1 rfl
  let B : Fin (grid g g).n → List ℕ := fun x =>
    if u ∈ M.branchSet x.1 then v :: M.branch.getD x.1 [] else M.branch.getD x.1 []
  have hB_mem : ∀ (x : Fin (grid g g).n) (w : ℕ), w ∈ B x ↔
      w ∈ M.branchSet x.1 ∨ (u ∈ M.branchSet x.1 ∧ w = v) := by
    intro x w; dsimp [B]; split_ifs with hu
    · simp only [List.mem_cons, MinorModel.branchSet, Set.mem_ofPred_eq]
      exact ⟨fun h => by rcases h with rfl | h; exact Or.inr ⟨hu, rfl⟩; exact Or.inl h,
        fun h => by rcases h with h | ⟨_, rfl⟩; exact Or.inr h; exact Or.inl rfl⟩
    · simp only [MinorModel.branchSet, Set.mem_ofPred_eq]
      exact ⟨Or.inl, fun h => by rcases h with h | ⟨hu', _⟩; exact h; exact absurd hu' hu⟩
  obtain ⟨M', hM', hM'eq⟩ := exists_minorModel_of_branches (G := G) (grid_isValid g g) B
    (fun x w hw => by rcases (hB_mem x w).mp hw with h | ⟨_, rfl⟩; exact hbd x.1 x.2 w h; exact hv_lt)
    (fun x => by
      have hc := hconn x.1 x.2
      obtain ⟨⟨w₀, hw₀⟩⟩ := hc.nonempty
      refine { nonempty := ⟨⟨w₀, (hB_mem x w₀).mpr (Or.inl hw₀)⟩⟩, preconnected := ?_ }
      have hlift_step : ∀ {a b : ℕ} (ha : a ∈ M.branchSet x.1) (hb : b ∈ M.branchSet x.1),
          (mergeVertex G u v).adj.Adj a b →
          (G.adj.induce {z | z ∈ B x}).Reachable
            ⟨a, (hB_mem x a).mpr (Or.inl ha)⟩ ⟨b, (hB_mem x b).mpr (Or.inl hb)⟩ := by
        intro a b ha hb hab
        rcases ((mergeVertex_adj_iff huv).mp hab).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · exact SimpleGraph.Adj.reachable h1
        · have hvB : v ∈ B x := (hB_mem x v).mpr (Or.inr ⟨ha, rfl⟩)
          exact (SimpleGraph.Adj.reachable (G := G.adj.induce {z | z ∈ B x}) (u := ⟨a, _⟩)
            (v := ⟨v, hvB⟩) hadj_uv).trans (SimpleGraph.Adj.reachable h2)
        · have hvB : v ∈ B x := (hB_mem x v).mpr (Or.inr ⟨hb, rfl⟩)
          exact (SimpleGraph.Adj.reachable (G := G.adj.induce {z | z ∈ B x}) (u := ⟨a, _⟩)
            (v := ⟨v, hvB⟩) h3).trans (SimpleGraph.Adj.reachable hadj_uv.symm)
      have hlift_walk : ∀ {a b : {z // z ∈ M.branchSet x.1}},
          ((mergeVertex G u v).adj.induce (M.branchSet x.1)).Walk a b →
          (G.adj.induce {z | z ∈ B x}).Reachable
            ⟨a.1, (hB_mem x a.1).mpr (Or.inl a.2)⟩ ⟨b.1, (hB_mem x b.1).mpr (Or.inl b.2)⟩ := by
        intro a b p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a c b hac _ ih => exact (hlift_step a.2 c.2 hac).trans ih
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hto_old : ∀ (z : ℕ) (hz : z ∈ B x), ∃ z' : {w // w ∈ M.branchSet x.1},
          (G.adj.induce {w | w ∈ B x}).Reachable ⟨z, hz⟩ ⟨z'.1, (hB_mem x z'.1).mpr (Or.inl z'.2)⟩ := by
        intro z hz; rcases (hB_mem x z).mp hz with hzM | ⟨huM, rfl⟩
        · exact ⟨⟨z, hzM⟩, SimpleGraph.Reachable.refl _⟩
        · exact ⟨⟨u, huM⟩, SimpleGraph.Adj.reachable hadj_uv.symm⟩
      obtain ⟨a', ha'⟩ := hto_old a ha; obtain ⟨b', hb'⟩ := hto_old b hb
      obtain ⟨p⟩ := hc.preconnected a' b'
      exact (ha'.trans (hlift_walk p)).trans hb'.symm)
    (fun x y hne => by
      refine Set.disjoint_left.mpr fun w hwx hwy => ?_
      change w ∈ B x at hwx; change w ∈ B y at hwy
      have hxy : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
      rcases (hB_mem x w).mp hwx with h1 | ⟨hu1, rfl⟩ <;> rcases (hB_mem y w).mp hwy with h2 | ⟨hu2, h2eq⟩
      · exact Set.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hxy) h1 h2
      · subst h2eq; exact hno_v_M x.1 x.2 h1
      · exact hno_v_M y.1 y.2 h2
      · exact Set.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hxy) hu1 hu2)
    (fun j => by
      have he := (grid_isValid g g) ((grid g g).edge j) (List.getElem_mem j.2)
      rcases hedge_adj j with ⟨a, ha, b, hb, hab⟩
      rcases ((mergeVertex_adj_iff huv).mp hab).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact ⟨he.1, he.2, a, (hB_mem _ a).mpr (Or.inl ha), b, (hB_mem _ b).mpr (Or.inl hb), h1⟩
      · exact ⟨he.1, he.2, v, (hB_mem _ v).mpr (Or.inr ⟨ha, rfl⟩), b, (hB_mem _ b).mpr (Or.inl hb), h2⟩
      · exact ⟨he.1, he.2, a, (hB_mem _ a).mpr (Or.inl ha), v, (hB_mem _ v).mpr (Or.inr ⟨hb, rfl⟩), h3⟩)
  -- Each path `P t` avoids `v` (its head is in `A`, `v ∉ A`, and `v` is isolated in `mergeVertex G u v`).
  have hP_no_v : ∀ t : Fin g, v ∉ P t := by
    intro t hvP
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvP
    cases k with
    | zero =>
      obtain ⟨a, haA, hhead⟩ := (hP t).2
      rw [List.head?_eq_some_iff] at hhead
      rcases hhead with ⟨tl, htl⟩
      have h0 : (P t)[0]'hk = a := by simp [htl]
      exact hv_notA (by rw [← hkv, h0]; exact haA)
    | succ k' =>
      have hadj := (hP t).1.2.2.2 k' hk
      exact ((mergeVertex_adj_iff huv).mp hadj).2.2.1 hkv
  have hliftP : ∀ t : Fin g, ∃ p' : List ℕ, G.IsSimplePath p' ∧ p'.head? = (P t).head? ∧
      (∀ w ∈ p', w ∈ P t ∨ (w = v ∧ u ∈ P t)) ∧
      (∀ w ∈ P t, w ≠ u → w ∈ p') ∧
      (u ∈ P t → u ∈ p' ∨ v ∈ p') :=
    fun t => liftSimplePath_mergeVertex hG hadj_uv (hP t).1 (hP_no_v t)
  choose P' hP'_sp hP'_head hP'_sub hP'_keep hP'_uv using hliftP
  refine ⟨M', P', hM', fun t => ⟨hP'_sp t, by rw [hP'_head t]; exact (hP t).2⟩, ?_, ?_⟩
  · intro t₁ t₂ hne w hw1 hw2
    rcases hP'_sub t₁ w hw1 with h1 | ⟨rfl, hu1⟩ <;> rcases hP'_sub t₂ w hw2 with h2 | ⟨hwv, hu2⟩
    · exact hPdisj t₁ t₂ hne w h1 h2
    · subst hwv; exact hP_no_v t₁ h1
    · exact hP_no_v t₂ h2
    · exact hPdisj t₁ t₂ hne u hu1 hu2
  · intro r t
    obtain ⟨c, w, hwM, hwP⟩ := hhit r t
    let x : Fin (grid g g).n := ⟨gridVertex g r.1 c.1, gridVertex_lt r.2 c.2⟩
    have hxM' : ∀ z, z ∈ M'.branchSet x.1 ↔ z ∈ M.branchSet x.1 ∨ (u ∈ M.branchSet x.1 ∧ z = v) := by
      intro z; rw [hM'eq x]; exact hB_mem x z
    by_cases hwu : w = u
    · subst hwu
      rcases hP'_uv t hwP with hu' | hv'
      · exact ⟨c, w, (hxM' w).mpr (Or.inl hwM), hu'⟩
      · exact ⟨c, v, (hxM' v).mpr (Or.inr ⟨hwM, rfl⟩), hv'⟩
    · exact ⟨c, w, (hxM' w).mpr (Or.inl hwM), hP'_keep t w hwP hwu⟩

/-! ## Section 3.2: Maximal chain of order-`m` separations (`ls15_3_2`) -/

/-- `(X, Y)` is an order-`m` `(A, B)`-separation of `G`. -/
private def IsOrderMSep (G : Graph) (A B : Finset ℕ) (m : ℕ) (X Y : Finset ℕ) : Prop :=
  G.IsSeparation X Y ∧ A ⊆ X ∧ B ⊆ Y ∧ (X ∩ Y).card = m

private lemma isOrderMSep_submod {G : Graph} (hG : G.IsValid) {A B : Finset ℕ} {m : ℕ}
    (hlink : G.HasDisjointPaths A B m)
    {X₁ Y₁ X₂ Y₂ : Finset ℕ}
    (h1 : IsOrderMSep G A B m X₁ Y₁) (h2 : IsOrderMSep G A B m X₂ Y₂) :
    IsOrderMSep G A B m (X₁ ∩ X₂) (Y₁ ∪ Y₂) ∧ IsOrderMSep G A B m (X₁ ∪ X₂) (Y₁ ∩ Y₂) := by
  have hsep1 : G.IsSeparation (X₁ ∩ X₂) (Y₁ ∪ Y₂) := by
    refine ⟨?_, ?_⟩
    · ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      have h1w : w ∈ X₁ ∨ w ∈ Y₁ ↔ w ∈ Finset.range G.n := by
        rw [← Finset.mem_union, h1.1.1]
      have h2w : w ∈ X₂ ∨ w ∈ Y₂ ↔ w ∈ Finset.range G.n := by
        rw [← Finset.mem_union, h2.1.1]
      tauto
    · intro u hu v hv hadj
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or, not_and] at hu hv
      rcases hv.1 with hvY1 | hvY2
      · by_cases hvX1 : v ∈ X₁
        · have hvX2 : v ∉ X₂ := hv.2 hvX1
          have hvV : v ∈ Finset.range G.n := h1.1.subset_range_right hvY1
          have hvY2' : v ∈ Y₂ := by
            have : v ∈ X₂ ∪ Y₂ := by rw [h2.1.1]; exact hvV
            exact (Finset.mem_union.mp this).resolve_left hvX2
          exact h2.1.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, hu.2.2⟩) v
            (Finset.mem_sdiff.mpr ⟨hvY2', hvX2⟩) hadj
        · exact h1.1.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2.1⟩) v
            (Finset.mem_sdiff.mpr ⟨hvY1, hvX1⟩) hadj
      · by_cases hvX2 : v ∈ X₂
        · have hvX1 : v ∉ X₁ := fun h => hv.2 h hvX2
          have hvV : v ∈ Finset.range G.n := h2.1.subset_range_right hvY2
          have hvY1' : v ∈ Y₁ := by
            have : v ∈ X₁ ∪ Y₁ := by rw [h1.1.1]; exact hvV
            exact (Finset.mem_union.mp this).resolve_left hvX1
          exact h1.1.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2.1⟩) v
            (Finset.mem_sdiff.mpr ⟨hvY1', hvX1⟩) hadj
        · exact h2.1.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, hu.2.2⟩) v
            (Finset.mem_sdiff.mpr ⟨hvY2, hvX2⟩) hadj
  have hsep2 : G.IsSeparation (X₁ ∪ X₂) (Y₁ ∩ Y₂) := by
    have hsymm := (h1.1.symm)
    have hsymm2 := (h2.1.symm)
    refine ⟨?_, ?_⟩
    · ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      have h1w : w ∈ X₁ ∨ w ∈ Y₁ ↔ w ∈ Finset.range G.n := by
        rw [← Finset.mem_union, h1.1.1]
      have h2w : w ∈ X₂ ∨ w ∈ Y₂ ↔ w ∈ Finset.range G.n := by
        rw [← Finset.mem_union, h2.1.1]
      tauto
    · intro u hu v hv hadj
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or, not_and] at hu hv
      rcases hu.1 with huX1 | huX2
      · by_cases huY1 : u ∈ Y₁
        · have huY2 : u ∉ Y₂ := hu.2 huY1
          have huV : u ∈ Finset.range G.n := h1.1.subset_range_left huX1
          have huX2' : u ∈ X₂ := by
            have : u ∈ X₂ ∪ Y₂ := by rw [h2.1.1]; exact huV
            exact (Finset.mem_union.mp this).resolve_right huY2
          exact h2.1.2 u (Finset.mem_sdiff.mpr ⟨huX2', huY2⟩) v
            (Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2.2⟩) hadj
        · exact h1.1.2 u (Finset.mem_sdiff.mpr ⟨huX1, huY1⟩) v
            (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2.1⟩) hadj
      · by_cases huY2 : u ∈ Y₂
        · have huY1 : u ∉ Y₁ := fun h => hu.2 h huY2
          have huV : u ∈ Finset.range G.n := h2.1.subset_range_left huX2
          have huX1' : u ∈ X₁ := by
            have : u ∈ X₁ ∪ Y₁ := by rw [h1.1.1]; exact huV
            exact (Finset.mem_union.mp this).resolve_right huY1
          exact h1.1.2 u (Finset.mem_sdiff.mpr ⟨huX1', huY1⟩) v
            (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2.1⟩) hadj
        · exact h2.1.2 u (Finset.mem_sdiff.mpr ⟨huX2, huY2⟩) v
            (Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2.2⟩) hadj
  have hge1 : m ≤ ((X₁ ∩ X₂) ∩ (Y₁ ∪ Y₂)).card :=
    Graph.card_le_of_disjointPaths_and_separator hlink
      (hsep1.isSeparator hG (Finset.subset_inter h1.2.1 h2.2.1)
        (h1.2.2.1.trans Finset.subset_union_left))
  have hge2 : m ≤ ((X₁ ∪ X₂) ∩ (Y₁ ∩ Y₂)).card :=
    Graph.card_le_of_disjointPaths_and_separator hlink
      (hsep2.isSeparator hG (h1.2.1.trans Finset.subset_union_left)
        (Finset.subset_inter h1.2.2.1 h2.2.2.1))
  have hsubmod : ((X₁ ∩ X₂) ∩ (Y₁ ∪ Y₂)).card + ((X₁ ∪ X₂) ∩ (Y₁ ∩ Y₂)).card ≤
      (X₁ ∩ Y₁).card + (X₂ ∩ Y₂).card := by
    let T₁ := (X₁ ∩ X₂) ∩ (Y₁ ∪ Y₂)
    let T₂ := (X₁ ∪ X₂) ∩ (Y₁ ∩ Y₂)
    let S₁ := X₁ ∩ Y₁
    let S₂ := X₂ ∩ Y₂
    have hunion : T₁ ∪ T₂ ⊆ S₁ ∪ S₂ := by
      intro w hw
      simp only [T₁, T₂, S₁, S₂, Finset.mem_union, Finset.mem_inter] at hw ⊢
      tauto
    have hinter : T₁ ∩ T₂ ⊆ S₁ ∩ S₂ := by
      intro w hw
      simp only [T₁, T₂, S₁, S₂, Finset.mem_union, Finset.mem_inter] at hw ⊢
      tauto
    have h1eq := Finset.card_union_add_card_inter T₁ T₂
    have h2eq := Finset.card_union_add_card_inter S₁ S₂
    have hu := Finset.card_le_card hunion
    have hi := Finset.card_le_card hinter
    dsimp only [T₁, T₂, S₁, S₂] at h1eq h2eq hu hi
    omega
  have hc1' := h1.2.2.2
  have hc2' := h2.2.2.2
  have hc1 : ((X₁ ∩ X₂) ∩ (Y₁ ∪ Y₂)).card = m := by omega
  have hc2 : ((X₁ ∪ X₂) ∩ (Y₁ ∩ Y₂)).card = m := by omega
  exact ⟨⟨hsep1, Finset.subset_inter h1.2.1 h2.2.1, h1.2.2.1.trans Finset.subset_union_left, hc1⟩,
    ⟨hsep2, h1.2.1.trans Finset.subset_union_left, Finset.subset_inter h1.2.2.1 h2.2.2.1, hc2⟩⟩

/-- Crossing property of an order-`m` `(A, B)`-separation against a size-`m` `(A, B)`-linkage. -/
private lemma orderMSep_path_crossing {G : Graph} (hG : G.IsValid) {A B X Y : Finset ℕ} {m : ℕ}
    {P : Fin m → G.XYPath A B}
    (hP_disj : ∀ i j, i ≠ j → ∀ v ∈ (P i).walk.support, v ∉ (P j).walk.support)
    (hsep : IsOrderMSep G A B m X Y) :
    ∃ pos : Fin m → ℕ,
      (∀ i, ∃ h : pos i < (P i).walk.support.length, (P i).walk.support[pos i]'h ∈ X ∩ Y) ∧
      (∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
        k < pos i → (P i).walk.support[k]'hk ∈ X ∧ (P i).walk.support[k]'hk ∉ Y) ∧
      (∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
        pos i < k → (P i).walk.support[k]'hk ∈ Y ∧ (P i).walk.support[k]'hk ∉ X) := by
  classical
  have hhit : ∀ i : Fin m, ∃ k : ℕ, ∃ h : k < (P i).walk.support.length,
      (P i).walk.support[k]'h ∈ X ∩ Y := by
    intro i
    obtain ⟨w, hw, hwS⟩ := (hsep.1.isSeparator hG hsep.2.1 hsep.2.2.1).2
      (P i).start (P i).start_mem (P i).finish (P i).finish_mem (P i).walk (P i).isPath
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨k, hk, hwS⟩
  choose pos hpos_lt hpos_mem using hhit
  -- Each `P i` hits `X ∩ Y` at a UNIQUE index (since `|X ∩ Y| = m` and the `m` paths are disjoint).
  have huniq : ∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
      (P i).walk.support[k]'hk ∈ X ∩ Y → k = pos i := by
    intro i k hk hmem
    let f : Fin m → ℕ := fun j => (P j).walk.support[pos j]'(hpos_lt j)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      exact hP_disj j₁ j₂ hne (f j₁) (List.getElem_mem (hpos_lt j₁)) (heq ▸ List.getElem_mem (hpos_lt j₂))
    have himg : Finset.univ.image f = X ∩ Y :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun j _ => hpos_mem j)
        (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hsep.2.2.2])
    rw [← himg] at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hji : j = i := by
      by_contra hne
      exact hP_disj j i hne (f j) (List.getElem_mem (hpos_lt j)) (hj ▸ List.getElem_mem hk)
    subst hji
    exact (List.Nodup.getElem_inj_iff (P j).isPath.support_nodup).mp hj.symm
  -- Helper: consecutive vertices of `(P i).walk.support` are adjacent in `G`.
  have hstep_adj : ∀ i (k : ℕ) (hk : k + 1 < (P i).walk.support.length),
      G.adj.Adj ((P i).walk.support[k]'(by omega)) ((P i).walk.support[k + 1]'hk) := by
    intro i k hk
    have haux : ∀ {u v : ℕ} (w : G.adj.Walk u v) (k : ℕ) (hk : k + 1 < w.support.length),
        G.adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'hk) := by
      intro u v w
      induction w with
      | nil => intro k hk; simp at hk
      | @cons a b c hab rest ih =>
        intro k hk
        cases k with
        | zero =>
          have h0 : (SimpleGraph.Walk.cons hab rest).support[0]'(by omega) = a := rfl
          have h1 : (SimpleGraph.Walk.cons hab rest).support[1]'hk = b := by
            cases rest <;> rfl
          rw [h0, h1]; exact hab
        | succ k' => exact ih k' (by simpa using hk)
    exact haux (P i).walk k hk
  have hmem_V : ∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
      (P i).walk.support[k]'hk ∈ X ∪ Y := by
    intro i k hk
    rw [hsep.1.1, Finset.mem_range]
    have hstart_lt : (P i).start < G.n :=
      Finset.mem_range.mp (hsep.1.subset_range_left (hsep.2.1 (P i).start_mem))
    -- Walk vertices stay `< G.n`
    have haux : ∀ {u v : ℕ} (w : G.adj.Walk u v), u < G.n → ∀ z ∈ w.support, z < G.n := by
      intro u v w hu
      induction w with
      | nil => intro z hz; simp at hz; exact hz ▸ hu
      | @cons a b c hab _ ih =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hu
        · exact ih (hG.adj_lt hab).2 z hz'
    exact haux (P i).walk hstart_lt _ (List.getElem_mem hk)
  refine ⟨pos, fun i => ⟨hpos_lt i, hpos_mem i⟩, ?_, ?_⟩
  · -- Vertices before `pos i` are in `X \ Y`.
    intro i k hk hlt
    induction k with
    | zero =>
      have h0 : (P i).walk.support[0]'hk = (P i).start := by
        rw [← List.head_eq_getElem_zero]; exact (P i).walk.head_support
      have hX : (P i).walk.support[0]'hk ∈ X := by rw [h0]; exact hsep.2.1 (P i).start_mem
      refine ⟨hX, fun hY => ?_⟩
      have := huniq i 0 hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega
    | succ k' ih =>
      obtain ⟨hk'X, hk'nY⟩ := ih (by omega) (by omega)
      have hadj := hstep_adj i k' hk
      rcases Finset.mem_union.mp (hmem_V i (k' + 1) hk) with hX | hY
      · exact ⟨hX, fun hY => by have := huniq i (k' + 1) hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega⟩
      · exfalso
        by_cases hX : (P i).walk.support[k' + 1]'hk ∈ X
        · have := huniq i (k' + 1) hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega
        · exact hsep.1.2 _ (Finset.mem_sdiff.mpr ⟨hk'X, hk'nY⟩) _
            (Finset.mem_sdiff.mpr ⟨hY, hX⟩) hadj
  · -- Vertices after `pos i` are in `Y \ X` (downward induction from the end of `(P i).walk.support`).
    intro i k hk hgt
    suffices hdown : ∀ (d : ℕ) (k : ℕ) (hk : k < (P i).walk.support.length),
        pos i < k → (P i).walk.support.length - 1 - k = d →
        (P i).walk.support[k]'hk ∈ Y ∧ (P i).walk.support[k]'hk ∉ X from
      hdown ((P i).walk.support.length - 1 - k) k hk hgt rfl
    intro d
    induction d with
    | zero =>
      intro k hk hgt hd
      have hlast : k = (P i).walk.support.length - 1 := by omega
      have hfin : (P i).walk.support[k]'hk = (P i).finish := by
        have hgl := (P i).walk.getLast_support
        rw [List.getLast_eq_getElem] at hgl
        exact (show (P i).walk.support[k]'hk =
            (P i).walk.support[(P i).walk.support.length - 1]'(by omega) by congr 1).trans hgl
      have hY : (P i).walk.support[k]'hk ∈ Y := by rw [hfin]; exact hsep.2.2.1 (P i).finish_mem
      exact ⟨hY, fun hX => by have := huniq i k hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega⟩
    | succ d ih =>
      intro k hk hgt hd
      have hk1 : k + 1 < (P i).walk.support.length := by omega
      obtain ⟨hY1, hnX1⟩ := ih (k + 1) hk1 (by omega) (by omega)
      have hadj := hstep_adj i k hk1
      rcases Finset.mem_union.mp (hmem_V i k hk) with hX | hY
      · exfalso
        by_cases hY : (P i).walk.support[k]'hk ∈ Y
        · have := huniq i k hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega
        · exact hsep.1.2 _ (Finset.mem_sdiff.mpr ⟨hX, hY⟩) _
            (Finset.mem_sdiff.mpr ⟨hY1, hnX1⟩) hadj
      · exact ⟨hY, fun hX => by have := huniq i k hk (Finset.mem_inter.mpr ⟨hX, hY⟩); omega⟩

/-- **Leaf and Seymour (2015), `3.2` (Maximal chain of order-`m` separations):**
Given a valid graph `G`, subsets `A, B ⊆ V(G)` of size `m`, and an `(A, B)`-linkage `P` of size `m`
such that deleting any edge of `P` destroys all size-`m` `(A, B)`-linkages in `G`, there is a chain
of order-`m` `(A, B)`-separations `(L t, R t)` (`t : Fin (r + 1)`) that is monotone in `t`, crosses
each path `P i` at a unique index `pos i t` (with earlier vertices in `L t \ R t` and later vertices
in `R t \ L t`), and whose boundaries `L t ∩ R t` cover every vertex of `⋃ i, (P i).walk.support`. -/
public theorem ls15_3_2 {G : Graph} (hG : G.IsValid) {A B : Finset ℕ} {m : ℕ}
    (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n)
    (hA_card : A.card = m) (hB_card : B.card = m)
    (P : Fin m → G.XYPath A B)
    (hP_disj : ∀ i j, i ≠ j → ∀ v ∈ (P i).walk.support, v ∉ (P j).walk.support)
    (hcrit : ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < (P i).walk.support.length),
      ¬ (deleteEdgeGraph G ((P i).walk.support[k]'(by omega)) ((P i).walk.support[k + 1]'hk)).HasDisjointPaths A B m) :
    ∃ (r : ℕ) (L R : Fin (r + 1) → Finset ℕ) (pos : Fin m → Fin (r + 1) → ℕ),
      (∀ t, G.IsSeparation (L t) (R t) ∧ A ⊆ L t ∧ B ⊆ R t ∧ (L t ∩ R t).card = m) ∧
      (∀ t₁ t₂ : Fin (r + 1), t₁ ≤ t₂ → L t₁ ⊆ L t₂ ∧ R t₂ ⊆ R t₁) ∧
      (∀ i t, ∃ h : pos i t < (P i).walk.support.length, (P i).walk.support[pos i t]'h ∈ L t ∩ R t) ∧
      (∀ i t (k : ℕ) (hk : k < (P i).walk.support.length),
        k < pos i t → (P i).walk.support[k]'hk ∈ L t ∧ (P i).walk.support[k]'hk ∉ R t) ∧
      (∀ i t (k : ℕ) (hk : k < (P i).walk.support.length),
        pos i t < k → (P i).walk.support[k]'hk ∈ R t ∧ (P i).walk.support[k]'hk ∉ L t) ∧
      (∀ i v, v ∈ (P i).walk.support → ∃ t : Fin (r + 1), v ∈ L t ∩ R t) := by
  classical
  have hlink : G.HasDisjointPaths A B m := ⟨P, hP_disj⟩
  let V := Finset.range G.n
  -- Endpoints `(A, V)` and `(V, B)` are order-`m` separations.
  have hAV : IsOrderMSep G A B m A V := by
    refine ⟨⟨Finset.union_eq_right.mpr hA, fun u hu =>
      absurd (hA (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2⟩,
      Finset.Subset.refl _, hB, ?_⟩
    rw [Finset.inter_eq_left.mpr hA, hA_card]
  have hVB : IsOrderMSep G A B m V B := by
    refine ⟨⟨Finset.union_eq_left.mpr hB, fun _ _ v hv =>
      absurd (hB (Finset.mem_sdiff.mp hv).1) (Finset.mem_sdiff.mp hv).2⟩,
      hA, Finset.Subset.refl _, ?_⟩
    rw [Finset.inter_eq_right.mpr hB, hB_card]
  -- Potential function `Φ (X, Y) = X.card + (V.card - Y.card) ≤ 2 * G.n` is strictly increasing on strict steps.
  let Φ : Finset ℕ × Finset ℕ → ℕ := fun p => p.1.card + (V.card - p.2.card)
  have hΦ_le : ∀ X Y, IsOrderMSep G A B m X Y → Φ (X, Y) ≤ 2 * G.n := by
    intro X Y h
    have h1 : X.card ≤ G.n := by simpa [V] using Finset.card_le_card h.1.subset_range_left
    have hV : V.card = G.n := Finset.card_range G.n
    dsimp [Φ]; omega
  have hΦ_lt : ∀ X₁ Y₁ X₂ Y₂, IsOrderMSep G A B m X₁ Y₁ → IsOrderMSep G A B m X₂ Y₂ →
      X₁ ⊆ X₂ → Y₂ ⊆ Y₁ → (X₁, Y₁) ≠ (X₂, Y₂) → Φ (X₁, Y₁) < Φ (X₂, Y₂) := by
    intro X₁ Y₁ X₂ Y₂ h1 h2 hX hY hne
    have hY1_le : Y₁.card ≤ V.card := Finset.card_le_card h1.1.subset_range_right
    have hY2_le : Y₂.card ≤ Y₁.card := Finset.card_le_card hY
    have hX_le : X₁.card ≤ X₂.card := Finset.card_le_card hX
    dsimp [Φ]
    by_cases hXeq : X₁ = X₂
    · have hYne : Y₁ ≠ Y₂ := fun h => hne (Prod.ext hXeq h)
      have hYlt : Y₂.card < Y₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hY, hYne.symm⟩)
      omega
    · have hXlt : X₁.card < X₂.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hXeq⟩)
      omega
  -- A strictly increasing chain from `(A, V)` to `(V, B)` has length bounded by `2 * G.n + 1`.
  let GoodChain (C : List (Finset ℕ × Finset ℕ)) : Prop :=
    C ≠ [] ∧
    (∀ p ∈ C, IsOrderMSep G A B m p.1 p.2) ∧
    (∀ (t : ℕ) (ht : t + 1 < C.length),
      (C[t]'(by omega)).1 ⊆ (C[t + 1]'ht).1 ∧ (C[t + 1]'ht).2 ⊆ (C[t]'(by omega)).2 ∧
      C[t]'(by omega) ≠ C[t + 1]'ht) ∧
    C.head? = some (A, V) ∧ C.getLast? = some (V, B)
  have hchain_len : ∀ C, GoodChain C → C.length ≤ 2 * G.n + 1 := by
    intro C hC
    have hmono : ∀ (t : ℕ) (ht : t < C.length), t ≤ Φ (C[t]'ht) := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t' ih =>
        intro ht
        have hstep := hC.2.2.1 t' ht
        have hlt := hΦ_lt _ _ _ _ (hC.2.1 _ (List.getElem_mem _)) (hC.2.1 _ (List.getElem_mem _))
          hstep.1 hstep.2.1 hstep.2.2
        have hprev := ih (by omega)
        dsimp only [Φ] at hlt hprev ⊢
        omega
    have hpos : 0 < C.length := List.length_pos_iff.mpr hC.1
    have h1 := hmono (C.length - 1) (by omega)
    have h2 := hΦ_le _ _ (hC.2.1 _ (List.getElem_mem (show C.length - 1 < C.length by omega)))
    dsimp only [Φ] at h1 h2
    omega
  -- Existence of a GoodChain.
  have hex_chain : ∃ C, GoodChain C := by
    by_cases hEq : (A, V) = (V, B)
    · refine ⟨[(A, V)], List.cons_ne_nil _ _, fun p hp => by simp at hp; exact hp ▸ hAV,
        fun t ht => by simp at ht, rfl, ?_⟩
      simp [hEq]
    · refine ⟨[(A, V), (V, B)], List.cons_ne_nil _ _, fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl; exact hAV; exact hVB,
        fun t ht => by
          have ht0 : t = 0 := by simp at ht; omega
          subst ht0; exact ⟨hA, hB, hEq⟩,
        rfl, rfl⟩
  -- Maximize `C.length` among all `GoodChain C` to obtain a maximal chain!
  have hmax_chain : ∃ C, GoodChain C ∧ ∀ C', GoodChain C' → C'.length ≤ C.length := by
    obtain ⟨C₀, hC₀⟩ := hex_chain
    suffices hup : ∀ d C, GoodChain C → 2 * G.n + 1 - C.length ≤ d →
        ∃ Cmax, GoodChain Cmax ∧ ∀ C', GoodChain C' → C'.length ≤ Cmax.length from
      hup (2 * G.n + 1) C₀ hC₀ (Nat.sub_le _ _)
    intro d
    induction d with
    | zero =>
      intro C hC hle
      exact ⟨C, hC, fun C' hC' => by have := hchain_len C' hC'; omega⟩
    | succ d ih =>
      intro C hC hle
      by_cases hbest : ∀ C', GoodChain C' → C'.length ≤ C.length
      · exact ⟨C, hC, hbest⟩
      · push Not at hbest
        obtain ⟨C', hC', hlt⟩ := hbest
        exact ih C' hC' (by have := hchain_len C' hC'; omega)
  obtain ⟨C, hC, hCmax⟩ := hmax_chain
  -- Maximality implies no strictly intermediate order-`m` separation exists between adjacent entries.
  have hno_mid : ∀ (s : ℕ) (hs : s + 1 < C.length) (X Y : Finset ℕ),
      IsOrderMSep G A B m X Y →
      (C[s]'(by omega)).1 ⊆ X → Y ⊆ (C[s]'(by omega)).2 → (C[s]'(by omega)) ≠ (X, Y) →
      X ⊆ (C[s + 1]'hs).1 → (C[s + 1]'hs).2 ⊆ Y → (X, Y) ≠ (C[s + 1]'hs) → False := by
    intro s hs X Y hXY h1X h1Y h1ne h2X h2Y h2ne
    let C' := C.take (s + 1) ++ (X, Y) :: C.drop (s + 1)
    have hlenC' : C'.length = C.length + 1 := by
      simp only [C', List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    have hC'_good : GoodChain C' := by
      have hget : ∀ (t : ℕ) (ht : t < C'.length),
          (∀ hts : t ≤ s, C'[t]'ht = C[t]'(by omega)) ∧
          (t = s + 1 → C'[t]'ht = (X, Y)) ∧
          (∀ hts : s + 1 < t, C'[t]'ht = C[t - 1]'(by omega)) := by
        intro t ht
        have htl : (C.take (s + 1)).length = s + 1 := by simp [List.length_take]; omega
        refine ⟨fun hts => ?_, fun hts => ?_, fun hts => ?_⟩
        · dsimp only [C']
          rw [List.getElem_append_left (by omega), List.getElem_take]
        · subst hts
          dsimp only [C']
          rw [List.getElem_append_right (by omega)]
          simp [htl]
        · dsimp only [C']
          rw [List.getElem_append_right (by omega)]
          have hk : t - (C.take (s + 1)).length = (t - s - 2) + 1 := by omega
          have hstep : ((X, Y) :: C.drop (s + 1))[t - (C.take (s + 1)).length]'(by
              simp only [List.length_cons, List.length_drop]; omega) =
              ((X, Y) :: C.drop (s + 1))[(t - s - 2) + 1]'(by
                simp only [List.length_cons, List.length_drop]; omega) := by
            congr 1
          rw [hstep, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
      refine ⟨by intro h; rw [h] at hlenC'; simp at hlenC', ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [C', List.mem_append, List.mem_cons] at hp
        rcases hp with h | rfl | h
        · exact hC.2.1 p (List.mem_of_mem_take h)
        · exact hXY
        · exact hC.2.1 p (List.mem_of_mem_drop h)
      · intro t ht
        by_cases h1 : t < s
        · rw [(hget t (by omega)).1 (by omega), (hget (t + 1) ht).1 (by omega)]
          exact hC.2.2.1 t (by omega)
        · by_cases h2 : t = s
          · subst h2
            rw [(hget t (by omega)).1 le_rfl, (hget (t + 1) ht).2.1 rfl]
            exact ⟨h1X, h1Y, h1ne⟩
          · by_cases h3 : t = s + 1
            · subst h3
              rw [(hget (s + 1) (by omega)).2.1 rfl, (hget (s + 2) ht).2.2 (by omega)]
              simpa using ⟨h2X, h2Y, h2ne⟩
            · rw [(hget t (by omega)).2.2 (by omega), (hget (t + 1) ht).2.2 (by omega)]
              have := hC.2.2.1 (t - 1) (by omega)
              simpa [show t - 1 + 1 = t by omega, show t + 1 - 1 = t by omega] using this
      · have h0 : C.take (s + 1) ≠ [] := by
          intro h; have h1 := congrArg List.length h
          rw [List.length_take, List.length_nil] at h1; omega
        dsimp only [C']
        rw [List.head?_append_of_ne_nil _ h0]
        cases C with
        | nil => exact absurd rfl hC.1
        | cons a tl => simpa using hC.2.2.2.1
      · have hdrop_ne : C.drop (s + 1) ≠ [] := by
          intro h; have h1 := congrArg List.length h
          rw [List.length_drop, List.length_nil] at h1; omega
        dsimp only [C']
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hdrop_ne]
        have hdrop_last : (C.drop (s + 1)).getLast? = C.getLast? := by
          rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
          have hdlen : (C.drop (s + 1)).length = C.length - (s + 1) := List.length_drop
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem_drop]
          congr 2; omega
        rw [hdrop_last]
        exact hC.2.2.2.2
    have := hCmax C' hC'_good
    omega
  -- Now convert `C` into `Fin (r + 1)` indexing and verify all 6 conclusions!
  have hCpos : 0 < C.length := List.length_pos_iff.mpr hC.1
  let r := C.length - 1
  have hr_eq : r + 1 = C.length := by omega
  let L : Fin (r + 1) → Finset ℕ := fun t => (C[t.1]'(by omega)).1
  let R : Fin (r + 1) → Finset ℕ := fun t => (C[t.1]'(by omega)).2
  have hLR_sep : ∀ t : Fin (r + 1), IsOrderMSep G A B m (L t) (R t) := fun t =>
    hC.2.1 _ (List.getElem_mem _)
  have hLR_mono : ∀ t₁ t₂ : Fin (r + 1), t₁ ≤ t₂ → L t₁ ⊆ L t₂ ∧ R t₂ ⊆ R t₁ := by
    intro t₁ t₂ hle
    suffices hstep : ∀ d (a : ℕ) (ha : a + d < r + 1),
        L ⟨a, by omega⟩ ⊆ L ⟨a + d, ha⟩ ∧ R ⟨a + d, ha⟩ ⊆ R ⟨a, by omega⟩ by
      have := hstep (t₂.1 - t₁.1) t₁.1 (by omega)
      have heq1 : (⟨t₁.1, by omega⟩ : Fin (r + 1)) = t₁ := Fin.ext rfl
      have heq2 : (⟨t₁.1 + (t₂.1 - t₁.1), by omega⟩ : Fin (r + 1)) = t₂ := Fin.ext (by dsimp; omega)
      rwa [heq1, heq2] at this
    intro d
    induction d with
    | zero => intro a ha; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    | succ d ih =>
      intro a ha
      obtain ⟨hL1, hR1⟩ := ih a (by omega)
      have hst := hC.2.2.1 (a + d) (by omega)
      exact ⟨hL1.trans hst.1, hst.2.1.trans hR1⟩
  have hL0 : L ⟨0, by omega⟩ = A := by
    have hh := hC.2.2.2.1
    rw [List.head?_eq_getElem?] at hh
    simp only [List.getElem?_eq_getElem hCpos, Option.some.injEq] at hh
    exact congrArg Prod.fst hh
  have hR0 : R ⟨0, by omega⟩ = V := by
    have hh := hC.2.2.2.1
    rw [List.head?_eq_getElem?] at hh
    simp only [List.getElem?_eq_getElem hCpos, Option.some.injEq] at hh
    exact congrArg Prod.snd hh
  have hLr : L ⟨r, by omega⟩ = V := by
    have hl := hC.2.2.2.2
    rw [List.getLast?_eq_getElem?] at hl
    simp only [List.getElem?_eq_getElem (show C.length - 1 < C.length by omega), Option.some.injEq] at hl
    exact congrArg Prod.fst hl
  -- Crossing positions for every `t : Fin (r + 1)`.
  have hcross : ∀ t : Fin (r + 1), ∃ pos : Fin m → ℕ,
      (∀ i, ∃ h : pos i < (P i).walk.support.length, (P i).walk.support[pos i]'h ∈ L t ∩ R t) ∧
      (∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
        k < pos i → (P i).walk.support[k]'hk ∈ L t ∧ (P i).walk.support[k]'hk ∉ R t) ∧
      (∀ i (k : ℕ) (hk : k < (P i).walk.support.length),
        pos i < k → (P i).walk.support[k]'hk ∈ R t ∧ (P i).walk.support[k]'hk ∉ L t) :=
    fun t => orderMSep_path_crossing hG hP_disj (hLR_sep t)
  choose posT hpos_mem hpos_lt hpos_gt using hcross
  let pos : Fin m → Fin (r + 1) → ℕ := fun i t => posT t i
  -- Key coverage claim: every vertex `v ∈ (P i).walk.support` lies in `L t ∩ R t` for some `t`.
  have hcover : ∀ i v, v ∈ (P i).walk.support → ∃ t : Fin (r + 1), v ∈ L t ∩ R t := by
    intro i v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    -- Case `k = 0`: start vertex is in `A = L 0 ∩ R 0`.
    cases k with
    | zero =>
      have h0 : (P i).walk.support[0]'hk = (P i).start := by
        rw [← List.head_eq_getElem_zero]; exact (P i).walk.head_support
      refine ⟨⟨0, by omega⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [hL0, h0]; exact (P i).start_mem
      · rw [hR0, h0]; exact hA (P i).start_mem
    | succ k' =>
      -- Edge `(u, v)` along `P i` at indices `k', k' + 1`.
      let u := (P i).walk.support[k']'(by omega)
      let v' := (P i).walk.support[k' + 1]'hk
      let Ge := deleteEdgeGraph G u v'
      have hGe_valid : Ge.IsValid := deleteEdgeGraph_isValid hG u v'
      have hno_link : ¬ Ge.HasDisjointPaths A B m := hcrit i k' hk
      -- By `Graph.menger`, `Ge` has an `(A, B)`-separator `S` of size `< m`.
      have hex_S : ∃ S : Finset ℕ, Ge.IsSeparator A B S ∧ S.card < m := by
        by_contra hno
        push Not at hno
        exact hno_link ((Graph.menger hGe_valid hA).mpr hno)
      obtain ⟨S, hS_sep, hS_lt⟩ := hex_S
      -- `S` must miss `P i` (all other `m - 1` paths stay valid in `Ge`!).
      have hPi_miss : ∀ w ∈ (P i).walk.support, w ∉ S := by
        -- For every `j ≠ i`, `(P j).walk` does not contain `u` or `v'`, so it is a walk in `Ge`,
        -- hence `S` must hit `P j`! Since `S.card < m`, `S` has size `m - 1` and misses `P i`!
        have hhit_ne : ∀ j : Fin m, j ≠ i → ∃ w ∈ (P j).walk.support, w ∈ S := by
          intro j hji
          have hwalk_Ge : ∃ q : Ge.adj.Walk (P j).start (P j).finish,
              q.support = (P j).walk.support := by
            have hno_uv : ∀ w ∈ (P j).walk.support, w ≠ u ∧ w ≠ v' := fun w hw =>
              ⟨fun h => hP_disj j i hji w hw (h ▸ List.getElem_mem _),
               fun h => hP_disj j i hji w hw (h ▸ List.getElem_mem hk)⟩
            have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b),
                (∀ w ∈ p.support, w ≠ u ∧ w ≠ v') →
                ∃ q : Ge.adj.Walk a b, q.support = p.support := by
              intro a b p hp
              induction p with
              | nil => exact ⟨.nil, rfl⟩
              | @cons a b c hab _ ih =>
                obtain ⟨q, hq⟩ := ih fun w hw => hp w (List.mem_cons_of_mem _ hw)
                have ha_ne := hp a (by simp)
                have hadj' : Ge.adj.Adj a b := deleteEdgeGraph_adj_iff.mpr
                  ⟨hab, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact ha_ne.1 rfl; exact ha_ne.2 rfl⟩
                exact ⟨.cons hadj' q, by simp [hq]⟩
            exact haux (P j).walk hno_uv
          obtain ⟨q, hq⟩ := hwalk_Ge
          obtain ⟨w, hw, hwS⟩ := (Graph.isSeparator_iff_walk.mp hS_sep).2
            (P j).start (P j).start_mem (P j).finish (P j).finish_mem q
          exact ⟨w, hq ▸ hw, hwS⟩
        choose f hf_supp hf_S using hhit_ne
        let others : Finset (Fin m) := Finset.univ.erase i
        have hinj : Set.InjOn (fun j : {j // j ∈ others} => f j.1 (Finset.ne_of_mem_erase j.2))
            others.attach := by
          intro j₁ _ j₂ _ heq
          by_contra hne
          dsimp only at heq
          have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
          exact hP_disj j₁.1 j₂.1 hne' _ (hf_supp j₁.1 _) (heq ▸ hf_supp j₂.1 _)
        have hS_eq : others.attach.image (fun j => f j.1 (Finset.ne_of_mem_erase j.2)) = S := by
          refine Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr fun j _ => hf_S j.1 _) ?_
          rw [Finset.card_image_of_injOn hinj, Finset.card_attach,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        intro w hw hwS
        rw [← hS_eq] at hwS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwS
        exact hP_disj j.1 i (Finset.ne_of_mem_erase j.2) _ (hf_supp j.1 _) hw
      -- Build the separation `(Le', Re')` of `Ge` from `S` via reachability from `A \ S` in `Ge[V \ S]`.
      let Le' : Finset ℕ := S ∪ V.filter fun w =>
        ∃ (hwV : w < G.n) (hwS : w ∉ S), ∃ a : ℕ, ∃ (ha : a ∈ A \ S),
          (Ge.adj.induce {z : ℕ | z < G.n ∧ z ∉ S}).Reachable
            ⟨a, Finset.mem_range.mp (hA (Finset.mem_sdiff.mp ha).1), (Finset.mem_sdiff.mp ha).2⟩
            ⟨w, hwV, hwS⟩
      let Re' : Finset ℕ := S ∪ (V \ Le')
      have hLe'_sub : Le' ⊆ V := Finset.union_subset hS_sep.1 (Finset.filter_subset _ _)
      have hRe'_sub : Re' ⊆ V := Finset.union_subset hS_sep.1 Finset.sdiff_subset
      have hLe'_inter_Re' : Le' ∩ Re' = S := by
        ext w
        simp only [Re', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwL, hwS | ⟨_, hwnL⟩⟩
          · exact hwS
          · exact absurd hwL hwnL
        · intro hwS
          exact ⟨Finset.mem_union_left _ hwS, Or.inl hwS⟩
      have hLe'_union_Re' : Le' ∪ Re' = V := by
        ext w
        simp only [Re', Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | h | ⟨h, _⟩)
          · exact hLe'_sub h
          · exact hS_sep.1 h
          · exact h
        · intro hwV
          by_cases hwL : w ∈ Le'
          · exact Or.inl hwL
          · exact Or.inr (Or.inr ⟨hwV, hwL⟩)
      have hA_Le' : A ⊆ Le' := by
        intro a ha
        by_cases haS : a ∈ S
        · exact Finset.mem_union_left _ haS
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA ha, ?_⟩)
          exact ⟨Finset.mem_range.mp (hA ha), haS, a, Finset.mem_sdiff.mpr ⟨ha, haS⟩,
            SimpleGraph.Reachable.refl _⟩
      have hB_Re' : B ⊆ Re' := by
        intro b hb
        by_cases hbS : b ∈ S
        · exact Finset.mem_union_left _ hbS
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB hb, fun hbL => ?_⟩)
          rcases Finset.mem_union.mp hbL with hbS' | hbF
          · exact hbS hbS'
          · rcases (Finset.mem_filter.mp hbF).2 with ⟨_, _, a, ha, hreach⟩
            exact (Graph.isSeparator_iff_not_reachable hGe_valid hA hB).mp hS_sep |>.2
              a ha b (Finset.mem_sdiff.mpr ⟨hb, hbS⟩) hreach
      have hGe_noedge : ∀ x ∈ Le' \ Re', ∀ y ∈ Re' \ Le', ¬ Ge.adj.Adj x y := by
        intro x hx y hy hxy
        have hxL : x ∈ Le' := (Finset.mem_sdiff.mp hx).1
        have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
        have hyS : y ∉ S := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ h)
        have hyV : y ∈ V := hRe'_sub (Finset.mem_sdiff.mp hy).1
        have hxF := (Finset.mem_union.mp hxL).resolve_left hxS
        rcases (Finset.mem_filter.mp hxF).2 with ⟨hxV, _, a, ha, hreach⟩
        have hstep : (Ge.adj.induce {z : ℕ | z < G.n ∧ z ∉ S}).Adj ⟨x, hxV, hxS⟩
            ⟨y, Finset.mem_range.mp hyV, hyS⟩ := hxy
        have hyL : y ∈ Le' := Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hyV, Finset.mem_range.mp hyV, hyS, a, ha, hreach.trans hstep.reachable⟩)
        exact (Finset.mem_sdiff.mp hy).2 hyL
      -- Verify `v' ∈ Re' \ Le'` (since the suffix of `P i` from `v'` to `(P i).finish` lives in `Ge[V \ S]`).
      have hv'_notS : v' ∉ S := hPi_miss v' (List.getElem_mem hk)
      have hv'_V : v' ∈ V := by
        rw [Finset.mem_range]
        have hst : (P i).start < G.n := Finset.mem_range.mp (hA (P i).start_mem)
        have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b), a < G.n → ∀ w ∈ p.support, w < G.n := by
          intro a b p ha
          induction p with
          | nil => intro w hw; simp at hw; exact hw ▸ ha
          | @cons a b c hab _ ih =>
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ha
            · exact ih (hG.adj_lt hab).2 w hw'
        exact haux (P i).walk hst v' (List.getElem_mem hk)
      have hv'_notL : v' ∉ Le' := by
        intro hvL
        have hvF := (Finset.mem_union.mp hvL).resolve_left hv'_notS
        rcases (Finset.mem_filter.mp hvF).2 with ⟨_, _, a, ha, hreach⟩
        -- Build a walk in `Ge[V \ S]` from `v'` to `(P i).finish` using the suffix of `(P i).walk.support`!
        have hsuff : (Ge.adj.induce {z : ℕ | z < G.n ∧ z ∉ S}).Reachable
            ⟨v', Finset.mem_range.mp hv'_V, hv'_notS⟩
            ⟨(P i).finish, Finset.mem_range.mp (hB (P i).finish_mem),
              hPi_miss _ (P i).walk.end_mem_support⟩ := by
          -- Every step at index `j ≥ k' + 1` on `(P i).walk.support` avoids `u` (by `Nodup`), hence is in `Ge`!
          have hstep_adj : ∀ (j : ℕ) (hj : j + 1 < (P i).walk.support.length),
              G.adj.Adj ((P i).walk.support[j]'(by omega)) ((P i).walk.support[j + 1]'hj) := by
            have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b) (j : ℕ) (hj : j + 1 < w.support.length),
                G.adj.Adj (w.support[j]'(by omega)) (w.support[j + 1]'hj) := by
              intro a b w
              induction w with
              | nil => intro j hj; simp at hj
              | @cons a b c hab rest ih =>
                intro j hj
                cases j with
                | zero =>
                  have h0 : (SimpleGraph.Walk.cons hab rest).support[0]'(by omega) = a := rfl
                  have h1 : (SimpleGraph.Walk.cons hab rest).support[1]'hj = b := by cases rest <;> rfl
                  rw [h0, h1]; exact hab
                | succ j' => exact ih j' (by simpa using hj)
            exact haux (P i).walk
          have hdown : ∀ (d : ℕ) (j : ℕ) (hj : j < (P i).walk.support.length),
              k' + 1 ≤ j → (P i).walk.support.length - 1 - j = d →
              ∀ (hjV : (P i).walk.support[j]'hj < G.n) (hjS : (P i).walk.support[j]'hj ∉ S),
              (Ge.adj.induce {z : ℕ | z < G.n ∧ z ∉ S}).Reachable
                ⟨(P i).walk.support[j]'hj, hjV, hjS⟩
                ⟨(P i).finish, Finset.mem_range.mp (hB (P i).finish_mem),
                  hPi_miss _ (P i).walk.end_mem_support⟩ := by
            intro d
            induction d with
            | zero =>
              intro j hj _ hd hjV hjS
              have hjeq : (P i).walk.support[j]'hj = (P i).finish := by
                have hgl := (P i).walk.getLast_support
                rw [List.getLast_eq_getElem] at hgl
                have hlast : j = (P i).walk.support.length - 1 := by omega
                exact (show (P i).walk.support[j]'hj =
                  (P i).walk.support[(P i).walk.support.length - 1]'(by omega) by congr 1).trans hgl
              have hsub : (⟨(P i).walk.support[j]'hj, hjV, hjS⟩ : {z : ℕ // z < G.n ∧ z ∉ S}) =
                  ⟨(P i).finish, Finset.mem_range.mp (hB (P i).finish_mem),
                    hPi_miss _ (P i).walk.end_mem_support⟩ := Subtype.ext hjeq
              rw [hsub]
            | succ d ih =>
              intro j hj hkj hd hjV hjS
              have hj1 : j + 1 < (P i).walk.support.length := by omega
              have hadjG := hstep_adj j hj1
              have hj_ne_u : (P i).walk.support[j]'hj ≠ u := fun heq => by
                have := (List.Nodup.getElem_inj_iff (P i).isPath.support_nodup).mp heq; omega
              have hj1_ne_u : (P i).walk.support[j + 1]'hj1 ≠ u := fun heq => by
                have := (List.Nodup.getElem_inj_iff (P i).isPath.support_nodup).mp heq; omega
              have hadjGe : Ge.adj.Adj ((P i).walk.support[j]'hj) ((P i).walk.support[j + 1]'hj1) :=
                deleteEdgeGraph_adj_iff.mpr ⟨hadjG, by
                  rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hj_ne_u h1; exact hj1_ne_u h2⟩
              have hj1V : (P i).walk.support[j + 1]'hj1 < G.n := (hG.adj_lt hadjG).2
              have hj1S : (P i).walk.support[j + 1]'hj1 ∉ S := hPi_miss _ (List.getElem_mem hj1)
              have hstep : (Ge.adj.induce {z : ℕ | z < G.n ∧ z ∉ S}).Adj
                  ⟨(P i).walk.support[j]'hj, hjV, hjS⟩
                  ⟨(P i).walk.support[j + 1]'hj1, hj1V, hj1S⟩ := hadjGe
              exact hstep.reachable.trans (ih (j + 1) hj1 (by omega) (by omega) hj1V hj1S)
          exact hdown ((P i).walk.support.length - 1 - (k' + 1)) (k' + 1) hk le_rfl rfl
            (Finset.mem_range.mp hv'_V) hv'_notS
        exact (Graph.isSeparator_iff_not_reachable hGe_valid hA hB).mp hS_sep |>.2
          a ha (P i).finish (Finset.mem_sdiff.mpr ⟨(P i).finish_mem, hPi_miss _ (P i).walk.end_mem_support⟩)
          (hreach.trans hsuff)
      -- Now form `(C⁺, D⁺) := (insert v' Le', Re')` — an order-`m` separation of `G` with `v' ∈ C⁺ ∩ D⁺`!
      let Cp : Finset ℕ := insert v' Le'
      let Dp : Finset ℕ := Re'
      have hv'_Re' : v' ∈ Re' := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv'_V, hv'_notL⟩)
      have hCpDp : IsOrderMSep G A B m Cp Dp := by
        have hsepG : G.IsSeparation Cp Dp := by
          refine ⟨?_, ?_⟩
          · ext w
            simp only [Cp, Dp, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ((rfl | h) | h)
              · exact hv'_V
              · exact hLe'_sub h
              · exact hRe'_sub h
            · intro hwV
              have hwV' : w ∈ Le' ∪ Re' := by rw [hLe'_union_Re']; exact hwV
              rcases Finset.mem_union.mp hwV' with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · intro x hx y hy hxy
            simp only [Cp, Dp, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx hy
            have hx_L : x ∈ Le' := hx.1.resolve_left (fun h => hx.2 (h ▸ hv'_Re'))
            have hxv' : x ≠ v' := fun h => hx.2 (h ▸ hv'_Re')
            have hyv' : y ≠ v' := hy.2.1
            have hxy_Ge : Ge.adj.Adj x y := deleteEdgeGraph_adj_iff.mpr
              ⟨hxy, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hyv' h2; exact hxv' h1⟩
            exact hGe_noedge x (Finset.mem_sdiff.mpr ⟨hx_L, hx.2⟩) y
              (Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩) hxy_Ge
        have hinter : Cp ∩ Dp = insert v' S := by
          ext w
          simp only [Cp, Dp, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hwL, hwR⟩
            · exact Or.inl rfl
            · exact Or.inr (hLe'_inter_Re' ▸ Finset.mem_inter.mpr ⟨hwL, hwR⟩)
          · rintro (rfl | hwS)
            · exact ⟨Or.inl rfl, hv'_Re'⟩
            · exact ⟨Or.inr (Finset.mem_union_left _ hwS), Finset.mem_union_left _ hwS⟩
        have hcard_le : (Cp ∩ Dp).card ≤ m := by
          rw [hinter, Finset.card_insert_of_notMem hv'_notS]; omega
        have hcard_ge : m ≤ (Cp ∩ Dp).card :=
          Graph.card_le_of_disjointPaths_and_separator hlink
            (hsepG.isSeparator hG (hA_Le'.trans (Finset.subset_insert _ _)) hB_Re')
        exact ⟨hsepG, hA_Le'.trans (Finset.subset_insert _ _), hB_Re', by omega⟩
      -- Pick the smallest `t : Fin (r + 1)` with `v' ∈ L t`.
      let Tset : Finset (Fin (r + 1)) := Finset.univ.filter fun t => v' ∈ L t
      have hTne : Tset.Nonempty := ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hLr]; exact hv'_V⟩⟩
      let t₀ : Fin (r + 1) := Tset.min' hTne
      have ht₀_L : v' ∈ L t₀ := (Finset.mem_filter.mp (Finset.min'_mem Tset hTne)).2
      by_cases ht₀0 : t₀.1 = 0
      · have heq0 : t₀ = ⟨0, by omega⟩ := Fin.ext ht₀0
        refine ⟨t₀, Finset.mem_inter.mpr ⟨ht₀_L, ?_⟩⟩
        rw [heq0, hR0]; exact hv'_V
      · -- `t₀ = s + 1`: `v' ∉ L s` (hence `v' ∈ R s`); by maximality of the chain, `v' ∈ R t₀`!
        let s : Fin (r + 1) := ⟨t₀.1 - 1, by omega⟩
        have hs_lt : s < t₀ := by show t₀.1 - 1 < t₀.1; omega
        have hv'_notLs : v' ∉ L s := fun h => by
          have hmem : s ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          have := Finset.min'_le Tset s hmem
          have : t₀.1 ≤ s.1 := this
          dsimp [s] at this; omega
        have hv'_Rs : v' ∈ R s := by
          have : v' ∈ L s ∪ R s := by rw [(hLR_sep s).1.1]; exact hv'_V
          exact (Finset.mem_union.mp this).resolve_left hv'_notLs
        by_contra hno
        have hv'_notRt₀ : v' ∉ R t₀ := fun h => hno ⟨t₀, Finset.mem_inter.mpr ⟨ht₀_L, h⟩⟩
        -- Form the strictly intermediate separation `(X, Y) = (L s ∪ (L t₀ ∩ Cp), R s ∩ (R t₀ ∪ Dp))`!
        have hstep1 := (isOrderMSep_submod hG hlink (hLR_sep t₀) hCpDp).1
        have hstep2 := (isOrderMSep_submod hG hlink (hLR_sep s) hstep1).2
        let X := L s ∪ (L t₀ ∩ Cp)
        let Y := R s ∩ (R t₀ ∪ Dp)
        have hmono_st := hLR_mono s t₀ (le_of_lt hs_lt)
        have hv'_X : v' ∈ X := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht₀_L, Finset.mem_insert_self _ _⟩)
        have hv'_Y : v' ∈ Y := Finset.mem_inter.mpr ⟨hv'_Rs, Finset.mem_union_right _ hv'_Re'⟩
        have h1ne : (C[s.1]'(by omega)) ≠ (X, Y) := fun h => by
          have hXeq : L s = X := congrArg Prod.fst h
          exact hv'_notLs (hXeq ▸ hv'_X)
        have h2ne : (X, Y) ≠ (C[s.1 + 1]'(by omega)) := fun h => by
          have hst_eq : (⟨s.1 + 1, by omega⟩ : Fin (r + 1)) = t₀ := Fin.ext (by dsimp [s]; omega)
          have hYeq : Y = R t₀ := (congrArg Prod.snd h).trans (by rw [← hst_eq])
          exact hv'_notRt₀ (hYeq ▸ hv'_Y)
        have hst_eq : (⟨s.1 + 1, by omega⟩ : Fin (r + 1)) = t₀ := Fin.ext (by dsimp [s]; omega)
        have hXsub : X ⊆ (C[s.1 + 1]'(by omega)).1 := by
          change X ⊆ L ⟨s.1 + 1, by omega⟩
          rw [hst_eq]
          exact Finset.union_subset hmono_st.1 Finset.inter_subset_left
        have hYsup : (C[s.1 + 1]'(by omega)).2 ⊆ Y := by
          change R ⟨s.1 + 1, by omega⟩ ⊆ Y
          rw [hst_eq]
          exact Finset.subset_inter hmono_st.2 Finset.subset_union_left
        exact hno_mid s.1 (by dsimp [s]; omega) X Y hstep2
          Finset.subset_union_left Finset.inter_subset_left h1ne hXsub hYsup h2ne
  exact ⟨r, L, R, pos, hLR_sep, hLR_mono, fun i t => hpos_mem t i,
    fun i t => hpos_lt t i, fun i t => hpos_gt t i, hcover⟩

/-! ## Section 3.1: Avoiding one of `N₀` connected sets (`ls15_3_1`) -/

/-- Helper: contracting edge `(u, v)` maps a connected set `Q` containing `{u, v}` to connected `Q.erase v`. -/
private lemma isConnectedSet_mergeVertex_erase {G : Graph} {u v : ℕ} (huv : u ≠ v)
    {Q : Finset ℕ} (hQ : G.IsConnectedSet (Q : Set ℕ)) (huQ : u ∈ Q) :
    (mergeVertex G u v).IsConnectedSet ((Q.erase v : Finset ℕ) : Set ℕ) := by
  refine { nonempty := ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, huQ⟩)⟩⟩,
           preconnected := ?_ }
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := Finset.mem_erase.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_erase.mp (Finset.mem_coe.mp hb)
  obtain ⟨p⟩ := hQ.preconnected ⟨a, ha'.2⟩ ⟨b, hb'.2⟩
  let φ : {z : ℕ // z ∈ (Q : Set ℕ)} → {z : ℕ // z ∈ ((Q.erase v : Finset ℕ) : Set ℕ)} := fun z =>
    if hz : z.1 = v then ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, huQ⟩)⟩
    else ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz, z.2⟩)⟩
  have hlift : ∀ {x y : {z : ℕ // z ∈ (Q : Set ℕ)}},
      (G.adj.induce (Q : Set ℕ)).Walk x y →
      ((mergeVertex G u v).adj.induce ((Q.erase v : Finset ℕ) : Set ℕ)).Reachable (φ x) (φ y) := by
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz _ ih =>
      have hstep : ((mergeVertex G u v).adj.induce ((Q.erase v : Finset ℕ) : Set ℕ)).Reachable
          (φ x) (φ z) := by
        by_cases heq : (φ x).1 = (φ z).1
        · rw [Subtype.ext heq]
        · refine SimpleGraph.Adj.reachable ?_
          show (mergeVertex G u v).adj.Adj (φ x).1 (φ z).1
          rw [mergeVertex_adj_iff huv]
          have hxv : (φ x).1 ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp (φ x).2)).1
          have hzv : (φ z).1 ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp (φ z).2)).1
          refine ⟨heq, hxv, hzv, ?_⟩
          by_cases hx : x.1 = v
          · by_cases hz : z.1 = v
            · simp [φ, hx, hz] at heq
            · simp only [φ, hx, hz, ↓reduceDIte]
              exact Or.inr (Or.inl ⟨trivial, by simpa [hx] using (hxz : G.adj.Adj x.1 z.1)⟩)
          · by_cases hz : z.1 = v
            · simp only [φ, hx, hz, ↓reduceDIte]
              exact Or.inr (Or.inr ⟨trivial, by simpa [hz] using (hxz : G.adj.Adj x.1 z.1)⟩)
            · simp only [φ, hx, hz, ↓reduceDIte]
              exact Or.inl hxz
      exact hstep.trans ih
  have hφa : φ ⟨a, ha'.2⟩ = ⟨a, ha⟩ := Subtype.ext (by simp [φ, ha'.1])
  have hφb : φ ⟨b, hb'.2⟩ = ⟨b, hb⟩ := Subtype.ext (by simp [φ, hb'.1])
  rw [← hφa, ← hφb]
  exact hlift p

/-- Helper: contracting edge `(u, v)` preserves connectivity of any connected set `Q` disjoint from `{v}`. -/
private lemma isConnectedSet_mergeVertex_disj {G : Graph} {u v : ℕ} (huv : u ≠ v)
    {Q : Finset ℕ} (hQ : G.IsConnectedSet (Q : Set ℕ)) (hvQ : v ∉ Q) :
    (mergeVertex G u v).IsConnectedSet (Q : Set ℕ) := by
  refine { nonempty := hQ.nonempty, preconnected := ?_ }
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨p⟩ := hQ.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let emb : G.adj.induce (Q : Set ℕ) →g (mergeVertex G u v).adj.induce (Q : Set ℕ) :=
    ⟨id, fun {x y} hxy => (mergeVertex_adj_iff huv).mpr
      ⟨SimpleGraph.Adj.ne (G := G.adj) hxy, fun h => hvQ (by rw [← h]; exact Finset.mem_coe.mp x.2),
        fun h => hvQ (by rw [← h]; exact Finset.mem_coe.mp y.2), Or.inl hxy⟩⟩
  exact ⟨p.map emb⟩

/-- Helper: map a walk of `G` (whose endpoints are `≠ v`) to a walk of `mergeVertex G u v` with support
in `(w.support.map (v ↦ u))`. -/
private lemma walk_to_mergeVertex {G : Graph} {u v a b : ℕ} (huv : u ≠ v)
    (hav : a ≠ v) (hbv : b ≠ v) (w : G.adj.Walk a b) :
    ∃ q : (mergeVertex G u v).adj.Walk a b,
      ∀ z ∈ q.support, (z ∈ w.support ∧ z ≠ v) ∨ (z = u ∧ v ∈ w.support) := by
  let φ : ℕ → ℕ := fun x => if x = v then u else x
  have haux : ∀ {x y : ℕ} (p : G.adj.Walk x y),
      ∃ q : (mergeVertex G u v).adj.Walk (φ x) (φ y),
        ∀ z ∈ q.support, (z ∈ p.support ∧ z ≠ v) ∨ (z = u ∧ v ∈ p.support) := by
    intro x y p
    induction p with
    | @nil x =>
      refine ⟨.nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      by_cases hxv : x = v
      · exact Or.inr ⟨by simp [φ, hxv], by simp [hxv]⟩
      · exact Or.inl ⟨by simp [φ, hxv], by simp [φ, hxv]⟩
    | @cons x y c hxy _ ih =>
      obtain ⟨q, hq⟩ := ih
      by_cases heq : φ x = φ y
      · refine ⟨q.copy heq.symm rfl, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hz
        rcases hq z hz with ⟨h1, h2⟩ | ⟨rfl, h2⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩
      · have hadj' : (mergeVertex G u v).adj.Adj (φ x) (φ y) := by
          rw [mergeVertex_adj_iff huv]
          have hxv : φ x ≠ v := by dsimp [φ]; split_ifs <;> assumption
          have hyv : φ y ≠ v := by dsimp [φ]; split_ifs <;> assumption
          refine ⟨heq, hxv, hyv, ?_⟩
          by_cases hx : x = v
          · by_cases hy : y = v
            · simp [φ, hx, hy] at heq
            · simp only [φ, hx, hy, ↓reduceIte]
              exact Or.inr (Or.inl ⟨trivial, by simpa [hx] using hxy⟩)
          · by_cases hy : y = v
            · simp only [φ, hx, hy, ↓reduceIte]
              exact Or.inr (Or.inr ⟨trivial, by simpa [hy] using hxy⟩)
            · simp only [φ, hx, hy, ↓reduceIte]
              exact Or.inl hxy
        refine ⟨.cons hadj' q, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · by_cases hxv : x = v
          · exact Or.inr ⟨by simp [φ, hxv], by simp [hxv]⟩
          · exact Or.inl ⟨by simp [φ, hxv], by simp [φ, hxv]⟩
        · rcases hq z hz' with ⟨h1, h2⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩
  obtain ⟨q, hq⟩ := haux w
  have ha' : φ a = a := ite_eq_right_iff.mpr fun h => absurd h hav
  have hb' : φ b = b := ite_eq_right_iff.mpr fun h => absurd h hbv
  refine ⟨q.copy ha' hb', fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hz
  exact hq z hz

/-- Helper: lift a walk of `mergeVertex G u v` back to `G`, using at most vertex `v` in addition
to its original support (and using `v` ONLY if `u` lies on the walk). -/
private lemma walk_from_mergeVertex {G : Graph} {u v a b : ℕ} (hadj_uv : G.adj.Adj u v)
    (q : (mergeVertex G u v).adj.Walk a b) :
    ∃ w : G.adj.Walk a b,
      ∀ z ∈ w.support, z ∈ q.support ∨ (z = v ∧ u ∈ q.support) := by
  have huv : u ≠ v := hadj_uv.ne
  induction q with
  | nil => exact ⟨.nil, fun z hz => Or.inl hz⟩
  | @cons x y c hxy rest ih =>
    obtain ⟨w, hw⟩ := ih
    rcases ((mergeVertex_adj_iff huv).mp hxy).2.2.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · refine ⟨.cons h1 w, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases hw z hz' with h | ⟨rfl, hu⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hu⟩
    · refine ⟨.cons hadj_uv (.cons h2 w), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact Or.inl (by simp)
      · rcases List.mem_cons.mp hz1 with rfl | hz2
        · exact Or.inr ⟨rfl, by simp⟩
        · rcases hw z hz2 with h | ⟨rfl, hu⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hu⟩
    · refine ⟨.cons h3 (.cons hadj_uv.symm w), fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact Or.inl (by simp)
      · rcases List.mem_cons.mp hz1 with rfl | hz2
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ rest.start_mem_support⟩
        · rcases hw z hz2 with h | ⟨rfl, hu⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hu⟩

/-- Core inductive engine of `ls15_3_1`, parameterized by an abstract forbidden property `Bad`
closed under edge deletion, contraction of edges disjoint from `A ∪ B`, and forced by an ordered
pregrill whose paths start in `A`. -/
private theorem ls15_3_1_core {G : Graph} {g h k : ℕ} (hg2 : 2 ≤ g) (hh : 3 ≤ h) (hk : 1 ≤ k)
    {A B : Finset ℕ}
    (Bad : Graph → Prop)
    (hBad_del : ∀ G' u v, Bad (deleteEdgeGraph G' u v) → Bad G')
    (hBad_merge : ∀ G' u v, G'.IsValid → G'.adj.Adj u v → u ∉ A → v ∉ A → u ∉ B → v ∉ B →
      Bad (mergeVertex G' u v) → Bad G')
    (hBad_pre : ∀ G', G'.IsValid →
      (∃ (P : Fin (ls15M0 g h + ls15N0 g h * (k - 1)) → List ℕ) (T : Fin (ls15N0 g h) → Finset ℕ),
        (∀ i, G'.IsSimplePath (P i) ∧ ∃ a ∈ A, (P i).head? = some a) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ P i₁, v ∉ P i₂) ∧
        (∀ j, (∀ v ∈ T j, v < G'.n) ∧ G'.IsConnectedSet (T j : Set ℕ)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
        (∀ (i : Fin (ls15M0 g h + ls15N0 g h * (k - 1))) {j₁ j₂ : Fin (ls15N0 g h)}, j₁ < j₂ →
          ∀ (k₁ : ℕ) (hk₁ : k₁ < (P i).length) (k₂ : ℕ) (hk₂ : k₂ < (P i).length),
            (P i)[k₁]'hk₁ ∈ T j₁ → (P i)[k₂]'hk₂ ∈ T j₂ → k₁ < k₂) ∧
        (∀ j : Fin (ls15N0 g h),
          (Finset.univ.filter fun i => ∀ v ∈ P i, v ∉ T j).card ≤ k - 1)) →
      Bad G')
    (hG : G.IsValid) (hnoBad : ¬ Bad G)
    (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n)
    (hA_card : A.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hB_card : B.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hlink : G.HasDisjointPaths A B (ls15M0 g h + ls15N0 g h * (k - 1)))
    (Q : Fin (2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k - 1)) + 1) → Finset ℕ)
    (hQ_sub : ∀ j, Q j ⊆ Finset.range G.n)
    (hQ_conn : ∀ j, G.IsConnectedSet (Q j : Set ℕ))
    (hQ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂))
    (hQ_AB : ∀ j, Disjoint (Q j) A ∧ Disjoint (Q j) B) :
    ∃ j, G.HasDisjointPathsIn (Finset.range G.n \ Q j) A B k := by
  classical
  let m₀ := ls15M0 g h
  let n₀ := ls15N0 g h
  let m₁ := m₀ + n₀ * (k - 1)
  let N₀ := 2 * (n₀ - 1) * m₁ + 1
  have hm₀_ge3 : 3 ≤ m₀ := by
    have : 1 ≤ (2 * g + 1) * (2 * h - 5) := Nat.mul_pos (by omega) (by omega)
    dsimp [m₀, ls15M0]; omega
  have hn₀_ge3 : 3 ≤ n₀ := by
    have : 1 ≤ 2 * g + h - 2 := by omega
    have : h * 1 ≤ h * (2 * g + h - 2) := Nat.mul_le_mul_left h this
    dsimp [n₀, ls15N0]; omega
  -- Strong induction on `G.edges.length`!
  suffices hind : ∀ (E : ℕ) (G : Graph), G.edges.length ≤ E →
      G.IsValid →
      ¬ Bad G →
      A ⊆ Finset.range G.n → B ⊆ Finset.range G.n →
      G.HasDisjointPaths A B m₁ →
      ∀ (Q : Fin N₀ → Finset ℕ),
        (∀ j, Q j ⊆ Finset.range G.n) →
        (∀ j, G.IsConnectedSet (Q j : Set ℕ)) →
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂)) →
        (∀ j, Disjoint (Q j) A ∧ Disjoint (Q j) B) →
        ∃ j, G.HasDisjointPathsIn (Finset.range G.n \ Q j) A B k from
    hind G.edges.length G le_rfl hG hnoBad hA hB hlink Q hQ_sub hQ_conn hQ_disj hQ_AB
  intro E
  induction E with
  | zero =>
    intro G hE hGv _ hAG _ hlk Q hQsub _ _ hQAB
    -- No edges in `G`: every path has length 0, so `P i` has `start = finish ∈ A ∩ B`,
    -- completely avoiding `Q j` for `j = 0`!
    obtain ⟨P, hPdisj⟩ := hlk
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hlink_m1 : G.HasDisjointPathsIn (Finset.range G.n \ Q ⟨0, by omega⟩) A B m₁ := by
      refine ⟨P, fun i w hw => ?_, hPdisj⟩
      have hlen0 : (P i).walk.support = [(P i).start] := by
        have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b), w.support = [a] := by
          intro a b w
          cases w with
          | nil => rfl
          | cons hadj _ =>
            exfalso
            rcases hadj with ⟨_, e, he, _⟩
            have := List.length_pos_of_mem he; omega
        exact haux (P i).walk
      rw [hlen0, List.mem_singleton] at hw
      subst hw
      exact Finset.mem_sdiff.mpr ⟨hAG (P i).start_mem,
        Finset.disjoint_right.mp (hQAB ⟨0, by omega⟩).1 (P i).start_mem⟩
    have hkle : k ≤ m₁ := by
      have : k - 1 ≤ n₀ * (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp [m₁]; omega
    exact hlink_m1.mono_k hkle
  | succ E ih =>
    intro G hE hGv hnoBad' hAG hBG hlk Q hQsub hQconn hQdisj hQAB
    -- Case 1: some edge `(u, v)` not internal to any `Q j` can be deleted while keeping an `m₁`-linkage.
    by_cases hcase1 : ∃ u v : ℕ, G.adj.Adj u v ∧
        (∀ j, ¬ (u ∈ Q j ∧ v ∈ Q j)) ∧
        (deleteEdgeGraph G u v).HasDisjointPaths A B m₁
    · rcases hcase1 with ⟨u, v, huv, hnotQ, hlk'⟩
      let G' := deleteEdgeGraph G u v
      have hE' : G'.edges.length ≤ E := Nat.le_of_lt_succ (lt_of_lt_of_le (deleteEdgeGraph_edges_lt huv) hE)
      have hQconn' : ∀ j, G'.IsConnectedSet (Q j : Set ℕ) := by
        intro j
        refine { nonempty := (hQconn j).nonempty, preconnected := ?_ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨p⟩ := (hQconn j).preconnected ⟨a, ha⟩ ⟨b, hb⟩
        let emb : G.adj.induce (Q j : Set ℕ) →g G'.adj.induce (Q j : Set ℕ) :=
          ⟨id, fun {x y} hxy => deleteEdgeGraph_adj_iff.mpr ⟨hxy, by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnotQ j ⟨x.2, y.2⟩
            · exact hnotQ j ⟨y.2, x.2⟩⟩⟩
        exact ⟨p.map emb⟩
      obtain ⟨j, P', hP'V, hP'disj⟩ := ih G' hE' (deleteEdgeGraph_isValid hGv u v)
        (fun hb => hnoBad' (hBad_del G u v hb))
        hAG hBG hlk' Q hQsub hQconn' hQdisj hQAB
      let embG : G'.adj →g G.adj := ⟨id, fun h => (deleteEdgeGraph_adj_iff.mp h).1⟩
      refine ⟨j, fun i =>
        { start := (P' i).start, finish := (P' i).finish,
          start_mem := (P' i).start_mem, finish_mem := (P' i).finish_mem,
          walk := (P' i).walk.map embG, isPath := (P' i).isPath.map Function.injective_id },
        fun i w hw => ?_, fun i₁ i₂ hne w hw1 hw2 => ?_⟩
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
        rcases hw with ⟨z, hz, rfl⟩
        exact hP'V i z hz
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
        rcases hw1 with ⟨z1, hz1, rfl⟩
        rcases hw2 with ⟨z2, hz2, heq⟩
        dsimp [embG] at heq
        exact hP'disj i₁ i₂ hne z1 hz1 (heq ▸ hz2)
    -- Extract a linkage `P` of size `m₁`.
    obtain ⟨P, hPdisj⟩ := hlk
    -- Case 2: some edge `(u, v)` along some `P i` has both endpoints in some `Q j₀`.
    by_cases hcase2 : ∃ (i : Fin m₁) (t : ℕ) (ht : t + 1 < (P i).walk.support.length) (j₀ : Fin N₀),
        (P i).walk.support[t]'(by omega) ∈ Q j₀ ∧ (P i).walk.support[t + 1]'ht ∈ Q j₀
    · rcases hcase2 with ⟨i₀, t₀, ht₀, j₀, huQ, hvQ⟩
      let u := (P i₀).walk.support[t₀]'(by omega)
      let v := (P i₀).walk.support[t₀ + 1]'ht₀
      have hadj_uv : G.adj.Adj u v := by
        have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b) (t : ℕ) (ht : t + 1 < w.support.length),
            G.adj.Adj (w.support[t]'(by omega)) (w.support[t + 1]'ht) := by
          intro a b w
          induction w with
          | nil => intro t ht; simp at ht
          | @cons a b c hab rest ih =>
            intro t ht
            cases t with
            | zero =>
              have h0 : (SimpleGraph.Walk.cons hab rest).support[0]'(by omega) = a := rfl
              have h1 : (SimpleGraph.Walk.cons hab rest).support[1]'ht = b := by cases rest <;> rfl
              rw [h0, h1]; exact hab
            | succ t' => exact ih t' (by simpa using ht)
        exact haux (P i₀).walk t₀ ht₀
      have huv : u ≠ v := hadj_uv.ne
      have hu_lt : u < G.n := (hGv.adj_lt hadj_uv).1
      have hv_notA : v ∉ A := Finset.disjoint_left.mp (hQAB j₀).1 hvQ
      have hv_notB : v ∉ B := Finset.disjoint_left.mp (hQAB j₀).2 hvQ
      let G' := mergeVertex G u v
      have hE' : G'.edges.length ≤ E := Nat.le_of_lt_succ (lt_of_lt_of_le (mergeVertex_edges_lt hadj_uv) hE)
      let Q' : Fin N₀ → Finset ℕ := fun j => if j = j₀ then (Q j).erase v else Q j
      have hQ'sub : ∀ j, Q' j ⊆ Finset.range G'.n := fun j => by
        dsimp [Q', G', mergeVertex]
        split_ifs
        · exact (Finset.erase_subset v _).trans (hQsub j)
        · exact hQsub j
      have hQ'conn : ∀ j, G'.IsConnectedSet (Q' j : Set ℕ) := fun j => by
        dsimp [Q']
        split_ifs with hj
        · subst hj; exact isConnectedSet_mergeVertex_erase huv (hQconn j) huQ
        · exact isConnectedSet_mergeVertex_disj huv (hQconn j)
            (Finset.disjoint_right.mp (hQdisj j j₀ hj) hvQ)
      have hQ'disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q' j₁) (Q' j₂) := fun j₁ j₂ hne => by
        have hsub : ∀ j, Q' j ⊆ Q j := fun j => by
          dsimp [Q']; split_ifs; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
        exact (hQdisj j₁ j₂ hne).mono (hsub j₁) (hsub j₂)
      have hQ'AB : ∀ j, Disjoint (Q' j) A ∧ Disjoint (Q' j) B := fun j => by
        have hsub : Q' j ⊆ Q j := by dsimp [Q']; split_ifs; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
        exact ⟨(hQAB j).1.mono_left hsub, (hQAB j).2.mono_left hsub⟩
      -- Map the `m₁`-linkage `P` into `G'`.
      have hlk' : G'.HasDisjointPaths A B m₁ := by
        have hmap_i : ∀ i : Fin m₁, ∃ q : G'.adj.Walk (P i).start (P i).finish,
            ∀ z ∈ q.support, (z ∈ (P i).walk.support ∧ z ≠ v) ∨ (z = u ∧ v ∈ (P i).walk.support) :=
          fun i => walk_to_mergeVertex huv (fun h => hv_notA (h ▸ (P i).start_mem))
            (fun h => hv_notB (h ▸ (P i).finish_mem)) (P i).walk
        choose q hq using hmap_i
        refine ⟨fun i =>
          { start := (P i).start, finish := (P i).finish,
            start_mem := (P i).start_mem, finish_mem := (P i).finish_mem,
            walk := (q i).toPath.1, isPath := (q i).toPath.2 }, ?_⟩
        intro i₁ i₂ hne z hz1 hz2
        have h1 := hq i₁ z ((q i₁).support_toPath_subset_support hz1)
        have h2 := hq i₂ z ((q i₂).support_toPath_subset_support hz2)
        rcases h1 with ⟨ha1, _⟩ | ⟨rfl, hv1⟩ <;> rcases h2 with ⟨ha2, _⟩ | ⟨hzu, hv2⟩
        · exact hPdisj i₁ i₂ hne z ha1 ha2
        · subst hzu
          have hi2 : i₂ = i₀ := by
            by_contra h; exact hPdisj i₂ i₀ h v hv2 (List.getElem_mem ht₀)
          subst hi2
          exact hPdisj i₁ i₂ hne u ha1 (List.getElem_mem _)
        · have hi1 : i₁ = i₀ := by
            by_contra h; exact hPdisj i₁ i₀ h v hv1 (List.getElem_mem ht₀)
          subst hi1
          exact hPdisj i₁ i₂ hne u (List.getElem_mem _) ha2
        · exact hPdisj i₁ i₂ hne v hv1 hv2
      have hu_notA : u ∉ A := Finset.disjoint_left.mp (hQAB j₀).1 huQ
      have hu_notB : u ∉ B := Finset.disjoint_left.mp (hQAB j₀).2 huQ
      obtain ⟨j, R', hR'V, hR'disj⟩ := ih G' hE' (mergeVertex_isValid hGv hu_lt)
        (fun hb => hnoBad' (hBad_merge G u v hGv hadj_uv hu_notA hv_notA hu_notB hv_notB hb))
        hAG hBG hlk' Q' hQ'sub hQ'conn hQ'disj hQ'AB
      -- Lift the `k`-linkage `R'` from `G' \ Q' j` back to `G \ Q j`!
      have hR'_no_v : ∀ i, v ∉ (R' i).walk.support := by
        intro i
        have haux : ∀ {a b : ℕ} (w : G'.adj.Walk a b), a ≠ v → v ∉ w.support := by
          intro a b w ha
          induction w with
          | nil => simp [ha.symm]
          | @cons x y z hxy _ ih =>
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ha rfl
            · exact ih ((mergeVertex_adj_iff huv).mp hxy).2.2.1 hm'
        exact haux (R' i).walk (fun h => hv_notA (h ▸ (R' i).start_mem))
      have hlift : ∀ i : Fin k, ∃ w : G.adj.Walk (R' i).start (R' i).finish,
          ∀ z ∈ w.support, z ∈ (R' i).walk.support ∨ (z = v ∧ u ∈ (R' i).walk.support) :=
        fun i => walk_from_mergeVertex hadj_uv (R' i).walk
      choose W hW using hlift
      refine ⟨j, fun i =>
        { start := (R' i).start, finish := (R' i).finish,
          start_mem := (R' i).start_mem, finish_mem := (R' i).finish_mem,
          walk := (W i).toPath.1, isPath := (W i).toPath.2 }, ?_, ?_⟩
      · intro i z hz
        rcases hW i z ((W i).support_toPath_subset_support hz) with hz' | ⟨rfl, huR⟩
        · have hzV := hR'V i z hz'
          have hzv : z ≠ v := fun h => hR'_no_v i (h ▸ hz')
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzV).1, fun hzQ => ?_⟩
          apply (Finset.mem_sdiff.mp hzV).2
          dsimp [Q']
          split_ifs
          · exact Finset.mem_erase.mpr ⟨hzv, hzQ⟩
          · exact hzQ
        · -- `z = v` and `u ∈ (R' i).walk.support`: forces `j ≠ j₀` (since `u ∈ Q' j₀`), so `v ∉ Q j`!
          have hjne : j ≠ j₀ := by
            intro heq; subst heq
            have huV := hR'V i u huR
            apply (Finset.mem_sdiff.mp huV).2
            simp only [Q', ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨huv, huQ⟩
          exact Finset.mem_sdiff.mpr ⟨hQsub j₀ hvQ, Finset.disjoint_left.mp (hQdisj j₀ j hjne.symm) hvQ⟩
      · intro i₁ i₂ hne z hz1 hz2
        have h1 := hW i₁ z ((W i₁).support_toPath_subset_support hz1)
        have h2 := hW i₂ z ((W i₂).support_toPath_subset_support hz2)
        rcases h1 with ha1 | ⟨rfl, hu1⟩ <;> rcases h2 with ha2 | ⟨hzv, hu2⟩
        · exact hR'disj i₁ i₂ hne z ha1 ha2
        · subst hzv; exact hR'_no_v i₁ ha1
        · exact hR'_no_v i₂ ha2
        · exact hR'disj i₁ i₂ hne u hu1 hu2
    -- Case 3: neither Case 1 nor Case 2 holds — `P` is edge-essential!
    have hcrit : ∀ (i : Fin m₁) (t : ℕ) (ht : t + 1 < (P i).walk.support.length),
        ¬ (deleteEdgeGraph G ((P i).walk.support[t]'(by omega)) ((P i).walk.support[t + 1]'ht)).HasDisjointPaths A B m₁ := by
      intro i t ht hdl
      have hadj : G.adj.Adj ((P i).walk.support[t]'(by omega)) ((P i).walk.support[t + 1]'ht) := by
        have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b) (t : ℕ) (ht : t + 1 < w.support.length),
            G.adj.Adj (w.support[t]'(by omega)) (w.support[t + 1]'ht) := by
          intro a b w
          induction w with
          | nil => intro t ht; simp at ht
          | @cons a b c hab rest ih =>
            intro t ht
            cases t with
            | zero =>
              have h0 : (SimpleGraph.Walk.cons hab rest).support[0]'(by omega) = a := rfl
              have h1 : (SimpleGraph.Walk.cons hab rest).support[1]'ht = b := by cases rest <;> rfl
              rw [h0, h1]; exact hab
            | succ t' => exact ih t' (by simpa using ht)
        exact haux (P i).walk t ht
      apply hcase1
      exact ⟨_, _, hadj, fun j hboth => hcase2 ⟨i, t, ht, j, hboth.1, hboth.2⟩, hdl⟩
    -- Apply `ls15_3_2` to obtain the maximal chain of order-`m₁` separations!
    obtain ⟨r, L, R, pos, hLR_sep, hLR_mono, hpos_mem, hpos_lt, hpos_gt, hcover⟩ :=
      ls15_3_2 hGv hAG hBG hA_card hB_card P hPdisj hcrit
    -- If some `Q j` misses all `P i`, then `P` itself gives a `k`-linkage in `G \ Q j`!
    by_cases hmiss : ∃ j : Fin N₀, ∀ i : Fin m₁, ∀ w ∈ (P i).walk.support, w ∉ Q j
    · rcases hmiss with ⟨j, hj⟩
      have hkle : k ≤ m₁ := by
        have : k - 1 ≤ n₀ * (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
        dsimp [m₁]; omega
      refine ⟨j, Graph.HasDisjointPathsIn.mono_k (k := m₁) ⟨P, fun i w hw => ?_, hPdisj⟩ hkle⟩
      have hwV : w ∈ Finset.range G.n := by
        rw [Finset.mem_range]
        have hst : (P i).start < G.n := Finset.mem_range.mp (hAG (P i).start_mem)
        have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b), a < G.n → ∀ z ∈ p.support, z < G.n := by
          intro a b p ha
          induction p with
          | nil => intro z hz; simp at hz; exact hz ▸ ha
          | @cons a b c hab _ ih =>
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ha
            · exact ih (hGv.adj_lt hab).2 z hz'
        exact haux (P i).walk hst w hw
      exact Finset.mem_sdiff.mpr ⟨hwV, hj i w hw⟩
    -- Otherwise every `Q j` hits some `L t ∩ R t`!
    push Not at hmiss
    have hQ_hitZ : ∀ j : Fin N₀, ∃ t : Fin (r + 1), (Q j ∩ (L t ∩ R t)).Nonempty := by
      intro j
      obtain ⟨i, w, hwP, hwQ⟩ := hmiss j
      obtain ⟨t, hwt⟩ := hcover i w hwP
      exact ⟨t, w, Finset.mem_inter.mpr ⟨hwQ, hwt⟩⟩
    let SL : Fin N₀ → Finset (Fin (r + 1)) := fun j =>
      Finset.univ.filter fun t => (Q j ∩ L t).Nonempty
    let SR : Fin N₀ → Finset (Fin (r + 1)) := fun j =>
      Finset.univ.filter fun t => (Q j ∩ R t).Nonempty
    have hSL_ne : ∀ j, (SL j).Nonempty := fun j => by
      obtain ⟨t, w, hw⟩ := hQ_hitZ j
      have hw' := Finset.mem_inter.mp hw
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, (Finset.mem_inter.mp hw'.2).1⟩⟩⟩
    have hSR_ne : ∀ j, (SR j).Nonempty := fun j => by
      obtain ⟨t, w, hw⟩ := hQ_hitZ j
      have hw' := Finset.mem_inter.mp hw
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, (Finset.mem_inter.mp hw'.2).2⟩⟩⟩
    let ℓ : Fin N₀ → Fin (r + 1) := fun j => (SL j).min' (hSL_ne j)
    let rEnd : Fin N₀ → Fin (r + 1) := fun j => (SR j).max' (hSR_ne j)
    have hℓ_le_r : ∀ j, ℓ j ≤ rEnd j := fun j => by
      obtain ⟨t, w, hw⟩ := hQ_hitZ j
      have hw' := Finset.mem_inter.mp hw
      have htL : t ∈ SL j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, (Finset.mem_inter.mp hw'.2).1⟩⟩
      have htR : t ∈ SR j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, (Finset.mem_inter.mp hw'.2).2⟩⟩
      exact (Finset.min'_le _ _ htL).trans (Finset.le_max' _ _ htR)
    -- Every `Q j` hits `L t ∩ R t` for EVERY `ℓ j ≤ t ≤ rEnd j` (by connectivity of `Q j`)!
    have hQ_span : ∀ j (t : Fin (r + 1)), ℓ j ≤ t → t ≤ rEnd j → (Q j ∩ (L t ∩ R t)).Nonempty := by
      intro j t h1 h2
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.min'_mem (SL j) (hSL_ne j))).2
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (Finset.max'_mem (SR j) (hSR_ne j))).2
      have hxQ : x ∈ Q j := (Finset.mem_inter.mp hx).1
      have hxL : x ∈ L t := (hLR_mono (ℓ j) t h1).1 (Finset.mem_inter.mp hx).2
      have hyQ : y ∈ Q j := (Finset.mem_inter.mp hy).1
      have hyR : y ∈ R t := (hLR_mono t (rEnd j) h2).2 (Finset.mem_inter.mp hy).2
      obtain ⟨p⟩ := (hQconn j).preconnected ⟨x, hxQ⟩ ⟨y, hyQ⟩
      let hom : G.adj.induce (Q j : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
      have hsepZ := (hLR_sep t).1.isSeparator hGv (X₁ := {x}) (X₂ := {y})
        (Finset.singleton_subset_iff.mpr hxL) (Finset.singleton_subset_iff.mpr hyR)
      obtain ⟨w, hw_supp, hwZ⟩ := (Graph.isSeparator_iff_walk.mp hsepZ).2
        x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y) (p.map hom)
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw_supp
      rcases hw_supp with ⟨⟨z, hzQ⟩, _, rfl⟩
      exact ⟨z, Finset.mem_inter.mpr ⟨hzQ, hwZ⟩⟩
    -- At most `m₁` sets `Q j` can hit any single boundary `L t ∩ R t`.
    have hhit_card : ∀ t : Fin (r + 1),
        (Finset.univ.filter fun j : Fin N₀ => (Q j ∩ (L t ∩ R t)).Nonempty).card ≤ m₁ := by
      intro t
      let F := Finset.univ.filter fun j : Fin N₀ => (Q j ∩ (L t ∩ R t)).Nonempty
      have hex : ∀ j ∈ F, ∃ w, w ∈ Q j ∧ w ∈ L t ∩ R t := fun j hj => by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨w, Finset.mem_inter.mp hw⟩
      choose f hfQ hfZ using hex
      have hinj : Set.InjOn (fun j : {j // j ∈ F} => f j.1 j.2) F.attach := by
        intro j₁ _ j₂ _ heq
        by_contra hne
        dsimp only at heq
        exact Finset.disjoint_left.mp (hQdisj j₁.1 j₂.1 (fun h => hne (Subtype.ext h)))
          (hfQ j₁.1 j₁.2) (heq ▸ hfQ j₂.1 j₂.2)
      calc F.card = F.attach.card := Finset.card_attach.symm
        _ = (F.attach.image fun j => f j.1 j.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (L t ∩ R t).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hfZ j.1 j.2)
        _ = m₁ := (hLR_sep t).2.2.2
    -- Greedy gap-1 interval selection: pick `n₀` indices `idx : Fin n₀ → Fin N₀` with
    -- `(rEnd (idx a)).1 + 1 < (ℓ (idx b)).1` for `a < b`!
    have hgreedy : ∀ (d : ℕ) (I : Finset (Fin N₀)),
        1 ≤ d → 2 * (d - 1) * m₁ + 1 ≤ I.card →
        ∃ idx : Fin d → Fin N₀,
          (∀ a, idx a ∈ I) ∧
          (∀ a b : Fin d, a < b → (rEnd (idx a)).1 + 1 < (ℓ (idx b)).1) := by
      intro d
      induction d with
      | zero => intro _ h; omega
      | succ d ih =>
        intro I _ hIcard
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
        · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
          exact ⟨fun _ => j₀, fun _ => hj₀, fun a b hab => by omega⟩
        · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨j₀, hj₀, hmin⟩ := I.exists_min_image (fun j => (rEnd j).1) hIne
          let I' := I.filter fun j => (rEnd j₀).1 + 1 < (ℓ j).1
          -- Count discarded elements `I \ I'`: every `j ∈ I \ I'` hits either `Z (rEnd j₀)` or `Z (rEnd j₀ + 1)`!
          have hdisc : (I \ I').card ≤ 2 * m₁ := by
            let B1 := Finset.univ.filter fun j : Fin N₀ => (Q j ∩ (L (rEnd j₀) ∩ R (rEnd j₀))).Nonempty
            by_cases hnext : (rEnd j₀).1 + 1 < r + 1
            · let t1 : Fin (r + 1) := ⟨(rEnd j₀).1 + 1, hnext⟩
              let B2 := Finset.univ.filter fun j : Fin N₀ => (Q j ∩ (L t1 ∩ R t1)).Nonempty
              have hsub : I \ I' ⊆ B1 ∪ B2 := by
                intro j hj
                have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
                have hjnot : ¬ (rEnd j₀).1 + 1 < (ℓ j).1 := fun h =>
                  (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjI, h⟩)
                have hle_r : (rEnd j₀).1 ≤ (rEnd j).1 := hmin j hjI
                by_cases hle : (ℓ j).1 ≤ (rEnd j₀).1
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hQ_span j (rEnd j₀) hle hle_r⟩)
                · have heq : ℓ j = t1 := Fin.ext (by dsimp [t1]; omega)
                  have ht1_le : t1 ≤ rEnd j := by rw [← heq]; exact hℓ_le_r j
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hQ_span j t1 (le_of_eq heq) ht1_le⟩)
              calc (I \ I').card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
                _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
                _ ≤ m₁ + m₁ := Nat.add_le_add (hhit_card (rEnd j₀)) (hhit_card t1)
                _ = 2 * m₁ := by omega
            · have hsub : I \ I' ⊆ B1 := by
                intro j hj
                have hjI : j ∈ I := (Finset.mem_sdiff.mp hj).1
                have hle_r : (rEnd j₀).1 ≤ (rEnd j).1 := hmin j hjI
                have hle_l : (ℓ j).1 ≤ (rEnd j₀).1 := by have := (ℓ j).2; omega
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_span j (rEnd j₀) hle_l hle_r⟩
              exact (Finset.card_le_card hsub).trans ((hhit_card (rEnd j₀)).trans (by omega))
          have hI'card : 2 * (d - 1) * m₁ + 1 ≤ I'.card := by
            have hadd : (I \ I').card + I'.card = I.card :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun j => (rEnd j₀).1 + 1 < (ℓ j).1) I)
            have h1 : 2 * (d + 1 - 1) * m₁ = 2 * d * m₁ := by congr 2
            have h2 : 2 * d * m₁ = 2 * (d - 1) * m₁ + 2 * m₁ := by
              have : d = (d - 1) + 1 := by omega
              conv_lhs => rw [this]
              ring
            omega
          obtain ⟨idx', hidx'_mem, hidx'_ord⟩ := ih I' hd_pos hI'card
          refine ⟨fun a => if ha : a.1 = 0 then j₀ else idx' ⟨a.1 - 1, by omega⟩, ?_, ?_⟩
          · intro a
            dsimp only
            split_ifs with ha
            · exact hj₀
            · exact (Finset.mem_filter.mp (hidx'_mem _)).1
          · intro a b hab
            have hab' : a.1 < b.1 := hab
            dsimp only
            split_ifs with ha hb
            · omega
            · exact (Finset.mem_filter.mp (hidx'_mem _)).2
            · omega
            · exact hidx'_ord ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by show a.1 - 1 < b.1 - 1; omega)
    obtain ⟨idx, _, hidx_ord⟩ := hgreedy n₀ Finset.univ (by omega)
      (by rw [Finset.card_univ, Fintype.card_fin])
    -- Suppose for contradiction NO `j` satisfies `G.HasDisjointPathsIn (Finset.range G.n \ Q j) A B k`!
    by_contra hnone
    push Not at hnone
    -- Build the anchored ordered pregrill from `P` and `Q ∘ idx`, then apply `hBad_pre`!
    apply hnoBad'
    apply hBad_pre G hGv
    have hP_simple : ∀ i : Fin m₁, G.IsSimplePath (P i).walk.support := by
      intro i
      refine ⟨SimpleGraph.Walk.support_ne_nil _, (P i).isPath.support_nodup, ?_, ?_⟩
      · intro w hw
        have hst : (P i).start < G.n := Finset.mem_range.mp (hAG (P i).start_mem)
        have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b), a < G.n → ∀ z ∈ p.support, z < G.n := by
          intro a b p ha
          induction p with
          | nil => intro z hz; simp at hz; exact hz ▸ ha
          | @cons a b c hab _ ih =>
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ha
            · exact ih (hGv.adj_lt hab).2 z hz'
        exact haux (P i).walk hst w hw
      · intro t ht
        have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b) (t : ℕ) (ht : t + 1 < w.support.length),
            G.adj.Adj (w.support[t]'(by omega)) (w.support[t + 1]'ht) := by
          intro a b w
          induction w with
          | nil => intro t ht; simp at ht
          | @cons a b c hab rest ih =>
            intro t ht
            cases t with
            | zero =>
              have h0 : (SimpleGraph.Walk.cons hab rest).support[0]'(by omega) = a := rfl
              have h1 : (SimpleGraph.Walk.cons hab rest).support[1]'ht = b := by cases rest <;> rfl
              rw [h0, h1]; exact hab
            | succ t' => exact ih t' (by simpa using ht)
        exact haux (P i).walk t ht
    have hidx_inj : Function.Injective idx := by
      intro a b heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hidx_ord a b hlt
        have h2 := hℓ_le_r (idx a)
        rw [heq] at h1 h2
        have : (ℓ (idx b)).1 ≤ (rEnd (idx b)).1 := h2
        omega
      · have h1 := hidx_ord b a hgt
        have h2 := hℓ_le_r (idx b)
        rw [← heq] at h1 h2
        have : (ℓ (idx a)).1 ≤ (rEnd (idx a)).1 := h2
        omega
    refine ⟨fun i => (P i).walk.support, fun a => Q (idx a),
      fun i => ⟨hP_simple i, (P i).start, (P i).start_mem, by
        have hne := SimpleGraph.Walk.support_ne_nil (P i).walk
        rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]⟩,
      hPdisj,
      fun a => ⟨fun w hw => Finset.mem_range.mp (hQsub (idx a) hw), hQconn (idx a)⟩,
      fun a b hne => hQdisj (idx a) (idx b) (fun h => hne (hidx_inj h)), ?_, ?_⟩
    · -- Strict linear order along every `P i`!
      intro i a b hab k₁ hk₁ k₂ hk₂ hk₁Q hk₂Q
      let s : Fin (r + 1) := ⟨(rEnd (idx a)).1 + 1, by have := (ℓ (idx b)).2; have := hidx_ord a b hab; omega⟩
      have hs_notR : (P i).walk.support[k₁]'hk₁ ∉ R s := by
        intro hR
        have hs_mem : s ∈ SR (idx a) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, _, Finset.mem_inter.mpr ⟨hk₁Q, hR⟩⟩
        have hle : s ≤ rEnd (idx a) := Finset.le_max' (SR (idx a)) s hs_mem
        have : (rEnd (idx a)).1 + 1 ≤ (rEnd (idx a)).1 := hle
        omega
      have hs_notL : (P i).walk.support[k₂]'hk₂ ∉ L s := by
        intro hL
        have hs_mem : s ∈ SL (idx b) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, _, Finset.mem_inter.mpr ⟨hk₂Q, hL⟩⟩
        have hle : ℓ (idx b) ≤ s := Finset.min'_le (SL (idx b)) s hs_mem
        have : (ℓ (idx b)).1 ≤ (rEnd (idx a)).1 + 1 := hle
        have := hidx_ord a b hab; omega
      have hk1_lt : k₁ < pos i s := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · obtain ⟨hlt, hmem⟩ := hpos_mem i s
          have heq_v : (P i).walk.support[k₁]'hk₁ = (P i).walk.support[pos i s]'hlt := by
            congr 1; exact heq.symm
          exact hs_notR (heq_v ▸ (Finset.mem_inter.mp hmem).2)
        · exact hs_notR (hpos_gt i s k₁ hk₁ hgt).1
      have hk2_gt : pos i s < k₂ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · obtain ⟨hlt, hmem⟩ := hpos_mem i s
          have heq_v : (P i).walk.support[k₂]'hk₂ = (P i).walk.support[pos i s]'hlt := by
            congr 1
          exact hs_notL (heq_v ▸ (Finset.mem_inter.mp hmem).1)
        · exact hs_notL (hpos_lt i s k₂ hk₂ hlt).1
      omega
    · -- Each `Q (idx a)` misses at most `k - 1` paths of `P`!
      intro a
      let miss := Finset.univ.filter fun i : Fin m₁ =>
        ∀ w ∈ (P i).walk.support, w ∉ Q (idx a)
      by_contra hgt
      push Not at hgt
      have hlt_m : k - 1 < miss.card := hgt
      have hk_le : k ≤ miss.card := by omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk_le
      have hSeq : Nonempty (Fin k ≃ {i : Fin m₁ // i ∈ S}) :=
        ⟨(Fintype.equivFinOfCardEq (by simp [hScard])).symm⟩
      let e := Classical.choice hSeq
      apply hnone (idx a)
      refine ⟨fun t => P (e t).1, fun t w hw => ?_, fun t₁ t₂ hne =>
        hPdisj (e t₁).1 (e t₂).1 (fun h => hne (e.injective (Subtype.ext h)))⟩
      have hwV : w ∈ Finset.range G.n := Finset.mem_range.mpr ((hP_simple (e t).1).2.2.1 w hw)
      have hmiss_t := (Finset.mem_filter.mp (hSsub (e t).2)).2
      exact Finset.mem_sdiff.mpr ⟨hwV, hmiss_t w hw⟩

/-- **Leaf and Seymour (2015), `3.1` (Avoiding one of `N₀` connected sets):**
In a valid graph `G` with no `grid g g` minor and no `K_{h, h}` minor, given an `(A, B)`-linkage
of size `m₁ = m₀ + n₀ (k - 1)` (with `|A| = |B| = m₁`) and `N₀ = 2 (n₀ - 1) m₁ + 1` pairwise
vertex-disjoint connected sets `Q j ⊆ V(G)` disjoint from `A ∪ B`, some `Q j` can be deleted
while leaving an `(A, B)`-linkage of size `k` in `G \ Q j`. -/
public theorem ls15_3_1 {G : Graph} {g h k : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h) (hk : 1 ≤ k)
    (hG : G.IsValid)
    (hnoG : ¬ (grid g g).HasMinor G)
    (hnoK : ¬ (completeBipartite h h).HasMinor G)
    {A B : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n)
    (hA_card : A.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hB_card : B.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hlink : G.HasDisjointPaths A B (ls15M0 g h + ls15N0 g h * (k - 1)))
    (Q : Fin (2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k - 1)) + 1) → Finset ℕ)
    (hQ_sub : ∀ j, Q j ⊆ Finset.range G.n)
    (hQ_conn : ∀ j, G.IsConnectedSet (Q j : Set ℕ))
    (hQ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂))
    (hQ_AB : ∀ j, Disjoint (Q j) A ∧ Disjoint (Q j) B) :
    ∃ j, G.HasDisjointPathsIn (Finset.range G.n \ Q j) A B k := by
  have hm₀_ge3 : 3 ≤ ls15M0 g h := by
    have : 1 ≤ (2 * g + 1) * (2 * h - 5) := Nat.mul_pos (by omega) (by omega)
    dsimp [ls15M0]; omega
  have hg2 : 2 ≤ g := by
    by_contra hlt
    have hg1 : g = 1 := by omega
    subst hg1
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hv0_lt : v0 < G.n := Finset.mem_range.mp (hA hv0)
    apply hnoG
    obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := G) (grid_isValid 1 1)
      (fun _ => [v0])
      (fun _ w hw => by simp at hw; exact hw ▸ hv0_lt)
      (fun _ => by
        refine { nonempty := ⟨⟨v0, by simp⟩⟩, preconnected := ?_ }
        rintro ⟨x, hx⟩ ⟨y, hy⟩; simp at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _)
      (fun x y hne => absurd (Fin.ext (by have hx : x.1 < 1 := x.2; have hy : y.1 < 1 := y.2; omega)) hne)
      (fun j => by rcases mem_grid_edges_iff.mp (List.getElem_mem j.2) with ⟨_, _, _, hj, _⟩ | ⟨_, hi, _, _, _⟩ <;> omega)
    exact ⟨M, hM⟩
  have hgrid_ll : ∀ e ∈ (grid g g).edges, e.1 ≠ e.2 := by
    intro e he
    rcases mem_grid_edges_iff.mp he with ⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩
    · dsimp [gridVertex]; omega
    · dsimp [gridVertex]; rw [Nat.add_mul, Nat.one_mul]; omega
  refine ls15_3_1_core hg2 hh hk (fun G' => (grid g g).HasMinor G' ∨ (completeBipartite h h).HasMinor G')
    (fun G' u v h1 => h1.imp deleteEdgeGraph_hasMinor deleteEdgeGraph_hasMinor)
    (fun G' u v hGv hadj _ _ _ _ h1 => h1.imp
      (mergeVertex_hasMinor (grid_isValid g g) hgrid_ll hGv (grid_no_isolated hg2) hadj)
      (mergeVertex_hasMinor (completeBipartite_isValid h h) (completeBipartite_isSimple h h).2.1 hGv
        (completeBipartite_no_isolated (by omega)) hadj))
    (fun G' _ ⟨P, T, hP, hPdisj, hT, hTdisj, hord, hmiss⟩ =>
      ls15_2_5 ⟨P, T, fun i => (hP i).1, hPdisj, hT, hTdisj, hord, hmiss⟩ hg hh le_rfl le_rfl)
    hG (fun h1 => h1.elim hnoG hnoK) hA hB hA_card hB_card hlink Q hQ_sub hQ_conn hQ_disj hQ_AB

/-- **Anchored version of `ls15_3_1`:** if `G` has no `A`-anchored `g × g` grid minor (`g ≥ 2`,
`h ≥ g * g`), then some `Q j` can be deleted while preserving a `k`-linkage from `A` to `B`. -/
public theorem ls15_3_1_anchored {G : Graph} {g h k : ℕ} (hg : 2 ≤ g) (hh : g * g ≤ h) (hk : 1 ≤ k)
    (hG : G.IsValid)
    {A B : Finset ℕ} (hnoA : ¬ G.HasAnchoredGrid A g)
    (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n)
    (hA_card : A.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hB_card : B.card = ls15M0 g h + ls15N0 g h * (k - 1))
    (hlink : G.HasDisjointPaths A B (ls15M0 g h + ls15N0 g h * (k - 1)))
    (Q : Fin (2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k - 1)) + 1) → Finset ℕ)
    (hQ_sub : ∀ j, Q j ⊆ Finset.range G.n)
    (hQ_conn : ∀ j, G.IsConnectedSet (Q j : Set ℕ))
    (hQ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂))
    (hQ_AB : ∀ j, Disjoint (Q j) A ∧ Disjoint (Q j) B) :
    ∃ j, G.HasDisjointPathsIn (Finset.range G.n \ Q j) A B k := by
  have hh3 : 3 ≤ h := by have : 4 ≤ g * g := Nat.mul_le_mul hg hg; omega
  refine ls15_3_1_core hg hh3 hk (fun G' => G'.HasAnchoredGrid A g)
    (fun _ _ _ => deleteEdgeGraph_hasAnchoredGrid)
    (fun _ _ _ hGv hadj _ hvA _ _ => mergeVertex_hasAnchoredGrid hg hGv hadj hvA)
    (fun _ _ ⟨P, T, hP, hPdisj, hT, hTdisj, hord, hmiss⟩ =>
      ls15_2_5_anchored P T hP hPdisj hT hTdisj hord hmiss hg hh le_rfl le_rfl)
    hG hnoA hA hB hA_card hB_card hlink Q hQ_sub hQ_conn hQ_disj hQ_AB

/-! ## Section 3.3, 3.4, 3.5: Multi-pair `Z`-proper linkages -/

/-- Trim an `(A, B)`-walk avoiding `Z \ (A ∪ B)` (with `A, B ⊆ Z` disjoint) to a `Z`-proper
`(A, B)`-path whose vertices are a subset of the original walk's support. -/
private lemma trim_to_zProper {G : Graph} {Z A B : Finset ℕ}
    (hAZ : A ⊆ Z) (hBZ : B ⊆ Z) (hAB : Disjoint A B)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ B) (p : G.adj.Walk u v)
    (hp_avoid : ∀ w ∈ p.support, w ∈ Z → w ∈ A ∨ w ∈ B) :
    ∃ q : G.XYPath A B, G.IsZProperPath Z q.walk ∧
      ∀ w ∈ q.walk.support, w ∈ p.support := by
  classical
  -- First take `p₁ := p.toPath` (simple path).
  -- Then shorten from the front and back: take first vertex in `B`, then last vertex in `A` before it!
  suffices hstrong : ∀ (len : ℕ) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ B)
      (p : G.adj.Walk u v), p.IsPath → p.length ≤ len →
      (∀ w ∈ p.support, w ∈ Z → w ∈ A ∨ w ∈ B) →
      ∃ q : G.XYPath A B, G.IsZProperPath Z q.walk ∧
        ∀ w ∈ q.walk.support, w ∈ p.support from
    hstrong p.toPath.1.length hu hv p.toPath.1 p.toPath.2 le_rfl
      (fun w hw => hp_avoid w (p.support_toPath_subset_support hw)) |>
      fun ⟨q, hq1, hq2⟩ => ⟨q, hq1, fun w hw => p.support_toPath_subset_support (hq2 w hw)⟩
  intro len
  induction len with
  | zero =>
    intro u v hu hv p _ hlen _
    cases p with
    | nil => exact absurd hv (Finset.disjoint_left.mp hAB hu)
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro u v hu hv p hp_path hlen hp_avoid
    by_cases hgood : ∀ w ∈ p.support, w ∈ Z → w = u ∨ w = v
    · have hpos : 1 ≤ p.length := by
        cases p with
        | nil => exact absurd hv (Finset.disjoint_left.mp hAB hu)
        | cons _ _ => simp
      exact ⟨⟨u, v, hu, hv, p, hp_path⟩, ⟨hp_path, hpos, hAZ hu, hBZ hv, hgood⟩, fun _ hw => hw⟩
    · push Not at hgood
      obtain ⟨w, hw_supp, hwZ, hwu, hwv⟩ := hgood
      rcases hp_avoid w hw_supp hwZ with hwA | hwB
      · -- Drop prefix up to `w ∈ A`: strictly shorter!
        let p' := p.dropUntil w hw_supp
        have hlen' : p'.length ≤ len := by
          have hadd : (p.takeUntil w hw_supp).length + p'.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hw_supp]
          have htake_pos : 0 < (p.takeUntil w hw_supp).length := by
            cases ht : p.takeUntil w hw_supp with
            | nil => exact absurd rfl hwu.symm
            | cons _ _ => simp
          omega
        obtain ⟨q, hq1, hq2⟩ := ih hwA hv p' (hp_path.dropUntil hw_supp) hlen'
          (fun x hx => hp_avoid x (p.support_dropUntil_subset_support hw_supp hx))
        exact ⟨q, hq1, fun x hx => p.support_dropUntil_subset_support hw_supp (hq2 x hx)⟩
      · -- Take prefix up to `w ∈ B`: strictly shorter!
        let p' := p.takeUntil w hw_supp
        have hlen' : p'.length ≤ len := by
          have hadd : p'.length + (p.dropUntil w hw_supp).length = p.length := by
            rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hw_supp]
          have hdrop_pos : 0 < (p.dropUntil w hw_supp).length := by
            cases hd : p.dropUntil w hw_supp with
            | nil => exact absurd rfl hwv
            | cons _ _ => simp
          omega
        obtain ⟨q, hq1, hq2⟩ := ih hu hwB p' (hp_path.takeUntil hw_supp) hlen'
          (fun x hx => hp_avoid x (p.support_takeUntil_subset_support hw_supp hx))
        exact ⟨q, hq1, fun x hx => p.support_takeUntil_subset_support hw_supp (hq2 x hx)⟩

/-- Helper: interior vertices of a `Z`-proper path of length `≥ 2` form a nonempty connected set
disjoint from `Z`. -/
private lemma zProper_interior_connected {G : Graph} {Z : Finset ℕ} {u v : ℕ}
    {p : G.adj.Walk u v} (hp : G.IsZProperPath Z p) (hlen : 2 ≤ p.length) :
    let I := p.support.toFinset \ {u, v}
    I.Nonempty ∧ G.IsConnectedSet (I : Set ℕ) ∧ Disjoint I Z := by
  classical
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab rest =>
    cases rest with
    | nil => simp at hlen
    | @cons _ d _ hbd rest2 =>
      have hnd := hp.1.support_nodup
      have hba : b ≠ u := hab.ne.symm
      have hbc : b ≠ v := by
        intro heq
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (heq ▸ rest2.end_mem_support)
      let I := (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd rest2)).support.toFinset \ {u, v}
      have hbI : b ∈ I := Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (by simp), by simp [hba, hbc]⟩
      have hI_disjZ : Disjoint I Z := by
        refine Finset.disjoint_left.mpr fun w hwI hwZ => ?_
        have hw' := Finset.mem_sdiff.mp hwI
        rcases hp.2.2.2.2 w (List.mem_toFinset.mp hw'.1) hwZ with rfl | rfl <;> simp at hw'
      have hI_conn : G.IsConnectedSet (I : Set ℕ) := by
        refine { nonempty := ⟨⟨b, hbI⟩⟩, preconnected := ?_ }
        have hreach_b : ∀ (w : ℕ) (hwI : w ∈ I),
            (G.adj.induce (I : Set ℕ)).Reachable ⟨b, hbI⟩ ⟨w, hwI⟩ := by
          intro w hwI
          have hw' := Finset.mem_sdiff.mp hwI
          have hwa : w ≠ u := by simp at hw'; exact hw'.2.1
          have hwc : w ≠ v := by simp at hw'; exact hw'.2.2
          have hw_rest : w ∈ (SimpleGraph.Walk.cons hbd rest2).support := by
            have := List.mem_toFinset.mp hw'.1
            rcases List.mem_cons.mp this with rfl | h
            · exact absurd rfl hwa
            · exact h
          let q := (SimpleGraph.Walk.cons hbd rest2).takeUntil w hw_rest
          have hq_in_I : ∀ x ∈ q.support, x ∈ I := by
            intro x hx
            have hx_rest := (SimpleGraph.Walk.cons hbd rest2).support_takeUntil_subset_support hw_rest hx
            have hxa : x ≠ u := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx_rest)
            have hxc : x ≠ v := by
              intro hxc_eq
              have hxv : v ∈ q.support := hxc_eq ▸ hx
              let hdrop := (SimpleGraph.Walk.cons hbd rest2).dropUntil w hw_rest
              have hpath_r : (SimpleGraph.Walk.cons hbd rest2).IsPath := hp.1.of_cons
              have hnd_r := hpath_r.support_nodup
              have hspec := SimpleGraph.Walk.take_spec (SimpleGraph.Walk.cons hbd rest2) hw_rest
              have hsupp_app : (q.append hdrop).support = (SimpleGraph.Walk.cons hbd rest2).support :=
                congrArg SimpleGraph.Walk.support hspec
              rw [SimpleGraph.Walk.support_append] at hsupp_app
              rw [← hsupp_app, List.nodup_append] at hnd_r
              have hc_tail : v ∈ hdrop.support.tail := by
                cases hd : hdrop with
                | nil => exact absurd rfl hwc
                | @cons _ y _ _ r =>
                  rw [SimpleGraph.Walk.support_cons, List.tail_cons]
                  exact r.end_mem_support
              exact hnd_r.2.2 v hxv v hc_tail rfl
            exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem u hx_rest),
              by simp [hxa, hxc]⟩
          have haux : ∀ {x y : ℕ} (r : G.adj.Walk x y) (hr : ∀ z ∈ r.support, z ∈ I),
              (G.adj.induce (I : Set ℕ)).Reachable
                ⟨x, hr x r.start_mem_support⟩ ⟨y, hr y r.end_mem_support⟩ := by
            intro x y r hr
            induction r with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              have hstep : (G.adj.induce (I : Set ℕ)).Adj
                  ⟨x, hr x (by simp)⟩ ⟨y, hr y (by simp)⟩ := hxy
              exact hstep.reachable.trans (ih fun u hu => hr u (List.mem_cons_of_mem _ hu))
          exact haux q hq_in_I
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        exact (hreach_b x hx).symm.trans (hreach_b y hy)
      exact ⟨⟨b, hbI⟩, hI_conn, hI_disjZ⟩

/-- Core of `ls15_3_3`, parameterized by an avoidance-step oracle for each pair `i`. -/
private theorem ls15_3_3_core {G : Graph} {g h r : ℕ} (_hg : 1 ≤ g) (_hh : 3 ≤ h)
    (hG : G.IsValid)
    {Z : Finset ℕ} (hZ : Z ⊆ Finset.range G.n)
    {A B : Fin r → Finset ℕ} {k : Fin r → ℕ}
    (_hk : ∀ i, 1 ≤ k i)
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hlink : ∀ i, G.HasZProperLinkage Z (A i) (B i) (ls15M0 g h + ls15N0 g h * (k i - 1)))
    {Atop Btop : Finset ℕ} (hAtop : Atop ⊆ Z) (hBtop : Btop ⊆ Z)
    (hTop_disj : ∀ i, Disjoint (Atop ∪ Btop) (A i ∪ B i))
    (hlink_top : G.HasZProperLinkage Z Atop Btop
      (1 + ∑ i : Fin r, 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1))))
    (hstep : ∀ (i : Fin r) (A' B' : Finset ℕ),
      A' ⊆ A i → B' ⊆ B i →
      A'.card = ls15M0 g h + ls15N0 g h * (k i - 1) →
      B'.card = ls15M0 g h + ls15N0 g h * (k i - 1) →
      (deleteVertsGraph G (Z \ (A i ∪ B i))).HasDisjointPaths A' B' (ls15M0 g h + ls15N0 g h * (k i - 1)) →
      ∀ (Q : Fin (2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1)) + 1) → Finset ℕ),
        (∀ s, Q s ⊆ Finset.range G.n) →
        (∀ s, (deleteVertsGraph G (Z \ (A i ∪ B i))).IsConnectedSet (Q s : Set ℕ)) →
        (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (Q s₁) (Q s₂)) →
        (∀ s, Disjoint (Q s) A' ∧ Disjoint (Q s) B') →
        ∃ s, (deleteVertsGraph G (Z \ (A i ∪ B i))).HasDisjointPathsIn (Finset.range G.n \ Q s) A' B' (k i)) :
    ∃ q : G.XYPath Atop Btop, G.IsZProperPath Z q.walk ∧
      ∀ i : Fin r, (deleteVertsGraph G q.walk.support.toFinset).HasZProperLinkage Z (A i) (B i) (k i) := by
  classical
  let N := 1 + ∑ i : Fin r, 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1))
  obtain ⟨𝒬, h𝒬_prop, h𝒬_disj⟩ := hlink_top
  -- Easy case: some path `𝒬 j` has length 1 (so its support is `{start, finish} ⊆ Atop ∪ Btop`,
  -- disjoint from every `A i ∪ B i` and from `V \ Z`!).
  by_cases hlen1 : ∃ j : Fin N, (𝒬 j).walk.length = 1
  · rcases hlen1 with ⟨j₀, hj₀⟩
    refine ⟨𝒬 j₀, h𝒬_prop j₀, fun i => ?_⟩
    obtain ⟨Pi, hPi_prop, hPi_disj⟩ := hlink i
    have hsupp_sub : (𝒬 j₀).walk.support.toFinset ⊆ Atop ∪ Btop := by
      have haux : ∀ {a b : ℕ} (w : G.adj.Walk a b), w.length = 1 →
          ∀ x ∈ w.support, x = a ∨ x = b := by
        intro a b w hlen x hx
        cases w with
        | nil => simp at hlen
        | cons _ rest =>
          cases rest with
          | nil =>
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            exact hx
          | cons _ _ => simp at hlen
      intro w hw'
      rcases haux (𝒬 j₀).walk hj₀ w (List.mem_toFinset.mp hw') with rfl | rfl
      · exact Finset.mem_union_left _ (𝒬 j₀).start_mem
      · exact Finset.mem_union_right _ (𝒬 j₀).finish_mem
    let idx' : Fin (k i) → Fin (ls15M0 g h + ls15N0 g h * (k i - 1)) := fun t => ⟨t.1, by
      have : 1 ≤ ls15M0 g h := by dsimp [ls15M0]; omega
      have : 1 ≤ ls15N0 g h := Nat.mul_pos (by omega) (by omega)
      have htk := t.2
      have : k i - 1 ≤ ls15N0 g h * (k i - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega⟩
    have hPi_lift : ∀ t : Fin (k i),
        ∃ w : (deleteVertsGraph G (𝒬 j₀).walk.support.toFinset).adj.Walk (Pi (idx' t)).start (Pi (idx' t)).finish,
          w.support = (Pi (idx' t)).walk.support := by
      intro t
      have havoid : ∀ w ∈ (Pi (idx' t)).walk.support, w ∉ (𝒬 j₀).walk.support.toFinset := by
        intro w hw hwQ
        have hwTop : w ∈ Atop ∪ Btop := hsupp_sub hwQ
        have hwZ : w ∈ Z := Finset.union_subset hAtop hBtop hwTop
        rcases (hPi_prop (idx' t)).2.2.2.2 w hw hwZ with rfl | rfl
        · exact Finset.disjoint_left.mp (hTop_disj i) hwTop (Finset.mem_union_left _ (Pi (idx' t)).start_mem)
        · exact Finset.disjoint_left.mp (hTop_disj i) hwTop (Finset.mem_union_right _ (Pi (idx' t)).finish_mem)
      have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b),
          (∀ w ∈ p.support, w ∉ (𝒬 j₀).walk.support.toFinset) →
          ∃ w : (deleteVertsGraph G (𝒬 j₀).walk.support.toFinset).adj.Walk a b,
            w.support = p.support := by
        intro a b p hp
        induction p with
        | nil => exact ⟨.nil, rfl⟩
        | @cons a b c hab _ ih =>
          obtain ⟨q, hq⟩ := ih fun w hw => hp w (List.mem_cons_of_mem _ hw)
          exact ⟨.cons (deleteVertsGraph_adj_iff.mpr ⟨hab, hp a (by simp), hp b (by simp)⟩) q,
            by simp [hq]⟩
      exact haux (Pi (idx' t)).walk havoid
    choose W hW using hPi_lift
    refine ⟨fun t =>
      { start := (Pi (idx' t)).start, finish := (Pi (idx' t)).finish,
        start_mem := (Pi (idx' t)).start_mem, finish_mem := (Pi (idx' t)).finish_mem,
        walk := W t,
        isPath := by rw [SimpleGraph.Walk.isPath_def, hW t]; exact (Pi (idx' t)).isPath.support_nodup },
      fun t => ?_, fun t₁ t₂ hne w hw1 hw2 => ?_⟩
    · refine ⟨by rw [SimpleGraph.Walk.isPath_def, hW t]; exact (Pi (idx' t)).isPath.support_nodup,
        ?_, (hPi_prop (idx' t)).2.2.1, (hPi_prop (idx' t)).2.2.2.1,
        fun w hw => (hPi_prop (idx' t)).2.2.2.2 w (hW t ▸ hw)⟩
      have hlen_eq : (W t).length = (Pi (idx' t)).walk.length := by
        have h1 := (W t).length_support
        have h2 := (Pi (idx' t)).walk.length_support
        have h3 := congrArg List.length (hW t)
        omega
      rw [hlen_eq]; exact (hPi_prop (idx' t)).2.1
    · rw [hW t₁] at hw1; rw [hW t₂] at hw2
      exact hPi_disj (idx' t₁) (idx' t₂)
        (fun heq => hne (Fin.ext (by simpa [idx'] using congrArg Fin.val heq))) w hw1 hw2
  -- Main case: every `𝒬 j` has length ≥ 2, so its interior `I j` is nonempty, connected, and disjoint from `Z`.
  push Not at hlen1
  have h𝒬_len2 : ∀ j : Fin N, 2 ≤ (𝒬 j).walk.length := fun j => by
    have h1 := (h𝒬_prop j).2.1
    have hne := hlen1 j
    omega
  let I : Fin N → Finset ℕ := fun j => (𝒬 j).walk.support.toFinset \ {(𝒬 j).start, (𝒬 j).finish}
  have hI_props : ∀ j : Fin N, (I j).Nonempty ∧ G.IsConnectedSet (I j : Set ℕ) ∧ Disjoint (I j) Z :=
    fun j => zProper_interior_connected (h𝒬_prop j) (h𝒬_len2 j)
  have hI_sub : ∀ j : Fin N, I j ⊆ Finset.range G.n := by
    intro j w hw
    have hw_supp := List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1
    have hst : (𝒬 j).start < G.n := Finset.mem_range.mp (hZ (hAtop (𝒬 j).start_mem))
    have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b), a < G.n → ∀ z ∈ p.support, z < G.n := by
      intro a b p ha
      induction p with
      | nil => intro z hz; simp at hz; exact hz ▸ ha
      | @cons a b c hab _ ih =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha
        · exact ih (hG.adj_lt hab).2 z hz'
    exact Finset.mem_range.mpr (haux (𝒬 j).walk hst w hw_supp)
  have hI_disj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := fun j₁ j₂ hne =>
    Finset.disjoint_left.mpr fun w hw1 hw2 =>
      h𝒬_disj j₁ j₂ hne w (List.mem_toFinset.mp (Finset.mem_sdiff.mp hw1).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp hw2).1)
  -- For each `i : Fin r`, let `Gi := deleteVertsGraph G (Z \ (A i ∪ B i))` and count how many `j`
  -- fail to leave a `k i`-linkage in `Gi \ I j`.
  let Gi : Fin r → Graph := fun i => deleteVertsGraph G (Z \ (A i ∪ B i))
  let Bad : Fin r → Finset (Fin N) := fun i => Finset.univ.filter fun j =>
    ¬ (Gi i).HasDisjointPathsIn (Finset.range G.n \ I j) (A i) (B i) (k i)
  have hBad_card : ∀ i : Fin r,
      (Bad i).card ≤ 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1)) := by
    intro i
    let m₁ := ls15M0 g h + ls15N0 g h * (k i - 1)
    let Ni := 2 * (ls15N0 g h - 1) * m₁ + 1
    by_contra hgt; push Not at hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show Ni ≤ (Bad i).card by dsimp [Ni, m₁]; omega)
    have hSeq : Nonempty (Fin Ni ≃ {j : Fin N // j ∈ S}) :=
      ⟨(Fintype.equivFinOfCardEq (by simp [hScard])).symm⟩
    let e := Classical.choice hSeq
    -- Extract the exact `m₁` start/finish endpoints of the given `Z`-proper `(A i, B i)`-linkage!
    obtain ⟨Pi, hPi_prop, hPi_disj⟩ := hlink i
    let A' := Finset.univ.image fun t : Fin m₁ => (Pi t).start
    let B' := Finset.univ.image fun t : Fin m₁ => (Pi t).finish
    have hA'sub : A' ⊆ A i := Finset.image_subset_iff.mpr fun t _ => (Pi t).start_mem
    have hB'sub : B' ⊆ B i := Finset.image_subset_iff.mpr fun t _ => (Pi t).finish_mem
    have hA'card : A'.card = m₁ := by
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq => by
        by_contra hne
        exact hPi_disj t₁ t₂ hne _ (Pi t₁).walk.start_mem_support
          (by rw [heq]; exact (Pi t₂).walk.start_mem_support))]
      simp
    have hB'card : B'.card = m₁ := by
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq => by
        by_contra hne
        exact hPi_disj t₁ t₂ hne _ (Pi t₁).walk.end_mem_support
          (by rw [heq]; exact (Pi t₂).walk.end_mem_support))]
      simp
    -- Lift `Pi` into `Gi i` (every `Z`-proper `(A i, B i)`-path avoids `Z \ (A i ∪ B i)`!).
    have hPi_in_Gi : (Gi i).HasDisjointPaths A' B' m₁ := by
      have hlift : ∀ t : Fin m₁, ∃ w : (Gi i).adj.Walk (Pi t).start (Pi t).finish,
          w.support = (Pi t).walk.support := by
        intro t
        have hav : ∀ w ∈ (Pi t).walk.support, w ∉ Z \ (A i ∪ B i) := by
          intro w hw hwZ
          have hw' := Finset.mem_sdiff.mp hwZ
          rcases (hPi_prop t).2.2.2.2 w hw hw'.1 with rfl | rfl
          · exact hw'.2 (Finset.mem_union_left _ (Pi t).start_mem)
          · exact hw'.2 (Finset.mem_union_right _ (Pi t).finish_mem)
        have haux : ∀ {a b : ℕ} (p : G.adj.Walk a b), (∀ w ∈ p.support, w ∉ Z \ (A i ∪ B i)) →
            ∃ w : (Gi i).adj.Walk a b, w.support = p.support := by
          intro a b p hp
          induction p with
          | nil => exact ⟨.nil, rfl⟩
          | @cons a b c hab _ ih =>
            obtain ⟨q, hq⟩ := ih fun w hw => hp w (List.mem_cons_of_mem _ hw)
            exact ⟨.cons (deleteVertsGraph_adj_iff.mpr ⟨hab, hp a (by simp), hp b (by simp)⟩) q,
              by simp [hq]⟩
        exact haux (Pi t).walk hav
      choose W hW using hlift
      refine ⟨fun t =>
        { start := (Pi t).start, finish := (Pi t).finish,
          start_mem := Finset.mem_image_of_mem _ (Finset.mem_univ t),
          finish_mem := Finset.mem_image_of_mem _ (Finset.mem_univ t),
          walk := W t,
          isPath := by rw [SimpleGraph.Walk.isPath_def, hW t]; exact (Pi t).isPath.support_nodup },
        fun t₁ t₂ hne w hw1 hw2 => hPi_disj t₁ t₂ hne w (hW t₁ ▸ hw1) (hW t₂ ▸ hw2)⟩
    -- Each `I (e s)` is connected in `Gi i` (since it is disjoint from `Z`).
    have hI_conn_Gi : ∀ s : Fin Ni, (Gi i).IsConnectedSet (I (e s).1 : Set ℕ) := by
      intro s
      have hc := (hI_props (e s).1).2.1
      have hdz := (hI_props (e s).1).2.2
      refine { nonempty := hc.nonempty, preconnected := ?_ }
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨p⟩ := hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let emb : G.adj.induce (I (e s).1 : Set ℕ) →g (Gi i).adj.induce (I (e s).1 : Set ℕ) :=
        ⟨id, fun {x y} hxy => deleteVertsGraph_adj_iff.mpr
          ⟨hxy, fun h => Finset.disjoint_left.mp hdz x.2 (Finset.mem_sdiff.mp h).1,
                fun h => Finset.disjoint_left.mp hdz y.2 (Finset.mem_sdiff.mp h).1⟩⟩
      exact ⟨p.map emb⟩
    -- Apply `hstep` to `Gi i`, `A'`, `B'`, and `I ∘ e`!
    obtain ⟨s₀, R', hR'V, hR'disj⟩ := hstep i A' B' hA'sub hB'sub
      hA'card hB'card hPi_in_Gi (fun s => I (e s).1)
      (fun s => hI_sub (e s).1) hI_conn_Gi
      (fun s₁ s₂ hne => hI_disj _ _ (fun h => hne (e.injective (Subtype.ext h))))
      (fun s => ⟨(hI_props (e s).1).2.2.mono_right (hA'sub.trans (hAZ i)),
                 (hI_props (e s).1).2.2.mono_right (hB'sub.trans (hBZ i))⟩)
    -- Contradiction: `e s₀ ∈ Bad i`!
    have hbad := (Finset.mem_filter.mp (hSsub (e s₀).2)).2
    apply hbad
    exact ⟨fun t =>
      { start := (R' t).start, finish := (R' t).finish,
        start_mem := hA'sub (R' t).start_mem, finish_mem := hB'sub (R' t).finish_mem,
        walk := (R' t).walk, isPath := (R' t).isPath },
      hR'V, hR'disj⟩
  -- By union bound, `|⋃ i, Bad i| ≤ ∑ i, |Bad i| < N`, so some `j₀ : Fin N` avoids every `Bad i`!
  have hex_good : ∃ j₀ : Fin N, ∀ i : Fin r, j₀ ∉ Bad i := by
    by_contra hall
    push Not at hall
    have hcov : (Finset.univ : Finset (Fin N)) ⊆ Finset.univ.biUnion Bad := fun j _ => by
      obtain ⟨i, hi⟩ := hall j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hle : N ≤ ∑ i : Fin r, (Bad i).card := by
      calc N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ (Finset.univ.biUnion Bad).card := Finset.card_le_card hcov
        _ ≤ ∑ i : Fin r, (Bad i).card := Finset.card_biUnion_le
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hBad_card i
    dsimp [N] at hle; omega
  obtain ⟨j₀, hj₀_good⟩ := hex_good
  refine ⟨𝒬 j₀, h𝒬_prop j₀, fun i => ?_⟩
  have hok : (Gi i).HasDisjointPathsIn (Finset.range G.n \ I j₀) (A i) (B i) (k i) := by
    by_contra hnot
    exact hj₀_good i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  obtain ⟨R, hRV, hRdisj⟩ := hok
  -- Every path `R t` lives in `Gi i` (so avoids `Z \ (A i ∪ B i)`) and avoids `I j₀`.
  -- Since `Atop ∪ Btop ⊆ Z \ (A i ∪ B i)`, `R t` avoids ALL of `(𝒬 j₀).walk.support`!
  let Gdel := deleteVertsGraph G (𝒬 j₀).walk.support.toFinset
  have htrim : ∀ t : Fin (k i),
      ∃ q : Gdel.XYPath (A i) (B i), Gdel.IsZProperPath Z q.walk ∧
        ∀ w ∈ q.walk.support, w ∈ (R t).walk.support := by
    intro t
    have hav_Z : ∀ w ∈ (R t).walk.support, w ∈ Z → w ∈ A i ∨ w ∈ B i := by
      have haux : ∀ {a b : ℕ} (p : (Gi i).adj.Walk a b), a ∈ A i →
          ∀ x ∈ p.support, x ∈ Z → x ∈ A i ∨ x ∈ B i := by
        intro a b p ha
        cases p with
        | nil =>
          intro x hx _
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact Or.inl (hx ▸ ha)
        | @cons a b c hab rest =>
          have hno : ∀ {u v : ℕ} (r : (Gi i).adj.Walk u v), 1 ≤ r.length →
              ∀ z ∈ r.support, z ∉ Z \ (A i ∪ B i) := by
            intro u v r
            induction r with
            | nil => intro h; simp at h
            | @cons u v w huv r' ihr =>
              intro _ z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact (deleteVertsGraph_adj_iff.mp huv).2.1
              · cases r' with
                | nil =>
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
                  exact hz' ▸ (deleteVertsGraph_adj_iff.mp huv).2.2
                | cons _ _ => exact ihr (by simp) z hz'
          intro x hx hxZ
          have hnot := hno (.cons hab rest) (by simp) x hx
          by_contra hneither; push Not at hneither
          exact hnot (Finset.mem_sdiff.mpr ⟨hxZ, by simp [hneither.1, hneither.2]⟩)
      exact haux (R t).walk (R t).start_mem
    -- Lift `(R t).walk` into `Gdel`!
    have hlift_Gdel : ∃ w : Gdel.adj.Walk (R t).start (R t).finish, w.support = (R t).walk.support := by
      have hav_Q : ∀ x ∈ (R t).walk.support, x ∉ (𝒬 j₀).walk.support.toFinset := by
        intro x hx hxQ
        by_cases hend : x = (𝒬 j₀).start ∨ x = (𝒬 j₀).finish
        · have hxTop : x ∈ Atop ∪ Btop := by
            rcases hend with rfl | rfl
            · exact Finset.mem_union_left _ (𝒬 j₀).start_mem
            · exact Finset.mem_union_right _ (𝒬 j₀).finish_mem
          have hxAB := hav_Z x hx (Finset.union_subset hAtop hBtop hxTop)
          exact Finset.disjoint_left.mp (hTop_disj i) hxTop (Finset.mem_union.mpr hxAB)
        · push Not at hend
          have hxI : x ∈ I j₀ := Finset.mem_sdiff.mpr ⟨hxQ, by simp [hend.1, hend.2]⟩
          exact (Finset.mem_sdiff.mp (hRV t x hx)).2 hxI
      have haux : ∀ {a b : ℕ} (p : (Gi i).adj.Walk a b),
          (∀ x ∈ p.support, x ∉ (𝒬 j₀).walk.support.toFinset) →
          ∃ w : Gdel.adj.Walk a b, w.support = p.support := by
        intro a b p hp
        induction p with
        | nil => exact ⟨.nil, rfl⟩
        | @cons a b c hab _ ih =>
          obtain ⟨q, hq⟩ := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
          exact ⟨.cons (deleteVertsGraph_adj_iff.mpr
            ⟨(deleteVertsGraph_adj_iff.mp hab).1, hp a (by simp), hp b (by simp)⟩) q,
            by simp [hq]⟩
      exact haux (R t).walk hav_Q
    obtain ⟨w, hw_supp⟩ := hlift_Gdel
    obtain ⟨q, hq_prop, hq_sub⟩ := trim_to_zProper (hAZ i) (hBZ i) (hAB_disj i)
      (R t).start_mem (R t).finish_mem w (fun x hx => hav_Z x (hw_supp ▸ hx))
    exact ⟨q, hq_prop, fun x hx => hw_supp ▸ hq_sub x hx⟩
  choose Q' hQ'_prop hQ'_sub using htrim
  exact ⟨Q', hQ'_prop, fun t₁ t₂ hne w hw1 hw2 =>
    hRdisj t₁ t₂ hne w (hQ'_sub t₁ w hw1) (hQ'_sub t₂ w hw2)⟩

/-- **Leaf and Seymour (2015), `3.3` (Single-step multi-pair `Z`-proper path extraction):**
Given a valid graph `G` with no `grid g g` minor and no `K_{h, h}` minor, `Z ⊆ V(G)`, `r` pairs
`(A i, B i)` of subsets of `Z` with `Z`-proper linkages of sizes `m₀ + n₀ (k i - 1)`, and a top
pair `(A_top, B_top)` disjoint from all `A i ∪ B i` with a `Z`-proper linkage of size
`1 + ∑ i, 2 (n₀ - 1) (m₀ + n₀ (k i - 1))`, there exists a `Z`-proper `(A_top, B_top)`-path `q`
such that `deleteVertsGraph G q.walk.support.toFinset` still contains a `Z`-proper `(A i, B i)`-linkage
of size `k i` for every `i : Fin r`. -/
public theorem ls15_3_3 {G : Graph} {g h r : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hG : G.IsValid)
    (hnoG : ¬ (grid g g).HasMinor G)
    (hnoK : ¬ (completeBipartite h h).HasMinor G)
    {Z : Finset ℕ} (hZ : Z ⊆ Finset.range G.n)
    {A B : Fin r → Finset ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i)
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hlink : ∀ i, G.HasZProperLinkage Z (A i) (B i) (ls15M0 g h + ls15N0 g h * (k i - 1)))
    {Atop Btop : Finset ℕ} (hAtop : Atop ⊆ Z) (hBtop : Btop ⊆ Z)
    (hTop_disj : ∀ i, Disjoint (Atop ∪ Btop) (A i ∪ B i))
    (hlink_top : G.HasZProperLinkage Z Atop Btop
      (1 + ∑ i : Fin r, 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1)))) :
    ∃ q : G.XYPath Atop Btop, G.IsZProperPath Z q.walk ∧
      ∀ i : Fin r, (deleteVertsGraph G q.walk.support.toFinset).HasZProperLinkage Z (A i) (B i) (k i) :=
  ls15_3_3_core hg hh hG hZ hk hAZ hBZ hAB_disj hlink hAtop hBtop hTop_disj hlink_top
    fun i _ _ hA' hB' hAc hBc hlk Q hQsub hQconn hQdisj hQAB =>
      ls15_3_1 hg hh (hk i) (deleteVertsGraph_isValid hG _)
        (fun h => hnoG (deleteVertsGraph_hasMinor h))
        (fun h => hnoK (deleteVertsGraph_hasMinor h))
        ((hA'.trans (hAZ i)).trans hZ) ((hB'.trans (hBZ i)).trans hZ)
        hAc hBc hlk Q hQsub hQconn hQdisj hQAB

/-- **Anchored version of `ls15_3_3`:** replaces `¬ grid g g` and `¬ K_{h, h}` with
`¬ G.HasAnchoredGrid Z g` (for `g ≥ 2`, `h ≥ g * g`). -/
public theorem ls15_3_3_anchored {G : Graph} {g h r : ℕ} (hg : 2 ≤ g) (hh : g * g ≤ h)
    (hG : G.IsValid)
    {Z : Finset ℕ} (hZ : Z ⊆ Finset.range G.n) (hnoZ : ¬ G.HasAnchoredGrid Z g)
    {A B : Fin r → Finset ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i)
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hlink : ∀ i, G.HasZProperLinkage Z (A i) (B i) (ls15M0 g h + ls15N0 g h * (k i - 1)))
    {Atop Btop : Finset ℕ} (hAtop : Atop ⊆ Z) (hBtop : Btop ⊆ Z)
    (hTop_disj : ∀ i, Disjoint (Atop ∪ Btop) (A i ∪ B i))
    (hlink_top : G.HasZProperLinkage Z Atop Btop
      (1 + ∑ i : Fin r, 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k i - 1)))) :
    ∃ q : G.XYPath Atop Btop, G.IsZProperPath Z q.walk ∧
      ∀ i : Fin r, (deleteVertsGraph G q.walk.support.toFinset).HasZProperLinkage Z (A i) (B i) (k i) :=
  ls15_3_3_core (by omega) (by have : 4 ≤ g * g := Nat.mul_le_mul hg hg; omega)
    hG hZ hk hAZ hBZ hAB_disj hlink hAtop hBtop hTop_disj hlink_top
    fun i _ _ hA' hB' hAc hBc hlk Q hQsub hQconn hQdisj hQAB =>
      ls15_3_1_anchored hg hh (hk i) (deleteVertsGraph_isValid hG _)
        (fun h => hnoZ (hasAnchoredGrid_mono (hA'.trans (hAZ i)) (deleteVertsGraph_hasAnchoredGrid h)))
        ((hA'.trans (hAZ i)).trans hZ) ((hB'.trans (hBZ i)).trans hZ)
        hAc hBc hlk Q hQsub hQconn hQdisj hQAB

/-! ## Coefficient bounds and inductive multi-pair extraction (`3.4` and `3.5`) -/

public section

lemma ls15Coeff_pos (g h m : ℕ) (i : Fin (m + 1)) : 1 ≤ ls15Coeff g h m i := by
  induction m with
  | zero => simp [ls15Coeff]
  | succ m _ =>
    unfold ls15Coeff
    split_ifs with hi
    · dsimp [ls15M0]; omega
    · omega

/-- Sum bound on the Section 3.4 coefficients:
`∑ i : Fin (m + 1), ls15Coeff g h m i ≤ (2 * n₀ * (m₀ + n₀))^m`. -/
theorem ls15Coeff_sum_le {g h : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h) (m : ℕ) :
    ∑ i : Fin (m + 1), ls15Coeff g h m i ≤
      (2 * ls15N0 g h * (ls15M0 g h + ls15N0 g h)) ^ m := by
  induction m with
  | zero => simp [ls15Coeff]
  | succ m ih =>
    let m₀ := ls15M0 g h
    let n₀ := ls15N0 g h
    have hn₀_pos : 1 ≤ n₀ := Nat.mul_pos (by omega) (by omega)
    let f : Fin (m + 1) → ℕ := fun j => m₀ + n₀ * (ls15Coeff g h m j - 1)
    let X := ∑ j : Fin (m + 1), f j
    have hsplit : ∑ i : Fin (m + 2), ls15Coeff g h (m + 1) i =
        X + (1 + ∑ j : Fin (m + 1), 2 * (n₀ - 1) * f j) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [ls15Coeff, f, m₀, n₀, j.2]
      · simp [ls15Coeff, f, m₀, n₀]
    have hfactor : ∑ j : Fin (m + 1), 2 * (n₀ - 1) * f j = 2 * (n₀ - 1) * X :=
      (Finset.mul_sum Finset.univ f (2 * (n₀ - 1))).symm
    have hX_pos : 1 ≤ X := by
      have h0 : 1 ≤ f ⟨0, by omega⟩ := by dsimp [f, m₀, ls15M0]; omega
      exact h0.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have hX_le : X ≤ (m₀ + n₀) * ∑ j : Fin (m + 1), ls15Coeff g h m j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := ls15Coeff_pos g h m j
      have h1 : m₀ ≤ m₀ * ls15Coeff g h m j := Nat.le_mul_of_pos_right m₀ hc
      have h2 : n₀ * (ls15Coeff g h m j - 1) ≤ n₀ * ls15Coeff g h m j :=
        Nat.mul_le_mul_left n₀ (Nat.sub_le _ _)
      dsimp [f]; rw [Nat.add_mul]; omega
    have hstep : X + (1 + 2 * (n₀ - 1) * X) ≤ 2 * n₀ * X := by
      have h1 : 2 * (n₀ - 1) * X + 2 * X = 2 * n₀ * X := by
        calc 2 * (n₀ - 1) * X + 2 * X = (2 * (n₀ - 1) + 2) * X := by ring
          _ = 2 * n₀ * X := by congr 1; omega
      omega
    calc ∑ i : Fin (m + 2), ls15Coeff g h (m + 1) i
        = X + (1 + 2 * (n₀ - 1) * X) := by rw [hsplit, hfactor]
      _ ≤ 2 * n₀ * X := hstep
      _ ≤ 2 * n₀ * ((m₀ + n₀) * ∑ j : Fin (m + 1), ls15Coeff g h m j) :=
          Nat.mul_le_mul_left _ hX_le
      _ = (2 * n₀ * (m₀ + n₀)) * ∑ j : Fin (m + 1), ls15Coeff g h m j := by ring
      _ ≤ (2 * n₀ * (m₀ + n₀)) * (2 * n₀ * (m₀ + n₀)) ^ m := Nat.mul_le_mul_left _ ih
      _ = (2 * n₀ * (m₀ + n₀)) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Specialization at `g = 2 * h` (`h ≥ 3`): `2 * n₀ * (m₀ + n₀) ≤ 160 * h^4`. -/
theorem ls15_base_le_160 {h : ℕ} (hh : 3 ≤ h) :
    2 * ls15N0 (2 * h) h * (ls15M0 (2 * h) h + ls15N0 (2 * h) h) ≤ 160 * h ^ 4 := by
  have hn₀ : ls15N0 (2 * h) h ≤ 5 * h ^ 2 := by
    dsimp [ls15N0]
    have : 2 * (2 * h) + h - 2 ≤ 5 * h := by omega
    calc h * (2 * (2 * h) + h - 2) ≤ h * (5 * h) := Nat.mul_le_mul_left h this
      _ = 5 * h ^ 2 := by ring
  have hm₀ : ls15M0 (2 * h) h ≤ 8 * h ^ 2 := by
    dsimp [ls15M0]
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 3 := ⟨h - 3, by omega⟩
    have ha : 2 * (2 * (k + 3)) + 1 = 4 * k + 13 := by omega
    have hb : 2 * (k + 3) - 5 = 2 * k + 1 := by omega
    have h1 : (2 * (2 * (k + 3)) + 1) * (2 * (k + 3) - 5) + 2 =
        (4 * k + 13) * (2 * k + 1) + 2 := by rw [ha, hb]
    have h2 : (4 * k + 13) * (2 * k + 1) + 2 = 8 * k ^ 2 + 30 * k + 15 := by ring
    have h3 : 8 * (k + 3) ^ 2 = 8 * k ^ 2 + 48 * k + 72 := by ring
    omega
  calc 2 * ls15N0 (2 * h) h * (ls15M0 (2 * h) h + ls15N0 (2 * h) h)
      ≤ 2 * (5 * h ^ 2) * (8 * h ^ 2 + 5 * h ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn₀) (Nat.add_le_add hm₀ hn₀)
    _ = 130 * h ^ 4 := by ring
    _ ≤ 160 * h ^ 4 := Nat.mul_le_mul_right _ (by omega)

/-- **Leaf and Seymour (2015), `3.4` (Inductive multi-pair `Z`-proper linkage extraction):**
Given a valid graph `G` excluding `grid g g` and `K_{h, h}`, `Z ⊆ V(G)`, and `m + 1` pairwise
disjoint pairs `(A i, B i)` of subsets of `Z` with `Z`-proper linkages of sizes `ls15Coeff g h m i`,
there exist `m + 1` pairwise vertex-disjoint `Z`-proper paths joining `A i` to `B i`. -/
theorem ls15_3_4 {G : Graph} {g h m : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hG : G.IsValid)
    (hnoG : ¬ (grid g g).HasMinor G)
    (hnoK : ¬ (completeBipartite h h).HasMinor G)
    {Z : Finset ℕ} (hZ : Z ⊆ Finset.range G.n)
    {A B : Fin (m + 1) → Finset ℕ}
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hpair_disj : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (hlink : ∀ i, G.HasZProperLinkage Z (A i) (B i) (ls15Coeff g h m i)) :
    ∃ Q : ∀ i : Fin (m + 1), G.XYPath (A i) (B i),
      (∀ i, G.IsZProperPath Z (Q i).walk) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (Q i).walk.support, v ∉ (Q j).walk.support) := by
  induction m generalizing G with
  | zero =>
    obtain ⟨P, hPprop, _⟩ := hlink ⟨0, by omega⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i j hne => absurd (Fin.ext (by omega)) hne⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact hi ▸ P ⟨0, by simp [ls15Coeff]⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; exact hPprop ⟨0, by simp [ls15Coeff]⟩
  | succ m ih =>
    -- Apply `ls15_3_3` to the first `m + 1` pairs and the last pair `Fin.last (m + 1)`.
    let A' : Fin (m + 1) → Finset ℕ := fun i => A i.castSucc
    let B' : Fin (m + 1) → Finset ℕ := fun i => B i.castSucc
    let k' : Fin (m + 1) → ℕ := fun i => ls15Coeff g h m i
    have hlink_pre : ∀ i : Fin (m + 1),
        G.HasZProperLinkage Z (A' i) (B' i) (ls15M0 g h + ls15N0 g h * (k' i - 1)) := by
      intro i
      have heq : ls15Coeff g h (m + 1) i.castSucc = ls15M0 g h + ls15N0 g h * (k' i - 1) := by
        simp [ls15Coeff, k', i.2]
      exact heq ▸ hlink i.castSucc
    have hlink_top : G.HasZProperLinkage Z (A (Fin.last (m + 1))) (B (Fin.last (m + 1)))
        (1 + ∑ i : Fin (m + 1), 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k' i - 1))) := by
      have heq : ls15Coeff g h (m + 1) (Fin.last (m + 1)) =
          1 + ∑ i : Fin (m + 1), 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k' i - 1)) := by
        simp [ls15Coeff, k']
      exact heq ▸ hlink (Fin.last (m + 1))
    obtain ⟨qTop, hqTop_prop, hlink_del⟩ := ls15_3_3 hg hh hG hnoG hnoK hZ
      (fun i => ls15Coeff_pos g h m i) (fun i => hAZ i.castSucc) (fun i => hBZ i.castSucc)
      (fun i => hAB_disj i.castSucc) hlink_pre
      (hAZ (Fin.last (m + 1))) (hBZ (Fin.last (m + 1)))
      (fun i => hpair_disj (Fin.last (m + 1)) i.castSucc (Fin.castSucc_lt_last i).ne.symm)
      hlink_top
    let Gdel := deleteVertsGraph G qTop.walk.support.toFinset
    obtain ⟨Qpre, hQpre_prop, hQpre_disj⟩ := ih
      (deleteVertsGraph_isValid hG _)
      (fun h => hnoG (deleteVertsGraph_hasMinor h))
      (fun h => hnoK (deleteVertsGraph_hasMinor h))
      hZ (fun i => hAZ i.castSucc) (fun i => hBZ i.castSucc)
      (fun i => hAB_disj i.castSucc)
      (fun i j hne => hpair_disj i.castSucc j.castSucc (fun h => hne (Fin.castSucc_injective _ h)))
      hlink_del
    -- Lift `Qpre` from `Gdel` back to `G` (and note every `Qpre i` has length ≥ 1, hence avoids `qTop`).
    let emb : Gdel.adj →g G.adj := ⟨id, fun h => (deleteVertsGraph_adj_iff.mp h).1⟩
    have hQpre_avoid : ∀ (i : Fin (m + 1)) (v : ℕ),
        v ∈ (Qpre i).walk.support → v ∉ qTop.walk.support := by
      intro i v hv hvTop
      have hlen : 1 ≤ (Qpre i).walk.length := (hQpre_prop i).2.1
      have haux : ∀ {a b : ℕ} (w : Gdel.adj.Walk a b), 1 ≤ w.length →
          ∀ x ∈ w.support, x ∉ qTop.walk.support.toFinset := by
        intro a b w
        induction w with
        | nil => intro h; simp at h
        | @cons a b c hab rest ihw =>
          intro _ x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (deleteVertsGraph_adj_iff.mp hab).2.1
          · cases rest with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx'
              exact hx' ▸ (deleteVertsGraph_adj_iff.mp hab).2.2
            | cons _ _ => exact ihw (by simp) x hx'
      exact haux (Qpre i).walk hlen v hv (List.mem_toFinset.mpr hvTop)
    let liftPath : ∀ i : Fin (m + 1), G.XYPath (A' i) (B' i) := fun i =>
      { start := (Qpre i).start, finish := (Qpre i).finish,
        start_mem := (Qpre i).start_mem, finish_mem := (Qpre i).finish_mem,
        walk := (Qpre i).walk.map emb,
        isPath := (Qpre i).isPath.map Function.injective_id }
    have hlift_supp : ∀ i, (liftPath i).walk.support = (Qpre i).walk.support := fun i => by
      simp [liftPath, SimpleGraph.Walk.support_map, emb]
    let Qall : ∀ i : Fin (m + 1 + 1), G.XYPath (A i) (B i) :=
      Fin.lastCases (motive := fun i => G.XYPath (A i) (B i)) qTop liftPath
    have hQ_last : Qall (Fin.last (m + 1)) = qTop := by simp [Qall]
    have hQ_cast : ∀ i' : Fin (m + 1), Qall i'.castSucc = liftPath i' := fun i' => by simp [Qall]
    refine ⟨Qall, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun i => G.IsZProperPath Z (Qall i).walk) ?_ ?_ i
      · rw [hQ_last]; exact hqTop_prop
      · intro i'
        rw [hQ_cast i']
        have hp := hQpre_prop i'
        refine ⟨(liftPath i').isPath, ?_, hp.2.2.1, hp.2.2.2.1,
          fun w hw => hp.2.2.2.2 w (hlift_supp i' ▸ hw)⟩
        simpa [liftPath] using hp.2.1
    · intro i j hne v hvi hvj
      refine Fin.lastCases
        (motive := fun i => ∀ (hne : i ≠ j), v ∈ (Qall i).walk.support → v ∉ (Qall j).walk.support)
        ?_ ?_ i hne hvi hvj
      · intro hne1 hvi1 hvj1
        refine Fin.lastCases
          (motive := fun j => ∀ (hne : Fin.last (m + 1) ≠ j),
            v ∈ (Qall (Fin.last (m + 1))).walk.support → v ∉ (Qall j).walk.support)
          ?_ ?_ j hne1 hvi1 hvj1
        · intro hne2; exact absurd rfl hne2
        · intro j' _ hvi2 hvj2
          rw [hQ_last] at hvi2
          rw [hQ_cast j', hlift_supp j'] at hvj2
          exact hQpre_avoid j' v hvj2 hvi2
      · intro i' hne1 hvi1 hvj1
        refine Fin.lastCases
          (motive := fun j => ∀ (hne : i'.castSucc ≠ j),
            v ∈ (Qall i'.castSucc).walk.support → v ∉ (Qall j).walk.support)
          ?_ ?_ j hne1 hvi1 hvj1
        · intro _ hvi2 hvj2
          rw [hQ_cast i', hlift_supp i'] at hvi2
          rw [hQ_last] at hvj2
          exact hQpre_avoid i' v hvi2 hvj2
        · intro j' hne2 hvi2 hvj2
          rw [hQ_cast i', hlift_supp i'] at hvi2
          rw [hQ_cast j', hlift_supp j'] at hvj2
          exact hQpre_disj i' j' (fun h => hne2 (congrArg Fin.castSucc h)) v hvi2 hvj2

/-- **Leaf and Seymour (2015), `3.5` (Multi-pair `Z`-proper linkage from a linked set `Z`):**
If `G` is valid with no `grid g g` minor and no `K_{h, h}` minor, `Z` is linked in `G`, and
`(A i, B i)` (`i : Fin (m + 1)`) are pairwise disjoint subsets of `Z` with
`|A i| = |B i| = ls15Coeff g h m i`, then `G` contains `m + 1` pairwise vertex-disjoint
`Z`-proper paths joining `A i` to `B i`. -/
theorem ls15_3_5 {G : Graph} {g h m : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hG : G.IsValid)
    (hnoG : ¬ (grid g g).HasMinor G)
    (hnoK : ¬ (completeBipartite h h).HasMinor G)
    {Z : Finset ℕ} (hZ_linked : G.IsLinkedSet Z)
    {A B : Fin (m + 1) → Finset ℕ}
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hA_card : ∀ i, (A i).card = ls15Coeff g h m i)
    (hB_card : ∀ i, (B i).card = ls15Coeff g h m i)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hpair_disj : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) :
    ∃ Q : ∀ i : Fin (m + 1), G.XYPath (A i) (B i),
      (∀ i, G.IsZProperPath Z (Q i).walk) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (Q i).walk.support, v ∉ (Q j).walk.support) := by
  classical
  -- For each `i`, extract a `Z`-proper `(A i, B i)`-linkage of size `ls15Coeff g h m i`
  -- by applying `hZ_linked` to `A' := A i ∪ (Z \ (A i ∪ B i))` and `B' := B i ∪ (Z \ (A i ∪ B i))`!
  have hlink : ∀ i : Fin (m + 1), G.HasZProperLinkage Z (A i) (B i) (ls15Coeff g h m i) := by
    intro i
    let W := Z \ (A i ∪ B i)
    let A' := A i ∪ W
    let B' := B i ∪ W
    have hAW : Disjoint (A i) W := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
    have hBW : Disjoint (B i) W := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
    have hA'sub : A' ⊆ Z := Finset.union_subset (hAZ i) Finset.sdiff_subset
    have hB'sub : B' ⊆ Z := Finset.union_subset (hBZ i) Finset.sdiff_subset
    have hcard_eq : A'.card = B'.card := by
      rw [Finset.card_union_of_disjoint hAW, Finset.card_union_of_disjoint hBW, hA_card i, hB_card i]
    obtain ⟨P, hPdisj⟩ := hZ_linked.2 A' B' hA'sub hB'sub hcard_eq
    -- Every `x ∈ A'` is the start of a unique path `P t`, and every `y ∈ B'` is the finish of a unique path.
    have hstart_inj : Function.Injective (fun t : Fin A'.card => (P t).start) := by
      intro t₁ t₂ heq
      dsimp only at heq
      by_contra hne
      exact hPdisj t₁ t₂ hne _ (P t₁).walk.start_mem_support
        (by rw [heq]; exact (P t₂).walk.start_mem_support)
    have hstart_surj : ∀ x ∈ A', ∃ t : Fin A'.card, (P t).start = x := by
      intro x hx
      have himg : Finset.univ.image (fun t : Fin A'.card => (P t).start) = A' :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun t _ => (P t).start_mem)
          (by rw [Finset.card_image_of_injective _ hstart_inj, Finset.card_univ, Fintype.card_fin])
      rw [← himg] at hx
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx
      exact ⟨t, ht⟩
    -- Enumerate `A i` via `eA : Fin (ls15Coeff g h m i) ≃ {a // a ∈ A i}`.
    have heqA : Nonempty (Fin (ls15Coeff g h m i) ≃ {a : ℕ // a ∈ A i}) :=
      ⟨(Fintype.equivFinOfCardEq (by simp [hA_card i])).symm⟩
    let eA := Classical.choice heqA
    let idxA : Fin (ls15Coeff g h m i) → Fin A'.card := fun s =>
      (hstart_surj (eA s).1 (Finset.mem_union_left _ (eA s).2)).choose
    have hidxA_start : ∀ s, (P (idxA s)).start = (eA s).1 := fun s =>
      (hstart_surj (eA s).1 (Finset.mem_union_left _ (eA s).2)).choose_spec
    have hidxA_inj : Function.Injective idxA := fun s₁ s₂ heq =>
      eA.injective (Subtype.ext (by rw [← hidxA_start s₁, ← hidxA_start s₂, heq]))
    -- Every path `P (idxA s)` avoids `W` (since each `w ∈ W` is the start of a DIFFERENT path in `P`)!
    have havoid_W : ∀ s (w : ℕ), w ∈ (P (idxA s)).walk.support → w ∉ W := by
      intro s w hw hwW
      obtain ⟨t, ht⟩ := hstart_surj w (Finset.mem_union_right _ hwW)
      have htne : idxA s ≠ t := by
        intro heq
        have : (eA s).1 = w := by rw [← hidxA_start s, heq, ht]
        exact Finset.disjoint_left.mp hAW (eA s).2 (this ▸ hwW)
      exact hPdisj (idxA s) t htne w hw (ht ▸ (P t).walk.start_mem_support)
    have hfinish_Bi : ∀ s, (P (idxA s)).finish ∈ B i := fun s =>
      (Finset.mem_union.mp (P (idxA s)).finish_mem).resolve_right
        (havoid_W s _ (P (idxA s)).walk.end_mem_support)
    -- Trim each `P (idxA s)` to a `Z`-proper `(A i, B i)`-path!
    have htrim : ∀ s : Fin (ls15Coeff g h m i),
        ∃ q : G.XYPath (A i) (B i), G.IsZProperPath Z q.walk ∧
          ∀ w ∈ q.walk.support, w ∈ (P (idxA s)).walk.support := by
      intro s
      refine trim_to_zProper (hAZ i) (hBZ i) (hAB_disj i)
        (hidxA_start s ▸ (eA s).2) (hfinish_Bi s) (P (idxA s)).walk ?_
      intro w hw hwZ
      by_contra hnot; push Not at hnot
      exact havoid_W s w hw (Finset.mem_sdiff.mpr ⟨hwZ, by simp [hnot.1, hnot.2]⟩)
    choose Qs hQs_prop hQs_sub using htrim
    exact ⟨Qs, hQs_prop, fun s₁ s₂ hne w hw1 hw2 =>
      hPdisj (idxA s₁) (idxA s₂) (fun h => hne (hidxA_inj h)) w
        (hQs_sub s₁ w hw1) (hQs_sub s₂ w hw2)⟩
  exact ls15_3_4 hg hh hG hnoG hnoK hZ_linked.1 hAZ hBZ hAB_disj hpair_disj hlink

/-- **Anchored version of `ls15_3_4`:** inductive multi-pair `Z`-proper linkage extraction assuming
only `¬ G.HasAnchoredGrid Z g` (for `g ≥ 2`, `h ≥ g * g`). -/
theorem ls15_3_4_anchored {G : Graph} {g h m : ℕ} (hg : 2 ≤ g) (hh : g * g ≤ h)
    (hG : G.IsValid)
    {Z : Finset ℕ} (hZ : Z ⊆ Finset.range G.n) (hnoZ : ¬ G.HasAnchoredGrid Z g)
    {A B : Fin (m + 1) → Finset ℕ}
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hpair_disj : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (hlink : ∀ i, G.HasZProperLinkage Z (A i) (B i) (ls15Coeff g h m i)) :
    ∃ Q : ∀ i : Fin (m + 1), G.XYPath (A i) (B i),
      (∀ i, G.IsZProperPath Z (Q i).walk) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (Q i).walk.support, v ∉ (Q j).walk.support) := by
  induction m generalizing G with
  | zero =>
    obtain ⟨P, hPprop, _⟩ := hlink ⟨0, by omega⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i j hne => absurd (Fin.ext (by omega)) hne⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact hi ▸ P ⟨0, by simp [ls15Coeff]⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; exact hPprop ⟨0, by simp [ls15Coeff]⟩
  | succ m ih =>
    let A' : Fin (m + 1) → Finset ℕ := fun i => A i.castSucc
    let B' : Fin (m + 1) → Finset ℕ := fun i => B i.castSucc
    let k' : Fin (m + 1) → ℕ := fun i => ls15Coeff g h m i
    have hlink_pre : ∀ i : Fin (m + 1),
        G.HasZProperLinkage Z (A' i) (B' i) (ls15M0 g h + ls15N0 g h * (k' i - 1)) := fun i => by
      have heq : ls15Coeff g h (m + 1) i.castSucc = ls15M0 g h + ls15N0 g h * (k' i - 1) := by
        simp [ls15Coeff, k', i.2]
      exact heq ▸ hlink i.castSucc
    have hlink_top : G.HasZProperLinkage Z (A (Fin.last (m + 1))) (B (Fin.last (m + 1)))
        (1 + ∑ i : Fin (m + 1), 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k' i - 1))) := by
      have heq : ls15Coeff g h (m + 1) (Fin.last (m + 1)) =
          1 + ∑ i : Fin (m + 1), 2 * (ls15N0 g h - 1) * (ls15M0 g h + ls15N0 g h * (k' i - 1)) := by
        simp [ls15Coeff, k']
      exact heq ▸ hlink (Fin.last (m + 1))
    obtain ⟨qTop, hqTop_prop, hlink_del⟩ := ls15_3_3_anchored hg hh hG hZ hnoZ
      (fun i => ls15Coeff_pos g h m i) (fun i => hAZ i.castSucc) (fun i => hBZ i.castSucc)
      (fun i => hAB_disj i.castSucc) hlink_pre
      (hAZ (Fin.last (m + 1))) (hBZ (Fin.last (m + 1)))
      (fun i => hpair_disj (Fin.last (m + 1)) i.castSucc (Fin.castSucc_lt_last i).ne.symm)
      hlink_top
    let Gdel := deleteVertsGraph G qTop.walk.support.toFinset
    obtain ⟨Qpre, hQpre_prop, hQpre_disj⟩ := ih (deleteVertsGraph_isValid hG _) hZ
      (fun h => hnoZ (deleteVertsGraph_hasAnchoredGrid h))
      (fun i => hAZ i.castSucc) (fun i => hBZ i.castSucc) (fun i => hAB_disj i.castSucc)
      (fun i j hne => hpair_disj i.castSucc j.castSucc (fun h => hne (Fin.castSucc_injective _ h)))
      hlink_del
    let emb : Gdel.adj →g G.adj := ⟨id, fun h => (deleteVertsGraph_adj_iff.mp h).1⟩
    have hQpre_avoid : ∀ (i : Fin (m + 1)) (v : ℕ),
        v ∈ (Qpre i).walk.support → v ∉ qTop.walk.support := by
      intro i v hv hvTop
      have hlen : 1 ≤ (Qpre i).walk.length := (hQpre_prop i).2.1
      have haux : ∀ {a b : ℕ} (w : Gdel.adj.Walk a b), 1 ≤ w.length →
          ∀ x ∈ w.support, x ∉ qTop.walk.support.toFinset := by
        intro a b w; induction w with
        | nil => intro h; simp at h
        | @cons a b c hab rest ihw =>
          intro _ x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact (deleteVertsGraph_adj_iff.mp hab).2.1
          · cases rest with
            | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx'
                     exact hx' ▸ (deleteVertsGraph_adj_iff.mp hab).2.2
            | cons _ _ => exact ihw (by simp) x hx'
      exact haux (Qpre i).walk hlen v hv (List.mem_toFinset.mpr hvTop)
    let liftPath : ∀ i : Fin (m + 1), G.XYPath (A' i) (B' i) := fun i =>
      { start := (Qpre i).start, finish := (Qpre i).finish,
        start_mem := (Qpre i).start_mem, finish_mem := (Qpre i).finish_mem,
        walk := (Qpre i).walk.map emb, isPath := (Qpre i).isPath.map Function.injective_id }
    have hlift_supp : ∀ i, (liftPath i).walk.support = (Qpre i).walk.support := fun i => by
      simp [liftPath, SimpleGraph.Walk.support_map, emb]
    let Qall : ∀ i : Fin (m + 1 + 1), G.XYPath (A i) (B i) :=
      Fin.lastCases (motive := fun i => G.XYPath (A i) (B i)) qTop liftPath
    have hQ_last : Qall (Fin.last (m + 1)) = qTop := by simp [Qall]
    have hQ_cast : ∀ i' : Fin (m + 1), Qall i'.castSucc = liftPath i' := fun i' => by simp [Qall]
    refine ⟨Qall, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (motive := fun i => G.IsZProperPath Z (Qall i).walk) ?_ ?_ i
      · rw [hQ_last]; exact hqTop_prop
      · intro i'; rw [hQ_cast i']; have hp := hQpre_prop i'
        exact ⟨(liftPath i').isPath, by simpa [liftPath] using hp.2.1,
          hp.2.2.1, hp.2.2.2.1, fun w hw => hp.2.2.2.2 w (hlift_supp i' ▸ hw)⟩
    · intro i j hne v hvi hvj
      refine Fin.lastCases
        (motive := fun i => ∀ (hne : i ≠ j), v ∈ (Qall i).walk.support → v ∉ (Qall j).walk.support)
        ?_ ?_ i hne hvi hvj
      · intro hne1 hvi1 hvj1
        refine Fin.lastCases
          (motive := fun j => ∀ (hne : Fin.last (m + 1) ≠ j),
            v ∈ (Qall (Fin.last (m + 1))).walk.support → v ∉ (Qall j).walk.support)
          ?_ ?_ j hne1 hvi1 hvj1
        · intro hne2; exact absurd rfl hne2
        · intro j' _ hvi2 hvj2; rw [hQ_last] at hvi2; rw [hQ_cast j', hlift_supp j'] at hvj2
          exact hQpre_avoid j' v hvj2 hvi2
      · intro i' hne1 hvi1 hvj1
        refine Fin.lastCases
          (motive := fun j => ∀ (hne : i'.castSucc ≠ j),
            v ∈ (Qall i'.castSucc).walk.support → v ∉ (Qall j).walk.support)
          ?_ ?_ j hne1 hvi1 hvj1
        · intro _ hvi2 hvj2; rw [hQ_cast i', hlift_supp i'] at hvi2; rw [hQ_last] at hvj2
          exact hQpre_avoid i' v hvi2 hvj2
        · intro j' hne2 hvi2 hvj2; rw [hQ_cast i', hlift_supp i'] at hvi2; rw [hQ_cast j', hlift_supp j'] at hvj2
          exact hQpre_disj i' j' (fun h => hne2 (congrArg Fin.castSucc h)) v hvi2 hvj2

/-- **Anchored version of `ls15_3_5`:** if `Z` is linked in `G` and `G` has no `Z`-anchored
`g × g` grid minor (`g ≥ 2`, `h ≥ g * g`), then any `m + 1` disjoint pairs `(A i, B i)` of
subsets of `Z` of sizes `ls15Coeff g h m i` are joined by pairwise disjoint `Z`-proper paths. -/
theorem ls15_3_5_anchored {G : Graph} {g h m : ℕ} (hg : 2 ≤ g) (hh : g * g ≤ h)
    (hG : G.IsValid)
    {Z : Finset ℕ} (hZ_linked : G.IsLinkedSet Z) (hnoZ : ¬ G.HasAnchoredGrid Z g)
    {A B : Fin (m + 1) → Finset ℕ}
    (hAZ : ∀ i, A i ⊆ Z) (hBZ : ∀ i, B i ⊆ Z)
    (hA_card : ∀ i, (A i).card = ls15Coeff g h m i)
    (hB_card : ∀ i, (B i).card = ls15Coeff g h m i)
    (hAB_disj : ∀ i, Disjoint (A i) (B i))
    (hpair_disj : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) :
    ∃ Q : ∀ i : Fin (m + 1), G.XYPath (A i) (B i),
      (∀ i, G.IsZProperPath Z (Q i).walk) ∧
      (∀ i j, i ≠ j → ∀ v ∈ (Q i).walk.support, v ∉ (Q j).walk.support) := by
  classical
  have hlink : ∀ i : Fin (m + 1), G.HasZProperLinkage Z (A i) (B i) (ls15Coeff g h m i) := by
    intro i
    let W := Z \ (A i ∪ B i)
    let A' := A i ∪ W; let B' := B i ∪ W
    have hAW : Disjoint (A i) W := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
    have hBW : Disjoint (B i) W := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
    have hcard_eq : A'.card = B'.card := by
      rw [Finset.card_union_of_disjoint hAW, Finset.card_union_of_disjoint hBW, hA_card i, hB_card i]
    obtain ⟨P, hPdisj⟩ := hZ_linked.2 A' B' (Finset.union_subset (hAZ i) Finset.sdiff_subset)
      (Finset.union_subset (hBZ i) Finset.sdiff_subset) hcard_eq
    have hstart_inj : Function.Injective (fun t : Fin A'.card => (P t).start) := fun t₁ t₂ heq => by
      dsimp only at heq
      by_contra hne
      exact hPdisj t₁ t₂ hne _ (P t₁).walk.start_mem_support (by rw [heq]; exact (P t₂).walk.start_mem_support)
    have hstart_surj : ∀ x ∈ A', ∃ t : Fin A'.card, (P t).start = x := fun x hx => by
      have himg : Finset.univ.image (fun t : Fin A'.card => (P t).start) = A' :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun t _ => (P t).start_mem)
          (by rw [Finset.card_image_of_injective _ hstart_inj, Finset.card_univ, Fintype.card_fin])
      rw [← himg] at hx; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx; exact ⟨t, ht⟩
    let eA := Classical.choice (⟨(Fintype.equivFinOfCardEq (by simp [hA_card i])).symm⟩ :
      Nonempty (Fin (ls15Coeff g h m i) ≃ {a : ℕ // a ∈ A i}))
    let idxA : Fin (ls15Coeff g h m i) → Fin A'.card := fun s =>
      (hstart_surj (eA s).1 (Finset.mem_union_left _ (eA s).2)).choose
    have hidxA_start : ∀ s, (P (idxA s)).start = (eA s).1 := fun s =>
      (hstart_surj (eA s).1 (Finset.mem_union_left _ (eA s).2)).choose_spec
    have hidxA_inj : Function.Injective idxA := fun s₁ s₂ heq =>
      eA.injective (Subtype.ext (by rw [← hidxA_start s₁, ← hidxA_start s₂, heq]))
    have havoid_W : ∀ s w, w ∈ (P (idxA s)).walk.support → w ∉ W := fun s w hw hwW => by
      obtain ⟨t, ht⟩ := hstart_surj w (Finset.mem_union_right _ hwW)
      have htne : idxA s ≠ t := fun heq => Finset.disjoint_left.mp hAW (eA s).2
        ((by rw [← hidxA_start s, heq, ht] : (eA s).1 = w) ▸ hwW)
      exact hPdisj (idxA s) t htne w hw (ht ▸ (P t).walk.start_mem_support)
    have hfinish_Bi : ∀ s, (P (idxA s)).finish ∈ B i := fun s =>
      (Finset.mem_union.mp (P (idxA s)).finish_mem).resolve_right
        (havoid_W s _ (P (idxA s)).walk.end_mem_support)
    have htrim : ∀ s : Fin (ls15Coeff g h m i),
        ∃ q : G.XYPath (A i) (B i), G.IsZProperPath Z q.walk ∧
          ∀ w ∈ q.walk.support, w ∈ (P (idxA s)).walk.support := fun s =>
      trim_to_zProper (hAZ i) (hBZ i) (hAB_disj i) (hidxA_start s ▸ (eA s).2) (hfinish_Bi s)
        (P (idxA s)).walk fun w hw hwZ => by
          by_contra hnot; push Not at hnot
          exact havoid_W s w hw (Finset.mem_sdiff.mpr ⟨hwZ, by simp [hnot.1, hnot.2]⟩)
    choose Qs hQs_prop hQs_sub using htrim
    exact ⟨Qs, hQs_prop, fun s₁ s₂ hne w hw1 hw2 =>
      hPdisj (idxA s₁) (idxA s₂) (fun h => hne (hidxA_inj h)) w (hQs_sub s₁ w hw1) (hQs_sub s₂ w hw2)⟩
  exact ls15_3_4_anchored hg hh hG hZ_linked.1 hnoZ hAZ hBZ hAB_disj hpair_disj hlink

end

end MinorDecomp
