module

public import MinorDecomp.Planar.Defs
public import MinorDecomp.Bridge.Menger
public import GraphMinor.RST94.Trees
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Grills and Pregrills: Leaf and Seymour (2015), Section 2

This file formalizes Section 2 (`2.2`, `2.3`, `2.4`, `2.1`, `2.5`) of A. Leaf and P. Seymour,
*Tree-width and planar minors*, J. Combin. Theory Ser. B **111** (2015), 38–53:

- **`ls15_2_2` (`2.2`):** Linkage across a spacer of `k` interior columns in a grill, proved via
  `Graph.menger_in` (`MinorDecomp/Bridge/Menger.lean`).
- **`ls15_2_3` (`2.3`):** Every connected simple graph on `m ≥ (2g + 1)(2h - 5) + 2` vertices either
  has a spanning tree with at least `h` leaves, or has a spanning tree and a `(2g - 1)`-vertex path
  whose internal vertices have degree `2` in the entire graph, bridged directly from
  `GraphMinor.RST94.exists_long_run` and `GraphMinor.RST94.exists_more_leaves`
  (`GraphMinor/RST94/Trees.lean`).
- **`2.4`, in the explicit branch-set form `ls15_2_4_explicit`:** `h` blocks of columns each
  admitting a spanning tree with at least `h` leaves, separated by `h - 1` spacers of `h` columns
  each, force a `K_{h, h}` minor.
- **`2.1` (Main Grill Lemma), in the explicit form `ls15_2_1_interval_explicit` for interval
  grills:** a grill with enough rows and columns contains either `grid g g` or
  `completeBipartite h h` as a minor.
- **`ls15_2_5` (`2.5`, Ordered Pregrill Lemma):** Extension to pairwise disjoint paths and
  connected sets meeting in strict linear order (allowing multiple intersections per set and up to
  `d` missed paths per set), used by Section 3 (`Linkage.lean`).
-/

namespace MinorDecomp

/-! ## Interval-grill structure and ordered pregrills -/

@[expose] public section

/-- A generalized `(m, n)`-grill in `G` where each path `P i` meets each connected set `T j`
inside a contiguous index interval `[first i j, last i j]` strictly increasing in `j`. -/
structure Graph.IntervalGrill (G : Graph) (m n : ℕ) where
  P : Fin m → List ℕ
  T : Fin n → Finset ℕ
  first : Fin m → Fin n → ℕ
  last : Fin m → Fin n → ℕ
  hP : ∀ i, G.IsSimplePath (P i)
  hP_disj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ P i₁, v ∉ P i₂
  hT_lt : ∀ j, ∀ v ∈ T j, v < G.n
  hT_conn : ∀ j, G.IsConnectedSet (T j : Set ℕ)
  hT_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)
  hfl : ∀ i j, first i j ≤ last i j
  hlast_lt : ∀ i j, last i j < (P i).length
  hfirst_mem : ∀ i j, (P i)[first i j]'(Nat.lt_of_le_of_lt (hfl i j) (hlast_lt i j)) ∈ T j
  hlast_mem : ∀ i j, (P i)[last i j]'(hlast_lt i j) ∈ T j
  horder : ∀ i {j₁ j₂ : Fin n}, j₁ < j₂ → last i j₁ < first i j₂
  hmem_range : ∀ i j (k : ℕ) (hk : k < (P i).length),
    (P i)[k]'hk ∈ T j → first i j ≤ k ∧ k ≤ last i j

/-- An ordered pregrill in `G`: `m` pairwise vertex-disjoint simple paths and `n` pairwise
vertex-disjoint connected sets such that along every path `P i`, all intersections with `T j₁`
strictly precede all intersections with `T j₂` whenever `j₁ < j₂`, and each `T j` misses at most
`d` of the paths `P i`. -/
def Graph.IsOrderedPregrill (G : Graph) (m n d : ℕ) : Prop :=
  ∃ (P : Fin m → List ℕ) (T : Fin n → Finset ℕ),
    (∀ i, G.IsSimplePath (P i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ P i₁, v ∉ P i₂) ∧
    (∀ j, (∀ v ∈ T j, v < G.n) ∧ G.IsConnectedSet (T j : Set ℕ)) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂)) ∧
    (∀ i {j₁ j₂ : Fin n}, j₁ < j₂ →
      ∀ (k₁ : ℕ) (hk₁ : k₁ < (P i).length) (k₂ : ℕ) (hk₂ : k₂ < (P i).length),
        (P i)[k₁]'hk₁ ∈ T j₁ → (P i)[k₂]'hk₂ ∈ T j₂ → k₁ < k₂) ∧
    ∀ j : Fin n, (Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j).card ≤ d

end

/-! ## General graph-connectivity and minor-model helpers -/

private lemma isConnectedSet_of_finset_union {G : Graph} {A B : Finset ℕ}
    (hA : G.IsConnectedSet (A : Set ℕ)) (hB : G.IsConnectedSet (B : Set ℕ))
    (hmeet : ∃ x ∈ A, x ∈ B) : G.IsConnectedSet ((A ∪ B : Finset ℕ) : Set ℕ) := by
  rcases hmeet with ⟨w, hwA, hwB⟩
  refine { nonempty := ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_union_left B hwA)⟩⟩, preconnected := ?_ }
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have liftA : ∀ {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A),
      (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left B hx)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left B hy)⟩ := by
    intro x y hx hy
    obtain ⟨p⟩ := hA.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.adj.induce (A : Set ℕ) →g G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left B z.2)⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have liftB : ∀ {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B),
      (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right A hx)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right A hy)⟩ := by
    intro x y hx hy
    obtain ⟨p⟩ := hB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.adj.induce (B : Set ℕ) →g G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right A z.2)⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have hu' : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (Finset.mem_coe.mp hu)
  have hv' : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (Finset.mem_coe.mp hv)
  have huw : (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩
      ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left B hwA)⟩ := by
    rcases hu' with huA | huB
    · exact liftA huA hwA
    · exact liftB huB hwB
  have hwv : (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
      ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left B hwA)⟩ ⟨v, hv⟩ := by
    rcases hv' with hvA | hvB
    · exact liftA hwA hvA
    · exact liftB hwB hvB
  exact huw.trans hwv

private lemma isConnectedSet_of_finset_union_adj {G : Graph} {A B : Finset ℕ}
    (hA : G.IsConnectedSet (A : Set ℕ)) (hB : G.IsConnectedSet (B : Set ℕ))
    (hadj : ∃ a ∈ A, ∃ b ∈ B, G.adj.Adj a b) :
    G.IsConnectedSet ((A ∪ B : Finset ℕ) : Set ℕ) := by
  rcases hadj with ⟨a, haA, b, hbB, hab⟩
  refine { nonempty := ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B haA)⟩⟩, preconnected := ?_ }
  have liftA : ∀ {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A),
      (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left B hx)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left B hy)⟩ := by
    intro x y hx hy
    obtain ⟨p⟩ := hA.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.adj.induce (A : Set ℕ) →g G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left B z.2)⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have liftB : ∀ {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B),
      (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right A hx)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right A hy)⟩ := by
    intro x y hx hy
    obtain ⟨p⟩ := hB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.adj.induce (B : Set ℕ) →g G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right A z.2)⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have hstep : (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B haA)⟩
      ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right A hbB)⟩ :=
    SimpleGraph.Adj.reachable hab
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' := Finset.mem_union.mp (Finset.mem_coe.mp hu)
  have hv' := Finset.mem_union.mp (Finset.mem_coe.mp hv)
  have hua : (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B haA)⟩ := by
    rcases hu' with huA | huB
    · exact liftA huA haA
    · exact (liftB huB hbB).trans hstep.symm
  have hav : (G.adj.induce ((A ∪ B : Finset ℕ) : Set ℕ)).Reachable
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B haA)⟩ ⟨v, hv⟩ := by
    rcases hv' with hvA | hvB
    · exact liftA haA hvA
    · exact hstep.trans (liftB hbB hvB)
  exact hua.trans hav

private lemma isConnectedSet_singleton_finset {G : Graph} (v : ℕ) :
    G.IsConnectedSet (({v} : Finset ℕ) : Set ℕ) := by
  refine { nonempty := ⟨⟨v, by simp⟩⟩, preconnected := ?_ }
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

private lemma isConnectedSet_walk_support {G : Graph} {u v : ℕ} (p : G.adj.Walk u v) :
    G.IsConnectedSet ((p.support.toFinset : Finset ℕ) : Set ℕ) := by
  rw [show ((p.support.toFinset : Finset ℕ) : Set ℕ) = {w | w ∈ p.support} by ext w; simp]
  induction p with
  | @nil a =>
    refine { nonempty := ⟨⟨a, by simp⟩⟩, preconnected := ?_ }
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Set.mem_ofPred_eq] at hx hy
    subst hx; subst hy
    exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    have heq : {w | w ∈ (SimpleGraph.Walk.cons hab q).support} =
        (({a} ∪ q.support.toFinset : Finset ℕ) : Set ℕ) := by
      ext w; simp
    rw [heq]
    have hq : G.IsConnectedSet ((q.support.toFinset : Finset ℕ) : Set ℕ) := by
      rw [show ((q.support.toFinset : Finset ℕ) : Set ℕ) = {w | w ∈ q.support} by ext w; simp]
      exact ih
    exact isConnectedSet_of_finset_union_adj (isConnectedSet_singleton_finset a) hq
      ⟨a, Finset.mem_singleton_self a, b, List.mem_toFinset.mpr q.start_mem_support, hab⟩

private lemma exists_minorModel_of_finsets_eq {H G : Graph} (hH : H.IsValid)
    (B : Fin H.n → Finset ℕ)
    (hbound : ∀ x : Fin H.n, ∀ v ∈ B x, v < G.n)
    (hconn : ∀ x : Fin H.n, G.IsConnectedSet (B x : Set ℕ))
    (hdisj : ∀ x y : Fin H.n, x ≠ y → Disjoint (B x) (B y))
    (hedge : ∀ j : Fin H.m,
      let e := H.edge j
      ∃ h1 : e.1 < H.n, ∃ h2 : e.2 < H.n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, G.adj.Adj a b) :
    ∃ M : MinorModel, MinorModel.IsModel H G M ∧ ∀ x : Fin H.n, M.branchSet x.1 = (B x : Set ℕ) := by
  have hset : ∀ x : Fin H.n, {v | v ∈ (B x).toList} = (B x : Set ℕ) := fun x => by
    ext v; simp
  obtain ⟨M, hM, hbeq⟩ := exists_minorModel_of_branches hH (fun x => (B x).toList)
    (fun x v hv => hbound x v (Finset.mem_toList.mp hv))
    (fun x => by rw [hset x]; exact hconn x)
    (fun x y hne => by
      rw [hset x, hset y]
      exact Finset.disjoint_coe.mpr (hdisj x y hne))
    (fun j => by
      rcases hedge j with ⟨h1, h2, a, ha, b, hb, hadj⟩
      exact ⟨h1, h2, a, Finset.mem_toList.mpr ha, b, Finset.mem_toList.mpr hb, hadj⟩)
  exact ⟨M, hM, fun x => (hbeq x).trans (hset x)⟩

private lemma exists_minorModel_of_finsets {H G : Graph} (hH : H.IsValid)
    (B : Fin H.n → Finset ℕ)
    (hbound : ∀ x : Fin H.n, ∀ v ∈ B x, v < G.n)
    (hconn : ∀ x : Fin H.n, G.IsConnectedSet (B x : Set ℕ))
    (hdisj : ∀ x y : Fin H.n, x ≠ y → Disjoint (B x) (B y))
    (hedge : ∀ j : Fin H.m,
      let e := H.edge j
      ∃ h1 : e.1 < H.n, ∃ h2 : e.2 < H.n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, G.adj.Adj a b) :
    H.HasMinor G :=
  let ⟨M, hM, _⟩ := exists_minorModel_of_finsets_eq hH B hbound hconn hdisj hedge
  ⟨M, hM⟩

/-! ## Path segments in a simple path -/

/-- The vertices of `P` at indices `k` with `a ≤ k ∧ k ≤ b`. -/
@[expose] public def pathSeg (P : List ℕ) (a b : ℕ) : Finset ℕ :=
  ((Finset.range P.length).filter (fun k => a ≤ k ∧ k ≤ b)).attach.image
    fun k => P[k.1]'(Finset.mem_range.mp (Finset.mem_filter.mp k.2).1)

private lemma mem_pathSeg_iff {P : List ℕ} {a b v : ℕ} :
    v ∈ pathSeg P a b ↔ ∃ (k : ℕ) (hk : k < P.length), a ≤ k ∧ k ≤ b ∧ P[k]'hk = v := by
  unfold pathSeg
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, ha, hb⟩, h⟩
    exact ⟨k, hk, ha, hb, h⟩
  · rintro ⟨k, hk, ha, hb, h⟩
    exact ⟨k, ⟨hk, ha, hb⟩, h⟩

private lemma pathSeg_subset_mem {P : List ℕ} {a b v : ℕ} (hv : v ∈ pathSeg P a b) : v ∈ P := by
  rcases mem_pathSeg_iff.mp hv with ⟨k, hk, _, _, rfl⟩
  exact List.getElem_mem hk

private lemma pathSeg_mem_of_bounds {P : List ℕ} {a b k : ℕ} (hk : k < P.length)
    (ha : a ≤ k) (hb : k ≤ b) : P[k]'hk ∈ pathSeg P a b :=
  mem_pathSeg_iff.mpr ⟨k, hk, ha, hb, rfl⟩

private lemma pathSeg_disjoint_of_lt {P : List ℕ} (hnodup : P.Nodup)
    {a₁ b₁ a₂ b₂ : ℕ} (hlt : b₁ < a₂) : Disjoint (pathSeg P a₁ b₁) (pathSeg P a₂ b₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
  rcases mem_pathSeg_iff.mp hv₁ with ⟨k₁, hk₁, _, hb₁, rfl⟩
  rcases mem_pathSeg_iff.mp hv₂ with ⟨k₂, hk₂, ha₂, _, heq⟩
  have := (List.Nodup.getElem_inj_iff hnodup).mp heq
  omega

private lemma pathSeg_connected {G : Graph} {P : List ℕ} (hP : G.IsSimplePath P)
    {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) :
    G.IsConnectedSet (pathSeg P a b : Set ℕ) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
    have heq : pathSeg P a (a + 0) = {P[a]'(by omega)} := by
      ext v
      rw [mem_pathSeg_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk, h1, h2, rfl⟩
        have : k = a := by omega
        subst this; rfl
      · rintro rfl
        exact ⟨a, by omega, le_rfl, by omega, rfl⟩
    rw [heq]
    exact isConnectedSet_singleton_finset _
  | succ d ih =>
    have heq : pathSeg P a (a + (d + 1)) =
        pathSeg P a (a + d) ∪ {P[a + d + 1]'(by omega)} := by
      ext v
      rw [Finset.mem_union, Finset.mem_singleton, mem_pathSeg_iff, mem_pathSeg_iff]
      constructor
      · rintro ⟨k, hk, h1, h2, rfl⟩
        by_cases hk' : k ≤ a + d
        · exact Or.inl ⟨k, hk, h1, hk', rfl⟩
        · have : k = a + d + 1 := by omega
          subst this; exact Or.inr rfl
      · rintro (⟨k, hk, h1, h2, rfl⟩ | rfl)
        · exact ⟨k, hk, h1, by omega, rfl⟩
        · exact ⟨a + d + 1, by omega, by omega, by omega, rfl⟩
    rw [heq]
    exact isConnectedSet_of_finset_union_adj (ih (by omega) (by omega))
      (isConnectedSet_singleton_finset _)
      ⟨P[a + d]'(by omega), pathSeg_mem_of_bounds (by omega) (by omega) le_rfl,
        P[a + d + 1]'(by omega), Finset.mem_singleton_self _, hP.2.2.2 (a + d) (by omega)⟩

private lemma walk_in_connected_finset {G : Graph} {S : Finset ℕ}
    (hS : G.IsConnectedSet (S : Set ℕ)) {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : G.adj.Walk u v, ∀ w ∈ p.support, w ∈ S := by
  have lift : ∀ {a b : {x : ℕ // x ∈ (S : Set ℕ)}},
      (G.adj.induce (S : Set ℕ)).Walk a b →
      ∃ q : G.adj.Walk a.1 b.1, ∀ w ∈ q.support, w ∈ S := by
    intro a b w
    induction w with
    | @nil a =>
      exact ⟨.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ a.2⟩
    | @cons a b c hab _ ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.cons hab q, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact a.2
        · exact hq x hx'⟩
  obtain ⟨p⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact lift p

/-! ## Connected Voronoi partition of a connected set around disjoint connected seeds -/

/-- Partition a connected set `J` into pairwise disjoint connected subsets `B i ⊆ J` containing
given pairwise disjoint connected seeds `seed i ⊆ J`. -/
private lemma exists_connected_partition {G : Graph} {m : ℕ} (hm : 0 < m)
    {J : Finset ℕ} (hJ : G.IsConnectedSet (J : Set ℕ))
    (seed : Fin m → Finset ℕ)
    (hseed_conn : ∀ i, G.IsConnectedSet (seed i : Set ℕ))
    (hseed_sub : ∀ i, seed i ⊆ J)
    (hseed_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (seed i₁) (seed i₂)) :
    ∃ B : Fin m → Finset ℕ,
      (∀ i, G.IsConnectedSet (B i : Set ℕ)) ∧
      (∀ i, seed i ⊆ B i) ∧
      (∀ i, B i ⊆ J) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂)) ∧
      (∀ x ∈ J, ∃ i, x ∈ B i) := by
  classical
  let Good : (Fin m → Finset ℕ) → Prop := fun B =>
    (∀ i, G.IsConnectedSet (B i : Set ℕ)) ∧
    (∀ i, seed i ⊆ B i) ∧
    (∀ i, B i ⊆ J) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
  let covered : (Fin m → Finset ℕ) → Finset ℕ := fun B => Finset.univ.biUnion B
  have hcov_le : ∀ B, Good B → (covered B).card ≤ J.card := fun B hB =>
    Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hB.2.2.1 i)
  -- Strong upward induction on `J.card - (covered B).card`.
  suffices hstep : ∀ d (B : Fin m → Finset ℕ), Good B → J.card - (covered B).card ≤ d →
      ∃ B', Good B' ∧ ∀ x ∈ J, ∃ i, x ∈ B' i by
    obtain ⟨B', hB', hcov⟩ := hstep J.card seed
      ⟨hseed_conn, fun _ => Finset.Subset.rfl, hseed_sub, hseed_disj⟩ (Nat.sub_le _ _)
    exact ⟨B', hB'.1, hB'.2.1, hB'.2.2.1, hB'.2.2.2, hcov⟩
  intro d
  induction d with
  | zero =>
    intro B hB hle
    have hsub : covered B ⊆ J := Finset.biUnion_subset.mpr fun i _ => hB.2.2.1 i
    have hcard_eq : (covered B).card = J.card := le_antisymm (Finset.card_le_card hsub) (by omega)
    have heq : covered B = J := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨B, hB, fun x hx => ?_⟩
    rw [← heq] at hx
    simpa [covered] using hx
  | succ d ih =>
    intro B hB hle
    by_cases hall : ∀ x ∈ J, x ∈ covered B
    · exact ⟨B, hB, fun x hx => by simpa [covered] using hall x hx⟩
    · push Not at hall
      obtain ⟨x, hxJ, hx_not⟩ := hall
      -- Pick a vertex `y₀ ∈ B ⟨0, hm⟩` and a walk in `J` from `y₀` to `x`.
      obtain ⟨⟨y₀, hy₀⟩⟩ := (hB.1 ⟨0, hm⟩).nonempty
      have hy₀_mem : y₀ ∈ covered B := Finset.mem_biUnion.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, hy₀⟩
      obtain ⟨w, hwJ⟩ := walk_in_connected_finset hJ (hB.2.2.1 ⟨0, hm⟩ hy₀) hxJ
      -- Find an edge `u - v` along `w` with `u ∈ covered B` and `v ∉ covered B`.
      have hedge : ∀ {a b : ℕ} (p : G.adj.Walk a b), (∀ z ∈ p.support, z ∈ J) →
          a ∈ covered B → b ∉ covered B →
          ∃ u v, u ∈ covered B ∧ v ∈ J ∧ v ∉ covered B ∧ G.adj.Adj u v := by
        intro a b p
        induction p with
        | nil => intro _ ha hb; exact absurd ha hb
        | @cons a c b hac q ihp =>
          intro hqJ ha hb
          by_cases hc : c ∈ covered B
          · exact ihp (fun z hz => hqJ z (List.mem_cons_of_mem a hz)) hc hb
          · exact ⟨a, c, ha, hqJ c (List.mem_cons_of_mem a q.start_mem_support), hc, hac⟩
      obtain ⟨u, v, hu_cov, hvJ, hv_not, huv⟩ := hedge w hwJ hy₀_mem hx_not
      obtain ⟨i₀, _, hui₀⟩ := Finset.mem_biUnion.mp hu_cov
      let B' : Fin m → Finset ℕ := Function.update B i₀ (B i₀ ∪ {v})
      have hB'_good : Good B' := by
        refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i₁ i₂ hne => ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simp only [B', Function.update_self]
            exact isConnectedSet_of_finset_union_adj (hB.1 i) (isConnectedSet_singleton_finset v)
              ⟨u, hui₀, v, Finset.mem_singleton_self v, huv⟩
          · simp only [B', Function.update_of_ne hi]; exact hB.1 i
        · by_cases hi : i = i₀
          · subst hi; simp only [B', Function.update_self]
            exact (hB.2.1 i).trans Finset.subset_union_left
          · simp only [B', Function.update_of_ne hi]; exact hB.2.1 i
        · by_cases hi : i = i₀
          · subst hi; simp only [B', Function.update_self]
            exact Finset.union_subset (hB.2.2.1 i) (Finset.singleton_subset_iff.mpr hvJ)
          · simp only [B', Function.update_of_ne hi]; exact hB.2.2.1 i
        · have hv_disj : ∀ j, Disjoint ({v} : Finset ℕ) (B j) := fun j =>
            Finset.disjoint_singleton_left.mpr fun h =>
              hv_not (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
          by_cases h1 : i₁ = i₀
          · subst h1
            simp only [B', Function.update_self, Function.update_of_ne hne.symm]
            exact Finset.disjoint_union_left.mpr ⟨hB.2.2.2 i₁ i₂ hne, hv_disj i₂⟩
          · by_cases h2 : i₂ = i₀
            · subst h2
              simp only [B', Function.update_of_ne h1, Function.update_self]
              exact (Finset.disjoint_union_left.mpr ⟨hB.2.2.2 i₂ i₁ hne.symm, hv_disj i₁⟩).symm
            · simp only [B', Function.update_of_ne h1, Function.update_of_ne h2]
              exact hB.2.2.2 i₁ i₂ hne
      have hcov_gt : (covered B).card < (covered B').card := by
        have hsub : insert v (covered B) ⊆ covered B' := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzB
          · exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, by
              simp only [B', Function.update_self]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
          · obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzB
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
            by_cases hj : j = i₀
            · subst hj; simp only [B', Function.update_self]; exact Finset.mem_union_left _ hzj
            · simp only [B', Function.update_of_ne hj]; exact hzj
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hcard
        omega
      exact ih B' hB'_good (by omega)

/-- Quotient adjacency graph on `Fin m` induced by a partition `B : Fin m → Finset ℕ`. -/
private def quotientGraph (G : Graph) {m : ℕ} (B : Fin m → Finset ℕ) : SimpleGraph (Fin m) where
  Adj i₁ i₂ := i₁ ≠ i₂ ∧ ∃ x ∈ B i₁, ∃ y ∈ B i₂, G.adj.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hadj⟩ => ⟨hne.symm, y, hy, x, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma quotientGraph_connected {G : Graph} {m : ℕ} (hm : 0 < m)
    {J : Finset ℕ} (hJ : G.IsConnectedSet (J : Set ℕ))
    {B : Fin m → Finset ℕ}
    (hne : ∀ i, (B i).Nonempty)
    (hsub : ∀ i, B i ⊆ J)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (hcov : ∀ x ∈ J, ∃ i, x ∈ B i) :
    (quotientGraph G B).Connected := by
  refine { preconnected := fun i₁ i₂ => ?_, nonempty := ⟨⟨0, hm⟩⟩ }
  obtain ⟨x₁, hx₁⟩ := hne i₁
  obtain ⟨x₂, hx₂⟩ := hne i₂
  obtain ⟨w, hwJ⟩ := walk_in_connected_finset hJ (hsub i₁ hx₁) (hsub i₂ hx₂)
  have hwalk : ∀ {a b : ℕ} (p : G.adj.Walk a b), (∀ z ∈ p.support, z ∈ J) →
      ∀ ia ib : Fin m, a ∈ B ia → b ∈ B ib → (quotientGraph G B).Reachable ia ib := by
    intro a b p
    induction p with
    | nil =>
      intro _ ia ib ha hb
      by_cases h : ia = ib
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact absurd hb (Finset.disjoint_left.mp (hdisj ia ib h) ha)
    | @cons a c b hac q ih =>
      intro hqJ ia ib ha hb
      obtain ⟨ic, hic⟩ := hcov c (hqJ c (List.mem_cons_of_mem a q.start_mem_support))
      have hstep : (quotientGraph G B).Reachable ia ic := by
        by_cases h : ia = ic
        · subst h; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨h, a, ha, c, hic, hac⟩
      exact hstep.trans (ih (fun z hz => hqJ z (List.mem_cons_of_mem a hz)) ic ib hic hb)
  exact hwalk w hwJ i₁ i₂ hx₁ hx₂

/-! ## Section 2.2: Linkage across a spacer in a grill (`ls15_2_2`) -/

/-- The open-ended spacer vertex set between column `a` and column `b` for chosen start/end path
sets `X_idx, Y_idx ⊆ Fin m`: includes the interior columns `T j` (`a < j < b`), the prefixes of
`P i` (`i ∈ X_idx`) from `last i a` to `last i (b - 1)`, and the suffixes of `P i` (`i ∈ Y_idx`)
from `first i (a + 1)` to `first i b`. -/
@[expose] public def spacerVerts {G : Graph} {m n : ℕ} (gr : G.IntervalGrill m n)
    (a b : Fin n) (hab : a.1 + 1 < b.1) (X_idx Y_idx : Finset (Fin m)) : Finset ℕ :=
  let a1 : Fin n := ⟨a.1 + 1, by omega⟩
  let b1 : Fin n := ⟨b.1 - 1, by omega⟩
  (X_idx.biUnion fun i => pathSeg (gr.P i) (gr.last i a) (gr.last i b1)) ∪
  (Y_idx.biUnion fun i => pathSeg (gr.P i) (gr.first i a1) (gr.first i b)) ∪
  ((Finset.univ.filter fun j : Fin n => a.1 < j.1 ∧ j.1 < b.1).biUnion gr.T)

/-- **Leaf and Seymour (2015), `2.2` (Linkage in a grill):**
Given an `(m, n)`-interval-grill in `G`, columns `a, b` with `a.1 + k + 1 ≤ b.1` (`k ≥ 1`), and
two `k`-element index sets `X_idx, Y_idx ⊆ Fin m`, there exist `k` pairwise vertex-disjoint paths
inside `spacerVerts gr a b` linking `{P i [last i a] | i ∈ X_idx}` to
`{P i [first i b] | i ∈ Y_idx}`. -/
public theorem ls15_2_2 {G : Graph} {m n k : ℕ} (gr : G.IntervalGrill m n)
    (hk : 1 ≤ k) (a b : Fin n) (hab : a.1 + k + 1 ≤ b.1)
    (X_idx Y_idx : Finset (Fin m)) (hX : X_idx.card = k) (hY : Y_idx.card = k) :
    let X : Finset ℕ := X_idx.image fun i => (gr.P i)[gr.last i a]'(gr.hlast_lt i a)
    let Y : Finset ℕ := Y_idx.image fun i => (gr.P i)[gr.first i b]'(Nat.lt_of_le_of_lt (gr.hfl i b) (gr.hlast_lt i b))
    G.HasDisjointPathsIn (spacerVerts gr a b (by omega) X_idx Y_idx) X Y k := by
  classical
  intro X Y
  have hab1 : a.1 + 1 < b.1 := by omega
  let a1 : Fin n := ⟨a.1 + 1, by omega⟩
  let b1 : Fin n := ⟨b.1 - 1, by omega⟩
  let V := spacerVerts gr a b hab1 X_idx Y_idx
  rw [Graph.menger_in]
  intro S hS
  by_contra hlt
  push Not at hlt
  -- 1. Since `S.card < k` and there are `k` pairwise disjoint interior columns `T j` (`a < j < b`),
  --    some interior column `T j₀` is disjoint from `S`.
  let J_int : Finset (Fin n) := Finset.univ.filter fun j : Fin n => a.1 < j.1 ∧ j.1 < b.1
  have hJ_card : k ≤ J_int.card := by
    have hsub : (Finset.range k).attach.image (fun t => (⟨a.1 + 1 + t.1, by
        have := Finset.mem_range.mp t.2; omega⟩ : Fin n)) ⊆ J_int := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hj
      rcases hj with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    have hinj : Set.InjOn (fun t : {x // x ∈ Finset.range k} =>
        (⟨a.1 + 1 + t.1, by have := Finset.mem_range.mp t.2; omega⟩ : Fin n))
        (Finset.range k).attach := by
      intro t₁ _ t₂ _ heq
      exact Subtype.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    have hcard_img := Finset.card_image_of_injOn hinj
    rw [Finset.card_attach, Finset.card_range] at hcard_img
    exact hcard_img ▸ Finset.card_le_card hsub
  have hex_j₀ : ∃ j₀ ∈ J_int, Disjoint (gr.T j₀) S := by
    by_contra hno
    push Not at hno
    have hhit : ∀ j ∈ J_int, ∃ v, v ∈ gr.T j ∧ v ∈ S := fun j hj =>
      Finset.not_disjoint_iff.mp (hno j hj)
    choose f hfT hfS using hhit
    have hinj : Set.InjOn (fun j : {j // j ∈ J_int} => f j.1 j.2) J_int.attach := by
      intro j₁ _ j₂ _ heq
      by_contra hne
      have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
      have h2 := hfT j₂.1 j₂.2
      dsimp only at heq
      rw [← heq] at h2
      exact Finset.disjoint_left.mp (gr.hT_disj j₁.1 j₂.1 hne') (hfT j₁.1 j₁.2) h2
    have hle : J_int.card ≤ S.card := by
      calc J_int.card = J_int.attach.card := Finset.card_attach.symm
        _ = (J_int.attach.image fun j => f j.1 j.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hfS j.1 j.2)
    omega
  obtain ⟨j₀, hj₀_mem, hj₀_disj⟩ := hex_j₀
  have hj₀_bounds : a.1 < j₀.1 ∧ j₀.1 < b.1 := (Finset.mem_filter.mp hj₀_mem).2
  -- 2. Some `i₁ ∈ X_idx` has its segment `[last i₁ a, last i₁ b1]` disjoint from `S`.
  have hex_i₁ : ∃ i₁ ∈ X_idx, Disjoint (pathSeg (gr.P i₁) (gr.last i₁ a) (gr.last i₁ b1)) S := by
    by_contra hno
    push Not at hno
    have hhit : ∀ i ∈ X_idx, ∃ v, v ∈ pathSeg (gr.P i) (gr.last i a) (gr.last i b1) ∧ v ∈ S :=
      fun i hi => Finset.not_disjoint_iff.mp (hno i hi)
    choose f hfP hfS using hhit
    have hinj : Set.InjOn (fun i : {i // i ∈ X_idx} => f i.1 i.2) X_idx.attach := by
      intro i₁ _ i₂ _ heq
      by_contra hne
      have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
      have h2 := pathSeg_subset_mem (hfP i₂.1 i₂.2)
      dsimp only at heq
      rw [← heq] at h2
      exact gr.hP_disj i₁.1 i₂.1 hne' (f i₁.1 i₁.2) (pathSeg_subset_mem (hfP i₁.1 i₁.2)) h2
    have hle : X_idx.card ≤ S.card := by
      calc X_idx.card = X_idx.attach.card := Finset.card_attach.symm
        _ = (X_idx.attach.image fun i => f i.1 i.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfS i.1 i.2)
    omega
  obtain ⟨i₁, hi₁_mem, hi₁_disj⟩ := hex_i₁
  -- 3. Some `i₂ ∈ Y_idx` has its segment `[first i₂ a1, first i₂ b]` disjoint from `S`.
  have hex_i₂ : ∃ i₂ ∈ Y_idx, Disjoint (pathSeg (gr.P i₂) (gr.first i₂ a1) (gr.first i₂ b)) S := by
    by_contra hno
    push Not at hno
    have hhit : ∀ i ∈ Y_idx, ∃ v, v ∈ pathSeg (gr.P i) (gr.first i a1) (gr.first i b) ∧ v ∈ S :=
      fun i hi => Finset.not_disjoint_iff.mp (hno i hi)
    choose f hfP hfS using hhit
    have hinj : Set.InjOn (fun i : {i // i ∈ Y_idx} => f i.1 i.2) Y_idx.attach := by
      intro i₁ _ i₂ _ heq
      by_contra hne
      have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Subtype.ext h)
      have h2 := pathSeg_subset_mem (hfP i₂.1 i₂.2)
      dsimp only at heq
      rw [← heq] at h2
      exact gr.hP_disj i₁.1 i₂.1 hne' (f i₁.1 i₁.2) (pathSeg_subset_mem (hfP i₁.1 i₁.2)) h2
    have hle : Y_idx.card ≤ S.card := by
      calc Y_idx.card = Y_idx.attach.card := Finset.card_attach.symm
        _ = (Y_idx.attach.image fun i => f i.1 i.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfS i.1 i.2)
    omega
  obtain ⟨i₂, hi₂_mem, hi₂_disj⟩ := hex_i₂
  -- 4. Build a walk inside `V \ S` from `u₁ ∈ X` to `v₁ ∈ T j₀`, through `T j₀` to `v₂ ∈ T j₀`,
  --    and along `P i₂` to `u₂ ∈ Y`.
  have ha_lt_b1 : a < b1 := by show a.1 < b.1 - 1; omega
  have ha1_lt_b : a1 < b := by show a.1 + 1 < b.1; omega
  have ha_lt_j₀ : a < j₀ := hj₀_bounds.1
  have hj₀_le_b1 : j₀ ≤ b1 := by show j₀.1 ≤ b.1 - 1; omega
  have ha1_le_j₀ : a1 ≤ j₀ := by show a.1 + 1 ≤ j₀.1; omega
  have hj₀_lt_b : j₀ < b := hj₀_bounds.2
  have hseg1_le : gr.last i₁ a ≤ gr.last i₁ b1 :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i₁ ha_lt_b1) (gr.hfl i₁ b1))
  have hseg2_le : gr.first i₂ a1 ≤ gr.first i₂ b :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i₂ a1) (gr.horder i₂ ha1_lt_b))
  have hseg1_j₀ : gr.last i₁ a ≤ gr.last i₁ j₀ ∧ gr.last i₁ j₀ ≤ gr.last i₁ b1 := by
    refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i₁ ha_lt_j₀) (gr.hfl i₁ j₀)), ?_⟩
    rcases eq_or_lt_of_le hj₀_le_b1 with rfl | hlt'
    · exact le_rfl
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i₁ hlt') (gr.hfl i₁ b1))
  have hseg2_j₀ : gr.first i₂ a1 ≤ gr.first i₂ j₀ ∧ gr.first i₂ j₀ ≤ gr.first i₂ b := by
    refine ⟨?_, Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i₂ j₀) (gr.horder i₂ hj₀_lt_b))⟩
    rcases eq_or_lt_of_le ha1_le_j₀ with rfl | hlt'
    · exact le_rfl
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i₂ a1) (gr.horder i₂ hlt'))
  let u₁ := (gr.P i₁)[gr.last i₁ a]'(gr.hlast_lt i₁ a)
  let v₁ := (gr.P i₁)[gr.last i₁ j₀]'(gr.hlast_lt i₁ j₀)
  let v₂ := (gr.P i₂)[gr.first i₂ j₀]'(Nat.lt_of_le_of_lt (gr.hfl i₂ j₀) (gr.hlast_lt i₂ j₀))
  let u₂ := (gr.P i₂)[gr.first i₂ b]'(Nat.lt_of_le_of_lt (gr.hfl i₂ b) (gr.hlast_lt i₂ b))
  obtain ⟨w₁, hw₁⟩ := walk_in_connected_finset
    (pathSeg_connected (gr.hP i₁) hseg1_le (gr.hlast_lt i₁ b1))
    (pathSeg_mem_of_bounds (gr.hlast_lt i₁ a) le_rfl hseg1_le)
    (pathSeg_mem_of_bounds (gr.hlast_lt i₁ j₀) hseg1_j₀.1 hseg1_j₀.2)
  obtain ⟨w₂, hw₂⟩ := walk_in_connected_finset (gr.hT_conn j₀)
    (gr.hlast_mem i₁ j₀) (gr.hfirst_mem i₂ j₀)
  obtain ⟨w₃, hw₃⟩ := walk_in_connected_finset
    (pathSeg_connected (gr.hP i₂) hseg2_le (Nat.lt_of_le_of_lt (gr.hfl i₂ b) (gr.hlast_lt i₂ b)))
    (pathSeg_mem_of_bounds (Nat.lt_of_le_of_lt (gr.hfl i₂ j₀) (gr.hlast_lt i₂ j₀)) hseg2_j₀.1 hseg2_j₀.2)
    (pathSeg_mem_of_bounds (Nat.lt_of_le_of_lt (gr.hfl i₂ b) (gr.hlast_lt i₂ b)) hseg2_le le_rfl)
  let w := w₁.append (w₂.append w₃)
  have hwV : ∀ z ∈ w.support, z ∈ V := by
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz₁ | hz₂ | hz₃
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i₁, hi₁_mem, hw₁ z hz₁⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₀, hj₀_mem, hw₂ z hz₂⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i₂, hi₂_mem, hw₃ z hz₃⟩))
  have hwS : ∀ z ∈ w.support, z ∉ S := by
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz₁ | hz₂ | hz₃
    · exact Finset.disjoint_left.mp hi₁_disj (hw₁ z hz₁)
    · exact Finset.disjoint_left.mp hj₀_disj (hw₂ z hz₂)
    · exact Finset.disjoint_left.mp hi₂_disj (hw₃ z hz₃)
  have hsep := (Graph.isSeparatorIn_iff_walk.mp hS).2 u₁
    (Finset.mem_image.mpr ⟨i₁, hi₁_mem, rfl⟩) u₂
    (Finset.mem_image.mpr ⟨i₂, hi₂_mem, rfl⟩) w hwV
  rcases hsep with ⟨z, hzw, hzS⟩
  exact hwS z hzw hzS

/-! ## Section 2.3: Leaves or long degree-2 run (`ls15_2_3`) -/

/-- Every connected simple graph on a finite nonempty type has a spanning tree. -/
private lemma exists_spanning_tree {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : SimpleGraph ι) (hconn : H.Connected) :
    ∃ S : SimpleGraph ι, S ≤ H ∧ S.IsTree := by
  classical
  -- Induct on the number of edges `H.edgeFinset.card`!
  suffices h : ∀ k (G : SimpleGraph ι), G.Connected → G.edgeFinset.card ≤ k →
      ∃ S : SimpleGraph ι, S ≤ G ∧ S.IsTree by
    exact h H.edgeFinset.card H hconn le_rfl
  intro k
  induction k with
  | zero =>
    intro G hG hcard
    refine ⟨G, le_rfl, hG, ?_⟩
    intro v c hc
    have he : c.edges ≠ [] := by
      intro hemp
      have := hc.three_le_length
      have hlen := c.length_edges
      rw [hemp] at hlen
      simp at hlen; omega
    obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil c.edges he
    have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (c.edges_subset_edgeSet he_mem)
    have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨e, heG⟩
    omega
  | succ k ih =>
    intro G hG hcard
    by_cases hacyc : G.IsAcyclic
    · exact ⟨G, le_rfl, hG, hacyc⟩
    · unfold SimpleGraph.IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v, c, hc⟩ := hacyc
      -- Extract an edge `e` on the cycle `c`: deleting `e` keeps `G` connected!
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ w _ huw p =>
        let e : Sym2 ι := s(v, w)
        let G' := G.deleteEdges {e}
        have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
        have he_mem : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
        have hcard' : G'.edgeFinset.card < G.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun x hx => SimpleGraph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono hG'_le (SimpleGraph.mem_edgeFinset.mp hx)), ?_⟩
          intro hsub
          have := SimpleGraph.mem_edgeFinset.mp (hsub he_mem)
          simp [G', e] at this
        have hG'_conn : G'.Connected := by
          have hp_no_e : e ∉ p.edges := by
            have hnd := hc.edges_nodup
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hreach_uw : G'.Reachable v w := by
            refine ⟨(p.toDeleteEdges {e} fun x hx hxe => ?_).reverse⟩
            rw [Set.mem_singleton_iff] at hxe
            exact hp_no_e (hxe ▸ hx)
          refine { preconnected := fun a b => ?_, nonempty := hG.nonempty }
          obtain ⟨q⟩ := hG.preconnected a b
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy r ihr =>
            have hxy' : G'.Reachable x y := by
              by_cases hxe : s(x, y) = e
              · rw [Sym2.eq_iff] at hxe
                rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hreach_uw
                · exact hreach_uw.symm
              · exact SimpleGraph.Adj.reachable (G := G')
                  (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun h => hxe (Set.mem_singleton_iff.mp h)⟩)
            exact hxy'.trans ihr
        have hcard_le : G'.edgeFinset.card ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hcard' hcard)
        obtain ⟨S, hSG', hStree⟩ := ih G' hG'_conn (by convert hcard_le)
        exact ⟨S, hSG'.trans hG'_le, hStree⟩

/-- **Leaf and Seymour (2015), `2.3` (Leaves or long degree-2 run):**
Given a connected simple graph `H` on `Fin m` with `1 ≤ g`, `3 ≤ h`, and
`(2 * g + 1) * (2 * h - 5) + 2 ≤ m`:
either `H` has a spanning tree with at least `h` leaves, or there is an injection
`c : Fin (2 * g - 1) → Fin m` such that `H.Adj (c k) (c (k + 1))` for all `k + 1 < 2 * g - 1`
and every interior vertex `c k` (`0 < k.1 ∧ k.1 + 1 < 2 * g - 1`) has all of its `H`-neighbors in
`{c (k - 1), c (k + 1)}`. -/
public theorem ls15_2_3 {m g h : ℕ} (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 ≤ m)
    (H : SimpleGraph (Fin m)) (hconn : H.Connected) :
    (∃ S : SimpleGraph (Fin m), S ≤ H ∧ S.IsTree ∧ h ≤ (GraphMinor.RST94.leaves S).ncard) ∨
    (∃ c : Fin (2 * g - 1) → Fin m, Function.Injective c ∧
      (∀ (k : ℕ) (hk : k + 1 < 2 * g - 1),
        H.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, hk⟩)) ∧
      (∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < 2 * g - 1) (t : Fin m),
        H.Adj (c ⟨k, by omega⟩) t →
        t = c ⟨k - 1, by omega⟩ ∨ t = c ⟨k + 1, hk2⟩)) := by
  classical
  have hm_ge2 : 2 ≤ m := by
    have : 1 ≤ (2 * g + 1) * (2 * h - 5) := Nat.mul_pos (by omega) (by omega)
    omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  -- Pick a spanning tree `S ≤ H` maximizing `(leaves S).ncard`.
  obtain ⟨S₀, hS₀H, hS₀T⟩ := exists_spanning_tree H hconn
  have hmax_ex : ∃ S : SimpleGraph (Fin m), S ≤ H ∧ S.IsTree ∧
      ∀ S' : SimpleGraph (Fin m), S' ≤ H → S'.IsTree →
        (GraphMinor.RST94.leaves S').ncard ≤ (GraphMinor.RST94.leaves S).ncard := by
    let P : SimpleGraph (Fin m) → Prop := fun S => S ≤ H ∧ S.IsTree
    have hbd : ∀ S, P S → (GraphMinor.RST94.leaves S).ncard ≤ m := fun S _ => by
      calc (GraphMinor.RST94.leaves S).ncard ≤ (Set.univ : Set (Fin m)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    suffices hup : ∀ d (S : SimpleGraph (Fin m)), P S →
        m - (GraphMinor.RST94.leaves S).ncard ≤ d →
        ∃ Smax, P Smax ∧ ∀ S', P S' →
          (GraphMinor.RST94.leaves S').ncard ≤ (GraphMinor.RST94.leaves Smax).ncard by
      obtain ⟨Smax, ⟨h1, h2⟩, h3⟩ := hup m S₀ ⟨hS₀H, hS₀T⟩ (Nat.sub_le _ _)
      exact ⟨Smax, h1, h2, fun S' hle hT => h3 S' ⟨hle, hT⟩⟩
    intro d
    induction d with
    | zero =>
      intro S hS hle
      exact ⟨S, hS, fun S' hS' => (hbd S' hS').trans (by omega)⟩
    | succ d ih =>
      intro S hS hle
      by_cases hbest : ∀ S', P S' →
          (GraphMinor.RST94.leaves S').ncard ≤ (GraphMinor.RST94.leaves S).ncard
      · exact ⟨S, hS, hbest⟩
      · push Not at hbest
        obtain ⟨S', hS', hlt⟩ := hbest
        exact ih S' hS' (by have := hbd S' hS'; omega)
  obtain ⟨S, hSH, hST, hSmax⟩ := hmax_ex
  by_cases hleaves : h ≤ (GraphMinor.RST94.leaves S).ncard
  · exact Or.inl ⟨S, hSH, hST, hleaves⟩
  · right
    push Not at hleaves
    have hlt_card : (2 * g + 1) * (2 * (GraphMinor.RST94.leaves S).ncard - 3) + 1 <
        Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      have h1 : 2 * (GraphMinor.RST94.leaves S).ncard - 3 ≤ 2 * h - 5 := by omega
      have h2 := Nat.mul_le_mul_left (2 * g + 1) h1
      omega
    obtain ⟨c₀, hc₀_inj, hc₀_adj, hc₀_deg⟩ := GraphMinor.RST94.exists_long_run hST hlt_card
    let c : Fin (2 * g - 1) → Fin m := fun k => c₀ (k.1 + 1)
    refine ⟨c, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      exact Fin.ext (by have := hc₀_inj (k₁.1 + 1) (k₂.1 + 1) (by omega) (by omega) heq; omega)
    · intro k hk
      exact hSH (hc₀_adj (k + 1) (by omega))
    · intro k hk1 hk2 t htH
      by_contra hnot
      push Not at hnot
      have ht_ne_self : t ≠ c ⟨k, by omega⟩ := htH.ne.symm
      have ha2 : k - 1 ≤ 2 * g := by omega
      have ha1 : k ≤ 2 * g := by omega
      have ha0 : k + 1 ≤ 2 * g := by omega
      have hb1 : k + 2 ≤ 2 * g := by omega
      have hb2 : k + 3 ≤ 2 * g := by omega
      have hneq : ∀ a b, a ≤ 2 * g → b ≤ 2 * g → a ≠ b → c₀ a ≠ c₀ b :=
        fun a b ha hb hne heq => hne (hc₀_inj a b ha hb heq)
      have h1 : S.Adj (c₀ (k - 1)) (c₀ k) := by
        have := hc₀_adj (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
      have h2 : S.Adj (c₀ k) (c₀ (k + 1)) := hc₀_adj k (by omega)
      have h3 : S.Adj (c₀ (k + 1)) (c₀ (k + 2)) := hc₀_adj (k + 1) (by omega)
      have h4 : S.Adj (c₀ (k + 2)) (c₀ (k + 3)) := hc₀_adj (k + 2) (by omega)
      have ht1 : t ≠ c₀ k := by
        have hck : c ⟨k - 1, by omega⟩ = c₀ k := by simp [c]; congr 1; omega
        rw [← hck]; exact hnot.1
      have ht2 : t ≠ c₀ (k + 1) := ht_ne_self
      have ht3 : t ≠ c₀ (k + 2) := hnot.2
      obtain ⟨S', hS'_tree, hS'_le, hS'_leaves⟩ := GraphMinor.RST94.exists_more_leaves hST
        h1 h2 h3 h4
        (hc₀_deg (k - 1) ha2) (hc₀_deg k ha1) (hc₀_deg (k + 1) ha0)
        (hc₀_deg (k + 2) hb1) (hc₀_deg (k + 3) hb2)
        (hneq k (k + 2) ha1 hb1 (by omega))
        (hneq (k - 1) (k + 1) ha2 ha0 (by omega))
        (hneq (k + 3) (k + 1) hb2 ha0 (by omega))
        ht1 ht2 ht3
      have hS'_le_H : S' ≤ H := by
        intro x y hxy
        rcases hS'_le x y hxy with hSxy | heq
        · exact hSH hSxy
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htH
          · exact htH.symm
      have hle_max := hSmax S' hS'_le_H hS'_tree
      omega

/-! ## Section 2.4: High-leaf blocks give `K_{h, h}` minor -/

/-- In a tree `S` on `m ≥ 3` vertices, deleting any subset `L` of leaves leaves a connected tree
(provided `Lᶜ` is nonempty), and every leaf in `L` has a neighbor in `Lᶜ`. -/
private lemma tree_nonleaf_connected {m : ℕ} (hm : 3 ≤ m) {S : SimpleGraph (Fin m)}
    (hS : S.IsTree) {L : Finset (Fin m)}
    (hL : ∀ x ∈ L, x ∈ GraphMinor.RST94.leaves S) :
    (∃ v : Fin m, v ∉ L) ∧
    (∀ l ∈ L, ∃ nb : Fin m, nb ∉ L ∧ S.Adj l nb) ∧
    (∀ (u v : Fin m) (hu : u ∉ L) (hv : v ∉ L),
      (S.induce {x : Fin m | x ∉ L}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) := by
  classical
  have hnb : ∀ l : Fin m, l ∈ L → ∃ nb : Fin m, S.neighborSet l = {nb} := fun l hl =>
    Set.ncard_eq_one.mp (hL l hl)
  have hnb_notL : ∀ l (hl : l ∈ L) nb, S.neighborSet l = {nb} → nb ∉ L := by
    intro l hl nb hset hnbL
    obtain ⟨nb2, hset2⟩ := hnb nb hnbL
    have hadj : S.Adj l nb := by
      change nb ∈ S.neighborSet l; rw [hset]; exact Set.mem_singleton nb
    have hl_in : l ∈ S.neighborSet nb := hadj.symm
    rw [hset2, Set.mem_singleton_iff] at hl_in
    -- Every vertex reachable from `l` lies in `{l, nb}`: contradicts `m ≥ 3`!
    have hclosed : ∀ {x y : Fin m} (w : S.Walk x y), x = l ∨ x = nb → y = l ∨ y = nb := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro (rfl | rfl)
        · have : y ∈ S.neighborSet x := hxy
          rw [hset, Set.mem_singleton_iff] at this
          exact ih (Or.inr this)
        · have : y ∈ S.neighborSet x := hxy
          rw [hset2, Set.mem_singleton_iff, ← hl_in] at this
          exact ih (Or.inl this)
    have hall : ∀ x : Fin m, x ∈ ({l, nb} : Finset (Fin m)) := fun x => by
      obtain ⟨w⟩ := hS.connected l x
      rcases hclosed w (Or.inl rfl) with rfl | rfl <;> simp
    have hle : m ≤ 2 := by
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ ≤ ({l, nb} : Finset (Fin m)).card := Finset.card_le_card fun x _ => hall x
        _ ≤ 2 := Finset.card_le_two
    omega
  have hne_compl : ∃ v : Fin m, v ∉ L := by
    by_cases hLemp : L.Nonempty
    · obtain ⟨l, hl⟩ := hLemp
      obtain ⟨nb, hset⟩ := hnb l hl
      exact ⟨nb, hnb_notL l hl nb hset⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hLemp
      exact ⟨⟨0, by omega⟩, by simp [hLemp]⟩
  refine ⟨hne_compl, ?_, ?_⟩
  · intro l hl
    obtain ⟨nb, hset⟩ := hnb l hl
    refine ⟨nb, hnb_notL l hl nb hset, ?_⟩
    change nb ∈ S.neighborSet l; rw [hset]; exact Set.mem_singleton nb
  · intro u v hu hv
    obtain ⟨p, hp⟩ := hS.connected.exists_isPath u v
    -- Any simple path between two vertices not in `L` cannot pass through any leaf `l ∈ L`.
    have hnotL : ∀ x ∈ p.support, x ∉ L := by
      intro x hx hxL
      obtain ⟨nb, hset⟩ := hnb x hxL
      have huniq : ∀ y, S.Adj x y → y = nb := fun y hy => by
        have : y ∈ S.neighborSet x := hy
        rwa [hset, Set.mem_singleton_iff] at this
      have hend : ∀ {a b : Fin m} (q : S.Walk a b), q.IsPath → x ∈ q.support → x = a ∨ x = b := by
        intro a b q
        induction q with
        | nil => intro _ h; exact Or.inl (List.mem_singleton.mp h)
        | @cons a y b hay r ih =>
          intro hq hx_mem
          rw [SimpleGraph.Walk.cons_isPath_iff] at hq
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_mem
          rcases hx_mem with rfl | hxr
          · exact Or.inl rfl
          · rcases ih hq.1 hxr with rfl | rfl
            · cases r with
              | nil => exact Or.inr rfl
              | @cons _ z _ hyz r' =>
                have ha_eq : a = nb := huniq a hay.symm
                have hz_eq : z = nb := huniq z hyz
                rw [ha_eq, ← hz_eq] at hq
                exact absurd (List.mem_cons_of_mem _ r'.start_mem_support) hq.2
            · exact Or.inr rfl
      rcases hend p hp hx with rfl | rfl
      · exact hu hxL
      · exact hv hxL
    -- Lift `p` into `S.induce {x | x ∉ L}`.
    have hlift : ∀ {a b : Fin m} (q : S.Walk a b) (hq : ∀ x ∈ q.support, x ∉ L),
        (S.induce {x : Fin m | x ∉ L}).Reachable
          ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a y b hay r ih =>
        intro hq
        have ha : a ∉ L := hq a (List.mem_cons_self ..)
        have hy : y ∉ L := hq y (List.mem_cons_of_mem a r.start_mem_support)
        have hstep : (S.induce {x : Fin m | x ∉ L}).Adj ⟨a, ha⟩ ⟨y, hy⟩ := hay
        exact hstep.reachable.trans (ih fun z hz => hq z (List.mem_cons_of_mem a hz))
    exact hlift p hnotL

/-- Connectivity of a union of connected Finsets indexed by a connected subgraph of `Fin m`. -/
private lemma isConnectedSet_biUnion_of_connected {G : Graph} {m : ℕ}
    (U : Fin m → Finset ℕ) (hU : ∀ i, G.IsConnectedSet (U i : Set ℕ))
    (S : SimpleGraph (Fin m)) (hS_adj : ∀ i j, S.Adj i j → ∃ x ∈ U i, ∃ y ∈ U j, G.adj.Adj x y)
    (I : Finset (Fin m)) (hI_ne : I.Nonempty)
    (hI_conn : ∀ (u : Fin m) (hu : u ∈ I) (v : Fin m) (hv : v ∈ I),
      (S.induce {x : Fin m | x ∈ I}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    G.IsConnectedSet ((I.biUnion U : Finset ℕ) : Set ℕ) := by
  obtain ⟨i₀, hi₀⟩ := hI_ne
  obtain ⟨⟨x₀, hx₀⟩⟩ := (hU i₀).nonempty
  refine { nonempty := ⟨⟨x₀, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i₀, hi₀, hx₀⟩)⟩⟩,
           preconnected := ?_ }
  have hliftU : ∀ {i : Fin m} (hi : i ∈ I) {x y : ℕ} (hx : x ∈ U i) (hy : y ∈ U i),
      (G.adj.induce ((I.biUnion U : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hy⟩)⟩ := by
    intro i hi x y hx hy
    obtain ⟨p⟩ := (hU i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let emb : G.adj.induce (U i : Set ℕ) →g G.adj.induce ((I.biUnion U : Finset ℕ) : Set ℕ) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, z.2⟩)⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have hreach_idx : ∀ {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I),
      ∀ {x : ℕ} (hx : x ∈ U i) {y : ℕ} (hy : y ∈ U j),
      (G.adj.induce ((I.biUnion U : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)⟩
        ⟨y, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hy⟩)⟩ := by
    intro i j hi hj x hx y hy
    obtain ⟨w⟩ := hI_conn i hi j hj
    -- Induct on the walk `w` in `S.induce I`.
    have hind : ∀ {a b : {z : Fin m // z ∈ I}} (q : (S.induce {z : Fin m | z ∈ I}).Walk a b)
        {xa : ℕ} (hxa : xa ∈ U a.1) {xb : ℕ} (hxb : xb ∈ U b.1),
        (G.adj.induce ((I.biUnion U : Finset ℕ) : Set ℕ)).Reachable
          ⟨xa, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a.1, a.2, hxa⟩)⟩
          ⟨xb, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨b.1, b.2, hxb⟩)⟩ := by
      intro a b q
      induction q with
      | @nil a => intro xa hxa xb hxb; exact hliftU a.2 hxa hxb
      | @cons a c b hac r ih =>
        intro xa hxa xb hxb
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := hS_adj a.1 c.1 hac
        have hstep : (G.adj.induce ((I.biUnion U : Finset ℕ) : Set ℕ)).Adj
            ⟨u₁, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a.1, a.2, hu₁⟩)⟩
            ⟨u₂, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c.1, c.2, hu₂⟩)⟩ := hu12
        exact ((hliftU a.2 hxa hu₁).trans hstep.reachable).trans (ih hu₂ hxb)
    exact hind w hx hy
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨iu, hiu, huU⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
  obtain ⟨iv, hiv, hvU⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
  exact hreach_idx hiu hiv huU hvU

/-- Leaf–Seymour (2.4) in explicit branch-set form: returns `K_{h, h}` branch sets `(C, R)` together
with leaf-exclusion sets `L r` (`|L r| = h`) such that every `C r` intersects every path `gr.P i`
with `i ∉ L r`. -/
private lemma ls15_2_4_explicit {G : Graph} {m n g h : ℕ} (gr : G.IntervalGrill m n)
    (hg : 2 ≤ g) (hh : 3 ≤ h) (hm : 3 ≤ m) (hn : h * (2 * g + h - 2) ≤ n)
    (B : Fin n → Fin m → Finset ℕ)
    (hB_conn : ∀ j i, G.IsConnectedSet (B j i : Set ℕ))
    (hB_seed : ∀ j i, pathSeg (gr.P i) (gr.first i j) (gr.last i j) ⊆ B j i)
    (hB_sub : ∀ j i, B j i ⊆ gr.T j ∪
      Finset.univ.biUnion fun i' => pathSeg (gr.P i') (gr.first i' j) (gr.last i' j))
    (hB_disj : ∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (B j i₁) (B j i₂))
    (S : Fin h → SimpleGraph (Fin m))
    (hS_tree : ∀ r, (S r).IsTree)
    (hS_adj : ∀ r i₁ i₂, (S r).Adj i₁ i₂ →
      ∃ j : Fin n, r.1 * (2 * g + h - 1) ≤ j.1 ∧ j.1 ≤ r.1 * (2 * g + h - 1) + (2 * g - 2) ∧
        ∃ x ∈ B j i₁, ∃ y ∈ B j i₂, G.adj.Adj x y)
    (hS_leaves : ∀ r, h ≤ (GraphMinor.RST94.leaves (S r)).ncard) :
    ∃ (C R : Fin h → Finset ℕ) (L : Fin h → Finset (Fin m)),
      (∀ r v, v ∈ C r → v < G.n) ∧ (∀ t v, v ∈ R t → v < G.n) ∧
      (∀ r, G.IsConnectedSet (C r : Set ℕ)) ∧ (∀ t, G.IsConnectedSet (R t : Set ℕ)) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (C r₁) (C r₂)) ∧
      (∀ r t, Disjoint (C r) (R t)) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (R t₁) (R t₂)) ∧
      (∀ r t, ∃ a ∈ C r, ∃ b ∈ R t, G.adj.Adj a b) ∧
      (∀ r, (L r).card = h) ∧
      (∀ r i, i ∉ L r → ∃ v ∈ C r, v ∈ gr.P i) := by
  classical
  let stride : ℕ := 2 * g + h - 1
  have hstride_tot : (h - 1) * stride + (2 * g - 1) = h * (2 * g + h - 2) := by
    have hmul : (h - 1) * (2 * g + h - 1) = (h - 1) * (2 * g + h - 2) + (h - 1) := by
      calc (h - 1) * (2 * g + h - 1)
          = (h - 1) * ((2 * g + h - 2) + 1) := by congr 1; omega
        _ = (h - 1) * (2 * g + h - 2) + (h - 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hmul2 : h * (2 * g + h - 2) = (h - 1) * (2 * g + h - 2) + (2 * g + h - 2) := by
      calc h * (2 * g + h - 2)
          = ((h - 1) + 1) * (2 * g + h - 2) := by congr 1; omega
        _ = (h - 1) * (2 * g + h - 2) + (2 * g + h - 2) := by rw [Nat.add_mul, Nat.one_mul]
    change (h - 1) * (2 * g + h - 1) + (2 * g - 1) = h * (2 * g + h - 2); omega
  have ha_lt : ∀ r : Fin h, r.1 * stride < n := fun r => by
    have h1 : r.1 * stride ≤ (h - 1) * stride := Nat.mul_le_mul_right _ (by omega)
    omega
  have hb_lt : ∀ r : Fin h, r.1 * stride + (2 * g - 2) < n := fun r => by
    have h1 : r.1 * stride ≤ (h - 1) * stride := Nat.mul_le_mul_right _ (by omega)
    omega
  let colA : Fin h → Fin n := fun r => ⟨r.1 * stride, ha_lt r⟩
  let colB : Fin h → Fin n := fun r => ⟨r.1 * stride + (2 * g - 2), hb_lt r⟩
  let Jblk : Fin h → Finset (Fin n) := fun r =>
    Finset.univ.filter fun j : Fin n => (colA r).1 ≤ j.1 ∧ j.1 ≤ (colB r).1
  -- Disjointness helper: vertices of augmented column `T' j` are disjoint from `T' j'` and from
  -- `pathSeg (P i) (first i a) (last i b)` when `j ∉ [a, b]`.
  let Taug : Fin n → Finset ℕ := fun j =>
    gr.T j ∪ Finset.univ.biUnion fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j)
  have hTaug_lt : ∀ j v, v ∈ Taug j → v < G.n := by
    intro j v hv
    rcases Finset.mem_union.mp hv with hvT | hvP
    · exact gr.hT_lt j v hvT
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
      exact (gr.hP i).2.2.1 v (pathSeg_subset_mem hvi)
  have hTaug_disj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (Taug j₁) (Taug j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rcases Finset.mem_union.mp hv₁ with hv1T | hv1P <;>
      rcases Finset.mem_union.mp hv₂ with hv2T | hv2P
    · exact Finset.disjoint_left.mp (gr.hT_disj j₁ j₂ hne) hv1T hv2T
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv2P
      rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, h2, rfl⟩
      have hr := gr.hmem_range i j₁ k hk hv1T
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := gr.horder i hlt; omega
      · have := gr.horder i hgt; omega
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv1P
      rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, h2, rfl⟩
      have hr := gr.hmem_range i j₂ k hk hv2T
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := gr.horder i hlt; omega
      · have := gr.horder i hgt; omega
    · obtain ⟨i₁, _, hv1⟩ := Finset.mem_biUnion.mp hv1P
      obtain ⟨i₂, _, hv2⟩ := Finset.mem_biUnion.mp hv2P
      by_cases hi : i₁ = i₂
      · subst hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.disjoint_left.mp
            (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hlt)) hv1 hv2
        · exact Finset.disjoint_left.mp
            (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hgt)) hv2 hv1
      · exact gr.hP_disj i₁ i₂ hi v (pathSeg_subset_mem hv1) (pathSeg_subset_mem hv2)
  -- Block branch sets `U r i` for `r : Fin h` and `i : Fin m`.
  let U : Fin h → Fin m → Finset ℕ := fun r i =>
    pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) ∪
      (Jblk r).biUnion (fun j => B j i)
  have hU_lt : ∀ r i v, v ∈ U r i → v < G.n := by
    intro r i v hv
    rcases Finset.mem_union.mp hv with hvP | hvB
    · exact (gr.hP i).2.2.1 v (pathSeg_subset_mem hvP)
    · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvB
      exact hTaug_lt j v (hB_sub j i hvj)
  have hU_conn : ∀ r i, G.IsConnectedSet (U r i : Set ℕ) := by
    intro r i
    have hfl_ab : gr.first i (colA r) ≤ gr.last i (colB r) := by
      have hle : colA r ≤ colB r := by show r.1 * stride ≤ r.1 * stride + (2 * g - 2); omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; exact gr.hfl i (colB r)
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i (colA r))
          (Nat.lt_of_lt_of_le (gr.horder i hlt) (gr.hfl i (colB r))))
    have hseg : G.IsConnectedSet
        (pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) : Set ℕ) :=
      pathSeg_connected (gr.hP i) hfl_ab (gr.hlast_lt i (colB r))
    -- Induct on any subset `F ⊆ Jblk r` to add `B j i` one by one.
    suffices hadd : ∀ (F : Finset (Fin n)), F ⊆ Jblk r →
        G.IsConnectedSet ((pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) ∪
          F.biUnion (fun j => B j i) : Finset ℕ) : Set ℕ) from
      hadd (Jblk r) Finset.Subset.rfl
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hseg
    | @insert j F hj_not ih =>
      intro hsubF
      have hj_blk : j ∈ Jblk r := hsubF (Finset.mem_insert_self j F)
      have hj_bounds : colA r ≤ j ∧ j ≤ colB r := (Finset.mem_filter.mp hj_blk).2
      have hsub' : F ⊆ Jblk r := (Finset.subset_insert j F).trans hsubF
      have heq : pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) ∪
          (insert j F).biUnion (fun j => B j i) =
          (pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) ∪
            F.biUnion (fun j => B j i)) ∪ B j i := by
        ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
        constructor
        · rintro (h | ⟨j', rfl | hj', h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨j', hj', h⟩)
        · rintro ((h | ⟨j', hj', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨j', Or.inr hj', h⟩
          · exact Or.inr ⟨j, Or.inl rfl, h⟩
      rw [heq]
      have hfa_le : gr.first i (colA r) ≤ gr.last i j := by
        rcases eq_or_lt_of_le hj_bounds.1 with rfl | hlt
        · exact gr.hfl i (colA r)
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i (colA r))
            (Nat.lt_of_lt_of_le (gr.horder i hlt) (gr.hfl i j)))
      have hlj_le : gr.last i j ≤ gr.last i (colB r) := by
        rcases eq_or_lt_of_le hj_bounds.2 with rfl | hlt
        · exact le_rfl
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i hlt) (gr.hfl i (colB r)))
      let w := (gr.P i)[gr.last i j]'(gr.hlast_lt i j)
      have hw1 : w ∈ pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) :=
        pathSeg_mem_of_bounds (gr.hlast_lt i j) hfa_le hlj_le
      have hw2 : w ∈ B j i := hB_seed j i (pathSeg_mem_of_bounds (gr.hlast_lt i j) (gr.hfl i j) le_rfl)
      exact isConnectedSet_of_finset_union (ih hsub') (hB_conn j i)
        ⟨w, Finset.mem_union_left _ hw1, hw2⟩
  -- Key helper: `U r i` is disjoint from `U r' i'` whenever `(r, i) ≠ (r', i')`.
  have hU_disj : ∀ r₁ r₂ : Fin h, ∀ i₁ i₂ : Fin m, (r₁ ≠ r₂ ∨ i₁ ≠ i₂) →
      Disjoint (U r₁ i₁) (U r₂ i₂) := by
    intro r₁ r₂ i₁ i₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have hmem_seg_disj_Taug : ∀ (r : Fin h) (i : Fin m) (j : Fin n), j ∉ Jblk r →
        v ∈ pathSeg (gr.P i) (gr.first i (colA r)) (gr.last i (colB r)) → v ∉ Taug j := by
      intro r i j hj hvP hvT
      have hjb : j < colA r ∨ colB r < j := by
        simp only [Jblk, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
        exact hj
      rcases Finset.mem_union.mp hvT with hvTj | hvTP
      · rcases mem_pathSeg_iff.mp hvP with ⟨k, hk, h1, h2, rfl⟩
        have hr := gr.hmem_range i j k hk hvTj
        rcases hjb with hlt | hgt
        · have := gr.horder i hlt; omega
        · have := gr.horder i hgt; omega
      · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvTP
        by_cases hi : i = i'
        · subst hi
          rcases hjb with hlt | hgt
          · exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i).2.1 (gr.horder i hlt)) hvi' hvP
          · exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i).2.1 (gr.horder i hgt)) hvP hvi'
        · exact gr.hP_disj i i' hi v (pathSeg_subset_mem hvP) (pathSeg_subset_mem hvi')
    by_cases hr : r₁ = r₂
    · subst hr
      have hi : i₁ ≠ i₂ := hne.resolve_left (fun h => h rfl)
      rcases Finset.mem_union.mp hv₁ with hv1P | hv1B <;>
        rcases Finset.mem_union.mp hv₂ with hv2P | hv2B
      · exact gr.hP_disj i₁ i₂ hi v (pathSeg_subset_mem hv1P) (pathSeg_subset_mem hv2P)
      · obtain ⟨j₂, hj₂, hv2j⟩ := Finset.mem_biUnion.mp hv2B
        rcases Finset.mem_union.mp (hB_sub j₂ i₂ hv2j) with hvT | hvP'
        · rcases mem_pathSeg_iff.mp hv1P with ⟨k, hk, _, _, rfl⟩
          have hr := gr.hmem_range i₁ j₂ k hk hvT
          have hv1_in : (gr.P i₁)[k]'hk ∈ B j₂ i₁ :=
            hB_seed j₂ i₁ (pathSeg_mem_of_bounds hk hr.1 hr.2)
          exact Finset.disjoint_left.mp (hB_disj j₂ i₁ i₂ hi) hv1_in hv2j
        · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvP'
          by_cases h1 : i₁ = i'
          · subst h1
            exact Finset.disjoint_left.mp (hB_disj j₂ i₁ i₂ hi) (hB_seed j₂ i₁ hvi') hv2j
          · exact gr.hP_disj i₁ i' h1 v (pathSeg_subset_mem hv1P) (pathSeg_subset_mem hvi')
      · obtain ⟨j₁, hj₁, hv1j⟩ := Finset.mem_biUnion.mp hv1B
        rcases Finset.mem_union.mp (hB_sub j₁ i₁ hv1j) with hvT | hvP'
        · rcases mem_pathSeg_iff.mp hv2P with ⟨k, hk, _, _, rfl⟩
          have hr := gr.hmem_range i₂ j₁ k hk hvT
          have hv2_in : (gr.P i₂)[k]'hk ∈ B j₁ i₂ :=
            hB_seed j₁ i₂ (pathSeg_mem_of_bounds hk hr.1 hr.2)
          exact Finset.disjoint_left.mp (hB_disj j₁ i₁ i₂ hi) hv1j hv2_in
        · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvP'
          by_cases h2 : i₂ = i'
          · subst h2
            exact Finset.disjoint_left.mp (hB_disj j₁ i₁ i₂ hi) hv1j (hB_seed j₁ i₂ hvi')
          · exact gr.hP_disj i₂ i' h2 v (pathSeg_subset_mem hv2P) (pathSeg_subset_mem hvi')
      · obtain ⟨j₁, hj₁, hv1j⟩ := Finset.mem_biUnion.mp hv1B
        obtain ⟨j₂, hj₂, hv2j⟩ := Finset.mem_biUnion.mp hv2B
        by_cases hj : j₁ = j₂
        · subst hj; exact Finset.disjoint_left.mp (hB_disj j₁ i₁ i₂ hi) hv1j hv2j
        · exact Finset.disjoint_left.mp (hTaug_disj j₁ j₂ hj)
            (hB_sub j₁ i₁ hv1j) (hB_sub j₂ i₂ hv2j)
    · -- `r₁ ≠ r₂`: the blocks `Jblk r₁` and `Jblk r₂` are completely separated!
      have hblk_disj : ∀ j, j ∈ Jblk r₁ → j ∉ Jblk r₂ := by
        intro j h1 h2
        have b1 := (Finset.mem_filter.mp h1).2
        have b2 := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · have : (r₁.1 + 1) * stride ≤ r₂.1 * stride :=
            Nat.mul_le_mul_right stride (by show r₁.1 + 1 ≤ r₂.1; omega)
          rw [Nat.succ_mul] at this
          show False; dsimp [colA, colB] at b1 b2; omega
        · have : (r₂.1 + 1) * stride ≤ r₁.1 * stride :=
            Nat.mul_le_mul_right stride (by show r₂.1 + 1 ≤ r₁.1; omega)
          rw [Nat.succ_mul] at this
          show False; dsimp [colA, colB] at b1 b2; omega
      rcases Finset.mem_union.mp hv₁ with hv1P | hv1B <;>
        rcases Finset.mem_union.mp hv₂ with hv2P | hv2B
      · by_cases hi : i₁ = i₂
        · subst hi
          rcases lt_or_gt_of_ne hr with hlt | hgt
          · have hlt' : colB r₁ < colA r₂ := by
              show r₁.1 * stride + (2 * g - 2) < r₂.1 * stride
              have : (r₁.1 + 1) * stride ≤ r₂.1 * stride :=
                Nat.mul_le_mul_right stride (by show r₁.1 + 1 ≤ r₂.1; omega)
              rw [Nat.succ_mul] at this; omega
            exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hlt')) hv1P hv2P
          · have hlt' : colB r₂ < colA r₁ := by
              show r₂.1 * stride + (2 * g - 2) < r₁.1 * stride
              have : (r₂.1 + 1) * stride ≤ r₁.1 * stride :=
                Nat.mul_le_mul_right stride (by show r₂.1 + 1 ≤ r₁.1; omega)
              rw [Nat.succ_mul] at this; omega
            exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hlt')) hv2P hv1P
        · exact gr.hP_disj i₁ i₂ hi v (pathSeg_subset_mem hv1P) (pathSeg_subset_mem hv2P)
      · obtain ⟨j₂, hj₂, hv2j⟩ := Finset.mem_biUnion.mp hv2B
        exact hmem_seg_disj_Taug r₁ i₁ j₂ (fun h1 => hblk_disj j₂ h1 hj₂) hv1P (hB_sub j₂ i₂ hv2j)
      · obtain ⟨j₁, hj₁, hv1j⟩ := Finset.mem_biUnion.mp hv1B
        exact hmem_seg_disj_Taug r₂ i₂ j₁ (hblk_disj j₁ hj₁) hv2P (hB_sub j₁ i₁ hv1j)
      · obtain ⟨j₁, hj₁, hv1j⟩ := Finset.mem_biUnion.mp hv1B
        obtain ⟨j₂, hj₂, hv2j⟩ := Finset.mem_biUnion.mp hv2B
        have hjne : j₁ ≠ j₂ := fun h => hblk_disj j₁ hj₁ (h ▸ hj₂)
        exact Finset.disjoint_left.mp (hTaug_disj j₁ j₂ hjne)
          (hB_sub j₁ i₁ hv1j) (hB_sub j₂ i₂ hv2j)
  -- Pick `h`-element leaf subset `L r ⊆ leaves (S r)` for each block `r : Fin h`.
  have hex_L : ∀ r : Fin h, ∃ L : Finset (Fin m), L.card = h ∧
      ∀ x ∈ L, x ∈ GraphMinor.RST94.leaves (S r) := by
    intro r
    let Lall : Finset (Fin m) := Finset.univ.filter fun x => x ∈ GraphMinor.RST94.leaves (S r)
    have hcard : h ≤ Lall.card := by
      have hcoe : (Lall : Set (Fin m)) = GraphMinor.RST94.leaves (S r) := by ext x; simp [Lall]
      rw [← Set.ncard_coe_finset Lall, hcoe]
      exact hS_leaves r
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨L, hLcard, fun x hx => (Finset.mem_filter.mp (hLsub hx)).2⟩
  choose L hL_card hL_leaves using hex_L
  -- Left branch sets `C r := (Finset.univ \ L r).biUnion (U r)`.
  let C : Fin h → Finset ℕ := fun r => (Finset.univ \ L r).biUnion (U r)
  have hC_conn : ∀ r, G.IsConnectedSet (C r : Set ℕ) := by
    intro r
    obtain ⟨⟨v₀, hv₀⟩, _, hconn_nonleaf⟩ := tree_nonleaf_connected hm (hS_tree r) (hL_leaves r)
    refine isConnectedSet_biUnion_of_connected (U r) (hU_conn r) (S r) ?_ (Finset.univ \ L r)
      ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩⟩ ?_
    · intro i₁ i₂ hadj
      obtain ⟨j, hj1, hj2, x, hx, y, hy, hxy⟩ := hS_adj r i₁ i₂ hadj
      have hj_blk : j ∈ Jblk r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
      exact ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_blk, hx⟩),
        y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_blk, hy⟩), hxy⟩
    · intro u hu v hv
      have hu' : u ∉ L r := (Finset.mem_sdiff.mp hu).2
      have hv' : v ∉ L r := (Finset.mem_sdiff.mp hv).2
      obtain ⟨w⟩ := hconn_nonleaf u v hu' hv'
      let emb : (S r).induce {x : Fin m | x ∉ L r} →g
          (S r).induce {x : Fin m | x ∈ Finset.univ \ L r} :=
        ⟨fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩, fun h => h⟩
      exact ⟨w.map emb⟩
  have hC_touch : ∀ r, ∀ i ∈ L r, ∃ x ∈ C r, ∃ y ∈ U r i, G.adj.Adj x y := by
    intro r i hi
    obtain ⟨_, hnb, _⟩ := tree_nonleaf_connected hm (hS_tree r) (hL_leaves r)
    obtain ⟨nb, hnb_notL, hadj⟩ := hnb i hi
    obtain ⟨j, hj1, hj2, x, hx, y, hy, hxy⟩ := hS_adj r nb i hadj.symm
    have hj_blk : j ∈ Jblk r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨nb, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb_notL⟩,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_blk, hx⟩)⟩,
      y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_blk, hy⟩), hxy⟩
  -- For each spacer `r : Fin (h - 1)`, apply `ls15_2_2` to link `L r` at `colB r` to
  -- `L (r + 1)` at `colA (r + 1)`.
  have hgap : ∀ r : Fin (h - 1), (colB ⟨r.1, by omega⟩).1 + h + 1 ≤ (colA ⟨r.1 + 1, by omega⟩).1 := by
    intro r
    change r.1 * (2 * g + h - 1) + (2 * g - 2) + h + 1 ≤ (r.1 + 1) * (2 * g + h - 1)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hlink : ∀ r : Fin (h - 1),
      let r0 : Fin h := ⟨r.1, by omega⟩
      let r1 : Fin h := ⟨r.1 + 1, by omega⟩
      let X := (L r0).image fun i => (gr.P i)[gr.last i (colB r0)]'(gr.hlast_lt i (colB r0))
      let Y := (L r1).image fun i => (gr.P i)[gr.first i (colA r1)]'(Nat.lt_of_le_of_lt (gr.hfl i (colA r1)) (gr.hlast_lt i (colA r1)))
      G.HasDisjointPathsIn (spacerVerts gr (colB r0) (colA r1) (by have := hgap r; dsimp [r0, r1]; omega) (L r0) (L r1)) X Y h :=
    fun r => ls15_2_2 gr (by omega) (colB ⟨r.1, by omega⟩) (colA ⟨r.1 + 1, by omega⟩) (hgap r)
      (L ⟨r.1, by omega⟩) (L ⟨r.1 + 1, by omega⟩) (hL_card _) (hL_card _)
  choose Ps hPs_V hPs_disj using hlink
  -- Extract matching bijections `f_start r, f_end r : Fin h → Fin m` for each spacer `r : Fin (h - 1)`.
  have hstart_ex : ∀ (r : Fin (h - 1)) (t : Fin h),
      ∃ i ∈ L ⟨r.1, by omega⟩, (gr.P i)[gr.last i (colB ⟨r.1, by omega⟩)]'(gr.hlast_lt i _) = (Ps r t).start :=
    fun r t => Finset.mem_image.mp (Ps r t).start_mem
  have hend_ex : ∀ (r : Fin (h - 1)) (t : Fin h),
      ∃ i ∈ L ⟨r.1 + 1, by omega⟩,
        (gr.P i)[gr.first i (colA ⟨r.1 + 1, by omega⟩)]'(Nat.lt_of_le_of_lt (gr.hfl i _) (gr.hlast_lt i _)) =
        (Ps r t).finish :=
    fun r t => Finset.mem_image.mp (Ps r t).finish_mem
  choose fS hfS_mem hfS_eq using hstart_ex
  choose fE hfE_mem hfE_eq using hend_ex
  have hfS_inj : ∀ r, Function.Injective (fS r) := by
    intro r t₁ t₂ heq
    by_contra hne
    have hst : (Ps r t₁).start = (Ps r t₂).start := by
      rw [← hfS_eq r t₁, ← hfS_eq r t₂, heq]
    have hm2 : (Ps r t₁).start ∈ (Ps r t₂).walk.support := by
      rw [hst]; exact (Ps r t₂).walk.start_mem_support
    exact hPs_disj r t₁ t₂ hne (Ps r t₁).start (Ps r t₁).walk.start_mem_support hm2
  have hfE_inj : ∀ r, Function.Injective (fE r) := by
    intro r t₁ t₂ heq
    by_contra hne
    have hen : (Ps r t₁).finish = (Ps r t₂).finish := by
      rw [← hfE_eq r t₁, ← hfE_eq r t₂, heq]
    have hm2 : (Ps r t₁).finish ∈ (Ps r t₂).walk.support := by
      rw [hen]; exact (Ps r t₂).walk.end_mem_support
    exact hPs_disj r t₁ t₂ hne (Ps r t₁).finish (Ps r t₁).walk.end_mem_support hm2
  -- Since `L r` has cardinality `h`, `fS r` and `fE r` are bijections `Fin h ≃ L _`.
  have hfS_surj : ∀ (r : Fin (h - 1)) (i : Fin m), i ∈ L ⟨r.1, by omega⟩ → ∃ t, fS r t = i := by
    intro r i hi
    have himg : Finset.univ.image (fS r) = L ⟨r.1, by omega⟩ :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun t _ => hfS_mem r t)
        (by rw [Finset.card_image_of_injective _ (hfS_inj r), Finset.card_univ, Fintype.card_fin,
          hL_card])
    rw [← himg] at hi
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
    exact ⟨t, ht⟩
  -- Build chains `chainIdx (t : Fin h) (r : Fin h) : Fin m` and `chainPath (t : Fin h) (r : Fin (h - 1)) : Fin h`.
  let nextPath : ∀ (r : Fin (h - 1)) (i : Fin m), i ∈ L ⟨r.1, by omega⟩ → Fin h :=
    fun r i hi => (hfS_surj r i hi).choose
  have hnextPath : ∀ (r : Fin (h - 1)) (i : Fin m) (hi : i ∈ L ⟨r.1, by omega⟩),
      fS r (nextPath r i hi) = i := fun r i hi => (hfS_surj r i hi).choose_spec
  -- Build a bijection `L0 : Fin h → Fin m` enumerating `L ⟨0, by omega⟩`.
  have hL0_equiv : Nonempty (Fin h ≃ {i : Fin m // i ∈ L ⟨0, by omega⟩}) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hL_card])).symm⟩
  let e0 : Fin h ≃ {i : Fin m // i ∈ L ⟨0, by omega⟩} := Classical.choice hL0_equiv
  -- Recursively trace each of the `h` chains across `r = 0, 1, ..., h - 1`.
  let trace : Fin h → (r : ℕ) → (hr : r < h) → {i : Fin m // i ∈ L ⟨r, hr⟩} :=
    fun t r => Nat.rec (fun _ => e0 t)
      (fun r' ih hr' =>
        let prev := ih (by omega)
        let pIdx := nextPath ⟨r', by omega⟩ prev.1 prev.2
        ⟨fE ⟨r', by omega⟩ pIdx, hfE_mem ⟨r', by omega⟩ pIdx⟩) r
  let chainIdx : Fin h → Fin h → Fin m := fun t r => (trace t r.1 r.2).1
  have hchainIdx_mem : ∀ t r, chainIdx t r ∈ L r := fun t r => (trace t r.1 r.2).2
  let chainP : Fin h → Fin (h - 1) → Fin h := fun t r =>
    nextPath r (chainIdx t ⟨r.1, by omega⟩) (hchainIdx_mem t ⟨r.1, by omega⟩)
  have hchain_start : ∀ t (r : Fin (h - 1)), fS r (chainP t r) = chainIdx t ⟨r.1, by omega⟩ :=
    fun t r => hnextPath r (chainIdx t ⟨r.1, by omega⟩) (hchainIdx_mem t ⟨r.1, by omega⟩)
  have hchain_end : ∀ t (r : Fin (h - 1)), fE r (chainP t r) = chainIdx t ⟨r.1 + 1, by omega⟩ :=
    fun t r => rfl
  have hchainIdx_inj : ∀ r, Function.Injective (fun t => chainIdx t r) := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      intro t₁ t₂ heq
      exact e0.injective (Subtype.ext heq)
    | succ r' ih =>
      intro t₁ t₂ heq
      have hp : chainP t₁ ⟨r', by omega⟩ = chainP t₂ ⟨r', by omega⟩ :=
        hfE_inj ⟨r', by omega⟩ heq
      have hprev : chainIdx t₁ ⟨r', by omega⟩ = chainIdx t₂ ⟨r', by omega⟩ := by
        rw [← hchain_start t₁ ⟨r', by omega⟩, ← hchain_start t₂ ⟨r', by omega⟩, hp]
      exact ih (by omega) hprev
  have hchainP_inj : ∀ r, Function.Injective (fun t => chainP t r) := by
    intro r t₁ t₂ heq
    dsimp only at heq
    have : chainIdx t₁ ⟨r.1, by omega⟩ = chainIdx t₂ ⟨r.1, by omega⟩ := by
      rw [← hchain_start t₁ r, ← hchain_start t₂ r, heq]
    exact hchainIdx_inj ⟨r.1, by omega⟩ this
  -- Spacer vertices `spacerVerts` properties: bounds and disjointness from blocks & other spacers!
  have hsp_lt : ∀ (r : Fin (h - 1)) v,
      v ∈ spacerVerts gr (colB ⟨r.1, by omega⟩) (colA ⟨r.1 + 1, by omega⟩)
        (by have := hgap r; omega) (L ⟨r.1, by omega⟩) (L ⟨r.1 + 1, by omega⟩) → v < G.n := by
    intro r v hv
    rcases Finset.mem_union.mp hv with hvP | hvT
    · rcases Finset.mem_union.mp hvP with hvX | hvY
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
        exact (gr.hP i).2.2.1 v (pathSeg_subset_mem hvi)
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvY
        exact (gr.hP i).2.2.1 v (pathSeg_subset_mem hvi)
    · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvT
      exact gr.hT_lt j v hvj
  -- Key disjointness of `spacerVerts r` from `U s i` (except when `s = r` and `i ∈ L r` at `colB r`,
  -- or `s = r + 1` and `i ∈ L (r + 1)` at `colA (r + 1)`):
  have hsp_vs_U : ∀ (r : Fin (h - 1)) (s : Fin h) (i : Fin m) (v : ℕ),
      v ∈ spacerVerts gr (colB ⟨r.1, by omega⟩) (colA ⟨r.1 + 1, by omega⟩)
        (by have := hgap r; omega) (L ⟨r.1, by omega⟩) (L ⟨r.1 + 1, by omega⟩) →
      v ∈ U s i →
      (s.1 = r.1 ∧ i ∈ L s ∧ v = (gr.P i)[gr.last i (colB s)]'(gr.hlast_lt i (colB s))) ∨
      (s.1 = r.1 + 1 ∧ i ∈ L s ∧
        v = (gr.P i)[gr.first i (colA s)]'(Nat.lt_of_le_of_lt (gr.hfl i (colA s)) (gr.hlast_lt i (colA s)))) := by
    intro r s i v hvSp hvU
    let r0 : Fin h := ⟨r.1, by omega⟩
    let r1 : Fin h := ⟨r.1 + 1, by omega⟩
    let a1 : Fin n := ⟨(colB r0).1 + 1, by have := hgap r; have := (colA r1).2; dsimp [r0, r1] at *; omega⟩
    let b1 : Fin n := ⟨(colA r1).1 - 1, by have := hgap r; have := (colA r1).2; dsimp [r0, r1] at *; omega⟩
    -- Helper: any vertex in `U s i` either lies on `P i` at index in `[first i (colA s), last i (colB s)]`
    -- or lies in `T j` for some `j ∈ Jblk s`, or lies on `P i'` at index in `[first i' j, last i' j]`
    -- for some `j ∈ Jblk s` (`i' = i` if it meets `P i`, else `i' ≠ i`).
    have hvU_cases :
        (∃ (k : ℕ) (hk : k < (gr.P i).length),
          gr.first i (colA s) ≤ k ∧ k ≤ gr.last i (colB s) ∧ (gr.P i)[k]'hk = v) ∨
        (∃ j ∈ Jblk s, v ∈ gr.T j) ∨
        (∃ j ∈ Jblk s, ∃ i' : Fin m, i' ≠ i ∧ v ∈ pathSeg (gr.P i') (gr.first i' j) (gr.last i' j)) := by
      rcases Finset.mem_union.mp hvU with hvP | hvB
      · exact Or.inl (mem_pathSeg_iff.mp hvP)
      · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvB
        rcases Finset.mem_union.mp (hB_sub j i hvj) with hvT | hvP'
        · exact Or.inr (Or.inl ⟨j, hj, hvT⟩)
        · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvP'
          by_cases hi : i' = i
          · subst hi
            rcases mem_pathSeg_iff.mp hvi' with ⟨k, hk, h1, h2, rfl⟩
            have hjb := (Finset.mem_filter.mp hj).2
            have ha_le : gr.first i' (colA s) ≤ gr.first i' j := by
              rcases eq_or_lt_of_le hjb.1 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i' (colA s)) (gr.horder i' hlt))
            have hb_le : gr.last i' j ≤ gr.last i' (colB s) := by
              rcases eq_or_lt_of_le hjb.2 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i' hlt) (gr.hfl i' (colB s)))
            exact Or.inl ⟨k, hk, ha_le.trans h1, h2.trans hb_le, rfl⟩
          · exact Or.inr (Or.inr ⟨j, hj, i', hi, hvi'⟩)
    -- Every vertex of `U s i` lies in `Jblk s` range: cannot lie in `T j` for `colB r0 < j < colA r1`!
    have hno_intT : ∀ j : Fin n, (colB r0).1 < j.1 → j.1 < (colA r1).1 → v ∉ gr.T j := by
      intro j hj1 hj2 hvTj
      rcases hvU_cases with ⟨k, hk, h1, h2, rfl⟩ | ⟨j', hj', hvTj'⟩ | ⟨j', hj', i', _, hvi'⟩
      · have hr := gr.hmem_range i j k hk hvTj
        by_cases hs : s.1 ≤ r.1
        · have hlt : colB s < j := by
            show s.1 * stride + (2 * g - 2) < j.1
            have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride hs
            dsimp [colB, r0] at hj1; omega
          have := gr.horder i hlt; omega
        · have hlt : j < colA s := by
            show j.1 < s.1 * stride
            have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
            dsimp [colA, r1] at hj2; omega
          have := gr.horder i hlt; omega
      · have hjne : j ≠ j' := by
          intro heq; subst heq
          have hjb := (Finset.mem_filter.mp hj').2
          by_cases hs : s.1 ≤ r.1
          · have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride hs
            dsimp [colB, r0] at hj1 hjb; omega
          · have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
            dsimp [colA, r1] at hj2 hjb; omega
        exact Finset.disjoint_left.mp (gr.hT_disj j j' hjne) hvTj hvTj'
      · rcases mem_pathSeg_iff.mp hvi' with ⟨k, hk, h1, h2, rfl⟩
        have hr := gr.hmem_range i' j k hk hvTj
        have hjb := (Finset.mem_filter.mp hj').2
        by_cases hs : s.1 ≤ r.1
        · have hlt : j' < j := by
            show j'.1 < j.1
            have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride hs
            dsimp [colB, r0] at hj1 hjb; omega
          have := gr.horder i' hlt; omega
        · have hlt : j < j' := by
            show j.1 < j'.1
            have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
            dsimp [colA, r1] at hj2 hjb; omega
          have := gr.horder i' hlt; omega
    -- Now case split on which of the 3 parts of `spacerVerts` contains `v`!
    rcases Finset.mem_union.mp hvSp with hvSpP | hvSpT
    · rcases Finset.mem_union.mp hvSpP with hvSpX | hvSpY
      · obtain ⟨i₀, hi₀L, hvi₀⟩ := Finset.mem_biUnion.mp hvSpX
        rcases mem_pathSeg_iff.mp hvi₀ with ⟨k₀, hk₀, h1₀, h2₀, rfl⟩
        have h1₀' : gr.last i₀ (colB r0) ≤ k₀ := h1₀
        have h2₀' : k₀ ≤ gr.last i₀ b1 := h2₀
        -- Since `v = (P i₀)[k₀]`, we MUST have `i₀ = i`.
        have hi_eq : i₀ = i := by
          rcases hvU_cases with ⟨k, hk, _, _, heq⟩ | ⟨j', hj', hvT⟩ | ⟨j', hj', i', hne', hvi'⟩
          · by_contra hne
            exact gr.hP_disj i₀ i hne _ (List.getElem_mem hk₀) (heq ▸ List.getElem_mem hk)
          · have hr := gr.hmem_range i₀ j' k₀ hk₀ hvT
            have hjb := (Finset.mem_filter.mp hj').2
            have hj'_eq : j' = colB r0 := by
              by_cases hlt : j' < colB r0
              · have := gr.horder i₀ hlt; have := gr.hfl i₀ (colB r0); omega
              · by_cases hgt : colB r0 < j'
                · have hb1_lt : b1 < j' := by
                    show (colA r1).1 - 1 < j'.1
                    by_cases hs : s.1 ≤ r.1
                    · have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride hs
                      have hgt' : (colB r0).1 < j'.1 := hgt
                      dsimp [colB, r0] at hgt' hjb; omega
                    · have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
                      have hga := hgap r
                      dsimp [colA, colB, r0, r1] at hjb hga ⊢; omega
                  have := gr.horder i₀ hb1_lt; omega
                · exact le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hj'_eq
            have hv_in_Bi₀ : (gr.P i₀)[k₀]'hk₀ ∈ B (colB r0) i₀ :=
              hB_seed (colB r0) i₀ (pathSeg_mem_of_bounds hk₀ hr.1 hr.2)
            by_contra hne
            rcases Finset.mem_union.mp hvU with hvUP | hvUB
            · exact gr.hP_disj i₀ i hne _ (List.getElem_mem hk₀) (pathSeg_subset_mem hvUP)
            · obtain ⟨j₂, _, hv2j⟩ := Finset.mem_biUnion.mp hvUB
              by_cases hj2 : j₂ = colB r0
              · rw [hj2] at hv2j
                exact Finset.disjoint_left.mp (hB_disj (colB r0) i₀ i hne) hv_in_Bi₀ hv2j
              · exact Finset.disjoint_left.mp (hTaug_disj (colB r0) j₂ (Ne.symm hj2))
                  (hB_sub (colB r0) i₀ hv_in_Bi₀) (hB_sub j₂ i hv2j)
          · exfalso
            have hi'eq : i' = i₀ := by
              by_contra hne
              exact gr.hP_disj i' i₀ hne _ (pathSeg_subset_mem hvi') (List.getElem_mem hk₀)
            subst hi'eq
            rcases Finset.mem_union.mp hvU with hvUP | hvUB
            · exact gr.hP_disj i' i hne' _ (List.getElem_mem hk₀) (pathSeg_subset_mem hvUP)
            · obtain ⟨j₂, _, hv2j⟩ := Finset.mem_biUnion.mp hvUB
              by_cases hj2 : j₂ = j'
              · rw [hj2] at hv2j
                exact Finset.disjoint_left.mp (hB_disj j' i' i hne') (hB_seed j' i' hvi') hv2j
              · exact Finset.disjoint_left.mp (hTaug_disj j' j₂ (Ne.symm hj2))
                  (hB_sub j' i' (hB_seed j' i' hvi')) (hB_sub j₂ i hv2j)
        subst hi_eq
        -- Now `i = i₀ ∈ L r0`, and `k₀ ∈ [last i (colB r0), last i b1]`.
        have hk₀_in_s : gr.first i₀ (colA s) ≤ k₀ ∧ k₀ ≤ gr.last i₀ (colB s) := by
          rcases hvU_cases with ⟨k, hk, h1, h2, heq⟩ | ⟨j', hj', hvT⟩ | ⟨j', _, i', hne', hvi'⟩
          · have hkeq : k = k₀ := (List.Nodup.getElem_inj_iff (gr.hP i₀).2.1).mp heq
            subst hkeq; exact ⟨h1, h2⟩
          · have hr := gr.hmem_range i₀ j' k₀ hk₀ hvT
            have hjb := (Finset.mem_filter.mp hj').2
            have ha_le : gr.first i₀ (colA s) ≤ gr.first i₀ j' := by
              rcases eq_or_lt_of_le hjb.1 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i₀ (colA s)) (gr.horder i₀ hlt))
            have hb_le : gr.last i₀ j' ≤ gr.last i₀ (colB s) := by
              rcases eq_or_lt_of_le hjb.2 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i₀ hlt) (gr.hfl i₀ (colB s)))
            exact ⟨ha_le.trans hr.1, hr.2.trans hb_le⟩
          · exact absurd (pathSeg_subset_mem hvi') (gr.hP_disj i₀ i' hne'.symm _ (List.getElem_mem hk₀))
        have hs_eq : s = r0 := by
          by_cases hlt : s.1 < r.1
          · have hlt' : colB s < colB r0 := by
              show s.1 * stride + (2 * g - 2) < r.1 * stride + (2 * g - 2)
              have : (s.1 + 1) * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            have := gr.horder i₀ hlt'; have := gr.hfl i₀ (colB r0); omega
          · by_cases hgt : r.1 < s.1
            · have hlt' : b1 < colA s := by
                show (colA r1).1 - 1 < s.1 * stride
                have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
                have hga := hgap r
                dsimp [colA, colB, r0, r1] at hga ⊢; omega
              have := gr.horder i₀ hlt'; omega
            · exact Fin.ext (by dsimp [r0]; omega)
        subst hs_eq
        have hk₀_eq : k₀ = gr.last i₀ (colB r0) := by omega
        subst hk₀_eq
        exact Or.inl ⟨rfl, hi₀L, rfl⟩
      · -- Symmetric case: `v ∈ pathSeg (P i₀) (first i₀ a1) (first i₀ (colA r1))` for `i₀ ∈ L r1`.
        obtain ⟨i₀, hi₀L, hvi₀⟩ := Finset.mem_biUnion.mp hvSpY
        rcases mem_pathSeg_iff.mp hvi₀ with ⟨k₀, hk₀, h1₀, h2₀, rfl⟩
        have h1₀' : gr.first i₀ a1 ≤ k₀ := h1₀
        have h2₀' : k₀ ≤ gr.first i₀ (colA r1) := h2₀
        have hi_eq : i₀ = i := by
          rcases hvU_cases with ⟨k, hk, _, _, heq⟩ | ⟨j', hj', hvT⟩ | ⟨j', hj', i', hne', hvi'⟩
          · by_contra hne
            exact gr.hP_disj i₀ i hne _ (List.getElem_mem hk₀) (heq ▸ List.getElem_mem hk)
          · have hr := gr.hmem_range i₀ j' k₀ hk₀ hvT
            have hjb := (Finset.mem_filter.mp hj').2
            have hj'_eq : j' = colA r1 := by
              by_cases hgt : colA r1 < j'
              · have := gr.horder i₀ hgt; have := gr.hfl i₀ (colA r1); omega
              · by_cases hlt : j' < colA r1
                · have hlt_a1 : j' < a1 := by
                    show j'.1 < (colB r0).1 + 1
                    by_cases hs : s.1 ≤ r.1
                    · have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride hs
                      dsimp [colB, r0] at hjb ⊢; omega
                    · have : (r.1 + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
                      have hlt' : j'.1 < (colA r1).1 := hlt
                      dsimp [colA, r1] at hlt' hjb; omega
                  have := gr.horder i₀ hlt_a1; omega
                · exact le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hj'_eq
            have hv_in_Bi₀ : (gr.P i₀)[k₀]'hk₀ ∈ B (colA r1) i₀ :=
              hB_seed (colA r1) i₀ (pathSeg_mem_of_bounds hk₀ hr.1 hr.2)
            by_contra hne
            rcases Finset.mem_union.mp hvU with hvUP | hvUB
            · exact gr.hP_disj i₀ i hne _ (List.getElem_mem hk₀) (pathSeg_subset_mem hvUP)
            · obtain ⟨j₂, _, hv2j⟩ := Finset.mem_biUnion.mp hvUB
              by_cases hj2 : j₂ = colA r1
              · rw [hj2] at hv2j
                exact Finset.disjoint_left.mp (hB_disj (colA r1) i₀ i hne) hv_in_Bi₀ hv2j
              · exact Finset.disjoint_left.mp (hTaug_disj (colA r1) j₂ (Ne.symm hj2))
                  (hB_sub (colA r1) i₀ hv_in_Bi₀) (hB_sub j₂ i hv2j)
          · exfalso
            have hi'eq : i' = i₀ := by
              by_contra hne
              exact gr.hP_disj i' i₀ hne _ (pathSeg_subset_mem hvi') (List.getElem_mem hk₀)
            subst hi'eq
            rcases Finset.mem_union.mp hvU with hvUP | hvUB
            · exact gr.hP_disj i' i hne' _ (List.getElem_mem hk₀) (pathSeg_subset_mem hvUP)
            · obtain ⟨j₂, _, hv2j⟩ := Finset.mem_biUnion.mp hvUB
              by_cases hj2 : j₂ = j'
              · rw [hj2] at hv2j
                exact Finset.disjoint_left.mp (hB_disj j' i' i hne') (hB_seed j' i' hvi') hv2j
              · exact Finset.disjoint_left.mp (hTaug_disj j' j₂ (Ne.symm hj2))
                  (hB_sub j' i' (hB_seed j' i' hvi')) (hB_sub j₂ i hv2j)
        subst hi_eq
        have hk₀_in_s : gr.first i₀ (colA s) ≤ k₀ ∧ k₀ ≤ gr.last i₀ (colB s) := by
          rcases hvU_cases with ⟨k, hk, h1, h2, heq⟩ | ⟨j', hj', hvT⟩ | ⟨j', _, i', hne', hvi'⟩
          · have hkeq : k = k₀ := (List.Nodup.getElem_inj_iff (gr.hP i₀).2.1).mp heq
            subst hkeq; exact ⟨h1, h2⟩
          · have hr := gr.hmem_range i₀ j' k₀ hk₀ hvT
            have hjb := (Finset.mem_filter.mp hj').2
            have ha_le : gr.first i₀ (colA s) ≤ gr.first i₀ j' := by
              rcases eq_or_lt_of_le hjb.1 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i₀ (colA s)) (gr.horder i₀ hlt))
            have hb_le : gr.last i₀ j' ≤ gr.last i₀ (colB s) := by
              rcases eq_or_lt_of_le hjb.2 with heq | hlt
              · rw [Fin.ext heq]
              · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (gr.horder i₀ hlt) (gr.hfl i₀ (colB s)))
            exact ⟨ha_le.trans hr.1, hr.2.trans hb_le⟩
          · exact absurd (pathSeg_subset_mem hvi') (gr.hP_disj i₀ i' hne'.symm _ (List.getElem_mem hk₀))
        have hs_eq : s = r1 := by
          by_cases hlt : s.1 < r.1 + 1
          · have hlt' : colB s < a1 := by
              show s.1 * stride + (2 * g - 2) < (colB r0).1 + 1
              have : s.1 * stride ≤ r.1 * stride := Nat.mul_le_mul_right stride (by omega)
              dsimp [colB, r0]; omega
            have := gr.horder i₀ hlt'; omega
          · by_cases hgt : r.1 + 1 < s.1
            · have hlt' : colA r1 < colA s := by
                show (r.1 + 1) * stride < s.1 * stride
                have : ((r.1 + 1) + 1) * stride ≤ s.1 * stride := Nat.mul_le_mul_right stride (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              have := gr.horder i₀ hlt'; have := gr.hfl i₀ (colA r1); omega
            · exact Fin.ext (by dsimp [r1]; omega)
        subst hs_eq
        have hk₀_eq : k₀ = gr.first i₀ (colA r1) := by omega
        subst hk₀_eq
        exact Or.inr ⟨rfl, hi₀L, rfl⟩
    · obtain ⟨j, hj, hvTj⟩ := Finset.mem_biUnion.mp hvSpT
      have hjb := (Finset.mem_filter.mp hj).2
      exact absurd hvTj (hno_intT j hjb.1 hjb.2)
  -- Two distinct spacers `r₁ < r₂` are completely vertex-disjoint!
  have hsp_disj : ∀ r₁ r₂ : Fin (h - 1), r₁ ≠ r₂ →
      Disjoint
        (spacerVerts gr (colB ⟨r₁.1, by omega⟩) (colA ⟨r₁.1 + 1, by omega⟩)
          (by have := hgap r₁; omega) (L ⟨r₁.1, by omega⟩) (L ⟨r₁.1 + 1, by omega⟩))
        (spacerVerts gr (colB ⟨r₂.1, by omega⟩) (colA ⟨r₂.1 + 1, by omega⟩)
          (by have := hgap r₂; omega) (L ⟨r₂.1, by omega⟩) (L ⟨r₂.1 + 1, by omega⟩)) := by
    suffices hlt_disj : ∀ r₁ r₂ : Fin (h - 1), r₁.1 < r₂.1 →
        Disjoint
          (spacerVerts gr (colB ⟨r₁.1, by omega⟩) (colA ⟨r₁.1 + 1, by omega⟩)
            (by have := hgap r₁; omega) (L ⟨r₁.1, by omega⟩) (L ⟨r₁.1 + 1, by omega⟩))
          (spacerVerts gr (colB ⟨r₂.1, by omega⟩) (colA ⟨r₂.1 + 1, by omega⟩)
            (by have := hgap r₂; omega) (L ⟨r₂.1, by omega⟩) (L ⟨r₂.1 + 1, by omega⟩)) by
      intro r₁ r₂ hne
      rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with h1 | h2
      · exact hlt_disj r₁ r₂ h1
      · exact (hlt_disj r₂ r₁ h2).symm
    intro r₁ r₂ hlt
    -- Since `2 ≤ g`, `colA (r₁ + 1) < colB (r₁ + 1) ≤ colB r₂`, so every column index in spacer `r₁`
    -- is strictly less than every column index in spacer `r₂`!
    let a1_2 : Fin n := ⟨(colB ⟨r₂.1, by omega⟩).1 + 1, by have := hgap r₂; omega⟩
    let b1_1 : Fin n := ⟨(colA ⟨r₁.1 + 1, by omega⟩).1 - 1, by have := hgap r₁; omega⟩
    have hsep_col : colA ⟨r₁.1 + 1, by omega⟩ < colB ⟨r₂.1, by omega⟩ := by
      show (r₁.1 + 1) * stride < r₂.1 * stride + (2 * g - 2)
      have : (r₁.1 + 1) * stride ≤ r₂.1 * stride := Nat.mul_le_mul_right stride (by omega)
      omega
    have hb1_lt_colB : b1_1 < colB ⟨r₂.1, by omega⟩ :=
      lt_trans (by show (r₁.1 + 1) * stride - 1 < (r₁.1 + 1) * stride; have := hgap r₁; dsimp [colA, colB] at *; omega) hsep_col
    have hcolA_lt_a1 : colA ⟨r₁.1 + 1, by omega⟩ < a1_2 :=
      lt_trans hsep_col (by show (colB ⟨r₂.1, by omega⟩).1 < (colB ⟨r₂.1, by omega⟩).1 + 1; omega)
    -- Every vertex in spacer `r₁` either lies on some `P i` at index `≤ first i (colA (r₁+1))` or
    -- lies in `T j` with `j < colA (r₁ + 1)`.
    -- Every vertex in spacer `r₂` either lies on some `P i` at index `≥ last i (colB r₂)` or
    -- lies in `T j` with `colB r₂ < j`.
    have hsp1_bound : ∀ v, v ∈ spacerVerts gr (colB ⟨r₁.1, by omega⟩) (colA ⟨r₁.1 + 1, by omega⟩)
        (by have := hgap r₁; omega) (L ⟨r₁.1, by omega⟩) (L ⟨r₁.1 + 1, by omega⟩) →
        (∃ (i : Fin m) (k : ℕ) (hk : k < (gr.P i).length), k ≤ gr.first i (colA ⟨r₁.1 + 1, by omega⟩) ∧
          (gr.P i)[k]'hk = v) ∨
        (∃ j : Fin n, j < colA ⟨r₁.1 + 1, by omega⟩ ∧ v ∈ gr.T j) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvT
      · rcases Finset.mem_union.mp hvP with hvX | hvY
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
          rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, _, h2, rfl⟩
          have hb_lt_a : b1_1 < colA ⟨r₁.1 + 1, by omega⟩ := by
            show (colA ⟨r₁.1 + 1, by omega⟩).1 - 1 < (colA ⟨r₁.1 + 1, by omega⟩).1
            have := hgap r₁; dsimp [colA, colB] at *; omega
          exact Or.inl ⟨i, k, hk, h2.trans (Nat.le_of_lt (gr.horder i hb_lt_a)), rfl⟩
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvY
          rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, _, h2, rfl⟩
          exact Or.inl ⟨i, k, hk, h2, rfl⟩
      · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvT
        exact Or.inr ⟨j, (Finset.mem_filter.mp hj).2.2, hvj⟩
    have hsp2_bound : ∀ v, v ∈ spacerVerts gr (colB ⟨r₂.1, by omega⟩) (colA ⟨r₂.1 + 1, by omega⟩)
        (by have := hgap r₂; omega) (L ⟨r₂.1, by omega⟩) (L ⟨r₂.1 + 1, by omega⟩) →
        (∃ (i : Fin m) (k : ℕ) (hk : k < (gr.P i).length), gr.last i (colB ⟨r₂.1, by omega⟩) ≤ k ∧
          (gr.P i)[k]'hk = v) ∨
        (∃ j : Fin n, colB ⟨r₂.1, by omega⟩ < j ∧ v ∈ gr.T j) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvP | hvT
      · rcases Finset.mem_union.mp hvP with hvX | hvY
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
          rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, _, rfl⟩
          exact Or.inl ⟨i, k, hk, h1, rfl⟩
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvY
          rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, _, rfl⟩
          have hlt' : colB ⟨r₂.1, by omega⟩ < a1_2 := by
            show (colB ⟨r₂.1, by omega⟩).1 < (colB ⟨r₂.1, by omega⟩).1 + 1; omega
          exact Or.inl ⟨i, k, hk, (Nat.le_of_lt (gr.horder i hlt')).trans h1, rfl⟩
      · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvT
        exact Or.inr ⟨j, (Finset.mem_filter.mp hj).2.1, hvj⟩
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases hsp1_bound v hv1 with ⟨i₁, k₁, hk₁, h1, rfl⟩ | ⟨j₁, hj₁, hv1T⟩ <;>
      rcases hsp2_bound _ hv2 with ⟨i₂, k₂, hk₂, h2, heq⟩ | ⟨j₂, hj₂, hv2T⟩
    · by_cases hi : i₁ = i₂
      · subst hi
        have hkeq : k₁ = k₂ := (List.Nodup.getElem_inj_iff (gr.hP i₁).2.1).mp heq.symm
        have := gr.horder i₁ hsep_col; have := gr.hfl i₁ (colA ⟨r₁.1 + 1, by omega⟩)
        have := gr.hfl i₁ (colB ⟨r₂.1, by omega⟩); omega
      · exact gr.hP_disj i₁ i₂ hi _ (List.getElem_mem hk₁) (heq ▸ List.getElem_mem hk₂)
    · have hr := gr.hmem_range i₁ j₂ k₁ hk₁ hv2T
      have := gr.horder i₁ (lt_trans hsep_col hj₂); have := gr.hfl i₁ (colA ⟨r₁.1 + 1, by omega⟩); omega
    · have hr := gr.hmem_range i₂ j₁ k₂ hk₂ (heq ▸ hv1T)
      have := gr.horder i₂ (lt_trans hj₁ hsep_col); have := gr.hfl i₂ (colB ⟨r₂.1, by omega⟩); omega
    · exact Finset.disjoint_left.mp (gr.hT_disj j₁ j₂ (ne_of_lt (lt_trans (lt_trans hj₁ hsep_col) hj₂)))
        hv1T hv2T
  -- Build right branch sets `R t` (`t : Fin h`): union of `U r (chainIdx t r)` over `r : Fin h`
  -- and `(Ps r (chainP t r)).walk.support.toFinset` over `r : Fin (h - 1)`.
  let R : Fin h → Finset ℕ := fun t =>
    (Finset.univ.biUnion fun r : Fin h => U r (chainIdx t r)) ∪
    (Finset.univ.biUnion fun r : Fin (h - 1) => (Ps r (chainP t r)).walk.support.toFinset)
  have hR_lt : ∀ t v, v ∈ R t → v < G.n := by
    intro t v hv
    rcases Finset.mem_union.mp hv with hvU | hvP
    · obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hvU
      exact hU_lt r (chainIdx t r) v hvr
    · obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hvP
      exact hsp_lt r v (hPs_V r (chainP t r) v (List.mem_toFinset.mp hvr))
  have hR_conn : ∀ t : Fin h, G.IsConnectedSet (R t : Set ℕ) := by
    intro t
    -- Prefix connectivity by induction on `k < h`.
    let pref : (k : ℕ) → k < h → Finset ℕ := fun k hk =>
      ((Finset.univ.filter fun r : Fin h => r.1 ≤ k).biUnion fun r => U r (chainIdx t r)) ∪
      ((Finset.univ.filter fun r : Fin (h - 1) => r.1 < k).biUnion fun r =>
        (Ps r (chainP t r)).walk.support.toFinset)
    have hpref_conn : ∀ (k : ℕ) (hk : k < h), G.IsConnectedSet (pref k hk : Set ℕ) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have heq : pref 0 hk = U ⟨0, hk⟩ (chainIdx t ⟨0, hk⟩) := by
          ext v
          simp only [pref, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, Nat.not_lt_zero, false_and, exists_false, or_false]
          constructor
          · rintro ⟨r, hr, hv⟩
            have hreq : r = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr)
            rwa [hreq] at hv
          · intro hv; exact ⟨⟨0, hk⟩, le_rfl, hv⟩
        rw [heq]
        exact hU_conn ⟨0, hk⟩ (chainIdx t ⟨0, hk⟩)
      | succ k ih =>
        intro hk
        let r0 : Fin h := ⟨k, by omega⟩
        let r1 : Fin h := ⟨k + 1, hk⟩
        let rs : Fin (h - 1) := ⟨k, by omega⟩
        have heq : pref (k + 1) hk =
            (pref k (by omega) ∪ (Ps rs (chainP t rs)).walk.support.toFinset) ∪
              U r1 (chainIdx t r1) := by
          ext v
          simp only [pref, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨r, hr, hv⟩ | ⟨r, hr, hv⟩)
            · by_cases heqr : r.1 = k + 1
              · have hreq : r = r1 := Fin.ext heqr
                exact Or.inr (hreq ▸ hv)
              · exact Or.inl (Or.inl (Or.inl ⟨r, by omega, hv⟩))
            · by_cases heqr : r.1 = k
              · have hreq : r = rs := Fin.ext heqr
                exact Or.inl (Or.inr (hreq ▸ hv))
              · exact Or.inl (Or.inl (Or.inr ⟨r, by omega, hv⟩))
          · rintro (((⟨r, hr, hv⟩ | ⟨r, hr, hv⟩) | hv) | hv)
            · exact Or.inl ⟨r, by omega, hv⟩
            · exact Or.inr ⟨r, by omega, hv⟩
            · exact Or.inr ⟨rs, by show k < k + 1; omega, hv⟩
            · exact Or.inl ⟨r1, le_rfl, hv⟩
        rw [heq]
        have hmeet1 : ∃ w ∈ pref k (by omega), w ∈ (Ps rs (chainP t rs)).walk.support.toFinset := by
          refine ⟨(Ps rs (chainP t rs)).start, ?_,
            List.mem_toFinset.mpr (Ps rs (chainP t rs)).walk.start_mem_support⟩
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r0,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩)
          rw [← hfS_eq rs (chainP t rs), hchain_start t rs]
          exact Finset.mem_union_left _ (pathSeg_mem_of_bounds (gr.hlast_lt _ (colB r0))
            (by
              have hle : colA r0 ≤ colB r0 := by show k * stride ≤ k * stride + (2 * g - 2); omega
              rcases eq_or_lt_of_le hle with h' | h'
              · rw [h']; exact gr.hfl _ _
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _)
                  (Nat.lt_of_lt_of_le (gr.horder _ h') (gr.hfl _ _))))
            le_rfl)
        have hstep1 := isConnectedSet_of_finset_union (ih (by omega))
          (isConnectedSet_walk_support (Ps rs (chainP t rs)).walk) hmeet1
        have hmeet2 : ∃ w ∈ pref k (by omega) ∪ (Ps rs (chainP t rs)).walk.support.toFinset,
            w ∈ U r1 (chainIdx t r1) := by
          refine ⟨(Ps rs (chainP t rs)).finish,
            Finset.mem_union_right _ (List.mem_toFinset.mpr (Ps rs (chainP t rs)).walk.end_mem_support), ?_⟩
          rw [← hfE_eq rs (chainP t rs), hchain_end t rs]
          exact Finset.mem_union_left _ (pathSeg_mem_of_bounds
            (Nat.lt_of_le_of_lt (gr.hfl _ _) (gr.hlast_lt _ (colA r1)))
            le_rfl
            (by
              have hle : colA r1 ≤ colB r1 := by show (k + 1) * stride ≤ (k + 1) * stride + (2 * g - 2); omega
              rcases eq_or_lt_of_le hle with h' | h'
              · rw [h']; exact gr.hfl _ _
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _)
                  (Nat.lt_of_lt_of_le (gr.horder _ h') (gr.hfl _ _)))))
        exact isConnectedSet_of_finset_union hstep1 (hU_conn r1 (chainIdx t r1)) hmeet2
    have hR_eq : R t = pref (h - 1) (by omega) := by
      ext v
      simp only [R, pref, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨r, hv⟩ | ⟨r, hv⟩)
        · exact Or.inl ⟨r, by omega, hv⟩
        · exact Or.inr ⟨r, r.2, hv⟩
      · rintro (⟨r, _, hv⟩ | ⟨r, _, hv⟩)
        · exact Or.inl ⟨r, hv⟩
        · exact Or.inr ⟨r, hv⟩
    rw [hR_eq]
    exact hpref_conn (h - 1) (by omega)
  -- Now verify pairwise disjointness of the `2 * h` branch sets `(C 0, ..., C (h-1), R 0, ..., R (h-1))`!
  have hC_disj : ∀ r₁ r₂ : Fin h, r₁ ≠ r₂ → Disjoint (C r₁) (C r₂) := by
    intro r₁ r₂ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨i₁, _, hvi1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨i₂, _, hvi2⟩ := Finset.mem_biUnion.mp hv2
    exact Finset.disjoint_left.mp (hU_disj r₁ r₂ i₁ i₂ (Or.inl hne)) hvi1 hvi2
  have hCR_disj : ∀ r t : Fin h, Disjoint (C r) (R t) := by
    intro r t
    refine Finset.disjoint_left.mpr fun v hvC hvR => ?_
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvC
    have hi_notL : i ∉ L r := (Finset.mem_sdiff.mp hi).2
    rcases Finset.mem_union.mp hvR with hvU | hvP
    · obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hvU
      by_cases hrs : r = s
      · subst hrs
        have hine : i ≠ chainIdx t r := fun h => hi_notL (h ▸ hchainIdx_mem t r)
        exact Finset.disjoint_left.mp (hU_disj r r i (chainIdx t r) (Or.inr hine)) hvi hvs
      · exact Finset.disjoint_left.mp (hU_disj r s i (chainIdx t s) (Or.inl hrs)) hvi hvs
    · obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hvP
      rcases hsp_vs_U s r i v (hPs_V s (chainP t s) v (List.mem_toFinset.mp hvs)) hvi with
        ⟨_, hiL, _⟩ | ⟨_, hiL, _⟩
      · exact hi_notL hiL
      · exact hi_notL hiL
  have hR_disj : ∀ t₁ t₂ : Fin h, t₁ ≠ t₂ → Disjoint (R t₁) (R t₂) := by
    intro t₁ t₂ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases Finset.mem_union.mp hv1 with hv1U | hv1P <;>
      rcases Finset.mem_union.mp hv2 with hv2U | hv2P
    · obtain ⟨r₁, _, hvr1⟩ := Finset.mem_biUnion.mp hv1U
      obtain ⟨r₂, _, hvr2⟩ := Finset.mem_biUnion.mp hv2U
      by_cases hr : r₁ = r₂
      · subst hr
        have hine : chainIdx t₁ r₁ ≠ chainIdx t₂ r₁ := fun h => hne (hchainIdx_inj r₁ h)
        exact Finset.disjoint_left.mp (hU_disj r₁ r₁ _ _ (Or.inr hine)) hvr1 hvr2
      · exact Finset.disjoint_left.mp (hU_disj r₁ r₂ _ _ (Or.inl hr)) hvr1 hvr2
    · obtain ⟨r₁, _, hvr1⟩ := Finset.mem_biUnion.mp hv1U
      obtain ⟨r₂, _, hvr2⟩ := Finset.mem_biUnion.mp hv2P
      rcases hsp_vs_U r₂ r₁ (chainIdx t₁ r₁) v
        (hPs_V r₂ (chainP t₂ r₂) v (List.mem_toFinset.mp hvr2)) hvr1 with
        ⟨hr_eq, _, hv_eq⟩ | ⟨hr_eq, _, hv_eq⟩
      · have hr1_eq : r₁ = ⟨r₂.1, by omega⟩ := Fin.ext hr_eq
        rw [hr1_eq] at hv_eq
        have hstart : (Ps r₂ (chainP t₁ r₂)).start = v := by
          rw [← hfS_eq r₂ (chainP t₁ r₂), hchain_start t₁ r₂, hv_eq]
        exact hPs_disj r₂ (chainP t₁ r₂) (chainP t₂ r₂) (fun h => hne (hchainP_inj r₂ h))
          v (hstart ▸ (Ps r₂ (chainP t₁ r₂)).walk.start_mem_support) (List.mem_toFinset.mp hvr2)
      · have hr1_eq : r₁ = ⟨r₂.1 + 1, by omega⟩ := Fin.ext hr_eq
        rw [hr1_eq] at hv_eq
        have hend : (Ps r₂ (chainP t₁ r₂)).finish = v := by
          rw [← hfE_eq r₂ (chainP t₁ r₂), hchain_end t₁ r₂, hv_eq]
        exact hPs_disj r₂ (chainP t₁ r₂) (chainP t₂ r₂) (fun h => hne (hchainP_inj r₂ h))
          v (hend ▸ (Ps r₂ (chainP t₁ r₂)).walk.end_mem_support) (List.mem_toFinset.mp hvr2)
    · obtain ⟨r₁, _, hvr1⟩ := Finset.mem_biUnion.mp hv1P
      obtain ⟨r₂, _, hvr2⟩ := Finset.mem_biUnion.mp hv2U
      rcases hsp_vs_U r₁ r₂ (chainIdx t₂ r₂) v
        (hPs_V r₁ (chainP t₁ r₁) v (List.mem_toFinset.mp hvr1)) hvr2 with
        ⟨hr_eq, _, hv_eq⟩ | ⟨hr_eq, _, hv_eq⟩
      · have hr2_eq : r₂ = ⟨r₁.1, by omega⟩ := Fin.ext hr_eq
        rw [hr2_eq] at hv_eq
        have hstart : (Ps r₁ (chainP t₂ r₁)).start = v := by
          rw [← hfS_eq r₁ (chainP t₂ r₁), hchain_start t₂ r₁, hv_eq]
        exact hPs_disj r₁ (chainP t₁ r₁) (chainP t₂ r₁) (fun h => hne (hchainP_inj r₁ h))
          v (List.mem_toFinset.mp hvr1) (hstart ▸ (Ps r₁ (chainP t₂ r₁)).walk.start_mem_support)
      · have hr2_eq : r₂ = ⟨r₁.1 + 1, by omega⟩ := Fin.ext hr_eq
        rw [hr2_eq] at hv_eq
        have hend : (Ps r₁ (chainP t₂ r₁)).finish = v := by
          rw [← hfE_eq r₁ (chainP t₂ r₁), hchain_end t₂ r₁, hv_eq]
        exact hPs_disj r₁ (chainP t₁ r₁) (chainP t₂ r₁) (fun h => hne (hchainP_inj r₁ h))
          v (List.mem_toFinset.mp hvr1) (hend ▸ (Ps r₁ (chainP t₂ r₁)).walk.end_mem_support)
    · obtain ⟨r₁, _, hvr1⟩ := Finset.mem_biUnion.mp hv1P
      obtain ⟨r₂, _, hvr2⟩ := Finset.mem_biUnion.mp hv2P
      by_cases hr : r₁ = r₂
      · subst hr
        exact hPs_disj r₁ (chainP t₁ r₁) (chainP t₂ r₁) (fun h => hne (hchainP_inj r₁ h))
          v (List.mem_toFinset.mp hvr1) (List.mem_toFinset.mp hvr2)
      · exact Finset.disjoint_left.mp (hsp_disj r₁ r₂ hr)
          (hPs_V r₁ (chainP t₁ r₁) v (List.mem_toFinset.mp hvr1))
          (hPs_V r₂ (chainP t₂ r₂) v (List.mem_toFinset.mp hvr2))
  refine ⟨C, R, L,
    fun r v hv => let ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv; hU_lt r i v hvi,
    hR_lt, hC_conn, hR_conn, hC_disj, hCR_disj, hR_disj, ?_, hL_card, ?_⟩
  · intro r t
    obtain ⟨a, ha, b, hb, hab⟩ := hC_touch r (chainIdx t r) (hchainIdx_mem t r)
    exact ⟨a, ha, b, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hb⟩), hab⟩
  · intro r i hi
    have hfl_ab : gr.first i (colA r) ≤ gr.last i (colB r) := by
      have hle : colA r ≤ colB r := by show r.1 * stride ≤ r.1 * stride + (2 * g - 2); omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; exact gr.hfl i (colB r)
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl i (colA r))
          (Nat.lt_of_lt_of_le (gr.horder i hlt) (gr.hfl i (colB r))))
    refine ⟨(gr.P i)[gr.last i (colB r)]'(gr.hlast_lt i (colB r)), ?_, List.getElem_mem _⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_union_left _ (pathSeg_mem_of_bounds (gr.hlast_lt i (colB r)) hfl_ab le_rfl)⟩

/-! ## Section 2.1: Main Grill Lemma -/

/-- Helper: if a connected graph `T ≤ H` on `Fin m` contains a `(2g - 1)`-vertex path `c` whose
interior vertices have all their `H`-neighbors in `{c (k - 1), c (k + 1)}`, then `T` misses at most
one of the `2g - 2` edges `c k - c (k + 1)`, so either the first `g` vertices or the last `g`
vertices form a path in `T`. -/
private lemma connected_sub_has_half_path {m g : ℕ} (hg : 2 ≤ g)
    {H T : SimpleGraph (Fin m)} (hTH : T ≤ H) (hT : T.Connected)
    {c : Fin (2 * g - 1) → Fin m} (hc_inj : Function.Injective c)
    (hc_deg2 : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < 2 * g - 1) (t : Fin m),
      H.Adj (c ⟨k, by omega⟩) t →
      t = c ⟨k - 1, by omega⟩ ∨ t = c ⟨k + 1, hk2⟩) :
    (∀ (k : ℕ) (hk : k + 1 < g), T.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩)) ∨
    (∀ (k : ℕ) (hk : k + 1 < g), T.Adj (c ⟨g - 1 + k, by omega⟩) (c ⟨g - 1 + k + 1, by omega⟩)) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨k₁, hk₁, hno1⟩, ⟨k₂, hk₂, hno2⟩⟩
  let a := k₁
  let b := g - 1 + k₂
  have ha_eq : a = k₁ := rfl
  have hb_eq : b = g - 1 + k₂ := rfl
  have hab : a < b := by omega
  have hb_lt : b + 1 < 2 * g - 1 := by omega
  -- Define `U := {c k | a + 1 ≤ k ≤ b}`: nonempty (`c b ∈ U`), does not contain `c a`, and has no
  -- `T`-edges leaving `U`, contradicting connectivity of `T`!
  let U : Set (Fin m) := {v | ∃ (k : ℕ) (hk : k < 2 * g - 1), a + 1 ≤ k ∧ k ≤ b ∧ v = c ⟨k, hk⟩}
  have hclosed : ∀ {x y : Fin m}, x ∈ U → T.Adj x y → y ∈ U := by
    rintro x y ⟨k, hk, hk1, hk2, rfl⟩ hxy
    have hk_pos : 0 < k := by omega
    have hk_hi : k + 1 < 2 * g - 1 := by omega
    rcases hc_deg2 k hk_pos hk_hi y (hTH hxy) with rfl | rfl
    · by_cases hka : k = a + 1
      · exfalso
        have : c ⟨k - 1, by omega⟩ = c ⟨a, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
        have h' : c ⟨k, hk⟩ = c ⟨a + 1, by omega⟩ := by congr 1; exact Fin.ext hka
        rw [this, h'] at hxy
        exact hno1 hxy.symm
      · exact ⟨k - 1, by omega, by omega, by omega, rfl⟩
    · by_cases hkb : k = b
      · exfalso
        have h' : c ⟨k, hk⟩ = c ⟨b, by omega⟩ := by congr 1; exact Fin.ext hkb
        have h'' : c ⟨k + 1, hk_hi⟩ = c ⟨b + 1, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
        rw [h', h''] at hxy
        exact hno2 hxy
      · exact ⟨k + 1, hk_hi, by omega, by omega, rfl⟩
  have hwalk_U : ∀ {x y : Fin m} (w : T.Walk x y), x ∈ U → y ∈ U := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons x z y hxz _ ih => intro hx; exact ih (hclosed hx hxz)
  obtain ⟨w⟩ := hT (c ⟨b, by omega⟩) (c ⟨a, by omega⟩)
  have hca_U : c ⟨a, by omega⟩ ∈ U := hwalk_U w ⟨b, by omega, by omega, le_rfl, rfl⟩
  rcases hca_U with ⟨k, hk, hk1, _, heq⟩
  have := congrArg Fin.val (hc_inj heq)
  dsimp at this; omega

/-- Explicit anchored version of `ls15_2_1_interval` for `g ≥ 2`: produces either a `grid g g`
minor model whose every row meets `g` distinct paths of `gr`, or explicit `K_{h, h}` branch sets
`(C, R)` with leaf-exclusion sets `L r` (`|L r| = h`) such that `C r` meets `gr.P i` for all
`i ∉ L r`. -/
private theorem ls15_2_1_interval_explicit {G : Graph} {m n g h : ℕ} (gr : G.IntervalGrill m n)
    (hg2 : 2 ≤ g) (hh : 3 ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 ≤ m)
    (hn : h * (2 * g + h - 2) ≤ n) :
    (∃ (M : MinorModel) (p : Fin g → Fin m),
      Function.Injective p ∧ MinorModel.IsModel (grid g g) G M ∧
      ∀ (r t : Fin g), ∃ (c : Fin g) (v : ℕ),
        v ∈ M.branchSet (gridVertex g r.1 c.1) ∧ v ∈ gr.P (p t)) ∨
    (∃ (C R : Fin h → Finset ℕ) (L : Fin h → Finset (Fin m)),
      (∀ r v, v ∈ C r → v < G.n) ∧ (∀ t v, v ∈ R t → v < G.n) ∧
      (∀ r, G.IsConnectedSet (C r : Set ℕ)) ∧ (∀ t, G.IsConnectedSet (R t : Set ℕ)) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (C r₁) (C r₂)) ∧
      (∀ r t, Disjoint (C r) (R t)) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (R t₁) (R t₂)) ∧
      (∀ r t, ∃ a ∈ C r, ∃ b ∈ R t, G.adj.Adj a b) ∧
      (∀ r, (L r).card = h) ∧
      (∀ r i, i ∉ L r → ∃ v ∈ C r, v ∈ gr.P i)) := by
  classical
  have hg : 1 ≤ g := by omega
  have hm_ge3 : 3 ≤ m := by
    have : 1 ≤ (2 * g + 1) * (2 * h - 5) := Nat.mul_pos (by omega) (by omega)
    omega
  -- Now `2 ≤ g`. Build augmented columns `Taug j` and Voronoi partitions `B j : Fin m → Finset ℕ`.
  let Taug : Fin n → Finset ℕ := fun j =>
    gr.T j ∪ Finset.univ.biUnion fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j)
  have hTaug_conn : ∀ j : Fin n, G.IsConnectedSet (Taug j : Set ℕ) := by
    intro j
    suffices hadd : ∀ (F : Finset (Fin m)),
        G.IsConnectedSet ((gr.T j ∪ F.biUnion fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j) :
          Finset ℕ) : Set ℕ) from hadd Finset.univ
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using gr.hT_conn j
    | @insert i F _ ih =>
      have heq : gr.T j ∪ (insert i F).biUnion (fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j)) =
          (gr.T j ∪ F.biUnion (fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j))) ∪
            pathSeg (gr.P i) (gr.first i j) (gr.last i j) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
        constructor
        · rintro (h | ⟨i', rfl | hi', h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨i', hi', h⟩)
        · rintro ((h | ⟨i', hi', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨i', Or.inr hi', h⟩
          · exact Or.inr ⟨i, Or.inl rfl, h⟩
      rw [heq]
      exact isConnectedSet_of_finset_union ih
        (pathSeg_connected (gr.hP i) (gr.hfl i j) (gr.hlast_lt i j))
        ⟨(gr.P i)[gr.first i j]'(Nat.lt_of_le_of_lt (gr.hfl i j) (gr.hlast_lt i j)),
          Finset.mem_union_left _ (gr.hfirst_mem i j),
          pathSeg_mem_of_bounds _ le_rfl (gr.hfl i j)⟩
  have hpart : ∀ j : Fin n, ∃ B : Fin m → Finset ℕ,
      (∀ i, G.IsConnectedSet (B i : Set ℕ)) ∧
      (∀ i, pathSeg (gr.P i) (gr.first i j) (gr.last i j) ⊆ B i) ∧
      (∀ i, B i ⊆ Taug j) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂)) ∧
      (∀ x ∈ Taug j, ∃ i, x ∈ B i) := by
    intro j
    exact exists_connected_partition (by omega) (hTaug_conn j)
      (fun i => pathSeg (gr.P i) (gr.first i j) (gr.last i j))
      (fun i => pathSeg_connected (gr.hP i) (gr.hfl i j) (gr.hlast_lt i j))
      (fun i => (Finset.subset_biUnion_of_mem
        (fun i' => pathSeg (gr.P i') (gr.first i' j) (gr.last i' j)) (Finset.mem_univ i)).trans
        Finset.subset_union_right)
      (fun i₁ i₂ hne => Finset.disjoint_left.mpr fun v hv1 hv2 =>
        gr.hP_disj i₁ i₂ hne v (pathSeg_subset_mem hv1) (pathSeg_subset_mem hv2))
  choose B hB_conn hB_seed hB_sub hB_disj hB_cov using hpart
  have hB_ne : ∀ j i, (B j i).Nonempty := fun j i =>
    ⟨_, hB_seed j i (pathSeg_mem_of_bounds (gr.hlast_lt i j) (gr.hfl i j) le_rfl)⟩
  have hQ_conn : ∀ j : Fin n, (quotientGraph G (B j)).Connected := fun j =>
    quotientGraph_connected (by omega) (hTaug_conn j) (hB_ne j) (hB_sub j) (hB_disj j) (hB_cov j)
  -- For each block `r : Fin h`, form the union graph `Hblk r` of the `2g - 1` columns in block `r`.
  let stride : ℕ := 2 * g + h - 1
  have hstride_tot : (h - 1) * stride + (2 * g - 1) = h * (2 * g + h - 2) := by
    have hmul : (h - 1) * (2 * g + h - 1) = (h - 1) * (2 * g + h - 2) + (h - 1) := by
      calc (h - 1) * (2 * g + h - 1)
          = (h - 1) * ((2 * g + h - 2) + 1) := by congr 1; omega
        _ = (h - 1) * (2 * g + h - 2) + (h - 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hmul2 : h * (2 * g + h - 2) = (h - 1) * (2 * g + h - 2) + (2 * g + h - 2) := by
      calc h * (2 * g + h - 2)
          = ((h - 1) + 1) * (2 * g + h - 2) := by congr 1; omega
        _ = (h - 1) * (2 * g + h - 2) + (2 * g + h - 2) := by rw [Nat.add_mul, Nat.one_mul]
    change (h - 1) * (2 * g + h - 1) + (2 * g - 1) = h * (2 * g + h - 2); omega
  have hcol_lt : ∀ (r : Fin h) (t : Fin (2 * g - 1)), r.1 * stride + t.1 < n := fun r t => by
    have h1 : r.1 * stride ≤ (h - 1) * stride := Nat.mul_le_mul_right _ (by omega)
    have := t.2; omega
  let blockCol : Fin h → Fin (2 * g - 1) → Fin n := fun r t => ⟨r.1 * stride + t.1, hcol_lt r t⟩
  let Hblk : Fin h → SimpleGraph (Fin m) := fun r =>
    { Adj := fun i₁ i₂ => ∃ t : Fin (2 * g - 1), (quotientGraph G (B (blockCol r t))).Adj i₁ i₂
      symm := ⟨fun _ _ ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
      loopless := ⟨fun _ ⟨_, ht⟩ => ht.1 rfl⟩ }
  have hQ_le_Hblk : ∀ (r : Fin h) (t : Fin (2 * g - 1)),
      quotientGraph G (B (blockCol r t)) ≤ Hblk r := fun r t _ _ h => ⟨t, h⟩
  have hHblk_conn : ∀ r : Fin h, (Hblk r).Connected := fun r =>
    (hQ_conn (blockCol r ⟨0, by omega⟩)).mono (hQ_le_Hblk r ⟨0, by omega⟩)
  -- Apply `ls15_2_3` to every block `r : Fin h`.
  have h23 : ∀ r : Fin h,
      (∃ S : SimpleGraph (Fin m), S ≤ Hblk r ∧ S.IsTree ∧ h ≤ (GraphMinor.RST94.leaves S).ncard) ∨
      (∃ c : Fin (2 * g - 1) → Fin m, Function.Injective c ∧
        (∀ (k : ℕ) (hk : k + 1 < 2 * g - 1),
          (Hblk r).Adj (c ⟨k, by omega⟩) (c ⟨k + 1, hk⟩)) ∧
        (∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < 2 * g - 1) (t : Fin m),
          (Hblk r).Adj (c ⟨k, by omega⟩) t →
          t = c ⟨k - 1, by omega⟩ ∨ t = c ⟨k + 1, hk2⟩)) :=
    fun r => ls15_2_3 hg hh hm (Hblk r) (hHblk_conn r)
  by_cases hall : ∀ r : Fin h,
      ∃ S : SimpleGraph (Fin m), S ≤ Hblk r ∧ S.IsTree ∧ h ≤ (GraphMinor.RST94.leaves S).ncard
  · -- Case 2: every block has a spanning tree with ≥ `h` leaves → `K_{h, h}` minor via
    -- `ls15_2_4_explicit`.
    right
    choose S hSH hStree hSleaves using hall
    refine ls15_2_4_explicit gr hg2 hh hm_ge3 hn B hB_conn hB_seed hB_sub hB_disj S hStree ?_ hSleaves
    intro r i₁ i₂ hadj
    obtain ⟨t, _, x, hx, y, hy, hxy⟩ := hSH r hadj
    exact ⟨blockCol r t, by show r.1 * stride ≤ r.1 * stride + t.1; omega,
      by show r.1 * stride + t.1 ≤ r.1 * stride + (2 * g - 2); have := t.2; omega,
      x, hx, y, hy, hxy⟩
  · -- Case 1: some block `r₀` has a `(2g - 1)`-vertex path `c` with degree-2 interior in `Hblk r₀`!
    left
    push Not at hall
    obtain ⟨r₀, hr₀_no⟩ := hall
    rcases h23 r₀ with htree | ⟨c, hc_inj, _, hc_deg2⟩
    · rcases htree with ⟨S, hSH, hStree, hSl⟩
      have := hr₀_no S hSH hStree; omega
    -- For each of the `2g - 1` columns `t : Fin (2g - 1)` of block `r₀`, either the left `g`-path
    -- or the right `g`-path lies in `quotientGraph G (B (blockCol r₀ t))`.
    let leftCols : Finset (Fin (2 * g - 1)) := Finset.univ.filter fun t =>
      ∀ (k : ℕ) (hk : k + 1 < g),
        (quotientGraph G (B (blockCol r₀ t))).Adj (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩)
    let rightCols : Finset (Fin (2 * g - 1)) := Finset.univ.filter fun t =>
      ∀ (k : ℕ) (hk : k + 1 < g),
        (quotientGraph G (B (blockCol r₀ t))).Adj (c ⟨g - 1 + k, by omega⟩) (c ⟨g - 1 + k + 1, by omega⟩)
    have hcov_cols : Finset.univ ⊆ leftCols ∪ rightCols := fun t _ => by
      rcases connected_sub_has_half_path hg2 (hQ_le_Hblk r₀ t) (hQ_conn (blockCol r₀ t))
        hc_inj hc_deg2 with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
    have hsum_cols : 2 * g - 1 ≤ leftCols.card + rightCols.card := by
      have h1 := Finset.card_le_card hcov_cols
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans (Finset.card_union_le _ _)
    -- By pigeonhole, one of `leftCols` or `rightCols` has cardinality ≥ `g`!
    have hex_grid_data : ∃ (d : Fin g → Fin m) (cols : Fin g → Fin n),
        Function.Injective d ∧ StrictMono cols ∧
        ∀ (w : Fin g) (u : ℕ) (hu : u + 1 < g),
          (quotientGraph G (B (cols w))).Adj (d ⟨u, by omega⟩) (d ⟨u + 1, hu⟩) := by
      by_cases hL : g ≤ leftCols.card
      · obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hL
        let e : Fin g ≃o F := F.orderIsoOfFin hFcard
        refine ⟨fun u => c ⟨u.1, by omega⟩, fun w => blockCol r₀ (e w).1, ?_, ?_, ?_⟩
        · intro u₁ u₂ heq; exact Fin.ext (by have := congrArg Fin.val (hc_inj heq); dsimp at this; omega)
        · intro w₁ w₂ hlt
          show r₀.1 * stride + (e w₁).1.1 < r₀.1 * stride + (e w₂).1.1
          have : (e w₁).1 < (e w₂).1 := e.strictMono hlt
          have : (e w₁).1.1 < (e w₂).1.1 := this
          omega
        · intro w u hu
          exact (Finset.mem_filter.mp (hFsub (e w).2)).2 u hu
      · have hR : g ≤ rightCols.card := by omega
        obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hR
        let e : Fin g ≃o F := F.orderIsoOfFin hFcard
        refine ⟨fun u => c ⟨g - 1 + u.1, by omega⟩, fun w => blockCol r₀ (e w).1, ?_, ?_, ?_⟩
        · intro u₁ u₂ heq; exact Fin.ext (by have := congrArg Fin.val (hc_inj heq); dsimp at this; omega)
        · intro w₁ w₂ hlt
          show r₀.1 * stride + (e w₁).1.1 < r₀.1 * stride + (e w₂).1.1
          have : (e w₁).1 < (e w₂).1 := e.strictMono hlt
          have : (e w₁).1.1 < (e w₂).1.1 := this
          omega
        · intro w u hu
          exact (Finset.mem_filter.mp (hFsub (e w).2)).2 u hu
    obtain ⟨d, cols, hd_inj, hcols_mono, hcols_adj⟩ := hex_grid_data
    -- Build the `g × g` grid minor model!
    -- Branch set `M u w` = `B (cols w) (d u)` union the horizontal segment of `P (d u)` from
    -- `last (d u) (cols w)` to `first (d u) (cols (w + 1)) - 1` (for `w + 1 < g`).
    let segEnd : Fin g → Fin g → ℕ := fun u w =>
      if hw : w.1 + 1 < g then gr.first (d u) (cols ⟨w.1 + 1, hw⟩) - 1
      else gr.last (d u) (cols w)
    have hseg_ge : ∀ u w, gr.last (d u) (cols w) ≤ segEnd u w := by
      intro u w
      dsimp [segEnd]
      split_ifs with hw
      · have hlt := gr.horder (d u) (hcols_mono (show w < ⟨w.1 + 1, hw⟩ from Nat.lt_succ_self w.1))
        omega
      · exact le_rfl
    have hseg_lt : ∀ u w, segEnd u w < (gr.P (d u)).length := by
      intro u w
      dsimp [segEnd]
      split_ifs with hw
      · have := Nat.lt_of_le_of_lt (gr.hfl (d u) (cols ⟨w.1 + 1, hw⟩))
          (gr.hlast_lt (d u) (cols ⟨w.1 + 1, hw⟩))
        omega
      · exact gr.hlast_lt (d u) (cols w)
    let M : Fin g → Fin g → Finset ℕ := fun u w =>
      B (cols w) (d u) ∪ pathSeg (gr.P (d u)) (gr.last (d u) (cols w)) (segEnd u w)
    have hTaug_disj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (Taug j₁) (Taug j₂) := by
      intro j₁ j₂ hne
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      rcases Finset.mem_union.mp hv1 with hv1T | hv1P <;>
        rcases Finset.mem_union.mp hv2 with hv2T | hv2P
      · exact Finset.disjoint_left.mp (gr.hT_disj j₁ j₂ hne) hv1T hv2T
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv2P
        rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, h2, rfl⟩
        have hr := gr.hmem_range i j₁ k hk hv1T
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := gr.horder i hlt; omega
        · have := gr.horder i hgt; omega
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv1P
        rcases mem_pathSeg_iff.mp hvi with ⟨k, hk, h1, h2, rfl⟩
        have hr := gr.hmem_range i j₂ k hk hv2T
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := gr.horder i hlt; omega
        · have := gr.horder i hgt; omega
      · obtain ⟨i₁, _, hv1'⟩ := Finset.mem_biUnion.mp hv1P
        obtain ⟨i₂, _, hv2'⟩ := Finset.mem_biUnion.mp hv2P
        by_cases hi : i₁ = i₂
        · subst hi
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hlt)) hv1' hv2'
          · exact Finset.disjoint_left.mp
              (pathSeg_disjoint_of_lt (gr.hP i₁).2.1 (gr.horder i₁ hgt)) hv2' hv1'
        · exact gr.hP_disj i₁ i₂ hi v (pathSeg_subset_mem hv1') (pathSeg_subset_mem hv2')
    have hM_lt : ∀ u w v, v ∈ M u w → v < G.n := by
      intro u w v hv
      rcases Finset.mem_union.mp hv with hvB | hvP
      · rcases Finset.mem_union.mp (hB_sub (cols w) (d u) hvB) with hvT | hvP'
        · exact gr.hT_lt _ v hvT
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP'
          exact (gr.hP i).2.2.1 v (pathSeg_subset_mem hvi)
      · exact (gr.hP (d u)).2.2.1 v (pathSeg_subset_mem hvP)
    have hM_conn : ∀ u w, G.IsConnectedSet (M u w : Set ℕ) := fun u w =>
      isConnectedSet_of_finset_union (hB_conn (cols w) (d u))
        (pathSeg_connected (gr.hP (d u)) (hseg_ge u w) (hseg_lt u w))
        ⟨(gr.P (d u))[gr.last (d u) (cols w)]'(gr.hlast_lt (d u) (cols w)),
          hB_seed (cols w) (d u) (pathSeg_mem_of_bounds _ (gr.hfl _ _) le_rfl),
          pathSeg_mem_of_bounds _ le_rfl (hseg_ge u w)⟩
    -- Key helper: `pathSeg (P (d u)) (last (d u) (cols w)) (segEnd u w)` is disjoint from
    -- `B (cols w') (d u')` whenever `(u, w) ≠ (u', w')`!
    have hseg_disj_B : ∀ u w u' w' : Fin g, (u ≠ u' ∨ w ≠ w') →
        Disjoint (pathSeg (gr.P (d u)) (gr.last (d u) (cols w)) (segEnd u w)) (B (cols w') (d u')) := by
      intro u w u' w' hne
      refine Finset.disjoint_left.mpr fun v hvP hvB => ?_
      rcases mem_pathSeg_iff.mp hvP with ⟨k, hk, h1, h2, rfl⟩
      rcases Finset.mem_union.mp (hB_sub (cols w') (d u') hvB) with hvT | hvP'
      · have hr := gr.hmem_range (d u) (cols w') k hk hvT
        -- Thus `k ∈ [first (d u) (cols w'), last (d u) (cols w')]` AND `k ∈ [last (d u) (cols w), segEnd u w]`.
        -- This forces `w = w'`!
        have hw_eq : w = w' := by
          by_cases hlt : w' < w
          · have := gr.horder (d u) (hcols_mono hlt); have := gr.hfl (d u) (cols w); omega
          · by_cases hgt : w < w'
            · have hw_next : w.1 + 1 < g := by omega
              have hle_next : cols ⟨w.1 + 1, hw_next⟩ ≤ cols w' :=
                hcols_mono.monotone (show (⟨w.1 + 1, hw_next⟩ : Fin g) ≤ w' by show w.1 + 1 ≤ w'.1; omega)
              have hfirst_le : gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) ≤ gr.first (d u) (cols w') := by
                rcases eq_or_lt_of_le hle_next with heq | hlt'
                · rw [heq]
                · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _) (gr.horder (d u) hlt'))
              have hseg_def : segEnd u w = gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) - 1 := by simp [segEnd, hw_next]
              have hpos : 0 < gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) :=
                Nat.lt_of_le_of_lt (Nat.zero_le _) (gr.horder (d u) (hcols_mono (show w < ⟨w.1 + 1, hw_next⟩ from Nat.lt_succ_self w.1)))
              omega
            · exact le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        subst hw_eq
        have hu_ne : u ≠ u' := hne.resolve_right (fun h => h rfl)
        have hv_in : (gr.P (d u))[k]'hk ∈ B (cols w) (d u) :=
          hB_seed (cols w) (d u) (pathSeg_mem_of_bounds hk hr.1 hr.2)
        exact Finset.disjoint_left.mp (hB_disj (cols w) (d u) (d u') (fun h => hu_ne (hd_inj h))) hv_in hvB
      · obtain ⟨i', _, hvi'⟩ := Finset.mem_biUnion.mp hvP'
        have hi_eq : d u = i' := by
          by_contra hne'
          exact gr.hP_disj (d u) i' hne' _ (List.getElem_mem hk) (pathSeg_subset_mem hvi')
        subst hi_eq
        rcases mem_pathSeg_iff.mp hvi' with ⟨k', hk', h1', h2', heq⟩
        have hkeq : k = k' := (List.Nodup.getElem_inj_iff (gr.hP (d u)).2.1).mp heq.symm
        subst hkeq
        have hw_eq : w = w' := by
          by_cases hlt : w' < w
          · have := gr.horder (d u) (hcols_mono hlt); have := gr.hfl (d u) (cols w); omega
          · by_cases hgt : w < w'
            · have hw_next : w.1 + 1 < g := by omega
              have hle_next : cols ⟨w.1 + 1, hw_next⟩ ≤ cols w' :=
                hcols_mono.monotone (show (⟨w.1 + 1, hw_next⟩ : Fin g) ≤ w' by show w.1 + 1 ≤ w'.1; omega)
              have hfirst_le : gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) ≤ gr.first (d u) (cols w') := by
                rcases eq_or_lt_of_le hle_next with heq | hlt'
                · rw [heq]
                · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _) (gr.horder (d u) hlt'))
              have hseg_def : segEnd u w = gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) - 1 := by simp [segEnd, hw_next]
              have hpos : 0 < gr.first (d u) (cols ⟨w.1 + 1, hw_next⟩) :=
                Nat.lt_of_le_of_lt (Nat.zero_le _) (gr.horder (d u) (hcols_mono (show w < ⟨w.1 + 1, hw_next⟩ from Nat.lt_succ_self w.1)))
              omega
            · exact le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        subst hw_eq
        have hu_ne : u ≠ u' := hne.resolve_right (fun h => h rfl)
        exact Finset.disjoint_left.mp (hB_disj (cols w) (d u) (d u') (fun h => hu_ne (hd_inj h)))
          (hB_seed (cols w) (d u) hvi') hvB
    have hM_disj : ∀ u₁ w₁ u₂ w₂ : Fin g, (u₁ ≠ u₂ ∨ w₁ ≠ w₂) → Disjoint (M u₁ w₁) (M u₂ w₂) := by
      intro u₁ w₁ u₂ w₂ hne
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
        Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · by_cases hw : w₁ = w₂
        · subst hw
          have hu : u₁ ≠ u₂ := hne.resolve_right (fun h => h rfl)
          exact hB_disj (cols w₁) (d u₁) (d u₂) (fun h => hu (hd_inj h))
        · exact (hTaug_disj (cols w₁) (cols w₂) (fun h => hw (hcols_mono.injective h))).mono
            (hB_sub _ _) (hB_sub _ _)
      · exact (hseg_disj_B u₂ w₂ u₁ w₁ (hne.imp Ne.symm Ne.symm)).symm
      · exact hseg_disj_B u₁ w₁ u₂ w₂ hne
      · by_cases hu : u₁ = u₂
        · subst hu
          have hw : w₁ ≠ w₂ := hne.resolve_left (fun h => h rfl)
          rcases lt_or_gt_of_ne hw with hlt | hgt
          · have hw_next : w₁.1 + 1 < g := by omega
            have hseg_def : segEnd u₁ w₁ = gr.first (d u₁) (cols ⟨w₁.1 + 1, hw_next⟩) - 1 := by simp [segEnd, hw_next]
            have hle_next : cols ⟨w₁.1 + 1, hw_next⟩ ≤ cols w₂ :=
              hcols_mono.monotone (show (⟨w₁.1 + 1, hw_next⟩ : Fin g) ≤ w₂ by show w₁.1 + 1 ≤ w₂.1; omega)
            have hfirst_le : gr.first (d u₁) (cols ⟨w₁.1 + 1, hw_next⟩) ≤ gr.last (d u₁) (cols w₂) := by
              rcases eq_or_lt_of_le hle_next with heq | hlt'
              · rw [heq]; exact gr.hfl _ _
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _)
                  (Nat.lt_of_lt_of_le (gr.horder _ hlt') (gr.hfl _ _)))
            have hpos : 0 < gr.first (d u₁) (cols ⟨w₁.1 + 1, hw_next⟩) :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) (gr.horder (d u₁) (hcols_mono (show w₁ < ⟨w₁.1 + 1, hw_next⟩ from Nat.lt_succ_self w₁.1)))
            exact pathSeg_disjoint_of_lt (gr.hP (d u₁)).2.1 (by omega)
          · have hw_next : w₂.1 + 1 < g := by omega
            have hseg_def : segEnd u₁ w₂ = gr.first (d u₁) (cols ⟨w₂.1 + 1, hw_next⟩) - 1 := by simp [segEnd, hw_next]
            have hle_next : cols ⟨w₂.1 + 1, hw_next⟩ ≤ cols w₁ :=
              hcols_mono.monotone (show (⟨w₂.1 + 1, hw_next⟩ : Fin g) ≤ w₁ by show w₂.1 + 1 ≤ w₁.1; omega)
            have hfirst_le : gr.first (d u₁) (cols ⟨w₂.1 + 1, hw_next⟩) ≤ gr.last (d u₁) (cols w₁) := by
              rcases eq_or_lt_of_le hle_next with heq | hlt'
              · rw [heq]; exact gr.hfl _ _
              · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (gr.hfl _ _)
                  (Nat.lt_of_lt_of_le (gr.horder _ hlt') (gr.hfl _ _)))
            have hpos : 0 < gr.first (d u₁) (cols ⟨w₂.1 + 1, hw_next⟩) :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) (gr.horder (d u₁) (hcols_mono (show w₂ < ⟨w₂.1 + 1, hw_next⟩ from Nat.lt_succ_self w₂.1)))
            exact (pathSeg_disjoint_of_lt (gr.hP (d u₁)).2.1 (by omega)).symm
        · refine Finset.disjoint_left.mpr fun v hv1 hv2 =>
            gr.hP_disj (d u₁) (d u₂) (fun h => hu (hd_inj h)) v
              (pathSeg_subset_mem hv1) (pathSeg_subset_mem hv2)
    -- Transposed grid branch sets: vertex `(r, c)` gets `M c r`, so row `r` meets all `g` paths `gr.P (d c)`!
    have hg_pos : 0 < g := by omega
    let branch : Fin (grid g g).n → Finset ℕ := fun x =>
      M ⟨x.1 % g, Nat.mod_lt x.1 hg_pos⟩
        ⟨x.1 / g, Nat.div_lt_of_lt_mul (by have hx : x.1 < g * g := x.2; linarith)⟩
    have hbranch_grid : ∀ (r c : Fin g),
        branch ⟨gridVertex g r.1 c.1, gridVertex_lt r.2 c.2⟩ = M c r := by
      intro r c
      dsimp [branch, gridVertex]
      have hdiv : (r.1 * g + c.1) / g = r.1 := by
        rw [Nat.mul_comm r.1 g, Nat.mul_add_div hg_pos, Nat.div_eq_of_lt c.2, Nat.add_zero]
      have hmod : (r.1 * g + c.1) % g = c.1 := by
        rw [Nat.mul_comm r.1 g, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      congr 1 <;> exact Fin.ext (by assumption)
    obtain ⟨M_mod, hM_mod, hM_eq⟩ := exists_minorModel_of_finsets_eq (grid_isValid g g) branch
      (fun x v hv => hM_lt _ _ v hv)
      (fun x => hM_conn _ _)
      (fun x y hne => hM_disj _ _ _ _ (by
        by_contra hboth
        push Not at hboth
        have h1 : x.1 % g = y.1 % g := congrArg Fin.val hboth.1
        have h2 : x.1 / g = y.1 / g := congrArg Fin.val hboth.2
        exact hne (Fin.ext (by
          have hx := Nat.div_add_mod x.1 g
          have hy := Nat.div_add_mod y.1 g
          rw [h1, h2] at hx
          omega))))
      (fun j => by
        have he := mem_grid_edges_iff.mp (List.getElem_mem j.2)
        rcases he with ⟨r, hr, c, hc, heq⟩ | ⟨r, hr, c, hc, heq⟩
        · -- Horizontal edge `(r, c) - (r, c + 1)` in transposed grid = `M c r - M (c + 1) r` (quotient adj in `cols r`)!
          have h1 : ((grid g g).edge j).1 < (grid g g).n := by
            change ((grid g g).edges[j.1]'j.2).1 < g * g; rw [heq]; exact gridVertex_lt hr (by omega)
          have h2 : ((grid g g).edge j).2 < (grid g g).n := by
            change ((grid g g).edges[j.1]'j.2).2 < g * g; rw [heq]; exact gridVertex_lt hr hc
          let rf : Fin g := ⟨r, hr⟩
          let cf : Fin g := ⟨c, by omega⟩
          let cf1 : Fin g := ⟨c + 1, hc⟩
          obtain ⟨_, a, ha, b, hb, hab⟩ := hcols_adj rf c hc
          refine ⟨h1, h2, a, ?_, b, ?_, hab⟩
          · have : (⟨((grid g g).edge j).1, h1⟩ : Fin (grid g g).n) =
                ⟨gridVertex g rf.1 cf.1, gridVertex_lt rf.2 cf.2⟩ := Fin.ext (congrArg Prod.fst heq)
            rw [this, hbranch_grid rf cf]
            exact Finset.mem_union_left _ ha
          · have : (⟨((grid g g).edge j).2, h2⟩ : Fin (grid g g).n) =
                ⟨gridVertex g rf.1 cf1.1, gridVertex_lt rf.2 cf1.2⟩ := Fin.ext (congrArg Prod.snd heq)
            rw [this, hbranch_grid rf cf1]
            exact Finset.mem_union_left _ hb
        · -- Vertical edge `(r, c) - (r + 1, c)` in transposed grid = `M c r - M c (r + 1)` (path edge along `gr.P (d c)`)!
          have h1 : ((grid g g).edge j).1 < (grid g g).n := by
            change ((grid g g).edges[j.1]'j.2).1 < g * g; rw [heq]; exact gridVertex_lt (by omega) hc
          have h2 : ((grid g g).edge j).2 < (grid g g).n := by
            change ((grid g g).edges[j.1]'j.2).2 < g * g; rw [heq]; exact gridVertex_lt hr hc
          let cf : Fin g := ⟨c, hc⟩
          let rf : Fin g := ⟨r, by omega⟩
          let rf1 : Fin g := ⟨r + 1, hr⟩
          have hseg_def : segEnd cf rf = gr.first (d cf) (cols rf1) - 1 := by
            simp [segEnd, rf, rf1, hr]
          have hpos : 0 < gr.first (d cf) (cols rf1) :=
            Nat.lt_of_le_of_lt (Nat.zero_le _) (gr.horder (d cf) (hcols_mono (show rf < rf1 from Nat.lt_succ_self r)))
          have hsucc_eq : segEnd cf rf + 1 = gr.first (d cf) (cols rf1) := by omega
          have hsucc_lt : segEnd cf rf + 1 < (gr.P (d cf)).length := by
            rw [hsucc_eq]; exact Nat.lt_of_le_of_lt (gr.hfl _ _) (gr.hlast_lt _ _)
          refine ⟨h1, h2, (gr.P (d cf))[segEnd cf rf]'(hseg_lt cf rf), ?_,
            (gr.P (d cf))[segEnd cf rf + 1]'hsucc_lt, ?_, (gr.hP (d cf)).2.2.2 (segEnd cf rf) hsucc_lt⟩
          · have : (⟨((grid g g).edge j).1, h1⟩ : Fin (grid g g).n) =
                ⟨gridVertex g rf.1 cf.1, gridVertex_lt rf.2 cf.2⟩ := Fin.ext (congrArg Prod.fst heq)
            rw [this, hbranch_grid rf cf]
            exact Finset.mem_union_right _ (pathSeg_mem_of_bounds (hseg_lt cf rf) (hseg_ge cf rf) le_rfl)
          · have : (⟨((grid g g).edge j).2, h2⟩ : Fin (grid g g).n) =
                ⟨gridVertex g rf1.1 cf.1, gridVertex_lt rf1.2 cf.2⟩ := Fin.ext (congrArg Prod.snd heq)
            rw [this, hbranch_grid rf1 cf]
            refine Finset.mem_union_left _ (hB_seed (cols rf1) (d cf) ?_)
            exact mem_pathSeg_iff.mpr ⟨gr.first (d cf) (cols rf1), by rwa [← hsucc_eq], le_rfl,
              gr.hfl _ _, by congr 1; exact hsucc_eq.symm⟩)
    refine ⟨M_mod, d, hd_inj, hM_mod, fun r t => ?_⟩
    refine ⟨t, (gr.P (d t))[gr.last (d t) (cols r)]'(gr.hlast_lt (d t) (cols r)), ?_, List.getElem_mem _⟩
    have hbeq := hM_eq ⟨gridVertex g r.1 t.1, gridVertex_lt r.2 t.2⟩
    rw [hbeq, hbranch_grid r t]
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (hB_seed (cols r) (d t) (pathSeg_mem_of_bounds _ (gr.hfl _ _) le_rfl)))

/-- Main Grill Lemma for `Graph.IntervalGrill`: yields either `grid g g` or `completeBipartite h h`
as a minor of `G`. -/
public theorem ls15_2_1_interval {G : Graph} {m n g h : ℕ} (gr : G.IntervalGrill m n)
    (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 ≤ m)
    (hn : h * (2 * g + h - 2) ≤ n) :
    (grid g g).HasMinor G ∨ (completeBipartite h h).HasMinor G := by
  rcases eq_or_lt_of_le hg with rfl | hg2
  · left
    have h0 : 0 < m := by
      have : 1 ≤ (2 * 1 + 1) * (2 * h - 5) := Nat.mul_pos (by omega) (by omega)
      omega
    have hn0 : 0 < n := by
      have : 1 ≤ h * (2 * 1 + h - 2) := Nat.mul_pos (by omega) (by omega)
      omega
    let v0 := (gr.P ⟨0, h0⟩)[gr.first ⟨0, h0⟩ ⟨0, hn0⟩]'(Nat.lt_of_le_of_lt (gr.hfl _ _) (gr.hlast_lt _ _))
    have hv0_lt : v0 < G.n := (gr.hP ⟨0, h0⟩).2.2.1 v0 (List.getElem_mem _)
    refine exists_minorModel_of_finsets (grid_isValid 1 1) (fun _ => {v0})
      (fun _ v hv => by rw [Finset.mem_singleton.mp hv]; exact hv0_lt)
      (fun _ => isConnectedSet_singleton_finset v0)
      (fun x y hne => absurd (Fin.ext (by have hx : x.1 < 1 := x.2; have hy : y.1 < 1 := y.2; omega)) hne)
      (fun j => by
        have he := mem_grid_edges_iff.mp (List.getElem_mem j.2)
        rcases he with ⟨_, _, _, hj, _⟩ | ⟨_, hi, _, _, _⟩ <;> omega)
  · rcases ls15_2_1_interval_explicit gr hg2 hh hm hn with ⟨M, _, _, hM, _⟩ |
        ⟨C, R, _, hC_lt, hR_lt, hC_conn, hR_conn, hC_disj, hCR_disj, hR_disj, htouch, _, _⟩
    · exact Or.inl ⟨M, hM⟩
    · right
      let branch : Fin (completeBipartite h h).n → Finset ℕ := fun x =>
        if hx : x.1 < h then C ⟨x.1, hx⟩ else R ⟨x.1 - h, by have hx2 : x.1 < h + h := x.2; omega⟩
      refine exists_minorModel_of_finsets (completeBipartite_isValid h h) branch ?_ ?_ ?_ ?_
      · intro x v hv; dsimp [branch] at hv; split_ifs at hv with hx
        · exact hC_lt ⟨x.1, hx⟩ v hv
        · exact hR_lt _ v hv
      · intro x; dsimp [branch]; split_ifs with hx
        · exact hC_conn ⟨x.1, hx⟩
        · exact hR_conn _
      · intro x y hne; dsimp [branch]; split_ifs with hx hy
        · exact hC_disj _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · exact hCR_disj _ _
        · exact (hCR_disj _ _).symm
        · exact hR_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · intro j
        have he : ((completeBipartite h h).edge j).1 < h ∧ h ≤ ((completeBipartite h h).edge j).2 ∧
            ((completeBipartite h h).edge j).2 < h + h :=
          mem_completeBipartite_edges_iff.mp (List.getElem_mem j.2)
        have h1 : ((completeBipartite h h).edge j).1 < (completeBipartite h h).n := by
          change _ < h + h; omega
        obtain ⟨a, ha, b, hb, hab⟩ := htouch ⟨((completeBipartite h h).edge j).1, he.1⟩
          ⟨((completeBipartite h h).edge j).2 - h, by omega⟩
        exact ⟨h1, he.2.2, a, by simp only [branch, he.1, ↓reduceDIte]; exact ha,
          b, by simp only [branch, show ¬ ((completeBipartite h h).edge j).2 < h by omega, ↓reduceDIte]; exact hb, hab⟩

/-! ## Section 2.5: Ordered Pregrill Lemma (`ls15_2_5`) -/

/-- **Leaf and Seymour (2015), `2.5` (Ordered Pregrill Lemma):**
If `G` has an ordered pregrill with `m` pairwise disjoint simple paths and `n` pairwise disjoint
connected sets such that each `T j` misses at most `d` paths, and `m ≥ m₀ + n * d` with
`m₀ = (2g + 1)(2h - 5) + 2` and `n ≥ h(2g + h - 2)` (`g ≥ 1`, `h ≥ 3`), then `G` contains either
`grid g g` or `completeBipartite h h` as a minor. -/
public theorem ls15_2_5 {G : Graph} {m n d g h : ℕ} (hpre : G.IsOrderedPregrill m n d)
    (hg : 1 ≤ g) (hh : 3 ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 + n * d ≤ m)
    (hn : h * (2 * g + h - 2) ≤ n) :
    (grid g g).HasMinor G ∨ (completeBipartite h h).HasMinor G := by
  classical
  rcases hpre with ⟨P, T, hP, hP_disj, hT, hT_disj, hord, hmiss⟩
  let bad : Finset (Fin m) :=
    Finset.univ.biUnion fun j : Fin n => Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j
  have hbad_card : bad.card ≤ n * d := by
    calc bad.card ≤ ∑ j : Fin n, (Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hmiss j
      _ = n * d := by simp
  let good : Finset (Fin m) := Finset.univ \ bad
  have hgood_card : (2 * g + 1) * (2 * h - 5) + 2 ≤ good.card := by
    have h1 : good.card = m - bad.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hgood_card
  let m₀ := (2 * g + 1) * (2 * h - 5) + 2
  let e : Fin m₀ ≃ F := (Fintype.equivFinOfCardEq (by simp [hFcard, m₀])).symm
  let P' : Fin m₀ → List ℕ := fun i => P (e i).1
  have hhit : ∀ (i : Fin m₀) (j : Fin n),
      (Finset.filter (fun k : Fin (P' i).length => (P' i)[k.1]'k.2 ∈ T j) Finset.univ).Nonempty := by
    intro i j
    have hi_notbad : (e i).1 ∉ bad := (Finset.mem_sdiff.mp (hFsub (e i).2)).2
    have hi_hit : ¬ (∀ v ∈ P (e i).1, v ∉ T j) := fun h =>
      hi_notbad (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    push Not at hi_hit
    obtain ⟨v, hvP, hvT⟩ := hi_hit
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvP
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩⟩
  let hitSet : ∀ (i : Fin m₀), Fin n → Finset (Fin (P' i).length) := fun i j =>
    Finset.univ.filter fun k => (P' i)[k.1]'k.2 ∈ T j
  let firstIdx : Fin m₀ → Fin n → ℕ := fun i j => ((hitSet i j).min' (hhit i j)).1
  let lastIdx : Fin m₀ → Fin n → ℕ := fun i j => ((hitSet i j).max' (hhit i j)).1
  let gr : G.IntervalGrill m₀ n :=
    { P := P'
      T := T
      first := firstIdx
      last := lastIdx
      hP := fun i => hP (e i).1
      hP_disj := fun i₁ i₂ hne => hP_disj (e i₁).1 (e i₂).1 (fun h => hne (e.injective (Subtype.ext h)))
      hT_lt := fun j => (hT j).1
      hT_conn := fun j => (hT j).2
      hT_disj := hT_disj
      hfl := fun i j => Finset.min'_le (hitSet i j) _ (Finset.max'_mem (hitSet i j) (hhit i j))
      hlast_lt := fun i j => ((hitSet i j).max' (hhit i j)).2
      hfirst_mem := fun i j => (Finset.mem_filter.mp (Finset.min'_mem (hitSet i j) (hhit i j))).2
      hlast_mem := fun i j => (Finset.mem_filter.mp (Finset.max'_mem (hitSet i j) (hhit i j))).2
      horder := fun i _ _ hlt =>
        hord (e i).1 hlt _ _ _ _
          (Finset.mem_filter.mp (Finset.max'_mem (hitSet i _) (hhit i _))).2
          (Finset.mem_filter.mp (Finset.min'_mem (hitSet i _) (hhit i _))).2
      hmem_range := fun i j k hk hmem =>
        ⟨Finset.min'_le (hitSet i j) ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩),
         Finset.le_max' (hitSet i j) ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩ }
  exact ls15_2_1_interval gr hg hh le_rfl hn

/-! ## Anchored grid minor extraction (`HasAnchoredGrid`, `ls15_2_5_anchored`) -/

/-- `G` has an `A`-anchored `g × g` grid minor: a `grid g g` minor model `M` together with `g`
pairwise vertex-disjoint simple paths `P : Fin g → List ℕ` in `G` starting in `A` such that every
row `r < g` of `M` intersects every path `P t`. -/
@[expose] public def Graph.HasAnchoredGrid (G : Graph) (A : Finset ℕ) (g : ℕ) : Prop :=
  ∃ (M : MinorModel) (P : Fin g → List ℕ),
    MinorModel.IsModel (grid g g) G M ∧
    (∀ t : Fin g, G.IsSimplePath (P t) ∧ ∃ a ∈ A, (P t).head? = some a) ∧
    (∀ t₁ t₂ : Fin g, t₁ ≠ t₂ → ∀ v ∈ P t₁, v ∉ P t₂) ∧
    (∀ r t : Fin g, ∃ (c : Fin g) (v : ℕ),
      v ∈ M.branchSet (gridVertex g r.1 c.1) ∧ v ∈ P t)

/-- Anchored Grill Lemma for `Graph.IntervalGrill` with `h ≥ g * g` (`g ≥ 2`): yields a `grid g g`
minor model `M` and `g` distinct paths `gr.P (p t)` such that every row of `M` intersects every
`gr.P (p t)`. -/
public theorem ls15_2_1_interval_anchored {G : Graph} {m n g h : ℕ} (gr : G.IntervalGrill m n)
    (hg : 2 ≤ g) (hh : g * g ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 ≤ m)
    (hn : h * (2 * g + h - 2) ≤ n) :
    ∃ (M : MinorModel) (p : Fin g → Fin m),
      Function.Injective p ∧ MinorModel.IsModel (grid g g) G M ∧
      ∀ (r t : Fin g), ∃ (c : Fin g) (v : ℕ),
        v ∈ M.branchSet (gridVertex g r.1 c.1) ∧ v ∈ gr.P (p t) := by
  classical
  have hh4 : 4 ≤ h := by nlinarith
  rcases ls15_2_1_interval_explicit gr hg (by omega) hm hn with hgrid |
      ⟨C, R, L, hC_lt, hR_lt, hC_conn, hR_conn, hC_disj, hCR_disj, hR_disj, htouch, hL_card, hC_hit⟩
  · exact hgrid
  · -- Build `grid g g` from `K_{h, h}` via matched pairs `C (r * g + c) ∪ R (r * g + c)` (`h ≥ g * g`).
    let idx : Fin (grid g g).n → Fin h := fun x => ⟨x.1, lt_of_lt_of_le x.2 hh⟩
    let branch : Fin (grid g g).n → Finset ℕ := fun x => C (idx x) ∪ R (idx x)
    obtain ⟨M, hM, hMeq⟩ := exists_minorModel_of_finsets_eq (grid_isValid g g) branch
      (fun x v hv => by
        rcases Finset.mem_union.mp hv with hvC | hvR
        · exact hC_lt _ v hvC
        · exact hR_lt _ v hvR)
      (fun x => isConnectedSet_of_finset_union_adj (hC_conn (idx x)) (hR_conn (idx x))
        (htouch (idx x) (idx x)))
      (fun x y hne => by
        have hidx_ne : idx x ≠ idx y := fun h => hne (Fin.ext (by simpa [idx] using congrArg Fin.val h))
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hC_disj _ _ hidx_ne, hCR_disj _ _⟩,
          Finset.disjoint_union_right.mpr ⟨(hCR_disj _ _).symm, hR_disj _ _ hidx_ne⟩⟩)
      (fun j => by
        have he := (grid_isValid g g) _ (List.getElem_mem j.2)
        obtain ⟨a, ha, b, hb, hab⟩ := htouch (idx ⟨((grid g g).edge j).1, he.1⟩)
          (idx ⟨((grid g g).edge j).2, he.2⟩)
        exact ⟨he.1, he.2, a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb, hab⟩)
    -- Choose `g` paths in `Fin m` avoiding `L (idx (gridVertex g r 0))` for all `r : Fin g`!
    let bad : Finset (Fin m) := Finset.univ.biUnion fun r : Fin g =>
      L (idx ⟨gridVertex g r.1 0, gridVertex_lt r.2 (by omega)⟩)
    have hbad_card : bad.card ≤ g * h := by
      calc bad.card ≤ ∑ r : Fin g, (L (idx ⟨gridVertex g r.1 0, gridVertex_lt r.2 (by omega)⟩)).card :=
            Finset.card_biUnion_le
        _ = ∑ _r : Fin g, h := Finset.sum_congr rfl fun r _ => hL_card _
        _ = g * h := by simp
    have hgood_card : g ≤ (Finset.univ \ bad).card := by
      have h1 : (Finset.univ \ bad).card = m - bad.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have h2 : g * h + g ≤ (2 * g + 1) * (2 * h - 5) + 2 := by
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 4 := ⟨h - 4, by omega⟩
        have hsub : 2 * (h' + 4) - 5 = 2 * h' + 3 := by omega
        rw [hsub]
        nlinarith
      omega
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hgood_card
    let e : Fin g ≃ F := (Fintype.equivFinOfCardEq (by simp [hFcard])).symm
    let p : Fin g → Fin m := fun t => (e t).1
    refine ⟨M, p, fun t₁ t₂ h => e.injective (Subtype.ext h), hM, fun r t => ?_⟩
    have hpt_notbad : p t ∉ bad := (Finset.mem_sdiff.mp (hFsub (e t).2)).2
    have hpt_notL : p t ∉ L (idx ⟨gridVertex g r.1 0, gridVertex_lt r.2 (by omega)⟩) := fun h =>
      hpt_notbad (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h⟩)
    obtain ⟨v, hvC, hvP⟩ := hC_hit _ (p t) hpt_notL
    refine ⟨⟨0, by omega⟩, v, ?_, hvP⟩
    rw [hMeq ⟨gridVertex g r.1 0, gridVertex_lt r.2 (by omega)⟩]
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ hvC)

/-- **Anchored Ordered Pregrill Lemma (`ls15_2_5_anchored`):**
Given an ordered pregrill with `m ≥ m₀ + n * d` paths starting in `A`, `n ≥ h(2g + h - 2)`
connected sets each missing at most `d` paths, `g ≥ 2`, and `h ≥ g * g`, `G` has an `A`-anchored
`g × g` grid minor (`G.HasAnchoredGrid A g`). -/
public theorem ls15_2_5_anchored {G : Graph} {A : Finset ℕ} {m n d g h : ℕ}
    (P : Fin m → List ℕ) (T : Fin n → Finset ℕ)
    (hP : ∀ i, G.IsSimplePath (P i) ∧ ∃ a ∈ A, (P i).head? = some a)
    (hP_disj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ P i₁, v ∉ P i₂)
    (hT : ∀ j, (∀ v ∈ T j, v < G.n) ∧ G.IsConnectedSet (T j : Set ℕ))
    (hT_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂))
    (hord : ∀ (i : Fin m) {j₁ j₂ : Fin n}, j₁ < j₂ →
      ∀ (k₁ : ℕ) (hk₁ : k₁ < (P i).length) (k₂ : ℕ) (hk₂ : k₂ < (P i).length),
        (P i)[k₁]'hk₁ ∈ T j₁ → (P i)[k₂]'hk₂ ∈ T j₂ → k₁ < k₂)
    (hmiss : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j).card ≤ d)
    (hg : 2 ≤ g) (hh : g * g ≤ h)
    (hm : (2 * g + 1) * (2 * h - 5) + 2 + n * d ≤ m)
    (hn : h * (2 * g + h - 2) ≤ n) :
    G.HasAnchoredGrid A g := by
  classical
  let bad : Finset (Fin m) :=
    Finset.univ.biUnion fun j : Fin n => Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j
  have hbad_card : bad.card ≤ n * d := by
    calc bad.card ≤ ∑ j : Fin n, (Finset.univ.filter fun i : Fin m => ∀ v ∈ P i, v ∉ T j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hmiss j
      _ = n * d := by simp
  let good : Finset (Fin m) := Finset.univ \ bad
  have hgood_card : (2 * g + 1) * (2 * h - 5) + 2 ≤ good.card := by
    have h1 : good.card = m - bad.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hgood_card
  let m₀ := (2 * g + 1) * (2 * h - 5) + 2
  let e : Fin m₀ ≃ F := (Fintype.equivFinOfCardEq (by simp [hFcard, m₀])).symm
  let P' : Fin m₀ → List ℕ := fun i => P (e i).1
  have hhit : ∀ (i : Fin m₀) (j : Fin n),
      (Finset.filter (fun k : Fin (P' i).length => (P' i)[k.1]'k.2 ∈ T j) Finset.univ).Nonempty := by
    intro i j
    have hi_notbad : (e i).1 ∉ bad := (Finset.mem_sdiff.mp (hFsub (e i).2)).2
    have hi_hit : ¬ (∀ v ∈ P (e i).1, v ∉ T j) := fun h =>
      hi_notbad (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    push Not at hi_hit
    obtain ⟨v, hvP, hvT⟩ := hi_hit
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvP
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩⟩
  let hitSet : ∀ (i : Fin m₀), Fin n → Finset (Fin (P' i).length) := fun i j =>
    Finset.univ.filter fun k => (P' i)[k.1]'k.2 ∈ T j
  let gr : G.IntervalGrill m₀ n :=
    { P := P'
      T := T
      first := fun i j => ((hitSet i j).min' (hhit i j)).1
      last := fun i j => ((hitSet i j).max' (hhit i j)).1
      hP := fun i => (hP (e i).1).1
      hP_disj := fun i₁ i₂ hne => hP_disj (e i₁).1 (e i₂).1 (fun h => hne (e.injective (Subtype.ext h)))
      hT_lt := fun j => (hT j).1
      hT_conn := fun j => (hT j).2
      hT_disj := hT_disj
      hfl := fun i j => Finset.min'_le (hitSet i j) _ (Finset.max'_mem (hitSet i j) (hhit i j))
      hlast_lt := fun i j => ((hitSet i j).max' (hhit i j)).2
      hfirst_mem := fun i j => (Finset.mem_filter.mp (Finset.min'_mem (hitSet i j) (hhit i j))).2
      hlast_mem := fun i j => (Finset.mem_filter.mp (Finset.max'_mem (hitSet i j) (hhit i j))).2
      horder := fun i _ _ hlt =>
        hord (e i).1 hlt _ _ _ _
          (Finset.mem_filter.mp (Finset.max'_mem (hitSet i _) (hhit i _))).2
          (Finset.mem_filter.mp (Finset.min'_mem (hitSet i _) (hhit i _))).2
      hmem_range := fun i j k hk hmem =>
        ⟨Finset.min'_le (hitSet i j) ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩),
         Finset.le_max' (hitSet i j) ⟨k, hk⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩ }
  obtain ⟨M, p, hp_inj, hM, hhit_grid⟩ := ls15_2_1_interval_anchored gr hg hh le_rfl hn
  exact ⟨M, fun t => P' (p t), hM, fun t => hP (e (p t)).1,
    fun t₁ t₂ hne => gr.hP_disj (p t₁) (p t₂) (fun h => hne (hp_inj h)), hhit_grid⟩

end MinorDecomp
