module

public import MinorDecomp.Lean.UnbrLean
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The enumeration of well-structured witnesses (Korhonen, Lemma 15.17, mathematics)

Lemma 15.17 (`lem:compwelstrucleanwit`) of Korhonen, arXiv:2411.02658v1,
finds a well-structured non-`k`-lean-witness `(A, B, t, t)` with a given vertex `v ∈ A` of degree
`< s`, or concludes that none exists. Its proof enumerates the pairs `(D, R) = (A ∩ L, A ∩ B ∩ L)`
by a recursive branching and tests each pair. This file proves what the program needs.

* `Graph.lowDeg G s` is the set `L` of vertices of degree `< s`, and `Graph.setNbr G U` the open
  neighbourhood `N(U)`. `TreeDecomp.IsWellStructured` is a well-structured witness: a
  non-`k`-lean-witness `(A, B, t, t)` with the six properties of Lemma 15.15.
* `IsWSPair` is the list of conditions 1–6 that the proof puts on a pair `(D, R)`.
  `isWSPair_of_isWellStructured` shows that `(A ∩ L, A ∩ B ∩ L)` satisfies them, and
  `wsAccept_of_isWellStructured` that it passes the test `WSAccept`.
* `WSAccept` is the test of a pair: with `C = D \ R`, the set `C` is not empty, `R ⊆ N(C)`,
  `|C| + |N(C)| < s`, `|N(C)| < k` and `|N(C)| < |bag(t) ∩ (C ∪ N(C))|`. The proof sets
  `A = (A ∩ L) ∪ N((A ∩ L) \ (A ∩ B ∩ L))`, which is `N[C]` when the test passes, and
  `isWellStructured_of_wsAccept` shows that `(N[C], V(G) \ C, t, t)` is then a well-structured
  witness.
* `WSState` is what holds at a recursive call `(D', R')`: `R' ⊆ D' ⊆ L`, `v ∈ D'`, `G[D']` is
  connected, and `D' \ R'` is split into the parts `P` (`WSParts`), which are the connected
  components of `G[D' \ R']`; all parts but the last have no neighbour in `L \ D'`. The program
  keeps the number of parts `|P|` instead of counting the components. The lemmas
  `WSState.forced`, `WSState.addRes` and `WSState.addFree` show that the three kinds of
  branches keep the invariant.
* The coverage lemmas show that the branches do not lose a pair: `wsExt_forced` (a branching of
  the first type must add `w`), `wsExt_exists_adj` (a pair larger than `D'` contains a vertex of
  `N(D') ∩ L`), and `WSState.lt_of_ext_free` (when all parts have no neighbour in `L \ D'`, a
  new vertex of `D \ R` makes a new component, so this is possible only when `|P| < k`). The
  last lemma is the reason for the sentence of the proof that the number of components of
  `G[D' \ R']` is never decreased.
* `wsTree s d β = (2s² + 2)^β (d + 1)^{β + 1}` bounds the size of the recursion tree of a call
  with `d = s - |D'|` and `β = 2k - |R'| - |P|`: `wsTree_forced` and `wsTree_free` are the two
  recurrences, for the branchings of the first and of the second type.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Low-degree vertices and neighbourhoods -/

namespace Graph

/-- The set `L` of the vertices of `G` of degree `< s` (Korhonen, Lemma 15.15). -/
noncomputable def lowDeg (G : Graph) (s : ℕ) : Finset ℕ :=
  (Finset.range G.n).filter fun v => (G.nbrFinset v).card < s

/-- The open neighbourhood `N(U) = (⋃_{u ∈ U} N(u)) \ U` of a vertex set `U`. -/
noncomputable def setNbr (G : Graph) (U : Finset ℕ) : Finset ℕ :=
  (U.biUnion fun v => G.nbrFinset v) \ U

lemma mem_lowDeg {G : Graph} {s v : ℕ} :
    v ∈ G.lowDeg s ↔ v < G.n ∧ (G.nbrFinset v).card < s := by
  simp [lowDeg]

lemma mem_setNbr {G : Graph} (hG : G.IsValid) {U : Finset ℕ} {x : ℕ} :
    x ∈ G.setNbr U ↔ x ∉ U ∧ ∃ u ∈ U, G.adj.Adj u x := by
  simp only [setNbr, Finset.mem_sdiff, Finset.mem_biUnion, mem_nbrFinset hG]
  tauto

lemma setNbr_subset_range (G : Graph) (U : Finset ℕ) : G.setNbr U ⊆ Finset.range G.n :=
  fun x hx => by
    obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    exact nbrFinset_subset_range G u hxu

lemma disjoint_setNbr (G : Graph) (U : Finset ℕ) : Disjoint U (G.setNbr U) :=
  Finset.disjoint_left.mpr fun _ hx hN => (Finset.mem_sdiff.mp hN).2 hx

/-- `N u` lists the neighbours of each vertex `u` of `G`, each once. For a simple graph this is
the list of the neighbours in its adjacency arrays. -/
def IsAdjList (G : Graph) (N : ℕ → List ℕ) : Prop :=
  ∀ u < G.n, (N u).Nodup ∧ ∀ x, x ∈ N u ↔ G.adj.Adj u x

/-- The degree of `u` is the length of its list. -/
lemma IsAdjList.card_nbrFinset {G : Graph} {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    (hG : G.IsValid) {u : ℕ} (hu : u < G.n) : (G.nbrFinset u).card = (N u).length := by
  have h : G.nbrFinset u = (N u).toFinset := by
    ext x
    rw [mem_nbrFinset hG, List.mem_toFinset, (hN u hu).2]
  rw [h, List.toFinset_card_of_nodup (hN u hu).1]

lemma IsAdjList.mem_lowDeg {G : Graph} {N : ℕ → List ℕ} (hN : G.IsAdjList N)
    (hG : G.IsValid) {s u : ℕ} : u ∈ G.lowDeg s ↔ u < G.n ∧ (N u).length < s := by
  rw [Graph.mem_lowDeg]
  constructor
  · rintro ⟨hu, h⟩; exact ⟨hu, hN.card_nbrFinset hG hu ▸ h⟩
  · rintro ⟨hu, h⟩; exact ⟨hu, (hN.card_nbrFinset hG hu).symm ▸ h⟩

end Graph

/-! ## Well-structured witnesses -/

/-- A *well-structured* non-`k`-lean-witness `(A, B, t, t)` (Korhonen, the definition after
Lemma 15.15): a non-`k`-lean-witness `(A, B, t, t)` with
1. `|A| < s`, 2. `A \ B ⊆ L`, 3. `A \ B ≠ ∅`, 4. `N(A \ B) = A ∩ B`, 5. `G[A ∩ L]` connected, and
6. `G[A \ B]` with at most `k` connected components, where `L` is the set of vertices of degree
`< s`. -/
def TreeDecomp.IsWellStructured (G : Graph) (s k : ℕ) (D : TreeDecomp) (t : Fin D.k)
    (A B : Finset ℕ) : Prop :=
  D.IsNonLeanWitness G k A B t t ∧ A.card < s ∧ A \ B ⊆ G.lowDeg s ∧ (A \ B).Nonempty ∧
    G.setNbr (A \ B) = A ∩ B ∧
    (G.adj.induce ((A ∩ G.lowDeg s : Finset ℕ) : Set ℕ)).Connected ∧
    Nat.card (G.adj.induce ((A \ B : Finset ℕ) : Set ℕ)).ConnectedComponent ≤ k

/-- **Korhonen, Lemma 15.15 (`lem:wellstructwitness`)**, with `TreeDecomp.IsWellStructured`: if
`|bag(t)| ≥ s` and there is a non-`k`-lean-witness of the form `(A, B, t, t)`, then there is a
well-structured one. -/
theorem TreeDecomp.exists_isWellStructured {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : s ≤ (D.bag t).card)
    (hex : ∃ A B, D.IsNonLeanWitness G k A B t t) :
    ∃ A B, D.IsWellStructured G s k t A B :=
  D.exists_wellStructured_nonLeanWitness hD hunbr hadh ht hex

/-! ## Connectivity of induced subgraphs -/

/-- A single vertex induces a connected graph. -/
lemma induce_singleton_connected (G : Graph) (w : ℕ) :
    (G.adj.induce (({w} : Finset ℕ) : Set ℕ)).Connected := by
  rw [Finset.coe_singleton]
  have : Nonempty ({w} : Set ℕ) := ⟨⟨w, rfl⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  simp only [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact SimpleGraph.Reachable.refl _

/-- Adding a vertex `w` adjacent to a vertex of a connected set keeps the set connected. -/
lemma induce_insert_connected {G : Graph} {D : Finset ℕ} {x w : ℕ}
    (hD : (G.adj.induce (D : Set ℕ)).Connected) (hx : x ∈ D) (hxw : G.adj.Adj x w) :
    (G.adj.induce ((insert w D : Finset ℕ) : Set ℕ)).Connected := by
  have hw : (G.adj.induce ({w} : Set ℕ)).Preconnected := by
    rw [← Finset.coe_singleton]
    exact (induce_singleton_connected G w).preconnected
  have := SimpleGraph.connected_induce_union hD.preconnected hw (Finset.mem_coe.mpr hx)
    (Set.mem_singleton w) hxw
  rwa [Set.union_singleton, ← Finset.coe_insert] at this

/-- A walk of `G[U]` that starts in a set `K` with no neighbour in `U \ K` stays in `K`. -/
lemma reach_mem_of_closed {G : Graph} {U K : Set ℕ}
    (hK : ∀ x ∈ K, ∀ y ∈ U, G.adj.Adj x y → y ∈ K) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U)
    (hxK : x ∈ K) (h : (G.adj.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩) : y ∈ K := by
  obtain ⟨p⟩ := h
  suffices ∀ (a b : U) (q : (G.adj.induce U).Walk a b), a.1 ∈ K → b.1 ∈ K from this _ _ p hxK
  intro a b q
  induction q with
  | nil => exact id
  | @cons a c b hac q ih => exact fun ha => ih (hK _ ha _ c.2 hac)

/-- `m` vertices of `U` that pairwise do not reach each other in `G[U]` give `m` components. -/
lemma le_card_components {G : Graph} {U : Finset ℕ} {m : ℕ} (f : Fin m → ℕ)
    (hf : ∀ i, f i ∈ U)
    (hsep : ∀ i j, i ≠ j → ¬ (G.adj.induce (U : Set ℕ)).Reachable ⟨f i, hf i⟩ ⟨f j, hf j⟩) :
    m ≤ Nat.card (G.adj.induce (U : Set ℕ)).ConnectedComponent := by
  have : Finite (G.adj.induce (U : Set ℕ)).ConnectedComponent :=
    Finite.of_surjective _ fun c => c.exists_rep
  have hinj : Function.Injective
      fun i => (G.adj.induce (U : Set ℕ)).connectedComponentMk ⟨f i, hf i⟩ := by
    intro i j hij
    by_contra hne
    exact hsep i j hne (SimpleGraph.ConnectedComponent.eq.mp hij)
  simpa using Nat.card_le_card_of_injective _ hinj

/-- If `U` is covered by `|P|` connected parts, then `G[U]` has at most `|P|` components. -/
lemma card_components_le_of_cover {G : Graph} {U : Finset ℕ} (P : List (Finset ℕ))
    (hcov : ∀ x ∈ U, ∃ i < P.length, x ∈ P.getD i ∅)
    (hsub : ∀ i < P.length, P.getD i ∅ ⊆ U)
    (hconn : ∀ i < P.length, (G.adj.induce ((P.getD i ∅ : Finset ℕ) : Set ℕ)).Connected) :
    Nat.card (G.adj.induce (U : Set ℕ)).ConnectedComponent ≤ P.length := by
  classical
  have hex : ∀ c : (G.adj.induce (U : Set ℕ)).ConnectedComponent, ∃ i : Fin P.length,
      ∃ x : (U : Set ℕ), x.1 ∈ P.getD i ∅ ∧
        (G.adj.induce (U : Set ℕ)).connectedComponentMk x = c := by
    intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    obtain ⟨i, hi, hxi⟩ := hcov x.1 x.2
    exact ⟨⟨i, hi⟩, x, hxi, rfl⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro c₁ c₂ h
    obtain ⟨x₁, hx₁, hc₁⟩ := hg c₁
    obtain ⟨x₂, hx₂, hc₂⟩ := hg c₂
    rw [← hc₁, ← hc₂]
    rw [h] at hx₁
    have hi := (g c₂).2
    have hsubU : ((P.getD (g c₂) ∅ : Finset ℕ) : Set ℕ) ≤ (U : Set ℕ) :=
      Finset.coe_subset.mpr (hsub _ hi)
    obtain ⟨q⟩ := (hconn _ hi).preconnected ⟨x₁.1, hx₁⟩ ⟨x₂.1, hx₂⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ⟨q.map (SimpleGraph.induceHomOfLE _ hsubU).toHom⟩
  simpa using Nat.card_le_card_of_injective _ hinj

/-- A connected set `D` that is larger than a nonempty subset `D'` has an edge from `D'` to
`D \ D'`. -/
lemma exists_adj_out_of_connected {G : Graph} {D D' : Finset ℕ}
    (hD : (G.adj.induce (D : Set ℕ)).Connected) (hsub : D' ⊆ D) (hne : D' ≠ D) {v : ℕ}
    (hv : v ∈ D') : ∃ u ∈ D', ∃ w ∈ D, w ∉ D' ∧ G.adj.Adj u w := by
  obtain ⟨y, hyD, hyD'⟩ : ∃ y ∈ D, y ∉ D' := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm hsub h)
  obtain ⟨p⟩ := hD.preconnected ⟨v, Finset.mem_coe.mpr (hsub hv)⟩ ⟨y, Finset.mem_coe.mpr hyD⟩
  suffices ∀ (a b : (D : Set ℕ)) (q : (G.adj.induce (D : Set ℕ)).Walk a b), a.1 ∈ D' →
      b.1 ∉ D' → ∃ u ∈ D', ∃ w ∈ D, w ∉ D' ∧ G.adj.Adj u w from this _ _ p hv hyD'
  intro a b q
  induction q with
  | nil => exact fun h1 h2 => absurd h1 h2
  | @cons a c b hac q ih =>
    intro ha hb
    by_cases hc : c.1 ∈ D'
    · exact ih hc hb
    · exact ⟨a.1, ha, c.1, Finset.mem_coe.mp c.2, hc, hac⟩

/-! ## The pairs `(D, R)` and the test -/

/-- The conditions 1–6 of the proof of Lemma 15.17 on a pair `(D, R)`, for the seed `v`:
`R ⊆ D ⊆ L`, `v ∈ D`, `|D| < s`, `|R| < k`, `G[D]` connected, `G[D \ R]` with at most `k`
components, and no edge between `D \ R` and `L \ D`. -/
def IsWSPair (G : Graph) (s k v : ℕ) (D R : Finset ℕ) : Prop :=
  R ⊆ D ∧ D ⊆ G.lowDeg s ∧ v ∈ D ∧ D.card < s ∧ R.card < k ∧
    (G.adj.induce (D : Set ℕ)).Connected ∧
    Nat.card (G.adj.induce ((D \ R : Finset ℕ) : Set ℕ)).ConnectedComponent ≤ k ∧
    ∀ x ∈ D \ R, ∀ y ∈ G.lowDeg s \ D, ¬ G.adj.Adj x y

/-- The test of a pair `(D, R)` against the set `X = bag(t)`: with `C = D \ R`, the set `C` is not
empty, `R ⊆ N(C)`, `|C| + |N(C)| < s`, `|N(C)| < k`, and `|N(C)| < |X ∩ C| + |X ∩ N(C)|`. These
are the conditions of a well-structured witness `(N[C], V(G) \ C, t, t)` that do not hold by
conditions 1–6 alone. -/
def WSAccept (G : Graph) (s k : ℕ) (X D R : Finset ℕ) : Prop :=
  (D \ R).Nonempty ∧ R ⊆ G.setNbr (D \ R) ∧ (D \ R).card + (G.setNbr (D \ R)).card < s ∧
    (G.setNbr (D \ R)).card < k ∧
    (G.setNbr (D \ R)).card < (X ∩ (D \ R)).card + (X ∩ G.setNbr (D \ R)).card

/-- A well-structured witness `(A, B, t, t)` with `v ∈ A` gives the pair `(A ∩ L, A ∩ B ∩ L)`
(Korhonen, proof of Lemma 15.17: "any well-structured non-`k`-lean-witness `(A, B, t, t)` with
`v ∈ A` must satisfy" conditions 1–6). -/
theorem isWSPair_of_isWellStructured {G : Graph} {s k v : ℕ} {D : TreeDecomp} {t : Fin D.k}
    {A B : Finset ℕ} (hG : G.IsValid) (hw : D.IsWellStructured G s k t A B) (hvA : v ∈ A)
    (hvL : v ∈ G.lowDeg s) :
    IsWSPair G s k v (A ∩ G.lowDeg s) (A ∩ B ∩ G.lowDeg s) := by
  obtain ⟨hwit, hA, hABL, _, hN, hconn, hcomp⟩ := hw
  have hdiff : (A ∩ G.lowDeg s) \ (A ∩ B ∩ G.lowDeg s) = A \ B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxA, _⟩, h⟩
      exact ⟨hxA, fun hxB => h ⟨⟨hxA, hxB⟩, ‹_›⟩⟩
    · rintro ⟨hxA, hxB⟩
      exact ⟨⟨hxA, hABL (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)⟩, fun h => hxB h.1.2⟩
  refine ⟨fun x hx => ?_, Finset.inter_subset_right, Finset.mem_inter.mpr ⟨hvA, hvL⟩,
    lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hA, ?_, hconn,
    by rw [hdiff]; exact hcomp, ?_⟩
  · simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  · exact lt_of_le_of_lt (Finset.card_le_card fun x hx => by
      simp only [Finset.mem_inter] at hx ⊢; exact hx.1) hwit.2.1
  · rw [hdiff]
    intro x hx y hy hxy
    have hyN : y ∈ G.setNbr (A \ B) := by
      rw [Graph.mem_setNbr hG]
      refine ⟨fun hyAB => ?_, x, hx, hxy⟩
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hyAB).1, (Finset.mem_sdiff.mp hy).1⟩)
    rw [hN] at hyN
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hyN).1, (Finset.mem_sdiff.mp hy).1⟩)

/-- A well-structured witness `(A, B, t, t)` gives a pair `(A ∩ L, A ∩ B ∩ L)` that passes the
test against `bag(t)` (Korhonen, proof of Lemma 15.17: `A ∩ L` and `A ∩ B ∩ L` determine the
witness). -/
theorem wsAccept_of_isWellStructured {G : Graph} {s k : ℕ} {D : TreeDecomp} {t : Fin D.k}
    {A B : Finset ℕ} (hw : D.IsWellStructured G s k t A B) :
    WSAccept G s k (D.bag t) (A ∩ G.lowDeg s) (A ∩ B ∩ G.lowDeg s) := by
  obtain ⟨hwit, hA, hABL, hne, hN, _, _⟩ := hw
  have hdiff : (A ∩ G.lowDeg s) \ (A ∩ B ∩ G.lowDeg s) = A \ B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxA, _⟩, h⟩
      exact ⟨hxA, fun hxB => h ⟨⟨hxA, hxB⟩, ‹_›⟩⟩
    · rintro ⟨hxA, hxB⟩
      exact ⟨⟨hxA, hABL (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)⟩, fun h => hxB h.1.2⟩
  unfold WSAccept
  rw [hdiff, hN]
  have hsplit : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hXsplit : (D.bag t ∩ (A \ B)).card + (D.bag t ∩ (A ∩ B)).card = (D.bag t ∩ A).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · exact Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
  refine ⟨hne, fun x hx => ?_, by omega, hwit.2.1, by have := hwit.2.2.1; omega⟩
  simp only [Finset.mem_inter] at hx ⊢
  exact hx.1

/-- **Soundness of the test**: a pair that satisfies conditions 1–6 and passes the test against
`bag(t)` gives the well-structured witness `(N[C], V(G) \ C, t, t)` with `C = D \ R`, and `v`
lies in `N[C]` (Korhonen, proof of Lemma 15.17: "we must set `A = (A ∩ L) ∪ N((A ∩ L) \
(A ∩ B ∩ L))`", "return the set `C = A \ B`"). The bound `|bag(t) ∩ B| > |A ∩ B|` comes from
`|bag(t)| ≥ s > |N[C]|`. -/
theorem isWellStructured_of_wsAccept {G : Graph} {s k v : ℕ} {D : TreeDecomp} {t : Fin D.k}
    {Dset R : Finset ℕ} (hD : D.IsTreeDecomposition G) (ht : s ≤ (D.bag t).card)
    (hp : IsWSPair G s k v Dset R) (hacc : WSAccept G s k (D.bag t) Dset R) :
    v ∈ (Dset \ R) ∪ G.setNbr (Dset \ R) ∧
      D.IsWellStructured G s k t ((Dset \ R) ∪ G.setNbr (Dset \ R))
        (Finset.range G.n \ (Dset \ R)) := by
  classical
  have hG : G.IsValid := hD.graph_isValid
  obtain ⟨hRD, hDL, hvD, _, _, hconn, hcomp, hnoedge⟩ := hp
  obtain ⟨hCne, hRN, hsize, hNk, hbag⟩ := hacc
  set C := Dset \ R with hC
  set N := G.setNbr C with hNdef
  have hCL : C ⊆ G.lowDeg s := Finset.sdiff_subset.trans hDL
  have hCn : C ⊆ Finset.range G.n := fun x hx =>
    Finset.mem_range.mpr (Graph.mem_lowDeg.mp (hCL hx)).1
  have hNn : N ⊆ Finset.range G.n := G.setNbr_subset_range C
  have hdisj : Disjoint C N := G.disjoint_setNbr C
  have hAdiff : (C ∪ N) \ (Finset.range G.n \ C) = C := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hx, h⟩
      by_contra hxC
      rcases hx with hx | hx
      · exact hxC hx
      · exact h ⟨Finset.mem_range.mp (hNn hx), hxC⟩
    · intro hx
      exact ⟨Or.inl hx, fun h => h.2 hx⟩
  have hAinter : (C ∪ N) ∩ (Finset.range G.n \ C) = N := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨hx | hx, _, hxC⟩
      · exact absurd hx hxC
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, Finset.mem_range.mp (hNn hx),
        fun hxC => Finset.disjoint_left.mp hdisj hxC hx⟩
  have hsep : G.IsSeparation (C ∪ N) (Finset.range G.n \ C) := by
    refine ⟨?_, fun x hx y hy hxy => ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro ((hx | hx) | ⟨hx, _⟩)
        · exact Finset.mem_range.mp (hCn hx)
        · exact Finset.mem_range.mp (hNn hx)
        · exact hx
      · intro hx
        by_cases hxC : x ∈ C
        · exact Or.inl (Or.inl hxC)
        · exact Or.inr ⟨hx, hxC⟩
    · rw [hAdiff] at hx
      have hyN : y ∈ N := (Graph.mem_setNbr hG).mpr
        ⟨fun hyC => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hyC), x, hx, hxy⟩
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hyN)
  have hcardA : (C ∪ N).card = C.card + N.card := Finset.card_union_of_disjoint hdisj
  have hbagA : (D.bag t ∩ (C ∪ N)).card = (D.bag t ∩ C).card + (D.bag t ∩ N).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hbagB : (D.bag t).card ≤ (D.bag t ∩ (Finset.range G.n \ C)).card + C.card := by
    have hsub : D.bag t ⊆ (D.bag t ∩ (Finset.range G.n \ C)) ∪ C := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact Finset.mem_union_right _ hxC
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr ?_, hxC⟩⟩)
        have := hD.2.2.2.2.1 t x hx
        exact this
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hAL : (C ∪ N) ∩ G.lowDeg s = Dset := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxL⟩
      · exact (Finset.mem_sdiff.mp hx).1
      · by_contra hxD
        obtain ⟨_, u, hu, hux⟩ := (Graph.mem_setNbr hG).mp hx
        exact hnoedge u hu x (Finset.mem_sdiff.mpr ⟨hxL, hxD⟩) hux
    · intro hx
      refine ⟨?_, hDL hx⟩
      by_cases hxR : x ∈ R
      · exact Or.inr (hRN hxR)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
  refine ⟨?_, ⟨hsep, ?_, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hvR : v ∈ R
    · exact Finset.mem_union_right _ (hRN hvR)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvD, hvR⟩)
  · rw [hAinter]; exact hNk
  · rw [hAinter, hbagA]; exact hbag
  · rw [hAinter]; omega
  · rw [hcardA]; exact hsize
  · rw [hAdiff]; exact hCL
  · rw [hAdiff]; exact hCne
  · rw [hAdiff, hAinter]
  · rw [hAL]; exact hconn
  · rw [hAdiff]; exact hcomp

/-! ## The state of a recursive call -/

/-- The parts invariant: `D \ R` is the union of the parts `P[0], …, P[|P| - 1]`, the parts are
pairwise disjoint and have no edge between them, each part is connected, and every part but the
last has no neighbour in `L \ D`. So the parts are the connected components of `G[D \ R]`. -/
def WSParts (G : Graph) (s : ℕ) (D R : Finset ℕ) (P : List (Finset ℕ)) : Prop :=
  (∀ x, x ∈ D \ R ↔ ∃ i < P.length, x ∈ P.getD i ∅) ∧
  (∀ i < P.length, ∀ j < P.length, i ≠ j → ∀ x ∈ P.getD i ∅, ∀ y ∈ P.getD j ∅,
    x ≠ y ∧ ¬ G.adj.Adj x y) ∧
  (∀ i < P.length, (G.adj.induce ((P.getD i ∅ : Finset ℕ) : Set ℕ)).Connected) ∧
  (∀ i, i + 1 < P.length → ∀ x ∈ P.getD i ∅, ∀ y ∈ G.lowDeg s \ D, ¬ G.adj.Adj x y)

/-- The precondition of a recursive call `(D, R)` of the proof of Lemma 15.17 for the seed `v`
(Korhonen: "`R' ⊆ D' ⊆ L`, `v ∈ D'`, … `G[D']` is connected, and `G[D' \ R']` has at most `k`
connected components"), with the parts `P` of `G[D \ R]`. -/
def WSState (G : Graph) (s k v : ℕ) (D R : Finset ℕ) (P : List (Finset ℕ)) : Prop :=
  R ⊆ D ∧ D ⊆ G.lowDeg s ∧ v ∈ D ∧ (G.adj.induce (D : Set ℕ)).Connected ∧
    WSParts G s D R P ∧ P.length ≤ k

lemma getD_set_of_lt {P : List (Finset ℕ)} {i j : ℕ} {a : Finset ℕ} (hi : i < P.length) :
    (P.set j a).getD i ∅ = if i = j then a else P.getD i ∅ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_set,
    List.getD_eq_getElem _ _ hi]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma getD_append_singleton {P : List (Finset ℕ)} {i : ℕ} {a : Finset ℕ}
    (hi : i < P.length + 1) :
    (P ++ [a]).getD i ∅ = if i = P.length then a else P.getD i ∅ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  split_ifs with h
  · subst h; exact List.getElem_concat_length rfl _
  · rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The first call `({v}, ∅)`, with one part `{v}`. -/
lemma wsState_init_free {G : Graph} {s k v : ℕ} (hvL : v ∈ G.lowDeg s) (hk : 1 ≤ k) :
    WSState G s k v {v} ∅ [{v}] := by
  refine ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr hvL, Finset.mem_singleton_self v,
    induce_singleton_connected G v, ⟨fun x => ?_, ?_, ?_, ?_⟩, by simpa using hk⟩
  · simp only [Finset.sdiff_empty, List.length_cons, List.length_nil]
    constructor
    · intro hx; exact ⟨0, by omega, by simpa using hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain rfl : i = 0 := by omega
      simpa using hx
  · intro i hi j hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    exact induce_singleton_connected G v
  · intro i hi
    simp at hi

/-- The first call `({v}, {v})`, with no part. -/
lemma wsState_init_res {G : Graph} {s k v : ℕ} (hvL : v ∈ G.lowDeg s) :
    WSState G s k v {v} {v} [] := by
  refine ⟨Finset.Subset.refl _, Finset.singleton_subset_iff.mpr hvL, Finset.mem_singleton_self v,
    induce_singleton_connected G v, ⟨fun x => ?_, ?_, ?_, ?_⟩, by simp⟩
  · simp
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  · intro i hi; simp at hi

/-- In a state, a vertex of `D \ R` with a neighbour in `L \ D` lies in the last part. -/
lemma WSState.mem_last {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P) {u w : ℕ} (hu : u ∈ D \ R) (hw : w ∈ G.lowDeg s \ D)
    (huw : G.adj.Adj u w) : 0 < P.length ∧ u ∈ P.getD (P.length - 1) ∅ := by
  obtain ⟨i, hi, hui⟩ := (hS.2.2.2.2.1.1 u).mp hu
  refine ⟨by omega, ?_⟩
  by_cases h : i + 1 < P.length
  · exact absurd huw (hS.2.2.2.2.1.2.2.2 i h u hui w hw)
  · obtain rfl : i = P.length - 1 := by omega
    exact hui

/-- **A branching of the first type, `w ∉ R`.** Adding the forced vertex `w` (a neighbour in
`L \ D` of `u ∈ D \ R`) to `D` keeps the invariant, with `w` added to the last part. -/
lemma WSState.forced {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P) {u w : ℕ} (hu : u ∈ D \ R) (hw : w ∈ G.lowDeg s \ D)
    (huw : G.adj.Adj u w) :
    WSState G s k v (insert w D) R
      (P.set (P.length - 1) (insert w (P.getD (P.length - 1) ∅))) := by
  obtain ⟨hRD, hDL, hvD, hconn, ⟨hcov, hdisj, hpc, hcl⟩, hPk⟩ := hS
  obtain ⟨hlen, hul⟩ := WSState.mem_last ⟨hRD, hDL, hvD, hconn, ⟨hcov, hdisj, hpc, hcl⟩, hPk⟩
    hu hw huw
  have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
  have hwR : w ∉ R := fun h => hwD (hRD h)
  set l := P.length - 1 with hl
  have hpart : ∀ i < P.length, P.getD i ∅ ⊆ D \ R := fun i hi x hx => (hcov x).mpr ⟨i, hi, hx⟩
  have hget : ∀ i < P.length, (P.set l (insert w (P.getD l ∅))).getD i ∅ =
      if i = l then insert w (P.getD l ∅) else P.getD i ∅ := fun i hi => getD_set_of_lt hi
  have hwP : ∀ i < P.length, w ∉ P.getD i ∅ := fun i hi h =>
    hwD (Finset.mem_sdiff.mp (hpart i hi h)).1
  have hclosed : ∀ i, i ≠ l → i < P.length → ∀ x ∈ P.getD i ∅, ¬ G.adj.Adj x w := by
    intro i hil hi x hx
    exact hcl i (by omega) x hx w hw
  refine ⟨hRD.trans (Finset.subset_insert _ _), Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hDL,
    Finset.mem_insert_of_mem hvD, induce_insert_connected hconn (Finset.mem_sdiff.mp hu).1 huw,
    ⟨fun x => ?_, ?_, ?_, ?_⟩, by rw [List.length_set]; exact hPk⟩
  · rw [List.length_set]
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxD, hxR⟩
      · exact ⟨l, by omega, by rw [hget l (by omega), ite_eq_left rfl]; exact Finset.mem_insert_self _ _⟩
      · obtain ⟨i, hi, hxi⟩ := (hcov x).mp (Finset.mem_sdiff.mpr ⟨hxD, hxR⟩)
        refine ⟨i, hi, ?_⟩
        rw [hget i hi]
        split_ifs with h
        · subst h; exact Finset.mem_insert_of_mem hxi
        · exact hxi
    · rintro ⟨i, hi, hxi⟩
      rw [hget i hi] at hxi
      split_ifs at hxi with h
      · rcases Finset.mem_insert.mp hxi with rfl | hx
        · exact ⟨Or.inl rfl, hwR⟩
        · have := hpart l (by omega) hx
          exact ⟨Or.inr (Finset.mem_sdiff.mp this).1, (Finset.mem_sdiff.mp this).2⟩
      · have := hpart i hi hxi
        exact ⟨Or.inr (Finset.mem_sdiff.mp this).1, (Finset.mem_sdiff.mp this).2⟩
  · rw [List.length_set]
    intro i hi j hj hij x hx y hy
    rw [hget i hi] at hx
    rw [hget j hj] at hy
    split_ifs at hx hy with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hij
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨fun h => hwP j hj (h ▸ hy), fun h => hclosed j h2 hj y hy h.symm⟩
      · exact hdisj l (by omega) j hj (by omega) x hx' y hy
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨fun h => hwP i hi (h ▸ hx), fun h => hclosed i h1 hi x hx h⟩
      · exact hdisj i hi l (by omega) (by omega) x hx y hy'
    · exact hdisj i hi j hj hij x hx y hy
  · rw [List.length_set]
    intro i hi
    by_cases h : i = l
    · rw [hget i hi, ite_eq_left h]
      exact induce_insert_connected (hpc l (by omega)) hul huw
    · rw [hget i hi, ite_eq_right h]
      exact hpc i hi
  · rw [List.length_set]
    intro i hi x hx y hy
    rw [hget i (by omega), ite_eq_right (by omega)] at hx
    refine hcl i hi x hx y ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩

/-- **A branch with `w ∈ R`.** Adding a vertex `w ∈ L \ D` adjacent to `D` to both `D` and `R`
keeps the invariant, with the same parts. -/
lemma WSState.addRes {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P) {u w : ℕ} (hu : u ∈ D) (hw : w ∈ G.lowDeg s \ D)
    (huw : G.adj.Adj u w) :
    WSState G s k v (insert w D) (insert w R) P := by
  obtain ⟨hRD, hDL, hvD, hconn, ⟨hcov, hdisj, hpc, hcl⟩, hPk⟩ := hS
  have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
  refine ⟨Finset.insert_subset_insert _ hRD, Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hDL,
    Finset.mem_insert_of_mem hvD, induce_insert_connected hconn hu huw,
    ⟨fun x => ?_, hdisj, hpc, ?_⟩, hPk⟩
  · rw [← hcov x]
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨rfl | hxD, hxw, hxR⟩
      · exact absurd rfl hxw
      · exact ⟨hxD, hxR⟩
    · rintro ⟨hxD, hxR⟩
      exact ⟨Or.inr hxD, fun h => hwD (h ▸ hxD), hxR⟩
  · intro i hi x hx y hy
    refine hcl i hi x hx y ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩

/-- **A branching of the second type, `w ∉ R`.** When no vertex of `D \ R` has a neighbour in
`L \ D` and `|P| < k`, adding a vertex `w ∈ L \ D` adjacent to `D` to `D` keeps the invariant,
with the new part `{w}`. -/
lemma WSState.addFree {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P)
    (hcl0 : ∀ x ∈ D \ R, ∀ y ∈ G.lowDeg s \ D, ¬ G.adj.Adj x y)
    {u w : ℕ} (hu : u ∈ D) (hw : w ∈ G.lowDeg s \ D) (huw : G.adj.Adj u w) (hPk : P.length < k) :
    WSState G s k v (insert w D) R (P ++ [{w}]) := by
  obtain ⟨hRD, hDL, hvD, hconn, ⟨hcov, hdisj, hpc, hcl⟩, _⟩ := hS
  have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
  have hwR : w ∉ R := fun h => hwD (hRD h)
  have hpart : ∀ i < P.length, P.getD i ∅ ⊆ D \ R := fun i hi x hx => (hcov x).mpr ⟨i, hi, hx⟩
  have hget : ∀ i < P.length + 1, (P ++ [{w}]).getD i ∅ =
      if i = P.length then {w} else P.getD i ∅ := fun i hi => getD_append_singleton hi
  refine ⟨hRD.trans (Finset.subset_insert _ _), Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hDL,
    Finset.mem_insert_of_mem hvD, induce_insert_connected hconn hu huw,
    ⟨fun x => ?_, ?_, ?_, ?_⟩, by simp; omega⟩
  · rw [List.length_append, List.length_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxD, hxR⟩
      · exact ⟨P.length, by omega, by rw [hget _ (by omega), ite_eq_left rfl]; simp⟩
      · obtain ⟨i, hi, hxi⟩ := (hcov x).mp (Finset.mem_sdiff.mpr ⟨hxD, hxR⟩)
        exact ⟨i, by omega, by rw [hget i (by omega), ite_eq_right (by omega)]; exact hxi⟩
    · rintro ⟨i, hi, hxi⟩
      rw [hget i hi] at hxi
      split_ifs at hxi with h
      · rw [Finset.mem_singleton] at hxi; subst hxi; exact ⟨Or.inl rfl, hwR⟩
      · have := hpart i (by omega) hxi
        exact ⟨Or.inr (Finset.mem_sdiff.mp this).1, (Finset.mem_sdiff.mp this).2⟩
  · rw [List.length_append, List.length_singleton]
    intro i hi j hj hij x hx y hy
    rw [hget i hi] at hx
    rw [hget j hj] at hy
    split_ifs at hx hy with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hij
    · rw [Finset.mem_singleton] at hx; subst hx
      have hyD := hpart j (by omega) hy
      exact ⟨fun h => hwD (h ▸ (Finset.mem_sdiff.mp hyD).1),
        fun h => hcl0 y hyD x hw h.symm⟩
    · rw [Finset.mem_singleton] at hy; subst hy
      have hxD := hpart i (by omega) hx
      exact ⟨fun h => hwD (h ▸ (Finset.mem_sdiff.mp hxD).1), hcl0 x hxD y hw⟩
    · exact hdisj i (by omega) j (by omega) hij x hx y hy
  · rw [List.length_append, List.length_singleton]
    intro i hi
    by_cases h : i = P.length
    · rw [hget i hi, ite_eq_left h]
      exact induce_singleton_connected G w
    · rw [hget i hi, ite_eq_right h]
      exact hpc i (by omega)
  · rw [List.length_append, List.length_singleton]
    intro i hi x hx y hy
    rw [hget i (by omega), ite_eq_right (by omega)] at hx
    refine hcl0 x (hpart i (by omega) hx) y ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩

/-- In a state, `G[D \ R]` has at most `|P|` components. -/
lemma WSState.card_components_le {G : Graph} {s k v : ℕ} {D R : Finset ℕ}
    {P : List (Finset ℕ)} (hS : WSState G s k v D R P) :
    Nat.card (G.adj.induce ((D \ R : Finset ℕ) : Set ℕ)).ConnectedComponent ≤ P.length :=
  card_components_le_of_cover P (fun x hx => (hS.2.2.2.2.1.1 x).mp hx)
    (fun i hi x hx => (hS.2.2.2.2.1.1 x).mpr ⟨i, hi, hx⟩) hS.2.2.2.2.1.2.2.1

/-- A state that is not cut off and in which no vertex of `D \ R` has a neighbour in `L \ D`
is itself a pair (Korhonen: "the pair `D', R'` itself satisfies" conditions 1–6). -/
lemma WSState.isWSPair {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P) (hDs : D.card < s) (hRk : R.card < k)
    (hcl0 : ∀ x ∈ D \ R, ∀ y ∈ G.lowDeg s \ D, ¬ G.adj.Adj x y) : IsWSPair G s k v D R :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hDs, hRk, hS.2.2.2.1, hS.card_components_le.trans hS.2.2.2.2.2, hcl0⟩

/-! ## The branches cover all pairs -/

/-- A pair `(D₂, R₂)` extends `(D, R)` when `D ⊆ D₂` and `R₂ ∩ D = R` (Korhonen: "`D ⊇ D'` and
`R ∩ D' = R'`"). -/
def WSExt (D R D₂ R₂ : Finset ℕ) : Prop :=
  D ⊆ D₂ ∧ R₂ ∩ D = R

/-- A pair extending `(D, R)` has `|D| < s` and `|R| < k`, so the calls with `|D| ≥ s` or
`|R| ≥ k` return no pair. -/
lemma wsExt_card {G : Graph} {s k v : ℕ} {D R D₂ R₂ : Finset ℕ} (hp : IsWSPair G s k v D₂ R₂)
    (he : WSExt D R D₂ R₂) : D.card < s ∧ R.card < k := by
  refine ⟨lt_of_le_of_lt (Finset.card_le_card he.1) hp.2.2.2.1, ?_⟩
  rw [← he.2]
  exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hp.2.2.2.2.1

/-- **The branching of the first type is forced**: if `u ∈ D \ R` has a neighbour `w ∈ L \ D`,
every pair extending `(D, R)` contains `w` (condition 6). -/
lemma wsExt_forced {G : Graph} {s k v : ℕ} {D R D₂ R₂ : Finset ℕ} (hp : IsWSPair G s k v D₂ R₂)
    (he : WSExt D R D₂ R₂) {u w : ℕ} (hu : u ∈ D \ R) (hw : w ∈ G.lowDeg s) (huw : G.adj.Adj u w) :
    w ∈ D₂ := by
  by_contra hwD
  have huR : u ∉ R₂ := fun h => (Finset.mem_sdiff.mp hu).2
    (he.2 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hu).1⟩)
  exact hp.2.2.2.2.2.2.2 u (Finset.mem_sdiff.mpr ⟨he.1 (Finset.mem_sdiff.mp hu).1, huR⟩) w
    (Finset.mem_sdiff.mpr ⟨hw, hwD⟩) huw

/-- A pair extending `(D, R)` that contains `w` extends one of the two children: `(D + w, R + w)`
when `w ∈ R₂`, and `(D + w, R)` otherwise. -/
lemma wsExt_insert {D R D₂ R₂ : Finset ℕ} (he : WSExt D R D₂ R₂) {w : ℕ} (hw : w ∈ D₂) :
    (w ∈ R₂ → WSExt (insert w D) (insert w R) D₂ R₂) ∧
      (w ∉ R₂ → WSExt (insert w D) R D₂ R₂) := by
  refine ⟨fun hwR => ⟨Finset.insert_subset hw he.1, ?_⟩,
    fun hwR => ⟨Finset.insert_subset hw he.1, ?_⟩⟩
  · rw [Finset.inter_insert_of_mem hwR, he.2]
  · rw [Finset.inter_insert_of_notMem hwR, he.2]

/-- A pair `(D₂, R₂)` extending `(D, R)` with `D₂ = D` is `(D, R)` itself. -/
lemma wsExt_eq {G : Graph} {s k v : ℕ} {D R D₂ R₂ : Finset ℕ} (hp : IsWSPair G s k v D₂ R₂)
    (he : WSExt D R D₂ R₂) (hD : D₂ = D) : R₂ = R := by
  rw [← he.2, ← hD, Finset.inter_eq_left.mpr hp.1]

/-- A pair `(D₂, R₂)` extending `(D, R)` with `D₂ ≠ D` contains a vertex `w ∈ N(D) ∩ L`
(Korhonen: "any desired pair `D, R` with `D ⊋ D'` must contain a vertex `w ∈ N(D') ∩ L`"). -/
lemma wsExt_exists_adj {G : Graph} {s k v : ℕ} {D R D₂ R₂ : Finset ℕ}
    (hp : IsWSPair G s k v D₂ R₂) (he : WSExt D R D₂ R₂) (hne : D₂ ≠ D) (hv : v ∈ D) :
    ∃ u ∈ D, ∃ w ∈ D₂, w ∉ D ∧ G.adj.Adj u w :=
  exists_adj_out_of_connected hp.2.2.2.2.2.1 he.1 (Ne.symm hne) hv

/-- **When `|P| = k`, the new vertex must go to `R`.** If no vertex of `D \ R` has a neighbour
in `L \ D`, then every part is a component of `G[D₂ \ R₂]` for any pair `(D₂, R₂)` extending
`(D, R)`, and a vertex `w ∈ D₂ \ D` outside `R₂` lies in yet another component. So such a `w`
exists only when `|P| < k` (Korhonen: "if the number of connected components of `G[D' \ R']` is
`k`, then if `w ∈ D \ R`, the number of connected components of `G[D \ R]` must be more than
`k`"). -/
lemma WSState.lt_of_ext_free {G : Graph} {s k v : ℕ} {D R : Finset ℕ} {P : List (Finset ℕ)}
    (hS : WSState G s k v D R P)
    (hcl0 : ∀ x ∈ D \ R, ∀ y ∈ G.lowDeg s \ D, ¬ G.adj.Adj x y)
    {D₂ R₂ : Finset ℕ} (hp : IsWSPair G s k v D₂ R₂) (he : WSExt D R D₂ R₂) {w : ℕ}
    (hwD₂ : w ∈ D₂) (hwD : w ∉ D) (hwR : w ∉ R₂) : P.length < k := by
  classical
  obtain ⟨hcov, hdisj, hpc, _⟩ := hS.2.2.2.2.1
  set U := D₂ \ R₂ with hU
  have hRR : R ⊆ R₂ := fun x hx => (Finset.mem_inter.mp (he.2.symm ▸ hx : x ∈ R₂ ∩ D)).1
  have hpart : ∀ i < P.length, P.getD i ∅ ⊆ D \ R := fun i hi x hx => (hcov x).mpr ⟨i, hi, hx⟩
  -- Each part is closed in `U`.
  have hclosed : ∀ i < P.length, ∀ x ∈ ((P.getD i ∅ : Finset ℕ) : Set ℕ),
      ∀ y ∈ (U : Set ℕ), G.adj.Adj x y → y ∈ ((P.getD i ∅ : Finset ℕ) : Set ℕ) := by
    intro i hi x hx y hy hxy
    rw [Finset.mem_coe] at hx hy ⊢
    have hxDR := hpart i hi hx
    have hyD₂ := (Finset.mem_sdiff.mp hy).1
    have hyD : y ∈ D := by
      by_contra hyD
      exact hcl0 x hxDR y (Finset.mem_sdiff.mpr ⟨hp.2.1 hyD₂, hyD⟩) hxy
    have hyR : y ∉ R := fun h => (Finset.mem_sdiff.mp hy).2 (hRR h)
    obtain ⟨j, hj, hyj⟩ := (hcov y).mp (Finset.mem_sdiff.mpr ⟨hyD, hyR⟩)
    by_cases hij : i = j
    · exact hij ▸ hyj
    · exact absurd hxy (hdisj i hi j hj hij x hx y hyj).2
  have hrep : ∀ i < P.length, (P.getD i ∅).Nonempty := fun i hi => by
    obtain ⟨⟨x, hx⟩⟩ := (hpc i hi).nonempty
    exact ⟨x, Finset.mem_coe.mp hx⟩
  choose! r hr using hrep
  have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨hwD₂, hwR⟩
  have hrU : ∀ i < P.length, r i ∈ U := fun i hi => by
    have h1 := hpart i hi (hr i hi)
    refine Finset.mem_sdiff.mpr ⟨he.1 (Finset.mem_sdiff.mp h1).1, fun h => ?_⟩
    exact (Finset.mem_sdiff.mp h1).2 (he.2 ▸ Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp h1).1⟩)
  let f : Fin (P.length + 1) → ℕ := fun i => if i.1 < P.length then r i.1 else w
  have hf : ∀ i, f i ∈ U := fun i => by
    simp only [f]
    split_ifs with h
    · exact hrU i.1 h
    · exact hwU
  have hnotin : ∀ i < P.length, ∀ j : Fin (P.length + 1), i ≠ j.1 → f j ∉ P.getD i ∅ := by
    intro i hi j hij hmem
    simp only [f] at hmem
    split_ifs at hmem with h
    · exact (hdisj i hi j.1 h hij (r j.1) hmem (r j.1) (hr j.1 h)).1 rfl
    · exact hwD (Finset.mem_sdiff.mp (hpart i hi hmem)).1
  have hcount := le_card_components (G := G) f hf (by
    intro i j hij hreach
    by_cases hi : i.1 < P.length
    · have := reach_mem_of_closed (hclosed i.1 hi) (hf i) (hf j)
        (by simp only [f, hi, ite_true]; exact Finset.mem_coe.mpr (hr i.1 hi)) hreach
      exact hnotin i.1 hi j (fun h => hij (Fin.ext h)) (Finset.mem_coe.mp this)
    · have hj : j.1 < P.length := by
        by_contra hj
        exact hij (Fin.ext (by omega))
      have := reach_mem_of_closed (hclosed j.1 hj) (hf j) (hf i)
        (by simp only [f, hj, ite_true]; exact Finset.mem_coe.mpr (hr j.1 hj)) hreach.symm
      exact hnotin j.1 hj i (fun h => hij (Fin.ext h.symm)) (Finset.mem_coe.mp this))
  have h6 : Nat.card (G.adj.induce (U : Set ℕ)).ConnectedComponent ≤ k := hp.2.2.2.2.2.2.1
  omega

/-! ## The size of the recursion tree -/

/-- The bound `(2s² + 2)^β (d + 1)^{β + 1}` on the size of the recursion tree of a call with
`d = s - |D'|` levels left and `β = 2k - |R'| - |P|` branchings of the second type or of the
first type into `R` left. -/
def wsTree (s d β : ℕ) : ℕ :=
  (2 * s * s + 2) ^ β * (d + 1) ^ (β + 1)

lemma one_le_wsTree (s d β : ℕ) : 1 ≤ wsTree s d β :=
  Nat.one_le_iff_ne_zero.mpr (by unfold wsTree; positivity)

lemma pow_add_two_ge (x n : ℕ) : x ^ (n + 2) + x ^ (n + 1) + 1 ≤ (x + 1) ^ (n + 2) := by
  induction n with
  | zero => simp only [Nat.zero_add, pow_one]; nlinarith
  | succ n ih =>
    have h1 : (x + 1) ^ (n + 1 + 2) = (x + 1) * (x + 1) ^ (n + 2) := by ring
    have h2 : x ^ (n + 1 + 2) = x * x ^ (n + 2) := by ring
    have h3 : x ^ (n + 1 + 1) = x ^ (n + 2) := by ring
    rw [h1, h2, h3]
    nlinarith [Nat.zero_le (x ^ (n + 1)), Nat.zero_le x]

/-- **The recurrence of a branching of the first type**: one call and two children, with `β` and
`β - 1`. -/
lemma wsTree_forced (s d : ℕ) {β : ℕ} (hβ : 1 ≤ β) :
    1 + wsTree s d β + wsTree s d (β - 1) ≤ wsTree s (d + 1) β := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + 1 := ⟨β - 1, by omega⟩
  unfold wsTree
  rw [Nat.add_sub_cancel]
  set M := 2 * s * s + 2
  have hM : 1 ≤ M := by omega
  have hp := pow_add_two_ge (d + 1) γ
  have hMγ : M ^ γ ≤ M ^ (γ + 1) := Nat.pow_le_pow_right hM (by omega)
  have hM1 : 1 ≤ M ^ (γ + 1) := Nat.one_le_pow _ _ hM
  calc 1 + M ^ (γ + 1) * (d + 1) ^ (γ + 1 + 1) + M ^ γ * (d + 1) ^ (γ + 1)
      ≤ M ^ (γ + 1) * 1 + M ^ (γ + 1) * (d + 1) ^ (γ + 2) + M ^ (γ + 1) * (d + 1) ^ (γ + 1) := by
        gcongr; omega
    _ = M ^ (γ + 1) * ((d + 1) ^ (γ + 2) + (d + 1) ^ (γ + 1) + 1) := by ring
    _ ≤ M ^ (γ + 1) * (d + 1 + 1) ^ (γ + 1 + 1) := Nat.mul_le_mul_left _ hp

/-- **The recurrence of a branching of the second type**: one call and at most `q ≤ 2s²`
children with `β - 1`. -/
lemma wsTree_free {s d β q : ℕ} (hβ : 1 ≤ β) (hq : q ≤ 2 * s * s) :
    1 + q * wsTree s d (β - 1) ≤ wsTree s (d + 1) β := by
  obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + 1 := ⟨β - 1, by omega⟩
  unfold wsTree
  rw [Nat.add_sub_cancel]
  set M := 2 * s * s + 2
  set X := M ^ γ * (d + 1) ^ (γ + 1)
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd : (d + 1) ^ (γ + 1) ≤ (d + 1 + 1) ^ (γ + 1 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : M * X ≤ M ^ (γ + 1) * (d + 1 + 1) ^ (γ + 1 + 1) := by
    rw [pow_succ, mul_comm (M ^ γ) M, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  have h2 : 1 + q * X ≤ M * X := by
    have : q * X ≤ (2 * s * s) * X := Nat.mul_le_mul_right _ hq
    have : M * X = (2 * s * s) * X + 2 * X := by simp only [M]; ring
    omega
  exact h2.trans h1

/-- The tree of the first calls is `s^{O(k)}`: `wsTree s (s - 1) (2k - 1) ≤ 4^k (s + 1)^{6k}`. -/
lemma wsTree_root_le {s k : ℕ} (hk : 1 ≤ k) :
    wsTree s (s - 1) (2 * k - 1) ≤ 4 ^ k * (s + 1) ^ (6 * k) := by
  unfold wsTree
  have hM : 2 * s * s + 2 ≤ 2 * (s + 1) ^ 2 := by nlinarith
  have h1 : (2 * s * s + 2) ^ (2 * k - 1) ≤ (2 * (s + 1) ^ 2) ^ (2 * k) :=
    (Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h2 : (s - 1 + 1) ^ (2 * k - 1 + 1) ≤ (s + 1) ^ (2 * k) := by
    rw [show 2 * k - 1 + 1 = 2 * k by omega]
    exact Nat.pow_le_pow_left (by omega) _
  have e : (2 * (s + 1) ^ 2) ^ (2 * k) * (s + 1) ^ (2 * k) = 4 ^ k * (s + 1) ^ (6 * k) := by
    rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num, mul_assoc,
      ← pow_add]
    congr 2; ring
  calc _ ≤ (2 * (s + 1) ^ 2) ^ (2 * k) * (s + 1) ^ (2 * k) := Nat.mul_le_mul h1 h2
    _ = _ := e

end MinorDecomp
