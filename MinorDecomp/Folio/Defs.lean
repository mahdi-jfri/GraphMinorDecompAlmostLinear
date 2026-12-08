module

public import MinorDecomp.Statement.Graph
public import Mathlib.Combinatorics.SimpleGraph.Maps
import MinorDecomp.Wram.FastArithHook

/-!
# Rows, models, folios, terminal partitions and named adjacencies

This file defines the rooted-minor objects of Section 14 ("Rooted minor models") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> Let `G` be a graph, let `X` be a set of its vertices called roots, and let `d` be a nonnegative
> integer. An *`X`-rooted graph* is a simple graph `P` together with a labelling `λ` assigning
> disjoint subsets of `X` to its vertices. For each vertex `v` of `P`, a rooted minor model assigns
> a disjoint nonempty connected branch set `B_v`, with `B_v ∩ X = λ(v)`; this exact intersection is
> the root-label requirement. The model also supplies a joining edge for every edge of `P`. The
> *detail* is the number of vertices of `P` with empty labels. Thus a pattern of detail at most `d`
> has at most `|X| + d` vertices. The *`(X, d)`-folio* consists of all such rooted graphs realized in
> `G`, up to isomorphism preserving the labels.

> A terminal partition is an edgeless rooted graph of detail zero with one vertex for each nonempty
> block. Unused terminals are included as singleton blocks.

> When the detail is zero, one can also construct a graph of computably bounded order that has the
> same adjacency relation on `X` and realizes the same disjoint terminal partitions on `X`.

## Representation choices

* **Rows and isomorphism classes.** A row (`Row X`) on a finite name set `X : Finset ℕ` has vertex
  set `Fin n`, a simple graph `graph : SimpleGraph (Fin n)`, and pairwise disjoint labels
  `label : Fin n → Finset ℕ` contained in `X`. Two rows on `X` are isomorphic fixing names
  (`RowIso`, equivalence relation `RowEquiv`) when there is a graph isomorphism between them that
  preserves every vertex's label. The quotient `RowClass X` is the type of isomorphism classes of
  rows on `X`. Because `detail` and `HasModel G` are invariant under name-fixing isomorphism, the
  detail-`d` folio `folio G X d : Set (RowClass X)` is the set of isomorphism classes of positive
  rows of detail at most `d`. Ordinary set equality `folio G₁ X d = folio G₂ X d` therefore holds
  precisely when `G₁` and `G₂` have the same positive rows of detail at most `d` up to isomorphism
  fixing names — matching the paper's meaning without needing a separate equivalence relation on
  folios.
* **Joining edges, parallel edges and loops.** In a model (`RowModel G R`) of a row `R` in
  `G : Graph`, the branch sets `branch u : Finset ℕ` are pairwise disjoint subsets of
  `{0, …, G.n - 1}` that are connected in `G` (`Graph.IsConnectedSet`, which includes nonemptiness)
  and satisfy `branch u ∩ X = R.label u`. For each edge `u ~ v` of `R.graph`, `has_join` asks for an
  edge copy `j : Fin G.m` of `G` joining some `a ∈ branch u` and `b ∈ branch v`. Because `R.graph`
  is simple (`u ≠ v`) and distinct branches are disjoint (`a ≠ b`), a loop in `G` can never serve as
  a joining edge (nor contribute to `Graph.adj`), while among parallel edges between `branch u` and
  `branch v`, any one edge copy suffices. Thus `has_join` is equivalent to `∃ a ∈ branch u,
  ∃ b ∈ branch v, G.adj.Adj a b`.
* **Terminal partitions.** Both views used in the paper are provided: an edgeless detail-zero row
  (`Row.IsTerminalPartition`, with `terminalFolio G X : Set (RowClass X)`), and a direct family of
  pairwise disjoint nonempty blocks in `X` (`TerminalPartition X`, with
  `TerminalPartition.Realizes` and `terminalPartitions G X`). In `MinorDecomp/Folio/Basic.lean`,
  the two are proved equivalent.
* **Renaming along terminal maps.** When pieces have their own vertex numbering `0, …, P.n - 1`
  attached at context terminals `S : Finset ℕ` via an injection `φ : ℕ → ℕ` on `S`, `Row.map` pushes
  rows on `S` forward to `S.image φ`, and `folioVia` / `terminalFolioVia` pull the folio of `P`
  back to `RowClass S` so two pieces on the same context terminals `S` have folios of the same type.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Rows and models -/

/-- A row on names `X` (Section 14): a finite simple graph `graph` on `Fin n` with pairwise
disjoint labels `label v ⊆ X`. -/
structure Row (X : Finset ℕ) where
  /-- The number of vertices of the pattern graph `P`. -/
  n : ℕ
  /-- The simple graph `P` on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- The label `λ(v) ⊆ X` of each vertex `v` of `P`. -/
  label : Fin n → Finset ℕ
  /-- Every label is contained in `X`. -/
  label_subset : ∀ v, label v ⊆ X
  /-- Distinct vertices have disjoint labels. -/
  label_disjoint : ∀ u v, u ≠ v → Disjoint (label u) (label v)

namespace Row

/-- The detail of a row (Section 14): "Its *detail* is the number of empty labels." -/
def detail {X : Finset ℕ} (R : Row X) : ℕ :=
  (Finset.univ.filter fun v : Fin R.n => R.label v = ∅).card

/-- A row is a terminal partition (Section 14, proof of Lemma 14.1): "A terminal partition is an
edgeless detail-zero row with one vertex per block." -/
def IsTerminalPartition {X : Finset ℕ} (R : Row X) : Prop :=
  R.graph = ⊥ ∧ R.detail = 0

end Row

/-- A model of a row `R` on names `X` in a graph `G` (Section 14): "A model has disjoint nonempty
connected branches `B_v` with `B_v ∩ X = λ(v)` and a joining edge for every edge of `P`."

Each branch is a finite subset of `{0, …, G.n - 1}` that is nonempty and connected in `G` via
`Graph.IsConnectedSet`. For every edge `u ~ v` of `R.graph`, any edge copy `j : Fin G.m` of `G`
with one end in `branch u` and the other in `branch v` serves as a joining edge; loops cannot join
disjoint branches, and parallel copies between two vertices are all valid witnesses. -/
structure RowModel (G : Graph) {X : Finset ℕ} (R : Row X) where
  /-- The branch set `B_v` of each vertex `v` of `R`. -/
  branch : Fin R.n → Finset ℕ
  /-- Every vertex of every branch is a vertex of `G`. -/
  branch_subset : ∀ u, ∀ v ∈ branch u, v < G.n
  /-- Each branch is nonempty and connected in `G`. -/
  branch_connected : ∀ u, G.IsConnectedSet (branch u)
  /-- Distinct branches are pairwise disjoint. -/
  branch_disjoint : ∀ u v, u ≠ v → Disjoint (branch u) (branch v)
  /-- Each branch intersects `X` in precisely its label `λ(v)`. -/
  branch_inter_names : ∀ u, branch u ∩ X = R.label u
  /-- Every edge of `R` has a joining edge copy in `G`. -/
  has_join : ∀ u v, R.graph.Adj u v →
    ∃ j : Fin G.m, ∃ a ∈ branch u, ∃ b ∈ branch v, Joins (G.edge j) a b

/-- A row `R` is *positive* in `G` (Section 14) when `G` contains a model of `R`. -/
def Row.HasModel (G : Graph) {X : Finset ℕ} (R : Row X) : Prop :=
  Nonempty (RowModel G R)

/-! ## Isomorphism fixing names and isomorphism classes -/

/-- An isomorphism between two rows on `X` fixing all names (Section 14): a graph isomorphism
between their simple graphs that preserves every vertex's label. -/
structure RowIso {X : Finset ℕ} (R₁ R₂ : Row X) where
  /-- The underlying isomorphism of simple graphs. -/
  toGraphIso : R₁.graph ≃g R₂.graph
  /-- The isomorphism preserves vertex labels. -/
  map_label : ∀ v, R₂.label (toGraphIso v) = R₁.label v

namespace RowIso

/-- The identity isomorphism on a row. -/
def refl {X : Finset ℕ} (R : Row X) : RowIso R R where
  toGraphIso := SimpleGraph.Iso.refl
  map_label _ := rfl

/-- The inverse of a name-fixing row isomorphism. -/
def symm {X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂) : RowIso R₂ R₁ where
  toGraphIso := e.toGraphIso.symm
  map_label v := by
    have h := e.map_label (e.toGraphIso.symm v)
    simpa using h.symm

/-- Composition of name-fixing row isomorphisms. -/
def trans {X : Finset ℕ} {R₁ R₂ R₃ : Row X} (e₁ : RowIso R₁ R₂) (e₂ : RowIso R₂ R₃) :
    RowIso R₁ R₃ where
  toGraphIso := e₁.toGraphIso.trans e₂.toGraphIso
  map_label v := by
    change R₃.label (e₂.toGraphIso (e₁.toGraphIso v)) = R₁.label v
    rw [e₂.map_label, e₁.map_label]

/-- Transport a model of `R₁` along a name-fixing isomorphism `R₁ ≃ R₂`. -/
def mapModel {G : Graph} {X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂)
    (M : RowModel G R₁) : RowModel G R₂ where
  branch w := M.branch (e.toGraphIso.symm w)
  branch_subset w v hv := M.branch_subset (e.toGraphIso.symm w) v hv
  branch_connected w := M.branch_connected (e.toGraphIso.symm w)
  branch_disjoint u v huv :=
    M.branch_disjoint _ _ fun h => huv (e.toGraphIso.symm.injective h)
  branch_inter_names w := by
    rw [M.branch_inter_names]
    exact e.symm.map_label w
  has_join u v huv := by
    have hadj : R₁.graph.Adj (e.toGraphIso.symm u) (e.toGraphIso.symm v) :=
      (e.toGraphIso.symm.map_rel_iff).2 huv
    exact M.has_join _ _ hadj

/-- Isomorphic rows have the same detail. -/
theorem detail_eq {X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂) :
    R₁.detail = R₂.detail := by
  unfold Row.detail
  refine Finset.card_bij (fun v _ => e.toGraphIso v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [e.map_label, hv]
  · intro u _ v _ h
    exact e.toGraphIso.injective h
  · intro w hw
    refine ⟨e.toGraphIso.symm w, ?_, e.toGraphIso.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← e.symm.map_label] at hw
    exact hw

/-- Being a terminal partition is invariant under name-fixing isomorphism. -/
theorem isTerminalPartition_iff {X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂) :
    R₁.IsTerminalPartition ↔ R₂.IsTerminalPartition := by
  constructor
  · rintro ⟨hbot, hdet⟩
    refine ⟨?_, by rw [← e.detail_eq, hdet]⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    let a := e.toGraphIso.symm u
    let b := e.toGraphIso.symm v
    have h1 : R₁.graph.Adj a b := (e.toGraphIso.symm.map_rel_iff).2 hadj
    rw [hbot] at h1
    exact h1
  · rintro ⟨hbot, hdet⟩
    refine ⟨?_, by rw [e.detail_eq, hdet]⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    let a := e.toGraphIso u
    let b := e.toGraphIso v
    have h2 : R₂.graph.Adj a b := (e.toGraphIso.map_rel_iff).2 hadj
    rw [hbot] at h2
    exact h2

/-- Having a model in `G` is invariant under name-fixing isomorphism. -/
theorem hasModel_iff {G : Graph} {X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂) :
    R₁.HasModel G ↔ R₂.HasModel G :=
  ⟨fun ⟨M⟩ => ⟨e.mapModel M⟩, fun ⟨M⟩ => ⟨e.symm.mapModel M⟩⟩

end RowIso

/-- Equivalence of rows on `X` up to isomorphism fixing names. -/
def RowEquiv {X : Finset ℕ} (R₁ R₂ : Row X) : Prop :=
  Nonempty (RowIso R₁ R₂)

/-- The setoid of rows on `X` modulo name-fixing isomorphism. -/
def rowSetoid (X : Finset ℕ) : Setoid (Row X) where
  r := RowEquiv
  iseqv :=
    ⟨fun R => ⟨RowIso.refl R⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of rows on `X` fixing names. -/
abbrev RowClass (X : Finset ℕ) : Type :=
  Quotient (rowSetoid X)

namespace RowClass

/-- The detail of an isomorphism class of rows. -/
def detail {X : Finset ℕ} : RowClass X → ℕ :=
  Quotient.lift Row.detail fun _ _ ⟨e⟩ => e.detail_eq

/-- Whether an isomorphism class of rows is a terminal partition (edgeless and detail zero). -/
def IsTerminalPartition {X : Finset ℕ} : RowClass X → Prop :=
  Quotient.lift Row.IsTerminalPartition fun _ _ ⟨e⟩ => propext e.isTerminalPartition_iff

/-- Whether an isomorphism class of rows is positive in `G` (admits a model in `G`). -/
def HasModel (G : Graph) {X : Finset ℕ} : RowClass X → Prop :=
  Quotient.lift (Row.HasModel G) fun _ _ ⟨e⟩ => propext e.hasModel_iff

end RowClass

/-! ## Folios, terminal partitions and named adjacencies -/

/-- The detail-`d` folio of `(G, X)` (Section 14): "The *folio* contains every positive row up to
the specified detail and isomorphism fixing names."

Represented as a set of isomorphism classes (`RowClass X`), so `folio G₁ X d = folio G₂ X d` means
literally that `G₁` and `G₂` have the same positive rows of detail at most `d` up to isomorphism
fixing names. -/
def folio (G : Graph) (X : Finset ℕ) (d : ℕ) : Set (RowClass X) :=
  {c | c.detail ≤ d ∧ c.HasModel G}

/-- The set of realized terminal partitions of `(G, X)`, viewed as edgeless detail-zero row classes
(Section 14, proof of Lemma 14.1). -/
def terminalFolio (G : Graph) (X : Finset ℕ) : Set (RowClass X) :=
  {c | c.IsTerminalPartition ∧ c.HasModel G}

/-- A terminal partition on names `X` (Section 2, Module contracts: "A terminal partition prescribes
which names each of several disjoint connected sets must contain"; Section 14, proof of Lemma 14.1:
"A terminal partition is an edgeless detail-zero row with one vertex per block"): a finite set of
pairwise disjoint nonempty blocks contained in `X`. Names in `X` not appearing in any block are
excluded (blocked) from all realizing branches. -/
structure TerminalPartition (X : Finset ℕ) where
  /-- The blocks of the partition. -/
  blocks : Finset (Finset ℕ)
  /-- Every block is contained in `X`. -/
  subset : ∀ b ∈ blocks, b ⊆ X
  /-- Every block is nonempty. -/
  nonempty : ∀ b ∈ blocks, b.Nonempty
  /-- Distinct blocks are pairwise disjoint. -/
  pairwiseDisjoint : (blocks : Set (Finset ℕ)).PairwiseDisjoint id

namespace TerminalPartition

/-- `G` realizes the terminal partition `P` on `X` when there are pairwise disjoint nonempty
connected vertex sets in `G`, one for each block `b ∈ P.blocks`, meeting `X` in precisely `b`. -/
def Realizes (G : Graph) {X : Finset ℕ} (P : TerminalPartition X) : Prop :=
  ∃ B : Finset ℕ → Finset ℕ,
    (∀ b ∈ P.blocks, ∀ v ∈ B b, v < G.n) ∧
    (∀ b ∈ P.blocks, G.IsConnectedSet (B b)) ∧
    (∀ b₁ ∈ P.blocks, ∀ b₂ ∈ P.blocks, b₁ ≠ b₂ → Disjoint (B b₁) (B b₂)) ∧
    (∀ b ∈ P.blocks, B b ∩ X = b)

end TerminalPartition

/-- The set of terminal partitions on `X` realized by `G`. -/
def terminalPartitions (G : Graph) (X : Finset ℕ) : Set (TerminalPartition X) :=
  {P | P.Realizes G}

/-! ## Renaming rows along an injective terminal map -/

namespace Row

/-- Push a row on names `S` forward along a function `φ` that is injective on `S`, producing a row
on `S.image φ`. Used when comparing a piece's folio under its internal vertex numbering with the
context's terminal names `S`. -/
def map {S : Finset ℕ} (R : Row S) (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) : Row (S.image φ) where
  n := R.n
  graph := R.graph
  label v := (R.label v).image φ
  label_subset v := Finset.image_subset_image (R.label_subset v)
  label_disjoint u v huv := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b, hb, hab⟩
    have heq : b = a := hφ (R.label_subset v hb) (R.label_subset u ha) hab
    subst heq
    exact Finset.disjoint_left.1 (R.label_disjoint u v huv) ha hb

end Row

/-- Push a name-fixing row isomorphism forward along an injection `φ` on `S`. -/
def RowIso.map {S : Finset ℕ} {R₁ R₂ : Row S} (e : RowIso R₁ R₂)
    (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) : RowIso (R₁.map φ hφ) (R₂.map φ hφ) where
  toGraphIso := e.toGraphIso
  map_label v := congrArg (Finset.image φ) (e.map_label v)

/-- Push a row isomorphism class on `S` forward along an injection `φ` on `S`. -/
def RowClass.map {S : Finset ℕ} (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) :
    RowClass S → RowClass (S.image φ) :=
  Quotient.map (fun R => R.map φ hφ) fun _ _ ⟨e⟩ => ⟨e.map φ hφ⟩

/-- The detail-`d` folio of `G` viewed on external terminal names `S` via an injection `φ` on `S`.
-/
def folioVia (G : Graph) (S : Finset ℕ) (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) (d : ℕ) :
    Set (RowClass S) :=
  {c | c.detail ≤ d ∧ (c.map φ hφ).HasModel G}

/-- The realized terminal partitions of `G` viewed on external terminal names `S` via an injection
`φ` on `S`. -/
def terminalFolioVia (G : Graph) (S : Finset ℕ) (φ : ℕ → ℕ) (hφ : Set.InjOn φ S) :
    Set (RowClass S) :=
  {c | c.IsTerminalPartition ∧ (c.map φ hφ).HasModel G}

end MinorDecomp
