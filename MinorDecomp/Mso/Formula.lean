module

public import MinorDecomp.Statement.Graph
public import Mathlib.Data.Fin.Tuple.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# MSO₂ logic on labelled graphs

This file defines monadic second-order logic with edge quantification (MSO₂) over finite
undirected graphs with finite vertex and edge labels, as used by `BagQuery` in Section 11
("Reading a witness on bounded-width graphs") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> Given bounded-width bags and a fixed MSO₂ formula, return the original vertex and edge sets of a
> satisfying assignment, or report a negative outcome. […] All queries here use undirected
> incidence and finite labels on vertices and edge copies.

The definitions cover:

* `LabelledGraph`: a `Graph` (`MinorDecomp/Statement/Graph.lean`) together with vertex and edge
  label lists. Edges are addressed by their edge numbers `0, …, m - 1`, so parallel edges and
  loops are naturally allowed ("edge copies").
* `Formula lv le nv ne nV nE`: typed de Bruijn syntax for MSO₂ formulas with `lv` vertex labels,
  `le` edge labels, `nv` free vertex variables, `ne` free edge variables, `nV` free vertex-set
  variables, and `nE` free edge-set variables. It includes vertex and edge equality, undirected
  incidence, vertex and edge labels, set membership, boolean connectives, and quantifiers over
  vertices, edges, vertex sets, and edge sets.
* `Assignment nV nE` and `Formula.Satisfies`: a query formula (`nv = 0`, `ne = 0`) has free
  vertex-set and edge-set variables, and a valid assignment assigns each one a subset of the
  vertices or edges of the graph.
* Tree decomposition width and flat-layout helpers (`WidthAtMost`, `bagTotalSize`, `bagOffsets`,
  `decompSize`) matching Section 4 ("The width is `max_t |B_t| - 1`").
-/

@[expose] public section

namespace MinorDecomp.Mso

/-! ## Labelled graphs and tree decomposition helpers -/

/-- A finite undirected graph (`MinorDecomp.Graph`) equipped with a label on each vertex and on
each edge copy (indexed by edge number). -/
structure LabelledGraph where
  /-- The underlying graph (loops and parallel edges allowed). -/
  graph : Graph
  /-- Vertex labels: `vLabel[v]` is the label of vertex `v`. -/
  vLabel : List ℕ
  /-- Edge labels: `eLabel[e]` is the label of edge number `e`. -/
  eLabel : List ℕ

namespace LabelledGraph

/-- `L` is a valid `(lv, le)`-labelled graph: the underlying graph is valid, each vertex has a
label in `{0, …, lv - 1}`, and each edge copy has a label in `{0, …, le - 1}`. -/
def IsValid (L : LabelledGraph) (lv le : ℕ) : Prop :=
  L.graph.IsValid ∧
  L.vLabel.length = L.graph.n ∧
  L.eLabel.length = L.graph.m ∧
  (∀ c ∈ L.vLabel, c < lv) ∧
  (∀ c ∈ L.eLabel, c < le)

/-- The label of vertex `v` when `v < L.vLabel.length`. -/
def vLabAt (L : LabelledGraph) (v : ℕ) (hv : v < L.vLabel.length) : ℕ :=
  L.vLabel[v]'hv

end LabelledGraph

/-- A tree decomposition `D` has width at most `k` when every bag has at most `k + 1` vertices
(Section 4: "The width is `max_t |B_t| - 1`"). -/
def WidthAtMost (D : TreeDecomp) (k : ℕ) : Prop :=
  ∀ t : Fin D.k, (D.bag t).card ≤ k + 1

/-- The sum of the lengths of the bag lists in `D`. -/
def bagTotalSize (D : TreeDecomp) : ℕ :=
  (D.bags.map List.length).sum

/-- The prefix-sum offsets of the flattened bag array of `D`: bag `t` occupies positions
`bagOffsets D[t]` through `bagOffsets D[t + 1] - 1` of `D.bags.flatten`. -/
def bagOffsets (D : TreeDecomp) : List ℕ :=
  (List.range (D.k + 1)).map fun i => ((D.bags.take i).map List.length).sum

/-- The represented size of a tree decomposition: its number of bags plus total bag entries. -/
def decompSize (D : TreeDecomp) : ℕ :=
  D.k + bagTotalSize D

theorem length_bagOffsets (D : TreeDecomp) : (bagOffsets D).length = D.k + 1 := by
  simp [bagOffsets]

theorem length_flatten_bags (D : TreeDecomp) : D.bags.flatten.length = bagTotalSize D := by
  simp [bagTotalSize, List.length_flatten]

theorem bagOffsets_getElem (D : TreeDecomp) {i : ℕ} (hi : i ≤ D.k) :
    (bagOffsets D)[i]'(by rw [length_bagOffsets]; omega) =
      ((D.bags.take i).map List.length).sum := by
  simp [bagOffsets]

theorem bagOffsets_last (D : TreeDecomp) :
    (bagOffsets D)[D.k]'(by rw [length_bagOffsets]; omega) = bagTotalSize D := by
  simp only [bagOffsets, bagTotalSize, TreeDecomp.k, List.getElem_map, List.getElem_range]
  rw [List.take_length]

/-! ## MSO₂ syntax -/

/-- MSO₂ formulas over graphs with `lv` vertex labels and `le` edge labels, with de Bruijn indices
for `nv` vertex variables, `ne` edge variables, `nV` vertex-set variables, and `nE` edge-set
variables. -/
inductive Formula (lv le : ℕ) : ℕ → ℕ → ℕ → ℕ → Type where
  /-- Equality of two vertex variables: `x = y`. -/
  | vEq {nv ne nV nE : ℕ} (x y : Fin nv) : Formula lv le nv ne nV nE
  /-- Equality of two edge variables: `e₁ = e₂`. -/
  | eEq {nv ne nV nE : ℕ} (e₁ e₂ : Fin ne) : Formula lv le nv ne nV nE
  /-- Undirected incidence: vertex `x` is an endpoint of edge `e`. -/
  | inc {nv ne nV nE : ℕ} (x : Fin nv) (e : Fin ne) : Formula lv le nv ne nV nE
  /-- Vertex label predicate: vertex `x` has label `c`. -/
  | vLab {nv ne nV nE : ℕ} (c : Fin lv) (x : Fin nv) : Formula lv le nv ne nV nE
  /-- Edge label predicate: edge `e` has label `c`. -/
  | eLab {nv ne nV nE : ℕ} (c : Fin le) (e : Fin ne) : Formula lv le nv ne nV nE
  /-- Vertex set membership: `x ∈ X`. -/
  | vMem {nv ne nV nE : ℕ} (x : Fin nv) (X : Fin nV) : Formula lv le nv ne nV nE
  /-- Edge set membership: `e ∈ Y`. -/
  | eMem {nv ne nV nE : ℕ} (e : Fin ne) (Y : Fin nE) : Formula lv le nv ne nV nE
  /-- Logical falsehood `⊥`. -/
  | bot {nv ne nV nE : ℕ} : Formula lv le nv ne nV nE
  /-- Negation `¬ φ`. -/
  | neg {nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV nE) : Formula lv le nv ne nV nE
  /-- Conjunction `φ ∧ ψ`. -/
  | and {nv ne nV nE : ℕ} (φ ψ : Formula lv le nv ne nV nE) : Formula lv le nv ne nV nE
  /-- Existential quantification over a vertex. -/
  | exV {nv ne nV nE : ℕ} (φ : Formula lv le (nv + 1) ne nV nE) : Formula lv le nv ne nV nE
  /-- Existential quantification over an edge copy. -/
  | exE {nv ne nV nE : ℕ} (φ : Formula lv le nv (ne + 1) nV nE) : Formula lv le nv ne nV nE
  /-- Existential quantification over a set of vertices. -/
  | exVS {nv ne nV nE : ℕ} (φ : Formula lv le nv ne (nV + 1) nE) : Formula lv le nv ne nV nE
  /-- Existential quantification over a set of edge copies. -/
  | exES {nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV (nE + 1)) : Formula lv le nv ne nV nE

namespace Formula

variable {lv le nv ne nV nE : ℕ}

/-- Logical truth `⊤`. -/
def top : Formula lv le nv ne nV nE := .neg .bot

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : Formula lv le nv ne nV nE) : Formula lv le nv ne nV nE :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Implication `φ → ψ`. -/
def imp (φ ψ : Formula lv le nv ne nV nE) : Formula lv le nv ne nV nE :=
  or (.neg φ) ψ

/-- Biconditional `φ ↔ ψ`. -/
def iff (φ ψ : Formula lv le nv ne nV nE) : Formula lv le nv ne nV nE :=
  .and (imp φ ψ) (imp ψ φ)

/-- Universal quantification over vertices. -/
def allV (φ : Formula lv le (nv + 1) ne nV nE) : Formula lv le nv ne nV nE :=
  .neg (.exV (.neg φ))

/-- Universal quantification over edge copies. -/
def allE (φ : Formula lv le nv (ne + 1) nV nE) : Formula lv le nv ne nV nE :=
  .neg (.exE (.neg φ))

/-- Universal quantification over vertex sets. -/
def allVS (φ : Formula lv le nv ne (nV + 1) nE) : Formula lv le nv ne nV nE :=
  .neg (.exVS (.neg φ))

/-- Vertex-set inclusion `X ⊆ Y`. -/
def vSubset (X Y : Fin nV) : Formula lv le nv ne nV nE :=
  allV (imp (.vMem 0 X) (.vMem 0 Y))

/-- Disjointness of two vertex sets `X ∩ Y = ∅`. -/
def vDisjoint (X Y : Fin nV) : Formula lv le nv ne nV nE :=
  allV (.neg (.and (.vMem 0 X) (.vMem 0 Y)))

/-- Disjointness of two edge sets `X ∩ Y = ∅`. -/
def eDisjoint (X Y : Fin nE) : Formula lv le nv ne nV nE :=
  allE (.neg (.and (.eMem 0 X) (.eMem 0 Y)))

/-- Adjacency of two vertex variables: `x ≠ y` and some edge is incident to both `x` and `y`. -/
def adj (x y : Fin nv) : Formula lv le nv ne nV nE :=
  .and (.neg (.vEq x y)) (.exE (.and (.inc x 0) (.inc y 0)))

/-- Number of AST nodes in a formula. -/
def size : {nv ne nV nE : ℕ} → Formula lv le nv ne nV nE → ℕ
  | _, _, _, _, .vEq _ _ | _, _, _, _, .eEq _ _ | _, _, _, _, .inc _ _
  | _, _, _, _, .vLab _ _ | _, _, _, _, .eLab _ _ | _, _, _, _, .vMem _ _
  | _, _, _, _, .eMem _ _ | _, _, _, _, .bot => 1
  | _, _, _, _, .neg φ | _, _, _, _, .exV φ | _, _, _, _, .exE φ
  | _, _, _, _, .exVS φ | _, _, _, _, .exES φ => φ.size + 1
  | _, _, _, _, .and φ ψ => φ.size + ψ.size + 1

/-- Quantifier depth of a formula. -/
def qDepth : {nv ne nV nE : ℕ} → Formula lv le nv ne nV nE → ℕ
  | _, _, _, _, .vEq _ _ | _, _, _, _, .eEq _ _ | _, _, _, _, .inc _ _
  | _, _, _, _, .vLab _ _ | _, _, _, _, .eLab _ _ | _, _, _, _, .vMem _ _
  | _, _, _, _, .eMem _ _ | _, _, _, _, .bot => 0
  | _, _, _, _, .neg φ => φ.qDepth
  | _, _, _, _, .and φ ψ => max φ.qDepth ψ.qDepth
  | _, _, _, _, .exV φ | _, _, _, _, .exE φ
  | _, _, _, _, .exVS φ | _, _, _, _, .exES φ => φ.qDepth + 1

/-- Prefix encoding of a formula body as a list of natural numbers. -/
def encodeBody : {nv ne nV nE : ℕ} → Formula lv le nv ne nV nE → List ℕ
  | _, _, _, _, .vEq x y => [0, x.1, y.1]
  | _, _, _, _, .eEq e₁ e₂ => [1, e₁.1, e₂.1]
  | _, _, _, _, .inc x e => [2, x.1, e.1]
  | _, _, _, _, .vLab c x => [3, c.1, x.1]
  | _, _, _, _, .eLab c e => [4, c.1, e.1]
  | _, _, _, _, .vMem x X => [5, x.1, X.1]
  | _, _, _, _, .eMem e Y => [6, e.1, Y.1]
  | _, _, _, _, .bot => [7]
  | _, _, _, _, .neg φ => 8 :: φ.encodeBody
  | _, _, _, _, .and φ ψ => 9 :: (φ.encodeBody ++ ψ.encodeBody)
  | _, _, _, _, .exV φ => 10 :: φ.encodeBody
  | _, _, _, _, .exE φ => 11 :: φ.encodeBody
  | _, _, _, _, .exVS φ => 12 :: φ.encodeBody
  | _, _, _, _, .exES φ => 13 :: φ.encodeBody

/-- Complete encoding of a formula together with its signature `(lv, le, nv, ne, nV, nE)`. -/
def encode (φ : Formula lv le nv ne nV nE) : List ℕ :=
  [lv, le, nv, ne, nV, nE] ++ φ.encodeBody

end Formula

/-! ## Environments, assignments, and semantics -/

/-- Variable environment interpreting `nv` vertex variables, `ne` edge variables, `nV` vertex-set
variables, and `nE` edge-set variables. -/
structure Env (nv ne nV nE : ℕ) where
  /-- Interpretation of vertex variables. -/
  v : Fin nv → ℕ
  /-- Interpretation of edge variables. -/
  e : Fin ne → ℕ
  /-- Interpretation of vertex-set variables. -/
  V : Fin nV → Finset ℕ
  /-- Interpretation of edge-set variables. -/
  E : Fin nE → Finset ℕ

namespace Env

variable {nv ne nV nE : ℕ}

/-- Extend an environment by binding vertex variable `0` to `u`. -/
def consV (u : ℕ) (ρ : Env nv ne nV nE) : Env (nv + 1) ne nV nE where
  v := Fin.cons u ρ.v
  e := ρ.e
  V := ρ.V
  E := ρ.E

/-- Extend an environment by binding edge variable `0` to `j`. -/
def consE (j : ℕ) (ρ : Env nv ne nV nE) : Env nv (ne + 1) nV nE where
  v := ρ.v
  e := Fin.cons j ρ.e
  V := ρ.V
  E := ρ.E

/-- Extend an environment by binding vertex-set variable `0` to `S`. -/
def consVS (S : Finset ℕ) (ρ : Env nv ne nV nE) : Env nv ne (nV + 1) nE where
  v := ρ.v
  e := ρ.e
  V := Fin.cons S ρ.V
  E := ρ.E

/-- Extend an environment by binding edge-set variable `0` to `S`. -/
def consES (S : Finset ℕ) (ρ : Env nv ne nV nE) : Env nv ne nV (nE + 1) where
  v := ρ.v
  e := ρ.e
  V := ρ.V
  E := Fin.cons S ρ.E

/-- All values in `ρ` lie in the vertex set `{0, …, G.n - 1}` and edge set `{0, …, G.m - 1}`. -/
def Valid (G : Graph) (ρ : Env nv ne nV nE) : Prop :=
  (∀ x, ρ.v x < G.n) ∧
  (∀ j, ρ.e j < G.m) ∧
  (∀ X, ρ.V X ⊆ Finset.range G.n) ∧
  (∀ Y, ρ.E Y ⊆ Finset.range G.m)

theorem Valid.consV {G : Graph} {ρ : Env nv ne nV nE} (hρ : ρ.Valid G) {u : ℕ} (hu : u < G.n) :
    (ρ.consV u).Valid G :=
  ⟨Fin.cases hu hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2⟩

theorem Valid.consE {G : Graph} {ρ : Env nv ne nV nE} (hρ : ρ.Valid G) {j : ℕ} (hj : j < G.m) :
    (ρ.consE j).Valid G :=
  ⟨hρ.1, Fin.cases hj hρ.2.1, hρ.2.2.1, hρ.2.2.2⟩

theorem Valid.consVS {G : Graph} {ρ : Env nv ne nV nE} (hρ : ρ.Valid G) {S : Finset ℕ}
    (hS : S ⊆ Finset.range G.n) : (ρ.consVS S).Valid G :=
  ⟨hρ.1, hρ.2.1, Fin.cases hS hρ.2.2.1, hρ.2.2.2⟩

theorem Valid.consES {G : Graph} {ρ : Env nv ne nV nE} (hρ : ρ.Valid G) {S : Finset ℕ}
    (hS : S ⊆ Finset.range G.m) : (ρ.consES S).Valid G :=
  ⟨hρ.1, hρ.2.1, hρ.2.2.1, Fin.cases hS hρ.2.2.2⟩

end Env

/-- An assignment to the free set variables of an MSO₂ query formula: `nV` vertex sets and `nE`
edge sets. -/
structure Assignment (nV nE : ℕ) where
  /-- Assigned vertex sets. -/
  vSets : Fin nV → Finset ℕ
  /-- Assigned edge sets. -/
  eSets : Fin nE → Finset ℕ

namespace Assignment

variable {nV nE : ℕ}

/-- Every element of every assigned vertex set is a vertex `< G.n`, and every element of every
assigned edge set is an edge number `< G.m`. -/
def Valid (G : Graph) (A : Assignment nV nE) : Prop :=
  (∀ i, A.vSets i ⊆ Finset.range G.n) ∧ (∀ j, A.eSets j ⊆ Finset.range G.m)

/-- Turn an assignment of free set variables into an `Env 0 0 nV nE`. -/
def toEnv (A : Assignment nV nE) : Env 0 0 nV nE where
  v := Fin.elim0
  e := Fin.elim0
  V := A.vSets
  E := A.eSets

theorem Valid.toEnv {G : Graph} {A : Assignment nV nE} (hA : A.Valid G) :
    A.toEnv.Valid G :=
  ⟨fun x => Fin.elim0 x, fun j => Fin.elim0 j, hA.1, hA.2⟩

end Assignment

namespace Formula

/-- Satisfaction of an MSO₂ formula `φ` on a labelled graph `L` under environment `ρ`. -/
def Sat {lv le : ℕ} (L : LabelledGraph) :
    {nv ne nV nE : ℕ} → Env nv ne nV nE → Formula lv le nv ne nV nE → Prop
  | _, _, _, _, ρ, .vEq x y => ρ.v x = ρ.v y
  | _, _, _, _, ρ, .eEq e₁ e₂ => ρ.e e₁ = ρ.e e₂
  | _, _, _, _, ρ, .inc x e =>
      ∃ h : ρ.e e < L.graph.m,
        (L.graph.edge ⟨ρ.e e, h⟩).1 = ρ.v x ∨ (L.graph.edge ⟨ρ.e e, h⟩).2 = ρ.v x
  | _, _, _, _, ρ, .vLab c x =>
      ∃ h : ρ.v x < L.vLabel.length, L.vLabel[ρ.v x]'h = c.1
  | _, _, _, _, ρ, .eLab c e =>
      ∃ h : ρ.e e < L.eLabel.length, L.eLabel[ρ.e e]'h = c.1
  | _, _, _, _, ρ, .vMem x X => ρ.v x ∈ ρ.V X
  | _, _, _, _, ρ, .eMem e Y => ρ.e e ∈ ρ.E Y
  | _, _, _, _, _, .bot => False
  | _, _, _, _, ρ, .neg φ => ¬ Sat L ρ φ
  | _, _, _, _, ρ, .and φ ψ => Sat L ρ φ ∧ Sat L ρ ψ
  | _, _, _, _, ρ, .exV φ => ∃ u < L.graph.n, Sat L (ρ.consV u) φ
  | _, _, _, _, ρ, .exE φ => ∃ j < L.graph.m, Sat L (ρ.consE j) φ
  | _, _, _, _, ρ, .exVS φ => ∃ S : Finset ℕ, S ⊆ Finset.range L.graph.n ∧ Sat L (ρ.consVS S) φ
  | _, _, _, _, ρ, .exES φ => ∃ S : Finset ℕ, S ⊆ Finset.range L.graph.m ∧ Sat L (ρ.consES S) φ

/-- A valid assignment `A` satisfies a query formula `φ` on a labelled graph `L`. -/
def Satisfies {lv le nV nE : ℕ} (L : LabelledGraph) (A : Assignment nV nE)
    (φ : Formula lv le 0 0 nV nE) : Prop :=
  A.Valid L.graph ∧ φ.Sat L A.toEnv

/-! ### Semantics of derived connectives and quantifiers -/

variable {lv le nv ne nV nE : ℕ} {L : LabelledGraph} {ρ : Env nv ne nV nE}

@[simp] theorem sat_top : (top : Formula lv le nv ne nV nE).Sat L ρ ↔ True := by
  simp [top, Sat]

@[simp] theorem sat_or (φ ψ : Formula lv le nv ne nV nE) :
    (or φ ψ).Sat L ρ ↔ φ.Sat L ρ ∨ ψ.Sat L ρ := by
  simp only [or, Sat]; tauto

@[simp] theorem sat_imp (φ ψ : Formula lv le nv ne nV nE) :
    (imp φ ψ).Sat L ρ ↔ (φ.Sat L ρ → ψ.Sat L ρ) := by
  simp only [imp, sat_or, Sat]; tauto

@[simp] theorem sat_iff (φ ψ : Formula lv le nv ne nV nE) :
    (iff φ ψ).Sat L ρ ↔ (φ.Sat L ρ ↔ ψ.Sat L ρ) := by
  simp only [iff, Sat, sat_imp]; tauto

@[simp] theorem sat_allV (φ : Formula lv le (nv + 1) ne nV nE) :
    (allV φ).Sat L ρ ↔ ∀ u < L.graph.n, φ.Sat L (ρ.consV u) := by
  simp [allV, Sat]

@[simp] theorem sat_allE (φ : Formula lv le nv (ne + 1) nV nE) :
    (allE φ).Sat L ρ ↔ ∀ j < L.graph.m, φ.Sat L (ρ.consE j) := by
  simp [allE, Sat]

@[simp] theorem sat_allVS (φ : Formula lv le nv ne (nV + 1) nE) :
    (allVS φ).Sat L ρ ↔ ∀ S : Finset ℕ, S ⊆ Finset.range L.graph.n → φ.Sat L (ρ.consVS S) := by
  simp [allVS, Sat]

theorem sat_vSubset {X Y : Fin nV} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vSubset X Y : Formula lv le nv ne nV nE).Sat L ρ ↔ ρ.V X ⊆ ρ.V Y := by
  simp only [vSubset, sat_allV, sat_imp, Sat, Env.consV, Fin.cons_zero]
  exact ⟨fun h u hu => h u (Finset.mem_range.mp (hX hu)) hu, fun h u _ hu => h hu⟩

theorem sat_vDisjoint {X Y : Fin nV} (hX : ρ.V X ⊆ Finset.range L.graph.n) :
    (vDisjoint X Y : Formula lv le nv ne nV nE).Sat L ρ ↔ Disjoint (ρ.V X) (ρ.V Y) := by
  simp only [vDisjoint, sat_allV, Sat, Env.consV, Fin.cons_zero, Finset.disjoint_left]
  exact ⟨fun h u hu hv => h u (Finset.mem_range.mp (hX hu)) ⟨hu, hv⟩,
    fun h u _ ⟨hu, hv⟩ => h hu hv⟩

theorem sat_eDisjoint {X Y : Fin nE} (hX : ρ.E X ⊆ Finset.range L.graph.m) :
    (eDisjoint X Y : Formula lv le nv ne nV nE).Sat L ρ ↔ Disjoint (ρ.E X) (ρ.E Y) := by
  simp only [eDisjoint, sat_allE, Sat, Env.consE, Fin.cons_zero, Finset.disjoint_left]
  exact ⟨fun h j hj hk => h j (Finset.mem_range.mp (hX hj)) ⟨hj, hk⟩,
    fun h j _ ⟨hj, hk⟩ => h hj hk⟩

theorem sat_adj {x y : Fin nv} :
    (adj x y : Formula lv le nv ne nV nE).Sat L ρ ↔ L.graph.adj.Adj (ρ.v x) (ρ.v y) := by
  simp only [adj, Sat, Env.consE, Fin.cons_zero, Graph.adj, Joins]
  constructor
  · rintro ⟨hne, j, hj, ⟨_, hx⟩, ⟨_, hy⟩⟩
    refine ⟨hne, L.graph.edge ⟨j, hj⟩, List.getElem_mem hj, ?_⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.symm.trans hy) hne
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact absurd (hx.symm.trans hy) hne
  · rintro ⟨hne, e, he, hjoin⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine ⟨hne, j, hj, ⟨hj, ?_⟩, ⟨hj, ?_⟩⟩
    · rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1

end Formula

end MinorDecomp.Mso
