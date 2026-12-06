module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Graph minor decomposition in almost-linear time: the statements to be proved

This file states Theorems 2.1 and 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, with every definition they use. It imports only Mathlib.

* `MinorDecomp.theorem_2_1`: Theorem 2.1. One deterministic program reads a finite simple graph
  `H` and a finite simple graph `G`, and returns an `H`-minor model, or when there is none a tree
  decomposition of bounded adhesion whose torsos have bounded order or an almost embedding in a
  surface where `H` does not embed, in time `O_H((N+2)^{1+o(1)})` and with output size
  `O_H(N+1)`.
* `MinorDecomp.theorem_2_2`: Theorem 2.2. One deterministic program reads `q ≥ 4` and a society
  `(G, Ω)`, and returns a crooked transaction of order `q` or a cylindrical rendition of depth at
  most `36q - 32`, in time `O_q((N+2)^{1+o(1)})`.

The definitions come from five files of the library, in this order: the machine of
`WordRAM/Model.lean` (of the WordRAM package), then `MinorDecomp/Statement/Graph.lean`,
`Surface.lean`, `Society.lean` and `Main.lean`. Each part below is one of these files without its
`module` line and imports, byte for byte, followed by `end`, which closes the section that the
part opens. `tools/gen_challenge.py` writes this file and checks that the parts are the library's
files. The file `Comparator/Solution.lean` proves the theorems about the library's definitions,
which have the same names, and `tools/check_challenge.lean` checks that the definitions of this
file and of the library are the same.
-/

-- The body of `WordRAM/Model.lean`.

/-!
# The machine model

A statement that an algorithm exists and runs within a time bound needs a model of computation.
This file is the model. It is the part of the library a reader must check to know what such a
statement says; everything else in the library is proved from it.

The model is a randomized word RAM. Programs are data, every step is counted, and every value is
a word.

* **Words.** A run has a word size `w`. Every value that the program computes or stores must be
  less than `2 ^ w`; an operation whose result does not fit stops the run with no answer. So
  memory addresses are also less than `2 ^ w`. The word size of a run on an input is
  `wordSize c input`, which is `c` times the number of bits needed to write the length of the
  input or any of its numbers. Each statement about running times picks its own constant `c`.
* **Unit cost.** Each operation on words costs one, whatever the values are, as in the standard
  word RAM of algorithm design. A log-cost RAM would charge `log n` for each operation instead.
* **Memory.** One global memory `ℕ → ℕ`, which starts with the input at addresses
  `0, …, len - 1` and zero elsewhere. A program writes its output at the start of memory.
* **Procedures.** A program is a list of procedures, and procedure 0 is the entry point. Each
  running procedure has its own registers, which start with the arguments of the call and zero
  elsewhere. A register is named by a constant in the program text, so each procedure uses a
  fixed number of registers, and a call costs as much as a constant-size stack frame.
* **Randomness.** A run reads an infinite sequence `ω : ℕ → Bool` of random bits. The statement
  `rand r` puts a random word into register `r`, made of the next `w` bits, at unit cost.
  Probabilities are taken for `ω` drawn from `coins`, under which the bits are independent and
  uniform, so each random word is uniform on `0, …, 2 ^ w - 1` and independent of the others.
  A program with no `rand` statement is deterministic (`Program.IsDeterministic`).

The semantics `exec` is a function with fuel. Fuel only bounds the depth of the evaluation, so
that the definition terminates; it does not limit the running time, which is the cost.
-/

@[expose] public section

namespace WordRAM

/-- Binary operations on words. Comparisons give 1 for true and 0 for false. Subtraction stops at
0, division by 0 gives 0, and the remainder of `a` by 0 is `a`, as for `ℕ` in Lean. The bitwise
operations and shifts are those of the standard word RAM. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation, before the check that it fits in a word. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b

/-- Expressions. `reg r` reads register `r` of the running procedure, and `load a` reads the
memory cell whose address is the value of `a`. -/
inductive Expr
  | const (k : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : BinOp) (a b : Expr)
  deriving Repr

/-- The number of operations in an expression. Evaluating it costs this much. -/
def Expr.size : Expr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .bin _ a b => a.size + b.size + 1

/-- The memory and the registers of the running procedure, and the position of the next random
bit to be read. -/
structure State where
  mem : ℕ → ℕ
  regs : ℕ → ℕ
  pos : ℕ

/-- The value of an expression at word size `w`, or `none` if a constant or the result of an
operation is not less than `2 ^ w`. Registers and memory hold only words, since everything stored
there passed this check or came from the input. -/
def Expr.eval (w : ℕ) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a => (a.eval w st).map st.mem
  | .bin op a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- The values of a list of expressions, or `none` if one of them has no value. -/
def evalArgs (w : ℕ) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.eval w st, evalArgs w st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The total size of a list of expressions. -/
def argsSize : List Expr → ℕ
  | [] => 0
  | e :: es => e.size + argsSize es

/-- Statements.
* `assign r e` puts the value of `e` in register `r`.
* `store a e` puts the value of `e` in the memory cell at the value of `a`.
* `rand r` puts the next random word in register `r` (see `readWord`).
* `cond e s t` runs `s` if `e` is nonzero and `t` otherwise.
* `loop e s` runs `s` while `e` is nonzero.
* `call r f args` runs procedure `f`. Its registers start with the values of `args` in
  registers `0, 1, …` and 0 everywhere else. Its return value goes to register `r`.
* `ret e` ends the running procedure with the value of `e`. A procedure that ends without
  `ret` returns 0. -/
inductive Stmt
  | nop
  | assign (r : ℕ) (e : Expr)
  | store (addr val : Expr)
  | rand (r : ℕ)
  | seq (s t : Stmt)
  | cond (e : Expr) (s t : Stmt)
  | loop (e : Expr) (body : Stmt)
  | call (r : ℕ) (f : ℕ) (args : List Expr)
  | ret (e : Expr)
  deriving Repr

/-- A program: the bodies of its procedures. Procedure 0 is the entry point. -/
structure Program where
  procs : List Stmt
  deriving Repr

/-- `s` contains no `rand` statement. -/
def Stmt.NoRand : Stmt → Prop
  | .rand _ => False
  | .seq s t => s.NoRand ∧ t.NoRand
  | .cond _ s t => s.NoRand ∧ t.NoRand
  | .loop _ body => body.NoRand
  | _ => True

/-- `p` is deterministic: none of its procedures contains a `rand` statement, so it never reads
the random bits. `Checks/StatementExamples.lean` proves that its runs are then the same for every
sequence of random bits (`runsTo_iff_of_isDeterministic`). -/
def Program.IsDeterministic (p : Program) : Prop :=
  ∀ s ∈ p.procs, s.NoRand

/-- The word whose binary digits are the `w` bits `ω pos, …, ω (pos + w - 1)`, lowest digit
first. It is less than `2 ^ w`. -/
def readWord (ω : ℕ → Bool) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => (if ω pos then 1 else 0) + 2 * readWord ω (pos + 1) w

/-- How a statement ended: normally, or by `ret` with a value. -/
inductive Outcome
  | normal
  | returned (v : ℕ)
  deriving DecidableEq, Repr

/-- Run statement `s` of program `p` from state `st`, at word size `w`, with random bits `ω`. The
result is how the statement ended, the new state, and the cost. Every statement costs one plus
the sizes of the expressions it evaluates, plus the costs of the statements it runs.

The result is `none` when a value does not fit in a word, when a call names a procedure that
does not exist, or when the run needs more than `fuel` levels of evaluation. Fuel bounds only the
depth of the evaluation, so that this function terminates: more fuel never changes a result
that is not `none`. -/
def exec (w : ℕ) (p : Program) (ω : ℕ → Bool) : ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1)
    | .seq s t =>
      match exec w p ω fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- The memory at the start of a run: the input at addresses `0, …, len - 1`, and zero
elsewhere. -/
def initMem (input : List ℕ) (a : ℕ) : ℕ :=
  input.getD a 0

/-- Run program `p` at word size `w` with random bits `ω` on `input`, by calling procedure 0 with
the length of the input as its argument. If procedure 0 returns `ℓ`, the output is the contents
of memory cells `0, …, ℓ - 1`. The result is the output and the total cost, or `none` as for
`exec`. -/
def run (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsTo w p input ω out cost`: at word size `w` and with random bits `ω`, program `p` halts
on `input` with output `out` after `cost` steps. -/
def RunsTo (w : ℕ) (p : Program) (input : List ℕ) (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ) :
    Prop :=
  ∃ fuel, run w p ω input fuel = some (out, cost)

/-- The word size for `input` with constant `c`: `c` times the number of bits of
`len + max + 2`, where `len` is the length of the input and `max` is its largest number. Every
number of the input, and every address of the input, is less than `2 ^ wordSize c input` when
`c ≥ 1`. -/
def wordSize (c : ℕ) (input : List ℕ) : ℕ :=
  c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)

/-- The distribution of the random bits: independent bits, each 0 or 1 with probability `1/2`. -/
noncomputable def coins : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ =>
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Bool)

end WordRAM

end

-- The body of `MinorDecomp/Statement/Graph.lean`.

/-!
# Graphs, minor models and tree decompositions

This file defines the graph notions in the statement of Theorem 2.1 of M. Hajiaghayi and
M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), Section 2.1 ("Main results") and Section 4 ("Definitions and data representation"):

> Let `G` be the input graph, and let `N` denote its number of vertices plus its number of edges,
> the adjacency-list input size.

> An `H`-model gives disjoint connected vertex sets for the vertices of `H` and an original
> joining edge for each edge of `H`.

> A tree decomposition consists of a tree `T` and a vertex set `B_t`, called a bag, for each node
> `t` of `T`. The bags cover all vertices. Some bag contains both ends of each edge. For each
> vertex, the bags containing it induce a connected subtree. For the empty graph use a single
> empty bag. […] For an edge `tt'` of `T`, the adhesion set is `B_t ∩ B_{t'}`. The largest
> adhesion-set size is the adhesion of the tree, zero for a single bag. The torso at `t` is
> `G[B_t]` with each incident adhesion set made into a clique. It includes the added clique edges
> even if these are absent from the input graph.

How the definitions read the paper:

* A graph is given as the input of the algorithm: vertices `0, …, n - 1` and a list of edges,
  each a pair of ends. Edge number `j` is `edges[j]`, so edges are numbered in input order, as in
  Section 4 ("Number vertices, edges and incidences in input order"). The paper reads the input as
  adjacency lists. A program builds them from the edge list in time `O(N)` (the adjacency arrays of
  `WordRAM/Std`), so the time bounds are the same. The decomposition
  input and the target `H` are simple (`Graph.IsSimple`): no loops and no two edges with the same
  ends. The input of the society algorithm may have loops and parallel edges (`Graph.IsValid`).
* `Graph.adj` is the simple graph on `ℕ` of the adjacencies, used for connectivity and torsos.
* A minor model (`MinorModel`) lists a branch set of vertices of `G` for each vertex of `H`, and
  for each edge of `H` the number of an edge of `G` that joins the two branch sets.
* A tree decomposition (`TreeDecomp`) lists the bag of each node `0, …, k - 1` and the edges of
  the tree, each once and none a loop. Its tree is the simple graph of these edges on `Fin k`, and
  Mathlib's `SimpleGraph.IsTree` asks it to be connected and acyclic, so `k ≥ 1`. The empty graph
  has a single empty bag, as Section 4 asks.
* The torso at a node (`TreeDecomp.torso`) has the bag as vertex set. Two vertices of the bag
  are adjacent when they are adjacent in `G`, or both lie in the bag of a neighbour of the node.

The file also fixes how graphs, models and decompositions are written as lists of words.
-/

@[expose] public section

namespace MinorDecomp

/-- The edge `e` joins `u` and `v`: its ends are `u` and `v`, in either order. -/
def Joins (e : ℕ × ℕ) (u v : ℕ) : Prop :=
  (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- A finite graph given by adjacency lists: vertices `0, …, n - 1` and a list of edges, each a
pair of ends. Edge number `j` is `edges[j]`. -/
structure Graph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges. Edge number `j` is `edges[j]`. -/
  edges : List (ℕ × ℕ)

namespace Graph

/-- The number of edges. -/
def m (G : Graph) : ℕ :=
  G.edges.length

/-- The input size `N = |V(G)| + |E(G)|` (Section 2.1). -/
def size (G : Graph) : ℕ :=
  G.n + G.m

/-- Edge number `j`. -/
def edge (G : Graph) (j : Fin G.m) : ℕ × ℕ :=
  G.edges[j.1]'j.2

/-- The ends of every edge are vertices. Loops and parallel edges are allowed. -/
def IsValid (G : Graph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n

/-- The graph is simple: its edges have ends among the vertices, no edge is a loop, and no two
edges have the same ends. -/
def IsSimple (G : Graph) : Prop :=
  G.IsValid ∧ (∀ e ∈ G.edges, e.1 ≠ e.2) ∧ (G.edges.map fun e => s(e.1, e.2)).Nodup

/-- The adjacency of `G`, as a simple graph on `ℕ`: `u` and `v` are adjacent when they are
distinct and some edge joins them. -/
def adj (G : Graph) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ G.edges, Joins e u v
  symm := ⟨fun _ _ ⟨h, e, he, hj⟩ => ⟨Ne.symm h, e, he, Or.symm hj⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The set `X` is connected in `G`: it is nonempty and the subgraph `G[X]` it induces is
connected. -/
def IsConnectedSet (G : Graph) (X : Set ℕ) : Prop :=
  (G.adj.induce X).Connected

end Graph

/-! ## Minor models -/

/-- An `H`-minor model in `G`: a branch set of vertices of `G` for each vertex of `H`
(`branch[x]` for vertex `x`), and for each edge of `H` the number of an edge of `G`
(`edge[j]` for edge number `j` of `H`). -/
structure MinorModel where
  /-- The branch set of vertex `x` of `H` is `branch[x]`. -/
  branch : List (List ℕ)
  /-- The edge of `G` for edge number `j` of `H` is edge number `edge[j]` of `G`. -/
  edge : List ℕ

namespace MinorModel

/-- The branch set of vertex `x` of `H`. -/
def branchSet (M : MinorModel) (x : ℕ) : Set ℕ :=
  {v | v ∈ M.branch.getD x []}

/-- `M` is an `H`-model in `G` (Section 4): the branch sets of the vertices of `H` are pairwise
disjoint, connected sets of vertices of `G`, and for each edge `xy` of `H` the chosen edge of `G`
has one end in the branch set of `x` and the other in the branch set of `y`. -/
def IsModel (H G : Graph) (M : MinorModel) : Prop :=
  M.branch.length = H.n ∧ M.edge.length = H.m ∧
  (∀ x < H.n, ∀ v ∈ M.branchSet x, v < G.n) ∧
  (∀ x < H.n, G.IsConnectedSet (M.branchSet x)) ∧
  (∀ x < H.n, ∀ y < H.n, x ≠ y → Disjoint (M.branchSet x) (M.branchSet y)) ∧
  ∀ j : Fin H.m, ∃ h : M.edge.getD j 0 < G.m,
    ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
      Joins (G.edge ⟨M.edge.getD j 0, h⟩) a b

end MinorModel

/-- `G` has an `H`-minor model, that is, `H` is a minor of `G`. -/
def Graph.HasMinor (H G : Graph) : Prop :=
  ∃ M : MinorModel, M.IsModel H G

/-! ## Tree decompositions and torsos -/

/-- A tree decomposition: the bag of each node `t = 0, …, k - 1` is `bags[t]`, and `treeEdges`
lists the edges of the tree, each a pair of nodes. -/
structure TreeDecomp where
  /-- The bag of node `t` is `bags[t]`. -/
  bags : List (List ℕ)
  /-- The edges of the tree, each a pair of nodes. -/
  treeEdges : List (ℕ × ℕ)

namespace TreeDecomp

/-- The number of nodes. -/
def k (D : TreeDecomp) : ℕ :=
  D.bags.length

/-- The bag `B_t` of node `t`. -/
def bag (D : TreeDecomp) (t : ℕ) : Finset ℕ :=
  (D.bags.getD t []).toFinset

/-- The tree, as a simple graph on the nodes. -/
def tree (D : TreeDecomp) : SimpleGraph (Fin D.k) where
  Adj s t := s ≠ t ∧ ∃ e ∈ D.treeEdges, Joins e s t
  symm := ⟨fun _ _ ⟨h, e, he, hj⟩ => ⟨Ne.symm h, e, he, Or.symm hj⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `D` is a tree decomposition of `G` (Section 4): the list of tree edges has no loop and no
edge twice, its tree is a tree, the empty graph has a single bag ("For the empty graph use a single
empty bag"), the bags cover all vertices of `G` and contain only vertices of `G`, some bag contains
both ends of each edge, and for each vertex the nodes whose bags contain it induce a connected
subtree. -/
def IsTreeDecomposition (G : Graph) (D : TreeDecomp) : Prop :=
  (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
  (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧ D.tree.IsTree ∧ (G.n = 0 → D.k = 1) ∧
  (∀ t : Fin D.k, ∀ v ∈ D.bag t, v < G.n) ∧
  (∀ v < G.n, ∃ t : Fin D.k, v ∈ D.bag t) ∧
  (∀ e ∈ G.edges, ∃ t : Fin D.k, e.1 ∈ D.bag t ∧ e.2 ∈ D.bag t) ∧
  ∀ v < G.n, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected

/-- The adhesion of `D` is at most `a`: every adhesion set `B_s ∩ B_t` on a tree edge `st` has
at most `a` vertices. -/
def AdhesionAtMost (D : TreeDecomp) (a : ℕ) : Prop :=
  ∀ s t : Fin D.k, D.tree.Adj s t → (D.bag s ∩ D.bag t).card ≤ a

/-- The torso at node `t` (Section 4): the graph on the bag `B_t` in which two distinct vertices
are adjacent when they are adjacent in `G`, or both lie in an adhesion set `B_t ∩ B_s` of a
neighbour `s` of `t`. Its vertex set is `D.bag t`. -/
def torso (G : Graph) (D : TreeDecomp) (t : Fin D.k) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u ∈ D.bag t ∧ v ∈ D.bag t ∧
    (G.adj.Adj u v ∨ ∃ s : Fin D.k, D.tree.Adj t s ∧ u ∈ D.bag s ∧ v ∈ D.bag s)
  symm := ⟨fun _ _ ⟨h, hu, hv, h'⟩ =>
    ⟨Ne.symm h, hv, hu, h'.imp G.adj.adj_symm fun ⟨s, hs, hu, hv⟩ => ⟨s, hs, hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

end TreeDecomp

/-! ## Words -/

/-- A list of words, written with its length first. -/
def encList (l : List ℕ) : List ℕ :=
  l.length :: l

/-- A list of lists of words, written with its length first, then each list with its length. -/
def encLists (ls : List (List ℕ)) : List ℕ :=
  ls.length :: ls.flatMap encList

/-- A list of pairs of words, written with its length first, then each pair. -/
def encPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.length :: ps.flatMap fun p => [p.1, p.2]

/-- The graph written as a list of words: `n`, `m`, then the ends of each edge in order. This is
the input of the decomposition algorithm. -/
def Graph.encode (G : Graph) : List ℕ :=
  G.n :: encPairs G.edges

/-- The model written as words: the branch sets, then the edge numbers. -/
def MinorModel.encode (M : MinorModel) : List ℕ :=
  encLists M.branch ++ encList M.edge

/-- The tree decomposition written as words: the bags, then the tree edges. -/
def TreeDecomp.encode (D : TreeDecomp) : List ℕ :=
  encLists D.bags ++ encPairs D.treeEdges

end MinorDecomp

end

-- The body of `MinorDecomp/Statement/Surface.lean`.

/-!
# Surfaces, almost embeddings and the decomposition

This file defines the surface notions in Theorem 2.1 of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), and the
output of the decomposition algorithm. Section 4 ("Definitions and data representation") reads:

> For a nonnegative integer `h`, a surface has Euler genus `2h` for `h` handles and `h` for `h`
> crosscaps. We use closed surfaces and surfaces obtained from them by removing open disks.

> For a graph `J`, let `b` denote the number of vortices in an almost embedding. The almost
> embedding supplies an apex set `A`, a surface `Σ`, and subgraphs `J_0, …, J_b` covering `J - A`.
> The base `J_0` is embedded without crossings. For each vortex index `i`, a closed disk meets the
> embedded base exactly in the vertices of `V(J_0) ∩ V(J_i)`. Write `Ω_i` for their supplied
> cyclic order on its boundary. The closed disks are pairwise disjoint, and so are the vortex
> graphs `J_i`. A path decomposition of each `J_i` has one bag per vertex in a linearization of
> `Ω_i`. The bag of a vertex contains it. All vertices satisfy the usual connected-occurrence
> condition. The bounds concern `|A|`, Euler genus, `b`, and maximum bag size [DFHT05, Definition
> 5.2].

## Surfaces as maps

A surface and a graph drawn in it are given combinatorially, as a *map*: a finite set of flags
with three permutations `τ₀, τ₁, τ₂` (`Map`). A flag stands for a vertex, an edge at it and a face
at both. `τ₀` changes the vertex, `τ₁` the edge and `τ₂` the face, keeping the other two. The
vertices of the map are the orbits of `⟨τ₁, τ₂⟩`, its edges the orbits of `⟨τ₀, τ₂⟩` (four
flags each) and its faces the orbits of `⟨τ₀, τ₁⟩`. A map whose three permutations are
involutions without fixed points, with `τ₀τ₂ = τ₂τ₀` without fixed points, and whose flags are
all connected (`Map.IsClosed`), is the map of a graph embedded in a closed connected surface with
every face an open disk. The surface has Euler characteristic `V - E + F` (`Map.eulerChar`; its
Euler genus is `2 - V + E - F`), and it is orientable exactly when the flags can be colored with
two colors so that each `τᵢ` changes the color (`Map.IsOrientable`). This is the standard
correspondence between maps and cellular embeddings (S. Lins, *Graph-encoded maps*, J. Combin.
Theory Ser. B 32 (1982); B. Mohar and C. Thomassen, *Graphs on Surfaces*, Section 3.3). By the
classification of surfaces, the Euler characteristic and orientability determine the surface.
Section 4 of the paper stores "each surface embedding and rendition as a closed cellular map,
given by a signed rotation system of a connected graph"; a signed rotation system and the flags of
a map describe the same map.

* **A graph embeds in a surface** (`Graph.EmbedsIn`) when it is a subgraph of the graph of a map
  of that surface. A graph embedded in a surface is a subgraph of a graph whose embedding has only
  open disks as faces (add edges and vertices), so this is the topological notion.
* **The base `J_0` embedded without crossings** is given by a map whose vertices are labeled
  (`BaseMap`): a labeled vertex is a vertex of `J_0`, and an edge marked *real* is the edge of
  `J_0` joining the labels of its ends. The other vertices and edges of the map are not part of
  `J_0`; they only cut the surface into disks. So `J_0` is read off from the map.
* **The closed disk of a vortex** is given by a face of the map whose boundary meets the vertices
  of `Ω_i` at corners in their cyclic order (`NodeMap.AppearsAround`). A closed disk inside that
  face, touching its boundary at these corners only, meets the base exactly in these vertices, in
  their order. The vortices use distinct faces, so their disks are pairwise disjoint (the vertices
  of distinct `Ω_i` are distinct, since the graphs `J_i` are disjoint). Conversely, the disks of an
  almost embedding give such a map: draw the boundary of each disk as a cycle through the vertices
  of its `Ω_i`, and add edges until every face is a disk.

The orientation of a disk boundary is not defined on a nonorientable surface, so the cyclic order
of a vortex is read in either direction.

## The decomposition

The torso of a node includes the edges added at its adhesions (Section 4). An almost embedding
covers all edges of the torso, added ones included. It does not mark which edges were added
("A torso drawing must also identify every edge added at an adhesion", Section 4): since `G` is
simple, an edge of the torso was added exactly when it is not an edge of `G`.

The output of the decomposition (`Decomposition`) is a tree decomposition, and for each node
either nothing (a torso of bounded order) or an almost embedding of its torso
(`AlmostEmbedding`). `Decomposition.IsValid H G β` says that it is a tree decomposition of `G` of
adhesion at most `β`, and that every torso has at most `β` vertices or has an almost embedding
with at most `β` apices, Euler genus at most `β`, at most `β` vortices and vortex bags of at most
`β` vertices, in a surface in which `H` does not embed. These are the bounds of an almost
embedding in Section 4, and Theorem 2.1 asks for all structural bounds to be computable functions
of `H`. The bound on the Euler genus also follows from the fact that `H` does not embed in the
surface, since every graph embeds in all surfaces of large enough Euler genus.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Maps -/

/-- A map: flags `0, …, F - 1` and three permutations `τ₀, τ₁, τ₂` of them. -/
structure Map where
  /-- The number of flags. -/
  F : ℕ
  /-- `τ₀`: the flag at the other vertex of the same edge and face. -/
  t0 : Fin F → Fin F
  /-- `τ₁`: the flag at the other edge of the same vertex and face. -/
  t1 : Fin F → Fin F
  /-- `τ₂`: the flag at the other face of the same vertex and edge. -/
  t2 : Fin F → Fin F

namespace Map

/-- One step `x → τᵢ x`, for any `i`. -/
def step (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t1 x ∨ y = M.t2 x

/-- One step that keeps the vertex: `x → τ₁ x` or `x → τ₂ x`. -/
def vStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t1 x ∨ y = M.t2 x

/-- One step that keeps the edge: `x → τ₀ x` or `x → τ₂ x`. -/
def eStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t2 x

/-- One step that keeps the face: `x → τ₀ x` or `x → τ₁ x`. -/
def fStep (M : Map) (x y : Fin M.F) : Prop :=
  y = M.t0 x ∨ y = M.t1 x

/-- The map is the map of a graph cellularly embedded in a closed connected surface: there is a
flag, `τ₀`, `τ₁`, `τ₂` are involutions without fixed points, `τ₀τ₂ = τ₂τ₀` has no fixed points,
and any two flags are joined by steps. -/
def IsClosed (M : Map) : Prop :=
  0 < M.F ∧
  (∀ x, M.t0 (M.t0 x) = x ∧ M.t1 (M.t1 x) = x ∧ M.t2 (M.t2 x) = x) ∧
  (∀ x, M.t0 x ≠ x ∧ M.t1 x ≠ x ∧ M.t2 x ≠ x) ∧
  (∀ x, M.t0 (M.t2 x) = M.t2 (M.t0 x) ∧ M.t0 x ≠ M.t2 x) ∧
  ∀ x y, Relation.EqvGen M.step x y

/-- The flags `x` and `y` are at the same vertex. -/
def SameVertex (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.vStep x = Quot.mk M.vStep y

/-- The flags `x` and `y` are on the same edge. -/
def SameEdge (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.eStep x = Quot.mk M.eStep y

/-- The flags `x` and `y` are in the same face. -/
def SameFace (M : Map) (x y : Fin M.F) : Prop :=
  Quot.mk M.fStep x = Quot.mk M.fStep y

/-- The Euler characteristic `V - E + F` of the surface: vertices, edges and faces are the
orbits of `⟨τ₁, τ₂⟩`, `⟨τ₀, τ₂⟩` and `⟨τ₀, τ₁⟩`. -/
noncomputable def eulerChar (M : Map) : ℤ :=
  (Nat.card (Quot M.vStep) : ℤ) - Nat.card (Quot M.eStep) + Nat.card (Quot M.fStep)

/-- The surface is orientable: the flags can be colored with two colors so that each of `τ₀`,
`τ₁`, `τ₂` changes the color. -/
def IsOrientable (M : Map) : Prop :=
  ∃ c : Fin M.F → Bool, ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x

/-- One corner forward along the boundary of a face: `τ₁τ₀`. -/
def faceStep (M : Map) (x : Fin M.F) : Fin M.F :=
  M.t1 (M.t0 x)

/-- The number of corners of the face of `x`: the period of `x` under `τ₁τ₀`. The corners of
the face, in order around it, are those of the flags `(τ₁τ₀)^j x` for `j` below this number. -/
noncomputable def faceLength (M : Map) (x : Fin M.F) : ℕ :=
  Function.minimalPeriod M.faceStep x

end Map

/-- The graph `H` embeds in the closed surface of Euler characteristic `χ` that is orientable
exactly when `o` holds: `H` is a subgraph of the graph of a map of that surface. Distinct
vertices of `H` go to distinct vertices of the map, distinct edges to distinct edges, and the
edge for `uv` joins the vertices for `u` and `v`. -/
def Graph.EmbedsIn (H : Graph) (χ : ℤ) (o : Prop) : Prop :=
  ∃ M : Map, M.IsClosed ∧ M.eulerChar = χ ∧ (M.IsOrientable ↔ o) ∧
    ∃ (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F),
      (∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v) ∧
      (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
      ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)

/-! ## Maps with labeled vertices -/

/-- A map whose vertices may carry labels: `lab x = some v` says that the vertex of flag `x` is
the vertex `v` of the graph, and `lab x = none` that it is an added vertex of the map. -/
structure NodeMap extends Map where
  /-- The label of the vertex of each flag. -/
  lab : Fin F → Option ℕ

namespace NodeMap

/-- The map is closed, the label is the same at all flags of a vertex, and distinct vertices of
the map have distinct labels. -/
def IsValid (M : NodeMap) : Prop :=
  M.IsClosed ∧ (∀ x, M.lab (M.t1 x) = M.lab x ∧ M.lab (M.t2 x) = M.lab x) ∧
  ∀ x y v, M.lab x = some v → M.lab y = some v → M.SameVertex x y

/-- The vertex `v` is a labeled vertex of the map. -/
def IsNode (M : NodeMap) (v : ℕ) : Prop :=
  ∃ x, M.lab x = some v

/-- The vertices `ω[0], ω[1], …` appear at distinct corners of the face of `x₀`, in this cyclic
order: for some flag `x` of that face, read in either direction, they are the labels of
`(τ₁τ₀)^{j₀} x, (τ₁τ₀)^{j₁} x, …` with `j₀ < j₁ < ⋯` below the number of corners. -/
def AppearsAround (M : NodeMap) (x₀ : Fin M.F) (ω : List ℕ) : Prop :=
  ∃ x, M.SameFace x₀ x ∧ ∃ pos : Fin ω.length → ℕ, StrictMono pos ∧
    (∀ i, pos i < M.faceLength x) ∧ ∀ i, M.lab (M.faceStep^[pos i] x) = some (ω[i]'i.2)

end NodeMap

/-- A map with labeled vertices and real edges: the map of the base `J_0` of an almost
embedding. `real x` says that the edge of flag `x` is an edge of `J_0`. -/
structure BaseMap extends NodeMap where
  /-- Whether the edge of each flag is an edge of the base. -/
  real : Fin F → Bool

namespace BaseMap

/-- The labels are valid, a real edge is real at all its flags, its ends are labeled vertices
with distinct labels, and distinct real edges join distinct pairs of labels. -/
def IsValid (M : BaseMap) : Prop :=
  M.toNodeMap.IsValid ∧ (∀ x, M.real (M.t0 x) = M.real x ∧ M.real (M.t2 x) = M.real x) ∧
  (∀ x, M.real x = true → M.lab x ≠ none ∧ M.lab (M.t0 x) ≠ none ∧ M.lab x ≠ M.lab (M.t0 x)) ∧
  ∀ x y, M.real x = true → M.real y = true →
    s(M.lab x, M.lab (M.t0 x)) = s(M.lab y, M.lab (M.t0 y)) → M.SameEdge x y

/-- `u` and `v` are adjacent in the base: some real edge has ends labeled `u` and `v`. -/
def BaseAdj (M : BaseMap) (u v : ℕ) : Prop :=
  ∃ x, M.real x = true ∧ M.lab x = some u ∧ M.lab (M.t0 x) = some v

end BaseMap

/-! ## Almost embeddings -/

/-- A vortex `J_i` of an almost embedding: the vertices `Ω_i` it shares with the base, in cyclic
order, its vertices and edges, a path decomposition with one bag per vertex of `Ω_i` (`bags[j]` for
`sites[j]`), and a flag of the face of the map that holds its closed disk. -/
structure Vortex where
  /-- The vertices of `Ω_i`, in their cyclic order. -/
  sites : List ℕ
  /-- The vertices of `J_i`. -/
  verts : List ℕ
  /-- The edges of `J_i`. -/
  edges : List (ℕ × ℕ)
  /-- The bag of `sites[j]` is `bags[j]`. -/
  bags : List (List ℕ)
  /-- A flag of the face that holds the closed disk of the vortex. -/
  face : ℕ

/-- The bags are a path decomposition of the vortex with one bag per vertex of `Ω_i`, in the order
of `Ω_i`: the bag of such a vertex contains it, the bags cover the vertices and edges of `J_i`, and
the bags containing a vertex are consecutive. -/
def Vortex.IsPathDecomposition (W : Vortex) : Prop :=
  W.bags.length = W.sites.length ∧
  (∀ j : Fin W.sites.length, W.sites[j]'j.2 ∈ W.bags.getD j []) ∧
  (∀ b ∈ W.bags, ∀ v ∈ b, v ∈ W.verts) ∧
  (∀ v ∈ W.verts, ∃ b ∈ W.bags, v ∈ b) ∧
  (∀ e ∈ W.edges, ∃ b ∈ W.bags, e.1 ∈ b ∧ e.2 ∈ b) ∧
  ∀ v i j l, i ≤ j → j ≤ l → v ∈ W.bags.getD i [] → v ∈ W.bags.getD l [] → v ∈ W.bags.getD j []

/-- An almost embedding: the apex set `A`, the map of the base `J_0` (which also gives the surface
`Σ`), and the vortices `J_1, …, J_b`. -/
structure AlmostEmbedding where
  /-- The apex set `A`. -/
  apex : List ℕ
  /-- The map of the base. -/
  map : BaseMap
  /-- The vortices. -/
  vortices : List Vortex

namespace AlmostEmbedding

/-- `E` is an almost embedding of the graph `J` with vertex set `V` (Section 4), in the surface of
its map: the apices are vertices of `J`; the base and the vortices are subgraphs of `J - A` that
cover it; the vortices are pairwise disjoint; the vertices of `Ω_i` of each vortex are distinct
and are the vertices it shares with the base; each vortex has a path decomposition with one bag
per vertex of `Ω_i`; and each vortex has its own face, around which the vertices of `Ω_i` appear in
their cyclic order. -/
def IsAlmostEmbedding (J : SimpleGraph ℕ) (V : Finset ℕ) (E : AlmostEmbedding) : Prop :=
  E.map.IsValid ∧
  (∀ a ∈ E.apex, a ∈ V) ∧
  (∀ v, E.map.IsNode v → v ∈ V ∧ v ∉ E.apex) ∧
  (∀ u v, E.map.BaseAdj u v → J.Adj u v) ∧
  (∀ W ∈ E.vortices, (∀ v ∈ W.verts, v ∈ V ∧ v ∉ E.apex) ∧
    ∀ e ∈ W.edges, e.1 ∈ W.verts ∧ e.2 ∈ W.verts ∧ J.Adj e.1 e.2) ∧
  (∀ v ∈ V, v ∉ E.apex → E.map.IsNode v ∨ ∃ W ∈ E.vortices, v ∈ W.verts) ∧
  (∀ u v, J.Adj u v → u ∉ E.apex → v ∉ E.apex →
    E.map.BaseAdj u v ∨ ∃ W ∈ E.vortices, ∃ e ∈ W.edges, Joins e u v) ∧
  (∀ i j : Fin E.vortices.length, i ≠ j →
    ∀ v ∈ (E.vortices[i]'i.2).verts, v ∉ (E.vortices[j]'j.2).verts) ∧
  (∀ W ∈ E.vortices, W.sites.Nodup ∧ ∀ v, v ∈ W.sites ↔ E.map.IsNode v ∧ v ∈ W.verts) ∧
  (∀ W ∈ E.vortices, W.IsPathDecomposition) ∧
  (∀ W ∈ E.vortices, ∃ h : W.face < E.map.F, E.map.AppearsAround ⟨W.face, h⟩ W.sites) ∧
  ∀ i j : Fin E.vortices.length, i ≠ j → ∀ (hi : (E.vortices[i]'i.2).face < E.map.F)
    (hj : (E.vortices[j]'j.2).face < E.map.F),
    ¬ E.map.SameFace ⟨(E.vortices[i]'i.2).face, hi⟩ ⟨(E.vortices[j]'j.2).face, hj⟩

/-- The bounds on an almost embedding (Section 4: "The bounds concern `|A|`, Euler genus, `b`,
and maximum bag size"): at most `β` apices, Euler genus `2 - χ` at most `β`, at most `β`
vortices, and vortex bags of at most `β` vertices. Distinct vortices use distinct faces, so the
list of vortices has no repetition. -/
def BoundedBy (E : AlmostEmbedding) (β : ℕ) : Prop :=
  E.apex.toFinset.card ≤ β ∧ 2 - E.map.eulerChar ≤ β ∧ E.vortices.length ≤ β ∧
    ∀ W ∈ E.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ β

end AlmostEmbedding

/-! ## The decomposition -/

/-- The output of the decomposition algorithm when it finds no minor model: a tree decomposition,
and for each node `t` either `none` (the torso has bounded order) or an almost embedding of the
torso at `t` (`embeddings[t]`). -/
structure Decomposition where
  /-- The tree decomposition. -/
  td : TreeDecomp
  /-- The almost embedding of the torso at node `t`, if any, is `embeddings[t]`. -/
  embeddings : List (Option AlmostEmbedding)

/-- `D` is a decomposition as in Theorem 2.1 (ii), with all bounds at most `β`: a tree
decomposition of `G` of adhesion at most `β` in which every torso has at most `β` vertices or has
an almost embedding within the bounds `β` (`AlmostEmbedding.BoundedBy`), in a surface in which `H`
does not embed. -/
def Decomposition.IsValid (H G : Graph) (β : ℕ) (D : Decomposition) : Prop :=
  D.td.IsTreeDecomposition G ∧ D.td.AdhesionAtMost β ∧ D.embeddings.length = D.td.k ∧
  ∀ t : Fin D.td.k, match D.embeddings.getD t none with
    | none => (D.td.bag t).card ≤ β
    | some E => E.IsAlmostEmbedding (D.td.torso G t) (D.td.bag t) ∧ E.BoundedBy β ∧
        ¬ H.EmbedsIn E.map.eulerChar E.map.IsOrientable

/-! ## Words -/

/-- The map written as words: `F`, then `τ₀`, `τ₁` and `τ₂` as lists of flags. -/
def Map.encode (M : Map) : List ℕ :=
  M.F :: (List.ofFn fun x => (M.t0 x : ℕ)) ++ (List.ofFn fun x => (M.t1 x : ℕ)) ++
    List.ofFn fun x => (M.t2 x : ℕ)

/-- A label as a word: `0` for no label, `v + 1` for the label `v`. -/
def labCode : Option ℕ → ℕ
  | some v => v + 1
  | none => 0

/-- The map with labels written as words: the map, then the label of each flag. -/
def NodeMap.encode (M : NodeMap) : List ℕ :=
  M.toMap.encode ++ List.ofFn fun x => labCode (M.lab x)

/-- The base map written as words: the map with labels, then `1` for each flag of a real edge
and `0` for the others. -/
def BaseMap.encode (M : BaseMap) : List ℕ :=
  M.toNodeMap.encode ++ List.ofFn fun x => (M.real x).toNat

/-- The vortex written as words: the vertices of `Ω_i`, its vertices, edges and bags, and the
flag of its face. -/
def Vortex.encode (W : Vortex) : List ℕ :=
  encList W.sites ++ encList W.verts ++ encPairs W.edges ++ encLists W.bags ++ [W.face]

/-- The almost embedding written as words: the apices, the base map, then the vortices. -/
def AlmostEmbedding.encode (E : AlmostEmbedding) : List ℕ :=
  encList E.apex ++ E.map.encode ++ E.vortices.length :: E.vortices.flatMap Vortex.encode

/-- The decomposition written as words: the tree decomposition, then for each node `0` (no almost
embedding) or `1` followed by its almost embedding. -/
def Decomposition.encode (D : Decomposition) : List ℕ :=
  D.td.encode ++ D.embeddings.length :: D.embeddings.flatMap fun
    | none => [0]
    | some E => 1 :: E.encode

/-- `out` is a correct answer of the decomposition algorithm for the target `H` on `G`, with all
structural bounds at most `β` (Theorem 2.1). Either `out` is `0` followed by an `H`-minor model in
`G`, or `G` has no `H`-minor model and `out` is `1` followed by a decomposition as in (ii). -/
def IsDecompositionAnswer (H G : Graph) (β : ℕ) (out : List ℕ) : Prop :=
  (∃ M : MinorModel, M.IsModel H G ∧ out = 0 :: M.encode) ∨
  (¬ H.HasMinor G ∧ ∃ D : Decomposition, D.IsValid H G β ∧ out = 1 :: D.encode)

end MinorDecomp

end

-- The body of `MinorDecomp/Statement/Society.lean`.

/-!
# Societies, crooked transactions and cylindrical renditions

This file defines the notions in Theorem 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026). Section 2.1 ("Main results")
reads:

> A society `(G,Ω)` consists of a graph and a cyclic order `Ω` on a subset of its vertices. An
> `Ω`-path has distinct ends in `Ω` and no internal vertex there. A transaction is a family of
> disjoint `Ω`-paths between two disjoint intervals of `Ω`. Its order is its number of paths. It
> is crooked if no path has consecutive ends in the cyclic order of all transaction ends. A
> rendition describes the graph in a surface using cell disks, with all crossings confined to
> cells and distinct cells meeting only at boundary vertices. A cell incident with at least four
> boundary vertices is a vortex. A cylindrical rendition is a disk rendition with one
> distinguished cell and no other vortex. Its depth is the maximum transaction order in its
> vortex, with respect to that cell's boundary order, and is zero if it has no vortex.

and Section 4 ("Cells and renditions"):

> A surface decomposition consists of a drawing, possibly with crossings, and cell disks as in
> [TW24, Definition 12]. Their boundaries meet the drawing only at vertices, called nodes.
> Distinct disks meet only at common nodes. Each edge interior belongs to one disk. Each node
> denotes a different graph vertex. A cell keeps its own vertex and edge lists, so even a cell with
> three nodes can contain a nonplanar graph. Its attachment vertices are its boundary nodes, in
> their cyclic order.
>
> On a surface with one boundary component, the drawing is a rendition of a society `(G,Ω)` if the
> nodes on that component are precisely the vertices of `Ω` in their given order. The society of
> each vortex uses its attachment vertices in cyclic order. A society's depth is its largest
> transaction order, or zero if there is none.

How the definitions read the paper:

* A society (`Society`) is a graph, which may have loops and parallel edges, with a list of
  distinct vertices, the cyclic order `Ω` (`sites`).
* A path (`Path`) lists its vertices and the numbers of its edges, so that parallel edges are
  told apart. An interval of `Ω` (`IsSegment`) is a set of cyclically consecutive vertices of `Ω`.
* `Transaction.IsTransactionIn G V E Ω` is a transaction of the society on `Ω` in the subgraph of
  `G` with vertices `V` and edge numbers `E`: disjoint `Ω`-paths, each with one end in each of two
  disjoint intervals. For the society itself, `V` and `E` are all vertices and edges; for a
  vortex they are the vertices and edges of the cell.
* A transaction is crooked (`Transaction.IsCrooked`) when the two ends of no path are
  consecutive among all the ends, in the cyclic order of `Ω`. This is the crooked transaction of
  [TW24, Section 2.1] and [KTW, Section 3], which have no peripheral path: no interval contains
  both ends of one path and no end of another path. The paper's list of crooked bijections ("Paths
  on allowed pairs", Section 11.4) uses the same reading.
* A rendition in a disk (`Rendition`) is given, as the almost embeddings of
  `MinorDecomp/Statement/Surface.lean`, by a map of the sphere whose labeled vertices are the
  nodes. One face holds the outside of the disk, and its boundary meets the vertices of `Ω` at
  corners in the order of `Ω`. Each cell has its own face, whose boundary meets the attachment
  vertices of the cell at corners in their cyclic order, and lists its vertices and edges. A closed
  disk in the outer face touching its boundary at the vertices of `Ω` only is the outside of the
  disk `Δ` of the rendition; a closed disk in the face of a cell touching it at the attachment
  vertices only is the cell. The graph of the cell is drawn in its disk, with crossings. The cells
  follow [TW24, Definition 12] ([KTW, Definition 2.4]): the disks have disjoint interiors, their
  boundaries meet the drawing only in vertices, two disks meet only in vertices, and every edge
  lies inside one disk. The nodes are the vertices outside the interiors of all disks, so a node
  may lie in no cell. So every edge is in exactly one cell, every vertex that is not a node is in
  some cell, and a vertex that is a node, or lies in two cells, is an attachment vertex of each
  cell that contains it. Conversely, a rendition gives such a map: draw the boundary of each cell
  and of `Δ` as a cycle through its nodes, and add edges until every face is a disk.
* A rendition is cylindrical (`Rendition.IsCylindrical`) when every cell other than the
  distinguished cell `center` has at most three attachment vertices. Its depth is at most `d`
  (`Rendition.DepthAtMost`) when every transaction of the society of a vortex, on its attachment
  vertices, has order at most `d`.

The file also fixes how societies, transactions and renditions are written as words.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Societies and transactions -/

/-- A society `(G, Ω)`: a graph and a list of distinct vertices, in their cyclic order `Ω`. -/
structure Society where
  /-- The graph `G`. -/
  graph : Graph
  /-- The vertices of `Ω`, in their cyclic order. -/
  sites : List ℕ

namespace Society

/-- The graph is valid (loops and parallel edges are allowed), and the vertices of `Ω` are
distinct vertices of the graph. -/
def IsValid (S : Society) : Prop :=
  S.graph.IsValid ∧ S.sites.Nodup ∧ ∀ v ∈ S.sites, v < S.graph.n

/-- The input size `N = |V(G)| + |E(G)|`. -/
def size (S : Society) : ℕ :=
  S.graph.size

/-- The society written as words: the graph, then the vertices of `Ω`. This is the input of the
society algorithm. -/
def encode (S : Society) : List ℕ :=
  S.graph.encode ++ encList S.sites

end Society

/-- A path: its vertices in order, and the number of the edge between each two consecutive
vertices. -/
structure Path where
  /-- The vertices, in order. -/
  verts : List ℕ
  /-- `edges[i]` is the number of the edge from `verts[i]` to `verts[i + 1]`. -/
  edges : List ℕ

namespace Path

/-- The first end. -/
def first (P : Path) : ℕ :=
  P.verts.headD 0

/-- The last end. -/
def last (P : Path) : ℕ :=
  P.verts.getLastD 0

/-- The internal vertices: all but the two ends. -/
def inner (P : Path) : List ℕ :=
  P.verts.tail.dropLast

/-- `P` is a path in the subgraph of `G` with vertices `V` and edge numbers `E`: its vertices are
distinct and in `V`, and each of its edges is an edge of `G` in `E` joining the two consecutive
vertices. -/
def IsPathIn (G : Graph) (V E : Set ℕ) (P : Path) : Prop :=
  P.verts ≠ [] ∧ P.verts.Nodup ∧ P.edges.length + 1 = P.verts.length ∧ (∀ v ∈ P.verts, v ∈ V) ∧
  ∀ i : Fin P.edges.length, ∃ h : P.edges[i]'i.2 < G.m, P.edges[i]'i.2 ∈ E ∧
    Joins (G.edge ⟨P.edges[i]'i.2, h⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)

end Path

/-- `A` is an interval of the cyclic order `Ω`: a set of cyclically consecutive vertices of `Ω`. -/
def IsSegment (Ω : List ℕ) (A : Set ℕ) : Prop :=
  ∃ i len, len ≤ Ω.length ∧ A = {v | ∃ j < len, Ω.getD ((i + j) % Ω.length) 0 = v}

/-- A transaction: a list of paths. -/
structure Transaction where
  /-- The paths. -/
  paths : List Path

namespace Transaction

/-- `T` is a transaction of the society on `Ω` in the subgraph of `G` with vertices `V` and edge
numbers `E`: its paths are pairwise disjoint paths of the subgraph, with internal vertices outside
`Ω` (`Ω`-paths), and for two disjoint intervals `A` and `B` of `Ω`, each path has one end in `A`
and the other in `B`. Its order is the number of its paths. -/
def IsTransactionIn (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (T : Transaction) : Prop :=
  (∀ P ∈ T.paths, P.IsPathIn G V E ∧ ∀ v ∈ P.inner, v ∉ Ω) ∧
  (∀ i j : Fin T.paths.length, i ≠ j → ∀ v ∈ (T.paths[i]'i.2).verts, v ∉ (T.paths[j]'j.2).verts) ∧
  ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
    ∀ P ∈ T.paths, (P.first ∈ A ∧ P.last ∈ B) ∨ (P.first ∈ B ∧ P.last ∈ A)

/-- `T` is a transaction of the society `S`. -/
def IsTransaction (S : Society) (T : Transaction) : Prop :=
  T.IsTransactionIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} S.sites

/-- The ends of all paths. -/
def ends (T : Transaction) : List ℕ :=
  T.paths.flatMap fun P => [P.first, P.last]

end Transaction

/-- Going forward from position `i` to position `j` of a cyclic order, position `k` is passed
strictly between them. -/
def CyclicBetween (i j k : ℕ) : Prop :=
  if i < j then i < k ∧ k < j else i < k ∨ k < j

/-- `x` and `y` are consecutive among the vertices `ends`, in the cyclic order `Ω`: going around
`Ω` from one of them to the other, in one of the two directions, passes no vertex of `ends`. -/
def ConsecutiveIn (Ω ends : List ℕ) (x y : ℕ) : Prop :=
  (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z)) ∨
  (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf y) (Ω.idxOf x) (Ω.idxOf z))

/-- The transaction is crooked: no path has two ends that are consecutive among the ends of all
paths, in the cyclic order `Ω`. -/
def Transaction.IsCrooked (Ω : List ℕ) (T : Transaction) : Prop :=
  ∀ P ∈ T.paths, ¬ ConsecutiveIn Ω T.ends P.first P.last

/-! ## Renditions -/

/-- A cell of a rendition: its attachment vertices in their cyclic order, its vertices and the
numbers of its edges, and a flag of the face of the map that holds it. -/
structure Cell where
  /-- The attachment vertices, in their cyclic order. -/
  ports : List ℕ
  /-- The vertices of the cell, attachment vertices included. -/
  verts : List ℕ
  /-- The numbers of the edges of the cell. -/
  edges : List ℕ
  /-- A flag of the face that holds the cell. -/
  face : ℕ

/-- A rendition in a disk: a map of the sphere whose labeled vertices are the nodes, a flag of
the face that holds the outside of the disk, the cells, and the distinguished cell `center`. -/
structure Rendition where
  /-- The map, with the nodes as labels. -/
  map : NodeMap
  /-- A flag of the face that holds the outside of the disk. -/
  outer : ℕ
  /-- The cells. -/
  cells : List Cell
  /-- The distinguished cell of a cylindrical rendition. -/
  center : ℕ

namespace Rendition

/-- `R` is a rendition of the society `S` in a disk (Section 4): the map is a map of the sphere
whose labels are vertices of `G`; the vertices of `Ω` appear in their order around the outer face;
each cell has distinct attachment vertices that appear in their order around its own face,
different from the outer face and from the faces of the other cells; every edge of `G` is in
exactly one cell, together with its ends; every vertex of `G` is a node or is in some cell; a node
in a cell is an attachment vertex of it; and a vertex in two cells is a node. -/
def IsRendition (S : Society) (R : Rendition) : Prop :=
  R.map.IsValid ∧ R.map.eulerChar = 2 ∧ (∀ v, R.map.IsNode v → v < S.graph.n) ∧
  (∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ S.sites) ∧
  (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < S.graph.n) ∧
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
  (∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
    ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩) ∧
  (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : (R.cells[i]'i.2).face < R.map.F)
    (hj : (R.cells[j]'j.2).face < R.map.F),
    ¬ R.map.SameFace ⟨(R.cells[i]'i.2).face, hi⟩ ⟨(R.cells[j]'j.2).face, hj⟩) ∧
  (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < S.graph.m,
    (S.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ c.verts) ∧
  (∀ j < S.graph.m, ∃ i : Fin R.cells.length, j ∈ (R.cells[i]'i.2).edges ∧
    ∀ i' : Fin R.cells.length, j ∈ (R.cells[i']'i'.2).edges → i' = i) ∧
  (∀ v < S.graph.n, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
  (∀ c ∈ R.cells, ∀ v ∈ c.verts, R.map.IsNode v → v ∈ c.ports) ∧
  ∀ i j : Fin R.cells.length, i ≠ j →
    ∀ v ∈ (R.cells[i]'i.2).verts, v ∈ (R.cells[j]'j.2).verts → R.map.IsNode v

/-- The rendition is cylindrical: `center` is a cell, and every other cell is a non-vortex cell,
with at most three attachment vertices. -/
def IsCylindrical (R : Rendition) : Prop :=
  R.center < R.cells.length ∧
    ∀ i : Fin R.cells.length, i.1 ≠ R.center → (R.cells[i]'i.2).ports.length ≤ 3

/-- The depth of the rendition is at most `d`: for every vortex (a cell with at least four
attachment vertices), every transaction of its society, on its attachment vertices in their cyclic
order, has order at most `d`. -/
def DepthAtMost (S : Society) (R : Rendition) (d : ℕ) : Prop :=
  ∀ c ∈ R.cells, 4 ≤ c.ports.length → ∀ T : Transaction,
    T.IsTransactionIn S.graph {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports → T.paths.length ≤ d

end Rendition

/-! ## Words -/

/-- The path written as words: its vertices, then its edge numbers. -/
def Path.encode (P : Path) : List ℕ :=
  encList P.verts ++ encList P.edges

/-- The transaction written as words: the number of paths, then each path. -/
def Transaction.encode (T : Transaction) : List ℕ :=
  T.paths.length :: T.paths.flatMap Path.encode

/-- The cell written as words: its attachment vertices, vertices, edge numbers, and the flag of
its face. -/
def Cell.encode (c : Cell) : List ℕ :=
  encList c.ports ++ encList c.verts ++ encList c.edges ++ [c.face]

/-- The rendition written as words: the map with labels, the flag of the outer face, the cells,
and the distinguished cell. -/
def Rendition.encode (R : Rendition) : List ℕ :=
  R.map.encode ++ R.outer :: R.cells.length :: R.cells.flatMap Cell.encode ++ [R.center]

/-- `out` is a correct answer of the society algorithm for the order `q` on `S` (Theorem 2.2).
Either `out` is `0` followed by a crooked transaction of order `q`, or `out` is `1` followed by a
cylindrical rendition of depth at most `36q - 32`. -/
def IsSocietyAnswer (q : ℕ) (S : Society) (out : List ℕ) : Prop :=
  (∃ T : Transaction, T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q ∧
    out = 0 :: T.encode) ∨
  (∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S (36 * q - 32) ∧
    out = 1 :: R.encode)

end MinorDecomp

end

-- The body of `MinorDecomp/Statement/Main.lean`.

/-!
# The main theorems: statements

This file states Theorems 2.1 and 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026, Section 2.1, "Main results")
over the machine of `WordRAM/Model.lean`.

> **Theorem 2.1 (Almost-linear graph minor decomposition).** For every fixed finite simple graph
> `H`, there is a deterministic algorithm that, given a finite simple graph `G`, returns
> (i) an explicit `H`-minor model if `G` contains `H` as a minor; or
> (ii) a tree decomposition of bounded adhesion in which every torso has bounded order or has a
> supplied almost embedding in a surface in which `H` does not embed.
> Each almost embedding includes an apex set, an embedded base graph, and vortices with path
> decompositions of bounded bag size. The vortex boundaries have distinct vertices in supplied
> cyclic orders, and their closed disks are pairwise disjoint. All structural bounds are
> computable functions of `H`. The running time is `O_H((N+2)^{1+o(1)})`, and the output size is
> `O_H(N+1)`. For every fixed positive `ε`, there is a computable constant `C(H,ε)` such that the
> same algorithm and structural parameters give running time `O(C(H,ε)(N+2)^{1+ε})`.

> **Theorem 2.2 (Almost-linear algorithm for societies).** For every fixed integer `q` at least
> four, there is a deterministic algorithm that, given an arbitrary society `(G,Ω)`, returns a
> crooked transaction of order `q` or an explicit cylindrical rendition of depth at most `36q-32`.
> Its running time is `O_q((N+2)^{1+o(1)})`. For every fixed positive `ε`, there is a computable
> constant `C(q,ε)` such that the same algorithm and structural bounds give running time
> `O(C(q,ε)(N+2)^{1+ε})`.

How the statements read the words of the paper:

* "A deterministic algorithm": a program `P` with no `rand` statement
  (`Program.IsDeterministic`). Its run is the same for every sequence `ω` of random bits, and the
  statements ask for a correct answer within the time bound for every `ω`.
* The paper measures running time "on a word RAM with words of `O(log(N+2))` bits, and vertex and
  edge identifiers occupy one word" (Section 2.1). The machine is the word RAM of
  `WordRAM/Model.lean`, with words of `wordSize c input` bits for one fixed constant `c`: `c`
  times the number of bits of the input length and of its largest number. The constant `c` does
  not depend on `H` or `q`.
* "For every fixed `H`" and "for every fixed integer `q` at least four": one program `P` reads `H`
  (or `q`) as the first part of its input, then `G` (or the society). The algorithms of the paper
  take them as input: Algorithm 1 ("Graph minor decomposition", Section 5.1) has as input "a simple
  graph `G` and a fixed simple graph `H`", and Algorithm 3 ("Society decomposition and cylinder
  construction", Section 8) has as input "a society `(G,Ω)` and an integer `q` of at least
  four". Section 15 ("Setting the parameters") says: "All parameter choices precede the
  processing of the input graph. They depend only on the excluded graph `H`, or on the requested
  transaction order `q` for the society algorithm." "Fixed" says how the time is measured: the
  constants and the function `ε` may depend on `H` (or `q`), and the time is counted in the size
  `N` of `G` alone.
* The input is `H.encode ++ G.encode` for Theorem 2.1 and `q :: S.encode` for Theorem 2.2, with
  the encodings of `MinorDecomp/Statement/Graph.lean` and `MinorDecomp/Statement/Society.lean`.
  `Graph.encode` starts with the numbers of vertices and edges, so the program can tell where `H`
  ends. The answer is as described in `IsDecompositionAnswer` and `IsSocietyAnswer`.
  `N = |V(G)| + |E(G)|` is `Graph.size`.
* "All structural bounds are computable functions of `H`": one computable function `β` of (the
  encoding of) `H` bounds the adhesion, the order of the torsos without an almost embedding, and
  for the almost embeddings the number of apices, the Euler genus, the number of vortices and the
  size of the vortex bags (`AlmostEmbedding.BoundedBy`). These are the bounds of an almost
  embedding in Section 4 ("The bounds concern `|A|`, Euler genus, `b`, and maximum bag size"). The
  paper also takes the maximum of its bounds (Section 15).
* "The running time is `O_H((N+2)^{1+o(1)})`": at most `K·(N+2)^{1+ε(N)}` with `ε(N) → 0`.
* "For every fixed positive `ε`, there is a computable constant `C(H,ε)` such that […] running
  time `O(C(H,ε)(N+2)^{1+ε})`": for every `k`, the time is at most `C(H, k)·(N+2)^{1+1/(k+1)}`
  for a computable `C`. Every `ε > 0` is at least some `1/(k+1)`, and the bound for `1/(k+1)`
  implies the bound for `ε`. The constant of the `O` is absorbed into `C`.
* "The output size is `O_H(N+1)`": the output has at most `D(H)·(N+1)` words for a computable
  function `D`. The output is made of bags, torso edges, apex sets, maps and vortex bags, whose
  numbers and sizes are bounded through the structural bounds, which are computable functions
  of `H`.
* In Theorem 2.2, "returns a crooked transaction of order `q` or an explicit cylindrical
  rendition": the answer is either one; the statement does not say which one is returned when
  both exist.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM Filter Topology

/-- **Theorem 2.1** (Almost-linear graph minor decomposition, Section 2.1). There are a word size
constant `c`, computable functions `β` (the structural bound), `C` (the time constant for exponent
`1 + 1/(k+1)`) and `D` (the output size constant), and one deterministic program `P`, such that for
every finite simple graph `H` there are a constant `K` and a function `ε` tending to `0` with the
following property. On the input `H.encode ++ G.encode` for a finite simple graph `G`, on words of
`wordSize c` bits, `P` halts with an `H`-minor model of `G`, or, when `G` has none, with a tree
decomposition of adhesion at most `β H` in which every torso has at most `β H` vertices or has an
almost embedding with bounds `β H` in a surface where `H` does not embed. It takes at most
`K·(N+2)^{1+ε(N)}` steps and, for every `k`, at most `C(H, k)·(N+2)^{1+1/(k+1)}` steps, and its
output has at most `D(H)·(N+1)` words. -/
def DecompositionStatement : Prop :=
  ∃ (c : ℕ) (β D : List ℕ → ℕ) (C : List ℕ → ℕ → ℕ),
    Computable β ∧ Computable D ∧ Computable₂ C ∧
    ∃ P : Program, P.IsDeterministic ∧
      ∀ H : Graph, H.IsSimple →
        ∃ (K : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ G : Graph, G.IsSimple → ∀ ω, ∃ out cost,
            RunsTo (wordSize c (H.encode ++ G.encode)) P (H.encode ++ G.encode) ω out cost ∧
            IsDecompositionAnswer H G (β H.encode) out ∧
            (cost : ℝ) ≤ K * ((G.size : ℝ) + 2) ^ (1 + ε G.size) ∧
            (∀ k : ℕ,
              (cost : ℝ) ≤ C H.encode k * ((G.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) ∧
            out.length ≤ D H.encode * (G.size + 1)

/-- **Theorem 2.2** (Almost-linear algorithm for societies, Section 2.1). There are a word size
constant `c`, a computable function `C` (the time constant for exponent `1 + 1/(k+1)`), and one
deterministic program `P`, such that for every integer `q ≥ 4` there are a constant `K` and a
function `ε` tending to `0` with the following property. On the input `q :: S.encode` for a
society `S = (G, Ω)`, on words of `wordSize c` bits, `P` halts with a crooked transaction of order
`q` or with a cylindrical rendition of depth at most `36q - 32`, within `K·(N+2)^{1+ε(N)}` steps
and, for every `k`, within `C(q, k)·(N+2)^{1+1/(k+1)}` steps. -/
def SocietyStatement : Prop :=
  ∃ (c : ℕ) (C : ℕ → ℕ → ℕ), Computable₂ C ∧
    ∃ P : Program, P.IsDeterministic ∧
      ∀ q : ℕ, 4 ≤ q →
        ∃ (K : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ S : Society, S.IsValid → ∀ ω, ∃ out cost,
            RunsTo (wordSize c (q :: S.encode)) P (q :: S.encode) ω out cost ∧
            IsSocietyAnswer q S out ∧
            (cost : ℝ) ≤ K * ((S.size : ℝ) + 2) ^ (1 + ε S.size) ∧
            ∀ k : ℕ, (cost : ℝ) ≤ C q k * ((S.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))

end MinorDecomp

end

public section

namespace MinorDecomp

/-- **Theorem 2.1** (Almost-linear graph minor decomposition). -/
theorem theorem_2_1 : DecompositionStatement :=
  sorry

/-- **Theorem 2.2** (Almost-linear algorithm for societies). -/
theorem theorem_2_2 : SocietyStatement :=
  sorry

end MinorDecomp
