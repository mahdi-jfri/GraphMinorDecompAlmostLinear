module

public import WordRAM.Space
public import MinorDecomp.Statement.Society
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Filter.AtTopBot.Basic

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
* The machine keeps the registers of each running procedure in a frame on a call stack, outside
  memory. The statements ask that `P` has no recursion (`Program.IsNonRecursive`, of
  `WordRAM/Space.lean`): procedure `i` calls only procedures `j` with `i < j`. Then the stack never
  holds two frames of the same procedure. Each frame holds a number of registers fixed by the text
  of `P`. So the stack holds a number of words fixed by `P`, whatever the input.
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
`1 + 1/(k+1)`) and `D` (the output size constant), and one deterministic program `P` without
recursion, such that for every finite simple graph `H` there are a constant `K` and a function `ε`
tending to `0` with the following property. On the input `H.encode ++ G.encode` for a finite
simple graph `G`, on words of `wordSize c` bits, `P` halts with an `H`-minor model of `G`, or, when
`G` has none, with a tree decomposition of adhesion at most `β H` in which every torso has at most
`β H` vertices or has an almost embedding with bounds `β H` in a surface where `H` does not embed.
It takes at most `K·(N+2)^{1+ε(N)}` steps and, for every `k`, at most
`C(H, k)·(N+2)^{1+1/(k+1)}` steps, and its output has at most `D(H)·(N+1)` words. -/
def DecompositionStatement : Prop :=
  ∃ (c : ℕ) (β D : List ℕ → ℕ) (C : List ℕ → ℕ → ℕ),
    Computable β ∧ Computable D ∧ Computable₂ C ∧
    ∃ P : Program, P.IsDeterministic ∧ P.IsNonRecursive ∧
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
deterministic program `P` without recursion, such that for every integer `q ≥ 4` there are a
constant `K` and a function `ε` tending to `0` with the following property. On the input
`q :: S.encode` for a society `S = (G, Ω)`, on words of `wordSize c` bits, `P` halts with a crooked
transaction of order `q` or with a cylindrical rendition of depth at most `36q - 32`, within
`K·(N+2)^{1+ε(N)}` steps and, for every `k`, within `C(q, k)·(N+2)^{1+1/(k+1)}` steps. -/
def SocietyStatement : Prop :=
  ∃ (c : ℕ) (C : ℕ → ℕ → ℕ), Computable₂ C ∧
    ∃ P : Program, P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ q : ℕ, 4 ≤ q →
        ∃ (K : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ S : Society, S.IsValid → ∀ ω, ∃ out cost,
            RunsTo (wordSize c (q :: S.encode)) P (q :: S.encode) ω out cost ∧
            IsSocietyAnswer q S out ∧
            (cost : ℝ) ≤ K * ((S.size : ℝ) + 2) ^ (1 + ε S.size) ∧
            ∀ k : ℕ, (cost : ℝ) ≤ C q k * ((S.size : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))

end MinorDecomp
