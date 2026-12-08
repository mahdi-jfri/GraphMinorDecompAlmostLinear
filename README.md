# Graph minor decomposition in almost-linear time, in Lean

This repository contains a Lean 4 proof of Theorems 2.1 and 2.2 of M. Hajiaghayi and
M. JafariRaviz, [*Graph Minor Decomposition in Almost-Linear Time*](https://arxiv.org/pdf/2612.02453)
(version of November 27, 2026, Section 2.1, page 3). The paper writes `N` for the number of vertices plus the number of
edges of the input graph `G`.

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

Each algorithm is one deterministic program without recursion for a word RAM (independent of `H`
and `q`), running on words of `wordSize c input` bits for one fixed constant `c`.

```lean
theorem MinorDecomp.theorem_2_1 : DecompositionStatement
theorem MinorDecomp.theorem_2_2 : SocietyStatement
```

The challenge is the one file [`Comparator/Challenge.lean`](Comparator/Challenge.lean), which
imports only Mathlib. It holds every definition the two statements use and states both theorems
with `sorry`. Its definitions are, byte for byte, those of `WordRAM/Model.lean` of the pinned
WordRAM package and of the four files of [`MinorDecomp/Statement/`](MinorDecomp/Statement), which
the library uses. Only the module comments `/-! ... -/` of these files, which explain the
definitions, are left out, so that the challenge stays within 1000 lines.
[`Comparator/Solution.lean`](Comparator/Solution.lean) proves the theorems. The
directory [`challenge/`](challenge) holds the challenge as a project that needs only Mathlib, so
the challenge can be checked without the library.

- Every declaration of the library uses only `propext`, `Classical.choice` and `Quot.sound`.
- The library has about 2,870 files and 1,837,000 lines of Lean, excluding dependencies.

## The statements

| File | Contents |
| --- | --- |
| [`MinorDecomp/Statement/Graph.lean`](MinorDecomp/Statement/Graph.lean) | finite simple graphs, minor models, tree decompositions, adhesion, torsos, encodings |
| [`MinorDecomp/Statement/Surface.lean`](MinorDecomp/Statement/Surface.lean) | combinatorial maps of surfaces, Euler characteristic, orientability, embeddings, almost embeddings, decompositions and Theorem 2.1 answers |
| [`MinorDecomp/Statement/Society.lean`](MinorDecomp/Statement/Society.lean) | societies, `Ω`-paths, intervals, transactions, crooked transactions, renditions, cylindrical renditions, depth and Theorem 2.2 answers |
| [`MinorDecomp/Statement/Main.lean`](MinorDecomp/Statement/Main.lean) | `DecompositionStatement` (Theorem 2.1) and `SocietyStatement` (Theorem 2.2) |

The docstrings of these files quote the paper and document every reading of its terms:

- `DecompositionStatement` says there are a word-size constant `c`, computable functions `β(H)`
  (the structural bound), `C(H, k)` (the time factor) and `D(H)` (the output-size factor), and
  one deterministic program `P` without recursion (with no `rand` statement) such that for every
  finite simple graph `H` there exist `K` and `ε : ℕ → ℝ` tending to `0` so that on every finite
  simple graph `G`, `P` halts with a valid answer of length at most `D(H) · (N + 1)` and cost at
  most `K · (N + 2)^{1 + ε(N)}` and at most `C(H, k) · (N + 2)^{1 + 1 / (k + 1)}` for every
  `k : ℕ`.
  The answer is `0 :: M.encode` for an `H`-minor model `M` of `G`, or, when `G` has no `H` minor,
  `1` followed by the encoding of a tree decomposition of adhesion at most `β(H)` in which every
  torso has at most `β(H)` vertices or has an almost embedding with bounds `β(H)` in a surface
  where `H` does not embed.
- `SocietyStatement` says there are a word-size constant `c`, a computable time-factor function
  `C(q, k)`, and one deterministic program `P` without recursion such that for every `q ≥ 4` there
  exist `K` and `ε : ℕ → ℝ` tending to `0` so that on every valid society `S = (G, Ω)`, `P` halts
  with a valid answer (`0 :: T.encode` for a crooked transaction `T` of order `q`, or
  `1 :: R.encode` for a cylindrical rendition `R` of depth at most `36q - 32`) in cost at most
  `K · (N + 2)^{1 + ε(N)}` and at most `C(q, k) · (N + 2)^{1 + 1 / (k + 1)}` for every `k : ℕ`.
- A surface and a cellular graph drawing in it are represented as a combinatorial *map*: flags
  with three involutions `τ₀, τ₁, τ₂`. Euler characteristic is `V - E + F`, and orientability is
  2-colorability of the flags under `τ₀, τ₁, τ₂`. Each vortex of an almost embedding and each cell
  of a disk rendition occupies its own face with its boundary vertices appearing in cyclic order.

[`Checks/StatementExamples.lean`](Checks/StatementExamples.lean) checks the statement definitions
on small graphs and societies.

## The machine model

The algorithms are deterministic programs without recursion of the word RAM of the package
[WordRAM](https://github.com/mahdi-jfri/WordRam) (`WordRAM/Model.lean` and `WordRAM/Space.lean`,
pinned in [`lakefile.toml`](lakefile.toml)). The statement files use only `Program`, `RunsTo`,
`wordSize` and `Program.IsDeterministic` from `WordRAM/Model.lean` and `Program.IsNonRecursive`
from `WordRAM/Space.lean`. Words have
`wordSize c input = c · (⌊log₂(len + max + 2)⌋ + 1)` bits for one fixed constant `c`, every
operation costs one step, and any arithmetic or address overflow aborts the run with no answer.
The machine keeps procedure registers in frames on a call stack outside memory. Because the program
has no recursion (procedure `i` calls only procedures `j` with `i < j`), the stack holds at most one
frame per procedure, so it holds a number of words fixed by the program.
The package also supplies the separation logic with time credits, symbolic executor, standard
library and module linker used in the proofs. Structural graph-minor theorems are bridged from
[GraphMinor](https://github.com/mahdi-jfri/GraphMinor) (pinned in [`lakefile.toml`](lakefile.toml)).

## Layout

| Path | Contents |
| --- | --- |
| `MinorDecomp/Statement` | statements and definitions of Theorems 2.1 and 2.2 |
| `MinorDecomp/Bridge` | bridges between `MinorDecomp/Statement` and `GraphMinor` |
| `MinorDecomp/Wram`, `TreeDecomp`, `Torso`, `Maps`, `Plane`, `Planar`, `Planarity`, `Flow`, `Grid` | word-RAM data structures, tree decompositions, torsos, combinatorial maps, planarity and flows |
| `MinorDecomp/Lean`, `Mso`, `Dyn`, `Flpsz` | lean decompositions, MSO₂ model checking, dynamic tree-width/MSO₂ and FLPSZ machinery |
| `MinorDecomp/Folio`, `Rim`, `Society`, `Crooked`, `Rendition` | rooted minor models, vortex boundaries and cylinders, crooked transactions and cylindrical renditions |
| `MinorDecomp/Wall`, `Nest`, `Surface` | walls, nested cycles, strips drawn on a cylinder (Lemma 10.7) and almost embeddings in surfaces |
| `MinorDecomp/Drivers` | the decomposition and society programs, and Theorems 2.1 and 2.2 from their parts (`Drivers/MainTheorems.lean`) |
| `Checks` | axiom check (`Checks/Axioms.lean`) and statement examples (`Checks/StatementExamples.lean`) |
| `Comparator/Challenge.lean` | the statements for comparator (module `Comparator.Challenge`) |
| `Comparator/Solution.lean` | the theorems (module `Comparator.Solution`) |
| `challenge` | the challenge alone, as a project that needs only Mathlib |

## Build

The build uses Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e`). Lake fetches Mathlib, WordRAM and
GraphMinor at the revisions pinned in [`lakefile.toml`](lakefile.toml). `lake exe cache get`
downloads Mathlib's prebuilt files, and WordRAM, GraphMinor and the library build from source.
Some proofs need a large stack. From the repository root, run:

```sh
ulimit -s 1048576
lake exe cache get
lake build
```

The build prints two expected `sorry` warnings, from `Comparator/Challenge.lean`.

## Checks

```sh
tools/check
```

`tools/check` checks that `MinorDecomp.lean` imports every file of the library and that no
forbidden word (`sorry`, `native_decide`, `axiom` and a few others) appears in `MinorDecomp/`,
`Checks/` or `Comparator/Solution.lean`. Then it builds the library, the checks, the challenge and
the solution. `Checks/Axioms.lean` fails unless every declaration of the library uses only
`propext`, `Classical.choice` and `Quot.sound`. Last, `tools/gen_challenge.py` checks that
`Comparator/Challenge.lean` and the project `challenge/` are up to date: the definitions in the
challenge must be byte for byte those of `WordRAM/Model.lean` and the files of
`MinorDecomp/Statement/` without their module comments, and these may import only Mathlib and
each other.

## Comparator

[`comparator.json`](comparator.json) sets up comparator for the modules `Comparator.Challenge` and
`Comparator.Solution` and the theorems `MinorDecomp.theorem_2_1` and `MinorDecomp.theorem_2_2`.
(The modules are not named `Challenge` and `Solution`, because the GraphMinor package has modules
of those names.)

```json
{
  "challenge_module": "Comparator.Challenge",
  "solution_module": "Comparator.Solution",
  "theorem_names": [
    "MinorDecomp.theorem_2_1",
    "MinorDecomp.theorem_2_2"
  ],
  "definition_names": [],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ],
  "enable_nanoda": true
}
```

Comparator checks that every definition the statements use is the same in the challenge and in
the library, that the proofs use only the three axioms above, and that Lean's kernel and the
kernel `nanoda` accept them (`enable_nanoda` is on). Lean `v4.36.0` includes comparator as
`lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator writes the export of the solution, about 19 GB, to the temporary directory. If `/tmp`
is small, point `TMPDIR` to a directory with enough space. We have run comparator with this
configuration.

`lake comparator` builds the challenge in this project, from the same files. To build it without
the library, build the project `challenge/`, export it, and give the export to comparator:

```sh
(cd challenge && lake exe cache get && lake build)
python3 tools/export_challenge.py challenge.ndjson
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator --challenge-from-export=challenge.ndjson
```

Licensed under [Apache-2.0](LICENSE).
