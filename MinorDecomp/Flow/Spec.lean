module

public import MinorDecomp.Flow.Defs
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Adjacency
public import WordRAM.Sep.CostSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Specification of disjoint paths by augmentation

This file fixes the WordRAM specification `disjointPathsSpec` for finding either `k` vertex-disjoint
`A–B` paths in an induced subgraph `G[V]` or a minimum `A–B` separator `S ⊆ V` of fewer than `k`
vertices (witnessed by `S.length` vertex-disjoint `A–B` paths in `G[V]`) together with its
reachable side `A_side` from `A` in the last residual graph, in time `O(k · (n + m) + 1)`.

## Input layout
The graph `G` (loops and parallel edges allowed) is represented by the shared incidence arrays
`Wram.incAssn o b e G` of `MinorDecomp/Wram/Incidence.lean`:
- offsets `offsets G.n (Wram.incNbrList G)` at address `o` (length `n + 1`),
- target vertices `targets G.n (Wram.incNbrList G)` at address `b`,
- edge numbers `targets G.n (Wram.incEidList G)` at address `e`.

The vertex subsets `A`, `B`, `V` are given as mark arrays `markA`, `markB`, `markV` of length `n`
(vertex `v` belongs to the set iff its mark is nonzero).

## Output layout
Starting at the heap pointer `h` (using `flowSpace n = 14 * n + 5` words from `Assn.tank`), the
procedure writes a self-delimiting word list `out` of length at most `3 * n + 3`:
- `0 :: k :: ps.flatMap Path.encode` when `ps` is a list of `k` pairwise vertex-disjoint `A–B` paths
  in `G[V]` (each encoded with its vertex list and edge-number list), or
- `1 :: encList S ++ encList A_side` when `S` is a duplicate-free list of fewer than `k` vertices
  forming a minimum `A–B` separator in `G[V]` (with `S.length` pairwise vertex-disjoint `A–B` paths
  in `G[V]`) and `A_side` is a duplicate-free list of vertices forming a reachable side
  (`IsReachableSide G V A B {v | v ∈ S} {v | v ∈ A_side}`).

All input arrays are preserved unchanged, and the new heap pointer `h + flowSpace n` is returned.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Incidence arrays and compatibility with `MinorDecomp.Wram.Incidence` -/

/-- The neighbor-vertex list of vertex `u` from its incidence list `inc u`. -/
def incNbr (inc : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (inc u).map Prod.fst

/-- The edge-number list of vertex `u` from its incidence list `inc u`. -/
def incEdge (inc : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (inc u).map Prod.snd

theorem length_incNbr (inc : ℕ → List (ℕ × ℕ)) (u : ℕ) :
    (incNbr inc u).length = (inc u).length := by
  simp [incNbr]

theorem length_incEdge (inc : ℕ → List (ℕ × ℕ)) (u : ℕ) :
    (incEdge inc u).length = (inc u).length := by
  simp [incEdge]

theorem start_incEdge (inc : ℕ → List (ℕ × ℕ)) (u : ℕ) :
    start (incEdge inc) u = start (incNbr inc) u := by
  simp only [start, length_incEdge, length_incNbr]

theorem length_targets_incEdge (inc : ℕ → List (ℕ × ℕ)) (n : ℕ) :
    (targets n (incEdge inc)).length = start (incNbr inc) n := by
  rw [length_targets, start_incEdge]

/-- `inc` is a valid undirected incidence list of `G`: every entry `(v, j) ∈ inc u` is a valid edge
`j < G.m` joining `u` and `v`; every edge `j` joining `u` and `v` appears as `(v, j)` in `inc u`;
and the total number of incidences is at most `2 * G.m`. -/
def IsIncidence (G : Graph) (inc : ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ u < G.n, ∀ p ∈ inc u, ∃ h : p.2 < G.m, Joins (G.edge ⟨p.2, h⟩) u p.1) ∧
  (∀ j : Fin G.m, ∀ u v, Joins (G.edge j) u v → (v, j.1) ∈ inc u) ∧
  start (incNbr inc) G.n ≤ 2 * G.m

/-- The shared incidence arrays `Wram.incAssn` of `MinorDecomp/Wram/Incidence.lean` are
definitionally equal to the `Assn.adj` + parallel edge-number array layout for `Wram.incidences G`. -/
theorem wram_incAssn_eq (o nb eb : ℕ) (G : Graph) :
    Wram.incAssn o nb eb G =
      Assn.adj o nb G.n (incNbr (Wram.incidences G)) *
      Assn.list eb (targets G.n (incEdge (Wram.incidences G))) := rfl

/-- The shared incidence lists `Wram.incidences G` satisfy `IsIncidence G` for any valid graph `G`. -/
theorem isIncidence_wram_incidences {G : Graph} (hG : G.IsValid) :
    IsIncidence G (Wram.incidences G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u _ p hp
    rcases p with ⟨v, j⟩
    obtain ⟨hj, hjoin⟩ := Wram.mem_incidences_iff.mp hp
    refine ⟨hj, ?_⟩
    rwa [Graph.edge, ← List.getD_eq_getElem G.edges (0, 0) hj]
  · intro j u v hjoin
    rw [Wram.mem_incidences_iff]
    refine ⟨j.2, ?_⟩
    rwa [List.getD_eq_getElem G.edges (0, 0) j.2]
  · change start (Wram.incNbrList G) G.n ≤ 2 * G.m
    rw [Wram.start_incNbrList_eq hG]
    wr_omega

/-! ## Marks, answers and specification -/

/-- The vertex set encoded by a mark array: vertices `v < marks.length` with nonzero mark. -/
def markSet (marks : List ℕ) : Set ℕ :=
  {v | v < marks.length ∧ marks.getD v 0 ≠ 0}

/-- `out` is a valid answer for `disjointPaths` on `(G, V, A, B, k)`:
- either `0 :: k :: ps.flatMap Path.encode`, where `ps` is a list of `k` pairwise vertex-disjoint
  `A–B` paths in `G[V]` (each encoded with its vertices and edge numbers);
- or `1 :: encList S ++ encList A_side`, where `S` is a duplicate-free list of fewer than `k`
  vertices forming a minimum `A–B` separator in `G[V]` (witnessed by `S.length` pairwise
  vertex-disjoint `A–B` paths in `G[V]`) and `A_side` is a duplicate-free list of vertices forming
  a reachable side separating `V ∩ A` from `V ∩ B` across `S`. -/
def IsDisjointPathsAnswer (G : Graph) (V A B : Set ℕ) (k : ℕ) (out : List ℕ) : Prop :=
  (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = k ∧
      out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ (S A_side : List ℕ), S.Nodup ∧ A_side.Nodup ∧ S.length < k ∧
      IsABSeparator G V A B {v | v ∈ S} ∧
      (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = S.length) ∧
      IsReachableSide G V A B {v | v ∈ S} {v | v ∈ A_side} ∧
      out = 1 :: encList S ++ encList A_side)

/-- Total heap space (in words) used by `disjointPaths`: output buffer (`3 * n + 3`) plus
flow arrays (`4 * n`), BFS arrays (`5 * n`), and queue (`2 * n + 2`). -/
def flowSpace (n : ℕ) : ℕ :=
  14 * n + 5

/-- Named mathematical input of `disjointPathsSpec`. -/
structure FlowInput where
  /-- The input graph (loops and parallel edges allowed). -/
  G : Graph
  /-- Mark array for `A` (length `G.n`). -/
  markA : List ℕ
  /-- Mark array for `B` (length `G.n`). -/
  markB : List ℕ
  /-- Mark array for allowed vertices `V` (length `G.n`). -/
  markV : List ℕ
  /-- Target number of vertex-disjoint `A–B` paths. -/
  k : ℕ
  /-- Remaining unused words in the heap tank after `flowSpace G.n`. -/
  r : ℕ

/-- The WordRAM specification of `disjointPaths`.
Arguments: `[o, b, e, n, mA, mB, mV, k, h]`, where `(o, b, e)` are the shared incidence arrays
`Wram.incAssn o b e x.G` of `MinorDecomp/Wram/Incidence.lean`, `n = G.n`, `(mA, mB, mV)` are the
mark arrays for `A`, `B`, `V`, `k` is the target number of paths, and `h` is the heap pointer into
`Assn.tank`.
The output word list `out` (of length at most `3 * n + 3`) is written at `h`, all input arrays are
preserved unchanged, and the new heap pointer `h + flowSpace n` is returned. -/
def disjointPathsSpec (w : ℕ) : Spec FlowInput where
  pre x args :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        x.G.IsValid ∧
        x.markA.length = x.G.n ∧ x.markB.length = x.G.n ∧ x.markV.length = x.G.n ∧
        h + flowSpace x.G.n < 2 ^ w⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.tank h (flowSpace x.G.n + x.r)
  post x args v :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ) (out : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧
        out.length ≤ 3 * x.G.n + 3 ∧
        IsDisjointPathsAnswer x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.k out⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list h out * Assn.block (h + out.length) (flowSpace x.G.n - out.length) *
      Assn.tank (h + flowSpace x.G.n) x.r

/-- The asymptotic cost shape of `disjointPaths`: `O(k · (n + m) + 1)`. -/
def disjointPathsCostShape (x : FlowInput) (_ : List ℕ) : ℕ :=
  x.k * (x.G.n + x.G.m) + 1

end MinorDecomp.Flow
