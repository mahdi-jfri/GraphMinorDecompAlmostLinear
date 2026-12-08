module

public import MinorDecomp.Surface.Lemma101Hyps
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.7 as the paper states it

This file states **Lemma 10.7** (`lem:band-step`, Section 10, *Draw strips on a
cylinder*) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) for all three kinds of band: one planar family `AA^R`, one crosscap
`AA` and one handle `ABA^RB^R`. Lemma 10.8 (`lem:disk-split`) uses the planar family with guards and
the level structure of the cycles `D_i`. The statement `Lemma107Statement` of
`Surface/Lemma101Hyps.lean` covers only the case that Lemma 10.1 calls.

`Lemma107KindStatement D κ` is the statement for one kind `κ` of band. Since it is monotone in `D`
(`Lemma107KindStatement.mono`), the kinds combine with the pointwise maximum of their constants
(`Lemma107Hyp.ofLetters`).

The statement has two parts.

* `BandPicture`: the outputs before the outstanding graph is assigned. These
  are the deletions `Z`, the cycle index `g`, the outstanding graph with its opening nodes, for each
  opening the nested face cycles `D_1, …, D_{3n+2}` with their closed insides, the cut points of
  the chosen gap radial paths, and the middle paths.
* `BandChildren`: the outputs after the caller assigns the outstanding graph: a
  rendition with one vortex cell per opening, the cylinder on each `D_{3n+2}`, and the joint
  extension of child subgraphs by the legs.

**The level `m`.** `BandChildren` takes a level `m`: the caller deletes and assigns inside the
outstanding graph together with the closed level-`m` insides, and each cylinder has the `3n - m`
cycles `D_{m+1}, …, D_{3n}`. Lemma 10.8 uses this, since it deletes vertices inside the closed
level-`x` insides and merges the inside of `D_{2x}` into the vortex. For
`m = 0` this is the clause of Lemma 10.7.

**Indexing.** Cycles and the restriction use the paper's numbers as Lean indices, as in
`Lemma107Statement`: the paper's `C_j` is `C j`, and larger indices are farther out. Level `i` of
the paper (`1 ≤ i ≤ 3n + 2`) is the index `i - 1` of `Fin (3 * n + 2)`. The radial paths are indexed
so that no gap wraps around the end of the index range (`BandKind.InGap`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Kinds of band -/

/-- The kind of band that Lemma 10.7 draws: one planar family `AA^R` (two openings), or one
letter, a crosscap `AA` or a handle `ABA^RB^R` (one opening). -/
inductive BandKind where
  | planar : BandKind
  | letter (ℓ : SurfaceLetter) : BandKind
  deriving DecidableEq

namespace BandKind

/-- The number of end blocks: `2` for `AA^R` and `AA`, `4` for `ABA^RB^R`. -/
def blocks : BandKind → ℕ
  | .planar => 2
  | .letter ℓ => SurfaceWord.blockCount [ℓ]

/-- The number of path families: `1` for `AA^R` and `AA`, `2` for `ABA^RB^R`. -/
def families : BandKind → ℕ
  | .planar => 1
  | .letter ℓ => letterFamilies ℓ

/-- The number of openings ("A planar family leaves two openings. A handle or crosscap leaves
one"). -/
def openings : BandKind → ℕ
  | .planar => 2
  | .letter _ => 1

/-- The pairing of block positions for width `r`. For `AA^R`, path `j` joins position `j` of the
first boundary to position `2r - 1 - j`, so the second boundary is read in reverse. For a letter it
is `surfaceWordPairs [ℓ] r`. Path `j` of family `φ` is the pair at index `φ * r + j`. -/
def pairs : BandKind → ℕ → List (ℕ × ℕ)
  | .planar, r => (List.range r).map fun j => (j, 2 * r - 1 - j)
  | .letter ℓ, r => surfaceWordPairs [ℓ] r

/-- The Euler characteristic of the closed surface of the band: the sphere for `AA^R`, and the
surface of `[ℓ]` for a letter. -/
def eulerChar : BandKind → ℤ
  | .planar => 2
  | .letter ℓ => SurfaceWord.eulerChar [ℓ]

/-- Whether the closed surface of the band is orientable. -/
def isOrientable : BandKind → Bool
  | .planar => true
  | .letter ℓ => SurfaceWord.isOrientable [ℓ]

/-- The radial path index `j` lies in the gap of opening `o`. For a letter there is one gap, after
all blocks. For `AA^R`, opening `0` has the gap between the two boundaries, and opening `1` the gap
after the second boundary. The caller indexes the radial paths so that no gap wraps around the end
of the range. -/
def InGap : (κ : BandKind) → (r : ℕ) → {K : ℕ} → (Fin (κ.blocks * r) → Fin K) → ℕ → ℕ → Prop
  | .planar, r, _, blk, o, j =>
      if o = 0 then (∀ i, i.1 < r → (blk i).1 < j) ∧ (∀ i, r ≤ i.1 → j < (blk i).1)
      else ∀ i, (blk i).1 < j
  | .letter _, _, _, blk, _, j => ∀ i, (blk i).1 < j

end BandKind

/-- The radial path index of block position `k`, or `0` outside the blocks. -/
def blkIdx {N K : ℕ} (blk : Fin N → Fin K) (k : ℕ) : ℕ :=
  if h : k < N then (blk ⟨k, h⟩).1 else 0

/-- The pairs of radial path indices of the band families: the pairing `κ.pairs r` read through the
block positions `blk`. -/
def bandRayPairs (κ : BandKind) (r : ℕ) {K : ℕ} (blk : Fin (κ.blocks * r) → Fin K) :
    List (ℕ × ℕ) :=
  (κ.pairs r).map fun q => (blkIdx blk q.1, blkIdx blk q.2)

/-- The radial path index `j` is outside both boundary intervals of a width-`r` planar family: it
comes after the first boundary, and before or after the second boundary. The caller indexes the
radial paths so that no gap wraps around the end of the range, so these are the two gaps
(`outsideBanks_iff`). An index before the first boundary is in the gap after the second boundary
only cyclically, so it must be indexed after the second boundary. -/
def OutsideBanks (r : ℕ) {N K : ℕ} (blk : Fin N → Fin K) (j : ℕ) : Prop :=
  (∀ i : Fin N, i.1 < r → (blk i).1 < j) ∧
    ((∀ i : Fin N, r ≤ i.1 → j < (blk i).1) ∨ ∀ i : Fin N, r ≤ i.1 → (blk i).1 < j)

/-- A radial path index is outside both boundaries exactly when it is in the gap of one of the two
openings of the planar family. -/
theorem outsideBanks_iff {r K : ℕ} {blk : Fin (BandKind.planar.blocks * r) → Fin K} {j : ℕ} :
    OutsideBanks r blk j ↔ ∃ o : Fin 2, BandKind.planar.InGap r blk o.1 j := by
  simp only [OutsideBanks, BandKind.InGap]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨0, by simpa using ⟨h1, h2⟩⟩
    · refine ⟨1, ?_⟩
      simp only [Fin.val_one, one_ne_zero, ite_false]
      intro i
      by_cases hi : i.1 < r
      · exact h1 i hi
      · exact h2 i (by wr_omega)
  · rintro ⟨o, ho⟩
    rcases (show o = 0 ∨ o = 1 by wr_omega) with rfl | rfl
    · simp only [Fin.val_zero, ite_true] at ho
      exact ⟨ho.1, Or.inl ho.2⟩
    · simp only [Fin.val_one, one_ne_zero, ite_false] at ho
      exact ⟨fun i _ => ho i, Or.inr fun i _ => ho i⟩

/-- The inner graph `I_i` of cycle `i` of a nest: the track nodes of the cycle,
and the vertices and edges of the cells on the disk side of its track. It leaves out the cycle `C_i`
of the original graph, which the closed inner graph `TracedMap.ringClosedInner` adds. -/
noncomputable def TracedMap.ringInner {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle}
    (hN : T.IsNest hR C) (i : Fin s) : Subgraph :=
  T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))

/-! ## Supported child subgraphs and their extension -/

/-- A subgraph `H` of a child is supported at the cycle `Cr` with closed inner graph `I` on the
radial paths `Q k`, `k ∈ Sel`: every vertex and edge of `H` lies in `I` or on the prefix
of a selected radial path through its first vertex on `Cr`, and each such prefix lies in `H` in
full. -/
def SubgraphSupportedAt (H : Subgraph) {N : ℕ} (Q : Fin N → Path) (Sel : Finset (Fin N))
    (I : Subgraph) (Cr : Cycle) : Prop :=
  (∀ v ∈ H.verts, v ∈ I.verts ∨ ∃ k ∈ Sel, v ∈ (firstContactPrefix (Q k) Cr).verts) ∧
  (∀ e ∈ H.edges, e ∈ I.edges ∨ ∃ k ∈ Sel, e ∈ (firstContactPrefix (Q k) Cr).edges) ∧
  ∀ k ∈ Sel, (∀ v ∈ (firstContactPrefix (Q k) Cr).verts, v ∈ H.verts) ∧
    ∀ e ∈ (firstContactPrefix (Q k) Cr).edges, e ∈ H.edges

/-- The image of a child subgraph `H` under `(vEmb, eEmb)` with the legs `legs k`, `k ∈ Sel`,
appended. -/
def Subgraph.extendByLegs (vEmb eEmb : ℕ → ℕ) (H : Subgraph) {N : ℕ} (legs : Fin N → Path)
    (Sel : Finset (Fin N)) : Subgraph where
  verts := vEmb '' H.verts ∪ {v | ∃ k ∈ Sel, v ∈ (legs k).verts}
  edges := eEmb '' H.edges ∪ {e | ∃ k ∈ Sel, e ∈ (legs k).edges}

/-- The union of the radial paths `Q k`, `k ∈ Sel`, as a subgraph. -/
def raysOn {N : ℕ} (Q : Fin N → Path) (Sel : Finset (Fin N)) : Subgraph where
  verts := {v | ∃ k ∈ Sel, v ∈ (Q k).verts}
  edges := {e | ∃ k ∈ Sel, e ∈ (Q k).edges}

/-! ## The band before assignment -/

/-- The outputs of Lemma 10.7 before the outstanding graph is assigned, for the
input cylinder `(S, R, T, arcChoice, C, P)`, the restriction cycle `c`, the band of kind `κ` and
width `r` on the block radial paths `blk` with linkage `L`, the guards `Gd` on the radial path pairs
`gpairs`, and the chosen gap radial paths `gap o` of each opening `o`.

* `Z`: at most `D` nonsociety deletions. `g`: the cycle index, with `c < g` and
  `g + 3n + 3 ≤ c + D n`.
* `Vout`, `Eout`: the outstanding vertices (opening nodes and isolates included) and edges of
  `S - Z`. `opening o`: the nodes of opening `o`. Outside the outstanding edges, an outstanding
  vertex has edges only if it is an opening node ("with contact only at those nodes").
* `Dcyc o i`: the face cycle `D_{i+1}` of the original graph around opening `o`, made of gap arcs on
  the cycle `C (g + i + 1)` and parts of the paths of `L`. `inside o i`: its closed inside in the
  ordinary part, cycle included. The closed insides are nested, the cycles disjoint, and different
  openings have disjoint closed insides at the same level. The closed insides and the outstanding
  graph lie in the inner graphs of the cycles, and only the cycles join the inside of a level to the
  rest (they are face cycles).
* `core o`: the vortex of `o` at level `3n + 2`, the cells inside the trace of `D_{3n+2}` with the
  nodes of the trace ("read the cells by scanning the listed sides of these cycles").
  A cell crossed by the trace lies wholly on one side of it, so `core o` need not hold the whole
  cycle `D_{3n+2}` of the original graph. It holds the closed level-`(3n+1)` inside and lies in the
  closed level-`(3n+2)` inside.
* `cut o k`, `join o k`: on the radial path of gap radial path `k` of opening `o`, the index of its
  first opening node (on `C g`), and of its last node on `D_{3n+2}`. Up to `cut`, the radial path
  meets each cycle of its opening in its contact with the cycle, and enters the closed inside of a
  level only at that contact. The contacts are in gap order. The leg `P[0 .. join]` misses the
  closed inner graph of `C (g + 3n + 1)`.
* `sel`: `n` middle paths per family, paths of `L`. They avoid `Z`, the outstanding graph, the
  closed `D_{3n+2}` insides and the chosen gap legs `P[0 .. cut]`.
* The guards miss the rectangles, so a guard meets a closed inside only in the outstanding graph
  or on its own end radial paths in that gap: up to their first opening node, or past it in the
  closed level-`1` inside. -/
structure BandPicture (D : ℕ → ℕ) (p n : ℕ) {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ)
    (κ : BandKind) (r : ℕ) (blk : Fin (κ.blocks * r) → Fin K) (L Gd : List Path)
    (gpairs : List (ℕ × ℕ)) (nG : Fin κ.openings → ℕ)
    (gap : (o : Fin κ.openings) → Fin (nG o) → Fin K) where
  /-- The deletions. -/
  Z : Finset ℕ
  Z_card : Z.card ≤ D p
  Z_nonsociety : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites
  /-- The cycle index `g`. -/
  g : ℕ
  g_lt : g + 3 * n + 3 < s
  crop_lt : c < g
  g_le : g + 3 * n + 3 ≤ c + D p * n
  /-- The outstanding vertices, opening nodes and isolates included. -/
  Vout : Set ℕ
  /-- The outstanding edges. -/
  Eout : Set ℕ
  /-- The nodes of each opening. -/
  opening : Fin κ.openings → List ℕ
  Vout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ Z
  Eout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout
  opening_sub : ∀ o, ∀ v ∈ opening o, v ∈ Vout
  contact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z → (S.graph.edge ⟨e, h⟩).2 ∉ Z →
    e ∉ Eout →
    ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).1 ∈ opening o) ∧
    ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → ∃ o, (S.graph.edge ⟨e, h⟩).2 ∈ opening o)
  /-- The face cycle `D_{i+1}` around opening `o`. -/
  Dcyc : Fin κ.openings → Fin (3 * n + 2) → Cycle
  /-- The closed inside of `D_{i+1}` in the ordinary part, cycle included. -/
  inside : Fin κ.openings → Fin (3 * n + 2) → Subgraph
  Dcyc_cycle : ∀ o i, (Dcyc o i).IsCycleIn S.graph ∧ ∀ v ∈ (Dcyc o i).verts, v ∉ Z
  Dcyc_parts : ∀ o (i : Fin (3 * n + 2)), ∀ v ∈ (Dcyc o i).verts,
    v ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts ∨ ∃ Q ∈ L, v ∈ Q.verts
  inside_sub : ∀ o i, (inside o i).IsSubgraphOf S.graph ∧ (∀ v ∈ (inside o i).verts, v ∉ Z) ∧
    ∀ e ∈ (inside o i).edges, e ∉ Eout
  Dcyc_in_inside : ∀ o i, (∀ v ∈ (Dcyc o i).verts, v ∈ (inside o i).verts) ∧
    ∀ e ∈ (Dcyc o i).edges, e ∈ (inside o i).edges
  nested : ∀ o (i : Fin (3 * n + 2)) (hi : i.1 + 1 < 3 * n + 2),
    (∀ v ∈ (inside o i).verts, v ∈ (inside o ⟨i.1 + 1, hi⟩).verts ∧
      v ∉ (Dcyc o ⟨i.1 + 1, hi⟩).verts) ∧
    ∀ e ∈ (inside o i).edges, e ∈ (inside o ⟨i.1 + 1, hi⟩).edges
  disjoint : ∀ o o' i, o ≠ o' → Disjoint (inside o i).verts (inside o' i).verts
  opening_inside : ∀ o, ∀ v ∈ opening o,
    v ∈ (inside o ⟨0, by wr_omega⟩).verts ∧ v ∉ (Dcyc o ⟨0, by wr_omega⟩).verts
  Vout_inside : ∀ o i, ∀ v ∈ Vout, v ∈ (inside o i).verts → v ∈ opening o
  /-- Only the cycles `D_{i+1}` join the outstanding graph and the strict insides at level `i` to
  the rest of `S - Z`. -/
  separate : ∀ (i : Fin (3 * n + 2)) e (h : e < S.graph.m),
    (S.graph.edge ⟨e, h⟩).1 ∉ Z → (S.graph.edge ⟨e, h⟩).2 ∉ Z →
    ∀ a b, (a = (S.graph.edge ⟨e, h⟩).1 ∧ b = (S.graph.edge ⟨e, h⟩).2 ∨
      a = (S.graph.edge ⟨e, h⟩).2 ∧ b = (S.graph.edge ⟨e, h⟩).1) →
    ∀ o, a ∈ (inside o i).verts → a ∉ (Dcyc o i).verts →
      (b ∈ (inside o i).verts ∨ b ∈ Vout) ∧ (e ∈ (inside o i).edges ∨ e ∈ Eout)
  /-- The closed inside of level `i + 1`, its cycle included, lies in the inner graph
  `I(C_{g+i+2})` for `i + 1 ≤ 3n`. This is the inner graph, not the closed inner graph
  `I ∪ C`. -/
  enclose : ∀ o (i : Fin (3 * n + 2)) (hi : i.1 < 3 * n),
    (∀ v ∈ (inside o i).verts,
      v ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ (inside o i).edges,
      e ∈ (T.ringInner hR arcChoice hN ⟨g + i.1 + 2, by wr_omega⟩).edges
  /-- The outstanding graph lies in the inner graph `I(C_{g+2})` (level `1`). -/
  enclose_out : (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).verts) ∧
    ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN ⟨g + 2, by wr_omega⟩).edges
  /-- The vortex of `o` at level `3n + 2`: the cells inside the trace of `D_{3n+2}`, with the
  nodes of the trace. A cell crossed by the trace lies wholly on one side of it,
  so the cycle `D_{3n+2}` of the original graph need not lie in `core o`. -/
  core : Fin κ.openings → Subgraph
  /-- The vortex holds the closed level-`(3n+1)` inside and lies in the closed level-`(3n+2)`
  inside. -/
  core_sub : ∀ o, (∀ v ∈ (inside o ⟨3 * n, by wr_omega⟩).verts, v ∈ (core o).verts) ∧
    (∀ e ∈ (inside o ⟨3 * n, by wr_omega⟩).edges, e ∈ (core o).edges) ∧
    (∀ v ∈ (core o).verts, v ∈ (inside o ⟨3 * n + 1, by wr_omega⟩).verts) ∧
    ∀ e ∈ (core o).edges, e ∈ (inside o ⟨3 * n + 1, by wr_omega⟩).edges
  /-- The index on the radial path of gap radial path `k` of its first opening node. -/
  cut : (o : Fin κ.openings) → Fin (nG o) → ℕ
  /-- The index on the radial path of gap radial path `k` of its last node on `D_{3n+2}`. -/
  join : (o : Fin κ.openings) → Fin (nG o) → ℕ
  join_lt_cut : ∀ o k, join o k < cut o k ∧ cut o k < (P (gap o k)).verts.length
  cut_opening : ∀ o k, (P (gap o k)).verts.getD (cut o k) 0 ∈ opening o ∧
    (P (gap o k)).verts.getD (cut o k) 0 ∈ (C ⟨g, by wr_omega⟩).verts ∧
    ∀ j < cut o k, ∀ o', (P (gap o k)).verts.getD j 0 ∉ opening o'
  /-- Up to `cut`, a gap radial path meets each cycle of its opening in its contact with the cycle,
  and its whole contact with that cycle comes before `cut`. -/
  contacts : ∀ o k (i : Fin (3 * n + 2)),
    (∀ j ≤ cut o k, ((P (gap o k)).verts.getD j 0 ∈ (Dcyc o i).verts ↔
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts)) ∧
    ∀ j < (P (gap o k)).verts.length,
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨g + i.1 + 1, by have := i.2; wr_omega⟩).verts →
      j < cut o k
  /-- A gap radial path enters the closed insides of a level only at its first vertex on the cycle
  of its opening, and stays in the closed inside of its opening up to `cut`. -/
  levels : ∀ o k (i : Fin (3 * n + 2)), ∃ a ≤ cut o k,
    (P (gap o k)).verts.getD a 0 ∈ (Dcyc o i).verts ∧
    (∀ j < a, (P (gap o k)).verts.getD j 0 ∉ Vout ∧
      ∀ o', (P (gap o k)).verts.getD j 0 ∉ (inside o' i).verts) ∧
    ∀ j, a ≤ j → j ≤ cut o k → (P (gap o k)).verts.getD j 0 ∈ (inside o i).verts
  /-- `join` is the last node of `D_{3n+2}` on the radial path before `cut` ("the last node of
  `D_{3n+2}`"). The radial path may go on along `D_{3n+2}` inside a cell after it. -/
  join_last : ∀ o k,
    (P (gap o k)).verts.getD (join o k) 0 ∈ (Dcyc o ⟨3 * n + 1, by wr_omega⟩).verts ∧
    R.map.IsNode ((P (gap o k)).verts.getD (join o k) 0) ∧
    ∀ j, join o k < j → j ≤ cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (Dcyc o ⟨3 * n + 1, by wr_omega⟩).verts →
      ¬ R.map.IsNode ((P (gap o k)).verts.getD j 0)
  /-- The contacts of the gap radial paths of an opening appear on each of its cycles in gap order,
  up to orientation. -/
  gap_order : ∀ o i,
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (Dcyc o i)).last)
      (Dcyc o i).verts ∨
    CyclicSublist (List.ofFn fun k => (firstContactPrefix (P (gap o k)) (Dcyc o i)).last)
      (Dcyc o i).verts.reverse
  /-- The leg of a gap radial path, through its last node on `D_{3n+2}`, misses the closed inner
  graph of the cycle `C (g + 3n + 1)`. -/
  leg_outside : ∀ o k, ∀ v ∈ ((P (gap o k)).subpath 0 (join o k)).verts,
    v ∉ (T.ringClosedInner hR arcChoice hN ⟨g + 3 * n + 1, by wr_omega⟩).verts
  /-- The middle paths: `n` paths of each family of `L`. -/
  sel : Fin κ.families → Fin n → Fin r
  sel_mono : ∀ φ, StrictMono (sel φ)
  rail_avoid : ∀ φ t,
    (∀ v ∈ (letterPath L r φ.1 (sel φ t).1).verts, v ∉ Z ∧ v ∉ Vout ∧
      ∀ o, v ∉ (inside o ⟨3 * n + 1, by wr_omega⟩).verts ∧
        ∀ k, v ∉ ((P (gap o k)).subpath 0 (cut o k)).verts) ∧
    ∀ e ∈ (letterPath L r φ.1 (sel φ t).1).edges, e ∉ Eout
  /-- The guards miss the rectangles: a guard meets the closed inside of a level only
  in the outstanding graph, or on one of its two end radial paths, when that radial path is in the
  gap of the opening. There the vertex is at or before the first opening node of the radial path, or
  it is in the closed level-`1` inside. Past that node the radial path may run along `C_g` in
  non-vortex cells on the outer side of the cycle before it enters the outstanding graph.
  -/
  guard_meets : ∀ j (hj : j < gpairs.length), ∀ o i, ∀ v ∈ (Gd.getD j ⟨[], []⟩).verts,
    v ∈ (inside o i).verts →
    v ∈ Vout ∨ ∃ a ∈ [(gpairs[j]'hj).1, (gpairs[j]'hj).2], ∃ ha : a < K,
      κ.InGap r blk o.1 a ∧ ∃ q < (P ⟨a, ha⟩).verts.length, (P ⟨a, ha⟩).verts.getD q 0 = v ∧
        ((∀ q' < q, (P ⟨a, ha⟩).verts.getD q' 0 ∉ opening o) ∨
          v ∈ (inside o ⟨0, by wr_omega⟩).verts)

namespace BandPicture

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}

/-- The leg of gap radial path `k` of opening `o`: its radial path from the society through its last
node on `D_{3n+2}` ("the original legs"). -/
def leg (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (o : Fin κ.openings) (k : Fin (nG o)) : Path :=
  (P (gap o k)).subpath 0 (pic.join o k)

/-- The middle path `t` of family `φ`. -/
def rail (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (φ : Fin κ.families) (t : Fin n) : Path :=
  letterPath L r φ.1 (pic.sel φ t).1

/-- The vertices of the inner region at level `m`: the outstanding vertices, and for `m ≥ 1` the
closed level-`m` insides of all openings. -/
def regionV (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (m : ℕ) : Set ℕ :=
  pic.Vout ∪ {v | ∃ o, ∃ h : m - 1 < 3 * n + 2, 0 < m ∧ v ∈ (pic.inside o ⟨m - 1, h⟩).verts}

/-- The edges of the inner region at level `m`. -/
def regionE (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (m : ℕ) : Set ℕ :=
  pic.Eout ∪ {e | ∃ o, ∃ h : m - 1 < 3 * n + 2, 0 < m ∧ e ∈ (pic.inside o ⟨m - 1, h⟩).edges}

/-- The boundary cycle of opening `o` at level `m`: its opening nodes for `m = 0`, and the cycle
`D_m` otherwise. -/
def rim (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (m : ℕ) (o : Fin κ.openings) : Set ℕ :=
  if m = 0 then {v | v ∈ pic.opening o}
  else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ (pic.Dcyc o ⟨m - 1, h⟩).verts}

/-- An assignment at level `m`: the caller deletes `Z₂` inside the inner region
at level `m`, off the boundary cycles, and gives each remaining vertex of the region an opening or
none, so that the boundary cycle of each opening gets that opening and the two ends of each
surviving edge of the region get the same value. Vertices with no opening go to cells with no
terminals. -/
def IsAssignment (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) : Prop :=
  (∀ z ∈ Z₂, z ∈ pic.regionV m ∧ ∀ o, z ∉ pic.rim m o) ∧
  (∀ o, ∀ v ∈ pic.rim m o, side v = some o) ∧
  ∀ e ∈ pic.regionE m, ∀ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ → side (S.graph.edge ⟨e, h⟩).1 = side (S.graph.edge ⟨e, h⟩).2

end BandPicture

/-! ## The children after assignment -/

/-- The outputs of Lemma 10.7 after an assignment at level `m`, with
`m + q = 3n`.

* `B`: a rendition of `S - Z - Z₂` with boundary `S.sites` on the surface of the band, whose cells
  are ordinary except one vortex cell `holes o` per opening. The vortex of `o` holds the vortex
  `core o` of `D_{3n+2}` outside the inner region, and the part of the region assigned to `o`.
  Its terminals are vertices of `D_{3n+2}`. The faces of the vortex cells of different openings
  share no vertex of the map ("different faces have disjoint closed disks").
* For each opening `o`: the society `S' o` of its vortex (embedded by `emb o`) with a cylindrical
  rendition, the `q` cycles `D_{m+1}, …, D_{3n}` and the child radial paths `P' o`. Child radial
  path `k` is the segment of the radial path of gap radial path `k` from its last node on `D_{3n+2}`
  to its first vertex on the boundary cycle at level `m`. The orientation of `S' o` keeps the order
  of the gap ("preserve the end order on each gap up to face orientation").
* The closed inner graph of the last child cycle lies in the closed level-`3n` inside with the
  region (the enclosure at `i = 3n`).
* `extend_paths`: child linkages supported at `D_{3n}`, extended jointly by the legs, give a radial
  path linkage in `S` that agrees with its radial paths on `O_{g+3n+3}` and misses the middle paths.
* `extend_sub`, `extend_disjoint`: the same for child subgraphs: the extension
  meets the society only at the ends of its legs, misses the middle paths, agrees with its radial
  paths on `O_{g+3n+3}`, and extensions of disjoint subgraphs are disjoint. -/
structure BandChildren {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
    {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
    {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
    (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    (m q : ℕ) (hmq : m + q = 3 * n) (hq : 0 < q) (Z₂ : Finset ℕ)
    (side : ℕ → Option (Fin κ.openings)) where
  /-- The rendition of `S - Z - Z₂`. -/
  B : Rendition
  /-- The vortex cell of each opening. -/
  holes : Fin κ.openings → Fin B.cells.length
  B_rend : B.IsBorderedRenditionAfterDelete S (pic.Z ∪ Z₂)
  B_euler : B.map.eulerChar = κ.eulerChar
  B_orient : B.map.IsOrientable ↔ κ.isOrientable = true
  holes_inj : Function.Injective holes
  /-- The vortex faces of different openings share no vertex of the map: the closed disks of
  different faces are disjoint. -/
  holes_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
    ∀ (h₁ : B.cells[holes o₁].face < B.map.F) (h₂ : B.cells[holes o₂].face < B.map.F)
      (z₁ z₂ : Fin B.map.F), B.map.SameFace ⟨_, h₁⟩ z₁ → B.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ B.map.SameVertex z₁ z₂
  ordinary : ∀ i : Fin B.cells.length, (∀ o, i ≠ holes o) → B.cells[i].IsOrdinary
  hole_verts : ∀ o v, v ∈ B.cells[holes o].verts ↔
    (v ∈ (pic.core o).verts ∧ v ∉ pic.regionV m) ∨
    (v ∈ pic.regionV m ∧ v ∉ Z₂ ∧ side v = some o)
  hole_edges : ∀ o e, e ∈ B.cells[holes o].edges ↔
    (e ∈ (pic.core o).edges ∧ e ∉ pic.regionE m) ∨
    (e ∈ pic.regionE m ∧ ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ ∧
      (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ ∧ side (S.graph.edge ⟨e, h⟩).1 = some o)
  hole_ports : ∀ o, ∀ v ∈ B.cells[holes o].ports, v ∈ (pic.Dcyc o ⟨3 * n + 1, by wr_omega⟩).verts
  /-- The child society of each opening. -/
  S' : Fin κ.openings → Society
  emb : (o : Fin κ.openings) → SocietyEmbed (S' o) S.graph {v | v ∈ B.cells[holes o].verts}
    {j | j ∈ B.cells[holes o].edges} B.cells[holes o].ports
  R' : Fin κ.openings → Rendition
  T' : (o : Fin κ.openings) → TracedMap (S' o) (R' o)
  hR' : ∀ o, (R' o).IsRendition (S' o)
  arcChoice' : (o : Fin κ.openings) → Fin (R' o).cells.length → Bool
  /-- The child cycles `D_{m+1}, …, D_{3n}`. -/
  C' : Fin κ.openings → Fin q → Cycle
  hN' : ∀ o, (T' o).IsNest (hR' o) (C' o)
  /-- The child radial paths. -/
  P' : (o : Fin κ.openings) → Fin (nG o) → Path
  child_valid : ∀ o, (S' o).IsValid ∧ (R' o).IsCylindrical ∧
    (T' o).IsRays (hR' o) (arcChoice' o) (hN' o) hq (P' o)
  rings : ∀ o (k : Fin q),
    (∀ w, w ∈ (pic.Dcyc o ⟨m + k.1, by have := k.2; wr_omega⟩).verts ↔
      ∃ v ∈ (C' o k).verts, (emb o).vEmb v = w) ∧
    ∀ e, e ∈ (pic.Dcyc o ⟨m + k.1, by have := k.2; wr_omega⟩).edges ↔
      ∃ j ∈ (C' o k).edges, (emb o).eEmb j = e
  /-- The index on the radial path of gap radial path `k` where its child radial path ends: its
  first vertex on the boundary cycle at level `m`. -/
  rayEnd : (o : Fin κ.openings) → Fin (nG o) → ℕ
  rayEnd_spec : ∀ o k, pic.join o k < rayEnd o k ∧ rayEnd o k ≤ pic.cut o k ∧
    (P (gap o k)).verts.getD (rayEnd o k) 0 ∈ pic.rim m o ∧
    ∀ j < rayEnd o k, (P (gap o k)).verts.getD j 0 ∉ pic.rim m o
  rays : ∀ o k, (P' o k).embed (emb o).vEmb (emb o).eEmb =
    (P (gap o k)).subpath (pic.join o k) (rayEnd o k)
  inner_enclose : ∀ o,
    (∀ v ∈ ((T' o).ringClosedInner (hR' o) (arcChoice' o) (hN' o) ⟨q - 1, by wr_omega⟩).verts,
      (emb o).vEmb v ∈ (pic.inside o ⟨3 * n - 1, by wr_omega⟩).verts ∪ pic.regionV m) ∧
    ∀ e ∈ ((T' o).ringClosedInner (hR' o) (arcChoice' o) (hN' o) ⟨q - 1, by wr_omega⟩).edges,
      (emb o).eEmb e ∈ (pic.inside o ⟨3 * n - 1, by wr_omega⟩).edges ∪ pic.regionE m
  /-- Child linkages extended jointly by the legs. -/
  extend_paths : ∀ (pairs' : Fin κ.openings → List (ℕ × ℕ)) (F : Fin κ.openings → List Path),
    (∀ o, IsPartialMatching (nG o) (pairs' o) ∧
      RealizesMatching (S' o).graph (List.ofFn fun k => (P' o k).first) (pairs' o) (F o) ∧
      (∀ j < (pairs' o).length, ∀ v ∈ ((F o).getD j ⟨[], []⟩).inner, v ∉ (S' o).sites) ∧
      IsSupportedAt (F o) (selectedRays (P' o) (pairs' o))
        ((T' o).ringClosedInner (hR' o) (arcChoice' o) (hN' o) ⟨q - 1, by wr_omega⟩)
        (C' o ⟨q - 1, by wr_omega⟩)) →
    IsRayLinkage S P
        (List.ofFn fun o => (pairs' o).map fun x =>
          (gapIndex (gap o) x.1, gapIndex (gap o) x.2)).flatten
        (List.ofFn fun o => List.zipWith
          (legExtend (legAt (pic.leg o)) (emb o).vEmb (emb o).eEmb) (F o) (pairs' o)).flatten
        (T.ringOuter hR arcChoice hN ⟨pic.g + 3 * n + 3, pic.g_lt⟩) ∧
      ∀ f ∈ (List.ofFn fun o => List.zipWith
          (legExtend (legAt (pic.leg o)) (emb o).vEmb (emb o).eEmb) (F o) (pairs' o)).flatten,
        ∀ φ t, Disjoint {v | v ∈ f.verts} {v | v ∈ (pic.rail φ t).verts}
  /-- A child subgraph supported at `D_{3n}`, extended by the legs of its selected radial paths. -/
  extend_sub : ∀ o (H : Subgraph) (Sel : Finset (Fin (nG o))), H.IsSubgraphOf (S' o).graph →
    SubgraphSupportedAt H (P' o) Sel
      ((T' o).ringClosedInner (hR' o) (arcChoice' o) (hN' o) ⟨q - 1, by wr_omega⟩)
      (C' o ⟨q - 1, by wr_omega⟩) →
    (H.extendByLegs (emb o).vEmb (emb o).eEmb (pic.leg o) Sel).IsSubgraphOf S.graph ∧
    (∀ v ∈ (H.extendByLegs (emb o).vEmb (emb o).eEmb (pic.leg o) Sel).verts, v ∈ S.sites →
      ∃ k ∈ Sel, v = (P (gap o k)).first) ∧
    (∀ φ t, ∀ v ∈ (H.extendByLegs (emb o).vEmb (emb o).eEmb (pic.leg o) Sel).verts,
      v ∉ (pic.rail φ t).verts) ∧
    (H.extendByLegs (emb o).vEmb (emb o).eEmb (pic.leg o) Sel).AgreesOn
      (raysOn (fun k => P (gap o k)) Sel)
      (T.ringOuter hR arcChoice hN ⟨pic.g + 3 * n + 3, pic.g_lt⟩)
  /-- Extensions of disjoint supported child subgraphs are disjoint, also across openings. -/
  extend_disjoint : ∀ o₁ o₂ (H₁ H₂ : Subgraph) (Sel₁ : Finset (Fin (nG o₁)))
    (Sel₂ : Finset (Fin (nG o₂))),
    H₁.IsSubgraphOf (S' o₁).graph → H₂.IsSubgraphOf (S' o₂).graph →
    SubgraphSupportedAt H₁ (P' o₁) Sel₁
      ((T' o₁).ringClosedInner (hR' o₁) (arcChoice' o₁) (hN' o₁) ⟨q - 1, by wr_omega⟩)
      (C' o₁ ⟨q - 1, by wr_omega⟩) →
    SubgraphSupportedAt H₂ (P' o₂) Sel₂
      ((T' o₂).ringClosedInner (hR' o₂) (arcChoice' o₂) (hN' o₂) ⟨q - 1, by wr_omega⟩)
      (C' o₂ ⟨q - 1, by wr_omega⟩) →
    (o₁ = o₂ → Disjoint H₁.verts H₂.verts) →
    Disjoint (H₁.extendByLegs (emb o₁).vEmb (emb o₁).eEmb (pic.leg o₁) Sel₁).verts
      (H₂.extendByLegs (emb o₂).vEmb (emb o₂).eEmb (pic.leg o₂) Sel₂).verts

/-! ## Lemma 10.7 for one kind of band -/

/-- **Lemma 10.7 for bands of one kind `κ`**. Lemma 10.1 uses the letter kinds
and Lemma 10.8 the planar kind. -/
def Lemma107KindStatement (D : ℕ → ℕ) (κ : BandKind) : Prop :=
  ∀ {p n : ℕ}, 5 ≤ p → 10 ≤ n →
  ∀ {S : Society}, S.IsValid → ¬ (completeGraph p).HasMinor S.graph →
  ∀ {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S), R.IsCylindrical →
  ∀ (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path), T.IsRays hR arcChoice hN hs P →
  ∀ (c : Fin s), c.1 + D p * n < s →
  ∀ (r : ℕ), D p * n ≤ r →
  ∀ (blk : Fin (κ.blocks * r) → Fin K), StrictMono blk →
  ∀ (L Gd : List Path) (gpairs : List (ℕ × ℕ)), L.length = (κ.pairs r).length →
    IsRayLinkage S P (bandRayPairs κ r blk ++ gpairs) (L ++ Gd)
      (T.ringOuter hR arcChoice hN c) →
    (κ = .planar ∨ gpairs = []) →
    (∀ x ∈ gpairs, OutsideBanks r blk x.1 ∧ OutsideBanks r blk x.2) →
  ∀ (nG : Fin κ.openings → ℕ) (gap : (o : Fin κ.openings) → Fin (nG o) → Fin K),
    (∀ o, StrictMono (gap o)) → (∀ o k, κ.InGap r blk o.1 (gap o k).1) →
  ∃ pic : BandPicture D p n T hR arcChoice hN P c.1 κ r blk L Gd gpairs nG gap,
    ∀ (m q : ℕ) (hmq : m + q = 3 * n) (hq : 0 < q) (Z₂ : Finset ℕ)
      (side : ℕ → Option (Fin κ.openings)),
      pic.IsAssignment m Z₂ side → Nonempty (BandChildren pic m q hmq hq Z₂ side)

/-- Lemma 10.7 for bands of kind `κ`, with its computable constant `D`. -/
structure Lemma107KindHyp (κ : BandKind) where
  /-- The constant `D(p)` of Lemma 10.7 for this kind. -/
  D : ℕ → ℕ
  /-- `D` is computable. -/
  D_comp : Computable D
  /-- The statement of Lemma 10.7 for this kind with this `D`. -/
  holds : Lemma107KindStatement D κ

section Mono

variable {D D' : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}

/-- A band picture for `D` is one for any larger `D'`. Only the bound on the deletions and the
bound `g + 3n + 3 ≤ c + D n` mention `D`, and both get weaker as `D` grows. -/
def BandPicture.mono (hD : D p ≤ D' p)
    (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap) :
    BandPicture D' p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap :=
  { pic with
    Z_card := le_trans pic.Z_card hD
    g_le := le_trans pic.g_le (Nat.add_le_add_left (Nat.mul_le_mul_right n hD) c) }

/-- The children of an assignment keep their meaning when `D` grows, since all other fields of
the picture stay the same. -/
def BandChildren.mono (hD : D p ≤ D' p)
    {pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap}
    {m q : ℕ} {hmq : m + q = 3 * n} {hq : 0 < q} {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (ch : BandChildren pic m q hmq hq Z₂ side) :
    BandChildren (pic.mono hD) m q hmq hq Z₂ side :=
  { ch with }

/-- An assignment for the picture with the larger `D` is one for the original picture. -/
theorem BandPicture.isAssignment_mono (hD : D p ≤ D' p)
    (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap) {m : ℕ}
    {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} :
    (pic.mono hD).IsAssignment m Z₂ side ↔ pic.IsAssignment m Z₂ side :=
  Iff.rfl

end Mono

/-- **Lemma 10.7 for one kind is monotone in `D`.** A larger `D` asks for more cycles outside the
restricted graph and a wider band, and allows more deletions and a larger cycle index. -/
theorem Lemma107KindStatement.mono {D D' : ℕ → ℕ} (hD : ∀ p, D p ≤ D' p) {κ : BandKind}
    (h : Lemma107KindStatement D κ) : Lemma107KindStatement D' κ := by
  intro p n hp hn S hS hK R T hR hC arcChoice s hs C hN K P hP c hc r hr blk hblk L Gd
    gpairs hL hlink hpl hout nG gap hgap hin
  have hmul : D p * n ≤ D' p * n := Nat.mul_le_mul_right n (hD p)
  obtain ⟨pic, hch⟩ := h hp hn hS hK T hR hC arcChoice hs hN P hP c (by wr_omega) r (by wr_omega) blk
    hblk L Gd gpairs hL hlink hpl hout nG gap hgap hin
  refine ⟨pic.mono (hD p), fun m q hmq hq Z₂ side ha => ?_⟩
  obtain ⟨ch⟩ := hch m q hmq hq Z₂ side ((pic.isAssignment_mono (hD p)).mp ha)
  exact ⟨ch.mono (hD p)⟩

end

/-! ## Lemma 10.7 for one letter -/

public section

/-- The pairs of a single letter lie in its blocks. -/
theorem surfaceWordPairs_single_lt (ℓ : SurfaceLetter) (r : ℕ) :
    ∀ x ∈ surfaceWordPairs [ℓ] r, x.1 < SurfaceWord.blockCount [ℓ] * r ∧
      x.2 < SurfaceWord.blockCount [ℓ] * r := by
  intro x hx
  cases ℓ with
  | crosscap =>
    simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, List.mem_map,
      List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
    simp
    wr_omega
  | handle =>
    simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, List.mem_append,
      List.mem_map, List.mem_range] at hx
    simp only [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
    rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> wr_omega

/-- For one letter whose blocks are the first radial paths, the band pairs are the word pairs. -/
theorem bandRayPairs_letter (ℓ : SurfaceLetter) {r K : ℕ}
    (blk : Fin ((BandKind.letter ℓ).blocks * r) → Fin K) (hblk : ∀ i, (blk i).1 = i.1) :
    bandRayPairs (.letter ℓ) r blk = surfaceWordPairs [ℓ] r := by
  unfold bandRayPairs BandKind.pairs
  conv_rhs => rw [← List.map_id (surfaceWordPairs [ℓ] r)]
  apply List.map_congr_left
  intro x hx
  obtain ⟨h1, h2⟩ := surfaceWordPairs_single_lt ℓ r x hx
  have e : ∀ k, k < SurfaceWord.blockCount [ℓ] * r → blkIdx blk k = k := by
    intro k hk
    have hk' : k < (BandKind.letter ℓ).blocks * r := hk
    unfold blkIdx
    simp only [hk', ↓reduceDIte]
    exact hblk _
  simp only [id, e _ h1, e _ h2]

/-- The first vertex of a nonempty path is its vertex `0`. -/
theorem Path.first_eq_getElem_zero {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0] := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h]
  rfl

/-- The first vertex of the image of a nonempty path. -/
theorem Path.embed_first {P : Path} (h : P.verts ≠ []) (vEmb eEmb : ℕ → ℕ) :
    (P.embed vEmb eEmb).first = vEmb P.first := by
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil h
  simp [Path.embed, Path.first, hv]

/-- A list of length one over `Fin` of one opening. -/
theorem ofFn_letter_openings {α : Type*} (ℓ : SurfaceLetter)
    (X : Fin (BandKind.letter ℓ).openings → α) (o₀ : Fin (BandKind.letter ℓ).openings) :
    List.ofFn X = [X o₀] := by
  have hlen : (BandKind.letter ℓ).openings = 1 := rfl
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_singleton]
    congr 1
    ext
    have := o₀.2
    simp only [List.length_ofFn, hlen] at h1 this
    simp only
    wr_omega

/-- **Lemma 10.7 for one letter** (`Lemma107Statement`) follows from Lemma 10.7 for the letter
kinds. The blocks are the first radial paths, there are no guards, the one opening takes the gap
radial paths, and the assignment at level `0` gives the whole outstanding graph to it. -/
theorem lemma107Statement_of_letters {D : ℕ → ℕ}
    (h : ∀ ℓ : SurfaceLetter, Lemma107KindStatement D (.letter ℓ)) : Lemma107Statement D := by
  intro p n hp hn S hS hKp R T hR hCyl arcChoice s hs C hN K P hP c hc ℓ r hr hK L hL gap
    hgap hgapK
  have hblk : ∀ i : Fin ((BandKind.letter ℓ).blocks * r), i.1 < K :=
    fun i => lt_of_lt_of_le i.2 hK
  let blk : Fin ((BandKind.letter ℓ).blocks * r) → Fin K := fun i => ⟨i.1, hblk i⟩
  have hpairs : bandRayPairs (.letter ℓ) r blk = surfaceWordPairs [ℓ] r :=
    bandRayPairs_letter ℓ blk (fun _ => rfl)
  let o₀ : Fin (BandKind.letter ℓ).openings := ⟨0, Nat.one_pos⟩
  have ho : ∀ o : Fin (BandKind.letter ℓ).openings, o = o₀ := fun o =>
    Fin.ext (by have := o.2; change o.1 < 1 at this; change o.1 = 0; wr_omega)
  obtain ⟨pic, hassign⟩ := h ℓ hp hn hS hKp T hR hCyl arcChoice hs hN P hP c hc
    r hr blk (fun _ _ hab => hab) L [] [] (by
      rw [hL.2.1.1]; rfl)
    (by rw [List.append_nil, List.append_nil, hpairs]; exact hL) (Or.inr rfl)
    (by simp) (fun _ => n) (fun _ => gap) (fun _ => hgap)
    (fun _ k i => lt_of_lt_of_le i.2 (hgapK k))
  obtain ⟨ch⟩ := hassign 0 (3 * n) (by wr_omega) (by wr_omega) ∅ (fun _ => some o₀)
    ⟨by simp, fun o _ _ => by rw [ho o], fun _ _ _ _ _ => rfl⟩
  have hray : ∀ k, (P (gap k)).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    fun k => (hP.1 (gap k)).1.1
  refine ⟨pic.Z, { ch.B with center := (ch.holes o₀).1 }, (ch.holes o₀).2, pic.g, pic.g_lt,
    ch.S' o₀, ch.emb o₀, ch.R' o₀, ch.T' o₀, ch.hR' o₀, ch.arcChoice' o₀, ch.C' o₀, ch.hN' o₀,
    ch.P' o₀, pic.sel, fun k => pic.leg o₀ k, pic.Z_card, pic.Z_nonsociety, ?_, ch.B_euler,
    ch.B_orient, ?_, pic.crop_lt, pic.g_le, (ch.child_valid o₀).1, (ch.child_valid o₀).2.1,
    (ch.child_valid o₀).2.2, pic.sel_mono, ?_, ?_, ?_⟩
  · have hB := ch.B_rend
    rw [Finset.union_empty] at hB
    exact hB
  · intro i hi
    exact ch.ordinary i fun o hio => hi (by rw [hio, ho o])
  · intro φ t v hv
    obtain ⟨hrv, _⟩ := pic.rail_avoid φ t
    obtain ⟨hvZ, hvV, hvo⟩ := hrv v hv
    refine ⟨hvZ, fun hvB => ?_, fun k hvk => ?_⟩
    · rcases (ch.hole_verts o₀ v).1 hvB with ⟨hin, _⟩ | ⟨hreg, _⟩
      · exact (hvo o₀).1 ((pic.core_sub o₀).2.2.1 v hin)
      · rcases hreg with hV | ⟨_, _, h0, _⟩
        · exact hvV hV
        · exact absurd h0 (lt_irrefl 0)
    · obtain ⟨hjc, hcl⟩ := pic.join_lt_cut o₀ k
      apply (hvo o₀).2 k
      change v ∈ ((P (gap k)).subpath 0 (pic.join o₀ k)).verts at hvk
      rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)] at hvk
      rw [Path.mem_subpath_verts_iff (Nat.zero_le _) hcl]
      obtain ⟨q, hq0, hq1, hq, hqv⟩ := hvk
      exact ⟨q, hq0, by wr_omega, hq, hqv⟩
  · intro k
    obtain ⟨hjc, hcl⟩ := pic.join_lt_cut o₀ k
    obtain ⟨hjr, hrc, _⟩ := ch.rayEnd_spec o₀ k
    refine ⟨Path.subpath_isPathIn (hray k) (Nat.zero_le _) (by wr_omega), ?_, ?_⟩
    · change ((P (gap k)).subpath 0 (pic.join o₀ k)).first = _
      rw [Path.subpath_first (Nat.zero_le _) (by wr_omega),
        Path.first_eq_getElem_zero (by wr_omega)]
    · change ((P (gap k)).subpath 0 (pic.join o₀ k)).last = _
      have hne : (ch.P' o₀ k).verts ≠ [] :=
        ((ch.child_valid o₀).2.2.1 k).1.1.1
      rw [Path.subpath_last (Nat.zero_le _) (by wr_omega),
        ← Path.embed_first hne (ch.emb o₀).vEmb (ch.emb o₀).eEmb, ch.rays o₀ k,
        Path.subpath_first (by wr_omega) (by wr_omega)]
  · intro pairs' F hpm hreal hinner hsupp
    have hX := ch.extend_paths (fun _ => pairs') (fun _ => F) (fun o => by
      rw [ho o]; exact ⟨hpm, hreal, hinner, hsupp⟩)
    rw [ofFn_letter_openings ℓ _ o₀, ofFn_letter_openings ℓ _ o₀] at hX
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hX
    exact hX

/-- **Lemma 10.7 for one letter** (`Lemma107Statement`) from Lemma 10.7 for the crosscap and the
handle. The constant is the larger of their two constants (`Lemma107KindStatement.mono`). -/
def Lemma107Hyp.ofLetters (hL : (ℓ : SurfaceLetter) → Lemma107KindHyp (.letter ℓ)) :
    Lemma107Hyp where
  D := fun p => max ((hL .crosscap).D p) ((hL .handle).D p)
  D_comp := Primrec.nat_max.to_comp.comp (hL .crosscap).D_comp (hL .handle).D_comp
  holds := @lemma107Statement_of_letters _ fun ℓ => by
    cases ℓ with
    | crosscap =>
      exact @Lemma107KindStatement.mono _ _ (fun _ => le_max_left _ _) _ (hL .crosscap).holds
    | handle =>
      exact @Lemma107KindStatement.mono _ _ (fun _ => le_max_right _ _) _ (hL .handle).holds

end

end MinorDecomp
