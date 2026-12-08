module

public import MinorDecomp.Flpsz.Workspace
public import MinorDecomp.Flpsz.Section9Folio
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 11.1 of `[FLPSZ]`: Frame Definitions and Observations 11.1–11.3

This file formalizes Definitions 11.1–11.10 and Observations 11.1–11.3 of `[FLPSZ]` (Fomin,
Lokshtanov, Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*,
`arXiv:1904.02944v2`, Section 11.1, pp. 50–56):

* **Frames and Ordered Frames (Definitions 11.1–11.2)**:
  0-indexed `2q`-workspace `W : Workspace Γ (2 * q)` where `Frame[ℓ]` (`ℓ < q`) is the border of
  `[q - 1 - ℓ, q + ℓ] × [q - 1 - ℓ, q + ℓ]`, partitioned into `up`, `right`, `down`, `left`
  with cyclic order `frameLt`.
* **Instance, Solutions, Terminal-Free Frames, and Representations (Definitions 11.3–11.5,
  Observation 11.1)**:
  - `FlpszInstance`: global setup `(G, A, t, δ_star, A', B', Bstar, D)` matching `corollary_9_2`.
  - `FolioSolution I`: family of rooted topological minor witnesses for the `δ_star`-folio of `G`.
  - `FlpszInstance.IsTermFree`: `(ℓ, d)`-terminal-free solution (Definition 11.3).
  - `FlpszInstance.repGraph`, `repWalk`, `repWitness`: replacing flap excursions
    by edges of `G̃ = D.plane` (Definitions 11.4–11.5).
  - `FlpszInstance.observation_11_1`: **Observation 11.1** (`obs:allpresent`), showing that in an
    `(ℓ, d)`-terminal-free solution, every edge of `repWitness` meeting the `(ℓ, d)`-frame band
    lies in `D.plane` and no flap interior touching the band is visited.
* **Vacant Frames (Definition 11.6, Observation 11.2)**:
  - `FlpszInstance.IsVacant`.
* **Annulus Segments, Crossings, and Few Crossings (Definitions 11.7–11.9, Observation 11.3)**:
  - `SegmentSide`, `Quadrant`, `walkSlice`, `IsAnnulusSeg`, `InQuadSeg`, `IsCrossingSeg`,
    `crossingSegs`, `crossingSegs_intern_disjoint`, `HasFewCrossings`.
  - `observation_11_3`: **Observation 11.3** (`obs:ulrb`), every `(ℓ, d)`-segment of a vacant
    terminal-free witness lies in one of the four quadrants.
* **Oriented Columns and Rows (Definition 11.10)**:
  - `Workspace.IsColumn`, `IsOrientedColumn`, `IsRow`, `IsOrientedRow`.
-/

namespace MinorDecomp

/-! ## Part 1: Frames and Ordered Frames (Definitions 11.1–11.2) -/

@[expose] public section

namespace Workspace

/-- Cell `(i, j)` belongs to `Frame[ℓ]` of a `2q`-workspace (0-indexed: border of
`[q - 1 - ℓ, q + ℓ] × [q - 1 - ℓ, q + ℓ]`, `[FLPSZ, Definition 11.1]`, p. 50). -/
def inFrame (q ℓ : ℕ) (i j : Fin (2 * q)) : Prop :=
  ℓ < q ∧
  ((i.1 = q - 1 - ℓ ∧ q - 1 - ℓ ≤ j.1 ∧ j.1 ≤ q + ℓ) ∨
   (i.1 = q + ℓ ∧ q - 1 - ℓ ≤ j.1 ∧ j.1 ≤ q + ℓ) ∨
   (j.1 = q - 1 - ℓ ∧ q - 1 - ℓ ≤ i.1 ∧ i.1 ≤ q + ℓ) ∨
   (j.1 = q + ℓ ∧ q - 1 - ℓ ≤ i.1 ∧ i.1 ≤ q + ℓ))

open Classical in
/-- The vertex set `⋃_{N ∈ Frame[ℓ]} in(N) ∩ V(Γ)` of the `ℓ`-frame. -/
noncomputable def frameVerts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ : ℕ) :
    Finset ℕ :=
  ((Finset.univ : Finset (Fin (2 * q) × Fin (2 * q))).filter
    fun p => inFrame q ℓ p.1 p.2).biUnion fun p => W.cell p.1 p.2

open Classical in
/-- The vertex set `⋃_{ℓ - d ≤ t ≤ ℓ + d} Frame[t]` of the `(ℓ, d)`-frame band. -/
noncomputable def frameBandVerts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ d : ℕ) :
    Finset ℕ :=
  (Finset.Icc (ℓ - d) (ℓ + d)).biUnion fun t => W.frameVerts t

open Classical in
/-- The vertex set `⋃_{ℓ - d < t < ℓ + d} Frame[t]` strictly between `Frame[ℓ - d]` and
`Frame[ℓ + d]`. -/
noncomputable def strictBandVerts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ d : ℕ) :
    Finset ℕ :=
  (Finset.Ioo (ℓ - d) (ℓ + d)).biUnion fun t => W.frameVerts t

/-- The four sides of `Frame[ℓ]` in clockwise order (`[FLPSZ, Definition 11.2]`, p. 50). -/
inductive FrameSide where
  | up | right | down | left
  deriving DecidableEq, Repr

/-- Side rank `0, 1, 2, 3` for `up, right, down, left`. -/
def FrameSide.rank : FrameSide → ℕ
  | .up => 0
  | .right => 1
  | .down => 2
  | .left => 3

/-- Classify a cell `(i, j) ∈ Frame[ℓ]` into its side (`[FLPSZ, Definition 11.2]`, p. 50). -/
def frameSide (q ℓ : ℕ) (i j : Fin (2 * q)) : FrameSide :=
  if i.1 = q - 1 - ℓ then .up
  else if i.1 = q + ℓ then .down
  else if j.1 = q + ℓ then .right
  else .left

/-- The clockwise strict order `<` on `Frame[ℓ]` (`[FLPSZ, Definition 11.2]`, p. 50). -/
def frameLt (q ℓ : ℕ) (p₁ p₂ : Fin (2 * q) × Fin (2 * q)) : Prop :=
  let s₁ := frameSide q ℓ p₁.1 p₁.2
  let s₂ := frameSide q ℓ p₂.1 p₂.2
  s₁.rank < s₂.rank ∨
  (s₁ = .up ∧ s₂ = .up ∧ p₁.2.1 < p₂.2.1) ∨
  (s₁ = .right ∧ s₂ = .right ∧ p₁.1.1 < p₂.1.1) ∨
  (s₁ = .down ∧ s₂ = .down ∧ p₂.2.1 < p₁.2.1) ∨
  (s₁ = .left ∧ s₂ = .left ∧ p₂.1.1 < p₁.1.1)

/-- The vacant row predicate (`[FLPSZ, Definition 11.6]`, p. 52, 0-indexed):
rows `[q - ℓ + d, q - ℓ + d + α - 1]` (upper) and `[q + ℓ - d - α, q + ℓ - d - 1]` (lower). -/
def vacantRow (q ℓ d α : ℕ) (i : Fin (2 * q)) : Prop :=
  (q - ℓ + d ≤ i.1 ∧ i.1 < q - ℓ + d + α) ∨
  (q + ℓ - d - α ≤ i.1 ∧ i.1 < q + ℓ - d)

/-- Side of an annulus segment (`exterior` touches `Frame[ℓ + d]`, `interior` touches `Frame[ℓ - d]`). -/
inductive SegmentSide where
  | exterior | interior
  deriving DecidableEq, Repr

/-- The four quadrants of a `2q`-workspace (`[FLPSZ, Definition 11.7]`, p. 53). -/
inductive Quadrant where
  | upLeft | upRight | downLeft | downRight
  deriving DecidableEq, Repr

/-- Cell `(i, j)` lies in quadrant `y` of a `2q`-workspace (0-indexed: `< q` vs `≥ q`). -/
def inQuadrant (q : ℕ) (y : Quadrant) (i j : Fin (2 * q)) : Prop :=
  match y with
  | .upLeft => i.1 < q ∧ j.1 < q
  | .upRight => i.1 < q ∧ q ≤ j.1
  | .downLeft => q ≤ i.1 ∧ j.1 < q
  | .downRight => q ≤ i.1 ∧ q ≤ j.1

/-- `P` is a `j`-column of `W` (`[FLPSZ, Definition 11.10]`, p. 55). -/
def IsColumn {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (j : Fin q)
    {u v : ℕ} (P : Γ.adj.Walk u v) : Prop :=
  P.IsPath ∧
  (∀ x ∈ P.support, ∃ i : Fin q, x ∈ W.cell i j) ∧
  (∀ (i : ℕ) (hi : i + 1 < q),
    ∃! e : Sym2 ℕ, e ∈ P.edges ∧
      ∃ a b : ℕ, e = s(a, b) ∧ a ∈ W.cell ⟨i, by omega⟩ j ∧ b ∈ W.cell ⟨i + 1, hi⟩ j)

/-- `P` is a `j`-oriented column of `W` (`[FLPSZ, Definition 11.10]`, p. 55): a `j`-column starting
in row `0` and ending in row `q - 1`. -/
def IsOrientedColumn {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (hq : 0 < q) (j : Fin q)
    {u v : ℕ} (P : Γ.adj.Walk u v) : Prop :=
  W.IsColumn j P ∧ u ∈ W.cell ⟨0, hq⟩ j ∧ v ∈ W.cell ⟨q - 1, by omega⟩ j

/-- `P` is an `i`-row of `W` (`[FLPSZ, Definition 11.10]`, p. 55). -/
def IsRow {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i : Fin q)
    {u v : ℕ} (P : Γ.adj.Walk u v) : Prop :=
  P.IsPath ∧
  (∀ x ∈ P.support, ∃ j : Fin q, x ∈ W.cell i j) ∧
  (∀ (j : ℕ) (hj : j + 1 < q),
    ∃! e : Sym2 ℕ, e ∈ P.edges ∧
      ∃ a b : ℕ, e = s(a, b) ∧ a ∈ W.cell i ⟨j, by omega⟩ ∧ b ∈ W.cell i ⟨j + 1, hj⟩)

/-- `P` is an `i`-oriented row of `W` (`[FLPSZ, Definition 11.10]`, p. 55). -/
def IsOrientedRow {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (hq : 0 < q) (i : Fin q)
    {u v : ℕ} (P : Γ.adj.Walk u v) : Prop :=
  W.IsRow i P ∧ u ∈ W.cell i ⟨0, hq⟩ ∧ v ∈ W.cell i ⟨q - 1, by omega⟩

end Workspace

end

/-! ## Basic frame membership lemmas -/

namespace Workspace

public theorem mem_frameVerts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    (ℓ v : ℕ) :
    v ∈ W.frameVerts ℓ ↔ ∃ i j : Fin (2 * q), inFrame q ℓ i j ∧ v ∈ W.cell i j := by
  classical
  simp only [frameVerts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]

public theorem mem_frameBandVerts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    (ℓ d v : ℕ) :
    v ∈ W.frameBandVerts ℓ d ↔ ∃ t, ℓ - d ≤ t ∧ t ≤ ℓ + d ∧ v ∈ W.frameVerts t := by
  classical
  simp only [frameBandVerts, Finset.mem_biUnion, Finset.mem_Icc]
  exact ⟨fun ⟨t, ⟨h1, h2⟩, hv⟩ => ⟨t, h1, h2, hv⟩, fun ⟨t, h1, h2, hv⟩ => ⟨t, ⟨h1, h2⟩, hv⟩⟩

public theorem mem_strictBandVerts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    (ℓ d v : ℕ) :
    v ∈ W.strictBandVerts ℓ d ↔ ∃ t, ℓ - d < t ∧ t < ℓ + d ∧ v ∈ W.frameVerts t := by
  classical
  simp only [strictBandVerts, Finset.mem_biUnion, Finset.mem_Ioo]
  exact ⟨fun ⟨t, ⟨h1, h2⟩, hv⟩ => ⟨t, h1, h2, hv⟩, fun ⟨t, h1, h2, hv⟩ => ⟨t, ⟨h1, h2⟩, hv⟩⟩

/-- For any cell `(i, j)` in a `2q`-workspace (`0 < q`), its unique frame index `ℓ` is
`max (if i < q then q - 1 - i else i - q) (if j < q then q - 1 - j else j - q)`. -/
public theorem inFrame_unique {q ℓ₁ ℓ₂ : ℕ} {i j : Fin (2 * q)}
    (h1 : inFrame q ℓ₁ i j) (h2 : inFrame q ℓ₂ i j) : ℓ₁ = ℓ₂ := by
  rcases h1 with ⟨hl1, c1⟩
  rcases h2 with ⟨hl2, c2⟩
  rcases c1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rcases c2 with ⟨d, e, f⟩ | ⟨d, e, f⟩ | ⟨d, e, f⟩ | ⟨d, e, f⟩ <;> omega

public theorem frameVerts_disjoint {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) : Disjoint (W.frameVerts ℓ₁) (W.frameVerts ℓ₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases (W.mem_frameVerts_iff ℓ₁ v).mp hv1 with ⟨i₁, j₁, hf1, hc1⟩
  rcases (W.mem_frameVerts_iff ℓ₂ v).mp hv2 with ⟨i₂, j₂, hf2, hc2⟩
  have heq : (i₁, j₁) = (i₂, j₂) := by
    by_contra hne_p; exact Finset.disjoint_left.mp (W.cell_disj i₁ j₁ i₂ j₂ hne_p) hc1 hc2
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact hne (inFrame_unique hf1 hf2)

public theorem frameVerts_sub_verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ : ℕ) :
    W.frameVerts ℓ ⊆ W.verts := by
  intro v hv
  rcases (W.mem_frameVerts_iff ℓ v).mp hv with ⟨i, j, _, hvij⟩
  exact W.cell_sub_verts i j hvij

public theorem frameBandVerts_sub_verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    (ℓ d : ℕ) : W.frameBandVerts ℓ d ⊆ W.verts := by
  intro v hv
  rcases (W.mem_frameBandVerts_iff ℓ d v).mp hv with ⟨t, _, _, hvt⟩
  exact W.frameVerts_sub_verts t hvt

public theorem exists_isOrientedColumn {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (j : Fin q) :
    ∃ (u v : ℕ) (P : Γ.adj.Walk u v), W.IsOrientedColumn hq j P := by
  obtain ⟨u, v, P, hu, hv, hp, hs, ht⟩ := W.exists_orientedColumn hq j
  exact ⟨u, v, P, ⟨hp, hs, ht⟩, hu, hv⟩

public theorem exists_isOrientedRow {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (i : Fin q) :
    ∃ (u v : ℕ) (P : Γ.adj.Walk u v), W.IsOrientedRow hq i P := by
  obtain ⟨u, v, P, hu, hv, hp, hs, ht⟩ := W.exists_orientedRow hq i
  exact ⟨u, v, P, ⟨hp, hs, ht⟩, hu, hv⟩

/-- No vertex of a workspace `W` lies on `Γ.outerFace` (because `W` lies strictly inside the
ambient collar cycle `[1, q + 2] × [1, q + 2]`). -/
public theorem not_onOuterFace_of_mem_verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {v : ℕ} (hv : v ∈ W.verts) : ¬ Γ.OnOuterFace v := by
  rcases (W.mem_verts_iff v).mp hv with ⟨i, j, hvij⟩
  have hq : 0 < q := Fin.pos i
  let ar₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  obtain ⟨C, hC_real, _, _, _, _, hIn, _, _⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ar₁ ar₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
  have hstr : Γ.InStrictInner C v :=
    hIn ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega) v hvij
  intro houter
  exact Γ.not_inStrictInner_of_onOuterFace hC_real.1 houter hstr

end Workspace

/-! ## Part 2: `FlpszInstance`, Solutions, Representations, Observations 11.1–11.2 -/

@[expose] public section

/-- The fixed instance data of `[FLPSZ]` Sections 10–11 (matching `corollary_9_2`): a rooted graph
`G`, apex set `A` (`|A| ≤ t`), folio parameter `δ_star`, separation `(A', B')` of `G \ A`, and a
normalized `C`-flat decomposition `D` of `Bstar = B' + E(C)`. -/
structure FlpszInstance where
  /-- The rooted input graph `G`. -/
  G : RootedGraph
  /-- The apex set `A ⊆ V(G)`. -/
  A : Finset ℕ
  /-- Upper bound `|A| ≤ t`. -/
  t : ℕ
  /-- Folio bound `δ⋆`. -/
  δ_star : ℕ
  /-- Cardinality bound on `A`. -/
  A_card : A.card ≤ t
  /-- Left side `A'` of the separation of `G \ A`. -/
  A' : FinSimpleGraph
  /-- Right side `B'` of the separation of `G \ A`. -/
  B' : FinSimpleGraph
  /-- `Bstar = B' + E(C)`. -/
  Bstar : FinSimpleGraph
  /-- Normalized `C`-flat decomposition of `Bstar`. -/
  D : CFlatDecomp Bstar
  /-- `(A', B')` is a separation of `G \ A`. -/
  sep : (G.graph.deleteVerts A).IsSep A' B'
  /-- `V(Bstar) = V(B')`. -/
  Bstar_verts : Bstar.verts = B'.verts
  /-- `E(B') ⊆ E(Bstar)`. -/
  B'_adj_le : B'.adj ≤ Bstar.adj
  /-- Extra edges of `Bstar` lie on `D.outerCycle`. -/
  extra_in_C : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
    D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v
  /-- `V(A') ∩ V(B') = V(C)`. -/
  sep_eq_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v
  /-- `D` is normalized (Observation 3.7). -/
  norm : D.IsNormalized

/-- A solution `𝒮 = {(H, φ_H, ψ_H) : H in δ⋆-folio of G}` to an `FlpszInstance`. -/
def FolioSolution (I : FlpszInstance) : Type :=
  ∀ (H : RootedGraph), InDeltaFolio I.δ_star I.G H → RootedTopoMinor H I.G

namespace FlpszInstance

/-- The extended region `U' = U ∪ ⋃_{V(G_i) ∩ U ≠ ∅} V(G_i)` (flaps touching `U`). -/
def extRegion (I : FlpszInstance) (U : Finset ℕ) : Finset ℕ :=
  U ∪ (I.D.flaps.filter fun F => decide ((F.verts ∩ U).Nonempty)).foldr (fun F acc => F.verts ∪ acc) ∅

/-- A single witness `M` is `(ℓ, d)`-terminal-free (`[FLPSZ, Definition 11.3]`, p. 51). -/
def IsWitnessTermFree (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) : Prop :=
  let U' := I.extRegion (W.frameBandVerts ℓ d)
  (∀ x ∈ M.terminals, x ∉ U') ∧
  (∀ a ∈ I.A, ∀ x ∈ U', ¬ M.realization.adj.Adj a x)

/-- A solution `S : FolioSolution I` is `(ℓ, d)`-terminal-free (`[FLPSZ, Definition 11.3]`, p. 51). -/
def IsTermFree (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d : ℕ) (S : FolioSolution I) : Prop :=
  ∀ H (hH : InDeltaFolio I.δ_star I.G H), I.IsWitnessTermFree W ℓ d (S H hH)

/-- The representation graph `G ∪ G̃` (`[FLPSZ, Definition 11.4]`, p. 51). -/
def repGraph (I : FlpszInstance) : RootedGraph where
  graph := I.G.graph.union I.D.plane.toFinSimpleGraph
  roots := I.G.roots
  roots_sub _ hv := Finset.mem_union_left _ (I.G.roots_sub hv)
  label := I.G.label
  label_inj := I.G.label_inj

end FlpszInstance

end

/-! ## Flap-port adjacency and `repWalk` / `repWitness` (Definitions 11.4–11.5) -/

namespace FlpszInstance

/-- Any two distinct ports of a flap `F ∈ I.D.flaps` are adjacent in `I.D.plane` (by Definition
3.9(4) and `hasFiniteTriangleFace_adj`). -/
public theorem flap_ports_adj (I : FlpszInstance) {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {u v : ℕ} (hu : u ∈ I.D.ports F) (hv : v ∈ I.D.ports F) (hne : u ≠ v) :
    I.D.plane.adj.Adj u v := by
  have hcard : (I.D.ports F).card ≤ 3 := I.D.flap_attach_card F hF
  have hge2 : 2 ≤ (I.D.ports F).card := by
    have hsub : ({u, v} : Finset ℕ) ⊆ I.D.ports F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair hne
    have := Finset.card_le_card hsub; omega
  by_cases h2 : (I.D.ports F).card = 2
  · have heq : I.D.ports F = {u, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne, h2]
    exact I.D.flap_attach_two F hF u v heq hne
  · have h3 : (I.D.ports F).card = 3 := by omega
    have hrem : (I.D.ports F \ {u, v}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset]
      · rw [Finset.card_pair hne]; omega
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    obtain ⟨w, hw_sdiff⟩ := hrem
    obtain ⟨hw_p, hw_not⟩ := Finset.mem_sdiff.mp hw_sdiff
    have huw : u ≠ w := fun h => hw_not (by simp [h])
    have hvw : v ≠ w := fun h => hw_not (by simp [h])
    have heq : I.D.ports F = {u, v, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hne, huw]), Finset.card_pair hvw, h3]
    exact (I.D.plane.hasFiniteTriangleFace_adj (I.D.flap_attach_three F hF u v w heq hne huw hvw)).1

/-- Helper: membership in `extRegion I U`. -/
public theorem mem_extRegion_iff (I : FlpszInstance) (U : Finset ℕ) (v : ℕ) :
    v ∈ I.extRegion U ↔ v ∈ U ∨ ∃ F ∈ I.D.flaps, (F.verts ∩ U).Nonempty ∧ v ∈ F.verts := by
  have hfold : ∀ (ls : List FinSimpleGraph) (x : ℕ),
      x ∈ ls.foldr (fun F acc => F.verts ∪ acc) ∅ ↔ ∃ F ∈ ls, x ∈ F.verts := by
    intro ls x
    induction ls with
    | nil => simp
    | cons F tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨F', hF', hx⟩)
        · exact ⟨F, Or.inl rfl, h⟩
        · exact ⟨F', Or.inr hF', hx⟩
      · rintro ⟨F', rfl | hF', hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨F', hF', hx⟩
  simp only [extRegion, Finset.mem_union, hfold, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨F, ⟨hF, hne⟩, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨F, hF, hne, hv⟩
  · rintro (h | ⟨F, hF, hne, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨F, ⟨hF, hne⟩, hv⟩

/-- Every vertex of `D.plane` lies in `G.graph.verts` and outside `I.A`. -/
public theorem plane_verts_sub_G (I : FlpszInstance) {v : ℕ} (hv : v ∈ I.D.plane.verts) :
    v ∈ I.G.graph.verts ∧ v ∉ I.A := by
  have hvG0 : v ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ hv
  have hvB' : v ∈ I.B'.verts := I.Bstar_verts ▸ I.D.G0_sub.1 hvG0
  have hvGA : v ∈ (I.G.graph.deleteVerts I.A).verts := I.sep.2.1.1 hvB'
  exact FinSimpleGraph.mem_deleteVerts_verts.mp hvGA

/-- Every vertex of a flap `F ∈ I.D.flaps` lies in `G.graph.verts` and outside `I.A`. -/
public theorem flap_verts_sub_G (I : FlpszInstance) {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {v : ℕ} (hv : v ∈ F.verts) : v ∈ I.G.graph.verts ∧ v ∉ I.A := by
  have hvB' : v ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 hv
  have hvGA : v ∈ (I.G.graph.deleteVerts I.A).verts := I.sep.2.1.1 hvB'
  exact FinSimpleGraph.mem_deleteVerts_verts.mp hvGA

/-- Any edge of `I.G.graph` incident to a vertex `x ∈ D.interior F` (for some flap `F ∈ I.D.flaps`)
whose other endpoint `y` is not in `I.A` must belong to `F` (so `y ∈ F.verts`, i.e.,
`y ∈ D.interior F` or `y ∈ D.ports F`). -/
public theorem adj_of_mem_flap_interior (I : FlpszInstance) {F : FinSimpleGraph}
    (hF : F ∈ I.D.flaps) {x y : ℕ} (hx : x ∈ I.D.interior F) (hyA : y ∉ I.A)
    (hadj : I.G.graph.adj.Adj x y) : F.adj.Adj x y := by
  have hxF : x ∈ F.verts := (Finset.mem_sdiff.mp hx).1
  have hxnotG0 : x ∉ I.D.G0.verts := (Finset.mem_sdiff.mp hx).2
  have hxnotA : x ∉ I.A := (I.flap_verts_sub_G hF hxF).2
  have hadjGA : (I.G.graph.deleteVerts I.A).adj.Adj x y :=
    FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadj, hxnotA, hyA⟩
  -- `x` cannot be in `A'`: `x ∈ B'`, and `A' ∩ B' = outerCycle ⊆ G0`, contradicting `x ∉ G0`.
  have hxB' : x ∈ I.B'.verts := I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 hxF
  have hxnotA' : x ∉ I.A'.verts := by
    intro hxA'
    have honC := (I.sep_eq_C x).mp (Finset.mem_inter.mpr ⟨hxA', hxB'⟩)
    rcases honC with ⟨c, _, hlab⟩
    exact hxnotG0 (I.D.G0_verts_eq ▸ (I.D.plane.mem_verts_iff x).mpr ⟨c, hlab⟩)
  have hadjB' : I.B'.adj.Adj x y := by
    rcases (I.sep.2.2.2.1 x y).mp hadjGA with hA' | hB'
    · exact absurd (I.A'.adj_verts x y hA').1 hxnotA'
    · exact hB'
  have hadjBstar : I.Bstar.adj.Adj x y := I.B'_adj_le hadjB'
  rcases I.D.edges_cover x y hadjBstar with hG0 | ⟨F', hF', hF'adj⟩
  · exact absurd (I.D.G0.adj_verts x y hG0).1 hxnotG0
  · by_cases hFF' : F' = F
    · exact hFF' ▸ hF'adj
    · -- `F` and `F'` are distinct flaps sharing `x`, so `x ∈ D.G0.verts`, contradiction!
      rcases List.mem_iff_getElem.mp hF with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hF' with ⟨j, hj, rfl⟩
      have hij : (⟨i, hi⟩ : Fin I.D.flaps.length) ≠ ⟨j, hj⟩ :=
        fun h => hFF' (congrArg (fun k : Fin I.D.flaps.length => I.D.flaps[k.1]'k.2) h.symm)
      have hx_both : x ∈ I.D.flaps[i].verts ∩ I.D.flaps[j].verts :=
        Finset.mem_inter.mpr ⟨hxF, (I.D.flaps[j].adj_verts x y hF'adj).1⟩
      exact absurd (I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij hx_both) hxnotG0

/-- Every flap `F ∈ I.D.flaps` touching `W.verts` has no edge in `G \ A` leaving `F` into `A'`
except via `D.G0`, and every vertex of `W.verts` is strictly outside `A'.verts`. -/
public theorem not_mem_A'_of_mem_workspace (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane q) {v : ℕ} (hv : v ∈ W.verts) : v ∉ I.A'.verts := by
  intro hvA'
  have hvG0 : v ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub hv
  have hvB' : v ∈ I.B'.verts := I.Bstar_verts ▸ I.D.G0_sub.1 hvG0
  have honC : I.D.plane.OnCycleVert I.D.outerCycle v :=
    (I.sep_eq_C v).mp (Finset.mem_inter.mpr ⟨hvA', hvB'⟩)
  -- Since `D.outerCycle` bounds `D.plane.outerFace`, every vertex of `D.outerCycle` lies on
  -- `D.plane.outerFace`, contradicting `W.not_onOuterFace_of_mem_verts`!
  rcases honC with ⟨c, hc, hlab⟩
  have hbounds := I.D.outerCycle_bounds
  have h3 : 3 ≤ I.D.outerCycle.length := by
    have hlen_pos := hbounds.1.1.1
    have hM := I.D.plane.map_valid.1.1
    by_contra hlt
    have h12 : I.D.outerCycle.length = 1 ∨ I.D.outerCycle.length = 2 := by omega
    rcases h12 with h1 | h2
    · have hnext := hbounds.1.1.2.2.2 ⟨0, by omega⟩
      have h0eq : I.D.outerCycle[(0 + 1) % I.D.outerCycle.length]'(Nat.mod_lt _ hlen_pos) =
          I.D.outerCycle[0]'(by omega) := by congr 1; simp [h1]
      have hsv : I.D.plane.map.toMap.SameVertex
          (I.D.plane.map.t0 (I.D.outerCycle[0]'(by omega)))
          (I.D.outerCycle[0]'(by omega)) := by
        rw [h0eq] at hnext; exact hnext
      have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex I.D.plane.map_valid.1 hsv
      exact (I.D.plane.map_valid.2.2.1 _ (hbounds.1.2 _ (List.getElem_mem (by omega)))).2.2 hlab_eq.symm
    · have hc0 := hbounds.1.2 (I.D.outerCycle[0]'(by omega)) (List.getElem_mem (by omega))
      have hc1 := hbounds.1.2 (I.D.outerCycle[1]'(by omega)) (List.getElem_mem (by omega))
      have hn0 := hbounds.1.1.2.2.2 ⟨0, by omega⟩
      have hn1 := hbounds.1.1.2.2.2 ⟨1, by omega⟩
      have h0eq : I.D.outerCycle[(0 + 1) % I.D.outerCycle.length]'(Nat.mod_lt _ hlen_pos) =
          I.D.outerCycle[1]'(by omega) := by congr 1; simp [h2]
      have h1eq : I.D.outerCycle[(1 + 1) % I.D.outerCycle.length]'(Nat.mod_lt _ hlen_pos) =
          I.D.outerCycle[0]'(by omega) := by congr 1; simp [h2]
      have hl01 := NodeMap.IsValid.lab_eq_of_sameVertex I.D.plane.map_valid.1 (by rw [h0eq] at hn0; exact hn0)
      have hl10 := NodeMap.IsValid.lab_eq_of_sameVertex I.D.plane.map_valid.1 (by rw [h1eq] at hn1; exact hn1)
      have hse := I.D.plane.map_valid.2.2.2 _ _ hc0 hc1 (Sym2.eq_iff.mpr (Or.inr ⟨hl10.symm, hl01⟩))
      exact hbounds.1.1.2.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) hse
  obtain ⟨z₀, hsf₀, _, hlab₀⟩ := I.D.plane.faceStep_along_boundsOuterFace hbounds h3
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  have houter : I.D.plane.OnOuterFace v := by
    refine ⟨I.D.plane.map.toMap.faceStep^[i] z₀, hsf₀.trans (Map.sameFace_faceStep_iterate _ z₀ i), ?_⟩
    rw [hlab₀ i]
    have hmod : i % I.D.outerCycle.length = i := Nat.mod_eq_of_lt hi
    simpa only [hmod] using hlab
  exact W.not_onOuterFace_of_mem_verts hv houter

/-- Helper: check if a walk `rest : G.adj.Walk b t` starts in `D.interior F` and reaches
`D.ports F` while staying inside `D.interior F` before hitting `D.ports F`. -/
private noncomputable def flapExitSearch (I : FlpszInstance) (F : FinSimpleGraph)
    {b t : ℕ} (rest : I.G.graph.adj.Walk b t) :
    Option (Σ y : ℕ, {r : I.G.graph.adj.Walk y t // r.length < rest.length + 1 ∧
      y ∈ I.D.ports F ∧
      (∀ z ∈ r.support, z ∈ rest.support) ∧
      (∀ z ∈ rest.support, z ∈ r.support ∨ z ∈ I.D.interior F) ∧
      (rest.IsPath → r.IsPath) ∧
      (∀ e ∈ r.edges, e ∈ rest.edges)}) :=
  letI := Classical.decEq ℕ
  letI := Classical.propDecidable
  match rest with
  | .nil => none
  | .cons (v := c) _ tail =>
    if hb' : b ∈ I.D.interior F then
      if hc : c ∈ I.D.ports F then
        some ⟨c, ⟨tail, by simp, hc, fun z hz => List.mem_cons_of_mem b hz,
          fun z hz => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact Or.inr hb'
            · exact Or.inl hz,
          fun hp => by
            have hnd := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact SimpleGraph.Walk.IsPath.mk' hnd.2,
          fun e he => by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he⟩⟩
      else
        match flapExitSearch I F tail with
        | none => none
        | some ⟨y, ⟨r, hlen, hy, hsub, hcov, hpath, hedges⟩⟩ =>
          some ⟨y, ⟨r, Nat.lt_succ_of_lt hlen, hy,
            fun z hz => List.mem_cons_of_mem b (hsub z hz),
            fun z hz => by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact Or.inr hb'
              · exact hcov z hz,
            fun hp => by
              have hnd := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hpath (SimpleGraph.Walk.IsPath.mk' hnd.2),
            fun e he => by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hedges e he)⟩⟩
    else none
termination_by rest.length

private theorem flapExitSearch_some_of_mem_ports (I : FlpszInstance) (F : FinSimpleGraph)
    {b t : ℕ} (rest : I.G.graph.adj.Walk b t)
    (hb : b ∈ I.D.interior F) (ht_not : t ∉ I.D.interior F)
    (hstep_in : ∀ x y, s(x, y) ∈ rest.edges → x ∈ I.D.interior F → y ∈ F.verts) :
    (flapExitSearch I F rest).isSome := by
  classical
  induction rest with
  | nil => exact absurd hb ht_not
  | @cons b' c t' hbc tail ih =>
    rw [flapExitSearch]
    simp only [hb, ↓reduceDIte]
    by_cases hc : c ∈ I.D.ports F
    · simp [hc]
    · simp only [hc, ↓reduceDIte]
      have hcF : c ∈ F.verts := hstep_in b' c (by simp [SimpleGraph.Walk.edges_cons]) hb
      have hc_int : c ∈ I.D.interior F := by
        rw [CFlatDecomp.interior, Finset.mem_sdiff]
        refine ⟨hcF, fun hcG0 => hc (Finset.mem_inter.mpr ⟨hcF, hcG0⟩)⟩
      have htail := ih hc_int ht_not fun x y he => hstep_in x y (by simp [SimpleGraph.Walk.edges_cons, he])
      cases h : flapExitSearch I F tail with
      | none => rw [h] at htail; simp at htail
      | some _ => simp

open Classical in
/-- Predicate used by `repWalk` to select a flap exited by `rest`. -/
private noncomputable def flapExitPred (I : FlpszInstance) {b₀ t₀ : ℕ}
    (a₀ : ℕ) (rest : I.G.graph.adj.Walk b₀ t₀) (F : FinSimpleGraph) : Bool :=
  decide (a₀ ∈ I.D.ports F ∧ b₀ ∈ I.D.interior F) && (flapExitSearch I F rest).isSome

open Classical in
/-- Replace every maximal flap excursion (`a ∈ D.ports F → D.interior F → ... → y ∈ D.ports F`
with `a ≠ y`) of a walk `w` in `I.G.graph` by the single virtual edge `a - y` in `I.repGraph`
(`[FLPSZ, Definition 11.4]`, p. 51). -/
public noncomputable def repWalk (I : FlpszInstance) {s t : ℕ} (w : I.G.graph.adj.Walk s t) :
    I.repGraph.graph.adj.Walk s t :=
  match w with
  | .nil => .nil
  | .cons (v := b₀) hab rest =>
    match I.D.flaps.find? (flapExitPred I s rest) with
    | none => .cons (Or.inl hab) (I.repWalk rest)
    | some F =>
      if hcond : F ∈ I.D.flaps ∧ s ∈ I.D.ports F ∧ b₀ ∈ I.D.interior F then
        match flapExitSearch I F rest with
        | none => .cons (Or.inl hab) (I.repWalk rest)
        | some ⟨y, ⟨r, _hrlen, hyP, _, _, _, _⟩⟩ =>
          if hne : s ≠ y then
            .cons (Or.inr (I.flap_ports_adj hcond.1 hcond.2.1 hyP hne)) (I.repWalk r)
          else
            .cons (Or.inl hab) (I.repWalk rest)
      else
        .cons (Or.inl hab) (I.repWalk rest)
termination_by w.length
decreasing_by
  all_goals simp_wf
  all_goals try omega

open Classical in
/-- Core invariants of `repWalk`: support is a subset of `w.support`, every `D.G0.verts` vertex
is preserved, and if `w` is a simple path then `repWalk w` is a simple path, every edge is either
in `w.edges` or in `I.D.plane.adj`, and every terminal-free/apex-free flap interior is avoided. -/
public theorem repWalk_props (I : FlpszInstance) {s t : ℕ} (w : I.G.graph.adj.Walk s t) :
    (∀ x ∈ (I.repWalk w).support, x ∈ w.support) ∧
    (∀ x ∈ w.support, x ∈ I.D.G0.verts → x ∈ (I.repWalk w).support) ∧
    (w.IsPath → (I.repWalk w).IsPath) ∧
    (∀ x y, s(x, y) ∈ (I.repWalk w).edges →
      (s(x, y) ∈ w.edges ∧ I.G.graph.adj.Adj x y) ∨ I.D.plane.adj.Adj x y) ∧
    (∀ F ∈ I.D.flaps, w.IsPath → s ∉ I.D.interior F → t ∉ I.D.interior F →
      (∀ a ∈ I.A, ∀ x ∈ F.verts, s(a, x) ∉ w.edges) →
      ∀ x ∈ (I.repWalk w).support, x ∉ I.D.interior F) := by
  suffices ∀ (n : ℕ) {a b : ℕ} (p : I.G.graph.adj.Walk a b), p.length = n →
      (∀ x ∈ (I.repWalk p).support, x ∈ p.support) ∧
      (∀ x ∈ p.support, x ∈ I.D.G0.verts → x ∈ (I.repWalk p).support) ∧
      (p.IsPath → (I.repWalk p).IsPath) ∧
      (∀ x y, s(x, y) ∈ (I.repWalk p).edges →
        (s(x, y) ∈ p.edges ∧ I.G.graph.adj.Adj x y) ∨ I.D.plane.adj.Adj x y) ∧
      (∀ F ∈ I.D.flaps, p.IsPath → a ∉ I.D.interior F → b ∉ I.D.interior F →
        (∀ u ∈ I.A, ∀ x ∈ F.verts, s(u, x) ∉ p.edges) →
        ∀ x ∈ (I.repWalk p).support, x ∉ I.D.interior F) from
    this w.length w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b p hlen
    cases p with
    | nil =>
      have hnil : I.repWalk (.nil : I.G.graph.adj.Walk a a) = .nil := by
        rw [repWalk]
      rw [hnil]
      refine ⟨fun _ h => h, fun _ h _ => h, fun _ => SimpleGraph.Walk.IsPath.nil,
        fun _ _ h => by simp at h, fun F _ _ ha _ _ x hx => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
    | @cons _ b₀ _ hab rest =>
      let hab' : I.repGraph.graph.adj.Adj a b₀ := Or.inl hab
      have hstep : I.repWalk (SimpleGraph.Walk.cons hab rest) =
        match I.D.flaps.find? (flapExitPred I a rest) with
        | none => SimpleGraph.Walk.cons hab' (I.repWalk rest)
        | some F =>
          if hcond : F ∈ I.D.flaps ∧ a ∈ I.D.ports F ∧ b₀ ∈ I.D.interior F then
            match flapExitSearch I F rest with
            | none => SimpleGraph.Walk.cons hab' (I.repWalk rest)
            | some ⟨y, ⟨r, _, hyP, _, _, _, _⟩⟩ =>
              if hne : a ≠ y then
                SimpleGraph.Walk.cons (show I.repGraph.graph.adj.Adj a y from
                  Or.inr (I.flap_ports_adj hcond.1 hcond.2.1 hyP hne)) (I.repWalk r)
              else
                SimpleGraph.Walk.cons hab' (I.repWalk rest)
          else
            SimpleGraph.Walk.cons hab' (I.repWalk rest) := by
        conv_lhs => rw [repWalk]
      rw [hstep]
      have hih_rest := ih rest.length (by simp at hlen; omega) rest rfl
      have hfallback_base :
          (∀ x ∈ (SimpleGraph.Walk.cons hab' (I.repWalk rest)).support,
            x ∈ (SimpleGraph.Walk.cons hab rest).support) ∧
          (∀ x ∈ (SimpleGraph.Walk.cons hab rest).support, x ∈ I.D.G0.verts →
            x ∈ (SimpleGraph.Walk.cons hab' (I.repWalk rest)).support) ∧
          ((SimpleGraph.Walk.cons hab rest).IsPath →
            (SimpleGraph.Walk.cons hab' (I.repWalk rest)).IsPath) ∧
          (∀ x y, s(x, y) ∈ (SimpleGraph.Walk.cons hab' (I.repWalk rest)).edges →
            (s(x, y) ∈ (SimpleGraph.Walk.cons hab rest).edges ∧ I.G.graph.adj.Adj x y) ∨ I.D.plane.adj.Adj x y) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
          exact hx.imp id (hih_rest.1 x)
        · intro x hx hxG0
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
          exact hx.imp id (fun h => hih_rest.2.1 x h hxG0)
        · intro hp
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨fun ha => hnd.1 (hih_rest.1 a ha), (hih_rest.2.2.1 (SimpleGraph.Walk.IsPath.mk' hnd.2)).support_nodup⟩
        · intro x y hxy
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
          rcases hxy with heq | htail
          · left
            refine ⟨by rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; exact Or.inl heq, ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          · rcases hih_rest.2.2.2.1 x y htail with ⟨he, ha⟩ | hp
            · exact Or.inl ⟨by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he, ha⟩
            · exact Or.inr hp
      cases hfind : I.D.flaps.find? (flapExitPred I a rest) with
      | none =>
        refine ⟨hfallback_base.1, hfallback_base.2.1, hfallback_base.2.2.1, hfallback_base.2.2.2, ?_⟩
        intro F hF hpath haF htF hnoA x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact haF
        · have hb_not : b₀ ∉ I.D.interior F := by
            intro hbF
            have haA : a ∉ I.A := fun ha => hnoA a ha b₀ (Finset.mem_sdiff.mp hbF).1 (by
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left; rfl)
            have hFadj : F.adj.Adj b₀ a := I.adj_of_mem_flap_interior hF hbF haA hab.symm
            have haFverts : a ∈ F.verts := (F.adj_verts b₀ a hFadj).2
            have haP : a ∈ I.D.ports F := Finset.mem_inter.mpr ⟨haFverts, by
              by_contra hnotG0; exact haF (Finset.mem_sdiff.mpr ⟨haFverts, hnotG0⟩)⟩
            have hstep_in : ∀ u v, s(u, v) ∈ rest.edges → u ∈ I.D.interior F → v ∈ F.verts := by
              intro u v huv huF
              have hvA : v ∉ I.A := fun hv => hnoA v hv u (Finset.mem_sdiff.mp huF).1 (by
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; right; rwa [Sym2.eq_swap])
              exact (F.adj_verts u v (I.adj_of_mem_flap_interior hF huF hvA (rest.adj_of_mem_edges huv))).2
            have hsome := flapExitSearch_some_of_mem_ports I F rest hbF htF hstep_in
            have hpred : flapExitPred I a rest F = true := by
              unfold flapExitPred; simp [haP, hbF, hsome]
            have hnone := List.find?_eq_none.mp hfind F hF
            exact absurd hpred hnone
          have hrest_path : rest.IsPath := by
            have hnd := hpath.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact SimpleGraph.Walk.IsPath.mk' hnd.2
          exact hih_rest.2.2.2.2 F hF hrest_path hb_not htF
            (fun u hu y hy he => hnoA u hu y hy (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
            x hx
      | some F₀ =>
        have hF₀_mem : F₀ ∈ I.D.flaps := List.mem_of_find?_eq_some hfind
        have hF₀_pred : flapExitPred I a rest F₀ = true := List.find?_some hfind
        unfold flapExitPred at hF₀_pred
        rcases Bool.and_eq_true_iff.mp hF₀_pred with ⟨hcond_dec, hsome_F₀⟩
        rcases of_decide_eq_true hcond_dec with ⟨ha₀P, hb₀I⟩
        have hcond : F₀ ∈ I.D.flaps ∧ a ∈ I.D.ports F₀ ∧ b₀ ∈ I.D.interior F₀ :=
          ⟨hF₀_mem, ha₀P, hb₀I⟩
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        cases hs : flapExitSearch I F₀ rest with
        | none => rw [hs] at hsome_F₀; simp at hsome_F₀
        | some val =>
          rcases val with ⟨y, ⟨r, hrlen, hyP, hrsub, hrcov, hrpath, hredges⟩⟩
          have hih_r := ih r.length (by simp at hlen hrlen; omega) r rfl
          dsimp only
          by_cases hne : a ≠ y
          · rw [dite_eq_left_of_eq_true (eq_true hne)]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
              exact hx.imp id (fun h => hrsub x (hih_r.1 x h))
            · intro x hx hxG0
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | hx
              · exact Or.inl rfl
              · right
                rcases hrcov x hx with hxr | hxI
                · exact hih_r.2.1 x hxr hxG0
                · exact absurd hxG0 (Finset.mem_sdiff.mp hxI).2
            · intro hp
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
              have hnd := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              have hr_p : r.IsPath := hrpath (SimpleGraph.Walk.IsPath.mk' hnd.2)
              exact ⟨fun ha => hnd.1 (hrsub a (hih_r.1 a ha)), (hih_r.2.2.1 hr_p).support_nodup⟩
            · intro x y' hxy
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
              rcases hxy with heq | htail
              · right
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact I.flap_ports_adj hF₀_mem ha₀P hyP hne
                · exact (I.flap_ports_adj hF₀_mem ha₀P hyP hne).symm
              · rcases hih_r.2.2.2.1 x y' htail with ⟨he, ha⟩ | hp
                · exact Or.inl ⟨by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hredges _ he), ha⟩
                · exact Or.inr hp
            · intro F hF hpath haF htF hnoA x hx
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact haF
              · have hnd := hpath.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                have hr_p : r.IsPath := hrpath (SimpleGraph.Walk.IsPath.mk' hnd.2)
                have hy_notF : y ∉ I.D.interior F :=
                  fun hyI => (Finset.mem_sdiff.mp hyI).2 (Finset.mem_inter.mp hyP).2
                exact hih_r.2.2.2.2 F hF hr_p hy_notF htF
                  (fun u hu z hz he => hnoA u hu z hz (by
                    rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hredges _ he)))
                  x hx
          · rw [dite_eq_right_of_eq_false (eq_false hne)]
            refine ⟨hfallback_base.1, hfallback_base.2.1, hfallback_base.2.2.1, hfallback_base.2.2.2, ?_⟩
            intro F hF hpath
            exfalso
            have hnd := hpath.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            have hy_in : y ∈ rest.support := hrsub y (SimpleGraph.Walk.start_mem_support r)
            have hay : a = y := not_not.mp hne
            exact hnd.1 (hay ▸ hy_in)

private theorem flapExitSearch_append_of_mem_G0 (I : FlpszInstance) (F : FinSimpleGraph)
    {b m t : ℕ} (rest : I.G.graph.adj.Walk b m) (q : I.G.graph.adj.Walk m t)
    (hm : m ∈ I.D.G0.verts) :
    (flapExitSearch I F rest = none ∧ flapExitSearch I F (rest.append q) = none) ∨
    (∃ (y : ℕ) (r : I.G.graph.adj.Walk y m) (p1 : _) (p2 : _),
      flapExitSearch I F rest = some ⟨y, ⟨r, p1⟩⟩ ∧
      flapExitSearch I F (rest.append q) = some ⟨y, ⟨r.append q, p2⟩⟩) := by
  induction rest with
  | @nil u =>
    left
    refine ⟨by rw [flapExitSearch], ?_⟩
    cases q with
    | nil => rw [SimpleGraph.Walk.nil_append, flapExitSearch]
    | cons _ _ =>
      rw [SimpleGraph.Walk.nil_append, flapExitSearch]
      have hnot : u ∉ I.D.interior F := fun h => (Finset.mem_sdiff.mp h).2 hm
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
  | @cons b' c m' hbc tail ih =>
    rw [SimpleGraph.Walk.cons_append]
    rw [flapExitSearch, flapExitSearch]
    by_cases hb' : b' ∈ I.D.interior F
    · rw [dite_eq_left_of_eq_true (eq_true hb'), dite_eq_left_of_eq_true (eq_true hb')]
      by_cases hc : c ∈ I.D.ports F
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
        exact Or.inr ⟨c, tail, _, _, rfl, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
        rcases ih q hm with ⟨h1, h2⟩ | ⟨y, r, p1, p2, h1, h2⟩
        · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
        · right; rw [h1, h2]; exact ⟨y, r, _, _, rfl, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hb'), dite_eq_right_of_eq_false (eq_false hb')]
      exact Or.inl ⟨rfl, rfl⟩

open Classical in
/-- `repWalk` commutes with `Walk.append` whenever the junction vertex lies in `I.D.G0.verts`. -/
public theorem repWalk_append_of_mem_G0 (I : FlpszInstance) {s m t : ℕ}
    (p : I.G.graph.adj.Walk s m) (q : I.G.graph.adj.Walk m t) (hm : m ∈ I.D.G0.verts) :
    I.repWalk (p.append q) = (I.repWalk p).append (I.repWalk q) := by
  suffices ∀ (n : ℕ) {a : ℕ} (w : I.G.graph.adj.Walk a m), w.length = n →
      I.repWalk (w.append q) = (I.repWalk w).append (I.repWalk q) from this p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a w hlen
    cases w with
    | nil =>
      rw [SimpleGraph.Walk.nil_append, repWalk, SimpleGraph.Walk.nil_append]
    | @cons a b₀ _ hab rest =>
      rw [SimpleGraph.Walk.cons_append]
      conv_lhs => rw [repWalk]
      conv_rhs => rw [repWalk]
      have hpred : flapExitPred I a (rest.append q) = flapExitPred I a rest := by
        funext F
        unfold flapExitPred
        congr 1
        rcases flapExitSearch_append_of_mem_G0 I F rest q hm with ⟨h1, h2⟩ | ⟨y, r, p1, p2, h1, h2⟩
        · rw [h1, h2]; rfl
        · rw [h1, h2]; rfl
      rw [hpred]
      cases hfind : I.D.flaps.find? (flapExitPred I a rest) with
      | none =>
        dsimp only
        rw [ih rest.length (by simp at hlen; omega) rest rfl]; rfl
      | some F =>
        dsimp only
        by_cases hcond : F ∈ I.D.flaps ∧ a ∈ I.D.ports F ∧ b₀ ∈ I.D.interior F
        · rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]
          rcases flapExitSearch_append_of_mem_G0 I F rest q hm with ⟨h1, h2⟩ | ⟨y, r, p1, p2, h1, h2⟩
          · rw [h1, h2]
            dsimp only
            rw [ih rest.length (by simp at hlen; omega) rest rfl]; rfl
          · rw [h1, h2]
            dsimp only
            by_cases hne : a ≠ y
            · rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne),
                  ih r.length (by simp at hlen; have := p1.1; omega) r rfl]; rfl
            · rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne),
                  ih rest.length (by simp at hlen; omega) rest rfl]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false hcond), dite_eq_right_of_eq_false (eq_false hcond),
              ih rest.length (by simp at hlen; omega) rest rfl]; rfl

private theorem walk_mem_tail_dropLast_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) (hp : w.IsPath) (hx : x ∈ w.support.tail.dropLast) :
    x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  constructor
  · intro heq
    cases w with
    | nil => simp at hx
    | cons _ _ =>
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
      exact hnd.1 (heq ▸ List.dropLast_subset _ hx)
  · intro heq
    have hne_nil := w.support_ne_nil
    have hlast : w.support.getLast hne_nil = v := SimpleGraph.Walk.getLast_support w
    have hcat := List.dropLast_append_getLast hne_nil
    rw [← hcat, hlast, List.nodup_append] at hnd
    have hdl : x ∈ w.support.dropLast := by
      cases w with
      | nil => simp at hx
      | cons _ rest =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
        exact List.mem_cons_of_mem _ hx
    exact hnd.2.2 x hdl v (List.mem_singleton_self _) heq

/-- The representation `(H, φ̃, ψ̃)` of a witness `M : RootedTopoMinor H I.G` in `I.repGraph`
(`[FLPSZ, Definition 11.4]`, p. 51). -/
@[expose] public noncomputable def repWitness (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : RootedTopoMinor H I.repGraph where
  phi := M.phi
  phi_maps h hh := Finset.mem_union_left _ (M.phi_maps h hh)
  phi_inj := M.phi_inj
  phi_roots := M.phi_roots
  varphi u v hlt hadj := I.repWalk (M.varphi u v hlt hadj)
  varphi_isPath u v hlt hadj := (I.repWalk_props (M.varphi u v hlt hadj)).2.2.1 (M.varphi_isPath u v hlt hadj)
  intern_avoid_branch u v hlt hadj h hh hmem := by
    have hsub := (I.repWalk_props (M.varphi u v hlt hadj)).1
    have hp := (I.repWalk_props (M.varphi u v hlt hadj)).2.2.1 (M.varphi_isPath u v hlt hadj)
    have hsup : M.phi h ∈ (M.varphi u v hlt hadj).support :=
      hsub _ (List.mem_of_mem_tail (List.dropLast_subset _ hmem))
    have ⟨hne1, hne2⟩ := walk_mem_tail_dropLast_ne (I.repWalk (M.varphi u v hlt hadj)) hp hmem
    exact M.intern_avoid_branch u v hlt hadj h hh
      (mem_intern_of_mem_support _ (M.varphi_isPath u v hlt hadj) hsup hne1 hne2)
  intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 := by
    have hto_int : ∀ {u v : ℕ} (hlt : u < v) (ha : H.graph.adj.Adj u v),
        x ∈ (I.repWalk (M.varphi u v hlt ha)).support.tail.dropLast →
        x ∈ (M.varphi u v hlt ha).support.tail.dropLast := by
      intro u v hlt ha hxm
      have hp := (I.repWalk_props (M.varphi u v hlt ha)).2.2.1 (M.varphi_isPath u v hlt ha)
      have hsup := (I.repWalk_props (M.varphi u v hlt ha)).1 x
        (List.mem_of_mem_tail (List.dropLast_subset _ hxm))
      have ⟨hne1, hne2⟩ := walk_mem_tail_dropLast_ne (I.repWalk (M.varphi u v hlt ha)) hp hxm
      exact mem_intern_of_mem_support _ (M.varphi_isPath u v hlt ha) hsup hne1 hne2
    exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x (hto_int h1 ha1 hx1) (hto_int h2 ha2 hx2)

@[simp] public theorem repWitness_phi (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : (I.repWitness M).phi = M.phi := rfl

@[simp] public theorem repWitness_terminals (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) : (I.repWitness M).terminals = M.terminals := rfl

@[simp] public theorem repWitness_varphi (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) (u v : ℕ) (hlt : u < v) (hadj : H.graph.adj.Adj u v) :
    (I.repWitness M).varphi u v hlt hadj = I.repWalk (M.varphi u v hlt hadj) := rfl

/-- On `D.G0.verts` (and in particular on all workspace vertices), `repWitness M` uses the exact
same vertices as `M`. -/
public theorem repWitness_mem_G0_iff (I : FlpszInstance) {H : RootedGraph}
    (M : RootedTopoMinor H I.G) {v : ℕ} (hv : v ∈ I.D.G0.verts) :
    v ∈ (I.repWitness M).realization.verts ↔ v ∈ M.realization.verts := by
  classical
  simp only [RootedTopoMinor.realization, RootedTopoMinor.terminals, repWitness,
    Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (ht | ⟨p, hp, hvp⟩)
    · exact Or.inl ht
    · right; refine ⟨p, hp, ?_⟩
      split_ifs at hvp ⊢ with hcond
      · exact List.mem_toFinset.mpr ((I.repWalk_props (M.varphi p.1 p.2 hcond.1 hcond.2)).1 v
          (List.mem_toFinset.mp hvp))
      · exact hvp
  · rintro (ht | ⟨p, hp, hvp⟩)
    · exact Or.inl ht
    · right; refine ⟨p, hp, ?_⟩
      split_ifs at hvp ⊢ with hcond
      · exact List.mem_toFinset.mpr ((I.repWalk_props (M.varphi p.1 p.2 hcond.1 hcond.2)).2.1 v
          (List.mem_toFinset.mp hvp) hv)
      · exact hvp

/-- **Observation 11.1** (`[FLPSZ, Observation 11.1]`, `obs:allpresent`, p. 51):
In an `(ℓ, d)`-terminal-free witness `M`, let `U = W.frameBandVerts ℓ d` and `U' = I.extRegion U`.
Then in `M̃ = I.repWitness M`:
1. No vertex of `M̃.realization` lies in `D.interior F` for any flap `F` touching `U`.
2. No edge of `M̃.realization` joins `I.A` to `U'`.
3. Every edge of `M̃.realization` with at least one endpoint in `U` (or with both endpoints in `U'`
   and at least one endpoint outside `I.A'.verts`) is an edge of `I.D.plane` (`E(G̃)`). -/
public theorem observation_11_1 (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d : ℕ) {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d M) :
    let U := W.frameBandVerts ℓ d
    let U' := I.extRegion U
    let M' := I.repWitness M
    (∀ F ∈ I.D.flaps, (F.verts ∩ U).Nonempty →
      ∀ v ∈ M'.realization.verts, v ∉ I.D.interior F) ∧
    (∀ a ∈ I.A, ∀ x ∈ U', ¬ M'.realization.adj.Adj a x) ∧
    (∀ x y, M'.realization.adj.Adj x y → (x ∈ U' ∧ y ∈ U') →
      (x ∉ I.A'.verts ∨ y ∉ I.A'.verts) → I.D.plane.adj.Adj x y) ∧
    (∀ x y, M'.realization.adj.Adj x y → (x ∈ U ∨ y ∈ U) → I.D.plane.adj.Adj x y) := by
  classical
  intro U U' M'
  have hno_flap_int : ∀ F ∈ I.D.flaps, (F.verts ∩ U).Nonempty →
      ∀ v ∈ M'.realization.verts, v ∉ I.D.interior F := by
    intro F hF hne v hv hvI
    have hF_sub_U' : F.verts ⊆ U' := fun z hz =>
      (I.mem_extRegion_iff U z).mpr (Or.inr ⟨F, hF, hne, hz⟩)
    rcases Finset.mem_union.mp hv with hvT | hvB
    · exact htf.1 v hvT (hF_sub_U' (Finset.mem_sdiff.mp hvI).1)
    · rcases Finset.mem_biUnion.mp hvB with ⟨p, _, hvp⟩
      split_ifs at hvp with hp
      · have hs_not : M.phi p.1 ∉ I.D.interior F := fun h =>
          htf.1 (M.phi p.1) (Finset.mem_image.mpr ⟨p.1, (H.graph.adj_verts _ _ hp.2).1, rfl⟩)
            (hF_sub_U' (Finset.mem_sdiff.mp h).1)
        have ht_not : M.phi p.2 ∉ I.D.interior F := fun h =>
          htf.1 (M.phi p.2) (Finset.mem_image.mpr ⟨p.2, (H.graph.adj_verts _ _ hp.2).2, rfl⟩)
            (hF_sub_U' (Finset.mem_sdiff.mp h).1)
        have hnoA : ∀ a ∈ I.A, ∀ x ∈ F.verts, s(a, x) ∉ (M.varphi p.1 p.2 hp.1 hp.2).edges := by
          intro a ha x hx he
          exact htf.2 a ha x (hF_sub_U' hx) ⟨p, hp, he⟩
        exact (I.repWalk_props (M.varphi p.1 p.2 hp.1 hp.2)).2.2.2.2 F hF
          (M.varphi_isPath p.1 p.2 hp.1 hp.2) hs_not ht_not hnoA v (List.mem_toFinset.mp hvp) hvI
      · simp at hvp
  have hno_A_U' : ∀ a ∈ I.A, ∀ x ∈ U', ¬ M'.realization.adj.Adj a x := by
    intro a ha x hx ⟨p, hp, he⟩
    rcases (I.repWalk_props (M.varphi p.1 p.2 hp.1 hp.2)).2.2.2.1 a x he with ⟨heG, _⟩ | hpl
    · exact htf.2 a ha x hx ⟨p, hp, heG⟩
    · exact (I.plane_verts_sub_G (I.D.plane.toFinSimpleGraph.adj_verts a x hpl).1).2 ha
  -- Helper: any vertex of `M'.realization.verts ∩ U'` actually lies in `D.G0.verts`.
  have hU'_in_G0 : ∀ v ∈ M'.realization.verts, v ∈ U' → v ∈ I.D.G0.verts := by
    intro v hvM hvU'
    rcases (I.mem_extRegion_iff U v).mp hvU' with hvU | ⟨F, hF, hne, hvF⟩
    · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d hvU)
    · by_contra hnotG0
      exact hno_flap_int F hF hne v hvM (Finset.mem_sdiff.mpr ⟨hvF, hnotG0⟩)
  -- Helper: any edge of `M'.realization` with `x ∈ U` lies in `I.D.plane.adj`.
  have hedge_from_U : ∀ x y, M'.realization.adj.Adj x y → x ∈ U → I.D.plane.adj.Adj x y := by
    intro x y ⟨p, hp, he⟩ hxU
    have hxU' : x ∈ U' := (I.mem_extRegion_iff U x).mpr (Or.inl hxU)
    rcases (I.repWalk_props (M.varphi p.1 p.2 hp.1 hp.2)).2.2.2.1 x y he with ⟨heG, hadjG⟩ | hpl
    · have hxW : x ∈ W.verts := W.frameBandVerts_sub_verts ℓ d hxU
      have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub hxW
      have hxA : x ∉ I.A := (I.plane_verts_sub_G (W.verts_sub hxW)).2
      have hyA : y ∉ I.A := fun hy => htf.2 y hy x hxU' ⟨p, hp, by rwa [Sym2.eq_swap]⟩
      have hadjGA : (I.G.graph.deleteVerts I.A).adj.Adj x y :=
        FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadjG, hxA, hyA⟩
      have hxnotA' : x ∉ I.A'.verts := I.not_mem_A'_of_mem_workspace W hxW
      have hadjB' : I.B'.adj.Adj x y := by
        rcases (I.sep.2.2.2.1 x y).mp hadjGA with hA' | hB'
        · exact absurd (I.A'.adj_verts x y hA').1 hxnotA'
        · exact hB'
      have hadjBstar : I.Bstar.adj.Adj x y := I.B'_adj_le hadjB'
      rcases I.D.edges_cover x y hadjBstar with hG0 | ⟨F, hF, hFadj⟩
      · exact I.D.G0_adj_le_plane hG0
      · exfalso
        have hxF : x ∈ F.verts := (F.adj_verts x y hFadj).1
        have hFne : (F.verts ∩ U).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxF, hxU⟩⟩
        have hyM' : y ∈ M'.realization.verts := (M'.realization.adj_verts x y ⟨p, hp, he⟩).2
        rcases I.norm.2.1 F hF x y hFadj with hxI | hyI
        · exact (Finset.mem_sdiff.mp hxI).2 hxG0
        · exact hno_flap_int F hF hFne y hyM' hyI
    · exact hpl
  refine ⟨hno_flap_int, hno_A_U', ?_, ?_⟩
  · intro x y hxy ⟨hxU', hyU'⟩ hnotA'
    rcases hxy with ⟨p, hp, he⟩
    have hxM' : x ∈ M'.realization.verts := (M'.realization.adj_verts x y ⟨p, hp, he⟩).1
    have hyM' : y ∈ M'.realization.verts := (M'.realization.adj_verts x y ⟨p, hp, he⟩).2
    have hxG0 : x ∈ I.D.G0.verts := hU'_in_G0 x hxM' hxU'
    have hyG0 : y ∈ I.D.G0.verts := hU'_in_G0 y hyM' hyU'
    rcases (I.repWalk_props (M.varphi p.1 p.2 hp.1 hp.2)).2.2.2.1 x y he with ⟨heG, hadjG⟩ | hpl
    · have hxA : x ∉ I.A := (I.plane_verts_sub_G (I.D.G0_verts_eq ▸ hxG0)).2
      have hyA : y ∉ I.A := (I.plane_verts_sub_G (I.D.G0_verts_eq ▸ hyG0)).2
      have hadjGA : (I.G.graph.deleteVerts I.A).adj.Adj x y :=
        FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hadjG, hxA, hyA⟩
      have hadjB' : I.B'.adj.Adj x y := by
        rcases (I.sep.2.2.2.1 x y).mp hadjGA with hA' | hB'
        · rcases hnotA' with hxnot | hynot
          · exact absurd (I.A'.adj_verts x y hA').1 hxnot
          · exact absurd (I.A'.adj_verts x y hA').2 hynot
        · exact hB'
      have hadjBstar : I.Bstar.adj.Adj x y := I.B'_adj_le hadjB'
      rcases I.D.edges_cover x y hadjBstar with hG0 | ⟨F, hF, hFadj⟩
      · exact I.D.G0_adj_le_plane hG0
      · exfalso
        rcases I.norm.2.1 F hF x y hFadj with hxI | hyI
        · exact (Finset.mem_sdiff.mp hxI).2 hxG0
        · exact (Finset.mem_sdiff.mp hyI).2 hyG0
    · exact hpl
  · intro x y hxy hU
    rcases hU with hxU | hyU
    · exact hedge_from_U x y hxy hxU
    · exact (hedge_from_U y x hxy.symm hyU).symm

/-! ## Part 3: Vacant Frames (Definition 11.6) and Observation 11.2 -/

/-- A single witness `M` is `(ℓ, d, α)`-vacant (`[FLPSZ, Definition 11.6]`, p. 52). -/
@[expose] public def IsWitnessVacant (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d α : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) : Prop :=
  ∀ v ∈ (I.repWitness M).realization.verts,
    ∀ i j : Fin (2 * q), (∃ t, ℓ - d ≤ t ∧ t ≤ ℓ + d ∧ Workspace.inFrame q t i j) →
      v ∈ W.cell i j → Workspace.vacantRow q ℓ d α i

/-- A solution `S : FolioSolution I` is `(ℓ, d, α)`-vacant (`[FLPSZ, Definition 11.6]`, p. 52). -/
@[expose] public def IsVacant (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d α : ℕ) (S : FolioSolution I) : Prop :=
  ∀ H (hH : InDeltaFolio I.δ_star I.G H), I.IsWitnessVacant W ℓ d α (S H hH)

end FlpszInstance

/-! ## Part 4: Walk slicing, Annulus Segments, Observation 11.3, Crossings (Definitions 11.7–11.9) -/

/-- Drop the first `a` steps of a walk `w` (`a ≤ w.length`). -/
public def walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (a : ℕ), a ≤ w.length → Σ u : V, G.Walk u t
  | s, _, w, 0, _ => ⟨s, w⟩
  | _, _, .nil, _ + 1, ha => by simp at ha
  | _, _, .cons _ rest, a + 1, ha => walkDrop rest a (by simp at ha; omega)

/-- Take the first `k` steps of a walk `w` (`k ≤ w.length`). -/
public def walkTake {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (k : ℕ), k ≤ w.length → Σ v : V, G.Walk s v
  | s, _, _, 0, _ => ⟨s, .nil⟩
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons hab rest, k + 1, hk =>
    let ⟨v, p⟩ := walkTake rest k (by simp at hk; omega)
    ⟨v, .cons hab p⟩

public theorem walkDrop_support {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (a : ℕ) (ha : a ≤ w.length),
      (walkDrop w a ha).2.support = w.support.drop a
  | _, _, w, 0, _ => by cases w <;> rfl
  | _, _, .nil, _ + 1, ha => by simp at ha
  | _, _, .cons _ rest, a + 1, ha => by
    simp only [walkDrop, SimpleGraph.Walk.support_cons, List.drop_succ_cons]
    exact walkDrop_support rest a (by simp at ha; omega)

public theorem walkDrop_length {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (a : ℕ) (ha : a ≤ w.length),
      (walkDrop w a ha).2.length = w.length - a
  | _, _, w, 0, _ => by cases w <;> rfl
  | _, _, .nil, _ + 1, ha => by simp at ha
  | _, _, .cons _ rest, a + 1, ha => by
    simp only [walkDrop, SimpleGraph.Walk.length_cons]
    rw [walkDrop_length rest a (by simp at ha; omega)]; omega

public theorem walkDrop_edges_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (a : ℕ) (ha : a ≤ w.length) (e : Sym2 V),
      e ∈ (walkDrop w a ha).2.edges → e ∈ w.edges
  | _, _, w, 0, _, _, h => by cases w <;> exact h
  | _, _, .nil, _ + 1, ha, _, _ => by simp at ha
  | _, _, .cons _ rest, a + 1, ha, e, he => by
    rw [SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_of_mem _ (walkDrop_edges_subset rest a (by simp at ha; omega) e he)

public theorem walkTake_support {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (k : ℕ) (hk : k ≤ w.length),
      (walkTake w k hk).2.support = w.support.take (k + 1)
  | s, _, w, 0, _ => by
    cases w <;> simp [walkTake]
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons hab rest, k + 1, hk => by
    simp only [walkTake, SimpleGraph.Walk.support_cons, List.take_succ_cons]
    exact congrArg _ (walkTake_support rest k (by simp at hk; omega))

public theorem walkTake_edges_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {s t : V} (w : G.Walk s t) (k : ℕ) (hk : k ≤ w.length) (e : Sym2 V),
      e ∈ (walkTake w k hk).2.edges → e ∈ w.edges
  | _, _, w, 0, _, _, h => by cases w <;> simp [walkTake] at h
  | _, _, .nil, _ + 1, hk, _, _ => by simp at hk
  | _, _, .cons hab rest, k + 1, hk, e, he => by
    simp only [walkTake, SimpleGraph.Walk.edges_cons, List.mem_cons] at he ⊢
    exact he.imp id (walkTake_edges_subset rest k (by simp at hk; omega) e)

/-- Extract the subwalk of `w` from vertex index `a` to vertex index `b` (`a ≤ b ≤ w.length`). -/
public def walkSlice {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    Σ u v : V, G.Walk u v :=
  let d := walkDrop w a (le_trans hab hb)
  let tk := walkTake d.2 (b - a) (by rw [walkDrop_length]; omega)
  ⟨d.1, tk.1, tk.2⟩

private theorem walk_support_getElem_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    w.support[0]'(List.length_pos_iff_ne_nil.mpr w.support_ne_nil) = u := by
  cases w <;> rfl

public theorem walkSlice_support {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (walkSlice w a b hab hb).2.2.support = (w.support.drop a).take (b - a + 1) := by
  dsimp only [walkSlice]
  rw [walkTake_support, walkDrop_support]

public theorem walkSlice_fst {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (walkSlice w a b hab hb).1 = w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  have hsup := walkSlice_support w a b hab hb
  have hhead : ((walkSlice w a b hab hb).2.2.support)[0]'(
      List.length_pos_iff_ne_nil.mpr (walkSlice w a b hab hb).2.2.support_ne_nil) =
      (walkSlice w a b hab hb).1 := walk_support_getElem_zero _
  rw [← hhead]
  have h0 : 0 < ((w.support.drop a).take (b - a + 1)).length := by
    simp [SimpleGraph.Walk.length_support]; omega
  trans ((w.support.drop a).take (b - a + 1))[0]'h0
  · congr 1
  · simp [List.getElem_take, List.getElem_drop]

public theorem walkSlice_snd {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (walkSlice w a b hab hb).2.1 = w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  have hsup := walkSlice_support w a b hab hb
  have hne := (walkSlice w a b hab hb).2.2.support_ne_nil
  have hlen : (walkSlice w a b hab hb).2.2.support.length = b - a + 1 := by
    rw [hsup, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
  have hlast : (walkSlice w a b hab hb).2.2.support[b - a]'(by omega) = (walkSlice w a b hab hb).2.1 := by
    have := SimpleGraph.Walk.getLast_support (walkSlice w a b hab hb).2.2
    rw [List.getLast_eq_getElem] at this
    simpa only [hlen, Nat.add_sub_cancel] using this
  rw [← hlast]
  have hlt : b - a < ((w.support.drop a).take (b - a + 1)).length := by
    simp [SimpleGraph.Walk.length_support]; omega
  trans ((w.support.drop a).take (b - a + 1))[b - a]'hlt
  · congr 1
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

public theorem walkSlice_edges_subset {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (e : Sym2 V)
    (he : e ∈ (walkSlice w a b hab hb).2.2.edges) : e ∈ w.edges :=
  walkDrop_edges_subset w a (le_trans hab hb) e (walkTake_edges_subset _ (b - a) _ e he)

public theorem walkSlice_isPath {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (hp : w.IsPath) :
    (walkSlice w a b hab hb).2.2.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkSlice_support]
  exact (hp.support_nodup.sublist (List.drop_sublist a _)).sublist (List.take_sublist _ _)

public theorem mem_walkSlice_support_iff {V : Type*} {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (x : V) :
    x ∈ (walkSlice w a b hab hb).2.2.support ↔
      ∃ (k : ℕ) (hk : k ≤ w.length), a ≤ k ∧ k ≤ b ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
  rw [walkSlice_support, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi1 : i < b - a + 1 := by
      rw [List.length_take, List.length_drop, SimpleGraph.Walk.length_support] at hi; omega
    refine ⟨a + i, by omega, by omega, by omega, ?_⟩
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨k, hk, hak, hkb, rfl⟩
    refine ⟨k - a, ?_, ?_⟩
    · rw [List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega

namespace FlpszInstance

@[expose] public section

/-- A segment triple `(e, a, b)` along edge `e ∈ H.graph.edgePairs` of a representation witness
`M' : RootedTopoMinor H I.repGraph` is an `(ℓ, d)`-`side` annulus segment
(`[FLPSZ, Definition 11.7]`, p. 53) when `a < b ≤ length (M'.varphi e)`, all vertices lie in
`I.D.plane.verts`, both endpoints lie in `Frame[ℓ - d] ∪ Frame[ℓ + d]` with at least one on the
chosen side (`Frame[ℓ + d]` for `exterior`, `Frame[ℓ - d]` for `interior`), and every internal
vertex `a < k < b` lies in `W.strictBandVerts ℓ d`. -/
def IsAnnulusSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d : ℕ) (side : Workspace.SegmentSide)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    ∃ (hab : a < b) (hb : b ≤ w.length),
      (∀ k (hk : k ≤ w.length), a ≤ k → k ≤ b →
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.plane.verts) ∧
      (w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d) ∪ W.frameVerts (ℓ + d)) ∧
      (w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d) ∪ W.frameVerts (ℓ + d)) ∧
      (match side with
       | .exterior =>
         w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d) ∨
         w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d)
       | .interior =>
         w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d) ∨
         w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d)) ∧
      (∀ k (hk : k ≤ w.length), a < k → k < b →
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d)

/-- An annulus segment `(e, a, b)` lies in quadrant `y` (`[FLPSZ, Definition 11.7]`, p. 53). -/
def InQuadSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (y : Workspace.Quadrant) {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    b ≤ w.length ∧
    ∀ k (hk : k ≤ w.length), a ≤ k → k ≤ b →
      ∃ i j : Fin (2 * q), Workspace.inQuadrant q y i j ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j

/-- An `(ℓ, d₁, d₂)`-`side` `y` crossing (`[FLPSZ, Definition 11.8]`, p. 54): an `(ℓ, d₁)`-`side`
segment in quadrant `y` containing at least one vertex of `Frame[ℓ + d₂]` (for `exterior`) or
`Frame[ℓ - d₂]` (for `interior`). -/
def IsCrossingSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  I.IsAnnulusSeg W ℓ d₁ side M' e a b ∧
  I.InQuadSeg W y M' e a b ∧
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    ∃ (k : ℕ) (hk : k ≤ w.length), a ≤ k ∧ k ≤ b ∧
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        match side with
        | .exterior => W.frameVerts (ℓ + d₂)
        | .interior => W.frameVerts (ℓ - d₂)

open Classical in
/-- The finite set of all `(ℓ, d₁, d₂)`-`side` `y` crossing segment triples `(e, a, b)` of a
representation witness `M'`. -/
noncomputable def crossingSegs (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) :
    Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  H.graph.edgePairs.biUnion fun e =>
    if hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2 then
      let L := (M'.varphi e.1 e.2 hp.1 hp.2).length
      ((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
        fun ab => I.IsCrossingSeg W ℓ d₁ d₂ side y M' e ab.1 ab.2).image fun ab => (e, ab)
    else ∅

/-- A witness `M` has `(ℓ, d₁, d₂, β)`-few crossings (`[FLPSZ, Definition 11.9]`, p. 54). -/
def WitnessHasFewCrossings (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ β : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) : Prop :=
  ∀ (side : Workspace.SegmentSide) (y : Workspace.Quadrant),
    (I.crossingSegs W ℓ d₁ d₂ side y (I.repWitness M)).card ≤ β

/-- A solution `S : FolioSolution I` has `(ℓ, d₁, d₂, β)`-few crossings
(`[FLPSZ, Definition 11.9]`, p. 54). -/
def HasFewCrossings (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ β : ℕ) (S : FolioSolution I) : Prop :=
  ∀ H (hH : InDeltaFolio I.δ_star I.G H), I.WitnessHasFewCrossings W ℓ d₁ d₂ β (S H hH)

end

public theorem mem_crossingSegs_iff (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) (e : ℕ × ℕ) (a b : ℕ) :
    (e, (a, b)) ∈ I.crossingSegs W ℓ d₁ d₂ side y M' ↔
      I.IsCrossingSeg W ℓ d₁ d₂ side y M' e a b := by
  classical
  simp only [crossingSegs, Finset.mem_biUnion]
  constructor
  · rintro ⟨e', _, hmem⟩
    split_ifs at hmem with hp
    · rcases Finset.mem_image.mp hmem with ⟨⟨a', b'⟩, hf, heq⟩
      have he : e' = e := (Prod.mk.inj heq).1
      have hab : (a', b') = (a, b) := (Prod.mk.inj heq).2
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      subst he
      exact (Finset.mem_filter.mp hf).2
    · simp at hmem
  · intro hcross
    obtain ⟨hp, hab, hb, _⟩ := hcross.1
    have he_mem : e ∈ H.graph.edgePairs := by
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
    refine ⟨e, he_mem, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hcross⟩, rfl⟩

/-- **Observation 11.3** (`[FLPSZ, Observation 11.3]`, `obs:ulrb`, p. 54):
In an `(ℓ, d)`-terminal-free and `(ℓ, d, α)`-vacant witness `M` (with `ℓ + d < q`, `d + α < ℓ`),
every `(ℓ, d)`-segment `(e, a, b)` of `M' = I.repWitness M` lies in one of the four quadrants
`upLeft`, `upRight`, `downLeft`, or `downRight`. -/
public theorem observation_11_3 (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d α : ℕ) (hℓd : ℓ + d < q) (hdα : d + α < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d M) (hvac : I.IsWitnessVacant W ℓ d α M)
    (side : Workspace.SegmentSide) (e : ℕ × ℕ) (a b : ℕ)
    (hseg : I.IsAnnulusSeg W ℓ d side (I.repWitness M) e a b) :
    ∃ y : Workspace.Quadrant, I.InQuadSeg W y (I.repWitness M) e a b := by
  let M' := I.repWitness M
  obtain ⟨hp, hab, hb, _, ha_end, hb_end, _, hintern⟩ := hseg
  set w := M'.varphi e.1 e.2 hp.1 hp.2
  have hobs11 := I.observation_11_1 W ℓ d htf
  -- Every vertex `w.support[k]` (`a ≤ k ≤ b`) lies in `W.frameBandVerts ℓ d` and satisfies
  -- `vacantRow` AND (`j ≤ q - 2 ∨ j ≥ q + 1`) AND (`i ≤ q - 2 ∨ i ≥ q + 1`)!
  have hvert_info : ∀ (k : ℕ) (hk : k ≤ w.length), a ≤ k → k ≤ b →
      ∃ i j : Fin (2 * q),
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j ∧
        ((i.1 + 1 < q) ∨ (q < i.1)) ∧ ((j.1 + 1 < q) ∨ (q < j.1)) := by
    intro k hk hak hkb
    let v := w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)
    have hvBand : v ∈ W.frameBandVerts ℓ d := by
      by_cases hka : k = a
      · subst hka
        rcases Finset.mem_union.mp ha_end with h1 | h2
        · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ - d, le_rfl, by omega, h1⟩
        · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ + d, by omega, le_rfl, h2⟩
      · by_cases hkb' : k = b
        · subst hkb'
          rcases Finset.mem_union.mp hb_end with h1 | h2
          · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ - d, le_rfl, by omega, h1⟩
          · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ + d, by omega, le_rfl, h2⟩
        · rcases (W.mem_strictBandVerts_iff ℓ d v).mp (hintern k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
          exact (W.mem_frameBandVerts_iff ℓ d v).mpr ⟨t, by omega, by omega, hvt⟩
    rcases (W.mem_frameBandVerts_iff ℓ d v).mp hvBand with ⟨t, ht1, ht2, hvt⟩
    rcases (W.mem_frameVerts_iff t v).mp hvt with ⟨i, j, hfr, hvij⟩
    have hvM' : v ∈ M'.realization.verts := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
        exact List.getElem_mem _
    have hvr := hvac v hvM' i j ⟨t, ht1, ht2, hfr⟩ hvij
    dsimp only [Workspace.vacantRow] at hvr
    have hi_gap : i.1 + 1 < q ∨ q < i.1 := by omega
    have hj_gap : j.1 + 1 < q ∨ q < j.1 := by
      rcases hfr with ⟨_, c1 | c2 | c3 | c4⟩ <;> omega
    exact ⟨i, j, hvij, hi_gap, hj_gap⟩
  -- Every step `k → k + 1` (`a ≤ k < b`) is an edge of `I.D.plane`, so by `observation_10_1`
  -- `i` cannot cross the 2-row gap `{q - 1, q}` and `j` cannot cross the 2-col gap `{q - 1, q}`!
  have hstep_plane : ∀ (k : ℕ) (hka : a ≤ k) (hk : k < b),
      I.D.plane.adj.Adj
        (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hka hk
    have hadj_rep : M'.realization.adj.Adj
        (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      refine ⟨e, hp, ?_⟩
      have hmem_e : ∀ {s' t' : ℕ} (p' : I.repGraph.graph.adj.Walk s' t') (m : ℕ) (hm : m < p'.length),
          s(p'.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
            p'.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ p'.edges := by
        intro s' t' p'
        induction p' with
        | nil => intro m hm; simp at hm
        | @cons u₁ u₂ u₃ hu₁₂ rest ih =>
          intro m hm
          cases m with
          | zero =>
            cases rest <;> simp [SimpleGraph.Walk.edges_cons]
          | succ m' =>
            rw [SimpleGraph.Walk.edges_cons]
            exact List.mem_cons_of_mem _ (ih m' (by simp at hm; omega))
      exact hmem_e w k (by omega)
    have hvk_band : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d := by
      by_cases hka' : k = a
      · subst hka'
        rcases Finset.mem_union.mp ha_end with h1 | h2
        · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ - d, le_rfl, by omega, h1⟩
        · exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨ℓ + d, by omega, le_rfl, h2⟩
      · rcases (W.mem_strictBandVerts_iff ℓ d _).mp (hintern k (by omega) (by omega) hk) with ⟨t, ht1, ht2, hvt⟩
        exact (W.mem_frameBandVerts_iff ℓ d _).mpr ⟨t, by omega, by omega, hvt⟩
    exact hobs11.2.2.2 _ _ hadj_rep (Or.inl hvk_band)
  -- Determine the quadrant from the first vertex `w.support[a]` and induct on `k - a`!
  obtain ⟨i₀, j₀, hv₀, hi₀_gap, hj₀_gap⟩ := hvert_info a (by omega) le_rfl (by omega)
  let y : Workspace.Quadrant :=
    if i₀.1 < q then
      if j₀.1 < q then .upLeft else .upRight
    else
      if j₀.1 < q then .downLeft else .downRight
  have hsame_quad : ∀ (m : ℕ) (hm : a + m ≤ b),
      ∃ i j : Fin (2 * q), Workspace.inQuadrant q y i j ∧
        w.support[a + m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨i₀, j₀, ?_, hv₀⟩
      dsimp only [y, Workspace.inQuadrant]
      split_ifs <;> omega
    | succ m ih =>
      intro hm
      obtain ⟨i₁, j₁, hq₁, hv₁⟩ := ih (by omega)
      obtain ⟨i₁', j₁', hv₁', hi₁_gap, hj₁_gap⟩ := hvert_info (a + m) (by omega) (by omega) (by omega)
      have heq1 : (i₁', j₁') = (i₁, j₁) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj i₁' j₁' i₁ j₁ hne) hv₁' hv₁
      rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
      obtain ⟨i₂, j₂, hv₂, hi₂_gap, hj₂_gap⟩ := hvert_info (a + m + 1) (by omega) (by omega) hm
      have hadj := hstep_plane (a + m) (by omega) (by omega)
      have hobs := W.observation_10_1 i₁' j₁' hv₁ hadj
      rcases hobs with ⟨i', j', hv', hdi, hdj⟩ | ⟨_, hnotW⟩
      · have heq : (i', j') = (i₂, j₂) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj i' j' i₂ j₂ hne) hv' hv₂
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hsame_i : i'.1 < q ↔ i₁'.1 < q := by
          rcases Int.natAbs_eq ((i₁'.1 : ℤ) - i'.1) with hi_e | hi_e <;> omega
        have hsame_j : j'.1 < q ↔ j₁'.1 < q := by
          rcases Int.natAbs_eq ((j₁'.1 : ℤ) - j'.1) with hj_e | hj_e <;> omega
        refine ⟨i', j', ?_, hv'⟩
        dsimp only [y, Workspace.inQuadrant] at hq₁ ⊢
        split_ifs at hq₁ ⊢ <;> omega
      · exact absurd (W.cell_sub_verts i₂ j₂ hv₂) hnotW
  refine ⟨y, hp, hb, fun k hk hak hkb => ?_⟩
  have hkm : a + (k - a) = k := by omega
  obtain ⟨i, j, hqij, hvij⟩ := hsame_quad (k - a) (by omega)
  exact ⟨i, j, hqij, by simpa only [hkm] using hvij⟩

/-- Distinct crossing segments of a representation witness `M'` have pairwise disjoint internal
vertex sets (vertices at indices `a < k < b`). -/
public theorem crossingSegs_intern_disjoint (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    {e₁ e₂ : ℕ × ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : (e₁, (a₁, b₁)) ∈ I.crossingSegs W ℓ d₁ d₂ side y M')
    (h2 : (e₂, (a₂, b₂)) ∈ I.crossingSegs W ℓ d₁ d₂ side y M')
    (hne : (e₁, (a₁, b₁)) ≠ (e₂, (a₂, b₂)))
    (hp1 : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2)
    (hp2 : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2)
    (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ (M'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length)
    (hk₂ : k₂ ≤ (M'.varphi e₂.1 e₂.2 hp2.1 hp2.2).length)
    (ha₁ : a₁ < k₁) (hb₁ : k₁ < b₁) (ha₂ : a₂ < k₂) (hb₂ : k₂ < b₂) :
    (M'.varphi e₁.1 e₁.2 hp1.1 hp1.2).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
    (M'.varphi e₂.1 e₂.2 hp2.1 hp2.2).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  have hc1 := (I.mem_crossingSegs_iff W ℓ d₁ d₂ side y M' e₁ a₁ b₁).mp h1
  have hc2 := (I.mem_crossingSegs_iff W ℓ d₁ d₂ side y M' e₂ a₂ b₂).mp h2
  obtain ⟨_, _, hbl1, _, ha1_end, hb1_end, _, hint1⟩ := hc1.1
  obtain ⟨_, _, hbl2, _, ha2_end, hb2_end, _, hint2⟩ := hc2.1
  intro heq
  by_cases he : e₁ = e₂
  · subst he
    let w := M'.varphi e₁.1 e₁.2 hp1.1 hp1.2
    have hnd := (M'.varphi_isPath e₁.1 e₁.2 hp1.1 hp1.2).support_nodup
    have hk_eq : k₁ = k₂ := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      exact Fin.mk.inj (hinj (a₁ := ⟨k₁, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k₂, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
    subst hk_eq
    -- Since `a₁ < k₁ < b₁` and `a₂ < k₁ < b₂`, neither endpoint `a₁, b₁` can lie strictly inside `(a₂, b₂)`
    -- (because endpoints lie in `Frame[ℓ - d₁] ∪ Frame[ℓ + d₁]`, which is disjoint from `strictBandVerts ℓ d₁`!).
    have hdisj_band : Disjoint (W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁)) (W.strictBandVerts ℓ d₁) := by
      rw [Finset.disjoint_left]
      intro v hvE hvS
      rcases (W.mem_strictBandVerts_iff ℓ d₁ v).mp hvS with ⟨t, ht1, ht2, hvt⟩
      rcases Finset.mem_union.mp hvE with hlo | hhi
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ t)) hlo hvt
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ t)) hhi hvt
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heqa | hgt
      · exact absurd (hint1 a₂ (by omega) hlt (by omega)) (Finset.disjoint_left.mp hdisj_band ha2_end)
      · exact heqa
      · exact absurd (hint2 a₁ (by omega) hgt (by omega)) (Finset.disjoint_left.mp hdisj_band ha1_end)
    have hb_eq : b₁ = b₂ := by
      rcases lt_trichotomy b₁ b₂ with hlt | heqb | hgt
      · exact absurd (hint2 b₁ (by omega) (by omega) hlt) (Finset.disjoint_left.mp hdisj_band hb1_end)
      · exact heqb
      · exact absurd (hint1 b₂ (by omega) (by omega) hgt) (Finset.disjoint_left.mp hdisj_band hb2_end)
    exact hne (by subst ha_eq; subst hb_eq; rfl)
  · -- Distinct edges `e₁ ≠ e₂`: `k₁` is strictly internal (`0 < k₁ < length`), and `k₂` is strictly internal!
    have hmem_int : ∀ {u v : ℕ} (hp : u < v ∧ H.graph.adj.Adj u v) (k : ℕ)
        (hk0 : 0 < k) (hkL : k < (M'.varphi u v hp.1 hp.2).length),
        (M'.varphi u v hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
          (M'.varphi u v hp.1 hp.2).support.tail.dropLast := by
      intro u v hp k hk0 hkL
      set w := M'.varphi u v hp.1 hp.2
      have hsup : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ w.support :=
        List.getElem_mem _
      have hnd : w.support.Nodup := (M'.varphi_isPath u v hp.1 hp.2).support_nodup
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hne_s : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ M'.phi u := by
        intro h
        have h0 : w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = M'.phi u :=
          walk_support_getElem_zero w
        have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0.symm))
        omega
      have hne_t : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ M'.phi v := by
        intro h
        have hL : w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = M'.phi v := by
          have := SimpleGraph.Walk.getLast_support w
          rw [List.getLast_eq_getElem] at this
          simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using this
        have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨w.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans hL.symm))
        omega
      exact mem_intern_of_mem_support w (M'.varphi_isPath u v hp.1 hp.2) hsup hne_s hne_t
    have hi1 := hmem_int hp1 k₁ (by omega) (by omega)
    have hi2 := hmem_int hp2 k₂ (by omega) (by omega)
    exact M'.intern_disjoint e₁.1 e₁.2 hp1.1 hp1.2 e₂.1 e₂.2 hp2.1 hp2.2 he _ hi1 (heq ▸ hi2)

end FlpszInstance

end MinorDecomp
