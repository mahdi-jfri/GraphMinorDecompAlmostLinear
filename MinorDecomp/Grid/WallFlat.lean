module

public import MinorDecomp.Grid.Wall
public import MinorDecomp.Society.Disk
public import MinorDecomp.Planar.Linkage
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Wall corners, bricks, proper and dividing subwalls, compasses, and flatness

This file builds the wall-flatness infrastructure on top of `MinorDecomp/Grid/Wall.lean`,
following Section 4 ("Walls") and Section 13 ("The supplied-wall theorem") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), together with Kawarabayashi–Kobayashi–Reed (`[KKR, §3]`) and Robertson–Seymour
(`[GM13, §7, §9]`):

* **Corners, perimeter, and bricks** (`elemWallCorner`, `elemWallBrickCoords`,
  `elemWallBrickVerts`, `Wall.corner`, `Wall.cornerList`, `Wall.perimeterVerts`,
  `Wall.insideVerts`, `Wall.brickVerts`, `Wall.OnSameBrick`): the four perimeter corners in cyclic
  order (top-left, top-right, bottom-right, bottom-left), the canonical perimeter and strict
  interior of a wall, and its `6`-cycle bricks.
* **Proper subwalls** (`Wall.IsProperSubwall`): a subwall retaining consecutive input rows and
  bricks (a parity-preserving coordinate shift `(r₀, j₀)` with `r₀ % 2 = j₀ % 2`), with
  transitivity, vertex/edge inclusion, interior inclusion, and brick preservation.
* **Compasses, dividing subwalls, and flatness** (`OffPerAdj`, `Wall.compassVerts`,
  `Wall.compassGraph`, `Wall.compassSociety`, `Wall.IsDividing`,
  `Wall.IsFlat`, `Wall.HasCrossInCompass`): the compass of a wall `W` is the induced subgraph on
  `V(per(W))` together with all components of `G - V(per(W))` meeting `V(W) \ V(per(W))`. Its
  society has the four corners of `W` in cyclic order as boundary, and `W` is *flat* when this
  compass society admits a vortex-free disk rendition.
* **Key properties**:
  - `Wall.compassSociety_isValid`: validity of the compass society;
  - `Wall.isFlat_iff_no_cross`: equivalence between `Wall.IsFlat` and absence of a cross over the
    four corners in the compass (via `lemma_8_3_iff` and `hasProperCross_iff_hasCross`);
  - `Wall.isDividing_iff_no_escape_path`: equivalence with the `[GM13, §9]` dividing-subwall
    condition (no `W`-path from `W'.insideVerts` to `W.verts \ W'.verts`);
  - `Wall.pairwise_disjoint_compassVerts`: disjoint dividing proper subwalls have disjoint
    compasses;
  - `Wall.toDeleteVerts`: transporting a wall disjoint from `Z` into `deleteVertsGraph G Z`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Elementary wall corners and bricks -/

/-- The four corners of the elementary `h × r`-wall (`2 ≤ h, 2 ≤ r`) in cyclic clockwise order
around the perimeter: top-left `(0, 0)`, top-right `(0, 2r - 2)`, bottom-right
`(h - 1, 2r - 2)` or `(h - 1, 2r - 1)`, and bottom-left `(h - 1, 0)` or `(h - 1, 1)`. -/
def elemWallCorner (h r : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => gridVertex (2 * r) 0 0
  | ⟨1, _⟩ => gridVertex (2 * r) 0 (2 * r - 2)
  | ⟨2, _⟩ => gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 2 * r - 2 else 2 * r - 1)
  | ⟨3, _⟩ => gridVertex (2 * r) (h - 1) (if h % 2 = 0 then 0 else 1)

/-- The six grid coordinates of brick `(a, b)` (`a + 1 < h`, `b + 1 < r`) in cyclic clockwise order
around the brick's 6-cycle. -/
def elemWallBrickCoords (a b : ℕ) : List (ℕ × ℕ) :=
  let s := a % 2
  [(a, 2 * b + s), (a, 2 * b + s + 1), (a, 2 * b + s + 2),
   (a + 1, 2 * b + s + 2), (a + 1, 2 * b + s + 1), (a + 1, 2 * b + s)]

/-- The six vertex indices (in `grid h (2 * r)` numbering) of brick `(a, b)`. -/
def elemWallBrickVerts (r a b : ℕ) : Finset ℕ :=
  ((elemWallBrickCoords a b).map fun p => gridVertex (2 * r) p.1 p.2).toFinset

/-! ## Wall corners, perimeter, bricks, and proper subwalls -/

namespace Wall

/-- The `k`-th corner (`k : Fin 4`) of a wall `W` in cyclic order around its perimeter. -/
def corner {G : Graph} {h r : ℕ} (W : Wall G h r) (k : Fin 4) : ℕ :=
  W.subdiv.vertMap (elemWallCorner h r k)

/-- The four corners of `W` in cyclic order around its perimeter. -/
def cornerList {G : Graph} {h r : ℕ} (W : Wall G h r) : List ℕ :=
  [W.corner 0, W.corner 1, W.corner 2, W.corner 3]

/-- The canonical vertex set of the perimeter cycle `per(W)`: images of `elemWallOuterBoundary h r`
together with all vertices on the subdivision paths of perimeter edges. -/
def perimeterVerts {G : Graph} {h r : ℕ} (W : Wall G h r) : Set ℕ :=
  {x | (∃ u ∈ elemWallOuterBoundary h r, x = W.subdiv.vertMap u) ∨
    ∃ u ∈ elemWallOuterBoundary h r, ∃ v ∈ elemWallOuterBoundary h r,
      (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts}

/-- The vertices of `W` strictly inside its perimeter (`V(W) \ V(per(W))`). -/
def insideVerts {G : Graph} {h r : ℕ} (W : Wall G h r) : Set ℕ :=
  W.verts \ W.perimeterVerts

/-- The vertex set of brick `(a, b)` in the wall `W`: images of the six brick branch vertices
together with all vertices on the six subdivision paths bounding the brick. -/
def brickVerts {G : Graph} {h r : ℕ} (W : Wall G h r) (a b : ℕ) : Set ℕ :=
  {x | (∃ u ∈ elemWallBrickVerts r a b, x = W.subdiv.vertMap u) ∨
    ∃ u ∈ elemWallBrickVerts r a b, ∃ v ∈ elemWallBrickVerts r a b,
      (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts}

/-- Two vertices `u, v` lie on a common brick of `W`. -/
def OnSameBrick {G : Graph} {h r : ℕ} (W : Wall G h r) (u v : ℕ) : Prop :=
  ∃ a b, a + 1 < h ∧ b + 1 < r ∧ u ∈ W.brickVerts a b ∧ v ∈ W.brickVerts a b

/-- `W'` is a *proper subwall* of `W` (Section 13: "Properness retains consecutive input
rows and bricks"): `W'` is realized by the restriction of `W`'s subdivision to a shifted grid
rectangle `(r₀ + i, j₀ + j)` with matching parity `r₀ % 2 = j₀ % 2`. -/
def IsProperSubwall {G : Graph} {h' r' h r : ℕ} (W' : Wall G h' r') (W : Wall G h r) : Prop :=
  ∃ r₀ j₀ : ℕ, r₀ % 2 = j₀ % 2 ∧ r₀ + h' ≤ h ∧ j₀ + 2 * r' ≤ 2 * r ∧
    (∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false ∧
      W'.subdiv.vertMap (gridVertex (2 * r') i j) =
        W.subdiv.vertMap (gridVertex (2 * r) (r₀ + i) (j₀ + j))) ∧
    (∀ i₁ j₁ i₂ j₂, isElemWallEdge h' r' i₁ j₁ i₂ j₂ →
      W'.subdiv.edgePath s(gridVertex (2 * r') i₁ j₁, gridVertex (2 * r') i₂ j₂) =
        W.subdiv.edgePath s(gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁),
          gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)))

/-! ## Compass, dividing subwalls, and flatness -/

/-- Adjacency in `G - V(per(W))` between valid vertices of `G` outside `W.perimeterVerts`. -/
def OffPerAdj (G : Graph) {h r : ℕ} (W : Wall G h r) (u v : ℕ) : Prop :=
  u < G.n ∧ v < G.n ∧ u ∉ W.perimeterVerts ∧ v ∉ W.perimeterVerts ∧ G.adj.Adj u v

/-- The vertex set of the compass of `W` in `G` (Section 13; `[GM13, §9]`):
`V(per(W))` together with all vertices reachable from `W.insideVerts` in `G - V(per(W))`. -/
def compassVerts {G : Graph} {h r : ℕ} (W : Wall G h r) : Set ℕ :=
  W.perimeterVerts ∪
    {v | v < G.n ∧ v ∉ W.perimeterVerts ∧
      ∃ u ∈ W.insideVerts, Relation.ReflTransGen (OffPerAdj G W) u v}

/-- The compass of `W` in `G` as a `Graph` (preserving vertex numbering `0 .. G.n - 1` and
retaining all original edge copies of `G` with both endpoints in `W.compassVerts`). -/
noncomputable def compassGraph {G : Graph} {h r : ℕ} (W : Wall G h r) : Graph :=
  letI := Classical.decPred (fun v : ℕ => v ∈ W.compassVerts)
  { n := G.n
    edges := (List.finRange G.m).filterMap fun j =>
      if decide ((G.edge j).1 ∈ W.compassVerts ∧ (G.edge j).2 ∈ W.compassVerts) then
        some (G.edge j)
      else none }

/-- The compass society `(compass(W), Ω_W)` of a wall `W` in `G`, whose boundary vertices are the
four corners of `W` in cyclic order (Section 13). -/
noncomputable def compassSociety {G : Graph} {h r : ℕ} (W : Wall G h r) : Society where
  graph := W.compassGraph
  sites := W.cornerList

/-- A proper subwall `W'` of `W` is *dividing* in `G` when its compass misses `W - W'`
(Section 13; `[GM13, §9]`). -/
def IsDividing {G : Graph} {h' r' h r : ℕ} (W' : Wall G h' r') (W : Wall G h r) : Prop :=
  W'.IsProperSubwall W ∧ Disjoint W'.compassVerts (W.verts \ W'.verts)

/-- A wall `W` is *flat* in `G` when its compass society admits a vortex-free disk
rendition (Section 13). -/
def IsFlat {G : Graph} {h r : ℕ} (W : Wall G h r) : Prop :=
  W.compassSociety.HasOrdinaryRendition

/-- Existence of a cross over the four corners of `W` inside its compass in `G`: two
vertex-disjoint paths in `G` lying in `W.compassVerts` joining opposite corners
`(W.corner 0, W.corner 2)` and `(W.corner 1, W.corner 3)`. -/
def HasCrossInCompass {G : Graph} {h r : ℕ} (W : Wall G h r) : Prop :=
  ∃ P₁ P₂ : Path,
    P₁.IsPathIn G W.compassVerts {e | e < G.m} ∧
    P₂.IsPathIn G W.compassVerts {e | e < G.m} ∧
    (∀ v ∈ P₁.verts, v ∉ P₂.verts) ∧
    ((P₁.first = W.corner 0 ∧ P₁.last = W.corner 2) ∨
     (P₁.first = W.corner 2 ∧ P₁.last = W.corner 0)) ∧
    ((P₂.first = W.corner 1 ∧ P₂.last = W.corner 3) ∨
     (P₂.first = W.corner 3 ∧ P₂.last = W.corner 1))

/-- A `W`-path in `G`: a path of `G` with distinct endpoints in `W.verts` and all internal
vertices outside `W.verts` (and at least one edge). -/
def IsWallPath {G : Graph} {h r : ℕ} (W : Wall G h r) (P : Path) : Prop :=
  P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
  P.first ≠ P.last ∧
  P.first ∈ W.verts ∧ P.last ∈ W.verts ∧
  (∀ v ∈ P.inner, v ∉ W.verts) ∧
  (∀ e ∈ P.edges, e ∉ W.edges)

end Wall

end

/-! ## Basic elementary wall lemmas -/

public section

lemma mem_elemWallVerts_iff {h r v : ℕ} :
    v ∈ elemWallVerts h r ↔
      ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
        isElemWallCorner h r i j = false := by
  simp only [elemWallVerts, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, hmem, rfl⟩
    obtain ⟨hi, hj, hc⟩ := mem_elemWallCoords_iff.mp hmem
    exact ⟨i, j, rfl, hi, hj, hc⟩
  · rintro ⟨i, j, rfl, hi, hj, hc⟩
    exact ⟨(i, j), mem_elemWallCoords_iff.mpr ⟨hi, hj, hc⟩, rfl⟩

lemma gridVertex_mem_elemWallVerts {h r i j : ℕ} (hi : i < h) (hj : j < 2 * r)
    (hc : isElemWallCorner h r i j = false) :
    gridVertex (2 * r) i j ∈ elemWallVerts h r :=
  mem_elemWallVerts_iff.mpr ⟨i, j, rfl, hi, hj, hc⟩

lemma elemWallCorner_mem_verts {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (k : Fin 4) :
    elemWallCorner h r k ∈ elemWallVerts h r := by
  fin_cases k
  · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
      (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by split_ifs <;> omega⟩)
  · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
      (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by split_ifs <;> omega⟩)
  · dsimp [elemWallCorner]
    split_ifs with hp
    · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩)
    · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩)
  · dsimp [elemWallCorner]
    split_ifs with hp
    · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩)
    · exact gridVertex_mem_elemWallVerts (by omega) (by omega)
        (isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]⟩)

lemma elemWallCorner_injective {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) :
    Function.Injective (elemWallCorner h r) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (dsimp [elemWallCorner] at hab; (try split_ifs at hab) <;>
       (have h := gridVertex_inj (by omega) (by omega) hab; omega))

lemma mem_elemWallRow_iff {h r i v : ℕ} :
    v ∈ elemWallRow h r i ↔
      ∃ j, v = gridVertex (2 * r) i j ∧ j < 2 * r ∧ isElemWallCorner h r i j = false := by
  simp only [elemWallRow, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨j, ⟨hj, hc⟩, rfl⟩; exact ⟨j, rfl, hj, hc⟩
  · rintro ⟨j, rfl, hj, hc⟩; exact ⟨j, ⟨hj, hc⟩, rfl⟩

lemma mem_elemWallCol_iff {h r c v : ℕ} (hh : 2 ≤ h) (hc : c < r) :
    v ∈ elemWallCol h r c ↔
      ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ (j = 2 * c ∨ j = 2 * c + 1) ∧
        isElemWallCorner h r i j = false ∧
        ¬ (i = 0 ∧ j = 2 * c + 1) ∧
        ¬ (i = h - 1 ∧ j = if h % 2 = 0 then 2 * c + 1 else 2 * c) := by
  simp only [elemWallCol, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hv⟩
    split_ifs at hv with hpar hi0 hilast hilast2
    · subst hi0; simp only [List.mem_singleton] at hv
      refine ⟨0, 2 * c, hv, hi, Or.inl rfl, ?_, by omega, by split_ifs <;> omega⟩
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
    · simp only [List.mem_singleton] at hv
      refine ⟨i, 2 * c + 1, hv, hi, Or.inr rfl, ?_, by omega, by split_ifs <;> omega⟩
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · refine ⟨i, 2 * c + 1, rfl, hi, Or.inr rfl, ?_, by omega, by split_ifs <;> omega⟩
        rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
      · refine ⟨i, 2 * c, rfl, hi, Or.inl rfl, ?_, by omega, by split_ifs <;> omega⟩
        rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
    · simp only [List.mem_singleton] at hv
      refine ⟨i, 2 * c, hv, hi, Or.inl rfl, ?_, by omega, by split_ifs <;> omega⟩
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · refine ⟨i, 2 * c, rfl, hi, Or.inl rfl, ?_, by omega, by split_ifs <;> omega⟩
        rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
      · refine ⟨i, 2 * c + 1, rfl, hi, Or.inr rfl, ?_, by omega, by split_ifs <;> omega⟩
        rw [isElemWallCorner_eq_false_iff]; split_ifs <;> (refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)
  · rintro ⟨i, j, rfl, hi, hj, hnc, hnot0, hnotlast⟩
    refine ⟨i, hi, ?_⟩
    split_ifs with hpar hi0 hilast hilast2
    · subst hi0; simp only [List.mem_singleton]
      rcases hj with rfl | rfl
      · rfl
      · exact (hnot0 ⟨rfl, rfl⟩).elim
    · simp only [List.mem_singleton]
      rcases hj with rfl | rfl
      · exfalso; apply hnotlast; exact ⟨by omega, by simp [show h % 2 ≠ 0 by omega]⟩
      · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hj with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
    · simp only [List.mem_singleton]
      rcases hj with rfl | rfl
      · rfl
      · exfalso; apply hnotlast; exact ⟨by omega, by simp [show h % 2 = 0 by omega]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hj with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl

/-- Characterization of `elemWallOuterBoundary h r` (`2 ≤ h`, `2 ≤ r`): the non-corner grid
vertices with `i = 0`, `i = h - 1`, `j ≤ 1`, or `2 * r - 2 ≤ j`. -/
lemma mem_elemWallOuterBoundary_iff {h r v : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) :
    v ∈ elemWallOuterBoundary h r ↔
      ∃ i j, v = gridVertex (2 * r) i j ∧ i < h ∧ j < 2 * r ∧
        isElemWallCorner h r i j = false ∧
        (i = 0 ∨ i = h - 1 ∨ j ≤ 1 ∨ 2 * r - 2 ≤ j) := by
  simp only [elemWallOuterBoundary, Finset.mem_union, List.mem_toFinset, mem_elemWallRow_iff,
    mem_elemWallCol_iff hh (by omega : 0 < r), mem_elemWallCol_iff hh (by omega : r - 1 < r)]
  constructor
  · rintro (((⟨j, rfl, hj, hc⟩ | ⟨j, rfl, hj, hc⟩) |
        ⟨i, j, rfl, hi, hj, hc, _, _⟩) | ⟨i, j, rfl, hi, hj, hc, _, _⟩)
    · exact ⟨0, j, rfl, by omega, hj, hc, Or.inl rfl⟩
    · exact ⟨h - 1, j, rfl, by omega, hj, hc, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, j, rfl, hi, by omega, hc, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨i, j, rfl, hi, by omega, hc, Or.inr (Or.inr (Or.inr (by omega)))⟩
  · rintro ⟨i, j, rfl, hi, hj, hc, hside⟩
    rcases hside with rfl | rfl | hj1 | hj2
    · exact Or.inl (Or.inl (Or.inl ⟨j, rfl, hj, hc⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl, hj, hc⟩))
    · by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (Or.inl (Or.inl ⟨j, rfl, hj, hc⟩))
      · by_cases hil : i = h - 1
        · subst hil; exact Or.inl (Or.inl (Or.inr ⟨j, rfl, hj, hc⟩))
        · exact Or.inl (Or.inr ⟨i, j, rfl, hi, by omega, hc, by omega, by omega⟩)
    · by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (Or.inl (Or.inl ⟨j, rfl, hj, hc⟩))
      · by_cases hil : i = h - 1
        · subst hil; exact Or.inl (Or.inl (Or.inr ⟨j, rfl, hj, hc⟩))
        · exact Or.inr ⟨i, j, rfl, hi, by omega, hc, by omega, by omega⟩

lemma elemWallOuterBoundary_subset_verts {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) :
    elemWallOuterBoundary h r ⊆ elemWallVerts h r := by
  intro v hv
  obtain ⟨i, j, rfl, hi, hj, hc, _⟩ := (mem_elemWallOuterBoundary_iff hh hr).mp hv
  exact gridVertex_mem_elemWallVerts hi hj hc

lemma elemWallCorner_mem_outerBoundary {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (k : Fin 4) :
    elemWallCorner h r k ∈ elemWallOuterBoundary h r := by
  rw [mem_elemWallOuterBoundary_iff hh hr]
  fin_cases k
  · exact ⟨0, 0, rfl, by omega, by omega,
      isElemWallCorner_eq_false_iff.mpr ⟨by omega, by split_ifs <;> omega⟩, Or.inl rfl⟩
  · exact ⟨0, 2 * r - 2, rfl, by omega, by omega,
      isElemWallCorner_eq_false_iff.mpr ⟨by omega, by split_ifs <;> omega⟩, Or.inl rfl⟩
  · dsimp [elemWallCorner]
    split_ifs with hp
    · exact ⟨h - 1, 2 * r - 2, rfl, by omega, by omega,
        isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨h - 1, 2 * r - 1, rfl, by omega, by omega,
        isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩, Or.inr (Or.inl rfl)⟩
  · dsimp [elemWallCorner]
    split_ifs with hp
    · exact ⟨h - 1, 0, rfl, by omega, by omega,
        isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]; omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨h - 1, 1, rfl, by omega, by omega,
        isElemWallCorner_eq_false_iff.mpr ⟨by omega, by simp [hp]⟩, Or.inr (Or.inl rfl)⟩

lemma mem_elemWallBrickVerts_iff {r a b v : ℕ} :
    v ∈ elemWallBrickVerts r a b ↔
      ∃ i j, v = gridVertex (2 * r) i j ∧
        (i = a ∨ i = a + 1) ∧ 2 * b + a % 2 ≤ j ∧ j ≤ 2 * b + a % 2 + 2 := by
  simp only [elemWallBrickVerts, elemWallBrickCoords, List.mem_toFinset, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, 2 * b + a % 2, rfl, Or.inl rfl, by omega, by omega⟩
    · exact ⟨a, 2 * b + a % 2 + 1, rfl, Or.inl rfl, by omega, by omega⟩
    · exact ⟨a, 2 * b + a % 2 + 2, rfl, Or.inl rfl, by omega, by omega⟩
    · exact ⟨a + 1, 2 * b + a % 2 + 2, rfl, Or.inr rfl, by omega, by omega⟩
    · exact ⟨a + 1, 2 * b + a % 2 + 1, rfl, Or.inr rfl, by omega, by omega⟩
    · exact ⟨a + 1, 2 * b + a % 2, rfl, Or.inr rfl, by omega, by omega⟩
  · rintro ⟨i, j, rfl, hi, hj1, hj2⟩
    have hcases : j = 2 * b + a % 2 ∨ j = 2 * b + a % 2 + 1 ∨ j = 2 * b + a % 2 + 2 := by omega
    rcases hi with hi | hi <;> rcases hcases with hj | hj | hj
    · exact ⟨(a, 2 * b + a % 2), Or.inl rfl, by rw [hi, hj]⟩
    · exact ⟨(a, 2 * b + a % 2 + 1), Or.inr (Or.inl rfl), by rw [hi, hj]⟩
    · exact ⟨(a, 2 * b + a % 2 + 2), Or.inr (Or.inr (Or.inl rfl)), by rw [hi, hj]⟩
    · exact ⟨(a + 1, 2 * b + a % 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [hi, hj]⟩
    · exact ⟨(a + 1, 2 * b + a % 2 + 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [hi, hj]⟩
    · exact ⟨(a + 1, 2 * b + a % 2 + 2), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hi, hj]⟩

lemma elemWallBrickVerts_subset_verts {h r a b : ℕ} (ha : a + 1 < h) (hb : b + 1 < r) :
    elemWallBrickVerts r a b ⊆ elemWallVerts h r := by
  intro v hv
  obtain ⟨i, j, rfl, hi, hj1, hj2⟩ := mem_elemWallBrickVerts_iff.mp hv
  refine gridVertex_mem_elemWallVerts (by omega) (by omega) ?_
  rw [isElemWallCorner_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hj⟩; omega
  · rintro ⟨hil, hj⟩
    split_ifs at hj with hp <;> omega

/-! ## Basic wall lemmas -/

namespace Wall

lemma verts_lt {G : Graph} {h r : ℕ} (W : Wall G h r) {v : ℕ} (hv : v ∈ W.verts) : v < G.n := by
  rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, v', hv', hadj, hmem⟩
  · exact W.subdiv.vertMap_lt u hu
  · exact (W.subdiv.edgePath_valid u hu v' hv' hadj).1.2.2.2.1 v hmem

lemma perimeterVerts_subset_verts {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) : W.perimeterVerts ⊆ W.verts := by
  intro x hx
  have hsub := elemWallOuterBoundary_subset_verts hh hr
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · exact Or.inl ⟨u, hsub hu, rfl⟩
  · exact Or.inr ⟨u, hsub hu, v, hsub hv, hadj, hmem⟩

lemma corner_mem_perimeterVerts {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) (k : Fin 4) : W.corner k ∈ W.perimeterVerts :=
  Or.inl ⟨elemWallCorner h r k, elemWallCorner_mem_outerBoundary hh hr k, rfl⟩

lemma corner_lt {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) (k : Fin 4) : W.corner k < G.n :=
  W.subdiv.vertMap_lt _ (elemWallCorner_mem_verts hh hr k)

lemma corner_injective {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) : Function.Injective W.corner := by
  intro a b hab
  exact elemWallCorner_injective hh hr
    (W.subdiv.vertMap_inj _ (elemWallCorner_mem_verts hh hr a) _
      (elemWallCorner_mem_verts hh hr b) hab)

lemma cornerList_nodup {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) : W.cornerList.Nodup := by
  have hinj := W.corner_injective hh hr
  simp only [cornerList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_true, not_or]
  refine ⟨⟨fun h => (by cases hinj h), fun h => (by cases hinj h), fun h => (by cases hinj h)⟩,
    ⟨fun h => (by cases hinj h), fun h => (by cases hinj h)⟩,
    fun h => (by cases hinj h)⟩

/-! ## Proper subwall properties -/

lemma IsProperSubwall.verts_subset {G : Graph} {h' r' h r : ℕ}
    {W' : Wall G h' r'} {W : Wall G h r} (hsub : W'.IsProperSubwall W) :
    W'.verts ⊆ W.verts := by
  rcases hsub with ⟨r₀, j₀, hpar, hrh, hjr, hvmap, hemap⟩
  intro x hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
    obtain ⟨hc', hveq⟩ := hvmap i j hi hj hc
    exact Or.inl ⟨gridVertex (2 * r) (r₀ + i) (j₀ + j),
      gridVertex_mem_elemWallVerts (by omega) (by omega) hc', hveq⟩
  · rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge⟩
    obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge
    obtain ⟨hc₁', _⟩ := hvmap i₁ j₁ hi₁ hj₁ hc₁
    obtain ⟨hc₂', _⟩ := hvmap i₂ j₂ hi₂ hj₂ hc₂
    have heq := hemap i₁ j₁ i₂ j₂ ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
    refine Or.inr ⟨gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁),
      gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁',
      gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂),
      gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂',
      ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
        hc₁', hc₂', ?_⟩, heq ▸ hmem⟩
    rcases hdir with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hstep with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

lemma IsProperSubwall.trans {G : Graph} {h'' r'' h' r' h r : ℕ}
    {W'' : Wall G h'' r''} {W' : Wall G h' r'} {W : Wall G h r}
    (h1 : W''.IsProperSubwall W') (h2 : W'.IsProperSubwall W) :
    W''.IsProperSubwall W := by
  rcases h1 with ⟨r₁, j₁, hp1, hr1, hj1, hv1, he1⟩
  rcases h2 with ⟨r₂, j₂, hp2, hr2, hj2, hv2, he2⟩
  refine ⟨r₂ + r₁, j₂ + j₁, by omega, by omega, by omega, ?_, ?_⟩
  · intro i j hi hj hc
    obtain ⟨hc1, hveq1⟩ := hv1 i j hi hj hc
    obtain ⟨hc2, hveq2⟩ := hv2 (r₁ + i) (j₁ + j) (by omega) (by omega) hc1
    rw [Nat.add_assoc, Nat.add_assoc]
    exact ⟨hc2, hveq1.trans hveq2⟩
  · intro i₁ j₁' i₂ j₂' hedge
    have h1eq := he1 i₁ j₁' i₂ j₂' hedge
    obtain ⟨hi₁, hj₁', hi₂, hj₂', hc₁, hc₂, hdir⟩ := hedge
    obtain ⟨hc₁', _⟩ := hv1 i₁ j₁' hi₁ hj₁' hc₁
    obtain ⟨hc₂', _⟩ := hv1 i₂ j₂' hi₂ hj₂' hc₂
    have hedge' : isElemWallEdge h' r' (r₁ + i₁) (j₁ + j₁') (r₁ + i₂) (j₁ + j₂') := by
      refine ⟨by omega, by omega, by omega, by omega, hc₁', hc₂', ?_⟩
      rcases hdir with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rcases hstep with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    have h2eq := he2 (r₁ + i₁) (j₁ + j₁') (r₁ + i₂) (j₁ + j₂') hedge'
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    exact h1eq.trans h2eq

private lemma mem_path_inner_of_ne_ends {P : Path} (hne : P.verts ≠ []) {x : ℕ}
    (hmem : x ∈ P.verts) (hf : x ≠ P.first) (hl : x ≠ P.last) : x ∈ P.inner := by
  have hfirst : P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
    rcases P with ⟨vs, es⟩
    cases vs with
    | nil => exact (hne rfl).elim
    | cons z zs => rfl
  have hlast : P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
    unfold Path.last
    have hgd : ∀ l : List ℕ, (h : l ≠ []) →
        l.getLastD 0 = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; omega) := by
      intro l hl'
      induction l with
      | nil => exact (hl' rfl).elim
      | cons z zs ih =>
        cases zs with
        | nil => rfl
        | cons z2 zs2 => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
    exact (hgd P.verts hne).symm
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  have hk0 : 0 < k := by
    by_contra h0; have hk0' : k = 0 := by omega
    subst hk0'
    exact hf (hget.symm.trans hfirst)
  have hkl : k + 1 < P.verts.length := by
    by_contra hge
    have hkeq : k = P.verts.length - 1 := by omega
    have hget' : P.verts[P.verts.length - 1]'(by omega) = x := by simpa [hkeq] using hget
    exact hl (hget'.symm.trans hlast)
  unfold Path.inner
  rw [List.mem_iff_getElem]
  refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  have : k - 1 + 1 = k := by omega
  simpa [this] using hget

private lemma vertMap_on_edgePath_eq_ends {G : Graph} {h r : ℕ} (W : Wall G h r)
    {a b w : ℕ} (ha : a ∈ elemWallVerts h r) (hb : b ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj a b) (hw : w ∈ elemWallVerts h r)
    (hmem : W.subdiv.vertMap w ∈ (W.subdiv.edgePath s(a, b)).verts) : w = a ∨ w = b := by
  have hP := W.subdiv.edgePath_valid a ha b hb hadj
  have hnot_in := W.subdiv.inner_disjoint_verts a ha b hb hadj w hw
  by_contra hne; push Not at hne
  have hne1 : W.subdiv.vertMap w ≠ W.subdiv.vertMap a :=
    fun he => hne.1 (W.subdiv.vertMap_inj w hw a ha he)
  have hne2 : W.subdiv.vertMap w ≠ W.subdiv.vertMap b :=
    fun he => hne.2 (W.subdiv.vertMap_inj w hw b hb he)
  have hne_f : W.subdiv.vertMap w ≠ (W.subdiv.edgePath s(a, b)).first := by
    rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
  have hne_l : W.subdiv.vertMap w ≠ (W.subdiv.edgePath s(a, b)).last := by
    rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
  exact hnot_in (mem_path_inner_of_ne_ends hP.1.1 hmem hne_f hne_l)

/-- Every vertex of `W.perimeterVerts ∩ W'.verts` lies in `W'.perimeterVerts`, hence
`W'.insideVerts ⊆ W.insideVerts`. -/
lemma IsProperSubwall.perimeter_inter_subset {G : Graph} {h' r' h r : ℕ}
    (hh' : 2 ≤ h') (hr' : 2 ≤ r') (hh : 2 ≤ h) (hr : 2 ≤ r)
    {W' : Wall G h' r'} {W : Wall G h r} (hsub : W'.IsProperSubwall W)
    {x : ℕ} (hxW' : x ∈ W'.verts) (hxPer : x ∈ W.perimeterVerts) :
    x ∈ W'.perimeterVerts := by
  rcases hsub with ⟨r₀, j₀, hpar, hrh, hjr, hvmap, hemap⟩
  have hshift_per : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      gridVertex (2 * r) (r₀ + i) (j₀ + j) ∈ elemWallOuterBoundary h r →
      gridVertex (2 * r') i j ∈ elemWallOuterBoundary h' r' := by
    intro i j hi hj hc hmem
    obtain ⟨i', j', heq, hi', hj', _, hside⟩ := (mem_elemWallOuterBoundary_iff hh hr).mp hmem
    obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) hj' heq
    rw [mem_elemWallOuterBoundary_iff hh' hr']
    exact ⟨i, j, rfl, hi, hj, hc, by omega⟩
  have hsub_per := elemWallOuterBoundary_subset_verts hh hr
  rcases hxW' with ⟨u', hu', rfl⟩ | ⟨u', hu', v', hv', hadj', hmem'⟩
  · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu'
    obtain ⟨hc', hveq⟩ := hvmap i j hi hj hc
    set w := gridVertex (2 * r) (r₀ + i) (j₀ + j)
    have hw : w ∈ elemWallVerts h r := gridVertex_mem_elemWallVerts (by omega) (by omega) hc'
    rw [hveq] at hxPer
    rcases hxPer with ⟨a, ha, heq⟩ | ⟨a, ha, b, hb, hadj, hmem⟩
    · have hwa : w = a := W.subdiv.vertMap_inj w hw a (hsub_per ha) heq
      exact Or.inl ⟨gridVertex (2 * r') i j, hshift_per i j hi hj hc (show w ∈ _ from hwa.symm ▸ ha), rfl⟩
    · rcases W.vertMap_on_edgePath_eq_ends (hsub_per ha) (hsub_per hb) hadj hw hmem with hwa | hwb
      · exact Or.inl ⟨gridVertex (2 * r') i j, hshift_per i j hi hj hc (show w ∈ _ from hwa.symm ▸ ha), rfl⟩
      · exact Or.inl ⟨gridVertex (2 * r') i j, hshift_per i j hi hj hc (show w ∈ _ from hwb.symm ▸ hb), rfl⟩
  · rcases hadj' with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge'⟩
    obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge'
    obtain ⟨hc₁', hveq₁⟩ := hvmap i₁ j₁ hi₁ hj₁ hc₁
    obtain ⟨hc₂', hveq₂⟩ := hvmap i₂ j₂ hi₂ hj₂ hc₂
    have heq_p := hemap i₁ j₁ i₂ j₂ ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
    set w₁ := gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁)
    set w₂ := gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)
    have hw₁ : w₁ ∈ elemWallVerts h r := gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁'
    have hw₂ : w₂ ∈ elemWallVerts h r := gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂'
    have hadj_w : (elemWallAdj h r).Adj w₁ w₂ := by
      refine ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
        hc₁', hc₂', ?_⟩
      rcases hdir with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rcases hstep with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    rw [heq_p] at hmem'
    by_cases hxw₁ : x = W.subdiv.vertMap w₁
    · subst hxw₁
      rcases hxPer with ⟨a, ha, heq⟩ | ⟨a, ha, b, hb, hadj, hmem⟩
      · have hwa : w₁ = a := W.subdiv.vertMap_inj w₁ hw₁ a (hsub_per ha) heq
        exact Or.inl ⟨gridVertex (2 * r') i₁ j₁, hshift_per i₁ j₁ hi₁ hj₁ hc₁ (show w₁ ∈ _ from hwa.symm ▸ ha), hveq₁.symm⟩
      · rcases W.vertMap_on_edgePath_eq_ends (hsub_per ha) (hsub_per hb) hadj hw₁ hmem with hwa | hwb
        · exact Or.inl ⟨gridVertex (2 * r') i₁ j₁, hshift_per i₁ j₁ hi₁ hj₁ hc₁ (show w₁ ∈ _ from hwa.symm ▸ ha), hveq₁.symm⟩
        · exact Or.inl ⟨gridVertex (2 * r') i₁ j₁, hshift_per i₁ j₁ hi₁ hj₁ hc₁ (show w₁ ∈ _ from hwb.symm ▸ hb), hveq₁.symm⟩
    · by_cases hxw₂ : x = W.subdiv.vertMap w₂
      · subst hxw₂
        rcases hxPer with ⟨a, ha, heq⟩ | ⟨a, ha, b, hb, hadj, hmem⟩
        · have hwa : w₂ = a := W.subdiv.vertMap_inj w₂ hw₂ a (hsub_per ha) heq
          exact Or.inl ⟨gridVertex (2 * r') i₂ j₂, hshift_per i₂ j₂ hi₂ hj₂ hc₂ (show w₂ ∈ _ from hwa.symm ▸ ha), hveq₂.symm⟩
        · rcases W.vertMap_on_edgePath_eq_ends (hsub_per ha) (hsub_per hb) hadj hw₂ hmem with hwa | hwb
          · exact Or.inl ⟨gridVertex (2 * r') i₂ j₂, hshift_per i₂ j₂ hi₂ hj₂ hc₂ (show w₂ ∈ _ from hwa.symm ▸ ha), hveq₂.symm⟩
          · exact Or.inl ⟨gridVertex (2 * r') i₂ j₂, hshift_per i₂ j₂ hi₂ hj₂ hc₂ (show w₂ ∈ _ from hwb.symm ▸ hb), hveq₂.symm⟩
      · have hP := W.subdiv.edgePath_valid w₁ hw₁ w₂ hw₂ hadj_w
        have hne_f : x ≠ (W.subdiv.edgePath s(w₁, w₂)).first := by
          rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
        have hne_l : x ≠ (W.subdiv.edgePath s(w₁, w₂)).last := by
          rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
        have hx_in : x ∈ (W.subdiv.edgePath s(w₁, w₂)).inner :=
          mem_path_inner_of_ne_ends hP.1.1 hmem' hne_f hne_l
        rcases hxPer with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hadj, hmem⟩
        · exact (W.subdiv.inner_disjoint_verts w₁ hw₁ w₂ hw₂ hadj_w a (hsub_per ha) hx_in).elim
        · have heq_sym : s(w₁, w₂) = s(a, b) := by
            by_contra hne_s
            exact W.subdiv.edgePath_disjoint w₁ hw₁ w₂ hw₂ hadj_w a (hsub_per ha) b (hsub_per hb)
              hadj hne_s x hx_in hmem
          have hmem_w1 : w₁ ∈ elemWallOuterBoundary h r := by
            rcases Sym2.eq_iff.mp heq_sym with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
          have hmem_w2 : w₂ ∈ elemWallOuterBoundary h r := by
            rcases Sym2.eq_iff.mp heq_sym with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
          exact Or.inr ⟨gridVertex (2 * r') i₁ j₁, hshift_per i₁ j₁ hi₁ hj₁ hc₁ hmem_w1,
            gridVertex (2 * r') i₂ j₂, hshift_per i₂ j₂ hi₂ hj₂ hc₂ hmem_w2,
            ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩, heq_p ▸ hmem'⟩

lemma IsProperSubwall.insideVerts_subset {G : Graph} {h' r' h r : ℕ}
    (hh' : 2 ≤ h') (hr' : 2 ≤ r') (hh : 2 ≤ h) (hr : 2 ≤ r)
    {W' : Wall G h' r'} {W : Wall G h r} (hsub : W'.IsProperSubwall W) :
    W'.insideVerts ⊆ W.insideVerts := by
  intro x ⟨hxW', hxnPer'⟩
  exact ⟨hsub.verts_subset hxW', fun hxPer => hxnPer' (hsub.perimeter_inter_subset hh' hr' hh hr hxW' hxPer)⟩

/-- Any brick of `W` that contains a vertex of `W'.insideVerts` (for a proper subwall `W'` of `W`)
is contained in `W'.verts`. -/
lemma IsProperSubwall.brick_subset_of_inter_inside {G : Graph} {h' r' h r : ℕ}
    (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    {W' : Wall G h' r'} {W : Wall G h r} (hsub : W'.IsProperSubwall W)
    {a b : ℕ} (ha : a + 1 < h) (hb : b + 1 < r)
    {x : ℕ} (hx_in : x ∈ W'.insideVerts) (hx_br : x ∈ W.brickVerts a b) :
    W.brickVerts a b ⊆ W'.verts := by
  rcases hsub with ⟨r₀, j₀, hpar, hrh, hjr, hvmap, hemap⟩
  have hbrick_in_rect : r₀ ≤ a ∧ a + 1 < r₀ + h' ∧ j₀ ≤ 2 * b + a % 2 ∧
      2 * b + a % 2 + 2 < j₀ + 2 * r' := by
    have hcoord_of_inside : ∃ i j, i < h' ∧ j < 2 * r' ∧ isElemWallCorner h' r' i j = false ∧
        ¬ (i = 0 ∨ i = h' - 1 ∨ j ≤ 1 ∨ 2 * r' - 2 ≤ j) ∧
        (r₀ + i = a ∨ r₀ + i = a + 1) ∧
        2 * b + a % 2 ≤ j₀ + j ∧ j₀ + j ≤ 2 * b + a % 2 + 2 := by
      have hbr_sub := elemWallBrickVerts_subset_verts ha hb
      have hbranch_in_brick : ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
          W.subdiv.vertMap (gridVertex (2 * r) (r₀ + i) (j₀ + j)) ∈ W.brickVerts a b →
          gridVertex (2 * r) (r₀ + i) (j₀ + j) ∈ elemWallBrickVerts r a b := by
        intro i j hi hj hc hmem
        obtain ⟨hc', _⟩ := hvmap i j hi hj hc
        have hw : gridVertex (2 * r) (r₀ + i) (j₀ + j) ∈ elemWallVerts h r :=
          gridVertex_mem_elemWallVerts (by omega) (by omega) hc'
        rcases hmem with ⟨u, hu, heq⟩ | ⟨u, hu, v, hv, hadj, hmemp⟩
        · have := W.subdiv.vertMap_inj _ hw u (hbr_sub hu) heq; exact this ▸ hu
        · rcases W.vertMap_on_edgePath_eq_ends (hbr_sub hu) (hbr_sub hv) hadj hw hmemp with h1 | h2
          · exact h1 ▸ hu
          · exact h2 ▸ hv
      rcases hx_in.1 with ⟨u', hu', rfl⟩ | ⟨u', hu', v', hv', hadj', hmem'⟩
      · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu'
        have hnot_per : ¬ (i = 0 ∨ i = h' - 1 ∨ j ≤ 1 ∨ 2 * r' - 2 ≤ j) := by
          intro hside; apply hx_in.2
          exact Or.inl ⟨gridVertex (2 * r') i j,
            (mem_elemWallOuterBoundary_iff hh' hr').mpr ⟨i, j, rfl, hi, hj, hc, hside⟩, rfl⟩
        obtain ⟨hc', hveq⟩ := hvmap i j hi hj hc
        have hbr_w := hbranch_in_brick i j hi hj hc (hveq ▸ hx_br)
        obtain ⟨i₂, j₂, heq, hi₂, hj₁, hj₂⟩ := mem_elemWallBrickVerts_iff.mp hbr_w
        obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) (by omega) heq
        exact ⟨i, j, hi, hj, hc, hnot_per, by omega, by omega, by omega⟩
      · rcases hadj' with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge'⟩
        obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge'
        obtain ⟨hc₁', hveq₁⟩ := hvmap i₁ j₁ hi₁ hj₁ hc₁
        obtain ⟨hc₂', hveq₂⟩ := hvmap i₂ j₂ hi₂ hj₂ hc₂
        have heq_p := hemap i₁ j₁ i₂ j₂ ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
        set w₁ := gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁)
        set w₂ := gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)
        have hw₁ : w₁ ∈ elemWallVerts h r := gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁'
        have hw₂ : w₂ ∈ elemWallVerts h r := gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂'
        have hadj_w : (elemWallAdj h r).Adj w₁ w₂ := by
          refine ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
            hc₁', hc₂', ?_⟩
          rcases hdir with ⟨rfl, hstep⟩ | ⟨rfl, hstep⟩
          · exact Or.inl ⟨rfl, by omega⟩
          · refine Or.inr ⟨rfl, ?_⟩
            rcases hstep with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩
        by_cases hxw₁ : x = W.subdiv.vertMap w₁
        · subst hxw₁
          have hnot_per : ¬ (i₁ = 0 ∨ i₁ = h' - 1 ∨ j₁ ≤ 1 ∨ 2 * r' - 2 ≤ j₁) := by
            intro hside; apply hx_in.2
            exact Or.inl ⟨gridVertex (2 * r') i₁ j₁,
              (mem_elemWallOuterBoundary_iff hh' hr').mpr ⟨i₁, j₁, rfl, hi₁, hj₁, hc₁, hside⟩, hveq₁.symm⟩
          have hbr_w := hbranch_in_brick i₁ j₁ hi₁ hj₁ hc₁ hx_br
          obtain ⟨ia, ja, heq, hia, hja1, hja2⟩ := mem_elemWallBrickVerts_iff.mp hbr_w
          obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) (by omega) heq
          exact ⟨i₁, j₁, hi₁, hj₁, hc₁, hnot_per, by omega, by omega, by omega⟩
        · by_cases hxw₂ : x = W.subdiv.vertMap w₂
          · subst hxw₂
            have hnot_per : ¬ (i₂ = 0 ∨ i₂ = h' - 1 ∨ j₂ ≤ 1 ∨ 2 * r' - 2 ≤ j₂) := by
              intro hside; apply hx_in.2
              exact Or.inl ⟨gridVertex (2 * r') i₂ j₂,
                (mem_elemWallOuterBoundary_iff hh' hr').mpr ⟨i₂, j₂, rfl, hi₂, hj₂, hc₂, hside⟩, hveq₂.symm⟩
            have hbr_w := hbranch_in_brick i₂ j₂ hi₂ hj₂ hc₂ hx_br
            obtain ⟨ia, ja, heq, hia, hja1, hja2⟩ := mem_elemWallBrickVerts_iff.mp hbr_w
            obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) (by omega) heq
            exact ⟨i₂, j₂, hi₂, hj₂, hc₂, hnot_per, by omega, by omega, by omega⟩
          · rw [heq_p] at hmem'
            have hP := W.subdiv.edgePath_valid w₁ hw₁ w₂ hw₂ hadj_w
            have hne_f : x ≠ (W.subdiv.edgePath s(w₁, w₂)).first := by
              rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
            have hne_l : x ≠ (W.subdiv.edgePath s(w₁, w₂)).last := by
              rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
            have hx_inn : x ∈ (W.subdiv.edgePath s(w₁, w₂)).inner :=
              mem_path_inner_of_ne_ends hP.1.1 hmem' hne_f hne_l
            rcases hx_br with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmemp⟩
            · exact (W.subdiv.inner_disjoint_verts w₁ hw₁ w₂ hw₂ hadj_w u (hbr_sub hu) hx_inn).elim
            · have heq_s : s(w₁, w₂) = s(u, v) := by
                by_contra hne_s
                exact W.subdiv.edgePath_disjoint w₁ hw₁ w₂ hw₂ hadj_w u (hbr_sub hu) v (hbr_sub hv)
                  hadj hne_s x hx_inn hmemp
              have hw1_br : w₁ ∈ elemWallBrickVerts r a b := by
                rcases Sym2.eq_iff.mp heq_s with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
              have hw2_br : w₂ ∈ elemWallBrickVerts r a b := by
                rcases Sym2.eq_iff.mp heq_s with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
              by_cases hp1 : i₁ = 0 ∨ i₁ = h' - 1 ∨ j₁ ≤ 1 ∨ 2 * r' - 2 ≤ j₁
              · by_cases hp2 : i₂ = 0 ∨ i₂ = h' - 1 ∨ j₂ ≤ 1 ∨ 2 * r' - 2 ≤ j₂
                · exfalso; apply hx_in.2
                  exact Or.inr ⟨gridVertex (2 * r') i₁ j₁,
                    (mem_elemWallOuterBoundary_iff hh' hr').mpr ⟨i₁, j₁, rfl, hi₁, hj₁, hc₁, hp1⟩,
                    gridVertex (2 * r') i₂ j₂,
                    (mem_elemWallOuterBoundary_iff hh' hr').mpr ⟨i₂, j₂, rfl, hi₂, hj₂, hc₂, hp2⟩,
                    ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩, heq_p ▸ hmem'⟩
                · obtain ⟨ia, ja, heq, hia, hja1, hja2⟩ := mem_elemWallBrickVerts_iff.mp hw2_br
                  obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) (by omega) heq
                  exact ⟨i₂, j₂, hi₂, hj₂, hc₂, hp2, by omega, by omega, by omega⟩
              · obtain ⟨ia, ja, heq, hia, hja1, hja2⟩ := mem_elemWallBrickVerts_iff.mp hw1_br
                obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj (by omega) (by omega) heq
                exact ⟨i₁, j₁, hi₁, hj₁, hc₁, hp1, by omega, by omega, by omega⟩
    obtain ⟨i, j, hi, hj, _, hnot_per, hi_ab, hj1, hj2⟩ := hcoord_of_inside
    omega
  -- Now every vertex and edge of brick `(a, b)` maps back to a vertex/edge of `W'`!
  obtain ⟨ha_lo, ha_hi, hj_lo, hj_hi⟩ := hbrick_in_rect
  have hmem_back : ∀ u ∈ elemWallBrickVerts r a b,
      ∃ i j, u = gridVertex (2 * r) (r₀ + i) (j₀ + j) ∧
        i < h' ∧ j < 2 * r' ∧ isElemWallCorner h' r' i j = false := by
    intro u hu
    obtain ⟨iu, ju, rfl, hiu, hju1, hju2⟩ := mem_elemWallBrickVerts_iff.mp hu
    refine ⟨iu - r₀, ju - j₀, by congr 1 <;> omega, by omega, by omega, ?_⟩
    rw [isElemWallCorner_eq_false_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hi0, hjlast⟩; omega
    · rintro ⟨hilast, hjlast⟩
      split_ifs at hjlast with hpe <;> omega
  intro y hy
  rcases hy with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · obtain ⟨i, j, rfl, hi, hj, hc⟩ := hmem_back u hu
    obtain ⟨_, hveq⟩ := hvmap i j hi hj hc
    exact Or.inl ⟨gridVertex (2 * r') i j, gridVertex_mem_elemWallVerts hi hj hc, hveq.symm⟩
  · obtain ⟨i₁, j₁, rfl, hi₁, hj₁, hc₁⟩ := hmem_back u hu
    obtain ⟨i₂, j₂, rfl, hi₂, hj₂, hc₂⟩ := hmem_back v hv
    rcases hadj with ⟨a₁, b₁, a₂, b₂, heq₁, heq₂, _, hb₁, _, hb₂, _, _, hdir⟩
    obtain ⟨h_a1, h_b1⟩ := gridVertex_inj (by omega) hb₁ heq₁
    obtain ⟨h_a2, h_b2⟩ := gridVertex_inj (by omega) hb₂ heq₂
    have hedge' : isElemWallEdge h' r' i₁ j₁ i₂ j₂ := by
      refine ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, ?_⟩
      rcases hdir with ⟨heqa, hstep⟩ | ⟨heqb, hstep⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rcases hstep with ⟨h1, hp⟩ | ⟨h1, hp⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    have heq_p := hemap i₁ j₁ i₂ j₂ hedge'
    exact Or.inr ⟨gridVertex (2 * r') i₁ j₁, gridVertex_mem_elemWallVerts hi₁ hj₁ hc₁,
      gridVertex (2 * r') i₂ j₂, gridVertex_mem_elemWallVerts hi₂ hj₂ hc₂,
      ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge'⟩, heq_p.symm ▸ hmem⟩

/-! ## Compass and flatness equivalences -/

lemma verts_subset_compassVerts {G : Graph} {h r : ℕ} (W : Wall G h r) :
    W.verts ⊆ W.compassVerts := by
  intro v hv
  by_cases hp : v ∈ W.perimeterVerts
  · exact Or.inl hp
  · exact Or.inr ⟨W.verts_lt hv, hp, v, ⟨hv, hp⟩, Relation.ReflTransGen.refl⟩

lemma compassVerts_lt {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {v : ℕ} (hv : v ∈ W.compassVerts) : v < G.n := by
  rcases hv with hp | ⟨hlt, _, _⟩
  · exact W.verts_lt (W.perimeterVerts_subset_verts hh hr hp)
  · exact hlt

lemma compassGraph_isValid {G : Graph} (hG : G.IsValid) {h r : ℕ} (W : Wall G h r) :
    W.compassGraph.IsValid := by
  intro e he
  simp only [compassGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
  rcases he with ⟨j, hj⟩
  split_ifs at hj with hc
  · simp only [Option.some.injEq] at hj
    subst hj
    exact hG (G.edge j) (List.getElem_mem j.2)

lemma compassSociety_isValid {G : Graph} (hG : G.IsValid) {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) : W.compassSociety.IsValid :=
  ⟨W.compassGraph_isValid hG, W.cornerList_nodup hh hr, fun v hv => by
    simp only [compassSociety, cornerList, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact W.corner_lt hh hr _⟩

/-- Every edge of `W.compassGraph` is an edge of `G` with both endpoints in `W.compassVerts`. -/
lemma compassGraph_edge_mem_iff {G : Graph} {h r : ℕ} (W : Wall G h r) (e : ℕ × ℕ) :
    e ∈ W.compassGraph.edges ↔
      ∃ j : Fin G.m, G.edge j = e ∧ e.1 ∈ W.compassVerts ∧ e.2 ∈ W.compassVerts := by
  classical
  simp only [compassGraph, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hc
    · simp only [Option.some.injEq] at hj
      subst hj
      exact ⟨j, rfl, (decide_eq_true_eq.mp hc).1, (decide_eq_true_eq.mp hc).2⟩
  · rintro ⟨j, rfl, h1, h2⟩
    refine ⟨j, ?_⟩
    simp [h1, h2]

/-- A path in `G` staying in `W.compassVerts` lifts to a path in `W.compassGraph` with the same
vertices. -/
lemma path_to_compassGraph {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r)
    {P : Path} (hP : P.IsPathIn G W.compassVerts {e | e < G.m}) :
    ∃ Q : Path, Q.verts = P.verts ∧
      Q.IsPathIn W.compassGraph {v | v < W.compassGraph.n} {e | e < W.compassGraph.m} := by
  have hstep : ∀ i : Fin P.edges.length,
      ∃ k : ℕ, ∃ hk : k < W.compassGraph.m,
        Joins (W.compassGraph.edge ⟨k, hk⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0) := by
    intro i
    obtain ⟨hm, _, hjoins⟩ := hP.2.2.2.2 i
    have hvi : P.verts.getD i 0 ∈ W.compassVerts := by
      have hi : i.1 < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hi]; exact hP.2.2.2.1 _ (List.getElem_mem hi)
    have hvi1 : P.verts.getD (i + 1) 0 ∈ W.compassVerts := by
      have hi : i.1 + 1 < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hi]; exact hP.2.2.2.1 _ (List.getElem_mem hi)
    have h1 : (G.edge ⟨P.edges[i], hm⟩).1 ∈ W.compassVerts ∧
        (G.edge ⟨P.edges[i], hm⟩).2 ∈ W.compassVerts := by
      rcases hjoins with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · exact ⟨he1.symm ▸ hvi, he2.symm ▸ hvi1⟩
      · exact ⟨he1.symm ▸ hvi1, he2.symm ▸ hvi⟩
    have hmem : G.edge ⟨P.edges[i], hm⟩ ∈ W.compassGraph.edges :=
      (W.compassGraph_edge_mem_iff _).mpr ⟨⟨P.edges[i], hm⟩, rfl, h1.1, h1.2⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨k, hk, by change Joins (W.compassGraph.edges[k]'hk) _ _; rw [hkeq]; exact hjoins⟩
  choose ef hef_lt hef_joins using hstep
  refine ⟨⟨P.verts, List.ofFn ef⟩, rfl, hP.1, hP.2.1, by simp [hP.2.2.1], ?_, ?_⟩
  · intro v hv
    exact W.compassVerts_lt hh hr (hP.2.2.2.1 v hv)
  · intro ⟨i, hi⟩
    have hi' : i < P.edges.length := by simpa using hi
    refine ⟨by simpa [List.getElem_ofFn] using hef_lt ⟨i, hi'⟩,
      by simpa [List.getElem_ofFn] using hef_lt ⟨i, hi'⟩, ?_⟩
    have hidx : (List.ofFn ef)[i]'hi = ef ⟨i, hi'⟩ := by simp [List.getElem_ofFn]
    have hlt_i : (List.ofFn ef)[i]'hi < W.compassGraph.m := by rw [hidx]; exact hef_lt ⟨i, hi'⟩
    have hed : W.compassGraph.edge ⟨(List.ofFn ef)[i]'hi, hlt_i⟩ =
        W.compassGraph.edge ⟨ef ⟨i, hi'⟩, hef_lt ⟨i, hi'⟩⟩ := by
      congr 1; exact Fin.ext hidx
    change Joins (W.compassGraph.edge ⟨(List.ofFn ef)[i]'hi, hlt_i⟩) _ _
    rw [hed]
    exact hef_joins ⟨i, hi'⟩

/-- A non-trivial path (at least one edge) in `W.compassGraph` pulls back to a path in `G` staying
in `W.compassVerts`. -/
lemma path_of_compassGraph {G : Graph} {h r : ℕ} (W : Wall G h r) {Q : Path}
    (hQ : Q.IsPathIn W.compassGraph {v | v < W.compassGraph.n} {e | e < W.compassGraph.m})
    (hpos : 0 < Q.edges.length) :
    ∃ P : Path, P.verts = Q.verts ∧ P.IsPathIn G W.compassVerts {e | e < G.m} := by
  have hstep : ∀ i : Fin Q.edges.length,
      ∃ j : ℕ, ∃ hj : j < G.m,
        Joins (G.edge ⟨j, hj⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0) ∧
        (Q.verts.getD i 0) ∈ W.compassVerts ∧ (Q.verts.getD (i + 1) 0) ∈ W.compassVerts := by
    intro i
    obtain ⟨hm, _, hjoins⟩ := hQ.2.2.2.2 i
    obtain ⟨j, hjeq, h1, h2⟩ := (W.compassGraph_edge_mem_iff _).mp (List.getElem_mem hm)
    rw [← hjeq] at h1 h2
    have hj' : Joins (G.edge j) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0) := hjeq.symm ▸ hjoins
    have hmem_ends : Q.verts.getD i 0 ∈ W.compassVerts ∧ Q.verts.getD (i + 1) 0 ∈ W.compassVerts := by
      rcases hj' with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a ▸ h1, b ▸ h2⟩
      · exact ⟨b ▸ h2, a ▸ h1⟩
    exact ⟨j.1, j.2, hj', hmem_ends.1, hmem_ends.2⟩
  choose ef hef_lt hef_joins hef_v1 hef_v2 using hstep
  refine ⟨⟨Q.verts, List.ofFn ef⟩, rfl, hQ.1, hQ.2.1, by simp [hQ.2.2.1], ?_, ?_⟩
  · intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hkQ : k < Q.verts.length := hk
    by_cases hkl : k < Q.edges.length
    · have := hef_v1 ⟨k, hkl⟩
      rwa [List.getD_eq_getElem _ _ hkQ] at this
    · have hk_eq : k = Q.edges.length := by have := hQ.2.2.1; omega
      have hpred : Q.edges.length - 1 < Q.edges.length := by omega
      have := hef_v2 ⟨Q.edges.length - 1, hpred⟩
      have hidx : Q.edges.length - 1 + 1 = k := by omega
      rw [hidx, List.getD_eq_getElem _ _ hkQ] at this
      exact this
  · intro ⟨i, hi⟩
    have hi' : i < Q.edges.length := by simpa using hi
    refine ⟨by simpa [List.getElem_ofFn] using hef_lt ⟨i, hi'⟩,
      by simpa [List.getElem_ofFn] using hef_lt ⟨i, hi'⟩, ?_⟩
    have hidx : (List.ofFn ef)[i]'hi = ef ⟨i, hi'⟩ := by simp [List.getElem_ofFn]
    have hlt_i : (List.ofFn ef)[i]'hi < G.m := by rw [hidx]; exact hef_lt ⟨i, hi'⟩
    have hed : G.edge ⟨(List.ofFn ef)[i]'hi, hlt_i⟩ = G.edge ⟨ef ⟨i, hi'⟩, hef_lt ⟨i, hi'⟩⟩ := by
      congr 1; exact Fin.ext hidx
    change Joins (G.edge ⟨(List.ofFn ef)[i]'hi, hlt_i⟩) _ _
    rw [hed]
    exact hef_joins ⟨i, hi'⟩

private lemma crosses_fin4 : ∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ ≠ i₂ → j₁ ≠ j₂ →
    ((((if i₁.1 < i₂.1 then i₁.1 < j₁.1 ∧ j₁.1 < i₂.1 else i₁.1 < j₁.1 ∨ j₁.1 < i₂.1) ∧
       (if i₂.1 < i₁.1 then i₂.1 < j₂.1 ∧ j₂.1 < i₁.1 else i₂.1 < j₂.1 ∨ j₂.1 < i₁.1)) ∨
      ((if i₁.1 < i₂.1 then i₁.1 < j₂.1 ∧ j₂.1 < i₂.1 else i₁.1 < j₂.1 ∨ j₂.1 < i₂.1) ∧
       (if i₂.1 < i₁.1 then i₂.1 < j₁.1 ∧ j₁.1 < i₁.1 else i₂.1 < j₁.1 ∨ j₁.1 < i₁.1))) ↔
     (((i₁.1 = 0 ∧ i₂.1 = 2) ∨ (i₁.1 = 2 ∧ i₂.1 = 0)) ∧
      ((j₁.1 = 1 ∧ j₂.1 = 3) ∨ (j₁.1 = 3 ∧ j₂.1 = 1))) ∨
     (((i₁.1 = 1 ∧ i₂.1 = 3) ∨ (i₁.1 = 3 ∧ i₂.1 = 1)) ∧
      ((j₁.1 = 0 ∧ j₂.1 = 2) ∨ (j₁.1 = 2 ∧ j₂.1 = 0)))) := by
  decide

/-- For a 4-society vertex list `[a, b, c, d]` of distinct elements and `u₁ ≠ u₂`, `v₁ ≠ v₂`,
`Crosses [a, b, c, d] u₁ u₂ v₁ v₂` holds iff `{u₁, u₂}` and `{v₁, v₂}` are the two opposite pairs
`{a, c}` and `{b, d}` (in either order). -/
private lemma crosses_four_iff {a b c d u₁ u₂ v₁ v₂ : ℕ}
    (hnd : [a, b, c, d].Nodup)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hu₁ : u₁ ∈ [a, b, c, d]) (hu₂ : u₂ ∈ [a, b, c, d])
    (hv₁ : v₁ ∈ [a, b, c, d]) (hv₂ : v₂ ∈ [a, b, c, d]) :
    Crosses [a, b, c, d] u₁ u₂ v₁ v₂ ↔
      (((u₁ = a ∧ u₂ = c) ∨ (u₁ = c ∧ u₂ = a)) ∧ ((v₁ = b ∧ v₂ = d) ∨ (v₁ = d ∧ v₂ = b))) ∨
      (((u₁ = b ∧ u₂ = d) ∨ (u₁ = d ∧ u₂ = b)) ∧ ((v₁ = a ∧ v₂ = c) ∨ (v₁ = c ∧ v₂ = a))) := by
  let L : List ℕ := [a, b, c, d]
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or] at hnd'
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd'
  have h0 : L.idxOf a = 0 := List.idxOf_cons_self
  have h1 : L.idxOf b = 1 := by rw [List.idxOf_cons_ne _ hab, List.idxOf_cons_self]
  have h2 : L.idxOf c = 2 := by
    rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc, List.idxOf_cons_self]
  have h3 : L.idxOf d = 3 := by
    rw [List.idxOf_cons_ne _ had, List.idxOf_cons_ne _ hbd, List.idxOf_cons_ne _ hcd,
      List.idxOf_cons_self]
  have hlt : ∀ {x}, x ∈ L → L.idxOf x < 4 := fun hx => List.idxOf_lt_length_iff.mpr hx
  have hinj : ∀ {x y}, x ∈ L → y ∈ L → (x = y ↔ L.idxOf x = L.idxOf y) := fun hx hy =>
    ⟨congrArg L.idxOf, fun heq => by
      have hx' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
      have hy' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
      rw [← hx', ← hy']; simp only [heq]⟩
  have ha : a ∈ L := by simp [L]
  have hb : b ∈ L := by simp [L]
  have hc : c ∈ L := by simp [L]
  have hd : d ∈ L := by simp [L]
  have hu' : L.idxOf u₁ ≠ L.idxOf u₂ := mt (hinj hu₁ hu₂).mpr hu
  have hv' : L.idxOf v₁ ≠ L.idxOf v₂ := mt (hinj hv₁ hv₂).mpr hv
  change Crosses L u₁ u₂ v₁ v₂ ↔ _
  rw [hinj hu₁ ha, hinj hu₂ hc, hinj hu₁ hc, hinj hu₂ ha,
      hinj hv₁ hb, hinj hv₂ hd, hinj hv₁ hd, hinj hv₂ hb,
      hinj hu₁ hb, hinj hu₂ hd, hinj hu₁ hd, hinj hu₂ hb,
      hinj hv₁ ha, hinj hv₂ hc, hinj hv₁ hc, hinj hv₂ ha,
      h0, h1, h2, h3]
  exact crosses_fin4 ⟨L.idxOf u₁, hlt hu₁⟩ ⟨L.idxOf u₂, hlt hu₂⟩
    ⟨L.idxOf v₁, hlt hv₁⟩ ⟨L.idxOf v₂, hlt hv₂⟩
    (fun h => hu' (congrArg Fin.val h)) (fun h => hv' (congrArg Fin.val h))

/-- **Flatness characterization:** A wall `W` in a valid graph `G` (`2 ≤ h, 2 ≤ r`) is flat
(its compass society has an vortex-free disk rendition) if and only if its compass contains no cross
over the four corners of `W`. -/
theorem isFlat_iff_no_cross {G : Graph} (hG : G.IsValid) {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) : W.IsFlat ↔ ¬ W.HasCrossInCompass := by
  have hS : W.compassSociety.IsValid := W.compassSociety_isValid hG hh hr
  rw [IsFlat, lemma_8_3_iff hS, Society.hasProperCross_iff_hasCross hS]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hne₁, hne₂, hf₁, hl₁, hf₂, hl₂, hcr⟩
    have hpos₁ : 0 < Q₁.edges.length := by
      by_contra h0; have : Q₁.edges.length = 0 := by omega
      have hlen : Q₁.verts.length = 1 := by have := hQ₁.2.2.1; omega
      cases hv : Q₁.verts with
      | nil => exact hQ₁.1 hv
      | cons z zs =>
        cases zs with
        | nil => exact hne₁ (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at hlen
    have hpos₂ : 0 < Q₂.edges.length := by
      by_contra h0; have : Q₂.edges.length = 0 := by omega
      have hlen : Q₂.verts.length = 1 := by have := hQ₂.2.2.1; omega
      cases hv : Q₂.verts with
      | nil => exact hQ₂.1 hv
      | cons z zs =>
        cases zs with
        | nil => exact hne₂ (by simp [Path.first, Path.last, hv])
        | cons _ _ => simp [hv] at hlen
    obtain ⟨P₁, hv₁, hP₁⟩ := W.path_of_compassGraph hQ₁ hpos₁
    obtain ⟨P₂, hv₂, hP₂⟩ := W.path_of_compassGraph hQ₂ hpos₂
    have hcr' := (crosses_four_iff (W.cornerList_nodup hh hr) hne₁ hne₂ hf₁ hl₁ hf₂ hl₂).mp hcr
    have hf1_eq : P₁.first = Q₁.first := by simp [Path.first, hv₁]
    have hl1_eq : P₁.last = Q₁.last := by simp [Path.last, hv₁]
    have hf2_eq : P₂.first = Q₂.first := by simp [Path.first, hv₂]
    have hl2_eq : P₂.last = Q₂.last := by simp [Path.last, hv₂]
    rcases hcr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨P₁, P₂, hP₁, hP₂, fun v hv => hv₂ ▸ hdisj v (hv₁ ▸ hv),
        by rwa [hf1_eq, hl1_eq], by rwa [hf2_eq, hl2_eq]⟩
    · exact ⟨P₂, P₁, hP₂, hP₁, fun v hv hv' => hdisj v (hv₁ ▸ hv') (hv₂ ▸ hv),
        by rwa [hf2_eq, hl2_eq], by rwa [hf1_eq, hl1_eq]⟩
  · rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hend₁, hend₂⟩
    obtain ⟨Q₁, hv₁, hQ₁⟩ := W.path_to_compassGraph hh hr hP₁
    obtain ⟨Q₂, hv₂, hQ₂⟩ := W.path_to_compassGraph hh hr hP₂
    have hf1_eq : Q₁.first = P₁.first := by simp [Path.first, hv₁]
    have hl1_eq : Q₁.last = P₁.last := by simp [Path.last, hv₁]
    have hf2_eq : Q₂.first = P₂.first := by simp [Path.first, hv₂]
    have hl2_eq : Q₂.last = P₂.last := by simp [Path.last, hv₂]
    have hinj := W.corner_injective hh hr
    have hne₁ : Q₁.first ≠ Q₁.last := by
      rw [hf1_eq, hl1_eq]; rcases hend₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact fun h => by have := hinj h; cases this
      · exact fun h => by have := hinj h; cases this
    have hne₂ : Q₂.first ≠ Q₂.last := by
      rw [hf2_eq, hl2_eq]; rcases hend₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact fun h => by have := hinj h; cases this
      · exact fun h => by have := hinj h; cases this
    have hf₁ : Q₁.first ∈ W.compassSociety.sites := by
      rw [hf1_eq]; rcases hend₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [compassSociety, cornerList, h1]
    have hl₁ : Q₁.last ∈ W.compassSociety.sites := by
      rw [hl1_eq]; rcases hend₁ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [compassSociety, cornerList, h2]
    have hf₂ : Q₂.first ∈ W.compassSociety.sites := by
      rw [hf2_eq]; rcases hend₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [compassSociety, cornerList, h1]
    have hl₂ : Q₂.last ∈ W.compassSociety.sites := by
      rw [hl2_eq]; rcases hend₂ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [compassSociety, cornerList, h2]
    have hcr : Crosses W.compassSociety.sites Q₁.first Q₁.last Q₂.first Q₂.last := by
      change Crosses W.cornerList Q₁.first Q₁.last Q₂.first Q₂.last
      rw [cornerList, crosses_four_iff (W.cornerList_nodup hh hr) hne₁ hne₂ hf₁ hl₁ hf₂ hl₂]
      exact Or.inl ⟨by rwa [hf1_eq, hl1_eq], by rwa [hf2_eq, hl2_eq]⟩
    exact ⟨Q₁, Q₂, hQ₁, hQ₂, fun v hv => hv₂ ▸ hdisj v (hv₁ ▸ hv), hne₁, hne₂,
      hf₁, hl₁, hf₂, hl₂, hcr⟩

/-! ## Compass containment and disjointness for dividing subwalls -/

/-- If `W'` is a dividing proper subwall of `W`, then `W'.compassVerts ⊆ W.compassVerts`. -/
lemma compassVerts_subset_of_dividing {G : Graph} {h' r' h r : ℕ}
    (hh' : 2 ≤ h') (hr' : 2 ≤ r') (hh : 2 ≤ h) (hr : 2 ≤ r)
    {W' : Wall G h' r'} {W : Wall G h r} (hdiv : W'.IsDividing W) :
    W'.compassVerts ⊆ W.compassVerts := by
  intro v hv
  rcases hv with hper' | ⟨hv_lt, hvnper', u, hu_in', hreach⟩
  · exact W.verts_subset_compassVerts (hdiv.1.verts_subset (W'.perimeterVerts_subset_verts hh' hr' hper'))
  · by_cases hvper : v ∈ W.perimeterVerts
    · exact Or.inl hvper
    · refine Or.inr ⟨hv_lt, hvper, u, hdiv.1.insideVerts_subset hh' hr' hh hr hu_in', ?_⟩
      -- Every vertex along `hreach` is in `W'.compassVerts \ W'.perimeterVerts`, hence cannot lie
      -- in `W.perimeterVerts` (since `W.perimeterVerts ∩ W'.verts ⊆ W'.perimeterVerts` and
      -- `W'.compassVerts` is disjoint from `W.verts \ W'.verts`).
      have hnot_perW : ∀ w, Relation.ReflTransGen (OffPerAdj G W') u w →
          w ∉ W.perimeterVerts := by
        intro w hw hwper
        by_cases hwW' : w ∈ W'.verts
        · have hwper' : w ∈ W'.perimeterVerts :=
            hdiv.1.perimeter_inter_subset hh' hr' hh hr hwW' hwper
          cases hw with
          | refl => exact hu_in'.2 hwper'
          | tail _ hstep => exact hstep.2.2.2.1 hwper'
        · have hw_comp : w ∈ W'.compassVerts := by
            cases hw with
            | refl => exact Or.inr ⟨W'.verts_lt hu_in'.1, hu_in'.2, u, hu_in', Relation.ReflTransGen.refl⟩
            | tail hpre hstep =>
              exact Or.inr ⟨hstep.2.1, hstep.2.2.2.1, u, hu_in', hpre.tail hstep⟩
          exact Set.disjoint_left.mp hdiv.2 hw_comp ⟨W.perimeterVerts_subset_verts hh hr hwper, hwW'⟩
      have hlift : ∀ w, Relation.ReflTransGen (OffPerAdj G W') u w →
          Relation.ReflTransGen (OffPerAdj G W) u w := by
        intro w hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hpre hstep ih =>
          exact ih.tail ⟨hstep.1, hstep.2.1, hnot_perW a hpre,
            hnot_perW b (hpre.tail hstep), hstep.2.2.2.2⟩
      exact hlift v hreach

/-- Two vertex-disjoint dividing proper subwalls of `W` have disjoint compasses
(Section 14). -/
lemma pairwise_disjoint_compassVerts {G : Graph} {h₁ r₁ h₂ r₂ h r : ℕ}
    (hh₁ : 2 ≤ h₁) (hr₁ : 2 ≤ r₁) (hh₂ : 2 ≤ h₂) (hr₂ : 2 ≤ r₂)
    {W₁ : Wall G h₁ r₁} {W₂ : Wall G h₂ r₂} {W : Wall G h r}
    (hdiv₁ : W₁.IsDividing W) (hdiv₂ : W₂.IsDividing W)
    (hdisj : Disjoint W₁.verts W₂.verts) :
    Disjoint W₁.compassVerts W₂.compassVerts := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hxn1 : x ∉ W₁.perimeterVerts := fun hp =>
    Set.disjoint_left.mp hdiv₂.2 hx₂
      ⟨hdiv₁.1.verts_subset (W₁.perimeterVerts_subset_verts hh₁ hr₁ hp),
        fun hx2 => Set.disjoint_left.mp hdisj (W₁.perimeterVerts_subset_verts hh₁ hr₁ hp) hx2⟩
  have hxn2 : x ∉ W₂.perimeterVerts := fun hp =>
    Set.disjoint_left.mp hdiv₁.2 hx₁
      ⟨hdiv₂.1.verts_subset (W₂.perimeterVerts_subset_verts hh₂ hr₂ hp),
        fun hx1 => Set.disjoint_left.mp hdisj hx1 (W₂.perimeterVerts_subset_verts hh₂ hr₂ hp)⟩
  rcases hx₁ with hp | ⟨_, _, u₁, hu₁, hr1⟩
  · exact hxn1 hp
  rcases hx₂ with hp | ⟨_, _, u₂, hu₂, hr2⟩
  · exact hxn2 hp
  -- Walk from `x` to `u₂` along `hr2.symm` (which avoids `per(W₂)`).
  -- Either every vertex on it avoids `per(W₁)` (so `u₂ ∈ W₁.compassVerts`, contradicting `hdiv₁`),
  -- or some vertex on it lies in `per(W₁)` (which then lies in `W₂.compassVerts`, contradicting `hdiv₂`).
  have hwalk : ∀ z, Relation.ReflTransGen (OffPerAdj G W₂) u₂ z →
      (Relation.ReflTransGen (OffPerAdj G W₁) u₁ z → False) := by
    intro z hz
    induction hz with
    | refl =>
      intro hr1_u2
      have hu2_in_c1 : u₂ ∈ W₁.compassVerts := by
        by_cases hp1 : u₂ ∈ W₁.perimeterVerts
        · exact Or.inl hp1
        · exact Or.inr ⟨W₂.verts_lt hu₂.1, hp1, u₁, hu₁, hr1_u2⟩
      exact Set.disjoint_left.mp hdiv₁.2 hu2_in_c1
        ⟨hdiv₂.1.verts_subset hu₂.1, fun h1 => Set.disjoint_left.mp hdisj h1 hu₂.1⟩
    | @tail a b hpre hstep ih =>
      intro hr1_b
      by_cases ha1 : a ∈ W₁.perimeterVerts
      · have ha_c2 : a ∈ W₂.compassVerts := by
          cases hpre with
          | refl => exact Or.inr ⟨W₂.verts_lt hu₂.1, hu₂.2, u₂, hu₂, Relation.ReflTransGen.refl⟩
          | tail hpre' hs' => exact Or.inr ⟨hs'.2.1, hs'.2.2.2.1, u₂, hu₂, hpre'.tail hs'⟩
        exact Set.disjoint_left.mp hdiv₂.2 ha_c2
          ⟨hdiv₁.1.verts_subset (W₁.perimeterVerts_subset_verts hh₁ hr₁ ha1),
            fun h2 => Set.disjoint_left.mp hdisj (W₁.perimeterVerts_subset_verts hh₁ hr₁ ha1) h2⟩
      · by_cases hb1 : b ∈ W₁.perimeterVerts
        · have hb_c2 : b ∈ W₂.compassVerts :=
            Or.inr ⟨hstep.2.1, hstep.2.2.2.1, u₂, hu₂, hpre.tail hstep⟩
          exact Set.disjoint_left.mp hdiv₂.2 hb_c2
            ⟨hdiv₁.1.verts_subset (W₁.perimeterVerts_subset_verts hh₁ hr₁ hb1),
              fun h2 => Set.disjoint_left.mp hdisj (W₁.perimeterVerts_subset_verts hh₁ hr₁ hb1) h2⟩
        · exact ih (hr1_b.tail ⟨hstep.2.1, hstep.1, hb1, ha1, hstep.2.2.2.2.symm⟩)
  exact hwalk x hr2 hr1

/-! ## Transporting a wall into `deleteVertsGraph G Z` -/

/-- Edge-index correspondence between `G` and `deleteVertsGraph G Z` for edges avoiding `Z`. -/
lemma mem_deleteVertsGraph_edges_of_notMem {G : Graph} {Z : Finset ℕ} {e : ℕ × ℕ}
    (he : e ∈ G.edges) (h1 : e.1 ∉ Z) (h2 : e.2 ∉ Z) :
    e ∈ (deleteVertsGraph G Z).edges := by
  simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  exact ⟨he, h1, h2⟩

/-- Transport a path in `G` whose vertices avoid `Z` into `deleteVertsGraph G Z` with identical
vertex list. -/
@[expose] noncomputable def pathToDeleteVerts {G : Graph} {Z : Finset ℕ} (P : Path)
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hdisj : ∀ v ∈ P.verts, v ∉ Z) : Path :=
  have hstep : ∀ i : Fin P.edges.length,
      ∃ k : ℕ, ∃ hk : k < (deleteVertsGraph G Z).m,
        Joins ((deleteVertsGraph G Z).edge ⟨k, hk⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0) := by
    intro i
    obtain ⟨hm, _, hjoins⟩ := hP.2.2.2.2 i
    have hi1 : P.verts.getD i 0 ∉ Z := by
      have hi : i.1 < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hi]; exact hdisj _ (List.getElem_mem hi)
    have hi2 : P.verts.getD (i + 1) 0 ∉ Z := by
      have hi : i.1 + 1 < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hi]; exact hdisj _ (List.getElem_mem hi)
    have hnotZ : (G.edge ⟨P.edges[i], hm⟩).1 ∉ Z ∧ (G.edge ⟨P.edges[i], hm⟩).2 ∉ Z := by
      rcases hjoins with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a.symm ▸ hi1, b.symm ▸ hi2⟩
      · exact ⟨a.symm ▸ hi2, b.symm ▸ hi1⟩
    have hmem := mem_deleteVertsGraph_edges_of_notMem (List.getElem_mem hm) hnotZ.1 hnotZ.2
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨k, hk, by change Joins ((deleteVertsGraph G Z).edges[k]'hk) _ _; rw [hkeq]; exact hjoins⟩
  ⟨P.verts, List.ofFn fun i => (hstep i).choose⟩

lemma pathToDeleteVerts_verts {G : Graph} {Z : Finset ℕ} (P : Path)
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hdisj : ∀ v ∈ P.verts, v ∉ Z) :
    (pathToDeleteVerts P hP hdisj).verts = P.verts := rfl

lemma pathToDeleteVerts_isPathIn {G : Graph} {Z : Finset ℕ} (P : Path)
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hdisj : ∀ v ∈ P.verts, v ∉ Z) :
    (pathToDeleteVerts P hP hdisj).IsPathIn (deleteVertsGraph G Z)
      {v | v < (deleteVertsGraph G Z).n} {e | e < (deleteVertsGraph G Z).m} := by
  unfold pathToDeleteVerts
  refine ⟨hP.1, hP.2.1, by simp [hP.2.2.1], hP.2.2.2.1, ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa using hi
  have hspec := (show ∃ k : ℕ, ∃ hk : k < (deleteVertsGraph G Z).m,
      Joins ((deleteVertsGraph G Z).edge ⟨k, hk⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0) from by
    obtain ⟨hm, _, hjoins⟩ := hP.2.2.2.2 ⟨i, hi'⟩
    have hi1 : P.verts.getD i 0 ∉ Z := by
      have hl : i < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hl]; exact hdisj _ (List.getElem_mem hl)
    have hi2 : P.verts.getD (i + 1) 0 ∉ Z := by
      have hl : i + 1 < P.verts.length := by have := hP.2.2.1; omega
      rw [List.getD_eq_getElem _ _ hl]; exact hdisj _ (List.getElem_mem hl)
    have hnotZ : (G.edge ⟨P.edges[i], hm⟩).1 ∉ Z ∧ (G.edge ⟨P.edges[i], hm⟩).2 ∉ Z := by
      rcases hjoins with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a.symm ▸ hi1, b.symm ▸ hi2⟩
      · exact ⟨a.symm ▸ hi2, b.symm ▸ hi1⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp
      (mem_deleteVertsGraph_edges_of_notMem (List.getElem_mem hm) hnotZ.1 hnotZ.2)
    exact ⟨k, hk, by change Joins ((deleteVertsGraph G Z).edges[k]'hk) _ _; rw [hkeq]; exact hjoins⟩).choose_spec
  refine ⟨by simp only [Fin.getElem_fin, List.getElem_ofFn]; exact hspec.choose,
    by simp only [Fin.getElem_fin, List.getElem_ofFn]; exact hspec.choose, ?_⟩
  simp only [Fin.getElem_fin, List.getElem_ofFn]
  exact hspec.choose_spec

/-- Transport a wall `W` in `G` whose vertices are disjoint from `Z` into `deleteVertsGraph G Z`,
preserving its `vertMap`, `verts`, `perimeterVerts`, `insideVerts`, `corner`, and `brickVerts`. -/
noncomputable def toDeleteVerts {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) : Wall (deleteVertsGraph G Z) h r := by
  classical
  have hnotZ : ∀ v ∈ W.verts, v ∉ Z := fun v hv hvZ => Set.disjoint_left.mp hdisj hv hvZ
  have hedge_valid : ∀ e : Sym2 ℕ,
      (∃ u ∈ elemWallVerts h r, ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj u v ∧ s(u, v) = e) →
      (W.subdiv.edgePath e).IsPathIn G {x | x < G.n} {j | j < G.m} ∧
      ∀ x ∈ (W.subdiv.edgePath e).verts, x ∉ Z := by
    rintro e ⟨u, hu, v, hv, hadj, rfl⟩
    exact ⟨(W.subdiv.edgePath_valid u hu v hv hadj).1,
      fun x hx => hnotZ x (Or.inr ⟨u, hu, v, hv, hadj, hx⟩)⟩
  let ep : Sym2 ℕ → Path := fun e =>
    if hex : ∃ u ∈ elemWallVerts h r, ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj u v ∧ s(u, v) = e then
      pathToDeleteVerts (W.subdiv.edgePath e) (hedge_valid e hex).1 (hedge_valid e hex).2
    else W.subdiv.edgePath e
  have hep_verts : ∀ e, (ep e).verts = (W.subdiv.edgePath e).verts := by
    intro e; dsimp only [ep]; split_ifs <;> rfl
  have hfilter_map : ∀ j : Fin G.m,
      (G.edge j).1 ∉ Z → (G.edge j).2 ∉ Z →
      ∃ k : Fin (deleteVertsGraph G Z).m,
        (deleteVertsGraph G Z).edge k = G.edge j ∧
        k.1 = ((G.edges.take j.1).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length := by
    intro ⟨j, hj⟩ h1 h2
    have htake : G.edges = G.edges.take j ++ G.edges[j] :: G.edges.drop (j + 1) := by
      rw [List.cons_getElem_drop_succ (h := hj), List.take_append_drop]
    have hpred : (!((G.edges[j]'hj).1 ∈ Z || (G.edges[j]'hj).2 ∈ Z)) = true := by
      change (!((G.edge ⟨j, hj⟩).1 ∈ Z || (G.edge ⟨j, hj⟩).2 ∈ Z)) = true
      simp [h1, h2]
    have hfilt : (deleteVertsGraph G Z).edges =
        (G.edges.take j).filter (fun e => !(e.1 ∈ Z || e.2 ∈ Z)) ++
        (G.edges[j]'hj) :: (G.edges.drop (j + 1)).filter (fun e => !(e.1 ∈ Z || e.2 ∈ Z)) := by
      unfold deleteVertsGraph
      conv_lhs => rw [htake]
      rw [List.filter_append, List.filter_cons, hpred]; simp only [↓reduceIte]
    let k := ((G.edges.take j).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length
    have hk : k < (deleteVertsGraph G Z).m := by
      change k < (deleteVertsGraph G Z).edges.length
      rw [hfilt, List.length_append, List.length_cons]; omega
    refine ⟨⟨k, hk⟩, ?_, rfl⟩
    change (deleteVertsGraph G Z).edges[k]'hk = G.edges[j]'hj
    simp only [hfilt, List.getElem_append_right (le_refl k)]
    have hksub : k - ((G.edges.take j).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length = 0 :=
      Nat.sub_self _
    simp only [hksub, List.getElem_cons_zero]
  have hfilter_inj : ∀ {j₁ j₂ : Fin G.m} (h1₁ : (G.edge j₁).1 ∉ Z) (h2₁ : (G.edge j₁).2 ∉ Z)
      (h1₂ : (G.edge j₂).1 ∉ Z) (h2₂ : (G.edge j₂).2 ∉ Z),
      ((G.edges.take j₁.1).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length =
      ((G.edges.take j₂.1).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length → j₁ = j₂ := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h1₁ h2₁ h1₂ h2₂ heq
    dsimp only at heq
    by_contra hne
    have hlt : j₁ < j₂ ∨ j₂ < j₁ := by
      rcases lt_trichotomy j₁ j₂ with h | h | h
      · exact Or.inl h
      · exact (hne (Fin.ext h)).elim
      · exact Or.inr h
    have hstrict : ∀ {a b : ℕ} (ha : a < G.m) (hb : b < G.m), a < b →
        (G.edges[a]'ha).1 ∉ Z → (G.edges[a]'ha).2 ∉ Z →
        ((G.edges.take a).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length <
        ((G.edges.take b).filter fun e => !(e.1 ∈ Z || e.2 ∈ Z)).length := by
      intro a b ha hb hab ha1 ha2
      have ha' : a < G.edges.length := ha
      have hsplit : G.edges.take b = G.edges.take a ++ (G.edges[a]'ha) :: (G.edges.drop (a + 1)).take (b - (a + 1)) := by
        have h1 : G.edges.take b = (G.edges.take a ++ (G.edges[a]'ha) :: G.edges.drop (a + 1)).take b := by
          rw [List.cons_getElem_drop_succ (h := ha), List.take_append_drop]
        rw [h1, List.take_append]
        have hlen : (G.edges.take a).length = a := by
          rw [List.length_take]; exact Nat.min_eq_left (by omega)
        rw [hlen, List.take_of_length_le (by omega)]
        congr 1
        have hba : b - a = (b - (a + 1)) + 1 := by omega
        rw [hba, List.take_succ_cons]
      have hpred : (!((G.edges[a]'ha).1 ∈ Z || (G.edges[a]'ha).2 ∈ Z)) = true := by simp [ha1, ha2]
      rw [hsplit, List.filter_append, List.filter_cons, hpred]
      simp only [↓reduceIte, List.length_append, List.length_cons]
      omega
    rcases hlt with h | h
    · have := hstrict hj₁ hj₂ h h1₁ h2₁; omega
    · have := hstrict hj₂ hj₁ h h1₂ h2₂; omega
  have hC := W.outerBoundary_valid
  have hCe_ok : ∀ i : Fin W.outerBoundary.edges.length,
      let j : Fin G.m := ⟨W.outerBoundary.edges[i], (hC.2.2.2.2.2 i).choose⟩
      (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
    intro i
    have hjoins := (hC.2.2.2.2.2 i).choose_spec
    have hi1 : W.outerBoundary.verts.getD i.1 0 ∉ Z := by
      have hi : i.1 < W.outerBoundary.verts.length := hC.2.1 ▸ i.2
      rw [List.getD_eq_getElem _ _ hi]
      exact hnotZ _ (W.outerBoundary_verts _ (List.getElem_mem hi))
    have hi2 : W.outerBoundary.verts.getD ((i.1 + 1) % W.outerBoundary.verts.length) 0 ∉ Z := by
      have hi : (i.1 + 1) % W.outerBoundary.verts.length < W.outerBoundary.verts.length :=
        Nat.mod_lt _ hC.1
      rw [List.getD_eq_getElem _ _ hi]
      exact hnotZ _ (W.outerBoundary_verts _ (List.getElem_mem hi))
    rcases hjoins with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a.symm ▸ hi1, b.symm ▸ hi2⟩
    · exact ⟨a.symm ▸ hi2, b.symm ▸ hi1⟩
  let newCE : Fin W.outerBoundary.edges.length → ℕ := fun i =>
    let j : Fin G.m := ⟨W.outerBoundary.edges[i], (hC.2.2.2.2.2 i).choose⟩
    (hfilter_map j (hCe_ok i).1 (hCe_ok i).2).choose.1
  refine
    { subdiv :=
        { vertMap := W.subdiv.vertMap
          edgePath := ep
          vertMap_lt := W.subdiv.vertMap_lt
          vertMap_inj := W.subdiv.vertMap_inj
          edgePath_valid := fun u hu v hv hadj => by
            have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
                (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hu, v, hv, hadj, rfl⟩
            have hep : ep s(u, v) = pathToDeleteVerts (W.subdiv.edgePath s(u, v))
                (hedge_valid s(u, v) hex).1 (hedge_valid s(u, v) hex).2 := by
              dsimp only [ep]; simp only [hex, ↓reduceDIte]
            refine ⟨hep ▸ pathToDeleteVerts_isPathIn _ _ _, ?_⟩
            have hve := hep_verts s(u, v)
            simpa [Path.first, Path.last, hve] using (W.subdiv.edgePath_valid u hu v hv hadj).2
          edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x hx => by
            have h1v := hep_verts s(u₁, v₁)
            have h2v := hep_verts s(u₂, v₂)
            rw [h2v]
            exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x
              (by simpa [Path.inner, h1v] using hx)
          inner_disjoint_verts := fun u hu v hv hadj w hw hx =>
            W.subdiv.inner_disjoint_verts u hu v hv hadj w hw
              (by simpa [Path.inner, hep_verts s(u, v)] using hx) }
      outerBoundary := ⟨W.outerBoundary.verts, List.ofFn newCE⟩
      outerBoundary_valid := by
        refine ⟨hC.1, by simp [hC.2.1], hC.2.2.1, ?_, hC.2.2.2.2.1, ?_⟩
        · rw [List.nodup_ofFn]
          intro i₁ i₂ heq
          let j₁ : Fin G.m := ⟨W.outerBoundary.edges[i₁], (hC.2.2.2.2.2 i₁).choose⟩
          let j₂ : Fin G.m := ⟨W.outerBoundary.edges[i₂], (hC.2.2.2.2.2 i₂).choose⟩
          have hs1 := (hfilter_map j₁ (hCe_ok i₁).1 (hCe_ok i₁).2).choose_spec.2
          have hs2 := (hfilter_map j₂ (hCe_ok i₂).1 (hCe_ok i₂).2).choose_spec.2
          have hj_eq := hfilter_inj (hCe_ok i₁).1 (hCe_ok i₁).2 (hCe_ok i₂).1 (hCe_ok i₂).2
            (hs1.symm.trans (heq.trans hs2))
          have hval : W.outerBoundary.edges[i₁.1] = W.outerBoundary.edges[i₂.1] := congrArg Fin.val hj_eq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.2.1).mp hval)
        · intro ⟨i, hi⟩
          have hi' : i < W.outerBoundary.edges.length := by simpa using hi
          let j : Fin G.m := ⟨W.outerBoundary.edges[i]'hi', (hC.2.2.2.2.2 ⟨i, hi'⟩).choose⟩
          have hspec := (hfilter_map j (hCe_ok ⟨i, hi'⟩).1 (hCe_ok ⟨i, hi'⟩).2).choose_spec
          have hk_lt : (List.ofFn newCE)[i]'hi < (deleteVertsGraph G Z).m := by
            simp only [List.getElem_ofFn, newCE]
            exact (hfilter_map j (hCe_ok ⟨i, hi'⟩).1 (hCe_ok ⟨i, hi'⟩).2).choose.2
          refine ⟨hk_lt, ?_⟩
          have hedge_eq : (deleteVertsGraph G Z).edge ⟨(List.ofFn newCE)[i]'hi, hk_lt⟩ = G.edge j := by
            have hidx : (⟨(List.ofFn newCE)[i]'hi, hk_lt⟩ : Fin (deleteVertsGraph G Z).m) =
                (hfilter_map j (hCe_ok ⟨i, hi'⟩).1 (hCe_ok ⟨i, hi'⟩).2).choose := by
              apply Fin.ext; simp [List.getElem_ofFn, newCE]
            rw [hidx]; exact hspec.1
          change Joins ((deleteVertsGraph G Z).edge ⟨(List.ofFn newCE)[i]'hi, hk_lt⟩) _ _
          rw [hedge_eq]
          exact (hC.2.2.2.2.2 ⟨i, hi'⟩).choose_spec
      outerBoundary_verts := fun v hv => by
        rcases W.outerBoundary_verts v hv with ⟨u, hu, rfl⟩ | ⟨u, hu, v', hv', hadj, hm⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, v', hv', hadj, by simpa [hep_verts] using hm⟩
      pegs_on_boundary := W.pegs_on_boundary }

lemma toDeleteVerts_verts {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) :
    (W.toDeleteVerts hdisj).verts = W.verts := by
  ext x
  simp only [Wall.verts, Subdivision.verts, toDeleteVerts, Set.mem_ofPred_eq]
  constructor <;> rintro (h | ⟨u, hu, v, hv, hadj, hm⟩)
  · exact Or.inl h
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
        (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hu, v, hv, hadj, rfl⟩
    simp only [hex, ↓reduceDIte, pathToDeleteVerts_verts] at hm
    exact hm
  · exact Or.inl h
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
        (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hu, v, hv, hadj, rfl⟩
    simp only [hex, ↓reduceDIte, pathToDeleteVerts_verts]
    exact hm

lemma toDeleteVerts_perimeterVerts {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) (hh : 2 ≤ h) (hr : 2 ≤ r) :
    (W.toDeleteVerts hdisj).perimeterVerts = W.perimeterVerts := by
  ext x
  have hsub := elemWallOuterBoundary_subset_verts hh hr
  simp only [Wall.perimeterVerts, toDeleteVerts, Set.mem_ofPred_eq]
  constructor <;> rintro (h | ⟨u, hu, v, hv, hadj, hm⟩)
  · exact Or.inl h
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
        (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hsub hu, v, hsub hv, hadj, rfl⟩
    simp only [hex, ↓reduceDIte, pathToDeleteVerts_verts] at hm
    exact hm
  · exact Or.inl h
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
        (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hsub hu, v, hsub hv, hadj, rfl⟩
    simp only [hex, ↓reduceDIte, pathToDeleteVerts_verts]
    exact hm

lemma toDeleteVerts_corner {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) (k : Fin 4) :
    (W.toDeleteVerts hdisj).corner k = W.corner k := by
  simp [Wall.corner, toDeleteVerts]

lemma toDeleteVerts_vertMap {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) (u : ℕ) :
    (W.toDeleteVerts hdisj).subdiv.vertMap u = W.subdiv.vertMap u := by
  simp [toDeleteVerts]

lemma toDeleteVerts_edgePath_verts {G : Graph} {h r : ℕ} (W : Wall G h r) {Z : Finset ℕ}
    (hdisj : Disjoint W.verts (Z : Set ℕ)) {u v : ℕ}
    (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r) (hadj : (elemWallAdj h r).Adj u v) :
    ((W.toDeleteVerts hdisj).subdiv.edgePath s(u, v)).verts = (W.subdiv.edgePath s(u, v)).verts := by
  have hex : ∃ u' ∈ elemWallVerts h r, ∃ v' ∈ elemWallVerts h r,
      (elemWallAdj h r).Adj u' v' ∧ s(u', v') = s(u, v) := ⟨u, hu, v, hv, hadj, rfl⟩
  simp only [toDeleteVerts, hex, ↓reduceDIte, pathToDeleteVerts_verts]

lemma toDeleteVerts_edgePath_eq_of_eq {G : Graph} {h₁ r₁ h₂ r₂ : ℕ}
    (W₁ : Wall G h₁ r₁) (W₂ : Wall G h₂ r₂) {Z : Finset ℕ}
    (hdisj₁ : Disjoint W₁.verts (Z : Set ℕ)) (hdisj₂ : Disjoint W₂.verts (Z : Set ℕ))
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ ∈ elemWallVerts h₁ r₁) (hv₁ : v₁ ∈ elemWallVerts h₁ r₁) (ha₁ : (elemWallAdj h₁ r₁).Adj u₁ v₁)
    (hu₂ : u₂ ∈ elemWallVerts h₂ r₂) (hv₂ : v₂ ∈ elemWallVerts h₂ r₂) (ha₂ : (elemWallAdj h₂ r₂).Adj u₂ v₂)
    (heq : W₁.subdiv.edgePath s(u₁, v₁) = W₂.subdiv.edgePath s(u₂, v₂)) :
    (W₁.toDeleteVerts hdisj₁).subdiv.edgePath s(u₁, v₁) =
    (W₂.toDeleteVerts hdisj₂).subdiv.edgePath s(u₂, v₂) := by
  have hex₁ : ∃ u' ∈ elemWallVerts h₁ r₁, ∃ v' ∈ elemWallVerts h₁ r₁,
      (elemWallAdj h₁ r₁).Adj u' v' ∧ s(u', v') = s(u₁, v₁) := ⟨u₁, hu₁, v₁, hv₁, ha₁, rfl⟩
  have hex₂ : ∃ u' ∈ elemWallVerts h₂ r₂, ∃ v' ∈ elemWallVerts h₂ r₂,
      (elemWallAdj h₂ r₂).Adj u' v' ∧ s(u', v') = s(u₂, v₂) := ⟨u₂, hu₂, v₂, hv₂, ha₂, rfl⟩
  simp only [toDeleteVerts, hex₁, hex₂, ↓reduceDIte]
  have hcong : ∀ (P₁ P₂ : Path) (h1a h1b h2a h2b), P₁ = P₂ →
      pathToDeleteVerts (G := G) (Z := Z) P₁ h1a h1b = pathToDeleteVerts (G := G) (Z := Z) P₂ h2a h2b := by
    intro _ _ _ _ _ _ rfl; rfl
  exact hcong _ _ _ _ _ _ heq

end Wall

end

end MinorDecomp
