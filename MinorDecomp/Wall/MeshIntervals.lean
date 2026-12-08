module

public import MinorDecomp.Statement.Graph
public import MinorDecomp.Grid.Basic
public import MinorDecomp.Wall.GallaiJumps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MinorDecomp.Wram.FastArithHook

/-!
# Meshes, crossed grids, interval packing, and left-to-right linkage (`[GSW, §2.2, Lemmas 4.4–4.6]`)

This file provides the definitions and structural lemmas from Gorsky, Seweryn, and Wiederrecht,
*Polynomial bounds for the Graph Minor Structure Theorem* (`arXiv:2504.02532v1`, `[GSW]`):

* `completeGraph t`: the complete graph `K_t` on `t` vertices.
* `crossedGrid c h`: the graph `H'_{c, h}` with `c` middle crosses and `h` rows.
* `Mesh w h`, `Mesh.IsMesh`, and `MinorModel.IsControlledByMesh`: meshes and mesh control.
* `disjoint_short_intervals`: `[GSW, Lemma 4.4]` (`lem:disjoint-short-intervals`).
* `d_independent_intervals`: `[GSW, Lemma 4.5]` (`lem:d-independent-intervals`).
* `left_to_right_linkage`: `[GSW, Lemma 4.6]` (`lem:ltorlinkage`).
-/


namespace MinorDecomp

namespace Wall

@[expose] public section

/-! ## Complete graph `K_t` -/

/-- The complete simple graph `K_t` on vertices `0, …, t - 1`. -/
def completeGraph (t : ℕ) : Graph where
  n := t
  edges :=
    (List.range t).flatMap (fun i =>
      (List.range (t - (i + 1))).map (fun d => (i, i + 1 + d)))

lemma mem_completeGraph_edges_iff {t : ℕ} {e : ℕ × ℕ} :
    e ∈ (completeGraph t).edges ↔ e.1 < e.2 ∧ e.2 < t := by
  simp only [completeGraph, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, d, hd, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, by omega, e.2 - (e.1 + 1), by omega, Prod.ext rfl (by omega)⟩

lemma completeGraph_isValid (t : ℕ) : (completeGraph t).IsValid := by
  intro e he
  rw [mem_completeGraph_edges_iff] at he
  dsimp only [completeGraph]
  exact ⟨by omega, he.2⟩

/-! ## Crossed grid `H'_{c, h}` -/

/-- Vertex index of row `y` and column `x` in `H'_{c, h}` (width `3c + 1`). -/
def crossedGridVertex (c y x : ℕ) : ℕ :=
  gridVertex (3 * c + 1) y x

/-- The crossed grid `H'_{c, h}` (`[GSW, Section 4.1]`), with `3c + 1` columns (`x < 3c + 1`)
and `h` rows (`y < h`, intended for even `h = 2t ≥ 2`). Compared to the rectangular grid, vertical
edges across the middle seam `(h/2 - 1, x) — (h/2, x)` are kept only when `x % 3 = 0`, and for
each `k < c` two crossing edges `(h/2 - 1, 3k + 1) — (h/2, 3k + 2)` and
`(h/2 - 1, 3k + 2) — (h/2, 3k + 1)` are added. -/
def crossedGrid (c h : ℕ) : Graph where
  n := h * (3 * c + 1)
  edges :=
    let W := 3 * c + 1
    let mid := h / 2
    -- All horizontal edges.
    (List.range h).flatMap (fun y =>
      (List.range (W - 1)).map (fun x => (gridVertex W y x, gridVertex W y (x + 1)))) ++
    -- Non-seam vertical edges (`y + 1 ≠ mid`).
    (List.range (h - 1)).flatMap (fun y =>
      if y + 1 = mid then []
      else (List.range W).map (fun x => (gridVertex W y x, gridVertex W (y + 1) x))) ++
    -- Seam vertical bridges at `x = 3k` (`k ≤ c`) when `1 ≤ mid < h`.
    (if 1 ≤ mid ∧ mid < h then
      (List.range (c + 1)).map (fun k =>
        (gridVertex W (mid - 1) (3 * k), gridVertex W mid (3 * k)))
    else []) ++
    -- Crossing edges at `k < c` when `1 ≤ mid < h`.
    (if 1 ≤ mid ∧ mid < h then
      (List.range c).flatMap (fun k =>
        [(gridVertex W (mid - 1) (3 * k + 1), gridVertex W mid (3 * k + 2)),
         (gridVertex W (mid - 1) (3 * k + 2), gridVertex W mid (3 * k + 1))])
    else [])

lemma crossedGrid_adj_horiz {c h y x : ℕ} (hy : y < h) (hx : x + 1 < 3 * c + 1) :
    (crossedGrid c h).adj.Adj (crossedGridVertex c y x) (crossedGridVertex c y (x + 1)) := by
  refine ⟨by unfold crossedGridVertex gridVertex; omega,
    (crossedGridVertex c y x, crossedGridVertex c y (x + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossedGrid, crossedGridVertex, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range]
  left; left; left
  exact ⟨y, hy, x, by omega, rfl⟩

lemma crossedGrid_adj_vert_nonseam {c h y x : ℕ} (hy : y + 1 < h) (hne : y + 1 ≠ h / 2)
    (hx : x < 3 * c + 1) :
    (crossedGrid c h).adj.Adj (crossedGridVertex c y x) (crossedGridVertex c (y + 1) x) := by
  refine ⟨by
      unfold crossedGridVertex gridVertex
      have hlt : y * (3 * c + 1) < (y + 1) * (3 * c + 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self y) (by omega)
      exact Nat.ne_of_lt (Nat.add_lt_add_right hlt x),
    (crossedGridVertex c y x, crossedGridVertex c (y + 1) x), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossedGrid, crossedGridVertex, List.mem_append]
  left; left; right
  rw [List.mem_flatMap]
  refine ⟨y, List.mem_range.mpr (by omega), ?_⟩
  simp only [hne, ↓reduceIte, List.mem_map, List.mem_range]
  exact ⟨x, hx, rfl⟩

public lemma nodup_getElem_inj {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j :=
  (hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp heq

lemma crossedGrid_adj_seam_bridge {c t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ c) :
    (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c (t - 1) (3 * k)) (crossedGridVertex c t (3 * k)) := by
  have hmid : (2 * t) / 2 = t := by omega
  refine ⟨by
      unfold crossedGridVertex gridVertex
      have : (t - 1) * (3 * c + 1) + 3 * k < t * (3 * c + 1) + 3 * k := by
        have h1 : t = (t - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.succ_mul]
        omega
      omega,
    (crossedGridVertex c (t - 1) (3 * k), crossedGridVertex c t (3 * k)), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossedGrid, crossedGridVertex, hmid, List.mem_append]
  left; right
  have hcond : 1 ≤ t ∧ t < 2 * t := ⟨ht, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, List.mem_map, List.mem_range]
  exact ⟨k, by omega, rfl⟩

lemma crossedGrid_adj_cross1 {c t k : ℕ} (ht : 1 ≤ t) (hk : k < c) :
    (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c (t - 1) (3 * k + 1)) (crossedGridVertex c t (3 * k + 2)) := by
  have hmid : (2 * t) / 2 = t := by omega
  refine ⟨by
      unfold crossedGridVertex gridVertex
      have h1 : t = (t - 1) + 1 := by omega
      have hlt : (t - 1) * (3 * c + 1) + (3 * k + 1) < t * (3 * c + 1) + (3 * k + 2) := by
        conv_rhs => rw [h1, Nat.succ_mul]
        omega
      omega,
    (crossedGridVertex c (t - 1) (3 * k + 1), crossedGridVertex c t (3 * k + 2)), ?_,
    Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossedGrid, crossedGridVertex, hmid, List.mem_append]
  right
  have hcond : 1 ≤ t ∧ t < 2 * t := ⟨ht, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, List.mem_flatMap, List.mem_range]
  exact ⟨k, hk, by simp⟩

lemma crossedGrid_adj_cross2 {c t k : ℕ} (ht : 1 ≤ t) (hk : k < c) :
    (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c (t - 1) (3 * k + 2)) (crossedGridVertex c t (3 * k + 1)) := by
  have hmid : (2 * t) / 2 = t := by omega
  refine ⟨by
      unfold crossedGridVertex gridVertex
      have h1 : t = (t - 1) + 1 := by omega
      have hlt : (t - 1) * (3 * c + 1) + (3 * k + 2) < t * (3 * c + 1) + (3 * k + 1) := by
        conv_rhs => rw [h1, Nat.succ_mul]
        omega
      omega,
    (crossedGridVertex c (t - 1) (3 * k + 2), crossedGridVertex c t (3 * k + 1)), ?_,
    Or.inl ⟨rfl, rfl⟩⟩
  simp only [crossedGrid, crossedGridVertex, hmid, List.mem_append]
  right
  have hcond : 1 ≤ t ∧ t < 2 * t := ⟨ht, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, List.mem_flatMap, List.mem_range]
  exact ⟨k, hk, by simp⟩

/-! ## Meshes and mesh-controlled minor models (`[GSW, Section 2.2]`) -/

/-- A `(w × h)`-mesh (`[GSW, §2.2]`): a fixed choice of `w` vertical paths `vert` and `h`
horizontal paths `horiz`, together with the contiguous index intervals `[pLo i j, pHi i j]` on
`vert i` and `[qLo i j, qHi i j]` on `horiz j` giving each intersection `vert i ∩ horiz j`. -/
structure Mesh (w h : ℕ) where
  /-- The `w` vertical paths `P_0, …, P_{w-1}`. -/
  vert : Fin w → List ℕ
  /-- The `h` horizontal paths `Q_0, …, Q_{h-1}`. -/
  horiz : Fin h → List ℕ
  /-- Start index of `vert i ∩ horiz j` along `vert i`. -/
  pLo : Fin w → Fin h → ℕ
  /-- End index of `vert i ∩ horiz j` along `vert i`. -/
  pHi : Fin w → Fin h → ℕ
  /-- Start index of `vert i ∩ horiz j` along `horiz j`. -/
  qLo : Fin w → Fin h → ℕ
  /-- End index of `vert i ∩ horiz j` along `horiz j`. -/
  qHi : Fin w → Fin h → ℕ

namespace Mesh

/-- `M` is a valid `(w × h)`-mesh in `G` (`[GSW, §2.2]`):
* `vert i` are pairwise vertex-disjoint simple paths in `G`,
* `horiz j` are pairwise vertex-disjoint simple paths in `G`,
* `vert i` meets `horiz 0, …, horiz (h - 1)` in that order on the nonempty contiguous intervals
  `[pLo i j, pHi i j]`, starting in `horiz 0` and ending in `horiz (h - 1)`,
* `horiz j` meets `vert 0, …, vert (w - 1)` in that order on the nonempty contiguous intervals
  `[qLo i j, qHi i j]`, starting in `vert 0` and ending in `vert (w - 1)`. -/
def IsMesh (G : Graph) {w h : ℕ} (M : Mesh w h) : Prop :=
  (∀ i : Fin w, IsSimplePath G.adj (M.vert i) ∧ ∀ v ∈ M.vert i, v < G.n) ∧
  (∀ j : Fin h, IsSimplePath G.adj (M.horiz j) ∧ ∀ v ∈ M.horiz j, v < G.n) ∧
  (∀ i₁ i₂ : Fin w, i₁ ≠ i₂ → ∀ v ∈ M.vert i₁, v ∉ M.vert i₂) ∧
  (∀ j₁ j₂ : Fin h, j₁ ≠ j₂ → ∀ v ∈ M.horiz j₁, v ∉ M.horiz j₂) ∧
  (∀ i : Fin w, ∀ j : Fin h,
    M.pLo i j ≤ M.pHi i j ∧ M.pHi i j < (M.vert i).length ∧
    M.qLo i j ≤ M.qHi i j ∧ M.qHi i j < (M.horiz j).length) ∧
  (∀ i : Fin w, ∀ j₁ j₂ : Fin h, j₁ < j₂ → M.pHi i j₁ < M.pLo i j₂) ∧
  (∀ j : Fin h, ∀ i₁ i₂ : Fin w, i₁ < i₂ → M.qHi i₁ j < M.qLo i₂ j) ∧
  (∀ i : Fin w, ∀ hw : 0 < h, M.pLo i ⟨0, hw⟩ = 0 ∧
    M.pHi i ⟨h - 1, by omega⟩ = (M.vert i).length - 1) ∧
  (∀ j : Fin h, ∀ hw : 0 < w, M.qLo ⟨0, hw⟩ j = 0 ∧
    M.qHi ⟨w - 1, by omega⟩ j = (M.horiz j).length - 1) ∧
  (∀ i : Fin w, ∀ j : Fin h, ∀ (k : ℕ) (hk : k < (M.vert i).length),
    (M.vert i)[k]'hk ∈ M.horiz j ↔ M.pLo i j ≤ k ∧ k ≤ M.pHi i j) ∧
  (∀ i : Fin w, ∀ j : Fin h, ∀ (k : ℕ) (hk : k < (M.horiz j).length),
    (M.horiz j)[k]'hk ∈ M.vert i ↔ M.qLo i j ≤ k ∧ k ≤ M.qHi i j)

/-- The set of all vertices of a mesh `M`. -/
def verts {w h : ℕ} (M : Mesh w h) : Set ℕ :=
  {v | (∃ i : Fin w, v ∈ M.vert i) ∨ (∃ j : Fin h, v ∈ M.horiz j)}

lemma inter_nonempty {G : Graph} {w h : ℕ} {M : Mesh w h} (hM : M.IsMesh G)
    (i : Fin w) (j : Fin h) : ∃ v, v ∈ M.vert i ∧ v ∈ M.horiz j := by
  have hb := hM.2.2.2.2.1 i j
  have hk : M.pLo i j < (M.vert i).length := by omega
  refine ⟨(M.vert i)[M.pLo i j]'hk, List.getElem_mem hk, ?_⟩
  exact (hM.2.2.2.2.2.2.2.2.2.1 i j (M.pLo i j) hk).mpr ⟨le_rfl, hb.1⟩

end Mesh

/-- A minor model `φ` of `H` in `G` is *controlled* by a `(w × h)`-mesh `M` in `G` (`[GSW, §2.2]`):
`H.n ≤ min w h`, and for every `Z : Finset ℕ` with `Z.card < H.n` and every `x < H.n` whose
branch set `φ.branchSet x` is disjoint from `Z`, every `u ∈ φ.branchSet x` lies in the same
connected component of `G - Z` as every `Z`-avoiding vertical and horizontal path of `M`. -/
def IsControlledByMesh (G H : Graph) {w h : ℕ} (M : Mesh w h)
    (φ : MinorModel) : Prop :=
  H.n ≤ min w h ∧
  ∀ (Z : Finset ℕ), Z.card < H.n →
    ∀ x < H.n, ∀ (hxZ : ∀ u ∈ φ.branchSet x, u ∉ Z),
      ∀ (u : ℕ) (hu : u ∈ φ.branchSet x),
        (∀ i : Fin w, ∀ (hiZ : ∀ z ∈ M.vert i, z ∉ Z), ∀ (v : ℕ) (hv : v ∈ M.vert i),
          (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hxZ u hu⟩ ⟨v, hiZ v hv⟩) ∧
        (∀ j : Fin h, ∀ (hjZ : ∀ z ∈ M.horiz j, z ∉ Z), ∀ (v : ℕ) (hv : v ∈ M.horiz j),
          (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hxZ u hu⟩ ⟨v, hjZ v hv⟩)

/-- A vertex `v` is a *middle vertex* on the `i`-th vertical path `P_i` of a `(w × 2t)`-mesh `M`
(`t ≥ 1`) if it appears strictly between `P_i ∩ Q_{t - 1}` and `P_i ∩ Q_t` along `P_i`. -/
def Mesh.IsMiddleVertexOn {w t : ℕ} (ht : 1 ≤ t) (M : Mesh w (2 * t)) (i : Fin w) (v : ℕ) : Prop :=
  ∃ (k : ℕ) (hk : k < (M.vert i).length),
    M.pHi i ⟨t - 1, by omega⟩ < k ∧ k < M.pLo i ⟨t, by omega⟩ ∧ (M.vert i)[k]'hk = v

/-- A *middle jump* over a `(w × 2t)`-mesh `M` in `G` (`[GSW, Lemma 4.3]`): a simple path `R`
in `G` with distinct endpoints, internally disjoint from `M.verts`, whose endpoints are middle
vertices on two vertical paths `P_i, P_j` of `M` at distance `|i - j| ≥ 2`. -/
def IsMiddleJump (G : Graph) {w t : ℕ} (ht : 1 ≤ t) (M : Mesh w (2 * t)) (R : List ℕ) : Prop :=
  IsSimplePath G.adj R ∧ (∀ v ∈ R, v < G.n) ∧
  (∀ v ∈ pathInner R, v ∉ M.verts) ∧
  ∃ u v : ℕ, R.head? = some u ∧ R.getLast? = some v ∧ u ≠ v ∧
    ∃ i j : Fin w, (i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) ∧
      M.IsMiddleVertexOn ht i u ∧ M.IsMiddleVertexOn ht j v

/-- A family `ℛ` of middle jumps over a `(w × 2t)`-mesh `M` has *independent endpoints*
(`[GSW, Lemma 4.3]`): no two endpoints of distinct jumps in `ℛ` lie on the same or adjacent
vertical paths of `M`. -/
def HasIndepMiddleEndpoints {w t : ℕ} (ht : 1 ≤ t) (M : Mesh w (2 * t))
    (ℛ : Finset (List ℕ)) : Prop :=
  ∀ R₁ ∈ ℛ, ∀ R₂ ∈ ℛ, R₁ ≠ R₂ →
    ∀ u₁ ∈ pathEnds R₁, ∀ u₂ ∈ pathEnds R₂,
      ∀ i₁ i₂ : Fin w, M.IsMiddleVertexOn ht i₁ u₁ → M.IsMiddleVertexOn ht i₂ u₂ →
        i₁.1 + 2 ≤ i₂.1 ∨ i₂.1 + 2 ≤ i₁.1

/-! ## Interval lemmas (`[GSW, Lemmas 4.4 and 4.5]`) -/

/-- A closed integer interval `[lo, hi]` with `lo ≤ hi`. -/
structure IntInterval where
  /-- Left endpoint. -/
  lo : ℕ
  /-- Right endpoint. -/
  hi : ℕ
  deriving DecidableEq

/-- A set of intervals `ℐ` is `d`-independent (`[GSW, §4.2]`): for any two distinct intervals
`I, J ∈ ℐ`, every endpoint of `I` and every endpoint of `J` are at distance at least `d`. -/
def IsDIndependent (d : ℕ) (ℐ : Finset IntInterval) : Prop :=
  ∀ I ∈ ℐ, ∀ J ∈ ℐ, I ≠ J →
    (I.lo + d ≤ J.lo ∨ J.lo + d ≤ I.lo) ∧
    (I.lo + d ≤ J.hi ∨ J.hi + d ≤ I.lo) ∧
    (I.hi + d ≤ J.lo ∨ J.lo + d ≤ I.hi) ∧
    (I.hi + d ≤ J.hi ∨ J.hi + d ≤ I.hi)

/-- Two closed intervals are disjoint (`I.hi < J.lo ∨ J.hi < I.lo`). -/
def IntInterval.Disjoint (I J : IntInterval) : Prop :=
  I.hi < J.lo ∨ J.hi < I.lo

end

/-! ## Helper lemmas for paths, reachability, and mesh control -/

public lemma reachable_along_simplePath {G : Graph} {P : List ℕ} {Z : Finset ℕ}
    (hP : IsSimplePath G.adj P) (hZ : ∀ v ∈ P, v ∉ Z)
    {u v : ℕ} (hu : u ∈ P) (hv : v ∈ P) :
    (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hZ u hu⟩ ⟨v, hZ v hv⟩ := by
  have hreach0 : ∀ (k : ℕ) (hk : k < P.length),
      (G.adj.induce {a : ℕ | a ∉ Z}).Reachable
        ⟨P[0]'(List.length_pos_of_ne_nil hP.1), hZ _ (List.getElem_mem _)⟩
        ⟨P[k]'hk, hZ _ (List.getElem_mem hk)⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (G.adj.induce {a : ℕ | a ∉ Z}).Adj
          ⟨P[k]'(by omega), hZ _ (List.getElem_mem _)⟩
          ⟨P[k + 1]'hk, hZ _ (List.getElem_mem hk)⟩ := hP.2.2 k hk
      exact (ih (by omega)).trans hadj.reachable
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  exact (hreach0 i hi).symm.trans (hreach0 j hj)

public lemma reachable_in_connectedSet_avoid {G : Graph} {S : Set ℕ} {Z : Finset ℕ}
    (hS : G.IsConnectedSet S) (hZ : ∀ v ∈ S, v ∉ Z)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) :
    (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hZ u hu⟩ ⟨v, hZ v hv⟩ := by
  obtain ⟨w⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let emb : (G.adj.induce S) →g (G.adj.induce {a : ℕ | a ∉ Z}) := {
    toFun := fun x => ⟨x.1, hZ x.1 x.2⟩
    map_rel' := fun h => h
  }
  exact (w.map emb).reachable

public lemma exists_disjoint_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → List ℕ} (hdisj : ∀ a b : α, a ≠ b → ∀ v ∈ P a, v ∉ P b)
    {S : Finset α} {Z : Finset ℕ} (hcard : Z.card < S.card) :
    ∃ a ∈ S, ∀ z ∈ P a, z ∉ Z := by
  by_contra hall
  push Not at hall
  choose f hfP hfZ using fun a : {a : α // a ∈ S} => hall a.1 a.2
  have hinj : Function.Injective f := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Subtype.ext h)
    exact hdisj a b hne' (f ⟨a, ha⟩) (hfP ⟨a, ha⟩) (heq ▸ hfP ⟨b, hb⟩)
  have hsub : Finset.univ.image f ⊆ Z := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; exact hfZ a
  have hc1 : S.card = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hc2 : (Finset.univ.image f).card ≤ Z.card := Finset.card_le_card hsub
  omega

/-- Sufficient condition for mesh control: if `H.n ≤ min w h`, `φ` is a model of `H` in `G`,
`M` is a `(w × h)`-mesh in `G`, and every branch set of `φ` either intersects at least `H.n`
distinct vertical paths of `M` or intersects at least `H.n` distinct horizontal paths of `M`, then
`φ` is controlled by `M`. -/
public lemma controlled_of_hits_many_paths {G H : Graph} {w h : ℕ} {M : Mesh w h}
    {φ : MinorModel} (hφ : φ.IsModel H G) (hM : M.IsMesh G) (hle : H.n ≤ min w h)
    (hhits : ∀ x < H.n,
      (∃ S : Finset (Fin w), H.n ≤ S.card ∧ ∀ i ∈ S, ∃ v ∈ φ.branchSet x, v ∈ M.vert i) ∨
      (∃ T : Finset (Fin h), H.n ≤ T.card ∧ ∀ j ∈ T, ∃ v ∈ φ.branchSet x, v ∈ M.horiz j)) :
    IsControlledByMesh G H M φ := by
  refine ⟨hle, fun Z hZ x hx hxZ u hu => ?_⟩
  have hconn_x : G.IsConnectedSet (φ.branchSet x) := hφ.2.2.2.1 x hx
  -- Every `Z`-avoiding vertical path and every `Z`-avoiding horizontal path are mutually reachable.
  have hvh : ∀ (i : Fin w) (hiZ : ∀ z ∈ M.vert i, z ∉ Z) (v₁ : ℕ) (hv₁ : v₁ ∈ M.vert i)
      (j : Fin h) (hjZ : ∀ z ∈ M.horiz j, z ∉ Z) (v₂ : ℕ) (hv₂ : v₂ ∈ M.horiz j),
      (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨v₁, hiZ v₁ hv₁⟩ ⟨v₂, hjZ v₂ hv₂⟩ := by
    intro i hiZ v₁ hv₁ j hjZ v₂ hv₂
    obtain ⟨m, hmi, hmj⟩ := M.inter_nonempty hM i j
    exact (reachable_along_simplePath (hM.1 i).1 hiZ hv₁ hmi).trans
      (reachable_along_simplePath (hM.2.1 j).1 hjZ hmj hv₂)
  -- There exists at least one `Z`-avoiding vertical path `i*` and horizontal path `j*`.
  have hw_lt : Z.card < (Finset.univ : Finset (Fin w)).card := by simp; omega
  have hh_lt : Z.card < (Finset.univ : Finset (Fin h)).card := by simp; omega
  obtain ⟨i_star, _, hi_star⟩ := exists_disjoint_of_card_lt hM.2.2.1 hw_lt
  obtain ⟨j_star, _, hj_star⟩ := exists_disjoint_of_card_lt hM.2.2.2.1 hh_lt
  -- Connect `u` to either a `Z`-avoiding vertical path or a `Z`-avoiding horizontal path!
  have hu_to_ij :
      (∃ i₀ : Fin w, ∃ hi₀ : ∀ z ∈ M.vert i₀, z ∉ Z, ∃ u₀ : ℕ, ∃ hu₀ : u₀ ∈ M.vert i₀,
        (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hxZ u hu⟩ ⟨u₀, hi₀ u₀ hu₀⟩) ∨
      (∃ j₀ : Fin h, ∃ hj₀ : ∀ z ∈ M.horiz j₀, z ∉ Z, ∃ u₀ : ℕ, ∃ hu₀ : u₀ ∈ M.horiz j₀,
        (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hxZ u hu⟩ ⟨u₀, hj₀ u₀ hu₀⟩) := by
    rcases hhits x hx with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
    · obtain ⟨i₀, hi₀S, hi₀Z⟩ := exists_disjoint_of_card_lt hM.2.2.1 (by omega : Z.card < S.card)
      obtain ⟨u₀, hu₀B, hu₀V⟩ := hS i₀ hi₀S
      exact Or.inl ⟨i₀, hi₀Z, u₀, hu₀V, reachable_in_connectedSet_avoid hconn_x hxZ hu hu₀B⟩
    · obtain ⟨j₀, hj₀T, hj₀Z⟩ := exists_disjoint_of_card_lt hM.2.2.2.1 (by omega : Z.card < T.card)
      obtain ⟨u₀, hu₀B, hu₀H⟩ := hT j₀ hj₀T
      exact Or.inr ⟨j₀, hj₀Z, u₀, hu₀H, reachable_in_connectedSet_avoid hconn_x hxZ hu hu₀B⟩
  obtain ⟨m_star, hm_v, hm_h⟩ := M.inter_nonempty hM i_star j_star
  have hu_to_star :
      (G.adj.induce {a : ℕ | a ∉ Z}).Reachable ⟨u, hxZ u hu⟩ ⟨m_star, hi_star m_star hm_v⟩ := by
    rcases hu_to_ij with ⟨i₀, hi₀Z, u₀, hu₀V, hr⟩ | ⟨j₀, hj₀Z, u₀, hu₀H, hr⟩
    · exact hr.trans (hvh i₀ hi₀Z u₀ hu₀V j_star hj_star m_star hm_h)
    · exact hr.trans (hvh i_star hi_star m_star hm_v j₀ hj₀Z u₀ hu₀H).symm
  constructor
  · intro i hiZ v hv
    exact hu_to_star.trans (hvh i hiZ v hv j_star hj_star m_star hm_h).symm
  · intro j hjZ v hv
    exact hu_to_star.trans (hvh i_star hi_star m_star hm_v j hjZ v hv)

/-! ## Proof of Lemma 4.4 (`lem:disjoint-short-intervals`) -/

/-- Helper: in a `2`-independent set `ℐ`, at most `a / 2 + 1` intervals can have an endpoint in
`[lo, lo + a]`. -/
private lemma card_endpoints_in_interval_le {ℐ : Finset IntInterval}
    (hind : IsDIndependent 2 ℐ) (lo a : ℕ) :
    (ℐ.filter (fun I => (lo ≤ I.lo ∧ I.lo ≤ lo + a) ∨ (lo ≤ I.hi ∧ I.hi ≤ lo + a))).card ≤
      a / 2 + 1 := by
  let S := ℐ.filter (fun I => (lo ≤ I.lo ∧ I.lo ≤ lo + a) ∨ (lo ≤ I.hi ∧ I.hi ≤ lo + a))
  have hex : ∀ I : {I // I ∈ S}, ∃ p : ℕ, (p = I.1.lo ∨ p = I.1.hi) ∧ lo ≤ p ∧ p ≤ lo + a := by
    intro ⟨I, hI⟩
    rcases (Finset.mem_filter.mp hI).2 with h | h
    · exact ⟨I.lo, Or.inl rfl, h⟩
    · exact ⟨I.hi, Or.inr rfl, h⟩
  choose p hp_end hp_lo hp_hi using hex
  let bucket : {I // I ∈ S} → Fin (a / 2 + 1) := fun I => ⟨(p I - lo) / 2, by
    have h1 := hp_lo I; have h2 := hp_hi I; omega⟩
  have hinj : Function.Injective bucket := by
    intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ heq
    by_contra hne
    have hne' : I₁ ≠ I₂ := fun h => hne (Subtype.ext h)
    have hdiv : (p ⟨I₁, hI₁⟩ - lo) / 2 = (p ⟨I₂, hI₂⟩ - lo) / 2 := congrArg Fin.val heq
    have h1l := hp_lo ⟨I₁, hI₁⟩
    have h2l := hp_lo ⟨I₂, hI₂⟩
    have hdist := hind I₁ (Finset.mem_filter.mp hI₁).1 I₂ (Finset.mem_filter.mp hI₂).1 hne'
    rcases hp_end ⟨I₁, hI₁⟩ with h1 | h1 <;> rcases hp_end ⟨I₂, hI₂⟩ with h2 | h2
    · dsimp only at h1 h2; rw [h1, h2] at hdiv; rw [h1] at h1l; rw [h2] at h2l; rcases hdist.1 with h | h <;> omega
    · dsimp only at h1 h2; rw [h1, h2] at hdiv; rw [h1] at h1l; rw [h2] at h2l; rcases hdist.2.1 with h | h <;> omega
    · dsimp only at h1 h2; rw [h1, h2] at hdiv; rw [h1] at h1l; rw [h2] at h2l; rcases hdist.2.2.1 with h | h <;> omega
    · dsimp only at h1 h2; rw [h1, h2] at hdiv; rw [h1] at h1l; rw [h2] at h2l; rcases hdist.2.2.2 with h | h <;> omega
  have hcard : S.card = (Finset.univ.image bucket).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  calc S.card = (Finset.univ.image bucket).card := hcard
    _ ≤ (Finset.univ : Finset (Fin (a / 2 + 1))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = a / 2 + 1 := by simp

/-- **Lemma 4.4 (`[GSW]`, `lem:disjoint-short-intervals`):**
Let `k ≥ 1`, `ℓ ≥ 4`, and let `ℐ` be a `2`-independent set of intervals with
`2 * |ℐ| ≥ ℓ * (k - 1) + 2` (equivalently `|ℐ| ≥ ℓ(k - 1)/2 + 1`) such that every `[i, j] ∈ ℐ`
satisfies `2 ≤ j - i ≤ ℓ` (with `i ≤ j`). Then `ℐ` contains `k` pairwise disjoint intervals. -/
public theorem disjoint_short_intervals {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 4 ≤ ℓ)
    {ℐ : Finset IntInterval} (hind : IsDIndependent 2 ℐ)
    (hshort : ∀ I ∈ ℐ, I.lo + 2 ≤ I.hi ∧ I.hi ≤ I.lo + ℓ)
    (hcard : ℓ * (k - 1) + 2 ≤ 2 * ℐ.card) :
    ∃ ℐ' ⊆ ℐ, ℐ'.card = k ∧ ∀ I ∈ ℐ', ∀ J ∈ ℐ', I ≠ J → I.Disjoint J := by
  classical
  induction k generalizing ℐ with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hpos : 0 < ℐ.card := by omega
      obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
      refine ⟨{I}, Finset.singleton_subset_iff.mpr hI, Finset.card_singleton I, ?_⟩
      intro A hA B hB hne
      rw [Finset.mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hne
    · have hk_ge : 1 ≤ k := by omega
      have hne_ℐ : ℐ.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `[i, j] ∈ ℐ` with smallest left endpoint `i`.
      obtain ⟨I₀, hI₀, hI₀_min⟩ := ℐ.exists_min_image IntInterval.lo hne_ℐ
      let ℐ₀ := ℐ.filter (fun J => I₀.Disjoint J)
      let ℐ₁ := ℐ.filter (fun J => ¬ I₀.Disjoint J)
      have hpart : ℐ₀.card + ℐ₁.card = ℐ.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext J; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      -- Every `J ∈ ℐ₁ \ {I₀}` has `I₀.lo + 2 ≤ J.lo ≤ I₀.hi - 2`!
      have hℐ₁_sub : ℐ₁.erase I₀ ⊆
          ℐ.filter (fun J => (I₀.lo + 2 ≤ J.lo ∧ J.lo ≤ I₀.lo + 2 + (ℓ - 4)) ∨
                             (I₀.lo + 2 ≤ J.hi ∧ J.hi ≤ I₀.lo + 2 + (ℓ - 4))) := by
        intro J hJ
        have hJne : J ≠ I₀ := Finset.ne_of_mem_erase hJ
        have hJ1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ)
        have hJ_in : J ∈ ℐ := hJ1.1
        have hJ_not_disj : ¬ (I₀.hi < J.lo ∨ J.hi < I₀.lo) := hJ1.2
        have hlo_le : I₀.lo ≤ J.lo := hI₀_min J hJ_in
        have hd := hind I₀ hI₀ J hJ_in hJne.symm
        have hI₀s := hshort I₀ hI₀
        have hJs := hshort J hJ_in
        refine Finset.mem_filter.mpr ⟨hJ_in, Or.inl ⟨?_, ?_⟩⟩
        · rcases hd.1 with h | h <;> omega
        · rcases hd.2.2.1 with h | h <;> omega
      have hℐ₁_erase_le : (ℐ₁.erase I₀).card ≤ (ℓ - 4) / 2 + 1 :=
        (Finset.card_le_card hℐ₁_sub).trans (card_endpoints_in_interval_le hind (I₀.lo + 2) (ℓ - 4))
      have hI₀_in_ℐ₁ : I₀ ∈ ℐ₁ := by
        refine Finset.mem_filter.mpr ⟨hI₀, ?_⟩
        intro hd; rcases hd with h | h <;> have := (hshort I₀ hI₀).1 <;> omega
      have hℐ₁_le : 2 * ℐ₁.card ≤ ℓ := by
        have hce := Finset.card_erase_add_one hI₀_in_ℐ₁
        omega
      have hℐ₀_card : ℓ * (k - 1) + 2 ≤ 2 * ℐ₀.card := by
        have hmul : ℓ * k = ℓ * (k - 1) + ℓ := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.mul_succ]
        simp only [Nat.add_sub_cancel] at hcard
        omega
      have hℐ₀_sub : ℐ₀ ⊆ ℐ := Finset.filter_subset _ _
      have hind₀ : IsDIndependent 2 ℐ₀ := fun A hA B hB => hind A (hℐ₀_sub hA) B (hℐ₀_sub hB)
      have hshort₀ : ∀ I ∈ ℐ₀, I.lo + 2 ≤ I.hi ∧ I.hi ≤ I.lo + ℓ := fun I hI => hshort I (hℐ₀_sub hI)
      obtain ⟨ℐ', hℐ'_sub, hℐ'_card, hℐ'_disj⟩ := ih hk_ge hind₀ hshort₀ hℐ₀_card
      have hI₀_not_in : I₀ ∉ ℐ' := fun hm => by
        have hdisj := (Finset.mem_filter.mp (hℐ'_sub hm)).2
        rcases hdisj with h | h <;> have := (hshort I₀ hI₀).1 <;> omega
      refine ⟨insert I₀ ℐ', Finset.insert_subset hI₀ (hℐ'_sub.trans hℐ₀_sub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hI₀_not_in, hℐ'_card]
      · intro A hA B hB hne
        rw [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA' <;> rcases hB with rfl | hB'
        · exact absurd rfl hne
        · exact (Finset.mem_filter.mp (hℐ'_sub hB')).2
        · have hd := (Finset.mem_filter.mp (hℐ'_sub hA')).2
          rcases hd with h | h
          · exact Or.inr h
          · exact Or.inl h
        · exact hℐ'_disj A hA' B hB' hne

/-! ## Proof of Lemma 4.5 (`lem:d-independent-intervals`) -/

/-- **Lemma 4.5 (`[GSW]`, `lem:d-independent-intervals`):**
Let `k ≥ 1`, `d ≥ 1`, and let `ℐ` be a `2`-independent set of intervals (each with `lo ≤ hi`)
with `2 * |ℐ| ≥ (3d - 1) * (k - 1) + 2` (equivalently `|ℐ| ≥ (3d - 1)(k - 1)/2 + 1`). Then there
exists a `d`-independent subset `ℐ' ⊆ ℐ` with `|ℐ'| = k`. -/
public theorem d_independent_intervals {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {ℐ : Finset IntInterval} (hind : IsDIndependent 2 ℐ)
    (hvalid : ∀ I ∈ ℐ, I.lo ≤ I.hi)
    (hcard : (3 * d - 1) * (k - 1) + 2 ≤ 2 * ℐ.card) :
    ∃ ℐ' ⊆ ℐ, ℐ'.card = k ∧ IsDIndependent d ℐ' := by
  by_cases hd2 : d ≤ 2
  · -- For `d = 1` or `d = 2`, any `k`-element subset of `ℐ` is already `d`-independent!
    have hk_le : k ≤ ℐ.card := by
      have : 2 * (k - 1) ≤ (3 * d - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨ℐ', hsub, hc⟩ := Finset.exists_subset_card_eq hk_le
    refine ⟨ℐ', hsub, hc, fun A hA B hB hne => ?_⟩
    have h2 := hind A (hsub hA) B (hsub hB) hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h2.1 with h | h <;> [left; right] <;> omega
    · rcases h2.2.1 with h | h <;> [left; right] <;> omega
    · rcases h2.2.2.1 with h | h <;> [left; right] <;> omega
    · rcases h2.2.2.2 with h | h <;> [left; right] <;> omega
  have hd3 : 3 ≤ d := by omega
  induction k generalizing ℐ with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨I, hI⟩ := Finset.card_pos.mp (by omega : 0 < ℐ.card)
      refine ⟨{I}, Finset.singleton_subset_iff.mpr hI, Finset.card_singleton I, ?_⟩
      intro A hA B hB hne
      rw [Finset.mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hne
    · have hk_ge : 1 ≤ k := by omega
      have hne_ℐ : ℐ.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨I₀, hI₀, hI₀_min⟩ := ℐ.exists_min_image IntInterval.lo hne_ℐ
      let IndepWith (J : IntInterval) : Prop :=
        I₀ ≠ J ∧
        (I₀.lo + d ≤ J.lo ∨ J.lo + d ≤ I₀.lo) ∧
        (I₀.lo + d ≤ J.hi ∨ J.hi + d ≤ I₀.lo) ∧
        (I₀.hi + d ≤ J.lo ∨ J.lo + d ≤ I₀.hi) ∧
        (I₀.hi + d ≤ J.hi ∨ J.hi + d ≤ I₀.hi)
      classical
      let ℐ₀ := ℐ.filter IndepWith
      let ℐ₁ := ℐ.filter (fun J => ¬ IndepWith J)
      have hpart : ℐ₀.card + ℐ₁.card = ℐ.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext J; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      -- Every `J ∈ ℐ₁ \ {I₀}` has an endpoint in one of the three length-`(d - 3)` intervals:
      -- `[I₀.lo + 2, I₀.lo + d - 1]`, `[I₀.hi - (d - 1), I₀.hi - 2]`, `[I₀.hi + 2, I₀.hi + d - 1]`.
      let B₁ := ℐ.filter (fun J => (I₀.lo + 2 ≤ J.lo ∧ J.lo ≤ I₀.lo + 2 + (d - 3)) ∨
                                   (I₀.lo + 2 ≤ J.hi ∧ J.hi ≤ I₀.lo + 2 + (d - 3)))
      let B₂ := ℐ.filter (fun J =>
        (I₀.hi + 1 - d ≤ J.lo ∧ J.lo ≤ I₀.hi + 1 - d + (d - 3)) ∨
        (I₀.hi + 1 - d ≤ J.hi ∧ J.hi ≤ I₀.hi + 1 - d + (d - 3)))
      let B₃ := ℐ.filter (fun J => (I₀.hi + 2 ≤ J.lo ∧ J.lo ≤ I₀.hi + 2 + (d - 3)) ∨
                                   (I₀.hi + 2 ≤ J.hi ∧ J.hi ≤ I₀.hi + 2 + (d - 3)))
      have hℐ₁_sub : ℐ₁.erase I₀ ⊆ B₁ ∪ B₂ ∪ B₃ := by
        intro J hJ
        have hJne : J ≠ I₀ := Finset.ne_of_mem_erase hJ
        have hJ1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ)
        have hJ_in : J ∈ ℐ := hJ1.1
        have hnot : ¬ IndepWith J := hJ1.2
        have hlo_le : I₀.lo ≤ J.lo := hI₀_min J hJ_in
        have h2 := hind I₀ hI₀ J hJ_in hJne.symm
        have hI₀v := hvalid I₀ hI₀
        have hJv := hvalid J hJ_in
        -- By `hnot` and `I₀ ≠ J`, one of the four distance-`d` inequalities fails!
        have hfail : ¬(I₀.lo + d ≤ J.lo ∨ J.lo + d ≤ I₀.lo) ∨
                     ¬(I₀.lo + d ≤ J.hi ∨ J.hi + d ≤ I₀.lo) ∨
                     ¬(I₀.hi + d ≤ J.lo ∨ J.lo + d ≤ I₀.hi) ∨
                     ¬(I₀.hi + d ≤ J.hi ∨ J.hi + d ≤ I₀.hi) := by
          by_contra hok; push Not at hok
          exact hnot ⟨hJne.symm, hok.1, hok.2.1, hok.2.2.1, hok.2.2.2⟩
        rcases hfail with hf | hf | hf | hf
        · -- `J.lo ∈ [I₀.lo + 2, I₀.lo + d - 1]` → `J ∈ B₁`!
          apply Finset.mem_union_left; apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hJ_in, Or.inl ⟨?_, ?_⟩⟩
          · rcases h2.1 with h | h <;> omega
          · omega
        · -- `J.hi ∈ [I₀.lo + 2, I₀.lo + d - 1]` → `J ∈ B₁`!
          apply Finset.mem_union_left; apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hJ_in, Or.inr ⟨?_, ?_⟩⟩
          · rcases h2.2.1 with h | h <;> omega
          · omega
        · -- `J.lo` within `< d` of `I₀.hi` (and at distance `≥ 2` from `I₀.hi`) → `B₂` or `B₃`!
          rcases h2.2.2.1 with h | h
          · apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hJ_in, Or.inl ⟨by omega, by omega⟩⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hJ_in, Or.inl ⟨by omega, by omega⟩⟩
        · -- `J.hi` within `< d` of `I₀.hi` → `B₂` or `B₃`!
          rcases h2.2.2.2 with h | h
          · apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hJ_in, Or.inr ⟨by omega, by omega⟩⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hJ_in, Or.inr ⟨by omega, by omega⟩⟩
      have hB₁ : B₁.card ≤ (d - 3) / 2 + 1 := card_endpoints_in_interval_le hind _ (d - 3)
      have hB₂ : B₂.card ≤ (d - 3) / 2 + 1 := card_endpoints_in_interval_le hind _ (d - 3)
      have hB₃ : B₃.card ≤ (d - 3) / 2 + 1 := card_endpoints_in_interval_le hind _ (d - 3)
      have hI₀_in_ℐ₁ : I₀ ∈ ℐ₁ := Finset.mem_filter.mpr ⟨hI₀, fun h => h.1 rfl⟩
      have hℐ₁_le : 2 * ℐ₁.card ≤ 3 * d - 1 := by
        have h1 : (ℐ₁.erase I₀).card ≤ B₁.card + B₂.card + B₃.card :=
          (Finset.card_le_card hℐ₁_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hce := Finset.card_erase_add_one hI₀_in_ℐ₁
        omega
      have hℐ₀_card : (3 * d - 1) * (k - 1) + 2 ≤ 2 * ℐ₀.card := by
        have hmul : (3 * d - 1) * k = (3 * d - 1) * (k - 1) + (3 * d - 1) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.mul_succ]
        simp only [Nat.add_sub_cancel] at hcard
        omega
      have hℐ₀_sub : ℐ₀ ⊆ ℐ := Finset.filter_subset _ _
      obtain ⟨ℐ', hℐ'_sub, hℐ'_card, hℐ'_ind⟩ := ih hk_ge
        (fun A hA B hB => hind A (hℐ₀_sub hA) B (hℐ₀_sub hB))
        (fun I hI => hvalid I (hℐ₀_sub hI)) hℐ₀_card
      have hI₀_not_in : I₀ ∉ ℐ' := fun hm => (Finset.mem_filter.mp (hℐ'_sub hm)).2.1 rfl
      refine ⟨insert I₀ ℐ', Finset.insert_subset hI₀ (hℐ'_sub.trans hℐ₀_sub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hI₀_not_in, hℐ'_card]
      · intro A hA B hB hne
        rw [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA' <;> rcases hB with rfl | hB'
        · exact absurd rfl hne
        · exact (Finset.mem_filter.mp (hℐ'_sub hB')).2.2
        · have hi := (Finset.mem_filter.mp (hℐ'_sub hA')).2.2
          exact ⟨hi.1.symm, hi.2.2.1.symm, hi.2.1.symm, hi.2.2.2.symm⟩
        · exact hℐ'_ind A hA' B hB' hne

/-! ## Proof of Lemma 4.6 (`lem:ltorlinkage`) -/

/-- Slice `L[a .. b]` (inclusive, `a ≤ b < L.length`) as a list. -/
@[expose] public def listSlice (L : List ℕ) (a b : ℕ) : List ℕ :=
  (L.drop a).take (b + 1 - a)

public lemma listSlice_length {L : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (listSlice L a b).length = b + 1 - a := by
  simp only [listSlice, List.length_take, List.length_drop]
  omega

public lemma listSlice_getElem {L : List ℕ} {a b k : ℕ} (hk : k < (listSlice L a b).length) :
    (listSlice L a b)[k]'hk = L[a + k]'(by
      simp only [listSlice, List.length_take, List.length_drop] at hk; omega) := by
  simp only [listSlice, List.getElem_take, List.getElem_drop]

public lemma mem_listSlice_iff {L : List ℕ} {a b v : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    v ∈ listSlice L a b ↔ ∃ (k : ℕ) (hk : k < L.length), a ≤ k ∧ k ≤ b ∧ L[k]'hk = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [listSlice_getElem hd]
    have hlen := listSlice_length hab hb
    exact ⟨a + d, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, hk, hak, hkb, rfl⟩
    refine ⟨k - a, by rw [listSlice_length hab hb]; omega, ?_⟩
    rw [listSlice_getElem]
    congr 1; omega

public lemma listSlice_head? {L : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (listSlice L a b).head? = some (L[a]'(by omega)) := by
  rw [List.head?_eq_getElem?]
  have hlen : 0 < (listSlice L a b).length := by rw [listSlice_length hab hb]; omega
  rw [List.getElem?_eq_getElem hlen, listSlice_getElem hlen]
  simp

public lemma listSlice_getLast? {L : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (listSlice L a b).getLast? = some (L[b]'hb) := by
  have hlen := listSlice_length hab hb
  have hne : listSlice L a b ≠ [] := by intro h; simp [h] at hlen; omega
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem, listSlice_getElem]
  congr 2; omega

public lemma isSimplePath_listSlice {G : SimpleGraph ℕ} {L : List ℕ} {a b : ℕ}
    (hL : IsSimplePath G L) (hab : a ≤ b) (hb : b < L.length) :
    IsSimplePath G (listSlice L a b) := by
  have hlen := listSlice_length hab hb
  refine ⟨by intro h; simp [h] at hlen; omega,
    (hL.2.1.sublist (List.drop_sublist a L)).sublist (List.take_sublist _ _), ?_⟩
  intro k hk
  rw [listSlice_getElem (by omega), listSlice_getElem hk]
  have hstep : a + (k + 1) = (a + k) + 1 := by omega
  simp only [hstep]
  exact hL.2.2 (a + k) (by omega)

/-- Reversing the vertical order of a mesh (`Q_j ↦ Q_{h - 1 - j}`, `P_i ↦ (P_i).reverse`). -/
private def Mesh.flipVert {w h : ℕ} (M : Mesh w h) : Mesh w h where
  vert := fun i => (M.vert i).reverse
  horiz := fun j => M.horiz ⟨h - 1 - j.1, by omega⟩
  pLo := fun i j => (M.vert i).length - 1 - M.pHi i ⟨h - 1 - j.1, by omega⟩
  pHi := fun i j => (M.vert i).length - 1 - M.pLo i ⟨h - 1 - j.1, by omega⟩
  qLo := fun i j => M.qLo i ⟨h - 1 - j.1, by omega⟩
  qHi := fun i j => M.qHi i ⟨h - 1 - j.1, by omega⟩

private lemma isSimplePath_reverse' {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : IsSimplePath G P) : IsSimplePath G P.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 := hP.2.2 (P.length - 1 - (i + 1)) (by omega)
  have hidx : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
  simpa only [hidx] using h2.symm

private lemma Mesh.flipVert_isMesh {G : Graph} {w h : ℕ} {M : Mesh w h} (hM : M.IsMesh G) :
    M.flipVert.IsMesh G := by
  rcases hM with ⟨hV, hH, hVd, hHd, hB, hPord, hQord, hPend, hQend, hPmem, hQmem⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨isSimplePath_reverse' (hV i).1, fun v hv => (hV i).2 v (List.mem_reverse.mp hv)⟩
  · intro j; exact hH ⟨h - 1 - j.1, by omega⟩
  · intro i₁ i₂ hne v hv₁ hv₂
    exact hVd i₁ i₂ hne v (List.mem_reverse.mp hv₁) (List.mem_reverse.mp hv₂)
  · intro j₁ j₂ hne v hv₁ hv₂
    exact hHd ⟨h - 1 - j₁.1, by omega⟩ ⟨h - 1 - j₂.1, by omega⟩
      (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) v hv₁ hv₂
  · intro i j
    have hb := hB i ⟨h - 1 - j.1, by omega⟩
    simp only [Mesh.flipVert, List.length_reverse]
    exact ⟨by omega, by omega, hb.2.2.1, hb.2.2.2⟩
  · intro i j₁ j₂ hlt
    have hlt' : (⟨h - 1 - j₂.1, by omega⟩ : Fin h) < ⟨h - 1 - j₁.1, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have h1 := hPord i _ _ hlt'
    have hb1 := hB i ⟨h - 1 - j₁.1, by omega⟩
    have hb2 := hB i ⟨h - 1 - j₂.1, by omega⟩
    simp only [Mesh.flipVert]; omega
  · intro j i₁ i₂ hlt; exact hQord ⟨h - 1 - j.1, by omega⟩ i₁ i₂ hlt
  · intro i hh
    have he := hPend i hh
    have hb0 := hB i ⟨0, hh⟩
    have hbl := hB i ⟨h - 1, by omega⟩
    simp only [Mesh.flipVert, List.length_reverse]
    have h0 : (⟨h - 1 - 0, by omega⟩ : Fin h) = ⟨h - 1, by omega⟩ := Fin.ext (by simp)
    have h1 : (⟨h - 1 - (h - 1), by omega⟩ : Fin h) = ⟨0, hh⟩ := Fin.ext (by dsimp; omega)
    rw [h0, h1, he.1, he.2]
    exact ⟨by omega, by omega⟩
  · intro j hw; exact hQend ⟨h - 1 - j.1, by omega⟩ hw
  · intro i j k hk
    simp only [Mesh.flipVert, List.length_reverse] at hk ⊢
    rw [List.getElem_reverse]
    rw [hPmem i ⟨h - 1 - j.1, by omega⟩ ((M.vert i).length - 1 - k) (by omega)]
    have hb := hB i ⟨h - 1 - j.1, by omega⟩
    omega
  · intro i j k hk
    simp only [Mesh.flipVert, List.mem_reverse]
    exact hQmem i ⟨h - 1 - j.1, by omega⟩ k hk

/-- Internal version of Lemma 4.6 for `j' ≥ j''`, returning paths `S_a` (`a : Fin t`) that start
at `(M.horiz (j'+a))[M.qLo 0 (j'+a)]` and end at `(M.horiz (j''+a))[M.qLo (w-1) (j''+a)]`,
using only vertical paths `P_{a+1}` (never `P_0` or `P_{w-1}` vertically), and touching `P_0`
only in `P_0 ∩ Q_{j'+a}` and `P_{w-1}` only at their last vertex in `P_{w-1} ∩ Q_{j''+a}`. -/
private lemma left_to_right_linkage_ge {G : Graph} {w t : ℕ} (ht : 1 ≤ t) (hw : t + 2 ≤ w)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    {j' j'' : ℕ} (hj' : j' ≤ t) (hj'' : j'' ≤ t) (hge : j'' ≤ j') :
    ∃ S : Fin t → List ℕ,
      (∀ a : Fin t, IsSimplePath G.adj (S a)) ∧
      (∀ a b : Fin t, a ≠ b → ∀ v ∈ S a, v ∉ S b) ∧
      (∀ a : Fin t,
        let r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
        let r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
        (S a).head? = some ((M.horiz r₁)[M.qLo ⟨0, by omega⟩ r₁]'(by
          have := hM.2.2.2.2.1 ⟨0, by omega⟩ r₁; omega)) ∧
        (S a).getLast? = some ((M.horiz r₂)[M.qLo ⟨w - 1, by omega⟩ r₂]'(by
          have := hM.2.2.2.2.1 ⟨w - 1, by omega⟩ r₂; omega)) ∧
        (∀ v ∈ S a, v ∈ M.horiz r₁ ∨ v ∈ M.vert ⟨a.1 + 1, by omega⟩ ∨ v ∈ M.horiz r₂) ∧
        (∀ v ∈ M.vert ⟨0, by omega⟩, v ∈ S a ↔ v ∈ M.horiz r₁) ∧
        (∀ v ∈ M.vert ⟨w - 1, by omega⟩, v ∈ S a ↔
          v = (M.horiz r₂)[M.qLo ⟨w - 1, by omega⟩ r₂]'(by
            have := hM.2.2.2.2.1 ⟨w - 1, by omega⟩ r₂; omega)) ∧
        (∀ i : Fin w, ∃ v ∈ S a, v ∈ M.vert i)) := by
  rcases hM with ⟨hV, hH, hVd, hHd, hB, hPord, hQord, hPend, hQend, hPmem, hQmem⟩
  -- For each `a : Fin t`:
  -- If `j' = j''`, take `listSlice (M.horiz r₁) 0 (M.qLo (w-1) r₁)`.
  -- If `j'' < j'`, splice:
  --   prefix `A_a`: `M.horiz r₁` on `[0 .. M.qLo (a+1) r₁]` (ends at `v₁ ∈ P_{a+1} ∩ Q_{r₁}`),
  --   middle `B_a`: `(listSlice (M.vert (a+1)) k₂ k₁).reverse` from `v₁ = P_{a+1}[k₁]` down to
  --                 `v₂ = P_{a+1}[k₂] = Q_{r₂}[qHi (a+1) r₂]`,
  --   suffix `C_a`: `M.horiz r₂` on `[M.qHi (a+1) r₂ .. M.qLo (w-1) r₂]`.
  by_cases heq : j' = j''
  · subst heq
    let S : Fin t → List ℕ := fun a =>
      let r : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      listSlice (M.horiz r) (M.qLo ⟨0, by omega⟩ r) (M.qLo ⟨w - 1, by omega⟩ r)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro a
      let r : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      have hord : M.qLo ⟨0, by omega⟩ r ≤ M.qLo ⟨w - 1, by omega⟩ r := by
        have h1 := hB ⟨0, by omega⟩ r
        have h2 := hQord r ⟨0, by omega⟩ ⟨w - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
        omega
      have hlt : M.qLo ⟨w - 1, by omega⟩ r < (M.horiz r).length := by
        have := hB ⟨w - 1, by omega⟩ r; omega
      exact isSimplePath_listSlice (hH r).1 hord hlt
    · intro a b hne v hva hvb
      let ra : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      let rb : Fin (2 * t) := ⟨j' + b.1, by omega⟩
      have hva' : v ∈ M.horiz ra := List.mem_of_mem_drop (List.mem_of_mem_take hva)
      have hvb' : v ∈ M.horiz rb := List.mem_of_mem_drop (List.mem_of_mem_take hvb)
      exact hHd ra rb (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [ra, rb] at this; omega))) v hva' hvb'
    · intro a
      let r : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      have hord : M.qLo ⟨0, by omega⟩ r ≤ M.qLo ⟨w - 1, by omega⟩ r := by
        have h1 := hB ⟨0, by omega⟩ r
        have h2 := hQord r ⟨0, by omega⟩ ⟨w - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
        omega
      have hlt : M.qLo ⟨w - 1, by omega⟩ r < (M.horiz r).length := by
        have := hB ⟨w - 1, by omega⟩ r; omega
      refine ⟨listSlice_head? hord hlt, listSlice_getLast? hord hlt,
        fun v hv => Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take hv)), ?_, ?_, ?_⟩
      · intro v hv0
        rw [mem_listSlice_iff hord hlt]
        constructor
        · rintro ⟨k, hk, _, _, rfl⟩; exact List.getElem_mem hk
        · intro hvr
          rcases List.mem_iff_getElem.mp hvr with ⟨k, hk, rfl⟩
          have hk_rng := (hQmem ⟨0, by omega⟩ r k hk).mp hv0
          have hqord := hQord r ⟨0, by omega⟩ ⟨w - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
          exact ⟨k, hk, hk_rng.1, by omega, rfl⟩
      · intro v hvw
        rw [mem_listSlice_iff hord hlt]
        constructor
        · rintro ⟨k, hk, _, hle, rfl⟩
          have hk_rng := (hQmem ⟨w - 1, by omega⟩ r k hk).mp hvw
          have hkeq : k = M.qLo ⟨w - 1, by omega⟩ r := by omega
          congr 1
        · rintro rfl
          exact ⟨M.qLo ⟨w - 1, by omega⟩ r, hlt, hord, le_rfl, rfl⟩
      · intro i
        have hi_lt : M.qLo i r < (M.horiz r).length := by have := hB i r; omega
        refine ⟨(M.horiz r)[M.qLo i r]'hi_lt, ?_, (hQmem i r _ hi_lt).mpr ⟨le_rfl, (hB i r).2.2.1⟩⟩
        rw [mem_listSlice_iff hord hlt]
        have hlo : M.qLo ⟨0, by omega⟩ r ≤ M.qLo i r := by
          by_cases hi0 : i.1 = 0
          · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]
          · have h1 := hB ⟨0, by omega⟩ r
            have h2 := hQord r ⟨0, by omega⟩ i (by show (0 : ℕ) < i.1; omega)
            omega
        have hhi : M.qLo i r ≤ M.qLo ⟨w - 1, by omega⟩ r := by
          by_cases hil : i.1 = w - 1
          · have heq : i = ⟨w - 1, by omega⟩ := Fin.ext hil; rw [heq]
          · have h1 := hB i r
            have h2 := hQord r i ⟨w - 1, by omega⟩ (by show i.1 < w - 1; omega)
            omega
        exact ⟨M.qLo i r, hi_lt, hlo, hhi, rfl⟩
  · -- Strict case `j'' < j'`!
    have hlt_j : j'' < j' := by omega
    -- For each `a : Fin t`, find the indices `k₁, k₂` of `v₁, v₂` on `M.vert (a+1)`.
    have hex_k : ∀ a : Fin t,
        let r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
        let r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
        let col : Fin w := ⟨a.1 + 1, by omega⟩
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ < (M.vert col).length) (hk₂ : k₂ < (M.vert col).length),
          M.pLo col r₁ ≤ k₁ ∧ k₁ ≤ M.pHi col r₁ ∧
          M.pLo col r₂ ≤ k₂ ∧ k₂ ≤ M.pHi col r₂ ∧
          (M.vert col)[k₁]'hk₁ = (M.horiz r₁)[M.qLo col r₁]'(by have := hB col r₁; omega) ∧
          (M.vert col)[k₂]'hk₂ = (M.horiz r₂)[M.qHi col r₂]'(by have := hB col r₂; omega) := by
      intro a
      let r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      let r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
      let col : Fin w := ⟨a.1 + 1, by omega⟩
      have hv₁_in : (M.horiz r₁)[M.qLo col r₁]'(by have := hB col r₁; omega) ∈ M.vert col :=
        (hQmem col r₁ _ _).mpr ⟨le_rfl, (hB col r₁).2.2.1⟩
      have hv₂_in : (M.horiz r₂)[M.qHi col r₂]'(by have := hB col r₂; omega) ∈ M.vert col :=
        (hQmem col r₂ _ _).mpr ⟨(hB col r₂).2.2.1, le_rfl⟩
      rcases List.mem_iff_getElem.mp hv₁_in with ⟨k₁, hk₁, heq₁⟩
      rcases List.mem_iff_getElem.mp hv₂_in with ⟨k₂, hk₂, heq₂⟩
      have h1 := (hPmem col r₁ k₁ hk₁).mp (heq₁ ▸ List.getElem_mem _)
      have h2 := (hPmem col r₂ k₂ hk₂).mp (heq₂ ▸ List.getElem_mem _)
      exact ⟨k₁, k₂, hk₁, hk₂, h1.1, h1.2, h2.1, h2.2, heq₁, heq₂⟩
    choose k₁ k₂ hk₁ hk₂ hk₁_lo hk₁_hi hk₂_lo hk₂_hi hk₁_eq hk₂_eq using hex_k
    let A : Fin t → List ℕ := fun a =>
      let r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      let col : Fin w := ⟨a.1 + 1, by omega⟩
      listSlice (M.horiz r₁) (M.qLo ⟨0, by omega⟩ r₁) (M.qLo col r₁)
    let B_mid : Fin t → List ℕ := fun a =>
      let col : Fin w := ⟨a.1 + 1, by omega⟩
      (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse
    let C : Fin t → List ℕ := fun a =>
      let r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
      let col : Fin w := ⟨a.1 + 1, by omega⟩
      listSlice (M.horiz r₂) (M.qHi col r₂) (M.qLo ⟨w - 1, by omega⟩ r₂)
    -- Join `A a`, `(B_mid a).tail`, `(C a).tail` (dropping the single duplicated junction vertex at each splice!).
    let S : Fin t → List ℕ := fun a => A a ++ (B_mid a).tail ++ (C a).tail
    -- Helper bounds for each `a : Fin t`.
    have hk2_lt_k1 : ∀ a : Fin t, k₂ a < k₁ a := fun a => by
      have := hPord ⟨a.1 + 1, by omega⟩ ⟨j'' + a.1, by omega⟩ ⟨j' + a.1, by omega⟩
        (by simp [Fin.lt_def]; omega)
      have := hk₂_hi a; have := hk₁_lo a; omega
    have hA_ord : ∀ a : Fin t, M.qLo ⟨0, by omega⟩ ⟨j' + a.1, by omega⟩ <
        M.qLo ⟨a.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩ := fun a => by
      have h1 := hB ⟨0, by omega⟩ ⟨j' + a.1, by omega⟩
      have h2 := hQord ⟨j' + a.1, by omega⟩ ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩
        (by show (0 : ℕ) < a.1 + 1; omega)
      omega
    have hC_ord : ∀ a : Fin t, M.qHi ⟨a.1 + 1, by omega⟩ ⟨j'' + a.1, by omega⟩ <
        M.qLo ⟨w - 1, by omega⟩ ⟨j'' + a.1, by omega⟩ := fun a =>
      hQord ⟨j'' + a.1, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨w - 1, by omega⟩
        (by show a.1 + 1 < w - 1; omega)
    -- Helper: splicing two simple paths `X` and `Y` whose only common vertex is `X.getLast? = Y.head?`.
    have hsplice : ∀ {X Y : List ℕ} {z : ℕ},
        IsSimplePath G.adj X → IsSimplePath G.adj Y →
        X.getLast? = some z → Y.head? = some z →
        (∀ v ∈ X, v ∈ Y → v = z) →
        IsSimplePath G.adj (X ++ Y.tail) ∧
          (X ++ Y.tail).head? = X.head? ∧
          (X ++ Y.tail).getLast? = Y.getLast? ∧
          (∀ v, v ∈ X ++ Y.tail ↔ v ∈ X ∨ v ∈ Y) := by
      intro X Y z hX hY hXl hYh hinter
      cases Y with
      | nil => simp at hYh
      | cons y₀ ys =>
        simp only [List.head?_cons, Option.some.injEq] at hYh
        subst y₀
        simp only [List.tail_cons]
        have hdisj_Xys : ∀ v ∈ X, v ∉ ys := fun v hvX hvys => by
          have hvz : v = z := hinter v hvX (List.mem_cons_of_mem _ hvys)
          subst hvz
          exact (List.nodup_cons.mp hY.2.1).1 hvys
        have hnd : (X ++ ys).Nodup :=
          List.nodup_append.mpr ⟨hX.2.1, (List.nodup_cons.mp hY.2.1).2,
            fun u huX v hvys heq => hdisj_Xys u huX (heq ▸ hvys)⟩
        have hne : X ++ ys ≠ [] := by intro h; exact hX.1 (List.append_eq_nil_iff.mp h).1
        have hchain : ∀ (i : ℕ) (hi : i + 1 < (X ++ ys).length),
            G.adj.Adj (X ++ ys)[i] (X ++ ys)[i + 1] := by
          intro i hi
          rw [List.length_append] at hi
          by_cases h1 : i + 1 < X.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hX.2.2 i h1
          · by_cases h2 : i < X.length
            · have hi_eq : i = X.length - 1 := by omega
              rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
              have hx_last : X[i]'h2 = z := by
                have hgl : X.getLast? = some (X[X.length - 1]'(by omega)) := by
                  rw [List.getLast?_eq_getLast_of_ne_nil hX.1, List.getLast_eq_getElem]
                have := Option.some.inj (hgl.symm.trans hXl)
                simpa [hi_eq] using this
              have hidx0 : i + 1 - X.length = 0 := by omega
              rw [hx_last]
              have hy0 : G.adj.Adj ((z :: ys)[0]'(by simp)) ((z :: ys)[1]'(by simp; omega)) :=
                hY.2.2 0 (by simp; omega)
              simpa [hidx0] using hy0
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hadj := hY.2.2 (i - X.length + 1) (by simp; omega)
              have he2 : i + 1 - X.length = (i - X.length) + 1 := by omega
              simpa [he2] using hadj
        refine ⟨⟨hne, hnd, hchain⟩, by rw [List.head?_append, List.head?_eq_some_head hX.1]; rfl, ?_, ?_⟩
        · cases ys with
          | nil => simpa using hXl
          | cons y₁ ys' =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
        · intro v
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl (by
                have hgl := List.getLast?_eq_getLast_of_ne_nil hX.1
                rw [hXl] at hgl
                exact Option.some.inj hgl ▸ List.getLast_mem hX.1)
            · exact Or.inr h
    -- Characterize membership and path properties of `S a`.
    have hS_props : ∀ a : Fin t,
        IsSimplePath G.adj (S a) ∧
        (S a).head? = (A a).head? ∧
        (S a).getLast? = (C a).getLast? ∧
        (∀ v, v ∈ S a ↔ v ∈ A a ∨ v ∈ B_mid a ∨ v ∈ C a) := by
      intro a
      dsimp only [S, A, B_mid, C]
      set r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      set r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
      set col : Fin w := ⟨a.1 + 1, by omega⟩
      obtain ⟨_, _, hqLo_cr₁, hqHi_cr₁⟩ := hB col r₁
      obtain ⟨_, _, hqLo_cr₂, hqHi_cr₂⟩ := hB col r₂
      obtain ⟨_, _, hqLo_wr₂, hqHi_wr₂⟩ := hB ⟨w - 1, by omega⟩ r₂
      have hA_ord_a : M.qLo ⟨0, by omega⟩ r₁ < M.qLo col r₁ := hA_ord a
      have hC_ord_a : M.qHi col r₂ < M.qLo ⟨w - 1, by omega⟩ r₂ := hC_ord a
      have hA_p : IsSimplePath G.adj (listSlice (M.horiz r₁) (M.qLo ⟨0, by omega⟩ r₁) (M.qLo col r₁)) :=
        isSimplePath_listSlice (hH r₁).1 (le_of_lt hA_ord_a) (by omega)
      have hB_p : IsSimplePath G.adj (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse :=
        isSimplePath_reverse' (isSimplePath_listSlice (hV col).1 (le_of_lt (hk2_lt_k1 a)) (hk₁ a))
      have hC_p : IsSimplePath G.adj (listSlice (M.horiz r₂) (M.qHi col r₂) (M.qLo ⟨w - 1, by omega⟩ r₂)) :=
        isSimplePath_listSlice (hH r₂).1 (le_of_lt hC_ord_a) (by omega)
      have hAl : (listSlice (M.horiz r₁) (M.qLo ⟨0, by omega⟩ r₁) (M.qLo col r₁)).getLast? =
          some ((M.horiz r₁)[M.qLo col r₁]'(by omega)) :=
        listSlice_getLast? (le_of_lt hA_ord_a) (by omega)
      have hBh : (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse.head? =
          some ((M.horiz r₁)[M.qLo col r₁]'(by omega)) := by
        rw [List.head?_reverse, listSlice_getLast? (le_of_lt (hk2_lt_k1 a)) (hk₁ a), hk₁_eq a]
      have hBl : (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse.getLast? =
          some ((M.horiz r₂)[M.qHi col r₂]'(by omega)) := by
        rw [List.getLast?_reverse, listSlice_head? (le_of_lt (hk2_lt_k1 a)) (hk₁ a), hk₂_eq a]
      have hCh : (listSlice (M.horiz r₂) (M.qHi col r₂) (M.qLo ⟨w - 1, by omega⟩ r₂)).head? =
          some ((M.horiz r₂)[M.qHi col r₂]'(by omega)) :=
        listSlice_head? (le_of_lt hC_ord_a) (by omega)
      have hAB_inter : ∀ v ∈ listSlice (M.horiz r₁) (M.qLo ⟨0, by omega⟩ r₁) (M.qLo col r₁),
          v ∈ (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse →
          v = (M.horiz r₁)[M.qLo col r₁]'(by omega) := by
        intro v hvA hvB
        rw [mem_listSlice_iff (le_of_lt hA_ord_a) (by omega)] at hvA
        rcases hvA with ⟨k, hk, _, hkle, rfl⟩
        have hvV : (M.horiz r₁)[k]'hk ∈ M.vert col :=
          List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hvB))
        have hk_rng := (hQmem col r₁ k hk).mp hvV
        have hkeq : k = M.qLo col r₁ := by omega
        congr 1
      obtain ⟨hAB_p, hAB_h, hAB_l, hAB_mem⟩ := hsplice hA_p hB_p hAl hBh hAB_inter
      have hABC_inter : ∀ v ∈ listSlice (M.horiz r₁) (M.qLo ⟨0, by omega⟩ r₁) (M.qLo col r₁) ++
            (listSlice (M.vert col) (k₂ a) (k₁ a)).reverse.tail,
          v ∈ listSlice (M.horiz r₂) (M.qHi col r₂) (M.qLo ⟨w - 1, by omega⟩ r₂) →
          v = (M.horiz r₂)[M.qHi col r₂]'(by omega) := by
        intro v hvAB hvC
        rcases (hAB_mem v).mp hvAB with hvA | hvB
        · have hv1 : v ∈ M.horiz r₁ := List.mem_of_mem_drop (List.mem_of_mem_take hvA)
          have hv2 : v ∈ M.horiz r₂ := List.mem_of_mem_drop (List.mem_of_mem_take hvC)
          exact absurd hv2 (hHd r₁ r₂ (fun h => by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega) v hv1)
        · rw [mem_listSlice_iff (le_of_lt hC_ord_a) (by omega)] at hvC
          rcases hvC with ⟨k, hk, hge_k, _, rfl⟩
          have hvV : (M.horiz r₂)[k]'hk ∈ M.vert col :=
            List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hvB))
          have hk_rng := (hQmem col r₂ k hk).mp hvV
          have hkeq : k = M.qHi col r₂ := by omega
          congr 1
      obtain ⟨hS_p, hS_h, hS_l, hS_mem⟩ := hsplice hAB_p hC_p (hAB_l.trans hBl) hCh hABC_inter
      refine ⟨hS_p, hS_h.trans hAB_h, hS_l, fun v => ?_⟩
      rw [hS_mem, hAB_mem, or_assoc]
    -- Now prove pairwise disjointness of `S a` and `S b` (`a ≠ b`), WLOG `a < b`!
    have hS_disj_lt : ∀ a b : Fin t, a.1 < b.1 → ∀ v ∈ S a, v ∉ S b := by
      intro a b hab v hva hvb
      rcases ((hS_props a).2.2.2 v).mp hva with hAa | hBa | hCa <;>
      rcases ((hS_props b).2.2.2 v).mp hvb with hAb | hBb | hCb
      · -- `A a` vs `A b`: different rows `j' + a < j' + b`.
        exact hHd ⟨j' + a.1, by omega⟩ ⟨j' + b.1, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) v
          (List.mem_of_mem_drop (List.mem_of_mem_take hAa))
          (List.mem_of_mem_drop (List.mem_of_mem_take hAb))
      · -- `A a` (on `Q_{j'+a}`, idx `≤ qLo (a+1)`) vs `B_mid b` (on `P_{b+1}`): `a+1 < b+1`!
        rw [mem_listSlice_iff (le_of_lt (hA_ord a)) (by have := hB ⟨a.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩; omega)] at hAa
        rcases hAa with ⟨k, hk, _, hkle, rfl⟩
        have hvV : (M.horiz ⟨j' + a.1, by omega⟩)[k]'hk ∈ M.vert ⟨b.1 + 1, by omega⟩ :=
          List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hBb))
        have hk_rng := (hQmem ⟨b.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩ k hk).mp hvV
        have hqord := hQord ⟨j' + a.1, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
          (by show a.1 + 1 < b.1 + 1; omega)
        have hba := hB ⟨a.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩
        omega
      · -- `A a` (idx `≤ qLo (a+1)`) vs `C b` (idx `≥ qHi (b+1)`): if same row `j'+a = j''+b`, `qLo (a+1) < qHi (b+1)`!
        by_cases hr : j' + a.1 = j'' + b.1
        · have heqr : (⟨j' + a.1, by omega⟩ : Fin (2 * t)) = ⟨j'' + b.1, by omega⟩ := Fin.ext hr
          rw [mem_listSlice_iff (le_of_lt (hA_ord a)) (by have := hB ⟨a.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩; omega)] at hAa
          rw [mem_listSlice_iff (le_of_lt (hC_ord b)) (by have := hB ⟨w - 1, by omega⟩ ⟨j'' + b.1, by omega⟩; omega)] at hCb
          rcases hAa with ⟨ka, hka, _, hka_le, rfl⟩
          rcases hCb with ⟨kb, hkb, hkb_ge, _, heqv⟩
          have hka_eq : ka = kb := by
            have hcast : ∀ {r₁ r₂ : Fin (2 * t)} (he : r₁ = r₂) (k : ℕ) (hk : k < (M.horiz r₁).length),
                (M.horiz r₂)[k]'(he ▸ hk) = (M.horiz r₁)[k]'hk := by
              intro r₁ r₂ he; subst he; intro _ _; rfl
            have h1 : (M.horiz ⟨j'' + b.1, by omega⟩)[ka]'(heqr ▸ hka) =
                (M.horiz ⟨j'' + b.1, by omega⟩)[kb]'hkb :=
              (hcast heqr ka hka).trans heqv.symm
            exact nodup_getElem_inj (hH ⟨j'' + b.1, by omega⟩).1.2.1 (heqr ▸ hka) hkb h1
          have hqord := hQord ⟨j'' + b.1, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
            (by show a.1 + 1 < b.1 + 1; omega)
          have hba := hB ⟨a.1 + 1, by omega⟩ ⟨j'' + b.1, by omega⟩
          have hbb := hB ⟨b.1 + 1, by omega⟩ ⟨j'' + b.1, by omega⟩
          rw [heqr] at hka_le
          omega
        · exact hHd ⟨j' + a.1, by omega⟩ ⟨j'' + b.1, by omega⟩
            (fun h => hr (congrArg Fin.val h)) v
            (List.mem_of_mem_drop (List.mem_of_mem_take hAa))
            (List.mem_of_mem_drop (List.mem_of_mem_take hCb))
      · -- `B_mid a` (on `P_{a+1}`, rows `[j''+a .. j'+a]`) vs `A b` (on `Q_{j'+b}`): `j'+a < j'+b`!
        rw [List.mem_reverse, mem_listSlice_iff (le_of_lt (hk2_lt_k1 a)) (hk₁ a)] at hBa
        rcases hBa with ⟨k, hk, _, hkle, rfl⟩
        have hvH : (M.vert ⟨a.1 + 1, by omega⟩)[k]'hk ∈ M.horiz ⟨j' + b.1, by omega⟩ :=
          List.mem_of_mem_drop (List.mem_of_mem_take hAb)
        have hk_rng := (hPmem ⟨a.1 + 1, by omega⟩ ⟨j' + b.1, by omega⟩ k hk).mp hvH
        have hpord := hPord ⟨a.1 + 1, by omega⟩ ⟨j' + a.1, by omega⟩ ⟨j' + b.1, by omega⟩
          (by show j' + a.1 < j' + b.1; omega)
        have := hk₁_hi a
        omega
      · -- `B_mid a` vs `B_mid b`: different vertical paths `P_{a+1}` vs `P_{b+1}`!
        exact hVd ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) v
          (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hBa)))
          (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hBb)))
      · -- `B_mid a` vs `C b`: `C b` is on `Q_{j''+b}` at idx `≥ qHi (b+1)`, cannot meet `P_{a+1}`!
        rw [mem_listSlice_iff (le_of_lt (hC_ord b)) (by have := hB ⟨w - 1, by omega⟩ ⟨j'' + b.1, by omega⟩; omega)] at hCb
        rcases hCb with ⟨k, hk, hkge, _, rfl⟩
        have hvV : (M.horiz ⟨j'' + b.1, by omega⟩)[k]'hk ∈ M.vert ⟨a.1 + 1, by omega⟩ :=
          List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hBa))
        have hk_rng := (hQmem ⟨a.1 + 1, by omega⟩ ⟨j'' + b.1, by omega⟩ k hk).mp hvV
        have hqord := hQord ⟨j'' + b.1, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
          (by show a.1 + 1 < b.1 + 1; omega)
        have hbb := hB ⟨b.1 + 1, by omega⟩ ⟨j'' + b.1, by omega⟩
        omega
      · -- `C a` (on `Q_{j''+a}`) vs `A b` (on `Q_{j'+b}`): `j'' + a < j' + b`!
        exact hHd ⟨j'' + a.1, by omega⟩ ⟨j' + b.1, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) v
          (List.mem_of_mem_drop (List.mem_of_mem_take hCa))
          (List.mem_of_mem_drop (List.mem_of_mem_take hAb))
      · -- `C a` (on `Q_{j''+a}`) vs `B_mid b` (on `P_{b+1}`, rows `[j''+b .. j'+b]`): `j''+a < j''+b`!
        rw [List.mem_reverse, mem_listSlice_iff (le_of_lt (hk2_lt_k1 b)) (hk₁ b)] at hBb
        rcases hBb with ⟨k, hk, hkge, _, rfl⟩
        have hvH : (M.vert ⟨b.1 + 1, by omega⟩)[k]'hk ∈ M.horiz ⟨j'' + a.1, by omega⟩ :=
          List.mem_of_mem_drop (List.mem_of_mem_take hCa)
        have hk_rng := (hPmem ⟨b.1 + 1, by omega⟩ ⟨j'' + a.1, by omega⟩ k hk).mp hvH
        have hpord := hPord ⟨b.1 + 1, by omega⟩ ⟨j'' + a.1, by omega⟩ ⟨j'' + b.1, by omega⟩
          (by show j'' + a.1 < j'' + b.1; omega)
        have := hk₂_lo b
        omega
      · -- `C a` vs `C b`: different rows `j'' + a < j'' + b`!
        exact hHd ⟨j'' + a.1, by omega⟩ ⟨j'' + b.1, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) v
          (List.mem_of_mem_drop (List.mem_of_mem_take hCa))
          (List.mem_of_mem_drop (List.mem_of_mem_take hCb))
    refine ⟨S, fun a => (hS_props a).1, ?_, ?_⟩
    · intro a b hne v hva hvb
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hS_disj_lt a b hlt v hva hvb
      · exact hS_disj_lt b a hgt v hvb hva
    · intro a
      have hAp := (hS_props a)
      dsimp only [A, B_mid, C] at hAp
      set r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
      set r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
      set col : Fin w := ⟨a.1 + 1, by omega⟩
      obtain ⟨_, _, hqLo_cr₁, hqHi_cr₁⟩ := hB col r₁
      obtain ⟨_, _, hqLo_cr₂, hqHi_cr₂⟩ := hB col r₂
      obtain ⟨_, _, hqLo_wr₂, hqHi_wr₂⟩ := hB ⟨w - 1, by omega⟩ r₂
      have hA_ord_a : M.qLo ⟨0, by omega⟩ r₁ < M.qLo col r₁ := hA_ord a
      have hC_ord_a : M.qHi col r₂ < M.qLo ⟨w - 1, by omega⟩ r₂ := hC_ord a
      refine ⟨hAp.2.1.trans (listSlice_head? (le_of_lt hA_ord_a) (by omega)),
        hAp.2.2.1.trans (listSlice_getLast? (le_of_lt hC_ord_a) (by omega)),
        ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases (hAp.2.2.2 v).mp hv with h | h | h
        · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))
        · exact Or.inr (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp h))))
        · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
      · intro v hv0
        rw [hAp.2.2.2]
        constructor
        · rintro (hA_m | hB_m | hC_m)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hA_m)
          · exact absurd (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hB_m)))
              (hVd ⟨0, by omega⟩ col (by intro h; have := congrArg Fin.val h; dsimp [col] at this; omega) v hv0)
          · rw [mem_listSlice_iff (le_of_lt hC_ord_a) (by omega)] at hC_m
            rcases hC_m with ⟨k, hk, hkge, _, rfl⟩
            have hk_rng := (hQmem ⟨0, by omega⟩ r₂ k hk).mp hv0
            have hqord := hQord r₂ ⟨0, by omega⟩ col (by show (0 : ℕ) < a.1 + 1; omega)
            omega
        · intro hvr₁
          left
          rw [mem_listSlice_iff (le_of_lt hA_ord_a) (by omega)]
          rcases List.mem_iff_getElem.mp hvr₁ with ⟨k, hk, rfl⟩
          have hk_rng := (hQmem ⟨0, by omega⟩ r₁ k hk).mp hv0
          have hqord := hQord r₁ ⟨0, by omega⟩ col (by show (0 : ℕ) < a.1 + 1; omega)
          exact ⟨k, hk, hk_rng.1, by omega, rfl⟩
      · intro v hvw
        rw [hAp.2.2.2]
        constructor
        · rintro (hA_m | hB_m | hC_m)
          · rw [mem_listSlice_iff (le_of_lt hA_ord_a) (by omega)] at hA_m
            rcases hA_m with ⟨k, hk, _, hkle, rfl⟩
            have hk_rng := (hQmem ⟨w - 1, by omega⟩ r₁ k hk).mp hvw
            have hqord := hQord r₁ col ⟨w - 1, by omega⟩ (by show a.1 + 1 < w - 1; omega)
            omega
          · exact absurd (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hB_m)))
              (hVd ⟨w - 1, by omega⟩ col (by intro h; have := congrArg Fin.val h; dsimp [col] at this; omega) v hvw)
          · rw [mem_listSlice_iff (le_of_lt hC_ord_a) (by omega)] at hC_m
            rcases hC_m with ⟨k, hk, _, hkle, rfl⟩
            have hk_rng := (hQmem ⟨w - 1, by omega⟩ r₂ k hk).mp hvw
            have hkeq : k = M.qLo ⟨w - 1, by omega⟩ r₂ := by omega
            congr 1
        · rintro rfl
          right; right
          rw [mem_listSlice_iff (le_of_lt hC_ord_a) (by omega)]
          exact ⟨M.qLo ⟨w - 1, by omega⟩ r₂, by omega, le_of_lt hC_ord_a, le_rfl, rfl⟩
      · intro i
        by_cases hi : i.1 ≤ a.1 + 1
        · have hi_lt : M.qLo i r₁ < (M.horiz r₁).length := by have := hB i r₁; omega
          refine ⟨(M.horiz r₁)[M.qLo i r₁]'hi_lt, (hAp.2.2.2 _).mpr (Or.inl ?_),
            (hQmem i r₁ _ hi_lt).mpr ⟨le_rfl, (hB i r₁).2.2.1⟩⟩
          rw [mem_listSlice_iff (le_of_lt hA_ord_a) (by omega)]
          have hlo : M.qLo ⟨0, by omega⟩ r₁ ≤ M.qLo i r₁ := by
            by_cases hi0 : i.1 = 0
            · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]
            · have h1 := hB ⟨0, by omega⟩ r₁
              have h2 := hQord r₁ ⟨0, by omega⟩ i (by show (0 : ℕ) < i.1; omega)
              omega
          have hhi : M.qLo i r₁ ≤ M.qLo col r₁ := by
            by_cases hie : i.1 = a.1 + 1
            · have heq : i = col := Fin.ext hie; rw [heq]
            · have h1 := hB i r₁
              have h2 := hQord r₁ i col (by show i.1 < a.1 + 1; omega)
              omega
          exact ⟨M.qLo i r₁, hi_lt, hlo, hhi, rfl⟩
        · have hi_lt : M.qLo i r₂ < (M.horiz r₂).length := by have := hB i r₂; omega
          refine ⟨(M.horiz r₂)[M.qLo i r₂]'hi_lt, (hAp.2.2.2 _).mpr (Or.inr (Or.inr ?_)),
            (hQmem i r₂ _ hi_lt).mpr ⟨le_rfl, (hB i r₂).2.2.1⟩⟩
          rw [mem_listSlice_iff (le_of_lt hC_ord_a) (by omega)]
          have hlo : M.qHi col r₂ ≤ M.qLo i r₂ :=
            le_of_lt (hQord r₂ col i (by show a.1 + 1 < i.1; omega))
          have hhi : M.qLo i r₂ ≤ M.qLo ⟨w - 1, by omega⟩ r₂ := by
            by_cases hil : i.1 = w - 1
            · have heq : i = ⟨w - 1, by omega⟩ := Fin.ext hil; rw [heq]
            · have h1 := hB i r₂
              have h2 := hQord r₂ i ⟨w - 1, by omega⟩ (by show i.1 < w - 1; omega)
              omega
          exact ⟨M.qLo i r₂, hi_lt, hlo, hhi, rfl⟩

/-- **Lemma 4.6 (`[GSW]`, `lem:ltorlinkage`):**
Let `w, t ≥ 1` with `w ≥ t + 2`, let `M` be a `(w × 2t)`-mesh in `G` with vertical paths
`P_0, …, P_{w-1}` and horizontal paths `Q_0, …, Q_{2t-1}`, and let `j', j'' ≤ t`. Then there
exist `t` pairwise vertex-disjoint paths `S_0, …, S_{t-1}` in `M` such that each `S_a` has its
first endpoint at `(Q_{j'+a})[qLo 0 (j'+a)] ∈ P_0 ∩ Q_{j'+a}` and its last endpoint at
`(Q_{j''+a})[qLo (w-1) (j''+a)] ∈ P_{w-1} ∩ Q_{j''+a}`, meets `P_0` only inside `P_0 ∩ Q_{j'+a}`
and `P_{w-1}` only at its last endpoint, and intersects every vertical path `P_i` of `M`. -/
public theorem left_to_right_linkage {G : Graph} {w t : ℕ} (ht : 1 ≤ t) (hw : t + 2 ≤ w)
    {M : Mesh w (2 * t)} (hM : M.IsMesh G)
    {j' j'' : ℕ} (hj' : j' ≤ t) (hj'' : j'' ≤ t) :
    ∃ S : Fin t → List ℕ,
      (∀ a : Fin t, IsSimplePath G.adj (S a)) ∧
      (∀ a b : Fin t, a ≠ b → ∀ v ∈ S a, v ∉ S b) ∧
      (∀ a : Fin t,
        let r₁ : Fin (2 * t) := ⟨j' + a.1, by omega⟩
        let r₂ : Fin (2 * t) := ⟨j'' + a.1, by omega⟩
        (S a).head? = some ((M.horiz r₁)[M.qLo ⟨0, by omega⟩ r₁]'(by
          have := hM.2.2.2.2.1 ⟨0, by omega⟩ r₁; omega)) ∧
        (S a).getLast? = some ((M.horiz r₂)[M.qLo ⟨w - 1, by omega⟩ r₂]'(by
          have := hM.2.2.2.2.1 ⟨w - 1, by omega⟩ r₂; omega)) ∧
        (∀ v ∈ S a, v ∈ M.verts) ∧
        (∀ v ∈ M.vert ⟨0, by omega⟩, v ∈ S a ↔ v ∈ M.horiz r₁) ∧
        (∀ v ∈ M.vert ⟨w - 1, by omega⟩, v ∈ S a ↔
          v = (M.horiz r₂)[M.qLo ⟨w - 1, by omega⟩ r₂]'(by
            have := hM.2.2.2.2.1 ⟨w - 1, by omega⟩ r₂; omega)) ∧
        (∀ i : Fin w, ∃ v ∈ S a, v ∈ M.vert i)) := by
  by_cases hge : j'' ≤ j'
  · obtain ⟨S, hSp, hSd, hSrest⟩ := left_to_right_linkage_ge ht hw hM hj' hj'' hge
    refine ⟨S, hSp, hSd, fun a => ?_⟩
    obtain ⟨hh, hl, hmem, hv0, hvw, hhit⟩ := hSrest a
    refine ⟨hh, hl, fun v hv => ?_, hv0, hvw, hhit⟩
    rcases hmem v hv with h | h | h
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  · -- Flip `M` vertically: `t - j'' ≤ t - j'`, and reverse index `a ↦ t - 1 - a`!
    have hM' := M.flipVert_isMesh hM
    obtain ⟨S'', hSp'', hSd'', hSrest''⟩ := left_to_right_linkage_ge ht hw hM'
      (j' := t - j') (j'' := t - j'') (by omega) (by omega) (by omega)
    let S : Fin t → List ℕ := fun a => S'' ⟨t - 1 - a.1, by omega⟩
    refine ⟨S, fun a => hSp'' _, ?_, ?_⟩
    · intro a b hne v hva hvb
      exact hSd'' ⟨t - 1 - a.1, by omega⟩ ⟨t - 1 - b.1, by omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) v hva hvb
    · intro a
      obtain ⟨hh, hl, hmem, hv0, hvw, hhit⟩ := hSrest'' ⟨t - 1 - a.1, by omega⟩
      have heq1 : (⟨2 * t - 1 - (t - j' + (t - 1 - a.1)), by omega⟩ : Fin (2 * t)) =
          ⟨j' + a.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨2 * t - 1 - (t - j'' + (t - 1 - a.1)), by omega⟩ : Fin (2 * t)) =
          ⟨j'' + a.1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [Mesh.flipVert, heq1, heq2, List.mem_reverse] at hh hl hmem hv0 hvw hhit
      refine ⟨hh, hl, fun v hv => ?_, hv0, hvw, hhit⟩
      rcases hmem v hv with h | h | h
      · exact Or.inr ⟨_, h⟩
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩


end Wall

end MinorDecomp
