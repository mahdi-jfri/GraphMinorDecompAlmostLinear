module

public import MinorDecomp.Statement.Surface
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Specification of the linear-time planarity test with an embedding

This file fixes the mathematical and word-RAM specification (`planaritySpec`) of the
deterministic linear-time planarity test (Brandes, *The Left-Right Planarity Test*, 2009),
used in Lemma 8.3 ("Drawing small pieces as stars") of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time*.

## Input layout

The input is a simple graph `G : Graph` (`G.IsSimple`) given by three incidence arrays
(`incArrays o nb ed G`):

* `incOffsets G` at `o` (length `G.n + 1`): prefix sums of vertex degrees, with entry `G.n` equal
  to `2 * G.m`;
* `incNbrs G` at `nb` (length `2 * G.m`): the neighbouring vertex of each incidence;
* `incEdges G` at `ed` (length `2 * G.m`): the edge number `j < G.m` of each incidence.

For each vertex `u < G.n`, the slice `start u .. start (u + 1) - 1` lists `(v, j)` for every edge
`j` incident to `u`, in input order.

## Output layout

The procedure takes `(o, nb, ed, n, m, h)` together with `planaritySpace n m` zero-initialized
scratch/output words at `h`. It preserves `incArrays o nb ed G` and returns `v ∈ {0, 1}`:

* `v = 0`: `¬ G.EmbedsIn 2 True` (no embedding of `G` in the sphere exists).
* `v = 1`: `h` holds a `RotationSystem` `R` (`rotSystem h R`) of a connected supergraph `G'` of `G`
  (`R.Contains G`) with `R.IsSphereEmbedding` (its orientable combinatorial map is closed with
  `eulerChar = 2`), which implies `G.EmbedsIn 2 True` (`RotationSystem.IsSphereEmbedding.embedsIn`).
  Edges added to connect components (or to ensure at least one edge when `G.n ≤ 1`) are marked
  `false` in `R.isOrig`.

The memory layout of `rotSystem h R` is a 6-word header at `h` storing
`[n', m', pEnds, pOrig, pOff, pRot]`, where:
* `pEnds` stores the `2 * m'` endpoint words `u₀, v₀, u₁, v₁, …` (`edgeCells R.ends`),
* `pOrig` stores `m'` words (`1` for original edges of `G`, `0` for added edges),
* `pOff` stores `n' + 1` prefix-sum offsets of the vertex rotation lists,
* `pRot` stores the `2 * m'` dart indices `R.rot.flatten`, where dart `2 * e` leaves `(ends e).1`
  and dart `2 * e + 1` leaves `(ends e).2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

/-! ## Input incidence arrays -/

/-- The incidences of `G` at vertex `u`: pairs `(neighbour, edgeId)` in input order.
For a simple graph, every edge `j = (a, b)` has `a ≠ b` and contributes `(b, j)` to `a` and
`(a, j)` to `b`. -/
def incidences (G : Graph) (u : ℕ) : List (ℕ × ℕ) :=
  G.edges.zipIdx.filterMap fun p =>
    if p.1.1 = u then some (p.1.2, p.2)
    else if p.1.2 = u then some (p.1.1, p.2)
    else none

/-- The neighbour list of vertex `u` in input order. -/
def incNbrList (G : Graph) (u : ℕ) : List ℕ :=
  (incidences G u).map Prod.fst

/-- The incident edge-id list of vertex `u` in input order. -/
def incEdgeList (G : Graph) (u : ℕ) : List ℕ :=
  (incidences G u).map Prod.snd

/-- The offset array of `G`'s incidences (length `G.n + 1`). -/
def incOffsets (G : Graph) : List ℕ :=
  offsets G.n (incNbrList G)

/-- The flattened neighbour array of `G`'s incidences (length `2 * G.m` for simple `G`). -/
def incNbrs (G : Graph) : List ℕ :=
  targets G.n (incNbrList G)

/-- The flattened edge-id array of `G`'s incidences (length `2 * G.m` for simple `G`). -/
def incEdges (G : Graph) : List ℕ :=
  targets G.n (incEdgeList G)

/-- Separation-logic assertion owning the three incidence arrays of `G` at `o`, `nb`, and `ed`. -/
def incArrays (o nb ed : ℕ) (G : Graph) : Assn :=
  Assn.list o (incOffsets G) * Assn.list nb (incNbrs G) * Assn.list ed (incEdges G)

theorem length_incNbrList (G : Graph) (u : ℕ) :
    (incNbrList G u).length = (incidences G u).length := by
  simp [incNbrList]

theorem length_incEdgeList (G : Graph) (u : ℕ) :
    (incEdgeList G u).length = (incidences G u).length := by
  simp [incEdgeList]

theorem start_incEdgeList (G : Graph) (u : ℕ) :
    start (incEdgeList G) u = start (incNbrList G) u := by
  simp [start, length_incEdgeList, length_incNbrList]

theorem length_incOffsets (G : Graph) : (incOffsets G).length = G.n + 1 :=
  length_offsets G.n (incNbrList G)

theorem length_incEdges_eq_incNbrs (G : Graph) : (incEdges G).length = (incNbrs G).length := by
  simp [incEdges, incNbrs, length_targets, start_incEdgeList]

/-- Membership characterization for `incidences G u` when `G` is simple. -/
theorem mem_incidences_iff {G : Graph} (hG : G.IsSimple) {u v j : ℕ} :
    (v, j) ∈ incidences G u ↔
      ∃ hj : j < G.m, Joins (G.edge ⟨j, hj⟩) u v := by
  simp only [incidences, List.mem_filterMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨e, k⟩, hget, hsome⟩
    dsimp only at hget hsome
    have ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hget
    have hkm : k < G.m := hk
    have hge : G.edge ⟨k, hkm⟩ = e := he
    split_ifs at hsome with h1 h2
    · injection hsome with hpair
      have hv : e.2 = v := congrArg Prod.fst hpair
      have hj : k = j := congrArg Prod.snd hpair
      subst hj
      exact ⟨hkm, Or.inl ⟨by rw [hge]; exact h1, by rw [hge]; exact hv⟩⟩
    · injection hsome with hpair
      have hv : e.1 = v := congrArg Prod.fst hpair
      have hj : k = j := congrArg Prod.snd hpair
      subst hj
      exact ⟨hkm, Or.inr ⟨by rw [hge]; exact hv, by rw [hge]; exact h2⟩⟩
  · rintro ⟨hj, hjoins⟩
    have hj' : j < G.edges.length := hj
    refine ⟨(G.edge ⟨j, hj⟩, j), ?_, ?_⟩
    · exact List.getElem?_eq_getElem hj'
    · dsimp only
      have hne : (G.edge ⟨j, hj⟩).1 ≠ (G.edge ⟨j, hj⟩).2 :=
        hG.2.1 _ (List.getElem_mem hj')
      rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp
      · have hne' : (G.edge ⟨j, hj⟩).1 ≠ u := by wr_omega
        rw [h1, h2]; simp [show v ≠ u by wr_omega]

private theorem sum_filterMap_inc (n : ℕ) (l : List ((ℕ × ℕ) × ℕ))
    (hl : ∀ p ∈ l, p.1.1 < n ∧ p.1.2 < n ∧ p.1.1 ≠ p.1.2) :
    ((List.range n).map fun u =>
      (l.filterMap fun p =>
        if p.1.1 = u then some (p.1.2, p.2)
        else if p.1.2 = u then some (p.1.1, p.2)
        else none).length).sum = 2 * l.length := by
  induction l with
  | nil =>
    simp
  | cons p ps ih =>
    have hp := hl p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1.1 < n ∧ q.1.2 < n ∧ q.1.1 ≠ q.1.2 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hstep : ∀ u,
        ((p :: ps).filterMap fun q =>
          if q.1.1 = u then some (q.1.2, q.2)
          else if q.1.2 = u then some (q.1.1, q.2)
          else none).length =
        (if p.1.1 = u then 1 else if p.1.2 = u then 1 else 0) +
        (ps.filterMap fun q =>
          if q.1.1 = u then some (q.1.2, q.2)
          else if q.1.2 = u then some (q.1.1, q.2)
          else none).length := by
      intro u
      simp only [List.filterMap_cons]
      split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep]
    rw [List.sum_map_add, ih hps]
    have hpair : ((List.range n).map fun u =>
        if p.1.1 = u then 1 else if p.1.2 = u then 1 else 0).sum = 2 := by
      have hsplit : ∀ u,
          (if p.1.1 = u then 1 else if p.1.2 = u then 1 else 0) =
          (if p.1.1 = u then 1 else 0) + (if p.1.2 = u then 1 else 0) := by
        intro u
        by_cases h1 : p.1.1 = u
        · have h2 : p.1.2 ≠ u := fun h => hp.2.2 (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
      simp_rw [hsplit]
      rw [List.sum_map_add]
      have hsingle : ∀ a < n, ((List.range n).map fun u => if a = u then 1 else 0).sum = 1 := by
        intro a ha
        clear * - ha
        induction n with
        | zero => wr_omega
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | h_eq
          · rw [ihk hlt, ite_eq_right (by wr_omega)]
          · subst h_eq
            have hzero : ((List.range a).map fun u => if a = u then 1 else 0).sum = 0 := by
              apply List.sum_eq_zero
              intro x hx
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨u, hu, rfl⟩ := hx
              simp [show a ≠ u by wr_omega]
            rw [hzero]; simp
      rw [hsingle p.1.1 hp.1, hsingle p.1.2 hp.2.1]
    rw [hpair, List.length_cons]
    wr_omega

/-- For a simple graph `G`, the sum of incidence counts across all vertices is `2 * G.m`. -/
theorem start_incNbrList_n {G : Graph} (hG : G.IsSimple) :
    start (incNbrList G) G.n = 2 * G.m := by
  simp only [start, length_incNbrList, incidences]
  have hl : ∀ p ∈ G.edges.zipIdx, p.1.1 < G.n ∧ p.1.2 < G.n ∧ p.1.1 ≠ p.1.2 := by
    intro p hp
    have hmem : p.1 ∈ G.edges := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hp
      have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
      exact heq ▸ List.getElem_mem hlt
    exact ⟨(hG.1 _ hmem).1, (hG.1 _ hmem).2, hG.2.1 _ hmem⟩
  rw [sum_filterMap_inc G.n G.edges.zipIdx hl, List.length_zipIdx]
  rfl

theorem length_incNbrs {G : Graph} (hG : G.IsSimple) : (incNbrs G).length = 2 * G.m := by
  rw [incNbrs, length_targets, start_incNbrList_n hG]

theorem length_incEdges {G : Graph} (hG : G.IsSimple) : (incEdges G).length = 2 * G.m := by
  rw [length_incEdges_eq_incNbrs, length_incNbrs hG]

/-! ## Rotation systems and spherical embeddings -/

/-- The twin (opposite half-edge) of dart `d`: swaps `2 * e` and `2 * e + 1`. -/
def twin (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1

theorem twin_invol (d : ℕ) : twin (twin d) = d := by
  unfold twin; split_ifs <;> wr_omega

theorem twin_lt {d m' : ℕ} (h : d < 2 * m') : twin d < 2 * m' := by
  unfold twin; split_ifs <;> wr_omega

theorem twin_div_two (d : ℕ) : twin d / 2 = d / 2 := by
  unfold twin; split_ifs <;> wr_omega

/-- Cyclic successor of `d` in a list `l` (returns `d` if `d ∉ l`). -/
def nextInList (l : List ℕ) (d : ℕ) : ℕ :=
  match l.idxOf? d with
  | some i => l.getD ((i + 1) % l.length) d
  | none => d

/-- A rotation system of a connected graph `G'` on `n'` vertices and `m'` edges.
Edge `e < m'` has endpoints `ends[e] = (u, v)` and contributes two darts:
`2 * e` at `u` and `2 * e + 1` at `v`. `isOrig[e]` marks whether edge `e` is an original
edge of `G` (`true`) or an added edge (`false`). `rot[u]` gives the cyclic order of darts
leaving vertex `u`. -/
structure RotationSystem where
  /-- Number of vertices of the embedded supergraph `G'`. -/
  n' : ℕ
  /-- Number of edges of `G'`. -/
  m' : ℕ
  /-- Endpoints `(u, v)` of each edge `e < m'`. -/
  ends : List (ℕ × ℕ)
  /-- Whether each edge is original (`true`) or added (`false`). -/
  isOrig : List Bool
  /-- For each vertex `u < n'`, the cyclic list of darts incident to `u`. -/
  rot : List (List ℕ)

namespace RotationSystem

/-- The origin vertex of dart `d`: `(ends[d / 2]).1` for even `d`, `(ends[d / 2]).2` for odd `d`. -/
def origin (R : RotationSystem) (d : ℕ) : ℕ :=
  if d % 2 = 0 then (R.ends.getD (d / 2) (0, 0)).1 else (R.ends.getD (d / 2) (0, 0)).2

/-- The cyclic successor of dart `d` around its origin vertex in `R`. -/
def nextDart (R : RotationSystem) (d : ℕ) : ℕ :=
  nextInList (R.rot.getD (R.origin d) []) d

/-- Prefix-sum offsets of the rotation lists (length `R.n' + 1`). -/
def rotOffsets (R : RotationSystem) : List ℕ :=
  offsets R.n' (fun u => R.rot.getD u [])

/-- `R` is a valid rotation system of a loopless graph with at least one edge and no isolated
vertices: every dart `d < 2 * m'` appears once across the rotation lists, at its origin vertex. -/
def IsValid (R : RotationSystem) : Prop :=
  0 < R.m' ∧
  R.ends.length = R.m' ∧
  R.isOrig.length = R.m' ∧
  R.rot.length = R.n' ∧
  (∀ e ∈ R.ends, e.1 < R.n' ∧ e.2 < R.n' ∧ e.1 ≠ e.2) ∧
  (∀ u < R.n', 0 < (R.rot.getD u []).length) ∧
  (∀ u < R.n', ∀ d ∈ R.rot.getD u [], d < 2 * R.m' ∧ R.origin d = u) ∧
  R.rot.flatten.Perm (List.range (2 * R.m'))

/-- `R` contains the graph `G`: its vertices include `0, …, G.n - 1`, its first `G.m` edges
have the same undirected endpoints as the edges of `G` in input order (possibly oriented either
way), and `isOrig` marks exactly these `G.m` edges. -/
def Contains (R : RotationSystem) (G : Graph) : Prop :=
  G.n ≤ R.n' ∧ G.m ≤ R.m' ∧
  (∀ j : Fin G.m,
    R.ends.getD j.1 (0, 0) = G.edge j ∨
    R.ends.getD j.1 (0, 0) = ((G.edge j).2, (G.edge j).1)) ∧
  (∀ e < R.m', R.isOrig.getD e false = decide (e < G.m))

/-- `M` is the orientable combinatorial map corresponding to the rotation system `R` (all signs
positive): `M` has `4 * R.m'` flags, an orientable 2-coloring `c`, and a bijection `δ` from the
`2 * R.m'` darts of `R` onto the `c = true` flags of `M` such that `τ₀ ∘ τ₂` matches `twin`,
`τ₁ ∘ τ₂` matches `nextDart`, and `SameVertex` matches `origin`. -/
def IsMapOf (R : RotationSystem) (M : Map) : Prop :=
  M.F = 4 * R.m' ∧
  ∃ (c : Fin M.F → Bool) (δ : Fin (2 * R.m') → Fin M.F),
    (∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x) ∧
    Function.Injective δ ∧
    (∀ d, c (δ d) = true) ∧
    (∀ x, c x = true → ∃ d, δ d = x) ∧
    (∀ d : Fin (2 * R.m'), M.t0 (M.t2 (δ d)) = δ ⟨twin d.1, twin_lt d.2⟩) ∧
    (∀ d : Fin (2 * R.m'),
      ∃ h : R.nextDart d.1 < 2 * R.m', M.t1 (M.t2 (δ d)) = δ ⟨R.nextDart d.1, h⟩) ∧
    (∀ d₁ d₂ : Fin (2 * R.m'), M.SameVertex (δ d₁) (δ d₂) ↔ R.origin d₁.1 = R.origin d₂.1)

/-- `R` is a valid rotation system whose orientable combinatorial map is a closed map of the
sphere (`eulerChar = 2`). -/
def IsSphereEmbedding (R : RotationSystem) : Prop :=
  R.IsValid ∧ ∃ M : Map, M.IsClosed ∧ M.eulerChar = 2 ∧ R.IsMapOf M

/-- If `R` contains `G` and is a spherical embedding, then `G` embeds in the sphere. -/
theorem IsSphereEmbedding.embedsIn {G : Graph} {R : RotationSystem}
    (hC : R.Contains G) (hS : R.IsSphereEmbedding) : G.EmbedsIn 2 True := by
  classical
  obtain ⟨hV, M, hClosed, hEuler, hF, c, δ, hc, hδ_inj, hδ_true, hδ_surj, ht02, _, hSameV⟩ := hS
  have hOri : M.IsOrientable := ⟨c, hc⟩
  refine ⟨M, hClosed, hEuler, ⟨fun _ => trivial, fun _ => hOri⟩, ?_⟩
  have hm0 : 0 < 2 * R.m' := by have := hV.1; wr_omega
  -- Pick a canonical dart at each vertex `u < R.n'`.
  let dartOfVertex : ℕ → Fin (2 * R.m') := fun u =>
    if hu : u < R.n' then
      let l := R.rot.getD u []
      have hpos : 0 < l.length := hV.2.2.2.2.2.1 u hu
      have hmem : l[0]'hpos ∈ R.rot.getD u [] := List.getElem_mem hpos
      ⟨l[0]'hpos, (hV.2.2.2.2.2.2.1 u hu _ hmem).1⟩
    else ⟨0, hm0⟩
  have horigin_dart : ∀ u < R.n', R.origin (dartOfVertex u).1 = u := by
    intro u hu
    simp only [dartOfVertex, hu, ↓reduceDIte]
    have hpos : 0 < (R.rot.getD u []).length := hV.2.2.2.2.2.1 u hu
    exact (hV.2.2.2.2.2.2.1 u hu _ (List.getElem_mem hpos)).2
  let φ : ℕ → Fin M.F := fun u => δ (dartOfVertex u)
  let ψ : Fin G.m → Fin M.F := fun j =>
    if (R.ends.getD j.1 (0, 0)).1 = (G.edge j).1 then
      δ ⟨2 * j.1, by have := hC.2.1; wr_omega⟩
    else
      δ ⟨2 * j.1 + 1, by have := hC.2.1; wr_omega⟩
  -- Edge index function on flags, invariant under `t0` and `t2`.
  have hpos_of_false : ∀ x : Fin M.F, c x = false → c (M.t2 x) = true := by
    intro x hx
    have hne := (hc x).2.2
    cases h : c (M.t2 x)
    · exfalso; exact hne (h.trans hx.symm)
    · rfl
  let dartOfFlag : Fin M.F → Fin (2 * R.m') := fun x =>
    if hx : c x = true then Classical.choose (hδ_surj x hx)
    else Classical.choose (hδ_surj (M.t2 x) (hpos_of_false x (Bool.eq_false_iff.mpr hx)))
  have hdart_pos : ∀ d : Fin (2 * R.m'), dartOfFlag (δ d) = d := by
    intro d
    simp only [dartOfFlag, hδ_true d, ↓reduceDIte]
    exact hδ_inj (Classical.choose_spec (hδ_surj (δ d) (hδ_true d)))
  have hdart_neg : ∀ x : Fin M.F, c x = false → δ (dartOfFlag x) = M.t2 x := by
    intro x hx
    have hx' : c x ≠ true := by simp [hx]
    simp only [dartOfFlag, hx']
    exact Classical.choose_spec (hδ_surj (M.t2 x) (hpos_of_false x hx))
  let edgeIdx : Fin M.F → ℕ := fun x => (dartOfFlag x).1 / 2
  have hedgeIdx_t2 : ∀ x : Fin M.F, edgeIdx (M.t2 x) = edgeIdx x := by
    intro x
    simp only [edgeIdx]
    by_cases hx : c x = true
    · obtain ⟨d, rfl⟩ := hδ_surj x hx
      have hf : c (M.t2 (δ d)) = false := by
        have hne := (hc (δ d)).2.2
        rw [hδ_true d] at hne
        exact Bool.eq_false_iff.mpr hne
      have h1 : δ (dartOfFlag (M.t2 (δ d))) = δ d := by
        rw [hdart_neg _ hf, (hClosed.2.1 (δ d)).2.2]
      rw [hδ_inj h1, hdart_pos d]
    · have hf : c x = false := Bool.eq_false_iff.mpr hx
      have hpos : c (M.t2 x) = true := hpos_of_false x hf
      obtain ⟨d, hd⟩ := hδ_surj (M.t2 x) hpos
      have h2 : dartOfFlag x = d := hδ_inj ((hdart_neg x hf).trans hd.symm)
      rw [← hd, hdart_pos d, h2]
  have hedgeIdx_t0 : ∀ x : Fin M.F, edgeIdx (M.t0 x) = edgeIdx x := by
    intro x
    simp only [edgeIdx]
    by_cases hx : c x = true
    · obtain ⟨d, rfl⟩ := hδ_surj x hx
      have hf : c (M.t0 (δ d)) = false := by
        have hne := (hc (δ d)).1
        rw [hδ_true d] at hne
        exact Bool.eq_false_iff.mpr hne
      have h1 : δ (dartOfFlag (M.t0 (δ d))) = δ ⟨twin d.1, twin_lt d.2⟩ := by
        rw [hdart_neg _ hf, ← (hClosed.2.2.2.1 (δ d)).1, ht02 d]
      rw [hδ_inj h1, hdart_pos d, twin_div_two]
    · have hf : c x = false := Bool.eq_false_iff.mpr hx
      have hpos : c (M.t2 x) = true := hpos_of_false x hf
      obtain ⟨d, hd⟩ := hδ_surj (M.t2 x) hpos
      have h2 : dartOfFlag x = d := hδ_inj ((hdart_neg x hf).trans hd.symm)
      have ht0x : M.t0 x = δ ⟨twin d.1, twin_lt d.2⟩ := by
        have := ht02 d
        rw [hd, (hClosed.2.1 x).2.2] at this
        exact this
      rw [ht0x, hdart_pos, h2, twin_div_two]
  have hedgeIdx_sameEdge : ∀ x y : Fin M.F, M.SameEdge x y → edgeIdx x = edgeIdx y := by
    intro x y hxy
    have hlift : ∀ a b : Fin M.F, M.eStep a b → edgeIdx a = edgeIdx b := by
      rintro a b (rfl | rfl)
      · exact (hedgeIdx_t0 a).symm
      · exact (hedgeIdx_t2 a).symm
    exact congrArg (Quot.lift edgeIdx hlift) hxy
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have hu' : u < R.n' := lt_of_lt_of_le hu hC.1
    have hv' : v < R.n' := lt_of_lt_of_le hv hC.1
    have := (hSameV _ _).mp huv
    rw [horigin_dart u hu', horigin_dart v hv'] at this
    exact this
  · intro i j hij
    have h := hedgeIdx_sameEdge _ _ hij
    have hidx : ∀ k : Fin G.m, edgeIdx (ψ k) = k.1 := fun k => by
      simp only [edgeIdx, ψ]
      split_ifs <;> simp only [hdart_pos] <;> wr_omega
    rw [hidx i, hidx j] at h
    exact Fin.ext h
  · intro j
    have hj_edge := hC.2.2.1 j
    have hj_lt : j.1 < R.m' := lt_of_lt_of_le j.2 hC.2.1
    have he_mem : R.ends.getD j.1 (0, 0) ∈ R.ends := by
      rw [List.getD_eq_getElem _ _ (by rw [hV.2.1]; exact hj_lt)]
      exact List.getElem_mem _
    have hends_lt := hV.2.2.2.2.1 _ he_mem
    by_cases hdir : (R.ends.getD j.1 (0, 0)).1 = (G.edge j).1
    · have hj_eq : R.ends.getD j.1 (0, 0) = G.edge j := by
        rcases hj_edge with h | h
        · exact h
        · exfalso; rw [h] at hends_lt hdir; exact hends_lt.2.2 hdir
      have h1_lt : (G.edge j).1 < R.n' := by rw [← hj_eq]; exact hends_lt.1
      have h2_lt : (G.edge j).2 < R.n' := by rw [← hj_eq]; exact hends_lt.2.1
      have hψ : ψ j = δ ⟨2 * j.1, by wr_omega⟩ := by simp only [ψ, hdir, ↓reduceIte]
      constructor
      · rw [hψ, hSameV, horigin_dart _ h1_lt]
        simp only [origin, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by wr_omega : 0 < 2),
          hj_eq]
      · have ht0 : M.t2 (M.t0 (ψ j)) = δ ⟨twin (2 * j.1), twin_lt (by wr_omega)⟩ := by
          rw [← (hClosed.2.2.2.1 (ψ j)).1, hψ]
          exact ht02 ⟨2 * j.1, by wr_omega⟩
        have hsv1 : M.SameVertex (M.t0 (ψ j)) (M.t2 (M.t0 (ψ j))) :=
          Quot.sound (Or.inr rfl)
        rw [ht0] at hsv1
        have hsv2 : M.SameVertex (δ ⟨twin (2 * j.1), twin_lt (by wr_omega)⟩) (φ (G.edge j).2) := by
          rw [hSameV, horigin_dart _ h2_lt]
          have htw : twin (2 * j.1) = 2 * j.1 + 1 := by simp [twin]
          simp only [origin, htw]
          rw [show (2 * j.1 + 1) % 2 = 1 by wr_omega, show (2 * j.1 + 1) / 2 = j.1 by wr_omega]
          simp only [Nat.one_ne_zero, ↓reduceIte, hj_eq]
        exact Eq.trans hsv1 hsv2
    · have hj_eq : R.ends.getD j.1 (0, 0) = ((G.edge j).2, (G.edge j).1) := by
        rcases hj_edge with h | h
        · exfalso; exact hdir (by rw [h])
        · exact h
      have h1_lt : (G.edge j).1 < R.n' := by have := hends_lt.2.1; rw [hj_eq] at this; exact this
      have h2_lt : (G.edge j).2 < R.n' := by have := hends_lt.1; rw [hj_eq] at this; exact this
      have hψ : ψ j = δ ⟨2 * j.1 + 1, by wr_omega⟩ := by simp only [ψ, hdir, ↓reduceIte]
      constructor
      · rw [hψ, hSameV, horigin_dart _ h1_lt]
        simp only [origin, show (2 * j.1 + 1) % 2 = 1 by wr_omega, Nat.one_ne_zero, ↓reduceIte,
          show (2 * j.1 + 1) / 2 = j.1 by wr_omega, hj_eq]
      · have ht0 : M.t2 (M.t0 (ψ j)) = δ ⟨twin (2 * j.1 + 1), twin_lt (by wr_omega)⟩ := by
          rw [← (hClosed.2.2.2.1 (ψ j)).1, hψ]
          exact ht02 ⟨2 * j.1 + 1, by wr_omega⟩
        have hsv1 : M.SameVertex (M.t0 (ψ j)) (M.t2 (M.t0 (ψ j))) :=
          Quot.sound (Or.inr rfl)
        rw [ht0] at hsv1
        have hsv2 : M.SameVertex (δ ⟨twin (2 * j.1 + 1), twin_lt (by wr_omega)⟩) (φ (G.edge j).2) := by
          rw [hSameV, horigin_dart _ h2_lt]
          have htw : twin (2 * j.1 + 1) = 2 * j.1 := by
            unfold twin; rw [show (2 * j.1 + 1) % 2 = 1 by wr_omega]; simp
          simp only [origin, htw, Nat.mul_mod_right, ↓reduceIte,
            Nat.mul_div_right _ (by wr_omega : 0 < 2), hj_eq]
        exact Eq.trans hsv1 hsv2

end RotationSystem

/-! ## Memory layout of a rotation system and `planaritySpec` -/

/-- Separation-logic assertion for a rotation system `R` rooted at header address `h`.
The 6 header words at `h` hold `[n', m', pEnds, pOrig, pOff, pRot]`. -/
def rotSystem (h : ℕ) (R : RotationSystem) : Assn :=
  ⨆ (pEnds : ℕ) (pOrig : ℕ) (pOff : ℕ) (pRot : ℕ),
    Assn.list h [R.n', R.m', pEnds, pOrig, pOff, pRot] *
    Assn.list pEnds (edgeCells R.ends) *
    Assn.list pOrig (R.isOrig.map Bool.toNat) *
    Assn.list pOff R.rotOffsets *
    Assn.list pRot R.rot.flatten

/-- Linear workspace and output budget (in words) for the planarity test. -/
def planaritySpace (n m : ℕ) : ℕ :=
  64 * (n + m + 2)

/-- Specification of the linear-time planarity test with an embedding.
Takes `[o, nb, ed, G.n, G.m, h]`, owning the incidence arrays `incArrays o nb ed G` and
`planaritySpace G.n G.m` zero-initialized words at `h`.
Preserves the input arrays and returns `0` (non-planar) or `1` (planar, with a spherical
rotation system of a supergraph containing `G` stored at `h`). -/
def planaritySpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (h : ℕ),
    ⌜args = [o, nb, ed, G.n, G.m, h] ∧ G.IsSimple ∧
      h + planaritySpace G.n G.m < 2 ^ w⌝ *
    incArrays o nb ed G * Assn.free h (planaritySpace G.n G.m)
  post G args v := ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (h : ℕ),
    ⌜args = [o, nb, ed, G.n, G.m, h] ∧ (v = 0 ∨ v = 1)⌝ *
    incArrays o nb ed G *
    if v = 0 then
      ⌜¬ G.EmbedsIn 2 True⌝
    else
      ⨆ R : RotationSystem,
        ⌜R.Contains G ∧ R.IsSphereEmbedding ∧
          R.n' ≤ max G.n 2 ∧ R.m' ≤ G.m + max G.n 2⌝ *
        rotSystem h R

end MinorDecomp.Planarity
