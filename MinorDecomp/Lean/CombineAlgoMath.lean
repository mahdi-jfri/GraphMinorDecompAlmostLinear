module

public import MinorDecomp.Lean.Combine
import MinorDecomp.Lean.Bodlaender
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MinorDecomp.Wram.FastArithHook

/-!
# Correctness of stitching torso tree decompositions (Korhonen, Main Lemma 4.8)

This file formalizes the mathematical claims in the proof of **Korhonen, Main Lemma 4.8**
(`the:highlevel:leanimplication`) of Korhonen, *Linear-Time Algorithms for
`k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*, arXiv:2411.02658v1:

Given a superbranch decomposition `𝒯 = (T, L)` of a normal hypergraph `G` whose internal
separations have order `< k` and are doubly well-linked, a `k`-lean tree decomposition `D_t` of
`P(torso(t))` (via a local-to-global vertex bijection `vMap_t`) for every internal node `t` of `T`,
and attachment nodes `c_{xy} ∈ V(D_x)` and `c_{yx} ∈ V(D_y)` containing `adh(xy)` for every
internal edge `xy` of `T`, the stitched tree decomposition `D'` (with one adhesion node `α_{xy}`
per internal edge `xy` joined to `c_{xy}` and `c_{yx}`):

* **Claim 1** (`CombineSpec.isTreeDecomposition`): `D'` is a tree decomposition of `P(G)`.
* **Claim 2** (`CombineSpec.isLean`): `D'` is `k`-lean, using Lemma 14.1
  (`SuperbranchDecomp.exists_parallel_primal_cut`).
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-- Abstract specification of the stitched tree decomposition `D'` constructed in the proof of
Korhonen, Main Lemma 4.8.

Each internal node `t ∈ V_int(T)` has a local primal graph `Pt t` on `0 .. (Pt t).n - 1`
isomorphic to `(𝒯.torso t).primalSimple` via `vMap t`, and a `k`-lean tree decomposition `Dt t`
of `Pt t`. The stitched decomposition `D'` places the nodes of `Dt t` at `[off i, off i + (Dt t).k)`
for `t = intNodes[i]`, followed by one adhesion node `N_bag + j` for each unordered internal edge
`intEdges[j] = (x, y)` of `T`. -/
structure CombineSpec where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  𝒯 : SuperbranchDecomp G
  intNodes : List 𝒯.ι
  intEdges : List (𝒯.ι × 𝒯.ι)
  Pt : 𝒯.ι → Graph
  Dt : 𝒯.ι → TreeDecomp
  vMap : 𝒯.ι → ℕ → ℕ
  att1 : ℕ → ℕ
  att2 : ℕ → ℕ
  D' : TreeDecomp
  -- Global graph and superbranch hypotheses
  hG_norm : G.IsNormal
  hPG_valid : PG.IsValid
  hPG_verts : Finset.range PG.n = G.verts
  hPG_adj : PG.adj = G.primalSimple
  hPG_pos : 0 < PG.n
  hk : 1 ≤ k
  hInt_nodup : intNodes.Nodup
  hInt_mem : ∀ t : 𝒯.ι, t ∈ intNodes ↔ 2 ≤ 𝒯.tree.degree t
  hInt_ne : 0 < intNodes.length
  hEdge_int : ∀ e ∈ intEdges, 𝒯.tree.Adj e.1 e.2 ∧ 2 ≤ 𝒯.tree.degree e.1 ∧ 2 ≤ 𝒯.tree.degree e.2
  hEdge_nodup : (intEdges.map fun e => s(e.1, e.2)).Nodup
  hEdge_cover : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
    ∃ e ∈ intEdges, s(e.1, e.2) = s(x, y)
  hInt_adh : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
    (𝒯.adh x y).card < k
  hInt_dwl : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
    G.IsDoublyWellLinked (𝒯.edgeSide x y)
  -- Per-torso primal graph isomorphisms and `k`-lean decompositions
  hPt_valid : ∀ t ∈ intNodes, (Pt t).IsValid
  hPt_verts : ∀ t ∈ intNodes, (Finset.range (Pt t).n).image (vMap t) = (𝒯.torso t).verts
  hPt_inj : ∀ t ∈ intNodes, Set.InjOn (vMap t) (Finset.range (Pt t).n)
  hPt_adj : ∀ t ∈ intNodes, ∀ u < (Pt t).n, ∀ v < (Pt t).n,
    (Pt t).adj.Adj u v ↔ (𝒯.torso t).primalSimple.Adj (vMap t u) (vMap t v)
  hDt_lean : ∀ t ∈ intNodes, (Dt t).IsLean (Pt t) k
  -- Attachment nodes for each internal edge
  hAtt1_lt : ∀ j (hj : j < intEdges.length), att1 j < (Dt (intEdges[j]'hj).1).k
  hAtt2_lt : ∀ j (hj : j < intEdges.length), att2 j < (Dt (intEdges[j]'hj).2).k
  hAtt1_sub : ∀ j (hj : j < intEdges.length),
    𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 ⊆
      ((Dt (intEdges[j]'hj).1).bag (att1 j)).image (vMap (intEdges[j]'hj).1)
  hAtt2_sub : ∀ j (hj : j < intEdges.length),
    𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2 ⊆
      ((Dt (intEdges[j]'hj).2).bag (att2 j)).image (vMap (intEdges[j]'hj).2)
  -- Layout of `D'`
  off : ℕ → ℕ
  hoff_zero : off 0 = 0
  hoff_succ : ∀ i (hi : i < intNodes.length), off (i + 1) = off i + (Dt (intNodes[i]'hi)).k
  hD'_k : D'.k = off intNodes.length + intEdges.length
  hD'_bag_torso : ∀ i (hi : i < intNodes.length), ∀ u < (Dt (intNodes[i]'hi)).k,
    D'.bag (off i + u) = ((Dt (intNodes[i]'hi)).bag u).image (vMap (intNodes[i]'hi))
  hD'_bag_adh : ∀ j (hj : j < intEdges.length),
    D'.bag (off intNodes.length + j) = 𝒯.adh (intEdges[j]'hj).1 (intEdges[j]'hj).2
  hD'_edges_valid : ∀ e ∈ D'.treeEdges, e.1 < D'.k ∧ e.2 < D'.k ∧ e.1 ≠ e.2
  hD'_edges_nodup : (D'.treeEdges.map fun e => s(e.1, e.2)).Nodup
  hD'_edges_len : D'.treeEdges.length =
    ((List.range intNodes.length).map fun i => (Dt (intNodes.getD i (intNodes[0]'hInt_ne))).treeEdges.length).sum +
    2 * intEdges.length
  hD'_adj_iff : ∀ a b : Fin D'.k, D'.tree.Adj a b ↔
    (∃ (i : ℕ) (hi : i < intNodes.length) (u v : Fin (Dt (intNodes[i]'hi)).k),
      (Dt (intNodes[i]'hi)).tree.Adj u v ∧ a.1 = off i + u.1 ∧ b.1 = off i + v.1) ∨
    (∃ (j : ℕ) (hj : j < intEdges.length) (i₁ : ℕ) (hi₁ : i₁ < intNodes.length),
      intNodes[i₁]'hi₁ = (intEdges[j]'hj).1 ∧
      ((a.1 = off intNodes.length + j ∧ b.1 = off i₁ + att1 j) ∨
       (b.1 = off intNodes.length + j ∧ a.1 = off i₁ + att1 j))) ∨
    (∃ (j : ℕ) (hj : j < intEdges.length) (i₂ : ℕ) (hi₂ : i₂ < intNodes.length),
      intNodes[i₂]'hi₂ = (intEdges[j]'hj).2 ∧
      ((a.1 = off intNodes.length + j ∧ b.1 = off i₂ + att2 j) ∨
       (b.1 = off intNodes.length + j ∧ a.1 = off i₂ + att2 j)))

namespace CombineSpec

/-! ## Basic indexing and offset lemmas -/

lemma off_mono (C : CombineSpec) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ C.intNodes.length) :
    C.off a ≤ C.off b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · exact le_rfl
    · have := ih hle (by omega)
      rw [C.hoff_succ b (by omega)]
      omega

lemma off_lt_of_lt (C : CombineSpec) {i u : ℕ} (hi : i < C.intNodes.length)
    (hu : u < (C.Dt (C.intNodes[i]'hi)).k) : C.off i + u < C.off C.intNodes.length := by
  have h1 : C.off i + u < C.off (i + 1) := by rw [C.hoff_succ i hi]; omega
  exact lt_of_lt_of_le h1 (C.off_mono (by omega) le_rfl)

/-- The node of `D'` corresponding to bag `u` of `Dt (intNodes[i])`. -/
def torsoNode (C : CombineSpec) (i : ℕ) (hi : i < C.intNodes.length)
    (u : Fin (C.Dt (C.intNodes[i]'hi)).k) : Fin C.D'.k :=
  ⟨C.off i + u.1, by rw [C.hD'_k]; have := C.off_lt_of_lt hi u.2; omega⟩

/-- The adhesion node `α_{intEdges[j]}` in `D'`. -/
def adhNode (C : CombineSpec) (j : ℕ) (hj : j < C.intEdges.length) : Fin C.D'.k :=
  ⟨C.off C.intNodes.length + j, by rw [C.hD'_k]; omega⟩

lemma torsoNode_inj (C : CombineSpec) {i₁ i₂ : ℕ} (hi₁ : i₁ < C.intNodes.length)
    (hi₂ : i₂ < C.intNodes.length) {u₁ : Fin (C.Dt (C.intNodes[i₁]'hi₁)).k}
    {u₂ : Fin (C.Dt (C.intNodes[i₂]'hi₂)).k}
    (heq : C.off i₁ + u₁.1 = C.off i₂ + u₂.1) : i₁ = i₂ ∧ u₁.1 = u₂.1 := by
  by_cases hlt : i₁ < i₂
  · exfalso
    have h1 : C.off i₁ + u₁.1 < C.off (i₁ + 1) := by rw [C.hoff_succ i₁ hi₁]; omega
    have h2 : C.off (i₁ + 1) ≤ C.off i₂ := C.off_mono (by omega) (by omega)
    omega
  · by_cases hgt : i₂ < i₁
    · exfalso
      have h1 : C.off i₂ + u₂.1 < C.off (i₂ + 1) := by rw [C.hoff_succ i₂ hi₂]; omega
      have h2 : C.off (i₂ + 1) ≤ C.off i₁ := C.off_mono (by omega) (by omega)
      omega
    · have hi : i₁ = i₂ := by omega
      subst hi
      exact ⟨rfl, by omega⟩

lemma classify_node (C : CombineSpec) (z : Fin C.D'.k) :
    (∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
      z = C.torsoNode i hi u) ∨
    (∃ (j : ℕ) (hj : j < C.intEdges.length), z = C.adhNode j hj) := by
  by_cases hlt : z.1 < C.off C.intNodes.length
  · left
    suffices ∀ m (hm : m ≤ C.intNodes.length), z.1 < C.off m →
        ∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
          z.1 = C.off i + u.1 by
      obtain ⟨i, hi, u, heq⟩ := this C.intNodes.length le_rfl hlt
      exact ⟨i, hi, u, Fin.ext heq⟩
    intro m
    induction m with
    | zero => intro _ h0; rw [C.hoff_zero] at h0; omega
    | succ m ih =>
      intro hm hltm
      by_cases hprev : z.1 < C.off m
      · exact ih (by omega) hprev
      · have hm_lt : m < C.intNodes.length := by omega
        rw [C.hoff_succ m hm_lt] at hltm
        exact ⟨m, hm_lt, ⟨z.1 - C.off m, by omega⟩, by dsimp only; omega⟩
  · right
    have hk : z.1 < C.off C.intNodes.length + C.intEdges.length := C.hD'_k ▸ z.2
    exact ⟨z.1 - C.off C.intNodes.length, by omega, Fin.ext (by simp [adhNode]; omega)⟩

lemma idxOf_intNode (C : CombineSpec) {t : C.𝒯.ι} (ht : 2 ≤ C.𝒯.tree.degree t) :
    ∃ (i : ℕ) (hi : i < C.intNodes.length), C.intNodes[i]'hi = t := by
  have hmem : t ∈ C.intNodes := (C.hInt_mem t).mpr ht
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨i, hi, heq⟩

lemma intNodes_inj (C : CombineSpec) {i₁ i₂ : ℕ} (hi₁ : i₁ < C.intNodes.length)
    (hi₂ : i₂ < C.intNodes.length) (heq : C.intNodes[i₁]'hi₁ = C.intNodes[i₂]'hi₂) :
    i₁ = i₂ :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp C.hInt_nodup) (a₁ := ⟨i₁, hi₁⟩) (a₂ := ⟨i₂, hi₂⟩) heq)

lemma find_intEdge (C : CombineSpec) {x y : C.𝒯.ι} (hxy : C.𝒯.tree.Adj x y)
    (hx : 2 ≤ C.𝒯.tree.degree x) (hy : 2 ≤ C.𝒯.tree.degree y) :
    ∃ (j : ℕ) (hj : j < C.intEdges.length),
      ((C.intEdges[j]'hj).1 = x ∧ (C.intEdges[j]'hj).2 = y) ∨
      ((C.intEdges[j]'hj).1 = y ∧ (C.intEdges[j]'hj).2 = x) := by
  obtain ⟨e, he_mem, hsym⟩ := C.hEdge_cover x y hxy hx hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_mem
  exact ⟨j, hj, Sym2.eq_iff.mp hsym⟩

/-- The attachment node in `D'` of `x` along internal edge `j` (either endpoint 1 or 2). -/
lemma adhNode_adj_endpoints (C : CombineSpec) {j : ℕ} (hj : j < C.intEdges.length) :
    let x := (C.intEdges[j]'hj).1
    let y := (C.intEdges[j]'hj).2
    ∃ (i₁ : ℕ) (hi₁ : i₁ < C.intNodes.length) (i₂ : ℕ) (hi₂ : i₂ < C.intNodes.length)
      (hx : C.intNodes[i₁]'hi₁ = x) (hy : C.intNodes[i₂]'hi₂ = y),
      C.D'.tree.Adj (C.adhNode j hj)
        (C.torsoNode i₁ hi₁ ⟨C.att1 j, hx ▸ C.hAtt1_lt j hj⟩) ∧
      C.D'.tree.Adj (C.adhNode j hj)
        (C.torsoNode i₂ hi₂ ⟨C.att2 j, hy ▸ C.hAtt2_lt j hj⟩) := by
  have he := C.hEdge_int _ (List.getElem_mem hj)
  obtain ⟨i₁, hi₁, hx⟩ := C.idxOf_intNode he.2.1
  obtain ⟨i₂, hi₂, hy⟩ := C.idxOf_intNode he.2.2
  refine ⟨i₁, hi₁, i₂, hi₂, hx, hy, ?_, ?_⟩
  · rw [C.hD'_adj_iff]
    exact Or.inr (Or.inl ⟨j, hj, i₁, hi₁, hx, Or.inl ⟨rfl, rfl⟩⟩)
  · rw [C.hD'_adj_iff]
    exact Or.inr (Or.inr ⟨j, hj, i₂, hi₂, hy, Or.inl ⟨rfl, rfl⟩⟩)

/-- Lift a walk inside `Dt (intNodes[i])` to a walk inside `D'.tree`. -/
def liftTorsoWalk (C : CombineSpec) {i : ℕ} (hi : i < C.intNodes.length)
    {u v : Fin (C.Dt (C.intNodes[i]'hi)).k}
    (p : (C.Dt (C.intNodes[i]'hi)).tree.Walk u v) :
    C.D'.tree.Walk (C.torsoNode i hi u) (C.torsoNode i hi v) :=
  p.map
    { toFun := C.torsoNode i hi
      map_rel' := fun hadj => (C.hD'_adj_iff _ _).mpr (Or.inl ⟨i, hi, _, _, hadj, rfl, rfl⟩) }

lemma liftTorsoWalk_isPath (C : CombineSpec) {i : ℕ} (hi : i < C.intNodes.length)
    {u v : Fin (C.Dt (C.intNodes[i]'hi)).k}
    {p : (C.Dt (C.intNodes[i]'hi)).tree.Walk u v} (hp : p.IsPath) :
    (C.liftTorsoWalk hi p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, liftTorsoWalk, SimpleGraph.Walk.support_map]
  exact hp.support_nodup.map fun a b hab => Fin.ext (C.torsoNode_inj hi hi (congrArg Fin.val hab)).2

/-- Helper: every edge of `𝒯.tree` between two internal nodes corresponds to an edge in `intEdges`,
and for any two internal nodes `x, y`, every node on the unique `(x, y)`-path in `𝒯.tree` is
internal. -/
lemma path_between_internals_internal (C : CombineSpec) {x y : C.𝒯.ι}
    (hx : 2 ≤ C.𝒯.tree.degree x) (hy : 2 ≤ C.𝒯.tree.degree y)
    {p : C.𝒯.tree.Walk x y} (hp : p.IsPath) :
    ∀ w ∈ p.support, 2 ≤ C.𝒯.tree.degree w := by
  intro w hw
  by_cases hwx : w = x
  · exact hwx ▸ hx
  by_cases hwy : w = y
  · exact hwy ▸ hy
  -- `w` is an interior vertex of a path, so it has at least 2 distinct neighbors on `p`.
  have hT := C.𝒯.isTree_of_nonempty ⟨x⟩
  let p₁ := p.takeUntil w hw
  let p₂ := p.dropUntil w hw
  have hp₁ : p₁.IsPath := hp.takeUntil hw
  have hp₂ : p₂.IsPath := hp.dropUntil hw
  have hne₁ : w ≠ x := hwx
  have hne₂ : w ≠ y := hwy
  let n₁ := p₁.reverse.snd
  let n₂ := p₂.snd
  have hadj₁ : C.𝒯.tree.Adj w n₁ := p₁.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne₁)
  have hadj₂ : C.𝒯.tree.Adj w n₂ := p₂.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne₂)
  have hne_n : n₁ ≠ n₂ := by
    intro heq
    have hsnd_mem : ∀ {a b : C.𝒯.ι} (q : C.𝒯.tree.Walk a b), a ≠ b → q.snd ∈ q.support := by
      intro a b q hab
      cases q with
      | nil => exact (hab rfl).elim
      | cons _ q' => simp [SimpleGraph.Walk.snd]
    have hmem₁ : n₁ ∈ p₁.support := by
      have h := hsnd_mem p₁.reverse hne₁
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h
    have hmem₂ : n₂ ∈ p₂.support := hsnd_mem p₂ hne₂
    have hnd := hp.support_nodup
    have happ : p = p₁.append p₂ := (SimpleGraph.Walk.take_spec p hw).symm
    rw [happ, SimpleGraph.Walk.support_append] at hnd
    have hne_w : n₂ ≠ w := hadj₂.ne.symm
    have htail : n₂ ∈ p₂.support.tail := by
      cases hs : p₂.support with
      | nil => simp [hs] at hmem₂
      | cons hd tl =>
        have hhd : hd = w := by
          have := SimpleGraph.Walk.head_support p₂
          simp [hs] at this; exact this
        rw [hs] at hmem₂
        rcases List.mem_cons.mp hmem₂ with rfl | htl
        · exact (hne_w hhd).elim
        · exact htl
    have hdisj := List.disjoint_of_nodup_append hnd
    exact hdisj (heq ▸ hmem₁) htail
  have hcard2 : 2 ≤ (C.𝒯.tree.neighborFinset w).card :=
    Finset.one_lt_card.mpr ⟨n₁, (SimpleGraph.mem_neighborFinset ..).mpr hadj₁,
      n₂, (SimpleGraph.mem_neighborFinset ..).mpr hadj₂, hne_n⟩
  rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard2

/-- Every tree `D` has `D.treeEdges.length + 1 = D.k`. -/
private lemma treeEdges_length_add_one {D : TreeDecomp}
    (he_v : ∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2)
    (he_nd : (D.treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (hT : D.tree.IsTree) : D.treeEdges.length + 1 = D.k := by
  classical
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_fin] at hcard
  suffices Nat.card D.tree.edgeSet = D.treeEdges.length by omega
  let f : Fin D.treeEdges.length → D.tree.edgeSet := fun idx =>
    let e := D.treeEdges[idx.1]'idx.2
    have hv := he_v e (List.getElem_mem idx.2)
    ⟨s(⟨e.1, hv.1⟩, ⟨e.2, hv.2.1⟩), by
      rw [SimpleGraph.mem_edgeSet]
      exact ⟨fun h => hv.2.2 (congrArg Fin.val h), e, List.getElem_mem idx.2, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hsym : s((D.treeEdges[a.1]'a.2).1, (D.treeEdges[a.1]'a.2).2) =
          s((D.treeEdges[b.1]'b.2).1, (D.treeEdges[b.1]'b.2).2) := by
        have h1 : (f a).1 = (f b).1 := congrArg Subtype.val hab
        dsimp only [f] at h1
        rcases Sym2.eq_iff.mp h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Fin.val h11, congrArg Fin.val h12⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Fin.val h11, congrArg Fin.val h12⟩)
      have hinj := List.nodup_iff_injective_getElem.mp he_nd
      have ha' : a.1 < (D.treeEdges.map fun e => s(e.1, e.2)).length := by simp [a.2]
      have hb' : b.1 < (D.treeEdges.map fun e => s(e.1, e.2)).length := by simp [b.2]
      have hfeq : (⟨a.1, ha'⟩ : Fin (D.treeEdges.map fun e => s(e.1, e.2)).length) = ⟨b.1, hb'⟩ :=
        hinj (by simpa using hsym)
      exact Fin.ext (Fin.mk.inj hfeq)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨_, ed, hed_mem, hj⟩ := he
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed_mem
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-- The internal subtree of `𝒯` has `intEdges.length + 1 = intNodes.length`. -/
lemma intEdges_length_add_one (C : CombineSpec) :
    C.intEdges.length + 1 = C.intNodes.length := by
  classical
  have hT := C.𝒯.isTree_of_nonempty ⟨C.intNodes[0]'C.hInt_ne⟩
  let Tint : SimpleGraph (Fin C.intNodes.length) :=
    { Adj := fun i j => C.𝒯.tree.Adj (C.intNodes[i.1]'i.2) (C.intNodes[j.1]'j.2)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hTint_conn : Tint.Connected := {
    nonempty := ⟨⟨0, C.hInt_ne⟩⟩
    preconnected := fun i j => by
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path (C.intNodes[i.1]'i.2) (C.intNodes[j.1]'j.2)
      have hall := C.path_between_internals_internal
        ((C.hInt_mem _).mp (List.getElem_mem i.2))
        ((C.hInt_mem _).mp (List.getElem_mem j.2)) hp
      have hlift : ∀ {a b : C.𝒯.ι} (q : C.𝒯.tree.Walk a b),
          (∀ w ∈ q.support, 2 ≤ C.𝒯.tree.degree w) →
          ∀ (ia : Fin C.intNodes.length) (ib : Fin C.intNodes.length),
            C.intNodes[ia.1]'ia.2 = a → C.intNodes[ib.1]'ib.2 = b →
            Tint.Reachable ia ib := by
        intro a b q
        induction q with
        | nil =>
          intro _ ia ib ha hb
          have : ia = ib := Fin.ext (C.intNodes_inj ia.2 ib.2 (ha.trans hb.symm))
          subst this; exact SimpleGraph.Reachable.refl _
        | @cons a' b' c' hab' q' ih =>
          intro hq ia ic ha hc
          have hb' : 2 ≤ C.𝒯.tree.degree b' :=
            hq b' (List.mem_cons_of_mem a' (SimpleGraph.Walk.start_mem_support q'))
          obtain ⟨ib, hib, hbeq⟩ := C.idxOf_intNode hb'
          have hadj : Tint.Adj ia ⟨ib, hib⟩ := by show C.𝒯.tree.Adj _ _; rw [ha, hbeq]; exact hab'
          exact hadj.reachable.trans (ih (fun w hw => hq w (List.mem_cons_of_mem a' hw)) ⟨ib, hib⟩ ic hbeq hc)
      exact hlift p hall i j rfl rfl }
  have hTint_acyc : Tint.IsAcyclic := by
    intro i p hp
    let q : C.𝒯.tree.Walk (C.intNodes[i.1]'i.2) (C.intNodes[i.1]'i.2) :=
      p.map { toFun := fun j => C.intNodes[j.1]'j.2, map_rel' := id }
    have hq_cyc : q.IsCycle := by
      refine hp.map ?_
      intro a b hab
      exact Fin.ext (C.intNodes_inj a.2 b.2 hab)
    exact hT.isAcyclic q hq_cyc
  have hTint_tree : Tint.IsTree := ⟨hTint_conn, hTint_acyc⟩
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTint_tree).2
  rw [Nat.card_fin] at hcard
  suffices Nat.card Tint.edgeSet = C.intEdges.length by omega
  let f : Fin C.intEdges.length → Tint.edgeSet := fun j =>
    have he := C.hEdge_int _ (List.getElem_mem j.2)
    let i₁ := C.idxOf_intNode he.2.1
    let i₂ := C.idxOf_intNode he.2.2
    ⟨s(⟨i₁.choose, i₁.choose_spec.choose⟩, ⟨i₂.choose, i₂.choose_spec.choose⟩), by
      rw [SimpleGraph.mem_edgeSet]
      change C.𝒯.tree.Adj (C.intNodes[i₁.choose]'i₁.choose_spec.choose)
        (C.intNodes[i₂.choose]'i₂.choose_spec.choose)
      rw [i₁.choose_spec.choose_spec, i₂.choose_spec.choose_spec]
      exact he.1⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hea := C.hEdge_int _ (List.getElem_mem a.2)
      have heb := C.hEdge_int _ (List.getElem_mem b.2)
      have h1 : (f a).1 = (f b).1 := congrArg Subtype.val hab
      dsimp only [f] at h1
      have hsym : s((C.intEdges[a.1]'a.2).1, (C.intEdges[a.1]'a.2).2) =
          s((C.intEdges[b.1]'b.2).1, (C.intEdges[b.1]'b.2).2) := by
        have ha1 := (C.idxOf_intNode hea.2.1).choose_spec.choose_spec
        have ha2 := (C.idxOf_intNode hea.2.2).choose_spec.choose_spec
        have hb1 := (C.idxOf_intNode heb.2.1).choose_spec.choose_spec
        have hb2 := (C.idxOf_intNode heb.2.2).choose_spec.choose_spec
        rcases Sym2.eq_iff.mp h1 with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact Sym2.eq_iff.mpr (Or.inl
            ⟨ha1.symm.trans ((congrArg (fun idx : Fin C.intNodes.length => C.intNodes[idx.1]'idx.2) p1).trans hb1),
             ha2.symm.trans ((congrArg (fun idx : Fin C.intNodes.length => C.intNodes[idx.1]'idx.2) p2).trans hb2)⟩)
        · exact Sym2.eq_iff.mpr (Or.inr
            ⟨ha1.symm.trans ((congrArg (fun idx : Fin C.intNodes.length => C.intNodes[idx.1]'idx.2) p1).trans hb2),
             ha2.symm.trans ((congrArg (fun idx : Fin C.intNodes.length => C.intNodes[idx.1]'idx.2) p2).trans hb1)⟩)
      have hinj := List.nodup_iff_injective_getElem.mp C.hEdge_nodup
      have ha' : a.1 < (C.intEdges.map fun e => s(e.1, e.2)).length := by simp [a.2]
      have hb' : b.1 < (C.intEdges.map fun e => s(e.1, e.2)).length := by simp [b.2]
      have hfeq : (⟨a.1, ha'⟩ : Fin (C.intEdges.map fun e => s(e.1, e.2)).length) = ⟨b.1, hb'⟩ :=
        hinj (by simpa using hsym)
      exact Fin.ext (Fin.mk.inj hfeq)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i₁ i₂ =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨j, hj, hor⟩ := C.find_intEdge he
          ((C.hInt_mem _).mp (List.getElem_mem i₁.2))
          ((C.hInt_mem _).mp (List.getElem_mem i₂.2))
        refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
        have hej := C.hEdge_int _ (List.getElem_mem hj)
        have h1 := (C.idxOf_intNode hej.2.1).choose_spec.choose_spec
        have h2 := (C.idxOf_intNode hej.2.2).choose_spec.choose_spec
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (C.intNodes_inj _ i₁.2 (h1.trans e1)),
            Fin.ext (C.intNodes_inj _ i₂.2 (h2.trans e2))⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (C.intNodes_inj _ i₂.2 (h1.trans e1)),
            Fin.ext (C.intNodes_inj _ i₁.2 (h2.trans e2))⟩)
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

/-! ## Claim 1: `D'` is a tree decomposition of `P(G)` -/

lemma isTree (C : CombineSpec) : C.D'.tree.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hT := C.𝒯.isTree_of_nonempty ⟨C.intNodes[0]'C.hInt_ne⟩
  have hconn : C.D'.tree.Connected := by
    have h0_k : 0 < (C.Dt (C.intNodes[0]'C.hInt_ne)).k := by
      have hdt := (C.hDt_lean _ (List.getElem_mem C.hInt_ne)).1.2.2.1
      have ⟨u⟩ := hdt.connected.nonempty
      exact Nat.pos_of_ne_zero fun h0 => by have := u.2; omega
    have : Nonempty (Fin C.D'.k) := ⟨C.torsoNode 0 C.hInt_ne ⟨0, h0_k⟩⟩
    -- Any two nodes in the same torso are reachable in `D'.tree`.
    have hsame : ∀ (i : ℕ) (hi : i < C.intNodes.length) (u v : Fin (C.Dt (C.intNodes[i]'hi)).k),
        C.D'.tree.Reachable (C.torsoNode i hi u) (C.torsoNode i hi v) := by
      intro i hi u v
      obtain ⟨p⟩ := (C.hDt_lean _ (List.getElem_mem hi)).1.2.2.1.connected.preconnected u v
      exact ⟨C.liftTorsoWalk hi p⟩
    -- Any two adjacent internal nodes in `𝒯` have reachable torso nodes in `D'.tree`.
    have hadj_step : ∀ (i₁ : ℕ) (hi₁ : i₁ < C.intNodes.length)
        (i₂ : ℕ) (hi₂ : i₂ < C.intNodes.length),
        C.𝒯.tree.Adj (C.intNodes[i₁]'hi₁) (C.intNodes[i₂]'hi₂) →
        ∀ (u₁ : Fin (C.Dt (C.intNodes[i₁]'hi₁)).k) (u₂ : Fin (C.Dt (C.intNodes[i₂]'hi₂)).k),
        C.D'.tree.Reachable (C.torsoNode i₁ hi₁ u₁) (C.torsoNode i₂ hi₂ u₂) := by
      intro i₁ hi₁ i₂ hi₂ hadj u₁ u₂
      obtain ⟨j, hj, hor⟩ := C.find_intEdge hadj
        ((C.hInt_mem _).mp (List.getElem_mem hi₁))
        ((C.hInt_mem _).mp (List.getElem_mem hi₂))
      obtain ⟨j₁, hj₁, j₂, hj₂, hx₁, hy₂, hadj1, hadj2⟩ := C.adhNode_adj_endpoints hj
      rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hq1 : j₁ = i₁ := C.intNodes_inj hj₁ hi₁ (hx₁.trans e1)
        have hq2 : j₂ = i₂ := C.intNodes_inj hj₂ hi₂ (hy₂.trans e2)
        subst hq1; subst hq2
        exact (hsame j₁ hj₁ u₁ _).trans (hadj1.symm.reachable.trans (hadj2.reachable.trans (hsame j₂ hj₂ _ u₂)))
      · have hq1 : j₁ = i₂ := C.intNodes_inj hj₁ hi₂ (hx₁.trans e1)
        have hq2 : j₂ = i₁ := C.intNodes_inj hj₂ hi₁ (hy₂.trans e2)
        subst hq1; subst hq2
        exact (hsame j₂ hj₂ u₁ _).trans (hadj2.symm.reachable.trans (hadj1.reachable.trans (hsame j₁ hj₁ _ u₂)))
    -- Reachability between any two torso nodes by induction on the path in `𝒯.tree`.
    have htorso_reach : ∀ (i₁ : ℕ) (hi₁ : i₁ < C.intNodes.length)
        (i₂ : ℕ) (hi₂ : i₂ < C.intNodes.length)
        (u₁ : Fin (C.Dt (C.intNodes[i₁]'hi₁)).k) (u₂ : Fin (C.Dt (C.intNodes[i₂]'hi₂)).k),
        C.D'.tree.Reachable (C.torsoNode i₁ hi₁ u₁) (C.torsoNode i₂ hi₂ u₂) := by
      intro i₁ hi₁ i₂ hi₂ u₁ u₂
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path (C.intNodes[i₁]'hi₁) (C.intNodes[i₂]'hi₂)
      have hall := C.path_between_internals_internal
        ((C.hInt_mem _).mp (List.getElem_mem hi₁))
        ((C.hInt_mem _).mp (List.getElem_mem hi₂)) hp
      have hwalk : ∀ {a b : C.𝒯.ι} (q : C.𝒯.tree.Walk a b),
          (∀ w ∈ q.support, 2 ≤ C.𝒯.tree.degree w) →
          ∀ (ia : ℕ) (hia : ia < C.intNodes.length) (ib : ℕ) (hib : ib < C.intNodes.length),
            C.intNodes[ia]'hia = a → C.intNodes[ib]'hib = b →
            ∀ (ua : Fin (C.Dt (C.intNodes[ia]'hia)).k) (ub : Fin (C.Dt (C.intNodes[ib]'hib)).k),
            C.D'.tree.Reachable (C.torsoNode ia hia ua) (C.torsoNode ib hib ub) := by
        intro a b q
        induction q with
        | nil =>
          intro _ ia hia ib hib ha hb ua ub
          have : ia = ib := C.intNodes_inj hia hib (ha.trans hb.symm)
          subst this; exact hsame ia hia ua ub
        | @cons a' b' c' hab' q' ih =>
          intro hq ia hia ic hic ha hc ua uc
          have hb' : 2 ≤ C.𝒯.tree.degree b' :=
            hq b' (List.mem_cons_of_mem a' (SimpleGraph.Walk.start_mem_support q'))
          obtain ⟨ib, hib, hbeq⟩ := C.idxOf_intNode hb'
          have hbk : 0 < (C.Dt (C.intNodes[ib]'hib)).k := by
            obtain ⟨w⟩ := (C.hDt_lean _ (List.getElem_mem hib)).1.2.2.1.connected.nonempty
            exact Nat.pos_of_ne_zero fun h0 => by have := w.2; omega
          have hadj' : C.𝒯.tree.Adj (C.intNodes[ia]'hia) (C.intNodes[ib]'hib) := by
            rw [ha, hbeq]; exact hab'
          exact (hadj_step ia hia ib hib hadj' ua ⟨0, hbk⟩).trans
            (ih (fun w hw => hq w (List.mem_cons_of_mem a' hw)) ib hib ic hic hbeq hc ⟨0, hbk⟩ uc)
      exact hwalk p hall i₁ hi₁ i₂ hi₂ rfl rfl u₁ u₂
    -- Every node reaches some torso node.
    have hto_torso : ∀ z : Fin C.D'.k,
        ∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
          C.D'.tree.Reachable z (C.torsoNode i hi u) := by
      intro z
      rcases C.classify_node z with ⟨i, hi, u, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨i, hi, u, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨i₁, hi₁, _, _, hx₁, _, hadj1, _⟩ := C.adhNode_adj_endpoints hj
        exact ⟨i₁, hi₁, ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, hadj1.reachable⟩
    refine { nonempty := ‹_›, preconnected := fun z₁ z₂ => ?_ }
    obtain ⟨i₁, hi₁, u₁, hr₁⟩ := hto_torso z₁
    obtain ⟨i₂, hi₂, u₂, hr₂⟩ := hto_torso z₂
    exact hr₁.trans ((htorso_reach i₁ hi₁ i₂ hi₂ u₁ u₂).trans hr₂.symm)
  refine ⟨hconn, ?_⟩
  -- Edge count: `Nat.card D'.tree.edgeSet + 1 = D'.k`.
  rw [Nat.card_fin]
  have hedge_card : Nat.card C.D'.tree.edgeSet = C.D'.treeEdges.length := by
    let f : Fin C.D'.treeEdges.length → C.D'.tree.edgeSet := fun idx =>
      let e := C.D'.treeEdges[idx.1]'idx.2
      have hv := C.hD'_edges_valid e (List.getElem_mem idx.2)
      ⟨s(⟨e.1, hv.1⟩, ⟨e.2, hv.2.1⟩), by
        rw [SimpleGraph.mem_edgeSet]
        exact ⟨fun h => hv.2.2 (congrArg Fin.val h), e, List.getElem_mem idx.2, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have h1 : (f a).1 = (f b).1 := congrArg Subtype.val hab
        dsimp only [f] at h1
        have hsym : s((C.D'.treeEdges[a.1]'a.2).1, (C.D'.treeEdges[a.1]'a.2).2) =
            s((C.D'.treeEdges[b.1]'b.2).1, (C.D'.treeEdges[b.1]'b.2).2) := by
          rcases Sym2.eq_iff.mp h1 with ⟨p1, p2⟩ | ⟨p1, p2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Fin.val p1, congrArg Fin.val p2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Fin.val p1, congrArg Fin.val p2⟩)
        have hinj := List.nodup_iff_injective_getElem.mp C.hD'_edges_nodup
        have ha' : a.1 < (C.D'.treeEdges.map fun e => s(e.1, e.2)).length := by simp [a.2]
        have hb' : b.1 < (C.D'.treeEdges.map fun e => s(e.1, e.2)).length := by simp [b.2]
        have hfeq : (⟨a.1, ha'⟩ : Fin (C.D'.treeEdges.map fun e => s(e.1, e.2)).length) = ⟨b.1, hb'⟩ :=
          hinj (by simpa using hsym)
        exact Fin.ext (Fin.mk.inj hfeq)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          obtain ⟨_, ed, hed_mem, hj⟩ := he
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed_mem
          refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
    rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]
  rw [hedge_card, C.hD'_edges_len, C.hD'_k]
  have hsum : ∀ m (hm : m ≤ C.intNodes.length),
      ((List.range m).map fun i => (C.Dt (C.intNodes.getD i (C.intNodes[0]'C.hInt_ne))).treeEdges.length).sum + m =
        C.off m := by
    intro m
    induction m with
    | zero => intro _; simp [C.hoff_zero]
    | succ m ih =>
      intro hm
      have hm_lt : m < C.intNodes.length := by omega
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [C.hoff_succ m hm_lt]
      have hget : C.intNodes.getD m (C.intNodes[0]'C.hInt_ne) = C.intNodes[m]'hm_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
      rw [hget]
      have hdt := (C.hDt_lean _ (List.getElem_mem hm_lt)).1
      have hlen := treeEdges_length_add_one hdt.1 hdt.2.1 hdt.2.2.1
      have hih := ih (by omega)
      omega
  have hsum_full := hsum C.intNodes.length le_rfl
  have hint_e := C.intEdges_length_add_one
  omega

/-- Because `G` is normal and `𝒯` has an internal node, every hyperedge `e ∈ E(G)` appears as
an edge of some internal torso `torso(t)` with identical vertex set, and hence `G.inc e` lies in
some bag of `D'`. -/
lemma exists_bag_covering_inc (C : CombineSpec) {e : ℕ} (he : e ∈ C.G.edges) :
    ∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
      C.G.inc e ⊆ C.D'.bag (C.torsoNode i hi u) := by
  classical
  let ℓ := C.𝒯.lmap.symm ⟨e, he⟩
  have hT := C.𝒯.isTree_of_nonempty ⟨ℓ.1⟩
  have h0_int := (C.hInt_mem _).mp (List.getElem_mem C.hInt_ne)
  have hne : ℓ.1 ≠ C.intNodes[0]'C.hInt_ne := by
    intro heq; have := ℓ.2; rw [heq] at this; omega
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path ℓ.1 (C.intNodes[0]'C.hInt_ne)
  let t := p.snd
  have hℓt : C.𝒯.tree.Adj ℓ.1 t := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  have ht_int : 2 ≤ C.𝒯.tree.degree t := by
    have hstep : ∀ {a b : C.𝒯.ι} (q : C.𝒯.tree.Walk a b), q.IsPath → a ≠ b →
        2 ≤ C.𝒯.tree.degree b → 2 ≤ C.𝒯.tree.degree q.snd := by
      intro a b q hqp hab hb_deg
      cases q with
      | nil => exact (hab rfl).elim
      | @cons _ t' _ hat' q' =>
        dsimp only [SimpleGraph.Walk.snd]
        cases q' with
        | nil => exact hb_deg
        | @cons _ w _ ht'w q'' =>
          have hnd := hqp.support_nodup
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hwn : w ≠ a := fun heq =>
            hnd.1 (List.mem_cons_of_mem t' (heq ▸ SimpleGraph.Walk.start_mem_support q''))
          have hcard : 2 ≤ (C.𝒯.tree.neighborFinset t').card :=
            Finset.one_lt_card.mpr ⟨a, (SimpleGraph.mem_neighborFinset ..).mpr hat'.symm,
              w, (SimpleGraph.mem_neighborFinset ..).mpr ht'w, hwn.symm⟩
          rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hstep p hp hne h0_int
  obtain ⟨i, hi, hti⟩ := C.idxOf_intNode ht_int
  have hℓ_val : C.𝒯.leafVal ℓ.1 ℓ.2 = e := by
    change (C.𝒯.lmap (C.𝒯.lmap.symm ⟨e, he⟩)).1 = e; simp
  have hadh_eq : C.𝒯.adh ℓ.1 t = C.G.inc e := by
    rw [SuperbranchDecomp.adh, C.𝒯.edgeSide_leaf ℓ.2 hℓt, hℓ_val]
    exact C.hG_norm.bd_singleton he
  have hsub_verts : C.G.inc e ⊆ (C.𝒯.torso t).verts := by
    rw [← hadh_eq]
    intro v hv
    exact HGraph.mem_verts.mpr ⟨ℓ.1, (SimpleGraph.mem_neighborFinset ..).mpr hℓt.symm, hv⟩
  -- Pull `G.inc e` back through `vMap t` to a clique `W` of `Pt t`.
  have hti_mem : t ∈ C.intNodes := hti ▸ List.getElem_mem hi
  let W : Finset ℕ := (Finset.range (C.Pt t).n).filter fun u => C.vMap t u ∈ C.G.inc e
  have hW_sub : W ⊆ Finset.range (C.Pt t).n := Finset.filter_subset _ _
  have hW_img : W.image (C.vMap t) = C.G.inc e := by
    ext v
    simp only [W, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
    · intro hv
      have hvt : v ∈ (C.𝒯.torso t).verts := hsub_verts hv
      rw [← C.hPt_verts t hti_mem] at hvt
      obtain ⟨u, hu_rng, rfl⟩ := Finset.mem_image.mp hvt
      exact ⟨u, ⟨hu_rng, hv⟩, rfl⟩
  have hW_cliq : ∀ u₁ ∈ W, ∀ u₂ ∈ W, u₁ ≠ u₂ → (C.Pt t).adj.Adj u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hne_u
    have hu₁' := Finset.mem_filter.mp hu₁
    have hu₂' := Finset.mem_filter.mp hu₂
    rw [C.hPt_adj t hti_mem u₁ (Finset.mem_range.mp hu₁'.1) u₂ (Finset.mem_range.mp hu₂'.1)]
    refine ⟨fun hEq => hne_u (C.hPt_inj t hti_mem hu₁'.1 hu₂'.1 hEq),
      ℓ.1, (SimpleGraph.mem_neighborFinset ..).mpr hℓt.symm, ?_, ?_⟩
    · change C.vMap t u₁ ∈ C.𝒯.adh ℓ.1 t; rw [hadh_eq]; exact hu₁'.2
    · change C.vMap t u₂ ∈ C.𝒯.adh ℓ.1 t; rw [hadh_eq]; exact hu₂'.2
  obtain ⟨u, hu⟩ := (C.hDt_lean t hti_mem).1.exists_bag_containing_clique hW_sub hW_cliq
  refine ⟨i, hi, hti.symm ▸ u, ?_⟩
  change C.G.inc e ⊆ C.D'.bag (C.off i + (hti.symm ▸ u).1)
  rw [C.hD'_bag_torso i hi _ (hti.symm ▸ u).2]
  have hcast : ∀ {a b : C.𝒯.ι} (h : a = b) (x : Fin (C.Dt b).k),
      ((C.Dt a).bag (h.symm ▸ x).1).image (C.vMap a) = ((C.Dt b).bag x.1).image (C.vMap b) := by
    rintro a _ rfl _; rfl
  rw [hcast hti u, ← hW_img]
  exact Finset.image_subset_image hu

lemma bag_subset_range (C : CombineSpec) (z : Fin C.D'.k) :
    ∀ v ∈ C.D'.bag z, v < C.PG.n := by
  intro v hv
  rw [← Finset.mem_range, C.hPG_verts]
  rcases C.classify_node z with ⟨i, hi, u, rfl⟩ | ⟨j, hj, rfl⟩
  · change v ∈ C.D'.bag (C.off i + u.1) at hv
    rw [C.hD'_bag_torso i hi u.1 u.2] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hw_lt : w < (C.Pt (C.intNodes[i]'hi)).n :=
      (C.hDt_lean _ (List.getElem_mem hi)).1.2.2.2.2.1 u w hw
    have hmem_t : C.vMap (C.intNodes[i]'hi) w ∈ (C.𝒯.torso (C.intNodes[i]'hi)).verts := by
      rw [← C.hPt_verts _ (List.getElem_mem hi)]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw_lt)
    obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp hmem_t
    exact C.G.bd_subset_verts _ hvs
  · change v ∈ C.D'.bag (C.off C.intNodes.length + j) at hv
    rw [C.hD'_bag_adh j hj] at hv
    exact C.G.bd_subset_verts _ hv

/-- **Korhonen, Main Lemma 4.8, Claim 1 (`the:highlevel:leanimplication:claim1`):** `D'` is a tree
decomposition of `P(G)`. -/
theorem isTreeDecomposition (C : CombineSpec) : C.D'.IsTreeDecomposition C.PG := by
  classical
  have hT := C.𝒯.isTree_of_nonempty ⟨C.intNodes[0]'C.hInt_ne⟩
  refine ⟨C.hD'_edges_valid, C.hD'_edges_nodup, C.isTree, fun h0 => by have := C.hPG_pos; omega,
    C.bag_subset_range, ?_, ?_, ?_⟩
  · -- Vertex cover
    intro v hv
    have hvG : v ∈ C.G.verts := C.hPG_verts ▸ Finset.mem_range.mpr hv
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hvG
    obtain ⟨i, hi, u, hsub⟩ := C.exists_bag_covering_inc he
    exact ⟨C.torsoNode i hi u, hsub hve⟩
  · -- Edge cover
    intro e he
    by_cases heq : e.1 = e.2
    · have hv : e.1 < C.PG.n := (C.hPG_valid e he).1
      have hvG : e.1 ∈ C.G.verts := C.hPG_verts ▸ Finset.mem_range.mpr hv
      obtain ⟨he', he'G, hve'⟩ := HGraph.mem_verts.mp hvG
      obtain ⟨i, hi, u, hsub⟩ := C.exists_bag_covering_inc he'G
      exact ⟨C.torsoNode i hi u, hsub hve', heq ▸ hsub hve'⟩
    · have hadj : C.PG.adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
      rw [C.hPG_adj] at hadj
      obtain ⟨_, he', he'G, h1, h2⟩ := hadj
      obtain ⟨i, hi, u, hsub⟩ := C.exists_bag_covering_inc he'G
      exact ⟨C.torsoNode i hi u, hsub h1, hsub h2⟩
  · -- Running intersection: `{z | v ∈ D'.bag z}` is connected in `D'.tree`.
    intro v hv
    have hvG : v ∈ C.G.verts := C.hPG_verts ▸ Finset.mem_range.mpr hv
    obtain ⟨e₀, he₀, hve₀⟩ := HGraph.mem_verts.mp hvG
    obtain ⟨i₀, hi₀, u₀, hsub₀⟩ := C.exists_bag_covering_inc he₀
    have : Nonempty {z : Fin C.D'.k // v ∈ C.D'.bag z} := ⟨⟨C.torsoNode i₀ hi₀ u₀, hsub₀ hve₀⟩⟩
    -- Helper: reachability inside the induced subgraph `{z | v ∈ D'.bag z}` within a single torso.
    have hsame_v : ∀ (i : ℕ) (hi : i < C.intNodes.length)
        (u₁ u₂ : Fin (C.Dt (C.intNodes[i]'hi)).k)
        (h₁ : v ∈ C.D'.bag (C.torsoNode i hi u₁)) (h₂ : v ∈ C.D'.bag (C.torsoNode i hi u₂)),
        (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
          ⟨C.torsoNode i hi u₁, h₁⟩ ⟨C.torsoNode i hi u₂, h₂⟩ := by
      intro i hi u₁ u₂ h₁ h₂
      have hti_mem := List.getElem_mem hi
      have hbag1 : v ∈ ((C.Dt (C.intNodes[i]'hi)).bag u₁).image (C.vMap (C.intNodes[i]'hi)) := by
        simpa [torsoNode, C.hD'_bag_torso i hi u₁.1 u₁.2] using h₁
      have hbag2 : v ∈ ((C.Dt (C.intNodes[i]'hi)).bag u₂).image (C.vMap (C.intNodes[i]'hi)) := by
        simpa [torsoNode, C.hD'_bag_torso i hi u₂.1 u₂.2] using h₂
      obtain ⟨w₁, hw₁, hvw₁⟩ := Finset.mem_image.mp hbag1
      obtain ⟨w₂, hw₂, hvw₂⟩ := Finset.mem_image.mp hbag2
      have hdt := (C.hDt_lean _ hti_mem).1
      have hw₁_lt : w₁ < (C.Pt (C.intNodes[i]'hi)).n := hdt.2.2.2.2.1 u₁ w₁ hw₁
      have hw₂_lt : w₂ < (C.Pt (C.intNodes[i]'hi)).n := hdt.2.2.2.2.1 u₂ w₂ hw₂
      have hweq : w₁ = w₂ := C.hPt_inj _ hti_mem (Finset.mem_range.mpr hw₁_lt)
        (Finset.mem_range.mpr hw₂_lt) (hvw₁.trans hvw₂.symm)
      subst hweq
      obtain ⟨p⟩ := (hdt.2.2.2.2.2.2.2 w₁ hw₁_lt).preconnected ⟨u₁, hw₁⟩ ⟨u₂, hw₂⟩
      let hom : ((C.Dt (C.intNodes[i]'hi)).tree.induce {t : Fin (C.Dt (C.intNodes[i]'hi)).k | w₁ ∈ (C.Dt (C.intNodes[i]'hi)).bag t}) →g
          (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}) :=
        { toFun := fun a => ⟨C.torsoNode i hi a.1, by
            change v ∈ C.D'.bag (C.off i + a.1.1)
            rw [C.hD'_bag_torso i hi a.1.1 a.1.2, ← hvw₁]
            exact Finset.mem_image_of_mem _ a.2⟩
          map_rel' := fun hadj => (C.hD'_adj_iff _ _).mpr (Or.inl ⟨i, hi, _, _, hadj, rfl, rfl⟩) }
      exact ⟨p.map hom⟩
    -- Helper: every node in `{z | v ∈ D'.bag z}` reaches some torso node in `{z | v ∈ D'.bag z}`.
    have hto_t : ∀ z : {z : Fin C.D'.k // v ∈ C.D'.bag z},
        ∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k)
          (hz' : v ∈ C.D'.bag (C.torsoNode i hi u)),
          (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable z ⟨C.torsoNode i hi u, hz'⟩ := by
      rintro ⟨z, hz⟩
      rcases C.classify_node z with ⟨i, hi, u, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨i, hi, u, hz, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨i₁, hi₁, _, _, hx₁, _, hadj1, _⟩ := C.adhNode_adj_endpoints hj
        have hv_adh : v ∈ C.𝒯.adh (C.intEdges[j]'hj).1 (C.intEdges[j]'hj).2 := by
          simpa [adhNode, C.hD'_bag_adh j hj] using hz
        have hv_att : v ∈ C.D'.bag (C.torsoNode i₁ hi₁ ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩) := by
          change v ∈ C.D'.bag (C.off i₁ + C.att1 j)
          rw [C.hD'_bag_torso i₁ hi₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
          have hsub := C.hAtt1_sub j hj hv_adh
          simpa [hx₁] using hsub
        exact ⟨i₁, hi₁, ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, hv_att,
          SimpleGraph.Adj.reachable hadj1⟩
    -- Helper: reachability across a single internal edge `x ~ y` with `v ∈ adh(x, y)`.
    have hstep_v : ∀ (i₁ : ℕ) (hi₁ : i₁ < C.intNodes.length)
        (i₂ : ℕ) (hi₂ : i₂ < C.intNodes.length),
        C.𝒯.tree.Adj (C.intNodes[i₁]'hi₁) (C.intNodes[i₂]'hi₂) →
        v ∈ C.𝒯.adh (C.intNodes[i₁]'hi₁) (C.intNodes[i₂]'hi₂) →
        ∀ (u₁ : Fin (C.Dt (C.intNodes[i₁]'hi₁)).k) (u₂ : Fin (C.Dt (C.intNodes[i₂]'hi₂)).k)
          (h₁ : v ∈ C.D'.bag (C.torsoNode i₁ hi₁ u₁)) (h₂ : v ∈ C.D'.bag (C.torsoNode i₂ hi₂ u₂)),
        (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
          ⟨C.torsoNode i₁ hi₁ u₁, h₁⟩ ⟨C.torsoNode i₂ hi₂ u₂, h₂⟩ := by
      intro i₁ hi₁ i₂ hi₂ hadj hv_adh u₁ u₂ h₁ h₂
      obtain ⟨j, hj, hor⟩ := C.find_intEdge hadj
        ((C.hInt_mem _).mp (List.getElem_mem hi₁))
        ((C.hInt_mem _).mp (List.getElem_mem hi₂))
      obtain ⟨j₁, hj₁, j₂, hj₂, hx₁, hy₂, hadj1, hadj2⟩ := C.adhNode_adj_endpoints hj
      have hv_e : v ∈ C.𝒯.adh (C.intEdges[j]'hj).1 (C.intEdges[j]'hj).2 := by
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact hv_adh
        · rw [e1, e2, C.𝒯.adh_symm hadj]; exact hv_adh
      have hv_α : v ∈ C.D'.bag (C.adhNode j hj) := by
        change v ∈ C.D'.bag (C.off C.intNodes.length + j)
        rw [C.hD'_bag_adh j hj]; exact hv_e
      have hv_a1 : v ∈ C.D'.bag (C.torsoNode j₁ hj₁ ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩) := by
        change v ∈ C.D'.bag (C.off j₁ + C.att1 j)
        rw [C.hD'_bag_torso j₁ hj₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
        simpa [hx₁] using C.hAtt1_sub j hj hv_e
      have hv_a2 : v ∈ C.D'.bag (C.torsoNode j₂ hj₂ ⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩) := by
        change v ∈ C.D'.bag (C.off j₂ + C.att2 j)
        rw [C.hD'_bag_torso j₂ hj₂ (C.att2 j) (hy₂ ▸ C.hAtt2_lt j hj)]
        simpa [hy₂] using C.hAtt2_sub j hj hv_e
      rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hq1 : j₁ = i₁ := C.intNodes_inj hj₁ hi₁ (hx₁.trans e1)
        have hq2 : j₂ = i₂ := C.intNodes_inj hj₂ hi₂ (hy₂.trans e2)
        subst hq1; subst hq2
        have hr_1 : (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
            ⟨C.torsoNode j₁ hj₁ ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, hv_a1⟩ ⟨C.adhNode j hj, hv_α⟩ :=
          SimpleGraph.Adj.reachable hadj1.symm
        have hr_2 : (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
            ⟨C.adhNode j hj, hv_α⟩ ⟨C.torsoNode j₂ hj₂ ⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩, hv_a2⟩ :=
          SimpleGraph.Adj.reachable hadj2
        exact (hsame_v j₁ hj₁ u₁ _ h₁ hv_a1).trans (hr_1.trans (hr_2.trans (hsame_v j₂ hj₂ _ u₂ hv_a2 h₂)))
      · have hq1 : j₁ = i₂ := C.intNodes_inj hj₁ hi₂ (hx₁.trans e1)
        have hq2 : j₂ = i₁ := C.intNodes_inj hj₂ hi₁ (hy₂.trans e2)
        subst hq1; subst hq2
        have hr_1 : (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
            ⟨C.torsoNode j₂ hj₂ ⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩, hv_a2⟩ ⟨C.adhNode j hj, hv_α⟩ :=
          SimpleGraph.Adj.reachable hadj2.symm
        have hr_2 : (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
            ⟨C.adhNode j hj, hv_α⟩ ⟨C.torsoNode j₁ hj₁ ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, hv_a1⟩ :=
          SimpleGraph.Adj.reachable hadj1
        exact (hsame_v j₂ hj₂ u₁ _ h₁ hv_a2).trans (hr_1.trans (hr_2.trans (hsame_v j₁ hj₁ _ u₂ hv_a1 h₂)))
    -- Every vertex of `D'.bag (torsoNode i hi u)` lies in `𝒯.bag (intNodes[i])`.
    have hbag_sub_𝒯 : ∀ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
        v ∈ C.D'.bag (C.torsoNode i hi u) → v ∈ C.𝒯.bag (C.intNodes[i]'hi) := by
      intro i hi u hvu
      have hmem : v ∈ ((C.Dt (C.intNodes[i]'hi)).bag u).image (C.vMap (C.intNodes[i]'hi)) := by
        simpa [torsoNode, C.hD'_bag_torso i hi u.1 u.2] using hvu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      have hw_lt := (C.hDt_lean _ (List.getElem_mem hi)).1.2.2.2.2.1 u w hw
      have hvt : C.vMap (C.intNodes[i]'hi) w ∈ (C.𝒯.torso (C.intNodes[i]'hi)).verts := by
        rw [← C.hPt_verts _ (List.getElem_mem hi)]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw_lt)
      have hdeg := (C.hInt_mem _).mp (List.getElem_mem hi)
      unfold SuperbranchDecomp.bag
      rw [dite_eq_right (by omega : ¬ C.𝒯.tree.degree (C.intNodes[i]'hi) ≤ 1)]
      exact hvt
    refine { nonempty := ‹_›, preconnected := fun z₁ z₂ => ?_ }
    obtain ⟨i₁, hi₁, u₁, h₁, hr₁⟩ := hto_t z₁
    obtain ⟨i₂, hi₂, u₂, h₂, hr₂⟩ := hto_t z₂
    have hv₁ : v ∈ C.𝒯.bag (C.intNodes[i₁]'hi₁) := hbag_sub_𝒯 i₁ hi₁ u₁ h₁
    have hv₂ : v ∈ C.𝒯.bag (C.intNodes[i₂]'hi₂) := hbag_sub_𝒯 i₂ hi₂ u₂ h₂
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path (C.intNodes[i₁]'hi₁) (C.intNodes[i₂]'hi₂)
    have hall_int := C.path_between_internals_internal
      ((C.hInt_mem _).mp (List.getElem_mem hi₁))
      ((C.hInt_mem _).mp (List.getElem_mem hi₂)) hp
    -- On every edge `a ~ b` of `p`, `v ∈ 𝒯.adh a b`.
    have hwalk_v : ∀ {a b : C.𝒯.ι} (q : C.𝒯.tree.Walk a b),
        q.IsPath → (∀ w ∈ q.support, 2 ≤ C.𝒯.tree.degree w) →
        v ∈ C.𝒯.bag a → v ∈ C.𝒯.bag b →
        ∀ (ia : ℕ) (hia : ia < C.intNodes.length) (ib : ℕ) (hib : ib < C.intNodes.length),
          C.intNodes[ia]'hia = a → C.intNodes[ib]'hib = b →
          ∀ (ua : Fin (C.Dt (C.intNodes[ia]'hia)).k) (ub : Fin (C.Dt (C.intNodes[ib]'hib)).k)
            (ha' : v ∈ C.D'.bag (C.torsoNode ia hia ua)) (hb' : v ∈ C.D'.bag (C.torsoNode ib hib ub)),
          (C.D'.tree.induce {z : Fin C.D'.k | v ∈ C.D'.bag z}).Reachable
            ⟨C.torsoNode ia hia ua, ha'⟩ ⟨C.torsoNode ib hib ub, hb'⟩ := by
      intro a b q
      induction q with
      | nil =>
        intro _ _ _ _ ia hia ib hib ha hb ua ub ha' hb'
        have : ia = ib := C.intNodes_inj hia hib (ha.trans hb.symm)
        subst this; exact hsame_v ia hia ua ub ha' hb'
      | @cons a' b' c' hab' q' ih =>
        intro hqp hq hva hvc ia hia ic hic ha hc ua uc ha' hc'
        have hb' : 2 ≤ C.𝒯.tree.degree b' :=
          hq b' (List.mem_cons_of_mem a' (SimpleGraph.Walk.start_mem_support q'))
        obtain ⟨ib, hib, hbeq⟩ := C.idxOf_intNode hb'
        -- `a' ∈ treeBranch b' a'` and `c' ∈ treeBranch a' b'` (since `a' ∉ q'.support`)!
        have ha'_not_q' : a' ∉ q'.support := by
          have hnd := hqp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have ha_br : a' ∈ treeBranch C.𝒯.tree b' a' := adj_mem_treeBranch hT hab'.symm
        have hc_br : c' ∈ treeBranch C.𝒯.tree a' b' := by
          have hq'p : q'.IsPath := hqp.of_cons
          have hp_ac : (SimpleGraph.Walk.cons hab' q').IsPath := hqp
          have hb_on : b' ∈ (SimpleGraph.Walk.cons hab' q').support :=
            List.mem_cons_of_mem a' (SimpleGraph.Walk.start_mem_support q')
          exact (mem_treeBranch_iff_mem_path_support hT hab' hp_ac).mpr hb_on
        have hv_side1 : v ∈ C.G.edgeVerts (C.𝒯.edgeSide a' b') :=
          C.𝒯.bag_subset_edgeVerts_of_treeBranch hab' ha_br hva
        have hv_side2 : v ∈ C.G.edgeVerts (C.𝒯.edgeSide b' a') :=
          C.𝒯.bag_subset_edgeVerts_of_treeBranch hab'.symm hc_br hvc
        have hv_adh : v ∈ C.𝒯.adh a' b' := by
          rw [SuperbranchDecomp.adh, C.G.bd_eq_inter (C.𝒯.edgeSide_subset a' b'),
            ← C.𝒯.edgeSide_symm hab']
          exact Finset.mem_inter.mpr ⟨hv_side1, hv_side2⟩
        have hadj_ab : C.𝒯.tree.Adj (C.intNodes[ia]'hia) (C.intNodes[ib]'hib) := by
          rw [ha, hbeq]; exact hab'
        have hv_adh' : v ∈ C.𝒯.adh (C.intNodes[ia]'hia) (C.intNodes[ib]'hib) := by
          rw [ha, hbeq]; exact hv_adh
        -- Find a bag `ub` in `Dt (intNodes[ib])` containing `v` (via `att` of edge `a' ~ b'`)!
        obtain ⟨j, hj, hor⟩ := C.find_intEdge hadj_ab
          ((C.hInt_mem _).mp (List.getElem_mem hia))
          ((C.hInt_mem _).mp (List.getElem_mem hib))
        obtain ⟨j₁, hj₁, j₂, hj₂, hx₁, hy₂, _, _⟩ := C.adhNode_adj_endpoints hj
        have hv_e : v ∈ C.𝒯.adh (C.intEdges[j]'hj).1 (C.intEdges[j]'hj).2 := by
          rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2]; exact hv_adh'
          · rw [e1, e2, C.𝒯.adh_symm hadj_ab]; exact hv_adh'
        have ⟨ub, hub⟩ : ∃ ub : Fin (C.Dt (C.intNodes[ib]'hib)).k,
            v ∈ C.D'.bag (C.torsoNode ib hib ub) := by
          rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have hq2 : j₂ = ib := C.intNodes_inj hj₂ hib (hy₂.trans e2)
            subst hq2
            refine ⟨⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩, ?_⟩
            change v ∈ C.D'.bag (C.off j₂ + C.att2 j)
            rw [C.hD'_bag_torso j₂ hj₂ (C.att2 j) (hy₂ ▸ C.hAtt2_lt j hj)]
            simpa [hy₂] using C.hAtt2_sub j hj hv_e
          · have hq1 : j₁ = ib := C.intNodes_inj hj₁ hib (hx₁.trans e1)
            subst hq1
            refine ⟨⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, ?_⟩
            change v ∈ C.D'.bag (C.off j₁ + C.att1 j)
            rw [C.hD'_bag_torso j₁ hj₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
            simpa [hx₁] using C.hAtt1_sub j hj hv_e
        have hvb : v ∈ C.𝒯.bag b' := hbeq ▸ hbag_sub_𝒯 ib hib ub hub
        exact (hstep_v ia hia ib hib hadj_ab hv_adh' ua ub ha' hub).trans
          (ih hqp.of_cons (fun w hw => hq w (List.mem_cons_of_mem a' hw)) hvb hvc ib hib ic hic hbeq hc ub uc hub hc')
    exact hr₁.trans ((hwalk_v p hp hall_int hv₁ hv₂ i₁ hi₁ i₂ hi₂ rfl rfl u₁ u₂ h₁ h₂).trans hr₂.symm)

/-! ## Claim 2: `D'` is `k`-lean -/

lemma adhesion_lt_k (C : CombineSpec) (a b : Fin C.D'.k) (hab : C.D'.tree.Adj a b) :
    (C.D'.bag a ∩ C.D'.bag b).card < C.k := by
  classical
  rcases (C.hD'_adj_iff a b).mp hab with
    ⟨i, hi, u, v, huv, ha, hb⟩ | ⟨j, hj, i₁, hi₁, hx₁, hdir⟩ | ⟨j, hj, i₂, hi₂, hy₂, hdir⟩
  · rw [ha, hb, C.hD'_bag_torso i hi u.1 u.2, C.hD'_bag_torso i hi v.1 v.2]
    have hdt := C.hDt_lean _ (List.getElem_mem hi)
    have hsub_u : (C.Dt (C.intNodes[i]'hi)).bag u ⊆ Finset.range (C.Pt (C.intNodes[i]'hi)).n :=
      fun w hw => Finset.mem_range.mpr (hdt.1.2.2.2.2.1 u w hw)
    have hsub_v : (C.Dt (C.intNodes[i]'hi)).bag v ⊆ Finset.range (C.Pt (C.intNodes[i]'hi)).n :=
      fun w hw => Finset.mem_range.mpr (hdt.1.2.2.2.2.1 v w hw)
    have hinj := C.hPt_inj _ (List.getElem_mem hi)
    have hinter : ((C.Dt (C.intNodes[i]'hi)).bag u).image (C.vMap (C.intNodes[i]'hi)) ∩
        ((C.Dt (C.intNodes[i]'hi)).bag v).image (C.vMap (C.intNodes[i]'hi)) =
        ((C.Dt (C.intNodes[i]'hi)).bag u ∩ (C.Dt (C.intNodes[i]'hi)).bag v).image
          (C.vMap (C.intNodes[i]'hi)) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
        have : x = y := hinj (hsub_u hx) (hsub_v hy) hxy.symm
        subst this; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
    rw [hinter]
    calc (((C.Dt (C.intNodes[i]'hi)).bag u ∩ (C.Dt (C.intNodes[i]'hi)).bag v).image _).card
        ≤ ((C.Dt (C.intNodes[i]'hi)).bag u ∩ (C.Dt (C.intNodes[i]'hi)).bag v).card := Finset.card_image_le
      _ < C.k := hdt.2.1 u v huv
  · have he := C.hEdge_int _ (List.getElem_mem hj)
    have hlt := C.hInt_adh _ _ he.1 he.2.1 he.2.2
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · change (C.D'.bag a.1 ∩ C.D'.bag b.1).card < C.k
      rw [ha, C.hD'_bag_adh j hj]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hlt
    · change (C.D'.bag a.1 ∩ C.D'.bag b.1).card < C.k
      rw [hb, C.hD'_bag_adh j hj]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hlt
  · have he := C.hEdge_int _ (List.getElem_mem hj)
    have hlt := C.hInt_adh _ _ he.1 he.2.1 he.2.2
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · change (C.D'.bag a.1 ∩ C.D'.bag b.1).card < C.k
      rw [ha, C.hD'_bag_adh j hj]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hlt
    · change (C.D'.bag a.1 ∩ C.D'.bag b.1).card < C.k
      rw [hb, C.hD'_bag_adh j hj]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hlt

/-- Pushing a witness endpoint off an adhesion node `α_{xy}` onto its neighbor `c_{xy}`. -/
private lemma push_witness_left (C : CombineSpec) {A B : Finset ℕ} {za zb : Fin C.D'.k}
    (hw : C.D'.IsNonLeanWitness C.PG C.k A B za zb) :
    ∃ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
      C.D'.IsNonLeanWitness C.PG C.k A B (C.torsoNode i hi u) zb := by
  classical
  rcases C.classify_node za with ⟨i, hi, u, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨i, hi, u, hw⟩
  · obtain ⟨i₁, hi₁, _, _, hx₁, _, hadj1, _⟩ := C.adhNode_adj_endpoints hj
    let c₁ := C.torsoNode i₁ hi₁ ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩
    have hsub : C.D'.bag (C.adhNode j hj) ⊆ C.D'.bag c₁ := by
      change C.D'.bag (C.off C.intNodes.length + j) ⊆ C.D'.bag (C.off i₁ + C.att1 j)
      rw [C.hD'_bag_adh j hj, C.hD'_bag_torso i₁ hi₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
      simpa [hx₁] using C.hAtt1_sub j hj
    refine ⟨i₁, hi₁, ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, hw.1, hw.2.1,
      lt_of_lt_of_le hw.2.2.1 (Finset.card_le_card (Finset.inter_subset_inter_right hsub)),
      hw.2.2.2.1, ?_⟩
    rintro S ⟨p, hp, u, v, huv_e, rfl⟩
    have hT' := C.isTree
    by_cases hα : C.adhNode j hj ∈ p.support
    · -- `p` passes through `adhNode j hj`, so `p = cons hadj1.symm (p.dropUntil α)`!
      let q := p.dropUntil (C.adhNode j hj) hα
      have hqp : q.IsPath := hp.dropUntil hα
      by_cases huv_q : s(u, v) ∈ q.edges
      · exact hw.2.2.2.2 _ ⟨q, hqp, u, v, huv_q, rfl⟩
      · -- Then `s(u, v)` is on `p.takeUntil α`, which by uniqueness of paths is the 1-edge path `c₁ ~ α`!
        let r := p.takeUntil (C.adhNode j hj) hα
        have hrp : r.IsPath := hp.takeUntil hα
        have hreq : r = SimpleGraph.Walk.cons hadj1.symm SimpleGraph.Walk.nil :=
          congrArg Subtype.val ((hT'.isAcyclic.subsingleton_path c₁ (C.adhNode j hj)).elim
            ⟨r, hrp⟩ ⟨SimpleGraph.Walk.cons hadj1.symm .nil,
              SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
                (by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact hadj1.ne.symm)⟩)
        have huv_r : s(u, v) ∈ r.edges := by
          have happ := SimpleGraph.Walk.take_spec p hα
          rw [← happ, SimpleGraph.Walk.edges_append, List.mem_append] at huv_e
          exact huv_e.resolve_right huv_q
        rw [hreq] at huv_r
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at huv_r
        have hbag_eq : C.D'.bag u ∩ C.D'.bag v = C.D'.bag (C.adhNode j hj) := by
          rcases Sym2.eq_iff.mp huv_r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.inter_eq_right.mpr hsub
          · exact Finset.inter_eq_left.mpr hsub
        rw [hbag_eq]
        exact lt_of_lt_of_le hw.2.2.1 (Finset.card_le_card Finset.inter_subset_left)
    · -- `adhNode j hj ∉ p.support`, so `cons hadj1 p` is a path from `adhNode j hj` to `zb`!
      have hcp : (SimpleGraph.Walk.cons hadj1 p).IsPath := SimpleGraph.Walk.IsPath.cons hp hα
      exact hw.2.2.2.2 _ ⟨SimpleGraph.Walk.cons hadj1 p, hcp, u, v,
        List.mem_cons_of_mem _ huv_e, rfl⟩

/-- No witness `(C, D, (i, u₁), (i, u₂))` exists inside a single torso when `(C, D)` respects
all adhesions of `𝒯`. -/
private lemma no_witness_same_torso (C : CombineSpec) {A B : Finset ℕ}
    (hcov : A ∪ B = C.G.verts)
    (_hcut : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ C.G.primalSimple.Adj u v)
    (hord : (A ∩ B).card < C.k)
    (hadh_side : ∀ x y : C.𝒯.ι, C.𝒯.tree.Adj x y → C.𝒯.adh x y ⊆ A ∨ C.𝒯.adh x y ⊆ B)
    {i : ℕ} (hi : i < C.intNodes.length)
    (u₁ u₂ : Fin (C.Dt (C.intNodes[i]'hi)).k)
    (h1 : (A ∩ B).card < (C.D'.bag (C.torsoNode i hi u₁) ∩ A).card)
    (h2 : (A ∩ B).card < (C.D'.bag (C.torsoNode i hi u₂) ∩ B).card)
    (hpath : ∀ S, C.D'.IsPathAdhesion (C.torsoNode i hi u₁) (C.torsoNode i hi u₂) S →
      (A ∩ B).card < S.card) : False := by
  classical
  let t := C.intNodes[i]'hi
  have ht_mem : t ∈ C.intNodes := List.getElem_mem hi
  let Pt := C.Pt t
  let Dt := C.Dt t
  let vm := C.vMap t
  let A' : Finset ℕ := (Finset.range Pt.n).filter fun w => vm w ∈ A
  let B' : Finset ℕ := (Finset.range Pt.n).filter fun w => vm w ∈ B
  have hAB'_cov : A' ∪ B' = Finset.range Pt.n := by
    ext w
    simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw
      have hvm_t : vm w ∈ (C.𝒯.torso t).verts := by
        rw [← C.hPt_verts t ht_mem]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw)
      have hvm_G : vm w ∈ C.G.verts := by
        obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp hvm_t
        exact C.G.bd_subset_verts _ hvs
      rw [← hcov, Finset.mem_union] at hvm_G
      rcases hvm_G with hA | hB
      · exact Or.inl ⟨hw, hA⟩
      · exact Or.inr ⟨hw, hB⟩
  have hAB'_cut : ∀ u ∈ A' \ B', ∀ v ∈ B' \ A', ¬ Pt.adj.Adj u v := by
    intro u hu v hv hadj
    have hu' := Finset.mem_sdiff.mp hu
    have hv' := Finset.mem_sdiff.mp hv
    have hu_lt : u < Pt.n := Finset.mem_range.mp (Finset.mem_filter.mp hu'.1).1
    have hv_lt : v < Pt.n := Finset.mem_range.mp (Finset.mem_filter.mp hv'.1).1
    have huA : vm u ∈ A := (Finset.mem_filter.mp hu'.1).2
    have huB : vm u ∉ B := fun h => hu'.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, h⟩)
    have hvB : vm v ∈ B := (Finset.mem_filter.mp hv'.1).2
    have hvA : vm v ∉ A := fun h => hv'.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, h⟩)
    rw [C.hPt_adj t ht_mem u hu_lt v hv_lt] at hadj
    obtain ⟨_, s, hs_nbr, hus, hvs⟩ := hadj
    have hst : C.𝒯.tree.Adj s t := ((SimpleGraph.mem_neighborFinset ..).mp hs_nbr).symm
    rcases hadh_side s t hst with hsubA | hsubB
    · exact hvA (hsubA hvs)
    · exact huB (hsubB hus)
  have hinj : Set.InjOn vm (Finset.range Pt.n) := C.hPt_inj t ht_mem
  have hinter_le : (A' ∩ B').card ≤ (A ∩ B).card := by
    have hsub : (A' ∩ B').image vm ⊆ A ∩ B := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hw' := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩
    have hinj' : Set.InjOn vm (↑(A' ∩ B') : Set ℕ) :=
      hinj.mono fun w hw => Finset.filter_subset _ _ (Finset.mem_inter.mp hw).1
    rw [← Finset.card_image_of_injOn hinj']
    exact Finset.card_le_card hsub
  have hdt := C.hDt_lean t ht_mem
  have hbag_img : ∀ (u : Fin Dt.k) (X : Finset ℕ),
      (Dt.bag u ∩ (Finset.range Pt.n).filter (fun w => vm w ∈ X)).card =
        (C.D'.bag (C.torsoNode i hi u) ∩ X).card := by
    intro u X
    have hsub_u : Dt.bag u ⊆ Finset.range Pt.n := fun w hw =>
      Finset.mem_range.mpr (hdt.1.2.2.2.2.1 u w hw)
    have himg : (Dt.bag u ∩ (Finset.range Pt.n).filter (fun w => vm w ∈ X)).image vm =
        C.D'.bag (C.torsoNode i hi u) ∩ X := by
      change _ = C.D'.bag (C.off i + u.1) ∩ X
      rw [C.hD'_bag_torso i hi u.1 u.2]
      ext x
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨hw1, _, hw2⟩, rfl⟩; exact ⟨⟨w, hw1, rfl⟩, hw2⟩
      · rintro ⟨⟨w, hw1, rfl⟩, hw2⟩; exact ⟨w, ⟨hw1, hsub_u hw1, hw2⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans hsub_u)))]
  have hwit : Dt.IsNonLeanWitness Pt C.k A' B' u₁ u₂ := by
    refine ⟨⟨hAB'_cov, hAB'_cut⟩, lt_of_le_of_lt hinter_le hord,
      lt_of_le_of_lt hinter_le (by rw [hbag_img u₁ A]; exact h1),
      lt_of_le_of_lt hinter_le (by rw [hbag_img u₂ B]; exact h2), ?_⟩
    rintro S ⟨p, hp, a, b, hab_e, rfl⟩
    let p' := C.liftTorsoWalk hi p
    have hp' : p'.IsPath := C.liftTorsoWalk_isPath hi hp
    have hab_e' : s(C.torsoNode i hi a, C.torsoNode i hi b) ∈ p'.edges := by
      dsimp only [p', liftTorsoWalk]
      rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨s(a, b), hab_e, rfl⟩
    have hcard_lt := hpath _ ⟨p', hp', C.torsoNode i hi a, C.torsoNode i hi b, hab_e', rfl⟩
    have hcard_eq : (C.D'.bag (C.torsoNode i hi a) ∩ C.D'.bag (C.torsoNode i hi b)).card =
        (Dt.bag a ∩ Dt.bag b).card := by
      change (C.D'.bag (C.off i + a.1) ∩ C.D'.bag (C.off i + b.1)).card = _
      rw [C.hD'_bag_torso i hi a.1 a.2, C.hD'_bag_torso i hi b.1 b.2]
      have hsub_a : Dt.bag a ⊆ Finset.range Pt.n := fun w hw =>
        Finset.mem_range.mpr (hdt.1.2.2.2.2.1 a w hw)
      have hsub_b : Dt.bag b ⊆ Finset.range Pt.n := fun w hw =>
        Finset.mem_range.mpr (hdt.1.2.2.2.2.1 b w hw)
      have heq : (Dt.bag a).image vm ∩ (Dt.bag b).image vm = (Dt.bag a ∩ Dt.bag b).image vm := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
          have : w₁ = w₂ := hinj (hsub_a hw₁) (hsub_b hw₂) hEq.symm
          subst this; exact ⟨w₁, ⟨hw₁, hw₂⟩, rfl⟩
        · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩; exact ⟨⟨w, hw₁, rfl⟩, ⟨w, hw₂, rfl⟩⟩
      rw [heq, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans hsub_a)))]
    omega
  exact ((TreeDecomp.isLean_iff_no_nonLeanWitness hdt.1).mp hdt).2 ⟨A', B', u₁, u₂, hwit⟩

/-- **Korhonen, Main Lemma 4.8, Claim 2 (`the:highlevel:leanimplication:claim2`):** `D'` is a
`k`-lean tree decomposition of `P(G)`. -/
theorem isLean (C : CombineSpec) : C.D'.IsLean C.PG C.k := by
  classical
  have hD' := C.isTreeDecomposition
  rw [TreeDecomp.isLean_iff_no_nonLeanWitness hD']
  refine ⟨C.adhesion_lt_k, ?_⟩
  rintro ⟨A₀, B₀, za₀, zb₀, hw₀⟩
  -- Step 1: push both endpoints onto torso nodes.
  obtain ⟨i₁, hi₁, u₁, hw₁⟩ := C.push_witness_left hw₀
  have hw₁_symm : C.D'.IsNonLeanWitness C.PG C.k B₀ A₀ zb₀ (C.torsoNode i₁ hi₁ u₁) :=
    ⟨hw₁.1.symm, by rw [Finset.inter_comm]; exact hw₁.2.1,
     by rw [Finset.inter_comm]; exact hw₁.2.2.2.1,
     by rw [Finset.inter_comm]; exact hw₁.2.2.1,
     fun S ⟨p, hp, a, b, he, hS⟩ => by
       rw [Finset.inter_comm]
       exact hw₁.2.2.2.2 S ⟨p.reverse, hp.reverse, a, b, by simpa using he, hS⟩⟩
  obtain ⟨i₂, hi₂, u₂, hw₂_symm⟩ := C.push_witness_left hw₁_symm
  have hw₂ : C.D'.IsNonLeanWitness C.PG C.k A₀ B₀ (C.torsoNode i₁ hi₁ u₁) (C.torsoNode i₂ hi₂ u₂) :=
    ⟨hw₂_symm.1.symm, by rw [Finset.inter_comm]; exact hw₂_symm.2.1,
     by rw [Finset.inter_comm]; exact hw₂_symm.2.2.2.1,
     by rw [Finset.inter_comm]; exact hw₂_symm.2.2.1,
     fun S ⟨p, hp, a, b, he, hS⟩ => by
       rw [Finset.inter_comm]
       exact hw₂_symm.2.2.2.2 S ⟨p.reverse, hp.reverse, a, b, by simpa using he, hS⟩⟩
  -- Step 2: apply Lemma 14.1 (`exists_parallel_primal_cut`) to get `(A, B)` parallel with all
  -- separations of `𝒯`.
  let t₁ := C.intNodes[i₁]'hi₁
  let t₂ := C.intNodes[i₂]'hi₂
  have ht₁ : 2 ≤ C.𝒯.tree.degree t₁ := (C.hInt_mem t₁).mp (List.getElem_mem hi₁)
  have ht₂ : 2 ≤ C.𝒯.tree.degree t₂ := (C.hInt_mem t₂).mp (List.getElem_mem hi₂)
  let X₁ := C.D'.bag (C.torsoNode i₁ hi₁ u₁) ∩ A₀
  let X₂ := C.D'.bag (C.torsoNode i₂ hi₂ u₂) ∩ B₀
  have hbag_sub_torso : ∀ (i : ℕ) (hi : i < C.intNodes.length) (u : Fin (C.Dt (C.intNodes[i]'hi)).k),
      C.D'.bag (C.torsoNode i hi u) ⊆ (C.𝒯.torso (C.intNodes[i]'hi)).verts := by
    intro i hi u v hv
    change v ∈ C.D'.bag (C.off i + u.1) at hv
    rw [C.hD'_bag_torso i hi u.1 u.2] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hw_lt := (C.hDt_lean _ (List.getElem_mem hi)).1.2.2.2.2.1 u w hw
    rw [← C.hPt_verts _ (List.getElem_mem hi)]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw_lt)
  have hA₀B₀_cov : A₀ ∪ B₀ = C.G.verts := hw₂.1.1.trans C.hPG_verts
  have hA₀B₀_cut : ∀ u ∈ A₀ \ B₀, ∀ v ∈ B₀ \ A₀, ¬ C.G.primalSimple.Adj u v := by
    rw [← C.hPG_adj]; exact hw₂.1.2
  obtain ⟨A, B, hAB_cov, hAB_cut, hX₁A, hX₂B, hAB_le, hpar⟩ :=
    C.𝒯.exists_parallel_primal_cut C.hInt_dwl ht₁ ht₂
      (Finset.inter_subset_left.trans (hbag_sub_torso i₁ hi₁ u₁))
      (Finset.inter_subset_left.trans (hbag_sub_torso i₂ hi₂ u₂))
      hA₀B₀_cov hA₀B₀_cut Finset.inter_subset_right Finset.inter_subset_right
  have hadh_side : ∀ x y : C.𝒯.ι, C.𝒯.tree.Adj x y → C.𝒯.adh x y ⊆ A ∨ C.𝒯.adh x y ⊆ B := by
    intro x y hxy
    have hadh_sub1 : C.𝒯.adh x y ⊆ C.G.edgeVerts (C.𝒯.edgeSide x y) := by
      rw [SuperbranchDecomp.adh, C.G.bd_eq_inter (C.𝒯.edgeSide_subset x y)]
      exact Finset.inter_subset_left
    have hadh_sub2 : C.𝒯.adh x y ⊆ C.G.edgeVerts (C.𝒯.edgeSide y x) := by
      rw [SuperbranchDecomp.adh, C.G.bd_eq_inter (C.𝒯.edgeSide_subset x y), ← C.𝒯.edgeSide_symm hxy]
      exact Finset.inter_subset_right
    rcases hpar x y hxy with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr (hadh_sub2.trans h)
    · exact Or.inr (hadh_sub1.trans h)
    · exact Or.inl (hadh_sub2.trans h)
    · exact Or.inl (hadh_sub1.trans h)
  have hord : (A ∩ B).card < C.k := lt_of_le_of_lt hAB_le hw₂.2.1
  have hX₁_lt : (A ∩ B).card < (C.D'.bag (C.torsoNode i₁ hi₁ u₁) ∩ A).card :=
    lt_of_le_of_lt hAB_le (lt_of_lt_of_le hw₂.2.2.1
      (Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₁A)))
  have hX₂_lt : (A ∩ B).card < (C.D'.bag (C.torsoNode i₂ hi₂ u₂) ∩ B).card :=
    lt_of_le_of_lt hAB_le (lt_of_lt_of_le hw₂.2.2.2.1
      (Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hX₂B)))
  have hpath_AB : ∀ S, C.D'.IsPathAdhesion (C.torsoNode i₁ hi₁ u₁) (C.torsoNode i₂ hi₂ u₂) S →
      (A ∩ B).card < S.card := fun S hS => lt_of_le_of_lt hAB_le (hw₂.2.2.2.2 S hS)
  -- Step 3: decompose the path from `t₁` to `t₂` in `𝒯.tree` and build the stitched path in `D'.tree`.
  -- Every walk in `𝒯.tree` between internal nodes lifts to a path in `D'.tree` passing through
  -- each intermediate adhesion node and its two attachment nodes!
  have hT := C.𝒯.isTree_of_nonempty ⟨t₁⟩
  have hT' := C.isTree
  -- First, for any internal edge `x ~ y` with `intNodes[ix] = x`, `intNodes[iy] = y`, extract its
  -- adhesion node `α` and attachment nodes `cx` (in `Dt x`), `cy` (in `Dt y`) with `adh ⊆ bag`.
  have hedge_data : ∀ (ix : ℕ) (hix : ix < C.intNodes.length) (iy : ℕ) (hiy : iy < C.intNodes.length),
      C.𝒯.tree.Adj (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) →
      ∃ (j : ℕ) (hj : j < C.intEdges.length)
        (cx : Fin (C.Dt (C.intNodes[ix]'hix)).k) (cy : Fin (C.Dt (C.intNodes[iy]'hiy)).k),
        C.D'.tree.Adj (C.torsoNode ix hix cx) (C.adhNode j hj) ∧
        C.D'.tree.Adj (C.adhNode j hj) (C.torsoNode iy hiy cy) ∧
        C.D'.bag (C.adhNode j hj) = C.𝒯.adh (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) ∧
        C.𝒯.adh (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) ⊆ C.D'.bag (C.torsoNode ix hix cx) ∧
        C.𝒯.adh (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) ⊆ C.D'.bag (C.torsoNode iy hiy cy) := by
    intro ix hix iy hiy hadj
    obtain ⟨j, hj, hor⟩ := C.find_intEdge hadj
      ((C.hInt_mem _).mp (List.getElem_mem hix))
      ((C.hInt_mem _).mp (List.getElem_mem hiy))
    obtain ⟨j₁, hj₁, j₂, hj₂, hx₁, hy₂, hadj1, hadj2⟩ := C.adhNode_adj_endpoints hj
    rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hq1 : j₁ = ix := C.intNodes_inj hj₁ hix (hx₁.trans e1)
      have hq2 : j₂ = iy := C.intNodes_inj hj₂ hiy (hy₂.trans e2)
      subst hq1; subst hq2
      refine ⟨j, hj, ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩, ⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩,
        hadj1.symm, hadj2, ?_, ?_, ?_⟩
      · change C.D'.bag (C.off C.intNodes.length + j) = _
        rw [C.hD'_bag_adh j hj, e1, e2]
      · change _ ⊆ C.D'.bag (C.off j₁ + C.att1 j)
        rw [C.hD'_bag_torso j₁ hj₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
        have hcast : ((C.Dt (C.intNodes[j₁]'hj₁)).bag (C.att1 j)).image (C.vMap (C.intNodes[j₁]'hj₁)) =
            ((C.Dt (C.intEdges[j]'hj).1).bag (C.att1 j)).image (C.vMap (C.intEdges[j]'hj).1) := by rw [hx₁]
        rw [hcast, ← e1, ← e2]; exact C.hAtt1_sub j hj
      · change _ ⊆ C.D'.bag (C.off j₂ + C.att2 j)
        rw [C.hD'_bag_torso j₂ hj₂ (C.att2 j) (hy₂ ▸ C.hAtt2_lt j hj)]
        have hcast : ((C.Dt (C.intNodes[j₂]'hj₂)).bag (C.att2 j)).image (C.vMap (C.intNodes[j₂]'hj₂)) =
            ((C.Dt (C.intEdges[j]'hj).2).bag (C.att2 j)).image (C.vMap (C.intEdges[j]'hj).2) := by rw [hy₂]
        rw [hcast, ← e1, ← e2]; exact C.hAtt2_sub j hj
    · have hq1 : j₁ = iy := C.intNodes_inj hj₁ hiy (hx₁.trans e1)
      have hq2 : j₂ = ix := C.intNodes_inj hj₂ hix (hy₂.trans e2)
      subst hq1; subst hq2
      refine ⟨j, hj, ⟨C.att2 j, hy₂ ▸ C.hAtt2_lt j hj⟩, ⟨C.att1 j, hx₁ ▸ C.hAtt1_lt j hj⟩,
        hadj2.symm, hadj1, ?_, ?_, ?_⟩
      · change C.D'.bag (C.off C.intNodes.length + j) = _
        rw [C.hD'_bag_adh j hj, e1, e2, C.𝒯.adh_symm hadj.symm]
      · change _ ⊆ C.D'.bag (C.off j₂ + C.att2 j)
        rw [C.hD'_bag_torso j₂ hj₂ (C.att2 j) (hy₂ ▸ C.hAtt2_lt j hj)]
        have hcast : ((C.Dt (C.intNodes[j₂]'hj₂)).bag (C.att2 j)).image (C.vMap (C.intNodes[j₂]'hj₂)) =
            ((C.Dt (C.intEdges[j]'hj).2).bag (C.att2 j)).image (C.vMap (C.intEdges[j]'hj).2) := by rw [hy₂]
        have hsym_adh : C.𝒯.adh (C.intNodes[j₂]'hj₂) (C.intNodes[j₁]'hj₁) =
            C.𝒯.adh (C.intEdges[j]'hj).1 (C.intEdges[j]'hj).2 := by
          rw [e1, e2]; exact C.𝒯.adh_symm hadj.symm
        rw [hcast, hsym_adh]; exact C.hAtt2_sub j hj
      · change _ ⊆ C.D'.bag (C.off j₁ + C.att1 j)
        rw [C.hD'_bag_torso j₁ hj₁ (C.att1 j) (hx₁ ▸ C.hAtt1_lt j hj)]
        have hcast : ((C.Dt (C.intNodes[j₁]'hj₁)).bag (C.att1 j)).image (C.vMap (C.intNodes[j₁]'hj₁)) =
            ((C.Dt (C.intEdges[j]'hj).1).bag (C.att1 j)).image (C.vMap (C.intEdges[j]'hj).1) := by rw [hx₁]
        have hsym_adh : C.𝒯.adh (C.intNodes[j₂]'hj₂) (C.intNodes[j₁]'hj₁) =
            C.𝒯.adh (C.intEdges[j]'hj).1 (C.intEdges[j]'hj).2 := by
          rw [e1, e2]; exact C.𝒯.adh_symm hadj.symm
        rw [hcast, hsym_adh]; exact C.hAtt1_sub j hj
  have hnode_proj : ∀ {x y : C.𝒯.ι} (q : C.𝒯.tree.Walk x y), q.IsPath →
      (∀ w ∈ q.support, 2 ≤ C.𝒯.tree.degree w) →
      ∀ (ix : ℕ) (hix : ix < C.intNodes.length) (iy : ℕ) (hiy : iy < C.intNodes.length),
        C.intNodes[ix]'hix = x → C.intNodes[iy]'hiy = y →
        ∀ (ux : Fin (C.Dt (C.intNodes[ix]'hix)).k) (uy : Fin (C.Dt (C.intNodes[iy]'hiy)).k),
        ∃ p : C.D'.tree.Walk (C.torsoNode ix hix ux) (C.torsoNode iy hiy uy),
          p.IsPath ∧
          (∀ z ∈ p.support,
            (∃ (m : ℕ) (hm : m < C.intNodes.length) (w : Fin (C.Dt (C.intNodes[m]'hm)).k),
              z = C.torsoNode m hm w ∧ C.intNodes[m]'hm ∈ q.support) ∨
            (∃ (j : ℕ) (hj : j < C.intEdges.length),
              z = C.adhNode j hj ∧ s((C.intEdges[j]'hj).1, (C.intEdges[j]'hj).2) ∈ q.edges)) := by
    intro x y q
    induction q with
    | nil =>
      intro _ _ ix hix iy hiy hx hy ux uy
      have : ix = iy := C.intNodes_inj hix hiy (hx.trans hy.symm)
      subst this
      obtain ⟨p₀, hp₀, _⟩ := (C.hDt_lean _ (List.getElem_mem hix)).1.2.2.1.existsUnique_path ux uy
      refine ⟨C.liftTorsoWalk hix p₀, C.liftTorsoWalk_isPath hix hp₀, fun z hz => ?_⟩
      left
      rw [liftTorsoWalk, SimpleGraph.Walk.support_map] at hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨ix, hix, w, rfl, by simp [hx]⟩
    | @cons x' y' z' hxy' q' ih =>
      intro hqp hq ix hix iz hiz hx hz ux uz
      have hy' : 2 ≤ C.𝒯.tree.degree y' :=
        hq y' (List.mem_cons_of_mem x' (SimpleGraph.Walk.start_mem_support q'))
      obtain ⟨iy, hiy, hy⟩ := C.idxOf_intNode hy'
      have hadj_xy : C.𝒯.tree.Adj (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) := by
        rw [hx, hy]; exact hxy'
      obtain ⟨j, hj, cx, cy, hcxα, hαcy, _, _, _⟩ := hedge_data ix hix iy hiy hadj_xy
      obtain ⟨p₁, hp₁, _⟩ := (C.hDt_lean _ (List.getElem_mem hix)).1.2.2.1.existsUnique_path ux cx
      obtain ⟨p₂, hp₂, hp₂_supp⟩ := ih hqp.of_cons
        (fun w hw => hq w (List.mem_cons_of_mem x' hw)) iy hiy iz hiz hy hz cy uz
      have hx'_not_q' : x' ∉ q'.support := by
        have hnd := hqp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hα_not_p₂ : C.adhNode j hj ∉ p₂.support := by
        intro hmem
        rcases hp₂_supp _ hmem with ⟨m, hm, w, heq, _⟩ | ⟨j', hj', heq, hje⟩
        · have hv := congrArg Fin.val heq
          have hlt := C.off_lt_of_lt hm w.2
          simp only [adhNode, torsoNode] at hv; omega
        · have hj_eq : j = j' := by
            have hv := congrArg Fin.val heq; simp only [adhNode] at hv; omega
          subst hj_eq
          -- Then `s(x', y') ∈ q'.edges`, contradicting `x' ∉ q'.support`!
          have hej := C.hEdge_int _ (List.getElem_mem hj)
          have hsym_e : s((C.intEdges[j]'hj).1, (C.intEdges[j]'hj).2) = s(x', y') := by
            -- From `hcxα` and `hαcy`, the endpoints of `intEdges[j]` are `x'` and `y'`.
            have h1 := (C.hD'_adj_iff _ _).mp hcxα
            have h2 := (C.hD'_adj_iff _ _).mp hαcy
            have h_ep : ∀ (im : ℕ) (him : im < C.intNodes.length) (cm : Fin (C.Dt (C.intNodes[im]'him)).k),
                C.D'.tree.Adj (C.torsoNode im him cm) (C.adhNode j hj) →
                C.intNodes[im]'him = (C.intEdges[j]'hj).1 ∨ C.intNodes[im]'him = (C.intEdges[j]'hj).2 := by
              intro im him cm hadj_m
              rcases (C.hD'_adj_iff _ _).mp hadj_m with ⟨m, hm, u, v, _, _, hb⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩
              · have := C.off_lt_of_lt hm v.2; simp only [adhNode] at hb; omega
              · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
                · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
                · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                  subst hjj
                  have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att1 j₀, he₀ ▸ C.hAtt1_lt j₀ hj₀⟩) ha).1
                  subst hii; exact Or.inl he₀
              · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
                · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
                · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                  subst hjj
                  have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att2 j₀, he₀ ▸ C.hAtt2_lt j₀ hj₀⟩) ha).1
                  subst hii; exact Or.inr he₀
            rcases h_ep ix hix cx hcxα with h1x | h1x <;> rcases h_ep iy hiy cy hαcy.symm with h2y | h2y
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
            · rw [← h1x, ← h2y, hx, hy]
            · rw [← h1x, ← h2y, hx, hy, Sym2.eq_swap]
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
          rw [hsym_e] at hje
          exact hx'_not_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges q' hje)
      have hαp₂ : (SimpleGraph.Walk.cons hαcy p₂).IsPath :=
        SimpleGraph.Walk.IsPath.cons hp₂ hα_not_p₂
      let p_full := (C.liftTorsoWalk hix p₁).append (SimpleGraph.Walk.cons hcxα (SimpleGraph.Walk.cons hαcy p₂))
      have hp_full_isPath : p_full.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons]
        have hnd1 := (C.liftTorsoWalk_isPath hix hp₁).support_nodup
        have hnd2 : (SimpleGraph.Walk.cons hαcy p₂).support.Nodup := hαp₂.support_nodup
        refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
        intro z hz1 b hz2 heq
        subst heq
        rw [liftTorsoWalk, SimpleGraph.Walk.support_map] at hz1
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz1
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with heq | hz2
        · have hv : C.off ix + w.1 = C.off C.intNodes.length + j := congrArg Fin.val heq
          have hlt := C.off_lt_of_lt hix w.2
          omega
        · rcases hp₂_supp _ hz2 with ⟨m, hm, w', heq, hm_supp⟩ | ⟨j', hj', heq, _⟩
          · have him := (C.torsoNode_inj hix hm (congrArg Fin.val heq)).1
            subst him; exact hx'_not_q' (hx ▸ hm_supp)
          · have hv : C.off ix + w.1 = C.off C.intNodes.length + j' := congrArg Fin.val heq
            have hlt := C.off_lt_of_lt hix w.2
            omega
      refine ⟨p_full, hp_full_isPath, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.mem_append] at hz
      rcases hz with hz1 | hz2
      · left
        rw [liftTorsoWalk, SimpleGraph.Walk.support_map] at hz1
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz1
        exact ⟨ix, hix, w, rfl, hx ▸ List.mem_cons_self⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | hz2
        · right
          have h_ep : ∀ (im : ℕ) (him : im < C.intNodes.length) (cm : Fin (C.Dt (C.intNodes[im]'him)).k),
              C.D'.tree.Adj (C.torsoNode im him cm) (C.adhNode j hj) →
              C.intNodes[im]'him = (C.intEdges[j]'hj).1 ∨ C.intNodes[im]'him = (C.intEdges[j]'hj).2 := by
            intro im him cm hadj_m
            rcases (C.hD'_adj_iff _ _).mp hadj_m with ⟨m, hm, u, v, _, _, hb⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩
            · have := C.off_lt_of_lt hm v.2; simp only [adhNode] at hb; omega
            · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
              · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
              · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                subst hjj
                have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att1 j₀, he₀ ▸ C.hAtt1_lt j₀ hj₀⟩) ha).1
                subst hii; exact Or.inl he₀
            · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
              · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
              · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                subst hjj
                have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att2 j₀, he₀ ▸ C.hAtt2_lt j₀ hj₀⟩) ha).1
                subst hii; exact Or.inr he₀
          have hsym_e : s((C.intEdges[j]'hj).1, (C.intEdges[j]'hj).2) = s(x', y') := by
            rcases h_ep ix hix cx hcxα with h1x | h1x <;> rcases h_ep iy hiy cy hαcy.symm with h2y | h2y
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
            · rw [← h1x, ← h2y, hx, hy]
            · rw [← h1x, ← h2y, hx, hy, Sym2.eq_swap]
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
          exact ⟨j, hj, rfl, by rw [hsym_e]; exact List.mem_cons_self⟩
        · rcases hp₂_supp z hz2 with ⟨m, hm, w, rfl, hm_supp⟩ | ⟨j', hj', rfl, hje⟩
          · exact Or.inl ⟨m, hm, w, rfl, List.mem_cons_of_mem x' hm_supp⟩
          · exact Or.inr ⟨j', hj', rfl, List.mem_cons_of_mem _ hje⟩
  -- Main induction along the `(t₁, t₂)`-path in `𝒯.tree`!
  have hmain : ∀ {x y : C.𝒯.ι} (q : C.𝒯.tree.Walk x y), q.IsPath →
      (∀ w ∈ q.support, 2 ≤ C.𝒯.tree.degree w) →
      ∀ (ix : ℕ) (hix : ix < C.intNodes.length) (iy : ℕ) (hiy : iy < C.intNodes.length),
        C.intNodes[ix]'hix = x → C.intNodes[iy]'hiy = y →
        ∀ (ux : Fin (C.Dt (C.intNodes[ix]'hix)).k) (uy : Fin (C.Dt (C.intNodes[iy]'hiy)).k),
        (A ∩ B).card < (C.D'.bag (C.torsoNode ix hix ux) ∩ A).card →
        (A ∩ B).card < (C.D'.bag (C.torsoNode iy hiy uy) ∩ B).card →
        (∀ S, C.D'.IsPathAdhesion (C.torsoNode ix hix ux) (C.torsoNode iy hiy uy) S →
          (A ∩ B).card < S.card) → False := by
    intro x y q
    induction q with
    | nil =>
      intro _ _ ix hix iy hiy hx hy ux uy h1 h2 hpa
      have : ix = iy := C.intNodes_inj hix hiy (hx.trans hy.symm)
      subst this
      exact C.no_witness_same_torso hAB_cov hAB_cut hord hadh_side hix ux uy h1 h2 hpa
    | @cons x' y' z' hxy' q' ih =>
      intro hqp hq ix hix iz hiz hx hz ux uz h1 h2 hpa
      have hy' : 2 ≤ C.𝒯.tree.degree y' :=
        hq y' (List.mem_cons_of_mem x' (SimpleGraph.Walk.start_mem_support q'))
      obtain ⟨iy, hiy, hy⟩ := C.idxOf_intNode hy'
      have hadj_xy : C.𝒯.tree.Adj (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) := by
        rw [hx, hy]; exact hxy'
      obtain ⟨j, hj, cx, cy, hcxα, hαcy, hbagα, hsub_cx, hsub_cy⟩ := hedge_data ix hix iy hiy hadj_xy
      obtain ⟨p₁, hp₁, _⟩ := (C.hDt_lean _ (List.getElem_mem hix)).1.2.2.1.existsUnique_path ux cx
      obtain ⟨p₂, hp₂, hp₂_supp⟩ := hnode_proj q' hqp.of_cons
        (fun w hw => hq w (List.mem_cons_of_mem x' hw)) iy hiy iz hiz hy hz cy uz
      have hx'_not_q' : x' ∉ q'.support := by
        have hnd := hqp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hα_not_p₂ : C.adhNode j hj ∉ p₂.support := by
        intro hmem
        rcases hp₂_supp _ hmem with ⟨m, hm, w, heq, _⟩ | ⟨j', hj', heq, hje⟩
        · have hv := congrArg Fin.val heq
          have hlt := C.off_lt_of_lt hm w.2
          simp only [adhNode, torsoNode] at hv; omega
        · have hj_eq : j = j' := by
            have hv := congrArg Fin.val heq; simp only [adhNode] at hv; omega
          subst hj_eq
          have h_ep : ∀ (im : ℕ) (him : im < C.intNodes.length) (cm : Fin (C.Dt (C.intNodes[im]'him)).k),
              C.D'.tree.Adj (C.torsoNode im him cm) (C.adhNode j hj) →
              C.intNodes[im]'him = (C.intEdges[j]'hj).1 ∨ C.intNodes[im]'him = (C.intEdges[j]'hj).2 := by
            intro im him cm hadj_m
            rcases (C.hD'_adj_iff _ _).mp hadj_m with ⟨m, hm, u, v, _, _, hb⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩ | ⟨j₀, hj₀, i₀, hi₀, he₀, hd⟩
            · have := C.off_lt_of_lt hm v.2; simp only [adhNode] at hb; omega
            · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
              · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
              · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                subst hjj
                have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att1 j₀, he₀ ▸ C.hAtt1_lt j₀ hj₀⟩) ha).1
                subst hii; exact Or.inl he₀
            · rcases hd with ⟨ha, _⟩ | ⟨hb, ha⟩
              · have := C.off_lt_of_lt him cm.2; simp only [torsoNode] at ha; omega
              · have hjj : j₀ = j := by simp only [adhNode] at hb; omega
                subst hjj
                have hii := (C.torsoNode_inj him hi₀ (u₁ := cm) (u₂ := ⟨C.att2 j₀, he₀ ▸ C.hAtt2_lt j₀ hj₀⟩) ha).1
                subst hii; exact Or.inr he₀
          have hsym_e : s((C.intEdges[j]'hj).1, (C.intEdges[j]'hj).2) = s(x', y') := by
            rcases h_ep ix hix cx hcxα with h1x | h1x <;> rcases h_ep iy hiy cy hαcy.symm with h2y | h2y
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
            · rw [← h1x, ← h2y, hx, hy]
            · rw [← h1x, ← h2y, hx, hy, Sym2.eq_swap]
            · exfalso; exact hadj_xy.ne (h1x.trans h2y.symm)
          rw [hsym_e] at hje
          exact hx'_not_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges q' hje)
      let p_full := (C.liftTorsoWalk hix p₁).append (SimpleGraph.Walk.cons hcxα (SimpleGraph.Walk.cons hαcy p₂))
      have hp_full : p_full.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons]
        refine List.nodup_append.mpr ⟨(C.liftTorsoWalk_isPath hix hp₁).support_nodup,
          (SimpleGraph.Walk.IsPath.cons hp₂ hα_not_p₂).support_nodup, ?_⟩
        intro z hz1 b hz2 heq
        subst heq
        rw [liftTorsoWalk, SimpleGraph.Walk.support_map] at hz1
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz1
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with heq | hz2
        · have hv : C.off ix + w.1 = C.off C.intNodes.length + j := congrArg Fin.val heq
          have hlt := C.off_lt_of_lt hix w.2
          omega
        · rcases hp₂_supp _ hz2 with ⟨m, hm, w', heq, hm_supp⟩ | ⟨j', hj', heq, _⟩
          · have him := (C.torsoNode_inj hix hm (congrArg Fin.val heq)).1
            subst him; exact hx'_not_q' (hx ▸ hm_supp)
          · have hv : C.off ix + w.1 = C.off C.intNodes.length + j' := congrArg Fin.val heq
            have hlt := C.off_lt_of_lt hix w.2
            omega
      -- From edge `cx ~ α` on `p_full`: `|adh(x', y')| > |A ∩ B|`.
      have hadh_gt : (A ∩ B).card < (C.𝒯.adh (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy)).card := by
        have hmem_e : s(C.torsoNode ix hix cx, C.adhNode j hj) ∈ p_full.edges := by
          rw [SimpleGraph.Walk.edges_append, List.mem_append]
          exact Or.inr List.mem_cons_self
        have hlt := hpa _ ⟨p_full, hp_full, C.torsoNode ix hix cx, C.adhNode j hj, hmem_e, rfl⟩
        rw [hbagα, Finset.inter_eq_right.mpr hsub_cx] at hlt
        exact hlt
      rcases hadh_side (C.intNodes[ix]'hix) (C.intNodes[iy]'hiy) hadj_xy with hsubA | hsubB
      · -- `adh(x', y') ⊆ A`: step to `q'` starting at `(iy, cy)`!
        have h1' : (A ∩ B).card < (C.D'.bag (C.torsoNode iy hiy cy) ∩ A).card :=
          lt_of_lt_of_le hadh_gt (Finset.card_le_card (Finset.subset_inter hsub_cy hsubA))
        have hpa' : ∀ S, C.D'.IsPathAdhesion (C.torsoNode iy hiy cy) (C.torsoNode iz hiz uz) S →
            (A ∩ B).card < S.card := by
          rintro S ⟨r, hr, a, b, hab_r, rfl⟩
          have hreq : r = p₂ :=
            congrArg Subtype.val ((hT'.isAcyclic.subsingleton_path _ _).elim ⟨r, hr⟩ ⟨p₂, hp₂⟩)
          rw [hreq] at hab_r
          have hmem_e : s(a, b) ∈ p_full.edges := by
            rw [SimpleGraph.Walk.edges_append, List.mem_append]
            exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hab_r))
          exact hpa _ ⟨p_full, hp_full, a, b, hmem_e, rfl⟩
        exact ih hqp.of_cons (fun w hw => hq w (List.mem_cons_of_mem x' hw))
          iy hiy iz hiz hy hz cy uz h1' h2 hpa'
      · -- `adh(x', y') ⊆ B`: witness inside `Dt x'` between `ux` and `cx`!
        have h2' : (A ∩ B).card < (C.D'.bag (C.torsoNode ix hix cx) ∩ B).card :=
          lt_of_lt_of_le hadh_gt (Finset.card_le_card (Finset.subset_inter hsub_cx hsubB))
        have hpa' : ∀ S, C.D'.IsPathAdhesion (C.torsoNode ix hix ux) (C.torsoNode ix hix cx) S →
            (A ∩ B).card < S.card := by
          rintro S ⟨r, hr, a, b, hab_r, rfl⟩
          have hreq : r = C.liftTorsoWalk hix p₁ :=
            congrArg Subtype.val ((hT'.isAcyclic.subsingleton_path _ _).elim ⟨r, hr⟩
              ⟨C.liftTorsoWalk hix p₁, C.liftTorsoWalk_isPath hix hp₁⟩)
          rw [hreq] at hab_r
          have hmem_e : s(a, b) ∈ p_full.edges := by
            rw [SimpleGraph.Walk.edges_append, List.mem_append]
            exact Or.inl hab_r
          exact hpa _ ⟨p_full, hp_full, a, b, hmem_e, rfl⟩
        exact C.no_witness_same_torso hAB_cov hAB_cut hord hadh_side hix ux cx h1 h2' hpa'
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path t₁ t₂
  exact hmain q hq (C.path_between_internals_internal ht₁ ht₂ hq)
    i₁ hi₁ i₂ hi₂ rfl rfl u₁ u₂ hX₁_lt hX₂_lt hpath_AB

end CombineSpec

end MinorDecomp
