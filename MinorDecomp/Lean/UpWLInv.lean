module

public import MinorDecomp.Lean.UpWLStore
public import MinorDecomp.Lean.UpWL
public import MinorDecomp.Lean.DownWLInvBase
public import MinorDecomp.Lean.DownWLNum
public import MinorDecomp.Lean.SmallAdhesionTree
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of Main Lemma 4.4 on the store

Main Lemma 4.4 starts from a downwards well-linked, `(s, k)`-unbreakable
superbranch decomposition of adhesion size at most `2k`. It grows a prefix `P` of internal nodes
from the root down. It keeps six invariants:

1. every internal node `u` outside `P` has a well-linked side `ℒ(u⃗p)` toward its parent `p`;
2. every internal node outside `P` has an `(s, k)`-unbreakable torso vertex set;
3. the adhesion size is at most `2k`;
4. the separation of each tree edge between two nodes of `P` is mixed-`k`-well-linked;
5. for each node `u` of `P`, at most one side `ℒ(v⃗u)` is not well-linked;
6. every node of `P` has an `(s', k)`-unbreakable torso vertex set, where
   `s' = s + 2k(2^{2k} + 1)` (`upBound`).

This file states the invariant on the store (`UpInvAt`), with `P` a set of node numbers, and the
output of Main Lemma 4.4 (`UpOutAt`). It proves:

* for Case 1, a torso with at most `2^{2k} + 1` hyperedges has at most
  `2k(2^{2k} + 1)` vertices (`card_torso_verts_le`), and adding that many vertices to an
  `(s, k)`-unbreakable set gives an `(s + m, k)`-unbreakable set (`IsUnbreakableSet.union_small`),
  so `V(torso(t)) ∪ V(torso(p))` is `(s', k)`-unbreakable (`isUnbreakableSet_union_small_torso`);
* the start: the decomposition with `P = {root}` satisfies the invariant (`upInvAt_init`);
* the end: when `P` holds every internal node, the output holds (`UpInvAt.out`);
* each side `ℒ(v⃗u)` toward a node `u` of `P` is `k`-better-linked (`UpInvAt.betterLinked`), as the
  paper notes after the invariants;
* Case 2.1 of the loop: when Lemma 10.1 on `torso(p)` with `A = {e_t}` returns
  no sets, the rest `E(torso(p)) \ {e_t}` is `k`-well-linked in the arena, so `ℒ(p⃗t)` is
  `k`-well-linked in `G` (`UpInvAt.kwl_side_of_arena`, by Lemma 6.7), and adding `t` to `P`
  keeps the invariant (`UpInvAt.insert`);
* Case 2.3: a multiplicity-`3`-violator of the arena inside `torso(p)` is one of
  `torso(p)` (`arena_isMultViolator_torso`), and two of its hyperedges give a doubly well-linked
  separation of `G` by Lemma 10.3 (`UpInvAt.dwl_of_arena_violator`).

The parent of a node is `S.parNode`. Two adjacent nodes are a node and its parent
(`Valid.adj_parNode`), and the side of a node toward its parent is `downSide`
(`Valid.downSide_eq_edgeSide`).
-/

public section

namespace MinorDecomp

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- If the vertex set of `torso(t)` is `(s, k)`-unbreakable in `G`, then `torso(t)` is
`(s, k)`-unbreakable as a hypergraph. This is the proof of
`SuperbranchDecomp.IsUnbreakable.hasUnbreakableTorsos` for one node. -/
lemma torso_isUnbreakable_of_set (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) {s k : ℕ} (h : G.IsUnbreakableSet s k (𝒯.torso t).verts) :
    (𝒯.torso t).IsUnbreakable s k := by
  intro A hA hlam
  have hlamG : G.lam (𝒯.expandTorso t A) < k := by rwa [← 𝒯.lam_torso ht hA]
  have hsub₁ : (𝒯.torso t).edgeVerts A ⊆ G.edgeVerts (𝒯.expandTorso t A) := by
    intro v hv
    obtain ⟨w, hwA, hvw⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨⟨e, hew, _, hve⟩, _⟩ := HGraph.mem_bd.mp hvw
    exact HGraph.mem_edgeVerts.mpr ⟨e,
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwA, hA hwA⟩, hew⟩, hve⟩
  have hsub₂ : (𝒯.torso t).edgeVerts ((𝒯.torso t).compl A) ⊆
      G.edgeVerts (G.compl (𝒯.expandTorso t A)) := by
    rw [← 𝒯.expandTorso_compl ht hA]
    intro v hv
    obtain ⟨w, hwC, hvw⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨⟨e, hew, _, hve⟩, _⟩ := HGraph.mem_bd.mp hvw
    exact HGraph.mem_edgeVerts.mpr ⟨e,
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwC, HGraph.compl_subset _ _ hwC⟩, hew⟩, hve⟩
  rcases h (𝒯.expandTorso t A) (𝒯.expandTorso_subset t A) hlamG with h1 | h2
  · left
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub₁)) h1
  · right
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right hsub₂)) h2

/-- The side `ℒ(u⃗v)` of an internal node `u` is the expansion of all hyperedges of `torso(u)` but
the one toward `v`. -/
lemma expandTorso_erase (𝒯 : SuperbranchDecomp G) {u v : 𝒯.ι} (hu : 2 ≤ 𝒯.tree.degree u)
    (huv : 𝒯.tree.Adj u v) :
    𝒯.expandTorso u ((𝒯.tree.neighborFinset u).erase v) = 𝒯.edgeSide u v := by
  rw [𝒯.edgeSide_eq_biUnion hu huv]
  unfold expandTorso
  rw [Finset.inter_eq_left.mpr (Finset.erase_subset _ _)]

/-- **Case 1 of Main Lemma 4.4**. A torso with at most `m` hyperedges has at
most `m · adhsize(𝒯)` vertices, since each of its hyperedges is an adhesion. -/
lemma card_torso_verts_le (𝒯 : SuperbranchDecomp G) (t : 𝒯.ι) {m : ℕ}
    (hm : (𝒯.torso t).edges.card ≤ m) : (𝒯.torso t).verts.card ≤ m * 𝒯.adhSize := by
  classical
  calc (𝒯.torso t).verts.card
      ≤ ∑ u ∈ (𝒯.torso t).edges, ((𝒯.torso t).inc u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ (𝒯.torso t).edges, 𝒯.adhSize := by
        refine Finset.sum_le_sum fun u hu => ?_
        exact 𝒯.card_adh_le_adhSize ((𝒯.tree.mem_neighborFinset _ _).mp hu).symm
    _ = (𝒯.torso t).edges.card * 𝒯.adhSize := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * 𝒯.adhSize := Nat.mul_le_mul_right _ hm

end SuperbranchDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **Case 1 of Main Lemma 4.4**. Adding at most `m` vertices to an
`(s, k)`-unbreakable set gives an `(s + m, k)`-unbreakable set. -/
lemma IsUnbreakableSet.union_small {G : HGraph V E} {s k m : ℕ} {X Y : Finset V}
    (h : G.IsUnbreakableSet s k X) (hY : Y.card ≤ m) : G.IsUnbreakableSet (s + m) k (X ∪ Y) := by
  intro A hA hl
  have key : ∀ Z : Finset V, (Z ∩ X).card < s → (Z ∩ (X ∪ Y)).card < s + m := fun Z hZ => by
    rw [Finset.inter_union_distrib_left]
    have h1 := Finset.card_union_le (Z ∩ X) (Z ∩ Y)
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Z) (s₂ := Y))
    wr_omega
  rcases h A hA hl with h1 | h2
  · exact Or.inl (key _ h1)
  · exact Or.inr (key _ h2)

end HGraph

namespace SBDState

/-- The unbreakability `s' = s + 2k(2^{2k} + 1)` of the torsos of the nodes in the prefix. -/
@[expose] def upBound (s k : ℕ) : ℕ := s + 2 * k * (2 ^ (2 * k) + 1)

lemma le_upBound (s k : ℕ) : s ≤ upBound s k := Nat.le_add_right _ _

end SBDState

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- **The unbreakability in Case 1 of Main Lemma 4.4**. If `V(torso(t))` is
`(s, k)`-unbreakable, `torso(p)` has at most `2^{2k} + 1` hyperedges, and the adhesion size is at
most `2k`, then `V(torso(t)) ∪ V(torso(p))` is `(s', k)`-unbreakable, since `torso(p)` has at
most `2k(2^{2k} + 1)` vertices (`card_torso_verts_le`). -/
lemma isUnbreakableSet_union_small_torso (𝒯 : SuperbranchDecomp G) {t p : 𝒯.ι} {s k : ℕ}
    (h : G.IsUnbreakableSet s k (𝒯.torso t).verts) (hadh : 𝒯.adhSize ≤ 2 * k)
    (hE : (𝒯.torso p).edges.card ≤ 2 ^ (2 * k) + 1) :
    G.IsUnbreakableSet (SBDState.upBound s k) k ((𝒯.torso t).verts ∪ (𝒯.torso p).verts) := by
  refine h.union_small ?_
  calc (𝒯.torso p).verts.card ≤ (2 ^ (2 * k) + 1) * 𝒯.adhSize := 𝒯.card_torso_verts_le p hE
    _ ≤ (2 ^ (2 * k) + 1) * (2 * k) := Nat.mul_le_mul_left _ hadh
    _ = 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_comm _ _

end SuperbranchDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-! ## Parents in the store -/

/-- Of two adjacent nodes, one is the parent of the other. -/
lemma Valid.adj_parNode (hV : S.Valid G) {u v : S.ActiveNode} (huv : S.activeTree.Adj u v) :
    (u.1 ≠ S.root ∧ S.parNode u.1 = v.1) ∨ (v.1 ≠ S.root ∧ S.parNode v.1 = u.1) := by
  have key : ∀ {a b : S.ActiveNode}, S.activeTree.Adj a b →
      hV.rootN ∈ treeBranch S.activeTree a b → a.1 ≠ S.root ∧ S.parNode a.1 = b.1 := by
    intro a b hab h
    have ha : a.1 ≠ S.root := by
      intro har
      have : a = hV.rootN := Subtype.ext har
      rw [this] at h
      exact self_notMem_treeBranch _ _ _ h
    obtain ⟨p, hp, hap, hrp, -⟩ := hV.parNode_spec a ha
    have hpb : p = b := by
      by_contra hpb
      exact treeBranch_disjoint_of_ne hV.isTree hab hap (Ne.symm hpb) h hrp
    exact ⟨ha, hp.symm.trans (congrArg Subtype.val hpb)⟩
  rcases mem_treeBranch_or_symm hV.isTree huv hV.rootN with h | h
  · exact Or.inl (key huv h)
  · exact Or.inr (key huv.symm h)

/-- The side of a node other than the root toward its parent is `downSide`. -/
lemma Valid.downSide_eq_edgeSide (hV : S.Valid G) {u p : S.ActiveNode}
    (hp : S.parNode u.1 = p.1) : downSide G S u.1 = hV.toSBD.edgeSide u p := by
  rw [downSide_def, hp, sideOf_eq hV u p]

/-! ## The invariant and the output -/

/-- The invariant of the loop of Main Lemma 4.4 on the store `S` and a set `P`
of node numbers. `P` is a set of active internal nodes that holds the root and the parent of each
of its nodes other than the root. The fields `wl`, `unbr`, `adh`, `mix`, `one` and `unbrP` are
the invariants 1 to 6 of the paper. -/
structure UpInvAt (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) (P : Finset ℕ)
    (hVA : S.ValidAdh G) : Prop where
  act : ∀ x ∈ P, x < S.capN ∧ S.nActive.getD x 0 = 1
  int : ∀ u : S.ActiveNode, u.1 ∈ P → 2 ≤ S.activeTree.degree u
  root : S.root ∈ P
  par : ∀ u : S.ActiveNode, u.1 ∈ P → u.1 ≠ S.root → S.parNode u.1 ∈ P
  wl : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u → u.1 ∉ P →
    G.IsWellLinked (downSide G S u.1)
  unbr : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u → u.1 ∉ P →
    G.IsUnbreakableSet s k (hVA.1.toSBD.torso u).verts
  adh : hVA.1.toSBD.adhSize ≤ 2 * k
  mix : ∀ u v : S.ActiveNode, S.activeTree.Adj u v → u.1 ∈ P → v.1 ∈ P →
    G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide u v)
  one : ∀ u v₁ v₂ : S.ActiveNode, u.1 ∈ P → S.activeTree.Adj v₁ u → S.activeTree.Adj v₂ u →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ u) →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ u) → v₁ = v₂
  unbrP : ∀ u : S.ActiveNode, u.1 ∈ P →
    G.IsUnbreakableSet (upBound s k) k (hVA.1.toSBD.torso u).verts

/-- The output of Main Lemma 4.4 on the store, with torsos
`(s, k)`-unbreakable: the adhesion size is at most `2k`, every internal separation is
mixed-`k`-well-linked, every node has at most one side toward it that is not well-linked, and
the vertex set of every torso is `(s, k)`-unbreakable in `G`. The last fact makes every torso
`(s, k)`-unbreakable as a hypergraph (`SuperbranchDecomp.IsUnbreakable.hasUnbreakableTorsos`). -/
structure UpOutAt (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) (hVA : S.ValidAdh G) : Prop where
  adh : hVA.1.toSBD.adhSize ≤ 2 * k
  mix : ∀ u v : S.ActiveNode, S.activeTree.Adj u v → 2 ≤ S.activeTree.degree u →
    2 ≤ S.activeTree.degree v → G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide u v)
  one : ∀ u v₁ v₂ : S.ActiveNode, S.activeTree.Adj v₁ u → S.activeTree.Adj v₂ u →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ u) →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ u) → v₁ = v₂
  unbr : hVA.1.toSBD.IsUnbreakable s k

/-! ## Sides toward the prefix -/

/-- The side `ℒ(v⃗u)` of a child `v` outside `P` is well-linked: by invariant 1 when `v` is
internal, and because it is one hyperedge when `v` is a leaf. -/
theorem UpInvAt.wl_child {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {u v : S.ActiveNode} (hvu : S.activeTree.Adj v u)
    (hpar : S.parNode v.1 = u.1) (hv : v.1 ∉ P) :
    G.IsWellLinked (hVA.1.toSBD.edgeSide v u) := by
  by_cases hdeg : 2 ≤ S.activeTree.degree v
  · rw [← hVA.1.downSide_eq_edgeSide hpar]
    exact hI.wl v hdeg hv
  · rw [hVA.1.toSBD.edgeSide_leaf (s := v) (t := u) (Nat.le_of_lt_succ (not_le.mp hdeg)) hvu]
    exact G.isWellLinked_singleton _

/-- A neighbor `v` of a node `u` of `P` that is outside `P` is a child of `u`, since `P` holds
the parent of `u`. -/
theorem UpInvAt.child_of_not_mem {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {u v : S.ActiveNode} (hu : u.1 ∈ P) (hvu : S.activeTree.Adj v u)
    (hv : v.1 ∉ P) : S.parNode v.1 = u.1 := by
  rcases hVA.1.adj_parNode hvu with ⟨-, h⟩ | ⟨hur, h⟩
  · exact h
  · exact absurd (h ▸ hI.par u hu hur) hv

/-- **The sides toward a node of `P` are `k`-better-linked**. A side from a
node of `P` is one half of a mixed-`k`-well-linked separation (invariant 4), and a side from a
node outside `P` is well-linked (`UpInvAt.wl_child`). -/
theorem UpInvAt.betterLinked {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {u : S.ActiveNode} (hu : u.1 ∈ P) {v : S.ActiveNode}
    (hvu : S.activeTree.Adj v u) : G.IsKBetterLinked k (hVA.1.toSBD.edgeSide v u) := by
  by_cases hv : v.1 ∈ P
  · rcases hI.mix v u hvu hv hu with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl (hI.wl_child hvu (hI.child_of_not_mem hu hvu hv) hv)

/-! ## The start and the end -/

/-- **The start of the loop**. A store of adhesion size at most `2k` with an
internal root, a well-linked side toward the parent at every node other than the root, and an
`(s, k)`-unbreakable torso vertex set at every internal node satisfies the invariant with
`P = {root}`. -/
theorem upInvAt_init (hVA : S.ValidAdh G) {k s : ℕ} (hadh : hVA.1.toSBD.adhSize ≤ 2 * k)
    (hroot : 2 ≤ S.activeTree.degree hVA.1.rootN)
    (hwl : ∀ u : S.ActiveNode, u.1 ≠ S.root → G.IsWellLinked (downSide G S u.1))
    (hunbr : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u →
      G.IsUnbreakableSet s k (hVA.1.toSBD.torso u).verts) :
    UpInvAt G k s S {S.root} hVA := by
  have hr : ∀ u : S.ActiveNode, u.1 ∈ ({S.root} : Finset ℕ) → u = hVA.1.rootN := fun u hu =>
    Subtype.ext (Finset.mem_singleton.mp hu)
  refine ⟨?_, ?_, Finset.mem_singleton_self _, ?_, ?_, ?_, hadh, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨hVA.1.rootN.2.1, hVA.1.rootN.2.2⟩
  · intro u hu
    rw [hr u hu]
    exact hroot
  · intro u hu hur
    exact absurd (Finset.mem_singleton.mp hu) hur
  · intro u _ hu
    exact hwl u fun h => hu (Finset.mem_singleton.mpr h)
  · intro u hu _
    exact hunbr u hu
  · intro u v huv hu hv
    rw [hr u hu, hr v hv] at huv
    exact absurd huv (SimpleGraph.irrefl _)
  · intro u v₁ v₂ hu hv₁ _ hn₁ _
    exfalso
    have hur := hr u hu
    rcases hVA.1.adj_parNode hv₁ with ⟨hv₁r, h⟩ | ⟨hur', -⟩
    · apply hn₁
      rw [← hVA.1.downSide_eq_edgeSide h]
      exact hwl v₁ hv₁r
    · exact hur' (congrArg Subtype.val hur)
  · intro u hu
    rw [hr u hu]
    exact (hunbr _ hroot).mono (le_upBound s k) le_rfl subset_rfl

/-- **The end of the loop**. When `P` holds every internal node, the output of
Main Lemma 4.4 holds with torsos `(s', k)`-unbreakable. A leaf has one neighbor, so it has at most
one side toward it that is not well-linked. -/
theorem UpInvAt.out {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ} (hI : UpInvAt G k s S P hVA)
    (hall : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u → u.1 ∈ P) :
    UpOutAt G k (upBound s k) S hVA := by
  refine ⟨hI.adh, fun u v huv hu hv => hI.mix u v huv (hall u hu) (hall v hv), ?_,
    fun t ht => hI.unbrP t (hall t ht)⟩
  intro u v₁ v₂ hv₁ hv₂ hn₁ hn₂
  by_cases hu : 2 ≤ S.activeTree.degree u
  · exact hI.one u v₁ v₂ (hall u hu) hv₁ hv₂ hn₁ hn₂
  · have hcard : (S.activeTree.neighborFinset u).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; wr_omega
    exact Finset.card_le_one.mp hcard v₁ ((S.activeTree.mem_neighborFinset _ _).mpr hv₁.symm)
      v₂ ((S.activeTree.mem_neighborFinset _ _).mpr hv₂.symm)

/-! ## Case 2.1: no sets -/

/-- A set of arena hyperedges of `torso(t)` that is `k`-well-linked in the arena is
`k`-well-linked in `torso(t)`. This is `arena_isWellLinked_torso` with the third choice of
`k`-well-linkedness, since the order of each subset is the same in both. -/
theorem arena_isKWellLinked_torso (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet tN.1) {k : ℕ}
    (hwl : S.hg.toHGraph.IsKWellLinked k C) :
    (hVA.1.toSBD.torso tN).IsKWellLinked k (C.image (arenaEdgeNbr hVA.1 tN ht)) := by
  classical
  wr_set f := arenaEdgeNbr hVA.1 tN ht
  have hlam : ∀ B ⊆ C, S.hg.toHGraph.lam B = (hVA.1.toSBD.torso tN).lam (B.image f) :=
    fun B hB => (arena_bd_image_eq_torso_bd hVA ht (hB.trans hC)).2.2.2.1
  intro B₁' B₂' hU hD
  have hmemC : ∀ s ∈ B₁' ∪ B₂', ∃ e ∈ C, f e = s := fun s hs => by
    rw [hU] at hs; exact Finset.mem_image.mp hs
  have himg : ∀ B' : Finset _, B' ⊆ B₁' ∪ B₂' → (C.filter fun e => f e ∈ B').image f = B' := by
    intro B' hB'
    ext s
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hs
      obtain ⟨e, he, rfl⟩ := hmemC s (hB' hs)
      exact ⟨e, ⟨he, hs⟩, rfl⟩
  have h1 := himg B₁' Finset.subset_union_left
  have h2 := himg B₂' Finset.subset_union_right
  have hU' : (C.filter fun e => f e ∈ B₁') ∪ (C.filter fun e => f e ∈ B₂') = C := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      have : f e ∈ B₁' ∪ B₂' := by rw [hU]; exact Finset.mem_image_of_mem f he
      rcases Finset.mem_union.mp this with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  have hD' : Disjoint (C.filter fun e => f e ∈ B₁') (C.filter fun e => f e ∈ B₂') := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    exact Finset.disjoint_left.mp hD he1.2 he2.2
  have e0 : (hVA.1.toSBD.torso tN).lam (C.image f) = S.hg.toHGraph.lam C := (hlam C le_rfl).symm
  have e1 : S.hg.toHGraph.lam (C.filter fun e => f e ∈ B₁') = (hVA.1.toSBD.torso tN).lam B₁' :=
    (hlam _ (Finset.filter_subset _ _)).trans (congrArg _ h1)
  have e2 : S.hg.toHGraph.lam (C.filter fun e => f e ∈ B₂') = (hVA.1.toSBD.torso tN).lam B₂' :=
    (hlam _ (Finset.filter_subset _ _)).trans (congrArg _ h2)
  rcases hwl _ _ hU' hD' with h | h | ⟨ha, hb⟩
  · left; rw [e0, ← e1]; exact h
  · right; left; rw [e0, ← e2]; exact h
  · right; right; rw [← e1, ← e2]; exact ⟨ha, hb⟩

/-- **Case 2.1 of Main Lemma 4.4**. Let `p` be a node of `P`, `t` a neighbor of
`p`, and `e` the arena hyperedge of `torso(p)` toward `t`. If the other arena hyperedges of
`torso(p)` form a `k`-well-linked set of the arena, then `ℒ(p⃗t)` is `k`-well-linked in `G`. The
set moves to `torso(p)` by `arena_isKWellLinked_torso`, and then to `G` by Lemma 6.7
(`expandTorso_isKWellLinked`), since every side toward `p` is `k`-better-linked
(`UpInvAt.betterLinked`). -/
theorem UpInvAt.kwl_side_of_arena {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {p t : S.ActiveNode} (hp : p.1 ∈ P)
    (ht : 2 ≤ S.activeTree.degree p) (hpt : S.activeTree.Adj p t) {e : ℕ}
    (he : e ∈ S.torsoEdgeSet p.1) (het : arenaEdgeNbr hVA.1 p ht e = t)
    (hkwl : S.hg.toHGraph.IsKWellLinked k (S.torsoEdgeSet p.1 \ {e})) :
    G.IsKWellLinked k (hVA.1.toSBD.edgeSide p t) := by
  classical
  have hT := arena_isKWellLinked_torso hVA ht Finset.sdiff_subset hkwl
  have himg : (S.torsoEdgeSet p.1 \ {e}).image (arenaEdgeNbr hVA.1 p ht) =
      (S.activeTree.neighborFinset p).erase t := by
    rw [Finset.image_sdiff_of_injOn (arenaEdgeNbr_injOn hVA.1 ht)
      (Finset.singleton_subset_iff.mpr he), arenaEdgeNbr_image_all hVA.1 ht,
      Finset.image_singleton, het, Finset.sdiff_singleton_eq_erase]
  have hT' : (hVA.1.toSBD.torso p).IsKWellLinked k ((S.activeTree.neighborFinset p).erase t) :=
    Eq.mp (congrArg (fun X => (hVA.1.toSBD.torso p).IsKWellLinked k X) himg) hT
  have hsub : (S.activeTree.neighborFinset p).erase t ⊆ (hVA.1.toSBD.torso p).edges :=
    Finset.erase_subset _ _
  have hG := hVA.1.toSBD.expandTorso_isKWellLinked ht
    (fun u hu => hI.betterLinked hp ((S.activeTree.mem_neighborFinset _ _).mp hu).symm) hsub hT'
  exact Eq.mp (congrArg (G.IsKWellLinked k) (hVA.1.toSBD.expandTorso_erase ht hpt)) hG

/-- **Case 2.1 keeps the invariant**. Let `t` be an internal node outside `P`
whose parent `p` is in `P`, with `ℒ(p⃗t)` `k`-well-linked in `G`. Then adding `t` to `P` keeps the
invariant. The new separation `(ℒ(t⃗p), ℒ(p⃗t))` is mixed-`k`-well-linked because `ℒ(t⃗p)` is
well-linked by invariant 1. The sides toward `t` other than `ℒ(p⃗t)` come from the children of
`t`, which are outside `P`, so they are well-linked (`UpInvAt.wl_child`). -/
theorem UpInvAt.insert {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {p t : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree t)
    (htP : t.1 ∉ P) (htp : S.parNode t.1 = p.1) (hp : p.1 ∈ P)
    (hkwl : G.IsKWellLinked k (hVA.1.toSBD.edgeSide p t)) :
    UpInvAt G k s S (insert t.1 P) hVA := by
  classical
  have htr : t.1 ≠ S.root := fun h => htP (h ▸ hI.root)
  obtain ⟨p', hp', htp', -⟩ := hVA.1.parNode_spec t htr
  have hpp : p' = p := Subtype.ext (hp'.trans htp)
  subst hpp
  have hwlt : G.IsWellLinked (hVA.1.toSBD.edgeSide t p') := by
    rw [← hVA.1.downSide_eq_edgeSide htp]
    exact hI.wl t ht htP
  have hsym : hVA.1.toSBD.edgeSide p' t = G.compl (hVA.1.toSBD.edgeSide t p') :=
    hVA.1.toSBD.edgeSide_symm htp'
  have hsym' : hVA.1.toSBD.edgeSide t p' = G.compl (hVA.1.toSBD.edgeSide p' t) :=
    hVA.1.toSBD.edgeSide_symm htp'.symm
  -- A neighbor of `t` in `P` is its parent.
  have hnbrP : ∀ v : S.ActiveNode, S.activeTree.Adj t v → v.1 ∈ P → v = p' := by
    intro v htv hv
    rcases hVA.1.adj_parNode htv with ⟨-, h⟩ | ⟨hvr, h⟩
    · exact Subtype.ext (h.symm.trans htp)
    · exact absurd (h ▸ hI.par v hv hvr) htP
  -- A neighbor of `t` other than its parent has a well-linked side toward `t`.
  have hnbrW : ∀ v : S.ActiveNode, S.activeTree.Adj v t → v ≠ p' →
      G.IsWellLinked (hVA.1.toSBD.edgeSide v t) := by
    intro v hvt hvp
    rcases hVA.1.adj_parNode hvt with ⟨hvr, h⟩ | ⟨-, h⟩
    · have hvP : v.1 ∉ P := fun hv => htP (h ▸ hI.par v hv hvr)
      exact hI.wl_child hvt h hvP
    · exact absurd (Subtype.ext (h.symm.trans htp)) hvp
  refine ⟨?_, ?_, Finset.mem_insert_of_mem hI.root, ?_, ?_, ?_, hI.adh, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨t.2.1, t.2.2⟩
    · exact hI.act x hx
  · intro u hu
    rcases Finset.mem_insert.mp hu with hu | hu
    · rw [show u = t from Subtype.ext hu]; exact ht
    · exact hI.int u hu
  · intro u hu hur
    rcases Finset.mem_insert.mp hu with hu | hu
    · rw [hu, htp]; exact Finset.mem_insert_of_mem hp
    · exact Finset.mem_insert_of_mem (hI.par u hu hur)
  · intro u hu huP
    exact hI.wl u hu fun h => huP (Finset.mem_insert_of_mem h)
  · intro u hu huP
    exact hI.unbr u hu fun h => huP (Finset.mem_insert_of_mem h)
  · intro u v huv hu hv
    rcases Finset.mem_insert.mp hu with hu1 | hu1 <;>
      rcases Finset.mem_insert.mp hv with hv1 | hv1
    · exact absurd (show u = v from Subtype.ext (hu1.trans hv1.symm)) (S.activeTree.ne_of_adj huv)
    · have hut : u = t := Subtype.ext hu1
      have hvp : v = p' := hnbrP v (by rw [← hut]; exact huv) hv1
      rw [hut, hvp]
      left
      rw [← hsym]
      exact ⟨hwlt, hkwl⟩
    · have hvt : v = t := Subtype.ext hv1
      have hup : u = p' := hnbrP u (by rw [← hvt]; exact huv.symm) hu1
      rw [hvt, hup]
      right
      rw [← hsym']
      exact ⟨hwlt, hkwl⟩
    · exact hI.mix u v huv hu1 hv1
  · intro u v₁ v₂ hu hv₁ hv₂ hn₁ hn₂
    rcases Finset.mem_insert.mp hu with hu1 | hu1
    · have hut : u = t := Subtype.ext hu1
      rw [hut] at hv₁ hv₂ hn₁ hn₂
      have h₁ : v₁ = p' := by_contra fun h => hn₁ (hnbrW v₁ hv₁ h)
      have h₂ : v₂ = p' := by_contra fun h => hn₂ (hnbrW v₂ hv₂ h)
      rw [h₁, h₂]
    · exact hI.one u v₁ v₂ hu1 hv₁ hv₂ hn₁ hn₂
  · intro u hu
    rcases Finset.mem_insert.mp hu with hu | hu
    · rw [show u = t from Subtype.ext hu]
      exact (hI.unbr t ht htP).mono (le_upBound s k) le_rfl subset_rfl
    · exact hI.unbrP u hu

/-! ## Case 2.3: a violator -/

/-- A multiplicity-`q`-violator of the arena inside the hyperedges of `torso(t)` is a
multiplicity-`q`-violator of `torso(t)`: the map to the neighbors is one to one there, and
hyperedges with the same vertex set have the same adhesion, since `vGlob` maps the vertices of an
arena hyperedge onto its adhesion (`arena_inc_image_eq_adh`). -/
theorem arena_isMultViolator_torso (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) {X : Finset ℕ} (hX : X ⊆ S.torsoEdgeSet tN.1) {q : ℕ}
    (hv : S.hg.toHGraph.IsMultViolator q X) :
    (hVA.1.toSBD.torso tN).IsMultViolator q (X.image (arenaEdgeNbr hVA.1 tN ht)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact (S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hVA.1 ht (hX he))
  · exact (Finset.card_image_of_injOn
      ((arenaEdgeNbr_injOn hVA.1 ht).mono (Finset.coe_subset.mpr hX))).trans hv.2.1
  · intro a ha b hb
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hb
    show hVA.1.toSBD.adh _ tN = hVA.1.toSBD.adh _ tN
    rw [← arena_inc_image_eq_adh hVA ht (hX he₁), ← arena_inc_image_eq_adh hVA ht (hX he₂),
      hv.2.2 e₁ he₁ e₂ he₂]

/-- **Case 2.3 of Main Lemma 4.4**. Let `p` be a node of `P` and `X` a
multiplicity-`3`-violator of the arena inside the hyperedges of `torso(p)`, as Lemma 10.1 returns
it. For every two hyperedges `C ⊆ X`, the separation `(C ▷ 𝒯, C̄ ▷ 𝒯)` is doubly well-linked in
`G`. This is Lemma 10.3 (`expandTorso_isDoublyWellLinked_of_isMultViolator`): invariant 5 gives
its hypothesis that all but at most one side toward `p` are well-linked. -/
theorem UpInvAt.dwl_of_arena_violator {P : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}
    (hI : UpInvAt G k s S P hVA) {p : S.ActiveNode} (hp : p.1 ∈ P)
    (ht : 2 ≤ S.activeTree.degree p) {X C : Finset ℕ} (hX : X ⊆ S.torsoEdgeSet p.1)
    (hv : S.hg.toHGraph.IsMultViolator 3 X) (hCX : C ⊆ X) (hC2 : C.card = 2) :
    G.IsDoublyWellLinked
      (hVA.1.toSBD.expandTorso p (C.image (arenaEdgeNbr hVA.1 p ht))) := by
  classical
  have hXT := arena_isMultViolator_torso hVA ht hX hv
  have hone : ∀ u ∈ hVA.1.toSBD.tree.neighborFinset p, ∀ v ∈ hVA.1.toSBD.tree.neighborFinset p,
      u ≠ v → G.IsWellLinked (hVA.1.toSBD.edgeSide u p) ∨
        G.IsWellLinked (hVA.1.toSBD.edgeSide v p) := by
    intro u hu v hv' huv
    by_contra h
    push Not at h
    exact huv (hI.one p u v hp ((S.activeTree.mem_neighborFinset _ _).mp hu).symm
      ((S.activeTree.mem_neighborFinset _ _).mp hv').symm h.1 h.2)
  refine hVA.1.toSBD.expandTorso_isDoublyWellLinked_of_isMultViolator ht hone hXT
    (Finset.image_subset_image hCX) ?_
  exact (Finset.card_image_of_injOn ((arenaEdgeNbr_injOn hVA.1 ht).mono
    (Finset.coe_subset.mpr (hCX.trans hX)))).trans hC2

end SBDState

end MinorDecomp
