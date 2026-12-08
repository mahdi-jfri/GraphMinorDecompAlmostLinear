module

public import MinorDecomp.Lean.DownWLSide
public import MinorDecomp.Lean.DownWLBag
public import MinorDecomp.Lean.DownWLCollect
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Wram.FastArithHook

/-!
# Sides towards the parent, and torsos, by node numbers (Lemma 9.9)

The invariant of Lemma 9.9 (`lem:downwlalgfinallem`) speaks of `ℒ(x→p)` for each node `x` with
parent `p`, of the multiplicity of `torso(x)`, and of the vertex set `V(x)` of `torso(x)`. The
program names nodes by their numbers in the store, and keeps these numbers across the operations
of Section 8. This file names these objects by numbers:

* `downSide G S x`, the side `ℒ(x→p)` of `x` towards its parent `p = parNode x`;
* `bagOf G S x` and `multOf G S x`, the vertex set and the multiplicity of `torso(x)`.

It proves what one contraction (Lemma 8.1) and one split (Lemma 8.2) do to them.

* A contraction of the child `u` into its parent `v` keeps the side towards the parent of every
  other node (`IsContractedState.downSide_eq`). The parent of a child of `u` becomes `v`
  (`IsContractedState.parNode_eq`), and the edge from it to `v` has the side it had towards `u`
  (`IsContractedState.sideOf_map`).
* A split of `t` by hyperedges `C` of `torso(t)` below its parent keeps the side towards the
  parent of every old node (`IsSplitState.downSide_eq`), and the side of the new node is the union
  of the sides of the children of `t` along `C` (`IsSplitState.downSide_new`).
* Both keep the torso of every node they do not touch, and the new torsos lie in the old ones
  (`IsContractedState.bagOf_other`, `IsContractedState.bagOf_v`, `IsSplitState.bagOf_other`,
  `IsSplitState.bagOf_t_subset`, `IsSplitState.bagOf_new_subset`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

open Classical in
/-- The vertex set `V(x)` of the torso of the node numbered `x` (Korhonen, Section 3.2), or `∅`
when `S` is not valid or `x` is not an active node. -/
noncomputable def bagOf (G : HGraph ℕ ℕ) (S : SBDState) (x : ℕ) : Finset ℕ :=
  if h : S.Valid G ∧ x < S.capN ∧ S.nActive.getD x 0 = 1
  then (h.1.toSBD.torso ⟨x, h.2.1, h.2.2⟩).verts else ∅

open Classical in
/-- The multiplicity of the torso of the node numbered `x` (Korhonen, Section 3.1), or `0` when
`S` is not valid or `x` is not an active node. -/
noncomputable def multOf (G : HGraph ℕ ℕ) (S : SBDState) (x : ℕ) : ℕ :=
  if h : S.Valid G ∧ x < S.capN ∧ S.nActive.getD x 0 = 1
  then (h.1.toSBD.torso ⟨x, h.2.1, h.2.2⟩).multiplicity else 0

/-- The side `ℒ(x→p)` of the node numbered `x` towards its parent `p` in the store. -/
noncomputable def downSide (G : HGraph ℕ ℕ) (S : SBDState) (x : ℕ) : Finset ℕ :=
  sideOf G S x (S.parNode x)

lemma downSide_def (S : SBDState) (x : ℕ) : downSide G S x = sideOf G S x (S.parNode x) := by
  unfold downSide; rfl

lemma bagOf_eq {S : SBDState} (hV : S.Valid G) (x : S.ActiveNode) :
    bagOf G S x.1 = (hV.toSBD.torso x).verts := by
  unfold bagOf
  exact dite_eq_left_of_eq_true (eq_true ⟨hV, x.2.1, x.2.2⟩)

lemma multOf_eq {S : SBDState} (hV : S.Valid G) (x : S.ActiveNode) :
    multOf G S x.1 = (hV.toSBD.torso x).multiplicity := by
  unfold multOf
  exact dite_eq_left_of_eq_true (eq_true ⟨hV, x.2.1, x.2.2⟩)

end SBDState

open SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState}

/-! ## A contraction -/

section Contract

variable {te u v : ℕ}

/-- The number of the node that `x` becomes when `u` is contracted into `v`. -/
@[expose] def cMap (u v x : ℕ) : ℕ := if x = u then v else x

lemma cMap_of_ne {u v x : ℕ} (h : x ≠ u) : cMap u v x = x := by
  unfold cMap; simp only [h, ↓reduceIte]

/-- **A contraction keeps the sides of the other edges, renamed.** Across a contraction of the
internal node `u` into the internal node `v`, an edge `xp` of the old tree whose ends do not both
go to `v` keeps its side. -/
theorem IsContractedState.sideOf_map (hVA : S.ValidAdh G) (hC : IsContractedState S S' te u v)
    (hu : S.nIsLeaf.getD u 0 = 0) (hv : S.nIsLeaf.getD v 0 = 0) {x p : S.ActiveNode}
    (hadj : S.activeTree.Adj x p) (hne : cMap u v x.1 ≠ cMap u v p.1) :
    sideOf G S' (cMap u v x.1) (cMap u v p.1) = sideOf G S x.1 p.1 := by
  obtain ⟨hV', vN', π, hvN', hπ, -, hCO⟩ := isContractedState_valid hVA hC hu hv
  have hxv : (π x).1 = cMap u v x.1 := hπ x
  have hpv : (π p).1 = cMap u v p.1 := hπ p
  have hne' : π x ≠ π p := fun e => hne (by rw [← hxv, ← hpv, e])
  calc sideOf G S' (cMap u v x.1) (cMap u v p.1) = sideOf G S' (π x).1 (π p).1 := by
        rw [hxv, hpv]
    _ = hV'.toSBD.edgeSide (π x) (π p) := sideOf_eq hV' _ _
    _ = hVA.1.toSBD.edgeSide x p := hCO.edgeSide_eq hadj hne'
    _ = sideOf G S x.1 p.1 := (sideOf_eq hVA.1 x p).symm

/-- **A contraction keeps the other torsos.** -/
theorem IsContractedState.bagOf_other (hVA : S.ValidAdh G) (hC : IsContractedState S S' te u v)
    (hu : S.nIsLeaf.getD u 0 = 0) (hv : S.nIsLeaf.getD v 0 = 0) (x : S.ActiveNode)
    (hxu : x.1 ≠ u) (hxv : x.1 ≠ v) :
    bagOf G S' x.1 = bagOf G S x.1 ∧ multOf G S' x.1 = multOf G S x.1 := by
  obtain ⟨hV', vN', π, hvN', hπ, -, hCO⟩ := isContractedState_valid hVA hC hu hv
  have hxv' : (π x).1 = x.1 := (hπ x).trans (cMap_of_ne hxu)
  constructor
  · calc bagOf G S' x.1 = bagOf G S' (π x).1 := by rw [hxv']
      _ = (hV'.toSBD.torso (π x)).verts := bagOf_eq hV' _
      _ = (hVA.1.toSBD.torso x).verts := hCO.torso_verts_other (fun e => hxu (congrArg Subtype.val e))
          (fun e => hxv (congrArg Subtype.val e))
      _ = bagOf G S x.1 := (bagOf_eq hVA.1 x).symm
  · calc multOf G S' x.1 = multOf G S' (π x).1 := by rw [hxv']
      _ = (hV'.toSBD.torso (π x)).multiplicity := multOf_eq hV' _
      _ = (hVA.1.toSBD.torso x).multiplicity := hCO.torso_mult_other (fun e => hxu (congrArg Subtype.val e))
          (fun e => hxv (congrArg Subtype.val e))
      _ = multOf G S x.1 := (multOf_eq hVA.1 x).symm

/-- **The torso of the merged node.** After the contraction of `u` into `v`, the torso of `v` has
the vertices of the old torsos of `u` and `v`. -/
theorem IsContractedState.bagOf_v (hVA : S.ValidAdh G) (hC : IsContractedState S S' te u v)
    (hu : S.nIsLeaf.getD u 0 = 0) (hv : S.nIsLeaf.getD v 0 = 0) :
    bagOf G S' v = bagOf G S u ∪ bagOf G S v := by
  obtain ⟨hV', vN', π, hvN', hπ, -, hCO⟩ := isContractedState_valid hVA hC hu hv
  have h := hCO.torso_verts_w
  rw [← bagOf_eq hV', ← bagOf_eq hVA.1, ← bagOf_eq hVA.1, hvN'] at h
  exact h

/-- The new end of a half-edge of an old edge that stays. -/
private lemma IsContractedState.hNode_map (hC : IsContractedState S S' te u v) {te' : ℕ}
    (hte' : S.isActiveTE te') (hne : te' ≠ te) {h : ℕ} (hh : h = 2 * te' ∨ h = 2 * te' + 1) :
    S'.hNode.getD h 0 = cMap u v (S.hNode.getD h 0) := by
  have hact' : S'.isActiveTE te' :=
    ⟨hte'.1, hC.teNext_eq ▸ hte'.2.1, (hC.teActive_other te' hne).trans hte'.2.2⟩
  have hmem : h ∈ [2 * te', 2 * te' + 1] := by rcases hh with rfl | rfl <;> simp
  rw [hC.hNode_eq te' hact' h hmem]
  rfl

/-- **The parents after a contraction.** Let `u` be a child of `v`, other than the root, and
contract `u` into `v`. The parent of a node `x ≠ u` is then the image of its old parent. -/
theorem IsContractedState.parNode_eq (hV : S.Valid G) (hC : IsContractedState S S' te u v)
    (hte : te = S.nParEdge.getD u 0) (hur : u ≠ S.root) (x : S.ActiveNode) (hxu : x.1 ≠ u)
    (hxr : x.1 ≠ S.root) : S'.parNode x.1 = cMap u v (S.parNode x.1) := by
  have hvx := hV.te_valid te hC.te_act
  have huv : u ≠ v := by
    rcases hC.uv_end with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [← h0, ← h1]; exact hvx.2.2.2.2.1
    · rw [← h0, ← h1]; exact fun e => hvx.2.2.2.2.1 e.symm
  obtain ⟨p, hp, hxp, -, hte', hends⟩ := hV.parNode_spec x hxr
  -- The parent edge of `x` is not the contracted edge.
  have hne : S.nParEdge.getD x.1 0 ≠ te := by
    intro e
    by_cases hxv : x.1 = v
    · -- Then `te` is the parent edge of both `x` and `u`.
      have huN : u < S.capN ∧ S.nActive.getD u 0 = 1 := by
        rcases hC.uv_end with ⟨h0, -⟩ | ⟨-, h1⟩
        · exact h0 ▸ hV.end_active hC.te_act (Or.inl rfl)
        · exact h1 ▸ hV.end_active hC.te_act (Or.inr rfl)
      have := hV.parEdge_inj x ⟨u, huN⟩ hxr hur (e.trans hte)
      exact hxu (congrArg Subtype.val this)
    · rw [e] at hends
      rcases hC.uv_end with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hends with ⟨k0, k1⟩ | ⟨k0, k1⟩
      · exact hxu (k0.symm.trans h0)
      · exact hxv (k1.symm.trans h1)
      · exact hxv (k0.symm.trans h0)
      · exact hxu (k1.symm.trans h1)
  have hpar' : S'.nParEdge.getD x.1 0 = S.nParEdge.getD x.1 0 := by
    by_cases hxv : x.1 = v
    · rw [hxv, hC.par_v]
      have h1 : ¬ S.root = u := fun e => hur e.symm
      have h2 : ¬ S.nParEdge.getD v 0 = te := by rw [← hxv]; exact hne
      simp only [h1, h2, ↓reduceIte]
    · exact hC.par_other x.1 hxu hxv
  have h0 := hC.hNode_map hte' hne (Or.inl rfl)
  have h1 := hC.hNode_map hte' hne (Or.inr rfl)
  have hpx : p.1 ≠ x.1 := fun e => hxp.ne (Subtype.ext e).symm
  unfold parNode otherEnd
  rw [hpar', h0, h1]
  unfold cMap
  rcases hends with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rw [k0, k1] <;> split_ifs <;> wr_omega

/-- The parent of `u` is `v` when `te` is the parent edge of `u`. -/
private lemma IsContractedState.parNode_u (hV : S.Valid G) (hC : IsContractedState S S' te u v)
    (hte : te = S.nParEdge.getD u 0) : S.parNode u = v := by
  have hvx := hV.te_valid te hC.te_act
  unfold parNode otherEnd
  rw [← hte]
  rcases hC.uv_end with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; simp only [↓reduceIte]
  · have huv : v ≠ u := by rw [← h0, ← h1]; exact hvx.2.2.2.2.1
    rw [h0, h1]; simp only [huv, ↓reduceIte]

/-- **A contraction of a child into its parent keeps the other sides towards the parents.** Let
`u` be a child of `v` other than the root, both internal, and contract `u` into `v`. Every other
node `x` other than the root keeps its side towards its parent. -/
theorem IsContractedState.downSide_eq (hVA : S.ValidAdh G) (hC : IsContractedState S S' te u v)
    (hu : S.nIsLeaf.getD u 0 = 0) (hv : S.nIsLeaf.getD v 0 = 0)
    (hte : te = S.nParEdge.getD u 0) (hur : u ≠ S.root) (x : S.ActiveNode) (hxu : x.1 ≠ u)
    (hxr : x.1 ≠ S.root) : downSide G S' x.1 = downSide G S x.1 := by
  have hV := hVA.1
  obtain ⟨p, hp, hxp, hroot, -, -⟩ := hV.parNode_spec x hxr
  have hpar := hC.parNode_eq hV hte hur x hxu hxr
  have hxm : cMap u v x.1 = x.1 := cMap_of_ne hxu
  have hpx : p.1 ≠ x.1 := fun e => hxp.ne (Subtype.ext e).symm
  have hne : cMap u v x.1 ≠ cMap u v p.1 := by
    rw [hxm]
    unfold cMap
    split_ifs with hpu
    · -- `x = v` and `p = u` is not possible: the root would be on both sides of `uv`.
      intro hxv
      have huN : u < S.capN ∧ S.nActive.getD u 0 = 1 := by rw [← hpu]; exact p.2
      obtain ⟨pu, hpu', -, hroot', -, -⟩ := hV.parNode_spec ⟨u, huN⟩ hur
      have h1 : pu = x := Subtype.ext (by rw [hpu', hC.parNode_u hV hte, hxv])
      have h2 : p = ⟨u, huN⟩ := Subtype.ext hpu
      rw [h1] at hroot'
      rw [h2] at hroot
      exact notMem_treeBranch_symm hroot hroot'
    · exact hpx.symm
  have key := hC.sideOf_map hVA hu hv hxp hne
  unfold downSide
  rw [hpar, ← hp, ← hxm]
  exact key.trans (by rw [hxm])

end Contract

/-! ## A split -/

section Split

variable {t : ℕ} {C mapOut : List ℕ}

/-- The number of the old node that the node `x` of the split comes from: the new node `n` comes
from `t`. -/
@[expose] def sMap (t n x : ℕ) : ℕ := if x = n then t else x

lemma sMap_of_ne {t n x : ℕ} (h : x ≠ n) : sMap t n x = x := by
  unfold sMap; simp only [h, ↓reduceIte]

/-- An internal node has degree at least two. -/
lemma SBDState.Valid.two_le_degree' (hV : S.Valid G) (x : S.ActiveNode)
    (hx : S.nIsLeaf.getD x.1 0 = 0) : 2 ≤ S.activeTree.degree x := by
  by_contra hlt
  have h1 := (hV.leaf_flag x).1.mpr (by wr_omega)
  wr_omega

/-- A hyperedge of the arena of `t` below the parent comes from a half-edge of `t` other than the
parent edge. -/
lemma SBDState.Valid.mem_childArena (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.childArena tN.1) :
    ∃ h ∈ S.nodeHalfEdges tN.1, S.hEdge.getD h 0 ≠ S.nParEdge.getD tN.1 0 ∧
      S.hTorsoE.getD h 0 = e ∧ S.eToH.getD e 0 = h := by
  unfold childArena dwSel at he
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
  obtain ⟨hh, hne⟩ := List.mem_filter.mp hh
  refine ⟨h, hh, by simpa using hne, rfl, (hV.arena_edge_of_half tN ht h hh).2.1⟩

/-- The node at the other end of a hyperedge of the arena of `t` below the parent is a child
of `t`. -/
lemma SBDState.Valid.nbrOf_child (hV : S.Valid G) (tN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.childArena tN.1) :
    S.IsChild tN.1 (S.nbrOf e) := by
  obtain ⟨h, hh, hpe, -, he'⟩ := hV.mem_childArena tN ht he
  have := (hV.child_of_half tN hh hpe).1
  unfold nbrOf; rw [he']; exact this

/-- **A split keeps the sides of the other edges.** Across a split of Lemma 8.2 of `t`, an edge
`xp` of the new tree whose ends come from different old nodes has the side of the old edge. -/
theorem IsSplitState.sideOf_map (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    {x p : S'.ActiveNode} (hadj : S'.activeTree.Adj x p)
    (hne : sMap t S.nodeNext x.1 ≠ sMap t S.nodeNext p.1) :
    sideOf G S' x.1 p.1 = sideOf G S (sMap t S.nodeNext x.1) (sMap t S.nodeNext p.1) := by
  obtain ⟨hV', tCN', tN', π, -, -, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hxv : (π x).1 = sMap t S.nodeNext x.1 := hπ x
  have hpv : (π p).1 = sMap t S.nodeNext p.1 := hπ p
  have hne' : π x ≠ π p := fun e => hne (by rw [← hxv, ← hpv, e])
  calc sideOf G S' x.1 p.1 = hV'.toSBD.edgeSide x p := sideOf_eq hV' x p
    _ = hVA.1.toSBD.edgeSide (π x) (π p) := (hSO.contracted.edgeSide_eq hadj hne').symm
    _ = sideOf G S (π x).1 (π p).1 := (sideOf_eq hVA.1 _ _).symm
    _ = _ := by rw [hxv, hpv]

/-- **A split keeps the other torsos.** -/
theorem IsSplitState.bagOf_other (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (x : S'.ActiveNode) (hxt : x.1 ≠ t) (hxn : x.1 ≠ S.nodeNext) :
    bagOf G S' x.1 = bagOf G S x.1 ∧ multOf G S' x.1 = multOf G S x.1 := by
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hxv : (π x).1 = x.1 := (hπ x).trans (sMap_of_ne hxn)
  have h1 : x ≠ tCN' := fun e => hxn (by rw [e, htC])
  have h2 : x ≠ tN' := fun e => hxt (by rw [e, htN])
  constructor
  · calc bagOf G S' x.1 = (hV'.toSBD.torso x).verts := bagOf_eq hV' x
      _ = (hVA.1.toSBD.torso (π x)).verts := (hSO.torso_verts_other h1 h2).symm
      _ = bagOf G S (π x).1 := (bagOf_eq hVA.1 _).symm
      _ = bagOf G S x.1 := by rw [hxv]
  · calc multOf G S' x.1 = (hV'.toSBD.torso x).multiplicity := multOf_eq hV' x
      _ = (hVA.1.toSBD.torso (π x)).multiplicity := (hSO.torso_mult_other h1 h2).symm
      _ = multOf G S (π x).1 := (multOf_eq hVA.1 _).symm
      _ = multOf G S x.1 := by rw [hxv]

/-- **The torso of `t` after a split lies in its old torso.** -/
theorem IsSplitState.bagOf_t_subset (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut) :
    bagOf G S' t ⊆ bagOf G S t := by
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have h := hSO.torso_verts_tR_subset
  rw [← bagOf_eq hV', ← bagOf_eq hVA.1, htN] at h
  exact h

/-- **The torso of the new node lies in the old torso of `t`.** -/
theorem IsSplitState.bagOf_new_subset (hVA : S.ValidAdh G)
    (hSp : IsSplitState S S' t C mapOut) : bagOf G S' S.nodeNext ⊆ bagOf G S t := by
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have h := hSO.torso_verts_tC_subset
  rw [← bagOf_eq hV', ← bagOf_eq hVA.1, htC] at h
  exact h

/-- The parent edge of a node keeps its number across a split of `t` by hyperedges below the
parent of `t`. -/
lemma IsSplitState.nParEdge_eq (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0) (x : S.ActiveNode) :
    S'.nParEdge.getD x.1 0 = S.nParEdge.getD x.1 0 := by
  by_cases hxt : x.1 = t
  · rw [hxt, hSp.par_t]
    have : ¬ (0 < S.nParEdge.getD t 0 ∧
        ∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0) :=
      fun ⟨_, e, he, h⟩ => hCp e he h
    simp only [this, ↓reduceIte]
  · have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
    exact hSp.par_other x.1 hxt hxn

/-- **The parents after a split.** Across a split of `t` by hyperedges below the parent of `t`,
the parent of an old node `x` other than the root comes from the old parent of `x`. -/
theorem IsSplitState.parNode_map (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0) (x : S.ActiveNode)
    (hxr : x.1 ≠ S.root) : sMap t S.nodeNext (S'.parNode x.1) = S.parNode x.1 := by
  obtain ⟨p, hp, hxp, -, hte', hends⟩ := hV.parNode_spec x hxr
  have hpar' := hSp.nParEdge_eq hV hCp x
  wr_set te' := S.nParEdge.getD x.1 0 with hte'_def
  have hvx := hV.te_valid te' hte'
  have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
  have hpn : p.1 ≠ S.nodeNext := (hV.active_lt p.1 p.2.1 p.2.2).ne
  have hpx : p.1 ≠ x.1 := fun e => hxp.ne (Subtype.ext e).symm
  -- The new end of each half-edge of `te'`.
  have hnew : ∀ h ∈ [2 * te', 2 * te' + 1], S'.hNode.getD h 0 =
      if S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C then S.nodeNext else S.hNode.getD h 0 :=
    hSp.hNode_old te' hte'
  -- The half-edge of `te'` at `t` keeps `t` when `x = t`.
  have hkeep : ∀ h ∈ [2 * te', 2 * te' + 1], S.hNode.getD h 0 = x.1 →
      ¬ (S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C) := by
    rintro h hh hhx ⟨hht, hC⟩
    have hxt : x.1 = t := hhx.symm.trans hht
    have hxN : 2 ≤ S.activeTree.degree x := by
      apply SBDState.Valid.two_le_degree' hV x; rw [hxt]; exact hSp.t_int
    have hE : S.hEdge.getD h 0 = te' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      exacts [hvx.2.2.2.2.2.2.2.1, hvx.2.2.2.2.2.2.2.2]
    have hmem : h ∈ S.nodeHalfEdges x.1 := by
      refine ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mpr ⟨⟨by rw [hE]; exact hte', ?_⟩, hhx⟩
      rw [hE]; simpa using hh
    have heH := (hV.arena_edge_of_half x hxN h hmem).2.1
    apply hCp _ hC
    rw [heH, hE, hte'_def, hxt]
  unfold parNode otherEnd
  rw [hpar', hnew _ (by simp), hnew _ (by simp)]
  have hk0 := hkeep _ (by simp : 2 * te' ∈ [2 * te', 2 * te' + 1])
  have hk1 := hkeep _ (by simp : 2 * te' + 1 ∈ [2 * te', 2 * te' + 1])
  unfold sMap
  rcases hends with ⟨k0, k1⟩ | ⟨k0, k1⟩
  · have hk0' := hk0 k0
    rw [k0] at hk0'
    rw [k0, k1]
    simp only [hk0', ↓reduceIte]
    by_cases hq : S.hTorsoE.getD (2 * te' + 1) 0 ∈ C
    · simp only [hq, and_true]; split_ifs <;> wr_omega
    · simp only [hq, and_false, ↓reduceIte]; split_ifs <;> wr_omega
  · have hk1' := hk1 k1
    rw [k1] at hk1'
    rw [k0, k1]
    simp only [hk1', ↓reduceIte]
    by_cases hq : S.hTorsoE.getD (2 * te') 0 ∈ C
    · simp only [hq, and_true]; split_ifs <;> wr_omega
    · simp only [hq, and_false, ↓reduceIte]; split_ifs <;> wr_omega

/-- **A split keeps the sides towards the parents of the old nodes.** -/
theorem IsSplitState.downSide_eq (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0) (x : S.ActiveNode)
    (hxr : x.1 ≠ S.root) : downSide G S' x.1 = downSide G S x.1 := by
  have hV := hVA.1
  obtain ⟨hV', -, -, -, -, -, -, -, -⟩ := isSplitState_valid hVA hSp
  have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
  let x' : S'.ActiveNode := ⟨x.1, by rw [hSp.capN_eq]; exact x.2.1,
    (hSp.nActive_other x.1 hxn).trans x.2.2⟩
  have hxr' : x'.1 ≠ S'.root := by rw [hSp.root_eq]; exact hxr
  obtain ⟨p', hp', hxp', -, -, -⟩ := hV'.parNode_spec x' hxr'
  obtain ⟨p, hp, hxp, -, -, -⟩ := hV.parNode_spec x hxr
  have hpar := hSp.parNode_map hV hCp x hxr
  have hxm : sMap t S.nodeNext x.1 = x.1 := sMap_of_ne hxn
  have hpm : sMap t S.nodeNext p'.1 = S.parNode x.1 := by rw [hp']; exact hpar
  have hpx : p.1 ≠ x.1 := fun e => hxp.ne (Subtype.ext e).symm
  have hne : sMap t S.nodeNext x'.1 ≠ sMap t S.nodeNext p'.1 := by
    show sMap t S.nodeNext x.1 ≠ _
    rw [hxm, hpm, ← hp]; exact hpx.symm
  have key := hSp.sideOf_map hVA hxp' hne
  unfold downSide
  rw [← hp']
  calc sideOf G S' x'.1 p'.1 = _ := key
    _ = sideOf G S x.1 (S.parNode x.1) := by
      show sideOf G S (sMap t S.nodeNext x.1) (sMap t S.nodeNext p'.1) = _
      rw [hxm, hpm]

/-- **The side of the new node is the union of the sides of the children along `C`.** -/
theorem IsSplitState.downSide_new (hVA : S.ValidAdh G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) :
    downSide G S' S.nodeNext = C.toFinset.biUnion fun e => downSide G S (S.nbrOf e) := by
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := SBDState.Valid.two_le_degree' hV tN hSp.t_int
  have hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0 := by
    intro e he
    obtain ⟨h, -, hpe, -, he'⟩ := hV.mem_childArena tN ht (hCa e he)
    rw [he']; exact hpe
  have hcond : ¬ (0 < S.nParEdge.getD t 0 ∧
      ∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0) :=
    fun ⟨_, e, he, h⟩ => hCp e he h
  have hpar : S'.parNode S.nodeNext = t := by
    obtain ⟨h0, h1, -⟩ := hSp.hNew
    have htn : t ≠ S.nodeNext := (hV.active_lt t hSp.t_lt hSp.t_act).ne
    unfold parNode otherEnd
    rw [hSp.par_tC]
    simp only [hcond, ↓reduceIte, h0, htn]
  unfold downSide
  rw [hpar, hSp.sideOf_new_eq hVA]
  refine Finset.biUnion_congr rfl fun e he => ?_
  have hch := hV.nbrOf_child tN ht (hCa e (List.mem_toFinset.mp he))
  rw [hch.2.2.2]

end Split

end MinorDecomp
