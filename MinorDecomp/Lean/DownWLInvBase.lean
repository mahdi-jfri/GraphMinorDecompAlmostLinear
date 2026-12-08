module

public import MinorDecomp.Lean.DownWLChainFacts
public import MinorDecomp.Lean.DownWLKids
public import MinorDecomp.Lean.DownWL
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the invariant of Lemma 9.9

The invariant of the loop of Lemma 9.9 (`lem:downwlalgfinallem`) needs some facts about one
store, by node numbers:

* the side of a leaf is a single hyperedge, so it is well-linked (`downSide_leaf_wl`);
* the side of an internal node `y` towards its parent is the union of the sides of its children
  towards `y` (`downSide_eq_biUnion`);
* a parent is internal when the root is (`Valid.parNode_internal`);
* the half-edges `psKids S y ps` lead to exactly the children `c` of `y` with `ps[c] = 1`
  (`mem_psKids_iff`);
* the vertex set of a torso has at most `deg · adhsize` vertices (`bagOf_card_le`);
* Lemma 9.7 by node numbers (`merged_unbreakable`).
-/

public section

namespace MinorDecomp

/-- A single hyperedge is well-linked. -/
lemma HGraph.isWellLinked_singleton {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) (e : E) : H.IsWellLinked {e} := by
  intro B₁ B₂ hU hD
  by_cases h1 : e ∈ B₁
  · left
    have : B₁ = {e} := by
      apply Finset.Subset.antisymm
      · rw [← hU]; exact Finset.subset_union_left
      · exact Finset.singleton_subset_iff.mpr h1
    rw [this]
  · right
    have h2 : e ∈ B₂ := by
      have : e ∈ B₁ ∪ B₂ := by rw [hU]; exact Finset.mem_singleton_self e
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h h1
      · exact h
    have : B₂ = {e} := by
      apply Finset.Subset.antisymm
      · rw [← hU]; exact Finset.subset_union_right
      · exact Finset.singleton_subset_iff.mpr h2
    rw [this]

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- The side of an internal node `u` at the edge `uv` is the union of the sides towards `u` of
the other neighbours of `u`. -/
lemma edgeSide_eq_biUnion (𝒯 : SuperbranchDecomp G) {u v : 𝒯.ι} (hu : 2 ≤ 𝒯.tree.degree u)
    (huv : 𝒯.tree.Adj u v) :
    𝒯.edgeSide u v = ((𝒯.tree.neighborFinset u).erase v).biUnion fun r => 𝒯.edgeSide r u := by
  have hc := 𝒯.expandTorso_compl hu
    (A := {v}) (Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr huv))
  have hcompl : (𝒯.torso u).compl {v} = (𝒯.tree.neighborFinset u).erase v :=
    Finset.sdiff_singleton_eq_erase _ _
  have hsingle : 𝒯.expandTorso u {v} = 𝒯.edgeSide v u := by
    unfold expandTorso
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (𝒯.mem_nbr.mpr huv)),
      Finset.singleton_biUnion]
  rw [hcompl, hsingle] at hc
  rw [𝒯.edgeSide_symm huv.symm, ← hc]
  unfold expandTorso
  rw [Finset.inter_eq_left.mpr (Finset.erase_subset _ _)]

/-- The bag of an internal node is the vertex set of its torso. -/
lemma bag_of_two_le (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) :
    𝒯.bag t = (𝒯.torso t).verts := by
  unfold bag
  rw [dif_neg (by wr_omega)]

end SuperbranchDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- **The side of a leaf is well-linked**: it is a single hyperedge. -/
theorem downSide_leaf_wl (hV : S.Valid G) (x : S.ActiveNode) (hxr : x.1 ≠ S.root)
    (hxl : S.nIsLeaf.getD x.1 0 ≠ 0) : G.IsWellLinked (downSide G S x.1) := by
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec x hxr
  have hdeg : S.activeTree.degree x ≤ 1 := by
    rcases (hV.leaf_flag x).2 with h | h
    · exact absurd h hxl
    · exact (hV.leaf_flag x).1.mp h
  rw [downSide_def]
  rw [← hp, sideOf_eq hV x p]
  have := hV.toSBD.edgeSide_leaf (s := x) (t := p) hdeg hadj
  rw [this]
  exact G.isWellLinked_singleton _

/-- **The side of an internal node is the union of the sides of its children.** -/
theorem downSide_eq_biUnion (hV : S.Valid G) (y : S.ActiveNode) (hyr : y.1 ≠ S.root)
    (ht : 2 ≤ S.activeTree.degree y) :
    downSide G S y.1 = (S.childArena y.1).toFinset.biUnion fun e => sideOf G S (S.nbrOf e) y.1 := by
  classical
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec y hyr
  obtain ⟨hpe, -, -, -, hcA, hpT, hpn, -⟩ := hV.childArena_facts y hyr ht
  wr_set f := arenaEdgeNbr hV y ht
  have hsub : (S.childArena y.1).toFinset ⊆ S.torsoEdgeSet y.1 := by
    rw [hcA]; exact Finset.sdiff_subset
  rw [← biUnion_image_sides hV y ht hsub]
  rw [downSide_def]
  rw [← hp, sideOf_eq hV y p, hV.toSBD.edgeSide_eq_biUnion ht hadj]
  congr 1
  have hall := arenaEdgeNbr_image_all hV ht
  have hinj := arenaEdgeNbr_injOn hV ht (tN := y)
  have hfp : f (S.hTorsoE.getD hpe 0) = p := Subtype.ext (by rw [hpn, hp])
  rw [hcA]
  ext s
  constructor
  · intro hs'
    obtain ⟨hsp, hs⟩ := Finset.mem_erase.mp hs'
    change s ∈ S.activeTree.neighborFinset y at hs
    rw [← hall] at hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => hsp ?_⟩, rfl⟩
    rw [Finset.mem_singleton.mp h]; exact hfp
  · intro hs'
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨he, hne⟩ := Finset.mem_sdiff.mp he'
    refine Finset.mem_erase.mpr ⟨fun h => hne (Finset.mem_singleton.mpr
      (hinj he hpT (h.trans hfp.symm))), ?_⟩
    change f e ∈ S.activeTree.neighborFinset y
    rw [← hall]; exact Finset.mem_image_of_mem f he

/-- **A parent is internal** when the root is internal. -/
theorem Valid.parNode_internal (hV : S.Valid G) (hroot : S.nIsLeaf.getD S.root 0 = 0)
    (x : S.ActiveNode) (hxr : x.1 ≠ S.root) :
    ∃ p : S.ActiveNode, p.1 = S.parNode x.1 ∧ S.nIsLeaf.getD p.1 0 = 0 := by
  obtain ⟨p, hp, hadj, hroot_x, -⟩ := hV.parNode_spec x hxr
  refine ⟨p, hp, ?_⟩
  by_cases hpr : p.1 = S.root
  · rw [hpr]; exact hroot
  rcases (hV.leaf_flag p).2 with h | h
  · exact h
  exfalso
  have hdeg := (hV.leaf_flag p).1.mp h
  obtain ⟨pp, -, hadj', hroot_p, -⟩ := hV.parNode_spec p hpr
  have hx_pp : x = pp := by
    have hcard : (S.activeTree.neighborFinset p).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
    exact Finset.card_le_one.mp hcard x ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
      pp ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj')
  rw [← hx_pp] at hroot_p
  exact notMem_treeBranch_symm hroot_x hroot_p

/-- The half-edge of `y` towards a child `c` of `y`. -/
theorem Valid.half_to_child (hV : S.Valid G) {y c : ℕ} (hc : S.IsChild y c) :
    ∃ h ∈ S.nodeHalfEdges y, S.kidOf h = c ∧ S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 := by
  obtain ⟨hcc, hca, hcr, hpc⟩ := hc
  obtain ⟨p, hp, hadj, -, hte, hends⟩ := hV.parNode_spec ⟨c, hcc, hca⟩ hcr
  wr_set te := S.nParEdge.getD c 0
  have hv := hV.te_valid te hte
  have hpy : p.1 = y := hp.trans hpc
  -- The half-edge of `te` at `p = y`, and its opposite at `c`.
  obtain ⟨h, hh, hho, hhy, hhc⟩ : ∃ h, (h = 2 * te ∨ h = 2 * te + 1) ∧
      S.hEdge.getD h 0 = te ∧ S.hNode.getD h 0 = y ∧ S.hNode.getD (S.hOpp.getD h 0) 0 = c := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨2 * te + 1, Or.inr rfl, hv.2.2.2.2.2.2.2.2, h1.trans hpy, ?_⟩
      rw [hv.2.2.2.2.2.2.1]; exact h0
    · refine ⟨2 * te, Or.inl rfl, hv.2.2.2.2.2.2.2.1, h0.trans hpy, ?_⟩
      rw [hv.2.2.2.2.2.1]; exact h1
  have hyN : y < S.capN ∧ S.nActive.getD y 0 = 1 := by rw [← hpy]; exact p.2
  refine ⟨h, ((hV.node_dll y hyN.1 hyN.2).2.2.1 h).mpr ⟨⟨by rw [hho]; exact hte, by
    rw [hho]; exact hh⟩, hhy⟩, hhc, ?_⟩
  rw [hho]
  intro e
  by_cases hyr : y = S.root
  · rw [hyr, hV.par_root] at e
    have := hte.1; wr_omega
  · have := hV.parEdge_inj ⟨c, hcc, hca⟩ ⟨y, hyN.1, hyN.2⟩ hcr hyr e
    have hcy : c = y := congrArg Subtype.val this
    apply hadj.ne
    exact Subtype.ext (hcy.trans hpy.symm)

/-- **The half-edges of `psKids`.** They lead to exactly the children `c` of `y` with
`ps[c] = 1`. -/
theorem mem_psKids_iff (hV : S.Valid G) {y : ℕ} (hy : y < S.capN)
    (hya : S.nActive.getD y 0 = 1) (ps : List ℕ) (c : ℕ) :
    c ∈ (S.psKids y ps).map S.kidOf ↔ S.IsChild y c ∧ ps.getD c 0 = 1 := by
  constructor
  · intro hc
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    unfold psKids psSel at hh
    obtain ⟨hh, hb⟩ := List.mem_filter.mp hh
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
    exact ⟨(hV.child_of_half ⟨y, hy, hya⟩ hh hb.1).1, hb.2⟩
  · rintro ⟨hc, hps⟩
    obtain ⟨h, hh, hk, hpe⟩ := hV.half_to_child hc
    refine List.mem_map.mpr ⟨h, ?_, hk⟩
    unfold psKids psSel
    refine List.mem_filter.mpr ⟨hh, ?_⟩
    have : S.hNode.getD (S.hOpp.getD h 0) 0 = c := hk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, this]
    exact ⟨hpe, hps⟩

/-- The half-edges of `psKids` meet the hypotheses of a chain of contractions into `y`, when
the nodes `c` with `ps[c] = 1` are internal. -/
theorem psKids_ok (hV : S.Valid G) {y : ℕ} (hy : y < S.capN) (hya : S.nActive.getD y 0 = 1)
    (ps : List ℕ) (hint : ∀ c, S.IsChild y c → ps.getD c 0 = 1 → S.nIsLeaf.getD c 0 = 0) :
    KidsOk S y (S.psKids y ps) := by
  have hsub : (S.psKids y ps).Sublist (S.nodeHalfEdges y) := List.filter_sublist
  have hmem : ∀ h ∈ S.psKids y ps, h ∈ S.nodeHalfEdges y ∧
      S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 ∧
      ps.getD (S.kidOf h) 0 = 1 := by
    intro h hh
    unfold psKids psSel at hh
    obtain ⟨hh, hb⟩ := List.mem_filter.mp hh
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
    exact ⟨hh, hb.1, hb.2⟩
  refine ⟨fun h hh => (hmem h hh).1, fun h hh => (hmem h hh).2.1, fun h hh => ?_, ?_⟩
  · obtain ⟨hh1, hh2, hh3⟩ := hmem h hh
    exact hint _ (hV.child_of_half ⟨y, hy, hya⟩ hh1 hh2).1 hh3
  · have hnd : (S.psKids y ps).Nodup := hsub.nodup (hV.node_dll y hy hya).1.nodup
    refine List.Nodup.map_on (fun h₁ h₁m h₂ h₂m e => ?_) hnd
    exact (hV.node_dll y hy hya).2.2.2 h₁ (hmem h₁ h₁m).1 h₂ (hmem h₂ h₂m).1 e

/-- **The size of a torso.** An internal node of degree `d` in a decomposition of adhesion size
at most `a` has at most `d · a` vertices in its torso. -/
theorem bagOf_card_le (hV : S.Valid G) (x : S.ActiveNode) {a : ℕ}
    (ha : hV.toSBD.adhSize ≤ a) : (bagOf G S x.1).card ≤ S.nDeg.getD x.1 0 * a := by
  classical
  rw [bagOf_eq hV x, sbd_node_deg_eq hV x]
  have hsub : (hV.toSBD.torso x).verts ⊆
      (S.activeTree.neighborFinset x).biUnion fun s => hV.toSBD.adh s x := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := (hV.toSBD.mem_torso_verts).mp hv
    exact Finset.mem_biUnion.mpr ⟨s, (SimpleGraph.mem_neighborFinset _ _ _).mpr hs, hvs⟩
  calc (hV.toSBD.torso x).verts.card
      ≤ ((S.activeTree.neighborFinset x).biUnion fun s => hV.toSBD.adh s x).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S.activeTree.neighborFinset x, (hV.toSBD.adh s x).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S.activeTree.neighborFinset x, a := by
        refine Finset.sum_le_sum fun s hs => ?_
        exact (hV.toSBD.card_adh_le_adhSize
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hs).symm).trans ha
    _ = S.activeTree.degree x * a := by
        rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

/-- **Korhonen, Lemma 9.7, by node numbers.** Let `y` be an internal node, and `K` a list of
internal children of `y` whose sides towards `y` are semi-internally connected and whose torsos
have at most `h` vertices. If the torso of `y` has multiplicity at most `3` and a
`(2k, k)`-unbreakable vertex set, and the adhesions have size at most `2k`, then `V(y)` with the
vertex sets of the torsos of `K` is `(h · 3 · 2^{3k}, k)`-unbreakable. -/
theorem merged_unbreakable (hV : S.Valid G) (y : S.ActiveNode)
    (hyl : S.nIsLeaf.getD y.1 0 = 0) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (K : List ℕ)
    (hK : ∀ c ∈ K, S.IsChild y.1 c ∧ S.nIsLeaf.getD c 0 = 0 ∧
      G.IsSemiInternallyConnected (downSide G S c) ∧ (bagOf G S c).card ≤ h)
    (hmult : multOf G S y.1 ≤ 3) (hunbr : G.IsUnbreakableSet (2 * k) k (bagOf G S y.1))
    (hadh : hV.toSBD.adhSize ≤ 2 * k) :
    G.IsUnbreakableSet (h * 3 * 2 ^ (3 * k)) k
      (bagOf G S y.1 ∪ K.toFinset.biUnion (bagOf G S)) := by
  classical
  have hint : ∀ x : S.ActiveNode, S.nIsLeaf.getD x.1 0 = 0 → 2 ≤ S.activeTree.degree x :=
    fun x hx => hV.two_le_degree' x hx
  have hbag : ∀ x : S.ActiveNode, S.nIsLeaf.getD x.1 0 = 0 → hV.toSBD.bag x = bagOf G S x.1 :=
    fun x hx => (hV.toSBD.bag_of_two_le (hint x hx)).trans (bagOf_eq hV x).symm
  let Q : Finset S.ActiveNode := Finset.univ.filter fun c => c.1 ∈ K
  have hQK : (Q.biUnion fun c => hV.toSBD.bag c) = K.toFinset.biUnion (bagOf G S) := by
    have e1 : (Q.biUnion fun c => hV.toSBD.bag c) = Q.biUnion fun c => bagOf G S c.1 :=
      Finset.biUnion_congr rfl fun c hc => hbag c (hK c.1 (Finset.mem_filter.mp hc).2).2.1
    rw [e1]
    ext v
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hv⟩
      have hc' : c.1 ∈ K := (Finset.mem_filter.mp hc).2
      exact ⟨c.1, List.mem_toFinset.mpr hc', hv⟩
    · rintro ⟨c, hc, hv⟩
      have hc' : c ∈ K := List.mem_toFinset.mp hc
      obtain ⟨⟨hcc, hca, -⟩, -, -⟩ := hK c hc'
      exact ⟨⟨c, hcc, hca⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, hv⟩
  have hQ_nbr : Q ⊆ hV.toSBD.tree.neighborFinset y := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hc
    obtain ⟨⟨-, -, hcr, hpc⟩, -⟩ := hK c.1 hc
    obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec c hcr
    have : p = y := Subtype.ext (hp.trans hpc)
    rw [this] at hadj
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
  have hQ_props : ∀ c ∈ Q, G.IsSemiInternallyConnected (hV.toSBD.edgeSide c y) ∧
      (hV.toSBD.bag c).card ≤ h := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q] at hc
    obtain ⟨⟨-, -, hcr, hpc⟩, hcl, hsic, hcard⟩ := hK c.1 hc
    refine ⟨?_, by rw [hbag c hcl]; exact hcard⟩
    have : downSide G S c.1 = hV.toSBD.edgeSide c y := by
      rw [downSide_def, hpc]; exact sideOf_eq hV c y
    rw [← this]; exact hsic
  have key := hV.toSBD.isUnbreakableSet_union_children (hint y hyl) hk hh hQ_nbr hQ_props
    (by rw [← multOf_eq hV y]; exact hmult) (by rw [hbag y hyl]; exact hunbr) hadh
  rw [hbag y hyl] at key
  convert key using 2
  exact hQK.symm

end SBDState

end MinorDecomp
