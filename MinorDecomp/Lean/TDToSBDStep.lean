module

public import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Wram.FastArithHook

/-!
# One split of the center (Main Lemma 4.2)

The program of Main Lemma 4.2 (Korhonen, arXiv:2411.02658v1) keeps a
stored superbranch decomposition whose center node `cN` stands for the center `c` of `T'`
(`LeafCtx.IsCenter`). Going over `ord` backwards, it splits from the center, for each branching
node `b ≠ c`, the half-edges of the child items of `b` (Lemma 8.2). This file states what holds
between the splits (`StarTreeInv`) and proves that one split keeps it (`starTreeInv_split`).

The invariant has three parts.

* `top`: each item `i` that hangs at the center (`LeafCtx.IsTop`) has its arena edge
  `arenaOf[enc i]` in the torso of the center, and the leaves on its side are `leafSetI i`.
* `edges`: the edge condition `EdgeSepOK` holds at every edge.
* `nodes`: the node condition `NodeSepOK` holds at every internal node other than the center,
  with the label `lab`.

After the last split, the items at the center are the final children of `c`, so the node
condition holds at the center too; `isDerivedFromTD_of_sepOK` then gives `IsDerivedFromTD`.
-/

public section

namespace MinorDecomp

open Finset

/-- The invariant of the split loop. -/
structure StarTreeInv (G : Graph) (X : LeafCtx) (z c : Fin X.D.k) (j cN : ℕ) (S : SBDState)
    (arenaOf : List ℕ) (lab : ℕ → Fin X.D.k) : Prop where
  vA : S.ValidAdh (HGraph.ofGraphNat G)
  len : arenaOf.length = X.N + X.D.k
  cN_lt : cN < S.capN
  cN_act : S.nActive.getD cN 0 = 1
  cN_int : S.nIsLeaf.getD cN 0 = 0
  top : ∀ (hV : S.Valid (HGraph.ofGraphNat G))
      (ht : 2 ≤ S.activeTree.degree ⟨cN, cN_lt, cN_act⟩) (i : ℕ ⊕ Fin X.D.k), X.IsTop z c j i →
    arenaOf.getD (X.enc i) 0 ∈ S.torsoEdgeSet cN ∧
      hV.toSBD.edgeSide (arenaEdgeNbr hV ⟨cN, cN_lt, cN_act⟩ ht (arenaOf.getD (X.enc i) 0))
        ⟨cN, cN_lt, cN_act⟩ = X.leafSetI i
  edges : ∀ (hV : S.Valid (HGraph.ofGraphNat G)) (x y : S.ActiveNode), S.activeTree.Adj x y →
    EdgeSepOK X.att hV.toSBD x y
  nodes : ∀ (hV : S.Valid (HGraph.ofGraphNat G)) (t : S.ActiveNode),
    2 ≤ S.activeTree.degree t → t.1 ≠ cN → NodeSepOK X.att hV.toSBD t (lab t.1)

variable {G : Graph} {X : LeafCtx} {z c : Fin X.D.k}

/-- A node of a stored decomposition flagged as internal has degree at least `2`. -/
lemma SBDState.Valid.two_le_degree {H : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid H)
    (x : S.ActiveNode) (hx : S.nIsLeaf.getD x.1 0 = 0) : 2 ≤ S.activeTree.degree x := by
  by_contra hlt
  have := (hV.leaf_flag x).1.mpr (by wr_omega)
  wr_omega

/-- A branching node that is not the top is not the root. -/
lemma LeafCtx.ne_root_of_isBr {b : Fin X.D.k} (hb : X.IsBr b) (hbz : ¬ X.IsZ b) : b.1 ≠ 0 := by
  intro hb0
  have hbr : b = X.root := Fin.ext hb0
  have h1 : (X.leafSet b).card = X.N := by rw [hbr, X.leafSet_root, card_range]
  exact hbz (X.isZ_of_isBr_of_card hb h1)

/-- The leaves of `H(G)` are the numbers below `N`. -/
private lemma LeafCtx.lt_of_mem_edges (hN : X.N = G.n + G.m) {e : ℕ}
    (he : e ∈ (HGraph.ofGraphNat G).edges) : e < X.N := by
  rw [hN]
  exact mem_range.mp he

/-- An edge whose side holds exactly the leaves below a node `b ≠ 0` satisfies the edge
condition, with the edge `b ~ parFin b` of `T`. -/
private lemma edgeSepOK_of_leafSet (hN : X.N = G.n + G.m) {𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)}
    {x y : 𝒯.ι} (hxy : 𝒯.tree.Adj x y) {b : Fin X.D.k} (hb0 : b.1 ≠ 0)
    (hside : 𝒯.edgeSide x y = X.leafSet b) : EdgeSepOK X.att 𝒯 x y := by
  refine Or.inr (Or.inr ⟨b, X.hR.parFin b, X.hR.adj_parFin hb0, fun e he => ?_, fun e he => ?_⟩)
  · rw [hside] at he
    exact (X.mem_leafSet.mp he).2.resolve_left hb0
  · rw [𝒯.edgeSide_symm hxy, hside] at he
    simp only [HGraph.compl, mem_sdiff] at he
    have heN := X.lt_of_mem_edges hN he.1
    exact (mem_treeBranch_or_symm X.hT (X.hR.adj_parFin hb0).symm (X.att e)).resolve_left
      (fun h => he.2 (X.mem_leafSet.mpr ⟨heN, Or.inr h⟩))

/-- The node condition at a node whose sides are the complement of the leaves below a key node
`b` and the leaf sets of the child items of `b`. -/
private lemma nodeSepOK_of_kids (hN : X.N = G.n + G.m) {𝒯 : SuperbranchDecomp (HGraph.ofGraphNat G)}
    {t u : 𝒯.ι} (htu : 𝒯.tree.Adj t u) {b : Fin X.D.k} (hside : 𝒯.edgeSide t u = X.leafSet b)
    (hkid : ∀ s, 𝒯.tree.Adj t s → s ≠ u → ∃ i, X.IsParI i b ∧ 𝒯.edgeSide s t = X.leafSetI i) :
    NodeSepOK X.att 𝒯 t b := by
  classical
  have hout : ∀ e ∈ 𝒯.edgeSide u t, e < X.N ∧ e ∉ X.leafSet b := by
    intro e he
    rw [𝒯.edgeSide_symm htu, hside] at he
    simp only [HGraph.compl, mem_sdiff] at he
    exact ⟨X.lt_of_mem_edges hN he.1, he.2⟩
  intro s₁ s₂ h₁ h₂ hne e₁ he₁ e₂ he₂ p
  by_cases hs₁ : s₁ = u
  · subst hs₁
    have hs₂ : s₂ ≠ s₁ := Ne.symm hne
    obtain ⟨i₂, hi₂, hl₂⟩ := hkid s₂ h₂ hs₂
    rw [hl₂] at he₂
    obtain ⟨he₁N, he₁b⟩ := hout e₁ he₁
    have := X.mem_support_of_parI hi₂ he₂ he₁N (fun h => he₁b (X.leafSetI_subset hi₂ h)) p.reverse
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
  · obtain ⟨i₁, hi₁, hl₁⟩ := hkid s₁ h₁ hs₁
    rw [hl₁] at he₁
    by_cases hs₂ : s₂ = u
    · subst hs₂
      obtain ⟨he₂N, he₂b⟩ := hout e₂ he₂
      exact X.mem_support_of_parI hi₁ he₁ he₂N (fun h => he₂b (X.leafSetI_subset hi₁ h)) p
    · obtain ⟨i₂, hi₂, hl₂⟩ := hkid s₂ h₂ hs₂
      have hd := 𝒯.edgeSide_disjoint_of_ne h₁ h₂ hne
      rw [hl₁, hl₂] at hd
      rw [hl₂] at he₂
      have he₂N := (X.mem_leafSetI hi₂ he₂).1
      exact X.mem_support_of_parI hi₁ he₁ he₂N (fun h => Finset.disjoint_left.mp hd h he₂) p

/-- **One split.** Splitting from the center the arena edges of the child items `B` of a
branching node `b ≠ c` (at place `j` of `ord`) keeps the invariant, with the new arena edge
written at the place of `b` in `arenaOf` and the new node labeled `b`. -/
theorem starTreeInv_split (hC : X.IsCenter z c) (hN : X.N = G.n + G.m) {b : Fin X.D.k}
    (hb : X.IsBr b) (hbc : b ≠ c) {j : ℕ} (hj : X.ord.idxOf b.1 = j) {cN : ℕ} {S S' : SBDState}
    {arenaOf : List ℕ} {lab : ℕ → Fin X.D.k} (hI : StarTreeInv G X z c (j + 1) cN S arenaOf lab)
    {B : List (ℕ ⊕ Fin X.D.k)} (hBmem : ∀ i, i ∈ B ↔ X.IsParI i b) {mapOut : List ℕ}
    (hSp : IsSplitState S S' cN (B.map (fun i => arenaOf.getD (X.enc i) 0)) mapOut) :
    StarTreeInv G X z c j cN S'
      (arenaOf.set (X.enc (.inr b)) (S'.hTorsoE.getD (2 * S.teNext) 0))
      (Function.update lab S.nodeNext b) := by
  classical
  wr_set C := B.map (fun i => arenaOf.getD (X.enc i) 0) with hCdef
  obtain ⟨hV', tCN', tN', π, htC, htN, hπ, hVA', hSO⟩ := isSplitState_valid hI.vA hSp
  have hV : S.Valid (HGraph.ofGraphNat G) := hI.vA.1
  wr_set tN : S.ActiveNode := ⟨cN, hSp.t_lt, hSp.t_act⟩ with htNdef
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree tN hI.cN_int
  have hbz : ¬ X.IsZ b := X.not_isZ_of_ne_center hC hb hbc
  have hb0 : b.1 ≠ 0 := X.ne_root_of_isBr hb hbz
  have hcN_ne : cN ≠ S.nodeNext := by
    have := hV.active_lt cN hSp.t_lt hSp.t_act; wr_omega
  have hlt' : cN < S'.capN := hSp.capN_eq ▸ hSp.t_lt
  have hact' : S'.nActive.getD cN 0 = 1 := by rw [hSp.nActive_other cN hcN_ne]; exact hSp.t_act
  have hnode : (⟨cN, hlt', hact'⟩ : S'.ActiveNode) = tN' := Subtype.ext htN.symm
  subst hnode
  -- The items of `B` hang at the center before the split.
  have hBtop : ∀ i ∈ B, X.IsTop z c (j + 1) i := fun i hi =>
    X.isTop_of_isParI hC hb hbc hj ((hBmem i).mp hi)
  have hBside : ∀ i ∈ B, hV.toSBD.edgeSide (arenaEdgeNbr hV tN ht (arenaOf.getD (X.enc i) 0)) tN =
      X.leafSetI i := fun i hi => (hI.top hV ht i (hBtop i hi)).2
  -- The branches split off are those of the items of `B`.
  have hA : ∀ s ∈ C.toFinset.image (arenaEdgeNbr hV tN ht),
      ∃ i, X.IsParI i b ∧ hV.toSBD.edgeSide s tN = X.leafSetI i := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact ⟨i, (hBmem i).mp hi, hBside i hi⟩
  have hc := hSO.contracted
  have hπtC : π tCN' = tN := hc.map_u
  have hadjN : S'.activeTree.Adj tCN' ⟨cN, hlt', hact'⟩ := hc.adj_uv
  -- The leaves on the side of the new node are the leaves below `b`.
  have hnew_side : hV'.toSBD.edgeSide tCN' ⟨cN, hlt', hact'⟩ = X.leafSet b := by
    rw [SuperbranchDecomp.isSplitOf_edgeSide_new hSO]
    ext e
    rw [X.mem_leafSet_iff_parI (Or.inl hb)]
    constructor
    · intro h
      obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, hi, hsi⟩ := hA s hs
      exact ⟨i, hi, hsi ▸ hes⟩
    · rintro ⟨i, hi, hei⟩
      have hiB := (hBmem i).mpr hi
      refine Finset.mem_biUnion.mpr ⟨arenaEdgeNbr hV tN ht (arenaOf.getD (X.enc i) 0),
        mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hiB, rfl⟩), rfl⟩, ?_⟩
      rw [hBside i hiB]
      exact hei
  -- The other neighbours of the new node carry the leaves of the items of `B`.
  have hkid_side : ∀ s', hV'.toSBD.tree.Adj tCN' s' → s' ≠ ⟨cN, hlt', hact'⟩ →
      ∃ i, X.IsParI i b ∧ hV'.toSBD.edgeSide s' tCN' = X.leafSetI i := by
    intro s' hs' hne
    have hsC := hSO.nbrs_tC s' hs' hne
    have hne' : π s' ≠ π tCN' := by
      rw [hπtC]
      intro h
      have := (hV.toSBD.mem_nbr).mp (hSO.C_sub hsC)
      rw [h] at this
      exact this.ne rfl
    rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSO hs'.symm hne', hπtC]
    exact hA _ hsC
  have hnewE : EdgeSepOK X.att hV'.toSBD tCN' ⟨cN, hlt', hact'⟩ :=
    edgeSepOK_of_leafSet hN hadjN hb0 hnew_side
  have hnewN : NodeSepOK X.att hV'.toSBD tCN' b :=
    nodeSepOK_of_kids hN hadjN hnew_side hkid_side
  refine ⟨hVA', by rw [List.length_set]; exact hI.len, hlt', hact',
    by rw [hSp.nIsLeaf_other cN hcN_ne]; exact hSp.t_int, ?_, ?_, ?_⟩
  · -- The items at the center after the split.
    intro hV'' ht'' i hi
    rcases (X.isTop_split hC hb hbc hj).mp hi with ⟨hi1, hnb⟩ | rfl
    · have hib : i ≠ .inr b := by
        rintro rfl
        have := (hi1.2.2.1 b rfl).2.2
        wr_omega
      have henc : X.enc i ≠ X.enc (.inr b) := fun h =>
        hib (X.enc_injective hi1.1 ⟨hb, hbz⟩ h)
      have hget : (arenaOf.set (X.enc (.inr b)) (S'.hTorsoE.getD (2 * S.teNext) 0)).getD
          (X.enc i) 0 = arenaOf.getD (X.enc i) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm henc)]
      rw [hget]
      have heT : arenaOf.getD (X.enc i) 0 ∈ S.torsoEdgeSet cN := (hI.top hV ht i hi1).1
      have hside : hV.toSBD.edgeSide (arenaEdgeNbr hV tN ht (arenaOf.getD (X.enc i) 0)) tN =
          X.leafSetI i := (hI.top hV ht i hi1).2
      have heC : arenaOf.getD (X.enc i) 0 ∉ C := by
        intro hmem
        obtain ⟨i', hi', heq⟩ := List.mem_map.mp hmem
        have h1 := hBside i' hi'
        rw [heq, hside] at h1
        have hpi' := (hBmem i').mp hi'
        have := X.leafSetI_injective hi1.1 (X.isItem_of_isParI hpi') h1
        rw [this] at hnb
        exact hnb hpi'
      obtain ⟨heT', -, -, -, hside'⟩ :=
        isSplitState_unsplit_edge hI.vA hSp htC htN hπ hSO heT heC
      exact ⟨heT', hside'.trans hside⟩
    · -- The new item `b`.
      have hlen : X.enc (.inr b) < arenaOf.length := by
        rw [hI.len]; exact X.enc_lt ⟨hb, hbz⟩
      have hget : (arenaOf.set (X.enc (.inr b)) (S'.hTorsoE.getD (2 * S.teNext) 0)).getD
          (X.enc (.inr b)) 0 = S'.hTorsoE.getD (2 * S.teNext) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen, Option.getD_some]
      rw [hget]
      have hh : 2 * S.teNext ∈ S'.nodeHalfEdges cN := (hSp.dll_t.2 _).mpr (Or.inl rfl)
      have hvT : S'.hTorsoE.getD (2 * S.teNext) 0 ∈ S'.torsoEdgeSet cN := by
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
        exact ⟨_, hh, rfl⟩
      have he2h : S'.eToH.getD (S'.hTorsoE.getD (2 * S.teNext) 0) 0 = 2 * S.teNext :=
        (hSp.arena_t _ hh).2.1
      have hnbr : arenaEdgeNbr hV'' ⟨cN, hlt', hact'⟩ ht'' (S'.hTorsoE.getD (2 * S.teNext) 0) =
          tCN' := by
        apply Subtype.ext
        rw [arenaEdgeNbr_val hV'' ht'' hvT, he2h, hSp.hNew.2.2.1, hSp.hNew.2.1, htC]
      refine ⟨hvT, ?_⟩
      rw [hnbr]
      exact hnew_side
  · -- The edge condition.
    intro hV'' x y hxy
    by_cases hne : π x = π y
    · rcases hc.map_inj_outside x y hne with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h hxy.ne
      · exact hnewE
      · exact hnewE.symm
    · have hadj : S.activeTree.Adj (π x) (π y) := (hc.adj_iff x y).mpr (Or.inl ⟨hxy, fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (by rw [h1, h2, hc.map_u, hc.map_v])
        · exact hne (by rw [h1, h2, hc.map_u, hc.map_v])⟩)
      exact edgeSepOK_split hSO hxy hne (hI.edges hV _ _ hadj)
  · -- The node condition.
    intro hV'' t' hdeg htne
    by_cases htC' : t' = tCN'
    · subst htC'
      have : Function.update lab S.nodeNext b t'.1 = b := by rw [htC]; simp
      rw [this]
      exact hnewN
    · have htR' : t' ≠ ⟨cN, hlt', hact'⟩ := fun h => htne (by rw [h])
      have hne1 : t'.1 ≠ S.nodeNext := fun h => htC' (Subtype.ext (h.trans htC.symm))
      have hπt : (π t').1 = t'.1 := by rw [hπ, ite_eq_right hne1]
      have hlab : Function.update lab S.nodeNext b t'.1 = lab (π t').1 := by
        rw [hπt, Function.update_of_ne hne1]
      rw [hlab]
      refine nodeSepOK_split hSO htC' htR' (hI.nodes hV (π t') ?_ ?_)
      · exact le_of_le_of_eq hdeg (isContractedOf_deg_eq hc htC' htR').symm
      · rw [hπt]; exact htne

/-- A place of `ord` that holds no node to split keeps the invariant. -/
theorem starTreeInv_skip {b : Fin X.D.k} (hb : ¬ (X.IsBr b ∧ b ≠ c)) {j : ℕ}
    (hj : X.ord.idxOf b.1 = j) {cN : ℕ} {S : SBDState} {arenaOf : List ℕ} {lab : ℕ → Fin X.D.k}
    (hI : StarTreeInv G X z c (j + 1) cN S arenaOf lab) : StarTreeInv G X z c j cN S arenaOf lab :=
  { hI with top := fun hV ht i hi => hI.top hV ht i ((X.isTop_skip hb hj).mp hi) }

/-- **After the last split.** The invariant at place `0` gives `IsDerivedFromTD`: leaves are
labeled by their attachment node, the center by `c`, and every other internal node by `lab`. -/
theorem starTreeInv_final (hC : X.IsCenter z c) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {cN : ℕ} {S : SBDState}
    {arenaOf : List ℕ} {lab : ℕ → Fin X.D.k} (hI : StarTreeInv G X z c 0 cN S arenaOf lab)
    (hV : S.Valid (HGraph.ofGraphNat G)) :
    SuperbranchDecomp.IsDerivedFromTD G X.D hV.toSBD (fun t =>
      if h : hV.toSBD.tree.degree t ≤ 1 then X.att (hV.toSBD.leafVal t h)
      else Function.update lab cN c t.1) := by
  classical
  refine isDerivedFromTD_of_sepOK (𝒯 := hV.toSBD) (fun t : S.ActiveNode => Function.update lab cN c t.1)
    (fun e he => hatt e (X.lt_of_mem_edges hN he)) (hI.edges hV) ?_
  intro t ht
  by_cases htc : t.1 = cN
  · have htN : t = ⟨cN, hI.cN_lt, hI.cN_act⟩ := Subtype.ext htc
    subst htN
    simp only [Function.update_self]
    -- Each side at the center holds the leaves of one final child of `c`.
    have hside : ∀ s, hV.toSBD.tree.Adj ⟨cN, hI.cN_lt, hI.cN_act⟩ s → ∀ e ∈ hV.toSBD.edgeSide s
        ⟨cN, hI.cN_lt, hI.cN_act⟩, ∃ i, X.IsParF z c i c ∧
          hV.toSBD.edgeSide s ⟨cN, hI.cN_lt, hI.cN_act⟩ = X.leafSetI i ∧ e ∈ X.leafSetI i := by
      intro s hs e he
      have heN := X.lt_of_mem_edges hN (hV.toSBD.edgeSide_subset _ _ he)
      obtain ⟨i, hi, hei⟩ := X.exists_isParF_center hC heN
      obtain ⟨hiT, hiS⟩ := hI.top hV ht i ((X.isTop_zero hC).mpr hi)
      have hadj := arenaEdgeNbr_adj hV ht hiT
      have hs_eq : s = arenaEdgeNbr hV ⟨cN, hI.cN_lt, hI.cN_act⟩ ht (arenaOf.getD (X.enc i) 0) := by
        by_contra hne
        have hd := hV.toSBD.edgeSide_disjoint_of_ne hs hadj hne
        rw [hiS] at hd
        exact Finset.disjoint_left.mp hd he hei
      refine ⟨i, hi, ?_, hei⟩
      rw [hs_eq]
      exact hiS
    intro s₁ s₂ h₁ h₂ hne e₁ he₁ e₂ he₂ p
    obtain ⟨i₁, hi₁, hs₁, he₁i⟩ := hside s₁ h₁ e₁ he₁
    obtain ⟨i₂, hi₂, hs₂, he₂i⟩ := hside s₂ h₂ e₂ he₂
    have hii : i₁ ≠ i₂ := by
      rintro rfl
      have hd := hV.toSBD.edgeSide_disjoint_of_ne h₁ h₂ hne
      rw [hs₁, hs₂] at hd
      exact Finset.disjoint_left.mp hd he₁i he₁i
    have he₂N := X.lt_of_mem_edges hN (hV.toSBD.edgeSide_subset _ _ he₂)
    exact X.mem_support_center hC hi₁ he₁i he₂N
      (fun h => Finset.disjoint_left.mp (X.leafSetI_disjoint_center hC hi₁ hi₂ hii) h he₂i) p
  · simp only [Function.update_of_ne htc]
    exact hI.nodes hV t ht htc

/-- **Main Lemma 4.2 at the end of the program.** The invariant at place `0`, with a
`(2k, k)`-unbreakable tree decomposition of adhesion at most `2k`, gives the conclusion of the
lemma. -/
theorem starTreeInv_unbreakable (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    (hD : X.D.IsTreeDecomposition G) (hunbr : X.D.IsUnbreakable G (2 * k) k)
    (hadh : ∀ a b : Fin X.D.k, X.D.tree.Adj a b → (X.D.bag a ∩ X.D.bag b).card ≤ 2 * k)
    (hC : X.IsCenter z c) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {cN : ℕ} {S : SBDState}
    {arenaOf : List ℕ} {lab : ℕ → Fin X.D.k} (hI : StarTreeInv G X z c 0 cN S arenaOf lab) :
    (hI.vA.1.toSBD).IsUnbreakable (2 * k) k ∧ (hI.vA.1.toSBD).adhSize ≤ 2 * k :=
  SuperbranchDecomp.td_to_sbd_unbreakable hG hk hD hunbr hadh
    (starTreeInv_final hC hN hatt hI hI.vA.1)

end MinorDecomp
