module

public import MinorDecomp.Lean.DownSicArena
public import MinorDecomp.Lean.DownWLChainFacts
public import MinorDecomp.Lean.DownWLInvBase
import MinorDecomp.Wram.FastArithHook

/-!
# The torso of the node that stays after the split of Lemma 9.2

In Lemma 9.2 (`lem:algdownwlsemicon`), a node `t` with parent `p` is split by the parts of
size at least two of a partition `𝒞` of the hyperedges of `torso(t)` other than the one of the
edge `tp`. Each part `C` has `bd(C) ⊆ adh(tp)`. Korhonen's claim says that the node `t'` that
stays has `V(t') = adh(tp)`. This file proves the inclusion `V(t') ⊆ adh(tp)` that the program
needs, by node numbers.

* `parArena S y` is the hyperedge of the arena of `y` at its parent edge.
* `bagOf_subset_kids`: each vertex of the torso of `y` is in the adhesion of `y` towards its
  parent or in the adhesion of a child of `y`.
* `bd_sides_subset`: if a part `C` has its boundary in the arena inside the hyperedge of the
  parent edge, the union of the sides along `C` has its boundary in `adh(tp)`.
* `SplitChain.old_kid`: after the splits, an old child of `t` is the node at the other end of a
  hyperedge in no part that was split.
* `SplitChain.bagOf_subset_adh`: after the splits, `V(t') ⊆ adh(tp)`.
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The hyperedge of the arena of `y` at the parent edge of `y`. -/
@[expose] def parArena (S : SBDState) (y : ℕ) : ℕ :=
  S.hTorsoE.getD (if S.hNode.getD (2 * S.nParEdge.getD y 0) 0 = y then 2 * S.nParEdge.getD y 0
    else 2 * S.nParEdge.getD y 0 + 1) 0

lemma parArena_eq (hV : S.Valid G) (yN : S.ActiveNode) {hp : ℕ}
    (hpm : hp ∈ S.nodeHalfEdges yN.1) (hpe : S.hEdge.getD hp 0 = S.nParEdge.getD yN.1 0) :
    S.parArena yN.1 = S.hTorsoE.getD hp 0 := by
  obtain ⟨⟨hte, hhe⟩, hx⟩ := ((hV.node_dll yN.1 yN.2.1 yN.2.2).2.2.1 hp).mp hpm
  have hv := hV.te_valid (S.nParEdge.getD yN.1 0) (hpe ▸ hte)
  rw [hpe] at hhe
  unfold parArena
  rcases hhe with h | h
  · rw [← h, hx, if_pos rfl]
  · have hne : S.hNode.getD (2 * S.nParEdge.getD yN.1 0) 0 ≠ yN.1 := by
      intro h0
      exact hv.2.2.2.2.1 (h0.trans (hx.symm.trans (by rw [h])))
    rw [if_neg hne, ← h]

/-- The facts on `parArena`: it is a hyperedge of the arena of `y`, the other hyperedges are the
ones below the parent, and its other end is the parent. -/
lemma parArena_facts (hV : S.Valid G) (yN : S.ActiveNode) (hyr : yN.1 ≠ S.root)
    (ht : 2 ≤ S.activeTree.degree yN) :
    S.parArena yN.1 ∈ S.torsoEdgeSet yN.1 ∧
      (S.childArena yN.1).toFinset = S.torsoEdgeSet yN.1 \ {S.parArena yN.1} ∧
      (arenaEdgeNbr hV yN ht (S.parArena yN.1)).1 = S.parNode yN.1 := by
  obtain ⟨hp, hpm, hpe, -, hcA, hpT, hpn, -⟩ := hV.childArena_facts yN hyr ht
  rw [parArena_eq hV yN hpm hpe]
  exact ⟨hpT, hcA, hpn⟩

/-- The adhesion of a child lies in the torso of its parent. -/
lemma bd_downSide_subset_bagOf (hV : S.Valid G) {y c : ℕ} (hc : S.IsChild y c) :
    G.bd (downSide G S c) ⊆ bagOf G S y := by
  obtain ⟨hcc, hca, hcr, hpc⟩ := hc
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨c, hcc, hca⟩ hcr
  have hpy : p.1 = y := hp.trans hpc
  rw [downSide_def, ← hp, sideOf_eq hV ⟨c, hcc, hca⟩ p, ← hpy, bagOf_eq hV p]
  intro a ha
  exact hV.toSBD.mem_torso_verts.mpr ⟨⟨c, hcc, hca⟩, hadj.symm, ha⟩

/-- **The torso of a node in its adhesions.** Each vertex of the torso of an internal node `y`
other than the root lies in the adhesion of `y` towards its parent, or in the adhesion of a child
of `y` towards `y`. -/
theorem bagOf_subset_kids (hV : S.Valid G) (yN : S.ActiveNode) (hyr : yN.1 ≠ S.root)
    (ht : 2 ≤ S.activeTree.degree yN) {a : ℕ} (ha : a ∈ bagOf G S yN.1) :
    a ∈ G.bd (downSide G S yN.1) ∨ ∃ c, S.IsChild yN.1 c ∧ a ∈ G.bd (downSide G S c) := by
  classical
  rw [bagOf_eq hV yN] at ha
  obtain ⟨s, hs, has⟩ := hV.toSBD.mem_torso_verts.mp ha
  obtain ⟨hpT, hcA, hpn⟩ := parArena_facts hV yN hyr ht
  have hall := arenaEdgeNbr_image_all hV ht (tN := yN)
  have hsN : (s : S.ActiveNode) ∈ S.activeTree.neighborFinset yN :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hs
  rw [← hall] at hsN
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hsN
  by_cases hep : e = S.parArena yN.1
  · left
    obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec yN hyr
    have hfp : arenaEdgeNbr hV yN ht e = p := Subtype.ext (by rw [hep, hpn, hp])
    rw [hfp, hV.toSBD.adh_symm hadj] at has
    rw [downSide_def, ← hp, sideOf_eq hV yN p]
    exact has
  · right
    have heA : e ∈ S.childArena yN.1 := by
      rw [← List.mem_toFinset, hcA]
      exact Finset.mem_sdiff.mpr ⟨he, by simpa using hep⟩
    have hch := hV.nbrOf_child yN ht heA
    refine ⟨S.nbrOf e, hch, ?_⟩
    have h1 : S.nbrOf e = (arenaEdgeNbr hV yN ht e).1 := (arenaEdgeNbr_val hV ht he).symm
    have h2 : sideOf G S (S.nbrOf e) yN.1 = hV.toSBD.edgeSide (arenaEdgeNbr hV yN ht e) yN := by
      rw [h1]; exact sideOf_eq hV _ _
    rw [downSide_def, hch.2.2.2, h2]
    exact has

/-- **The boundary of a part.** Let `C` be hyperedges of the arena of `y` below the parent, with
their boundary in the arena inside the hyperedge of the parent edge. Then the union of the sides
of the children of `y` along `C` has its boundary in the adhesion of `y` towards its parent. -/
theorem bd_sides_subset (hVA : S.ValidAdh G) (yN : S.ActiveNode) (hyr : yN.1 ≠ S.root)
    (ht : 2 ≤ S.activeTree.degree yN) {C : Finset ℕ} (hC : C ⊆ (S.childArena yN.1).toFinset)
    (hbd : S.hg.toHGraph.bd C ⊆ S.hg.toHGraph.inc (S.parArena yN.1)) :
    G.bd (C.biUnion fun e => downSide G S (S.nbrOf e)) ⊆ G.bd (downSide G S yN.1) := by
  classical
  have hV := hVA.1
  obtain ⟨hpT, hcA, hpn⟩ := parArena_facts hV yN hyr ht
  have hCT : C ⊆ S.torsoEdgeSet yN.1 := by
    intro e he
    have := hC he
    rw [hcA] at this
    exact (Finset.mem_sdiff.mp this).1
  have hsides : (C.biUnion fun e => downSide G S (S.nbrOf e)) =
      hV.toSBD.expandTorso yN (C.image (arenaEdgeNbr hV yN ht)) := by
    have h1 : (C.biUnion fun e => downSide G S (S.nbrOf e)) =
        C.biUnion fun e => sideOf G S (S.nbrOf e) yN.1 := by
      refine Finset.biUnion_congr rfl fun e he => ?_
      rw [downSide_def, (hV.nbrOf_child yN ht (List.mem_toFinset.mp (hC he))).2.2.2]
    rw [h1, ← biUnion_image_sides hV yN ht hCT]
    unfold SuperbranchDecomp.expandTorso
    congr 1
    refine (Finset.inter_eq_left.mpr ?_).symm
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (arenaEdgeNbr_adj hV ht (hCT he))
  obtain ⟨hsubT, -, himg, -, -⟩ := arena_bd_image_eq_torso_bd hVA ht hCT
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec yN hyr
  have hfp : arenaEdgeNbr hV yN ht (S.parArena yN.1) = p := Subtype.ext (by rw [hpn, hp])
  have hep := arena_inc_image_eq_adh hVA ht hpT
  rw [hfp, hV.toSBD.adh_symm hadj] at hep
  calc G.bd (C.biUnion fun e => downSide G S (S.nbrOf e))
      = G.bd (hV.toSBD.expandTorso yN (C.image (arenaEdgeNbr hV yN ht))) := congrArg G.bd hsides
    _ = (hV.toSBD.torso yN).bd (C.image (arenaEdgeNbr hV yN ht)) :=
        (hV.toSBD.bd_torso ht hsubT).symm
    _ = (S.hg.toHGraph.bd C).image (fun lv => S.vGlob.getD lv 0) := himg.symm
    _ ⊆ (S.hg.toHGraph.inc (S.parArena yN.1)).image (fun lv => S.vGlob.getD lv 0) :=
        Finset.image_subset_image hbd
    _ = hV.toSBD.adh yN p := hep
    _ = G.bd (downSide G S yN.1) := by rw [downSide_def, ← hp, sideOf_eq hV yN p]; rfl

end SBDState

open SBDState

variable {G : HGraph ℕ ℕ}

/-- **The old children after the splits.** Along splits of the internal node `t` by disjoint
parts `Cs` of hyperedges of the arena of `t` below the parent, an old node that is a child of
`t` at the end is the node at the other end of a hyperedge of the arena of `t` below the parent
that is in no part. -/
theorem SplitChain.old_kid {Sa Sb : SBDState} {t : ℕ} {Cs : List (List ℕ)}
    (hc : SplitChain G Sa t Cs Sb) (hVA : Sa.ValidAdh G)
    (hsub : ∀ C ∈ Cs, ∀ e ∈ C, e ∈ Sa.childArena t) (hnd : Cs.flatten.Nodup)
    (htc : t < Sa.capN) (hta : Sa.nActive.getD t 0 = 1) (htl : Sa.nIsLeaf.getD t 0 = 0)
    {c : ℕ} (hcc : c < Sa.capN) (hca : Sa.nActive.getD c 0 = 1) (hcr : c ≠ Sa.root)
    (hpar : Sb.parNode c = t) :
    ∃ e ∈ Sa.childArena t, Sa.nbrOf e = c ∧ e ∉ Cs.flatten := by
  induction hc with
  | nil S t =>
    have hV := hVA.1
    let tN : S.ActiveNode := ⟨t, htc, hta⟩
    have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN htl
    obtain ⟨h, hh, hk, hpe⟩ := hV.half_to_child (⟨hcc, hca, hcr, hpar⟩ : S.IsChild t c)
    have heH := (hV.arena_edge_of_half tN ht h hh).2.1
    refine ⟨S.hTorsoE.getD h 0, ?_, ?_, by simp⟩
    · unfold childArena dwSel
      exact List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simpa using hpe⟩, rfl⟩
    · unfold nbrOf
      rw [heH]
      exact hk
  | @cons S S₁ S' t C Cs mapOut hSp hVA₁ rest ih =>
    have hV := hVA.1
    have hV₁ := hVA₁.1
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hCa : ∀ e ∈ C, e ∈ S.childArena t := hsub C (List.mem_cons_self ..)
    have hnotC : ∀ C' ∈ Cs, ∀ e ∈ C', e ∉ C := by
      intro C' hC' e he heC
      exact hnd.2.2 e heC e (List.mem_flatten.mpr ⟨C', hC', he⟩) rfl
    have hsub₁ : ∀ C' ∈ Cs, ∀ e ∈ C', e ∈ S₁.childArena t := fun C' hC' e he =>
      hSp.childArena_keep hV hCa (hsub C' (List.mem_cons_of_mem _ hC') e he) (hnotC C' hC' e he)
    let tN : S.ActiveNode := ⟨t, htc, hta⟩
    have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN htl
    have hcN : c ≠ S.nodeNext := (hV.active_lt c hcc hca).ne
    have htN : t ≠ S.nodeNext := (hV.active_lt t htc hta).ne
    have htc₁ : t < S₁.capN := by rw [hSp.capN_eq]; exact htc
    have hta₁ : S₁.nActive.getD t 0 = 1 := (hSp.nActive_other t htN).trans hta
    have htl₁ : S₁.nIsLeaf.getD t 0 = 0 := (hSp.nIsLeaf_other t htN).trans htl
    obtain ⟨e, he₁, hnb₁, heCs⟩ := ih hVA₁ hsub₁ hnd.2.1 htc₁ hta₁ htl₁
      (by rw [hSp.capN_eq]; exact hcc) ((hSp.nActive_other c hcN).trans hca)
      (by rw [hSp.root_eq]; exact hcr) hpar
    let tN₁ : S₁.ActiveNode := ⟨t, htc₁, hta₁⟩
    have ht₁ : 2 ≤ S₁.activeTree.degree tN₁ := hV₁.two_le_degree' tN₁ htl₁
    obtain ⟨h, hh₁, hpe₁, hhe₁, heh₁⟩ := hV₁.mem_childArena tN₁ ht₁ he₁
    rcases (hSp.dll_t.2 h).mp hh₁ with hnew | ⟨hh, hhC⟩
    · exfalso
      obtain ⟨-, h1, h2, -⟩ := hSp.hNew
      apply hcN
      rw [← hnb₁]
      unfold nbrOf
      rw [heh₁, hnew, h2, h1]
    · have hlt := hV.half_lt htc hta hh
      have hT : S₁.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 := hSp.arena_t_old_preserved h hh hhC
      have hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0 := by
        intro e he
        obtain ⟨h', -, hpe', -, he'⟩ := hV.mem_childArena tN ht (hCa e he)
        rw [he']; exact hpe'
      have hE : S₁.hEdge.getD h 0 = S.hEdge.getD h 0 := hSp.hEdge_old h hlt
      have hP : S₁.nParEdge.getD t 0 = S.nParEdge.getD t 0 := hSp.nParEdge_eq hV hCp tN
      have heS : e = S.hTorsoE.getD h 0 := hhe₁.symm.trans hT
      have heH := (hV.arena_edge_of_half tN ht h hh).2.1
      refine ⟨e, ?_, ?_, ?_⟩
      · rw [heS]
        unfold childArena dwSel
        refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, ?_⟩, rfl⟩
        rw [← hE, ← hP]
        simpa using hpe₁
      · -- The node at the other end of `h` did not move.
        obtain ⟨⟨hte, hhe⟩, hht⟩ := ((hV.node_dll t htc hta).2.2.1 h).mp hh
        have hv := hV.te_valid _ hte
        have hO : S₁.hOpp.getD h 0 = S.hOpp.getD h 0 := hSp.hOpp_old h hlt
        have hmem : S.hOpp.getD h 0 ∈ [2 * S.hEdge.getD h 0, 2 * S.hEdge.getD h 0 + 1] ∧
            S.hNode.getD (S.hOpp.getD h 0) 0 ≠ t := by
          rcases hhe with e0 | e0
          · have hO' : S.hOpp.getD h 0 = 2 * S.hEdge.getD h 0 + 1 :=
              (congrArg (fun x => S.hOpp.getD x 0) e0).trans hv.2.2.2.2.2.1
            have hN0 : S.hNode.getD (2 * S.hEdge.getD h 0) 0 = t :=
              (congrArg (fun x => S.hNode.getD x 0) e0).symm.trans hht
            refine ⟨by rw [hO']; simp, fun h0 => ?_⟩
            rw [hO'] at h0
            exact hv.2.2.2.2.1 (hN0.trans h0.symm)
          · have hO' : S.hOpp.getD h 0 = 2 * S.hEdge.getD h 0 :=
              (congrArg (fun x => S.hOpp.getD x 0) e0).trans hv.2.2.2.2.2.2.1
            have hN1 : S.hNode.getD (2 * S.hEdge.getD h 0 + 1) 0 = t :=
              (congrArg (fun x => S.hNode.getD x 0) e0).symm.trans hht
            refine ⟨by rw [hO']; simp, fun h0 => ?_⟩
            rw [hO'] at h0
            exact hv.2.2.2.2.1 (h0.trans hN1.symm)
        have hN := hSp.hNode_old _ hte _ hmem.1
        rw [if_neg (fun h0 => hmem.2 h0.1)] at hN
        rw [← hnb₁]
        unfold nbrOf
        rw [heh₁, heS, heH, hO, hN]
      · rw [List.flatten_cons, List.mem_append, not_or]
        exact ⟨by rw [heS]; exact hhC, heCs⟩

namespace SBDState

variable {S : SBDState}

/-- **The torso of `t` after the splits of Lemma 9.2.** Let the parts `D` list the hyperedges
of the arena of `y` below the parent, and let the union of the sides along each part have its
boundary in the adhesion of `y` towards its parent. After the splits of `y` by the parts of size
at least two, the torso of `y` lies in this adhesion. -/
theorem SplitChain.bagOf_subset_adh (hVA : S.ValidAdh G) (yN : S.ActiveNode)
    (hyr : yN.1 ≠ S.root) (hyl : S.nIsLeaf.getD yN.1 0 = 0) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena yN.1)) (hne : ∀ C ∈ D, C ≠ [])
    (hbd : ∀ C ∈ D, G.bd (C.toFinset.biUnion fun e => downSide G S (S.nbrOf e)) ⊆
      G.bd (downSide G S yN.1))
    {S2 : SBDState} (hch : SplitChain G S yN.1 (D.filter fun C => 2 ≤ C.length) S2) :
    bagOf G S2 yN.1 ⊆ G.bd (downSide G S2 yN.1) := by
  have hV := hVA.1
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hyl
  obtain ⟨-, -, -, hndA, -, -, -, -⟩ := hV.childArena_facts yN hyr ht
  have hsub : ∀ C ∈ D.filter (fun C => 2 ≤ C.length), ∀ e ∈ C, e ∈ S.childArena yN.1 :=
    fun C hC e he => hperm.subset (List.mem_flatten.mpr ⟨C, (List.mem_filter.mp hC).1, he⟩)
  have hnd : (D.filter fun C => 2 ≤ C.length).flatten.Nodup :=
    (List.filter_sublist).flatten.nodup (hperm.nodup_iff.mpr hndA)
  have so := hch.facts hVA hsub hnd
  have hV2 := so.validAdh.1
  have hya2 := (so.keep yN.1 yN.2.2).1
  have hyl2 : S2.nIsLeaf.getD yN.1 0 = 0 := (so.keep yN.1 yN.2.2).2.trans hyl
  have hyc2 : yN.1 < S2.capN := by rw [so.capN_eq]; exact yN.2.1
  let yN2 : S2.ActiveNode := ⟨yN.1, hyc2, hya2⟩
  have hyr2 : yN.1 ≠ S2.root := by rw [so.root_eq]; exact hyr
  have ht2 := hV2.two_le_degree' yN2 hyl2
  have hside_y : downSide G S2 yN.1 = downSide G S yN.1 :=
    (so.keep_side yN.1 yN.2.1 yN.2.2 hyr).1
  intro a ha
  rcases bagOf_subset_kids hV2 yN2 hyr2 ht2 ha with h | ⟨c, hc, hac⟩
  · exact h
  · rw [hside_y]
    obtain ⟨hcc, hca, hcr, hpc⟩ := hc
    rcases so.act_back c hca with hcaS | ⟨i, hi, rfl⟩
    · have hcS : c < S.capN := by rw [← so.capN_eq]; exact hcc
      have hcr' : c ≠ S.root := by rw [← so.root_eq]; exact hcr
      obtain ⟨e, heA, hnb, heCs⟩ :=
        hch.old_kid hVA hsub hnd yN.2.1 yN.2.2 hyl hcS hcaS hcr' hpc
      obtain ⟨C, hCD, heC⟩ := List.mem_flatten.mp (hperm.symm.subset heA)
      have hnot : ¬ 2 ≤ C.length := fun h2 =>
        heCs (List.mem_flatten.mpr ⟨C, List.mem_filter.mpr ⟨hCD, by simpa using h2⟩, heC⟩)
      have hpos := List.length_pos_of_ne_nil (hne C hCD)
      obtain ⟨a', ha'⟩ := List.length_eq_one_iff.mp (by wr_omega : C.length = 1)
      rw [ha', List.mem_singleton] at heC
      have key : G.bd (downSide G S (S.nbrOf e)) ⊆ G.bd (downSide G S yN.1) := by
        have := hbd C hCD
        rw [ha', ← heC] at this
        simpa using this
      rw [(so.keep_side c hcS hcaS hcr').1, ← hnb] at hac
      exact key hac
    · obtain ⟨-, -, hd⟩ := so.new_side i hi
      rw [hd] at hac
      have hCi : (D.filter fun C => 2 ≤ C.length).getD i [] ∈
          D.filter (fun C => 2 ≤ C.length) := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact hbd _ (List.mem_filter.mp hCi).1 hac

end SBDState

end MinorDecomp
