module

public import MinorDecomp.Lean.UpWLPartsOk
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2.2 of Main Lemma 4.4 with the last part left in place

The paper splits `p` by the partition `{C₁, …, C_{h+1}, {e_t}}` with Lemma 8.4, which lists only
`C₁, …, C_h` and `e_t`: the big last part `C_{h+1}` stays at `p`, so its size does not enter the
time. When `|C_{h+1}| ≥ 2`, Lemma 8.4 first splits `p` by `U = C₁ ∪ … ∪ C_h ∪ {e_t}`. The new
node `n` gets `U` and becomes the center: then Lemma 8.3 splits `n` by the parts `C_i` with at
least two hyperedges, under their new numbers in `torso(n)` (`SplitPartPost.steps`). When
`|C_{h+1}| = 1`, Lemma 8.4 is Lemma 8.3 on `p`, which is `UpInvAt.case22`.

This file proves the first case (`UpInvAt.case22Imp`):

* the split of `p` by `U` keeps the invariant with `n` added to `P`, except invariant 5 at `n`:
  its separation is `(C_{h+1} ▷ 𝒯, C̄_{h+1} ▷ 𝒯)` seen from the other side, and invariant 5 at
  `p` holds since the side of `n` toward `p` is the well-linked `C̄_{h+1} ▷ 𝒯`;
* a hyperedge of `U` keeps its node at the other end and its side, under its new number in
  `torso(n)` (`IsSplitState.mapOut_nbr`), so the parts keep their sides;
* the splits of `n` keep `PartsInv` with center `n` (`UpWLParts.lean`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {k s : ℕ}

/-- The side of a part lies in `E(G)`. -/
lemma partSide_subset (hV : S.Valid G) (pN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree pN)
    {C : List ℕ} (hC : C.toFinset ⊆ S.torsoEdgeSet pN.1) : partSide G S pN.1 C ⊆ G.edges := by
  rw [← expandTorso_image_eq hV pN ht hC]
  exact hV.toSBD.expandTorso_subset _ _

/-- **A moved hyperedge keeps its node and side.** After the split of `t` by `C`, the hyperedge
`C[j]` has the new number `mapOut[j]` in `torso(n)`, with the same node at its other end, whose
side toward `n` is its old side toward `t`. -/
theorem _root_.MinorDecomp.IsSplitState.mapOut_nbr {C mapOut : List ℕ} (hVA : S.ValidAdh G)
    {t : ℕ} (hSp : IsSplitState S S' t C mapOut) (hVA' : S'.ValidAdh G) {j : ℕ}
    (hj : j < C.length) :
    mapOut.getD j 0 ∈ S'.torsoEdgeSet S.nodeNext ∧
      S'.nbrOf (mapOut.getD j 0) = S.nbrOf (C.getD j 0) ∧
      sideOf G S' (S'.nbrOf (mapOut.getD j 0)) S.nodeNext =
        sideOf G S (S.nbrOf (C.getD j 0)) t := by
  classical
  have he0C : C.getD j 0 ∈ C := by rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
  have he0_mem : C.getD j 0 ∈ S.torsoEdgeSet t := hSp.C_sub _ he0C
  obtain ⟨h1, h2⟩ := hSp.mapOut_spec j hj
  let t0 : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht0_deg : 2 ≤ S.activeTree.degree t0 := (hVA.1.two_le_degree_iff t0).mpr hSp.t_int
  wr_set h := S.eToH.getD (C.getD j 0) 0 with hh_def
  have hha : h ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD h 0 = C.getD j 0 := by
    have he := he0_mem
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h', hh', hEq⟩ := he
    have hh'_eq := (hVA.1.arena_edge_of_half t0 ht0_deg h' hh').2.1
    rw [hh_def, ← hEq, hh'_eq]; exact ⟨hh', rfl⟩
  have hh_lt : h < 2 * S.teNext := ((hVA.1.node_dll t hSp.t_lt hSp.t_act).1.bounds h hha.1).2
  have hte_act := ((hVA.1.node_dll t hSp.t_lt hSp.t_act).2.2.1 h).mp hha.1
  wr_set te := S.hEdge.getD h 0
  have hh1 : h ∈ S'.nodeHalfEdges S.nodeNext :=
    (hSp.dll_tC.2 h).mpr (Or.inr ⟨hha.1, by rwa [hha.2]⟩)
  have he1_e2h : S'.eToH.getD (mapOut.getD j 0) 0 = h := by
    have := (hSp.arena_tC h hh1).2.1; rw [← h1] at this; exact this
  have hopp_ne_t : S.hNode.getD (S.hOpp.getD h 0) 0 ≠ t := by
    have hv := hVA.1.te_valid te hte_act.1.1
    rcases hte_act.1.2 with heq | heq
    · rw [heq, hv.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 ((heq ▸ hte_act.2).trans hEq.symm)
    · rw [heq, hv.2.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 (hEq.trans (heq ▸ hte_act.2).symm)
  have hopp_mem : S.hOpp.getD h 0 ∈ [2 * te, 2 * te + 1] := by
    have hv := hVA.1.te_valid te hte_act.1.1
    rcases hte_act.1.2 with heq | heq
    · rw [heq, hv.2.2.2.2.2.1]; simp
    · rw [heq, hv.2.2.2.2.2.2.1]; simp
  have hnbr : S'.nbrOf (mapOut.getD j 0) = S.nbrOf (C.getD j 0) := by
    unfold nbrOf
    rw [he1_e2h, hSp.hOpp_old h hh_lt, hSp.hNode_old te hte_act.1.1 _ hopp_mem,
      ite_eq_right (fun h0 => hopp_ne_t h0.1)]
  refine ⟨h2, hnbr, ?_⟩
  -- The side, through the map of the split.
  obtain ⟨hV2, nN', cN', π, hnN', hcN', hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hSO' : SuperbranchDecomp.IsSplitOf hVA'.1.toSBD hVA.1.toSBD t0
      ((C.toFinset).image (arenaEdgeNbr hVA.1 t0 ht0_deg)) nN' cN' π := hSO
  have hcon := hSO'.contracted
  have hn2 : 2 ≤ S'.activeTree.degree nN' := hcon.deg_u
  have h2' : mapOut.getD j 0 ∈ S'.torsoEdgeSet nN'.1 := by rw [hnN']; exact h2
  wr_set v' := arenaEdgeNbr hVA'.1 nN' hn2 (mapOut.getD j 0)
  wr_set v := arenaEdgeNbr hVA.1 t0 ht0_deg (C.getD j 0)
  have hv'v : v'.1 = v.1 := by
    rw [arenaEdgeNbr_val hVA'.1 hn2 h2', arenaEdgeNbr_val hVA.1 ht0_deg he0_mem]; exact hnbr
  have hadj : S'.activeTree.Adj v' nN' := (arenaEdgeNbr_adj hVA'.1 hn2 h2').symm
  have hvn : v'.1 ≠ S.nodeNext := by rw [hv'v]; exact (hVA.1.active_lt v.1 v.2.1 v.2.2).ne
  have hπv : π v' = v := Subtype.ext (by rw [hπ v', ite_eq_right hvn, hv'v])
  have hπn : π nN' = t0 := Subtype.ext (by rw [hπ nN', ite_eq_left hnN'])
  have hne : π v' ≠ π nN' := by
    rw [hπv, hπn]; exact (arenaEdgeNbr_adj hVA.1 ht0_deg he0_mem).ne.symm
  have hs := SuperbranchDecomp.isSplitOf_edgeSide_eq hSO' hadj hne
  rw [hπv, hπn] at hs
  calc sideOf G S' (S'.nbrOf (mapOut.getD j 0)) S.nodeNext = sideOf G S' v'.1 nN'.1 :=
        congrArg₂ _ (arenaEdgeNbr_val hVA'.1 hn2 h2').symm hnN'.symm
    _ = hVA'.1.toSBD.edgeSide v' nN' := sideOf_eq hVA'.1 v' nN'
    _ = hVA.1.toSBD.edgeSide v t0 := hs
    _ = sideOf G S v.1 t0.1 := (sideOf_eq hVA.1 v t0).symm
    _ = sideOf G S (S.nbrOf (C.getD j 0)) t :=
        congrArg₂ _ (arenaEdgeNbr_val hVA.1 ht0_deg he0_mem) rfl

/-- **The neighbors of the new node after a split of `t` by `C`.** A neighbor of `n` is `t`, whose
side toward `n` is the complement of `C ▷ 𝒯`, or an old neighbor of `t` in `C`, with the same
number and the same side. -/
theorem _root_.MinorDecomp.IsSplitState.new_nbr_cases {C mapOut : List ℕ} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    (hSp : IsSplitState S S' tN.1 C mapOut) (hVA' : S'.ValidAdh G) (nN' : S'.ActiveNode)
    (hnN' : nN'.1 = S.nodeNext) (v' : S'.ActiveNode) (hv : S'.activeTree.Adj v' nN') :
    (v'.1 = tN.1 ∧ hVA'.1.toSBD.edgeSide v' nN' = G.compl (partSide G S tN.1 C)) ∨
    ∃ v : S.ActiveNode, v.1 = v'.1 ∧ v ∈ C.toFinset.image (arenaEdgeNbr hVA.1 tN ht) ∧
      hVA'.1.toSBD.edgeSide v' nN' = hVA.1.toSBD.edgeSide v tN := by
  classical
  obtain ⟨hV2, nN2, cN', π, hnN2, hcN', hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hSO' : SuperbranchDecomp.IsSplitOf hVA'.1.toSBD hVA.1.toSBD tN
      (C.toFinset.image (arenaEdgeNbr hVA.1 tN ht)) nN2 cN' π := hSO
  have hcon := hSO'.contracted
  have hgr := hcon.toGraph
  have hnn : nN' = nN2 := Subtype.ext (hnN'.trans hnN2.symm)
  subst hnn
  have hCsub : C.toFinset ⊆ S.torsoEdgeSet tN.1 := fun e he => hSp.C_sub e (List.mem_toFinset.mp he)
  by_cases hvc : v' = cN'
  · left
    subst hvc
    refine ⟨hcN', ?_⟩
    rw [hVA'.1.toSBD.edgeSide_symm hcon.adj_uv, SuperbranchDecomp.isSplitOf_edgeSide_new hSO']
    congr 1
    rw [← expandTorso_image_eq hVA.1 tN ht hCsub]
    unfold SuperbranchDecomp.expandTorso
    exact congrArg (fun A => Finset.biUnion A fun s => hVA.1.toSBD.edgeSide s tN)
      (Finset.inter_eq_left.mpr (image_arenaEdgeNbr_subset hVA.1 tN ht hCsub)).symm
  · right
    have hcn : tN.1 ≠ S.nodeNext := (hVA.1.active_lt tN.1 tN.2.1 tN.2.2).ne
    have hπn : π nN' = tN := Subtype.ext (by rw [hπ nN', ite_eq_left hnN'])
    have hne : π v' ≠ π nN' := by
      intro h
      rcases hcon.map_inj_outside v' nN' h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hv.ne h
      · exact hv.ne h
      · exact hvc h
    have hvn' : v'.1 ≠ S.nodeNext := by
      intro h
      exact hv.ne (Subtype.ext (h.trans hnN'.symm))
    have hπv : (π v').1 = v'.1 := by rw [hπ v', ite_eq_right hvn']
    refine ⟨π v', hπv, hSO'.nbrs_tC v' hv.symm hvc, ?_⟩
    rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSO' hv hne, hπn]

variable {P : Finset ℕ} {hVA : S.ValidAdh G}

/-- **Case 2.2 keeps the invariant, with the last part left in place**.
Let `t ∉ P` be a child of `p ∈ P`, `e_t` the arena hyperedge of `torso(p)` toward `t`, and
`Es ++ [Lst]` the parts of Lemma 10.1. Split `p` by a list `U` of the hyperedges of `Es` and
`e_t` (the new node `n` gets `U`), and then split `n` by the parts of `Es` with at least two
hyperedges, under their new numbers `τ`. Then the invariant holds with `n` and the later new
nodes added to `P`. -/
theorem UpInvAt.case22Imp (hI : UpInvAt G k s S P hVA) {pN tN : S.ActiveNode}
    (hp : pN.1 ∈ P) (ht : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hVA.1 pN ht e_t = tN)
    (htpar : S.parNode tN.1 = pN.1) (htP : tN.1 ∉ P) {Es : List (List ℕ)} {Lst : List ℕ}
    (hQ : KpParts S k pN.1 e_t (Es ++ [Lst])) {U : List ℕ}
    (hUmem : ∀ e, e ∈ U ↔ e ∈ Es.flatten ∨ e = e_t) {S1 : SBDState} {mapOut : List ℕ}
    (hSp : IsSplitState S S1 pN.1 (U) mapOut) (hVA1 : S1.ValidAdh G)
    {τ : ℕ → ℕ}
    (hτ : ∀ e ∈ U, τ e ∈ S1.torsoEdgeSet S.nodeNext ∧
      S1.nbrOf (τ e) = S.nbrOf e ∧
      sideOf G S1 (S1.nbrOf (τ e)) S.nodeNext = sideOf G S (S.nbrOf e) pN.1)
    (hτinj : ∀ e₁ ∈ U, ∀ e₂ ∈ U, τ e₁ = τ e₂ → e₁ = e₂)
    (hc : SplitChain G S1 S.nodeNext ((Es.filter fun C => 2 ≤ C.length).map (List.map τ)) S')
    (hVA' : S'.ValidAdh G) :
    UpInvAt G k s S' (Insert.insert S.nodeNext P ∪ Finset.Ico S1.nodeNext S'.nodeNext) hVA' := by
  classical
  obtain ⟨Kb, hok⟩ := hI.partOk_of_kp hp ht he_t htN htpar htP hQ
  have hLst : Lst ∈ Es ++ [Lst] := List.mem_append_right _ (List.mem_singleton_self _)
  have hEsQ : ∀ E ∈ Es, E ∈ Es ++ [Lst] := fun E hE => List.mem_append_left _ hE
  have hsubQ : ∀ C ∈ Es ++ [Lst], C.toFinset ⊆ S.torsoEdgeSet pN.1 := fun C hC e he =>
    (hQ.sub hC (List.mem_toFinset.mp he)).1
  have hEU : ∀ E ∈ Es, ∀ e ∈ E, e ∈ U := fun E hE e he =>
    (hUmem e).mpr (Or.inl (List.mem_flatten.mpr ⟨E, hE, he⟩))
  have hUsub : (U).toFinset ⊆ S.torsoEdgeSet pN.1 := by
    intro e he
    rcases (hUmem e).mp (List.mem_toFinset.mp he) with h | h
    · obtain ⟨E, hE, heE⟩ := List.mem_flatten.mp h
      exact hsubQ E (hEsQ E hE) (List.mem_toFinset.mpr heE)
    · rw [h]; exact he_t
  -- `U` and `Lst` split the hyperedges of `torso(p)`.
  have hsplitE : ∀ e ∈ S.torsoEdgeSet pN.1, (e ∈ U ↔ e ∉ Lst) := by
    intro e he
    have hnd := hQ.nodup
    rw [List.flatten_append, List.flatten_singleton] at hnd
    constructor
    · intro heU hL
      rcases (hUmem e).mp heU with h | h
      · exact List.disjoint_of_nodup_append hnd h hL
      · rw [h] at hL
        exact (hQ.sub hLst hL).2 rfl
    · intro hL
      by_cases het : e = e_t
      · exact (hUmem e).mpr (Or.inr het)
      · have : e ∈ (Es ++ [Lst]).flatten.toFinset := by
          rw [hQ.cover]; exact Finset.mem_sdiff.mpr ⟨he, by simpa using het⟩
        rw [List.flatten_append, List.flatten_singleton, List.mem_toFinset,
          List.mem_append] at this
        rcases this with h | h
        · exact (hUmem e).mpr (Or.inl h)
        · exact absurd h hL
  -- The side of `U` is the complement of the side of `Lst`.
  have hinj := arenaEdgeNbr_injOn hVA.1 ht
  have hcomplImg : (hVA.1.toSBD.torso pN).compl
      (Lst.toFinset.image (arenaEdgeNbr hVA.1 pN ht)) =
      (U).toFinset.image (arenaEdgeNbr hVA.1 pN ht) := by
    ext v
    rw [HGraph.mem_compl]
    constructor
    · rintro ⟨hvN, hvL⟩
      have hvN' : v ∈ S.activeTree.neighborFinset pN := hvN
      rw [← arenaEdgeNbr_image_all hVA.1 ht] at hvN'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvN'
      exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr ((hsplitE e he).mpr fun hL =>
        hvL (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hL))), rfl⟩
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      have heT := hUsub he
      refine ⟨(S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hVA.1 ht heT),
        fun hL => ?_⟩
      obtain ⟨e', he', hfe⟩ := Finset.mem_image.mp hL
      have := hinj (hsubQ Lst hLst he') heT hfe
      subst this
      exact (hsplitE e' heT).mp (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')
  have hsideU : partSide G S pN.1 (U) = G.compl (partSide G S pN.1 Lst) :=
    calc partSide G S pN.1 (U)
        = hVA.1.toSBD.expandTorso pN
            ((U).toFinset.image (arenaEdgeNbr hVA.1 pN ht)) :=
          (expandTorso_image_eq hVA.1 pN ht hUsub).symm
      _ = hVA.1.toSBD.expandTorso pN ((hVA.1.toSBD.torso pN).compl
            (Lst.toFinset.image (arenaEdgeNbr hVA.1 pN ht))) := congrArg _ hcomplImg.symm
      _ = G.compl (hVA.1.toSBD.expandTorso pN (Lst.toFinset.image (arenaEdgeNbr hVA.1 pN ht))) :=
          hVA.1.toSBD.expandTorso_compl ht
            (image_arenaEdgeNbr_subset hVA.1 pN ht (hsubQ Lst hLst))
      _ = G.compl (partSide G S pN.1 Lst) :=
          congrArg G.compl (expandTorso_image_eq hVA.1 pN ht (hsubQ Lst hLst))
  have hLsub := partSide_subset hVA.1 pN ht (hsubQ Lst hLst)
  have hokL := hok Lst hLst
  have hwlU : G.IsWellLinked (partSide G S pN.1 (U)) := by
    rw [hsideU]; exact hokL.cwl
  have hcU : G.compl (partSide G S pN.1 (U)) = partSide G S pN.1 Lst := by
    rw [hsideU, G.compl_compl hLsub]
  -- The split of `p` by `U`.
  have hK : hVA.1.toSBD.expandTorso pN
      ((U).toFinset.image (arenaEdgeNbr hVA.1 pN ht)) =
      partSide G S pN.1 (U) := expandTorso_image_eq hVA.1 pN ht hUsub
  have hinv1 := (hI.toX).split_old (X' := {S.nodeNext}) (cN := pN) hp ht hSp hVA1
    (fun _ _ _ _ => Finset.notMem_empty _)
    (by rw [hK]; exact Or.inl ⟨hwlU, by rw [hcU]; exact hokL.kwl⟩)
    (fun h => (h (Finset.mem_singleton_self _)).elim)
    (fun _ => ⟨fun v₁ h₁ v₂ h₂ hn₁ hn₂ => hI.one pN v₁ v₂ hp
        ((S.activeTree.mem_neighborFinset _ _).mp (HGraph.mem_compl.mp h₁).1).symm
        ((S.activeTree.mem_neighborFinset _ _).mp (HGraph.mem_compl.mp h₂).1).symm hn₁ hn₂,
      fun h => (h (by rw [hK]; exact hwlU)).elim⟩)
    (((hVA.1.toSBD.lam_torso ht (image_arenaEdgeNbr_subset hVA.1 pN ht hUsub)).trans
      (congrArg G.lam hK)).trans_le (by rw [hsideU, HGraph.lam_compl]; exact hokL.lam))
  -- The splits of `n` by the parts.
  have hBigEs : ∀ E ∈ Es.filter (fun C => 2 ≤ C.length), E ∈ Es := fun E hE =>
    (List.mem_filter.mp hE).1
  have hmapfst : ((Es.filter fun C => 2 ≤ C.length).map
      fun E => (E.map τ, partSide G S pN.1 E)).map Prod.fst =
      (Es.filter fun C => 2 ≤ C.length).map (List.map τ) := by
    rw [List.map_map]; rfl
  have hmemR : ∀ e' ∈ ((Es.filter fun C => 2 ≤ C.length).map (List.map τ)).flatten,
      ∃ E ∈ Es, ∃ e ∈ E, τ e = e' := by
    intro e' he'
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he'
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hel
    exact ⟨E, hBigEs E hE, e, he, rfl⟩
  have hJ : PartsInv G k s S.nodeNext Kb S1 (Insert.insert S.nodeNext P)
      ((Es.filter fun C => 2 ≤ C.length).map fun E => (E.map τ, partSide G S pN.1 E)) hVA1 := by
    refine ⟨hinv1, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
    · intro CK hCK
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hCK
      refine ⟨fun e' he' => ?_, ?_⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he')
        exact (hτ e (hEU E (hBigEs E hE) e he)).1
      · unfold partSide
        have hmapE : (E.map τ).toFinset = E.toFinset.image τ := by ext; simp
        rw [hmapE, Finset.image_biUnion]
        refine Finset.biUnion_congr rfl fun e he => ?_
        exact (hτ e (hEU E (hBigEs E hE) e (List.mem_toFinset.mp he))).2.2
    · rw [hmapfst]
      intro e₁' he₁ e₂' he₂ hn₁ hn₂
      obtain ⟨E₁, hE₁, e₁, he₁E, rfl⟩ := hmemR e₁' he₁
      obtain ⟨E₂, hE₂, e₂, he₂E, rfl⟩ := hmemR e₂' he₂
      have h₁ := hτ e₁ (hEU E₁ hE₁ e₁ he₁E)
      have h₂ := hτ e₂ (hEU E₂ hE₂ e₂ he₂E)
      rw [h₁.2.2] at hn₁
      rw [h₂.2.2] at hn₂
      rw [h₁.2.1, h₂.2.1]
      exact (hI.toX).oneBad_edges hp (Finset.notMem_empty _)
        (fun e he => hUsub (List.mem_toFinset.mpr he)) e₁ (hEU E₁ hE₁ e₁ he₁E) e₂
        (hEU E₂ hE₂ e₂ he₂E) hn₁ hn₂
    · rw [hmapfst]
      intro cN v hcN hv
      rcases hSp.new_nbr_cases hVA ht hVA1 cN hcN v hv with ⟨-, hs⟩ | ⟨w, hwv, hwC, hs⟩
      · rw [hs, hcU]
        rcases hokL.good with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [hs]
        obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp hwC
        have heU' := List.mem_toFinset.mp heU
        rcases (hUmem e).mp heU' with heE | het
        · obtain ⟨E, hE, heE'⟩ := List.mem_flatten.mp heE
          by_cases h2 : 2 ≤ E.length
          · refine Or.inr (Or.inr ⟨τ e, List.mem_flatten.mpr ⟨E.map τ, List.mem_map_of_mem
              (List.mem_filter.mpr ⟨hE, decide_eq_true h2⟩), List.mem_map_of_mem heE'⟩, ?_⟩)
            rw [(hτ e heU').2.1, ← hwv, arenaEdgeNbr_val hVA.1 ht (hUsub heU)]
            rfl
          · have hCe : E.toFinset = {e} := by
              ext a
              rw [List.mem_toFinset, Finset.mem_singleton]
              exact ⟨fun ha => List.eq_of_length_le_one (by wr_omega) ha heE', fun h => h ▸ heE'⟩
            have hside : hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 pN ht e) pN =
                partSide G S pN.1 E := by
              rw [side_arenaEdgeNbr hVA.1 ht (hUsub heU), partSide, hCe,
                Finset.singleton_biUnion]
            rw [hside]
            rcases (hok E (hEsQ E hE)).good with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        · rw [het, htN]
          exact Or.inl (hI.wl_child (htN ▸ arenaEdgeNbr_adj hVA.1 ht he_t).symm htpar htP)
  rw [← hmapfst] at hc
  have hBigNd : (Es.filter fun C => 2 ≤ C.length).flatten.Nodup := by
    have hnd := hQ.nodup
    rw [List.flatten_append, List.flatten_singleton] at hnd
    have h := List.nodup_flatten.mp hnd.of_append_left
    exact List.nodup_flatten.mpr ⟨fun l hl => h.1 l (hBigEs l hl), h.2.filter _⟩
  have hnd : (((Es.filter fun C => 2 ≤ C.length).map
      fun E => (E.map τ, partSide G S pN.1 E)).map Prod.fst).flatten.Nodup := by
    rw [hmapfst, ← List.map_flatten]
    refine hBigNd.map_on fun x hx y hy hxy => ?_
    obtain ⟨E₁, hE₁, hx₁⟩ := List.mem_flatten.mp hx
    obtain ⟨E₂, hE₂, hy₂⟩ := List.mem_flatten.mp hy
    exact hτinj x (hEU E₁ (hBigEs E₁ hE₁) x hx₁) y (hEU E₂ (hBigEs E₂ hE₂) y hy₂) hxy
  refine (hJ.chain hc ?_ hnd hVA').done
  intro CK hCK
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hCK
  exact (hok E (hEsQ E (hBigEs E hE))).side

/-- The big parts of a CSR form commute with a renaming of the hyperedges. -/
lemma _root_.MinorDecomp.csrBigParts_map (off U : List ℕ) (n : ℕ) (τ : ℕ → ℕ) :
    csrBigParts off (U.map τ) n = (csrBigParts off U n).map (List.map τ) := by
  have h : ∀ j, csrSlice off (U.map τ) j = (csrSlice off U j).map τ := fun j => by
    simp only [csrSlice, ← List.map_drop, ← List.map_take]
  unfold csrBigParts
  simp only [h, List.length_map, List.map_map]
  exact List.map_congr_left fun j _ => h j

/-- The number of hyperedges of `torso(t)` is the degree of `t` that the store keeps. -/
lemma card_torsoEdgeSet (hV : S.Valid G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) :
    (S.torsoEdgeSet tN.1).card = S.nDeg.getD tN.1 0 := by
  classical
  rw [sbd_node_deg_eq hV tN, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← arenaEdgeNbr_image_all hV ht, Finset.card_image_of_injOn (arenaEdgeNbr_injOn hV ht)]

/-- **Case 2.2 keeps the invariant, from the post of Lemma 8.4** (`SplitPartPost.steps`). The
program splits `p` by the CSR form `off` of the list `U = e_t :: Es` of hyperedges, whose big
parts are the parts of `Es` with at least two hyperedges. If one hyperedge is left at `p`, the
splits are those of `p` (`UpInvAt.case22`). Otherwise `p` is first split by `U`, and then the new
node by the parts under their new numbers (`UpInvAt.case22Imp`). -/
theorem UpInvAt.case22Steps (hI : UpInvAt G k s S P hVA) {pN tN : S.ActiveNode}
    (hp : pN.1 ∈ P) (ht : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hVA.1 pN ht e_t = tN)
    (htpar : S.parNode tN.1 = pN.1) (htP : tN.1 ∉ P) {Es : List (List ℕ)} {Lst : List ℕ}
    (hQ : KpParts S k pN.1 e_t (Es ++ [Lst])) {off : List ℕ} {n : ℕ}
    (hcsr : csrBigParts off (e_t :: Es.flatten) n = Es.filter fun C => 2 ≤ C.length)
    (hst : (S.nDeg.getD pN.1 0 - (e_t :: Es.flatten).length = 1 ∧
        SplitChain G S pN.1 (csrBigParts off (e_t :: Es.flatten) n) S') ∨
      ∃ (S1 : SBDState) (mapOut1 : List ℕ),
        IsSplitState S S1 pN.1 (e_t :: Es.flatten) mapOut1 ∧ S1.ValidAdh G ∧
        (e_t :: Es.flatten).length ≤ mapOut1.length ∧
        SplitChain G S1 S.nodeNext
          (csrBigParts off (mapOut1.take (e_t :: Es.flatten).length) n) S')
    (hVA' : S'.ValidAdh G) :
    UpInvAt G k s S' (P ∪ Finset.Ico S.nodeNext S'.nodeNext) hVA' := by
  classical
  have hnd := hQ.nodup
  rw [List.flatten_append, List.flatten_singleton] at hnd
  have hEsT : ∀ e ∈ Es.flatten, e ∈ S.torsoEdgeSet pN.1 ∧ e ≠ e_t := fun e he => by
    obtain ⟨E, hE, heE⟩ := List.mem_flatten.mp he
    exact hQ.sub (List.mem_append_left _ hE) heE
  have hU : (e_t :: Es.flatten).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (hEsT e_t h).2 rfl, hnd.of_append_left⟩
  have hUsub : ∀ e ∈ e_t :: Es.flatten, e ∈ S.torsoEdgeSet pN.1 := fun e he => by
    rcases List.mem_cons.mp he with h | h
    · rw [h]; exact he_t
    · exact (hEsT e h).1
  rcases hst with ⟨hrem, hc⟩ | ⟨S1, mapOut1, hSp, hVA1, hlen, hc⟩
  · -- One hyperedge is left at `p`, so the last part has one hyperedge.
    have hcard := card_torsoEdgeSet hVA.1 ht
    have hcov := congrArg Finset.card hQ.cover
    rw [List.toFinset_card_of_nodup hQ.nodup, List.flatten_append, List.flatten_singleton,
      List.length_append, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_t),
      Finset.card_singleton, hcard] at hcov
    rw [List.length_cons] at hrem
    have hL : Lst.length = 1 := by wr_omega
    have hfil : (Es ++ [Lst]).filter (fun C => 2 ≤ C.length) =
        Es.filter fun C => 2 ≤ C.length := by
      simp [List.filter_append, hL]
    rw [hcsr, ← hfil] at hc
    exact hI.case22 hp ht he_t htN htpar htP hQ hc hVA'
  · -- `p` is first split by `U`, and the new node is the center.
    let U := e_t :: Es.flatten
    have hUmem : ∀ e, e ∈ U ↔ e ∈ Es.flatten ∨ e = e_t := fun e => by
      change e ∈ e_t :: Es.flatten ↔ _
      rw [List.mem_cons]; exact Or.comm
    let τ : ℕ → ℕ := fun e => mapOut1.getD (U.idxOf e) 0
    have hidx : ∀ e ∈ U, U.idxOf e < U.length ∧ U.getD (U.idxOf e) 0 = e := fun e he =>
      ⟨List.idxOf_lt_length_of_mem he, by
        rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_of_mem he)]
        exact List.getElem_idxOf _⟩
    have hτ : ∀ e ∈ U, τ e ∈ S1.torsoEdgeSet S.nodeNext ∧ S1.nbrOf (τ e) = S.nbrOf e ∧
        sideOf G S1 (S1.nbrOf (τ e)) S.nodeNext = sideOf G S (S.nbrOf e) pN.1 := by
      intro e he
      have h := hSp.mapOut_nbr hVA hVA1 (hidx e he).1
      rw [(hidx e he).2] at h
      exact h
    have hτinj : ∀ e₁ ∈ U, ∀ e₂ ∈ U, τ e₁ = τ e₂ → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ heq
      have hn : S.nbrOf e₁ = S.nbrOf e₂ := by
        rw [← (hτ e₁ h₁).2.1, ← (hτ e₂ h₂).2.1, heq]
      have hv : arenaEdgeNbr hVA.1 pN ht e₁ = arenaEdgeNbr hVA.1 pN ht e₂ := Subtype.ext (by
        rw [arenaEdgeNbr_val hVA.1 ht (hUsub e₁ h₁), arenaEdgeNbr_val hVA.1 ht (hUsub e₂ h₂)]
        exact hn)
      exact arenaEdgeNbr_injOn hVA.1 ht (hUsub e₁ h₁) (hUsub e₂ h₂) hv
    have hlen' : U.length ≤ mapOut1.length := hlen
    have hU' : U.Nodup := hU
    have htake : mapOut1.take U.length = U.map τ := by
      refine List.ext_getElem (by rw [List.length_take, List.length_map]; wr_omega) ?_
      intro j h₁ h₂
      have hj : j < U.length := by rw [List.length_map] at h₂; exact h₂
      rw [List.getElem_take, List.getElem_map]
      change _ = mapOut1.getD (U.idxOf U[j]) 0
      rw [hU'.idxOf_getElem j hj, List.getD_eq_getElem _ 0 (by wr_omega)]
    rw [show (e_t :: Es.flatten).length = U.length from rfl, htake, csrBigParts_map,
      show csrBigParts off U n = _ from hcsr] at hc
    have h := hI.case22Imp hp ht he_t htN htpar htP hQ hUmem hSp hVA1 hτ hτinj hc hVA'
    have hn1 := hSp.nodeNext_eq
    have hle := hc.nodeNext_eq
    have hset : Insert.insert S.nodeNext P ∪ Finset.Ico S1.nodeNext S'.nodeNext =
        P ∪ Finset.Ico S.nodeNext S'.nodeNext := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
      by_cases hx : x ∈ P
      · simp [hx]
      · simp only [hx, or_false, false_or]
        constructor <;> intro h <;> wr_omega
    rw [hset] at h
    exact h

end SBDState

end MinorDecomp
