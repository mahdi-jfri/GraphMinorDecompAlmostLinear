module

public import MinorDecomp.Lean.TangleUnbrAlgoStepDefs
import MinorDecomp.Lean.TangleUnbrAlgoParentLabels
import MinorDecomp.Lean.TangleUnbrAlgoChildLabels
import MinorDecomp.Lean.TangleUnbrAlgoSplitKeep
import MinorDecomp.Lean.TangleUnbrAlgoSplitEdges
import MinorDecomp.Lean.TangleUnbrAlgoCopyRoom
import MinorDecomp.Lean.TangleUnbrAlgoLocalTorso

/-!
# Post-split invariant preservation for Korhonen's Lemma 11.4

Pure mathematical lemmas proving that one chipping split preserves every field of `ConnChipCfg.Inv`,
keeps all per-torso local entries valid (`ConnChipLocalEntry.Ok`), increments `internals.card` by 1,
and strictly decreases `ConnChipCfg.budget`.
-/

@[expose] public section

namespace MinorDecomp

open HGraph

/-- Across a valid split `IsSplitState S S' t C_ar mapOut`, the number of active internal nodes
increases by exactly 1 (the fresh child `S.nodeNext`). -/
theorem isSplitState_internals_card {G : HGraph ℕ ℕ} {S S' : SBDState} {t : ℕ}
    {C_ar mapOut : List ℕ} (hV : S.Valid G) (hSp : IsSplitState S S' t C_ar mapOut)
    (hV' : S'.Valid G) :
    hV'.toSBD.internals.card = hV.toSBD.internals.card + 1 := by
  classical
  have himg' : (hV'.toSBD.internals.image Subtype.val).card = hV'.toSBD.internals.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have himg : (hV.toSBD.internals.image Subtype.val).card = hV.toSBD.internals.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hmem_iff : ∀ {S₀ : SBDState} (hV₀ : S₀.Valid G) (u : ℕ),
      u ∈ hV₀.toSBD.internals.image Subtype.val ↔
        u < S₀.nodeNext ∧ S₀.nActive.getD u 0 = 1 ∧ S₀.nIsLeaf.getD u 0 = 0 := by
    intro S₀ hV₀ u
    constructor
    · intro hmem
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
      have hdeg : 2 ≤ hV₀.toSBD.tree.degree z := (Finset.mem_filter.mp hz).2
      have hdeg' : 2 ≤ S₀.activeTree.degree z := by
        convert hdeg using 1
        exact congrArg (@SimpleGraph.degree S₀.ActiveNode S₀.activeTree z) (Subsingleton.elim _ _)
      have hne1 : S₀.nIsLeaf.getD z.1 0 ≠ 1 := fun h1 => by
        have := (hV₀.leaf_flag z).1.mp h1; wr_omega
      have h0 : S₀.nIsLeaf.getD z.1 0 = 0 := by
        rcases (hV₀.leaf_flag z).2 with h | h
        · exact h
        · exact (hne1 h).elim
      exact ⟨hV₀.active_lt z.1 z.2.1 z.2.2, z.2.2, h0⟩
    · rintro ⟨hlt, ha, hl⟩
      let z : S₀.ActiveNode := ⟨u, lt_of_lt_of_le hlt hV₀.nodeNext_le, ha⟩
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, rfl⟩
      have hdeg' : 2 ≤ S₀.activeTree.degree z := by
        by_contra hlt2
        have := (hV₀.leaf_flag z).1.mpr (by wr_omega)
        change S₀.nIsLeaf.getD u 0 = 1 at this; wr_omega
      convert hdeg' using 1
      exact congrArg (@SimpleGraph.degree S₀.ActiveNode S₀.activeTree z) (Subsingleton.elim _ _)
  have heq_set : hV'.toSBD.internals.image Subtype.val =
      insert S.nodeNext (hV.toSBD.internals.image Subtype.val) := by
    ext u
    rw [Finset.mem_insert, hmem_iff hV', hmem_iff hV]
    by_cases hun : u = S.nodeNext
    · subst hun
      simp only [true_or, iff_true]
      exact ⟨by rw [hSp.nodeNext_eq]; wr_omega, hSp.nActive_tC, hSp.nIsLeaf_tC⟩
    · simp only [hun, false_or]
      rw [hSp.nodeNext_eq, hSp.nActive_other u hun, hSp.nIsLeaf_other u hun]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by wr_omega, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by wr_omega, h2, h3⟩⟩
  have hnot_mem : S.nodeNext ∉ hV.toSBD.internals.image Subtype.val := by
    rw [hmem_iff hV]; wr_omega
  rw [← himg', heq_set, Finset.card_insert_of_notMem hnot_mem, himg]

/-- Incidence cardinality of a mapped local edge in the SBD arena equals its local incidence
cardinality (and is at most `r`). -/
lemma connChipLocal_arena_inc_card {G : HGraph ℕ ℕ} {St : SBDState} (hV : St.Valid G)
    {w s k r m u : ℕ} {descTable fwdTable reverse : List ℕ} {E : ConnChipLocalEntry}
    (hu_cap : u < St.capN) (hu_act : St.nActive.getD u 0 = 1) (hu_int : St.nIsLeaf.getD u 0 = 0)
    (hOk : E.Ok St w s k r m descTable fwdTable reverse u)
    {e : ℕ} (he : e ∈ E.S.toHGraph.edges) :
    (St.hg.toHGraph.inc (E.F.getD e 0)).card = (E.S.toHGraph.inc e).card ∧
      (E.S.toHGraph.inc e).card ≤ r := by
  have hfe : E.F.getD e 0 ∈ St.torsoEdgeSet u := hOk.hEdges ▸ Finset.mem_image_of_mem _ he
  have hv_inj_ar : Set.InjOn (fun v => St.vGlob.getD v 0) (St.hg.toHGraph.inc (E.F.getD e 0)) := by
    have hsub : St.hg.toHGraph.inc (E.F.getD e 0) ⊆ (St.torsoHGraph u).verts := by
      intro v hv
      have hinc : (St.torsoHGraph u).inc (E.F.getD e 0) = St.hg.toHGraph.inc (E.F.getD e 0) :=
        SBDState.torsoHGraph_inc_of_mem hfe
      exact (St.torsoHGraph u).inc_subset_verts hfe (hinc.symm ▸ hv)
    exact (hV.vGlob_injOn_torsoHGraph hu_cap hu_act hu_int).mono hsub
  have hv_inj_loc : Set.InjOn E.vm (E.S.toHGraph.inc e) :=
    hOk.hVM.mono (E.S.toHGraph.inc_subset_verts he)
  have hcard : (St.hg.toHGraph.inc (E.F.getD e 0)).card = (E.S.toHGraph.inc e).card := by
    rw [← Finset.card_image_of_injOn hv_inj_ar, ← hOk.hInc e he, Finset.card_image_of_injOn hv_inj_loc]
  have hle : (E.S.toHGraph.inc e).card ≤ r :=
    (Finset.le_sup (f := fun x => (E.S.toHGraph.inc x).card) he).trans hOk.hRank
  exact ⟨hcard, hle⟩

/-- Mapping a local chip `C_loc` through `E.F` preserves every edge's incidence cardinality, total
incidence sum, and `edgeSetWork`. -/
lemma connChipLocal_map_work {G : HGraph ℕ ℕ} {St : SBDState} (hV : St.Valid G)
    {w s k r m u : ℕ} {descTable fwdTable reverse : List ℕ} {E : ConnChipLocalEntry}
    (hu_cap : u < St.capN) (hu_act : St.nActive.getD u 0 = 1) (hu_int : St.nIsLeaf.getD u 0 = 0)
    (hOk : E.Ok St w s k r m descTable fwdTable reverse u)
    {C_loc : List ℕ} (hC_sub : ∀ e ∈ C_loc, e ∈ E.S.toHGraph.edges) :
    let C_ar := C_loc.map fun e => E.F.getD e 0
    (C_ar.map fun e => (St.hg.toHGraph.inc e).card).sum =
      (C_loc.map fun e => (E.S.toHGraph.inc e).card).sum ∧
    (C_loc.map fun e => (E.S.toHGraph.inc e).card).sum ≤ C_loc.length * r ∧
    edgeSetWork St.hg.toHGraph C_ar = edgeSetWork E.S.toHGraph C_loc ∧
    edgeSetWork E.S.toHGraph C_loc ≤ C_loc.length * (r + 1) + 1 := by
  dsimp only
  have hsum : ((C_loc.map fun e => E.F.getD e 0).map fun e => (St.hg.toHGraph.inc e).card).sum =
      (C_loc.map fun e => (E.S.toHGraph.inc e).card).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e he => (connChipLocal_arena_inc_card hV hu_cap hu_act hu_int hOk (hC_sub e he)).1
  have hle : (C_loc.map fun e => (E.S.toHGraph.inc e).card).sum ≤ C_loc.length * r :=
    sum_card_le_of_rank fun e he => (connChipLocal_arena_inc_card hV hu_cap hu_act hu_int hOk (hC_sub e he)).2
  have hwork_eq : edgeSetWork St.hg.toHGraph (C_loc.map fun e => E.F.getD e 0) =
      edgeSetWork E.S.toHGraph C_loc := by
    unfold edgeSetWork
    rw [List.map_map]
    congr 2
    exact List.map_congr_left fun e he => by
      change (St.hg.toHGraph.inc (E.F.getD e 0)).card + 1 = (E.S.toHGraph.inc e).card + 1
      rw [(connChipLocal_arena_inc_card hV hu_cap hu_act hu_int hOk (hC_sub e he)).1]
  have hwork_le : edgeSetWork E.S.toHGraph C_loc ≤ C_loc.length * (r + 1) + 1 := by
    have hsum1 : ∀ L : List ℕ, (L.map fun e => (E.S.toHGraph.inc e).card + 1).sum =
        (L.map fun e => (E.S.toHGraph.inc e).card).sum + L.length := fun L => by
      induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; wr_omega
    unfold edgeSetWork
    rw [hsum1 C_loc, Nat.mul_add, Nat.mul_one]; wr_omega
  exact ⟨hsum, hle, hwork_eq, hwork_le⟩

/-- The stored torso size `St.nSize.getD u 0` of any active internal torso `u` with a valid local
entry is bounded by `(r + 1) * (m + 1)`. -/
lemma connChipLocal_nSize_le {G : HGraph ℕ ℕ} {St : SBDState} (hVA : St.ValidAdh G)
    {w s k r m u : ℕ} {descTable fwdTable reverse : List ℕ} {E : ConnChipLocalEntry}
    (hu_cap : u < St.capN) (hu_act : St.nActive.getD u 0 = 1) (hu_int : St.nIsLeaf.getD u 0 = 0)
    (hOk : E.Ok St w s k r m descTable fwdTable reverse u) :
    St.nSize.getD u 0 ≤ (r + 1) * (m + 1) := by
  classical
  have hV := hVA.1
  let uN : St.ActiveNode := ⟨u, hu_cap, hu_act⟩
  have hu_deg : 2 ≤ St.activeTree.degree uN := by
    by_contra hlt
    have := (hV.leaf_flag uN).1.mpr (by wr_omega)
    change St.nIsLeaf.getD u 0 = 1 at this; wr_omega
  rw [hV.node_size_eq uN hu_deg]
  have h1 : (St.torsoEdgeSet u).card = E.S.numEdges := by
    rw [← hOk.hEdges, Finset.card_image_of_injOn hOk.hEdgeInj, ← hOk.hV.numEdges_eq]
  have hdeg_eq : St.nDeg.getD u 0 = E.S.numEdges := by
    have hnd_h : (St.nodeHalfEdges u).Nodup := (hV.node_dll u hu_cap hu_act).1.nodup
    have hnd_e : ((St.nodeHalfEdges u).map fun h => St.hTorsoE.getD h 0).Nodup :=
      List.Nodup.map_on (fun h₁ hh₁ h₂ hh₂ heq => by
        have h1' := (hV.arena_edge_of_half uN hu_deg h₁ hh₁).2.1
        have h2' := (hV.arena_edge_of_half uN hu_deg h₂ hh₂).2.1
        rw [heq] at h1'; exact h1'.symm.trans h2') hnd_h
    have hcard : (St.torsoEdgeSet u).card = (St.nodeHalfEdges u).length := by
      unfold SBDState.torsoEdgeSet
      rw [List.toFinset_card_of_nodup hnd_e, List.length_map]
    have hlen : (St.nodeHalfEdges u).length = St.nDeg.getD u 0 := (hV.node_dll u hu_cap hu_act).2.1
    wr_omega
  have hsum_le : ((St.nodeHalfEdges u).map fun h => St.teAdhLen.getD (St.hEdge.getD h 0) 0).sum ≤
      r * St.nDeg.getD u 0 := by
    have hlen : (St.nodeHalfEdges u).length = St.nDeg.getD u 0 := (hV.node_dll u hu_cap hu_act).2.1
    rw [← hlen]
    have hmap : ∀ h ∈ St.nodeHalfEdges u, St.teAdhLen.getD (St.hEdge.getD h 0) 0 ≤ r := by
      intro h hh
      rw [← SBDState.arena_inc_card_eq_adhLen hV hu_deg hh]
      have heT : St.hTorsoE.getD h 0 ∈ St.torsoEdgeSet u := by
        unfold SBDState.torsoEdgeSet
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
      rw [← hOk.hEdges] at heT
      obtain ⟨e, heE, heq⟩ := Finset.mem_image.mp heT
      rw [← heq]
      have hc := connChipLocal_arena_inc_card hV hu_cap hu_act hu_int hOk heE
      wr_omega
    have haux : ∀ L : List ℕ, (∀ h ∈ L, St.teAdhLen.getD (St.hEdge.getD h 0) 0 ≤ r) →
        (L.map fun h => St.teAdhLen.getD (St.hEdge.getD h 0) 0).sum ≤ r * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a as ih =>
        intro hall
        have ha := hall a (List.mem_cons_self ..)
        have has := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; wr_omega
    exact haux _ hmap
  have hnum_le : E.S.numEdges ≤ m + 1 := le_trans (by have := hOk.hBudget; wr_omega) hOk.hAlloc_le
  have hmul : (r + 1) * E.S.numEdges ≤ (r + 1) * (m + 1) := Nat.mul_le_mul_left _ hnum_le
  have hring : E.S.numEdges + r * E.S.numEdges = (r + 1) * E.S.numEdges := by ring
  dsimp only [uN]
  rw [hdeg_eq] at hsum_le ⊢
  wr_omega

/-- Master invariant preservation lemma for `connChipDoSplit`: given all postconditions of
`connChipChild`, `connChipContractLocal`, and `connChipSplitStep`, proves that the updated loop
state satisfies `C.Inv w st'` and strictly decreases `C.budget`. -/
theorem connChipDoSplit_inv_step {C : ConnChipCfg} {w t : ℕ}
    {st : ConnChipLoopState} {C_loc : List ℕ}
    (hS : C.StaticOk w) (hI : C.Inv w st)
    (ht_lt : t < st.S.nodeNext) (ht_act : st.S.nActive.getD t 0 = 1)
    (ht_int : st.S.nIsLeaf.getD t 0 = 0)
    -- Seed result properties on `E_t := st.locals t`
    (hC_nd : C_loc.Nodup) (hC_len_le : C_loc.length ≤ C.T)
    (hC_sub : C_loc.toFinset ⊆ (st.locals t).S.toHGraph.edges)
    (hC_ge2 : 2 ≤ C_loc.length)
    (hC_compl_ge2 : 2 ≤ ((st.locals t).S.toHGraph.compl C_loc.toFinset).card)
    (hC_dwl : (st.locals t).S.toHGraph.IsDoublyWellLinked C_loc.toFinset)
    (hC_lam : (st.locals t).S.toHGraph.lam C_loc.toFinset ≤ C.r)
    -- Child local store postconditions (`connChipChild`)
    {S_child : HGState} {vOut_c : List ℕ} {vLen_c : ℕ}
    (hSc_valid : S_child.Valid)
    (hSc_capV : S_child.capV = ((st.locals t).S.toHGraph.edgeVerts C_loc.toFinset).card)
    (hSc_capE : S_child.capE = 2 * (C_loc.length + 1))
    (hSc_capI : S_child.capI = 1 + 2 * C.r * (C_loc.length + 1))
    (hSc_eNext : S_child.edgeNext = C_loc.length + 1)
    (hSc_incNext : S_child.incNext = 1 + (C_loc.map fun e => ((st.locals t).S.toHGraph.inc e).card).sum +
      (st.locals t).S.toHGraph.lam C_loc.toFinset)
    (hSc_vLen : vLen_c = S_child.capV)
    (hSc_vLen_le : vLen_c ≤ vOut_c.length)
    (hSc_vNd : (vOut_c.take vLen_c).Nodup)
    (hSc_vSet : (vOut_c.take vLen_c).toFinset = (st.locals t).S.toHGraph.edgeVerts C_loc.toFinset)
    (hSc_edges : S_child.toHGraph.edges = Finset.range (C_loc.length + 1))
    (hSc_inc_old : ∀ i (hi : i < C_loc.length),
      (S_child.toHGraph.inc i).image (fun j => vOut_c.getD j 0) = (st.locals t).S.toHGraph.inc (C_loc[i]'hi))
    (hSc_inc_bd : (S_child.toHGraph.inc C_loc.length).image (fun j => vOut_c.getD j 0) =
      (st.locals t).S.toHGraph.bd C_loc.toFinset)
    (hSc_verts_lt : ∀ e' ∈ S_child.toHGraph.edges, ∀ j ∈ S_child.toHGraph.inc e', j < vLen_c)
    (hSc_unbr : S_child.toHGraph.IsUnbreakable C.s (C.kB + 1))
    (hSc_rank : S_child.toHGraph.rank ≤ C.r)
    -- Parent contracted local store postconditions (`connChipContractLocal`)
    {S_par : HGState} {eNew : ℕ}
    (hSp_valid : S_par.Valid)
    (hSp_eNew : eNew = (st.locals t).S.edgeNext)
    (hSp_notMem : eNew ∉ (st.locals t).S.toHGraph.edges)
    (hSp_edges : S_par.toHGraph.edges = insert eNew ((st.locals t).S.toHGraph.edges \ C_loc.toFinset))
    (hSp_inc_new : S_par.toHGraph.inc eNew = (st.locals t).S.toHGraph.bd C_loc.toFinset)
    (hSp_inc_old : ∀ e ∈ (st.locals t).S.toHGraph.edges \ C_loc.toFinset,
      S_par.toHGraph.inc e = (st.locals t).S.toHGraph.inc e)
    (hSp_capV : S_par.capV = (st.locals t).S.capV)
    (hSp_capE : S_par.capE = (st.locals t).S.capE)
    (hSp_capI : S_par.capI = (st.locals t).S.capI)
    (hSp_eNext : S_par.edgeNext = (st.locals t).S.edgeNext + 1)
    (hSp_incNext : S_par.incNext = (st.locals t).S.incNext + (st.locals t).S.toHGraph.lam C_loc.toFinset)
    (hSp_unbr : S_par.toHGraph.IsUnbreakable C.s (C.kB + 1))
    (hSp_rank : S_par.toHGraph.rank ≤ C.r)
    (hSp_numEdges : S_par.numEdges + C_loc.length = (st.locals t).S.numEdges + 1)
    -- Stored SBD split postconditions (`connChipSplitStep`)
    {S' : SBDState} {mapOut' : List ℕ}
    (hSplit : IsSplitState st.S S' t (C_loc.map fun e => (st.locals t).F.getD e 0) mapOut')
    (hVA' : S'.ValidAdh C.G0)
    (hCapV' : S'.hg.capV = st.S.hg.capV) (hCapE' : S'.hg.capE = st.S.hg.capE)
    (hCapI' : S'.hg.capI = st.S.hg.capI)
    (hNodeNext' : S'.nodeNext = st.S.nodeNext + 1) (hTeNext' : S'.teNext = st.S.teNext + 1)
    (hAdhNext' : S'.adhNext ≤ st.S.adhNext + ((C_loc.map fun e => (st.locals t).F.getD e 0).map fun e => (st.S.hg.toHGraph.inc e).card).sum)
    (hVNext' : S'.vNext ≤ st.S.vNext + 2 * ((C_loc.map fun e => (st.locals t).F.getD e 0).map fun e => (st.S.hg.toHGraph.inc e).card).sum)
    (hEdgeNext' : S'.hg.edgeNext = st.S.hg.edgeNext + C_loc.length + 2)
    (hIncNext' : S'.hg.incNext ≤ st.S.hg.incNext + 3 * ((C_loc.map fun e => (st.locals t).F.getD e 0).map fun e => (st.S.hg.toHGraph.inc e).card).sum)
    (hNumEdges' : S'.hg.numEdges = st.S.hg.numEdges + 2)
    (hTotInc' : S'.hg.totalInc = st.S.hg.totalInc + 2 * st.S.hg.toHGraph.lam (C_loc.map fun e => (st.locals t).F.getD e 0).toFinset)
    (hVDeg' : ∀ lv < st.S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ st.S.hg.vDeg.getD lv 0 + C_loc.length + 2)
    (hMapLen' : mapOut'.length = C.T)
    (hAddrsS' : C.L.AddrsOk S' w)
    -- New scratch/tank outputs
    {seedRem' : ℕ} (hSeedRem' : seedRem' + connChipSeedStride C.s C.kB C.r = st.seedRem)
    {cArBuf' vOut' bdOut' gBdOut' touched' : List ℕ}
    (hcArLen' : cArBuf'.length = C.T) (hvOutLen' : vOut'.length = C.T * C.r)
    (hbdOutLen' : bdOut'.length = C.T * C.r) (hgBdOutLen' : gBdOut'.length = C.T * C.r)
    (htouchedLen' : touched'.length = 2 * C.T * C.r)
    {op0 op1 so0 so1 sh0' sh1' sh2' sh3' sh4' sh5' : ℕ} :
    let E_t := st.locals t
    let pArena := S'.hTorsoE.getD (2 * st.S.teNext) 0
    let cArena := S'.hTorsoE.getD (2 * st.S.teNext + 1) 0
    let tC := st.S.nodeNext
    let childSpace := hgSpace S_child.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
    let childL := mkHGLayout st.localPtr S_child.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
    let parentF' := E_t.F.set eNew pArena
    let childF0 := List.replicate (2 * (C_loc.length + 1)) 0
    let childF' := (mapOut'.take C_loc.length ++ childF0.drop C_loc.length).set C_loc.length cArena
    let reverse' := ((connChipSplitInversePrefix st.reverse mapOut' C_loc.length).set pArena eNew).set cArena C_loc.length
    let E_par' : ConnChipLocalEntry := ⟨E_t.L, S_par, E_t.fwdP, parentF', E_t.vm, E_t.allocated, E_t.done + 1⟩
    let E_child' : ConnChipLocalEntry := ⟨childL, S_child, st.fwdPtr, childF', fun j => E_t.vm (vOut_c.getD j 0), C_loc.length + 1, 0⟩
    let locals' := Function.update (Function.update st.locals t E_par') tC E_child'
    let Q' := st.Q ++ [(t, pArena)] ++ (mapOut'.take C_loc.length).map (fun e => (tC, e)) ++ [(tC, cArena)]
    let st' : ConnChipLoopState :=
      { S := S', qHd := st.qHd, Q := Q', splitsDone := st.splitsDone + 1,
        descTable := st.descTable.set tC st.localPtr,
        fwdTable := st.fwdTable.set tC st.fwdPtr,
        reverse := reverse', locals := locals',
        seedPtr := st.seedPtr + connChipSeedStride C.s C.kB C.r, seedRem := seedRem',
        localPtr := st.localPtr + childSpace, localRem := st.localRem - childSpace,
        fwdPtr := st.fwdPtr + 2 * (C_loc.length + 1), fwdRem := st.fwdRem - 2 * (C_loc.length + 1),
        outPair0 := op0, outPair1 := op1, seedOut0 := so0, seedOut1 := so1,
        cArBuf := cArBuf', vOut := vOut', bdOut := bdOut', gBdOut := gBdOut',
        touched := touched', mapOut := mapOut',
        sh0 := sh0', sh1 := sh1', sh2 := sh2', sh3 := sh3', sh4 := sh4', sh5 := sh5' }
    C.Inv w st' ∧ C.budget st' < C.budget st := by
  classical
  dsimp only
  wr_set E_t := st.locals t
  wr_set C_ar := C_loc.map fun e => E_t.F.getD e 0
  wr_set pArena := S'.hTorsoE.getD (2 * st.S.teNext) 0
  wr_set cArena := S'.hTorsoE.getD (2 * st.S.teNext + 1) 0
  wr_set tC := st.S.nodeNext
  wr_set childSpace := hgSpace S_child.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
  wr_set childL := mkHGLayout st.localPtr S_child.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
  wr_set parentF' := E_t.F.set eNew pArena
  wr_set childF0 := List.replicate (2 * (C_loc.length + 1)) 0
  wr_set childF' := (mapOut'.take C_loc.length ++ childF0.drop C_loc.length).set C_loc.length cArena
  wr_set reverse' := ((connChipSplitInversePrefix st.reverse mapOut' C_loc.length).set pArena eNew).set cArena C_loc.length
  wr_set E_par' : ConnChipLocalEntry := ⟨E_t.L, S_par, E_t.fwdP, parentF', E_t.vm, E_t.allocated, E_t.done + 1⟩
  wr_set E_child' : ConnChipLocalEntry := ⟨childL, S_child, st.fwdPtr, childF', fun j => E_t.vm (vOut_c.getD j 0), C_loc.length + 1, 0⟩
  wr_set locals' := Function.update (Function.update st.locals t E_par') tC E_child'
  wr_set Q' := st.Q ++ [(t, pArena)] ++ (mapOut'.take C_loc.length).map (fun e => (tC, e)) ++ [(tC, cArena)]
  have hV := hI.hVA.1
  have ht_cap : t < st.S.capN := lt_of_lt_of_le ht_lt hV.nodeNext_le
  have hOk_t := hI.hLocals t ht_lt ht_act ht_int
  have hSplits_lt : st.splitsDone < C.m := hI.splitsDone_lt hS
  have hCar_len : C_ar.length = C_loc.length := List.length_map _
  have hCar_finset : C_loc.toFinset.image (fun e => E_t.F.getD e 0) = C_ar.toFinset := by
    ext x; simp [C_ar]
  have hBridge := connChipLocal_torsoHGraph_bridge (s := C.s) (k := C.kB + 1) hV ht_cap ht_act ht_int
    hOk_t.hEdges hOk_t.hEdgeInj hOk_t.hVM hOk_t.hInc
  have hCar_dwl : (st.S.torsoHGraph t).IsDoublyWellLinked C_ar.toFinset := by
    rw [← hCar_finset]; exact (hBridge.2.2.1 C_loc.toFinset hC_sub).mp hC_dwl
  have hCar_lam : (st.S.torsoHGraph t).lam C_ar.toFinset ≤ max C.kB C.r := by
    rw [← hCar_finset, ← hBridge.2.2.2 C_loc.toFinset hC_sub]
    exact hC_lam.trans (le_max_right _ _)
  have hCar_lam_hg : st.S.hg.toHGraph.lam C_ar.toFinset ≤ C.r := by
    have ht_deg : 2 ≤ st.S.activeTree.degree ⟨t, ht_cap, ht_act⟩ := by
      by_contra hlt
      have := (hV.leaf_flag ⟨t, ht_cap, ht_act⟩).1.mpr (by wr_omega)
      change st.S.nIsLeaf.getD t 0 = 1 at this; wr_omega
    have hCar_sub : C_ar.toFinset ⊆ st.S.torsoEdgeSet t := by
      rw [← hCar_finset, ← hOk_t.hEdges]; exact Finset.image_subset_image hC_sub
    have hbd := connChipLocal_boundary_image hI.hVA ht_deg hOk_t.hEdges hOk_t.hEdgeInj
      hOk_t.hVM hOk_t.hInc hC_sub
    rw [hCar_finset] at hbd
    have hcard_l : (E_t.S.toHGraph.bd C_loc.toFinset).card =
        ((E_t.S.toHGraph.bd C_loc.toFinset).image E_t.vm).card :=
      (Finset.card_image_of_injOn (hOk_t.hVM.mono (E_t.S.toHGraph.bd_subset_verts _))).symm
    have hcard_r : (st.S.hg.toHGraph.bd C_ar.toFinset).card =
        ((st.S.hg.toHGraph.bd C_ar.toFinset).image (fun v => st.S.vGlob.getD v 0)).card := by
      have hsub_v : st.S.hg.toHGraph.bd C_ar.toFinset ⊆ (st.S.torsoHGraph t).verts := fun v hv => by
        have hv1 := (Finset.mem_inter.mp hv).1
        obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hv1
        have heT := hCar_sub (Finset.mem_inter.mp he).1
        exact (st.S.torsoHGraph t).inc_subset_verts heT ((SBDState.torsoHGraph_inc_of_mem heT).symm ▸ hve)
      exact (Finset.card_image_of_injOn ((hV.vGlob_injOn_torsoHGraph ht_cap ht_act ht_int).mono hsub_v)).symm
    unfold HGraph.lam at hC_lam ⊢
    rw [hcard_r, ← hbd, ← hcard_l]; exact hC_lam
  have hWork := connChipLocal_map_work hV ht_cap ht_act ht_int hOk_t
    (fun e he => hC_sub (List.mem_toFinset.mpr he))
  have hSumC_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ C.T * C.r := by
    rw [hWork.1]
    exact hWork.2.1.trans (Nat.mul_le_mul_right C.r hC_len_le)
  have hChildSpace_le : childSpace ≤ C.childMaxSpace := by
    have hv_le : S_child.capV ≤ C.r * C_loc.length := by
      rw [hSc_capV]
      have h1 : (E_t.S.toHGraph.edgeVerts C_loc.toFinset).card ≤
          (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum := by
        have hbi : E_t.S.toHGraph.edgeVerts C_loc.toFinset =
            C_loc.toFinset.biUnion (fun e => E_t.S.toHGraph.inc e) := rfl
        rw [hbi]
        calc (C_loc.toFinset.biUnion fun e => E_t.S.toHGraph.inc e).card
            ≤ ∑ e ∈ C_loc.toFinset, (E_t.S.toHGraph.inc e).card := Finset.card_biUnion_le
          _ = (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum :=
            List.sum_toFinset _ hC_nd
      have h2 := hWork.2.1
      rw [Nat.mul_comm] at h2; exact h1.trans h2
    have hsp := connChipCopy_space_le hv_le
    have hmon : 50 * (C.r + 1) * (C_loc.length + 1) ≤ 50 * (C.r + 1) * (C.T + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hC_len_le 1)
    exact hsp.trans hmon
  have hQ'_len : Q'.length = st.Q.length + C_loc.length + 2 := by
    have htk : (mapOut'.take C_loc.length).length = C_loc.length := by
      rw [List.length_take, hMapLen', Nat.min_eq_left hC_len_le]
    simp only [Q', List.length_append, List.length_singleton, List.length_map, htk]
    wr_omega
  have hBudget_lt : connChipQueueBudget Q'.length (C.m - (st.splitsDone + 1)) C.T <
      connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T := by
    have hsub_eq : C.m - (st.splitsDone + 1) = (C.m - st.splitsDone) - 1 := by wr_omega
    rw [hsub_eq]
    exact connChipQueueBudget_split (by wr_omega) (by wr_omega)
  have hRevLen' : reverse'.length = st.S.hg.capE := by
    simp only [reverse', List.length_set, connChipSplitInversePrefix_length, hI.hRevLen]
  have hDWL' : S'.AllIntSepDWL C.G0 hVA'.1 (max C.kB C.r) :=
    hI.hDWL.split hI.hVA hSplit hVA'.1 hCar_dwl hCar_lam
  have hQ' : S'.ConnChipQueueCovered C.s (C.kB + 1) Q' := by
    have hCov := hI.hQ.split_update hI.hVA hSplit hVA'.1 (by wr_omega) hCar_dwl
    dsimp only at hCov
    have hQeq : st.Q ++ [(t, pArena)] ++ (mapOut'.take C_ar.length ++ [cArena]).map (fun e => (tC, e)) = Q' := by
      simp only [Q', hCar_len, List.map_append, List.map_singleton, List.append_assoc]
    rwa [hQeq] at hCov
  have hRemSplit : C.m - st.splitsDone = (C.m - (st.splitsDone + 1)) + 1 := by wr_omega
  have hLocals' : ∀ u < S'.nodeNext, S'.nActive.getD u 0 = 1 → S'.nIsLeaf.getD u 0 = 0 →
      (locals' u).Ok S' w C.s (C.kB + 1) C.r C.m
        (st.descTable.set tC st.localPtr) (st.fwdTable.set tC st.fwdPtr) reverse' u := by
    intro u hu ha hl
    have htC_cap : tC < st.S.capN := by have := hI.hRemCapN; wr_omega
    have hChildF'_len : childF'.length = 2 * (C_loc.length + 1) := by
      simp only [childF', childF0, List.length_set, List.length_append, List.length_take,
        List.length_drop, List.length_replicate, hMapLen']
      rw [Nat.min_eq_left hC_len_le]; wr_omega
    have hParentF'_len : parentF'.length = E_t.S.capE := by
      simp only [parentF', List.length_set]; exact hOk_t.hF_len
    have hcompl_eq : (E_t.S.toHGraph.edges \ C_loc.toFinset).card =
        ((st.locals t).S.toHGraph.compl C_loc.toFinset).card := rfl
    have hcompl_ge2 : 2 ≤ (E_t.S.toHGraph.edges \ C_loc.toFinset).card := by
      rw [hcompl_eq]; exact hC_compl_ge2
    have hsd : (E_t.S.toHGraph.edges \ C_loc.toFinset).card + C_loc.length = E_t.S.numEdges := by
      have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
      rw [List.toFinset_card_of_nodup hC_nd, ← hOk_t.hV.numEdges_eq] at h1
      exact h1
    have hAlloc_c : C_loc.length + 1 ≤ C.m + 1 := by
      have hb : E_t.S.numEdges + E_t.done ≤ E_t.allocated := hOk_t.hBudget
      have ha_le : E_t.allocated ≤ C.m + 1 := hOk_t.hAlloc_le
      wr_omega
    have hDone_lt : E_t.done < E_t.allocated :=
      connChipLocal_done_lt_allocated hOk_t.hBudget (by
        have hsd' : (E_t.S.toHGraph.edges \ C_loc.toFinset).card + C_loc.length = (st.locals t).S.numEdges := hsd
        wr_omega)
    by_cases huC : u = tC
    · -- New child node `tC = st.S.nodeNext`!
      subst huC
      simp only [locals', Function.update_self, E_child']
      have hChildLbl := connChipChild_forward_labels (parentLocal := eNew) (D := childF0) (R := st.reverse)
        hV hSplit (by wr_omega)
        (by rw [hCar_len]; simp only [childF0, List.length_replicate]; wr_omega)
        (by rw [hCapE', hI.hRevLen])
        (by rw [hCar_len]; exact hSc_edges)
      dsimp only at hChildLbl
      have hvLen_eq : vLen_c = (E_t.S.toHGraph.edgeVerts C_loc.toFinset).card :=
        hSc_vLen.trans hSc_capV
      have hChildInc := connChipChild_incidence_labels (D := childF0) hI.hVA
        (tN := ⟨t, ht_cap, ht_act⟩) (by
          by_contra hlt
          have := (hV.leaf_flag ⟨t, ht_cap, ht_act⟩).1.mpr (by wr_omega)
          change st.S.nIsLeaf.getD t 0 = 1 at this; wr_omega)
        hSplit hOk_t.hEdges hOk_t.hEdgeInj hOk_t.hVM hOk_t.hInc hC_sub rfl
        (by wr_omega) (by rw [hCar_len]; simp only [childF0, List.length_replicate]; wr_omega) hSc_edges
        (hvLen_eq ▸ hSc_vNd) (hvLen_eq ▸ hSc_vSet) (hvLen_eq ▸ hSc_vLen_le)
        hSc_inc_old hSc_inc_bd (fun e he j hj => hvLen_eq ▸ hSc_verts_lt e he j hj)
      dsimp only at hChildInc
      have hSc_num : S_child.numEdges = C_loc.length + 1 := by
        rw [hSc_valid.numEdges_eq, hSc_edges, Finset.card_range]
      have hSc_tot : S_child.totalInc ≤ C.r * (C_loc.length + 1) := by
        have h1 : S_child.totalInc = ∑ e ∈ S_child.toHGraph.edges, (S_child.toHGraph.inc e).card :=
          hSc_valid.totalInc_eq
        rw [h1]
        calc ∑ e ∈ S_child.toHGraph.edges, (S_child.toHGraph.inc e).card
            ≤ ∑ _e ∈ S_child.toHGraph.edges, C.r := Finset.sum_le_sum fun e he =>
              (Finset.le_sup (f := fun f => (S_child.toHGraph.inc f).card) he).trans hSc_rank
          _ = S_child.toHGraph.edges.card * C.r := by simp
          _ = C.r * (C_loc.length + 1) := by rw [hSc_edges, Finset.card_range, Nat.mul_comm]
      have hSc_deg : ∀ v < S_child.capV, S_child.vDeg.getD v 0 ≤ C_loc.length + 1 := fun v hv => by
        rw [hSc_valid.vDeg_eq_card_incEdges hv]
        calc (S_child.toHGraph.incEdges v).card
            ≤ S_child.toHGraph.edges.card := Finset.card_filter_le _ _
          _ = C_loc.length + 1 := by rw [hSc_edges, Finset.card_range]
      refine {
        hDescTab := by dsimp only; exact hg_getD_set_self (by rw [hI.hDescLen]; wr_omega)
        hFwdTab := by dsimp only; exact hg_getD_set_self (by rw [hI.hFwdLen]; wr_omega)
        hV := hSc_valid
        hUnbr := hSc_unbr
        hRank := hSc_rank
        hAlloc_le := hAlloc_c
        hCapE := hSc_capE
        hCapI := hSc_capI
        hEdgeNext := by dsimp only; wr_omega
        hIncNext := by
          dsimp only
          have hb := connChipChild_initial_inc_bound hC_sub hOk_t.hRank hC_lam hSc_incNext
          wr_omega
        hBudget := by dsimp only; wr_omega
        hF_len := by dsimp only; rw [hChildF'_len, hSc_capE]
        hEdges := by dsimp only; simpa only [hCar_len] using hChildLbl.1
        hEdgeInj := by dsimp only; simpa only [hCar_len] using hChildLbl.2.1
        hVM := hChildInc.1
        hInc := by dsimp only; simpa only [hCar_len] using hChildInc.2
        hRev := by dsimp only; simpa only [hCar_len] using hChildLbl.2.2
        hAddrs := by
          dsimp only
          exact mkHGLayout_fullAddrs rfl hSc_capE hSc_capI (by
            have h1 := hI.hLocalTank; have h2 := hI.hLocalAddr
            have h3 : childSpace ≤ st.localRem := hChildSpace_le.trans (by
              have : C.childMaxSpace ≤ (C.m - st.splitsDone) * C.childMaxSpace :=
                Nat.le_mul_of_pos_left _ (by wr_omega)
              wr_omega)
            wr_omega)
        hFwdAddr := by
          dsimp only
          have h1 := hI.hFwdTank; have h2 := hI.hFwdAddr
          have h3 : 2 * (C_loc.length + 1) ≤ st.fwdRem := by
            have : 2 * (C.T + 1) ≤ (C.m - st.splitsDone) * (2 * (C.T + 1)) :=
              Nat.le_mul_of_pos_left _ (by wr_omega)
            wr_omega
          rw [hChildF'_len]; wr_omega
        hFitNum := by dsimp only; have := hS.hT_fit; wr_omega
        hFitInc := by
          dsimp only
          have := hS.hTr_fit
          have hle1 : C.r * (C_loc.length + 1) ≤ C.r * (C.T + 1) :=
            Nat.mul_le_mul_left _ (by wr_omega)
          have hle2 : C.r ≤ C.r * (C.T + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
          have h2 : 2 * C.r * (C.T + 1) = C.r * (C.T + 1) + C.r * (C.T + 1) := by ring
          wr_omega
        hFitDeg := by dsimp only; intro v hv; have := hSc_deg v hv; have := hS.hT_fit; wr_omega
      }
    · by_cases hut : u = t
      · -- Contracted parent node `t`!
        subst u
        have hne_t : t ≠ tC := by wr_omega
        simp only [locals', Function.update_of_ne hne_t, Function.update_self, E_par']
        have hParIdx : eNew < E_t.F.length := by
          rw [hOk_t.hF_len, hOk_t.hCapE, hSp_eNew, hOk_t.hEdgeNext]
          exact connChipLocal_edge_room hDone_lt
        have hParFwd := connChipParent_forward_labels hV hSplit hOk_t.hEdges hOk_t.hEdgeInj
          hC_sub hCar_finset hSp_notMem hParIdx hSp_edges
        dsimp only at hParFwd
        have hParInc := connChipParent_incidence_labels hI.hVA
          (tN := ⟨t, ht_cap, ht_act⟩) (by
            by_contra hlt
            have := (hV.leaf_flag ⟨t, ht_cap, ht_act⟩).1.mpr (by wr_omega)
            change st.S.nIsLeaf.getD t 0 = 1 at this; wr_omega)
          hSplit hOk_t.hEdges hOk_t.hEdgeInj hOk_t.hVM hOk_t.hInc
          hC_sub hCar_finset hSp_notMem hParIdx hSp_edges hSp_inc_new hSp_inc_old
        dsimp only at hParInc
        have hParRev := connChipParent_reverse_labels hV hSplit (by wr_omega)
          (by rw [hCapE', hI.hRevLen]) hOk_t.hEdges hOk_t.hEdgeInj hOk_t.hRev
          hC_sub hCar_finset hSp_notMem hParIdx hSp_edges
        dsimp only at hParRev
        have hAddrs_par : E_t.L.FullAddrs w S_par := by
          have hA := hOk_t.hAddrs
          unfold HGLayout.FullAddrs at hA ⊢
          rw [hSp_capV, hSp_capE, hSp_capI]; exact hA
        have hSp_numEdges' : S_par.numEdges + C_loc.length = E_t.S.numEdges + 1 := hSp_numEdges
        have hSp_eNext' : S_par.edgeNext = E_t.S.edgeNext + 1 := hSp_eNext
        have hSp_incNext' : S_par.incNext = E_t.S.incNext + E_t.S.toHGraph.lam C_loc.toFinset := hSp_incNext
        have hSp_tot_fit : S_par.totalInc + C.r + 1 < 2 ^ w := by
          have h1 : S_par.totalInc = ∑ e ∈ S_par.toHGraph.edges, (S_par.toHGraph.inc e).card :=
            hSp_valid.totalInc_eq
          have hle : S_par.totalInc ≤ C.r * S_par.numEdges := by
            rw [h1, hSp_valid.numEdges_eq]
            calc ∑ e ∈ S_par.toHGraph.edges, (S_par.toHGraph.inc e).card
                ≤ ∑ _e ∈ S_par.toHGraph.edges, C.r := Finset.sum_le_sum fun e he =>
                  (Finset.le_sup (f := fun f => (S_par.toHGraph.inc f).card) he).trans hSp_rank
              _ = S_par.toHGraph.edges.card * C.r := by simp
              _ = C.r * S_par.toHGraph.edges.card := Nat.mul_comm _ _
          have hsz := hS.hSize_fit
          have hT1 : 1 ≤ C.T := by
            unfold ConnChipCfg.T
            have := one_le_pow₀ (n := C.r) (show 1 ≤ C.s + 1 by wr_omega); wr_omega
          have hr_le : C.r ≤ C.T * C.r := Nat.le_mul_of_pos_left _ hT1
          have hnum_m : S_par.numEdges ≤ C.m + 1 := by
            have hb : E_t.S.numEdges + E_t.done ≤ E_t.allocated := hOk_t.hBudget
            have ha_le : E_t.allocated ≤ C.m + 1 := hOk_t.hAlloc_le
            wr_omega
          have hmul_m : C.r * S_par.numEdges ≤ C.r * (C.m + 1) := Nat.mul_le_mul_left _ hnum_m
          have hcm2 : C.r * (C.m + 1) ≤ (C.r + 1) * (C.m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
          wr_omega
        have hSp_deg_fit : ∀ v < S_par.capV, S_par.vDeg.getD v 0 + 2 < 2 ^ w := fun v hv => by
          rw [hSp_valid.vDeg_eq_card_incEdges hv]
          have hle : (S_par.toHGraph.incEdges v).card ≤ S_par.numEdges := by
            rw [hSp_valid.numEdges_eq]; exact Finset.card_filter_le _ _
          have hfn : E_t.S.numEdges + 1 < 2 ^ w := hOk_t.hFitNum
          wr_omega
        refine {
          hDescTab := by dsimp only; exact (hg_getD_set_ne (Ne.symm hne_t)).trans hOk_t.hDescTab
          hFwdTab := by dsimp only; exact (hg_getD_set_ne (Ne.symm hne_t)).trans hOk_t.hFwdTab
          hV := hSp_valid
          hUnbr := hSp_unbr
          hRank := hSp_rank
          hAlloc_le := hOk_t.hAlloc_le
          hCapE := hSp_capE.trans hOk_t.hCapE
          hCapI := hSp_capI.trans hOk_t.hCapI
          hEdgeNext := by
            dsimp only
            have hen : E_t.S.edgeNext = E_t.allocated + E_t.done := hOk_t.hEdgeNext
            wr_omega
          hIncNext := by
            dsimp only
            exact connChipLocal_inc_step hOk_t.hIncNext hSp_incNext' hC_lam
          hBudget := by
            dsimp only
            exact connChipLocal_edge_count_step hOk_t.hBudget hSp_numEdges' hC_ge2
          hF_len := by dsimp only; rw [hParentF'_len, hSp_capE]
          hEdges := hParFwd.1
          hEdgeInj := hParFwd.2
          hVM := hParInc.1
          hInc := hParInc.2
          hRev := by dsimp only; simpa only [hCar_len] using hParRev
          hAddrs := hAddrs_par
          hFwdAddr := by dsimp only; rw [hParentF'_len, ← hOk_t.hF_len]; exact hOk_t.hFwdAddr
          hFitNum := by
            dsimp only
            have hfn : E_t.S.numEdges + 1 < 2 ^ w := hOk_t.hFitNum
            wr_omega
          hFitInc := hSp_tot_fit
          hFitDeg := hSp_deg_fit
        }
      · -- Untouched active internal node `u ∉ {t, tC}`!
        have hu_old : u < st.S.nodeNext := by wr_omega
        have hu_cap : u < st.S.capN := lt_of_lt_of_le hu_old hV.nodeNext_le
        have ha_old : st.S.nActive.getD u 0 = 1 := by rwa [hSplit.nActive_other u huC] at ha
        have hl_old : st.S.nIsLeaf.getD u 0 = 0 := by rwa [hSplit.nIsLeaf_other u huC] at hl
        have hOk_u := hI.hLocals u hu_old ha_old hl_old
        have hOther := connChipSplit_other_labels (parentLocal := eNew) (R := st.reverse)
          hV hSplit (by wr_omega) hu_cap ha_old hl_old hut
        simp only [locals', Function.update_of_ne huC, Function.update_of_ne hut]
        refine ⟨(hg_getD_set_ne (Ne.symm huC)).trans hOk_u.hDescTab,
          (hg_getD_set_ne (Ne.symm huC)).trans hOk_u.hFwdTab,
          hOk_u.hV, hOk_u.hUnbr, hOk_u.hRank, hOk_u.hAlloc_le, hOk_u.hCapE, hOk_u.hCapI,
          hOk_u.hEdgeNext, hOk_u.hIncNext, hOk_u.hBudget, hOk_u.hF_len,
          hOk_u.hEdges.trans hOther.1.symm, hOk_u.hEdgeInj, hOk_u.hVM,
          fun e he => by
            have heT : (st.locals u).F.getD e 0 ∈ st.S.torsoEdgeSet u :=
              hOk_u.hEdges ▸ Finset.mem_image_of_mem _ he
            exact (hOk_u.hInc e he).trans (hOther.2.1 _ heT).symm,
          fun e he => by
            have heT : (st.locals u).F.getD e 0 ∈ st.S.torsoEdgeSet u :=
              hOk_u.hEdges ▸ Finset.mem_image_of_mem _ he
            simpa only [reverse', hCar_len] using (hOther.2.2 _ heT).trans (hOk_u.hRev e he),
          hOk_u.hAddrs, hOk_u.hFwdAddr, hOk_u.hFitNum, hOk_u.hFitInc, hOk_u.hFitDeg⟩
  refine ⟨⟨hVA', hDWL', hQ',
    by dsimp only; have := hI.hSplits_eq; wr_omega,
    by dsimp only; have := hI.hTe_eq; wr_omega,
    by dsimp only; rw [isSplitState_internals_card hV hSplit hVA'.1, hI.hIntCard]; wr_omega,
    by dsimp only; wr_omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hAddrsS',
    by dsimp only; simp [hI.hDescLen, hSplit.capN_eq],
    by dsimp only; simp [hI.hFwdLen, hSplit.capN_eq],
    by dsimp only; rw [hRevLen', hCapE'],
    by dsimp only; rw [hSplit.capN_eq]; exact hI.hDescAddr,
    by dsimp only; rw [hSplit.capN_eq]; exact hI.hFwdTabAddr,
    by dsimp only; rw [hCapE']; exact hI.hRevAddr,
    hLocals', ?_, ?_, ?_, ?_, ?_, ?_,
    hcArLen', hvOutLen', hbdOutLen', hgBdOutLen', htouchedLen', hMapLen',
    by dsimp only; rw [hSplit.capVG_eq]; exact hI.hCapVG⟩, hBudget_lt⟩
  · -- hQUsed
    dsimp only
    have h1 := hI.hQUsed
    have hmul : (C.T + 2) * (st.splitsDone + 1) = (C.T + 2) * st.splitsDone + (C.T + 2) := by ring
    wr_omega
  · -- hRemCapN
    dsimp only; have := hI.hRemCapN; rw [hSplit.capN_eq]; wr_omega
  · -- hRemCapTE
    dsimp only; have := hI.hRemCapTE; rw [hSplit.capTE_eq]; wr_omega
  · -- hRemCapA
    dsimp only; have := hI.hRemCapA; rw [hSplit.capA_eq]
    have hmul : (C.m - st.splitsDone) * (C.T * C.r) = (C.m - (st.splitsDone + 1)) * (C.T * C.r) + C.T * C.r := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    wr_omega
  · -- hRemCapV
    dsimp only; have := hI.hRemCapV; rw [hCapV']
    have hmul : (C.m - st.splitsDone) * (2 * C.T * C.r) =
        (C.m - (st.splitsDone + 1)) * (2 * C.T * C.r) + 2 * C.T * C.r := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    have hassoc : 2 * C.T * C.r = 2 * (C.T * C.r) := by ring
    wr_omega
  · -- hRemCapE
    dsimp only; have := hI.hRemCapE; rw [hCapE']
    have hmul : (C.m - st.splitsDone) * (C.T + 2) =
        (C.m - (st.splitsDone + 1)) * (C.T + 2) + (C.T + 2) := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    wr_omega
  · -- hRemCapI
    dsimp only; have := hI.hRemCapI; rw [hCapI']
    have hmul : (C.m - st.splitsDone) * (3 * C.T * C.r) =
        (C.m - (st.splitsDone + 1)) * (3 * C.T * C.r) + 3 * C.T * C.r := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    have hassoc : 3 * C.T * C.r = 3 * (C.T * C.r) := by ring
    wr_omega
  · -- hCapFit
    dsimp only; rw [hSplit.capN_eq, hSplit.capTE_eq, hSplit.capA_eq, hCapV']; exact hI.hCapFit
  · -- hRemNumE
    dsimp only; have := hI.hRemNumE; wr_omega
  · -- hRemTotI
    dsimp only; have := hI.hRemTotI
    have hmul : (C.m - st.splitsDone) * (3 * C.T * C.r) =
        (C.m - (st.splitsDone + 1)) * (3 * C.T * C.r) + 3 * C.T * C.r := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    have hT1 : 1 ≤ C.T := by
      unfold ConnChipCfg.T
      have := one_le_pow₀ (n := C.r) (show 1 ≤ C.s + 1 by wr_omega); wr_omega
    have h2r : 2 * C.r ≤ 3 * C.T * C.r := by
      have : 2 * C.r ≤ 2 * (C.T * C.r) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hT1)
      have : 2 * (C.T * C.r) ≤ 3 * C.T * C.r := by
        have h3 : 3 * C.T * C.r = 3 * (C.T * C.r) := by ring
        wr_omega
      wr_omega
    wr_omega
  · -- hRemDeg
    dsimp only; intro lv hlv
    rw [hCapV'] at hlv
    have h1 := hI.hRemDeg lv hlv
    have h2 := hVDeg' lv hlv
    have hmul : (C.m - st.splitsDone) * (C.T + 2) =
        (C.m - (st.splitsDone + 1)) * (C.T + 2) + (C.T + 2) := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    wr_omega
  · -- hSeedTank
    dsimp only; have h1 := hI.hSeedTank
    have hmul : (connChipQueueBudget Q'.length (C.m - (st.splitsDone + 1)) C.T + 1) *
        connChipSeedStride C.s C.kB C.r ≤
        connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T *
        connChipSeedStride C.s C.kB C.r :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hBudget_lt)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    wr_omega
  · -- hSeedAddr
    dsimp only; have := hI.hSeedAddr; wr_omega
  · -- hLocalTank
    dsimp only; have h1 := hI.hLocalTank
    have hmul : (C.m - st.splitsDone) * C.childMaxSpace =
        (C.m - (st.splitsDone + 1)) * C.childMaxSpace + C.childMaxSpace := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    wr_omega
  · -- hLocalAddr
    dsimp only; have h1 := hI.hLocalTank; have h2 := hI.hLocalAddr
    have h3 : childSpace ≤ st.localRem := hChildSpace_le.trans (by
      have : C.childMaxSpace ≤ (C.m - st.splitsDone) * C.childMaxSpace :=
        Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega)
    wr_omega
  · -- hFwdTank
    dsimp only; have h1 := hI.hFwdTank
    have hmul : (C.m - st.splitsDone) * (2 * (C.T + 1)) =
        (C.m - (st.splitsDone + 1)) * (2 * (C.T + 1)) + 2 * (C.T + 1) := by
      rw [hRemSplit, Nat.add_mul, Nat.one_mul]
    wr_omega
  · -- hFwdAddr
    dsimp only; have h1 := hI.hFwdTank; have h2 := hI.hFwdAddr
    have h3 : 2 * (C_loc.length + 1) ≤ st.fwdRem := by
      have : 2 * (C.T + 1) ≤ (C.m - st.splitsDone) * (2 * (C.T + 1)) :=
        Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega
    wr_omega

end MinorDecomp
