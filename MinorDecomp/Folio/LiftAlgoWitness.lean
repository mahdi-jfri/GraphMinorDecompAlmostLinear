module

public import MinorDecomp.Folio.LiftAlgoPhase1
public import MinorDecomp.Folio.LiftAlgoEmit
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Full Single-Witness Lifting (`LiftAlgoWitness`, Lemma 14.2)

Composes Phase 1 (`liftWitnessPhase1Prog`), the used-piece lifting loop (`liftUsedPiecesLoopProg`),
and Phase 2 CSR-build + trimmed-witness emission (`emitTrimmedWitnessProg`) to lift one witness
`W_J` of `R_J` in `(J, X_J)` into a valid witness `W_G` of `R_J` in `(G, X_G)` (**Lemma 14.2**,
Section 14), making **strictly ONE** local table lookup per used piece and
**ZERO** reads on unused pieces.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure Phase 2 bridge (`phase2_glued_data`) -/

private lemma branchTreeGraph_eq_of_toFinset_eq {G : Graph} {E₁ E₂ : List ℕ}
    (h : E₁.toFinset = E₂.toFinset) :
    branchTreeGraph G E₁ = branchTreeGraph G E₂ := by
  ext u v
  simp only [branchTreeGraph]
  constructor <;> rintro ⟨hne, eid, heid, hlt, hj⟩ <;> refine ⟨hne, eid, ?_, hlt, hj⟩
  · exact List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr heid)
  · exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr heid)

/-- Pure bridge from Phase 1 (`LiftPhase1Post`) + used-piece loop (`UsedLoopInv` at
`usedList.length`) to both the `emitTrimmedWitnessSpec` precondition and the validity
`W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J` of the emitted trimmed witness. -/
theorem phase2_glued_data {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ} {usedList : List ℕ}
    {seenV0 seenV1 : List ℕ} {bPairs0 ePairs0 bPairs1 ePairs1 : List (ℕ × ℕ)}
    {lJoin0 lJoin1 : List ℕ} {eCap : ℕ}
    (hXJ_lt : ∀ v ∈ X_J, v < gl.uList.length)
    (hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    (hP1 : LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV0 bPairs0 ePairs0 lJoin0)
    (hU : UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap
      usedList.length seenV1 bPairs1 ePairs1 lJoin1) :
    (∀ p ∈ bPairs1, p.1 < R_J.graph.n) ∧
    (∀ p ∈ ePairs1, p.1 < R_J.graph.n) ∧
    bPairs1.length ≤ gl.G.n ∧
    ePairs1.length ≤ eCap ∧
    lJoin1.length = R_J.graph.m ∧
    (∀ u < R_J.graph.n,
      (adjOf bPairs1 u).Nodup ∧ 0 < (adjOf bPairs1 u).length ∧
      (∀ v ∈ adjOf bPairs1 u, v < gl.G.n) ∧
      (∀ eid ∈ adjOf ePairs1 u, eid < gl.G.m) ∧
      ((branchTreeGraph gl.G (adjOf ePairs1 u)).induce ((adjOf bPairs1 u).toFinset : Set ℕ)).Connected) ∧
    (∀ W_G : RowWitness,
      W_G.branches = (List.range R_J.graph.n).map (adjOf bPairs1) →
      W_G.branchTrees.length = R_J.graph.n →
      W_G.joinEdges = lJoin1 →
      (∀ u < R_J.graph.n,
        let T := W_G.branchTrees.getD u []
        T.length = (adjOf bPairs1 u).length - 1 ∧ T.Nodup ∧ (∀ eid ∈ T, eid ∈ adjOf ePairs1 u) ∧
        (∀ eid ∈ T, eid < gl.G.m ∧ (gl.G.edges.getD eid (0, 0)).1 ∈ (adjOf bPairs1 u).toFinset ∧
          (gl.G.edges.getD eid (0, 0)).2 ∈ (adjOf bPairs1 u).toFinset) ∧
        ((branchTreeGraph gl.G T).induce ((adjOf bPairs1 u).toFinset : Set ℕ)).IsTree) →
      W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J) := by
  classical
  obtain ⟨hSc, _, _, hUnused, _, hb0_mem, hb0_cov, _, he0_iff, _, hlj0_ctx, _, _, _⟩ := hP1
  obtain ⟨hseen1, heCap1, hlj1_len, parts, partBr, padPorts, R_i, W_i,
    hValid_u, hb0_sub, hb1_mem, hb1_cov, he1_iff, hlj1_out, hlj1_in⟩ := hU
  rw [List.take_length] at hValid_u hb1_mem hb1_cov he1_iff hlj1_out hlj1_in
  rw [List.drop_length] at heCap1
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at heCap1
  wr_set used : Finset (Fin gl.c) := Finset.univ.filter fun fi => fi.1 ∈ usedList
  have hmem_used : ∀ fi : Fin gl.c, fi ∈ used ↔ fi.1 ∈ usedList := fun fi => by simp [used]
  let parts' : Fin gl.c → List (List ℕ) := fun fi => if fi ∈ used then parts fi else trivParts gl.CG R_J W_J fi
  let partBr' : Fin gl.c → List ℕ := fun fi => if fi ∈ used then partBr fi else trivPartBranch gl.CG R_J W_J fi
  let padPorts' : Fin gl.c → List ℕ := fun fi => if fi ∈ used then padPorts fi else trivPadPorts gl.CG R_J W_J fi
  let R_i' : Fin gl.c → ConcreteRow := fun fi => if fi ∈ used then R_i fi else trivLocalRow gl.CG R_J W_J fi
  let W_i' : Fin gl.c → RowWitness := fun fi => if fi ∈ used then W_i fi else trivLocalWitness gl.CG R_J W_J fi
  have hL : ∀ fi : Fin gl.c,
      gl.CG.IsLocalPieceRow X_J R_J W_J fi (parts' fi) (partBr' fi) (padPorts' fi) (R_i' fi) := by
    intro fi; by_cases hfi : fi ∈ used
    · simp only [parts', partBr', padPorts', R_i', hfi, ↓reduceIte]
      exact (hValid_u fi ((hmem_used fi).mp hfi)).1
    · simp only [parts', partBr', padPorts', R_i', hfi, ↓reduceIte]
      exact triv_isLocalPieceRow gl.CG hWJ (hUnused fi (by rwa [← hmem_used fi]))
  have hWi : ∀ fi : Fin gl.c,
      (W_i' fi).IsValid (gl.CG.origPiece fi) (List.range (gl.CG.ports fi).length) (R_i' fi) := by
    intro fi; by_cases hfi : fi ∈ used
    · simp only [R_i', W_i', hfi, ↓reduceIte]
      exact (hValid_u fi ((hmem_used fi).mp hfi)).2
    · simp only [R_i', W_i', hfi, ↓reduceIte]
      exact triv_witness_isValid gl.CG fi
  obtain ⟨hB_props, hB_disj, _⟩ := gl.CG.gluedBranch_properties hXJ_lt hRJ hWJ hL hWi
  have hUsedEq : ∀ u < R_J.graph.n,
      gl.CG.gluedBranchVerts W_J parts' partBr' W_i' u =
        (((W_J.branches.getD u []).filter fun v => v < gl.uList.length).map fun v => gl.uList.getD v 0).toFinset ∪
        used.biUnion (fun fi =>
          ((Finset.range (parts' fi).length).filter fun idx => (partBr' fi).getD idx 0 = u).biUnion fun idx =>
            ((W_i' fi).branches.getD idx []).toFinset.image (gl.CG.origVert fi)) ∧
      gl.CG.gluedBranchEdges W_J parts' partBr' W_i' u =
        (((W_J.branchTrees.getD u []).filter fun eid => gl.CG.eSup eid == 0).map gl.CG.eOrigId).toFinset ∪
        used.biUnion (fun fi =>
          ((Finset.range (parts' fi).length).filter fun idx => (partBr' fi).getD idx 0 = u).biUnion fun idx =>
            ((W_i' fi).branchTrees.getD idx []).toFinset.image (gl.CG.origEdge fi)) :=
    fun u hu => gluedBranch_eq_used_only gl.CG hWJ used (fun fi hfi => hUnused fi (by rwa [← hmem_used fi]))
      parts' partBr' W_i'
      (fun fi hfi => by simp [parts', hfi]) (fun fi hfi => by simp [partBr', hfi])
      (fun fi hfi => by simp [W_i', hfi]) hu
  have hbPairs_sound : ∀ p ∈ bPairs1,
      p.1 < R_J.graph.n ∧ p.2 ∈ gl.CG.gluedBranchVerts W_J parts' partBr' W_i' p.1 := by
    intro p hp
    rcases hb1_mem p hp with hp0 | ⟨fi, hfi, idx, hidx, z, hz, rfl⟩
    · obtain ⟨u, hu, v, hv, hvu, rfl⟩ := hb0_mem p hp0
      refine ⟨hu, ?_⟩
      rw [(hUsedEq u hu).1]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩, rfl⟩))
    · have hfi_u : fi ∈ used := (hmem_used fi).mpr hfi
      have hloc_fi := (hValid_u fi hfi).1
      have hu : (partBr fi).getD idx 0 < R_J.graph.n := hloc_fi.partBranch_lt idx hidx
      refine ⟨hu, ?_⟩
      rw [(hUsedEq _ hu).1]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨fi, hfi_u,
        Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [parts', hfi_u] using hidx),
          by simp [partBr', hfi_u]⟩,
          Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr (by simpa [W_i', hfi_u] using hz), rfl⟩⟩⟩)
  have hB_set : ∀ u < R_J.graph.n,
      (adjOf bPairs1 u).toFinset = gl.CG.gluedBranchVerts W_J parts' partBr' W_i' u := by
    intro u hu
    ext v
    simp only [adjOf, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hp, rfl⟩, rfl⟩
      exact (hbPairs_sound (a, b) hp).2
    · intro hv
      have hcov : v ∈ bPairs1.map Prod.snd := by
        rw [(hUsedEq u hu).1, Finset.mem_union] at hv
        rcases hv with hctx | hpi
        · obtain ⟨vJ, hvJ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hctx)
          obtain ⟨hvJ_in, hvJ_u⟩ := List.mem_filter.mp hvJ
          obtain ⟨p, hp0, hp2⟩ := List.mem_map.mp (hb0_cov u hu vJ hvJ_in (of_decide_eq_true hvJ_u))
          exact List.mem_map.mpr ⟨p, hb0_sub p hp0, hp2⟩
        · obtain ⟨fi, hfi_u, hbi⟩ := Finset.mem_biUnion.mp hpi
          obtain ⟨idx, hidx_f, him⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨hidx_r, _⟩ := Finset.mem_filter.mp hidx_f
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp him
          have hfi : fi.1 ∈ usedList := (hmem_used fi).mp hfi_u
          have hidx : idx < (parts fi).length := by simpa [parts', hfi_u] using Finset.mem_range.mp hidx_r
          have hz' : z ∈ (W_i fi).branches.getD idx [] := by simpa [W_i', hfi_u] using List.mem_toFinset.mp hz
          exact hb1_cov fi hfi idx hidx z hz'
      obtain ⟨⟨u', v'⟩, hp, hvEq⟩ := List.mem_map.mp hcov
      dsimp only at hvEq; subst hvEq
      obtain ⟨hu', hv_u'⟩ := hbPairs_sound (u', v') hp
      have huEq : u' = u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj u' hu' u hu hne) hv_u' hv
      subst huEq
      exact ⟨(u', v'), ⟨hp, rfl⟩, rfl⟩
  have hePairs_sound : ∀ p ∈ ePairs1,
      p.1 < R_J.graph.n ∧ p.2 ∈ gl.CG.gluedBranchEdges W_J parts' partBr' W_i' p.1 := by
    intro p hp
    rcases (he1_iff p).mp hp with hp0 | ⟨fi, hfi, idx, hidx, e, he, rfl⟩
    · obtain ⟨u, hu, eid, heid, hsup0, rfl⟩ := (he0_iff p).mp hp0
      refine ⟨hu, ?_⟩
      rw [(hUsedEq u hu).2]
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨eid, List.mem_filter.mpr ⟨heid, by simp [hsup0]⟩, rfl⟩))
    · have hfi_u : fi ∈ used := (hmem_used fi).mpr hfi
      have hu : (partBr fi).getD idx 0 < R_J.graph.n := (hValid_u fi hfi).1.partBranch_lt idx hidx
      refine ⟨hu, ?_⟩
      rw [(hUsedEq _ hu).2]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨fi, hfi_u,
        Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [parts', hfi_u] using hidx),
          by simp [partBr', hfi_u]⟩,
          Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr (by simpa [W_i', hfi_u] using he), rfl⟩⟩⟩)
  have hE_set : ∀ u < R_J.graph.n,
      (adjOf ePairs1 u).toFinset = gl.CG.gluedBranchEdges W_J parts' partBr' W_i' u := by
    intro u hu
    ext eid
    simp only [adjOf, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hp, rfl⟩, rfl⟩
      exact (hePairs_sound (a, b) hp).2
    · intro heid
      rw [(hUsedEq u hu).2, Finset.mem_union] at heid
      rcases heid with hctx | hpi
      · obtain ⟨eJ, heJ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hctx)
        obtain ⟨heJ_in, hsup0⟩ := List.mem_filter.mp heJ
        refine ⟨(u, gl.CG.eOrigId eJ), ⟨(he1_iff _).mpr (Or.inl ((he0_iff _).mpr
          ⟨u, hu, eJ, heJ_in, beq_iff_eq.mp hsup0, rfl⟩)), rfl⟩, rfl⟩
      · obtain ⟨fi, hfi_u, hbi⟩ := Finset.mem_biUnion.mp hpi
        obtain ⟨idx, hidx_f, him⟩ := Finset.mem_biUnion.mp hbi
        obtain ⟨hidx_r, hpb⟩ := Finset.mem_filter.mp hidx_f
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp him
        have hfi : fi.1 ∈ usedList := (hmem_used fi).mp hfi_u
        have hidx : idx < (parts fi).length := by simpa [parts', hfi_u] using Finset.mem_range.mp hidx_r
        have hpb' : (partBr fi).getD idx 0 = u := by simpa [partBr', hfi_u] using hpb
        have he' : e ∈ (W_i fi).branchTrees.getD idx [] := by simpa [W_i', hfi_u] using List.mem_toFinset.mp he
        refine ⟨(u, gl.CG.origEdge fi e), ⟨(he1_iff _).mpr (Or.inr ⟨fi, hfi, idx, hidx, e, he', by rw [hpb']⟩), rfl⟩, rfl⟩
  have hBE : ∀ u < R_J.graph.n,
      (adjOf bPairs1 u).Nodup ∧ 0 < (adjOf bPairs1 u).length ∧
      (∀ v ∈ adjOf bPairs1 u, v < gl.G.n) ∧
      (∀ eid ∈ adjOf ePairs1 u, eid < gl.G.m) ∧
      ((branchTreeGraph gl.G (adjOf ePairs1 u)).induce ((adjOf bPairs1 u).toFinset : Set ℕ)).Connected := by
    intro u hu
    obtain ⟨hBlt, _, hEend, hConn⟩ := hB_props u hu
    have hnd : (adjOf bPairs1 u).Nodup :=
      (List.Sublist.map Prod.snd (List.filter_sublist)).nodup hseen1.2.1
    have hpos : 0 < (adjOf bPairs1 u).length := by
      obtain ⟨⟨v, hv⟩⟩ := hConn.nonempty
      have hv_in : v ∈ adjOf bPairs1 u := List.mem_toFinset.mp (hB_set u hu ▸ hv)
      exact List.length_pos_of_mem hv_in
    have hE_eq : (adjOf ePairs1 u).toFinset = (gl.CG.gluedBranchEdges W_J parts' partBr' W_i' u).toList.toFinset := by
      rw [hE_set u hu, Finset.toList_toFinset]
    refine ⟨hnd, hpos, fun v hv => hBlt v (hB_set u hu ▸ List.mem_toFinset.mpr hv),
      fun eid heid => (hEend eid (hE_set u hu ▸ List.mem_toFinset.mpr heid)).1, ?_⟩
    rw [branchTreeGraph_eq_of_toFinset_eq hE_eq, hB_set u hu]
    exact hConn
  refine ⟨fun p hp => (hbPairs_sound p hp).1, fun p hp => (hePairs_sound p hp).1,
    seenBPairsValid_len_le hseen1, heCap1, hlj1_len, hBE, ?_⟩
  intro W_G hbr_eq htr_len hjn_eq htrees
  have hbr_get : ∀ u < R_J.graph.n, W_G.branches.getD u [] = adjOf bPairs1 u := fun u hu => by
    rw [hbr_eq, List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
  refine gluedTrimmedWitness_isValid gl.CG hXJ_lt hRJ hWJ hL hWi W_G
    (by rw [hbr_eq, List.length_map, List.length_range]) htr_len (by rw [hjn_eq]; exact hlj1_len)
    (fun u hu => by rw [hbr_get u hu]; exact (hBE u hu).1)
    (fun u hu => by rw [hbr_get u hu]; exact hB_set u hu)
    (fun u hu => (htrees u hu).2.1)
    (fun u hu eid heid => by
      have := (htrees u hu).2.2.2.1 eid heid
      rwa [hbr_get u hu])
    (fun u hu => by
      have := (htrees u hu).2.2.2.2
      rwa [hbr_get u hu])
    ?_
  intro j
  constructor
  · intro hsup0
    rw [hjn_eq, hlj1_out j.1 j.2]
    · exact hlj0_ctx j.1 j.2 hsup0
    · intro fi _ hmem
      have := ((hSc.jn_mem fi j.1).mp hmem).2; wr_omega
  · intro fi hsup
    have hfi_u : fi ∈ used := by
      by_contra hnot
      exact (hUnused fi (by rwa [← hmem_used fi])).2.2 j hsup
    have hfi : fi.1 ∈ usedList := (hmem_used fi).mp hfi_u
    rw [hjn_eq]
    dsimp only [parts', partBr', R_i', W_i']
    have hR_eq : (if fi ∈ used then R_i fi else trivLocalRow gl.CG R_J W_J fi) = R_i fi := by simp [hfi_u]
    rw [hR_eq]
    simp only [hfi_u, ↓reduceIte]
    exact hlj1_in j fi hfi hsup

/-! ## Section 2: `liftWitnessPhase2EmitProg` (build `B`/`E` CSRs + `fill vIdx` + emit trimmed witness) -/

wram_def liftWitnessPhase2EmitProg (fillP buildCSRP emitTrimP : ℕ)
    (gPtr, gN, rN, rM, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
     bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr) {
  bLen := mem[bLenCell]
  eLen := mem[eLenCell]
  x := buildCSRP(bPairsPtr, rN, bLen, bOffPtr)
  x := buildCSRP(ePairsPtr, rN, eLen, eOffPtr)
  x := fillP(vIdxPtr, gN, gN)
  endP := emitTrimP(gPtr, rN, rM, bOffPtr, bOffPtr + rN + 1, eOffPtr, eOffPtr + rN + 1,
    lJoinPtr, vIdxPtr, outPtr, trimScr)
  return endP
}

def LiftPhase2EmitPre (w : ℕ) (G : Graph) (rN : ℕ) (bPairs ePairs : List (ℕ × ℕ))
    (lJoin : List ℕ) (eCap outCap : ℕ)
    (gPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr bOffPtr eOffPtr vIdxPtr outPtr trimScr : ℕ) : Prop :=
  G.IsValid ∧
  (∀ p ∈ bPairs, p.1 < rN) ∧ (∀ p ∈ ePairs, p.1 < rN) ∧
  bPairs.length ≤ G.n ∧ ePairs.length ≤ eCap ∧
  (∀ u < rN,
    (adjOf bPairs u).Nodup ∧ 0 < (adjOf bPairs u).length ∧
    (∀ v ∈ adjOf bPairs u, v < G.n) ∧
    (∀ eid ∈ adjOf ePairs u, eid < G.m) ∧
    ((branchTreeGraph G (adjOf ePairs u)).induce ((adjOf bPairs u).toFinset : Set ℕ)).Connected) ∧
  2 * (1 + rN + G.n) + (1 + lJoin.length) ≤ outCap ∧
  gPtr + G.encode.length < 2 ^ w ∧
  bPairsPtr + 2 * bPairs.length < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
  ePairsPtr + 2 * ePairs.length < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
  lJoinPtr + lJoin.length < 2 ^ w ∧
  bOffPtr + rN + 1 + G.n < 2 ^ w ∧ eOffPtr + rN + 1 + eCap < 2 ^ w ∧
  vIdxPtr + G.n < 2 ^ w ∧ outPtr + outCap < 2 ^ w ∧
  trimScr + trimBranchTreeScratch G.n eCap < 2 ^ w ∧
  G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
  rN + 1 + G.n + 2 < 2 ^ w ∧ rN + 1 + eCap + 2 < 2 ^ w ∧
  lJoin.length + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w

def liftWitnessPhase2EmitSpec (w : ℕ) :
    Spec (Graph × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, rN, bPairs, ePairs, lJoin, eCap, outCap) args =>
    ⨆ (gPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (bOffPtr : ℕ) (eOffPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (trimScr : ℕ),
    ⌜args = [gPtr, G.n, rN, lJoin.length, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr] ∧
      LiftPhase2EmitPre w G rN bPairs ePairs lJoin eCap outCap
        gPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr bOffPtr eOffPtr vIdxPtr outPtr trimScr⌝ *
    Assn.list gPtr G.encode *
    Assn.list bPairsPtr (edgeCells bPairs) *
    (bLenCell ↦ bPairs.length) *
    Assn.list ePairsPtr (edgeCells ePairs) *
    (eLenCell ↦ ePairs.length) *
    Assn.list lJoinPtr lJoin *
    Assn.block bOffPtr (rN + 1 + G.n) *
    Assn.block eOffPtr (rN + 1 + eCap) *
    Assn.block vIdxPtr G.n *
    Assn.block outPtr outCap *
    Assn.block trimScr (trimBranchTreeScratch G.n eCap)
  post := fun (G, rN, bPairs, ePairs, lJoin, eCap, outCap) args endP =>
    ⨆ (gPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (bOffPtr : ℕ) (eOffPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (trimScr : ℕ)
      (W_G : RowWitness),
    ⌜args = [gPtr, G.n, rN, lJoin.length, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr] ∧
      W_G.branches = (List.range rN).map (adjOf bPairs) ∧
      W_G.branchTrees.length = rN ∧
      W_G.joinEdges = lJoin ∧
      endP = outPtr + W_G.encode.length ∧
      W_G.encode.length ≤ outCap ∧
      (∀ u < rN,
        let T := W_G.branchTrees.getD u []
        T.length = (adjOf bPairs u).length - 1 ∧ T.Nodup ∧ (∀ eid ∈ T, eid ∈ adjOf ePairs u) ∧
        (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ (adjOf bPairs u).toFinset ∧
          (G.edges.getD eid (0, 0)).2 ∈ (adjOf bPairs u).toFinset) ∧
        ((branchTreeGraph G T).induce ((adjOf bPairs u).toFinset : Set ℕ)).IsTree)⌝ *
    Assn.list gPtr G.encode *
    Assn.list bPairsPtr (edgeCells bPairs) *
    (bLenCell ↦ bPairs.length) *
    Assn.list ePairsPtr (edgeCells ePairs) *
    (eLenCell ↦ ePairs.length) *
    Assn.list lJoinPtr lJoin *
    Assn.block bOffPtr (rN + 1 + G.n) *
    Assn.block eOffPtr (rN + 1 + eCap) *
    Assn.block vIdxPtr G.n *
    Assn.list outPtr W_G.encode *
    Assn.block (outPtr + W_G.encode.length) (outCap - W_G.encode.length) *
    Assn.block trimScr (trimBranchTreeScratch G.n eCap)

def liftWitnessPhase2EmitCost (gN rN rM bLen eLen : ℕ) : ℕ :=
  buildCSRFromBlockCost rN bLen + buildCSRFromBlockCost rN eLen +
  14 * gN + emitTrimmedWitnessCost rN rM bLen eLen + 100

private lemma adj_repack_block {offPtr n cap : ℕ} {f : ℕ → List ℕ} (hle : start f n ≤ cap) :
    Assn.adj offPtr (offPtr + n + 1) n f *
    Assn.block (offPtr + n + 1 + start f n) (cap - start f n) ≤
    Assn.block offPtr (n + 1 + cap) := by
  have h1 : Assn.adj offPtr (offPtr + n + 1) n f ≤ Assn.block offPtr (n + 1 + start f n) := by
    calc Assn.adj offPtr (offPtr + n + 1) n f
        = Assn.list offPtr (offsets n f) * Assn.list (offPtr + n + 1) (targets n f) := rfl
      _ ≤ Assn.block offPtr (n + 1) * Assn.block (offPtr + n + 1) (start f n) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets n f)) (Assn.list_le_block (length_targets n f))
      _ = Assn.block offPtr (n + 1 + start f n) := by
          rw [show offPtr + n + 1 = offPtr + (n + 1) by wr_omega, ← Assn.block_add]
  calc _ ≤ Assn.block offPtr (n + 1 + start f n) * Assn.block (offPtr + n + 1 + start f n) (cap - start f n) :=
        Assn.mul_le_mul_of_le h1 le_rfl
    _ = Assn.block offPtr (n + 1 + cap) := by
        rw [show offPtr + n + 1 + start f n = offPtr + (n + 1 + start f n) by wr_omega,
            ← Assn.block_add, show n + 1 + start f n + (cap - start f n) = n + 1 + cap by wr_omega]

theorem liftWitnessPhase2Emit_meets {w : ℕ} {prog : Program} {f fillP buildCSRP emitTrimP : ℕ}
    (hp : prog.procs[f]? = some (liftWitnessPhase2EmitProg fillP buildCSRP emitTrimP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcsr : Meets w prog buildCSRP ((buildCSRFromBlockSpec w).withCost fun x _ => buildCSRFromBlockCost x.1 x.2.1.length))
    (hemit : Meets w prog emitTrimP ((emitTrimmedWitnessSpec w).withCost fun x _ =>
      emitTrimmedWitnessCost x.2.1 x.2.2.2.2.1.length (start x.2.2.1 x.2.1) (start x.2.2.2.1 x.2.1))) :
    Meets w prog f ((liftWitnessPhase2EmitSpec w).withCost fun x _ =>
      liftWitnessPhase2EmitCost x.1.n x.2.1 x.2.2.2.2.1.length x.2.2.1.length x.2.2.2.1.length) := by
  sep_enter ⟨G, rN, bPairs, ePairs, lJoin, eCap, outCap⟩ with hpre
  rcases hpre with ⟨hG, hbLt, heLt, hbLe, heLe, hBE, houtCap, hgW, hbpW, hblW, hepW, helW, hljW,
    hboW, heoW, hvW, houtW, hscrW, hgnW, hgmW, hrnbW, hrneW, hrmW, h2eW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hstB : start (adjOf bPairs) rN = bPairs.length := start_adjOf_eq _ hbLt
  have hstE : start (adjOf ePairs) rN = ePairs.length := start_adjOf_eq _ heLt
  have hscr_le : trimBranchTreeScratch bPairs.length ePairs.length ≤ trimBranchTreeScratch G.n eCap := by
    unfold trimBranchTreeScratch; wr_omega
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.list bPairsPtr (edgeCells bPairs), bLenCell ↦ bPairs.length,
      Assn.list ePairsPtr (edgeCells ePairs), eLenCell ↦ ePairs.length, Assn.list lJoinPtr lJoin,
      Assn.block bOffPtr (rN + 1 + G.n), Assn.block eOffPtr (rN + 1 + eCap)])
    (post := [Assn.block outPtr outCap, Assn.block trimScr (trimBranchTreeScratch G.n eCap)])
    fun vInit hvInit => ?_
  simp only [List.cons_append, List.nil_append]
  sep_step -- bLen
  sep_step -- eLen
  sep_step from (rN, bPairs, G.n) -- buildCSR bPairs
  sep_step from (rN, ePairs, eCap) -- buildCSR ePairs
  sep_step from (vInit, G.n) -- fillP vIdx
  rw [hvInit]
  have hscr_split : Assn.block trimScr (trimBranchTreeScratch G.n eCap) =
      Assn.block trimScr (trimBranchTreeScratch (start (adjOf bPairs) rN) (start (adjOf ePairs) rN)) *
      Assn.block (trimScr + trimBranchTreeScratch (start (adjOf bPairs) rN) (start (adjOf ePairs) rN))
        (trimBranchTreeScratch G.n eCap - trimBranchTreeScratch (start (adjOf bPairs) rN) (start (adjOf ePairs) rN)) := by
    rw [hstB, hstE, ← Assn.block_add, Nat.add_sub_cancel' hscr_le]
  have hscrW' : trimScr + trimBranchTreeScratch (start (adjOf bPairs) rN) (start (adjOf ePairs) rN) < 2 ^ w := by
    rw [hstB, hstE]; wr_omega
  sep_apply hscr_split
  sep_step from (G, rN, adjOf bPairs, adjOf ePairs, lJoin, outCap) -- emitTrimP
  sep_apply hscr_split.symm
  sep_apply (show Assn.list vIdxPtr (List.replicate G.n G.n) ≤ Assn.block vIdxPtr G.n from
    Assn.list_le_block List.length_replicate)
  sep_apply (show Assn.block (bOffPtr + rN + 1 + bPairs.length) (G.n - bPairs.length) =
      Assn.block (bOffPtr + rN + 1 + start (adjOf bPairs) rN) (G.n - start (adjOf bPairs) rN) by rw [hstB])
  sep_apply (adj_repack_block (f := adjOf bPairs) (cap := G.n) (by wr_omega))
  sep_apply (show Assn.block (eOffPtr + rN + 1 + ePairs.length) (eCap - ePairs.length) =
      Assn.block (eOffPtr + rN + 1 + start (adjOf ePairs) rN) (eCap - start (adjOf ePairs) rN) by rw [hstE])
  sep_apply (adj_repack_block (f := adjOf ePairs) (cap := eCap) (by wr_omega))
  rw [hstB, hstE]
  unfold liftWitnessPhase2EmitCost
  sep_step -- return endP

/-! ## Section 3: `liftWitnessPhase2Prog` and `liftOneWitnessProg` -/

wram_def liftWitnessPhase2Prog (usedLoopP emitP : ℕ)
    (gPtr, gN, rN_J, rM_J, cntCell, usedListPtr, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
     trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
     p1Buf, p2Buf, trCap, jnCap, maxA, maxRepN, wLocCap,
     bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr) {
  usedCnt := mem[cntCell]
  x := usedLoopP(usedCnt, usedListPtr, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
    trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
    portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
    origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
    seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
    p1Buf, p2Buf, trCap, jnCap, maxA, maxRepN, wLocCap)
  endP := emitP(gPtr, gN, rN_J, rM_J, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
    bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr)
  return endP
}

def LiftPhase2Pre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) (usedList : List ℕ)
    (trCap jnCap eCap outCap : ℕ)
    (seenV0 : List ℕ) (bPairs0 ePairs0 : List (ℕ × ℕ)) (lJoin0 : List ℕ)
    (gPtr cntCell usedListPtr gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr
     trOffPtr trDataPtr jnOffPtr jnDataPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf
     bOffPtr eOffPtr vIdxPtr outPtr trimScr : ℕ) : Prop :=
  LiftUsedPiecesPre w gl X_J R_J W_J gBrOf trFn jnFn usedList trCap jnCap eCap
    seenV0 bPairs0 ePairs0 lJoin0
    usedListPtr gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
    portsOffPtr portsDataPtr repNPtr repPrivOffPtr
    origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
    seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf ∧
  LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 ∧
  2 * (1 + R_J.graph.n + gl.G.n) + (1 + R_J.graph.m) ≤ outCap ∧
  gPtr + gl.G.encode.length < 2 ^ w ∧ cntCell + 1 < 2 ^ w ∧
  bOffPtr + R_J.graph.n + 1 + gl.G.n < 2 ^ w ∧
  eOffPtr + R_J.graph.n + 1 + eCap < 2 ^ w ∧
  vIdxPtr + gl.G.n < 2 ^ w ∧ outPtr + outCap < 2 ^ w ∧
  trimScr + trimBranchTreeScratch gl.G.n eCap < 2 ^ w ∧
  gl.G.m * 2 + 4 < 2 ^ w ∧
  R_J.graph.n + 1 + gl.G.n + 2 < 2 ^ w ∧ R_J.graph.n + 1 + eCap + 2 < 2 ^ w ∧
  R_J.graph.m + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w

def liftWitnessPhase2Spec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap, outCap,
              seenV0, bPairs0, ePairs0, lJoin0) args =>
    ⨆ (gPtr : ℕ) (cntCell : ℕ) (usedListPtr : ℕ) (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ)
      (bOffPtr : ℕ) (eOffPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (trimScr : ℕ),
    ⌜args = [gPtr, gl.G.n, R_J.graph.n, R_J.graph.m, cntCell, usedListPtr, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr] ∧
      LiftPhase2Pre w gl X_J R_J W_J gBrOf trFn jnFn usedList trCap jnCap eCap outCap
        seenV0 bPairs0 ePairs0 lJoin0
        gPtr cntCell usedListPtr gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr
        trOffPtr trDataPtr jnOffPtr jnDataPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf
        bOffPtr eOffPtr vIdxPtr outPtr trimScr⌝ *
    Assn.list gPtr gl.G.encode *
    (cntCell ↦ usedList.length) *
    Assn.list usedListPtr usedList *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list seenVPtr seenV0 *
    Assn.list bPairsPtr (edgeCells bPairs0) *
    Assn.block (bPairsPtr + 2 * bPairs0.length) (2 * gl.G.n - 2 * bPairs0.length) *
    (bLenCell ↦ bPairs0.length) *
    Assn.list ePairsPtr (edgeCells ePairs0) *
    Assn.block (ePairsPtr + 2 * ePairs0.length) (2 * eCap - 2 * ePairs0.length) *
    (eLenCell ↦ ePairs0.length) *
    Assn.list lJoinPtr lJoin0 *
    Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap) *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap) *
    Assn.block bOffPtr (R_J.graph.n + 1 + gl.G.n) *
    Assn.block eOffPtr (R_J.graph.n + 1 + eCap) *
    Assn.block vIdxPtr gl.G.n *
    Assn.block outPtr outCap *
    Assn.block trimScr (trimBranchTreeScratch gl.G.n eCap)
  post := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap, outCap,
               _seenV0, _bPairs0, _ePairs0, _lJoin0) args endP =>
    ⨆ (gPtr : ℕ) (cntCell : ℕ) (usedListPtr : ℕ) (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ)
      (bOffPtr : ℕ) (eOffPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (trimScr : ℕ) (W_G : RowWitness),
    ⌜args = [gPtr, gl.G.n, R_J.graph.n, R_J.graph.m, cntCell, usedListPtr, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        bOffPtr, eOffPtr, vIdxPtr, outPtr, trimScr] ∧
      endP = outPtr + W_G.encode.length ∧
      W_G.encode.length ≤ outCap ∧
      W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J⌝ *
    Assn.list gPtr gl.G.encode *
    Assn.block cntCell 1 *
    Assn.list usedListPtr usedList *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.block seenVPtr gl.G.n *
    Assn.block bPairsPtr (2 * gl.G.n) *
    Assn.block bLenCell 1 *
    Assn.block ePairsPtr (2 * eCap) *
    Assn.block eLenCell 1 *
    Assn.block lJoinPtr R_J.graph.m *
    Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap) *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap) *
    Assn.block bOffPtr (R_J.graph.n + 1 + gl.G.n) *
    Assn.block eOffPtr (R_J.graph.n + 1 + eCap) *
    Assn.block vIdxPtr gl.G.n *
    Assn.list outPtr W_G.encode *
    Assn.block (outPtr + W_G.encode.length) (outCap - W_G.encode.length) *
    Assn.block trimScr (trimBranchTreeScratch gl.G.n eCap)

def liftWitnessPhase2Cost (gl : GlueLayout) (R_J : ConcreteRow)
    (trFn jnFn : ℕ → List ℕ) (usedList : List ℕ) (eCap : ℕ) : ℕ :=
  liftUsedPiecesLoopCost gl trFn jnFn usedList +
  liftWitnessPhase2EmitCost gl.G.n R_J.graph.n R_J.graph.m gl.G.n eCap + 100

private lemma emitCost_mono {gN rN rM b1 b2 e1 e2 : ℕ} (hb : b1 ≤ b2) (he : e1 ≤ e2) :
    liftWitnessPhase2EmitCost gN rN rM b1 e1 ≤ liftWitnessPhase2EmitCost gN rN rM b2 e2 := by
  unfold liftWitnessPhase2EmitCost buildCSRFromBlockCost adjBuildCost
    emitTrimmedWitnessCost emitEncListsFromCSRCost emitTrimmedTreesCost
  wr_omega

theorem liftWitnessPhase2_meets {w : ℕ} {prog : Program} {f usedLoopP emitP : ℕ}
    (hp : prog.procs[f]? = some (liftWitnessPhase2Prog usedLoopP emitP))
    (hloop : Meets w prog usedLoopP ((liftUsedPiecesLoopSpec w).withCost fun x _ =>
      liftUsedPiecesLoopCost x.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1))
    (hemit : Meets w prog emitP ((liftWitnessPhase2EmitSpec w).withCost fun x _ =>
      liftWitnessPhase2EmitCost x.1.n x.2.1 x.2.2.2.2.1.length x.2.2.1.length x.2.2.2.1.length)) :
    Meets w prog f ((liftWitnessPhase2Spec w).withCost fun x _ =>
      liftWitnessPhase2Cost x.1 x.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap, outCap,
             seenV0, bPairs0, ePairs0, lJoin0⟩ with hpre
  rcases hpre with ⟨hloopPre, hP1, houtCap, hgW, hcntW, hboW, heoW, hvW, houtW, hscrW,
    hgmW, hrnbW, hrneW, hrmW, h2eW⟩
  have hloopPre' := hloopPre
  obtain ⟨_, _, hXJ_lt, hRJ, _, hWJ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hbpW, hblW, hepW, helW, hljW, _, _, _, _, _, h2gW, _, _, _, _⟩ := hloopPre'
  sep_step -- usedCnt := mem[cntCell]
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap,
                 seenV0, bPairs0, ePairs0, lJoin0) -- usedLoopP
  have hU := ‹UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap usedList.length
    seenV1 bPairs1 ePairs1 lJoin1›
  obtain ⟨hb1_lt, he1_lt, hb1_le, he1_le, hlj1_len, hBE, hValid_fn⟩ :=
    phase2_glued_data hXJ_lt hRJ hWJ hP1 hU
  have hemitPre : LiftPhase2EmitPre w gl.G R_J.graph.n bPairs1 ePairs1 lJoin1 eCap outCap
      gPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr bOffPtr eOffPtr vIdxPtr outPtr trimScr :=
    ⟨gl.CG.hG, hb1_lt, he1_lt, hb1_le, he1_le, hBE, by wr_omega, hgW, by wr_omega, hblW, by wr_omega, helW,
     by wr_omega, hboW, heoW, hvW, houtW, hscrW, by wr_omega, hgmW, hrnbW, hrneW, by wr_omega, h2eW⟩
  sep_step from (gl.G, R_J.graph.n, bPairs1, ePairs1, lJoin1, eCap, outCap) -- emitP
  have hWG_valid : W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J :=
    hValid_fn W_G ‹W_G.branches = _› ‹W_G.branchTrees.length = _› ‹W_G.joinEdges = _› ‹∀ u < R_J.graph.n, _›
  -- Repack consumed scratch blocks
  sep_apply (show (cntCell ↦ usedList.length) ≤ Assn.block cntCell 1 by
    rw [← Assn.list_singleton]; exact Assn.list_le_block rfl)
  sep_apply (show Assn.list seenVPtr seenV1 ≤ Assn.block seenVPtr gl.G.n from Assn.list_le_block hU.1.1)
  sep_apply (show Assn.list bPairsPtr (edgeCells bPairs1) *
      Assn.block (bPairsPtr + 2 * bPairs1.length) (2 * gl.G.n - 2 * bPairs1.length) ≤
      Assn.block bPairsPtr (2 * gl.G.n) by
    calc _ ≤ Assn.block bPairsPtr (2 * bPairs1.length) *
              Assn.block (bPairsPtr + 2 * bPairs1.length) (2 * gl.G.n - 2 * bPairs1.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (by rw [length_edgeCells]; wr_omega)) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)])
  sep_apply (show (bLenCell ↦ bPairs1.length) ≤ Assn.block bLenCell 1 by
    rw [← Assn.list_singleton]; exact Assn.list_le_block rfl)
  sep_apply (show Assn.list ePairsPtr (edgeCells ePairs1) *
      Assn.block (ePairsPtr + 2 * ePairs1.length) (2 * eCap - 2 * ePairs1.length) ≤
      Assn.block ePairsPtr (2 * eCap) by
    calc _ ≤ Assn.block ePairsPtr (2 * ePairs1.length) *
              Assn.block (ePairsPtr + 2 * ePairs1.length) (2 * eCap - 2 * ePairs1.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (by rw [length_edgeCells]; wr_omega)) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)])
  sep_apply (show (eLenCell ↦ ePairs1.length) ≤ Assn.block eLenCell 1 by
    rw [← Assn.list_singleton]; exact Assn.list_le_block rfl)
  sep_apply (show Assn.list lJoinPtr lJoin1 ≤ Assn.block lJoinPtr R_J.graph.m from
    Assn.list_le_block hlj1_len)
  have hcost_em : liftWitnessPhase2EmitCost gl.G.n R_J.graph.n lJoin1.length bPairs1.length ePairs1.length ≤
      liftWitnessPhase2EmitCost gl.G.n R_J.graph.n R_J.graph.m gl.G.n eCap := by
    rw [hlj1_len]; exact emitCost_mono hb1_le he1_le
  unfold liftWitnessPhase2Cost
  sep_step -- return endP

end MinorDecomp
