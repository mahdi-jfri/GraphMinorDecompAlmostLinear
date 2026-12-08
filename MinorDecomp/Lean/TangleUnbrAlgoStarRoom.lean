module

public import MinorDecomp.Lean.TangleUnbrAlgoStarAlloc
import MinorDecomp.Lean.TangleUnbrAlgoStarCost
import MinorDecomp.Wram.FastArithHook

/-!
# Space and buffer bounds for the initial star

Lemma 11.4 starts from a star whose leaves are the source hyperedges. The
sum of its singleton boundaries and each individual edge incidence fit in
the source size. These bounds let the caller reserve buffers and incidence
space from the copied torso's exact size, before its boundaries are known.
The fresh store's structural conditions follow from its capacities alone.
-/

public section

namespace MinorDecomp

/-- The empty store supplied to star allocation is structurally valid when
the three arrays with sentinel entries have room for their sentinels. -/
theorem connChipStar_empty_structValid
    (capN capTE capA capV capE capI capVG : ℕ)
    (hTE : 1 ≤ capTE) (hA : 1 ≤ capA) (hI : 1 ≤ capI) :
    (emptySBDState capN capTE capA capV capE capI capVG).StructValid := by
  refine ⟨by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState], by simp [emptySBDState], by simp [emptySBDState],
    by simp [emptySBDState, emptyHGState], by simp [emptySBDState, emptyHGState],
    by simp [emptySBDState],
    Nat.zero_le _, le_refl _, hTE, le_refl _, hA, Nat.zero_le _,
    emptyHGState_valid hI, rfl⟩

/-- A source-size buffer holds every edge's incidence set. -/
theorem connChipStar_inc_card_le_size {G : HGraph ℕ ℕ} {e : ℕ} (he : e ∈ G.edges) :
    (G.inc e).card ≤ G.size := by
  have hsum : (G.inc e).card ≤ ∑ f ∈ G.edges, (G.inc f).card :=
    Finset.single_le_sum (f := fun f => (G.inc f).card) (fun _ _ => Nat.zero_le _) he
  exact hsum.trans (Nat.le_add_left _ _)

/-- Incidence and adhesion arrays with one sentinel plus the source size
have room for the entire initial star, without knowing its boundaries. -/
theorem connChipStar_adhSum_le_size {G : HGraph ℕ ℕ} {m : ℕ}
    (hE : G.edges = Finset.range m) : connChipStarAdhSum G m ≤ G.size := by
  have hb := connChipStar_adhesionSpace G
  unfold connChipStarAdhSum
  rw [← hE]
  exact hb.trans (Nat.le_add_left _ _)

/-- One bound on the full canonical source allocation supplies all source
address bounds used by the singleton-boundary procedure. -/
theorem connChipStar_source_addrs {h V E I w : ℕ}
    (hw : h + hgSpace V E I < 2^w) :
    let L := mkHGLayout h V E I
    L.descP + 13 < 2^w ∧ L.vDegP + V < 2^w ∧ L.vMarkP + V < 2^w ∧
    L.eIncHeadP + E < 2^w ∧ L.incVP + I < 2^w ∧ L.eiNextP + I < 2^w := by
  unfold hgSpace at hw
  simp only [mkHGLayout]
  wr_omega

/-- Source-size reservations and canonical-allocation address bounds suffice
for the allocating star's operational preconditions. None of the singleton
boundaries needs to be computed to establish these bounds. -/
theorem connChipStarInitConditions_of_size {w : ℕ} {x : ConnChipStarInitIn}
    {srcH dstH gmP edgeP labelP singleP vP bP mapP hdr : ℕ}
    (hsrc : x.loop.src.Valid)
    (hE : x.loop.src.toHGraph.edges = Finset.range x.loop.m)
    (hSrcLayout : x.loop.srcL = mkHGLayout srcH x.loop.src.capV x.loop.src.capE x.loop.src.capI)
    (hFresh : x.loop.S = emptySBDState x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI x.loop.S.capVG)
    (hDstLayout : x.loop.L = mkSBDLayoutG dstH x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI gmP)
    (hm : 1 ≤ x.loop.m) (hlabels : x.edgeLabels.length = x.loop.m)
    (hN : x.loop.m+1 ≤ x.loop.S.capN) (hTE : x.loop.m+2 ≤ x.loop.S.capTE)
    (hEdges : x.loop.m ≤ x.loop.S.hg.capE)
    (hV : x.vertexLabels.length ≤ x.loop.S.hg.capV)
    (hSrcV : x.loop.src.capV ≤ x.loop.S.hg.capV)
    (hI : 1+x.loop.src.toHGraph.size ≤ x.loop.S.hg.capI)
    (hA : 1+x.loop.src.toHGraph.size ≤ x.loop.S.capA)
    (hBuffers : x.loop.src.toHGraph.size ≤ x.loop.vertices.length ∧
      x.loop.src.toHGraph.size ≤ x.loop.boundary.length ∧
      x.loop.src.toHGraph.size ≤ x.loop.mapped.length)
    (hSrcSpace : srcH+hgSpace x.loop.src.capV x.loop.src.capE x.loop.src.capI < 2^w)
    (hDstSpace : dstH+sbdSpace x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI 0 < 2^w)
    (hGmW : gmP + x.loop.S.capVG < 2^w)
    (hmWord : 2*x.loop.m+5 < 2^w)
    (hSlotsWord : x.loop.S.hg.capI+x.loop.S.hg.capE+3 < 2^w)
    (hBufWords : edgeP+x.edgeLabels.length < 2^w ∧ labelP+x.vertexLabels.length < 2^w ∧
      singleP+1 < 2^w ∧ vP+x.loop.vertices.length < 2^w ∧
      bP+x.loop.boundary.length < 2^w ∧ mapP+x.loop.mapped.length < 2^w ∧ hdr+2 < 2^w) :
    connChipStarInitConditions w x edgeP labelP singleP vP bP mapP hdr := by
  have hTEpos : 1 ≤ x.loop.S.capTE := by wr_omega
  have hApos : 1 ≤ x.loop.S.capA := by wr_omega
  have hIpos : 1 ≤ x.loop.S.hg.capI := by wr_omega
  have hStruct : x.loop.S.StructValid := by
    rw [hFresh]
    exact connChipStar_empty_structValid _ _ _ _ _ _ _ hTEpos hApos hIpos
  have hAddrs : x.loop.L.AddrsOk x.loop.S w := by
    rw [hDstLayout,hFresh]
    exact mkSBDLayoutG_addrsOk hDstSpace hGmW
  have hZero : x.loop.S.hg.edgeNext = 0 ∧ x.loop.S.hg.numEdges = 0 ∧
      x.loop.S.hg.toHGraph.edges = ∅ ∧ x.loop.S.hg.totalInc = 0 ∧
      x.loop.S.adhNext = 1 ∧ x.loop.S.hg.incNext = 1 := by
    rw [hFresh]
    simp [emptySBDState,emptyHGState,HGState.toHGraph]
  have hAdh := connChipStar_adhSum_le_size hE
  have hIncSpace : x.loop.S.hg.incNext +
      connChipStarAdhSum x.loop.src.toHGraph x.loop.m ≤ x.loop.S.hg.capI := by
    rw [hZero.2.2.2.2.2]
    wr_omega
  have hAdhSpace : 1+connChipStarAdhSum x.loop.src.toHGraph x.loop.m ≤ x.loop.S.capA := by
    wr_omega
  have hEach : ∀ e < x.loop.m,
      (x.loop.src.toHGraph.inc e).card ≤ x.loop.vertices.length ∧
      (x.loop.src.toHGraph.inc e).card ≤ x.loop.boundary.length ∧
      (x.loop.src.toHGraph.inc e).card ≤ x.loop.mapped.length := by
    intro e he
    have heG : e ∈ x.loop.src.toHGraph.edges := by rw [hE]; exact Finset.mem_range.mpr he
    have hb := connChipStar_inc_card_le_size heG
    exact ⟨hb.trans hBuffers.1,hb.trans hBuffers.2.1,hb.trans hBuffers.2.2⟩
  have hSrcAddrs := connChipStar_source_addrs hSrcSpace
  rw [← hSrcLayout] at hSrcAddrs
  exact ⟨hsrc,hE,hStruct,hAddrs,hZero.1,hZero.2.1,hZero.2.2.1,
    hZero.2.2.2.1,hZero.2.2.2.2.1,hlabels,hm,hN,hTE,hEdges,hV,hmWord,hSrcV,
    hIncSpace,hAdhSpace,hSlotsWord,hEach,hSrcAddrs.1,hSrcAddrs.2.1,hSrcAddrs.2.2.1,
    hSrcAddrs.2.2.2.1,hSrcAddrs.2.2.2.2.1,hSrcAddrs.2.2.2.2.2,hBufWords⟩

end MinorDecomp
