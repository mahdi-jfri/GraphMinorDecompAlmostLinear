module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyRoom
public import MinorDecomp.Lean.SBDReplaceHelpers
import MinorDecomp.Lean.SBDSplitHelpers
import MinorDecomp.Lean.DownWLSplitMath
import MinorDecomp.Wram.FastArithHook

/-!
# Incidence headroom of the local stores in Lemma 11.4

The independent initial torso copy consumes its source incidences and no
boundary incidences, since distinct torso arenas are disjoint. A copied
child consumes its chip incidences and its boundary. The exact counters
returned by copying therefore leave room for subsequent rank-bounded
boundary insertions in the reserved `1 + 2*r*allocated` incidence slots.
-/

public section

namespace MinorDecomp

/-- A complete internal torso has empty boundary in the shared arena. -/
theorem connChipTorso_lam_eq_zero {G : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) :
    S.hg.toHGraph.lam (S.torsoEdgeSet tN.val) = 0 := by
  classical
  have hLam := (arena_bd_image_eq_torso_bd hVA ht
    (C := S.torsoEdgeSet tN.val) le_rfl).2.2.2.1
  have hImage : (S.torsoEdgeSet tN.val).image (arenaEdgeNbr hVA.1 tN ht) =
      (hVA.1.toSBD.torso tN).edges := arenaEdgeNbr_image_all hVA.1 ht
  rw [hImage,(hVA.1.toSBD.torso tN).lam_edges] at hLam
  exact hLam

/-- The actual torso list's incidence sum is bounded by its rank times its
length. The bound uses the selected torso, not the whole shared arena. -/
theorem connChipCopy_torso_sum_inc {S : SBDState} {t r : ℕ} {C : List ℕ}
    (hCS : C.toFinset = S.torsoEdgeSet t) (hr : (S.torsoHGraph t).rank ≤ r) :
    (C.map fun e => (S.hg.toHGraph.inc e).card).sum ≤ r*C.length := by
  apply DownWL.lsSumInc_le_mul S.hg.toHGraph
  intro e he
  have heT : e ∈ S.torsoEdgeSet t := hCS ▸ List.mem_toFinset.mpr he
  have hb := (Finset.le_sup (f := fun f => ((S.torsoHGraph t).inc f).card) heT).trans hr
  rwa [SBDState.torsoHGraph_inc_of_mem heT] at hb

/-- The exact counter returned by copying an entire torso starts below the
rank times edge-count budget, with one sentinel incidence slot. -/
theorem connChipCopy_initial_inc_bound {G : HGraph ℕ ℕ} {S : SBDState} {K : HGState}
    {C : List ℕ} {r : ℕ} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN)
    (hCS : C.toFinset = S.torsoEdgeSet tN.val) (hr : (S.torsoHGraph tN.val).rank ≤ r)
    (hCounter : K.incNext = 1+(C.map fun e => (S.hg.toHGraph.inc e).card).sum+
      S.hg.toHGraph.lam C.toFinset) : K.incNext ≤ 1+r*C.length := by
  have hSum := connChipCopy_torso_sum_inc hCS hr
  rw [hCounter,hCS,connChipTorso_lam_eq_zero hVA ht,Nat.add_zero]
  exact Nat.add_le_add_left hSum 1

/-- The child's exact copied counter is bounded by the rank times its
allocated edge count, including its one boundary edge. -/
theorem connChipChild_initial_inc_bound {G : HGraph ℕ ℕ} {K : HGState}
    {C : List ℕ} {r : ℕ} (hC : C.toFinset ⊆ G.edges) (hr : G.rank ≤ r)
    (hBoundary : G.lam C.toFinset ≤ r)
    (hCounter : K.incNext = 1+(C.map fun e => (G.inc e).card).sum+G.lam C.toFinset) :
    K.incNext ≤ 1+r*(C.length+1) := by
  have hSum := DownWL.lsSumInc_le_mul G (A := C) (r := r) (fun e he =>
    (Finset.le_sup (f := fun f => (G.inc f).card) (hC (List.mem_toFinset.mpr he))).trans hr)
  change (C.map fun e => (G.inc e).card).sum ≤ r*C.length at hSum
  rw [hCounter,Nat.mul_succ]
  wr_omega

/-- The incidence budget is preserved by the exact counter update returned
by a rank-bounded local contraction. -/
theorem connChipLocal_inc_step {r allocated done used next boundary : ℕ}
    (hUsed : used ≤ 1+r*allocated+r*done) (hNext : next = used+boundary)
    (hBoundary : boundary ≤ r) : next ≤ 1+r*allocated+r*(done+1) := by
  rw [hNext,Nat.mul_succ]
  wr_omega

/-- Contracting the chip replaces exactly its active edges by one fresh
edge. The active-edge counter therefore pays for another local contraction. -/
theorem connChipContract_numEdges {S T : HGState} {C : List ℕ} {eNew : ℕ}
    (hS : S.Valid) (hT : T.Valid) (hC : C.Nodup) (hSub : C.toFinset ⊆ S.toHGraph.edges)
    (hNew : eNew ∉ S.toHGraph.edges)
    (hEdges : T.toHGraph.edges = insert eNew (S.toHGraph.edges \ C.toFinset)) :
    T.numEdges+C.length = S.numEdges+1 := by
  have hDiff := Finset.card_sdiff_add_card_eq_card hSub
  rw [List.toFinset_card_of_nodup hC] at hDiff
  have hFresh : eNew ∉ S.toHGraph.edges \ C.toFinset :=
    fun h => hNew (Finset.mem_sdiff.mp h).1
  rw [hT.numEdges_eq,hS.numEdges_eq,hEdges,Finset.card_insert_of_notMem hFresh]
  wr_omega

/-- A chip has at least two edges, so its contraction pays for the next
unit of the local contraction counter. -/
theorem connChipLocal_edge_count_step {numEdges nextEdges chipLen done allocated : ℕ}
    (hBudget : numEdges+done ≤ allocated) (hNext : nextEdges+chipLen = numEdges+1)
    (hChip : 2 ≤ chipLen) : nextEdges+(done+1) ≤ allocated := by
  wr_omega

/-- A local graph with at least four edges can still be split only while
its contraction count is below its initial allocated edge count. -/
theorem connChipLocal_done_lt_allocated {numEdges done allocated : ℕ}
    (hBudget : numEdges+done ≤ allocated) (hSplit : 4 ≤ numEdges) : done < allocated := by
  wr_omega

/-- An initial or child local store has room for another edge while fewer
than its initially allocated edge slots have been consumed by contractions. -/
theorem connChipLocal_edge_room {allocated done : ℕ} (hd : done < allocated) :
    allocated+done < 2*allocated := by wr_omega

/-- Rank-bounded boundary insertions fit the actual local-store reservation
`1 + 2*r*allocated`, including the next contraction's boundary. -/
theorem connChipLocal_inc_room {r allocated done used : ℕ}
    (hUsed : used ≤ 1+r*allocated+r*done) (hd : done < allocated) :
    used+r ≤ 1+2*r*allocated := by
  have h := Nat.mul_le_mul_left r (Nat.succ_le_iff.mpr hd)
  rw [Nat.mul_succ] at h
  wr_nlinarith only [hUsed,h]

end MinorDecomp
