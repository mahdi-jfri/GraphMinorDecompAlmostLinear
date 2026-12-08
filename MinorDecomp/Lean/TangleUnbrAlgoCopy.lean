module

public import MinorDecomp.Lean.TangleUnbrAlgoCopyCaps
public import MinorDecomp.Lean.HGraphDelBd
import MinorDecomp.Wram.FastArithHook

/-!
# Copying one torso into an independent local store

Lemma 11.4 tests one unbreakable torso at a time. The global SBD arena stores
all torsos together, so the test uses an independent copy of the selected
edges. The procedure reuses Lemma 3.11's complement copy and then removes its
auxiliary boundary edge. The edge list and inverse vertex map give the labels
of the copy, and the source store is preserved.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Copy the selected edge set, removing the complement-copy boundary edge. -/
wram_def connChipCopyEdges (copyP delP : ℕ)
    (descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI) {
  boundary := copyP(descP, cPtr, cLen, vOut, bdOut, outHdr, dstH, dstCapI)
  z := delP(dstH, boundary)
  return dstH
}

/-- The independent local copy used in Lemma 11.4 has edges indexed by the
source list and vertices indexed by the returned inverse vertex map. The
source graph, source edge list, and output arrays remain owned. -/
def connChipCopyEdgesSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := (connChipContractComplSpec w).pre
  post := fun (L, S, C, vOut, bdOut, dstCapI) args result =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, dstH, dstCapI] ∧
        result = dstH ∧ S'.Valid ∧ S'.capV = capV' ∧
        S'.capE = 2 * (C.length + 1) ∧ S'.capI = dstCapI ∧ S'.edgeNext = C.length + 1 ∧ vLen = capV' ∧ bdLen = S.toHGraph.lam C.toFinset ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        S'.toHGraph.edges = Finset.range C.length ∧
        (∀ i (hi : i < C.length),
          (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = S.toHGraph.inc (C[i]'hi)) ∧
        (∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen) ∧
        S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum + S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank


/-- Deleting an edge changes no allocated capacity. -/
theorem HGState.delEdge_capacities (S : HGState) (e : ℕ) :
    (S.delEdge e).capV = S.capV ∧ (S.delEdge e).capE = S.capE ∧
      (S.delEdge e).capI = S.capI := by
  have hloop : ∀ (ls : List ℕ) (T : HGState),
      (T.unlinkSlots ls).capV = T.capV ∧ (T.unlinkSlots ls).capE = T.capE ∧
        (T.unlinkSlots ls).capI = T.capI := by
    intro ls
    induction ls with
    | nil => intro T; exact ⟨rfl, rfl, rfl⟩
    | cons a ls ih => intro T; exact ih _
  exact hloop _ _

/-- Deleting an edge does not reuse its identifier or advance the next one. -/
theorem HGState.delEdge_edgeNext (S : HGState) (e : ℕ) :
    (S.delEdge e).edgeNext = S.edgeNext := by
  have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).edgeNext = T.edgeNext := by
    intro ls
    induction ls with
    | nil => intro T; rfl
    | cons a ls ih => intro T; exact ih _
  exact hloop _ _

/-- Deleting an edge does not reuse or allocate incidence slots. -/
theorem HGState.delEdge_incNext (S : HGState) (e : ℕ) :
    (S.delEdge e).incNext = S.incNext := by
  have hloop : ∀ (ls : List ℕ) (T : HGState), (T.unlinkSlots ls).incNext = T.incNext := by
    intro ls
    induction ls with
    | nil => intro T; rfl
    | cons a ls ih => intro T; exact ih _
  exact hloop _ _

set_option maxHeartbeats 1500000 in
/-- Copying the selected torso edges and removing the auxiliary boundary edge
takes at most `1300 edgeSetWork + 1200` steps. All labels are retained. -/
theorem connChipCopyEdges_meets {w : ℕ} {prog : Program} {f copyP delP : ℕ}
    (hp : prog.procs[f]? = some (connChipCopyEdges copyP delP))
    (hcopy : Meets w prog copyP ((connChipContractComplSpec w).withCost fun x _ =>
      1100 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 900))
    (hdel : Meets w prog delP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100)) :
    Meets w prog f ((connChipCopyEdgesSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1200) := by
  sep_enter ⟨L, S, C, vOut, bdOut, dstCapI⟩ with hV hndC hCsub hcapVOut hcapBOut
    hdstCapI hlenW hsumW hw17 hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP hdstTank
  wr_set capV' := (S.toHGraph.edgeVerts C.toFinset).card
  wr_set L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
  have hLbounds : L'.descP + 13 < 2 ^ w ∧ L'.hdrP + 4 < 2 ^ w ∧
      L'.vDegP + capV' < 2 ^ w ∧ L'.vIncHeadP + capV' < 2 ^ w ∧
      L'.eActiveP + (2 * (C.length + 1)) < 2 ^ w ∧ L'.eSizeP + (2 * (C.length + 1)) < 2 ^ w ∧
      L'.eIncHeadP + (2 * (C.length + 1)) < 2 ^ w ∧ L'.incVP + dstCapI < 2 ^ w ∧
      L'.viPrevP + dstCapI < 2 ^ w ∧ L'.viNextP + dstCapI < 2 ^ w ∧
      L'.eiNextP + dstCapI < 2 ^ w := by
    dsimp only [L', mkHGLayout, hgSpace] at hdstTank ⊢
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11⟩ := hLbounds
  sep_step from (L, S, C, vOut, bdOut, dstCapI)
    with hV' hcapV hcapE hcapI hNext hvLen hbdLen hvOLen hbOLen hvnd hvset hedges hmap hbmap hverts
  have hIncStart : S'.incNext = 1 + (C.map fun e => (S.toHGraph.inc e).card).sum +
      S.toHGraph.lam C.toFinset := by assumption
  have hbMem : C.length ∈ S'.toHGraph.edges := by rw [hedges]; exact Finset.mem_range.mpr (by wr_omega)
  have hbInc : (S'.toHGraph.inc C.length).card ≤ capV' := by
    change (S'.toHGraph.inc C.length).card ≤ (S.toHGraph.edgeVerts C.toFinset).card
    rw [← hvLen]
    exact (Finset.card_le_card (show S'.toHGraph.inc C.length ⊆ Finset.range vLen from
      fun j hj => Finset.mem_range.mpr (hverts _ hbMem j hj))).trans_eq (Finset.card_range _)
  have hcapWork : capV' ≤ edgeSetWork S.toHGraph C :=
    (hgOps_edgeVerts_card_le_sum_inc S.toHGraph C).trans (hgOps_sum_inc_le_edgeSetWork S.toHGraph C)
  have hincWork := hbInc.trans hcapWork
  sep_step from (L', S', C.length) with hargs hVdel hEdges hInc
  have hEdges' : (S'.delEdge C.length).toHGraph.edges = Finset.range C.length := by
    rw [hEdges, hedges]
    ext i
    simp only [Finset.mem_erase, Finset.mem_range]
    wr_omega
  have hmap' : ∀ i (hi : i < C.length),
      ((S'.delEdge C.length).toHGraph.inc i).image (fun j => vOut'.getD j 0) =
        S.toHGraph.inc (C[i]'hi) := by
    intro i hi
    rw [hInc i (by wr_omega)]
    exact hmap i hi
  have hverts' : ∀ e' ∈ (S'.delEdge C.length).toHGraph.edges,
      ∀ j ∈ (S'.delEdge C.length).toHGraph.inc e', j < vLen := by
    intro e' he' j hj
    have hlt : e' < C.length := Finset.mem_range.mp (hEdges' ▸ he')
    rw [hInc e' (by wr_omega)] at hj
    exact hverts e' (by rw [hedges]; exact Finset.mem_range.mpr (by wr_omega)) j hj
  have hcaps := S'.delEdge_capacities C.length
  have hcapVdel := hcaps.1.trans hcapV
  have hcapEdel := hcaps.2.1.trans hcapE
  have hcapIdel := hcaps.2.2.trans hcapI
  have hIncDel := (S'.delEdge_incNext C.length).trans hIncStart
  have hNextdel := (S'.delEdge_edgeNext C.length).trans hNext
  sep_run

end MinorDecomp
