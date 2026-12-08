module

public import MinorDecomp.Lean.TangleUnbrAlgoInitLocal
public import MinorDecomp.Lean.TangleUnbrAlgoCollect
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing a torso for the local chipping loop

The program collects the torso's complete edge list, computes its reserved
incidence capacity, and copies the collected prefix into an independent
unbreakable store. The source arena and tree arrays are preserved. Only a
buffer large enough for the torso is required initially.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The source store, its selected torso, and the edge-collection buffer. -/
structure ConnChipPrepareIn where
  G : HGraph ℕ ℕ
  init : ConnChipCopyLocalIn
  A0 : List ℕ

wram_def connChipPrepareTorso (collectP initP : ℕ)
    (descP, parP, headP, edgeP, nextP, torsoP, nodeP, t, cPtr, vOut, bdOut, outHdr, dstH, r) {
  n := collectP(parP, headP, edgeP, nextP, torsoP, nodeP, t, cPtr)
  result := initP(descP, cPtr, n, vOut, bdOut, outHdr, dstH, r)
  return result
}

/-- The torso preparation used by Lemma 11.4 starts with an arbitrary
collection buffer. Its output owns the computed exact edge-label prefix and
the independently initialized graph with its unbreakability and rank bound. -/
def connChipPrepareTorsoSpec (w : ℕ) : Spec ConnChipPrepareIn where
  pre x args :=
    let L := x.init.L.hgL
    let S := x.init.S.hg
    let C := x.init.C
    let vOut := x.init.vOut
    let bdOut := x.init.bdOut
    let dstCapI := x.init.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (dstH : ℕ) (remTank : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let sumInc := (C.map fun e => (S.toHGraph.inc e).card).sum
      ⌜args = [L.descP, x.init.L.nParEdgeP, x.init.L.nEdgeHeadP, x.init.L.hEdgeP,
        x.init.L.hNextP, x.init.L.hTorsoEP, x.init.L.hNodeP, x.init.t,
        cPtr, vOutP, bdOutP, outHdr, dstH, x.init.r] ∧
        x.init.S.Valid x.G ∧ x.init.t < x.init.S.capN ∧
        x.init.S.nActive.getD x.init.t 0 = 1 ∧ x.init.S.nIsLeaf.getD x.init.t 0 = 0 ∧
        x.init.L.AddrsOk x.init.S w ∧ C = connChipTorsoEdges x.init.S x.init.t ∧
        (x.init.S.nodeHalfEdges x.init.t).length ≤ x.A0.length ∧
        dstCapI = 1 + 2 * x.init.r * (C.length + 1) ∧ C.toFinset = x.init.S.torsoEdgeSet x.init.t ∧
        (x.init.S.torsoHGraph x.init.t).IsUnbreakable x.init.s x.init.k ∧ (x.init.S.torsoHGraph x.init.t).rank ≤ x.init.r ∧
        S.Valid ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧
        1 + sumInc + S.toHGraph.lam C.toFinset ≤ dstCapI ∧
        2 * (C.length + 1) + 2 < 2 ^ w ∧ sumInc + S.toHGraph.lam C.toFinset + 2 < 2 ^ w ∧
        17 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        cPtr + x.A0.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI < 2 ^ w⌝ *
      hgAssn L S * Assn.list cPtr x.A0 * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      Assn.tank dstH (hgSpace capV' (2 * (C.length + 1)) dstCapI + remTank) *
      SBDState.collectAssn x.init.L x.init.S * Assn.list x.init.L.hNodeP x.init.S.hNode
  post x args result :=
    let L := x.init.L.hgL
    let S := x.init.S.hg
    let C := x.init.C
    let vOut := x.init.vOut
    let bdOut := x.init.bdOut
    let dstCapI := x.init.dstCapI
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (dstH : ℕ) (remTank : ℕ)
      (S' : HGState) (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ),
      let capV' := (S.toHGraph.edgeVerts C.toFinset).card
      let L' := mkHGLayout dstH capV' (2 * (C.length + 1)) dstCapI
      ⌜args = [L.descP, x.init.L.nParEdgeP, x.init.L.nEdgeHeadP, x.init.L.hEdgeP,
        x.init.L.hNextP, x.init.L.hTorsoEP, x.init.L.hNodeP, x.init.t,
        cPtr, vOutP, bdOutP, outHdr, dstH, x.init.r] ∧
        result = dstH ∧ S'.Valid ∧ S'.toHGraph.IsUnbreakable x.init.s x.init.k ∧
        S'.toHGraph.rank ≤ x.init.r ∧ S'.capV = capV' ∧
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
      hgAssn L' S' * Assn.tank (dstH + hgSpace capV' (2 * (C.length + 1)) dstCapI) remTank *
      SBDState.collectAssn x.init.L x.init.S * Assn.list x.init.L.hNodeP x.init.S.hNode

/-- Collecting and independently initializing one torso costs at most
`1350 edgeSetWork + 2000` steps. The input buffer need not contain any labels. -/
theorem connChipPrepareTorso_meets {w : ℕ} {prog : Program} {f collectP initP : ℕ}
    (hp : prog.procs[f]? = some (connChipPrepareTorso collectP initP))
    (hcollect : Meets w prog collectP ((connChipCollectTorsoSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.y).length + 200))
    (hinit : Meets w prog initP ((connChipInitLocalSpec w).withCost fun x _ =>
      1300 * edgeSetWork x.S.hg.toHGraph x.C + 1400)) :
    Meets w prog f ((connChipPrepareTorsoSpec w).withCost fun x _ =>
      1350 * edgeSetWork x.init.S.hg.toHGraph x.init.C + 2000) := by
  sep_enter x with hMeta ht ha hi hAd hCfull hA0 hcanon hCset hun hr hV hndC hCsub
    hcapVOut hcapBOut hdstCapI hlenW hsumW hw17 hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP hdstTank
  have hfull := connChipTorsoEdges_facts hMeta ht ha hi
  have hCdeg : x.init.C.length = (x.init.S.nodeHalfEdges x.init.t).length := by
    rw [hCfull]
    exact hfull.2.2
  have hworkLen := hgOps_len_le_edgeSetWork x.init.S.hg.toHGraph x.init.C
  sep_step from (SBDState.DwCollectIn.mk x.G x.init.L x.init.S x.init.t x.A0)
    with hBufLen hPref hCount
  have hnC : n = x.init.C.length := hCount.trans (congrArg List.length hCfull).symm
  have hPrefix : A.take x.init.C.length = x.init.C := by
    simpa only [← hCfull] using hPref
  have hABuf : A = x.init.C ++ A.drop x.init.C.length := by
    calc A = A.take x.init.C.length ++ A.drop x.init.C.length :=
          (List.take_append_drop _ _).symm
         _ = _ := by rw [hPrefix]
  have hsplit : Assn.list cPtr A = Assn.list cPtr x.init.C *
      Assn.list (cPtr + x.init.C.length) (A.drop x.init.C.length) := by
    calc Assn.list cPtr A = Assn.list cPtr (x.init.C ++ A.drop x.init.C.length) :=
          congrArg (Assn.list cPtr) hABuf
         _ = _ := Assn.list_append _ _ _
  have hCbuf : cPtr + x.init.C.length < 2 ^ w := by wr_omega
  sep_apply hsplit
  sep_step from x.init
    with hV' hun' hr' hcapV hcapE hcapI hNext hvLen hbdLen hvOLen hbOLen hvnd hvset hedges hmap hverts
  sep_run

end MinorDecomp
