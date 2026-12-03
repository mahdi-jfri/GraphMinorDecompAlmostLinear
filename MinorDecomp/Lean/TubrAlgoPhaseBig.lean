module

public import MinorDecomp.Lean.TubrAlgoPhaseHelpers
public import MinorDecomp.Lean.TubrAlgoBig
public import MinorDecomp.Lean.SBDReplace

/-!
# Main Lemma 4.7 — Phase C sweep (`tubrPhaseBig`)

Implements and verifies Phase C of each iteration `i ∈ {1, …, k}` of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`):

Given a stored superbranch decomposition `S` of a normal multiplicity-`1` hypergraph `G` with
`rank(G) ≤ r ≤ 3 · chipH k` satisfying `TubrAfterSmallInv G k i S`, `tubrPhaseBig` enumerates
the active nodes of `S` via `tubrRunBfs` and, for every internal node `t` with
`6 · chipH k < |V(torso(t))|`, compacts `torso(t)` into a fresh local trivial star via
`tubrScanTorso` + `sbdInit` + `tubrPopulateTriv`, allocates a fresh local shadow hypergraph store
via `hgInit`, removes all `(chipH i, i)`-bigchips (and encountered rank-`(i - 1)` multiplicity-`3`-violators)
via `tubrBig` (Korhonen, Lemma 13.11), lifts the local refinement back via `tubrLiftVertsSafe` +
`tubrSwapGMark`, and splices it into `S` via `sbdReplaceNode` (Korhonen, Lemma 8.5).

The resulting decomposition `S'` satisfies `TubrStageInv G k i S'` and uniform sweep pool bounds
`TubrSweepPoolPost`, in deterministic time `tubrPhaseBigCost |E(G)| i k r = k^{O(k(k + r))} · (|E(G)| + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def pbFrame (A : Assn) : Assn := A

private lemma pbFrame_eq (A : Assn) : pbFrame A = A := by unfold pbFrame; rfl

/-! ## Procedure `tubrPhaseBig` -/

/-- Phase C of iteration `i` of Main Lemma 4.7: refines every internal torso of `sbdDescP` with
more than `6 · chipH k` vertices using `tubrBig` (Lemma 13.11) with parameter `i` and
`sbdReplaceNode` (Lemma 8.5), returning the updated tank bump pointer `hPtr`. -/
wram_def tubrPhaseBig
    (runBfsP scanTorsoP resetVMP sbdInitP hgInitP popTrivP bigP liftVertsP swapGMarkP replaceNodeP : ℕ)
    (sbdDescP, i, hI, hK, rEff, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
     iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qLcP, emP, outP, posP, cBufP, resP,
     h0ToSP, qArrP, cBufSP,
     vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  n := runBfsP(sbdDescP, qP)
  nIsLeafP := mem[sbdDescP + 3]
  nDegP := mem[sbdDescP + 5]
  nSizeP := mem[sbdDescP + 6]
  h6 := 6 * hK
  idx := 0
  while idx < n {
    t := mem[qP + idx]
    isL := mem[nIsLeafP + t]
    if isL == 0 {
      d := mem[nDegP + t]
      sz := mem[nSizeP + t]
      sumI := sz - d
      nV := scanTorsoP(sbdDescP, t, l2aP, edgeIdsP)
      if h6 < nV {
        di := d * i
        cN := 2 * d + 1
        cTE := 2 * d + 1
        cA := 1 + 2 * sumI + di
        cV := nV + 2 * sumI + 2 * di
        cE := 5 * d
        cI := 1 + 4 * sumI + 3 * di
        stDescP := hPtr
        hPtr := sbdInitP(cN, cTE, cA, cV, cE, cI, nV, stDescP)
        h0DescP := hPtr
        h0CapE := 2 * d
        h0CapI := 1 + sumI + di
        hPtr := hgInitP(nV, h0CapE, h0CapI, h0DescP)
        u := popTrivP(sbdDescP, stDescP, l2aP, edgeIdsP, lvBufP, d, nV)
        u := bigP(stDescP, h0DescP, d, nV, hI, i, rEff,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qLcP, emP, outP, posP, cBufP, resP,
          h0ToSP, qArrP, cBufSP,
          vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P)
        u := liftVertsP(stDescP, l2aP, nV)
        u := swapGMarkP(stDescP, gMarkBufP)
        u := replaceNodeP(sbdDescP, t, stDescP, nodeMapP, qBufP)
        idx := idx + 1
      } else {
        u := resetVMP(sbdDescP, l2aP, nV)
        idx := idx + 1
      }
    } else {
      idx := idx + 1
    }
  }
  return hPtr
}

/-! ## Cost, input bundle, scratch assertion, and specification -/

/-- Per-unit torso-size cost coefficient for `tubrPhaseBig`: `k^{O(k(k + r))}`. -/
def tubrPhaseBigUnit (i k r : ℕ) : ℕ :=
  3 * tubrBigStepCost i (max r k) + 2500 * k + 1800 * (max r k + 1) + 25000

/-- Explicit deterministic time bound for `tubrPhaseBig`:
`k^{O(k(k + r))} · (|E(G)| + 1)`. -/
def tubrPhaseBigCost (mE i k r : ℕ) : ℕ :=
  tubrPhaseBigUnit i k r * (3 * (max r k + 1) * mE) + 1200 * mE + 500

/-- Input bundle for `tubrPhaseBigSpec`. -/
structure TubrPhaseBigIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  k : ℕ
  i : ℕ
  r : ℕ
  hPtr : ℕ
  tankRem : ℕ
  -- Sweep scratch
  q : List ℕ
  l2a : List ℕ
  edgeIds : List ℕ
  lvBuf : List ℕ
  nodeMap : List ℕ
  qBuf : List ℕ
  -- `tubrBig` scratch
  iBuf : List ℕ
  xBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  cBuf : List ℕ
  h0ToS : List ℕ
  qArr : List ℕ
  cBufS : List ℕ
  vOutS : List ℕ
  bdOutS : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- Packed spatial bundle for the `tubrBig` working arrays (reused across torsos and iterations). -/
def tubrPhaseBigWorkAssn
    (lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP
     vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k : ℕ)
    (lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf
     h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) : Assn :=
  Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
  Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
  Assn.list emP (List.replicate (12 * mE) 0) * Assn.list iP iBuf * Assn.list xP xBuf *
  Assn.list vOutP vOut * Assn.list bdOutP bdOut *
  (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
  Assn.list cntP (List.replicate (chipH k + 1 + 1) 0) * Assn.list mP mb *
  Assn.list qLcP qb * Assn.list outP out * (posP ↦ z) *
  Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
  Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
  tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
    vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1

/-- Full scratch bundle for `tubrPhaseBigSpec`. -/
def tubrPhaseBigScrAssn
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP
     vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf
     h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) : Assn :=
  Assn.list qP q * Assn.list l2aP l2a * Assn.list edgeIdsP edgeIds *
  tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
    iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
    h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
    lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
    h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1

/-- Preconditions for `tubrPhaseBigSpec`. -/
structure TubrPhaseBigIn.Ok (w : ℕ) (I : TubrPhaseBigIn) : Prop where
  hk : 1 ≤ I.k
  hi1 : 1 ≤ I.i
  hik : I.i ≤ I.k
  hnorm : I.G.IsNormal
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hAfter : TubrAfterSmallInv I.G I.k I.i I.S0
  hAd : I.L.AddrsOk I.S0 w
  hCaps : TubrSweepCaps I.G I.k I.r w I.S0 I.hPtr I.tankRem
  -- Sweep scratch lengths
  hqL : I.q.length = I.S0.capN
  hl2aL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.l2a.length
  heiL : 3 * I.G.edges.card ≤ I.edgeIds.length
  hlvL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.lvBuf.length
  hnmL : 6 * I.G.edges.card + 1 ≤ I.nodeMap.length
  hqbL : 6 * I.G.edges.card + 1 ≤ I.qBuf.length
  -- `tubrBig` scratch lengths
  hiBufL : 2 * tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.iBuf.length
  hxBufL : I.k ≤ I.xBuf.length
  hvOL : max I.r I.k * I.iBuf.length ≤ I.vOut.length
  hbOL : max I.r I.k * I.iBuf.length ≤ I.bdOut.length
  hcbL : tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.cb.length
  hmbL : I.mb.length = 4
  hqLcL : tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.qb.length
  houtL : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) (max I.r I.k) + 1) ≤ I.out.length
  hcBufL : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) ≤ I.cBuf.length
  hcBufSL : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) ≤ I.cBufS.length
  hh0ToSL : 6 * I.G.edges.card ≤ I.h0ToS.length
  hqArrL : 6 * I.G.edges.card ≤ I.qArr.length
  hvOSL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.vOutS.length
  hbOSL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.bdOutS.length
  hgbdL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.gBdOut.length
  htcL : 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k ≤ I.touched.length
  hmoL : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) ≤ I.mapOut.length
  -- Word bounds
  hwSZ : 18 * (max I.r I.k + 1) * I.G.edges.card + 18 * I.G.edges.card * I.k + 20 < 2 ^ w
  hwI : I.iBuf.length + 2 < 2 ^ w
  hwO : I.out.length + 2 < 2 ^ w
  hwrT : max I.r I.k * tubrEnumT (chipH I.k) (max I.r I.k) + 2 < 2 ^ w
  hwDS : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) +
    6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k + 10 < 2 ^ w
  hw28 : 28 < 2 ^ w

/-- Specification of `tubrPhaseBig`. -/
def tubrPhaseBigSpec (w : ℕ) : Spec TubrPhaseBigIn where
  pre := fun I args =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qLcP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ)
      (vOutSP : ℕ) (bdOutSP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (r0 : ℕ) (r1 : ℕ) (r2 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
      ⌜args = [I.L.descP, I.i, chipH I.i, chipH I.k, max I.r I.k, I.hPtr,
          qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qLcP, emP, outP, posP, cBufP, resP,
          h0ToSP, qArrP, cBufSP,
          vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        I.Ok w ∧
        qP + I.q.length < 2 ^ w ∧ l2aP + I.l2a.length < 2 ^ w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧ lvBufP + I.lvBuf.length < 2 ^ w ∧
        gMarkBufP + I.S0.hg.capV < 2 ^ w ∧ nodeMapP + I.nodeMap.length < 2 ^ w ∧
        qBufP + I.qBuf.length < 2 ^ w ∧
        iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        hdrP + 2 < 2 ^ w ∧ cntP + (chipH I.k + 1 + 1) < 2 ^ w ∧ mP + 4 < 2 ^ w ∧
        qLcP + I.qb.length < 2 ^ w ∧ emP + 12 * I.G.edges.card < 2 ^ w ∧
        outP + I.out.length < 2 ^ w ∧ cBufP + I.cBuf.length < 2 ^ w ∧ resP + 3 < 2 ^ w ∧
        h0ToSP + I.h0ToS.length < 2 ^ w ∧ qArrP + I.qArr.length < 2 ^ w ∧
        cBufSP + I.cBufS.length < 2 ^ w ∧
        vOutSP + I.vOutS.length < 2 ^ w ∧ bdOutSP + I.bdOutS.length < 2 ^ w ∧
        gBdOutP + I.gBdOut.length < 2 ^ w ∧ tcP + I.touched.length < 2 ^ w ∧
        moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * Assn.tank I.hPtr I.tankRem *
      tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
        h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        I.S0.hg.capV I.G.edges.card I.k
        I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
        I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf
        I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut
        a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1
  post := fun I args hPtr' =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qLcP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ)
      (vOutSP : ℕ) (bdOutSP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (r0' : ℕ) (r1' : ℕ) (r2' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ) (d0' : ℕ) (d1' : ℕ)
      (S' : SBDState)
      (q' : List ℕ) (l2a' : List ℕ) (edgeIds' : List ℕ) (lvBuf' : List ℕ) (nodeMap' : List ℕ) (qBuf' : List ℕ)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (cBuf' : List ℕ)
      (h0ToS' : List ℕ) (qArr' : List ℕ) (cBufS' : List ℕ)
      (vOutS' : List ℕ) (bdOutS' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ),
      ⌜args = [I.L.descP, I.i, chipH I.i, chipH I.k, max I.r I.k, I.hPtr,
          qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qLcP, emP, outP, posP, cBufP, resP,
          h0ToSP, qArrP, cBufSP,
          vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        TubrStageInv I.G I.k I.i S' ∧
        TubrSweepPoolPost I.G I.k I.r I.S0 S' I.hPtr hPtr' ∧
        I.L.AddrsOk S' w ∧
        q'.length = I.q.length ∧ l2a'.length = I.l2a.length ∧
        edgeIds'.length = I.edgeIds.length ∧ lvBuf'.length = I.lvBuf.length ∧
        nodeMap'.length = I.nodeMap.length ∧ qBuf'.length = I.qBuf.length ∧
        iBuf'.length = I.iBuf.length ∧ xBuf'.length = I.xBuf.length ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        cb'.length = I.cb.length ∧ mb'.length = 4 ∧ qb'.length = I.qb.length ∧
        out'.length = I.out.length ∧ cBuf'.length = I.cBuf.length ∧
        h0ToS'.length = I.h0ToS.length ∧ qArr'.length = I.qArr.length ∧
        cBufS'.length = I.cBufS.length ∧ vOutS'.length = I.vOutS.length ∧
        bdOutS'.length = I.bdOutS.length ∧ gBdOut'.length = I.gBdOut.length ∧
        touched'.length = I.touched.length ∧ mapOut'.length = I.mapOut.length⌝ *
      sbdAssn I.L S' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
        h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        I.S0.hg.capV I.G.edges.card I.k
        q' l2a' edgeIds' lvBuf' nodeMap' qBuf'
        iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf'
        h0ToS' qArr' cBufS' vOutS' bdOutS' gBdOut' touched' mapOut'
        a0' a1' z' r0' r1' r2' b0' b1' c0' c1' d0' d1'

/-! ## Pure loop invariant & step helpers -/

private lemma pb_enumT_mono {i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrEnumT (chipH i) r ≤ tubrEnumT (chipH k) r := by
  unfold tubrEnumT
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.add_le_add_right (chipH_mono hi hik) 1) r)

private lemma pb_enumB_mono {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrEnumEdgeBound (chipH i) i ≤ tubrEnumEdgeBound (chipH k) k := by
  unfold tubrEnumEdgeBound
  exact Nat.mul_le_mul_left 2
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (chipH_mono hi hik) 2) (i + 1)).trans
      (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))

/-- Torso property established by Phase C on every visited / newly created internal node. -/
private def BigTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
  (H.IsTangleUnbreakable k ∧
    ∀ p, 1 ≤ p → p ≤ i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)

private lemma bigTorsoOK_iso {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) (h : BigTorsoOK k i H₁) : BigTorsoOK k i H₂ := by
  rcases h with hle | ⟨htunb, hno⟩
  · exact Or.inl (φ.card_verts_eq.symm ▸ hle)
  · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mpr htunb, fun p hp1 hpi => φ.no_chip_iff.mpr (hno p hp1 hpi)⟩

/-- Pure loop invariant for `tubrPhaseBig` after processing `q[0 .. idx - 1]`. -/
private structure PhaseBigInv (w : ℕ) (I : TubrPhaseBigIn) (q : List ℕ) (n idx : ℕ)
    (SC : SBDState) (hPtrC : ℕ) : Prop where
  hidx : idx ≤ n
  hn_le : n ≤ I.S0.capN
  hq_len : q.length = I.S0.capN
  hTop : I.S0.IsTopOrder (q.take n)
  hVA : SC.ValidAdh I.G
  hAd : I.L.AddrsOk SC w
  hCapsEq : SC.capN = I.S0.capN ∧ SC.capTE = I.S0.capTE ∧ SC.capA = I.S0.capA ∧
    SC.capVG = I.S0.capVG ∧ SC.hg.capV = I.S0.hg.capV ∧ SC.hg.capE = I.S0.hg.capE ∧
    SC.hg.capI = I.S0.hg.capI
  hseps : ∀ x y : SC.ActiveNode, SC.activeTree.Adj x y →
    2 ≤ SC.activeTree.degree x → 2 ≤ SC.activeTree.degree y →
    (hVA.valid.toSBD.adh x y).card < I.k ∧ I.G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)
  hunvis : ∀ j, idx ≤ j → j < n →
    let u := q.getD j 0
    u < I.S0.nodeNext ∧ SC.nActive.getD u 0 = 1 ∧
    SC.nIsLeaf.getD u 0 = I.S0.nIsLeaf.getD u 0 ∧
    SC.nDeg.getD u 0 = I.S0.nDeg.getD u 0 ∧
    SC.nSize.getD u 0 = I.S0.nSize.getD u 0 ∧
    (SC.nIsLeaf.getD u 0 = 0 → SC.torsoHGraph u = I.S0.torsoHGraph u)
  htorsos : ∀ z : SC.ActiveNode, 2 ≤ SC.activeTree.degree z →
    ((∃ j, idx ≤ j ∧ j < n ∧ q.getD j 0 = z.1) ∧
      ((hVA.valid.toSBD.torso z).verts.card ≤ 6 * chipH I.k ∨
        (hVA.valid.toSBD.torso z).IsTangleUnbreakable I.k)) ∨
    BigTorsoOK I.k I.i (hVA.valid.toSBD.torso z)
  h_nN : SC.nodeNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.nodeNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_teN : SC.teNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.teNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_adhN : SC.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q 0 n
  h_vN : SC.vNext + 3 * tubrSweepRemSize I.S0 q idx n + 2 * I.k * tubrSweepRemDeg I.S0 q idx n ≤
    I.S0.vNext + 3 * tubrSweepRemSize I.S0 q 0 n + 2 * I.k * tubrSweepRemDeg I.S0 q 0 n
  h_eN : SC.hg.edgeNext + 9 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.hg.edgeNext + 9 * tubrSweepRemDeg I.S0 q 0 n
  h_iN : SC.hg.incNext + 6 * I.k * tubrSweepRemDeg I.S0 q idx n + tubrSweepRemSize I.S0 q idx n ≤
    I.S0.hg.incNext + 6 * I.k * tubrSweepRemDeg I.S0 q 0 n + tubrSweepRemSize I.S0 q 0 n
  h_num : SC.hg.numEdges + 6 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.hg.numEdges + 6 * tubrSweepRemDeg I.S0 q 0 n
  h_tot : SC.hg.totalInc + 6 * I.k * tubrSweepRemDeg I.S0 q idx n + tubrSweepRemSize I.S0 q idx n ≤
    I.S0.hg.totalInc + 6 * I.k * tubrSweepRemDeg I.S0 q 0 n + tubrSweepRemSize I.S0 q 0 n
  h_vDeg : ∀ lv < I.S0.hg.capV,
    SC.hg.vDeg.getD lv 0 + 9 * tubrSweepRemDeg I.S0 q idx n ≤
      I.S0.hg.vDeg.getD lv 0 + 9 * tubrSweepRemDeg I.S0 q 0 n
  h_hPtr_ge : I.hPtr ≤ hPtrC
  h_hPtr : hPtrC + 150 * tubrSweepRemSize I.S0 q idx n + 250 * I.k * tubrSweepRemDeg I.S0 q idx n ≤
    I.hPtr + 150 * tubrSweepRemSize I.S0 q 0 n + 250 * I.k * tubrSweepRemDeg I.S0 q 0 n

/-- Tank space bound for Phase C's local `St0` + shadow `H0`: `≤ 150 * sz + 250 * k * d`. -/
private lemma phaseBig_space_le {d nV sumI sz i k : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz) (hik : i ≤ k) :
    sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * sumI + d * i) (nV + 2 * sumI + 2 * (d * i))
      (5 * d) (1 + 4 * sumI + 3 * (d * i)) nV +
    hgSpace nV (2 * d) (1 + sumI + d * i) ≤ 150 * sz + 250 * k * d := by
  unfold sbdSpace hgSpace
  have h1 : 30 * (d * i) ≤ 250 * k * d := by
    calc 30 * (d * i) = 30 * i * d := by ring
      _ ≤ 250 * k * d := Nat.mul_le_mul_right d (by wr_omega)
  wr_omega

/-- Arithmetic cost bound for one refined torso in `tubrPhaseBig`. -/
private lemma phaseBig_step_cost_arith {d nV sumI sz i k r stVN stAN repW : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz) (hik : i ≤ k)
    (hVN : stVN ≤ nV + 2 * sumI + 2 * (d * i)) (hAN : stAN ≤ 1 + 2 * sumI + d * i)
    (hRep : repW ≤ 50 * (nV + 2 * sumI + 2 * (d * i)) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000) :
    (70 * d + 90 * sumI + 160) + 500 + 180 + (620 * d + 360 * sumI + 45 * nV + 650) +
      tubrBigCost d i (max r k) sumI +
      (60 * stVN + 60 * stAN + 160) + 30 + repW + 300 ≤
    tubrPhaseBigUnit i k r * sz := by
  wr_set rE := max r k
  unfold tubrBigCost tubrPhaseBigUnit
  have h1 : 3 * d * tubrBigStepCost i rE ≤ 3 * tubrBigStepCost i rE * sz := by
    calc 3 * d * tubrBigStepCost i rE = 3 * tubrBigStepCost i rE * d := by ring
      _ ≤ 3 * tubrBigStepCost i rE * sz := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : 2000 * d * i + 280 * (d * i) ≤ 2500 * k * sz := by
    calc 2000 * d * i + 280 * (d * i) = 2280 * i * d := by ring
      _ ≤ 2500 * k * sz := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h3 : 600 * (2 * d + 1) * rE ≤ 1800 * (rE + 1) * sz := by
    have ha : 2 * d + 1 ≤ 3 * sz := by wr_omega
    calc 600 * (2 * d + 1) * rE
        ≤ 600 * (3 * sz) * (rE + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 ha) (Nat.le_succ _)
      _ = 1800 * (rE + 1) * sz := by ring
  have h4 : (3 * tubrBigStepCost i rE + 2500 * k + 1800 * (rE + 1) + 25000) * sz =
      3 * tubrBigStepCost i rE * sz + 2500 * k * sz + 1800 * (rE + 1) * sz + 25000 * sz := by ring
  change _ ≤ (3 * tubrBigStepCost i rE + 2500 * k + 1800 * (rE + 1) + 25000) * sz
  rw [h4]
  wr_linarith

/-- Pure step lemma advancing `PhaseBigInv` when node `t = q[idx]` is skipped. -/
private lemma phaseBig_step_skip {w : ℕ} {I : TubrPhaseBigIn} {q : List ℕ} {n idx hPtrC : ℕ}
    {SC : SBDState} (hinv : PhaseBigInv w I q n idx SC hPtrC) (hidx_lt : idx < n)
    (hskip : SC.nIsLeaf.getD (q.getD idx 0) 0 ≠ 0 ∨
      (SC.torsoHGraph (q.getD idx 0)).verts.card ≤ 6 * chipH I.k) :
    PhaseBigInv w I q n (idx + 1) SC hPtrC := by
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have hD_le : tubrSweepRemDeg I.S0 q (idx + 1) n ≤ tubrSweepRemDeg I.S0 q idx n := by wr_omega
  have hS_le : tubrSweepRemSize I.S0 q (idx + 1) n ≤ tubrSweepRemSize I.S0 q idx n := by wr_omega
  refine ⟨by wr_omega, hinv.hn_le, hinv.hq_len, hinv.hTop, hinv.hVA, hinv.hAd, hinv.hCapsEq,
    hinv.hseps, fun j hj1 hj2 => hinv.hunvis j (by wr_omega) hj2, ?_,
    by have := hinv.h_nN; wr_omega, by have := hinv.h_teN; wr_omega,
    by have := hinv.h_adhN; have := Nat.mul_le_mul_left (3 * I.k) hD_le; wr_omega,
    by have := hinv.h_vN; have := Nat.mul_le_mul_left (2 * I.k) hD_le; wr_omega,
    by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    fun lv hlv => by have := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge,
    by have := hinv.h_hPtr; have := Nat.mul_le_mul_left (250 * I.k) hD_le; wr_omega⟩
  intro z hz
  rcases hinv.htorsos z hz with ⟨⟨j, hj1, hj2, hjeq⟩, hsmall | htunb⟩ | hok
  · by_cases hji : j = idx
    · subst hji
      rcases hskip with hleaf | hcard
      · have h0 : SC.nIsLeaf.getD z.1 0 = 0 := by
          rcases (hinv.hVA.valid.leaf_flag z).2 with h0 | h1
          · exact h0
          · have := (hinv.hVA.valid.leaf_flag z).1.mp h1; wr_omega
        exact (hleaf (hjeq.symm ▸ h0)).elim
      · right
        let φ := SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA hz
        exact Or.inl (by rw [φ.card_verts_eq, ← hjeq]; exact hcard)
    · exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq⟩, Or.inl hsmall⟩
  · by_cases hji : j = idx
    · subst hji
      rcases hskip with hleaf | hcard
      · have h0 : SC.nIsLeaf.getD z.1 0 = 0 := by
          rcases (hinv.hVA.valid.leaf_flag z).2 with h0 | h1
          · exact h0
          · have := (hinv.hVA.valid.leaf_flag z).1.mp h1; wr_omega
        exact (hleaf (hjeq.symm ▸ h0)).elim
      · right
        let φ := SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA hz
        exact Or.inl (by rw [φ.card_verts_eq, ← hjeq]; exact hcard)
    · exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq⟩, Or.inr htunb⟩
  · exact Or.inr hok

/-- Pure step lemma advancing `PhaseBigInv` after refining internal node `t = q[idx]` with
`tubrBig` (parameter `i`) and splicing into `SC` via `sbdReplaceNode`. -/
private lemma phaseBig_step_refine {w : ℕ} {I : TubrPhaseBigIn} {q : List ℕ} {n idx hPtrC hPtr' : ℕ}
    {SC St0 St' S' : SBDState} {l2a vm nodeMap : List ℕ} {bgIn : TubrBigIn}
    (hOk : I.Ok w) (hinv : PhaseBigInv w I q n idx SC hPtrC) (hidx_lt : idx < n)
    (ht_int : SC.nIsLeaf.getD (q.getD idx 0) 0 = 0)
    (ht_deg : 2 ≤ SC.activeTree.degree ⟨q.getD idx 0,
      lt_of_lt_of_le (hinv.hunvis idx (le_refl _) hidx_lt).1 (hinv.hCapsEq.1 ▸ hOk.hAfter.choose.valid.nodeNext_le),
      (hinv.hunvis idx (le_refl _) hidx_lt).2.1⟩)
    (hcomp : VertCompaction (SC.torsoHGraph (q.getD idx 0)) bgIn.nV l2a vm)
    (hGc_eq : bgIn.Gc = compactHGraph (SC.torsoHGraph (q.getD idx 0)) (fun av => vm.getD av 0 - 1))
    (hk_eq : bgIn.k = I.i) (hd_eq : bgIn.d = SC.nDeg.getD (q.getD idx 0) 0)
    (hSt0_eq : bgIn.St0 = St0)
    (hSt0_nN : St0.nodeNext = bgIn.d + 1) (hSt0_teN : St0.teNext = bgIn.d + 1)
    (hSt0_vN : St0.vNext = bgIn.nV) (hSt0_capVG : St0.capVG = bgIn.nV)
    (hSt0_tot : St0.hg.totalInc = SC.nSize.getD (q.getD idx 0) 0 - bgIn.d)
    (hVbig : 6 * chipH I.k < bgIn.nV)
    (hBgP : TubrBigPost bgIn St')
    (hR : IsReplacedState SC (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) S' (q.getD idx 0) nodeMap)
    (hVA' : S'.ValidAdh I.G) (hAd' : I.L.AddrsOk S' w)
    (hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext +
      2 * countIntEdges (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_iN : S'.hg.incNext = SC.hg.incNext +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_num : S'.hg.numEdges = SC.hg.numEdges +
      2 * countIntEdges (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.teNext)
    (hS'_tot : S'.hg.totalInc ≤ SC.hg.totalInc +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_vDeg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 +
      2 * countIntEdges (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV) St'.nodeNext)
    (hPtr_ge : hPtrC ≤ hPtr')
    (hPtr_step : hPtr' ≤ hPtrC + 150 * SC.nSize.getD (q.getD idx 0) 0 + 250 * I.k * bgIn.d) :
    PhaseBigInv w I q n (idx + 1) S' hPtr' := by
  wr_set t := q.getD idx 0
  have hunv_t := hinv.hunvis idx (le_refl _) hidx_lt
  have ht_cap : t < SC.capN := lt_of_lt_of_le hunv_t.1 (hinv.hCapsEq.1 ▸ hOk.hAfter.choose.valid.nodeNext_le)
  have ht_act : SC.nActive.getD t 0 = 1 := hunv_t.2.1
  let tN : SC.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have ht_leaf_sc : SC.nIsLeaf.getD t 0 = 0 := by
    rcases (hinv.hVA.valid.leaf_flag tN).2 with h0 | h1
    · exact h0
    · have := (hinv.hVA.valid.leaf_flag tN).1.mp h1; wr_omega
  have ht_leaf0 : I.S0.nIsLeaf.getD t 0 = 0 := by
    have := hunv_t.2.2.1; dsimp only [t] at ht_leaf_sc ⊢; wr_omega
  have ht_deg0 : I.S0.nDeg.getD t 0 = bgIn.d := by rw [hd_eq, hunv_t.2.2.2.1]
  have ht_sz0 : I.S0.nSize.getD t 0 = SC.nSize.getD t 0 := hunv_t.2.2.2.2.1.symm
  have hsaF_t : SBDState.saF I.S0 t = SC.nSize.getD t 0 := by
    unfold SBDState.saF; simp only [ht_leaf0, ↓reduceIte, ht_sz0]
  dsimp only [t] at ht_leaf0 ht_deg0
  simp only [ht_leaf0, ↓reduceIte, ht_deg0] at hD_step
  rw [hsaF_t] at hS_step
  have ⟨hd_card, hsum_d, hnV_le_sum⟩ := torso_d_and_sumInc hinv.hVA ht_deg
  have hd_ge3 : 3 ≤ bgIn.d := by
    rw [hd_eq]
    exact deg_ge3_of_verts_gt_six_chipH hOk.hk hinv.hVA hOk.hrk hOk.hr3
      (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg (by rw [hcomp.card_verts]; exact hVbig)
  have hnV1 : 1 ≤ bgIn.nV := by have := (chipH_bounds hOk.hk).1; wr_omega
  have hGc_iso_torso : HGraphIso bgIn.Gc (hinv.hVA.valid.toSBD.torso tN)
      ((fun av => SC.vGlob.getD av 0) ∘ (fun lv => l2a.getD lv 0))
      ((arenaEdgeNbr hinv.hVA.valid tN ht_deg) ∘ id) := by
    rw [hGc_eq]
    exact hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg)
  have htN_big : 6 * chipH I.k < (hinv.hVA.valid.toSBD.torso tN).verts.card := by
    rw [hGc_iso_torso.card_verts_eq, hGc_eq, ← hcomp.compactHGraph_iso.card_verts_eq, hcomp.card_verts]
    exact hVbig
  have htN_tubr : (hinv.hVA.valid.toSBD.torso tN).IsTangleUnbreakable I.k := by
    rcases hinv.htorsos tN ht_deg with ⟨_, hle | htunb⟩ | (hle | ⟨htunb, _⟩)
    · wr_omega
    · exact htunb
    · wr_omega
    · exact htunb
  have hGc_tubr : bgIn.Gc.IsTangleUnbreakable I.k :=
    hGc_iso_torso.isTangleUnbreakable_iff.mp htN_tubr
  have hGc_norm : bgIn.Gc.IsNormal :=
    hGc_iso_torso.isNormal_iff.mp (hinv.hVA.valid.toSBD.torso_isNormal ht_deg)
  have hBg_tr : ∀ {H : HGraph ℕ ℕ} {i' : ℕ} (hH : bgIn.Gc = H) (hi' : bgIn.k = i')
      (hHn : H.IsNormal) (hHt : H.IsTangleUnbreakable I.k) (hi'le : i' ≤ I.k) (hi'1 : 1 ≤ i'),
      ∃ hVA_c : St'.ValidAdh H,
        (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
          2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
          (hVA_c.valid.toSBD.adh x y).card < I.k ∧
            H.IsDoublyTriWellLinked (hVA_c.valid.toSBD.edgeSide x y)) ∧
        (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
          BigTorsoOK I.k i' (hVA_c.valid.toSBD.torso z)) := by
    intro H i' hH hi' hHn hHt hi'le hi'1
    rcases hH with rfl; rcases hi' with rfl
    have hseps_c : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
        2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
        (hBgP.validAdh.valid.toSBD.adh x y).card < I.k ∧
          bgIn.Gc.IsDoublyTriWellLinked (hBgP.validAdh.valid.toSBD.edgeSide x y) := fun x y hxy hx hy =>
      ⟨lt_of_lt_of_le (hBgP.seps x y hxy hx hy).1 hi'le, (hBgP.seps x y hxy hx hy).2⟩
    refine ⟨hBgP.validAdh, hseps_c, fun z hz => ?_⟩
    rcases hBgP.torsos z hz with hle | ⟨_, hno⟩
    · exact Or.inl (hle.trans (Nat.mul_le_mul_left 6 (chipH_mono hi'1 hi'le)))
    · have hz_tunb : (hBgP.validAdh.valid.toSBD.torso z).IsTangleUnbreakable I.k :=
        SuperbranchDecomp.torso_isTangleUnbreakable_of_dtwl hHn hHt hBgP.validAdh.valid.toSBD
          (fun x y hxy hx hy => (hseps_c x y hxy hx hy).2) hz
      exact Or.inr ⟨hz_tunb, hno⟩
  obtain ⟨hVA_c, hsepsSt, htorsosSt⟩ := hBg_tr hGc_eq hk_eq (hGc_eq ▸ hGc_norm) (hGc_eq ▸ hGc_tubr) hOk.hik hOk.hi1
  have hSt'_capVG : St'.capVG = bgIn.nV := hBgP.caps.2.2.2.1.trans (hSt0_eq ▸ hSt0_capVG)
  obtain ⟨hseps', htorsos'⟩ := tubr_replace_torso_transfer (P_new := BigTorsoOK I.k I.i)
    bigTorsoOK_iso hinv.hVA ht_cap ht_act ht_deg hnV1 hcomp hVA_c hSt'_capVG
    hinv.hseps hsepsSt htorsosSt hR hVA'
  wr_set StL := liftedSBDStateSafe St' l2a bgIn.nV SC.hg.capV
  have hSt'_nN : St'.nodeNext ≤ 2 * bgIn.d + 1 := by have := hBgP.nodeNext_le; rw [hSt0_eq, hSt0_nN] at this; wr_omega
  have hSt'_teN : St'.teNext ≤ 2 * bgIn.d + 1 := by have := hBgP.teNext_le; rw [hSt0_eq, hSt0_teN] at this; wr_omega
  have hSt'_vN : St'.vNext ≤ 3 * SC.nSize.getD t 0 + 2 * I.k * bgIn.d := by
    have h1 := hBgP.vNext_le; rw [hSt0_eq, hSt0_vN, hSt0_tot, hk_eq] at h1
    have h2 : (∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card) + SC.nDeg.getD t 0 =
        SC.nSize.getD t 0 := hsum_d
    have hV_le : bgIn.nV ≤ ∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card := by
      rw [← hcomp.card_verts]; exact hnV_le_sum
    have hd_t : bgIn.d = SC.nDeg.getD t 0 := hd_eq
    have hdi : 2 * (bgIn.d * I.i) ≤ 2 * I.k * bgIn.d := by
      calc 2 * (bgIn.d * I.i) = 2 * I.i * bgIn.d := by ring
        _ ≤ 2 * I.k * bgIn.d := Nat.mul_le_mul_right bgIn.d (by have := hOk.hik; wr_omega)
    change St'.vNext ≤ bgIn.nV + 2 * (SC.nSize.getD t 0 - bgIn.d + bgIn.d * I.i) at h1
    wr_omega
  have hnI_le : countIntNodes StL St'.nodeNext ≤ 3 * bgIn.d :=
    (countIntNodes_le StL St'.nodeNext).trans (by wr_omega)
  have hnE_le : countIntEdges StL St'.teNext ≤ 3 * bgIn.d :=
    (countIntEdges_le StL St'.teNext).trans (by wr_omega)
  have hnL_le : countLeaves StL St'.nodeNext ≤ 3 * bgIn.d :=
    (countLeaves_le StL St'.nodeNext).trans (by wr_omega)
  have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav => by
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
    rw [SC.torsoHGraph_inc_of_mem he] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact lt_of_lt_of_le (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half tN ht_deg h hh).1 av hve).1
      hinv.hVA.valid.vNext_le
  obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hVA_c hSt'_capVG hH_lt
  have hsA_le : sumIntEdgeAdh StL St'.teNext ≤ 3 * I.k * bgIn.d := by
    have h1 : ∀ m ≤ St'.teNext, sumIntEdgeAdh StL m ≤ m * I.k := by
      intro m hm
      induction m with
      | zero => simp [sumIntEdgeAdh]
      | succ m ih =>
        have hih := ih (by wr_omega)
        unfold sumIntEdgeAdh
        split_ifs with h
        · have hact : StL.isActiveTE m := ⟨h.1, h.2.1, h.2.2.1⟩
          have hv' := hVAl.valid.te_valid m hact
          have hlen_eq : StL.teAdhLen.getD m 0 =
              (hVAl.valid.toSBD.adh ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
                ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩).card := by
            have h1 := hVAl.valid.adh_sll m hact
            have h2 := hVAl.adh_eq m hact
            rw [← h1.2.1, ← List.length_map (fun a => StL.aVert.getD a 0), ← List.toFinset_card_of_nodup h1.2.2.1, h2]
          have hcard_lt : StL.teAdhLen.getD m 0 < I.k := by
            rw [hlen_eq]
            wr_set u : StL.ActiveNode := ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
            wr_set v : StL.ActiveNode := ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩
            have hadj : StL.activeTree.Adj u v := ⟨fun heq => hv'.2.2.2.2.1 (congrArg Subtype.val heq), m, hact, Or.inl ⟨rfl, rfl⟩⟩
            have hu2 : 2 ≤ StL.activeTree.degree u := hVAl.valid.deg_ge2_of_isLeaf_zero u h.2.2.2.1
            have hv2 : 2 ≤ StL.activeTree.degree v := hVAl.valid.deg_ge2_of_isLeaf_zero v h.2.2.2.2
            rw [((hl_props hVAl).2.1 u v hadj).2.1]; exact (hsepsSt u v hadj hu2 hv2).1
          calc sumIntEdgeAdh StL m + StL.teAdhLen.getD m 0 ≤ m * I.k + I.k := by wr_omega
            _ = (m + 1) * I.k := by ring
        · exact hih.trans (Nat.mul_le_mul_right I.k (by wr_omega))
    have h2 := h1 St'.teNext le_rfl
    calc sumIntEdgeAdh StL St'.teNext ≤ St'.teNext * I.k := h2
      _ ≤ (3 * bgIn.d) * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
      _ = 3 * I.k * bgIn.d := by ring
  have hsDst_le : sumLeafDstInc StL St'.nodeNext ≤ SC.nSize.getD t 0 := by
    have hsum_d' : (∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card) + SC.nDeg.getD t 0 =
        SC.nSize.getD t 0 := hsum_d
    exact (sumLeafDstInc_le_sum_inc hinv.hVA.valid ht_cap ht_act ht_deg hVAl).trans (by wr_omega)
  have hmul2k : 2 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + bgIn.d) =
      2 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 2 * I.k * bgIn.d := Nat.mul_add _ _ _
  have hmul3k : 3 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + bgIn.d) =
      3 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 3 * I.k * bgIn.d := Nat.mul_add _ _ _
  have hmul6k : 6 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + bgIn.d) =
      6 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 6 * I.k * bgIn.d := Nat.mul_add _ _ _
  have hmul250k : 250 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + bgIn.d) =
      250 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 250 * I.k * bgIn.d := Nat.mul_add _ _ _
  have h23 : 2 * (3 * I.k * bgIn.d) = 6 * I.k * bgIn.d := by ring
  have hStL_nN : StL.nodeNext = St'.nodeNext := rfl
  have hStL_teN : StL.teNext = St'.teNext := rfl
  have hStL_vN : StL.vNext = St'.vNext := rfl
  change S'.hg.incNext = SC.hg.incNext + 2 * sumIntEdgeAdh StL St'.teNext + sumLeafDstInc StL St'.nodeNext at hS'_iN
  change S'.hg.totalInc ≤ SC.hg.totalInc + 2 * sumIntEdgeAdh StL St'.teNext + sumLeafDstInc StL St'.nodeNext at hS'_tot
  refine ⟨by wr_omega, hinv.hn_le, hinv.hq_len, hinv.hTop, hVA', hAd',
    ⟨hR.caps.1.trans hinv.hCapsEq.1, hR.caps.2.1.trans hinv.hCapsEq.2.1,
     hR.caps.2.2.1.trans hinv.hCapsEq.2.2.1, hR.caps.2.2.2.1.trans hinv.hCapsEq.2.2.2.1,
     hR.caps.2.2.2.2.1.trans hinv.hCapsEq.2.2.2.2.1, hR.caps.2.2.2.2.2.1.trans hinv.hCapsEq.2.2.2.2.2.1,
     hR.caps.2.2.2.2.2.2.trans hinv.hCapsEq.2.2.2.2.2.2⟩,
    hseps', ?_, ?_,
    by have := hinv.h_nN; have := hR.nodeNext_eq; rw [hStL_nN] at this; wr_omega,
    by have := hinv.h_teN; have := hR.teNext_eq; rw [hStL_teN] at this; wr_omega,
    by have := hinv.h_adhN; have := hR.adhNext_eq; rw [hStL_teN] at this; rw [hD_step, hmul3k] at ‹SC.adhNext + _ ≤ _›; wr_omega,
    by have h1 := hinv.h_vN; have h2 := hR.vNext_eq; rw [hStL_vN] at h2; rw [hS_step, hD_step, hmul2k] at h1; wr_omega,
    by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    fun lv hlv => by
      have h1 := hS'_vDeg lv (hinv.hCapsEq.2.2.2.2.1.symm ▸ hlv)
      have h2 := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge.trans hPtr_ge,
    by have := hinv.h_hPtr; rw [hS_step, hD_step, hmul250k] at this; wr_omega⟩
  · intro j hj1 hj2
    have hu_old := hinv.hunvis j (by wr_omega) hj2
    have hne : q.getD j 0 ≠ t := fun heq => by
      have hlen_q : n ≤ q.length := by have := hinv.hn_le; have := hinv.hq_len; wr_omega
      have := SBDState.eq_of_getD_eq hinv.hTop.nodup hj2 hidx_lt hlen_q heq; wr_omega
    have hu_lt_SC : q.getD j 0 < SC.nodeNext :=
      hinv.hVA.valid.active_lt (q.getD j 0)
        (lt_of_lt_of_le hu_old.1 (hinv.hCapsEq.1 ▸ hOk.hAfter.choose.valid.nodeNext_le)) hu_old.2.1
    have hno := hR.node_old (q.getD j 0) hu_lt_SC hne
    refine ⟨hu_old.1, hno.1.trans hu_old.2.1, hno.2.1.trans hu_old.2.2.1,
      hno.2.2.2.1.trans hu_old.2.2.2.1, hno.2.2.2.2.1.trans hu_old.2.2.2.2.1, fun hlf' => ?_⟩
    have hlfC : SC.nIsLeaf.getD (q.getD j 0) 0 = 0 := by rw [← hno.2.1]; exact hlf'
    have hu_cap : q.getD j 0 < SC.capN := lt_of_lt_of_le hu_old.1 (hinv.hCapsEq.1 ▸ hOk.hAfter.choose.valid.nodeNext_le)
    have hu_deg : 2 ≤ SC.activeTree.degree ⟨q.getD j 0, hu_cap, hu_old.2.1⟩ :=
      hinv.hVA.valid.deg_ge2_of_isLeaf_zero _ hlfC
    exact (isReplacedState_other_torsoHGraph_eq hinv.hVA.valid ht_cap ht_act ht_deg hVAl.valid hR
      hu_cap hu_old.2.1 hne hu_deg).trans (hu_old.2.2.2.2.2 hlfC)
  · intro z hz
    rcases htorsos' z hz with ⟨u, huz, hune, hudeg, fV, fE, hIso⟩ | hok
    · rcases hinv.htorsos u hudeg with ⟨⟨j, hj1, hj2, hjeq⟩, hsmall | htunb⟩ | hok_u
      · have hne_j : j ≠ idx := fun h => hune (hjeq.symm.trans (by rw [h]))
        exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq.trans huz⟩, Or.inl (hIso.card_verts_eq.symm ▸ hsmall)⟩
      · have hne_j : j ≠ idx := fun h => hune (hjeq.symm.trans (by rw [h]))
        exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq.trans huz⟩, Or.inr (hIso.isTangleUnbreakable_iff.mpr htunb)⟩
      · exact Or.inr (bigTorsoOK_iso hIso hok_u)
    · exact Or.inr hok

/-! ## Spatial helpers, exit lemma, and `tubrPhaseBig_meets` -/

private lemma pbScr_split
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    Assn.list qP q * Assn.list l2aP l2a * Assn.list edgeIdsP edgeIds *
    tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 := rfl

private lemma pb_sbd_split_desc (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      pbFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn pbFrame; ac_rfl

private lemma pb_sbd_split_nodeMeta (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.nIsLeafP S.nIsLeaf * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
      pbFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        Assn.list L.nActiveP S.nActive * Assn.list L.nLeafEdgeP S.nLeafEdge *
        Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
        sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn sbdNodeAssn pbFrame; ac_rfl

private def pbPot (I : TubrPhaseBigIn) (q : List ℕ) (n idx : ℕ) : ℕ :=
  tubrPhaseBigUnit I.i I.k I.r * tubrSweepRemSize I.S0 q idx n + 80 * (n - idx) + 120

private lemma phaseBig_exit {w : ℕ} {I : TubrPhaseBigIn} {q : List ℕ} {n hPtrC : ℕ}
    {SC : SBDState} (hOk : I.Ok w) (hinv : PhaseBigInv w I q n n SC hPtrC) :
    TubrStageInv I.G I.k I.i SC ∧ TubrSweepPoolPost I.G I.k I.r I.S0 SC I.hPtr hPtrC := by
  have hVA0 := hOk.hAfter.choose
  have hD0 := tubrSweepRemDeg_le hVA0 hinv.hTop (by have := hinv.hn_le; have := hinv.hq_len; wr_omega)
  have hS0 := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hOk.hAfter.choose_spec.1 x y hxy hx hy).1) hinv.hTop
    (by have := hinv.hn_le; have := hinv.hq_len; wr_omega)
  have hDn := tubrSweepRemDeg_end I.S0 q n
  have hSn := tubrSweepRemSize_end I.S0 q n
  refine ⟨⟨hinv.hVA, hinv.hseps, fun z hz => ?_⟩,
    ⟨hinv.hCapsEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.h_hPtr_ge, ?_⟩⟩
  · rcases hinv.htorsos z hz with ⟨⟨j, hj1, hj2, _⟩, _⟩ | hok
    · wr_omega
    · exact hok
  · have := hinv.h_nN; rw [hDn] at this; wr_omega
  · have := hinv.h_teN; rw [hDn] at this; wr_omega
  · have := hinv.h_adhN; rw [hDn] at this
    have : 3 * I.k * tubrSweepRemDeg I.S0 q 0 n ≤ 9 * I.k * I.G.edges.card := by
      calc 3 * I.k * tubrSweepRemDeg I.S0 q 0 n
          ≤ 3 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0
        _ = 9 * I.k * I.G.edges.card := by ring
    wr_omega
  · have := hinv.h_vN; rw [hDn, hSn] at this
    have h1 : 3 * tubrSweepRemSize I.S0 q 0 n ≤ 9 * (max I.r I.k + 1) * I.G.edges.card := by
      calc 3 * tubrSweepRemSize I.S0 q 0 n
          ≤ 3 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 3 hS0
        _ = 9 * (max I.r I.k + 1) * I.G.edges.card := by ring
    have h2 : 2 * I.k * tubrSweepRemDeg I.S0 q 0 n ≤ 6 * I.k * I.G.edges.card := by
      calc 2 * I.k * tubrSweepRemDeg I.S0 q 0 n
          ≤ 2 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0
        _ = 6 * I.k * I.G.edges.card := by ring
    wr_omega
  · have := hinv.h_eN; rw [hDn] at this; wr_omega
  · have := hinv.h_iN; rw [hDn, hSn] at this
    have : 6 * I.k * tubrSweepRemDeg I.S0 q 0 n ≤ 18 * I.k * I.G.edges.card := by
      calc 6 * I.k * tubrSweepRemDeg I.S0 q 0 n
          ≤ 6 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0
        _ = 18 * I.k * I.G.edges.card := by ring
    wr_omega
  · have := hinv.h_num; rw [hDn] at this; wr_omega
  · have := hinv.h_tot; rw [hDn, hSn] at this
    have : 6 * I.k * tubrSweepRemDeg I.S0 q 0 n ≤ 18 * I.k * I.G.edges.card := by
      calc 6 * I.k * tubrSweepRemDeg I.S0 q 0 n
          ≤ 6 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0
        _ = 18 * I.k * I.G.edges.card := by ring
    wr_omega
  · intro lv hlv
    have := hinv.h_vDeg lv hlv; rw [hDn] at this; wr_omega
  · have := hinv.h_hPtr; rw [hDn, hSn] at this
    have h1 : 150 * tubrSweepRemSize I.S0 q 0 n ≤ 450 * (max I.r I.k + 1) * I.G.edges.card := by
      calc 150 * tubrSweepRemSize I.S0 q 0 n
          ≤ 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 150 hS0
        _ = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
    have h2 : 250 * I.k * tubrSweepRemDeg I.S0 q 0 n ≤ 750 * I.k * I.G.edges.card := by
      calc 250 * I.k * tubrSweepRemDeg I.S0 q 0 n
          ≤ 250 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0
        _ = 750 * I.k * I.G.edges.card := by ring
    wr_omega

private lemma pb_work_split_lv
    (lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k : ℕ)
    (lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    Assn.list lvBufP lvBuf *
    pbFrame (Assn.list gMarkBufP (List.replicate capV_S 0) *
      Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
      Assn.list emP (List.replicate (12 * mE) 0) * Assn.list iP iBuf * Assn.list xP xBuf *
      Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
      Assn.list cntP (List.replicate (chipH k + 1 + 1) 0) * Assn.list mP mb *
      Assn.list qLcP qb * Assn.list outP out * (posP ↦ z) *
      Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
      Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
      tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1) := by
  unfold tubrPhaseBigWorkAssn pbFrame; ac_rfl

private lemma pb_work_split_big
    (lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k i d rEff : ℕ)
    (lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ)
    (h2d : 2 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2)
    (hqb : tubrEnumT (chipH i) rEff + 1 ≤ qb.length) :
    tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      (2 * d) (chipH i) iBuf xBuf vOut bdOut cb mb (qb.take (tubrEnumT (chipH i) rEff + 1)) out cBuf
      a0 a1 z r0 r1 r2 *
    Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
    tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
      vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
    pbFrame (Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
      Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
      Assn.list (emP + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
      Assn.list (cntP + (chipH i + 1 + 1)) (List.replicate ((chipH k + 1 + 1) - (chipH i + 1 + 1)) 0) *
      Assn.list (qLcP + (tubrEnumT (chipH i) rEff + 1)) (qb.drop (tubrEnumT (chipH i) rEff + 1))) := by
  have hem : Assn.list emP (List.replicate (12 * mE) 0) =
      Assn.list emP (List.replicate (2 * d) 0) * Assn.list (emP + 2 * d) (List.replicate (12 * mE - 2 * d) 0) := by
    conv_lhs => rw [show 12 * mE = 2 * d + (12 * mE - 2 * d) by wr_omega]
    exact hg_list_replicate_split emP (2 * d) _
  have hcl : Assn.list cntP (List.replicate (chipH k + 1 + 1) 0) =
      Assn.list cntP (List.replicate (chipH i + 1 + 1) 0) *
      Assn.list (cntP + (chipH i + 1 + 1)) (List.replicate ((chipH k + 1 + 1) - (chipH i + 1 + 1)) 0) := by
    conv_lhs => rw [show chipH k + 1 + 1 = (chipH i + 1 + 1) + ((chipH k + 1 + 1) - (chipH i + 1 + 1)) by wr_omega]
    exact hg_list_replicate_split cntP (chipH i + 1 + 1) _
  have hq : Assn.list qLcP qb =
      Assn.list qLcP (qb.take (tubrEnumT (chipH i) rEff + 1)) *
      Assn.list (qLcP + (tubrEnumT (chipH i) rEff + 1)) (qb.drop (tubrEnumT (chipH i) rEff + 1)) := by
    conv_lhs => rw [← List.take_append_drop (tubrEnumT (chipH i) rEff + 1) qb]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left hqb]
  unfold tubrPhaseBigWorkAssn tubrBigFindAssn pbFrame
  rw [hem, hcl, hq]; ac_rfl

private lemma pb_work_join_big
    (lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k i d rEff : ℕ)
    (lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qbPref qbTail out cBuf h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ)
    (h2d : 2 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2)
    (hqbL : qbPref.length = tubrEnumT (chipH i) rEff + 1) :
    tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      (2 * d) (chipH i) iBuf xBuf vOut bdOut cb mb qbPref out cBuf a0 a1 z r0 r1 r2 *
    Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
    tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
      vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
    pbFrame (Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
      Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
      Assn.list (emP + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
      Assn.list (cntP + (chipH i + 1 + 1)) (List.replicate ((chipH k + 1 + 1) - (chipH i + 1 + 1)) 0) *
      Assn.list (qLcP + (tubrEnumT (chipH i) rEff + 1)) qbTail) =
    tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb (qbPref ++ qbTail) out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 := by
  have hem : Assn.list emP (List.replicate (12 * mE) 0) =
      Assn.list emP (List.replicate (2 * d) 0) * Assn.list (emP + 2 * d) (List.replicate (12 * mE - 2 * d) 0) := by
    conv_lhs => rw [show 12 * mE = 2 * d + (12 * mE - 2 * d) by wr_omega]
    exact hg_list_replicate_split emP (2 * d) _
  have hcl : Assn.list cntP (List.replicate (chipH k + 1 + 1) 0) =
      Assn.list cntP (List.replicate (chipH i + 1 + 1) 0) *
      Assn.list (cntP + (chipH i + 1 + 1)) (List.replicate ((chipH k + 1 + 1) - (chipH i + 1 + 1)) 0) := by
    conv_lhs => rw [show chipH k + 1 + 1 = (chipH i + 1 + 1) + ((chipH k + 1 + 1) - (chipH i + 1 + 1)) by wr_omega]
    exact hg_list_replicate_split cntP (chipH i + 1 + 1) _
  have hq : Assn.list qLcP (qbPref ++ qbTail) =
      Assn.list qLcP qbPref * Assn.list (qLcP + (tubrEnumT (chipH i) rEff + 1)) qbTail := by
    rw [Assn.list_append, hqbL]
  unfold tubrPhaseBigWorkAssn tubrBigFindAssn pbFrame
  rw [hem, hcl, hq]; ac_rfl

private lemma pb_work_split_rep
    (lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
     h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S mE k : ℕ)
    (lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS
     vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    Assn.list gMarkBufP (List.replicate capV_S 0) *
    Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
    pbFrame (Assn.list lvBufP lvBuf *
      Assn.list emP (List.replicate (12 * mE) 0) * Assn.list iP iBuf * Assn.list xP xBuf *
      Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
      Assn.list cntP (List.replicate (chipH k + 1 + 1) 0) * Assn.list mP mb *
      Assn.list qLcP qb * Assn.list outP out * (posP ↦ z) *
      Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
      Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
      tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1) := by
  unfold tubrPhaseBigWorkAssn pbFrame; ac_rfl

private structure PhaseBigWrap (P : Prop) : Prop where
  val : P

private lemma pb_st0_bounds {d nV sz ii w nodeNext teNext adhNext vNext edgeNext numEdges incNext totalInc
    capN capTE capA capV capE capI : ℕ}
    (hd3 : 3 ≤ d) (hsz_ge : d ≤ sz) (hnV : nV ≤ sz - d) (hsz4 : 6 * sz + 6 * (d * ii) + 20 < 2 ^ w)
    (hnN : nodeNext = d + 1) (hteN : teNext = d + 1) (haN : adhNext = 1 + (sz - d))
    (hvN : vNext = nV) (heN : edgeNext = d) (hnum : numEdges = d)
    (hiN : incNext = 1 + (sz - d)) (htot : totalInc = sz - d)
    (hcN : capN = 2 * d + 1) (hcTE : capTE = 2 * d + 1) (hcA : capA = 1 + 2 * (sz - d) + d * ii)
    (hcV : capV = nV + 2 * (sz - d) + 2 * (d * ii)) (hcE : capE = 5 * d) (hcI : capI = 1 + 4 * (sz - d) + 3 * (d * ii)) :
    nodeNext + d ≤ capN ∧ teNext + d ≤ capTE ∧ adhNext + (totalInc + d * ii) ≤ capA ∧
    vNext + 2 * (totalInc + d * ii) ≤ capV ∧ edgeNext + 4 * d ≤ capE ∧ incNext + 3 * (totalInc + d * ii) ≤ capI ∧
    nodeNext + d < 2 ^ w ∧ 2 * (teNext + d) < 2 ^ w ∧ adhNext + (totalInc + d * ii) < 2 ^ w ∧
    vNext + 2 * (totalInc + d * ii) + 1 < 2 ^ w ∧ 2 * (totalInc + d * ii) + 1 < 2 ^ w ∧
    numEdges + 2 * d + 4 < 2 ^ w ∧ totalInc + 2 * d * ii + 3 * (totalInc + d * ii) < 2 ^ w ∧
    d + 2 * (totalInc + d * ii) + 4 < 2 ^ w ∧ nV + 2 < 2 ^ w ∧ 2 * d + 2 < 2 ^ w := by
  have h2di : 2 * d * ii = 2 * (d * ii) := by ring
  wr_omega

private lemma pb_rep_bounds {w : ℕ} {I : TubrPhaseBigIn} {qBfs : List ℕ} {n idx d sz : ℕ}
    {SC StL : SBDState} {hPtrC : ℕ}
    (hOk : I.Ok w) (hinv : PhaseBigInv w I qBfs n idx SC hPtrC)
    (hD0_le : tubrSweepRemDeg I.S0 qBfs 0 n ≤ 3 * I.G.edges.card)
    (hS0_le : tubrSweepRemSize I.S0 qBfs 0 n ≤ 3 * (max I.r I.k + 1) * I.G.edges.card)
    (hD_t : tubrSweepRemDeg I.S0 qBfs idx n = tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d)
    (hS_step : tubrSweepRemSize I.S0 qBfs idx n = tubrSweepRemSize I.S0 qBfs (idx + 1) n + sz)
    (hd_le_3m : d ≤ 3 * I.G.edges.card) (hsz6_w : 6 * sz + 6 * (d * I.i) + 20 < 2 ^ w)
    (hStL_nN : StL.nodeNext ≤ 2 * d + 1)
    (hStL_vN_le : StL.vNext ≤ 3 * sz + 2 * I.k * d)
    (hnI_le2 : countIntNodes StL StL.nodeNext ≤ 2 * d + 1)
    (hnI_le : countIntNodes StL StL.nodeNext ≤ 3 * d)
    (hnE_le : countIntEdges StL StL.teNext ≤ 3 * d)
    (hnL_le : countLeaves StL StL.nodeNext ≤ 3 * d)
    (hsA_le : sumIntEdgeAdh StL StL.teNext ≤ 3 * I.k * d)
    (hsDst_le : sumLeafDstInc StL StL.nodeNext ≤ sz) :
    StL.nodeNext ≤ I.nodeMap.length ∧
    countIntNodes StL StL.nodeNext ≤ I.qBuf.length ∧
    SC.vNext + StL.vNext ≤ SC.hg.capV ∧
    SC.nodeNext + countIntNodes StL StL.nodeNext ≤ SC.capN ∧
    SC.teNext + countIntEdges StL StL.teNext ≤ SC.capTE ∧
    SC.adhNext + sumIntEdgeAdh StL StL.teNext ≤ SC.capA ∧
    SC.hg.edgeNext + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext ≤ SC.hg.capE ∧
    SC.hg.incNext + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext ≤ SC.hg.capI ∧
    SC.hg.numEdges + 2 * countIntEdges StL StL.teNext + 1 < 2 ^ w ∧
    SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext < 2 ^ w ∧
    (∀ lv < SC.hg.capV,
      SC.hg.vDeg.getD lv 0 + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext + 1 < 2 ^ w) ∧
    2 * (SC.teNext + countIntEdges StL StL.teNext) < 2 ^ w ∧
    sumIntEdgeAdh StL StL.teNext + 1 < 2 ^ w ∧
    sumLeafDstInc StL StL.nodeNext + 1 < 2 ^ w := by
  have hmul2k : 2 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
      2 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 2 * I.k * d := Nat.mul_add _ _ _
  have hmul3k : 3 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
      3 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 3 * I.k * d := Nat.mul_add _ _ _
  have hmul6k : 6 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
      6 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 6 * I.k * d := Nat.mul_add _ _ _
  have h2kD0 : 2 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n ≤ 6 * I.k * I.G.edges.card := by
    calc 2 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n
        ≤ 2 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0_le
      _ = 6 * I.k * I.G.edges.card := by ring
  have h3kD0 : 3 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n ≤ 9 * I.k * I.G.edges.card := by
    calc 3 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n
        ≤ 3 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0_le
      _ = 9 * I.k * I.G.edges.card := by ring
  have h6kD0 : 6 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n ≤ 18 * I.k * I.G.edges.card := by
    calc 6 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n
        ≤ 6 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0_le
      _ = 18 * I.k * I.G.edges.card := by ring
  have h3S0 : 3 * tubrSweepRemSize I.S0 qBfs 0 n ≤ 9 * (max I.r I.k + 1) * I.G.edges.card := by
    calc 3 * tubrSweepRemSize I.S0 qBfs 0 n
        ≤ 3 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 3 hS0_le
      _ = 9 * (max I.r I.k + 1) * I.G.edges.card := by ring
  have h23k : 2 * (3 * I.k * d) = 6 * I.k * d := by ring
  have hteCap : SC.teNext + countIntEdges StL StL.teNext ≤ SC.capTE := by
    rw [hinv.hCapsEq.2.1]; have h1 := hinv.h_teN; have h2 := hOk.hCaps.capTE
    rw [hD_t, Nat.mul_add] at h1; wr_omega
  have haCap : SC.adhNext + sumIntEdgeAdh StL StL.teNext ≤ SC.capA := by
    rw [hinv.hCapsEq.2.2.1]; have h1 := hinv.h_adhN; have h2 := hOk.hCaps.capA
    rw [hD_t, hmul3k] at h1; wr_omega
  refine ⟨by have := hOk.hnmL; wr_omega, by have := hOk.hqbL; wr_omega,
    by rw [hinv.hCapsEq.2.2.2.2.1]; have h1 := hinv.h_vN; have h2 := hOk.hCaps.capV
       rw [hS_step, Nat.mul_add, hD_t, hmul2k] at h1; wr_omega,
    by rw [hinv.hCapsEq.1]; have h1 := hinv.h_nN; have h2 := hOk.hCaps.capN
       rw [hD_t, Nat.mul_add] at h1; wr_omega,
    hteCap, haCap,
    by rw [hinv.hCapsEq.2.2.2.2.2.1]; have h1 := hinv.h_eN; have h2 := hOk.hCaps.capE
       rw [hD_t, Nat.mul_add] at h1; wr_omega,
    by rw [hinv.hCapsEq.2.2.2.2.2.2]; have h1 := hinv.h_iN; have h2 := hOk.hCaps.capI
       rw [hD_t, hmul6k, hS_step] at h1; wr_omega,
    by have h1 := hinv.h_num; have h2 := hOk.hCaps.wNum; rw [hD_t, Nat.mul_add] at h1; wr_omega,
    by have h1 := hinv.h_tot; have h2 := hOk.hCaps.wTot; rw [hD_t, hmul6k, hS_step] at h1; wr_omega,
    fun lv hlv => by
      have h1 := hinv.h_vDeg lv (hinv.hCapsEq.2.2.2.2.1 ▸ hlv)
      have h2 := hOk.hCaps.wDeg lv (hinv.hCapsEq.2.2.2.2.1 ▸ hlv)
      rw [hD_t, Nat.mul_add] at h1; wr_omega,
    by have := hOk.hCaps.wTE; rw [← hinv.hCapsEq.2.1] at this; wr_omega,
    by have := hOk.hCaps.wA; rw [← hinv.hCapsEq.2.2.1] at this; wr_omega,
    by wr_omega⟩

set_option maxHeartbeats 6400000 in
/-- **Main Lemma 4.7, Phase C (`tubrPhaseBig`)**: runs `tubrBig` (Korhonen, Lemma 13.11) with
parameter `i` on every internal torso of `S0` with `> 6 · chipH k` vertices and splices the
refinements back via `sbdReplaceNode` (Lemma 8.5), in deterministic time
`tubrPhaseBigCost |E(G)| i k r`. -/
theorem tubrPhaseBig_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP sbdInitP hgInitP popTrivP bigP liftVertsP swapGMarkP replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (tubrPhaseBig runBfsP scanTorsoP resetVMP sbdInitP hgInitP popTrivP bigP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hInit : Meets w p sbdInitP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hHgInit : Meets w p hgInitP ((hgInitSpec w).withCost fun _ _ => 180))
    (hPop : Meets w p popTrivP ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650))
    (hBg : Meets w p bigP ((tubrBigSpec w).withCost fun I _ =>
      tubrBigCost I.d I.k I.r I.St0.hg.totalInc))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseBigSpec w).withCost fun I _ =>
      tubrPhaseBigCost I.G.edges.card I.i I.k I.r) := by
  sep_enter I with hOk hqP hl2aP heiP hlvP hgmP hnmP hqbP
    hiP hxP hvOP hbdOP hhdrP hcntP hmP hqLcP hemP houtP hcBufP hresP
    hh0ToSP hqArrP hcBufSP hvOSP hbdOSP hgbdP htcP hmoP hohP ho2P hom2P
  have hVA0 := hOk.hAfter.choose
  have hseps0 := hOk.hAfter.choose_spec.1
  have htorsos0 := hOk.hAfter.choose_spec.2
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  have hD0 : I.L.descP + 23 < 2 ^ w := hOk.hAd.descP
  have hqP_cap : qP + I.S0.capN < 2 ^ w := by rw [← hOk.hqL]; exact hqP
  have hch_mono := chipH_mono hOk.hi1 hOk.hik
  have hT_mono := pb_enumT_mono (r := max I.r I.k) hOk.hi1 hOk.hik
  have hB_mono := pb_enumB_mono hOk.hi1 hOk.hik
  sep_apply (pbScr_split qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
    iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
    h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
    I.S0.hg.capV I.G.edges.card I.k
    I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
    I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf
    I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut
    a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1)
  have hVA0_v := hVA0.valid
  have hqL0 := hOk.hqL
  have hAd0 := hOk.hAd
  sep_step from (I.G, I.L, I.S0, I.q)
  wr_set qBfs := q
  have hqBfs_len : qBfs.length = I.S0.capN := by assumption
  have hn_le : n ≤ I.S0.capN := by assumption
  have hTop0 : I.S0.IsTopOrder (qBfs.take n) := by assumption
  sep_apply (pb_sbd_split_desc I.L I.S0)
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (pb_sbd_split_desc I.L I.S0).symm
  have hh6W : 6 * chipH I.k < 2 ^ w := by have := hOk.hCaps.wH6; wr_omega
  sep_step -- h6 := 6 * hK
  sep_step -- idx := 0
  have hD0_le := tubrSweepRemDeg_le hVA0 hTop0 (by wr_omega)
  have hS0_le := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hseps0 x y hxy hx hy).1) hTop0 (by wr_omega)
  have hInitInv : PhaseBigInv w I qBfs n 0 I.S0 I.hPtr := by
    refine ⟨Nat.zero_le _, hn_le, hqBfs_len, hTop0, hVA0, hOk.hAd,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hseps0, ?_, ?_,
      le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ => le_rfl, le_rfl, le_rfl⟩
    · intro j _ hj
      have hmem : qBfs.getD j 0 ∈ qBfs.take n := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have : qBfs[j]'(by wr_omega) = (qBfs.take n)[j]'(by rw [List.length_take]; wr_omega) := by rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      have hact := (hTop0.mem_iff _).mp hmem
      exact ⟨hVA0.valid.active_lt _ hact.1 hact.2, hact.2, rfl, rfl, rfl, fun _ => rfl⟩
    · intro z hz
      have hmem : z.1 ∈ qBfs.take n := (hTop0.mem_iff _).mpr ⟨z.2.1, z.2.2⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
      rw [List.getElem_take] at hjeq
      have hget : qBfs.getD j 0 = z.1 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hjeq
      rcases htorsos0 z hz with hle | ⟨htunb, _⟩
      · exact Or.inl ⟨⟨j, Nat.zero_le _, hj, hget⟩, Or.inl hle⟩
      · exact Or.inl ⟨⟨j, Nat.zero_le _, hj, hget⟩, Or.inr htunb⟩
  have hbfs_le : I.S0.bfsWork [] ≤ 6 * I.G.edges.card := hVA0.valid.bfsWork_le
  have hn_le_mE : n ≤ 6 * I.G.edges.card := by
    have h1 : (qBfs.take n).length = I.S0.activeSet.card := by
      rw [← List.toFinset_card_of_nodup hTop0.nodup]
      congr 1; ext x; rw [List.mem_toFinset, hTop0.mem_iff, SBDState.mem_activeSet]
    have h2 : I.S0.activeSet.card ≤ I.S0.bfsWork [] := by
      have hbw : I.S0.bfsWork [] = ∑ t ∈ I.S0.activeSet, (I.S0.nDeg.getD t 0 + 1) := by
        unfold SBDState.bfsWork
        congr 1; ext x; simp [SBDState.mem_activeSet]
      rw [hbw]
      calc I.S0.activeSet.card = ∑ _t ∈ I.S0.activeSet, 1 := by simp
        _ ≤ ∑ t ∈ I.S0.activeSet, (I.S0.nDeg.getD t 0 + 1) := Finset.sum_le_sum fun _ _ => by wr_omega
    rw [List.length_take, Nat.min_eq_left (by wr_omega)] at h1; wr_omega
  -- Main `while idx < n` loop (balanced `Prod` tree of depth ≤ 6 + ONLY 6 heap atoms!)
  sep_while (fun (q :
      ((ℕ × SBDState) × ℕ) ×
      (((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
        ((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × List ℕ)) ×
       (((List ℕ × List ℕ) × List ℕ) ×
        (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ))) ×
      (((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
       (((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))))) =>
    let idx := q.1.1.1; let SC := q.1.1.2; let hPtrC := q.1.2
    let g1 := q.2.1.1.1; let g2 := q.2.1.1.2; let g3 := q.2.1.2.1; let g4 := q.2.1.2.2
    let s1 := q.2.2.1; let r5 := q.2.2.2
    (⟨[I.L.descP, I.i, chipH I.i, chipH I.k, max I.r I.k, hPtrC,
       qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
       iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qLcP, emP, outP, posP, cBufP, resP,
       h0ToSP, qArrP, cBufSP, vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P,
       n, I.L.nIsLeafP, I.L.nDegP, I.L.nSizeP, 6 * chipH I.k, idx,
       r5.1.1.1.1.1, r5.1.1.1.1.2, r5.1.1.1.2.1, r5.1.1.1.2.2,
       r5.1.1.2.1.1, r5.1.1.2.1.2, r5.1.1.2.2.1, r5.1.1.2.2.2,
       r5.1.2.1.1, r5.1.2.1.2, r5.1.2.2.1, r5.1.2.2.2,
       r5.2.1.1.1, r5.2.1.1.2, r5.2.1.2.1, r5.2.1.2.2, r5.2.2.1, r5.2.2.2],
      PhaseBigWrap (PhaseBigInv w I qBfs n idx SC hPtrC ∧
        g1.1.1.1.length = I.l2a.length ∧ g1.1.1.2.length = I.edgeIds.length ∧
        g1.1.2.1.length = I.lvBuf.length ∧ g1.1.2.2.length = I.nodeMap.length ∧
        g1.2.length = I.qBuf.length ∧
        g2.1.1.1.1.length = I.iBuf.length ∧ g2.1.1.1.2.length = I.xBuf.length ∧
        g2.1.1.2.1.length = I.vOut.length ∧ g2.1.1.2.2.length = I.bdOut.length ∧
        g2.1.2.1.1.length = I.cb.length ∧ g2.1.2.1.2.length = 4 ∧
        g2.1.2.2.1.length = I.qb.length ∧ g2.1.2.2.2.length = I.out.length ∧
        g2.2.length = I.cBuf.length ∧
        g3.1.1.length = I.h0ToS.length ∧ g3.1.2.length = I.qArr.length ∧ g3.2.length = I.cBufS.length ∧
        g4.1.1.1.length = I.vOutS.length ∧ g4.1.1.2.length = I.bdOutS.length ∧
        g4.1.2.1.length = I.gBdOut.length ∧ g4.1.2.2.length = I.touched.length ∧
        g4.2.length = I.mapOut.length),
      pbPot I qBfs n idx,
      [sbdAssn I.L SC, Assn.tank hPtrC (I.tankRem - (hPtrC - I.hPtr)),
       Assn.list qP qBfs, Assn.list l2aP g1.1.1.1, Assn.list edgeIdsP g1.1.1.2,
       tubrPhaseBigWorkAssn lvBufP gMarkBufP nodeMapP qBufP
         iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
         h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
         I.S0.hg.capV I.G.edges.card I.k
         g1.1.2.1 g1.1.2.2 g1.2
         g2.1.1.1.1 g2.1.1.1.2 g2.1.1.2.1 g2.1.1.2.2 g2.1.2.1.1 g2.1.2.1.2 g2.1.2.2.1 g2.1.2.2.2 g2.2
         g3.1.1 g3.1.2 g3.2
         g4.1.1.1 g4.1.1.2 g4.1.2.1 g4.1.2.2 g4.2
         s1.1.1.1.1 s1.1.1.1.2 s1.1.1.2.1 s1.1.1.2.2 s1.1.2.1.1 s1.1.2.1.2 s1.1.2.2.1 s1.1.2.2.2
         s1.2.1.1 s1.2.1.2 s1.2.2.1 s1.2.2.2]⟩ : SInv))
    (fun q => n - q.1.1.1)
    from (((0, I.S0), I.hPtr),
      ((((((I.l2a, I.edgeIds), (I.lvBuf, I.nodeMap)), I.qBuf),
         ((((I.iBuf, I.xBuf), (I.vOut, I.bdOut)), ((I.cb, I.mb), (I.qb, I.out))), I.cBuf)),
        (((I.h0ToS, I.qArr), I.cBufS),
         (((I.vOutS, I.bdOutS), (I.gBdOut, I.touched)), I.mapOut)))),
      (((((a0, a1), (z, r0)), ((r1, r2), (b0, b1))), ((c0, c1), (d0, d1))),
       (((((0, 0), (0, 0)), ((0, 0), (0, 0))), ((0, 0), (0, 0))), (((0, 0), (0, 0)), (0, 0)))))
    with ⟨⟨⟨idx, SC⟩, hPtrC⟩,
      ⟨⟨⟨⟨⟨l2aC, eiC⟩, ⟨lvC, nmC⟩⟩, qbC⟩,
        ⟨⟨⟨⟨iBufC, xBufC⟩, ⟨vOC, bdOC⟩⟩, ⟨⟨cbC, mbC⟩, ⟨qLcC, outC⟩⟩⟩, cBufC⟩⟩,
       ⟨⟨⟨h0ToSC, qArrC⟩, cBufSC⟩,
        ⟨⟨⟨vOSC, bdOSC⟩, ⟨gbdC, tcC⟩⟩, moC⟩⟩⟩,
      ⟨⟨⟨⟨⟨a0C, a1C⟩, ⟨zC, r0C⟩⟩, ⟨⟨r1C, r2C⟩, ⟨b0C, b1C⟩⟩⟩, ⟨⟨c0C, c1C⟩, ⟨d0C, d1C⟩⟩⟩,
       ⟨⟨⟨⟨⟨tO, isLO⟩, ⟨dO, szO⟩⟩, ⟨⟨sumIO, nVO⟩, ⟨diO, cNO⟩⟩⟩, ⟨⟨cTEO, cAO⟩, ⟨cVO, cEO⟩⟩⟩,
        ⟨⟨⟨cIO, stDO⟩, ⟨h0DO, h0EO⟩⟩, ⟨h0IO, uO⟩⟩⟩⟩⟩
  · -- Loop body (`idx < n`)
    obtain ⟨hinv, hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb,
      hL_iB, hL_xB, hL_vO, hL_bdO, hL_cb, hL_mb, hL_qLc, hL_out, hL_cB,
      hL_h0ToS, hL_qArr, hL_cBS, hL_vOS, hL_bdOS, hL_gbd, hL_tc, hL_mo⟩ := hinv.val
    have hidx_lt : idx < n := hcond
    have hidx_q : idx < qBfs.length := by rw [hqBfs_len]; wr_omega
    have hqP' : qP + qBfs.length < 2 ^ w := by rw [hqBfs_len]; exact hqP_cap
    have ht_g : qBfs[idx]'hidx_q = qBfs.getD idx 0 := (List.getD_eq_getElem _ _ hidx_q).symm
    wr_set t := qBfs.getD idx 0
    have hunv := hinv.hunvis idx le_rfl hidx_lt
    have ht_cap : t < SC.capN := lt_of_lt_of_le hunv.1 (hinv.hCapsEq.1 ▸ hVA0.valid.nodeNext_le)
    have ht_isL_lt : t < SC.nIsLeaf.length := by rw [hinv.hVA.valid.len_nIsLeaf]; exact ht_cap
    have ht_deg_lt : t < SC.nDeg.length := by rw [hinv.hVA.valid.len_nDeg]; exact ht_cap
    have ht_sz_lt : t < SC.nSize.length := by rw [hinv.hVA.valid.len_nSize]; exact ht_cap
    have hnILP' : I.L.nIsLeafP + SC.nIsLeaf.length < 2 ^ w := by rw [hinv.hVA.valid.len_nIsLeaf]; exact hinv.hAd.nIsLeafP
    have hnDP' : I.L.nDegP + SC.nDeg.length < 2 ^ w := by rw [hinv.hVA.valid.len_nDeg]; exact hinv.hAd.nDegP
    have hnSP' : I.L.nSizeP + SC.nSize.length < 2 ^ w := by rw [hinv.hVA.valid.len_nSize]; exact hinv.hAd.nSizeP
    have hisL_g : SC.nIsLeaf[t]'ht_isL_lt = SC.nIsLeaf.getD t 0 := (List.getD_eq_getElem _ _ ht_isL_lt).symm
    have hd_g : SC.nDeg[t]'ht_deg_lt = SC.nDeg.getD t 0 := (List.getD_eq_getElem _ _ ht_deg_lt).symm
    have hsz_g : SC.nSize[t]'ht_sz_lt = SC.nSize.getD t 0 := (List.getD_eq_getElem _ _ ht_sz_lt).symm
    have hidx1W : idx + 1 < 2 ^ w := by have := hOk.hCaps.wN; wr_omega
    sep_step; rw [ht_g]
    sep_apply (pb_sbd_split_nodeMeta I.L SC)
    sep_step; rw [hisL_g] at hisL; subst hisL
    sep_step -- if isL == 0
    · have ht_int : SC.nIsLeaf.getD t 0 = 0 := hcond_1
      have ht_int0 : I.S0.nIsLeaf.getD t 0 = 0 := by
        have := hunv.2.2.1; dsimp only [t] at ht_int ⊢; wr_omega
      have ht_deg : 2 ≤ SC.activeTree.degree ⟨t, ht_cap, hunv.2.1⟩ :=
        hinv.hVA.valid.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, hunv.2.1⟩ ht_int
      sep_step; rw [hd_g] at hd; subst hd
      sep_step; rw [hsz_g] at hsz; subst hsz
      sep_apply (pb_sbd_split_nodeMeta I.L SC).symm
      wr_set d := SC.nDeg.getD t 0
      wr_set sz := SC.nSize.getD t 0
      have ⟨hd_card, hsum_d, hnV_le_sum⟩ := torso_d_and_sumInc hinv.hVA ht_deg
      dsimp only at hd_card hsum_d hnV_le_sum
      have hd_len_he : (SC.nodeHalfEdges t).length = d := (hinv.hVA.valid.node_dll t ht_cap hunv.2.1).2.1
      have hS_step := tubrSweepRemSize_step I.S0 qBfs hidx_lt
      have hD_step := tubrSweepRemDeg_step I.S0 qBfs hidx_lt
      have hsaF_t : SBDState.saF I.S0 t = sz := by
        unfold SBDState.saF
        have h1 : I.S0.nIsLeaf.getD t 0 = 0 := ht_int0
        have h2 : I.S0.nSize.getD t 0 = sz := hunv.2.2.2.2.1.symm
        simp only [h1, ↓reduceIte, h2]
      rw [hsaF_t] at hS_step
      have hD_t : tubrSweepRemDeg I.S0 qBfs idx n = tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d := by
        rw [hD_step]
        have h1 : I.S0.nIsLeaf.getD (qBfs.getD idx 0) 0 = 0 := ht_int0
        have h2 : I.S0.nDeg.getD (qBfs.getD idx 0) 0 = d := hunv.2.2.2.1.symm
        simp only [h1, ↓reduceIte, h2]
      have hd_le_3m : d ≤ 3 * I.G.edges.card := by
        have := tubrSweepRemDeg_mono_left I.S0 qBfs 0 idx n (Nat.zero_le _); wr_omega
      have hsz_le_3m : sz ≤ 3 * (max I.r I.k + 1) * I.G.edges.card := by
        have := tubrSweepRemSize_mono_left I.S0 qBfs 0 idx n (Nat.zero_le _); wr_omega
      have hsz_ge_d : d ≤ sz := by wr_omega
      have hdi_le : d * I.i ≤ 3 * I.G.edges.card * I.k := Nat.mul_le_mul hd_le_3m hOk.hik
      have hsz6_w : 6 * sz + 6 * (d * I.i) + 20 < 2 ^ w := by
        have h1 : 6 * sz ≤ 18 * (max I.r I.k + 1) * I.G.edges.card := by
          calc 6 * sz ≤ 6 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 6 hsz_le_3m
            _ = 18 * (max I.r I.k + 1) * I.G.edges.card := by ring
        have h2 : 6 * (d * I.i) ≤ 18 * I.G.edges.card * I.k := by
          calc 6 * (d * I.i) ≤ 6 * (3 * I.G.edges.card * I.k) := Nat.mul_le_mul_left 6 hdi_le
            _ = 18 * I.G.edges.card * I.k := by ring
        have := hOk.hwSZ; wr_omega
      have hsumI_eq : sz - d = ∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card := by wr_omega
      have htorRem : torsoRemInc SC t 0 = sz - d := by
        rw [torsoRemInc_zero_eq hinv.hVA ht_deg, hsumI_eq]
      sep_step -- sumI := sz - d
      let scanIn : TubrScanIn := ⟨I.G, I.L, SC, t, l2aC, eiC⟩
      have hScan_VA : scanIn.S.ValidAdh scanIn.G := hinv.hVA
      have hScan_act : scanIn.S.nActive.getD scanIn.t 0 = 1 := hunv.2.1
      have hScan_Ad : scanIn.L.AddrsOk scanIn.S w := hinv.hAd
      have hScan_vm0 : SC.hg.vMark = List.replicate SC.hg.capV 0 := hinv.hVA.valid.hg_valid.vMark_zero
      have hScan_eiL : (SC.nodeHalfEdges t).length ≤ eiC.length := by rw [hd_len_he, hL_ei]; exact hd_le_3m.trans hOk.heiL
      have hScan_l2aL : (SC.torsoHGraph t).verts.card ≤ l2aC.length := by
        rw [hL_l2a]; exact (hnV_le_sum.trans (by wr_omega : _ ≤ sz)).trans (hsz_le_3m.trans hOk.hl2aL)
      have hl2aP' : l2aP + l2aC.length < 2 ^ w := by rw [hL_l2a]; exact hl2aP
      have heiP' : edgeIdsP + eiC.length < 2 ^ w := by rw [hL_ei]; exact heiP
      have hScan_nVW : (SC.torsoHGraph t).verts.card + 1 < 2 ^ w := by wr_omega
      have hScan_dW : (SC.nodeHalfEdges t).length + 1 < 2 ^ w := by rw [hd_len_he]; wr_omega
      sep_step from scanIn
      wr_set l2a1 := l2a'; wr_set vm1 := vm'; wr_set ei1 := edgeIds'
      have hnV_eq : nV = (SC.torsoHGraph t).verts.card := by assumption
      have hL_l2a1 : l2a1.length = I.l2a.length := (by assumption : l2a1.length = l2aC.length).trans hL_l2a
      have hvm1_len : vm1.length = SC.hg.capV := by assumption
      have hL_ei1 : ei1.length = I.edgeIds.length := (by assumption : ei1.length = eiC.length).trans hL_ei
      have hei1_nd : (ei1.take d).Nodup := by rw [← hd_len_he]; assumption
      have hei1_set : (ei1.take d).toFinset = (SC.torsoHGraph t).edges := by rw [← hd_len_he]; assumption
      have hcomp : VertCompaction (SC.torsoHGraph t) nV l2a1 vm1 := by
        rw [hnV_eq]; assumption
      sep_step -- if h6 < nV
      · -- Refine branch: `6 * chipH k < nV`!
        have hVbig : 6 * chipH I.k < nV := hcond_2
        have hd3 : 3 ≤ d := deg_ge3_of_verts_gt_six_chipH hOk.hk hinv.hVA hOk.hrk hOk.hr3
          (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg (hnV_eq ▸ hVbig)
        have hnV_le_sumI : nV ≤ sz - d := by rw [hnV_eq]; wr_omega
        have hnV1 : 1 ≤ nV := by have := (chipH_bounds hOk.hk).1; wr_omega
        have hdi_w : d * I.i < 2 ^ w := by wr_omega
        have hcN_w : 2 * d + 1 < 2 ^ w := by wr_omega
        have hcA_w : 1 + 2 * (sz - d) + d * I.i < 2 ^ w := by wr_omega
        have hcV_w : nV + 2 * (sz - d) + 2 * (d * I.i) < 2 ^ w := by wr_omega
        have hcE_w : 5 * d < 2 ^ w := by wr_omega
        have hcI_w : 1 + 4 * (sz - d) + 3 * (d * I.i) < 2 ^ w := by wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        subst hcA hcV hcI
        wr_set cA := 1 + 2 * (sz - d) + d * I.i
        wr_set cV := nV + 2 * (sz - d) + 2 * (d * I.i)
        wr_set cI := 1 + 4 * (sz - d) + 3 * (d * I.i)
        wr_set sp := sbdSpace (2 * d + 1) (2 * d + 1) cA cV (5 * d) cI nV
        wr_set spH0 := hgSpace nV (2 * d) (1 + (sz - d) + d * I.i)
        have hsp_sum_le : sp + spH0 ≤ 150 * sz + 250 * I.k * d :=
          phaseBig_space_le hd3 hnV_le_sumI (by wr_omega) hOk.hik
        have hPtrC_le : hPtrC + (sp + spH0) ≤ I.hPtr + I.tankRem := by
          have h1 := hinv.h_hPtr; have h2 := hOk.hCaps.tank; have h3 := hinv.h_hPtr_ge
          have h4 : 150 * tubrSweepRemSize I.S0 qBfs 0 n ≤ 450 * (max I.r I.k + 1) * I.G.edges.card := by
            calc 150 * tubrSweepRemSize I.S0 qBfs 0 n
                ≤ 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 150 hS0_le
              _ = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
          have h5 : 250 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n ≤ 750 * I.k * I.G.edges.card := by
            calc 250 * I.k * tubrSweepRemDeg I.S0 qBfs 0 n
                ≤ 250 * I.k * (3 * I.G.edges.card) := Nat.mul_le_mul_left _ hD0_le
              _ = 750 * I.k * I.G.edges.card := by ring
          have h6 : 150 * (tubrSweepRemSize I.S0 qBfs (idx + 1) n + sz) =
              150 * tubrSweepRemSize I.S0 qBfs (idx + 1) n + 150 * sz := Nat.mul_add _ _ _
          have h7 : 250 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
              250 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 250 * I.k * d := Nat.mul_add _ _ _
          rw [hS_step, hD_t, h6, h7] at h1; wr_omega
        have hsp_rem : sp + spH0 ≤ I.tankRem - (hPtrC - I.hPtr) := by have := hinv.h_hPtr_ge; wr_omega
        -- Call `sbdInitP`
        have htank1 : I.tankRem - (hPtrC - I.hPtr) = sp + (I.tankRem - (hPtrC + sp - I.hPtr)) := by
          have := hinv.h_hPtr_ge; wr_omega
        have hsp_w : hPtrC + sp < 2 ^ w := by have := hOk.hCaps.wTank; wr_omega
        have hw28 := hOk.hw28
        rw [htank1]
        sep_step from (2 * d + 1, 2 * d + 1, cA, cV, 5 * d, cI, nV, I.tankRem - (hPtrC + sp - I.hPtr))
        have hhPtr1_eq : hPtr = hPtrC + sp := by assumption
        subst hhPtr1_eq
        wr_set stL := mkSBDLayout hPtrC (2 * d + 1) (2 * d + 1) cA cV (5 * d) cI nV
        have hstAd0 : stL.AddrsOk (emptySBDState (2 * d + 1) (2 * d + 1) cA cV (5 * d) cI nV) w :=
          mkSBDLayout_addrsOk hsp_w
        -- Call `hgInitP` for shadow `H0`!
        have hh0E_w : 2 * d < 2 ^ w := by wr_omega
        have hh0I_w : 1 + (sz - d) + d * I.i < 2 ^ w := by wr_omega
        sep_step; sep_step; sep_step
        have htank2 : I.tankRem - (hPtrC + sp - I.hPtr) =
            spH0 + (I.tankRem - (hPtrC + sp + spH0 - I.hPtr)) := by
          have := hinv.h_hPtr_ge; wr_omega
        have hspH0_w : (hPtrC + sp) + spH0 < 2 ^ w := by have := hOk.hCaps.wTank; wr_omega
        have hw17 : 17 < 2 ^ w := by have := hOk.hw28; wr_omega
        rw [htank2]
        sep_step from (nV, 2 * d, 1 + (sz - d) + d * I.i, I.tankRem - (hPtrC + sp + spH0 - I.hPtr))
        have hhPtr2_eq : hPtr = hPtrC + sp + spH0 := by assumption
        subst hhPtr2_eq
        wr_set h0L := mkHGLayout (hPtrC + sp) nV (2 * d) (1 + (sz - d) + d * I.i)
        have hh0Ad := mkHGLayout_addrs_lt hspH0_w
        -- Split `lvBuf` out of `tubrPhaseBigWorkAssn` for `popTrivP`
        sep_apply (pb_work_split_lv lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k
          lvC nmC qbC iBufC xBufC vOC bdOC cbC mbC qLcC outC cBufC h0ToSC qArrC cBufSC
          vOSC bdOSC gbdC tcC moC a0C a1C zC r0C r1C r2C b0C b1C c0C c1C d0C d1C)
        have heiRem : edgeIdsRemInc (SC.torsoHGraph t) ei1 0 d = sz - d := by
          rw [edgeIdsRemInc_zero_eq (by rw [hL_ei1]; exact hd_le_3m.trans hOk.heiL) hei1_nd hei1_set, hsumI_eq]
        have hH_norm : (SC.torsoHGraph t).IsNormal :=
          ((SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg).isNormal_iff).mp
            (hinv.hVA.valid.toSBD.torso_isNormal ht_deg)
        let popIn : TubrPopIn := ⟨I.G, I.L, SC, t, vm1, l2a1, ei1, lvC, d, nV, stL,
          2 * d + 1, 2 * d + 1, cA, cV, 5 * d, cI, nV⟩
        have hPop_VA : popIn.S.ValidAdh popIn.G := hinv.hVA
        have hPop_act : popIn.S.nActive.getD popIn.t 0 = 1 := hunv.2.1
        have hPop_Ad : popIn.L.AddrsOk popIn.S w := hinv.hAd
        have hl2aP1 : l2aP + l2a1.length < 2 ^ w := by rw [hL_l2a1]; exact hl2aP
        have heiP1 : edgeIdsP + ei1.length < 2 ^ w := by rw [hL_ei1]; exact heiP
        have hlvP' : lvBufP + lvC.length < 2 ^ w := by rw [hL_lv]; exact hlvP
        have hPop_eiL : popIn.d ≤ popIn.edgeIds.length := by dsimp [popIn]; rw [hL_ei1]; exact hd_le_3m.trans hOk.heiL
        have hPop_cN : popIn.d + 1 ≤ popIn.capN := by dsimp [popIn]; wr_omega
        have hPop_cTE : popIn.d + 1 ≤ popIn.capTE := by dsimp [popIn]; wr_omega
        have hPop_cA : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capA := by
          dsimp [popIn, cA]; rw [heiRem]; wr_omega
        have hPop_cV : popIn.nV ≤ popIn.capV := by dsimp [popIn, cV]; wr_omega
        have hPop_cVG : popIn.nV ≤ popIn.capVG := by dsimp [popIn]; wr_omega
        have hPop_cE : popIn.d ≤ popIn.capE := by dsimp [popIn]; wr_omega
        have hPop_cI : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capI := by
          dsimp [popIn, cI]; rw [heiRem]; wr_omega
        have hPop_lvL : edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.lvBuf.length := by
          dsimp [popIn]; rw [heiRem, hL_lv]; exact (Nat.sub_le sz d).trans (hsz_le_3m.trans hOk.hlvL)
        have hPop_szW : popIn.d + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d + 2 < 2 ^ w := by
          dsimp [popIn]; rw [heiRem]; wr_omega
        have hPop_2dW : 2 * (popIn.d + 1) + 1 < 2 ^ w := by dsimp [popIn]; wr_omega
        have hPop_nVW : popIn.nV + 1 < 2 ^ w := by dsimp [popIn]; wr_omega
        have hPop_sumW : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d < 2 ^ w := by
          dsimp [popIn]; rw [heiRem]; wr_omega
        sep_step from popIn
        wr_set St0 := St; wr_set lv1 := lvBuf'
        have hTriv0 : TrivSBDInv (compactHGraph (SC.torsoHGraph t) (fun av => vm1.getD av 0 - 1)) nV (ei1.take d) St0 := by assumption
        have hSt0_capN : St0.capN = 2 * d + 1 := by assumption
        have hSt0_capTE : St0.capTE = 2 * d + 1 := by assumption
        have hSt0_capA : St0.capA = cA := by assumption
        have hSt0_capVG : St0.capVG = nV := by assumption
        have hSt0_capV : St0.hg.capV = cV := by assumption
        have hSt0_capE : St0.hg.capE = 5 * d := by assumption
        have hSt0_capI : St0.hg.capI = cI := by assumption
        have hSt0_aN : St0.adhNext = 1 + (sz - d) := by rw [← heiRem]; assumption
        have hSt0_eN : St0.hg.edgeNext = d := by assumption
        have hSt0_num : St0.hg.numEdges = d := by assumption
        have hSt0_iN : St0.hg.incNext = 1 + (sz - d) := by rw [← heiRem]; assumption
        have hSt0_tot : St0.hg.totalInc = sz - d := by rw [← heiRem]; assumption
        have hSt0_deg : ∀ lv < cV, St0.hg.vDeg.getD lv 0 ≤ d := by assumption
        have hL_lv1 : lv1.length = I.lvBuf.length := (by assumption : lv1.length = lvC.length).trans hL_lv
        have hSt0_Ad : stL.AddrsOk St0 w := by assumption
        sep_apply (pb_work_split_lv lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k
          lv1 nmC qbC iBufC xBufC vOC bdOC cbC mbC qLcC outC cBufC h0ToSC qArrC cBufSC
          vOSC bdOSC gbdC tcC moC a0C a1C zC r0C r1C r2C b0C b1C c0C c1C d0C d1C).symm
        -- Split `tubrPhaseBigWorkAssn` for `bigP` (exact prefixes of `em, cnt, qLc`)
        have h2d_le : 2 * d ≤ 12 * I.G.edges.card := by wr_omega
        have hhi_le : chipH I.i + 2 ≤ chipH I.k + 2 := by wr_omega
        have hqLc_le : tubrEnumT (chipH I.i) (max I.r I.k) + 1 ≤ qLcC.length := by
          rw [hL_qLc]; have := hOk.hqLcL; wr_omega
        sep_apply (pb_work_split_big lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k I.i d (max I.r I.k)
          lv1 nmC qbC iBufC xBufC vOC bdOC cbC mbC qLcC outC cBufC h0ToSC qArrC cBufSC
          vOSC bdOSC gbdC tcC moC a0C a1C zC r0C r1C r2C b0C b1C c0C c1C d0C d1C
          h2d_le hhi_le hqLc_le)
        have hBgOutFr :
            sbdAssn I.L SC * Assn.tank (hPtrC + sp + spH0) (I.tankRem - (hPtrC + sp + spH0 - I.hPtr)) *
            Assn.list qP qBfs * Assn.list l2aP l2a1 * Assn.list edgeIdsP ei1 =
            pbFrame (sbdAssn I.L SC * Assn.tank (hPtrC + sp + spH0) (I.tankRem - (hPtrC + sp + spH0 - I.hPtr)) *
              Assn.list qP qBfs * Assn.list l2aP l2a1 * Assn.list edgeIdsP ei1) := (pbFrame_eq _).symm
        sep_apply hBgOutFr
        -- Construct `bgIn : TubrBigIn` and verify `bgIn.Ok w`!
        let Gc := compactHGraph (SC.torsoHGraph t) (fun av => vm1.getD av 0 - 1)
        let bgIn : TubrBigIn := ⟨Gc, stL, St0, h0L, nV, 2 * d, 1 + (sz - d) + d * I.i,
          ei1.take d, d, nV, I.i, max I.r I.k,
          iBufC, xBufC, vOC, bdOC, cbC, mbC, qLcC.take (tubrEnumT (chipH I.i) (max I.r I.k) + 1), outC, cBufC,
          h0ToSC, qArrC, cBufSC, vOSC, bdOSC, gbdC, tcC, moC⟩
        have hbg_eiL : (ei1.take d).length = d := by rw [List.length_take, Nat.min_eq_left hPop_eiL]
        have hSt0_nN : St0.nodeNext = d + 1 := by rw [hTriv0.nodeNext_eq, hbg_eiL]
        have hSt0_teN : St0.teNext = d + 1 := by rw [hTriv0.teNext_eq, hbg_eiL]
        have hSt0_vN : St0.vNext = nV := hTriv0.vNext_eq
        have hGc_iso : HGraphIso Gc (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩)
            ((fun av => SC.vGlob.getD av 0) ∘ (fun lv => l2a1.getD lv 0))
            ((arenaEdgeNbr hinv.hVA.valid ⟨t, ht_cap, hunv.2.1⟩ ht_deg) ∘ id) :=
          hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg)
        -- Recover `I.S0`'s `TubrAfterSmallInv` properties on unvisited node `t`!
        have htN_after : (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩).IsTangleUnbreakable I.k ∧
            (∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩).IsChip (chipS p) (chipH p) p D) ∧
            (∀ D, ¬ (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩).IsSmallChip (chipS I.i) (chipH I.i) I.i D) ∧
            (∀ A, (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩).IsMultViolator 3 A →
              ∀ e ∈ A, ((hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩).inc e).card = I.i - 1) := by
          have ht0_cap : t < I.S0.capN := lt_of_lt_of_le hunv.1 hVA0.valid.nodeNext_le
          have ht0_act : I.S0.nActive.getD t 0 = 1 :=
            ((hTop0.mem_iff _).mp (by
              rw [show t = qBfs.getD idx 0 from rfl, List.getD_eq_getElem _ _ hidx_q]
              have : qBfs[idx]'hidx_q = (qBfs.take n)[idx]'(by rw [List.length_take]; wr_omega) := by rw [List.getElem_take]
              rw [this]; exact List.getElem_mem _)).2
          have ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨t, ht0_cap, ht0_act⟩ :=
            hVA0.valid.deg_ge2_of_isLeaf_zero _ ht_int0
          have hth_eq : SC.torsoHGraph t = I.S0.torsoHGraph t := hunv.2.2.2.2.2 ht_int
          have hIso0 : HGraphIso (I.S0.torsoHGraph t) (hVA0.valid.toSBD.torso ⟨t, ht0_cap, ht0_act⟩) _ _ :=
            SBDState.torsoHGraph_iso_toSBD_torso hVA0 ht0_deg
          have hIsoC : HGraphIso (SC.torsoHGraph t) (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩) _ _ :=
            SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg
          rcases htorsos0 ⟨t, ht0_cap, ht0_act⟩ ht0_deg with hle0 | ⟨htunb0, hnoLt0, hnoSm0, hnoM0⟩
          · have hcard0 : (hVA0.valid.toSBD.torso ⟨t, ht0_cap, ht0_act⟩).verts.card = nV := by
              rw [hIso0.card_verts_eq, ← hth_eq, ← hnV_eq]
            wr_omega
          · refine ⟨hIsoC.isTangleUnbreakable_iff.mpr (hth_eq.symm ▸ hIso0.isTangleUnbreakable_iff.mp htunb0),
              fun p hp1 hpi => hIsoC.no_chip_iff.mpr (hth_eq.symm ▸ hIso0.no_chip_iff.mp (hnoLt0 p hp1 hpi)),
              hIsoC.no_smallChip_iff.mpr (hth_eq.symm ▸ hIso0.no_smallChip_iff.mp hnoSm0),
              fun A hA e he => ?_⟩
            obtain ⟨B, hBsub, rfl⟩ := hIsoC.pull_subset hA.1
            have hB3 := (hIsoC.isMultViolator_iff hBsub).mp hA
            obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp he
            rw [hIsoC.card_inc_eq (hBsub haB)]
            have hBsub0 : B ⊆ (I.S0.torsoHGraph t).edges := hth_eq ▸ hBsub
            have hB3_0 : (I.S0.torsoHGraph t).IsMultViolator 3 B := hth_eq ▸ hB3
            have hBm0 := (hIso0.isMultViolator_iff hBsub0).mpr hB3_0
            have hinc_eq : ((SC.torsoHGraph t).inc a).card = ((I.S0.torsoHGraph t).inc a).card := by rw [hth_eq]
            rw [hinc_eq, ← hIso0.card_inc_eq (hBsub0 haB)]
            exact hnoM0 _ hBm0 _ (Finset.mem_image_of_mem _ haB)
        have hGc_tunb_i : Gc.IsTangleUnbreakable I.i := fun A k₁ k₂ 𝒯₁ 𝒯₂ hd =>
          le_trans hOk.hik (hGc_iso.isTangleUnbreakable_iff.mp htN_after.1 A k₁ k₂ 𝒯₁ 𝒯₂ hd)
        have hGc_rk : Gc.rank ≤ max I.r I.k := by
          rw [← hGc_iso.rank_eq]
          exact (torso_rank_le_max hinv.hVA hOk.hrk
            (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg).1
        have hGc_noMultNe : ∀ A : Finset ℕ, Gc.IsMultViolator 3 A → ∀ e ∈ A, (Gc.inc e).card = I.i - 1 := by
          intro A hA e he
          have hAim := (hGc_iso.isMultViolator_iff hA.1).mpr hA
          rw [← hGc_iso.card_inc_eq (hA.1 he)]
          exact htN_after.2.2.2 _ hAim _ (Finset.mem_image_of_mem _ he)
        obtain ⟨hb_cN, hb_cTE, hb_cA, hb_cV, hb_cE, hb_cI, hb_wN, hb_w2TE, hb_wA, hb_wV, hb_w2s,
          hb_wNum, hb_wTot, hb_wDs, hb_wNV, hb_w2d⟩ :=
          pb_st0_bounds hd3 hsz_ge_d hnV_le_sumI hsz6_w
            hSt0_nN hSt0_teN hSt0_aN hSt0_vN hSt0_eN hSt0_num hSt0_iN hSt0_tot
            hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI
        have hBgOk : bgIn.Ok w :=
          ⟨hOk.hi1, hbg_eiL, hTriv0, hcomp.compact_verts, hGc_tunb_i, hGc_rk,
           fun p hp1 hpi => hGc_iso.no_chip_iff.mp (htN_after.2.1 p hp1 hpi),
           hGc_iso.no_smallChip_iff.mp htN_after.2.2.1, hGc_noMultNe,
           hb_cN, hb_cTE, hb_cA, hb_cV, hb_cE, hb_cI,
           le_rfl, le_rfl, by rw [hSt0_tot],
           by rw [hL_iB]; exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hT_mono) 1).trans hOk.hiBufL,
           by rw [hL_xB]; exact hOk.hik.trans hOk.hxBufL,
           by rw [hL_vO, hL_iB]; exact hOk.hvOL,
           by rw [hL_bdO, hL_iB]; exact hOk.hbOL,
           by rw [hL_cb]; exact (Nat.add_le_add_right hT_mono 1).trans hOk.hcbL,
           hL_mb,
           by rw [List.length_take, Nat.min_eq_left hqLc_le],
           by rw [hL_out]; exact (Nat.mul_le_mul hB_mono (Nat.add_le_add_right hT_mono 1)).trans hOk.houtL,
           by rw [hL_cB]; exact (max_le_max_left 2 hT_mono).trans hOk.hcBufL,
           by rw [hL_cBS]; exact (max_le_max_left 2 hT_mono).trans hOk.hcBufSL,
           by dsimp only [bgIn]; rw [hL_h0ToS]; have := hOk.hh0ToSL; wr_omega,
           by dsimp only [bgIn]; rw [hL_qArr]; have := hOk.hqArrL; wr_omega,
           by rw [hL_vOS, hSt0_tot]; exact (Nat.add_le_add ((Nat.sub_le sz d).trans hsz_le_3m) hdi_le).trans hOk.hvOSL,
           by rw [hL_bdOS, hSt0_tot]; exact (Nat.add_le_add ((Nat.sub_le sz d).trans hsz_le_3m) hdi_le).trans hOk.hbOSL,
           by rw [hL_gbd, hSt0_tot]; exact (Nat.add_le_add ((Nat.sub_le sz d).trans hsz_le_3m) hdi_le).trans hOk.hgbdL,
           by rw [hL_tc, hSt0_tot]
              have h1 : 2 * (sz - d + d * I.i) ≤ 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k := by
                calc 2 * (sz - d + d * I.i) ≤ 2 * (3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k) :=
                      Nat.mul_le_mul_left 2 (Nat.add_le_add ((Nat.sub_le sz d).trans hsz_le_3m) hdi_le)
                  _ = 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k := by ring
              exact h1.trans hOk.htcL,
           by rw [hL_mo]; exact (max_le_max_left 2 hT_mono).trans hOk.hmoL,
           hSt0_Ad,
           hh0Ad.1, hh0Ad.2.1, hh0Ad.2.2.1, hh0Ad.2.2.2.1, hh0Ad.2.2.2.2.1,
           hh0Ad.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.1,
           hh0Ad.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.2.1,
           hh0Ad.2.2.2.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.2.2.2,
           hb_wN, hb_w2TE, hb_wA, hb_wV, hb_w2s, hb_wNum, hb_wTot,
           fun lv hlv => by have := hSt0_deg lv (hSt0_capV ▸ hlv); exact lt_of_le_of_lt (by wr_linarith) hsz6_w,
           hb_wDs,
           lt_of_le_of_lt (by
             have h1 : max 2 (tubrEnumT (chipH I.i) (max I.r I.k)) ≤ max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) := max_le_max_left 2 hT_mono
             have h2 : 2 * (sz - d + d * I.i) ≤ 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k := by
               calc 2 * (sz - d + d * I.i) ≤ 2 * (3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k) :=
                     Nat.mul_le_mul_left 2 (Nat.add_le_add ((Nat.sub_le sz d).trans hsz_le_3m) hdi_le)
                 _ = 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k := by ring
             rw [hSt0_tot]; wr_linarith) hOk.hwDS,
           by rw [hL_iB]; exact hOk.hwI,
           by dsimp only [bgIn]; have := hOk.hCaps.wH6; have := hOk.hik; have := (chipH_bounds hOk.hk).2; wr_omega,
           by dsimp only [bgIn]; have := hOk.hCaps.wH6; have := hch_mono; wr_omega,
           lt_of_le_of_lt (Nat.add_le_add_right (hT_mono.trans (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (le_trans (Nat.le_succ _) hOk.hiBufL))) 2) hOk.hwI,
           lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (max I.r I.k) hT_mono) 1) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt hOk.hwrT)),
           by rw [hL_out]; exact hOk.hwO,
           hb_wNV, hb_w2d, lt_of_lt_of_le (by norm_num) (le_of_lt hOk.hw28)⟩
        have hbg_iP : iP + iBufC.length < 2 ^ w := by rw [hL_iB]; exact hiP
        have hbg_xP : xP + xBufC.length < 2 ^ w := by rw [hL_xB]; exact hxP
        have hbg_vOP : vOutP + vOC.length < 2 ^ w := by rw [hL_vO]; exact hvOP
        have hbg_bdOP : bdOutP + bdOC.length < 2 ^ w := by rw [hL_bdO]; exact hbdOP
        have hbg_cntP : cntP + (chipH I.i + 1 + 1) < 2 ^ w := by wr_omega
        have hbg_qLcP : qLcP + (tubrEnumT (chipH I.i) (max I.r I.k) + 1) < 2 ^ w := by rw [hL_qLc] at hqLc_le; wr_omega
        have hbg_outP : outP + outC.length < 2 ^ w := by rw [hL_out]; exact houtP
        have hbg_cBP : cBufP + cBufC.length < 2 ^ w := by rw [hL_cB]; exact hcBufP
        have hbg_h0ToSP : h0ToSP + h0ToSC.length < 2 ^ w := by rw [hL_h0ToS]; exact hh0ToSP
        have hbg_qArrP : qArrP + qArrC.length < 2 ^ w := by rw [hL_qArr]; exact hqArrP
        have hbg_cBSP : cBufSP + cBufSC.length < 2 ^ w := by rw [hL_cBS]; exact hcBufSP
        have hbg_vOSP : vOutSP + vOSC.length < 2 ^ w := by rw [hL_vOS]; exact hvOSP
        have hbg_bdOSP : bdOutSP + bdOSC.length < 2 ^ w := by rw [hL_bdOS]; exact hbdOSP
        have hbg_gbdP : gBdOutP + gbdC.length < 2 ^ w := by rw [hL_gbd]; exact hgbdP
        have hbg_tcP : tcP + tcC.length < 2 ^ w := by rw [hL_tc]; exact htcP
        have hbg_moP : moP + moC.length < 2 ^ w := by rw [hL_mo]; exact hmoP
        sep_step from bgIn
        wr_set St1 := St'; wr_set H01 := H0'
        wr_set iBuf1 := iBuf'; wr_set xBuf1 := xBuf'; wr_set vO1 := vOut'; wr_set bdO1 := bdOut'
        wr_set cb1 := cb'; wr_set mb1 := mb'; wr_set qLc1P := qb'; wr_set out1 := out'; wr_set cBuf1 := cBuf'
        wr_set h0ToS1 := h0ToS'; wr_set qArr1 := qArr'; wr_set cBufS1 := cBufS'
        wr_set vOS1 := vOutS'; wr_set bdOS1 := bdOutS'; wr_set gbd1 := gBdOut'; wr_set tc1 := touched'; wr_set mo1 := mapOut'
        wr_set a01 := a0'; wr_set a11 := a1'; wr_set z1 := z'
        wr_set r01 := r0'; wr_set r11 := r1'; wr_set r21 := r2'
        wr_set b01 := b0'; wr_set b11 := b1'; wr_set c01 := c0'; wr_set c11 := c1'; wr_set d01 := d0'; wr_set d11 := d1'
        have hBgP : TubrBigPost bgIn St1 := by assumption
        have hSt1_Ad : stL.AddrsOk St1 w := by assumption
        have hL_iB1 : iBuf1.length = I.iBuf.length := (by assumption : iBuf1.length = iBufC.length).trans hL_iB
        have hL_xB1 : xBuf1.length = I.xBuf.length := (by assumption : xBuf1.length = xBufC.length).trans hL_xB
        have hL_vO1 : vO1.length = I.vOut.length := (by assumption : vO1.length = vOC.length).trans hL_vO
        have hL_bdO1 : bdO1.length = I.bdOut.length := (by assumption : bdO1.length = bdOC.length).trans hL_bdO
        have hL_cb1 : cb1.length = I.cb.length := (by assumption : cb1.length = cbC.length).trans hL_cb
        have hL_mb1 : mb1.length = 4 := (by assumption : mb1.length = mbC.length).trans hL_mb
        have hL_qLc1P : qLc1P.length = tubrEnumT (chipH I.i) (max I.r I.k) + 1 := by
          have h1 : qLc1P.length = (qLcC.take (tubrEnumT (chipH I.i) (max I.r I.k) + 1)).length := by assumption
          rw [h1, List.length_take, Nat.min_eq_left hqLc_le]
        have hL_out1 : out1.length = I.out.length := (by assumption : out1.length = outC.length).trans hL_out
        have hL_cB1 : cBuf1.length = I.cBuf.length := (by assumption : cBuf1.length = cBufC.length).trans hL_cB
        have hL_h0ToS1 : h0ToS1.length = I.h0ToS.length := (by assumption : h0ToS1.length = h0ToSC.length).trans hL_h0ToS
        have hL_qArr1 : qArr1.length = I.qArr.length := (by assumption : qArr1.length = qArrC.length).trans hL_qArr
        have hL_cBS1 : cBufS1.length = I.cBufS.length := (by assumption : cBufS1.length = cBufSC.length).trans hL_cBS
        have hL_vOS1 : vOS1.length = I.vOutS.length := (by assumption : vOS1.length = vOSC.length).trans hL_vOS
        have hL_bdOS1 : bdOS1.length = I.bdOutS.length := (by assumption : bdOS1.length = bdOSC.length).trans hL_bdOS
        have hL_gbd1 : gbd1.length = I.gBdOut.length := (by assumption : gbd1.length = gbdC.length).trans hL_gbd
        have hL_tc1 : tc1.length = I.touched.length := (by assumption : tc1.length = tcC.length).trans hL_tc
        have hL_mo1 : mo1.length = I.mapOut.length := (by assumption : mo1.length = moC.length).trans hL_mo
        -- Discard shadow `H01` into `Assn.gc` and rejoin `tubrPhaseBigWorkAssn`!
        sep_apply (hgAssn_discard h0L H01)
        sep_apply (pb_work_join_big lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k I.i d (max I.r I.k)
          lv1 nmC qbC iBuf1 xBuf1 vO1 bdO1 cb1 mb1 qLc1P (qLcC.drop (tubrEnumT (chipH I.i) (max I.r I.k) + 1)) out1 cBuf1
          h0ToS1 qArr1 cBufS1 vOS1 bdOS1 gbd1 tc1 mo1 a01 a11 z1 r01 r11 r21 b01 b11 c01 c11 d01 d11
          h2d_le hhi_le hL_qLc1P)
        wr_set qLc1 := qLc1P ++ qLcC.drop (tubrEnumT (chipH I.i) (max I.r I.k) + 1)
        have hL_qLc1 : qLc1.length = I.qb.length := by
          dsimp only [qLc1]; rw [List.length_append, hL_qLc1P, List.length_drop]; wr_omega
        sep_apply hBgOutFr.symm
        clear hBgOutFr
        -- Split `gMarkBuf, nodeMap, qBuf` for `liftVertsP`, `swapGMarkP`, `replaceNodeP`!
        sep_apply (pb_work_split_rep lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k
          lv1 nmC qbC iBuf1 xBuf1 vO1 bdO1 cb1 mb1 qLc1 out1 cBuf1
          h0ToS1 qArr1 cBufS1 vOS1 bdOS1 gbd1 tc1 mo1 a01 a11 z1 r01 r11 r21 b01 b11 c01 c11 d01 d11)
        have hSt1_vN_le : St1.vNext ≤ nV + 2 * (sz - d) + 2 * (d * I.i) := by
          have h := hBgP.vNext_le; dsimp only [bgIn] at h; rw [hSt0_vN, hSt0_tot] at h
          exact h.trans (by ring_nf; exact le_rfl)
        have hSt1_aN_le : St1.adhNext ≤ 1 + 2 * (sz - d) + d * I.i := by
          have h := hBgP.adhNext_le; dsimp only [bgIn] at h; rw [hSt0_aN, hSt0_tot] at h
          exact h.trans (by ring_nf; exact le_rfl)
        have hSt1_nN_le : St1.nodeNext ≤ 2 * d + 1 := by
          have h := hBgP.nodeNext_le; dsimp only [bgIn] at h; rw [hSt0_nN] at h
          exact h.trans (by ring_nf; exact le_rfl)
        have hSt1_teN_le : St1.teNext ≤ 2 * d + 1 := by
          have h := hBgP.teNext_le; dsimp only [bgIn] at h; rw [hSt0_teN] at h
          exact h.trans (by ring_nf; exact le_rfl)
        let liftIn : TubrLiftIn := ⟨stL, St1, l2a1, nV⟩
        have hLift_Ad : liftIn.L.AddrsOk liftIn.St w := hSt1_Ad
        have hLift_sv : St1.StructValid := hBgP.validAdh.valid.toStructValid
        have hLift_l2a : nV ≤ l2a1.length := hcomp.len_l2a
        have hLift_vNW : St1.vNext + 1 < 2 ^ w := by exact lt_of_le_of_lt (by wr_linarith) hsz6_w
        have hLift_aNW : St1.adhNext + 1 < 2 ^ w := by exact lt_of_le_of_lt (by wr_linarith) hsz6_w
        sep_step from liftIn
        have hstD_w : stL.descP + 23 < 2 ^ w := hSt1_Ad.descP
        have hgm_SC : gMarkBufP + SC.hg.capV < 2 ^ w := by rw [hinv.hCapsEq.2.2.2.2.1]; exact hgmP
        sep_apply (congrArg (fun c => Assn.list gMarkBufP (List.replicate c 0)) hinv.hCapsEq.2.2.2.2.1.symm)
        sep_step from (stL, St1, l2a1, nV, SC.hg.capV)
        wr_set StL := liftedSBDStateSafe St1 l2a1 nV SC.hg.capV
        wr_set stL' : SBDLayout := { stL with gMarkP := gMarkBufP }
        have hH_lt_vN : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.vNext := fun av hav => by
          obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
          rw [SC.torsoHGraph_inc_of_mem he] at hve
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          exact (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half ⟨t, ht_cap, hunv.2.1⟩ ht_deg h hh).1 av hve).1
        have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav =>
          lt_of_lt_of_le (hH_lt_vN av hav) hinv.hVA.valid.vNext_le
        have hSt1_capVG : St1.capVG = nV := hBgP.caps.2.2.2.1.trans hSt0_capVG
        obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hBgP.validAdh hSt1_capVG hH_lt
        have hvGlob_lt : ∀ i < StL.vNext, StL.vGlob.getD i 0 < SC.vNext :=
          liftedSBDStateSafe_vGlob_lt hnV1 hcomp hH_lt_vN hBgP.validAdh.valid.vNext_le
        have hStL_Ad : stL'.AddrsOk StL w := hSt1_Ad.swap_gMark_safe hgm_SC
        have hStL_nN : StL.nodeNext = St1.nodeNext := rfl
        have hStL_teN : StL.teNext = St1.teNext := rfl
        have hnI_le2 : countIntNodes StL StL.nodeNext ≤ 2 * d + 1 :=
          (countIntNodes_le StL StL.nodeNext).trans (hStL_nN ▸ hSt1_nN_le)
        have hnI_le : countIntNodes StL StL.nodeNext ≤ 3 * d := by wr_omega
        have hnE_le : countIntEdges StL StL.teNext ≤ 3 * d :=
          (countIntEdges_le StL StL.teNext).trans (by rw [hStL_teN]; wr_omega)
        have hnL_le : countLeaves StL StL.nodeNext ≤ 3 * d :=
          (countLeaves_le StL StL.nodeNext).trans (by rw [hStL_nN]; wr_omega)
        have hsA_le : sumIntEdgeAdh StL StL.teNext ≤ 3 * I.k * d := by
          have h1 : ∀ m ≤ StL.teNext, sumIntEdgeAdh StL m ≤ m * I.k := by
            intro m hm
            induction m with
            | zero => simp [sumIntEdgeAdh]
            | succ m ih =>
              have hih := ih (by wr_omega)
              unfold sumIntEdgeAdh
              split_ifs with h
              · have hact : StL.isActiveTE m := ⟨h.1, h.2.1, h.2.2.1⟩
                have hv' := hVAl.valid.te_valid m hact
                have hlen_eq : StL.teAdhLen.getD m 0 =
                    (hVAl.valid.toSBD.adh ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
                      ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩).card := by
                  have h1 := hVAl.valid.adh_sll m hact
                  have h2 := hVAl.adh_eq m hact
                  rw [← h1.2.1, ← List.length_map (fun a => StL.aVert.getD a 0), ← List.toFinset_card_of_nodup h1.2.2.1, h2]
                have hcard_lt : StL.teAdhLen.getD m 0 < I.k := by
                  rw [hlen_eq]
                  wr_set u : StL.ActiveNode := ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
                  wr_set v : StL.ActiveNode := ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩
                  have hadj : StL.activeTree.Adj u v := ⟨fun heq => hv'.2.2.2.2.1 (congrArg Subtype.val heq), m, hact, Or.inl ⟨rfl, rfl⟩⟩
                  have hu2 : 2 ≤ StL.activeTree.degree u := hVAl.valid.deg_ge2_of_isLeaf_zero u h.2.2.2.1
                  have hv2 : 2 ≤ StL.activeTree.degree v := hVAl.valid.deg_ge2_of_isLeaf_zero v h.2.2.2.2
                  rw [((hl_props hVAl).2.1 u v hadj).2.1]
                  exact lt_of_lt_of_le (hBgP.seps u v hadj hu2 hv2).1 hOk.hik
                calc sumIntEdgeAdh StL m + StL.teAdhLen.getD m 0 ≤ m * I.k + I.k := by wr_omega
                  _ = (m + 1) * I.k := by ring
              · exact hih.trans (Nat.mul_le_mul_right I.k (by wr_omega))
          have h2 := h1 StL.teNext le_rfl
          have hte_eq : StL.teNext = St1.teNext := rfl
          calc sumIntEdgeAdh StL StL.teNext ≤ StL.teNext * I.k := h2
            _ ≤ (3 * d) * I.k := Nat.mul_le_mul_right I.k (by rw [hte_eq]; wr_omega)
            _ = 3 * I.k * d := by ring
        have hsDst_le : sumLeafDstInc StL StL.nodeNext ≤ sz :=
          (sumLeafDstInc_le_sum_inc hinv.hVA.valid ht_cap hunv.2.1 ht_deg hVAl).trans (by wr_omega)
        have hStL_vN_le : StL.vNext ≤ 3 * sz + 2 * I.k * d := by
          change St1.vNext ≤ _
          have hdi2 : 2 * (d * I.i) ≤ 2 * I.k * d := by
            calc 2 * (d * I.i) = 2 * I.i * d := by ring
              _ ≤ 2 * I.k * d := Nat.mul_le_mul_right d (by have := hOk.hik; wr_omega)
          wr_omega
        let repIn : ReplaceNodeIn := ⟨I.L, stL', I.G, SC, StL, t, nmC, qbC⟩
        have hRep_VA : repIn.S.ValidAdh repIn.G := hinv.hVA
        have hRep_Ad : repIn.L.AddrsOk repIn.S w := hinv.hAd
        obtain ⟨hRep_nmL0, hRep_qbL0, hRep_vCap, hRep_nCap, hRep_teCap, hRep_aCap,
          hRep_eCap, hRep_iCap, hRep_numW, hRep_totW, hRep_degW,
          hRep_2teW, hRep_sAW, hRep_sDW⟩ :=
          pb_rep_bounds hOk hinv hD0_le hS0_le hD_t hS_step hd_le_3m hsz6_w
            (hStL_nN ▸ hSt1_nN_le) hStL_vN_le hnI_le2 hnI_le hnE_le hnL_le hsA_le hsDst_le
        have hRep_nmL : StL.nodeNext ≤ nmC.length := by rw [hL_nm]; exact hRep_nmL0
        have hRep_qbL : countIntNodes StL StL.nodeNext ≤ qbC.length := by rw [hL_qb]; exact hRep_qbL0
        have hnmP' : nodeMapP + nmC.length < 2 ^ w := by rw [hL_nm]; exact hnmP
        have hqbP' : qBufP + qbC.length < 2 ^ w := by rw [hL_qb]; exact hqbP
        have ht_ex : ∃ (ht_cap : t < SC.capN) (ht_act : SC.nActive.getD t 0 = 1),
            2 ≤ SC.activeTree.degree ⟨t, ht_cap, ht_act⟩ := ⟨ht_cap, hunv.2.1, ht_deg⟩
        sep_step from repIn
        wr_set S1 := S'; wr_set nm1 := nodeMap'; wr_set qb1 := qBuf'
        have hL_nm1 : nm1.length = I.nodeMap.length := (by assumption : nm1.length = nmC.length).trans hL_nm
        have hL_qb1 : qb1.length = I.qBuf.length := (by assumption : qb1.length = qbC.length).trans hL_qb
        have hR : IsReplacedState SC StL S1 t nm1 := by assumption
        have hVA' : S1.ValidAdh I.G := by assumption
        have hS'_eN : S1.hg.edgeNext = SC.hg.edgeNext + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hS'_iN : S1.hg.incNext = SC.hg.incNext + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_num : S1.hg.numEdges = SC.hg.numEdges + 2 * countIntEdges StL StL.teNext := by assumption
        have hS'_tot : S1.hg.totalInc ≤ SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_vDeg : ∀ lv < SC.hg.capV, S1.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hAd' : I.L.AddrsOk S1 w := by assumption
        sep_apply (sbdAssn_extract_gMark stL' StL)
        have hgm_eq : StL.gMark = List.replicate I.S0.hg.capV 0 := by
          dsimp only [StL, liftedSBDStateSafe, liftedSBDState]; rw [hinv.hCapsEq.2.2.2.2.1]
        rw [hgm_eq]
        sep_apply (pb_work_split_rep lvBufP gMarkBufP nodeMapP qBufP
          iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
          h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV I.G.edges.card I.k
          lv1 nm1 qb1 iBuf1 xBuf1 vO1 bdO1 cb1 mb1 qLc1 out1 cBuf1
          h0ToS1 qArr1 cBufS1 vOS1 bdOS1 gbd1 tc1 mo1 a01 a11 z1 r01 r11 r21 b01 b11 c01 c11 d01 d11).symm
        have hStL_adh_le : hVAl.valid.toSBD.adhSize ≤ max I.r I.k := by
          rw [(hl_props hVAl).1]
          exact (adhSize_le_of_internal_lt hBgP.validAdh.valid.toSBD hGc_rk
            (fun x y hxy hx hy => lt_of_lt_of_le (hBgP.seps x y hxy hx hy).1 hOk.hik)).trans
            (max_le (by wr_omega) (le_refl _))
        have hRepW_le : replaceNodeWork SC StL ≤
            50 * (nV + 2 * (sz - d) + 2 * (d * I.i)) + 600 * (2 * d + 1) * max I.r I.k + 500 * sz + 4200 * d + 3000 := by
          have h1 := tubrReplaceNode_cost_bound hinv.hVA ht_cap hunv.2.1 ht_deg hVAl hStL_adh_le
            (by rw [hd_card]; exact hSt1_nN_le) (by rw [hd_card]; exact hSt1_teN_le) hSt1_vN_le
          have hsz_tor : (SC.torsoHGraph t).size = sz := by unfold HGraph.size; rw [hd_card]; wr_omega
          rw [hd_card, hsz_tor] at h1; exact h1
        have hInv' := phaseBig_step_refine (hPtr' := hPtrC + sp + spH0) hOk hinv hidx_lt ht_int ht_deg hcomp rfl rfl rfl rfl
          hSt0_nN hSt0_teN hSt0_vN hSt0_capVG hSt0_tot hVbig hBgP hR hVA' hAd'
          hS'_eN hS'_iN hS'_num hS'_tot hS'_vDeg (by wr_omega)
          (by
            change hPtrC + sp + spH0 ≤ hPtrC + 150 * sz + 250 * I.k * d
            rw [Nat.add_assoc hPtrC sp spH0, Nat.add_assoc hPtrC (150 * sz)]
            exact Nat.add_le_add_left hsp_sum_le hPtrC)
        sep_step -- idx := idx + 1
        · unfold pbPot
          have hcr := phaseBig_step_cost_arith (i := I.i) (k := I.k) (r := I.r)
            hd3 hnV_le_sumI (Nat.add_sub_of_le hsz_ge_d) hOk.hik hSt1_vN_le hSt1_aN_le hRepW_le
          dsimp only [scanIn, popIn, bgIn, liftIn, repIn]
          rw [hd_len_he, htorRem, heiRem, hSt0_tot, hS_step, Nat.mul_add]
          wr_omega
        · exact ⟨⟨hInv', hL_l2a1, hL_ei1, hL_lv1, hL_nm1, hL_qb1,
            hL_iB1, hL_xB1, hL_vO1, hL_bdO1, hL_cb1, hL_mb1, hL_qLc1, hL_out1, hL_cB1,
            hL_h0ToS1, hL_qArr1, hL_cBS1, hL_vOS1, hL_bdOS1, hL_gbd1, hL_tc1, hL_mo1⟩⟩
      · -- Skip small torso (`nV ≤ 6 * chipH k`)
        have hRst_VA : SC.ValidAdh I.G := hinv.hVA
        have hRst_act : SC.nActive.getD t 0 = 1 := hunv.2.1
        have hRst_Ad : I.L.AddrsOk SC w := hinv.hAd
        have hRst_nVW : nV + 1 < 2 ^ w := by wr_omega
        sep_step from (I.G, I.L, SC, t, nV, l2a1, vm1)
        have hInv' := phaseBig_step_skip hinv hidx_lt (Or.inr (hnV_eq ▸ hcond_2))
        sep_step
        · unfold pbPot
          dsimp only [scanIn]
          rw [hd_len_he, htorRem, hS_step, Nat.mul_add]
          have hsz_pos : 1 ≤ sz := by
            have h1 := ht_deg; have h2 := hinv.hVA.valid.nDeg_eq_degree ⟨t, ht_cap, hunv.2.1⟩
            dsimp only at h2; wr_omega
          have hunit_ge : 1000 ≤ tubrPhaseBigUnit I.i I.k I.r := by
            unfold tubrPhaseBigUnit
            exact Nat.le_trans (by norm_num : 1000 ≤ 25000) (Nat.le_add_left _ _)
          have hmul_ge : 1000 * sz ≤ tubrPhaseBigUnit I.i I.k I.r * sz := Nat.mul_le_mul_right sz hunit_ge
          have hnV_le : nV ≤ sz := by rw [hnV_eq]; wr_omega
          wr_omega
        · exact ⟨⟨hInv', hL_l2a1, hL_ei1, hL_lv, hL_nm, hL_qb,
            hL_iB, hL_xB, hL_vO, hL_bdO, hL_cb, hL_mb, hL_qLc, hL_out, hL_cB,
            hL_h0ToS, hL_qArr, hL_cBS, hL_vOS, hL_bdOS, hL_gbd, hL_tc, hL_mo⟩⟩
    · -- Skip leaf
      sep_apply (pb_sbd_split_nodeMeta I.L SC).symm
      have hInv' := phaseBig_step_skip hinv hidx_lt (Or.inl hcond_1)
      sep_step
      · unfold pbPot
        have hS_step := tubrSweepRemSize_step I.S0 qBfs hidx_lt
        have hle := Nat.mul_le_mul_left (tubrPhaseBigUnit I.i I.k I.r)
          (show tubrSweepRemSize I.S0 qBfs (idx + 1) n ≤ tubrSweepRemSize I.S0 qBfs idx n by wr_omega)
        wr_omega
      · exact ⟨⟨hInv', hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb,
          hL_iB, hL_xB, hL_vO, hL_bdO, hL_cb, hL_mb, hL_qLc, hL_out, hL_cB,
          hL_h0ToS, hL_qArr, hL_cBS, hL_vOS, hL_bdOS, hL_gbd, hL_tc, hL_mo⟩⟩
  · -- Loop exit (`idx = n`)
    obtain ⟨hinv, hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb,
      hL_iB, hL_xB, hL_vO, hL_bdO, hL_cb, hL_mb, hL_qLc, hL_out, hL_cB,
      hL_h0ToS, hL_qArr, hL_cBS, hL_vOS, hL_bdOS, hL_gbd, hL_tc, hL_mo⟩ := hinv.val
    have hidx_eq : idx = n := by have := hinv.hidx; wr_omega
    subst hidx_eq
    obtain ⟨hStage, hPool⟩ := phaseBig_exit hOk hinv
    have hAd' := hinv.hAd
    have hq_eq : qBfs.length = I.q.length := hqBfs_len.trans hOk.hqL.symm
    sep_apply (pbScr_split qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
      I.S0.hg.capV I.G.edges.card I.k
      qBfs l2aC eiC lvC nmC qbC iBufC xBufC vOC bdOC cbC mbC qLcC outC cBufC
      h0ToSC qArrC cBufSC vOSC bdOSC gbdC tcC moC a0C a1C zC r0C r1C r2C b0C b1C c0C c1C d0C d1C).symm
    have hpot_ge : 40 ≤ pbPot I qBfs idx idx := by unfold pbPot; wr_omega
    sep_run
  · unfold pbPot tubrPhaseBigCost
    have h1 : tubrPhaseBigUnit I.i I.k I.r * tubrSweepRemSize I.S0 qBfs 0 n ≤
        tubrPhaseBigUnit I.i I.k I.r * (3 * (max I.r I.k + 1) * I.G.edges.card) :=
      Nat.mul_le_mul_left _ hS0_le
    wr_omega
  · exact ⟨⟨hInitInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hOk.hmbL, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end MinorDecomp
