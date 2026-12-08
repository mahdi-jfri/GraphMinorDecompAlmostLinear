module

public import MinorDecomp.Lean.TubrAlgoBigHelpers
public import MinorDecomp.Lean.SBDSplit

import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)

This file implements and verifies `tubrBig`, the deterministic Word-RAM algorithm for
**Korhonen, Lemma 13.11**: given `k ≥ 1`, `r ≥ rank(Gc)`, and a compact trivial star superbranch
decomposition `St0` of a normal `k`-tangle-unbreakable hypergraph `Gc` with no
`(chipS p, chipH p, p)`-chips for `1 ≤ p < k`, no `(chipS k, chipH k, k)`-smallchips, and no
multiplicity-`3`-violators of rank `≠ k - 1`, `tubrBig` maintains a queue `Q` of candidate root
hyperedges (together with a shadow hypergraph store `H0 ≅ S.torsoHGraph 0` isolating Lemma 7.3
calls to the current root torso), finds chiplets via `tubrBigFind`, and splits them off root `0`
via `sbdSplit` (Lemma 8.2) until either `|V(torso(0))| ≤ 6 · chipH k` or `Q` is empty.

Running time: `k^{O(k(k + r))} · (‖Gc‖ + 1)` (parameter-free, fixed word size).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-- Opaque frame wrapper for `TubrAlgoBig` (marked `@[irreducible]` so `isDefEq` never unfolds it). -/
@[irreducible] private def bgFrame (A : Assn) : Assn := A

private lemma bgFrame_eq (A : Assn) : bgFrame A = A := by
  unfold bgFrame; rfl

/-! ## Helper procedure: `tubrBigSplitStep` (one chiplet split on `S` and shadow `H0`) -/

/-- One split step of `tubrBig`: maps `C` from `H0` to `S` via `h0ToS`, splits `CS` off root `0`
of `S` via `sbdSplit`, reads the new root arena edge `eNewS`, deletes `C` from `H0`, adds the
corresponding new edge `eNewH` with boundary `bd` to `H0`, records `h0ToS[eNewH] := eNewS`, and
returns `eNewH`. -/
wram_def tubrBigSplitStep (mapArrP splitP delEdgesP addEdgeP addVertsP : ℕ)
    (stDescP, stHdrP, hTorsoEP, h0DescP, cBufP, cLen, bdOutP, bdLen,
     h0ToSP, cBufSP, vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  u1 := mapArrP(cBufP, cLen, h0ToSP, cBufSP)
  teNew := mem[stHdrP + 1]
  tC := splitP(stDescP, 0, cBufSP, cLen,
    vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  heIdx := 2 * teNew
  eNewS := mem[hTorsoEP + heIdx]
  u2 := delEdgesP(h0DescP, cBufP, cLen)
  eNewH := addEdgeP(h0DescP)
  u3 := addVertsP(h0DescP, eNewH, bdOutP, bdLen)
  mem[h0ToSP + eNewH] := eNewS
  return eNewH
}

/-! ## Procedure: `tubrBig` (Korhonen, Lemma 13.11) -/

/-- **Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)**: remove all
`(chipH k, k)`-bigchips (and encountered rank-`(k - 1)` multiplicity-`3`-violators) from the
compact trivial star `SBDState` at `stDescP`, using an empty shadow `HGState` at `h0DescP`. -/
wram_def tubrBig (initH0P bigFindP splitStepP : ℕ)
    (stDescP, h0DescP, d, nV, h, k, r,
     iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP,
     h0ToSP, qArrP, cBufSP,
     vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  h6 := 6 * h
  if h6 < nV {
    stHdrP := mem[stDescP]
    hgDescP := mem[stDescP + 1]
    hTorsoEP := mem[stDescP + 17]
    h0EActP := mem[h0DescP + 4]
    u0 := initH0P(hgDescP, h0DescP, d, vOutP, h0ToSP, qArrP)
    head := 0
    tail := d
    curV := nV
    while head < tail {
      if h6 < curV {
        eH := mem[qArrP + head]
        act := mem[h0EActP + eH]
        if act == 0 {
          head := head + 1
        } else {
          found := bigFindP(h0DescP, eH, h, k, r,
            iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP)
          if found == 0 {
            head := head + 1
          } else {
            cLen := mem[resP]
            vDrop := mem[resP + 1]
            bdLen := mem[resP + 2]
            eNewH := splitStepP(stDescP, stHdrP, hTorsoEP, h0DescP, cBufP, cLen, bdOutP, bdLen,
              h0ToSP, cBufSP, vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P)
            mem[qArrP + tail] := eNewH
            tail := tail + 1
            curV := curV - vDrop
          }
        }
      } else {
        return 0
      }
    }
    return 0
  } else {
    return 0
  }
}

/-! ## Cost, input, scratch bundles, and postcondition of `tubrBig` -/

/-- Per-iteration potential coefficient for `tubrBig`. -/
def tubrBigStepCost (k r : ℕ) : ℕ :=
  tubrBigFindCost (chipH k) k r + 250 * k + 5000

/-- Explicit deterministic time bound for **Korhonen, Lemma 13.11** (`tubrBig`):
`k^{O(k(k + r))} · (d + totalInc + 1)`. -/
def tubrBigCost (d k r totInc : ℕ) : ℕ :=
  3 * d * tubrBigStepCost k r + 2400 * totInc + 2000 * d * k + 4500 * d + 500

/-- Input bundle for `tubrBigSpec`. -/
structure TubrBigIn where
  Gc : HGraph ℕ ℕ
  stL : SBDLayout
  St0 : SBDState
  h0L : HGLayout
  h0CapV : ℕ
  h0CapE : ℕ
  h0CapI : ℕ
  edgeIds : List ℕ
  d : ℕ
  nV : ℕ
  k : ℕ
  r : ℕ
  -- `tubrBigFind` scratch
  iBuf : List ℕ
  xBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  cBuf : List ℕ
  -- Shadow `H0` + queue scratch
  h0ToS : List ℕ
  qArr : List ℕ
  cBufS : List ℕ
  -- `sbdSplit` scratch
  vOutS : List ℕ
  bdOutS : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- Packed spatial bundle for the `tubrBigFind` scratch arrays. -/
def tubrBigFindAssn (iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP : ℕ)
    (capE h : ℕ) (iBuf xBuf vOut bdOut cb mb qb out cBuf : List ℕ)
    (a0 a1 z r0 r1 r2 : ℕ) : Assn :=
  Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
  Assn.list vOutP vOut * Assn.list bdOutP bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
  Assn.list cP cb * Assn.list cntP (List.replicate (h + 1 + 1) 0) *
  Assn.list mP mb * Assn.list qP qb * Assn.list outP out * (posP ↦ z) *
  Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)

/-- Packed spatial bundle for the `sbdSplit` scratch arrays. -/
def tubrBigSplitAssn (vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (b0 b1 c0 c1 d0 d1 : ℕ) : Assn :=
  Assn.list vOutSP vOutS * Assn.list bdOutSP bdOutS * Assn.list gBdOutP gBdOut *
  Assn.list tcP touched * Assn.list moP mapOut *
  (ohP ↦ b0) * (ohP + 1 ↦ b1) * (o2P ↦ c0) * (o2P + 1 ↦ c1) * (om2P ↦ d0) * (om2P + 1 ↦ d1)

/-- Preconditions for `tubrBigSpec` (Korhonen, Lemma 13.11 + capacities and word bounds). -/
structure TubrBigIn.Ok (w : ℕ) (I : TubrBigIn) : Prop where
  hk : 1 ≤ I.k
  hlen_ei : I.edgeIds.length = I.d
  hTriv : TrivSBDInv I.Gc I.nV I.edgeIds I.St0
  hverts : I.Gc.verts = Finset.range I.nV
  htunb : I.Gc.IsTangleUnbreakable I.k
  hrk : I.Gc.rank ≤ I.r
  hnoChipLt : ∀ p : ℕ, 1 ≤ p → p < I.k → ∀ D : Finset ℕ, ¬ I.Gc.IsChip (chipS p) (chipH p) p D
  hnoSmall : ∀ D : Finset ℕ, ¬ I.Gc.IsSmallChip (chipS I.k) (chipH I.k) I.k D
  hnoMultNe : ∀ A : Finset ℕ, I.Gc.IsMultViolator 3 A → ∀ e ∈ A, (I.Gc.inc e).card = I.k - 1
  -- SBD pool capacities for up to `d` splits (total moved incidence `≤ totalInc + d * k`)
  hcapN : I.St0.nodeNext + I.d ≤ I.St0.capN
  hcapTE : I.St0.teNext + I.d ≤ I.St0.capTE
  hcapA : I.St0.adhNext + (I.St0.hg.totalInc + I.d * I.k) ≤ I.St0.capA
  hcapV : I.St0.vNext + 2 * (I.St0.hg.totalInc + I.d * I.k) ≤ I.St0.hg.capV
  hcapE : I.St0.hg.edgeNext + 4 * I.d ≤ I.St0.hg.capE
  hcapI : I.St0.hg.incNext + 3 * (I.St0.hg.totalInc + I.d * I.k) ≤ I.St0.hg.capI
  -- Shadow `H0` capacities
  hh0CapV : I.nV ≤ I.h0CapV
  hh0CapE : 2 * I.d ≤ I.h0CapE
  hh0CapI : 1 + I.St0.hg.totalInc + I.d * I.k ≤ I.h0CapI
  -- Scratch buffer sizes
  hiBuf : 2 * tubrEnumT (chipH I.k) I.r + 1 ≤ I.iBuf.length
  hxBuf : I.k ≤ I.xBuf.length
  hvO : I.r * I.iBuf.length ≤ I.vOut.length
  hbO : I.r * I.iBuf.length ≤ I.bdOut.length
  hcb : tubrEnumT (chipH I.k) I.r + 1 ≤ I.cb.length
  hmb : I.mb.length = 4
  hqb : I.qb.length = tubrEnumT (chipH I.k) I.r + 1
  hout : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) I.r + 1) ≤ I.out.length
  hcBuf : max 2 (tubrEnumT (chipH I.k) I.r) ≤ I.cBuf.length
  hcBufS : max 2 (tubrEnumT (chipH I.k) I.r) ≤ I.cBufS.length
  hh0ToS : 2 * I.d ≤ I.h0ToS.length
  hqArr : 2 * I.d ≤ I.qArr.length
  hvOS : I.St0.hg.totalInc + I.d * I.k ≤ I.vOutS.length
  hbOS : I.St0.hg.totalInc + I.d * I.k ≤ I.bdOutS.length
  hgbd : I.St0.hg.totalInc + I.d * I.k ≤ I.gBdOut.length
  htc : 2 * (I.St0.hg.totalInc + I.d * I.k) ≤ I.touched.length
  hmo : max 2 (tubrEnumT (chipH I.k) I.r) ≤ I.mapOut.length
  -- Addresses & word bounds
  hAd : I.stL.AddrsOk I.St0 w
  hh0DescP : I.h0L.descP + 13 < 2 ^ w
  hh0HdrP : I.h0L.hdrP + 4 < 2 ^ w
  hh0VDegP : I.h0L.vDegP + I.h0CapV < 2 ^ w
  hh0VIHP : I.h0L.vIncHeadP + I.h0CapV < 2 ^ w
  hh0VMP : I.h0L.vMarkP + I.h0CapV < 2 ^ w
  hh0EAP : I.h0L.eActiveP + I.h0CapE < 2 ^ w
  hh0ESP : I.h0L.eSizeP + I.h0CapE < 2 ^ w
  hh0EIHP : I.h0L.eIncHeadP + I.h0CapE < 2 ^ w
  hh0EMP : I.h0L.eMarkP + I.h0CapE < 2 ^ w
  hh0IncVP : I.h0L.incVP + I.h0CapI < 2 ^ w
  hh0IncEP : I.h0L.incEP + I.h0CapI < 2 ^ w
  hh0ViPP : I.h0L.viPrevP + I.h0CapI < 2 ^ w
  hh0ViNP : I.h0L.viNextP + I.h0CapI < 2 ^ w
  hh0EiNP : I.h0L.eiNextP + I.h0CapI < 2 ^ w
  hnW : I.St0.nodeNext + I.d < 2 ^ w
  h2teW : 2 * (I.St0.teNext + I.d) < 2 ^ w
  haW : I.St0.adhNext + (I.St0.hg.totalInc + I.d * I.k) < 2 ^ w
  hvW : I.St0.vNext + 2 * (I.St0.hg.totalInc + I.d * I.k) + 1 < 2 ^ w
  h2sW : 2 * (I.St0.hg.totalInc + I.d * I.k) + 1 < 2 ^ w
  hnumW : I.St0.hg.numEdges + 2 * I.d + 4 < 2 ^ w
  htotW : I.St0.hg.totalInc + 2 * I.d * I.k + 3 * (I.St0.hg.totalInc + I.d * I.k) < 2 ^ w
  hdegW : ∀ lv < I.St0.hg.capV, I.St0.hg.vDeg.getD lv 0 + 4 * I.d + 3 < 2 ^ w
  hszW : I.d + 2 * (I.St0.hg.totalInc + I.d * I.k) + 4 < 2 ^ w
  hdsW : max 2 (tubrEnumT (chipH I.k) I.r) + 2 * (I.St0.hg.totalInc + I.d * I.k) + 2 < 2 ^ w
  hwI : I.iBuf.length + 2 < 2 ^ w
  hwk : I.k + 2 < 2 ^ w
  hwh6 : 6 * chipH I.k + 2 < 2 ^ w
  hwT : tubrEnumT (chipH I.k) I.r + 2 < 2 ^ w
  hwrT : I.r * tubrEnumT (chipH I.k) I.r + 1 < 2 ^ w
  hwO : I.out.length + 2 < 2 ^ w
  hwnV : I.nV + 2 < 2 ^ w
  hw2d : 2 * I.d + 2 < 2 ^ w
  hw3 : 3 < 2 ^ w

/-- Postcondition of **Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)** on `St'`. -/
structure TubrBigPost (I : TubrBigIn) (St' : SBDState) : Prop where
  validAdh : St'.ValidAdh I.Gc
  seps : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
    2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < I.k ∧
      I.Gc.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  torsos : ∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
    (validAdh.valid.toSBD.torso z).verts.card ≤ 6 * chipH I.k ∨
    ((validAdh.valid.toSBD.torso z).IsTangleUnbreakable I.k ∧
     ∀ p : ℕ, 1 ≤ p → p ≤ I.k →
       ∀ D : Finset St'.ActiveNode, ¬ (validAdh.valid.toSBD.torso z).IsChip (chipS p) (chipH p) p D)
  caps : St'.capN = I.St0.capN ∧ St'.capTE = I.St0.capTE ∧ St'.capA = I.St0.capA ∧
    St'.capVG = I.St0.capVG ∧ St'.hg.capV = I.St0.hg.capV ∧ St'.hg.capE = I.St0.hg.capE ∧
    St'.hg.capI = I.St0.hg.capI
  nodeNext_le : St'.nodeNext ≤ I.St0.nodeNext + I.d
  teNext_le : St'.teNext ≤ I.St0.teNext + I.d
  adhNext_le : St'.adhNext ≤ I.St0.adhNext + (I.St0.hg.totalInc + I.d * I.k)
  vNext_le : St'.vNext ≤ I.St0.vNext + 2 * (I.St0.hg.totalInc + I.d * I.k)
  edgeNext_le : St'.hg.edgeNext ≤ I.St0.hg.edgeNext + 4 * I.d
  incNext_le : St'.hg.incNext ≤ I.St0.hg.incNext + 3 * (I.St0.hg.totalInc + I.d * I.k)
  totInc_le : St'.hg.totalInc ≤ I.St0.hg.totalInc + 2 * I.d * I.k

/-- Specification of **Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)**. -/
def tubrBigSpec (w : ℕ) : Spec TubrBigIn where
  pre := fun I args =>
    ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ)
      (vOutSP : ℕ) (bdOutSP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (r0 : ℕ) (r1 : ℕ) (r2 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
      ⌜args = [I.stL.descP, I.h0L.descP, I.d, I.nV, chipH I.k, I.k, I.r,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP,
          h0ToSP, qArrP, cBufSP,
          vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        I.Ok w ∧
        iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        hdrP + 2 < 2 ^ w ∧ cntP + (chipH I.k + 1 + 1) < 2 ^ w ∧ mP + 4 < 2 ^ w ∧
        qP + (tubrEnumT (chipH I.k) I.r + 1) < 2 ^ w ∧ outP + I.out.length < 2 ^ w ∧
        cBufP + I.cBuf.length < 2 ^ w ∧ resP + 3 < 2 ^ w ∧
        h0ToSP + I.h0ToS.length < 2 ^ w ∧ qArrP + I.qArr.length < 2 ^ w ∧
        cBufSP + I.cBufS.length < 2 ^ w ∧
        vOutSP + I.vOutS.length < 2 ^ w ∧ bdOutSP + I.bdOutS.length < 2 ^ w ∧
        gBdOutP + I.gBdOut.length < 2 ^ w ∧ tcP + I.touched.length < 2 ^ w ∧
        moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.stL I.St0 *
      hgAssn I.h0L (emptyHGState I.h0CapV I.h0CapE I.h0CapI) *
      tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
        I.h0CapE (chipH I.k) I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf
        a0 a1 z r0 r1 r2 *
      Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.qArr * Assn.list cBufSP I.cBufS *
      tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1
  post := fun I args r =>
    ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ)
      (vOutSP : ℕ) (bdOutSP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (St' : SBDState) (H0' : HGState)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (cBuf' : List ℕ)
      (h0ToS' : List ℕ) (qArr' : List ℕ) (cBufS' : List ℕ)
      (vOutS' : List ℕ) (bdOutS' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (r0' : ℕ) (r1' : ℕ) (r2' : ℕ)
      (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ) (d0' : ℕ) (d1' : ℕ),
      ⌜args = [I.stL.descP, I.h0L.descP, I.d, I.nV, chipH I.k, I.k, I.r,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP,
          h0ToSP, qArrP, cBufSP,
          vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧
        TubrBigPost I St' ∧
        I.stL.AddrsOk St' w ∧
        iBuf'.length = I.iBuf.length ∧ xBuf'.length = I.xBuf.length ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        cb'.length = I.cb.length ∧ mb'.length = I.mb.length ∧
        qb'.length = I.qb.length ∧ out'.length = I.out.length ∧
        cBuf'.length = I.cBuf.length ∧ h0ToS'.length = I.h0ToS.length ∧
        qArr'.length = I.qArr.length ∧ cBufS'.length = I.cBufS.length ∧
        vOutS'.length = I.vOutS.length ∧ bdOutS'.length = I.bdOutS.length ∧
        gBdOut'.length = I.gBdOut.length ∧ touched'.length = I.touched.length ∧
        mapOut'.length = I.mapOut.length⌝ *
      sbdAssn I.stL St' *
      hgAssn I.h0L H0' *
      tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
        I.h0CapE (chipH I.k) iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf'
        a0' a1' z' r0' r1' r2' *
      Assn.list h0ToSP h0ToS' * Assn.list qArrP qArr' * Assn.list cBufSP cBufS' *
      tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        vOutS' bdOutS' gBdOut' touched' mapOut' b0' b1' c0' c1' d0' d1'

/-! ## Spatial packing helpers for `tubrBig` -/

private lemma bg_sbd_split_desc (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      bgFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn bgFrame; ac_rfl

private lemma bg_sbd_split_hg (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      hgAssn L.hgL S.hg *
      bgFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
        Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark) := by
  unfold sbdAssn sbdArenaAssn bgFrame; ac_rfl

private lemma bg_sbd_split_hdr (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      bgFrame (Assn.list L.descP L.descList *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn bgFrame; ac_rfl

private lemma bg_sbd_split_hTorsoE (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.hTorsoEP S.hTorsoE *
      bgFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S *
        Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
        Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode *
        Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
        Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext *
        sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn sbdEdgeAssn bgFrame; ac_rfl

private lemma bg_hg_split_desc (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      bgFrame (Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold bgFrame; ac_rfl

private lemma bg_hg_split_eAct (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eActiveP S.eActive *
      bgFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eSizeP S.eSize *
        Assn.list L.eIncHeadP S.eIncHead * Assn.list L.eMarkP S.eMark *
        Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold bgFrame; ac_rfl

private lemma bg_findAssn_unfold (iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP : ℕ)
    (capE h : ℕ) (iBuf xBuf vOut bdOut cb mb qb out cBuf : List ℕ)
    (a0 a1 z r0 r1 r2 : ℕ) :
    tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
        capE h iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 =
      Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
      Assn.list vOutP vOut * Assn.list bdOutP bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
      Assn.list cP cb * Assn.list cntP (List.replicate (h + 1 + 1) 0) *
      Assn.list mP mb * Assn.list qP qb * Assn.list outP out * (posP ↦ z) *
      Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) := rfl

private lemma bg_findAssn_split_vOut (iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP : ℕ)
    (capE h : ℕ) (iBuf xBuf vOut bdOut cb mb qb out cBuf : List ℕ)
    (a0 a1 z r0 r1 r2 : ℕ) :
    tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
        capE h iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 =
      Assn.list vOutP vOut *
      bgFrame (Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
        Assn.list bdOutP bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
        Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb * Assn.list qP qb *
        Assn.list outP out * (posP ↦ z) * Assn.list cBufP cBuf *
        (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)) := by
  unfold tubrBigFindAssn bgFrame; ac_rfl

private lemma bg_findAssn_split_work (iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP : ℕ)
    (capE h : ℕ) (iBuf xBuf vOut bdOut cb mb qb out cBuf : List ℕ)
    (a0 a1 z r0 r1 r2 : ℕ) :
    tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
        capE h iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 =
      (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
      Assn.list cBufP cBuf * Assn.list bdOutP bdOut *
      bgFrame (Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
        Assn.list vOutP vOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
        Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb * Assn.list qP qb *
        Assn.list outP out * (posP ↦ z)) := by
  unfold tubrBigFindAssn bgFrame; ac_rfl

private lemma bg_splitAssn_unfold (vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (vOutS bdOutS gBdOut touched mapOut : List ℕ)
    (b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
        vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 =
      Assn.list vOutSP vOutS * Assn.list bdOutSP bdOutS * Assn.list gBdOutP gBdOut *
      Assn.list tcP touched * Assn.list moP mapOut *
      (ohP ↦ b0) * (ohP + 1 ↦ b1) * (o2P ↦ c0) * (o2P + 1 ↦ c1) * (om2P ↦ d0) * (om2P + 1 ↦ d1) := rfl

/-! ## Loop invariant and pure arithmetic helpers for `tubrBig` -/

/-- Ghost queue of `SC` arena edges corresponding to `QC` in `H0C`: active `H0C` edges map via
`h0ToSC`, and inactive ones map to the sentinel `SC.hg.edgeNext ∉ SC.torsoEdgeSet 0`. -/
private def mkQS (SC : SBDState) (H0C : HGState) (h0ToSC QC : List ℕ) : List ℕ :=
  QC.map fun eH => if eH ∈ H0C.toHGraph.edges then h0ToSC.getD eH 0 else SC.hg.edgeNext

private lemma mkQS_length (SC : SBDState) (H0C : HGState) (h0ToSC QC : List ℕ) :
    (mkQS SC H0C h0ToSC QC).length = QC.length := List.length_map _

private lemma mkQS_getD (SC : SBDState) (H0C : HGState) (h0ToSC QC : List ℕ)
    {j : ℕ} (hj : j < QC.length) :
    (mkQS SC H0C h0ToSC QC).getD j 0 =
      if QC.getD j 0 ∈ H0C.toHGraph.edges then h0ToSC.getD (QC.getD j 0) 0 else SC.hg.edgeNext := by
  unfold mkQS
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj),
    List.getElem_map, List.getD_eq_getElem _ _ hj]

/-- Full loop invariant for `tubrBig`. Tracks:
- `BigStepInv` on `(SC, mkQS SC H0C h0ToSC QC, head, tail, curV)` (Claim 13.12 + queue coverage);
- Shadow hypergraph isomorphism `H0C.toHGraph ≅ SC.torsoHGraph 0` via `(id, h0ToSC)`;
- Exact telescoping pool bounds on `SC` and `H0C` in terms of `splits = tail - d`, `H0C.numEdges`,
  and `H0C.totalInc`. -/
private structure BigLoopInv (w : ℕ) (I : TubrBigIn)
    (SC : SBDState) (H0C : HGState) (h0ToSC QC : List ℕ)
    (head tail curV : ℕ)
    (iBufC xBufC vOutC bdOutC cbC mbC qbC outC cBufC cBufSC
     vOutSC bdOutSC gBdOutC touchedC mapOutC : List ℕ) : Prop where
  big : BigStepInv I.Gc I.k I.r SC (mkQS SC H0C h0ToSC QC) head tail curV
  hH0V : H0C.Valid
  hH0Caps : H0C.capV = I.h0CapV ∧ H0C.capE = I.h0CapE ∧ H0C.capI = I.h0CapI
  hIso : HGraphIso H0C.toHGraph (SC.torsoHGraph 0) id (fun e => h0ToSC.getD e 0)
  hH0_vlt : ∀ e ∈ H0C.toHGraph.edges, ∀ v ∈ H0C.toHGraph.inc e, v < I.nV
  hQ_lt : ∀ j < tail, QC.getD j 0 < H0C.edgeNext
  hTail_ge : I.d ≤ tail
  hEdge_bal : H0C.toHGraph.edges.card + (tail - I.d) ≤ I.d
  hH0_eN : H0C.edgeNext = tail
  hH0_iN : H0C.incNext ≤ 1 + I.St0.hg.totalInc + (tail - I.d) * I.k
  hH0_tot : H0C.totalInc ≤ I.St0.hg.totalInc + (tail - I.d) * I.k
  hH0_vDeg : ∀ v < I.h0CapV, H0C.vDeg.getD v 0 ≤ tail
  -- SBD pool bounds (expressed cleanly in terms of `splits = tail - d`, `movedE = (d - mE) + splits`,
  -- and `movedInc = (totInc0 - H0C.totalInc) + splits * k`)
  hS_caps : SC.capN = I.St0.capN ∧ SC.capTE = I.St0.capTE ∧ SC.capA = I.St0.capA ∧
    SC.capVG = I.St0.capVG ∧ SC.hg.capV = I.St0.hg.capV ∧ SC.hg.capE = I.St0.hg.capE ∧
    SC.hg.capI = I.St0.hg.capI
  hS_Ad : I.stL.AddrsOk SC w
  hS_nN : SC.nodeNext = I.St0.nodeNext + (tail - I.d)
  hS_teN : SC.teNext = I.St0.teNext + (tail - I.d)
  hS_adhN : SC.adhNext + H0C.totalInc ≤ I.St0.adhNext + I.St0.hg.totalInc + (tail - I.d) * I.k
  hS_vN : SC.vNext + 2 * H0C.totalInc ≤ I.St0.vNext + 2 * (I.St0.hg.totalInc + (tail - I.d) * I.k)
  hS_eN : SC.hg.edgeNext + H0C.toHGraph.edges.card ≤ I.St0.hg.edgeNext + I.d + 3 * (tail - I.d)
  hS_iN : SC.hg.incNext + 3 * H0C.totalInc ≤ I.St0.hg.incNext + 3 * (I.St0.hg.totalInc + (tail - I.d) * I.k)
  hS_num : SC.hg.numEdges = I.St0.hg.numEdges + 2 * (tail - I.d)
  hS_tot : SC.hg.totalInc ≤ I.St0.hg.totalInc + 2 * (tail - I.d) * I.k
  hS_vDeg : ∀ lv < I.St0.hg.capV,
    SC.hg.vDeg.getD lv 0 + H0C.toHGraph.edges.card ≤ I.St0.hg.vDeg.getD lv 0 + I.d + 3 * (tail - I.d)
  -- Buffer lengths
  len_iBuf : iBufC.length = I.iBuf.length
  len_xBuf : xBufC.length = I.xBuf.length
  len_vOut : vOutC.length = I.vOut.length
  len_bdOut : bdOutC.length = I.bdOut.length
  len_cb : cbC.length = I.cb.length
  len_mb : mbC.length = I.mb.length
  len_qb : qbC.length = I.qb.length
  len_out : outC.length = I.out.length
  len_cBuf : cBufC.length = I.cBuf.length
  len_h0ToS : h0ToSC.length = I.h0ToS.length
  len_qArr : QC.length = I.qArr.length
  len_cBufS : cBufSC.length = I.cBufS.length
  len_vOutS : vOutSC.length = I.vOutS.length
  len_bdOutS : bdOutSC.length = I.bdOutS.length
  len_gBdOut : gBdOutC.length = I.gBdOut.length
  len_touched : touchedC.length = I.touched.length
  len_mapOut : mapOutC.length = I.mapOut.length

/-- Termination measure for `tubrBig`'s loop: `2 * |E(H0)| + (tail - head)`. -/
private def bigMeasure (H0C : HGState) (head tail : ℕ) : ℕ :=
  2 * H0C.toHGraph.edges.card + (tail - head)

/-- Loop potential for `tubrBig`. -/
private def bigPot (I : TubrBigIn) (H0C : HGState) (head tail : ℕ) : ℕ :=
  tubrBigStepCost I.k I.r * bigMeasure H0C head tail +
  2000 * (H0C.totalInc + (2 * I.d - tail) * I.k) +
  4000 * H0C.toHGraph.edges.card + 60

/-- `SC.nSize.getD 0 0 = H0C.toHGraph.edges.card + H0C.totalInc` via the shadow isomorphism. -/
private lemma big_nSize_root_eq {Gc : HGraph ℕ ℕ} {SC : SBDState} {H0C : HGState} {h0ToSC : List ℕ}
    (hVA : SC.ValidAdh Gc) (hH0V : H0C.Valid)
    (ht0 : 0 < SC.capN ∧ SC.nActive.getD 0 0 = 1 ∧ SC.nIsLeaf.getD 0 0 = 0)
    (ht0_deg : 2 ≤ SC.activeTree.degree ⟨0, ht0.1, ht0.2.1⟩)
    (hIso : HGraphIso H0C.toHGraph (SC.torsoHGraph 0) id (fun e => h0ToSC.getD e 0)) :
    SC.nSize.getD 0 0 = H0C.toHGraph.edges.card + H0C.totalInc := by
  let hV := hVA.valid
  let t0 : SC.ActiveNode := ⟨0, ht0.1, ht0.2.1⟩
  have hns := hV.node_size_eq t0 ht0_deg
  dsimp only [t0] at hns
  have hdll := hV.node_dll 0 ht0.1 ht0.2.1
  have hnd_he := hdll.1.nodup
  have hmap_fs : ((SC.nodeHalfEdges 0).map fun h => SC.hTorsoE.getD h 0).toFinset =
      (SC.nodeHalfEdges 0).toFinset.image (fun h => SC.hTorsoE.getD h 0) := by
    ext x; simp
  have hdeg_eq : SC.nDeg.getD 0 0 = (SC.torsoHGraph 0).edges.card := by
    rw [← hdll.2.1]
    have hinj : Set.InjOn (fun h => SC.hTorsoE.getD h 0) ((SC.nodeHalfEdges 0).toFinset : Set ℕ) := by
      intro h₁ h1 h₂ h2 heq
      dsimp only at heq
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      have ha1 := (hV.arena_edge_of_half t0 ht0_deg h₁ h1').2.1
      have ha2 := (hV.arena_edge_of_half t0 ht0_deg h₂ h2').2.1
      rw [← ha1, heq, ha2]
    change (SC.nodeHalfEdges 0).length = ((SC.nodeHalfEdges 0).map fun h => SC.hTorsoE.getD h 0).toFinset.card
    rw [hmap_fs, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd_he]
  have hsum_eq : ((SC.nodeHalfEdges 0).map fun h => SC.teAdhLen.getD (SC.hEdge.getD h 0) 0).sum =
      ∑ e ∈ (SC.torsoHGraph 0).edges, ((SC.torsoHGraph 0).inc e).card := by
    rw [← List.sum_toFinset _ hnd_he]
    have hinj : Set.InjOn (fun h => SC.hTorsoE.getD h 0) ((SC.nodeHalfEdges 0).toFinset : Set ℕ) := by
      intro h₁ h1 h₂ h2 heq
      dsimp only at heq
      have ha1 := (hV.arena_edge_of_half t0 ht0_deg h₁ (List.mem_toFinset.mp h1)).2.1
      have ha2 := (hV.arena_edge_of_half t0 ht0_deg h₂ (List.mem_toFinset.mp h2)).2.1
      rw [← ha1, heq, ha2]
    change ∑ h ∈ (SC.nodeHalfEdges 0).toFinset, SC.teAdhLen.getD (SC.hEdge.getD h 0) 0 =
      ∑ e ∈ ((SC.nodeHalfEdges 0).map fun h => SC.hTorsoE.getD h 0).toFinset, ((SC.torsoHGraph 0).inc e).card
    rw [hmap_fs, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh' := List.mem_toFinset.mp hh
    have hmem : SC.hTorsoE.getD h 0 ∈ SC.torsoEdgeSet 0 :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hh')
    rw [SC.torsoHGraph_inc_of_mem hmem]
    exact (SBDState.arena_inc_card_eq_adhLen hV ht0_deg hh').symm
  have hcards : (SC.torsoHGraph 0).edges.card = H0C.toHGraph.edges.card := by
    rw [hIso.edges_eq, Finset.card_image_of_injOn hIso.injE]
  have htot : ∑ e ∈ (SC.torsoHGraph 0).edges, ((SC.torsoHGraph 0).inc e).card = H0C.totalInc := by
    rw [hIso.edges_eq, Finset.sum_image hIso.injE, hH0V.totalInc_eq]
    refine Finset.sum_congr rfl fun e he => hIso.card_inc_eq he
  rw [hns, hdeg_eq, hsum_eq, hcards, htot]

/-- Trivial base case for `TubrBigPost` when `nV ≤ 6 * chipH k`. -/
private lemma tubrBigPost_trivial {w : ℕ} {I : TubrBigIn} (hOk : I.Ok w)
    (hle : I.nV ≤ 6 * chipH I.k) :
    TubrBigPost I I.St0 := by
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIsoTriv⟩ := trivSBDInv_validAdh hOk.hTriv
  refine ⟨hVA0, fun x y hxy hx hy => (hno_int_sep hVA0 x y hxy ⟨hx, hy⟩).elim,
    fun z hz => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hz0 : z.1 = 0 := (hdeg2_iff z).mp hz
  have h0_lt : 0 < I.St0.capN := by simpa [hz0] using z.2.1
  have h0_act : I.St0.nActive.getD 0 0 = 1 := by simpa [hz0] using z.2.2
  let t0 : I.St0.ActiveNode := ⟨0, h0_lt, h0_act⟩
  have hz_eq : z = t0 := Subtype.ext hz0
  have hdeg0 : 2 ≤ I.St0.activeTree.degree t0 := hz_eq ▸ hz
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 hdeg0
  rw [hz_eq]
  left
  rw [φ0.card_verts_eq, ← hIsoTriv.card_verts_eq, hOk.hverts, Finset.card_range]
  exact hle

/-- Arithmetic bound for one splitting iteration of `tubrBig`. -/
private lemma big_split_credit_arith {k r m0 m1 head tail d tot0 tot1 cLen sumC bdLen : ℕ}
    (hc2 : 2 ≤ cLen) (hbd_le : bdLen ≤ k) (htail_lt : tail < 2 * d)
    (hm_eq : m1 + cLen = m0 + 1) (htot_eq : tot1 + sumC = tot0 + bdLen) :
    tubrBigFindCost (chipH k) k r + (45 * cLen + 30) +
      (1700 * (sumC + cLen + 1) + 2200) + (220 * (sumC + cLen + 1) + 40) +
      80 + (240 * bdLen + 40) + 450 +
      (tubrBigStepCost k r * (2 * m1 + (tail + 1 - head)) +
        2000 * (tot1 + (2 * d - (tail + 1)) * k) + 4000 * m1 + 60) ≤
    tubrBigStepCost k r * (2 * m0 + (tail - head)) +
      2000 * (tot0 + (2 * d - tail) * k) + 4000 * m0 + 60 := by
  have hM_drop : 2 * m1 + (tail + 1 - head) + 1 ≤ 2 * m0 + (tail - head) := by wr_omega
  have hS_drop : tubrBigStepCost k r * (2 * m1 + (tail + 1 - head)) + tubrBigStepCost k r ≤
      tubrBigStepCost k r * (2 * m0 + (tail - head)) := by
    calc _ = tubrBigStepCost k r * (2 * m1 + (tail + 1 - head) + 1) := by rw [Nat.mul_succ]
      _ ≤ _ := Nat.mul_le_mul_left _ hM_drop
  have hk_drop : (2 * d - tail) * k = (2 * d - (tail + 1)) * k + k := by
    have : 2 * d - tail = (2 * d - (tail + 1)) + 1 := by wr_omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have h240 : 240 * bdLen ≤ 240 * k := Nat.mul_le_mul_left 240 hbd_le
  have h2000 : 2000 * bdLen ≤ 2000 * k := Nat.mul_le_mul_left 2000 hbd_le
  rw [hk_drop]
  unfold tubrBigStepCost at *
  wr_omega

/-- Arithmetic bound for initial `tubrBig` cost vs `initH0` + initial potential. -/
private lemma big_init_credit_arith (d k r totInc : ℕ) :
    320 * (totInc + d) + 120 +
      (tubrBigStepCost k r * (2 * d + d) + 2000 * (totInc + (2 * d - d) * k) + 4000 * d + 60) + 150 ≤
    tubrBigCost d k r totInc := by
  unfold tubrBigCost
  have h1 : tubrBigStepCost k r * (2 * d + d) = 3 * d * tubrBigStepCost k r := by
    rw [show 2 * d + d = 3 * d by wr_omega, Nat.mul_comm]
  have h2 : 2 * d - d = d := by wr_omega
  have h3 : 2000 * (totInc + d * k) = 2000 * totInc + 2000 * d * k := by ring
  rw [h1, h2, h3]
  wr_omega

/-! ## Pure step lemma for the `found = 1` split branch -/

private lemma bigLoopInv_split_step {w : ℕ} {I : TubrBigIn}
    {SC S' : SBDState} {H0C S'_1 S'_2 : HGState}
    {h0ToSC QC iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' dst' : List ℕ}
    {vOut'_1 bdOut'_1 gBdOut' touched' mapOut' : List ℕ}
    {iBufC xBufC vOutC bdOutC cbC mbC qbC outC cBufC cBufSC : List ℕ}
    {vOutSC bdOutSC gBdOutC touchedC mapOutC : List ℕ}
    {head tail curV cLen vDrop bdLen : ℕ}
    (hOk : I.Ok w)
    (hinv : BigLoopInv w I SC H0C h0ToSC QC head tail curV
      iBufC xBufC vOutC bdOutC cbC mbC qbC outC cBufC cBufSC
      vOutSC bdOutSC gBdOutC touchedC mapOutC)
    (hcurV_big : 6 * chipH I.k < curV)
    (hTail_lt_2d : tail < 2 * I.d)
    (htail_lt_h0ToS : tail < h0ToSC.length) (htail_lt_Q : tail < QC.length)
    (hC_len : (cBuf'.take cLen).length = cLen)
    (hC_nd : (cBuf'.take cLen).Nodup)
    (hC_sub : (cBuf'.take cLen).toFinset ⊆ H0C.toHGraph.edges)
    (hC_ge2 : 2 ≤ cLen)
    (hvDrop_eq : vDrop = (H0C.toHGraph.edgeVerts (cBuf'.take cLen).toFinset).card -
      H0C.toHGraph.lam (cBuf'.take cLen).toFinset)
    (hbdLen_eq : bdLen = (H0C.toHGraph.bd (cBuf'.take cLen).toFinset).card)
    (hbdLen_le_k : bdLen ≤ I.k)
    (hC_lam_eq : H0C.toHGraph.lam (cBuf'.take cLen).toFinset = I.k - 1)
    (hbd_tk_len : (bdOut'.take bdLen).length = bdLen)
    (hbd_set : (bdOut'.take bdLen).toFinset = H0C.toHGraph.bd (cBuf'.take cLen).toFinset)
    (hCS_len : ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).length = cLen)
    (hCS_fs : ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).toFinset =
      (cBuf'.take cLen).toFinset.image (fun e => h0ToSC.getD e 0))
    (hCS_nd : ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).Nodup)
    (hCS_sub_tor : ∀ e ∈ (cBuf'.take cLen).map fun e => h0ToSC.getD e 0, e ∈ SC.torsoEdgeSet 0)
    (hCS_chip : (SC.torsoHGraph 0).IsChiplet I.k
      ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).toFinset)
    (hC_sumInc_eq : (((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).map fun e =>
        (SC.hg.toHGraph.inc e).card).sum =
      ((cBuf'.take cLen).map fun e => (H0C.toHGraph.inc e).card).sum)
    (hSpSt : IsSplitState SC S' 0 ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0) mapOut')
    (hVA' : S'.ValidAdh I.Gc)
    (hS'_capV : S'.hg.capV = SC.hg.capV) (hS'_capE : S'.hg.capE = SC.hg.capE)
    (hS'_capI : S'.hg.capI = SC.hg.capI)
    (hS'_nN : S'.nodeNext = SC.nodeNext + 1) (hS'_teN : S'.teNext = SC.teNext + 1)
    (hS'_adhN : S'.adhNext ≤ SC.adhNext + ((cBuf'.take cLen).map fun e => (H0C.toHGraph.inc e).card).sum)
    (hS'_vN : S'.vNext ≤ SC.vNext + 2 * ((cBuf'.take cLen).map fun e => (H0C.toHGraph.inc e).card).sum)
    (hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext + ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).length + 2)
    (hS'_iN : S'.hg.incNext ≤ SC.hg.incNext + 3 * ((cBuf'.take cLen).map fun e => (H0C.toHGraph.inc e).card).sum)
    (hS'_num : S'.hg.numEdges = SC.hg.numEdges + 2)
    (hS'_tot : S'.hg.totalInc = SC.hg.totalInc + 2 * SC.hg.toHGraph.lam
      ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).toFinset)
    (hS'_deg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 +
      ((cBuf'.take cLen).map fun e => h0ToSC.getD e 0).length + 2)
    (hS'_Ad : I.stL.AddrsOk S' w)
    (hDelP : DelEdgesPost ⟨I.h0L, H0C, cBuf'.take cLen⟩ S'_1)
    (hH01Caps : S'_1.capV = I.h0CapV ∧ S'_1.capE = I.h0CapE ∧ S'_1.capI = I.h0CapI)
    (hH01_eN : S'_1.edgeNext = tail)
    (hH02_edges : S'_1.addEdge.toHGraph.edges = insert tail S'_1.toHGraph.edges)
    (hH02_inc_old : ∀ e' ≠ tail, S'_1.addEdge.toHGraph.inc e' = S'_1.toHGraph.inc e')
    (hAvP : AddVertsPost ⟨I.h0L, S'_1.addEdge, tail, bdOut'.take bdLen⟩ S'_2)
    (hlen_iB' : iBuf'.length = I.iBuf.length) (hlen_xB' : xBuf'.length = I.xBuf.length)
    (hlen_vO' : vOut'.length = I.vOut.length) (hlen_bdO' : bdOut'.length = I.bdOut.length)
    (hlen_cb' : cb'.length = I.cb.length) (hlen_mb' : mb'.length = I.mb.length)
    (hlen_qb' : qb'.length = I.qb.length) (hlen_out' : out'.length = I.out.length)
    (hlen_cB' : cBuf'.length = I.cBuf.length) (hcBS'_len : dst'.length = cBufSC.length)
    (hS'_vOL : vOut'_1.length = vOutSC.length) (hS'_bdOL : bdOut'_1.length = bdOutSC.length)
    (hS'_gbdOL : gBdOut'.length = gBdOutC.length) (hS'_tcL : touched'.length = touchedC.length)
    (hS'_moL : mapOut'.length = mapOutC.length) :
    (S'_2.toHGraph.edges.card + cLen = H0C.toHGraph.edges.card + 1) ∧
    (S'_2.totalInc + ((cBuf'.take cLen).map fun e => (H0C.toHGraph.inc e).card).sum =
      H0C.totalInc + bdLen) ∧
    BigLoopInv w I S' S'_2
      (h0ToSC.set tail (S'.hTorsoE.getD (2 * SC.teNext) 0))
      (QC.set tail tail) head (tail + 1) (curV - vDrop)
      iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' dst'
      vOut'_1 bdOut'_1 gBdOut' touched' mapOut' := by
  wr_set C := cBuf'.take cLen
  wr_set CS := C.map fun e => h0ToSC.getD e 0
  wr_set sumC := (C.map fun e => (H0C.toHGraph.inc e).card).sum
  have hH0V := hinv.hH0V; have hH0Caps := hinv.hH0Caps
  have hSCaps := hinv.hS_caps; have hlenQ := hinv.len_qArr; have hlenH0ToS := hinv.len_h0ToS
  have hH0'_edges : S'_2.toHGraph.edges = insert tail (H0C.toHGraph.edges \ C.toFinset) := by
    have h1 := hAvP.edges; dsimp only at h1; rw [h1, hH02_edges, hDelP.edges]
  have hH0'_inc_new : S'_2.toHGraph.inc tail = H0C.toHGraph.bd C.toFinset := by
    have h1 := hAvP.inc_e; dsimp only at h1; rw [h1, hbd_set]
  have hH0'_inc_old : ∀ e ≠ tail, e ∈ H0C.toHGraph.edges \ C.toFinset →
      S'_2.toHGraph.inc e = H0C.toHGraph.inc e := fun e hne he => by
    have h1 := hAvP.inc_other e hne; dsimp only at h1; rw [h1, hH02_inc_old e hne]
    exact hDelP.inc_other e (fun hm => (Finset.mem_sdiff.mp he).2 (List.mem_toFinset.mpr hm))
  have htail_not_H0C : tail ∉ H0C.toHGraph.edges := fun hm => by
    have := (hH0V.mem_edges_iff.mp hm).1; rw [hinv.hH0_eN] at this; wr_omega
  have hH0'_card : S'_2.toHGraph.edges.card + cLen = H0C.toHGraph.edges.card + 1 := by
    rw [hH0'_edges, Finset.card_insert_of_notMem (fun hm => htail_not_H0C (Finset.mem_sdiff.mp hm).1)]
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
    rw [List.toFinset_card_of_nodup hC_nd, hC_len] at h1; wr_omega
  have hH0'_tot_eq : S'_2.totalInc + sumC = H0C.totalInc + bdLen := by
    have h1 : S'_2.totalInc = ∑ e ∈ S'_2.toHGraph.edges, (S'_2.toHGraph.inc e).card := hAvP.hV.totalInc_eq
    rw [h1, hH0'_edges, Finset.sum_insert (fun hm => htail_not_H0C (Finset.mem_sdiff.mp hm).1),
      hH0'_inc_new]
    have hsum_old : ∑ e ∈ H0C.toHGraph.edges \ C.toFinset, (S'_2.toHGraph.inc e).card =
        ∑ e ∈ H0C.toHGraph.edges \ C.toFinset, (H0C.toHGraph.inc e).card :=
      Finset.sum_congr rfl fun e he => by
        rw [hH0'_inc_old e (fun h => htail_not_H0C (h ▸ (Finset.mem_sdiff.mp he).1)) he]
    rw [hsum_old]
    have hpart := Finset.sum_sdiff hC_sub (f := fun e => (H0C.toHGraph.inc e).card)
    rw [← hH0V.totalInc_eq, List.sum_toFinset _ hC_nd] at hpart
    change (H0C.toHGraph.bd C.toFinset).card + _ + sumC = H0C.totalInc + bdLen
    have hbd_c : (H0C.toHGraph.bd C.toFinset).card = bdLen := hbdLen_eq.symm
    wr_omega
  have hIso' := bigH0Iso_step hinv.big.validAdh hVA' hinv.big.t0_act hinv.hIso
    hC_sub htail_not_H0C hH0'_edges hH0'_inc_new hH0'_inc_old hSpSt rfl htail_lt_h0ToS
  have hcurV_eq : curV - vDrop =
      curV - ((SC.torsoHGraph 0).edgeVerts CS.toFinset).card + (SC.torsoHGraph 0).lam CS.toFinset := by
    have h1 : ((SC.torsoHGraph 0).edgeVerts CS.toFinset).card = (H0C.toHGraph.edgeVerts C.toFinset).card := by
      rw [hCS_fs]; exact hinv.hIso.card_edgeVerts_eq hC_sub
    have h2 : (SC.torsoHGraph 0).lam CS.toFinset = H0C.toHGraph.lam C.toFinset := by
      rw [hCS_fs]; exact hinv.hIso.lam_eq hC_sub
    have h3 : H0C.toHGraph.lam C.toFinset ≤ (H0C.toHGraph.edgeVerts C.toFinset).card :=
      Finset.card_le_card (H0C.toHGraph.bd_subset_edgeVerts hC_sub)
    have h4 : (H0C.toHGraph.edgeVerts C.toFinset).card ≤ curV := by
      rw [hinv.big.curV_eq, hinv.hIso.card_verts_eq]
      exact Finset.card_le_card (H0C.toHGraph.edgeVerts_subset_verts hC_sub)
    rw [h1, h2, hvDrop_eq]; wr_omega
  have hBig1 : BigStepInv I.Gc I.k I.r S'
      ((mkQS SC H0C h0ToSC QC).set tail (S'.hTorsoE.getD (2 * SC.teNext) 0))
      head (tail + 1) (curV - vDrop) := by
    rw [hcurV_eq]
    exact bigStepInv_split hOk.hk hinv.big hcurV_big hCS_nd hCS_chip hSpSt hVA' rfl
      (by rw [mkQS_length, hlenQ]; have := hOk.hqArr; wr_omega)
  wr_set eNewS := S'.hTorsoE.getD (2 * SC.teNext) 0
  wr_set h0ToS' := h0ToSC.set tail eNewS
  wr_set Q' := QC.set tail tail
  have hBig' : BigStepInv I.Gc I.k I.r S' (mkQS S' S'_2 h0ToS' Q') head (tail + 1) (curV - vDrop) := by
    refine ⟨hBig1.validAdh, hBig1.t0_act, hBig1.t0_deg, hBig1.seps, hBig1.other_le,
      hBig1.rank_le, hBig1.curV_eq, hBig1.root_tubr, hBig1.root_noChipLt,
      hBig1.root_noSmall, hBig1.root_noMultNe,
      ⟨hBig1.q_bounds.1, by rw [mkQS_length, List.length_set, hlenQ]; have := hOk.hqArr; wr_omega⟩, ?_⟩
    intro D hD
    by_cases hnew : eNewS ∈ D
    · refine ⟨tail, hinv.big.q_bounds.1, by wr_omega, ?_⟩
      rw [mkQS_getD _ _ _ _ (by rw [List.length_set]; exact htail_lt_Q)]
      have hQt : Q'.getD tail 0 = tail := hg_getD_set_self htail_lt_Q
      have htMem : tail ∈ S'_2.toHGraph.edges := by rw [hH0'_edges]; exact Finset.mem_insert_self _ _
      rw [hQt]; simp only [htMem, ↓reduceIte]
      dsimp only [h0ToS']; rw [hg_getD_set_self htail_lt_h0ToS]
      exact hnew
    · obtain ⟨idx, hlo, hhi, hmem⟩ := hBig1.q_cover D hD
      have hidx_ne : idx ≠ tail := fun h => by
        subst h
        rw [hg_getD_set_self (by rw [mkQS_length]; exact htail_lt_Q)] at hmem
        exact hnew hmem
      have hidx_lt : idx < tail := by wr_omega
      rw [hg_getD_set_ne hidx_ne.symm] at hmem
      have hidx_lt_Q : idx < QC.length := by wr_omega
      rw [mkQS_getD _ _ _ _ hidx_lt_Q] at hmem
      have hx_unsplit : ∀ x ∈ D, x ∈ SC.torsoEdgeSet 0 ∧ x ∉ CS ∧ x < SC.hg.edgeNext := fun x hx => by
        have hx_ne : x ≠ eNewS := fun h => hnew (h ▸ hx)
        have hx_t : x ∈ S'.torsoEdgeSet 0 := hD.1 hx
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hx_t
        obtain ⟨h, hh, rfl⟩ := hx_t
        rcases (hSpSt.dll_t.2 h).mp hh with rfl | ⟨hh0, hnotCS⟩
        · exact (hx_ne rfl).elim
        · have hhte := hSpSt.arena_t_old_preserved h hh0 hnotCS
          rw [hhte]
          refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hh0), hnotCS, ?_⟩
          exact (hinv.big.validAdh.valid.hg_valid.mem_edges_iff.mp
            (hinv.big.validAdh.valid.arena_edge_of_half ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩
              hinv.big.t0_deg h hh0).1).1
      have hqi_act : QC.getD idx 0 ∈ H0C.toHGraph.edges := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hmem
        have := (hx_unsplit _ hmem).2.2; wr_omega
      simp only [hqi_act, ↓reduceIte] at hmem
      have hqi_notC : QC.getD idx 0 ∉ C.toFinset := fun hc =>
        (hx_unsplit _ hmem).2.1 (by
          rw [← List.mem_toFinset, hCS_fs]; exact Finset.mem_image_of_mem _ hc)
      have hqi_in_H0' : QC.getD idx 0 ∈ S'_2.toHGraph.edges := by
        rw [hH0'_edges]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hqi_act, hqi_notC⟩)
      have hqi_ne_tail : QC.getD idx 0 ≠ tail := by
        have := hinv.hQ_lt idx hidx_lt; rw [hinv.hH0_eN] at this; wr_omega
      refine ⟨idx, hlo, hhi, ?_⟩
      rw [mkQS_getD _ _ _ _ (by rw [List.length_set]; exact hidx_lt_Q)]
      have hQi : Q'.getD idx 0 = QC.getD idx 0 := hg_getD_set_ne hidx_ne.symm
      rw [hQi]; simp only [hqi_in_H0', ↓reduceIte]
      dsimp only [h0ToS']; rw [hg_getD_set_ne hqi_ne_tail.symm]
      exact hmem
  have hS'_lam_le : SC.hg.toHGraph.lam CS.toFinset ≤ I.k := by
    have hCS_sub_t : CS.toFinset ⊆ SC.torsoEdgeSet 0 := fun e he => hCS_sub_tor e (List.mem_toFinset.mp he)
    have h1 := (arena_bd_image_eq_torso_bd hinv.big.validAdh hinv.big.t0_deg hCS_sub_t).2.2.2.1
    let φC := SBDState.torsoHGraph_iso_toSBD_torso hinv.big.validAdh hinv.big.t0_deg
    have h2 : (hinv.big.validAdh.valid.toSBD.torso ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩).lam
        (CS.toFinset.image (arenaEdgeNbr hinv.big.validAdh.valid ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩ hinv.big.t0_deg)) =
        (SC.torsoHGraph 0).lam CS.toFinset := φC.lam_eq hCS_sub_t
    have h3 : (SC.torsoHGraph 0).lam CS.toFinset = H0C.toHGraph.lam C.toFinset := by
      rw [hCS_fs]; exact hinv.hIso.lam_eq hC_sub
    change (SC.hg.toHGraph.bd CS.toFinset).card ≤ I.k
    rw [h1]
    change (hinv.big.validAdh.valid.toSBD.torso ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩).lam
      (CS.toFinset.image (arenaEdgeNbr hinv.big.validAdh.valid ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩ hinv.big.t0_deg)) ≤ I.k
    rw [h2, h3, hC_lam_eq]; wr_omega
  have hsumC_le_tot : sumC ≤ H0C.totalInc := by
    dsimp only [sumC]
    rw [← List.sum_toFinset _ hC_nd, hH0V.totalInc_eq]
    exact Finset.sum_le_sum_of_subset hC_sub
  have hTail_ge := hinv.hTail_ge
  have hBal := hinv.hEdge_bal
  have hk_step : (tail + 1 - I.d) * I.k = (tail - I.d) * I.k + I.k := by
    rw [show tail + 1 - I.d = (tail - I.d) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
  have h2k_step : 2 * (tail + 1 - I.d) * I.k = 2 * (tail - I.d) * I.k + 2 * I.k := by
    rw [Nat.mul_assoc, Nat.mul_assoc, hk_step, Nat.mul_add]
  refine ⟨hH0'_card, hH0'_tot_eq, hBig', hAvP.hV,
    ⟨hAvP.caps.1.trans hH01Caps.1, hAvP.caps.2.1.trans hH01Caps.2.1, hAvP.caps.2.2.trans hH01Caps.2.2⟩,
    hIso', ?_, ?_,
    by wr_omega, by wr_omega,
    by have h1 := hAvP.edgeNext; dsimp only [HGState.addEdge] at h1; rw [h1, hH01_eN],
    by have h1 := hAvP.incNext; have h2 := hDelP.incNext; dsimp only [HGState.addEdge] at h1 h2
       rw [h1, h2, hbd_tk_len, hk_step]; have := hinv.hH0_iN; wr_omega,
    by rw [hk_step]; have := hinv.hH0_tot; wr_omega,
    fun v hv => by
      have h1 := hAvP.vDeg_le v (hH01Caps.1.symm ▸ hv)
      dsimp only [HGState.addEdge] at h1
      have h2 := (hDelP.vDeg_le v (hH0Caps.1.symm ▸ hv)).trans (hinv.hH0_vDeg v hv)
      split_ifs at h1 <;> wr_omega,
    ⟨hSpSt.capN_eq.trans hSCaps.1, hSpSt.capTE_eq.trans hSCaps.2.1,
     hSpSt.capA_eq.trans hSCaps.2.2.1, hSpSt.capVG_eq.trans hSCaps.2.2.2.1,
     hS'_capV.trans hSCaps.2.2.2.2.1, hS'_capE.trans hSCaps.2.2.2.2.2.1,
     hS'_capI.trans hSCaps.2.2.2.2.2.2⟩,
    hS'_Ad, by rw [hS'_nN, hinv.hS_nN]; wr_omega, by rw [hS'_teN, hinv.hS_teN]; wr_omega,
    by rw [hk_step]; have := hinv.hS_adhN; wr_omega,
    by rw [hk_step]; have := hinv.hS_vN; wr_omega,
    by rw [hS'_eN, hCS_len]; have := hinv.hS_eN; wr_omega,
    by rw [hk_step]; have := hinv.hS_iN; wr_omega,
    by rw [hS'_num, hinv.hS_num]; wr_omega,
    by rw [h2k_step]; have := hinv.hS_tot; wr_omega,
    fun lv hlv => by
      have h1 := hS'_deg lv (hSCaps.2.2.2.2.1.symm ▸ hlv)
      have h2 := hinv.hS_vDeg lv hlv
      rw [hCS_len] at h1; wr_omega,
    hlen_iB', hlen_xB', hlen_vO', hlen_bdO', hlen_cb', hlen_mb', hlen_qb',
    hlen_out', hlen_cB', by rw [List.length_set, hlenH0ToS],
    by rw [List.length_set, hlenQ], hcBS'_len.trans hinv.len_cBufS,
    hS'_vOL.trans hinv.len_vOutS, hS'_bdOL.trans hinv.len_bdOutS,
    hS'_gbdOL.trans hinv.len_gBdOut, hS'_tcL.trans hinv.len_touched,
    hS'_moL.trans hinv.len_mapOut⟩
  · intro e he v hv
    rw [hH0'_edges, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [hH0'_inc_new] at hv
      have hv_ev := H0C.toHGraph.bd_subset_edgeVerts hC_sub hv
      obtain ⟨e', he'C, hve'⟩ := HGraph.mem_edgeVerts.mp hv_ev
      exact hinv.hH0_vlt e' (hC_sub he'C) v hve'
    · have hne : e ≠ tail := fun h => htail_not_H0C (h ▸ (Finset.mem_sdiff.mp he).1)
      rw [hH0'_inc_old e hne he] at hv
      exact hinv.hH0_vlt e (Finset.mem_sdiff.mp he).1 v hv
  · intro j hj
    have hH0'_eN : S'_2.edgeNext = tail + 1 := by
      have h1 := hAvP.edgeNext; dsimp only [HGState.addEdge] at h1; rw [h1, hH01_eN]
    rw [hH0'_eN]
    by_cases hjt : j = tail
    · subst hjt; rw [hg_getD_set_self htail_lt_Q]; wr_omega
    · rw [hg_getD_set_ne (Ne.symm hjt)]; have := hinv.hQ_lt j (by wr_omega); rw [hinv.hH0_eN] at this; wr_omega

/-! ## Specification and proof of `tubrBigSplitStep` -/

/-- Input bundle for `tubrBigSplitStepSpec`. -/
structure BigSplitStepIn where
  Gc : HGraph ℕ ℕ
  stL : SBDLayout
  SC : SBDState
  h0L : HGLayout
  H0C : HGState
  C : List ℕ
  bd : List ℕ
  h0ToSC : List ℕ
  cBufSC : List ℕ
  vOutSC : List ℕ
  bdOutSC : List ℕ
  gBdOutC : List ℕ
  touchedC : List ℕ
  mapOutC : List ℕ

/-- Cost of one split step `tubrBigSplitStep`. -/
def tubrBigSplitStepCost (I : BigSplitStepIn) : ℕ :=
  let CS := I.C.map fun e => I.h0ToSC.getD e 0
  45 * I.C.length +
  1700 * edgeSetWork I.SC.hg.toHGraph CS +
  220 * edgeSetWork I.H0C.toHGraph I.C +
  240 * I.bd.length + 2550

/-- Preconditions for `tubrBigSplitStepSpec`. -/
structure BigSplitStepIn.Ok (w : ℕ) (I : BigSplitStepIn) : Prop where
  -- `mapArr` preconditions
  hC_le_cBS : I.C.length ≤ I.cBufSC.length
  hC_lt_h0ToS : ∀ x ∈ I.C, x < I.h0ToSC.length
  hcLen_W : I.C.length + 1 < 2 ^ w
  -- `sbdSplit` preconditions on `CS := I.C.map (fun e => I.h0ToSC.getD e 0)`
  hVA : I.SC.ValidAdh I.Gc
  hSAd : I.stL.AddrsOk I.SC w
  ht0_lt : 0 < I.SC.capN
  ht0_act : I.SC.nActive.getD 0 0 = 1
  ht0_int : I.SC.nIsLeaf.getD 0 0 = 0
  hCS_nd : (I.C.map fun e => I.h0ToSC.getD e 0).Nodup
  hCS_sub : ∀ e ∈ (I.C.map fun e => I.h0ToSC.getD e 0), e ∈ I.SC.torsoEdgeSet 0
  hCS_ge2 : 2 ≤ I.C.length
  hCS_compl : I.C.length + 2 ≤ I.SC.nDeg.getD 0 0
  hSP_nCap : I.SC.nodeNext + 1 ≤ I.SC.capN
  hSP_teCap : I.SC.teNext + 1 ≤ I.SC.capTE
  hSP_aCap : I.SC.adhNext + ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.capA
  hSP_vCap : I.SC.vNext + 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.hg.capV
  hSP_eCap : I.SC.hg.edgeNext + I.C.length + 2 ≤ I.SC.hg.capE
  hSP_iCap : I.SC.hg.incNext + 3 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.hg.capI
  hSP_vOL : ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.vOutSC.length
  hSP_bdOL : ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.bdOutSC.length
  hSP_gbdOL : ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.gBdOutC.length
  hSP_tcL : 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.touchedC.length
  hSP_moL : I.C.length ≤ I.mapOutC.length
  hSP_nW : I.SC.nodeNext + 1 < 2 ^ w
  hSP_teW : 2 * (I.SC.teNext + 1) < 2 ^ w
  hSP_aW : I.SC.adhNext + ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum < 2 ^ w
  hSP_vW : I.SC.vNext + 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hSP_2sW : 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hSP_numW : I.SC.hg.numEdges + 4 < 2 ^ w
  hSP_totW : I.SC.hg.totalInc + 3 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum < 2 ^ w
  hSP_degW : ∀ lv < I.SC.hg.capV, I.SC.hg.vDeg.getD lv 0 + I.C.length + 3 < 2 ^ w
  hSP_szW : I.SC.nSize.getD 0 0 + ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  hSP_dsW : I.C.length + 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  -- Shadow `H0` update preconditions (`delEdges`, `addEdge`, `addVerts`, `h0ToS[eNewH] := eNewS`)
  hH0V : I.H0C.Valid
  hC_nd : I.C.Nodup
  hC_sub : ∀ e ∈ I.C, e ∈ I.H0C.toHGraph.edges
  hH0_eCap : I.H0C.edgeNext < I.H0C.capE
  hH0_eN_lt_h0ToS : I.H0C.edgeNext < I.h0ToSC.length
  hH0_numW : I.H0C.numEdges + 1 < 2 ^ w
  hbd_nd : I.bd.Nodup
  hbd_vlt : ∀ v ∈ I.bd, v < I.H0C.capV
  hH0_iCap : I.H0C.incNext + I.bd.length ≤ I.H0C.capI
  hH0_totW : I.H0C.totalInc + I.bd.length + 1 < 2 ^ w
  hH0_degW : ∀ v < I.H0C.capV, I.H0C.vDeg.getD v 0 + 1 < 2 ^ w
  hbd_lenW : I.bd.length + 1 < 2 ^ w
  hh0DescP : I.h0L.descP + 13 < 2 ^ w
  hh0HdrP : I.h0L.hdrP + 4 < 2 ^ w
  hh0VDegP : I.h0L.vDegP + I.H0C.capV < 2 ^ w
  hh0VIHP : I.h0L.vIncHeadP + I.H0C.capV < 2 ^ w
  hh0EAP : I.h0L.eActiveP + I.H0C.capE < 2 ^ w
  hh0ESP : I.h0L.eSizeP + I.H0C.capE < 2 ^ w
  hh0EIHP : I.h0L.eIncHeadP + I.H0C.capE < 2 ^ w
  hh0IncVP : I.h0L.incVP + I.H0C.capI < 2 ^ w
  hh0IncEP : I.h0L.incEP + I.H0C.capI < 2 ^ w
  hh0ViPP : I.h0L.viPrevP + I.H0C.capI < 2 ^ w
  hh0ViNP : I.h0L.viNextP + I.H0C.capI < 2 ^ w
  hh0EiNP : I.h0L.eiNextP + I.H0C.capI < 2 ^ w

/-- Postcondition bundle of `tubrBigSplitStep`. -/
structure BigSplitStepPost (w : ℕ) (I : BigSplitStepIn) (S' : SBDState) (H0' : HGState)
    (cBufS' vOutS' bdOutS' gBdOut' touched' mapOut' : List ℕ) : Prop where
  hSpSt : IsSplitState I.SC S' 0 (I.C.map fun e => I.h0ToSC.getD e 0) mapOut'
  hVA' : S'.ValidAdh I.Gc
  hS'_capV : S'.hg.capV = I.SC.hg.capV
  hS'_capE : S'.hg.capE = I.SC.hg.capE
  hS'_capI : S'.hg.capI = I.SC.hg.capI
  hS'_nN : S'.nodeNext = I.SC.nodeNext + 1
  hS'_teN : S'.teNext = I.SC.teNext + 1
  hS'_adhN : S'.adhNext ≤ I.SC.adhNext + ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum
  hS'_vN : S'.vNext ≤ I.SC.vNext + 2 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum
  hS'_eN : S'.hg.edgeNext = I.SC.hg.edgeNext + I.C.length + 2
  hS'_iN : S'.hg.incNext ≤ I.SC.hg.incNext + 3 * ((I.C.map fun e => I.h0ToSC.getD e 0).map fun e => (I.SC.hg.toHGraph.inc e).card).sum
  hS'_num : S'.hg.numEdges = I.SC.hg.numEdges + 2
  hS'_tot : S'.hg.totalInc = I.SC.hg.totalInc + 2 * I.SC.hg.toHGraph.lam (I.C.map fun e => I.h0ToSC.getD e 0).toFinset
  hS'_deg : ∀ lv < I.SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.SC.hg.vDeg.getD lv 0 + I.C.length + 2
  hS'_Ad : I.stL.AddrsOk S' w
  hH0_mid : ∃ H01 : HGState,
    DelEdgesPost ⟨I.h0L, I.H0C, I.C⟩ H01 ∧
    H01.capV = I.H0C.capV ∧ H01.capE = I.H0C.capE ∧ H01.capI = I.H0C.capI ∧
    H01.edgeNext = I.H0C.edgeNext ∧
    H01.addEdge.toHGraph.edges = insert I.H0C.edgeNext H01.toHGraph.edges ∧
    (∀ e' ≠ I.H0C.edgeNext, H01.addEdge.toHGraph.inc e' = H01.toHGraph.inc e') ∧
    AddVertsPost ⟨I.h0L, H01.addEdge, I.H0C.edgeNext, I.bd⟩ H0'
  hcBS'_len : cBufS'.length = I.cBufSC.length
  hS'_vOL : vOutS'.length = I.vOutSC.length
  hS'_bdOL : bdOutS'.length = I.bdOutSC.length
  hS'_gbdOL : gBdOut'.length = I.gBdOutC.length
  hS'_tcL : touched'.length = I.touchedC.length
  hS'_moL : mapOut'.length = I.mapOutC.length

/-- Separation-logic specification of `tubrBigSplitStep`. -/
def tubrBigSplitStepSpec (w : ℕ) : Spec BigSplitStepIn where
  pre I args :=
    ⨆ (cBufP : ℕ) (bdOutP : ℕ) (h0ToSP : ℕ) (cBufSP : ℕ) (vOutSP : ℕ) (bdOutSP : ℕ)
      (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
    ⌜args = [I.stL.descP, I.stL.hdrP, I.stL.hTorsoEP, I.h0L.descP,
      cBufP, I.C.length, bdOutP, I.bd.length, h0ToSP, cBufSP,
      vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
      I.Ok w ∧
      cBufP + I.C.length < 2 ^ w ∧ bdOutP + I.bd.length < 2 ^ w ∧
      h0ToSP + I.h0ToSC.length < 2 ^ w ∧ cBufSP + I.cBufSC.length < 2 ^ w ∧
      vOutSP + I.vOutSC.length < 2 ^ w ∧ bdOutSP + I.bdOutSC.length < 2 ^ w ∧
      gBdOutP + I.gBdOutC.length < 2 ^ w ∧ tcP + I.touchedC.length < 2 ^ w ∧
      moP + I.mapOutC.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    sbdAssn I.stL I.SC * hgAssn I.h0L I.H0C *
    Assn.list cBufP I.C * Assn.list bdOutP I.bd *
    Assn.list h0ToSP I.h0ToSC * Assn.list cBufSP I.cBufSC *
    tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
      I.vOutSC I.bdOutSC I.gBdOutC I.touchedC I.mapOutC b0 b1 c0 c1 d0 d1
  post I args v :=
    ⨆ (cBufP : ℕ) (bdOutP : ℕ) (h0ToSP : ℕ) (cBufSP : ℕ) (vOutSP : ℕ) (bdOutSP : ℕ)
      (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ) (d0' : ℕ) (d1' : ℕ)
      (S' : SBDState) (H0' : HGState)
      (cBufS' : List ℕ) (vOutS' : List ℕ) (bdOutS' : List ℕ)
      (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ),
    ⌜args = [I.stL.descP, I.stL.hdrP, I.stL.hTorsoEP, I.h0L.descP,
      cBufP, I.C.length, bdOutP, I.bd.length, h0ToSP, cBufSP,
      vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
      v = I.H0C.edgeNext ∧
      BigSplitStepPost w I S' H0' cBufS' vOutS' bdOutS' gBdOut' touched' mapOut'⌝ *
    sbdAssn I.stL S' * hgAssn I.h0L H0' *
    Assn.list cBufP I.C * Assn.list bdOutP I.bd *
    Assn.list h0ToSP (I.h0ToSC.set I.H0C.edgeNext (S'.hTorsoE.getD (2 * I.SC.teNext) 0)) *
    Assn.list cBufSP cBufS' *
    tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
      vOutS' bdOutS' gBdOut' touched' mapOut' b0' b1' c0' c1' d0' d1'

set_option maxHeartbeats 800000 in
theorem tubrBigSplitStep_meets {w : ℕ} {p : Program}
    {f mapArrP splitP delEdgesP addEdgeP addVertsP : ℕ}
    (hp : p.procs[f]? = some (tubrBigSplitStep mapArrP splitP delEdgesP addEdgeP addVertsP))
    (hMap : Meets w p mapArrP ((tubrMapArrSpec w).withCost fun x _ => 45 * x.1.length + 30))
    (hSp : Meets w p splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200))
    (hDel : Meets w p delEdgesP ((tubrDelEdgesSpec w).withCost fun I _ =>
      220 * edgeSetWork I.S.toHGraph I.C + 40))
    (hAE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hAV : Meets w p addVertsP ((tubrAddVertsSpec w).withCost fun I _ => 240 * I.vs.length + 40)) :
    Meets w p f ((tubrBigSplitStepSpec w).withCost fun I _ => tubrBigSplitStepCost I) := by
  sep_enter I with hOk hcBufP hbdOutP hh0ToSP hcBufSP hvOutSP hbdOutSP hgbdP htcP hmoP hohP ho2P hom2P
  wr_set CS := I.C.map fun e => I.h0ToSC.getD e 0
  have hCS_len : CS.length = I.C.length := List.length_map _
  have h1W : 1 < 2 ^ w := by have := hOk.hcLen_W; wr_omega
  have h2W : 2 < 2 ^ w := by have := hOk.hSP_teW; wr_omega
  -- Step 1: `mapArrP(cBufP, cLen, h0ToSP, cBufSP)`
  have hC_le_cBS := hOk.hC_le_cBS
  have hC_lt_h0ToS := hOk.hC_lt_h0ToS
  have hcLen_W := hOk.hcLen_W
  sep_step from (I.C, I.h0ToSC, I.cBufSC)
  have hcBS'_len : dst'.length = I.cBufSC.length := by assumption
  have hcBS'_pref : dst'.take I.C.length = CS := by assumption
  have hcBS'_sp : Assn.list cBufSP dst' =
      Assn.list cBufSP CS * Assn.list (cBufSP + I.C.length) (dst'.drop I.C.length) := by
    conv_lhs => rw [← List.take_append_drop I.C.length dst', hcBS'_pref]
    rw [Assn.list_append, hCS_len]
  sep_apply hcBS'_sp
  -- Step 2: `teNew := mem[stHdrP + 1]` and `splitP`
  sep_apply (bg_sbd_split_hdr I.stL I.SC)
  sep_apply (sbd_list_five_eq I.stL.hdrP I.SC.nodeNext I.SC.teNext I.SC.adhNext I.SC.vNext I.SC.root)
  have hSHdr : I.stL.hdrP + 5 < 2 ^ w := hOk.hSAd.hdrP
  sep_step; subst hteNew
  sep_apply (sbd_list_five_eq I.stL.hdrP I.SC.nodeNext I.SC.teNext I.SC.adhNext I.SC.vNext I.SC.root).symm
  sep_apply (bg_sbd_split_hdr I.stL I.SC).symm
  sep_apply (bg_splitAssn_unfold vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
    I.vOutSC I.bdOutSC I.gBdOutC I.touchedC I.mapOutC b0 b1 c0 c1 d0 d1)
  have hSP_cP : cBufSP + CS.length < 2 ^ w := by rw [hCS_len]; have := hOk.hC_le_cBS; wr_omega
  have hCS_ge2 : 2 ≤ CS.length := by rw [hCS_len]; exact hOk.hCS_ge2
  have hCS_compl : CS.length + 2 ≤ I.SC.nDeg.getD 0 0 := by rw [hCS_len]; exact hOk.hCS_compl
  have hSP_eCap : I.SC.hg.edgeNext + CS.length + 2 ≤ I.SC.hg.capE := by rw [hCS_len]; exact hOk.hSP_eCap
  have hSP_moL : CS.length ≤ I.mapOutC.length := by rw [hCS_len]; exact hOk.hSP_moL
  have hSP_degW : ∀ lv < I.SC.hg.capV, I.SC.hg.vDeg.getD lv 0 + CS.length + 3 < 2 ^ w := by
    rw [hCS_len]; exact hOk.hSP_degW
  have hSP_dsW : CS.length + 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by
    rw [hCS_len]; exact hOk.hSP_dsW
  have hVA := hOk.hVA; have hSAd := hOk.hSAd; have ht0_lt := hOk.ht0_lt
  have ht0_act := hOk.ht0_act; have ht0_int := hOk.ht0_int
  have hCS_nd : CS.Nodup := hOk.hCS_nd
  have hCS_sub : ∀ e ∈ CS, e ∈ I.SC.torsoEdgeSet 0 := hOk.hCS_sub
  have hSP_nCap := hOk.hSP_nCap; have hSP_teCap := hOk.hSP_teCap
  have hSP_aCap : I.SC.adhNext + (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.capA := hOk.hSP_aCap
  have hSP_vCap : I.SC.vNext + 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.hg.capV := hOk.hSP_vCap
  have hSP_iCap : I.SC.hg.incNext + 3 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.SC.hg.capI := hOk.hSP_iCap
  have hSP_vOL : (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.vOutSC.length := hOk.hSP_vOL
  have hSP_bdOL : (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.bdOutSC.length := hOk.hSP_bdOL
  have hSP_gbdOL : (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.gBdOutC.length := hOk.hSP_gbdOL
  have hSP_tcL : 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum ≤ I.touchedC.length := hOk.hSP_tcL
  have hSP_nW := hOk.hSP_nW; have hSP_teW := hOk.hSP_teW
  have hSP_aW : I.SC.adhNext + (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum < 2 ^ w := hOk.hSP_aW
  have hSP_vW : I.SC.vNext + 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := hOk.hSP_vW
  have hSP_2sW : 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := hOk.hSP_2sW
  have hSP_numW := hOk.hSP_numW
  have hSP_totW : I.SC.hg.totalInc + 3 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum < 2 ^ w := hOk.hSP_totW
  have hSP_szW : I.SC.nSize.getD 0 0 + (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := hOk.hSP_szW
  sep_step from (I.Gc, I.stL, I.SC, 0, CS, I.vOutSC, I.bdOutSC, I.gBdOutC, I.touchedC, I.mapOutC)
  have hSpSt : IsSplitState I.SC S' 0 CS mapOut' := by assumption
  have hVA' : S'.ValidAdh I.Gc := by assumption
  have hS'_capV : S'.hg.capV = I.SC.hg.capV := by assumption
  have hS'_capE : S'.hg.capE = I.SC.hg.capE := by assumption
  have hS'_capI : S'.hg.capI = I.SC.hg.capI := by assumption
  have hS'_nN : S'.nodeNext = I.SC.nodeNext + 1 := by assumption
  have hS'_teN : S'.teNext = I.SC.teNext + 1 := by assumption
  have hS'_adhN : S'.adhNext ≤ I.SC.adhNext + (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum := by assumption
  have hS'_vN : S'.vNext ≤ I.SC.vNext + 2 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum := by assumption
  have hS'_eN : S'.hg.edgeNext = I.SC.hg.edgeNext + CS.length + 2 := by assumption
  have hS'_iN : S'.hg.incNext ≤ I.SC.hg.incNext + 3 * (CS.map fun e => (I.SC.hg.toHGraph.inc e).card).sum := by assumption
  have hS'_num : S'.hg.numEdges = I.SC.hg.numEdges + 2 := by assumption
  have hS'_tot : S'.hg.totalInc = I.SC.hg.totalInc + 2 * I.SC.hg.toHGraph.lam CS.toFinset := by assumption
  have hS'_deg : ∀ lv < I.SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.SC.hg.vDeg.getD lv 0 + CS.length + 2 := by assumption
  have hS'_vOL : vOut'.length = I.vOutSC.length := by assumption
  have hS'_bdOL : bdOut'.length = I.bdOutSC.length := by assumption
  have hS'_gbdOL : gBdOut'.length = I.gBdOutC.length := by assumption
  have hS'_tcL : touched'.length = I.touchedC.length := by assumption
  have hS'_moL : mapOut'.length = I.mapOutC.length := by assumption
  have hS'_Ad : I.stL.AddrsOk S' w := by assumption
  sep_apply (bg_splitAssn_unfold vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
    vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1').symm
  sep_apply hcBS'_sp.symm
  clear hcBS'_sp
  -- Step 3: `heIdx := 2 * teNew; eNewS := mem[hTorsoEP + heIdx]`
  have h2te_lt : 2 * I.SC.teNext < S'.hTorsoE.length := by
    rw [hVA'.valid.len_hTorsoE, hSpSt.capTE_eq]; have := hOk.hSP_teCap; wr_omega
  have hhTE_P : I.stL.hTorsoEP + S'.hTorsoE.length < 2 ^ w := by
    rw [hVA'.valid.len_hTorsoE]; exact hS'_Ad.hTorsoEP
  have heNewS_g : S'.hTorsoE[2 * I.SC.teNext]'h2te_lt = S'.hTorsoE.getD (2 * I.SC.teNext) 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_step
  have hheIdx_eq : heIdx = 2 * I.SC.teNext := by assumption
  subst hheIdx_eq
  sep_apply (bg_sbd_split_hTorsoE I.stL S')
  sep_step; rw [heNewS_g] at heNewS; subst heNewS
  sep_apply (bg_sbd_split_hTorsoE I.stL S').symm
  -- Step 4: `delEdgesP`, `addEdgeP`, `addVertsP`, `mem[h0ToSP + eNewH] := eNewS`, `return eNewH`!
  let delIn : DelEdgesIn := ⟨I.h0L, I.H0C, I.C⟩
  have hDelOk : delIn.Ok w :=
    ⟨hOk.hH0V, hOk.hC_nd, hOk.hC_sub, hOk.hh0DescP, hOk.hh0HdrP,
     hOk.hh0VDegP, hOk.hh0VIHP, hOk.hh0EAP, hOk.hh0ESP, hOk.hh0EIHP,
     hOk.hh0IncVP, hOk.hh0ViPP, hOk.hh0ViNP, hOk.hh0EiNP, hOk.hcLen_W⟩
  sep_step from delIn
  have hDelP : DelEdgesPost delIn S'_1 := by assumption
  have hH01V := hDelP.hV
  have hH01Caps := hDelP.caps
  have hH01_eN : S'_1.edgeNext = I.H0C.edgeNext := hDelP.edgeNext
  have hH01_eCap : S'_1.edgeNext < S'_1.capE := by rw [hH01_eN, hH01Caps.2.1]; exact hOk.hH0_eCap
  have hH01_numW : S'_1.numEdges + 1 < 2 ^ w := by
    have := hDelP.numEdges_le; dsimp only [delIn] at this; have := hOk.hH0_numW; wr_omega
  have hh0D_1 := hOk.hh0DescP; have hh0H_1 := hOk.hh0HdrP
  have hh0EA_1 : I.h0L.eActiveP + S'_1.capE < 2 ^ w := by rw [hH01Caps.2.1]; exact hOk.hh0EAP
  have hh0ES_1 : I.h0L.eSizeP + S'_1.capE < 2 ^ w := by rw [hH01Caps.2.1]; exact hOk.hh0ESP
  have hh0EIH_1 : I.h0L.eIncHeadP + S'_1.capE < 2 ^ w := by rw [hH01Caps.2.1]; exact hOk.hh0EIHP
  sep_step from (I.h0L, S'_1)
  have hH02V : S'_1.addEdge.Valid := by assumption
  have hH02_edges : S'_1.addEdge.toHGraph.edges = insert S'_1.edgeNext S'_1.toHGraph.edges := by assumption
  have hH02_inc_new : S'_1.addEdge.toHGraph.inc S'_1.edgeNext = ∅ := by assumption
  have hH02_inc_old : ∀ e' ≠ S'_1.edgeNext, S'_1.addEdge.toHGraph.inc e' = S'_1.toHGraph.inc e' := by assumption
  rw [hH01_eN] at hH02_edges hH02_inc_new hH02_inc_old
  let avIn : AddVertsIn := ⟨I.h0L, S'_1.addEdge, I.H0C.edgeNext, I.bd⟩
  have hAvOk : avIn.Ok w :=
    ⟨hH02V, by rw [hH02_edges]; exact Finset.mem_insert_self _ _, hH02_inc_new, hOk.hbd_nd,
     fun v hv => by dsimp only [avIn, HGState.addEdge]; rw [hH01Caps.1]; exact hOk.hbd_vlt v hv,
     by dsimp only [avIn, HGState.addEdge]; rw [hDelP.incNext, hH01Caps.2.2]; exact hOk.hH0_iCap,
     hOk.hh0DescP, hOk.hh0HdrP,
     by rw [show S'_1.addEdge.capV = I.H0C.capV from hH01Caps.1]; exact hOk.hh0VDegP,
     by rw [show S'_1.addEdge.capV = I.H0C.capV from hH01Caps.1]; exact hOk.hh0VIHP,
     by rw [show S'_1.addEdge.capE = I.H0C.capE from hH01Caps.2.1]; exact hOk.hh0ESP,
     by rw [show S'_1.addEdge.capE = I.H0C.capE from hH01Caps.2.1]; exact hOk.hh0EIHP,
     by rw [show S'_1.addEdge.capI = I.H0C.capI from hH01Caps.2.2]; exact hOk.hh0IncVP,
     by rw [show S'_1.addEdge.capI = I.H0C.capI from hH01Caps.2.2]; exact hOk.hh0IncEP,
     by rw [show S'_1.addEdge.capI = I.H0C.capI from hH01Caps.2.2]; exact hOk.hh0ViPP,
     by rw [show S'_1.addEdge.capI = I.H0C.capI from hH01Caps.2.2]; exact hOk.hh0ViNP,
     by rw [show S'_1.addEdge.capI = I.H0C.capI from hH01Caps.2.2]; exact hOk.hh0EiNP,
     by dsimp only [avIn, HGState.addEdge]; have := hDelP.totalInc_le; dsimp only [delIn] at this; have := hOk.hH0_totW; wr_omega,
     fun v hv => by
       dsimp only [avIn, HGState.addEdge] at hv ⊢
       have h1 := hDelP.vDeg_le v (hH01Caps.1 ▸ hv)
       dsimp only [delIn] at h1
       have h2 := hOk.hH0_degW v (hH01Caps.1 ▸ hv)
       wr_omega,
     hOk.hbd_lenW⟩
  sep_step from avIn
  have hAvP : AddVertsPost avIn S'_2 := by assumption
  have hPost : BigSplitStepPost w I S' S'_2 dst' vOut' bdOut' gBdOut' touched' mapOut' :=
    ⟨hSpSt, hVA', hS'_capV, hS'_capE, hS'_capI, hS'_nN, hS'_teN, hS'_adhN, hS'_vN,
     by rw [hS'_eN, hCS_len], hS'_iN, hS'_num, hS'_tot,
     fun lv hlv => by rw [← hCS_len]; exact hS'_deg lv hlv, hS'_Ad,
     ⟨S'_1, hDelP, hH01Caps.1, hH01Caps.2.1, hH01Caps.2.2, hH01_eN, hH02_edges, hH02_inc_old, hAvP⟩,
     hcBS'_len, hS'_vOL, hS'_bdOL, hS'_gbdOL, hS'_tcL, hS'_moL⟩
  have hS1_lt_h0ToS : S'_1.edgeNext < I.h0ToSC.length := by rw [hH01_eN]; exact hOk.hH0_eN_lt_h0ToS
  rw [hH01_eN]
  sep_run
  unfold tubrBigSplitStepCost
  dsimp only [delIn, avIn, CS]
  wr_omega

/-! ## Main theorem: `tubrBig_meets` (Korhonen, Lemma 13.11) -/

set_option maxHeartbeats 1800000 in
/-- **Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)**: `tubrBig` satisfies
`tubrBigSpec` in deterministic time `tubrBigCost d k r totalInc = k^{O(k(k + r))} · (‖Gc‖ + 1)`. -/
theorem tubrBig_meets {w : ℕ} {p : Program}
    {f initH0P bigFindP splitStepP : ℕ}
    (hp : p.procs[f]? = some (tubrBig initH0P bigFindP splitStepP))
    (hInit : Meets w p initH0P ((tubrInitH0Spec w).withCost fun I _ => 320 * (I.srcS.totalInc + I.d) + 120))
    (hFind : Meets w p bigFindP ((tubrBigFindSpec w).withCost fun I _ => tubrBigFindCost (chipH I.k) I.k I.r))
    (hStep : Meets w p splitStepP ((tubrBigSplitStepSpec w).withCost fun I _ => tubrBigSplitStepCost I)) :
    Meets w p f ((tubrBigSpec w).withCost fun I _ =>
      tubrBigCost I.d I.k I.r I.St0.hg.totalInc) := by
  sep_enter I with hOk hiP hxP hvOutP hbdOutP hhdrP hcntP hmP hqP houtP hcBufP hresP
    hh0ToSP hqArrP hcBufSP hvOutSP hbdOutSP hgbdP htcP hmoP hohP ho2P hom2P
  have h1W : 1 < 2 ^ w := by have := hOk.hw3; wr_omega
  have h2W : 2 < 2 ^ w := by have := hOk.hw3; wr_omega
  have h6W : 6 * chipH I.k < 2 ^ w := by have := hOk.hwh6; wr_omega
  have h6_lt_W : 6 < 2 ^ w := by
    have hh1 : 1 ≤ chipH I.k := by
      unfold chipH chipU; rw [ite_eq_right (by have := hOk.hk; wr_omega)]
      have := Nat.one_le_pow (2 * I.k) I.k hOk.hk; wr_omega
    have := hOk.hwh6; wr_omega
  sep_step -- h6 := 6 * h
  subst hh6
  sep_step -- if h6 < nV
  · -- Main branch: `6 * chipH k < nV`
    have hVbig0 : 6 * chipH I.k < I.nV := hcond
    -- Read `stHdrP, hgDescP, hTorsoEP` from `stDescP`, and `h0EActP` from `h0DescP`.
    have hscr0 :
        tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
          I.h0CapE (chipH I.k) I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf
          a0 a1 z r0 r1 r2 *
        Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.qArr * Assn.list cBufSP I.cBufS *
        tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
          I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1 =
        bgFrame (tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
          I.h0CapE (chipH I.k) I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf
          a0 a1 z r0 r1 r2 *
          Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.qArr * Assn.list cBufSP I.cBufS *
          tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
            I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1) := (bgFrame_eq _).symm
    sep_apply hscr0
    sep_apply (bg_sbd_split_desc I.stL I.St0)
    sep_apply (tubr_sbd_desc_eq I.stL)
    have hStD : I.stL.descP + 23 < 2 ^ w := hOk.hAd.descP
    sep_step; subst hstHdrP
    sep_step; subst hhgDescP
    sep_step; subst hhTorsoEP
    sep_apply (tubr_sbd_desc_eq I.stL).symm
    sep_apply (bg_sbd_split_desc I.stL I.St0).symm
    sep_apply (bg_hg_split_desc I.h0L (emptyHGState I.h0CapV I.h0CapE I.h0CapI))
    sep_apply (tubr_hg_desc_eq I.h0L)
    have hh0D : I.h0L.descP + 13 < 2 ^ w := hOk.hh0DescP
    sep_step; subst hh0EActP
    sep_apply (tubr_hg_desc_eq I.h0L).symm
    sep_apply (bg_hg_split_desc I.h0L (emptyHGState I.h0CapV I.h0CapE I.h0CapI)).symm
    sep_apply hscr0.symm
    clear hscr0
    -- Call `initH0P(hgDescP, h0DescP, d, vOutP, h0ToSP, qArrP)`!
    have hhgV := hOk.hTriv.structV.hg_valid
    have hhg_edges : I.St0.hg.toHGraph.edges = Finset.range I.d := by
      simpa [hOk.hlen_ei] using hOk.hTriv.hg_edges
    have hhg_vlt : ∀ e < I.d, ∀ v ∈ I.St0.hg.toHGraph.inc e, v < I.nV := fun e he v hv => by
      rw [hOk.hTriv.hg_inc e (by rw [hOk.hlen_ei]; exact he)] at hv
      have heG : I.edgeIds.getD e 0 ∈ I.Gc.edges := by
        rw [← hOk.hTriv.edgeIds_eq, List.mem_toFinset,
          List.getD_eq_getElem I.edgeIds 0 (by rw [hOk.hlen_ei]; exact he)]
        exact List.getElem_mem _
      exact hOk.hTriv.G_verts_lt v (HGraph.mem_verts.mpr ⟨_, heG, hv⟩)
    have hhg_rk : ∀ e < I.d, (I.St0.hg.toHGraph.inc e).card ≤ I.r := fun e he => by
      rw [hOk.hTriv.hg_inc e (by rw [hOk.hlen_ei]; exact he)]
      have heG : I.edgeIds.getD e 0 ∈ I.Gc.edges := by
        rw [← hOk.hTriv.edgeIds_eq, List.mem_toFinset,
          List.getD_eq_getElem I.edgeIds 0 (by rw [hOk.hlen_ei]; exact he)]
        exact List.getElem_mem _
      exact (Finset.le_sup (f := fun x => (I.Gc.inc x).card) heG).trans hOk.hrk
    sep_apply (bg_sbd_split_hg I.stL I.St0)
    sep_apply (bg_findAssn_split_vOut iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
      I.h0CapE (chipH I.k) I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out I.cBuf a0 a1 z r0 r1 r2)
    let initIn : InitH0In :=
      ⟨I.stL.hgL, I.St0.hg, I.h0L, I.h0CapV, I.h0CapE, I.h0CapI, I.d, I.vOut, I.h0ToS, I.qArr⟩
    have hInitOk : initIn.Ok w :=
      ⟨hhgV, hhg_edges, fun e he v hv => lt_of_lt_of_le (hhg_vlt e he v hv) hOk.hh0CapV,
       by dsimp only [initIn]; have := hOk.hh0CapI; wr_omega,
       by dsimp only [initIn]; have := hOk.hh0CapE; wr_omega,
       by dsimp only [initIn]; have := hOk.hh0CapI; wr_omega,
       fun e he => by
         dsimp only [initIn]
         have h1 := hhg_rk e he
         have h2 : I.r ≤ I.r * I.iBuf.length := Nat.le_mul_of_pos_right _ (by have := hOk.hiBuf; wr_omega)
         have := hOk.hvO; wr_omega,
       by dsimp only [initIn]; have := hOk.hh0ToS; wr_omega,
       by dsimp only [initIn]; have := hOk.hqArr; wr_omega,
       hOk.hAd.hgDescP, hOk.hAd.hgEIncHeadP, hOk.hAd.hgIncVP, hOk.hAd.hgEiNextP,
       hOk.hh0DescP, hOk.hh0HdrP, hOk.hh0VDegP, hOk.hh0VIHP, hOk.hh0EAP, hOk.hh0ESP, hOk.hh0EIHP,
       hOk.hh0IncVP, hOk.hh0IncEP, hOk.hh0ViPP, hOk.hh0ViNP, hOk.hh0EiNP,
       by dsimp only [initIn]; have := hOk.hw2d; wr_omega,
       by dsimp only [initIn]; have := hOk.htotW; wr_omega⟩
    sep_step from initIn
    have hInitP : InitH0Post initIn H0 vTmp' h0ToS' Q' := by assumption
    sep_apply (bg_findAssn_split_vOut iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
      I.h0CapE (chipH I.k) I.iBuf I.xBuf vTmp' I.bdOut I.cb I.mb I.qb I.out I.cBuf a0 a1 z r0 r1 r2).symm
    sep_apply (bg_sbd_split_hg I.stL I.St0).symm
    -- Initialize `head := 0; tail := d; curV := nV`.
    sep_step; sep_step; sep_step
    -- Establish initial `BigLoopInv`!
    have htor0_edges : I.St0.torsoEdgeSet 0 = Finset.range I.d := by
      obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hOk.hTriv.root_dll
      have hhe : I.St0.nodeHalfEdges 0 = rootSlots :=
        (slotWalk_eq_of_validSLL
          (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hOk.hTriv.structV.teNext_le))
          (le_refl _)).symm
      ext e
      simp only [SBDState.torsoEdgeSet, hhe, List.mem_toFinset, List.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨h, hh, rfl⟩
        rw [hrootPerm.mem_iff, List.mem_map] at hh
        obtain ⟨j, hj, rfl⟩ := hh
        rw [(hOk.hTriv.half_root j (List.mem_range.mp hj)).2.2.2]
        have := List.mem_range.mp hj; have := hOk.hlen_ei; wr_omega
      · intro he
        have he' : e < I.edgeIds.length := by rw [hOk.hlen_ei]; exact he
        exact ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr he', rfl⟩),
          (hOk.hTriv.half_root e he').2.2.2⟩
    have hIso0 : HGraphIso H0.toHGraph (I.St0.torsoHGraph 0) id (fun e => h0ToS'.getD e 0) := by
      refine ⟨fun _ _ _ _ h => h, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, hInitP.edges, Finset.mem_range] at ha hb
        rwa [hInitP.h0ToS_eq a ha, hInitP.h0ToS_eq b hb] at hab
      · ext x
        simp only [show (I.St0.torsoHGraph 0).edges = Finset.range I.d from htor0_edges,
          hInitP.edges, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x, hx, hInitP.h0ToS_eq x hx⟩
        · rintro ⟨e, he, rfl⟩; rwa [hInitP.h0ToS_eq e he]
      · intro e he
        rw [hInitP.edges, Finset.mem_range] at he
        simp only [Finset.image_id, hInitP.h0ToS_eq e he]
        rw [I.St0.torsoHGraph_inc_of_mem (by rw [htor0_edges, Finset.mem_range]; exact he),
          hInitP.inc_eq e he]
    have hBig0 : BigStepInv I.Gc I.k I.r I.St0 (mkQS I.St0 H0 h0ToS' Q') 0 I.d I.nV := by
      have hcardV : I.Gc.verts.card = I.nV := by rw [hOk.hverts, Finset.card_range]
      rw [← hcardV]
      refine bigStepInv_init hOk.hTriv hOk.hlen_ei hOk.hrk hOk.htunb hOk.hnoChipLt hOk.hnoSmall
        hOk.hnoMultNe (by rw [mkQS_length, hInitP.len_Q]; dsimp only [initIn]; have := hOk.hqArr; wr_omega) ?_
      intro j hj
      have hjM : j ∈ H0.toHGraph.edges := by rw [hInitP.edges, Finset.mem_range]; exact hj
      rw [mkQS_getD _ _ _ _ (by rw [hInitP.len_Q]; dsimp only [initIn]; have := hOk.hqArr; wr_omega),
        hInitP.Q_eq j hj]
      simp only [hjM, ↓reduceIte, hInitP.h0ToS_eq j hj]
    have hInitLoop : BigLoopInv w I I.St0 H0 h0ToS' Q' 0 I.d I.nV
        I.iBuf I.xBuf vTmp' I.bdOut I.cb I.mb I.qb I.out I.cBuf I.cBufS
        I.vOutS I.bdOutS I.gBdOut I.touched I.mapOut := by
      have hH0_tot0 : H0.totalInc = I.St0.hg.totalInc := hInitP.totalInc
      have hH0_iN0 : H0.incNext = 1 + I.St0.hg.totalInc := hInitP.incNext
      have hH0_eN0 : H0.edgeNext = I.d := hInitP.edgeNext
      have hH0_ed0 : H0.toHGraph.edges = Finset.range I.d := hInitP.edges
      refine ⟨hBig0, hInitP.hV, hInitP.caps, hIso0,
        fun e he v hv => by
          rw [hH0_ed0, Finset.mem_range] at he; rw [hInitP.inc_eq e he] at hv
          exact hhg_vlt e he v hv,
        fun j hj => by rw [hInitP.Q_eq j hj, hH0_eN0]; exact hj,
        le_refl I.d, by rw [hH0_ed0, Finset.card_range]; wr_omega,
        hH0_eN0, by wr_omega, by wr_omega,
        hInitP.vDeg_le, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hOk.hAd,
        by wr_omega, by wr_omega, by wr_omega, by wr_omega,
        by rw [hH0_ed0, Finset.card_range]; wr_omega, by wr_omega,
        by wr_omega, by wr_omega, fun lv _ => by rw [hH0_ed0, Finset.card_range]; wr_omega,
        rfl, rfl, hInitP.len_vTmp, rfl, rfl, rfl, rfl, rfl, rfl,
        hInitP.len_h0ToS, hInitP.len_Q, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- Main `while head < tail` loop (balanced `Prod` tree of depth ≤ 6 for instant `mkVal`/`whnf`!)
    sep_while (fun (q :
        (((SBDState × HGState) × (List ℕ × List ℕ)) × ((ℕ × ℕ) × ℕ)) ×
        ((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
         (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × List ℕ))) ×
        ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) =>
      let SC := q.1.1.1.1; let H0C := q.1.1.1.2; let h0ToSC := q.1.1.2.1; let QC := q.1.1.2.2
      let head := q.1.2.1.1; let tail := q.1.2.1.2; let curV := q.1.2.2
      let lA := q.2.1.1; let lB := q.2.1.2
      let sA := q.2.2.1; let oA := q.2.2.2
      (⟨[I.stL.descP, I.h0L.descP, I.d, I.nV, chipH I.k, I.k, I.r,
         iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP,
         h0ToSP, qArrP, cBufSP,
         vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P,
         6 * chipH I.k, I.stL.hdrP, I.stL.hgL.descP, I.stL.hTorsoEP, I.h0L.eActiveP, 0,
         head, tail, curV,
         oA.1.1.1, oA.1.1.2, oA.1.2.1, oA.1.2.2, oA.2.1.1, oA.2.1.2, oA.2.2],
        BigLoopInv w I SC H0C h0ToSC QC head tail curV
          lA.1.1.1 lA.1.1.2 lA.1.2.1 lA.1.2.2 lA.2.1.1 lA.2.1.2 lA.2.2.1 lA.2.2.2
          lB.1.1.1 lB.1.1.2 lB.1.2.1 lB.1.2.2 lB.2.1.1 lB.2.1.2 lB.2.2,
        bigPot I H0C head tail,
        [sbdAssn I.stL SC, hgAssn I.h0L H0C,
         tubrBigFindAssn iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
           I.h0CapE (chipH I.k) lA.1.1.1 lA.1.1.2 lA.1.2.1 lA.1.2.2 lA.2.1.1 lA.2.1.2 lA.2.2.1 lA.2.2.2 lB.1.1.1
           sA.1.1.1.1 sA.1.1.1.2 sA.1.1.2.1 sA.1.1.2.2 sA.1.2.1.1 sA.1.2.1.2,
         Assn.list h0ToSP h0ToSC, Assn.list qArrP QC, Assn.list cBufSP lB.1.1.2,
         tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
           lB.1.2.1 lB.1.2.2 lB.2.1.1 lB.2.1.2 lB.2.2
           sA.1.2.2.1 sA.1.2.2.2 sA.2.1.1 sA.2.1.2 sA.2.2.1 sA.2.2.2]⟩ : SInv))
      (fun q => bigMeasure q.1.1.1.2 q.1.2.1.1 q.1.2.1.2)
      from ((((I.St0, H0), (h0ToS', Q')), ((0, I.d), I.nV)),
        ((((I.iBuf, I.xBuf), (vTmp', I.bdOut)), ((I.cb, I.mb), (I.qb, I.out))),
         (((I.cBuf, I.cBufS), (I.vOutS, I.bdOutS)), ((I.gBdOut, I.touched), I.mapOut))),
        ((((a0, a1), (z, r0)), ((r1, r2), (b0, b1))), ((c0, c1), (d0, d1))),
        (((0, 0), (0, 0)), ((0, 0), 0)))
      with ⟨⟨⟨⟨SC, H0C⟩, ⟨h0ToSC, QC⟩⟩, ⟨⟨head, tail⟩, curV⟩⟩,
        ⟨⟨⟨⟨iBufC, xBufC⟩, ⟨vOutC, bdOutC⟩⟩, ⟨⟨cbC, mbC⟩, ⟨qbC, outC⟩⟩⟩,
         ⟨⟨⟨cBufC, cBufSC⟩, ⟨vOutSC, bdOutSC⟩⟩, ⟨⟨gBdOutC, touchedC⟩, mapOutC⟩⟩⟩,
        ⟨⟨⟨⟨a0C, a1C⟩, ⟨zC, r0C⟩⟩, ⟨⟨r1C, r2C⟩, ⟨b0C, b1C⟩⟩⟩, ⟨⟨c0C, c1C⟩, ⟨d0C, d1C⟩⟩⟩,
        ⟨⟨⟨eHO, actO⟩, ⟨foundO, cLenO⟩⟩, ⟨⟨vDropO, bdLenO⟩, eNewHO⟩⟩⟩
    · -- Loop body (`head < tail`)
      have hhd_lt : head < tail := hcond_1
      have hH0V := hinv.hH0V; have hH0Caps := hinv.hH0Caps
      have hSCaps := hinv.hS_caps; have hSAd := hinv.hS_Ad
      have hlenQ := hinv.len_qArr; have hlenH0ToS := hinv.len_h0ToS
      have hTail_ge := hinv.hTail_ge; have hBal := hinv.hEdge_bal
      -- Because `t0` has degree `≥ 2`, `|E(H0C)| ≥ 2`, so `tail < 2 * d`!
      have hmE_ge2 : 2 ≤ H0C.toHGraph.edges.card := by
        let φC := SBDState.torsoHGraph_iso_toSBD_torso hinv.big.validAdh hinv.big.t0_deg
        have h1 : (SC.torsoHGraph 0).edges.card = H0C.toHGraph.edges.card := by
          rw [hinv.hIso.edges_eq, Finset.card_image_of_injOn hinv.hIso.injE]
        have h2 : (hinv.big.validAdh.valid.toSBD.torso ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩).edges.card =
            (SC.torsoHGraph 0).edges.card := by
          rw [φC.edges_eq, Finset.card_image_of_injOn φC.injE]
        have h3 : (hinv.big.validAdh.valid.toSBD.torso ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩).edges.card =
            SC.activeTree.degree ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩ := by
          change (SC.activeTree.neighborFinset _).card = _
          exact SimpleGraph.card_neighborFinset_eq_degree _ _
        have := hinv.big.t0_deg; wr_omega
      have hTail_lt_2d : tail < 2 * I.d := by wr_omega
      have hTail_le_Q : tail ≤ QC.length := by rw [hlenQ]; have := hOk.hqArr; wr_omega
      have hhd_lt_Q : head < QC.length := by wr_omega
      have hqArrP' : qArrP + QC.length < 2 ^ w := by rw [hlenQ]; exact hqArrP
      sep_step -- if h6 < curV
      · -- `6 * chipH k < curV`: inspect `eH := QC[head]`!
        have hcurV_big : 6 * chipH I.k < curV := hcond_2
        wr_set eH := QC.getD head 0
        have heH_lt_eN : eH < H0C.edgeNext := hinv.hQ_lt head hhd_lt
        have heH_lt_capE : eH < H0C.capE := lt_of_lt_of_le heH_lt_eN hH0V.edgeNext_le
        have heH_lt_eA : eH < H0C.eActive.length := by rw [hH0V.len_eActive]; exact heH_lt_capE
        have heH_g : QC[head]'hhd_lt_Q = eH := (List.getD_eq_getElem _ _ _).symm
        have hact_g : H0C.eActive[eH]'heH_lt_eA = H0C.eActive.getD eH 0 :=
          (List.getD_eq_getElem _ _ _).symm
        have hh0EA' : I.h0L.eActiveP + H0C.eActive.length < 2 ^ w := by
          rw [hH0V.len_eActive, hH0Caps.2.1]; exact hOk.hh0EAP
        sep_step -- eH := mem[qArrP + head]
        sep_apply (bg_hg_split_eAct I.h0L H0C)
        sep_step -- act := mem[h0EActP + eH]
        sep_apply (bg_hg_split_eAct I.h0L H0C).symm
        sep_step -- if act == 0
        · -- `act = 0`: `eH ∉ H0C.toHGraph.edges`, so `mkQS[head] = SC.hg.edgeNext ∉ SC.torsoEdgeSet 0`! Pop `head`!
          have hact0 : H0C.eActive.getD eH 0 = 0 := by
            rw [hact] at hcond_3; rw [← hact_g]; simpa only [heH_g] using hcond_3
          have heH_not : eH ∉ H0C.toHGraph.edges := fun hm => by
            have := (hH0V.mem_edges_iff.mp hm).2; wr_omega
          have hQS_inact : (mkQS SC H0C h0ToSC QC).getD head 0 ∉ SC.torsoEdgeSet 0 := by
            rw [mkQS_getD _ _ _ _ hhd_lt_Q]
            dsimp only [eH] at heH_not
            simp only [heH_not, ↓reduceIte]
            intro hm
            simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hm
            obtain ⟨h, hh, heq⟩ := hm
            have hlt := (hinv.big.validAdh.valid.hg_valid.mem_edges_iff.mp
              (hinv.big.validAdh.valid.arena_edge_of_half ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩
                hinv.big.t0_deg h hh).1).1
            wr_omega
          have hBig' := bigStepInv_pop_inactive hinv.big hhd_lt hQS_inact
          have hhd1W : head + 1 < 2 ^ w := by have := hOk.hw2d; wr_omega
          sep_step -- head := head + 1
          · unfold bigPot bigMeasure
            have hstep_drop : tubrBigStepCost I.k I.r * (2 * H0C.toHGraph.edges.card + (tail - (head + 1))) +
                tubrBigStepCost I.k I.r =
                tubrBigStepCost I.k I.r * (2 * H0C.toHGraph.edges.card + (tail - head)) := by
              rw [← Nat.mul_succ]; congr 1; wr_omega
            have hstep_ge : 100 ≤ tubrBigStepCost I.k I.r := by unfold tubrBigStepCost; wr_omega
            wr_omega
          · unfold bigMeasure; wr_omega
          · exact ⟨hBig', hH0V, hH0Caps, hinv.hIso, hinv.hH0_vlt,
              hinv.hQ_lt, hTail_ge, hBal, hinv.hH0_eN,
              hinv.hH0_iN, hinv.hH0_tot, hinv.hH0_vDeg, hSCaps, hSAd,
              hinv.hS_nN, hinv.hS_teN, hinv.hS_adhN, hinv.hS_vN, hinv.hS_eN, hinv.hS_iN,
              hinv.hS_num, hinv.hS_tot, hinv.hS_vDeg,
              hinv.len_iBuf, hinv.len_xBuf, hinv.len_vOut, hinv.len_bdOut,
              hinv.len_cb, hinv.len_mb, hinv.len_qb, hinv.len_out, hinv.len_cBuf,
              hlenH0ToS, hlenQ, hinv.len_cBufS, hinv.len_vOutS, hinv.len_bdOutS,
              hinv.len_gBdOut, hinv.len_touched, hinv.len_mapOut⟩
        · -- `act ≠ 0`: `eH ∈ H0C.toHGraph.edges`! Call `bigFindP` on `H0C`!
          have hact_ne0 : H0C.eActive.getD eH 0 ≠ 0 := by
            rw [hact] at hcond_3; rw [← hact_g]; simpa only [heH_g] using hcond_3
          have heH_act : H0C.eActive.getD eH 0 = 1 := by
            rcases hH0V.eActive_bin eH with h0 | h1; exact (hact_ne0 h0).elim; exact h1
          have heH_mem : eH ∈ H0C.toHGraph.edges := hH0V.mem_edges_iff.mpr ⟨heH_lt_eN, heH_act⟩
          have hH0_norm : H0C.toHGraph.IsNormal := by
            let φC := SBDState.torsoHGraph_iso_toSBD_torso hinv.big.validAdh hinv.big.t0_deg
            have htn := hinv.big.validAdh.valid.toSBD.torso_isNormal hinv.big.t0_deg
            exact (hinv.hIso.isNormal_iff).mp ((φC.isNormal_iff).mp htn)
          have hH0_rk : H0C.toHGraph.rank ≤ I.r := by
            rw [← hinv.hIso.rank_eq]; exact hinv.big.rank_le
          have hH0_noMultNe : ∀ A : Finset ℕ, H0C.toHGraph.IsMultViolator 3 A →
              ∀ x ∈ A, (H0C.toHGraph.inc x).card = I.k - 1 := fun A hA x hx => by
            have hAim := (hinv.hIso.isMultViolator_iff hA.1).mpr hA
            rw [← hinv.hIso.card_inc_eq (hA.1 hx)]
            exact hinv.big.root_noMultNe _ hAim _ (Finset.mem_image_of_mem _ hx)
          -- Pack everything except `H0C` + `tubrBigFindAssn` for `bigFindP`!
          sep_apply (bg_findAssn_unfold iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
            I.h0CapE (chipH I.k) iBufC xBufC vOutC bdOutC cbC mbC qbC outC cBufC a0C a1C zC r0C r1C r2C)
          have hFindFr : sbdAssn I.stL SC * Assn.list h0ToSP h0ToSC * Assn.list qArrP QC *
              Assn.list cBufSP cBufSC *
              tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
                vOutSC bdOutSC gBdOutC touchedC mapOutC b0C b1C c0C c1C d0C d1C =
              bgFrame (sbdAssn I.stL SC * Assn.list h0ToSP h0ToSC * Assn.list qArrP QC *
                Assn.list cBufSP cBufSC *
                tubrBigSplitAssn vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P
                  vOutSC bdOutSC gBdOutC touchedC mapOutC b0C b1C c0C c1C d0C d1C) := (bgFrame_eq _).symm
          sep_apply hFindFr
          let bfIn : BigFindIn :=
            ⟨I.h0L, H0C, eH, I.k, I.r, iBufC, xBufC, vOutC, bdOutC, cbC, mbC, qbC, outC, cBufC⟩
          have hBfOk : bfIn.Ok w :=
            ⟨hH0V, hH0_norm, heH_mem, hOk.hk, hH0_rk, hH0_noMultNe,
             ⟨hOk.hh0DescP, by rw [hH0Caps.1]; exact hOk.hh0VDegP,
              by rw [hH0Caps.1]; exact hOk.hh0VIHP, by rw [hH0Caps.1]; exact hOk.hh0VMP,
              by rw [hH0Caps.2.1]; exact hOk.hh0EIHP, by rw [hH0Caps.2.2]; exact hOk.hh0IncVP,
              by rw [hH0Caps.2.2]; exact hOk.hh0IncEP, by rw [hH0Caps.2.2]; exact hOk.hh0ViNP,
              by rw [hH0Caps.2.2]; exact hOk.hh0EiNP⟩,
             by rw [hH0Caps.2.1]; exact hOk.hh0EMP, by rw [hH0Caps.2.1]; exact hOk.hh0ESP,
             by rw [hinv.len_iBuf]; exact hOk.hiBuf, by rw [hinv.len_xBuf]; exact hOk.hxBuf,
             by rw [hinv.len_iBuf, hinv.len_vOut]; exact hOk.hvO,
             by rw [hinv.len_iBuf, hinv.len_bdOut]; exact hOk.hbO,
             by rw [hinv.len_cb]; exact hOk.hcb, by rw [hinv.len_mb]; exact hOk.hmb,
             by rw [hinv.len_qb]; exact hOk.hqb, by rw [hinv.len_out]; exact hOk.hout,
             by rw [hinv.len_cBuf]; exact hOk.hcBuf,
             by rw [hinv.len_iBuf]; exact hOk.hwI, hOk.hwk, by dsimp only [bfIn]; have := hOk.hwh6; wr_omega,
             hOk.hwT, hOk.hwrT, by rw [hinv.len_out]; exact hOk.hwO, hOk.hw3⟩
          have hCapE_eq : I.h0CapE = H0C.capE := hH0Caps.2.1.symm
          have hiP' : iP + iBufC.length < 2 ^ w := by rw [hinv.len_iBuf]; exact hiP
          have hxP' : xP + xBufC.length < 2 ^ w := by rw [hinv.len_xBuf]; exact hxP
          have hvOutP' : vOutP + vOutC.length < 2 ^ w := by rw [hinv.len_vOut]; exact hvOutP
          have hbdOutP' : bdOutP + bdOutC.length < 2 ^ w := by rw [hinv.len_bdOut]; exact hbdOutP
          have houtP' : outP + outC.length < 2 ^ w := by rw [hinv.len_out]; exact houtP
          have hcBufP' : cBufP + cBufC.length < 2 ^ w := by rw [hinv.len_cBuf]; exact hcBufP
          rw [hCapE_eq]
          sep_step from bfIn
          have hBfP : BigFindPost bfIn found cLen vDrop bdLen
              iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' := by assumption
          rw [← hCapE_eq]
          sep_apply (bg_findAssn_unfold iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
            I.h0CapE (chipH I.k) iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' a0' a1' z' cLen vDrop bdLen).symm
          sep_apply hFindFr.symm
          clear hFindFr
          have hlen_iB' := hBfP.len_iBuf.trans hinv.len_iBuf
          have hlen_xB' := hBfP.len_xBuf.trans hinv.len_xBuf
          have hlen_vO' := hBfP.len_vOut.trans hinv.len_vOut
          have hlen_bdO' := hBfP.len_bdOut.trans hinv.len_bdOut
          have hlen_cb' := hBfP.len_cb.trans hinv.len_cb
          have hlen_mb' := hBfP.len_mb.trans hinv.len_mb
          have hlen_qb' := hBfP.len_qb.trans hinv.len_qb
          have hlen_out' := hBfP.len_out.trans hinv.len_out
          have hlen_cB' := hBfP.len_cBuf.trans hinv.len_cBuf
          sep_step -- if found == 0
          · -- `found = 0`: no `(chipH k, k)`-bigchip in `H0C` contains `eH`, so none in `SC.torsoHGraph 0` contains `mkQS[head]`!
            have hnoneS : ∀ D : Finset ℕ, (SC.torsoHGraph 0).IsBigChip (chipH I.k) I.k D →
                (mkQS SC H0C h0ToSC QC).getD head 0 ∉ D := by
              intro D hD hm
              rw [mkQS_getD _ _ _ _ hhd_lt_Q] at hm
              dsimp only [eH] at heH_mem
              simp only [heH_mem, ↓reduceIte] at hm
              obtain ⟨B, hBsub, hBim⟩ := hinv.hIso.pull_subset hD.1
              have hBbig : H0C.toHGraph.IsBigChip (chipH I.k) I.k B :=
                (hinv.hIso.isBigChip_iff hBsub).mp (hBim ▸ hD)
              have heH_in_B : eH ∈ B := by
                rw [← hBim, Finset.mem_image] at hm
                obtain ⟨a, haB, heq⟩ := hm
                change QC.getD head 0 ∈ B
                exact (hinv.hIso.injE (hBsub haB) heH_mem heq) ▸ haB
              exact hBfP.if_zero hcond_4 B hBbig heH_in_B
            have hBig' := bigStepInv_pop_noBigChip hinv.big hhd_lt hnoneS
            have hhd1W : head + 1 < 2 ^ w := by have := hOk.hw2d; wr_omega
            sep_step -- head := head + 1
            · unfold bigPot bigMeasure
              have hstep_drop : tubrBigStepCost I.k I.r * (2 * H0C.toHGraph.edges.card + (tail - (head + 1))) +
                  tubrBigStepCost I.k I.r =
                  tubrBigStepCost I.k I.r * (2 * H0C.toHGraph.edges.card + (tail - head)) := by
                rw [← Nat.mul_succ]; congr 1; wr_omega
              have hstep_ge : tubrBigFindCost (chipH I.k) I.k I.r + 120 ≤ tubrBigStepCost I.k I.r := by
                unfold tubrBigStepCost; wr_omega
              dsimp only [bfIn]; wr_omega
            · unfold bigMeasure; dsimp only [bfIn]; wr_omega
            · exact ⟨hBig', hH0V, hH0Caps, hinv.hIso, hinv.hH0_vlt,
                hinv.hQ_lt, hTail_ge, hBal, hinv.hH0_eN,
                hinv.hH0_iN, hinv.hH0_tot, hinv.hH0_vDeg, hSCaps, hSAd,
                hinv.hS_nN, hinv.hS_teN, hinv.hS_adhN, hinv.hS_vN, hinv.hS_eN, hinv.hS_iN,
                hinv.hS_num, hinv.hS_tot, hinv.hS_vDeg,
                hlen_iB', hlen_xB', hlen_vO', hlen_bdO', hlen_cb', hlen_mb', hlen_qb',
                hlen_out', hlen_cB', hlenH0ToS, hlenQ, hinv.len_cBufS, hinv.len_vOutS,
                hinv.len_bdOutS, hinv.len_gBdOut, hinv.len_touched, hinv.len_mapOut⟩
          · -- `found = 1`: split the found chiplet `C := cBuf'.take cLen` from `SC` and `H0C`!
            have hfound1 : found = 1 := by rcases hBfP.ret_or with h0 | h1; exact (hcond_4 h0).elim; exact h1
            obtain ⟨hcLen_le, hC_nd, hC_chip_H0, hvDrop_eq, hbdLen_eq, hbd_nd, hbd_set⟩ := hBfP.if_one hfound1
            wr_set C := cBuf'.take cLen
            have hcLen_le_cB' : cLen ≤ cBuf'.length := by rw [hlen_cB']; exact le_trans hcLen_le hOk.hcBuf
            have hC_len : C.length = cLen := by rw [List.length_take, Nat.min_eq_left hcLen_le_cB']
            -- Properties of `C` in `H0C.toHGraph` via `IsChiplet.step`!
            have hH0_Vbig : 6 * chipH I.k < H0C.toHGraph.verts.card := by
              rw [← hinv.hIso.card_verts_eq, ← hinv.big.curV_eq]; exact hcurV_big
            have hH0_tubr : H0C.toHGraph.IsTangleUnbreakable I.k :=
              (hinv.hIso.isTangleUnbreakable_iff).mp hinv.big.root_tubr
            have hH0_noLt : ∀ p : ℕ, 1 ≤ p → p < I.k → ∀ D : Finset ℕ,
                ¬ H0C.toHGraph.IsChip (chipS p) (chipH p) p D := fun p hp1 hpk =>
              (hinv.hIso.no_chip_iff).mp (hinv.big.root_noChipLt p hp1 hpk)
            have hH0_noSm : ∀ D : Finset ℕ, ¬ H0C.toHGraph.IsSmallChip (chipS I.k) (chipH I.k) I.k D :=
              (hinv.hIso.no_smallChip_iff).mp hinv.big.root_noSmall
            obtain ⟨hC_sub, _, hC_ge2_card, hCc_ge2_card, hC_lam_eq, _, _, _, _, _, _⟩ :=
              hC_chip_H0.step hH0_norm hOk.hk hH0_tubr hH0_Vbig hH0_noLt hH0_noSm hH0_noMultNe
            have hC_ge2 : 2 ≤ cLen := by rw [← hC_len, ← List.toFinset_card_of_nodup hC_nd]; exact hC_ge2_card
            have hbdLen_eq_km1 : bdLen = I.k - 1 := by rw [hbdLen_eq, hC_lam_eq]
            have hbdLen_le_k : bdLen ≤ I.k := by wr_omega
            -- Transfer `C` to `CS := C.map h0ToSC` in `SC.torsoHGraph 0`!
            wr_set CS := C.map fun e => h0ToSC.getD e 0
            have hCS_len : CS.length = cLen := by rw [List.length_map, hC_len]
            have hCS_fs : CS.toFinset = C.toFinset.image (fun e => h0ToSC.getD e 0) := by
              ext x; simp [CS]
            have hCS_nd : CS.Nodup := by
              rw [List.nodup_map_iff_inj_on hC_nd]
              intro a ha b hb hab
              exact hinv.hIso.injE (hC_sub (List.mem_toFinset.mpr ha))
                (hC_sub (List.mem_toFinset.mpr hb)) hab
            have hCS_sub_tor : ∀ e ∈ CS, e ∈ SC.torsoEdgeSet 0 := fun e he => by
              rw [← List.mem_toFinset, hCS_fs, Finset.mem_image] at he
              obtain ⟨x, hxC, rfl⟩ := he
              rw [show SC.torsoEdgeSet 0 = (SC.torsoHGraph 0).edges from rfl, hinv.hIso.edges_eq]
              exact Finset.mem_image_of_mem _ (hC_sub hxC)
            have hCS_chip : (SC.torsoHGraph 0).IsChiplet I.k CS.toFinset := by
              rw [hCS_fs]
              rcases hC_chip_H0 with hbg | ⟨hm1, hrk1, C', hC'3, hCC'⟩
              · exact Or.inl ((hinv.hIso.isBigChip_iff hC_sub).mpr hbg)
              · right
                refine ⟨(hinv.hIso.isMultViolator_iff hC_sub).mpr hm1, fun x hx => ?_,
                  C'.image (fun e => h0ToSC.getD e 0), (hinv.hIso.isMultViolator_iff hC'3.1).mpr hC'3,
                  Finset.image_subset_image hCC'⟩
                obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hx
                rw [hinv.hIso.card_inc_eq (hC_sub haC)]; exact hrk1 a haC
            have hC_sumInc_eq : (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum =
                (C.map fun e => (H0C.toHGraph.inc e).card).sum := by
              rw [← List.sum_toFinset _ hCS_nd, ← List.sum_toFinset _ hC_nd, hCS_fs,
                Finset.sum_image (fun a ha b hb => hinv.hIso.injE (hC_sub ha) (hC_sub hb))]
              refine Finset.sum_congr rfl fun e he => ?_
              have hmemS : h0ToSC.getD e 0 ∈ SC.torsoEdgeSet 0 := by
                rw [show SC.torsoEdgeSet 0 = (SC.torsoHGraph 0).edges from rfl, hinv.hIso.edges_eq]
                exact Finset.mem_image_of_mem _ (hC_sub he)
              rw [← SC.torsoHGraph_inc_of_mem hmemS, hinv.hIso.card_inc_eq (hC_sub he)]
            wr_set sumC := (C.map fun e => (H0C.toHGraph.inc e).card).sum
            have hsumC_le_tot : sumC ≤ H0C.totalInc := by
              dsimp only [sumC]
              rw [← List.sum_toFinset _ hC_nd, hH0V.totalInc_eq]
              exact Finset.sum_le_sum_of_subset hC_sub
            -- Step 1: split `tubrBigFindAssn` (1 atom → 6 atoms) and read `cLen, vDrop, bdLen` from `resP`!
            sep_apply (bg_findAssn_split_work iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
              I.h0CapE (chipH I.k) iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' a0' a1' z' cLen vDrop bdLen)
            sep_step; sep_step; sep_step
            -- Step 2: split `cBuf'` and `bdOut'` prefixes and call `splitStepP`!
            have hcB'_sp : Assn.list cBufP cBuf' =
                Assn.list cBufP C * Assn.list (cBufP + cLen) (cBuf'.drop cLen) := by
              conv_lhs => rw [← List.take_append_drop cLen cBuf']
              rw [Assn.list_append, hC_len]
            have hbd_le_bdO' : bdLen ≤ bdOut'.length := by
              have hbd_card_le : bdLen ≤ I.r * cLen := by
                rw [hbdLen_eq]
                have h1 := Finset.card_le_card (H0C.toHGraph.bd_subset_edgeVerts hC_sub)
                have h2 : (H0C.toHGraph.edgeVerts C.toFinset).card ≤ sumC := by
                  dsimp only [sumC]; rw [← List.sum_toFinset _ hC_nd]; exact Finset.card_biUnion_le
                have h3 : sumC ≤ cLen * I.r := by
                  dsimp only [sumC]
                  rw [← List.sum_toFinset _ hC_nd, ← hC_len, ← List.toFinset_card_of_nodup hC_nd]
                  calc ∑ e ∈ C.toFinset, (H0C.toHGraph.inc e).card
                      ≤ ∑ _e ∈ C.toFinset, I.r := Finset.sum_le_sum fun e he => card_inc_le_of_rank hH0_rk (hC_sub he)
                    _ = C.toFinset.card * I.r := by simp
                rw [Nat.mul_comm]; exact h1.trans (h2.trans h3)
              have hc_le_iB : cLen ≤ I.iBuf.length := by
                have h1 : tubrEnumT (chipH I.k) I.r ≤ I.iBuf.length := by have := hOk.hiBuf; wr_omega
                have h2 : 2 ≤ I.iBuf.length := by
                  have := hOk.hiBuf
                  have hTpos : 1 ≤ tubrEnumT (chipH I.k) I.r := by
                    unfold tubrEnumT; have := Nat.one_le_pow I.r (chipH I.k + 1) (by wr_omega); wr_omega
                  wr_omega
                exact le_trans hcLen_le (max_le h2 h1)
              rw [hlen_bdO']
              exact hbd_card_le.trans ((Nat.mul_le_mul_left I.r hc_le_iB).trans hOk.hbO)
            have hbd_tk_len : (bdOut'.take bdLen).length = bdLen := by
              rw [List.length_take, Nat.min_eq_left hbd_le_bdO']
            have hbd_sp : Assn.list bdOutP bdOut' =
                Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) := by
              conv_lhs => rw [← List.take_append_drop bdLen bdOut']
              rw [Assn.list_append, hbd_tk_len]
            sep_apply hcB'_sp
            sep_apply hbd_sp
            have hC_lt_h0ToS : ∀ x ∈ C, x < h0ToSC.length := fun x hx => by
              have h1 := (hH0V.mem_edges_iff.mp (hC_sub (List.mem_toFinset.mpr hx))).1
              rw [hinv.hH0_eN] at h1; rw [hlenH0ToS]; have := hOk.hh0ToS; wr_omega
            have hSC_deg0 : SC.nDeg.getD 0 0 = H0C.toHGraph.edges.card := by
              let hV := hinv.big.validAdh.valid
              let t0 : SC.ActiveNode := ⟨0, hinv.big.t0_act.1, hinv.big.t0_act.2.1⟩
              have hdll := hV.node_dll 0 hinv.big.t0_act.1 hinv.big.t0_act.2.1
              have h1 : SC.nDeg.getD 0 0 = (SC.torsoHGraph 0).edges.card := by
                rw [← hdll.2.1]
                have hinj : Set.InjOn (fun h => SC.hTorsoE.getD h 0) ((SC.nodeHalfEdges 0).toFinset : Set ℕ) := by
                  intro h₁ h1 h₂ h2 heq
                  dsimp only at heq
                  have ha1 := (hV.arena_edge_of_half t0 hinv.big.t0_deg h₁ (List.mem_toFinset.mp h1)).2.1
                  have ha2 := (hV.arena_edge_of_half t0 hinv.big.t0_deg h₂ (List.mem_toFinset.mp h2)).2.1
                  rw [← ha1, heq, ha2]
                have hmap_fs : ((SC.nodeHalfEdges 0).map fun h => SC.hTorsoE.getD h 0).toFinset =
                    (SC.nodeHalfEdges 0).toFinset.image (fun h => SC.hTorsoE.getD h 0) := by
                  ext x; simp
                change (SC.nodeHalfEdges 0).length = ((SC.nodeHalfEdges 0).map fun h => SC.hTorsoE.getD h 0).toFinset.card
                rw [hmap_fs, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hdll.1.nodup]
              rw [h1, hinv.hIso.edges_eq, Finset.card_image_of_injOn hinv.hIso.injE]
            have hCS_compl : C.length + 2 ≤ SC.nDeg.getD 0 0 := by
              rw [hSC_deg0, ← List.toFinset_card_of_nodup hC_nd]
              have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
              have : (H0C.toHGraph.compl C.toFinset).card = (H0C.toHGraph.edges \ C.toFinset).card := rfl
              wr_omega
            have hSC_nSize0 := big_nSize_root_eq hinv.big.validAdh hH0V hinv.big.t0_act hinv.big.t0_deg hinv.hIso
            have hk_le_dk : (tail - I.d) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
            have hk_step_dk : (tail + 1 - I.d) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
            have hk_add : (tail - I.d) * I.k + I.k = (tail + 1 - I.d) * I.k := by
              rw [show tail + 1 - I.d = (tail - I.d) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
            have hcl_le_H0 : cLen ≤ H0C.toHGraph.edges.card := by
              rw [← hC_len, ← List.toFinset_card_of_nodup hC_nd]; exact Finset.card_le_card hC_sub
            have htail_lt_h0ToS : tail < h0ToSC.length := by rw [hlenH0ToS]; have := hOk.hh0ToS; wr_omega
            have htail_lt_Q : tail < QC.length := by rw [hlenQ]; have := hOk.hqArr; wr_omega
            have hH0_numW : H0C.numEdges + 1 < 2 ^ w := by
              have h1 : H0C.numEdges = H0C.toHGraph.edges.card := hH0V.numEdges_eq
              have h2 : H0C.toHGraph.edges.card ≤ I.d := by clear * - hBal hTail_ge; wr_omega
              have h3 : 2 * I.d + 2 < 2 ^ w := hOk.hw2d
              clear * - h1 h2 h3; wr_omega
            have hbd_vlt : ∀ v ∈ bdOut'.take bdLen, v < I.nV := fun v hv => by
              have hv_bd : v ∈ H0C.toHGraph.bd C.toFinset := hbd_set ▸ List.mem_toFinset.mpr hv
              have hv_ev := H0C.toHGraph.bd_subset_edgeVerts hC_sub hv_bd
              obtain ⟨e, heC, hve⟩ := HGraph.mem_edgeVerts.mp hv_ev
              exact hinv.hH0_vlt e (hC_sub heC) v hve
            let stepIn : BigSplitStepIn :=
              ⟨I.Gc, I.stL, SC, I.h0L, H0C, C, bdOut'.take bdLen, h0ToSC, cBufSC,
               vOutSC, bdOutSC, gBdOutC, touchedC, mapOutC⟩
            have hStepOk : stepIn.Ok w := by
              dsimp only [stepIn]
              refine ⟨by rw [hC_len, hinv.len_cBufS]; exact le_trans hcLen_le hOk.hcBufS,
                hC_lt_h0ToS, by rw [hC_len]; dsimp only [bfIn] at hcLen_le; have := hOk.hwT; wr_omega,
                hinv.big.validAdh, hSAd, hinv.big.t0_act.1, hinv.big.t0_act.2.1, hinv.big.t0_act.2.2,
                hCS_nd, hCS_sub_tor, by rw [hC_len]; exact hC_ge2, hCS_compl,
                by rw [hinv.hS_nN, hSCaps.1]; have := hOk.hcapN; wr_omega,
                by rw [hinv.hS_teN, hSCaps.2.1]; have := hOk.hcapTE; wr_omega,
                by change SC.adhNext + (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ SC.capA
                   rw [hC_sumInc_eq, hSCaps.2.2.1]; have := hinv.hS_adhN; have := hOk.hcapA; wr_omega,
                by change SC.vNext + 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ SC.hg.capV
                   rw [hC_sumInc_eq, hSCaps.2.2.2.2.1]; have := hinv.hS_vN; have := hOk.hcapV; wr_omega,
                by dsimp only [stepIn]; rw [hC_len, hSCaps.2.2.2.2.2.1]; have := hinv.hS_eN; have := hOk.hcapE; wr_omega,
                by change SC.hg.incNext + 3 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ SC.hg.capI
                   rw [hC_sumInc_eq, hSCaps.2.2.2.2.2.2]; have := hinv.hS_iN; have := hOk.hcapI; wr_omega,
                by change (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ vOutSC.length
                   rw [hC_sumInc_eq, hinv.len_vOutS]; have := hinv.hH0_tot; have := hOk.hvOS; wr_omega,
                by change (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ bdOutSC.length
                   rw [hC_sumInc_eq, hinv.len_bdOutS]; have := hinv.hH0_tot; have := hOk.hbOS; wr_omega,
                by change (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ gBdOutC.length
                   rw [hC_sumInc_eq, hinv.len_gBdOut]; have := hinv.hH0_tot; have := hOk.hgbd; wr_omega,
                by change 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum ≤ touchedC.length
                   rw [hC_sumInc_eq, hinv.len_touched]; have := hinv.hH0_tot; have := hOk.htc; wr_omega,
                by rw [hC_len, hinv.len_mapOut]; exact le_trans hcLen_le hOk.hmo,
                by rw [hinv.hS_nN]; have := hOk.hnW; wr_omega,
                by rw [hinv.hS_teN]; have := hOk.h2teW; wr_omega,
                by change SC.adhNext + (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum < 2 ^ w
                   rw [hC_sumInc_eq]; have := hinv.hS_adhN; have := hOk.haW; wr_omega,
                by change SC.vNext + 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
                   rw [hC_sumInc_eq]; have := hinv.hS_vN; have := hOk.hvW; wr_omega,
                by change 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
                   rw [hC_sumInc_eq]; have := hinv.hH0_tot; have := hOk.h2sW; wr_omega,
                by rw [hinv.hS_num]; have := hOk.hnumW; wr_omega,
                by change SC.hg.totalInc + 3 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum < 2 ^ w
                   rw [hC_sumInc_eq]; have := hinv.hS_tot; have := hinv.hH0_tot; have := hOk.htotW
                   have h2k_le : 2 * (tail - I.d) * I.k ≤ 2 * I.d * I.k := by
                     rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hk_le_dk
                   wr_omega,
                fun lv hlv => by
                  dsimp only [stepIn] at hlv ⊢
                  have h1 := hinv.hS_vDeg lv (hSCaps.2.2.2.2.1 ▸ hlv)
                  have h2 := hOk.hdegW lv (hSCaps.2.2.2.2.1 ▸ hlv)
                  rw [hC_len]; wr_omega,
                by change SC.nSize.getD 0 0 + (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
                   rw [hC_sumInc_eq, hSC_nSize0]; have := hinv.hH0_tot; have := hOk.hszW; wr_omega,
                by change C.length + 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
                   rw [hC_sumInc_eq, hC_len]; dsimp only [bfIn] at hcLen_le; have := hinv.hH0_tot; have := hOk.hdsW; wr_omega,
                hH0V, hC_nd, fun e he => hC_sub (List.mem_toFinset.mpr he),
                by dsimp only [stepIn]; rw [hinv.hH0_eN, hH0Caps.2.1]; have := hOk.hh0CapE; wr_omega,
                by dsimp only [stepIn]; rw [hinv.hH0_eN]; exact htail_lt_h0ToS, hH0_numW, hbd_nd,
                fun v hv => by dsimp only [stepIn] at hv ⊢; rw [hH0Caps.1]; exact lt_of_lt_of_le (hbd_vlt v hv) hOk.hh0CapV,
                by dsimp only [stepIn]; rw [hbd_tk_len, hH0Caps.2.2]; have := hinv.hH0_iN; have := hOk.hh0CapI; wr_omega,
                by dsimp only [stepIn]; rw [hbd_tk_len]; have := hinv.hH0_tot; have := hOk.htotW; wr_omega,
                fun v hv => by dsimp only [stepIn] at hv ⊢; have := hinv.hH0_vDeg v (hH0Caps.1 ▸ hv); have := hOk.hw2d; wr_omega,
                by rw [hbd_tk_len]; have := hOk.hwk; wr_omega,
                hOk.hh0DescP, hOk.hh0HdrP,
                by rw [hH0Caps.1]; exact hOk.hh0VDegP, by rw [hH0Caps.1]; exact hOk.hh0VIHP,
                by rw [hH0Caps.2.1]; exact hOk.hh0EAP, by rw [hH0Caps.2.1]; exact hOk.hh0ESP,
                by rw [hH0Caps.2.1]; exact hOk.hh0EIHP, by rw [hH0Caps.2.2]; exact hOk.hh0IncVP,
                by rw [hH0Caps.2.2]; exact hOk.hh0IncEP, by rw [hH0Caps.2.2]; exact hOk.hh0ViPP,
                by rw [hH0Caps.2.2]; exact hOk.hh0ViNP, by rw [hH0Caps.2.2]; exact hOk.hh0EiNP⟩
            have hcBP_tk : cBufP + C.length < 2 ^ w := by rw [hC_len]; wr_omega
            have hbd_tk_P : bdOutP + (bdOut'.take bdLen).length < 2 ^ w := by rw [hbd_tk_len]; wr_omega
            have hh0ToSP' : h0ToSP + h0ToSC.length < 2 ^ w := by rw [hlenH0ToS]; exact hh0ToSP
            have hcBufSP' : cBufSP + cBufSC.length < 2 ^ w := by rw [hinv.len_cBufS]; exact hcBufSP
            have hvOSP' : vOutSP + vOutSC.length < 2 ^ w := by rw [hinv.len_vOutS]; exact hvOutSP
            have hbdOSP' : bdOutSP + bdOutSC.length < 2 ^ w := by rw [hinv.len_bdOutS]; exact hbdOutSP
            have hgbdP' : gBdOutP + gBdOutC.length < 2 ^ w := by rw [hinv.len_gBdOut]; exact hgbdP
            have htcP' : tcP + touchedC.length < 2 ^ w := by rw [hinv.len_touched]; exact htcP
            have hmoP' : moP + mapOutC.length < 2 ^ w := by rw [hinv.len_mapOut]; exact hmoP
            have hcLen_eq_tk : cLen = C.length := hC_len.symm
            have hbd_len_eq_tk : bdLen = (bdOut'.take bdLen).length := hbd_tk_len.symm
            sep_step from stepIn
            have heNewH_eq : eNewH = H0C.edgeNext := by assumption
            have hStepP : BigSplitStepPost w stepIn S' H0' cBufS' vOutS' bdOutS' gBdOut' touched' mapOut' := by assumption
            rw [heNewH_eq, hinv.hH0_eN]
            sep_apply hbd_sp.symm
            sep_apply hcB'_sp.symm
            sep_apply (bg_findAssn_split_work iP xP vOutP bdOutP hdrP cP cntP mP qP emP outP posP cBufP resP
              I.h0CapE (chipH I.k) iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' a0' a1' z' cLen vDrop bdLen).symm
            clear hbd_sp hcB'_sp
            -- Step 3: write `Q[tail] := tail`, `tail := tail + 1`, `curV := curV - vDrop`!
            have htail1W : tail + 1 < 2 ^ w := by have := hOk.hw2d; wr_omega
            sep_step; sep_step
            obtain ⟨H01, hDelP, hH01cV, hH01cE, hH01cI, hH01eN, hH02e, hH02i, hAvP⟩ := hStepP.hH0_mid
            have hH01Caps : H01.capV = I.h0CapV ∧ H01.capE = I.h0CapE ∧ H01.capI = I.h0CapI :=
              ⟨hH01cV.trans hH0Caps.1, hH01cE.trans hH0Caps.2.1, hH01cI.trans hH0Caps.2.2⟩
            have hH01_eN : H01.edgeNext = tail := hH01eN.trans hinv.hH0_eN
            rw [hinv.hH0_eN] at hH02e hH02i hAvP
            -- Establish ALL fields of `BigLoopInv` via `bigLoopInv_split_step`!
            obtain ⟨hH0'_card, hH0'_tot_eq, hLoop'⟩ :=
              bigLoopInv_split_step hOk hinv hcurV_big hTail_lt_2d htail_lt_h0ToS htail_lt_Q
                hC_len hC_nd hC_sub hC_ge2 hvDrop_eq hbdLen_eq hbdLen_le_k hC_lam_eq
                hbd_tk_len hbd_set hCS_len hCS_fs hCS_nd hCS_sub_tor hCS_chip hC_sumInc_eq
                hStepP.hSpSt hStepP.hVA' hStepP.hS'_capV hStepP.hS'_capE hStepP.hS'_capI
                hStepP.hS'_nN hStepP.hS'_teN
                (by have := hStepP.hS'_adhN; dsimp only [stepIn] at this; change S'.adhNext ≤ SC.adhNext + (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum at this; rwa [hC_sumInc_eq] at this)
                (by have := hStepP.hS'_vN; dsimp only [stepIn] at this; change S'.vNext ≤ SC.vNext + 2 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum at this; rwa [hC_sumInc_eq] at this)
                (by have := hStepP.hS'_eN; dsimp only [stepIn] at this; rw [hCS_len, ← hC_len]; exact this)
                (by have := hStepP.hS'_iN; dsimp only [stepIn] at this; change S'.hg.incNext ≤ SC.hg.incNext + 3 * (CS.map fun e => (SC.hg.toHGraph.inc e).card).sum at this; rwa [hC_sumInc_eq] at this)
                hStepP.hS'_num hStepP.hS'_tot
                (fun lv hlv => by have := hStepP.hS'_deg lv hlv; dsimp only [stepIn] at this; rw [hCS_len, ← hC_len]; exact this)
                hStepP.hS'_Ad hDelP hH01Caps hH01_eN hH02e hH02i hAvP
                hlen_iB' hlen_xB' hlen_vO' hlen_bdO' hlen_cb' hlen_mb' hlen_qb' hlen_out' hlen_cB'
                hStepP.hcBS'_len hStepP.hS'_vOL hStepP.hS'_bdOL hStepP.hS'_gbdOL hStepP.hS'_tcL hStepP.hS'_moL
            have hwork_eq : edgeSetWork SC.hg.toHGraph CS = sumC + cLen + 1 ∧
                edgeSetWork H0C.toHGraph C = sumC + cLen + 1 := by
              have hsp : ∀ (G : HGraph ℕ ℕ) (L : List ℕ),
                  edgeSetWork G L = (L.map fun e => (G.inc e).card).sum + L.length + 1 := fun G L => by
                unfold edgeSetWork
                have : (L.map fun e => (G.inc e).card + 1).sum =
                    (L.map fun e => (G.inc e).card).sum + L.length := by
                  induction L with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
                rw [this]
              exact ⟨by rw [hsp, hC_sumInc_eq, hCS_len], by rw [hsp, hC_len]⟩
            sep_step -- curV := curV - vDrop
            · unfold bigPot bigMeasure tubrBigSplitStepCost
              have hcr := big_split_credit_arith (head := head) (r := I.r)
                hC_ge2 hbdLen_le_k hTail_lt_2d hH0'_card hH0'_tot_eq
              dsimp only [bfIn, stepIn]
              dsimp only [CS] at hwork_eq
              rw [hC_len, hbd_tk_len, hwork_eq.1, hwork_eq.2]
              dsimp only [sumC, C] at hcr ⊢
              clear hLoop' hStepP hBfP hDelP hAvP hinv hOk hInit hFind hStep hp
              wr_omega
            · unfold bigMeasure; wr_omega
      · -- `curV ≤ 6 * chipH k`: return `0` directly!
        obtain ⟨hVA', hseps, htorsos⟩ := bigStepInv_done hinv.big (Or.inl hcond_2)
        have hTail_le_2d : tail ≤ 2 * I.d := by have := hinv.hEdge_bal; wr_omega
        have hk_le : (tail - I.d) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
        have h2k_le : 2 * (tail - I.d) * I.k ≤ 2 * I.d * I.k := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hk_le
        have hPost : TubrBigPost I SC :=
          ⟨hVA', hseps, htorsos, hinv.hS_caps,
           by have := hinv.hS_nN; wr_omega, by have := hinv.hS_teN; wr_omega,
           by have := hinv.hS_adhN; wr_omega, by have := hinv.hS_vN; wr_omega,
           by have := hinv.hS_eN; wr_omega, by have := hinv.hS_iN; wr_omega,
           by have := hinv.hS_tot; wr_omega⟩
        have hAd' := hinv.hS_Ad
        have hlen1 := hinv.len_iBuf; have hlen2 := hinv.len_xBuf
        have hlen3 := hinv.len_vOut; have hlen4 := hinv.len_bdOut
        have hlen5 := hinv.len_cb; have hlen6 := hinv.len_mb
        have hlen7 := hinv.len_qb; have hlen8 := hinv.len_out
        have hlen9 := hinv.len_cBuf; have hlen10 := hinv.len_h0ToS
        have hlen11 := hinv.len_qArr; have hlen12 := hinv.len_cBufS
        have hlen13 := hinv.len_vOutS; have hlen14 := hinv.len_bdOutS
        have hlen15 := hinv.len_gBdOut; have hlen16 := hinv.len_touched
        have hlen17 := hinv.len_mapOut
        have hpot_ge : 40 ≤ bigPot I H0C head tail := by unfold bigPot; wr_omega
        sep_run
    · -- Loop exit (`head = tail`): derive `TubrBigPost` via `bigStepInv_done`!
      have hhd_eq : head = tail := by have := hinv.big.q_bounds.1; wr_omega
      obtain ⟨hVA', hseps, htorsos⟩ := bigStepInv_done hinv.big (Or.inr hhd_eq)
      have hTail_le_2d : tail ≤ 2 * I.d := by have := hinv.hEdge_bal; wr_omega
      have hk_le : (tail - I.d) * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
      have h2k_le : 2 * (tail - I.d) * I.k ≤ 2 * I.d * I.k := by
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hk_le
      have hPost : TubrBigPost I SC :=
        ⟨hVA', hseps, htorsos, hinv.hS_caps,
         by have := hinv.hS_nN; wr_omega, by have := hinv.hS_teN; wr_omega,
         by have := hinv.hS_adhN; wr_omega, by have := hinv.hS_vN; wr_omega,
         by have := hinv.hS_eN; wr_omega, by have := hinv.hS_iN; wr_omega,
         by have := hinv.hS_tot; wr_omega⟩
      have hAd' := hinv.hS_Ad
      have hlen1 := hinv.len_iBuf; have hlen2 := hinv.len_xBuf
      have hlen3 := hinv.len_vOut; have hlen4 := hinv.len_bdOut
      have hlen5 := hinv.len_cb; have hlen6 := hinv.len_mb
      have hlen7 := hinv.len_qb; have hlen8 := hinv.len_out
      have hlen9 := hinv.len_cBuf; have hlen10 := hinv.len_h0ToS
      have hlen11 := hinv.len_qArr; have hlen12 := hinv.len_cBufS
      have hlen13 := hinv.len_vOutS; have hlen14 := hinv.len_bdOutS
      have hlen15 := hinv.len_gBdOut; have hlen16 := hinv.len_touched
      have hlen17 := hinv.len_mapOut
      have hpot_ge : 40 ≤ bigPot I H0C head tail := by unfold bigPot; wr_omega
      sep_run
    · -- Initial loop credit
      unfold bigPot bigMeasure
      rw [hInitP.edges, Finset.card_range, hInitP.totalInc]
      have hcr := big_init_credit_arith I.d I.k I.r I.St0.hg.totalInc
      dsimp only [initIn]; simp only [Nat.sub_zero]; wr_omega
  · -- Base branch `nV ≤ 6 * chipH k`: return 0 immediately!
    have hPost := tubrBigPost_trivial hOk hcond
    have hAd0 := hOk.hAd
    have hcost0 : 40 ≤ tubrBigCost I.d I.k I.r I.St0.hg.totalInc := by
      unfold tubrBigCost; wr_omega
    sep_run

end MinorDecomp
