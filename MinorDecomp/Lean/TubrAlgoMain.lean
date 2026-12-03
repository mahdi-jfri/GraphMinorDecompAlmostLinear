module

public import MinorDecomp.Lean.TubrAlgoPhaseMult
public import MinorDecomp.Lean.TubrAlgoPhaseSmall
public import MinorDecomp.Lean.TubrAlgoPhaseBig

/-!
# Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`) — Main Driver (`tubrMain`)

Implements and verifies the top-level deterministic Word-RAM algorithm for **Korhonen,
Main Lemma 4.7**:

Given a normal, multiplicity-`1` hypergraph `G` with `rank(G) ≤ r ≤ 3 · chipH k` (in particular
any simple graph with `rank(G) ≤ 2`), `k ≥ 1`, and a stored superbranch decomposition `S0` of `G`
whose internal separations have order `< k` and are doubly well-linked and whose internal torsos
are `k`-tangle-unbreakable (`TubrPre G k S0`), `tubrMain` runs `i = 1, …, k`, executing in each
iteration:

1. **Phase A (`tubrPhaseMult`, Korhonen Lemma 13.10)**: decomposes multiplicity-`3`-violators in
   every internal torso with `> 6 · chipH k` vertices (`TubrStageInv (i - 1) → TubrAfterMultInv i`).
2. **Phase B (`tubrPhaseSmall`, Korhonen Lemma 13.7)**: removes `(chipS i, chipH i, i)`-smallchips
   from every internal torso with `> 6 · chipH k` vertices (`TubrAfterMultInv i → TubrAfterSmallInv i`).
3. **Phase C (`tubrPhaseBig`, Korhonen Lemma 13.11)**: removes `(chipH i, i)`-bigchips from every
   internal torso with `> 6 · chipH k` vertices (`TubrAfterSmallInv i → TubrStageInv i`).

After iteration `k`, every internal separation still has order `< k` and is doubly well-linked,
and every internal torso is `(6 · chipH k, k)`-unbreakable (`TubrDone G k S'`, by Korhonen
Lemma 13.5).

Running time: `tubrMainCost |E(G)| k r = k^{O(k(k + r))} · (|E(G)| + 1)` (and `k^{O(k²)} · (|E(G)| + 1)`
for `rank(G) ≤ 2`), parameter-free with fixed word size.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def mnFrame (A : Assn) : Assn := A

/-! ## Helper `tubrMax` and main procedure `tubrMain` (Korhonen, Main Lemma 4.7) -/

/-- Runtime `max a b` helper. -/
wram_def tubrMax (a, b) {
  if a < b {
    return b
  } else {
    return a
  }
}

def tubrMaxSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun p args => ⌜args = [p.1, p.2] ∧ 1 < 2 ^ w⌝
  post := fun p args r => ⌜args = [p.1, p.2] ∧ r = max p.1 p.2⌝

theorem tubrMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tubrMax) :
    Meets w p f ((tubrMaxSpec w).withCost fun _ _ => 20) := by
  sep_enter ⟨a, b⟩ with h1W
  sep_step
  · sep_run
  · sep_run

/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**: refines `sbdDescP` from
`k`-tangle-unbreakable torsos to `(6 · chipH k, k)`-unbreakable torsos in `k` iterations of
Phases A (`tubrPhaseMult`), B (`tubrPhaseSmall`), and C (`tubrPhaseBig`), returning the updated
tank bump pointer `hPtr`. All parameters (`k, r`) are runtime arguments. -/
wram_def tubrMain (maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP : ℕ)
    (sbdDescP, k, r, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
     iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP,
     keysP, pVertsP, pOffP, pEdgesP, mPosP,
     ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP, eligP,
     nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
     cBufP, resP, h0ToSP, qArrP, cBufSP, vOutSP, bdOutSP) {
  hK := chipHP(k)
  rEff := maxP(r, k)
  k1 := k + 1
  i := 1
  while i < k1 {
    hPtr := phaseMultP(sbdDescP, k, hK, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
      keysP, eligP, ordP, tmpP, cntP, offP, edgesP,
      nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
    sI := chipSP(i)
    hI := chipHP(i)
    hPtr := phaseSmallP(sbdDescP, i, sI, hI, hK, rEff, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
      iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP,
      keysP, pVertsP, pOffP, pEdgesP, mPosP,
      ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP,
      nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
    hPtr := phaseBigP(sbdDescP, i, hI, hK, rEff, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
      iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP, cBufP, resP,
      h0ToSP, qArrP, cBufSP,
      vOutSP, bdOutSP, gBdOutP, tcP, moP, ohP, o2P, om2P)
    i := i + 1
  }
  return hPtr
}

/-! ## Cost, input bundle, scratch assertion, and specification -/

/-- Per-iteration cost bound for `tubrMain`: `k^{O(k(k + r))} · (|E(G)| + 1)`. -/
def tubrMainIterCost (mE k r : ℕ) : ℕ :=
  tubrPhaseMultCost mE k r + tubrPhaseSmallCost mE k k r + tubrPhaseBigCost mE k k r + 100 * k + 300

/-- Explicit deterministic time bound for **Korhonen, Main Lemma 4.7** (`tubrMain`):
`k^{O(k(k + r))} · (|E(G)| + 1)` (and `k^{O(k²)} · (|E(G)| + 1)` when `r ≤ 2`). -/
def tubrMainCost (mE k r : ℕ) : ℕ :=
  k * tubrMainIterCost mE k r + 100 * k + 300

/-- Input bundle for `tubrMainSpec`. -/
structure TubrMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  k : ℕ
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
  -- Shared phase scratch
  iBuf : List ℕ
  xBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  ord : List ℕ
  tmp : List ℕ
  cnt : List ℕ
  vList : List ℕ
  accBuf : List ℕ
  off : List ℕ
  edges : List ℕ
  elig : List ℕ
  nodeOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  cBuf : List ℕ
  h0ToS : List ℕ
  qArr : List ℕ
  cBufS : List ℕ
  vOutS : List ℕ
  bdOutS : List ℕ

/-- Unified scratch assertion for `tubrMainSpec` (reused across all `3 * k` phase sweeps). -/
def tubrMainScrAssn
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
     keysP pVertsP pOffP pEdgesP mPosP
     ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
     nodeOutP gBdOutP tcP moP ohP o2P om2P
     cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out
     keys pVerts pOff pEdges
     ord tmp cnt vList accBuf off edges elig
     nodeOut gBdOut touched mapOut
     cBuf h0ToS qArr cBufS vOutS bdOutS : List ℕ)
    (a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) : Assn :=
  Assn.list qP q * Assn.list l2aP l2a * Assn.list edgeIdsP edgeIds *
  Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
  Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
  Assn.list emP (List.replicate (12 * mE) 0) * Assn.list iP iBuf * Assn.list xP xBuf *
  Assn.list vOutP vOut * Assn.list bdOutP bdOut *
  (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
  Assn.list cntLcP (List.replicate (chipH k + 1 + 1) 0) * Assn.list mP mb *
  Assn.list qLcP qb * Assn.list outP out * (posP ↦ z) *
  Assn.list keysP keys * Assn.list pVertsP pVerts *
  Assn.list pOffP pOff * Assn.list pEdgesP pEdges * (mPosP ↦ m0) * (mPosP + 1 ↦ m1) *
  Assn.list ordP ord * Assn.list tmpP tmp * Assn.list cntP cnt *
  Assn.list usedP (List.replicate (3 * mE) 0) * Assn.list vListP vList *
  Assn.list accBufP accBuf * Assn.list offP off * Assn.list edgesP edges *
  (npP ↦ n0) * (npP + 1 ↦ n1) * Assn.list eligP elig *
  Assn.list nodeOutP nodeOut * Assn.list gBdOutP gBdOut * Assn.list tcP touched *
  Assn.list moP mapOut * (ohP ↦ b0) * (ohP + 1 ↦ b1) *
  (o2P ↦ c0) * (o2P + 1 ↦ c1) * (om2P ↦ d0) * (om2P + 1 ↦ d1) *
  Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
  Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
  Assn.list vOutSP vOutS * Assn.list bdOutSP bdOutS

/-- Preconditions for **Korhonen, Main Lemma 4.7** (`tubrMainSpec`). -/
structure TubrMainIn.Ok (w : ℕ) (I : TubrMainIn) : Prop where
  hk : 1 ≤ I.k
  hnorm : I.G.IsNormal
  hmult : I.G.multiplicity ≤ 1
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hPre : TubrPre I.G I.k I.S0
  hAd : I.L.AddrsOk I.S0 w
  -- Pool capacities for `3 * k` sweeps (`O(k · (k + r) · |E(G)|)`)
  capN : I.S0.nodeNext + 27 * I.k * I.G.edges.card ≤ I.S0.capN
  capTE : I.S0.teNext + 27 * I.k * I.G.edges.card ≤ I.S0.capTE
  capA : I.S0.adhNext + 27 * I.k * I.k * I.G.edges.card ≤ I.S0.capA
  capV : I.S0.vNext + 3 * I.k * (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card) ≤ I.S0.hg.capV
  capE : I.S0.hg.edgeNext + 81 * I.k * I.G.edges.card ≤ I.S0.hg.capE
  capI : I.S0.hg.incNext + 3 * I.k * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card) ≤ I.S0.hg.capI
  tank : 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card) ≤ I.tankRem
  -- Scratch buffer lengths
  hqL : I.q.length = I.S0.capN
  hl2aL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.l2a.length
  heiL : 3 * I.G.edges.card ≤ I.edgeIds.length
  hlvL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.lvBuf.length
  hnmL : 6 * I.G.edges.card + 1 ≤ I.nodeMap.length
  hqbL : 6 * I.G.edges.card + 1 ≤ I.qBuf.length
  hiBufL : 2 * tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.iBuf.length
  hxBufL : I.k ≤ I.xBuf.length
  hvO_lc : max I.r I.k * I.iBuf.length ≤ I.vOut.length
  hbO_lc : max I.r I.k * I.iBuf.length ≤ I.bdOut.length
  hvO_sf : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.vOut.length
  hbO_sf : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.bdOut.length
  hcbL : tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.cb.length
  hmbL : I.mb.length = 4
  hqLcL : tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.qb.length
  houtL : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) (max I.r I.k) + 1) ≤ I.out.length
  hkeysL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k ≤ I.keys.length
  hpvL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.pVerts.length
  hpoffL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k + 1 ≤ I.pOff.length
  hpeL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) (max I.r I.k) ≤ I.pEdges.length
  hordL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.ord.length
  htmpL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.tmp.length
  hcntL : 9 * (max I.r I.k + 1) * I.G.edges.card + 1 ≤ I.cnt.length
  hvlL : chipS I.k + max I.r I.k * tubrEnumT (chipH I.k) (max I.r I.k) ≤ I.vList.length
  haccL : 3 * I.G.edges.card ≤ I.accBuf.length
  hoffL : 3 * I.G.edges.card + 1 ≤ I.off.length
  hedgesL : 3 * I.G.edges.card ≤ I.edges.length
  heligL : 3 * I.G.edges.card ≤ I.elig.length
  hnoL : 3 * I.G.edges.card ≤ I.nodeOut.length
  hgbdL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.gBdOut.length
  htcL : 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k ≤ I.touched.length
  hmoL : max (3 * I.G.edges.card) (max 2 (tubrEnumT (chipH I.k) (max I.r I.k))) ≤ I.mapOut.length
  hcBufL : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) ≤ I.cBuf.length
  hh0ToSL : 6 * I.G.edges.card ≤ I.h0ToS.length
  hqArrL : 6 * I.G.edges.card ≤ I.qArr.length
  hcBufSL : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) ≤ I.cBufS.length
  hvOSL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.vOutS.length
  hbOSL : 3 * (max I.r I.k + 1) * I.G.edges.card + 3 * I.G.edges.card * I.k ≤ I.bdOutS.length
  -- Fixed-word-size bounds
  wTank : I.hPtr + I.tankRem + 100 < 2 ^ w
  wN : I.S0.capN + 2 < 2 ^ w
  wTE : 2 * (I.S0.capTE + 2) < 2 ^ w
  wA : I.S0.capA + 2 < 2 ^ w
  wV : I.S0.hg.capV + 2 < 2 ^ w
  wE : I.S0.hg.capE + 2 < 2 ^ w
  wI : I.S0.hg.capI + 2 < 2 ^ w
  wNum : I.S0.hg.numEdges + 54 * I.k * I.G.edges.card + 10 < 2 ^ w
  wTot : I.S0.hg.totalInc + 3 * I.k * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card) + 10 < 2 ^ w
  wDeg : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + 81 * I.k * I.G.edges.card + 10 < 2 ^ w
  wH6 : 6 * chipH I.k + 10 < 2 ^ w
  wTankSz : 450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card + 100 < 2 ^ w
  wSZ : 18 * (max I.r I.k + 1) * I.G.edges.card + 18 * I.G.edges.card * I.k + 20 < 2 ^ w
  wIBuf : I.iBuf.length + 2 < 2 ^ w
  wOut : I.out.length + 2 < 2 ^ w
  wRT : chipS I.k + max I.r I.k * tubrEnumT (chipH I.k) (max I.r I.k) + 2 < 2 ^ w
  wM : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k + 2 < 2 ^ w
  wMk : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k + 2 < 2 ^ w
  wP : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) (max I.r I.k) + 2 < 2 ^ w
  wDS : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) +
    6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k + 10 < 2 ^ w
  w28 : 28 < 2 ^ w

/-- State pool invariant after `s` sweeps (`0 ≤ s ≤ 3 * k`): `SC` has grown by at most `s` times
the uniform per-sweep budget `TubrSweepPoolPost`. -/
structure MainPoolInv (I : TubrMainIn) (s : ℕ) (SC : SBDState) (hPtrC : ℕ) : Prop where
  hs : s ≤ 3 * I.k
  caps : SC.capN = I.S0.capN ∧ SC.capTE = I.S0.capTE ∧ SC.capA = I.S0.capA ∧
    SC.capVG = I.S0.capVG ∧ SC.hg.capV = I.S0.hg.capV ∧ SC.hg.capE = I.S0.hg.capE ∧
    SC.hg.capI = I.S0.hg.capI
  nodeNext : SC.nodeNext ≤ I.S0.nodeNext + s * (9 * I.G.edges.card)
  teNext : SC.teNext ≤ I.S0.teNext + s * (9 * I.G.edges.card)
  adhNext : SC.adhNext ≤ I.S0.adhNext + s * (9 * I.k * I.G.edges.card)
  vNext : SC.vNext ≤ I.S0.vNext + s * (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card)
  edgeNext : SC.hg.edgeNext ≤ I.S0.hg.edgeNext + s * (27 * I.G.edges.card)
  incNext : SC.hg.incNext ≤ I.S0.hg.incNext + s * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card)
  numEdges : SC.hg.numEdges ≤ I.S0.hg.numEdges + s * (18 * I.G.edges.card)
  totalInc : SC.hg.totalInc ≤ I.S0.hg.totalInc + s * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card)
  vDeg : ∀ lv < I.S0.hg.capV, SC.hg.vDeg.getD lv 0 ≤ I.S0.hg.vDeg.getD lv 0 + s * (27 * I.G.edges.card)
  hPtr_ge : I.hPtr ≤ hPtrC
  hPtr_le : hPtrC ≤ I.hPtr + s * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card)

/-- Specification of **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**. -/
def tubrMainSpec (w : ℕ) : Spec TubrMainIn where
  pre := fun I args =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntLcP : ℕ) (mP : ℕ) (qLcP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ) (eligP : ℕ)
      (nodeOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (cBufP : ℕ) (resP : ℕ) (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ) (vOutSP : ℕ) (bdOutSP : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (m0 : ℕ) (m1 : ℕ) (n0 : ℕ) (n1 : ℕ) (r0 : ℕ) (r1 : ℕ) (r2 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
      ⌜args = [I.L.descP, I.k, I.r, I.hPtr,
          qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP,
          keysP, pVertsP, pOffP, pEdgesP, mPosP,
          ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP, eligP,
          nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
          cBufP, resP, h0ToSP, qArrP, cBufSP, vOutSP, bdOutSP] ∧
        I.Ok w ∧
        qP + I.q.length < 2 ^ w ∧ l2aP + I.l2a.length < 2 ^ w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧ lvBufP + I.lvBuf.length < 2 ^ w ∧
        gMarkBufP + I.S0.hg.capV < 2 ^ w ∧ nodeMapP + I.nodeMap.length < 2 ^ w ∧
        qBufP + I.qBuf.length < 2 ^ w ∧
        iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        hdrP + 2 < 2 ^ w ∧ cntLcP + (chipH I.k + 1 + 1) < 2 ^ w ∧ mP + 4 < 2 ^ w ∧
        qLcP + I.qb.length < 2 ^ w ∧ emP + 12 * I.G.edges.card < 2 ^ w ∧
        outP + I.out.length < 2 ^ w ∧
        keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
        pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧ mPosP + 2 < 2 ^ w ∧
        ordP + I.ord.length < 2 ^ w ∧ tmpP + I.tmp.length < 2 ^ w ∧
        cntP + I.cnt.length < 2 ^ w ∧ usedP + 3 * I.G.edges.card < 2 ^ w ∧
        vListP + I.vList.length < 2 ^ w ∧ accBufP + I.accBuf.length < 2 ^ w ∧
        offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧ npP + 2 < 2 ^ w ∧
        eligP + I.elig.length < 2 ^ w ∧
        nodeOutP + I.nodeOut.length < 2 ^ w ∧ gBdOutP + I.gBdOut.length < 2 ^ w ∧
        tcP + I.touched.length < 2 ^ w ∧ moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w ∧
        cBufP + I.cBuf.length < 2 ^ w ∧ resP + 3 < 2 ^ w ∧
        h0ToSP + I.h0ToS.length < 2 ^ w ∧ qArrP + I.qArr.length < 2 ^ w ∧
        cBufSP + I.cBufS.length < 2 ^ w ∧
        vOutSP + I.vOutS.length < 2 ^ w ∧ bdOutSP + I.bdOutS.length < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * Assn.tank I.hPtr I.tankRem *
      tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
        keysP pVertsP pOffP pEdgesP mPosP
        ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
        nodeOutP gBdOutP tcP moP ohP o2P om2P
        cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP I.S0.hg.capV I.G.edges.card I.k
        I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
        I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out
        I.keys I.pVerts I.pOff I.pEdges I.ord I.tmp I.cnt I.vList I.accBuf I.off I.edges I.elig
        I.nodeOut I.gBdOut I.touched I.mapOut I.cBuf I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS
        a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1
  post := fun I args hPtr' =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntLcP : ℕ) (mP : ℕ) (qLcP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ) (eligP : ℕ)
      (nodeOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (cBufP : ℕ) (resP : ℕ) (h0ToSP : ℕ) (qArrP : ℕ) (cBufSP : ℕ) (vOutSP : ℕ) (bdOutSP : ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (m0' : ℕ) (m1' : ℕ) (n0' : ℕ) (n1' : ℕ) (r0' : ℕ) (r1' : ℕ) (r2' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ) (d0' : ℕ) (d1' : ℕ)
      (S' : SBDState)
      (q' : List ℕ) (l2a' : List ℕ) (edgeIds' : List ℕ) (lvBuf' : List ℕ) (nodeMap' : List ℕ) (qBuf' : List ℕ)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (keys' : List ℕ) (pVerts' : List ℕ) (pOff' : List ℕ) (pEdges' : List ℕ)
      (ord' : List ℕ) (tmp' : List ℕ) (cnt' : List ℕ) (vList' : List ℕ) (accBuf' : List ℕ) (off' : List ℕ) (edges' : List ℕ) (elig' : List ℕ)
      (nodeOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (cBuf' : List ℕ) (h0ToS' : List ℕ) (qArr' : List ℕ) (cBufS' : List ℕ) (vOutS' : List ℕ) (bdOutS' : List ℕ),
      ⌜args = [I.L.descP, I.k, I.r, I.hPtr,
          qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP,
          keysP, pVertsP, pOffP, pEdgesP, mPosP,
          ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP, eligP,
          nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
          cBufP, resP, h0ToSP, qArrP, cBufSP, vOutSP, bdOutSP] ∧
        TubrDone I.G I.k S' ∧
        I.L.AddrsOk S' w ∧
        MainPoolInv I (3 * I.k) S' hPtr' ∧
        I.hPtr ≤ hPtr' ∧
        hPtr' ≤ I.hPtr + 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card)⌝ *
      sbdAssn I.L S' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
        keysP pVertsP pOffP pEdgesP mPosP
        ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
        nodeOutP gBdOutP tcP moP ohP o2P om2P
        cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP I.S0.hg.capV I.G.edges.card I.k
        q' l2a' edgeIds' lvBuf' nodeMap' qBuf'
        iBuf' xBuf' vOut' bdOut' cb' mb' qb' out'
        keys' pVerts' pOff' pEdges' ord' tmp' cnt' vList' accBuf' off' edges' elig'
        nodeOut' gBdOut' touched' mapOut' cBuf' h0ToS' qArr' cBufS' vOutS' bdOutS'
        a0' a1' z' m0' m1' n0' n1' r0' r1' r2' b0' b1' c0' c1' d0' d1'

/-! ## Cost monotonicity and sweep-budget chaining helpers -/

private lemma tubrPhaseSmallCost_mono {mE i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrPhaseSmallCost mE i k r ≤ tubrPhaseSmallCost mE k k r := by
  unfold tubrPhaseSmallCost tubrPhaseSmallUnit
  have hH := chipH_mono hi hik
  have hB := tubrEnumEdgeBound_mono hi hik
  have hT := tubrEnumT_mono (r := max r k) hi hik
  have hlc : lcChipBound 1 0 (chipH i) (i - 1) (max r k) 3 ≤
      lcChipBound 1 0 (chipH k) (k - 1) (max r k) 3 := by
    unfold lcChipBound
    have hp : (chipH i + 2) ^ ((i - 1 + 1 - 0) + max r k + 2) ≤
        (chipH k + 2) ^ ((k - 1 + 1 - 0) + max r k + 2) :=
      (Nat.pow_le_pow_left (by wr_omega) _).trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right ((max r k + 1) ^ 2) (Nat.mul_le_mul_left (3 + 1) hp))
      (show i - 1 + 1 ≤ k - 1 + 1 by wr_omega)
    exact Nat.add_le_add_left h1 _
  have hflt : tubrFilterStepCost i (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrFilterStepCost k (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrFilterStepCost
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 60 hik) hik
    have h2 := Nat.mul_le_mul_left (700 * (max r k + 1)) hT
    wr_linarith
  have henum : tubrEnumStepCost (chipH i) i (max r k) ≤ tubrEnumStepCost (chipH k) k (max r k) := by
    unfold tubrEnumStepCost
    have h1 := Nat.mul_le_mul_left 30000 hlc
    have h2 := Nat.mul_le_mul hflt hB
    wr_linarith
  have hpack : tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrPackRunStepCost
    have := Nat.mul_le_mul_left (160 * max r k + 300) hT; wr_linarith
  have hm1 : (150 * tubrEnumEdgeBound (chipH i) i + 600) * (i + 1) ≤
      (150 * tubrEnumEdgeBound (chipH k) k + 600) * (k + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 150 hB) 600) (Nat.add_le_add_right hik 1)
  have hm2 : (tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) + 90 * i + 400) *
      tubrEnumEdgeBound (chipH i) i ≤
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) + 90 * k + 400) *
      tubrEnumEdgeBound (chipH k) k :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hpack (Nat.mul_le_mul_left 90 hik)) 400) hB
  have hunit : tubrEnumStepCost (chipH i) i (max r k) +
      (150 * tubrEnumEdgeBound (chipH i) i + 600) * (i + 1) +
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) + 90 * i + 400) *
        tubrEnumEdgeBound (chipH i) i + 1800 * (max r k + 1) + 25000 ≤
      tubrEnumStepCost (chipH k) k (max r k) +
      (150 * tubrEnumEdgeBound (chipH k) k + 600) * (k + 1) +
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) + 90 * k + 400) *
        tubrEnumEdgeBound (chipH k) k + 1800 * (max r k + 1) + 25000 := by wr_linarith
  wr_linarith [Nat.mul_le_mul_right (3 * (max r k + 1) * mE) hunit]

private lemma tubrPhaseBigCost_mono {mE i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrPhaseBigCost mE i k r ≤ tubrPhaseBigCost mE k k r := by
  unfold tubrPhaseBigCost tubrPhaseBigUnit tubrBigStepCost tubrBigFindCost
  have hH := chipH_mono hi hik
  have hB := tubrEnumEdgeBound_mono hi hik
  have hT := tubrEnumT_mono (r := max r k) hi hik
  have hlc : lcChipBound 1 0 (chipH i) (i - 1) (max r k) 3 ≤
      lcChipBound 1 0 (chipH k) (k - 1) (max r k) 3 := by
    unfold lcChipBound
    have hp : (chipH i + 2) ^ ((i - 1 + 1 - 0) + max r k + 2) ≤
        (chipH k + 2) ^ ((k - 1 + 1 - 0) + max r k + 2) :=
      (Nat.pow_le_pow_left (by wr_omega) _).trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right ((max r k + 1) ^ 2) (Nat.mul_le_mul_left (3 + 1) hp))
      (show i - 1 + 1 ≤ k - 1 + 1 by wr_omega)
    exact Nat.add_le_add_left h1 _
  have hsc : tubrBigScanStepCost (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrBigScanStepCost (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrBigScanStepCost
    have := Nat.mul_le_mul_left (700 * (max r k + 1)) hT; wr_linarith
  have h1 := Nat.mul_le_mul_left 30000 hlc
  have h2 := Nat.mul_le_mul hsc hB
  have hunit : 3 * (30000 * lcChipBound 1 0 (chipH i) (i - 1) (max r k) 3 +
      tubrBigScanStepCost (max r k) (tubrEnumT (chipH i) (max r k)) * tubrEnumEdgeBound (chipH i) i +
      45 * max r k + 350 + 250 * i + 5000) + 2500 * k + 1800 * (max r k + 1) + 25000 ≤
      3 * (30000 * lcChipBound 1 0 (chipH k) (k - 1) (max r k) 3 +
      tubrBigScanStepCost (max r k) (tubrEnumT (chipH k) (max r k)) * tubrEnumEdgeBound (chipH k) k +
      45 * max r k + 350 + 250 * k + 5000) + 2500 * k + 1800 * (max r k + 1) + 25000 := by wr_linarith
  wr_linarith [Nat.mul_le_mul_right (3 * (max r k + 1) * mE) hunit]

private lemma mainPoolInv_step {I : TubrMainIn} {s hPtrC hPtr' : ℕ} {SC S' : SBDState}
    (hp : MainPoolInv I s SC hPtrC) (hs1 : s + 1 ≤ 3 * I.k)
    (hP : TubrSweepPoolPost I.G I.k I.r SC S' hPtrC hPtr') :
    MainPoolInv I (s + 1) S' hPtr' := by
  have hm : ∀ a : ℕ, s * a + a = (s + 1) * a := fun a => by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨hs1,
    ⟨hP.caps.1.trans hp.caps.1, hP.caps.2.1.trans hp.caps.2.1, hP.caps.2.2.1.trans hp.caps.2.2.1,
     hP.caps.2.2.2.1.trans hp.caps.2.2.2.1, hP.caps.2.2.2.2.1.trans hp.caps.2.2.2.2.1,
     hP.caps.2.2.2.2.2.1.trans hp.caps.2.2.2.2.2.1, hP.caps.2.2.2.2.2.2.trans hp.caps.2.2.2.2.2.2⟩,
    by have := hP.nodeNext_le; have := hp.nodeNext; rw [← hm]; wr_omega,
    by have := hP.teNext_le; have := hp.teNext; rw [← hm]; wr_omega,
    by have := hP.adhNext_le; have := hp.adhNext; rw [← hm]; wr_omega,
    by have := hP.vNext_le; have := hp.vNext; rw [← hm]; wr_omega,
    by have := hP.edgeNext_le; have := hp.edgeNext; rw [← hm]; wr_omega,
    by have := hP.incNext_le; have := hp.incNext; rw [← hm]; wr_omega,
    by have := hP.numEdges_le; have := hp.numEdges; rw [← hm]; wr_omega,
    by have := hP.totalInc_le; have := hp.totalInc; rw [← hm]; wr_omega,
    fun lv hlv => by
      have := hP.vDeg_le lv (hp.caps.2.2.2.2.1.symm ▸ hlv)
      have := hp.vDeg lv hlv; rw [← hm]; wr_omega,
    hp.hPtr_ge.trans hP.hPtr_ge,
    by have := hP.hPtr_le; have := hp.hPtr_le; rw [← hm]; wr_omega⟩

private lemma mainPoolInv_to_sweepCaps {w : ℕ} {I : TubrMainIn} {s hPtrC : ℕ} {SC : SBDState}
    (hOk : I.Ok w) (hp : MainPoolInv I s SC hPtrC) (hs1 : s + 1 ≤ 3 * I.k) :
    TubrSweepCaps I.G I.k I.r w SC hPtrC (I.tankRem - (hPtrC - I.hPtr)) := by
  have hm : ∀ a : ℕ, s * a + a ≤ 3 * I.k * a := fun a => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right a hs1
  have h27 : 3 * I.k * (9 * I.G.edges.card) = 27 * I.k * I.G.edges.card := by ring
  have h27k : 3 * I.k * (9 * I.k * I.G.edges.card) = 27 * I.k * I.k * I.G.edges.card := by ring
  have h81 : 3 * I.k * (27 * I.G.edges.card) = 81 * I.k * I.G.edges.card := by ring
  have h54 : 3 * I.k * (18 * I.G.edges.card) = 54 * I.k * I.G.edges.card := by ring
  refine ⟨by rw [hp.caps.1]; have := hp.nodeNext; have := hOk.capN; have := hm (9 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.1]; have := hp.teNext; have := hOk.capTE; have := hm (9 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.1]; have := hp.adhNext; have := hOk.capA; have := hm (9 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.1]; have := hp.vNext; have := hOk.capV
       have := hm (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.2.1]; have := hp.edgeNext; have := hOk.capE; have := hm (27 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.2.2]; have := hp.incNext; have := hOk.capI
       have := hm (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card); wr_omega,
    by have := hp.hPtr_ge; have := hp.hPtr_le; have := hOk.tank
       have := hm (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card); wr_omega,
    by have := hp.hPtr_ge; have := hp.hPtr_le; have := hOk.tank; have := hOk.wTank
       have := hm (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.1]; exact hOk.wN,
    by rw [hp.caps.2.1]; exact hOk.wTE,
    by rw [hp.caps.2.2.1]; exact hOk.wA,
    by rw [hp.caps.2.2.2.2.1]; exact hOk.wV,
    by rw [hp.caps.2.2.2.2.2.1]; exact hOk.wE,
    by rw [hp.caps.2.2.2.2.2.2]; exact hOk.wI,
    by have := hp.numEdges; have := hOk.wNum; have := hm (18 * I.G.edges.card); wr_omega,
    by have := hp.totalInc; have := hOk.wTot
       have := hm (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card); wr_omega,
    fun lv hlv => by
      have h1 := hp.vDeg lv (hp.caps.2.2.2.2.1 ▸ hlv)
      have h2 := hOk.wDeg lv (hp.caps.2.2.2.2.1 ▸ hlv)
      have := hm (27 * I.G.edges.card); wr_omega,
    hOk.wH6, hOk.wTankSz⟩

/-! ## Spatial splitting lemmas between `tubrMainScrAssn` and Phases A, B, C -/

private lemma mainScr_split_mult
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
     keysP pVertsP pOffP pEdgesP mPosP
     ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
     nodeOutP gBdOutP tcP moP ohP o2P om2P
     cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out
     keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
     nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS : List ℕ)
    (a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      capV_S mE k q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
      nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
      a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP tmpP cntP offP edgesP
      nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P capV_S
      q l2a edgeIds lvBuf nodeMap qBuf keys elig ord tmp cnt off edges
      nodeOut vOut bdOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
    mnFrame (Assn.list emP (List.replicate (12 * mE) 0) * Assn.list iP iBuf * Assn.list xP xBuf *
      (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
      Assn.list cntLcP (List.replicate (chipH k + 1 + 1) 0) * Assn.list mP mb *
      Assn.list qLcP qb * Assn.list outP out * (posP ↦ z) *
      Assn.list pVertsP pVerts * Assn.list pOffP pOff * Assn.list pEdgesP pEdges *
      (mPosP ↦ m0) * (mPosP + 1 ↦ m1) *
      Assn.list usedP (List.replicate (3 * mE) 0) * Assn.list vListP vList *
      Assn.list accBufP accBuf * (npP ↦ n0) * (npP + 1 ↦ n1) *
      Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
      Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
      Assn.list vOutSP vOutS * Assn.list bdOutSP bdOutS) := by
  unfold tubrMainScrAssn tubrPhaseMultScrAssn tubrMultSortAssn tubrMultSplitAssn mnFrame
  ac_rfl

private lemma mainScr_split_small
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
     keysP pVertsP pOffP pEdgesP mPosP
     ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
     nodeOutP gBdOutP tcP moP ohP o2P om2P
     cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out
     keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
     nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS : List ℕ)
    (a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      capV_S mE k q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
      nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
      a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    tubrPhaseSmallScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP
      nodeOutP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges
      nodeOut gBdOut touched mapOut a0 a1 z m0 m1 n0 n1 b0 b1 c0 c1 d0 d1 *
    mnFrame (Assn.list eligP elig *
      Assn.list cBufP cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) *
      Assn.list h0ToSP h0ToS * Assn.list qArrP qArr * Assn.list cBufSP cBufS *
      Assn.list vOutSP vOutS * Assn.list bdOutSP bdOutS) := by
  unfold tubrMainScrAssn tubrPhaseSmallScrAssn tubrPhaseSmallWorkAssn tubrSmallTblAssn
    tubrSmallSfOnlyAssn mnFrame
  ac_rfl

private lemma mainScr_split_big
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
     keysP pVertsP pOffP pEdgesP mPosP
     ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
     nodeOutP gBdOutP tcP moP ohP o2P om2P
     cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out
     keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
     nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS : List ℕ)
    (a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      capV_S mE k q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
      nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
      a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 =
    tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P capV_S mE k
      q l2a edgeIds lvBuf nodeMap qBuf iBuf xBuf vOut bdOut cb mb qb out cBuf
      h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 *
    mnFrame (Assn.list keysP keys * Assn.list pVertsP pVerts *
      Assn.list pOffP pOff * Assn.list pEdgesP pEdges * (mPosP ↦ m0) * (mPosP + 1 ↦ m1) *
      Assn.list ordP ord * Assn.list tmpP tmp * Assn.list cntP cnt *
      Assn.list usedP (List.replicate (3 * mE) 0) * Assn.list vListP vList *
      Assn.list accBufP accBuf * Assn.list offP off * Assn.list edgesP edges *
      (npP ↦ n0) * (npP + 1 ↦ n1) * Assn.list eligP elig * Assn.list nodeOutP nodeOut) := by
  unfold tubrMainScrAssn tubrPhaseBigScrAssn tubrPhaseBigWorkAssn tubrBigSplitAssn mnFrame
  ac_rfl

/-! ## Main theorem: `tubrMain_meets` (Korhonen, Main Lemma 4.7) -/

/-- Wrapper preventing `sep_while` from splitting `SInv.fact`. -/
private structure MainLoopWrap (P : Prop) : Prop where
  val : P

set_option maxHeartbeats 6400000 in
/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**: `tubrMain` satisfies `tubrMainSpec`
in deterministic time `tubrMainCost |E(G)| k r = k^{O(k(k + r))} · (|E(G)| + 1)`. -/
theorem tubrMain_meets {w : ℕ} {p : Program}
    {f maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP : ℕ}
    (hp : p.procs[f]? = some (tubrMain maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP))
    (hMax : Meets w p maxP ((tubrMaxSpec w).withCost fun _ _ => 20))
    (hCS : Meets w p chipSP ((tubrChipSSpec w).withCost fun k _ => 40 * k + 50))
    (hCH : Meets w p chipHP ((tubrChipHSpec w).withCost fun k _ => 40 * k + 60))
    (hPM : Meets w p phaseMultP ((tubrPhaseMultSpec w).withCost fun I _ =>
      tubrPhaseMultCost I.G.edges.card I.k I.r))
    (hPS : Meets w p phaseSmallP ((tubrPhaseSmallSpec w).withCost fun I _ =>
      tubrPhaseSmallCost I.G.edges.card I.i I.k I.r))
    (hPB : Meets w p phaseBigP ((tubrPhaseBigSpec w).withCost fun I _ =>
      tubrPhaseBigCost I.G.edges.card I.i I.k I.r)) :
    Meets w p f ((tubrMainSpec w).withCost fun I _ =>
      tubrMainCost I.G.edges.card I.k I.r) := by
  sep_enter I with hOk hqP hl2aP heiP hlvP hgmP hnmP hqbP
    hiP hxP hvOP hbdOP hhdrP hcntLcP hmP hqLcP hemP houtP
    hkeysP hpvP hpoffP hpeP hmPosP hordP htmpP hcntP husedP hvlP haccP hoffP hedgesP hnpP heligP
    hnoP hgbdP htcP hmoP hohP ho2P hom2P hcBufP hresP hh0ToSP hqArrP hcBufSP hvOSP hbdOSP
  have h1W : 1 < 2 ^ w := by have := hOk.w28; wr_omega
  have hchW : chipH I.k < 2 ^ w := by have := hOk.wH6; wr_omega
  have hk_le_ch : I.k ≤ chipH I.k := by
    unfold chipH chipU; simp only [show I.k ≠ 0 by have := hOk.hk; wr_omega, ↓reduceIte]
    have : I.k ≤ I.k ^ (2 * I.k) := by
      calc I.k = I.k ^ 1 := (pow_one I.k).symm
        _ ≤ I.k ^ (2 * I.k) := Nat.pow_le_pow_right hOk.hk (by have := hOk.hk; wr_omega)
    wr_omega
  have hk1 := hOk.hk
  have h2kW : 2 * I.k < 2 ^ w := by have := hOk.wH6; wr_omega
  have hk1W : I.k + 1 < 2 ^ w := by wr_omega
  sep_step from I.k -- hK := chipHP(k)
  subst hhK
  sep_step from (I.r, I.k) -- rEff := maxP(r, k)
  subst hrEff
  sep_step -- k1 := k + 1
  sep_step -- i := 1
  -- Main `while i < k1` loop (balanced `Prod` tree of depth ≤ 6 + ONLY 3 heap atoms!)
  sep_while (fun (st :
      ((ℕ × SBDState) × ℕ) ×
      (((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
        (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) ×
       (((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
         ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
        ((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × (List ℕ × List ℕ)))) ×
      ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) ×
      (ℕ × ℕ)) =>
    let i := st.1.1.1; let SC := st.1.1.2; let hPtrC := st.1.2
    let g1 := st.2.1.1.1; let g2 := st.2.1.1.2; let g3 := st.2.1.2.1; let g4 := st.2.1.2.2
    let s1 := st.2.2.1; let loc := st.2.2.2
    (⟨[I.L.descP, I.k, I.r, hPtrC,
       qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
       iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qLcP, emP, outP, posP,
       keysP, pVertsP, pOffP, pEdgesP, mPosP,
       ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP, eligP,
       nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
       cBufP, resP, h0ToSP, qArrP, cBufSP, vOutSP, bdOutSP,
       chipH I.k, max I.r I.k, I.k + 1, i, loc.1, loc.2],
      MainLoopWrap (1 ≤ i ∧ i ≤ I.k + 1 ∧ TubrStageInv I.G I.k (i - 1) SC ∧
        I.L.AddrsOk SC w ∧ MainPoolInv I (3 * (i - 1)) SC hPtrC ∧
        g1.1.1.1.length = I.q.length ∧ g1.1.1.2.length = I.l2a.length ∧
        g1.1.2.1.length = I.edgeIds.length ∧ g1.1.2.2.length = I.lvBuf.length ∧
        g1.2.1.length = I.nodeMap.length ∧ g1.2.2.length = I.qBuf.length ∧
        g2.1.1.1.length = I.iBuf.length ∧ g2.1.1.2.length = I.xBuf.length ∧
        g2.1.2.1.length = I.vOut.length ∧ g2.1.2.2.length = I.bdOut.length ∧
        g2.2.1.1.length = I.cb.length ∧ g2.2.1.2.length = 4 ∧
        g2.2.2.1.length = I.qb.length ∧ g2.2.2.2.length = I.out.length ∧
        g3.1.1.1.1.length = I.keys.length ∧ g3.1.1.1.2.length = I.pVerts.length ∧
        g3.1.1.2.1.length = I.pOff.length ∧ g3.1.1.2.2.length = I.pEdges.length ∧
        g3.1.2.1.1.length = I.ord.length ∧ g3.1.2.1.2.length = I.tmp.length ∧
        g3.1.2.2.1.length = I.cnt.length ∧ g3.1.2.2.2.length = I.vList.length ∧
        g3.2.1.1.length = I.accBuf.length ∧ g3.2.1.2.length = I.off.length ∧
        g3.2.2.1.length = I.edges.length ∧ g3.2.2.2.length = I.elig.length ∧
        g4.1.1.1.1.length = I.nodeOut.length ∧ g4.1.1.1.2.length = I.gBdOut.length ∧
        g4.1.1.2.1.length = I.touched.length ∧ g4.1.1.2.2.length = I.mapOut.length ∧
        g4.1.2.1.1.length = I.cBuf.length ∧ g4.1.2.1.2.length = I.h0ToS.length ∧
        g4.1.2.2.1.length = I.qArr.length ∧ g4.1.2.2.2.length = I.cBufS.length ∧
        g4.2.1.length = I.vOutS.length ∧ g4.2.2.length = I.bdOutS.length),
      (I.k + 1 - i) * tubrMainIterCost I.G.edges.card I.k I.r + 80,
      [sbdAssn I.L SC, Assn.tank hPtrC (I.tankRem - (hPtrC - I.hPtr)),
       tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
         iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
         keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
         nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
         I.S0.hg.capV I.G.edges.card I.k
         g1.1.1.1 g1.1.1.2 g1.1.2.1 g1.1.2.2 g1.2.1 g1.2.2
         g2.1.1.1 g2.1.1.2 g2.1.2.1 g2.1.2.2 g2.2.1.1 g2.2.1.2 g2.2.2.1 g2.2.2.2
         g3.1.1.1.1 g3.1.1.1.2 g3.1.1.2.1 g3.1.1.2.2 g3.1.2.1.1 g3.1.2.1.2 g3.1.2.2.1 g3.1.2.2.2
         g3.2.1.1 g3.2.1.2 g3.2.2.1 g3.2.2.2
         g4.1.1.1.1 g4.1.1.1.2 g4.1.1.2.1 g4.1.1.2.2 g4.1.2.1.1 g4.1.2.1.2 g4.1.2.2.1 g4.1.2.2.2
         g4.2.1 g4.2.2
         s1.1.1.1.1 s1.1.1.1.2 s1.1.1.2.1 s1.1.1.2.2 s1.1.2.1.1 s1.1.2.1.2 s1.1.2.2.1 s1.1.2.2.2
         s1.2.1.1.1 s1.2.1.1.2 s1.2.1.2.1 s1.2.1.2.2 s1.2.2.1.1 s1.2.2.1.2 s1.2.2.2.1 s1.2.2.2.2]⟩ : SInv))
    (fun st => I.k + 1 - st.1.1.1)
    from (((1, I.S0), I.hPtr),
      ((((((I.q, I.l2a), (I.edgeIds, I.lvBuf)), (I.nodeMap, I.qBuf)),
         (((I.iBuf, I.xBuf), (I.vOut, I.bdOut)), ((I.cb, I.mb), (I.qb, I.out)))),
        (((((I.keys, I.pVerts), (I.pOff, I.pEdges)), ((I.ord, I.tmp), (I.cnt, I.vList))),
          ((I.accBuf, I.off), (I.edges, I.elig))),
         ((((I.nodeOut, I.gBdOut), (I.touched, I.mapOut)), ((I.cBuf, I.h0ToS), (I.qArr, I.cBufS))),
          (I.vOutS, I.bdOutS))))),
      ((((a0, a1), (z, m0)), ((m1, n0), (n1, r0))), (((r1, r2), (b0, b1)), ((c0, c1), (d0, d1)))),
      (0, 0))
    with ⟨⟨⟨i, SC⟩, hPtrC⟩,
      ⟨⟨⟨⟨⟨qC, l2aC⟩, ⟨eiC, lvC⟩⟩, ⟨nmC, qbC⟩⟩,
        ⟨⟨⟨iBC, xBC⟩, ⟨vOC, bdOC⟩⟩, ⟨⟨cbC, mbC⟩, ⟨qLcC, outC⟩⟩⟩⟩,
       ⟨⟨⟨⟨⟨keysC, pvC⟩, ⟨poffC, peC⟩⟩, ⟨⟨ordC, tmpC⟩, ⟨cntC, vlC⟩⟩⟩, ⟨⟨accC, offC⟩, ⟨edC, eligC⟩⟩⟩,
        ⟨⟨⟨⟨noC, gbdC⟩, ⟨tcC, moC⟩⟩, ⟨⟨cBC, h0ToSC⟩, ⟨qArrC, cBSC⟩⟩⟩, ⟨vOSC, bdOSC⟩⟩⟩⟩,
      ⟨⟨⟨⟨a0C, a1C⟩, ⟨zC, m0C⟩⟩, ⟨⟨m1C, n0C⟩, ⟨n1C, r0C⟩⟩⟩, ⟨⟨⟨r1C, r2C⟩, ⟨b0C, b1C⟩⟩, ⟨⟨c0C, c1C⟩, ⟨d0C, d1C⟩⟩⟩⟩,
      ⟨sIO, hIO⟩⟩
  · -- Loop body (`1 ≤ i ≤ k`)
    obtain ⟨hi1, hi_le, hStage, hAdC, hPool,
      hLq, hLl2a, hLei, hLlv, hLnm, hLqb, hLiB, hLxB, hLvO, hLbdO, hLcb, hLmb, hLqLc, hLout,
      hLkeys, hLpv, hLpoff, hLpe, hLord, hLtmp, hLcnt, hLvl, hLacc, hLoff, hLed, hLelig,
      hLno, hLgbd, hLtc, hLmo, hLcB, hLh0ToS, hLqArr, hLcBS, hLvOS, hLbdOS⟩ := hinv.val
    have hik : i ≤ I.k := by wr_omega
    have hB_ge1 : 1 ≤ tubrEnumEdgeBound (chipH I.k) I.k := by
      unfold tubrEnumEdgeBound; have := Nat.one_le_pow (I.k + 1) (chipH I.k + 2) (by wr_omega); wr_omega
    -- Step 1: Phase A (`tubrPhaseMult`)
    sep_apply (mainScr_split_mult qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      qC l2aC eiC lvC nmC qbC iBC xBC vOC bdOC cbC mbC qLcC outC
      keysC pvC poffC peC ordC tmpC cntC vlC accC offC edC eligC
      noC gbdC tcC moC cBC h0ToSC qArrC cBSC vOSC bdOSC
      a0C a1C zC m0C m1C n0C n1C r0C r1C r2C b0C b1C c0C c1C d0C d1C)
    let pmIn : TubrPhaseMultIn := ⟨I.G, I.L, SC, I.k, i, I.r, hPtrC, I.tankRem - (hPtrC - I.hPtr),
      qC, l2aC, eiC, lvC, nmC, qbC, keysC, eligC, ordC, tmpC, cntC, offC, edC, noC, vOC, bdOC, gbdC, tcC, moC⟩
    have hPmOk : pmIn.Ok w :=
      ⟨hOk.hk, hi1, hik, hOk.hnorm, hOk.hmult, hOk.hrk, hOk.hr3, hStage, hAdC,
       mainPoolInv_to_sweepCaps hOk hPool (by wr_omega),
       by rw [hLq, hPool.caps.1]; exact hOk.hqL, by rw [hLl2a]; exact hOk.hl2aL,
       by rw [hLei]; exact hOk.heiL, by rw [hLlv]; exact hOk.hlvL,
       by rw [hLnm]; exact hOk.hnmL, by rw [hLqb]; exact hOk.hqbL,
       by rw [hLkeys]
          calc 3 * I.G.edges.card * I.k = 3 * I.G.edges.card * 1 * I.k := by ring
            _ ≤ 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k :=
                Nat.mul_le_mul_right I.k (Nat.mul_le_mul_left _ hB_ge1)
            _ ≤ I.keys.length := hOk.hkeysL,
       by rw [hLelig]; exact hOk.heligL,
       by rw [hLord]
          calc 3 * I.G.edges.card = 3 * I.G.edges.card * 1 := by ring
            _ ≤ 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k := Nat.mul_le_mul_left _ hB_ge1
            _ ≤ I.ord.length := hOk.hordL,
       by rw [hLtmp]
          calc 3 * I.G.edges.card = 3 * I.G.edges.card * 1 := by ring
            _ ≤ 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k := Nat.mul_le_mul_left _ hB_ge1
            _ ≤ I.tmp.length := hOk.htmpL,
       by dsimp only [pmIn]; rw [hLcnt]
          have h1 : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ 9 * (max I.r I.k + 1) * I.G.edges.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
          have := hOk.hcntL; wr_omega,
       by rw [hLoff]; exact hOk.hoffL, by rw [hLed]; exact hOk.hedgesL,
       by rw [hLno]; exact hOk.hnoL, by rw [hLvO]; exact hOk.hvO_sf,
       by rw [hLbdO]; exact hOk.hbO_sf, by dsimp only [pmIn]; rw [hLgbd]; have := hOk.hgbdL; wr_omega,
       by dsimp only [pmIn]; rw [hLtc]; have := hOk.htcL; wr_omega,
       by rw [hLmo]; exact (le_max_left _ _).trans hOk.hmoL,
       by dsimp only [pmIn]
          have h1 : 3 * I.G.edges.card * I.k ≤ 18 * I.G.edges.card * I.k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
          have := hOk.wSZ; wr_omega,
       by dsimp only [pmIn]
          have h1 : 12 * (max I.r I.k + 1) * I.G.edges.card ≤ 18 * (max I.r I.k + 1) * I.G.edges.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
          have := hOk.wSZ; wr_omega, hOk.w28⟩
    sep_apply (congrArg (fun c => tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP tmpP cntP offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P c
      qC l2aC eiC lvC nmC qbC keysC eligC ordC tmpC cntC offC edC noC vOC bdOC gbdC tcC moC
      b0C b1C c0C c1C d0C d1C) hPool.caps.2.2.2.2.1.symm)
    have hgm_pm : gMarkBufP + SC.hg.capV < 2 ^ w := by rw [hPool.caps.2.2.2.2.1]; exact hgmP
    have _ : qP + pmIn.q.length < 2 ^ w := hLq ▸ hqP
    have _ : l2aP + pmIn.l2a.length < 2 ^ w := hLl2a ▸ hl2aP
    have _ : edgeIdsP + pmIn.edgeIds.length < 2 ^ w := hLei ▸ heiP
    have _ : lvBufP + pmIn.lvBuf.length < 2 ^ w := hLlv ▸ hlvP
    have _ : nodeMapP + pmIn.nodeMap.length < 2 ^ w := hLnm ▸ hnmP
    have _ : qBufP + pmIn.qBuf.length < 2 ^ w := hLqb ▸ hqbP
    have _ : keysP + pmIn.keys.length < 2 ^ w := hLkeys ▸ hkeysP
    have _ : eligP + pmIn.elig.length < 2 ^ w := hLelig ▸ heligP
    have _ : ordP + pmIn.ord.length < 2 ^ w := hLord ▸ hordP
    have _ : tmpP + pmIn.ordTmp.length < 2 ^ w := hLtmp ▸ htmpP
    have _ : cntP + pmIn.cnt.length < 2 ^ w := hLcnt ▸ hcntP
    have _ : offP + pmIn.off.length < 2 ^ w := hLoff ▸ hoffP
    have _ : edgesP + pmIn.edges.length < 2 ^ w := hLed ▸ hedgesP
    have _ : nodeOutP + pmIn.nodeOut.length < 2 ^ w := hLno ▸ hnoP
    have _ : vOutP + pmIn.vOut.length < 2 ^ w := hLvO ▸ hvOP
    have _ : bdOutP + pmIn.bdOut.length < 2 ^ w := hLbdO ▸ hbdOP
    have _ : gBdOutP + pmIn.gBdOut.length < 2 ^ w := hLgbd ▸ hgbdP
    have _ : tcP + pmIn.touched.length < 2 ^ w := hLtc ▸ htcP
    have _ : moP + pmIn.mapOut.length < 2 ^ w := hLmo ▸ hmoP
    sep_step from pmIn
    wr_set hPtr1 := hPtr; wr_set S1 := S'
    wr_set q1 := q'; wr_set l2a1 := l2a'; wr_set ei1 := edgeIds'; wr_set lv1 := lvBuf'; wr_set nm1 := nodeMap'; wr_set qb1 := qBuf'
    wr_set keys1 := keys'; wr_set elig1 := elig'; wr_set ord1 := ord'; wr_set tmp1 := ordTmp'; wr_set cnt1 := cnt'
    wr_set off1 := off'; wr_set ed1 := edges'; wr_set no1 := nodeOut'; wr_set vO1 := vOut'; wr_set bdO1 := bdOut'
    wr_set gbd1 := gBdOut'; wr_set tc1 := touched'; wr_set mo1 := mapOut'
    wr_set b01 := a0'; wr_set b11 := a1'; wr_set c01 := b0'; wr_set c11 := b1'; wr_set d01 := c0'; wr_set d11 := c1'
    have hAfterM : TubrAfterMultInv I.G I.k i S1 := by assumption
    have hPoolP1 : TubrSweepPoolPost I.G I.k I.r SC S1 hPtrC hPtr1 := by assumption
    have hAd1 : I.L.AddrsOk S1 w := by assumption
    have hPool1 : MainPoolInv I (3 * (i - 1) + 1) S1 hPtr1 := mainPoolInv_step hPool (by wr_omega) hPoolP1
    sep_apply (congrArg (fun c => tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP tmpP cntP offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P c
      q1 l2a1 ei1 lv1 nm1 qb1 keys1 elig1 ord1 tmp1 cnt1 off1 ed1 no1 vO1 bdO1 gbd1 tc1 mo1
      b01 b11 c01 c11 d01 d11) hPool.caps.2.2.2.2.1)
    have htank_m : I.tankRem - (hPtrC - I.hPtr) - (hPtr1 - hPtrC) = I.tankRem - (hPtr1 - I.hPtr) := by
      have := hPool.hPtr_ge; have := hPoolP1.hPtr_ge; wr_omega
    rw [htank_m]
    sep_apply (mainScr_split_mult qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      q1 l2a1 ei1 lv1 nm1 qb1 iBC xBC vO1 bdO1 cbC mbC qLcC outC
      keys1 pvC poffC peC ord1 tmp1 cnt1 vlC accC off1 ed1 elig1
      no1 gbd1 tc1 mo1 cBC h0ToSC qArrC cBSC vOSC bdOSC
      a0C a1C zC m0C m1C n0C n1C r0C r1C r2C b01 b11 c01 c11 d01 d11).symm
    -- Step 2: compute `sI := chipS i`, `hI := chipH i`!
    have hcsI_w : chipS i < 2 ^ w := lt_of_le_of_lt (chipS_mono hi1 hik) (by have := hOk.wRT; wr_omega)
    have hchI_w : chipH i < 2 ^ w := lt_of_le_of_lt (chipH_mono hi1 hik) hchW
    have h2i_w : 2 * i < 2 ^ w := by wr_omega
    sep_step from i
    sep_step from i
    -- Step 3: Phase B (`tubrPhaseSmall`)
    sep_apply (mainScr_split_small qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      q1 l2a1 ei1 lv1 nm1 qb1 iBC xBC vO1 bdO1 cbC mbC qLcC outC
      keys1 pvC poffC peC ord1 tmp1 cnt1 vlC accC off1 ed1 elig1
      no1 gbd1 tc1 mo1 cBC h0ToSC qArrC cBSC vOSC bdOSC
      a0C a1C zC m0C m1C n0C n1C r0C r1C r2C b01 b11 c01 c11 d01 d11)
    let psIn : TubrPhaseSmallIn := ⟨I.G, I.L, S1, I.k, i, I.r, hPtr1, I.tankRem - (hPtr1 - I.hPtr),
      q1, l2a1, ei1, lv1, nm1, qb1, iBC, xBC, vO1, bdO1, cbC, mbC, qLcC, outC,
      keys1, pvC, poffC, peC, ord1, tmp1, cnt1, vlC, accC, off1, ed1, no1, gbd1, tc1, mo1⟩
    have hLq1 : q1.length = I.q.length := (by assumption : q1.length = qC.length).trans hLq
    have hLl2a1 : l2a1.length = I.l2a.length := (by assumption : l2a1.length = l2aC.length).trans hLl2a
    have hLei1 : ei1.length = I.edgeIds.length := (by assumption : ei1.length = eiC.length).trans hLei
    have hLlv1 : lv1.length = I.lvBuf.length := (by assumption : lv1.length = lvC.length).trans hLlv
    have hLnm1 : nm1.length = I.nodeMap.length := (by assumption : nm1.length = nmC.length).trans hLnm
    have hLqb1 : qb1.length = I.qBuf.length := (by assumption : qb1.length = qbC.length).trans hLqb
    have hLkeys1 : keys1.length = I.keys.length := (by assumption : keys1.length = keysC.length).trans hLkeys
    have hLelig1 : elig1.length = I.elig.length := (by assumption : elig1.length = eligC.length).trans hLelig
    have hLord1 : ord1.length = I.ord.length := (by assumption : ord1.length = ordC.length).trans hLord
    have hLtmp1 : tmp1.length = I.tmp.length := (by assumption : tmp1.length = tmpC.length).trans hLtmp
    have hLcnt1 : cnt1.length = I.cnt.length := (by assumption : cnt1.length = cntC.length).trans hLcnt
    have hLoff1 : off1.length = I.off.length := (by assumption : off1.length = offC.length).trans hLoff
    have hLed1 : ed1.length = I.edges.length := (by assumption : ed1.length = edC.length).trans hLed
    have hLno1 : no1.length = I.nodeOut.length := (by assumption : no1.length = noC.length).trans hLno
    have hLvO1 : vO1.length = I.vOut.length := (by assumption : vO1.length = vOC.length).trans hLvO
    have hLbdO1 : bdO1.length = I.bdOut.length := (by assumption : bdO1.length = bdOC.length).trans hLbdO
    have hLgbd1 : gbd1.length = I.gBdOut.length := (by assumption : gbd1.length = gbdC.length).trans hLgbd
    have hLtc1 : tc1.length = I.touched.length := (by assumption : tc1.length = tcC.length).trans hLtc
    have hLmo1 : mo1.length = I.mapOut.length := (by assumption : mo1.length = moC.length).trans hLmo
    have hPsOk : psIn.Ok w :=
      ⟨hOk.hk, hi1, hik, hOk.hnorm, hOk.hrk, hOk.hr3, hAfterM, hAd1,
       mainPoolInv_to_sweepCaps hOk hPool1 (by wr_omega),
       by rw [hLq1, hPool1.caps.1]; exact hOk.hqL, by rw [hLl2a1]; exact hOk.hl2aL,
       by rw [hLei1]; exact hOk.heiL, by rw [hLlv1]; exact hOk.hlvL,
       by rw [hLnm1]; exact hOk.hnmL, by rw [hLqb1]; exact hOk.hqbL,
       by rw [hLiB]; exact hOk.hiBufL, by rw [hLxB]; exact hOk.hxBufL,
       by rw [hLvO1, hLiB]; exact hOk.hvO_lc, by rw [hLbdO1, hLiB]; exact hOk.hbO_lc,
       by rw [hLvO1]; exact hOk.hvO_sf, by rw [hLbdO1]; exact hOk.hbO_sf,
       by rw [hLcb]; exact hOk.hcbL, hLmb, by rw [hLqLc]; exact hOk.hqLcL,
       by rw [hLout]; exact hOk.houtL, by rw [hLkeys1]; exact hOk.hkeysL,
       by rw [hLpv]; exact hOk.hpvL, by rw [hLpoff]; exact hOk.hpoffL,
       by rw [hLpe]; exact hOk.hpeL, by rw [hLord1]; exact hOk.hordL,
       by rw [hLtmp1]; exact hOk.htmpL, by rw [hLcnt1]; exact hOk.hcntL,
       by rw [hLvl]; exact hOk.hvlL, by rw [hLacc]; exact hOk.haccL,
       by rw [hLoff1]; exact hOk.hoffL, by rw [hLed1]; exact hOk.hedgesL,
       by rw [hLno1]; exact hOk.hnoL, by dsimp only [psIn]; rw [hLgbd1]; have := hOk.hgbdL; wr_omega,
       by dsimp only [psIn]; rw [hLtc1]; have := hOk.htcL; wr_omega,
       by rw [hLmo1]; exact (le_max_left _ _).trans hOk.hmoL,
       by dsimp only [psIn]
          have h1 : 12 * (max I.r I.k + 1) * I.G.edges.card ≤ 18 * (max I.r I.k + 1) * I.G.edges.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
          have := hOk.wSZ; wr_omega, by rw [hLiB]; exact hOk.wIBuf,
       by rw [hLout]; exact hOk.wOut, hOk.wRT, hOk.wM, hOk.wMk, hOk.wP, hOk.w28⟩
    sep_apply (congrArg (fun c => tubrPhaseSmallScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP
      nodeOutP gBdOutP tcP moP ohP o2P om2P c I.G.edges.card I.k
      q1 l2a1 ei1 lv1 nm1 qb1 iBC xBC vO1 bdO1 cbC mbC qLcC outC
      keys1 pvC poffC peC ord1 tmp1 cnt1 vlC accC off1 ed1
      no1 gbd1 tc1 mo1 a0C a1C zC m0C m1C n0C n1C b01 b11 c01 c11 d01 d11) hPool1.caps.2.2.2.2.1.symm)
    have hgm_ps : gMarkBufP + S1.hg.capV < 2 ^ w := by rw [hPool1.caps.2.2.2.2.1]; exact hgmP
    have _ : qP + psIn.q.length < 2 ^ w := hLq1 ▸ hqP
    have _ : l2aP + psIn.l2a.length < 2 ^ w := hLl2a1 ▸ hl2aP
    have _ : edgeIdsP + psIn.edgeIds.length < 2 ^ w := hLei1 ▸ heiP
    have _ : lvBufP + psIn.lvBuf.length < 2 ^ w := hLlv1 ▸ hlvP
    have _ : nodeMapP + psIn.nodeMap.length < 2 ^ w := hLnm1 ▸ hnmP
    have _ : qBufP + psIn.qBuf.length < 2 ^ w := hLqb1 ▸ hqbP
    have _ : iP + psIn.iBuf.length < 2 ^ w := hLiB ▸ hiP
    have _ : xP + psIn.xBuf.length < 2 ^ w := hLxB ▸ hxP
    have _ : vOutP + psIn.vOut.length < 2 ^ w := hLvO1 ▸ hvOP
    have _ : bdOutP + psIn.bdOut.length < 2 ^ w := hLbdO1 ▸ hbdOP
    have _ : qLcP + psIn.qb.length < 2 ^ w := hLqLc ▸ hqLcP
    have _ : outP + psIn.out.length < 2 ^ w := hLout ▸ houtP
    have _ : keysP + psIn.keys.length < 2 ^ w := hLkeys1 ▸ hkeysP
    have _ : pVertsP + psIn.pVerts.length < 2 ^ w := hLpv ▸ hpvP
    have _ : pOffP + psIn.pOff.length < 2 ^ w := hLpoff ▸ hpoffP
    have _ : pEdgesP + psIn.pEdges.length < 2 ^ w := hLpe ▸ hpeP
    have _ : ordP + psIn.ord.length < 2 ^ w := hLord1 ▸ hordP
    have _ : tmpP + psIn.tmp.length < 2 ^ w := hLtmp1 ▸ htmpP
    have _ : cntP + psIn.cnt.length < 2 ^ w := hLcnt1 ▸ hcntP
    have _ : vListP + psIn.vList.length < 2 ^ w := hLvl ▸ hvlP
    have _ : accBufP + psIn.accBuf.length < 2 ^ w := hLacc ▸ haccP
    have _ : offP + psIn.off.length < 2 ^ w := hLoff1 ▸ hoffP
    have _ : edgesP + psIn.edges.length < 2 ^ w := hLed1 ▸ hedgesP
    have _ : nodeOutP + psIn.nodeOut.length < 2 ^ w := hLno1 ▸ hnoP
    have _ : gBdOutP + psIn.gBdOut.length < 2 ^ w := hLgbd1 ▸ hgbdP
    have _ : tcP + psIn.touched.length < 2 ^ w := hLtc1 ▸ htcP
    have _ : moP + psIn.mapOut.length < 2 ^ w := hLmo1 ▸ hmoP
    sep_step from psIn
    wr_set hPtr2 := hPtr_1; wr_set S2 := S'_1
    wr_set q2 := q'_1; wr_set l2a2 := l2a'_1; wr_set ei2 := edgeIds'_1; wr_set lv2 := lvBuf'_1; wr_set nm2 := nodeMap'_1; wr_set qb2 := qBuf'_1
    wr_set iB2 := iBuf'; wr_set xB2 := xBuf'; wr_set vO2 := vOut'_1; wr_set bdO2 := bdOut'_1
    wr_set cb2 := cb'; wr_set mb2 := mb'; wr_set qLc2 := qb'; wr_set out2 := out'
    wr_set keys2 := keys'_1; wr_set pv2 := pVerts'; wr_set poff2 := pOff'; wr_set pe2 := pEdges'
    wr_set ord2 := ord'_1; wr_set tmp2 := tmp'; wr_set cnt2 := cnt'_1; wr_set vl2 := vList'; wr_set acc2 := accBuf'
    wr_set off2 := off'_1; wr_set ed2 := edges'_1; wr_set no2 := nodeOut'_1; wr_set gbd2 := gBdOut'_1; wr_set tc2 := touched'_1; wr_set mo2 := mapOut'_1
    wr_set a02 := a0'_1; wr_set a12 := a1'_1; wr_set z2 := z'; wr_set m02 := m0'; wr_set m12 := m1'; wr_set n02 := n0'; wr_set n12 := n1'
    wr_set b02 := b0'_1; wr_set b12 := b1'_1; wr_set c02 := c0'_1; wr_set c12 := c1'_1; wr_set d02 := d0'; wr_set d12 := d1'
    have hAfterS : TubrAfterSmallInv I.G I.k i S2 := by assumption
    have hPoolP2 : TubrSweepPoolPost I.G I.k I.r S1 S2 hPtr1 hPtr2 := by assumption
    have hAd2 : I.L.AddrsOk S2 w := by assumption
    have hPool2 : MainPoolInv I (3 * (i - 1) + 2) S2 hPtr2 := mainPoolInv_step hPool1 (by wr_omega) hPoolP2
    sep_apply (congrArg (fun c => tubrPhaseSmallScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP
      nodeOutP gBdOutP tcP moP ohP o2P om2P c I.G.edges.card I.k
      q2 l2a2 ei2 lv2 nm2 qb2 iB2 xB2 vO2 bdO2 cb2 mb2 qLc2 out2
      keys2 pv2 poff2 pe2 ord2 tmp2 cnt2 vl2 acc2 off2 ed2
      no2 gbd2 tc2 mo2 a02 a12 z2 m02 m12 n02 n12 b02 b12 c02 c12 d02 d12) hPool1.caps.2.2.2.2.1)
    have htank_s : I.tankRem - (hPtr1 - I.hPtr) - (hPtr2 - hPtr1) = I.tankRem - (hPtr2 - I.hPtr) := by
      have := hPool1.hPtr_ge; have := hPoolP2.hPtr_ge; wr_omega
    rw [htank_s]
    sep_apply (mainScr_split_small qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      q2 l2a2 ei2 lv2 nm2 qb2 iB2 xB2 vO2 bdO2 cb2 mb2 qLc2 out2
      keys2 pv2 poff2 pe2 ord2 tmp2 cnt2 vl2 acc2 off2 ed2 elig1
      no2 gbd2 tc2 mo2 cBC h0ToSC qArrC cBSC vOSC bdOSC
      a02 a12 z2 m02 m12 n02 n12 r0C r1C r2C b02 b12 c02 c12 d02 d12).symm
    -- Step 4: Phase C (`tubrPhaseBig`)
    sep_apply (mainScr_split_big qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      q2 l2a2 ei2 lv2 nm2 qb2 iB2 xB2 vO2 bdO2 cb2 mb2 qLc2 out2
      keys2 pv2 poff2 pe2 ord2 tmp2 cnt2 vl2 acc2 off2 ed2 elig1
      no2 gbd2 tc2 mo2 cBC h0ToSC qArrC cBSC vOSC bdOSC
      a02 a12 z2 m02 m12 n02 n12 r0C r1C r2C b02 b12 c02 c12 d02 d12)
    let pbIn : TubrPhaseBigIn := ⟨I.G, I.L, S2, I.k, i, I.r, hPtr2, I.tankRem - (hPtr2 - I.hPtr),
      q2, l2a2, ei2, lv2, nm2, qb2, iB2, xB2, vO2, bdO2, cb2, mb2, qLc2, out2, cBC,
      h0ToSC, qArrC, cBSC, vOSC, bdOSC, gbd2, tc2, mo2⟩
    have hLq2 : q2.length = I.q.length := (by assumption : q2.length = q1.length).trans hLq1
    have hLl2a2 : l2a2.length = I.l2a.length := (by assumption : l2a2.length = l2a1.length).trans hLl2a1
    have hLei2 : ei2.length = I.edgeIds.length := (by assumption : ei2.length = ei1.length).trans hLei1
    have hLlv2 : lv2.length = I.lvBuf.length := (by assumption : lv2.length = lv1.length).trans hLlv1
    have hLnm2 : nm2.length = I.nodeMap.length := (by assumption : nm2.length = nm1.length).trans hLnm1
    have hLqb2 : qb2.length = I.qBuf.length := (by assumption : qb2.length = qb1.length).trans hLqb1
    have hLiB2 : iB2.length = I.iBuf.length := (by assumption : iB2.length = iBC.length).trans hLiB
    have hLxB2 : xB2.length = I.xBuf.length := (by assumption : xB2.length = xBC.length).trans hLxB
    have hLvO2 : vO2.length = I.vOut.length := (by assumption : vO2.length = vO1.length).trans hLvO1
    have hLbdO2 : bdO2.length = I.bdOut.length := (by assumption : bdO2.length = bdO1.length).trans hLbdO1
    have hLcb2 : cb2.length = I.cb.length := (by assumption : cb2.length = cbC.length).trans hLcb
    have hLmb2 : mb2.length = 4 := by assumption
    have hLqLc2 : qLc2.length = I.qb.length := (by assumption : qLc2.length = qLcC.length).trans hLqLc
    have hLout2 : out2.length = I.out.length := (by assumption : out2.length = outC.length).trans hLout
    have hLkeys2 : keys2.length = I.keys.length := (by assumption : keys2.length = keys1.length).trans hLkeys1
    have hLpv2 : pv2.length = I.pVerts.length := (by assumption : pv2.length = pvC.length).trans hLpv
    have hLpoff2 : poff2.length = I.pOff.length := (by assumption : poff2.length = poffC.length).trans hLpoff
    have hLpe2 : pe2.length = I.pEdges.length := (by assumption : pe2.length = peC.length).trans hLpe
    have hLord2 : ord2.length = I.ord.length := (by assumption : ord2.length = ord1.length).trans hLord1
    have hLtmp2 : tmp2.length = I.tmp.length := (by assumption : tmp2.length = tmp1.length).trans hLtmp1
    have hLcnt2 : cnt2.length = I.cnt.length := (by assumption : cnt2.length = cnt1.length).trans hLcnt1
    have hLvl2 : vl2.length = I.vList.length := (by assumption : vl2.length = vlC.length).trans hLvl
    have hLacc2 : acc2.length = I.accBuf.length := (by assumption : acc2.length = accC.length).trans hLacc
    have hLoff2 : off2.length = I.off.length := (by assumption : off2.length = off1.length).trans hLoff1
    have hLed2 : ed2.length = I.edges.length := (by assumption : ed2.length = ed1.length).trans hLed1
    have hLno2 : no2.length = I.nodeOut.length := (by assumption : no2.length = no1.length).trans hLno1
    have hLgbd2 : gbd2.length = I.gBdOut.length := (by assumption : gbd2.length = gbd1.length).trans hLgbd1
    have hLtc2 : tc2.length = I.touched.length := (by assumption : tc2.length = tc1.length).trans hLtc1
    have hLmo2 : mo2.length = I.mapOut.length := (by assumption : mo2.length = mo1.length).trans hLmo1
    have hPbOk : pbIn.Ok w :=
      ⟨hOk.hk, hi1, hik, hOk.hnorm, hOk.hrk, hOk.hr3, hAfterS, hAd2,
       mainPoolInv_to_sweepCaps hOk hPool2 (by wr_omega),
       by rw [hLq2, hPool2.caps.1]; exact hOk.hqL, by rw [hLl2a2]; exact hOk.hl2aL,
       by rw [hLei2]; exact hOk.heiL, by rw [hLlv2]; exact hOk.hlvL,
       by rw [hLnm2]; exact hOk.hnmL, by rw [hLqb2]; exact hOk.hqbL,
       by rw [hLiB2]; exact hOk.hiBufL, by rw [hLxB2]; exact hOk.hxBufL,
       by rw [hLvO2, hLiB2]; exact hOk.hvO_lc, by rw [hLbdO2, hLiB2]; exact hOk.hbO_lc,
       by rw [hLcb2]; exact hOk.hcbL, hLmb2, by rw [hLqLc2]; exact hOk.hqLcL,
       by rw [hLout2]; exact hOk.houtL, by rw [hLcB]; exact hOk.hcBufL,
       by rw [hLcBS]; exact hOk.hcBufSL, by rw [hLh0ToS]; exact hOk.hh0ToSL,
       by rw [hLqArr]; exact hOk.hqArrL, by rw [hLvOS]; exact hOk.hvOSL,
       by rw [hLbdOS]; exact hOk.hbOSL, by rw [hLgbd2]; exact hOk.hgbdL,
       by rw [hLtc2]; exact hOk.htcL, by rw [hLmo2]; exact (le_max_right _ _).trans hOk.hmoL,
       hOk.wSZ, by rw [hLiB2]; exact hOk.wIBuf, by rw [hLout2]; exact hOk.wOut,
       by dsimp only [pbIn]; have := hOk.wRT; wr_omega, hOk.wDS, hOk.w28⟩
    sep_apply (congrArg (fun c => tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P c I.G.edges.card I.k
      q2 l2a2 ei2 lv2 nm2 qb2 iB2 xB2 vO2 bdO2 cb2 mb2 qLc2 out2 cBC
      h0ToSC qArrC cBSC vOSC bdOSC gbd2 tc2 mo2 a02 a12 z2 r0C r1C r2C b02 b12 c02 c12 d02 d12) hPool2.caps.2.2.2.2.1.symm)
    have hgm_pb : gMarkBufP + S2.hg.capV < 2 ^ w := by rw [hPool2.caps.2.2.2.2.1]; exact hgmP
    have _ : qP + pbIn.q.length < 2 ^ w := hLq2 ▸ hqP
    have _ : l2aP + pbIn.l2a.length < 2 ^ w := hLl2a2 ▸ hl2aP
    have _ : edgeIdsP + pbIn.edgeIds.length < 2 ^ w := hLei2 ▸ heiP
    have _ : lvBufP + pbIn.lvBuf.length < 2 ^ w := hLlv2 ▸ hlvP
    have _ : nodeMapP + pbIn.nodeMap.length < 2 ^ w := hLnm2 ▸ hnmP
    have _ : qBufP + pbIn.qBuf.length < 2 ^ w := hLqb2 ▸ hqbP
    have _ : iP + pbIn.iBuf.length < 2 ^ w := hLiB2 ▸ hiP
    have _ : xP + pbIn.xBuf.length < 2 ^ w := hLxB2 ▸ hxP
    have _ : vOutP + pbIn.vOut.length < 2 ^ w := hLvO2 ▸ hvOP
    have _ : bdOutP + pbIn.bdOut.length < 2 ^ w := hLbdO2 ▸ hbdOP
    have _ : qLcP + pbIn.qb.length < 2 ^ w := hLqLc2 ▸ hqLcP
    have _ : outP + pbIn.out.length < 2 ^ w := hLout2 ▸ houtP
    have _ : cBufP + pbIn.cBuf.length < 2 ^ w := hLcB ▸ hcBufP
    have _ : h0ToSP + pbIn.h0ToS.length < 2 ^ w := hLh0ToS ▸ hh0ToSP
    have _ : qArrP + pbIn.qArr.length < 2 ^ w := hLqArr ▸ hqArrP
    have _ : cBufSP + pbIn.cBufS.length < 2 ^ w := hLcBS ▸ hcBufSP
    have _ : vOutSP + pbIn.vOutS.length < 2 ^ w := hLvOS ▸ hvOSP
    have _ : bdOutSP + pbIn.bdOutS.length < 2 ^ w := hLbdOS ▸ hbdOSP
    have _ : gBdOutP + pbIn.gBdOut.length < 2 ^ w := hLgbd2 ▸ hgbdP
    have _ : tcP + pbIn.touched.length < 2 ^ w := hLtc2 ▸ htcP
    have _ : moP + pbIn.mapOut.length < 2 ^ w := hLmo2 ▸ hmoP
    sep_step from pbIn
    wr_set hPtr3 := hPtr_2; wr_set S3 := S'_2
    wr_set q3 := q'_2; wr_set l2a3 := l2a'_2; wr_set ei3 := edgeIds'_2; wr_set lv3 := lvBuf'_2; wr_set nm3 := nodeMap'_2; wr_set qb3 := qBuf'_2
    wr_set iB3 := iBuf'_1; wr_set xB3 := xBuf'_1; wr_set vO3 := vOut'_2; wr_set bdO3 := bdOut'_2
    wr_set cb3 := cb'_1; wr_set mb3 := mb'_1; wr_set qLc3 := qb'_1; wr_set out3 := out'_1; wr_set cB3 := cBuf'
    wr_set h0ToS3 := h0ToS'; wr_set qArr3 := qArr'; wr_set cBS3 := cBufS'; wr_set vOS3 := vOutS'; wr_set bdOS3 := bdOutS'
    wr_set gbd3 := gBdOut'_2; wr_set tc3 := touched'_2; wr_set mo3 := mapOut'_2
    wr_set a03 := a0'_2; wr_set a13 := a1'_2; wr_set z3 := z'_1; wr_set r03 := r0'; wr_set r13 := r1'; wr_set r23 := r2'
    wr_set b03 := b0'_2; wr_set b13 := b1'_2; wr_set c03 := c0'_2; wr_set c13 := c1'_2; wr_set d03 := d0'_1; wr_set d13 := d1'_1
    have hStage3 : TubrStageInv I.G I.k i S3 := by assumption
    have hPoolP3 : TubrSweepPoolPost I.G I.k I.r S2 S3 hPtr2 hPtr3 := by assumption
    have hAd3 : I.L.AddrsOk S3 w := by assumption
    have hPool3 : MainPoolInv I (3 * (i + 1 - 1)) S3 hPtr3 := by
      rw [show 3 * (i + 1 - 1) = (3 * (i - 1) + 2) + 1 by wr_omega]
      exact mainPoolInv_step hPool2 (by wr_omega) hPoolP3
    sep_apply (congrArg (fun c => tubrPhaseBigScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP cBufP resP
      h0ToSP qArrP cBufSP vOutSP bdOutSP gBdOutP tcP moP ohP o2P om2P c I.G.edges.card I.k
      q3 l2a3 ei3 lv3 nm3 qb3 iB3 xB3 vO3 bdO3 cb3 mb3 qLc3 out3 cB3
      h0ToS3 qArr3 cBS3 vOS3 bdOS3 gbd3 tc3 mo3 a03 a13 z3 r03 r13 r23 b03 b13 c03 c13 d03 d13) hPool2.caps.2.2.2.2.1)
    have htank_b : I.tankRem - (hPtr2 - I.hPtr) - (hPtr3 - hPtr2) = I.tankRem - (hPtr3 - I.hPtr) := by
      have := hPool2.hPtr_ge; have := hPoolP3.hPtr_ge; wr_omega
    rw [htank_b]
    sep_apply (mainScr_split_big qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP
      I.S0.hg.capV I.G.edges.card I.k
      q3 l2a3 ei3 lv3 nm3 qb3 iB3 xB3 vO3 bdO3 cb3 mb3 qLc3 out3
      keys2 pv2 poff2 pe2 ord2 tmp2 cnt2 vl2 acc2 off2 ed2 elig1
      no2 gbd3 tc3 mo3 cB3 h0ToS3 qArr3 cBS3 vOS3 bdOS3
      a03 a13 z3 m02 m12 n02 n12 r03 r13 r23 b03 b13 c03 c13 d03 d13).symm
    have hi1W : i + 1 < 2 ^ w := by wr_omega
    sep_step -- i := i + 1
    · have hsm := tubrPhaseSmallCost_mono (mE := I.G.edges.card) (r := I.r) hi1 hik
      have hbg := tubrPhaseBigCost_mono (mE := I.G.edges.card) (r := I.r) hi1 hik
      have hiter : tubrMainIterCost I.G.edges.card I.k I.r =
          tubrPhaseMultCost I.G.edges.card I.k I.r +
          tubrPhaseSmallCost I.G.edges.card I.k I.k I.r +
          tubrPhaseBigCost I.G.edges.card I.k I.k I.r + 100 * I.k + 300 := rfl
      dsimp only [pmIn, psIn, pbIn]
      have h1 : (I.k + 1 - i : ℕ) = (I.k + 1 - (i + 1) : ℕ) + 1 := by wr_omega
      have h2 : ((I.k + 1 - i : ℕ) : ℤ) = (I.k : ℤ) + 1 - (i : ℤ) := by wr_omega
      have h3 : ((I.k + 1 - (i + 1) : ℕ) : ℤ) = (I.k : ℤ) + 1 - ((i : ℤ) + 1) := by wr_omega
      have hmulZ : ((I.k + 1 - i : ℕ) : ℤ) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) =
          ((I.k + 1 - (i + 1) : ℕ) : ℤ) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) +
          (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) := by
        rw [h1]; push_cast; ring
      have hmulZ' : ((I.k : ℤ) + 1 - (i : ℤ)) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) =
          ((I.k : ℤ) + 1 - ((i : ℤ) + 1)) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) +
          (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) := by ring
      have hiterZ : (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) =
          (tubrPhaseMultCost I.G.edges.card I.k I.r : ℤ) +
          (tubrPhaseSmallCost I.G.edges.card I.k I.k I.r : ℤ) +
          (tubrPhaseBigCost I.G.edges.card I.k I.k I.r : ℤ) + 100 * (I.k : ℤ) + 300 := by
        exact_mod_cast hiter
      have hsmZ : (tubrPhaseSmallCost I.G.edges.card i I.k I.r : ℤ) ≤
          (tubrPhaseSmallCost I.G.edges.card I.k I.k I.r : ℤ) := by exact_mod_cast hsm
      have hbgZ : (tubrPhaseBigCost I.G.edges.card i I.k I.r : ℤ) ≤
          (tubrPhaseBigCost I.G.edges.card I.k I.k I.r : ℤ) := by exact_mod_cast hbg
      have hikZ : (i : ℤ) ≤ (I.k : ℤ) := by exact_mod_cast hik
      push_cast
      wr_linarith
    · refine ⟨⟨by wr_omega, by wr_omega, by simpa using hStage3, hAd3, hPool3,
        (by assumption : q3.length = q2.length).trans hLq2,
        (by assumption : l2a3.length = l2a2.length).trans hLl2a2,
        (by assumption : ei3.length = ei2.length).trans hLei2,
        (by assumption : lv3.length = lv2.length).trans hLlv2,
        (by assumption : nm3.length = nm2.length).trans hLnm2,
        (by assumption : qb3.length = qb2.length).trans hLqb2,
        (by assumption : iB3.length = iB2.length).trans hLiB2,
        (by assumption : xB3.length = xB2.length).trans hLxB2,
        (by assumption : vO3.length = vO2.length).trans hLvO2,
        (by assumption : bdO3.length = bdO2.length).trans hLbdO2,
        (by assumption : cb3.length = cb2.length).trans hLcb2,
        by assumption,
        (by assumption : qLc3.length = qLc2.length).trans hLqLc2,
        (by assumption : out3.length = out2.length).trans hLout2,
        hLkeys2, hLpv2, hLpoff2, hLpe2, hLord2, hLtmp2, hLcnt2, hLvl2, hLacc2, hLoff2, hLed2, hLelig1,
        hLno2,
        (by assumption : gbd3.length = gbd2.length).trans hLgbd2,
        (by assumption : tc3.length = tc2.length).trans hLtc2,
        (by assumption : mo3.length = mo2.length).trans hLmo2,
        (by assumption : cB3.length = cBC.length).trans hLcB,
        (by assumption : h0ToS3.length = h0ToSC.length).trans hLh0ToS,
        (by assumption : qArr3.length = qArrC.length).trans hLqArr,
        (by assumption : cBS3.length = cBSC.length).trans hLcBS,
        (by assumption : vOS3.length = vOSC.length).trans hLvOS,
        (by assumption : bdOS3.length = bdOSC.length).trans hLbdOS⟩⟩
  · -- Loop exit (`i = k + 1`): apply `tubrStageK_to_done`!
    obtain ⟨hi1, hi_le, hStage, hAdC, hPool, _⟩ := hinv.val
    have hik1 : i = I.k + 1 := by wr_omega
    subst hik1
    have hDone : TubrDone I.G I.k SC := tubrStageK_to_done hOk.hk (by simpa using hStage)
    have hPoolDone : MainPoolInv I (3 * I.k) SC hPtrC := by simpa using hPool
    have hhPtr_ge := hPool.hPtr_ge
    have hhPtr_le : hPtrC ≤ I.hPtr + 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card) := by
      simpa using hPool.hPtr_le
    sep_run
  · unfold tubrMainCost; push_cast; wr_linarith
  · refine ⟨⟨le_rfl, by have := hOk.hk; wr_omega, tubrPre_to_stage0 hOk.hPre, hOk.hAd,
      ⟨Nat.zero_le _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
       by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
       fun _ _ => by simp, le_rfl, by simp⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hOk.hmbL, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## Asymptotic `k^{O(k(k + r))} · (|E(G)| + 1)` bound (`MeetsO`) -/

/-- Closed-form `k^{O(k(k + r))}` factor bounding `tubrMainCost mE k r / (mE + 1)`.
Since `chipH k = 2 · k^{2k}`, `(chipH k + 2)^{2k + 4 max r k + 6} = k^{O(k(k + r))}`
(and `k^{O(k²)}` for `r ≤ 2`). -/
def tubrMainFactor (k r : ℕ) : ℕ :=
  (chipH k + 2) ^ (2 * k + 4 * max r k + 6)

/-- Explicit constant domination: `tubrMainCost mE k r ≤ 10 ^ 7 * tubrMainFactor k r * (mE + 1)`. -/
theorem tubrMainCost_le_factor {mE k r : ℕ} :
    tubrMainCost mE k r ≤ 10 ^ 7 * tubrMainFactor k r * (mE + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold tubrMainCost tubrMainFactor
    have h1 : 1 ≤ (chipH 0 + 2) ^ (2 * 0 + 4 * max r 0 + 6) := Nat.one_le_pow _ _ (by wr_omega)
    have h2 : 10 ^ 7 * 1 * 1 ≤ 10 ^ 7 * (chipH 0 + 2) ^ (2 * 0 + 4 * max r 0 + 6) * (mE + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.succ_pos mE)
    wr_omega
  wr_set h := chipH k
  wr_set rE := max r k
  have hh2 : 2 ≤ h := by
    dsimp only [h]; unfold chipH chipU; simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
    have := Nat.one_le_pow (2 * k) k hk; wr_omega
  have hkh : k ≤ h + 2 := by
    have h1 : k ≤ k ^ (2 * k) := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ (2 * k) := Nat.pow_le_pow_right hk (by wr_omega)
    dsimp only [h]; unfold chipH chipU; simp only [show k ≠ 0 by wr_omega, ↓reduceIte]; wr_omega
  have hpow_ge1 : ∀ e, 1 ≤ (h + 2) ^ e := fun e => Nat.one_le_pow e (h + 2) (by wr_omega)
  have hpow_mono : ∀ {a b}, a ≤ b → (h + 2) ^ a ≤ (h + 2) ^ b := fun hab =>
    Nat.pow_le_pow_right (by wr_omega) hab
  have hrE_le : rE + 1 ≤ (h + 2) ^ rE := by
    have hpow : ∀ n, n + 1 ≤ 4 ^ n := fun n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ]; wr_omega
    exact (hpow rE).trans (Nat.pow_le_pow_left (by wr_omega) rE)
  have hB_le : tubrEnumEdgeBound h k ≤ 2 * (h + 2) ^ (k + 1) := le_rfl
  have hT_le : tubrEnumT h rE ≤ 3 * (h + 2) ^ rE :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by wr_omega) rE)
  wr_set U := (h + 2) ^ (k + 3 * rE + 4)
  have hU1 : 1 ≤ U := hpow_ge1 _
  have hlc_le : lcChipBound 1 0 h (k - 1) rE 3 ≤ 6 * U := by
    unfold lcChipBound
    have hexp : (k - 1 + 1 - 0) + rE + 2 = k + rE + 2 := by wr_omega
    rw [hexp]
    have h1 : (1 + 1) * (rE + 1) ≤ 2 * U := by
      calc (1 + 1) * (rE + 1) ≤ 2 * (h + 2) ^ rE := Nat.mul_le_mul_left 2 hrE_le
        _ ≤ 2 * U := Nat.mul_le_mul_left 2 (hpow_mono (by wr_omega))
    have h2 : (rE + 1) ^ 2 * (k - 1 + 1) ≤ (h + 2) ^ (2 * rE + 1) := by
      have ha : (rE + 1) ^ 2 ≤ ((h + 2) ^ rE) ^ 2 := Nat.pow_le_pow_left hrE_le 2
      have hb : ((h + 2) ^ rE) ^ 2 = (h + 2) ^ (2 * rE) := by rw [← pow_mul, Nat.mul_comm]
      have hc : k - 1 + 1 ≤ h + 2 := by wr_omega
      calc (rE + 1) ^ 2 * (k - 1 + 1)
          ≤ (h + 2) ^ (2 * rE) * (h + 2) := Nat.mul_le_mul (hb ▸ ha) hc
        _ = (h + 2) ^ (2 * rE + 1) := (pow_succ _ _).symm
    have h3 : (3 + 1) * (h + 2) ^ (k + rE + 2) * (rE + 1) ^ 2 * (k - 1 + 1) ≤ 4 * U := by
      calc (3 + 1) * (h + 2) ^ (k + rE + 2) * (rE + 1) ^ 2 * (k - 1 + 1)
          = 4 * ((h + 2) ^ (k + rE + 2) * ((rE + 1) ^ 2 * (k - 1 + 1))) := by ring
        _ ≤ 4 * ((h + 2) ^ (k + rE + 2) * (h + 2) ^ (2 * rE + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ h2)
        _ = 4 * (h + 2) ^ (k + 3 * rE + 3) := by rw [← pow_add]; congr 2; wr_omega
        _ ≤ 4 * U := Nat.mul_le_mul_left 4 (hpow_mono (by wr_omega))
    wr_omega
  have hk2_le : k * k ≤ (h + 2) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hkh hkh
  have hrT_le : (rE + 1) * tubrEnumT h rE ≤ 3 * (h + 2) ^ (2 * rE) := by
    calc (rE + 1) * tubrEnumT h rE
        ≤ (h + 2) ^ rE * (3 * (h + 2) ^ rE) := Nat.mul_le_mul hrE_le hT_le
      _ = 3 * ((h + 2) ^ rE * (h + 2) ^ rE) := by ring
      _ = 3 * (h + 2) ^ (2 * rE) := by rw [← pow_add, Nat.two_mul]
  have hfltB_le : tubrFilterStepCost k rE (tubrEnumT h rE) * tubrEnumEdgeBound h k ≤ 8000 * U := by
    have hflt : tubrFilterStepCost k rE (tubrEnumT h rE) ≤ 4000 * (h + 2) ^ (2 * rE + 2) := by
      unfold tubrFilterStepCost
      have h1 : 60 * k * k ≤ 60 * (h + 2) ^ (2 * rE + 2) := by
        calc 60 * k * k = 60 * (k * k) := by ring
          _ ≤ 60 * (h + 2) ^ 2 := Nat.mul_le_mul_left 60 hk2_le
          _ ≤ 60 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 60 (hpow_mono (by wr_omega))
      have h2 : 150 * k ≤ 150 * (h + 2) ^ (2 * rE + 2) := by
        calc 150 * k ≤ 150 * (h + 2) ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left 150 hkh
          _ ≤ 150 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 150 (hpow_mono (by wr_omega))
      have h3 : 700 * (rE + 1) * tubrEnumT h rE ≤ 2100 * (h + 2) ^ (2 * rE + 2) := by
        calc 700 * (rE + 1) * tubrEnumT h rE = 700 * ((rE + 1) * tubrEnumT h rE) := by ring
          _ ≤ 700 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 700 hrT_le
          _ = 2100 * (h + 2) ^ (2 * rE) := by ring
          _ ≤ 2100 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 2100 (hpow_mono (by wr_omega))
      have h4 := hpow_ge1 (2 * rE + 2)
      wr_omega
    calc tubrFilterStepCost k rE (tubrEnumT h rE) * tubrEnumEdgeBound h k
        ≤ (4000 * (h + 2) ^ (2 * rE + 2)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hflt hB_le
      _ = 8000 * ((h + 2) ^ (2 * rE + 2) * (h + 2) ^ (k + 1)) := by ring
      _ = 8000 * (h + 2) ^ (k + 2 * rE + 3) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 8000 * U := Nat.mul_le_mul_left 8000 (hpow_mono (by wr_omega))
  have hpackB_le : (tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400) * tubrEnumEdgeBound h k ≤ 5000 * U := by
    have hp1 : tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400 ≤ 2500 * (h + 2) ^ (2 * rE + 1) := by
      unfold tubrPackRunStepCost
      have ha : (160 * rE + 300) * tubrEnumT h rE ≤ 900 * (h + 2) ^ (2 * rE + 1) := by
        calc (160 * rE + 300) * tubrEnumT h rE
            ≤ (300 * (rE + 1)) * tubrEnumT h rE := Nat.mul_le_mul_right _ (by wr_omega)
          _ = 300 * ((rE + 1) * tubrEnumT h rE) := by ring
          _ ≤ 300 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 300 hrT_le
          _ = 900 * (h + 2) ^ (2 * rE) := by ring
          _ ≤ 900 * (h + 2) ^ (2 * rE + 1) := Nat.mul_le_mul_left 900 (hpow_mono (by wr_omega))
      have hb : 90 * k ≤ 90 * (h + 2) ^ (2 * rE + 1) := by
        calc 90 * k ≤ 90 * (h + 2) ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left 90 hkh
          _ ≤ 90 * (h + 2) ^ (2 * rE + 1) := Nat.mul_le_mul_left 90 (hpow_mono (by wr_omega))
      have hc := hpow_ge1 (2 * rE + 1)
      wr_omega
    calc (tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400) * tubrEnumEdgeBound h k
        ≤ (2500 * (h + 2) ^ (2 * rE + 1)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hp1 hB_le
      _ = 5000 * ((h + 2) ^ (2 * rE + 1) * (h + 2) ^ (k + 1)) := by ring
      _ = 5000 * (h + 2) ^ (k + 2 * rE + 2) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 5000 * U := Nat.mul_le_mul_left 5000 (hpow_mono (by wr_omega))
  have hscB_le : tubrBigScanStepCost rE (tubrEnumT h rE) * tubrEnumEdgeBound h k ≤ 8000 * U := by
    have hsc : tubrBigScanStepCost rE (tubrEnumT h rE) ≤ 4000 * (h + 2) ^ (2 * rE) := by
      unfold tubrBigScanStepCost
      have ha : 700 * (rE + 1) * tubrEnumT h rE ≤ 2100 * (h + 2) ^ (2 * rE) := by
        calc 700 * (rE + 1) * tubrEnumT h rE = 700 * ((rE + 1) * tubrEnumT h rE) := by ring
          _ ≤ 700 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 700 hrT_le
          _ = 2100 * (h + 2) ^ (2 * rE) := by ring
      have hb := hpow_ge1 (2 * rE)
      wr_omega
    calc tubrBigScanStepCost rE (tubrEnumT h rE) * tubrEnumEdgeBound h k
        ≤ (4000 * (h + 2) ^ (2 * rE)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hsc hB_le
      _ = 8000 * ((h + 2) ^ (2 * rE) * (h + 2) ^ (k + 1)) := by ring
      _ = 8000 * (h + 2) ^ (k + 2 * rE + 1) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 8000 * U := Nat.mul_le_mul_left 8000 (hpow_mono (by wr_omega))
  have hB1_le : (150 * tubrEnumEdgeBound h k + 600) * (k + 1) ≤ 2000 * U := by
    have h1 : 150 * tubrEnumEdgeBound h k + 600 ≤ 900 * (h + 2) ^ (k + 1) := by
      have := hpow_ge1 (k + 1); wr_omega
    have h2 : k + 1 ≤ 2 * (h + 2) := by wr_omega
    calc (150 * tubrEnumEdgeBound h k + 600) * (k + 1)
        ≤ (900 * (h + 2) ^ (k + 1)) * (2 * (h + 2)) := Nat.mul_le_mul h1 h2
      _ = 1800 * ((h + 2) ^ (k + 1) * (h + 2)) := by ring
      _ = 1800 * (h + 2) ^ (k + 2) := by rw [← pow_succ]
      _ ≤ 2000 * U := Nat.mul_le_mul (by wr_omega) (hpow_mono (by wr_omega))
  have hrE_U : rE + 1 ≤ U := hrE_le.trans (hpow_mono (by wr_omega))
  have hk_U : k ≤ U := hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ k + 3 * rE + 4 by wr_omega))
  have hk2_U : k * k ≤ U := hk2_le.trans (hpow_mono (by wr_omega))
  have hMultU : tubrPhaseMultUnit k r ≤ 30000 * U := by
    unfold tubrPhaseMultUnit; dsimp only [rE] at hrE_U hk_U hk2_U ⊢; wr_linarith
  have hSmallU : tubrPhaseSmallUnit k k r ≤ 230000 * U := by
    unfold tubrPhaseSmallUnit tubrEnumStepCost
    dsimp only [h, rE] at hlc_le hfltB_le hB1_le hpackB_le hrE_U hk_U ⊢
    wr_linarith
  have hBigU : tubrPhaseBigUnit k k r ≤ 620000 * U := by
    unfold tubrPhaseBigUnit tubrBigStepCost tubrBigFindCost
    dsimp only [h, rE] at hlc_le hscB_le hrE_U hk_U ⊢
    wr_linarith
  have h3rE_U : U * (3 * (rE + 1)) ≤ 3 * (h + 2) ^ (k + 4 * rE + 4) := by
    calc U * (3 * (rE + 1)) = 3 * (U * (rE + 1)) := by ring
      _ ≤ 3 * ((h + 2) ^ (k + 3 * rE + 4) * (h + 2) ^ rE) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left U hrE_le)
      _ = 3 * (h + 2) ^ (k + 4 * rE + 4) := by rw [← pow_add]; congr 2; wr_omega
  have hIter : tubrMainIterCost mE k r ≤ 3 * 10 ^ 6 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
    unfold tubrMainIterCost tubrPhaseMultCost tubrPhaseSmallCost tubrPhaseBigCost
    wr_set S := tubrPhaseMultUnit k r + tubrPhaseSmallUnit k k r + tubrPhaseBigUnit k k r
    have hS : S ≤ 880000 * U := by dsimp only [S]; wr_linarith
    have hsum : tubrPhaseMultUnit k r * (3 * (rE + 1) * mE) +
        tubrPhaseSmallUnit k k r * (3 * (rE + 1) * mE) +
        tubrPhaseBigUnit k k r * (3 * (rE + 1) * mE) = S * (3 * (rE + 1) * mE) := by
      dsimp only [S]; ring
    have hmain : S * (3 * (rE + 1) * mE) ≤ 2640000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
      calc S * (3 * (rE + 1) * mE)
          ≤ (880000 * U) * (3 * (rE + 1) * mE) := Nat.mul_le_mul_right _ hS
        _ = 880000 * (U * (3 * (rE + 1))) * mE := by ring
        _ ≤ 880000 * (3 * (h + 2) ^ (k + 4 * rE + 4)) * (mE + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 880000 h3rE_U) (Nat.le_succ mE)
        _ = 2640000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by ring
    have hP1 : 1 ≤ (h + 2) ^ (k + 4 * rE + 4) := hpow_ge1 _
    have hkP : k ≤ (h + 2) ^ (k + 4 * rE + 4) :=
      hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ k + 4 * rE + 4 by wr_omega))
    have hrem : 3600 * mE + 100 * k + 1800 ≤ 6000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
      have ha : 3600 * mE + 1800 ≤ 3600 * (mE + 1) := by wr_linarith
      have hb : 3600 * (mE + 1) ≤ 3600 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
        calc 3600 * (mE + 1) = 3600 * 1 * (mE + 1) := by ring
          _ ≤ 3600 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3600 hP1)
      have hc : 100 * k ≤ 100 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
        calc 100 * k = 100 * k * 1 := by ring
          _ ≤ 100 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 100 hkP) (Nat.succ_pos mE)
      wr_linarith
    dsimp only [rE] at hsum hmain hrem ⊢
    wr_linarith
  unfold tubrMainCost tubrMainFactor
  have hF1 : (h + 2) ^ (k + 4 * rE + 4) * (h + 2) ≤ (h + 2) ^ (2 * k + 4 * rE + 6) := by
    rw [← pow_succ]; exact hpow_mono (by wr_omega)
  have hmul : k * tubrMainIterCost mE k r ≤ 3 * 10 ^ 6 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := by
    calc k * tubrMainIterCost mE k r
        ≤ (h + 2) * (3 * 10 ^ 6 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1)) := Nat.mul_le_mul hkh hIter
      _ = 3 * 10 ^ 6 * ((h + 2) ^ (k + 4 * rE + 4) * (h + 2)) * (mE + 1) := by ring
      _ ≤ 3 * 10 ^ 6 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF1)
  have htail : 100 * k + 300 ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := by
    have hkF : k ≤ (h + 2) ^ (2 * k + 4 * rE + 6) :=
      hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ 2 * k + 4 * rE + 6 by wr_omega))
    have h1F := hpow_ge1 (2 * k + 4 * rE + 6)
    calc 100 * k + 300 ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) := by wr_linarith
      _ = 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * 1 := by ring
      _ ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  dsimp only [h, rE] at hmul htail ⊢
  wr_linarith

end MinorDecomp
