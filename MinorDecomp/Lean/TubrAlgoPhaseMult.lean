module

public import MinorDecomp.Lean.TubrAlgoPhaseHelpers
public import MinorDecomp.Lean.TubrAlgoMult
public import MinorDecomp.Lean.SBDReplace

/-!
# Main Lemma 4.7 — Phase A sweep (`tubrPhaseMult`)

Implements and verifies Phase A of each iteration `i ∈ {1, …, k}` of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`):

Given a stored superbranch decomposition `S` of a normal multiplicity-`1` hypergraph `G` with
`rank(G) ≤ r ≤ 3 · chipH k` satisfying `TubrStageInv G k (i - 1) S`, `tubrPhaseMult` enumerates
the active nodes of `S` via `tubrRunBfs` and, for every internal node `t` with
`6 · chipH k < |V(torso(t))|`, compacts `torso(t)` into a fresh local trivial star via
`tubrScanTorso` + `sbdInit` + `tubrPopulateTriv`, decomposes multiplicity-`3`-violators via
`tubrMult` (Korhonen, Lemma 13.10), lifts the local refinement back via `tubrLiftVertsSafe` +
`tubrSwapGMark`, and splices it into `S` via `sbdReplaceNode` (Korhonen, Lemma 8.5).

The resulting decomposition `S'` satisfies `TubrAfterMultInv G k i S'` and uniform sweep pool
bounds `TubrSweepPoolPost`, in deterministic time `tubrPhaseMultCost |E(G)| k r = O((k² + r) · (k + r) · |E(G)| + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def pmFrame (A : Assn) : Assn := A

private lemma pmFrame_eq (A : Assn) : pmFrame A = A := by unfold pmFrame; rfl

/-! ## Procedure `tubrPhaseMult` -/

/-- Phase A of iteration `i` of Main Lemma 4.7: refines every internal torso of `sbdDescP` with
more than `6 · chipH k` vertices using `tubrMult` (Lemma 13.10) and `sbdReplaceNode` (Lemma 8.5),
returning the updated tank bump pointer `hPtr`. -/
wram_def tubrPhaseMult
    (runBfsP scanTorsoP resetVMP sbdInitP popTrivP multP liftVertsP swapGMarkP replaceNodeP : ℕ)
    (sbdDescP, k, hK, hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
     keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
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
        cN := 2 * d + 1
        cTE := 2 * d + 1
        cA := 1 + 2 * sumI
        cV := nV + 2 * sumI
        cE := 4 * d
        cI := 1 + 4 * sumI
        stDescP := hPtr
        hPtr := sbdInitP(cN, cTE, cA, cV, cE, cI, nV, stDescP)
        u := popTrivP(sbdDescP, stDescP, l2aP, edgeIdsP, lvBufP, d, nV)
        u := multP(stDescP, d, nV, k,
          keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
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

/-- Per-unit torso-size cost coefficient for `tubrPhaseMult`. -/
def tubrPhaseMultUnit (k r : ℕ) : ℕ :=
  60 * k * k + 500 * k + 1800 * (max r k + 1) + 22000

/-- Explicit deterministic time bound for `tubrPhaseMult`:
`O((k² + r) · (k + r) · |E(G)| + 1)`. -/
def tubrPhaseMultCost (mE k r : ℕ) : ℕ :=
  tubrPhaseMultUnit k r * (3 * (max r k + 1) * mE) + 1200 * mE + 500

/-- Input bundle for `tubrPhaseMultSpec`. -/
structure TubrPhaseMultIn where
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
  -- `tubrMult` scratch
  keys : List ℕ
  elig : List ℕ
  ord : List ℕ
  ordTmp : List ℕ
  cnt : List ℕ
  off : List ℕ
  edges : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- Packed spatial bundle for the reusable scratch arrays of `tubrPhaseMult`. -/
def tubrPhaseMultScrAssn
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     keysP eligP ordP ordTmpP cntP offP edgesP
     nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     keys elig ord ordTmp cnt off edges
     nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) : Assn :=
  Assn.list qP q * Assn.list l2aP l2a * Assn.list edgeIdsP edgeIds *
  Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
  Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
  tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP keys elig ord ordTmp cnt off edges *
  tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
    nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1

/-- Preconditions for `tubrPhaseMultSpec`. -/
structure TubrPhaseMultIn.Ok (w : ℕ) (I : TubrPhaseMultIn) : Prop where
  hk : 1 ≤ I.k
  hi1 : 1 ≤ I.i
  hik : I.i ≤ I.k
  hnorm : I.G.IsNormal
  hmult : I.G.multiplicity ≤ 1
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hStage : TubrStageInv I.G I.k (I.i - 1) I.S0
  hAd : I.L.AddrsOk I.S0 w
  hCaps : TubrSweepCaps I.G I.k I.r w I.S0 I.hPtr I.tankRem
  -- Scratch buffer lengths (all `O((k + r) · |E(G)|)`)
  hqL : I.q.length = I.S0.capN
  hl2aL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.l2a.length
  heiL : 3 * I.G.edges.card ≤ I.edgeIds.length
  hlvL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.lvBuf.length
  hnmL : 6 * I.G.edges.card + 1 ≤ I.nodeMap.length
  hqbL : 6 * I.G.edges.card + 1 ≤ I.qBuf.length
  hkeysL : 3 * I.G.edges.card * I.k ≤ I.keys.length
  heligL : 3 * I.G.edges.card ≤ I.elig.length
  hordL : 3 * I.G.edges.card ≤ I.ord.length
  hordTmpL : 3 * I.G.edges.card ≤ I.ordTmp.length
  hcntL : 3 * (max I.r I.k + 1) * I.G.edges.card + 1 ≤ I.cnt.length
  hoffL : 3 * I.G.edges.card + 1 ≤ I.off.length
  hedgesL : 3 * I.G.edges.card ≤ I.edges.length
  hnoL : 3 * I.G.edges.card ≤ I.nodeOut.length
  hvOL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.vOut.length
  hbdOL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.bdOut.length
  hgbdOL : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.gBdOut.length
  htcL : 6 * (max I.r I.k + 1) * I.G.edges.card ≤ I.touched.length
  hmoL : 3 * I.G.edges.card ≤ I.mapOut.length
  -- Extra word bounds for local `tubrMult`
  hwDK : 3 * I.G.edges.card * I.k + 2 < 2 ^ w
  hwSZ : 12 * (max I.r I.k + 1) * I.G.edges.card + 10 < 2 ^ w
  hw28 : 28 < 2 ^ w

/-- Specification of `tubrPhaseMult`. -/
def tubrPhaseMultSpec (w : ℕ) : Spec TubrPhaseMultIn where
  pre := fun I args =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (ordTmpP : ℕ) (cntP : ℕ) (offP : ℕ) (edgesP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [I.L.descP, I.k, chipH I.k, I.hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        I.Ok w ∧
        qP + I.q.length < 2 ^ w ∧ l2aP + I.l2a.length < 2 ^ w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧ lvBufP + I.lvBuf.length < 2 ^ w ∧
        gMarkBufP + I.S0.hg.capV < 2 ^ w ∧ nodeMapP + I.nodeMap.length < 2 ^ w ∧
        qBufP + I.qBuf.length < 2 ^ w ∧
        keysP + I.keys.length < 2 ^ w ∧ eligP + I.elig.length < 2 ^ w ∧
        ordP + I.ord.length < 2 ^ w ∧ ordTmpP + I.ordTmp.length < 2 ^ w ∧
        cntP + I.cnt.length < 2 ^ w ∧ offP + I.off.length < 2 ^ w ∧
        edgesP + I.edges.length < 2 ^ w ∧ nodeOutP + I.nodeOut.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        gBdOutP + I.gBdOut.length < 2 ^ w ∧ tcP + I.touched.length < 2 ^ w ∧
        moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * Assn.tank I.hPtr I.tankRem *
      tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        keysP eligP ordP ordTmpP cntP offP edgesP
        nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
        I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
        I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1
  post := fun I args hPtr' =>
    ⨆ (qP : ℕ) (l2aP : ℕ) (edgeIdsP : ℕ) (lvBufP : ℕ) (gMarkBufP : ℕ) (nodeMapP : ℕ) (qBufP : ℕ)
      (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (ordTmpP : ℕ) (cntP : ℕ) (offP : ℕ) (edgesP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ)
      (S' : SBDState)
      (q' : List ℕ) (l2a' : List ℕ) (edgeIds' : List ℕ) (lvBuf' : List ℕ) (nodeMap' : List ℕ) (qBuf' : List ℕ)
      (keys' : List ℕ) (elig' : List ℕ) (ord' : List ℕ) (ordTmp' : List ℕ) (cnt' : List ℕ) (off' : List ℕ) (edges' : List ℕ)
      (nodeOut' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ),
      ⌜args = [I.L.descP, I.k, chipH I.k, I.hPtr, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
          keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        TubrAfterMultInv I.G I.k I.i S' ∧
        TubrSweepPoolPost I.G I.k I.r I.S0 S' I.hPtr hPtr' ∧
        I.L.AddrsOk S' w ∧
        q'.length = I.q.length ∧ l2a'.length = I.l2a.length ∧
        edgeIds'.length = I.edgeIds.length ∧ lvBuf'.length = I.lvBuf.length ∧
        nodeMap'.length = I.nodeMap.length ∧ qBuf'.length = I.qBuf.length ∧
        keys'.length = I.keys.length ∧ elig'.length = I.elig.length ∧
        ord'.length = I.ord.length ∧ ordTmp'.length = I.ordTmp.length ∧
        cnt'.length = I.cnt.length ∧ off'.length = I.off.length ∧
        edges'.length = I.edges.length ∧ nodeOut'.length = I.nodeOut.length ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        gBdOut'.length = I.gBdOut.length ∧ touched'.length = I.touched.length ∧
        mapOut'.length = I.mapOut.length⌝ *
      sbdAssn I.L S' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
        keysP eligP ordP ordTmpP cntP offP edgesP
        nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
        q' l2a' edgeIds' lvBuf' nodeMap' qBuf'
        keys' elig' ord' ordTmp' cnt' off' edges'
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1'

/-! ## Pure loop invariant & step helpers -/

/-- Torso property established by Phase A on every visited / newly created internal node. -/
private def MultTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
    (H.IsTangleUnbreakable k ∧ H.multiplicity ≤ 3 ∧
      ∀ p, 1 ≤ p → p < i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)

private lemma multTorsoOK_iso {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) (h : MultTorsoOK k i H₁) : MultTorsoOK k i H₂ := by
  rcases h with hle | ⟨htunb, hm, hno⟩
  · exact Or.inl (φ.card_verts_eq.symm ▸ hle)
  · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mpr htunb, φ.multiplicity_eq.symm ▸ hm,
      fun p hp1 hpi => φ.no_chip_iff.mpr (hno p hp1 hpi)⟩

/-- Pure loop invariant for `tubrPhaseMult` after processing `q[0 .. idx - 1]`. -/
private structure PhaseMultInv (w : ℕ) (I : TubrPhaseMultIn) (q : List ℕ) (n idx : ℕ)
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
  -- Unvisited nodes `q[idx .. n - 1]` are unchanged in `SC` (same active/leaf/deg/size flags and torso).
  hunvis : ∀ j, idx ≤ j → j < n →
    let u := q.getD j 0
    u < I.S0.nodeNext ∧ SC.nActive.getD u 0 = 1 ∧
    SC.nIsLeaf.getD u 0 = I.S0.nIsLeaf.getD u 0 ∧
    SC.nDeg.getD u 0 = I.S0.nDeg.getD u 0 ∧
    SC.nSize.getD u 0 = I.S0.nSize.getD u 0
  -- Every active internal node `z` of `SC` is either an unvisited node in `q[idx .. n - 1]`
  -- (preserving its initial `TubrStageInv` property) or satisfies `MultTorsoOK I.k I.i`.
  htorsos : ∀ z : SC.ActiveNode, 2 ≤ SC.activeTree.degree z →
    ((∃ j, idx ≤ j ∧ j < n ∧ q.getD j 0 = z.1) ∧
      ((hVA.valid.toSBD.torso z).verts.card ≤ 6 * chipH I.k ∨
        ((hVA.valid.toSBD.torso z).IsTangleUnbreakable I.k ∧
          ∀ p, 1 ≤ p → p ≤ I.i - 1 → ∀ D, ¬ (hVA.valid.toSBD.torso z).IsChip (chipS p) (chipH p) p D))) ∨
    MultTorsoOK I.k I.i (hVA.valid.toSBD.torso z)
  -- Telescoping pool bounds (remaining degree/size budgets cover all future nodes)
  h_nN : SC.nodeNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.nodeNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_teN : SC.teNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.teNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_adhN : SC.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q 0 n
  h_vN : SC.vNext + 3 * tubrSweepRemSize I.S0 q idx n ≤ I.S0.vNext + 3 * tubrSweepRemSize I.S0 q 0 n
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
  h_hPtr : hPtrC + 150 * tubrSweepRemSize I.S0 q idx n ≤ I.hPtr + 150 * tubrSweepRemSize I.S0 q 0 n

/-- `sbdSpace` for Phase A's local `St0` is at most `150 * sz` when `3 ≤ d`, `nV ≤ sumI`, `d + sumI = sz`. -/
private lemma phaseMult_sbdSpace_le {d nV sumI sz : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz) :
    sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * sumI) (nV + 2 * sumI) (4 * d) (1 + 4 * sumI) nV ≤
      150 * sz := by
  unfold sbdSpace hgSpace; wr_omega

/-- Arithmetic cost bound for one refined torso in `tubrPhaseMult`. -/
private lemma phaseMult_step_cost_arith {d nV sumI sz k r stVN stAN repW : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz)
    (hVN : stVN ≤ nV + 2 * sumI) (hAN : stAN ≤ 1 + 2 * sumI)
    (hRep : repW ≤ 50 * (nV + 2 * sumI) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000) :
    (70 * d + 90 * sumI + 160) + 500 + (620 * d + 360 * sumI + 45 * nV + 650) +
      ((60 * k * k + 340 * k + 6300) * d + (90 * k + 90) * nV + 1700 * sumI + 330 * k + 2500) +
      (60 * stVN + 60 * stAN + 160) + 30 + repW + 300 ≤
    tubrPhaseMultUnit k r * sz := by
  unfold tubrPhaseMultUnit
  have h1 : 60 * k * k * d ≤ 60 * k * k * sz := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : 340 * k * d + 90 * k * nV + 330 * k ≤ 500 * k * sz := by
    have ha : 340 * k * d + 90 * k * nV ≤ 340 * k * d + 90 * k * sumI := by
      have := Nat.mul_le_mul_left (90 * k) hnV; wr_omega
    have hb : 330 * k ≤ 110 * k * d := by
      calc 330 * k = 110 * k * 3 := by ring
        _ ≤ 110 * k * d := Nat.mul_le_mul_left _ hd3
    have hc : (340 * k + 110 * k) * d + 90 * k * sumI ≤ 500 * k * sz := by
      have : 500 * k * sz = 500 * k * d + 500 * k * sumI := by rw [← hsz, Nat.mul_add]
      have hd' : (340 * k + 110 * k) * d ≤ 500 * k * d := Nat.mul_le_mul_right d (by wr_omega)
      have hs' : 90 * k * sumI ≤ 500 * k * sumI := Nat.mul_le_mul_right sumI (by wr_omega)
      wr_omega
    have hmul : (340 * k + 110 * k) * d = 340 * k * d + 110 * k * d := Nat.add_mul _ _ _
    wr_omega
  have h3 : 600 * (2 * d + 1) * max r k ≤ 1800 * (max r k + 1) * sz := by
    have ha : 2 * d + 1 ≤ 3 * sz := by wr_omega
    calc 600 * (2 * d + 1) * max r k
        ≤ 600 * (3 * sz) * (max r k + 1) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left 600 ha) (Nat.le_succ _)
      _ = 1800 * (max r k + 1) * sz := by ring
  have h4 : (60 * k * k + 500 * k + 1800 * (max r k + 1) + 22000) * sz =
      60 * k * k * sz + 500 * k * sz + 1800 * (max r k + 1) * sz + 22000 * sz := by ring
  have h5 : (60 * k * k + 340 * k + 6300) * d = 60 * k * k * d + 340 * k * d + 6300 * d := by ring
  have h6 : (90 * k + 90) * nV = 90 * k * nV + 90 * nV := by ring
  wr_omega

/-- Pure step lemma advancing `PhaseMultInv` when node `t = q[idx]` is skipped (either leaf or
`nV ≤ 6 * chipH k`). -/
private lemma phaseMult_step_skip {w : ℕ} {I : TubrPhaseMultIn} {q : List ℕ} {n idx hPtrC : ℕ}
    {SC : SBDState} (hinv : PhaseMultInv w I q n idx SC hPtrC) (hidx_lt : idx < n)
    (hskip : SC.nIsLeaf.getD (q.getD idx 0) 0 ≠ 0 ∨
      (SC.torsoHGraph (q.getD idx 0)).verts.card ≤ 6 * chipH I.k) :
    PhaseMultInv w I q n (idx + 1) SC hPtrC := by
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have hD_le : tubrSweepRemDeg I.S0 q (idx + 1) n ≤ tubrSweepRemDeg I.S0 q idx n := by wr_omega
  have hS_le : tubrSweepRemSize I.S0 q (idx + 1) n ≤ tubrSweepRemSize I.S0 q idx n := by wr_omega
  refine ⟨by wr_omega, hinv.hn_le, hinv.hq_len, hinv.hTop, hinv.hVA, hinv.hAd, hinv.hCapsEq,
    hinv.hseps, fun j hj1 hj2 => hinv.hunvis j (by wr_omega) hj2, ?_,
    by have := hinv.h_nN; wr_omega, by have := hinv.h_teN; wr_omega,
    by have := hinv.h_adhN; have := Nat.mul_le_mul_left (3 * I.k) hD_le; wr_omega,
    by have := hinv.h_vN; wr_omega, by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    fun lv hlv => by have := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge, by have := hinv.h_hPtr; wr_omega⟩
  intro z hz
  rcases hinv.htorsos z hz with ⟨⟨j, hj1, hj2, hjeq⟩, hsmall | ⟨htunb, hno⟩⟩ | hok
  · by_cases hji : j = idx
    · subst hji; exact Or.inr (Or.inl hsmall)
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
    · exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq⟩, Or.inr ⟨htunb, hno⟩⟩
  · exact Or.inr hok

/-- Pure step lemma advancing `PhaseMultInv` after refining internal node `t = q[idx]` with
`tubrMult` and splicing into `SC` via `sbdReplaceNode`. -/
private lemma phaseMult_step_refine {w : ℕ} {I : TubrPhaseMultIn} {q : List ℕ} {n idx hPtrC hPtr' : ℕ}
    {SC St0 St' S' : SBDState} {l2a vm nodeMap : List ℕ} {mIn : TubrMultIn}
    (hOk : I.Ok w) (hinv : PhaseMultInv w I q n idx SC hPtrC) (hidx_lt : idx < n)
    (ht_int : SC.nIsLeaf.getD (q.getD idx 0) 0 = 0)
    (ht_deg : 2 ≤ SC.activeTree.degree ⟨q.getD idx 0,
      lt_of_lt_of_le (hinv.hunvis idx (le_refl _) hidx_lt).1 (hinv.hCapsEq.1 ▸ hOk.hStage.choose.valid.nodeNext_le),
      (hinv.hunvis idx (le_refl _) hidx_lt).2.1⟩)
    (hcomp : VertCompaction (SC.torsoHGraph (q.getD idx 0)) mIn.nV l2a vm)
    (hGc_eq : mIn.Gc = compactHGraph (SC.torsoHGraph (q.getD idx 0)) (fun av => vm.getD av 0 - 1))
    (hk_eq : mIn.k = I.k) (hd_eq : mIn.d = SC.nDeg.getD (q.getD idx 0) 0)
    (hSt0_eq : mIn.St0 = St0)
    (hSt0_nN : St0.nodeNext = mIn.d + 1) (hSt0_teN : St0.teNext = mIn.d + 1)
    (hSt0_vN : St0.vNext = mIn.nV) (hSt0_capVG : St0.capVG = mIn.nV)
    (hSt0_tot : St0.hg.totalInc = SC.nSize.getD (q.getD idx 0) 0 - mIn.d)
    (hVbig : 6 * chipH I.k < mIn.nV)
    (hMultP : TubrMultPost mIn St')
    (hR : IsReplacedState SC (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) S' (q.getD idx 0) nodeMap)
    (hVA' : S'.ValidAdh I.G) (hAd' : I.L.AddrsOk S' w)
    (hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext +
      2 * countIntEdges (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_iN : S'.hg.incNext = SC.hg.incNext +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_num : S'.hg.numEdges = SC.hg.numEdges +
      2 * countIntEdges (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.teNext)
    (hS'_tot : S'.hg.totalInc ≤ SC.hg.totalInc +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.nodeNext)
    (hS'_vDeg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 +
      2 * countIntEdges (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV) St'.nodeNext)
    (hPtr_ge : hPtrC ≤ hPtr')
    (hPtr_step : hPtr' ≤ hPtrC + 150 * SC.nSize.getD (q.getD idx 0) 0) :
    PhaseMultInv w I q n (idx + 1) S' hPtr' := by
  wr_set t := q.getD idx 0
  have hunv_t := hinv.hunvis idx (le_refl _) hidx_lt
  have ht_cap : t < SC.capN := lt_of_lt_of_le hunv_t.1 (hinv.hCapsEq.1 ▸ hOk.hStage.choose.valid.nodeNext_le)
  have ht_act : SC.nActive.getD t 0 = 1 := hunv_t.2.1
  let tN : SC.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have ht_leaf_sc : SC.nIsLeaf.getD t 0 = 0 := by
    rcases (hinv.hVA.valid.leaf_flag tN).2 with h0 | h1
    · exact h0
    · have := (hinv.hVA.valid.leaf_flag tN).1.mp h1; wr_omega
  have ht_leaf0 : I.S0.nIsLeaf.getD t 0 = 0 := by
    dsimp only [t] at ht_leaf_sc ⊢; have := hunv_t.2.2.1; wr_omega
  have ht_deg0 : I.S0.nDeg.getD t 0 = mIn.d := by rw [hd_eq, hunv_t.2.2.2.1]
  have ht_sz0 : I.S0.nSize.getD t 0 = SC.nSize.getD t 0 := hunv_t.2.2.2.2.symm
  have hsaF_t : SBDState.saF I.S0 t = SC.nSize.getD t 0 := by
    unfold SBDState.saF; simp only [ht_leaf0, ↓reduceIte, ht_sz0]
  dsimp only [t] at ht_leaf0 ht_deg0
  simp only [ht_leaf0, ↓reduceIte, ht_deg0] at hD_step
  rw [hsaF_t] at hS_step
  have ⟨hd_card, hsum_d, hnV_le_sum⟩ := torso_d_and_sumInc hinv.hVA ht_deg
  dsimp only [tN] at hd_card hsum_d hnV_le_sum
  have hd_ge3 : 3 ≤ mIn.d := by
    rw [hd_eq]
    exact deg_ge3_of_verts_gt_six_chipH hOk.hk hinv.hVA hOk.hrk hOk.hr3
      (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg (by rw [hcomp.card_verts]; exact hVbig)
  have hnV1 : 1 ≤ mIn.nV := by have := (chipH_bounds hOk.hk).1; wr_omega
  have hGc_iso_torso : HGraphIso mIn.Gc (hinv.hVA.valid.toSBD.torso tN)
      ((fun lv => SC.vGlob.getD lv 0) ∘ (fun lv => l2a.getD lv 0))
      (arenaEdgeNbr hinv.hVA.valid tN ht_deg ∘ id) := by
    rw [hGc_eq]
    exact hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg)
  -- Recover `tN`'s initial `TubrStageInv` properties from `hinv.htorsos tN ht_deg`!
  have htN_props : (hinv.hVA.valid.toSBD.torso tN).IsTangleUnbreakable I.k ∧
      ∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ (hinv.hVA.valid.toSBD.torso tN).IsChip (chipS p) (chipH p) p D := by
    have hcard_big : 6 * chipH I.k < (hinv.hVA.valid.toSBD.torso tN).verts.card := by
      let φ := SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg
      rw [φ.card_verts_eq, hcomp.card_verts]; exact hVbig
    rcases hinv.htorsos tN ht_deg with ⟨_, hle | ⟨htunb, hno⟩⟩ | (hle | ⟨htunb, _, hno⟩)
    · wr_omega
    · exact ⟨htunb, fun p hp1 hpi => hno p hp1 (by wr_omega)⟩
    · wr_omega
    · exact ⟨htunb, hno⟩
  have hGc_tubr : mIn.Gc.IsTangleUnbreakable I.k :=
    hGc_iso_torso.isTangleUnbreakable_iff.mp htN_props.1
  have hGc_noChip : ∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ mIn.Gc.IsChip (chipS p) (chipH p) p D :=
    fun p hp1 hpi => hGc_iso_torso.no_chip_iff.mp (htN_props.2 p hp1 hpi)
  have hVA_c : St'.ValidAdh (compactHGraph (SC.torsoHGraph t) (fun av => vm.getD av 0 - 1)) :=
    hGc_eq ▸ hMultP.validAdh
  have hcapVG' : St'.capVG = mIn.nV := by rw [hMultP.caps.2.2.2.1, hSt0_eq, hSt0_capVG]
  -- Transfer separations and torsos via `tubr_replace_torso_transfer`!
  have hsepsSt : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
      2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < I.k ∧
        (compactHGraph (SC.torsoHGraph t) (fun av => vm.getD av 0 - 1)).IsDoublyTriWellLinked
          (hVA_c.valid.toSBD.edgeSide x y) := by
    have hseps0 : ∀ (H : HGraph ℕ ℕ) (hH : mIn.Gc = H) (hV : St'.ValidAdh H)
        (hVeq : hV = hH ▸ hMultP.validAdh) (x y : St'.ActiveNode),
        St'.activeTree.Adj x y → 2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
        (hV.valid.toSBD.adh x y).card < I.k ∧ H.IsDoublyTriWellLinked (hV.valid.toSBD.edgeSide x y) := by
      rintro _ rfl _ rfl x y hxy hx hy
      have h1 := hMultP.seps x y hxy hx hy; rw [hk_eq] at h1; exact h1
    exact hseps0 _ hGc_eq hVA_c rfl
  have htorsosSt : ∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
      MultTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z) := by
    have htor0 : ∀ (H : HGraph ℕ ℕ) (hH : mIn.Gc = H) (hV : St'.ValidAdh H)
        (hVeq : hV = hH ▸ hMultP.validAdh)
        (hHt : H.IsTangleUnbreakable I.k)
        (hHnc : ∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)
        (z : St'.ActiveNode), 2 ≤ St'.activeTree.degree z →
        MultTorsoOK I.k I.i (hV.valid.toSBD.torso z) := by
      rintro _ rfl _ rfl hHt hHnc z hz
      have h1 := hMultP.torsos z hz; rw [hk_eq] at h1
      rcases h1 with hlt | ⟨hm, hsm, hbg, htubr⟩
      · left; have := (chipH_bounds hOk.hk).2; wr_omega
      · right
        refine ⟨htubr hHt, hm, fun p hp1 hpi D hD => ?_⟩
        rcases hD with hDsm | hDbg
        · exact hsm p hp1 (fun E hE => hHnc p hp1 hpi E (Or.inl hE)) D hDsm
        · exact hbg p hp1 (fun E hE => hHnc p hp1 hpi E (Or.inr hE)) D hDbg
    exact htor0 _ hGc_eq hVA_c rfl (hGc_eq ▸ hGc_tubr)
      (fun p hp1 hpi D hD => hGc_noChip p hp1 hpi D (hGc_eq ▸ hD))
  obtain ⟨hseps', htorsos'⟩ := tubr_replace_torso_transfer
    (P_new := fun H => MultTorsoOK I.k I.i H) (fun φ h => multTorsoOK_iso φ h)
    hinv.hVA ht_cap ht_act ht_deg hnV1 hcomp hVA_c hcapVG' hinv.hseps hsepsSt htorsosSt hR hVA'
  -- Pool-growth arithmetic for this one replacement!
  wr_set StL := liftedSBDStateSafe St' l2a mIn.nV SC.hg.capV
  have hSt'_nN : St'.nodeNext ≤ 2 * mIn.d + 1 := by have := hMultP.nodeNext_le; rw [hSt0_eq, hSt0_nN] at this; wr_omega
  have hSt'_teN : St'.teNext ≤ 2 * mIn.d + 1 := by have := hMultP.teNext_le; rw [hSt0_eq, hSt0_teN] at this; wr_omega
  have hSt'_vN : St'.vNext ≤ 3 * SC.nSize.getD t 0 := by
    have h1 := hMultP.vNext_le
    rw [hSt0_eq, hSt0_vN, hSt0_tot] at h1
    have h2 : (∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card) + SC.nDeg.getD t 0 =
        SC.nSize.getD t 0 := hsum_d
    have hV_le : mIn.nV ≤ ∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card := by
      rw [← hcomp.card_verts]; exact hnV_le_sum
    have hd_t : mIn.d = SC.nDeg.getD t 0 := hd_eq
    change St'.vNext ≤ mIn.nV + 2 * (SC.nSize.getD t 0 - mIn.d) at h1
    wr_omega
  have hnI_le : countIntNodes StL St'.nodeNext ≤ 3 * mIn.d :=
    (countIntNodes_le StL St'.nodeNext).trans (by wr_omega)
  have hnE_le : countIntEdges StL St'.teNext ≤ 3 * mIn.d :=
    (countIntEdges_le StL St'.teNext).trans (by wr_omega)
  have hnL_le : countLeaves StL St'.nodeNext ≤ 3 * mIn.d :=
    (countLeaves_le StL St'.nodeNext).trans (by wr_omega)
  have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav => by
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
    rw [SC.torsoHGraph_inc_of_mem he] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact lt_of_lt_of_le (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half tN ht_deg h hh).1 av hve).1
      hinv.hVA.valid.vNext_le
  obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hVA_c hcapVG' hH_lt
  have hsA_le : sumIntEdgeAdh StL St'.teNext ≤ 3 * I.k * mIn.d := by
    have h1 : ∀ m ≤ StL.teNext, sumIntEdgeAdh StL m ≤ m * I.k := by
      intro m hm
      induction m with
      | zero => simp [sumIntEdgeAdh]
      | succ m ih =>
        unfold sumIntEdgeAdh
        have hih := ih (by wr_omega)
        split_ifs with h
        · have hact : StL.isActiveTE m := ⟨h.1, h.2.1, h.2.2.1⟩
          have hv' := hVAl.valid.te_valid m hact
          have hsll := hVAl.valid.adh_sll m hact
          have hlen_lt : StL.teAdhLen.getD m 0 < I.k := by
            rw [← hsll.2.1, ← List.length_map (f := fun s => StL.aVert.getD s 0),
              ← List.toFinset_card_of_nodup hsll.2.2.1, hVAl.adh_eq m hact]
            wr_set u : StL.ActiveNode := ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
            wr_set v : StL.ActiveNode := ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩
            have hadj : StL.activeTree.Adj u v := ⟨fun heq => hv'.2.2.2.2.1 (congrArg Subtype.val heq), m, hact, Or.inl ⟨rfl, rfl⟩⟩
            have hu2 : 2 ≤ StL.activeTree.degree u := hVAl.valid.deg_ge2_of_isLeaf_zero u h.2.2.2.1
            have hv2 : 2 ≤ StL.activeTree.degree v := hVAl.valid.deg_ge2_of_isLeaf_zero v h.2.2.2.2
            have hcard := ((hl_props hVAl).2.1 u v hadj).2.1
            rw [hcard]; exact (hsepsSt u v hadj hu2 hv2).1
          calc sumIntEdgeAdh StL m + StL.teAdhLen.getD m 0 ≤ m * I.k + I.k := by wr_omega
            _ = (m + 1) * I.k := by ring
        · exact hih.trans (Nat.mul_le_mul_right I.k (by wr_omega))
    have h2 := h1 St'.teNext le_rfl
    calc sumIntEdgeAdh StL St'.teNext ≤ St'.teNext * I.k := h2
      _ ≤ (3 * mIn.d) * I.k := Nat.mul_le_mul_right I.k (by wr_omega)
      _ = 3 * I.k * mIn.d := by ring
  have hsDst_le : sumLeafDstInc StL St'.nodeNext ≤ SC.nSize.getD t 0 :=
    (sumLeafDstInc_le_sum_inc hinv.hVA.valid ht_cap ht_act ht_deg hVAl).trans (by
      have h1 : (∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card) + SC.nDeg.getD t 0 = SC.nSize.getD t 0 := hsum_d
      wr_omega)
  have hmul3k : 3 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + mIn.d) =
      3 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 3 * I.k * mIn.d := Nat.mul_add _ _ _
  have hmul6k : 6 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + mIn.d) =
      6 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 6 * I.k * mIn.d := Nat.mul_add _ _ _
  have h23 : 2 * (3 * I.k * mIn.d) = 6 * I.k * mIn.d := by ring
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
    by have := hinv.h_vN; have := hR.vNext_eq; rw [hStL_vN] at this; wr_omega,
    by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    fun lv hlv => by
      have h1 := hS'_vDeg lv (hinv.hCapsEq.2.2.2.2.1.symm ▸ hlv)
      have h2 := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge.trans hPtr_ge,
    by have := hinv.h_hPtr; wr_omega⟩
  · -- Unvisited nodes `q[idx + 1 .. n - 1]` are untouched by `IsReplacedState`!
    intro j hj1 hj2
    have hu_old := hinv.hunvis j (by wr_omega) hj2
    have hne : q.getD j 0 ≠ t := fun heq => by
      have hlen_q : n ≤ q.length := by have := hinv.hn_le; have := hinv.hq_len; wr_omega
      have := SBDState.eq_of_getD_eq hinv.hTop.nodup hj2 hidx_lt hlen_q heq; wr_omega
    have hu_lt_SC : q.getD j 0 < SC.nodeNext := by
      have h1 := hinv.hVA.valid.active_lt (q.getD j 0)
        (lt_of_lt_of_le hu_old.1 (hinv.hCapsEq.1 ▸ hOk.hStage.choose.valid.nodeNext_le)) hu_old.2.1
      exact h1
    have hno := hR.node_old (q.getD j 0) hu_lt_SC hne
    exact ⟨hu_old.1, hno.1.trans hu_old.2.1, hno.2.1.trans hu_old.2.2.1,
      hno.2.2.2.1.trans hu_old.2.2.2.1, hno.2.2.2.2.1.trans hu_old.2.2.2.2⟩
  · -- Torsos of `S'`
    intro z hz
    rcases htorsos' z hz with ⟨u, huz, hune, hudeg, fV, fE, hIso⟩ | hok
    · rcases hinv.htorsos u hudeg with ⟨⟨j, hj1, hj2, hjeq⟩, hsmall | ⟨htunb, hno⟩⟩ | hok_u
      · have hne_j : j ≠ idx := fun h => hune (hjeq.symm.trans (by rw [h]))
        exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq.trans huz⟩, Or.inl (hIso.card_verts_eq.symm ▸ hsmall)⟩
      · have hne_j : j ≠ idx := fun h => hune (hjeq.symm.trans (by rw [h]))
        exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq.trans huz⟩,
          Or.inr ⟨hIso.isTangleUnbreakable_iff.mpr htunb,
            fun p hp1 hpi => hIso.no_chip_iff.mpr (hno p hp1 hpi)⟩⟩
      · exact Or.inr (multTorsoOK_iso hIso hok_u)
    · exact Or.inr hok

/-! ## Spatial packing helpers and `tubrPhaseMult_meets` -/

private def pmWorkAssn
    (lvBufP gMarkBufP nodeMapP qBufP
     keysP eligP ordP ordTmpP cntP offP edgesP
     nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S : ℕ)
    (lvBuf nodeMap qBuf
     keys elig ord ordTmp cnt off edges
     nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) : Assn :=
  Assn.list lvBufP lvBuf * Assn.list gMarkBufP (List.replicate capV_S 0) *
  Assn.list nodeMapP nodeMap * Assn.list qBufP qBuf *
  tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP keys elig ord ordTmp cnt off edges *
  tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
    nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1

private lemma pmScr_split
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     keysP eligP ordP ordTmpP cntP offP edgesP
     nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (capV_S : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     keys elig ord ordTmp cnt off edges
     nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) :
    tubrPhaseMultScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP ordTmpP cntP offP edgesP
      nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P capV_S
      q l2a edgeIds lvBuf nodeMap qBuf
      keys elig ord ordTmp cnt off edges
      nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 =
    Assn.list qP q * Assn.list l2aP l2a * Assn.list edgeIdsP edgeIds *
    pmWorkAssn lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP ordTmpP cntP offP edgesP
      nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P capV_S
      lvBuf nodeMap qBuf keys elig ord ordTmp cnt off edges
      nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 := by
  unfold tubrPhaseMultScrAssn pmWorkAssn; ac_rfl

private lemma pm_sbd_split_desc (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      pmFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn pmFrame; ac_rfl

private lemma pm_sbd_split_nodeMeta (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.nIsLeafP S.nIsLeaf * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
      pmFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        Assn.list L.nActiveP S.nActive * Assn.list L.nLeafEdgeP S.nLeafEdge *
        Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
        sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn sbdNodeAssn pmFrame; ac_rfl

private def pmPot (I : TubrPhaseMultIn) (q : List ℕ) (n idx : ℕ) : ℕ :=
  tubrPhaseMultUnit I.k I.r * tubrSweepRemSize I.S0 q idx n + 80 * (n - idx) + 120

/-- Pure exit lemma turning `PhaseMultInv` at `idx = n` into `TubrAfterMultInv` and
`TubrSweepPoolPost`. -/
private lemma phaseMult_exit {w : ℕ} {I : TubrPhaseMultIn} {q : List ℕ} {n hPtrC : ℕ}
    {SC : SBDState} (hOk : I.Ok w) (hinv : PhaseMultInv w I q n n SC hPtrC) :
    TubrAfterMultInv I.G I.k I.i SC ∧ TubrSweepPoolPost I.G I.k I.r I.S0 SC I.hPtr hPtrC := by
  have hVA0 := hOk.hStage.choose
  have hD0 := tubrSweepRemDeg_le hVA0 hinv.hTop (by have := hinv.hn_le; have := hinv.hq_len; wr_omega)
  have hS0 := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hOk.hStage.choose_spec.1 x y hxy hx hy).1) hinv.hTop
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
  · have := hinv.h_vN; rw [hSn] at this
    have : 3 * tubrSweepRemSize I.S0 q 0 n ≤ 9 * (max I.r I.k + 1) * I.G.edges.card := by
      calc 3 * tubrSweepRemSize I.S0 q 0 n
          ≤ 3 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 3 hS0
        _ = 9 * (max I.r I.k + 1) * I.G.edges.card := by ring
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
  · have := hinv.h_hPtr; rw [hSn] at this
    have : 150 * tubrSweepRemSize I.S0 q 0 n ≤ 450 * (max I.r I.k + 1) * I.G.edges.card := by
      calc 150 * tubrSweepRemSize I.S0 q 0 n
          ≤ 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 150 hS0
        _ = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
    wr_omega

private structure PhaseMultWrap (P : Prop) : Prop where
  val : P

private lemma pm_st0_bounds {d nV sz w nodeNext teNext adhNext vNext edgeNext numEdges incNext totalInc nSz0
    capN capTE capA capV capE capI : ℕ}
    (hd3 : 3 ≤ d) (hsz_ge : d ≤ sz) (hnV : nV ≤ sz - d) (hsz4 : 4 * sz + 10 < 2 ^ w)
    (hnN : nodeNext = d + 1) (hteN : teNext = d + 1) (haN : adhNext = 1 + (sz - d))
    (hvN : vNext = nV) (heN : edgeNext = d) (hnum : numEdges = d)
    (hiN : incNext = 1 + (sz - d)) (htot : totalInc = sz - d) (hnsz : nSz0 = sz)
    (hcN : capN = 2 * d + 1) (hcTE : capTE = 2 * d + 1) (hcA : capA = 1 + 2 * (sz - d))
    (hcV : capV = nV + 2 * (sz - d)) (hcE : capE = 4 * d) (hcI : capI = 1 + 4 * (sz - d)) :
    nodeNext + d ≤ capN ∧ teNext + d ≤ capTE ∧ adhNext + totalInc ≤ capA ∧
    vNext + 2 * totalInc ≤ capV ∧ edgeNext + 3 * d ≤ capE ∧ incNext + 3 * totalInc ≤ capI ∧
    nodeNext + d < 2 ^ w ∧ 2 * (teNext + d) < 2 ^ w ∧ adhNext + totalInc < 2 ^ w ∧
    vNext + 2 * totalInc + 1 < 2 ^ w ∧ 2 * totalInc + 1 < 2 ^ w ∧
    numEdges + 2 * d + 4 < 2 ^ w ∧ totalInc + 3 * totalInc < 2 ^ w ∧
    nSz0 + totalInc + 2 < 2 ^ w ∧ d + 2 * totalInc + 2 < 2 ^ w ∧ nV + 2 < 2 ^ w := by
  wr_omega

private lemma pm_rep_bounds {w : ℕ} {I : TubrPhaseMultIn} {qBfs : List ℕ} {n idx d sz : ℕ}
    {SC StL : SBDState} {hPtrC : ℕ}
    (hOk : I.Ok w) (hinv : PhaseMultInv w I qBfs n idx SC hPtrC)
    (hD0_le : tubrSweepRemDeg I.S0 qBfs 0 n ≤ 3 * I.G.edges.card)
    (hS0_le : tubrSweepRemSize I.S0 qBfs 0 n ≤ 3 * (max I.r I.k + 1) * I.G.edges.card)
    (hD_t : tubrSweepRemDeg I.S0 qBfs idx n = tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d)
    (hS_step : tubrSweepRemSize I.S0 qBfs idx n = tubrSweepRemSize I.S0 qBfs (idx + 1) n + sz)
    (hd_le_3m : d ≤ 3 * I.G.edges.card) (hsz4_w : 4 * sz + 10 < 2 ^ w)
    (hStL_nN : StL.nodeNext ≤ 2 * d + 1)
    (hStL_vN_le : StL.vNext ≤ 3 * sz)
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
  have hmul3k : 3 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
      3 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 3 * I.k * d := Nat.mul_add _ _ _
  have hmul6k : 6 * I.k * (tubrSweepRemDeg I.S0 qBfs (idx + 1) n + d) =
      6 * I.k * tubrSweepRemDeg I.S0 qBfs (idx + 1) n + 6 * I.k * d := Nat.mul_add _ _ _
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
       rw [hS_step, Nat.mul_add] at h1; wr_omega,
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

set_option maxHeartbeats 4800000 in
/-- **Main Lemma 4.7, Phase A (`tubrPhaseMult`)**: runs `tubrMult` (Korhonen, Lemma 13.10) on every
internal torso of `S0` with `> 6 · chipH k` vertices and splices the refinements back via
`sbdReplaceNode` (Lemma 8.5), in deterministic time `tubrPhaseMultCost |E(G)| k r`. -/
theorem tubrPhaseMult_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP sbdInitP popTrivP multP liftVertsP swapGMarkP replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (tubrPhaseMult runBfsP scanTorsoP resetVMP sbdInitP popTrivP multP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hInit : Meets w p sbdInitP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hPop : Meets w p popTrivP ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650))
    (hMult : Meets w p multP ((tubrMultSpec w).withCost fun I _ =>
      (60 * I.k * I.k + 340 * I.k + 6300) * I.d + (90 * I.k + 90) * I.nV +
        1700 * I.St0.hg.totalInc + 330 * I.k + 2500))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseMultSpec w).withCost fun I _ =>
      tubrPhaseMultCost I.G.edges.card I.k I.r) := by
  sep_enter I with hOk hqP hl2aP heiP hlvP hgmP hnmP hqbP
    hkeysP heligP hordP hordTmpP hcntP hoffP hedgesP hnoP hvOP hbdOP hgbdOP htcP hmoP
    hohP ho2P hom2P
  have hVA0 := hOk.hStage.choose
  have hseps0 := hOk.hStage.choose_spec.1
  have htorsos0 := hOk.hStage.choose_spec.2
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  have hD0 : I.L.descP + 23 < 2 ^ w := hOk.hAd.descP
  have hqP_cap : qP + I.S0.capN < 2 ^ w := by rw [← hOk.hqL]; exact hqP
  -- Unpack `qP` from `tubrPhaseMultScrAssn` and run `tubrRunBfs`
  sep_apply (pmScr_split qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
    keysP eligP ordP ordTmpP cntP offP edgesP
    nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
    I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
    I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges
    I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1)
  have hVA0_v := hVA0.valid
  have hqL0 := hOk.hqL
  have hAd0 := hOk.hAd
  sep_step from (I.G, I.L, I.S0, I.q)
  wr_set qBfs := q
  have hqBfs_len : qBfs.length = I.S0.capN := by assumption
  have hn_le : n ≤ I.S0.capN := by assumption
  have hTop0 : I.S0.IsTopOrder (qBfs.take n) := by assumption
  -- Read `nIsLeafP`, `nDegP`, `nSizeP` from `I.L.descP`
  sep_apply (pm_sbd_split_desc I.L I.S0)
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (pm_sbd_split_desc I.L I.S0).symm
  have hh6W : 6 * chipH I.k < 2 ^ w := by have := hOk.hCaps.wH6; wr_omega
  sep_step -- h6 := 6 * hK
  sep_step -- idx := 0
  -- Establish initial `PhaseMultInv` at `idx = 0`!
  have hD0_le := tubrSweepRemDeg_le hVA0 hTop0 (by wr_omega)
  have hS0_le := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hseps0 x y hxy hx hy).1) hTop0 (by wr_omega)
  have hInitInv : PhaseMultInv w I qBfs n 0 I.S0 I.hPtr := by
    refine ⟨Nat.zero_le _, hn_le, hqBfs_len, hTop0, hVA0, hOk.hAd,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hseps0, ?_, ?_,
      le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ => le_rfl, le_rfl, le_rfl⟩
    · intro j _ hj
      have hmem : qBfs.getD j 0 ∈ qBfs.take n := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have : qBfs[j]'(by wr_omega) = (qBfs.take n)[j]'(by rw [List.length_take]; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      have hact := (hTop0.mem_iff _).mp hmem
      exact ⟨hVA0.valid.active_lt _ hact.1 hact.2, hact.2, rfl, rfl, rfl⟩
    · intro z hz
      have hmem : z.1 ∈ qBfs.take n := (hTop0.mem_iff _).mpr ⟨z.2.1, z.2.2⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
      rw [List.getElem_take] at hjeq
      have hget : qBfs.getD j 0 = z.1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hjeq
      exact Or.inl ⟨⟨j, Nat.zero_le _, hj, hget⟩, htorsos0 z hz⟩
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
    rw [List.length_take, Nat.min_eq_left (by wr_omega)] at h1
    wr_omega
  -- Main `while idx < n` loop (balanced `Prod` tree of depth ≤ 6 for instant `mkVal`/`whnf`!)
  sep_while (fun (q :
      ((ℕ × SBDState) × ℕ) ×
      ((((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
       (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
      ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))) =>
    let idx := q.1.1.1; let SC := q.1.1.2; let hPtrC := q.1.2
    let lA := q.2.1.1; let lB := q.2.1.2
    let sA := q.2.2.1; let r5 := q.2.2.2
    (⟨[I.L.descP, I.k, chipH I.k, hPtrC, qP, l2aP, edgeIdsP, lvBufP, gMarkBufP, nodeMapP, qBufP,
       keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
       nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
       n, I.L.nIsLeafP, I.L.nDegP, I.L.nSizeP, 6 * chipH I.k, idx,
       r5.1.1.1.1, r5.1.1.1.2, r5.1.1.2.1, r5.1.1.2.2, r5.1.2.1.1, r5.1.2.1.2, r5.1.2.2.1, r5.1.2.2.2,
       r5.2.1.1.1, r5.2.1.1.2, r5.2.1.2.1, r5.2.1.2.2, r5.2.2.1, r5.2.2.2],
      PhaseMultWrap (PhaseMultInv w I qBfs n idx SC hPtrC ∧
        lA.1.1.1.length = I.l2a.length ∧ lA.1.1.2.length = I.edgeIds.length ∧
        lA.1.2.1.length = I.lvBuf.length ∧ lA.1.2.2.length = I.nodeMap.length ∧
        lA.2.1.1.length = I.qBuf.length ∧ lA.2.1.2.length = I.keys.length ∧
        lA.2.2.1.length = I.elig.length ∧ lA.2.2.2.length = I.ord.length ∧
        lB.1.1.1.length = I.ordTmp.length ∧ lB.1.1.2.length = I.cnt.length ∧
        lB.1.2.1.length = I.off.length ∧ lB.1.2.2.length = I.edges.length ∧
        lB.2.1.1.length = I.nodeOut.length ∧ lB.2.1.2.length = I.vOut.length ∧
        lB.2.2.1.1.length = I.bdOut.length ∧ lB.2.2.1.2.length = I.gBdOut.length ∧
        lB.2.2.2.1.length = I.touched.length ∧ lB.2.2.2.2.length = I.mapOut.length),
      pmPot I qBfs n idx,
      [sbdAssn I.L SC, Assn.tank hPtrC (I.tankRem - (hPtrC - I.hPtr)),
       Assn.list qP qBfs, Assn.list l2aP lA.1.1.1, Assn.list edgeIdsP lA.1.1.2,
       pmWorkAssn lvBufP gMarkBufP nodeMapP qBufP
         keysP eligP ordP ordTmpP cntP offP edgesP
         nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
         lA.1.2.1 lA.1.2.2 lA.2.1.1 lA.2.1.2 lA.2.2.1 lA.2.2.2
         lB.1.1.1 lB.1.1.2 lB.1.2.1 lB.1.2.2 lB.2.1.1 lB.2.1.2 lB.2.2.1.1 lB.2.2.1.2 lB.2.2.2.1 lB.2.2.2.2
         sA.1.1.1 sA.1.1.2 sA.1.2.1 sA.1.2.2 sA.2.1 sA.2.2]⟩ : SInv))
    (fun q => n - q.1.1.1)
    from (((0, I.S0), I.hPtr),
      ((((I.l2a, I.edgeIds), (I.lvBuf, I.nodeMap)), ((I.qBuf, I.keys), (I.elig, I.ord))),
       (((I.ordTmp, I.cnt), (I.off, I.edges)), ((I.nodeOut, I.vOut), ((I.bdOut, I.gBdOut), (I.touched, I.mapOut))))),
      (((a0, a1), (b0, b1)), (c0, c1)),
      ((((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, 0)), (0, 0))))
    with ⟨⟨⟨idx, SC⟩, hPtrC⟩,
      ⟨⟨⟨⟨l2aC, eiC⟩, ⟨lvC, nmC⟩⟩, ⟨⟨qbC, keysC⟩, ⟨eligC, ordC⟩⟩⟩,
       ⟨⟨⟨ordTmpC, cntC⟩, ⟨offC, edgesC⟩⟩, ⟨⟨noC, vOC⟩, ⟨⟨bdOC, gbdOC⟩, ⟨tcC, moC⟩⟩⟩⟩⟩,
      ⟨⟨⟨a0C, a1C⟩, ⟨b0C, b1C⟩⟩, ⟨c0C, c1C⟩⟩,
      ⟨⟨⟨⟨tO, isLO⟩, ⟨dO, szO⟩⟩, ⟨⟨sumIO, nVO⟩, ⟨cNO, cTEO⟩⟩⟩,
       ⟨⟨⟨cAO, cVO⟩, ⟨cEO, cIO⟩⟩, ⟨stDO, uO⟩⟩⟩⟩
  · -- Loop body (`idx < n`)
    obtain ⟨hinv, hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb, hL_keys, hL_elig, hL_ord, hL_ordT,
      hL_cnt, hL_off, hL_ed, hL_no, hL_vO, hL_bdO, hL_gbd, hL_tc, hL_mo⟩ := hinv.val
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
    have hnILP' : I.L.nIsLeafP + SC.nIsLeaf.length < 2 ^ w := by
      rw [hinv.hVA.valid.len_nIsLeaf]; exact hinv.hAd.nIsLeafP
    have hnDP' : I.L.nDegP + SC.nDeg.length < 2 ^ w := by
      rw [hinv.hVA.valid.len_nDeg]; exact hinv.hAd.nDegP
    have hnSP' : I.L.nSizeP + SC.nSize.length < 2 ^ w := by
      rw [hinv.hVA.valid.len_nSize]; exact hinv.hAd.nSizeP
    have hisL_g : SC.nIsLeaf[t]'ht_isL_lt = SC.nIsLeaf.getD t 0 := (List.getD_eq_getElem _ _ ht_isL_lt).symm
    have hd_g : SC.nDeg[t]'ht_deg_lt = SC.nDeg.getD t 0 := (List.getD_eq_getElem _ _ ht_deg_lt).symm
    have hsz_g : SC.nSize[t]'ht_sz_lt = SC.nSize.getD t 0 := (List.getD_eq_getElem _ _ ht_sz_lt).symm
    have hidx1W : idx + 1 < 2 ^ w := by have := hOk.hCaps.wN; wr_omega
    sep_step -- t := mem[qP + idx]
    rw [ht_g]
    sep_apply (pm_sbd_split_nodeMeta I.L SC)
    sep_step -- isL := mem[nIsLeafP + t]
    rw [hisL_g] at hisL; subst hisL
    sep_step -- if isL == 0
    · -- Internal node (`SC.nIsLeaf.getD t 0 = 0`)
      have ht_int : SC.nIsLeaf.getD t 0 = 0 := hcond_1
      have ht_int0 : I.S0.nIsLeaf.getD t 0 = 0 := by
        have := hunv.2.2.1; dsimp only [t] at ht_int ⊢; wr_omega
      have ht_deg : 2 ≤ SC.activeTree.degree ⟨t, ht_cap, hunv.2.1⟩ :=
        hinv.hVA.valid.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, hunv.2.1⟩ ht_int
      sep_step -- d := mem[nDegP + t]
      rw [hd_g] at hd; subst hd
      sep_step -- sz := mem[nSizeP + t]
      rw [hsz_g] at hsz; subst hsz
      sep_apply (pm_sbd_split_nodeMeta I.L SC).symm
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
        have h2 : I.S0.nSize.getD t 0 = sz := hunv.2.2.2.2.symm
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
      have hsz4_w : 4 * sz + 10 < 2 ^ w := by
        have h1 : 4 * sz ≤ 12 * (max I.r I.k + 1) * I.G.edges.card := by
          calc 4 * sz ≤ 4 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 4 hsz_le_3m
            _ = 12 * (max I.r I.k + 1) * I.G.edges.card := by ring
        have := hOk.hwSZ; wr_omega
      have hsumI_eq : sz - d = ∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card := by wr_omega
      have htorRem : torsoRemInc SC t 0 = sz - d := by
        rw [torsoRemInc_zero_eq hinv.hVA ht_deg, hsumI_eq]
      sep_step -- sumI := sz - d
      -- Call `scanTorsoP(sbdDescP, t, l2aP, edgeIdsP)`
      let scanIn : TubrScanIn := ⟨I.G, I.L, SC, t, l2aC, eiC⟩
      have hScan_VA : scanIn.S.ValidAdh scanIn.G := hinv.hVA
      have hScan_act : scanIn.S.nActive.getD scanIn.t 0 = 1 := hunv.2.1
      have hScan_Ad : scanIn.L.AddrsOk scanIn.S w := hinv.hAd
      have hScan_vm0 : SC.hg.vMark = List.replicate SC.hg.capV 0 := hinv.hVA.valid.hg_valid.vMark_zero
      have hScan_eiL : (SC.nodeHalfEdges t).length ≤ eiC.length := by rw [hd_len_he, hL_ei]; have := hOk.heiL; wr_omega
      have hScan_l2aL : (SC.torsoHGraph t).verts.card ≤ l2aC.length := by rw [hL_l2a]; have := hOk.hl2aL; wr_omega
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
        have hcN_w : 2 * d + 1 < 2 ^ w := by wr_omega
        have hcA_w : 1 + 2 * (sz - d) < 2 ^ w := by wr_omega
        have hcV_w : nV + 2 * (sz - d) < 2 ^ w := by wr_omega
        have hcE_w : 4 * d < 2 ^ w := by wr_omega
        have hcI_w : 1 + 4 * (sz - d) < 2 ^ w := by wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        -- Call `sbdInitP(cN, cTE, cA, cV, cE, cI, nV, stDescP)`
        wr_set sp := sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * (sz - d)) (nV + 2 * (sz - d)) (4 * d) (1 + 4 * (sz - d)) nV
        have hsp_le : sp ≤ 150 * sz := phaseMult_sbdSpace_le hd3 hnV_le_sumI (by wr_omega)
        have hsp_pos : 0 < sp := by unfold sp sbdSpace hgSpace; wr_omega
        have hPtrC_le : hPtrC + sp ≤ I.hPtr + I.tankRem := by
          have h1 := hinv.h_hPtr; have h2 := hOk.hCaps.tank; have h3 := hinv.h_hPtr_ge
          have h4 : 150 * tubrSweepRemSize I.S0 qBfs 0 n ≤ 450 * (max I.r I.k + 1) * I.G.edges.card := by
            calc 150 * tubrSweepRemSize I.S0 qBfs 0 n
                ≤ 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) := Nat.mul_le_mul_left 150 hS0_le
              _ = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
          have h5 : 150 * (tubrSweepRemSize I.S0 qBfs (idx + 1) n + sz) =
              150 * tubrSweepRemSize I.S0 qBfs (idx + 1) n + 150 * sz := Nat.mul_add _ _ _
          rw [hS_step, h5] at h1; wr_omega
        have hsp_rem : sp ≤ I.tankRem - (hPtrC - I.hPtr) := by have := hinv.h_hPtr_ge; wr_omega
        have htank_eq : I.tankRem - (hPtrC - I.hPtr) = sp + (I.tankRem - (hPtrC + sp - I.hPtr)) := by
          have := hinv.h_hPtr_ge; wr_omega
        have hsp_w : hPtrC + sp < 2 ^ w := by
          have := hOk.hCaps.wTank; wr_omega
        have hw28 := hOk.hw28
        rw [htank_eq]
        sep_step from (2 * d + 1, 2 * d + 1, 1 + 2 * (sz - d), nV + 2 * (sz - d), 4 * d, 1 + 4 * (sz - d), nV,
          I.tankRem - (hPtrC + sp - I.hPtr))
        have hhPtr_eq : hPtr = hPtrC + sp := by assumption
        subst hhPtr_eq
        wr_set stL := mkSBDLayout hPtrC (2 * d + 1) (2 * d + 1) (1 + 2 * (sz - d)) (nV + 2 * (sz - d)) (4 * d) (1 + 4 * (sz - d)) nV
        have hstAd0 : stL.AddrsOk (emptySBDState (2 * d + 1) (2 * d + 1) (1 + 2 * (sz - d)) (nV + 2 * (sz - d)) (4 * d) (1 + 4 * (sz - d)) nV) w :=
          mkSBDLayout_addrsOk hsp_w
        -- Unpack `pmWorkAssn` around `popTrivP`, `multP`, `liftVertsP`, `swapGMarkP`, `replaceNodeP`!
        have hUnpackW :
            pmWorkAssn lvBufP gMarkBufP nodeMapP qBufP
              keysP eligP ordP ordTmpP cntP offP edgesP
              nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
              lvC nmC qbC keysC eligC ordC ordTmpC cntC offC edgesC
              noC vOC bdOC gbdOC tcC moC a0C a1C b0C b1C c0C c1C =
            Assn.list lvBufP lvC * Assn.list gMarkBufP (List.replicate I.S0.hg.capV 0) *
            Assn.list nodeMapP nmC * Assn.list qBufP qbC *
            tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
              keysC eligC ordC ordTmpC cntC offC edgesC *
            tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
              noC vOC bdOC gbdOC tcC moC a0C a1C b0C b1C c0C c1C := rfl
        sep_apply hUnpackW
        clear hUnpackW
        -- Call `popTrivP`
        have heiRem : edgeIdsRemInc (SC.torsoHGraph t) ei1 0 d = sz - d := by
          rw [edgeIdsRemInc_zero_eq (by rw [hL_ei1]; have := hOk.heiL; wr_omega) hei1_nd hei1_set, hsumI_eq]
        have hH_norm : (SC.torsoHGraph t).IsNormal :=
          ((SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg).isNormal_iff).mp
            (hinv.hVA.valid.toSBD.torso_isNormal ht_deg)
        let popIn : TubrPopIn := ⟨I.G, I.L, SC, t, vm1, l2a1, ei1, lvC, d, nV, stL,
          2 * d + 1, 2 * d + 1, 1 + 2 * (sz - d), nV + 2 * (sz - d), 4 * d, 1 + 4 * (sz - d), nV⟩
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
          dsimp [popIn]; rw [heiRem]; wr_omega
        have hPop_cV : popIn.nV ≤ popIn.capV := by dsimp [popIn]; wr_omega
        have hPop_cVG : popIn.nV ≤ popIn.capVG := by dsimp [popIn]; wr_omega
        have hPop_cE : popIn.d ≤ popIn.capE := by dsimp [popIn]; wr_omega
        have hPop_cI : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capI := by
          dsimp [popIn]; rw [heiRem]; wr_omega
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
        have hSt0_capA : St0.capA = 1 + 2 * (sz - d) := by assumption
        have hSt0_capVG : St0.capVG = nV := by assumption
        have hSt0_capV : St0.hg.capV = nV + 2 * (sz - d) := by assumption
        have hSt0_capE : St0.hg.capE = 4 * d := by assumption
        have hSt0_capI : St0.hg.capI = 1 + 4 * (sz - d) := by assumption
        have hSt0_aN : St0.adhNext = 1 + (sz - d) := by rw [← heiRem]; assumption
        have hSt0_eN : St0.hg.edgeNext = d := by assumption
        have hSt0_num : St0.hg.numEdges = d := by assumption
        have hSt0_iN : St0.hg.incNext = 1 + (sz - d) := by rw [← heiRem]; assumption
        have hSt0_tot : St0.hg.totalInc = sz - d := by rw [← heiRem]; assumption
        have hSt0_deg : ∀ lv < nV + 2 * (sz - d), St0.hg.vDeg.getD lv 0 ≤ d := by assumption
        have hL_lv1 : lv1.length = I.lvBuf.length := (by assumption : lv1.length = lvC.length).trans hL_lv
        have hSt0_Ad : stL.AddrsOk St0 w := by assumption
        -- Pack untouched buffers before `multP`!
        have hMultFr :
            sbdAssn I.L SC * Assn.tank (hPtrC + sp) (I.tankRem - (hPtrC + sp - I.hPtr)) *
            Assn.list qP qBfs * Assn.list l2aP l2a1 * Assn.list edgeIdsP ei1 *
            Assn.list lvBufP lv1 * Assn.list gMarkBufP (List.replicate I.S0.hg.capV 0) *
            Assn.list nodeMapP nmC * Assn.list qBufP qbC =
            pmFrame (sbdAssn I.L SC * Assn.tank (hPtrC + sp) (I.tankRem - (hPtrC + sp - I.hPtr)) *
              Assn.list qP qBfs * Assn.list l2aP l2a1 * Assn.list edgeIdsP ei1 *
              Assn.list lvBufP lv1 * Assn.list gMarkBufP (List.replicate I.S0.hg.capV 0) *
              Assn.list nodeMapP nmC * Assn.list qBufP qbC) := (pmFrame_eq _).symm
        sep_apply hMultFr
        -- Call `multP`
        let Gc := compactHGraph (SC.torsoHGraph t) (fun av => vm1.getD av 0 - 1)
        let mIn : TubrMultIn := ⟨Gc, stL, St0, ei1.take d, d, nV, I.k,
          keysC, eligC, ordC, ordTmpC, cntC, offC, edgesC, noC, vOC, bdOC, gbdOC, tcC, moC⟩
        have hm_eiL : (ei1.take d).length = d := by rw [List.length_take, Nat.min_eq_left hPop_eiL]
        have hm_verts : Gc.verts = Finset.range nV := hcomp.compact_verts
        have hm_noGeK : ∀ Y : Finset ℕ, I.k ≤ Y.card → Gc.classCount Y ≤ 1 := by
          apply classCount_le_one_of_no_multViolator_ge_k
          have hnoT := torso_no_multViolator_ge_k hinv.hVA.valid.toSBD hOk.hnorm hOk.hmult
            (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg
          have hIso := hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg)
          intro A hA e he
          have hAim := (hIso.isMultViolator_iff hA.1).mpr hA
          rw [← hIso.card_inc_eq (hA.1 he)]
          exact hnoT _ hAim _ (Finset.mem_image_of_mem _ he)
        have hSt0_nN : St0.nodeNext = d + 1 := by rw [hTriv0.nodeNext_eq, hm_eiL]
        have hSt0_teN : St0.teNext = d + 1 := by rw [hTriv0.teNext_eq, hm_eiL]
        have hSt0_vN : St0.vNext = nV := hTriv0.vNext_eq
        have hSt0_nSz0 : St0.nSize.getD 0 0 = sz := by
          rw [hTriv0.nSize_root, hm_eiL]
          have hsumGc : ((List.range d).map fun i => (Gc.inc ((ei1.take d).getD i 0)).card).sum = sz - d := by
            have h1 := hTriv0.structV.hg_valid.totalInc_eq
            rw [hTriv0.hg_edges, hm_eiL] at h1
            have h2 : ∑ e ∈ Finset.range d, (St0.hg.toHGraph.inc e).card =
                ((List.range d).map fun i => (Gc.inc ((ei1.take d).getD i 0)).card).sum := by
              rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
              exact Finset.sum_congr rfl fun j hj => by
                rw [hTriv0.hg_inc j (by rw [hm_eiL]; exact Finset.mem_range.mp hj)]
            dsimp only [Gc] at h2 ⊢
            wr_omega
          dsimp only [Gc] at hsumGc
          wr_omega
        have hm_keysL : d * I.k ≤ keysC.length := by
          rw [hL_keys]; exact (Nat.mul_le_mul_right I.k hd_le_3m).trans hOk.hkeysL
        have hm_eligL : d ≤ eligC.length := by rw [hL_elig]; exact hd_le_3m.trans hOk.heligL
        have hm_ordL : d ≤ ordC.length := by rw [hL_ord]; exact hd_le_3m.trans hOk.hordL
        have hm_ordTL : d ≤ ordTmpC.length := by rw [hL_ordT]; exact hd_le_3m.trans hOk.hordTmpL
        have hm_cntL : nV + 1 ≤ cntC.length := by
          rw [hL_cnt]
          have h1 : nV + 1 ≤ 3 * (max I.r I.k + 1) * I.G.edges.card + 1 := Nat.add_le_add_right ((hnV_le_sumI.trans (Nat.sub_le sz d)).trans hsz_le_3m) 1
          exact h1.trans hOk.hcntL
        have hm_offL : d + 1 ≤ offC.length := by rw [hL_off]; exact (Nat.add_le_add_right hd_le_3m 1).trans hOk.hoffL
        have hm_edL : d ≤ edgesC.length := by rw [hL_ed]; exact hd_le_3m.trans hOk.hedgesL
        have hm_noL : d ≤ noC.length := by rw [hL_no]; exact hd_le_3m.trans hOk.hnoL
        have hm_vOL : sz - d ≤ vOC.length := by rw [hL_vO]; exact (Nat.sub_le sz d).trans (hsz_le_3m.trans hOk.hvOL)
        have hm_bdOL : sz - d ≤ bdOC.length := by rw [hL_bdO]; exact (Nat.sub_le sz d).trans (hsz_le_3m.trans hOk.hbdOL)
        have hm_gbdL : sz - d ≤ gbdOC.length := by rw [hL_gbd]; exact (Nat.sub_le sz d).trans (hsz_le_3m.trans hOk.hgbdOL)
        have hm_tcL : 2 * (sz - d) ≤ tcC.length := by
          rw [hL_tc]
          have h1 : 2 * (sz - d) ≤ 6 * (max I.r I.k + 1) * I.G.edges.card := by
            calc 2 * (sz - d) ≤ 2 * (3 * (max I.r I.k + 1) * I.G.edges.card) :=
                  Nat.mul_le_mul_left 2 ((Nat.sub_le sz d).trans hsz_le_3m)
              _ = 6 * (max I.r I.k + 1) * I.G.edges.card := by ring
          exact h1.trans hOk.htcL
        have hm_moL : d ≤ moC.length := by rw [hL_mo]; exact hd_le_3m.trans hOk.hmoL
        have hm_dkW : d * I.k + 1 < 2 ^ w := by
          have := Nat.mul_le_mul_right I.k hd_le_3m; have := hOk.hwDK; wr_omega
        have hm_kW : I.k + 1 < 2 ^ w := by
          have := hOk.hwDK; have := hOk.hk; have : I.k ≤ d * I.k := Nat.le_mul_of_pos_left I.k (by wr_omega); wr_omega
        have hkeysP' : keysP + keysC.length < 2 ^ w := by rw [hL_keys]; exact hkeysP
        have heligP' : eligP + eligC.length < 2 ^ w := by rw [hL_elig]; exact heligP
        have hordP' : ordP + ordC.length < 2 ^ w := by rw [hL_ord]; exact hordP
        have hordTmpP' : ordTmpP + ordTmpC.length < 2 ^ w := by rw [hL_ordT]; exact hordTmpP
        have hcntP' : cntP + cntC.length < 2 ^ w := by rw [hL_cnt]; exact hcntP
        have hoffP' : offP + offC.length < 2 ^ w := by rw [hL_off]; exact hoffP
        have hedgesP' : edgesP + edgesC.length < 2 ^ w := by rw [hL_ed]; exact hedgesP
        have hnoP' : nodeOutP + noC.length < 2 ^ w := by rw [hL_no]; exact hnoP
        have hvOP' : vOutP + vOC.length < 2 ^ w := by rw [hL_vO]; exact hvOP
        have hbdOP' : bdOutP + bdOC.length < 2 ^ w := by rw [hL_bdO]; exact hbdOP
        have hgbdOP' : gBdOutP + gbdOC.length < 2 ^ w := by rw [hL_gbd]; exact hgbdOP
        have htcP' : tcP + tcC.length < 2 ^ w := by rw [hL_tc]; exact htcP
        have hmoP' : moP + moC.length < 2 ^ w := by rw [hL_mo]; exact hmoP
        have hm_degW : ∀ lv < St0.hg.capV, St0.hg.vDeg.getD lv 0 + 3 * d + 3 < 2 ^ w := fun lv hlv => by
          have := hSt0_deg lv (hSt0_capV ▸ hlv); exact lt_of_le_of_lt (by wr_linarith) hsz4_w
        have hm_4W : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (le_of_lt hOk.hw28)
        have hm_hk : 1 ≤ I.k := hOk.hk
        obtain ⟨hm_cN, hm_cTE, hm_cA, hm_cV, hm_cE, hm_cI, hm_wN, hm_w2TE, hm_wA, hm_wV, hm_w2s,
          hm_wNum, hm_wTot, hm_wSz, hm_wDs, hm_wNV⟩ :=
          pm_st0_bounds hd3 hsz_ge_d hnV_le_sumI hsz4_w
            hSt0_nN hSt0_teN hSt0_aN hSt0_vN hSt0_eN hSt0_num hSt0_iN hSt0_tot hSt0_nSz0
            hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI
        have hm_vOL' : St0.hg.totalInc ≤ vOC.length := hSt0_tot.symm ▸ hm_vOL
        have hm_bdOL' : St0.hg.totalInc ≤ bdOC.length := hSt0_tot.symm ▸ hm_bdOL
        have hm_gbdL' : St0.hg.totalInc ≤ gbdOC.length := hSt0_tot.symm ▸ hm_gbdL
        have hm_tcL' : 2 * St0.hg.totalInc ≤ tcC.length := hSt0_tot.symm ▸ hm_tcL
        sep_step from mIn
        wr_set St1 := St'; wr_set keys1 := keys'; wr_set elig1 := elig'; wr_set ord1 := ord'
        wr_set ordTmp1 := ordTmp'; wr_set cnt1 := cnt'; wr_set off1 := off'; wr_set edges1 := edges'
        wr_set no1 := nodeOut'; wr_set vO1 := vOut'; wr_set bdO1 := bdOut'; wr_set gbdO1 := gBdOut'
        wr_set tc1 := touched'; wr_set mo1 := mapOut'
        wr_set a01 := a0'; wr_set a11 := a1'; wr_set b01 := b0'; wr_set b11 := b1'; wr_set c01 := c0'; wr_set c11 := c1'
        have hMultP : TubrMultPost mIn St1 := by assumption
        have hSt1_Ad : stL.AddrsOk St1 w := by assumption
        have hL_keys1 : keys1.length = I.keys.length := (by assumption : keys1.length = keysC.length).trans hL_keys
        have hL_elig1 : elig1.length = I.elig.length := (by assumption : elig1.length = eligC.length).trans hL_elig
        have hL_ord1 : ord1.length = I.ord.length := (by assumption : ord1.length = ordC.length).trans hL_ord
        have hL_ordT1 : ordTmp1.length = I.ordTmp.length := (by assumption : ordTmp1.length = ordTmpC.length).trans hL_ordT
        have hL_cnt1 : cnt1.length = I.cnt.length := (by assumption : cnt1.length = cntC.length).trans hL_cnt
        have hL_off1 : off1.length = I.off.length := (by assumption : off1.length = offC.length).trans hL_off
        have hL_ed1 : edges1.length = I.edges.length := (by assumption : edges1.length = edgesC.length).trans hL_ed
        have hL_no1 : no1.length = I.nodeOut.length := (by assumption : no1.length = noC.length).trans hL_no
        have hL_vO1 : vO1.length = I.vOut.length := (by assumption : vO1.length = vOC.length).trans hL_vO
        have hL_bdO1 : bdO1.length = I.bdOut.length := (by assumption : bdO1.length = bdOC.length).trans hL_bdO
        have hL_gbd1 : gbdO1.length = I.gBdOut.length := (by assumption : gbdO1.length = gbdOC.length).trans hL_gbd
        have hL_tc1 : tc1.length = I.touched.length := (by assumption : tc1.length = tcC.length).trans hL_tc
        have hL_mo1 : mo1.length = I.mapOut.length := (by assumption : mo1.length = moC.length).trans hL_mo
        sep_apply hMultFr.symm
        clear hMultFr
        -- Pack `tubrMult` scratch into one opaque frame for `liftVertsP`, `swapGMarkP`, `replaceNodeP`!
        have hPostMultFr :
            Assn.tank (hPtrC + sp) (I.tankRem - (hPtrC + sp - I.hPtr)) *
            Assn.list qP qBfs * Assn.list edgeIdsP ei1 * Assn.list lvBufP lv1 *
            tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
              keys1 elig1 ord1 ordTmp1 cnt1 off1 edges1 *
            tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
              no1 vO1 bdO1 gbdO1 tc1 mo1 a01 a11 b01 b11 c01 c11 =
            pmFrame (Assn.tank (hPtrC + sp) (I.tankRem - (hPtrC + sp - I.hPtr)) *
              Assn.list qP qBfs * Assn.list edgeIdsP ei1 * Assn.list lvBufP lv1 *
              tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
                keys1 elig1 ord1 ordTmp1 cnt1 off1 edges1 *
              tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
                no1 vO1 bdO1 gbdO1 tc1 mo1 a01 a11 b01 b11 c01 c11) := (pmFrame_eq _).symm
        sep_apply hPostMultFr
        -- Call `liftVertsP(stDescP, l2aP, nV)`
        have hSt1_vN_le : St1.vNext ≤ nV + 2 * (sz - d) := by
          have h := hMultP.vNext_le; dsimp only [mIn] at h; rw [hSt0_vN, hSt0_tot] at h; exact h
        have hSt1_aN_le : St1.adhNext ≤ 1 + 2 * (sz - d) := by
          have h := hMultP.adhNext_le; dsimp only [mIn] at h; rw [hSt0_aN, hSt0_tot] at h
          exact h.trans (by ring_nf; exact le_rfl)
        have hSt1_nN_le : St1.nodeNext ≤ 2 * d + 1 := by
          have h := hMultP.nodeNext_le; dsimp only [mIn] at h; rw [hSt0_nN] at h
          exact h.trans (by ring_nf; exact le_rfl)
        have hSt1_teN_le : St1.teNext ≤ 2 * d + 1 := by
          have h := hMultP.teNext_le; dsimp only [mIn] at h; rw [hSt0_teN] at h
          exact h.trans (by ring_nf; exact le_rfl)
        let liftIn : TubrLiftIn := ⟨stL, St1, l2a1, nV⟩
        have hLift_Ad : liftIn.L.AddrsOk liftIn.St w := hSt1_Ad
        have hLift_sv : St1.StructValid := hMultP.validAdh.valid.toStructValid
        have hLift_l2a : nV ≤ l2a1.length := hcomp.len_l2a
        have hLift_vNW : St1.vNext + 1 < 2 ^ w := by exact lt_of_le_of_lt (by wr_linarith) hsz4_w
        have hLift_aNW : St1.adhNext + 1 < 2 ^ w := by exact lt_of_le_of_lt (by wr_linarith) hsz4_w
        sep_step from liftIn
        -- Call `swapGMarkP(stDescP, gMarkBufP)`
        have hstD_w : stL.descP + 23 < 2 ^ w := hSt1_Ad.descP
        have hgm_SC : gMarkBufP + SC.hg.capV < 2 ^ w := by rw [hinv.hCapsEq.2.2.2.2.1]; exact hgmP
        sep_apply (congrArg (fun c => Assn.list gMarkBufP (List.replicate c 0)) hinv.hCapsEq.2.2.2.2.1.symm)
        sep_step from (stL, St1, l2a1, nV, SC.hg.capV)
        -- Call `replaceNodeP(sbdDescP, t, stDescP, nodeMapP, qBufP)`
        wr_set StL := liftedSBDStateSafe St1 l2a1 nV SC.hg.capV
        wr_set stL' : SBDLayout := { stL with gMarkP := gMarkBufP }
        have hH_lt_vN : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.vNext := fun av hav => by
          obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
          rw [SC.torsoHGraph_inc_of_mem he] at hve
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          exact (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half ⟨t, ht_cap, hunv.2.1⟩ ht_deg h hh).1 av hve).1
        have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav =>
          lt_of_lt_of_le (hH_lt_vN av hav) hinv.hVA.valid.vNext_le
        have hSt1_capVG : St1.capVG = nV := hMultP.caps.2.2.2.1.trans hSt0_capVG
        obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hMultP.validAdh hSt1_capVG hH_lt
        have hvGlob_lt : ∀ i < StL.vNext, StL.vGlob.getD i 0 < SC.vNext :=
          liftedSBDStateSafe_vGlob_lt hnV1 hcomp hH_lt_vN hMultP.validAdh.valid.vNext_le
        have hStL_Ad : stL'.AddrsOk StL w := hSt1_Ad.swap_gMark_safe hgm_SC
        -- Bound `nI, nE, sA, nL, sDst` for `sbdReplaceNodeSpec`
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
                  rw [((hl_props hVAl).2.1 u v hadj).2.1]; exact (hMultP.seps u v hadj hu2 hv2).1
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
        have hStL_vN_le : StL.vNext ≤ 3 * sz := by change St1.vNext ≤ 3 * sz; wr_omega
        let repIn : ReplaceNodeIn := ⟨I.L, stL', I.G, SC, StL, t, nmC, qbC⟩
        have hRep_VA : repIn.S.ValidAdh repIn.G := hinv.hVA
        have hRep_Ad : repIn.L.AddrsOk repIn.S w := hinv.hAd
        obtain ⟨hRep_nmL0, hRep_qbL0, hRep_vCap, hRep_nCap, hRep_teCap, hRep_aCap,
          hRep_eCap, hRep_iCap, hRep_numW, hRep_totW, hRep_degW,
          hRep_2teW, hRep_sAW, hRep_sDW⟩ :=
          pm_rep_bounds hOk hinv hD0_le hS0_le hD_t hS_step hd_le_3m hsz4_w
            (hStL_nN ▸ hSt1_nN_le) hStL_vN_le hnI_le2 hnI_le hnE_le hnL_le hsA_le hsDst_le
        have hRep_nmL : StL.nodeNext ≤ nmC.length := by rw [hL_nm]; exact hRep_nmL0
        have hRep_qbL : countIntNodes StL StL.nodeNext ≤ qbC.length := by rw [hL_qb]; exact hRep_qbL0
        have hnmP' : nodeMapP + nmC.length < 2 ^ w := by rw [hL_nm]; exact hnmP
        have hqbP' : qBufP + qbC.length < 2 ^ w := by rw [hL_qb]; exact hqbP
        have ht_ex : ∃ (ht_cap : t < SC.capN) (ht_act : SC.nActive.getD t 0 = 1),
            2 ≤ SC.activeTree.degree ⟨t, ht_cap, ht_act⟩ := ⟨ht_cap, hunv.2.1, ht_deg⟩
        sep_step from repIn
        wr_set nm1 := nodeMap'; wr_set qb1 := qBuf'
        have hL_nm1 : nm1.length = I.nodeMap.length := (by assumption : nm1.length = nmC.length).trans hL_nm
        have hL_qb1 : qb1.length = I.qBuf.length := (by assumption : qb1.length = qbC.length).trans hL_qb
        have hR : IsReplacedState SC StL S' t nm1 := by assumption
        have hVA' : S'.ValidAdh I.G := by assumption
        have hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hS'_iN : S'.hg.incNext = SC.hg.incNext + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_num : S'.hg.numEdges = SC.hg.numEdges + 2 * countIntEdges StL StL.teNext := by assumption
        have hS'_tot : S'.hg.totalInc ≤ SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_vDeg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hAd' : I.L.AddrsOk S' w := by assumption
        -- Extract `gMarkBufP` back untouched and discard the rest of `StL` into `Assn.gc`!
        sep_apply (sbdAssn_extract_gMark stL' StL)
        have hgm_eq : StL.gMark = List.replicate I.S0.hg.capV 0 := by
          dsimp only [StL, liftedSBDStateSafe, liftedSBDState]; rw [hinv.hCapsEq.2.2.2.2.1]
        rw [hgm_eq]
        sep_apply hPostMultFr.symm
        clear hPostMultFr
        -- Repack `pmWorkAssn`!
        have hPackW :
            Assn.list lvBufP lv1 * Assn.list gMarkBufP (List.replicate I.S0.hg.capV 0) *
            Assn.list nodeMapP nm1 * Assn.list qBufP qb1 *
            tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
              keys1 elig1 ord1 ordTmp1 cnt1 off1 edges1 *
            tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
              no1 vO1 bdO1 gbdO1 tc1 mo1 a01 a11 b01 b11 c01 c11 =
            pmWorkAssn lvBufP gMarkBufP nodeMapP qBufP
              keysP eligP ordP ordTmpP cntP offP edgesP
              nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
              lv1 nm1 qb1 keys1 elig1 ord1 ordTmp1 cnt1 off1 edges1
              no1 vO1 bdO1 gbdO1 tc1 mo1 a01 a11 b01 b11 c01 c11 := rfl
        sep_apply hPackW
        clear hPackW
        -- Bound `replaceNodeWork SC StL`!
        have hStL_adh_le : hVAl.valid.toSBD.adhSize ≤ max I.r I.k := by
          rw [(hl_props hVAl).1]
          have hGc_rk : Gc.rank ≤ max I.r I.k := by
            have hIso := hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg)
            rw [← hIso.rank_eq]
            exact (torso_rank_le_max hinv.hVA hOk.hrk
              (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg).1
          exact (adhSize_le_of_internal_lt hMultP.validAdh.valid.toSBD hGc_rk
            (fun x y hxy hx hy => (hMultP.seps x y hxy hx hy).1)).trans
            (max_le (by dsimp only [mIn]; wr_omega) (le_refl _))
        have hRepW_le : replaceNodeWork SC StL ≤
            50 * (nV + 2 * (sz - d)) + 600 * (2 * d + 1) * max I.r I.k + 500 * sz + 4200 * d + 3000 := by
          have h1 := tubrReplaceNode_cost_bound hinv.hVA ht_cap hunv.2.1 ht_deg hVAl hStL_adh_le
            (by rw [hd_card]; exact hSt1_nN_le) (by rw [hd_card]; exact hSt1_teN_le) hSt1_vN_le
          have hsz_tor : (SC.torsoHGraph t).size = sz := by
            unfold HGraph.size; rw [hd_card]; wr_omega
          rw [hd_card, hsz_tor] at h1; exact h1
        have hInv' := phaseMult_step_refine hOk hinv hidx_lt ht_int ht_deg hcomp rfl rfl rfl rfl
          hSt0_nN hSt0_teN hSt0_vN hSt0_capVG hSt0_tot hVbig hMultP hR hVA' hAd'
          hS'_eN hS'_iN hS'_num hS'_tot hS'_vDeg (Nat.le_add_right _ _) (Nat.add_le_add_left hsp_le hPtrC)
        sep_step -- idx := idx + 1
        · unfold pmPot
          have hcr := phaseMult_step_cost_arith hd3 hnV_le_sumI (by wr_omega) hSt1_vN_le hSt1_aN_le hRepW_le
          dsimp only [scanIn, popIn, mIn, liftIn, repIn]
          rw [hd_len_he, htorRem, heiRem, hSt0_tot, hS_step, Nat.mul_add]
          wr_omega
        · exact ⟨⟨hInv', hL_l2a1, hL_ei1, hL_lv1, hL_nm1, hL_qb1, hL_keys1, hL_elig1, hL_ord1, hL_ordT1,
            hL_cnt1, hL_off1, hL_ed1, hL_no1, hL_vO1, hL_bdO1, hL_gbd1, hL_tc1, hL_mo1⟩⟩
      · -- Skip small torso (`nV ≤ 6 * chipH k`): reset `vMark` and advance!
        have hRst_VA : SC.ValidAdh I.G := hinv.hVA
        have hRst_act : SC.nActive.getD t 0 = 1 := hunv.2.1
        have hRst_Ad : I.L.AddrsOk SC w := hinv.hAd
        have hRst_nVW : nV + 1 < 2 ^ w := by have := hOk.hwSZ; wr_omega
        sep_step from (I.G, I.L, SC, t, nV, l2a1, vm1)
        have hInv' := phaseMult_step_skip hinv hidx_lt (Or.inr (hnV_eq ▸ hcond_2))
        sep_step -- idx := idx + 1
        · unfold pmPot
          dsimp only [scanIn]
          rw [hd_len_he, htorRem, hS_step, Nat.mul_add]
          have hsz_pos : 1 ≤ sz := by
            have h1 := ht_deg; have h2 := hinv.hVA.valid.nDeg_eq_degree ⟨t, ht_cap, hunv.2.1⟩
            dsimp only at h2; wr_omega
          have hunit_ge : 1000 ≤ tubrPhaseMultUnit I.k I.r := by unfold tubrPhaseMultUnit; wr_omega
          have hmul_ge : 1000 * sz ≤ tubrPhaseMultUnit I.k I.r * sz := Nat.mul_le_mul_right sz hunit_ge
          have hnV_le : nV ≤ sz := by rw [hnV_eq]; wr_omega
          wr_omega
        · exact ⟨⟨hInv', hL_l2a1, hL_ei1, hL_lv, hL_nm, hL_qb, hL_keys, hL_elig, hL_ord, hL_ordT,
            hL_cnt, hL_off, hL_ed, hL_no, hL_vO, hL_bdO, hL_gbd, hL_tc, hL_mo⟩⟩
    · -- Skip leaf (`SC.nIsLeaf.getD t 0 ≠ 0`)!
      sep_apply (pm_sbd_split_nodeMeta I.L SC).symm
      have hInv' := phaseMult_step_skip hinv hidx_lt (Or.inl hcond_1)
      sep_step -- idx := idx + 1
      · unfold pmPot
        have hS_step := tubrSweepRemSize_step I.S0 qBfs hidx_lt
        have hle := Nat.mul_le_mul_left (tubrPhaseMultUnit I.k I.r)
          (show tubrSweepRemSize I.S0 qBfs (idx + 1) n ≤ tubrSweepRemSize I.S0 qBfs idx n by wr_omega)
        wr_omega
      · exact ⟨⟨hInv', hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb, hL_keys, hL_elig, hL_ord, hL_ordT,
          hL_cnt, hL_off, hL_ed, hL_no, hL_vO, hL_bdO, hL_gbd, hL_tc, hL_mo⟩⟩
  · -- Loop exit (`idx = n`)
    obtain ⟨hinv, hL_l2a, hL_ei, hL_lv, hL_nm, hL_qb, hL_keys, hL_elig, hL_ord, hL_ordT,
      hL_cnt, hL_off, hL_ed, hL_no, hL_vO, hL_bdO, hL_gbd, hL_tc, hL_mo⟩ := hinv.val
    have hidx_eq : idx = n := by have := hinv.hidx; wr_omega
    subst hidx_eq
    obtain ⟨hAfter, hPool⟩ := phaseMult_exit hOk hinv
    have hAd' := hinv.hAd
    have hq_eq : qBfs.length = I.q.length := hqBfs_len.trans hOk.hqL.symm
    sep_apply (pmScr_split qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      keysP eligP ordP ordTmpP cntP offP edgesP
      nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P I.S0.hg.capV
      qBfs l2aC eiC lvC nmC qbC keysC eligC ordC ordTmpC cntC offC edgesC
      noC vOC bdOC gbdOC tcC moC a0C a1C b0C b1C c0C c1C).symm
    have hpot_ge : 40 ≤ pmPot I qBfs idx idx := by unfold pmPot; wr_omega
    sep_run
  · -- Initial loop credit
    unfold pmPot tubrPhaseMultCost
    have h1 : tubrPhaseMultUnit I.k I.r * tubrSweepRemSize I.S0 qBfs 0 n ≤
        tubrPhaseMultUnit I.k I.r * (3 * (max I.r I.k + 1) * I.G.edges.card) :=
      Nat.mul_le_mul_left _ hS0_le
    wr_omega
  · exact ⟨⟨hInitInv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end MinorDecomp
