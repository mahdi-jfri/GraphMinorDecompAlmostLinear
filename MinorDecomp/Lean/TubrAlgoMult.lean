module

public import MinorDecomp.Lean.TubrAlgoMultHelpers
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)

This file implements and verifies `tubrMult`, the deterministic Word-RAM algorithm for
**Korhonen, Lemma 13.10**: given `k ≥ 1` and a compact trivial star superbranch decomposition
`St0` of a normal hypergraph `Gc` that has no multiplicity-violators of rank `≥ k`, `tubrMult`
groups the edges of `Gc` of rank `< k` by their vertex sets using canonical keys and LSD radix
sort, and splits off `L - 1` copies from every multiplicity class of size `L ≥ 3` via
`sbdSplitFamily` (Lemma 8.3).

Running time: `O((k² + 1) · (‖Gc‖ + 1))` (parameter-free, fixed word size).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Procedure: `tubrMult` (Korhonen, Lemma 13.10) -/

/-- **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)**: decompose multiplicity-`3`-violators
of a normal hypergraph stored in a compact trivial star `SBDState` at `stDescP`. -/
wram_def tubrMult (multKeysP radixSortP multRunsP splitFamP : ℕ)
    (stDescP, d, nV, k,
     keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  if d < 4 {
    return 0
  } else {
    if nV < k {
      return 0
    } else {
      hgDescP := mem[stDescP + 1]
      eSizeP  := mem[hgDescP + 5]
      eIncHP  := mem[hgDescP + 6]
      incVP   := mem[hgDescP + 8]
      eiNextP := mem[hgDescP + 12]
      m := multKeysP(eSizeP, eIncHP, incVP, eiNextP, d, k, nV, keysP, eligP)
      nBkt := nV + 1
      u := radixSortP(keysP, ordP, ordTmpP, cntP, m, k, nBkt)
      numParts := multRunsP(keysP, eligP, ordP, m, k, offP, edgesP)
      u := splitFamP(stDescP, 0, offP, edgesP, numParts,
                     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
      return 0
    }
  }
}

/-! ## Input, scratch bundle, and postcondition structures -/

/-- Input bundle for `tubrMultSpec`. -/
structure TubrMultIn where
  Gc : HGraph ℕ ℕ
  stL : SBDLayout
  St0 : SBDState
  edgeIds : List ℕ
  d : ℕ
  nV : ℕ
  k : ℕ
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

/-- Packed spatial bundle for the sorting + CSR scratch arrays of `tubrMult`. -/
def tubrMultSortAssn (keysP eligP ordP ordTmpP cntP offP edgesP : ℕ)
    (keys elig ord ordTmp cnt off edges : List ℕ) : Assn :=
  Assn.list keysP keys * Assn.list eligP elig * Assn.list ordP ord *
  Assn.list ordTmpP ordTmp * Assn.list cntP cnt * Assn.list offP off *
  Assn.list edgesP edges

/-- Packed spatial bundle for the `sbdSplitFamily` scratch arrays of `tubrMult`. -/
def tubrMultSplitAssn (nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) : Assn :=
  Assn.list nodeOutP nodeOut * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
  Assn.list gBdOutP gBdOut * Assn.list tcP touched * Assn.list moP mapOut *
  (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

/-- Postcondition of **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)** on `St'`. -/
structure TubrMultPost (I : TubrMultIn) (St' : SBDState) : Prop where
  validAdh : St'.ValidAdh I.Gc
  seps : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
    2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < I.k ∧
      I.Gc.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  torsos : ∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
    (validAdh.valid.toSBD.torso z).verts.card < I.k ∨
    ((validAdh.valid.toSBD.torso z).multiplicity ≤ 3 ∧
     (∀ p ≥ 1, (∀ D : Finset ℕ, ¬ I.Gc.IsSmallChip (chipS p) (chipH p) p D) →
       ∀ D : Finset St'.ActiveNode, ¬ (validAdh.valid.toSBD.torso z).IsSmallChip (chipS p) (chipH p) p D) ∧
     (∀ p ≥ 1, (∀ D : Finset ℕ, ¬ I.Gc.IsBigChip (chipH p) p D) →
       ∀ D : Finset St'.ActiveNode, ¬ (validAdh.valid.toSBD.torso z).IsBigChip (chipH p) p D) ∧
     (I.Gc.IsTangleUnbreakable I.k → (validAdh.valid.toSBD.torso z).IsTangleUnbreakable I.k))
  caps : St'.capN = I.St0.capN ∧ St'.capTE = I.St0.capTE ∧ St'.capA = I.St0.capA ∧
    St'.capVG = I.St0.capVG ∧ St'.hg.capV = I.St0.hg.capV ∧ St'.hg.capE = I.St0.hg.capE ∧
    St'.hg.capI = I.St0.hg.capI
  nodeNext_le : St'.nodeNext ≤ I.St0.nodeNext + I.d
  teNext_le : St'.teNext ≤ I.St0.teNext + I.d
  adhNext_le : St'.adhNext ≤ I.St0.adhNext + I.St0.hg.totalInc
  vNext_le : St'.vNext ≤ I.St0.vNext + 2 * I.St0.hg.totalInc
  edgeNext_le : St'.hg.edgeNext ≤ I.St0.hg.edgeNext + 3 * I.d
  incNext_le : St'.hg.incNext ≤ I.St0.hg.incNext + 3 * I.St0.hg.totalInc
  totInc_le : St'.hg.totalInc ≤ I.St0.hg.totalInc + 2 * I.St0.hg.totalInc

/-- Helper: total incidence sum of any nodup subset of `range d` in `St0.hg` is `≤ St0.hg.totalInc`. -/
private lemma sum_inc_nodup_le_totalInc {S : HGState} {d : ℕ} {es : List ℕ}
    (hV : S.Valid) (hedges : S.toHGraph.edges = Finset.range d)
    (hnd : es.Nodup) (hsub : ∀ e ∈ es, e < d) :
    (es.map fun e => (S.toHGraph.inc e).card).sum ≤ S.totalInc := by
  have hsum_eq : (es.map fun e => (S.toHGraph.inc e).card).sum =
      ∑ e ∈ es.toFinset, (S.toHGraph.inc e).card := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum_eq]
  have hsubF : es.toFinset ⊆ S.toHGraph.edges := by
    intro e he; rw [hedges, Finset.mem_range]; exact hsub e (List.mem_toFinset.mp he)
  have hle1 : ∑ e ∈ es.toFinset, (S.toHGraph.inc e).card ≤
      ∑ e ∈ S.toHGraph.edges, (S.toHGraph.inc e).card :=
    Finset.sum_le_sum_of_subset hsubF
  rw [← hV.totalInc_eq] at hle1
  exact hle1

/-- Specification of **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)**. -/
def tubrMultSpec (w : ℕ) : Spec TubrMultIn where
  pre := fun I args =>
    ⨆ (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (ordTmpP : ℕ) (cntP : ℕ) (offP : ℕ) (edgesP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let sumI := I.St0.hg.totalInc
      ⌜args = [I.stL.descP, I.d, I.nV, I.k,
          keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        1 ≤ I.k ∧
        I.edgeIds.length = I.d ∧
        TrivSBDInv I.Gc I.nV I.edgeIds I.St0 ∧
        I.Gc.verts = Finset.range I.nV ∧
        (∀ Y : Finset ℕ, I.k ≤ Y.card → I.Gc.classCount Y ≤ 1) ∧
        -- Capacities of `St0` for up to `d` splits with total incidence `≤ sumI`
        I.St0.nodeNext + I.d ≤ I.St0.capN ∧
        I.St0.teNext + I.d ≤ I.St0.capTE ∧
        I.St0.adhNext + sumI ≤ I.St0.capA ∧
        I.St0.vNext + 2 * sumI ≤ I.St0.hg.capV ∧
        I.St0.hg.edgeNext + 3 * I.d ≤ I.St0.hg.capE ∧
        I.St0.hg.incNext + 3 * sumI ≤ I.St0.hg.capI ∧
        -- Scratch buffer sizes
        I.d * I.k ≤ I.keys.length ∧ I.d ≤ I.elig.length ∧ I.d ≤ I.ord.length ∧
        I.d ≤ I.ordTmp.length ∧ I.nV + 1 ≤ I.cnt.length ∧ I.d + 1 ≤ I.off.length ∧
        I.d ≤ I.edges.length ∧ I.d ≤ I.nodeOut.length ∧
        sumI ≤ I.vOut.length ∧ sumI ≤ I.bdOut.length ∧ sumI ≤ I.gBdOut.length ∧
        2 * sumI ≤ I.touched.length ∧ I.d ≤ I.mapOut.length ∧
        -- Word bounds
        I.St0.nodeNext + I.d < 2 ^ w ∧
        2 * (I.St0.teNext + I.d) < 2 ^ w ∧
        I.St0.adhNext + sumI < 2 ^ w ∧
        I.St0.vNext + 2 * sumI + 1 < 2 ^ w ∧
        2 * sumI + 1 < 2 ^ w ∧
        I.St0.hg.numEdges + 2 * I.d + 4 < 2 ^ w ∧
        I.St0.hg.totalInc + 3 * sumI < 2 ^ w ∧
        (∀ lv < I.St0.hg.capV, I.St0.hg.vDeg.getD lv 0 + 3 * I.d + 3 < 2 ^ w) ∧
        I.St0.nSize.getD 0 0 + sumI + 2 < 2 ^ w ∧
        I.d + 2 * sumI + 2 < 2 ^ w ∧
        I.d * I.k + 1 < 2 ^ w ∧ I.k + 1 < 2 ^ w ∧ I.nV + 2 < 2 ^ w ∧ 4 < 2 ^ w ∧
        I.stL.AddrsOk I.St0 w ∧
        keysP + I.keys.length < 2 ^ w ∧ eligP + I.elig.length < 2 ^ w ∧
        ordP + I.ord.length < 2 ^ w ∧ ordTmpP + I.ordTmp.length < 2 ^ w ∧
        cntP + I.cnt.length < 2 ^ w ∧ offP + I.off.length < 2 ^ w ∧
        edgesP + I.edges.length < 2 ^ w ∧ nodeOutP + I.nodeOut.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        gBdOutP + I.gBdOut.length < 2 ^ w ∧ tcP + I.touched.length < 2 ^ w ∧
        moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.stL I.St0 *
      tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
        I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges *
      tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1
  post := fun I args r =>
    ⨆ (keysP : ℕ) (eligP : ℕ) (ordP : ℕ) (ordTmpP : ℕ) (cntP : ℕ) (offP : ℕ) (edgesP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (St' : SBDState)
      (keys' : List ℕ) (elig' : List ℕ) (ord' : List ℕ) (ordTmp' : List ℕ)
      (cnt' : List ℕ) (off' : List ℕ) (edges' : List ℕ)
      (nodeOut' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ)
      (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
      ⌜args = [I.stL.descP, I.d, I.nV, I.k,
          keysP, eligP, ordP, ordTmpP, cntP, offP, edgesP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧
        TubrMultPost I St' ∧
        I.stL.AddrsOk St' w ∧
        keys'.length = I.keys.length ∧ elig'.length = I.elig.length ∧
        ord'.length = I.ord.length ∧ ordTmp'.length = I.ordTmp.length ∧
        cnt'.length = I.cnt.length ∧ off'.length = I.off.length ∧ edges'.length = I.edges.length ∧
        nodeOut'.length = I.nodeOut.length ∧ vOut'.length = I.vOut.length ∧
        bdOut'.length = I.bdOut.length ∧ gBdOut'.length = I.gBdOut.length ∧
        touched'.length = I.touched.length ∧ mapOut'.length = I.mapOut.length⌝ *
      sbdAssn I.stL St' *
      tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP
        keys' elig' ord' ordTmp' cnt' off' edges' *
      tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1'

/-! ## Spatial packing lemmas for `tubrMult` -/

private def multFrame (A : Assn) : Assn := A
private lemma multScratch_pack (keysP eligP ordP ordTmpP cntP offP edgesP : ℕ)
    (keys elig ord ordTmp cnt off edges : List ℕ)
    (nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) :
    tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP keys elig ord ordTmp cnt off edges *
      tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 =
      multFrame (tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP keys elig ord ordTmp cnt off edges *
        tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
          nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1) := rfl

private lemma tubrMultSortAssn_unfold (keysP eligP ordP ordTmpP cntP offP edgesP : ℕ)
    (keys elig ord ordTmp cnt off edges : List ℕ) :
    tubrMultSortAssn keysP eligP ordP ordTmpP cntP offP edgesP keys elig ord ordTmp cnt off edges =
      Assn.list keysP keys * Assn.list eligP elig * Assn.list ordP ord *
      Assn.list ordTmpP ordTmp * Assn.list cntP cnt * Assn.list offP off *
      Assn.list edgesP edges := rfl

private lemma sbdAssn_split_multKeys (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.hgL.eSizeP S.hg.eSize * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
      Assn.list L.hgL.incVP S.hg.incV * Assn.list L.hgL.eiNextP S.hg.eiNext *
      multFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
        Assn.list L.hgL.descP L.hgL.descList *
        Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
        Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
        Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eActiveP S.hg.eActive *
        Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incEP S.hg.incE *
        Assn.list L.hgL.viPrevP S.hg.viPrev * Assn.list L.hgL.viNextP S.hg.viNext *
        Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark) := by
  unfold sbdAssn sbdArenaAssn hgAssn multFrame; ac_rfl

private lemma splitFamBuf_pack (I : SplitFamilyIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) :
    Assn.list offP I.off * Assn.list edgesP I.edges *
      tubrMultSplitAssn nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 =
      sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 := by
  unfold tubrMultSplitAssn sbdSplitFamBufAssn; ac_rfl

private lemma multPreSF_pack (keysP eligP ordP ordTmpP cntP offP edgesP m nV numParts pos : ℕ)
    (keys' elig' ord' ordD tmp' tmpD cnt' cntD offD edgesD : List ℕ) :
    Assn.list keysP keys' * Assn.list eligP elig' * Assn.list ordP ord' *
      Assn.list (ordP + m) ordD * Assn.list ordTmpP tmp' * Assn.list (ordTmpP + m) tmpD *
      Assn.list cntP cnt' * Assn.list (cntP + (nV + 1)) cntD *
      Assn.list (offP + (numParts + 1)) offD * Assn.list (edgesP + pos) edgesD =
    multFrame (Assn.list keysP keys' * Assn.list eligP elig' * Assn.list ordP ord' *
      Assn.list (ordP + m) ordD * Assn.list ordTmpP tmp' * Assn.list (ordTmpP + m) tmpD *
      Assn.list cntP cnt' * Assn.list (cntP + (nV + 1)) cntD *
      Assn.list (offP + (numParts + 1)) offD * Assn.list (edgesP + pos) edgesD) := rfl

/-! ## Correctness and time bound of `tubrMult` (Korhonen, Lemma 13.10) -/

/-- Trivial-star base case for `TubrMultPost` when `d ≤ 3` or `nV < k`. -/
private lemma tubrMultPost_trivial {I : TubrMultIn}
    (hTriv : TrivSBDInv I.Gc I.nV I.edgeIds I.St0)
    (hlen : I.edgeIds.length = I.d)
    (hverts : I.Gc.verts = Finset.range I.nV)
    (hcase : I.d ≤ 3 ∨ I.nV < I.k) :
    TubrMultPost I I.St0 := by
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIso⟩ := trivSBDInv_validAdh hTriv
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
  rcases hcase with hd3 | hlt_k
  · right
    refine ⟨?_,
      fun p _ hnoS => (φ0.no_smallChip_iff).mpr ((hIso.no_smallChip_iff).mp hnoS),
      fun p _ hnoB => (φ0.no_bigChip_iff).mpr ((hIso.no_bigChip_iff).mp hnoB),
      fun htubr => (φ0.isTangleUnbreakable_iff).mpr ((hIso.isTangleUnbreakable_iff).mp htubr)⟩
    rw [HGraph.multiplicity_le_iff_classCount]
    intro Y
    have hcard_le : (hVA0.valid.toSBD.torso t0).classCount Y ≤
        (hVA0.valid.toSBD.torso t0).edges.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hedges_eq : (hVA0.valid.toSBD.torso t0).edges.card = I.Gc.edges.card := by
      rw [φ0.edges_eq, Finset.card_image_of_injOn φ0.injE,
        hIso.edges_eq, Finset.card_image_of_injOn hIso.injE]
    have hGc_card : I.Gc.edges.card = I.d := by
      rw [← hTriv.edgeIds_eq, List.toFinset_card_of_nodup hTriv.edgeIds_nodup, hlen]
    wr_omega
  · left
    rw [φ0.card_verts_eq, ← hIso.card_verts_eq, hverts, Finset.card_range]
    exact hlt_k

private lemma tubrMult_cost_arith (k d nV m totInc work numParts : ℕ)
    (hm : m ≤ d) (hnp : numParts ≤ d) (hwork : work ≤ totInc + d + 1) :
    38 + ((60 * k * k + 140 * k + 180) * d + 60) + 16 +
      ((150 * m + 90 * (nV + 1) + 240) * (k + 1) + 80) + 9 +
      ((45 * k + 220) * m + 70) + 9 + (1700 * work + 4000 * numParts + 60) + 18 ≤
    (60 * k * k + 340 * k + 6300) * d + (90 * k + 90) * nV +
      1700 * totInc + 330 * k + 2500 := by
  wr_set q := 60 * k * k
  have h1 : (150 * m + 90 * (nV + 1) + 240) * (k + 1) ≤
      (150 * d + 90 * nV + 330) * (k + 1) := by
    apply Nat.mul_le_mul_right (k + 1)
    have hm' : 150 * m ≤ 150 * d := Nat.mul_le_mul_left 150 hm
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.add_le_add_right hm' _) _
  have h2 : (45 * k + 220) * m ≤ (45 * k + 220) * d := Nat.mul_le_mul_left _ hm
  have h3 : (150 * d + 90 * nV + 330) * (k + 1) =
      (150 * k + 150) * d + (90 * k + 90) * nV + 330 * k + 330 := by
    calc (150 * d + 90 * nV + 330) * (k + 1)
        = (150 * d + 90 * nV + 330) * k + (150 * d + 90 * nV + 330) := Nat.mul_succ _ _
      _ = 150 * d * k + 90 * nV * k + 330 * k + (150 * d + 90 * nV + 330) := by
            rw [Nat.add_mul, Nat.add_mul]
      _ = 150 * k * d + 90 * k * nV + 330 * k + (150 * d + 90 * nV + 330) := by
            rw [Nat.mul_assoc 150 d k, Nat.mul_comm d k, ← Nat.mul_assoc,
                Nat.mul_assoc 90 nV k, Nat.mul_comm nV k, ← Nat.mul_assoc]
      _ = (150 * k * d + 150 * d) + (90 * k * nV + 90 * nV) + 330 * k + 330 := by ac_rfl
      _ = (150 * k + 150) * d + (90 * k + 90) * nV + 330 * k + 330 := by
            rw [← Nat.add_mul, ← Nat.add_mul]
  have h4 : (q + 140 * k + 180) * d + (150 * k + 150) * d +
      (45 * k + 220) * d + 5700 * d ≤ (q + 340 * k + 6300) * d := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    apply Nat.mul_le_mul_right d
    have hk5 : 140 * k + 150 * k + 45 * k ≤ 340 * k := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right k (by decide)
    have hre : (q + 140 * k + 180) + (150 * k + 150) + (45 * k + 220) + 5700 =
        q + (140 * k + 150 * k + 45 * k) + (180 + 150 + 220 + 5700) := by ac_rfl
    rw [hre]
    exact Nat.add_le_add (Nat.add_le_add_left hk5 q) (by decide)
  have h5 : 1700 * work + 4000 * numParts ≤ 1700 * totInc + 5700 * d + 1700 := by
    have hw : 1700 * work ≤ 1700 * (totInc + d + 1) := Nat.mul_le_mul_left 1700 hwork
    have hnp' : 4000 * numParts ≤ 4000 * d := Nat.mul_le_mul_left 4000 hnp
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hw
    have hsum := Nat.add_le_add hw hnp'
    have hre : 1700 * totInc + 1700 * d + 1700 + 4000 * d =
        1700 * totInc + (1700 * d + 4000 * d) + 1700 := by ac_rfl
    rw [hre, ← Nat.add_mul] at hsum
    exact hsum
  calc 38 + ((q + 140 * k + 180) * d + 60) + 16 +
        ((150 * m + 90 * (nV + 1) + 240) * (k + 1) + 80) + 9 +
        ((45 * k + 220) * m + 70) + 9 + (1700 * work + 4000 * numParts + 60) + 18
      ≤ 38 + ((q + 140 * k + 180) * d + 60) + 16 +
        (((150 * k + 150) * d + (90 * k + 90) * nV + 330 * k + 330) + 80) + 9 +
        ((45 * k + 220) * d + 70) + 9 + ((1700 * totInc + 5700 * d + 1700) + 60) + 18 := by
          gcongr
          exact h1.trans (le_of_eq h3)
    _ = ((q + 140 * k + 180) * d + (150 * k + 150) * d + (45 * k + 220) * d + 5700 * d) +
          (90 * k + 90) * nV + 1700 * totInc + 330 * k +
          (38 + 60 + 16 + 330 + 80 + 9 + 70 + 9 + 1700 + 60 + 18) := by ac_rfl
    _ ≤ (q + 340 * k + 6300) * d + (90 * k + 90) * nV + 1700 * totInc + 330 * k + 2500 := by
          gcongr
          decide

set_option maxHeartbeats 800000 in
/-- **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)**: `tubrMult` satisfies `tubrMultSpec`
in deterministic time `O((k² + 1) · (‖Gc‖ + 1))`. -/
theorem tubrMult_meets {w : ℕ} {p : Program}
    {f multKeysP radixSortP multRunsP splitFamP : ℕ}
    (hp : p.procs[f]? = some (tubrMult multKeysP radixSortP multRunsP splitFamP))
    (hMK : Meets w p multKeysP ((tubrMultKeysSpec w).withCost fun I _ =>
      (60 * I.k * I.k + 140 * I.k + 180) * I.d + 60))
    (hRS : Meets w p radixSortP ((tubrRadixSortSpec w).withCost fun I _ =>
      (150 * I.m + 90 * I.nBkt + 240) * (I.kLen + 1) + 80))
    (hMR : Meets w p multRunsP ((tubrMultRunsSpec w).withCost fun I _ =>
      (45 * I.k + 220) * I.m + 70))
    (hSF : Meets w p splitFamP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((tubrMultSpec w).withCost fun I _ =>
      (60 * I.k * I.k + 340 * I.k + 6300) * I.d + (90 * I.k + 90) * I.nV +
        1700 * I.St0.hg.totalInc + 330 * I.k + 2500) := by
  sep_enter I with hk hlen_ei hTriv hverts hnoGeK
    hcapN hcapTE hcapA hcapV hcapE hcapI
    hkeysL heligL hordL hordTmpL hcntL hoffL hedgesL hnoL hvOL hbdOL hgbdOL htcL hmoL
    hnW h2teW haW hvW h2sW hnumW htotW hdegW hszW hdsW hdkW hkW hnVW h4W
    hAd hkeysP heligP hordP hordTmpP hcntP hoffP hedgesP hnoP hvOP hbdOP hgbdOP htcP hmoP
    hohP ho2P hom2P
  sep_step
  · -- Branch `I.d ≤ 3`: return 0 immediately.
    have hPost := tubrMultPost_trivial hTriv hlen_ei hverts (Or.inl (Nat.lt_succ_iff.mp hcond))
    sep_run
  · sep_step
    · -- Branch `I.nV < I.k`: return 0 immediately.
      have hPost := tubrMultPost_trivial hTriv hlen_ei hverts (Or.inr hcond_1)
      sep_run
    · -- Main branch: `4 ≤ I.d` and `I.k ≤ I.nV`.
      have hd4 : 4 ≤ I.d := by wr_omega
      have hknV : I.k ≤ I.nV := by wr_omega
      obtain ⟨hVA0, hdeg2_iff, _, hIsoTriv⟩ := trivSBDInv_validAdh hTriv
      have hV0 := hVA0.valid
      have hhgV := hTriv.structV.hg_valid
      have hhg_edges : I.St0.hg.toHGraph.edges = Finset.range I.d := by
        simpa [hlen_ei] using hTriv.hg_edges
      have hhg_lt_nV : ∀ e < I.d, ∀ v ∈ I.St0.hg.toHGraph.inc e, v < I.nV := by
        intro e he v hv
        rw [hTriv.hg_inc e (by wr_omega)] at hv
        have heG : I.edgeIds.getD e 0 ∈ I.Gc.edges := by
          rw [← hTriv.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
          exact List.getElem_mem _
        exact hTriv.G_verts_lt v (HGraph.mem_verts.mpr ⟨_, heG, hv⟩)
      -- Read `hgDescP`, `eSizeP`, `eIncHP`, `incVP`, `eiNextP` with packed frame (2 atoms!).
      sep_apply (multScratch_pack keysP eligP ordP ordTmpP cntP offP edgesP
        I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges
        nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1)
      sep_apply (sbdAssn_unfold I.stL I.St0)
      sep_apply (tubr_sbd_desc_eq I.stL)
      have hStD : I.stL.descP + 23 < 2 ^ w := hAd.descP
      sep_step
      sep_apply (tubr_sbd_desc_eq I.stL).symm
      sep_apply (sbdArenaAssn_unfold I.stL I.St0)
      sep_apply (tubr_hgAssn_unfold I.stL.hgL I.St0.hg)
      sep_apply (tubr_hg_desc_eq I.stL.hgL)
      have hHgD : I.stL.hgL.descP + 13 < 2 ^ w := hAd.hgDescP
      subst hgDescP
      sep_step; sep_step; sep_step; sep_step
      sep_apply (tubr_hg_desc_eq I.stL.hgL).symm
      sep_apply (tubr_hgAssn_unfold I.stL.hgL I.St0.hg).symm
      sep_apply (sbdArenaAssn_unfold I.stL I.St0).symm
      sep_apply (sbdAssn_unfold I.stL I.St0).symm
      sep_apply (multScratch_pack keysP eligP ordP ordTmpP cntP offP edgesP
        I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges
        nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1).symm
      subst eSizeP eIncHP incVP eiNextP
      -- Call 1: `tubrMultKeys`
      sep_apply (sbdAssn_split_multKeys I.stL I.St0)
      sep_apply (tubrMultSortAssn_unfold keysP eligP ordP ordTmpP cntP offP edgesP
        I.keys I.elig I.ord I.ordTmp I.cnt I.off I.edges)
      have hesP : I.stL.hgL.eSizeP + I.St0.hg.capE < 2 ^ w := hAd.hgESizeP
      have heihP : I.stL.hgL.eIncHeadP + I.St0.hg.capE < 2 ^ w := hAd.hgEIncHeadP
      have hivP : I.stL.hgL.incVP + I.St0.hg.capI < 2 ^ w := hAd.hgIncVP
      have heinP : I.stL.hgL.eiNextP + I.St0.hg.capI < 2 ^ w := hAd.hgEiNextP
      have hdW : I.d + 1 < 2 ^ w := by wr_omega
      have hnV1W : I.nV + 1 < 2 ^ w := by wr_omega
      sep_step from (MultKeysIn.mk I.St0.hg I.keys I.elig I.d I.k I.nV)
      have hMK_post : MultKeysPost (MultKeysIn.mk I.St0.hg I.keys I.elig I.d I.k I.nV) m keys' elig' := by assumption
      sep_apply (sbdAssn_split_multKeys I.stL I.St0).symm
      -- Call 2: `tubrRadixSort` on prefixes `keys'[0..m*k-1]`, `ord[0..m-1]`, `ordTmp[0..m-1]`, `cnt[0..nV]`
      sep_step -- nBkt := nV + 1
      have hm_le : m ≤ I.d := hMK_post.hm
      have hmk_le_keys : m * I.k ≤ keys'.length := by
        rw [hMK_post.len_keys]; exact le_trans (Nat.mul_le_mul_right I.k hm_le) hkeysL
      have hkeys_sp : Assn.list keysP keys' =
          Assn.list keysP (keys'.take (m * I.k)) * Assn.list (keysP + m * I.k) (keys'.drop (m * I.k)) := by
        conv_lhs => rw [← List.take_append_drop (m * I.k) keys']
        rw [Assn.list_append, List.length_take, Nat.min_eq_left hmk_le_keys]
      have hord_sp : Assn.list ordP I.ord =
          Assn.list ordP (I.ord.take m) * Assn.list (ordP + m) (I.ord.drop m) := by
        conv_lhs => rw [← List.take_append_drop m I.ord]
        rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
      have hot_sp : Assn.list ordTmpP I.ordTmp =
          Assn.list ordTmpP (I.ordTmp.take m) * Assn.list (ordTmpP + m) (I.ordTmp.drop m) := by
        conv_lhs => rw [← List.take_append_drop m I.ordTmp]
        rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
      have hcnt_sp : Assn.list cntP I.cnt =
          Assn.list cntP (I.cnt.take (I.nV + 1)) * Assn.list (cntP + (I.nV + 1)) (I.cnt.drop (I.nV + 1)) := by
        conv_lhs => rw [← List.take_append_drop (I.nV + 1) I.cnt]
        rw [Assn.list_append, List.length_take, Nat.min_eq_left hcntL]
      sep_apply hkeys_sp; sep_apply hord_sp; sep_apply hot_sp; sep_apply hcnt_sp
      have hktk_len : (keys'.take (m * I.k)).length = m * I.k := by
        rw [List.length_take, Nat.min_eq_left hmk_le_keys]
      have hotk_len : (I.ord.take m).length = m := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]
      have httk_len : (I.ordTmp.take m).length = m := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]
      have hctk_len : (I.cnt.take (I.nV + 1)).length = I.nV + 1 := by
        rw [List.length_take, Nat.min_eq_left hcntL]
      have hkeyLt_tk : ∀ id < m, ∀ c < I.k, (keys'.take (m * I.k)).getD (id * I.k + c) 0 < I.nV + 1 := by
        intro id hid c hc
        have hlt_mk : id * I.k + c < m * I.k := by
          have : (id + 1) * I.k ≤ m * I.k := Nat.mul_le_mul_right I.k hid
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        rw [List.getD_eq_getElem _ _ (by rw [hktk_len]; exact hlt_mk), List.getElem_take,
          ← List.getD_eq_getElem _ _ (lt_of_lt_of_le hlt_mk hmk_le_keys)]
        exact hMK_post.key_lt id hid c hc
      have hkeysP_tk : keysP + (keys'.take (m * I.k)).length < 2 ^ w := by
        rw [hktk_len, ← hMK_post.len_keys] at *; wr_omega
      have hordP_tk : ordP + m < 2 ^ w := by wr_omega
      have hotP_tk : ordTmpP + m < 2 ^ w := by wr_omega
      have hcntP_tk : cntP + (I.nV + 1) < 2 ^ w := by wr_omega
      have hm_lt_w : m < 2 ^ w := by wr_omega
      have hmk_lt_w : m * I.k < 2 ^ w := by
        have : m * I.k ≤ I.d * I.k := Nat.mul_le_mul_right I.k hm_le; wr_omega
      have hRS_cost : (150 * m + 90 * (I.nV + 1) + 240) * (I.k + 1) + 80 ≤
          (150 * I.d + 90 * (I.nV + 1) + 240) * (I.k + 1) + 80 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (I.k + 1) (by wr_omega)) 80
      sep_step from (RadixSortIn.mk (keys'.take (m * I.k)) (I.ord.take m) (I.ordTmp.take m)
        (I.cnt.take (I.nV + 1)) m I.k (I.nV + 1))
      have hord'_len : ord'.length = m := by assumption
      have hot'_len : tmp'.length = m := by assumption
      have hcnt'_len : cnt'.length = I.nV + 1 := by assumption
      have hord'_perm : ord'.Perm (List.range m) := by assumption
      have hord'_sort : ∀ p q, p < q → q < m →
          listLexLe (keyVecAt (keys'.take (m * I.k)) I.k (ord'.getD p 0))
            (keyVecAt (keys'.take (m * I.k)) I.k (ord'.getD q 0)) := by assumption
      sep_apply hkeys_sp.symm
      -- Call 3: `tubrMultRuns` on `St0.torsoHGraph 0`!
      have htor0_edges : I.St0.torsoEdgeSet 0 = Finset.range I.d := by
        obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hTriv.root_dll
        have hhe : I.St0.nodeHalfEdges 0 = rootSlots :=
          (slotWalk_eq_of_validSLL
            (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hTriv.structV.teNext_le))
            (le_refl _)).symm
        ext e
        simp only [SBDState.torsoEdgeSet, hhe, List.mem_toFinset, List.mem_map, Finset.mem_range]
        constructor
        · rintro ⟨h, hh, rfl⟩
          rw [hrootPerm.mem_iff, List.mem_map] at hh
          obtain ⟨j, hj, rfl⟩ := hh
          rw [(hTriv.half_root j (List.mem_range.mp hj)).2.2.2]
          have := List.mem_range.mp hj; wr_omega
        · intro he
          refine ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr (by wr_omega), rfl⟩),
            (hTriv.half_root e (by wr_omega)).2.2.2⟩
      have htor0_inc : ∀ e < I.d, (I.St0.torsoHGraph 0).inc e = I.St0.hg.toHGraph.inc e := fun e he => by
        rw [I.St0.torsoHGraph_inc_of_mem (by rw [htor0_edges, Finset.mem_range]; exact he)]
      -- `St0.torsoHGraph 0` is isomorphic to `Gc` (identity on vertices, `e ↦ edgeIds[e]` on edges),
      -- so it has `classCount Y ≤ 1` for all `|Y| ≥ k`!
      have htor0_noGeK : ∀ Y : Finset ℕ, I.k ≤ Y.card → (I.St0.torsoHGraph 0).classCount Y ≤ 1 := by
        intro Y hYk
        have hcc_le : (I.St0.torsoHGraph 0).classCount Y = I.Gc.classCount Y := by
          unfold HGraph.classCount
          rw [show (I.St0.torsoHGraph 0).edges = Finset.range I.d from htor0_edges, ← hTriv.edgeIds_eq]
          refine Finset.card_bij (fun e _ => I.edgeIds.getD e 0) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at he ⊢
            refine ⟨by rw [List.getD_eq_getElem I.edgeIds 0 (by wr_omega)]; exact List.getElem_mem _, ?_⟩
            rw [← hTriv.hg_inc e (by wr_omega), ← htor0_inc e he.1]; exact he.2
          · intro e₁ he₁ e₂ he₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at he₁ he₂
            have h1 : I.edgeIds[e₁]'(by wr_omega) = I.edgeIds[e₂]'(by wr_omega) := by
              rw [← List.getD_eq_getElem I.edgeIds 0 (by wr_omega), ← List.getD_eq_getElem I.edgeIds 0 (by wr_omega)]
              exact heq
            have hinj := List.nodup_iff_injective_getElem.mp hTriv.edgeIds_nodup
            exact congrArg Fin.val (@hinj ⟨e₁, by wr_omega⟩ ⟨e₂, by wr_omega⟩ h1)
          · intro e' he'
            simp only [Finset.mem_filter, List.mem_toFinset] at he'
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he'.1
            refine ⟨idx, ?_, List.getD_eq_getElem I.edgeIds 0 hidx⟩
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by wr_omega, ?_⟩
            rw [htor0_inc idx (by wr_omega), hTriv.hg_inc idx hidx, List.getD_eq_getElem I.edgeIds 0 hidx]
            exact he'.2
        rw [hcc_le]; exact hnoGeK Y hYk
      have hord'_sort_full : ∀ p q, p < q → q < m →
          listLexLe (keyVecAt keys' I.k (ord'.getD p 0)) (keyVecAt keys' I.k (ord'.getD q 0)) := by
        intro p q hpq hqm
        have hkv_eq : ∀ r < m, keyVecAt (keys'.take (m * I.k)) I.k (ord'.getD r 0) =
            keyVecAt keys' I.k (ord'.getD r 0) := by
          intro r hr
          have hid : ord'.getD r 0 < m := by
            have hm : ord'.getD r 0 ∈ ord' := by
              rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
            exact List.mem_range.mp (hord'_perm.subset hm)
          unfold keyVecAt
          have hle : ord'.getD r 0 * I.k + I.k ≤ m * I.k := by
            have : (ord'.getD r 0 + 1) * I.k ≤ m * I.k := Nat.mul_le_mul_right I.k hid
            rwa [Nat.add_mul, Nat.one_mul] at this
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
        rw [← hkv_eq p (by wr_omega), ← hkv_eq q hqm]
        exact hord'_sort p q hpq hqm
      have hkeys'_len : I.d * I.k ≤ keys'.length := by rw [hMK_post.len_keys]; exact hkeysL
      have helig'_len : I.d ≤ elig'.length := by rw [hMK_post.len_elig]; exact heligL
      have hkeysP' : keysP + keys'.length < 2 ^ w := by rw [hMK_post.len_keys]; exact hkeysP
      have heligP' : eligP + elig'.length < 2 ^ w := by rw [hMK_post.len_elig]; exact heligP
      have hMR_in_edges : (I.St0.torsoHGraph 0).edges = Finset.range I.d := htor0_edges
      have hMR_in_lt : ∀ e < I.d, ∀ v ∈ (I.St0.torsoHGraph 0).inc e, v < I.nV := fun e he v hv => by
        rw [htor0_inc e he] at hv; exact hhg_lt_nV e he v hv
      have hMR_in_elig : elig'.take m =
          (List.range I.d).filter (fun e => decide (((I.St0.torsoHGraph 0).inc e).card < I.k)) := by
        rw [hMK_post.elig_eq]
        refine List.filter_congr fun e he => ?_
        rw [htor0_inc e (List.mem_range.mp he)]
      have hMR_in_key : ∀ id < m, keyVecAt keys' I.k id =
          canonicalKey ((I.St0.torsoHGraph 0).inc (elig'.getD id 0)) I.k I.nV := fun id hid => by
        have he_in : elig'.getD id 0 ∈ elig'.take m := by
          have hid_e : id < elig'.length := by wr_omega
          have htk : id < (elig'.take m).length := by rw [List.length_take]; wr_omega
          rw [List.getD_eq_getElem elig' 0 hid_e, ← List.getElem_take (i := id) (h := htk)]
          exact List.getElem_mem htk
        rw [hMK_post.elig_eq, List.mem_filter, List.mem_range] at he_in
        rw [htor0_inc _ he_in.1]
        exact hMK_post.key_eq id hid
      sep_step from (MultRunsIn.mk (I.St0.torsoHGraph 0) keys' elig' ord' I.off I.edges I.d m I.k I.nV)
      have hMR_post : MultRunsPost (MultRunsIn.mk (I.St0.torsoHGraph 0) keys' elig' ord' I.off I.edges I.d m I.k I.nV)
          numParts off' edges' := by assumption
      -- Call 4: `sbdSplitFamily` on `off'.take (numParts + 1)` and `edges'.take pos`!
      wr_set pos := off'.getD numParts 0
      have hpos_le_d : pos ≤ I.d := le_trans hMR_post.pos_le hm_le
      have hnp_le_d : numParts ≤ I.d := le_trans hMR_post.numParts_le hm_le
      have hlen_off' : off'.length = I.off.length := hMR_post.len_off
      have hlen_edges' : edges'.length = I.edges.length := hMR_post.len_edges
      have hnp1_le_off' : numParts + 1 ≤ off'.length := by rw [hlen_off']; wr_omega
      have hpos_le_edges' : pos ≤ edges'.length := by rw [hlen_edges']; wr_omega
      have hoff'_sp : Assn.list offP off' =
          Assn.list offP (off'.take (numParts + 1)) * Assn.list (offP + (numParts + 1)) (off'.drop (numParts + 1)) := by
        conv_lhs => rw [← List.take_append_drop (numParts + 1) off']
        rw [Assn.list_append, List.length_take, Nat.min_eq_left hnp1_le_off']
      have hedges'_sp : Assn.list edgesP edges' =
          Assn.list edgesP (edges'.take pos) * Assn.list (edgesP + pos) (edges'.drop pos) := by
        conv_lhs => rw [← List.take_append_drop pos edges']
        rw [Assn.list_append, List.length_take, Nat.min_eq_left hpos_le_edges']
      sep_apply hoff'_sp; sep_apply hedges'_sp
      let sfIn : SplitFamilyIn :=
        ⟨I.Gc, I.stL, I.St0, 0, off'.take (numParts + 1), edges'.take pos, numParts,
         I.nodeOut, I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut⟩
      sep_apply (splitFamBuf_pack sfIn offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut a0 a1 b0 b1 c0 c1)
      sep_apply (multPreSF_pack keysP eligP ordP ordTmpP cntP offP edgesP m I.nV numParts pos
        keys' elig' ord' (I.ord.drop m) tmp' (I.ordTmp.drop m) cnt' (I.cnt.drop (I.nV + 1))
        (off'.drop (numParts + 1)) (edges'.drop pos))
      -- Verify all preconditions of `sbdSplitFamilySpec`!
      have ht0_lt : 0 < I.St0.capN := by
        have := hTriv.nodeNext_eq; have := hTriv.structV.nodeNext_le; wr_omega
      have ht0_act : I.St0.nActive.getD 0 0 = 1 := by rw [hTriv.nActive_eq 0 ht0_lt]; simp
      have ht0_int : I.St0.nIsLeaf.getD 0 0 = 0 := by rw [hTriv.nIsLeaf_eq 0 (Nat.zero_le _)]; simp
      have hsub_tor0 : ∀ e ∈ edges'.take pos, e ∈ I.St0.torsoEdgeSet 0 := fun e he => by
        rw [htor0_edges, Finset.mem_range]; exact hMR_post.sub e he
      have htor0_verts_card : (I.St0.torsoHGraph 0).verts.card = I.nV := by
        have hv_eq : (I.St0.torsoHGraph 0).verts = I.Gc.verts := by
          ext v; simp only [HGraph.mem_verts, show (I.St0.torsoHGraph 0).edges = Finset.range I.d from htor0_edges,
            Finset.mem_range]
          constructor
          · rintro ⟨e, he, hv⟩
            rw [htor0_inc e he, hTriv.hg_inc e (by wr_omega)] at hv
            exact ⟨I.edgeIds.getD e 0, by rw [← hTriv.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem I.edgeIds 0 (by wr_omega)]; exact List.getElem_mem _, hv⟩
          · rintro ⟨e', he', hv⟩
            rw [← hTriv.edgeIds_eq, List.mem_toFinset] at he'
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he'
            refine ⟨idx, by wr_omega, ?_⟩
            rw [htor0_inc idx (by wr_omega), hTriv.hg_inc idx hidx, List.getD_eq_getElem I.edgeIds 0 hidx]; exact hv
        rw [hv_eq, hverts, Finset.card_range]
      have hdeg3 : 3 + (csrSumLenGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts -
          csrCntGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts) ≤ I.St0.nDeg.getD 0 0 := by
        rw [hTriv.nDeg_root, hlen_ei]
        exact mult_deg_ge_three hMR_in_edges hd4 (by rw [htor0_verts_card]; exact hknV)
          hMR_post.csr hMR_post.nd hMR_post.sub hMR_post.parts hMR_post.distinctX
      have hsumE_le : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.totalInc :=
        sum_inc_nodup_le_totalInc hhgV hhg_edges hMR_post.nd hMR_post.sub
      have hlen_ep : (edges'.take pos).length = pos := by
        rw [List.length_take, Nat.min_eq_left hpos_le_edges']
      have hlen_op : (off'.take (numParts + 1)).length = numParts + 1 := by
        rw [List.length_take, Nat.min_eq_left hnp1_le_off']
      have hoffP' : offP + (off'.take (numParts + 1)).length < 2 ^ w := by rw [hlen_op]; wr_omega
      have hedgesP_tk : edgesP + (edges'.take pos).length < 2 ^ w := by rw [hlen_ep]; wr_omega
      have hdegW' : ∀ lv < I.St0.hg.capV,
          I.St0.hg.vDeg.getD lv 0 + (edges'.take pos).length + 2 * numParts + 3 < 2 ^ w := fun lv hlv => by
        have := hdegW lv hlv; rw [hlen_ep]; wr_omega
      have hwork_le : edgeSetWork I.St0.hg.toHGraph (edges'.take pos) ≤ I.St0.hg.totalInc + I.d + 1 := by
        unfold edgeSetWork
        have hsplit_sum : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card + 1).sum =
            ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + (edges'.take pos).length := by
          induction (edges'.take pos) with
          | nil => simp
          | cons x xs ih => simp [ih]; wr_omega
        rw [hsplit_sum, hlen_ep]
        exact Nat.add_le_add_right (Nat.add_le_add hsumE_le hpos_le_d) 1
      have hSF_csr : ValidCSROff sfIn.off sfIn.edges sfIn.numParts := hMR_post.csr
      have hSF_nd : sfIn.edges.Nodup := hMR_post.nd
      have hlen_k' : keys'.length = I.keys.length := hMK_post.len_keys
      have hlen_e' : elig'.length = I.elig.length := hMK_post.len_elig
      -- The arithmetic side conditions of `sbdSplitFamilySpec`.
      have hSF_capN : I.St0.nodeNext + numParts ≤ I.St0.capN := by wr_omega
      have hSF_capTE : I.St0.teNext + numParts ≤ I.St0.capTE := by wr_omega
      have hSF_capA : I.St0.adhNext + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.capA := by wr_omega
      have hSF_capV : I.St0.vNext + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.capV := by wr_omega
      have hSF_capE : I.St0.hg.edgeNext + (edges'.take pos).length + 2 * numParts ≤ I.St0.hg.capE := by rw [hlen_ep]; wr_omega
      have hSF_capI : I.St0.hg.incNext + 3 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.capI := by wr_omega
      have hSF_noL : numParts ≤ I.nodeOut.length := by wr_omega
      have hSF_vOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.vOut.length := by wr_omega
      have hSF_bdOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.bdOut.length := by wr_omega
      have hSF_gbdOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.gBdOut.length := by wr_omega
      have hSF_tcL : 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.touched.length := by wr_omega
      have hSF_moL : (edges'.take pos).length ≤ I.mapOut.length := by rw [hlen_ep]; wr_omega
      have hSF_npW : numParts + 1 < 2 ^ w := by wr_omega
      have hSF_nW : I.St0.nodeNext + numParts < 2 ^ w := by wr_omega
      have hSF_teW : 2 * (I.St0.teNext + numParts) < 2 ^ w := by wr_omega
      have hSF_aW : I.St0.adhNext + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
      have hSF_vW : I.St0.vNext + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by wr_omega
      have hSF_2sW : 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by wr_omega
      have hSF_numW : I.St0.hg.numEdges + 2 * numParts + 4 < 2 ^ w := by wr_omega
      have hSF_totW : I.St0.hg.totalInc + 3 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
      have hSF_szW : I.St0.nSize.getD 0 0 + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by wr_omega
      have hSF_dsW : (edges'.take pos).length + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by
        rw [hlen_ep]; wr_omega
      clear hMK_post hord'_perm hord'_sort hord'_sort_full hkeyLt_tk hMR_in_elig hMR_in_key
        htor0_noGeK htor0_verts_card hhg_lt_nV hMR_in_lt htor0_inc
        hkeys_sp hord_sp hot_sp hcnt_sp hktk_len hotk_len httk_len hctk_len
        hkeysP_tk hordP_tk hotP_tk hcntP_tk hm_lt_w hmk_lt_w hRS_cost
        hkeys'_len helig'_len hkeysP' heligP' hesP heihP hivP heinP hdW hnV1W
        hStD hHgD hdeg2_iff hIsoTriv hV0 hhgV hhg_edges htor0_edges hMR_in_edges
      sep_step from sfIn
      have hSF_post : SplitFamilyPost sfIn S' nodeOut' := by assumption
      have hvO'_len : vOut'.length = I.vOut.length := by assumption
      have hbdO'_len : bdOut'.length = I.bdOut.length := by assumption
      have hgbdO'_len : gBdOut'.length = I.gBdOut.length := by assumption
      have htc'_len : touched'.length = I.touched.length := by assumption
      have hmo'_len : mapOut'.length = I.mapOut.length := by assumption
      have hAd' : I.stL.AddrsOk S' w := by assumption
      -- Reassemble scratch arrays and build `TubrMultPost`!
      sep_apply (multPreSF_pack keysP eligP ordP ordTmpP cntP offP edgesP m I.nV numParts pos
        keys' elig' ord' (I.ord.drop m) tmp' (I.ordTmp.drop m) cnt' (I.cnt.drop (I.nV + 1))
        (off'.drop (numParts + 1)) (edges'.drop pos)).symm
      sep_apply (splitFamBuf_pack sfIn offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1').symm
      sep_apply hedges'_sp.symm; sep_apply hoff'_sp.symm
      have hord_re : Assn.list ordP ord' * Assn.list (ordP + m) (I.ord.drop m) =
          Assn.list ordP (ord' ++ I.ord.drop m) := by rw [Assn.list_append, hord'_len]
      have hot_re : Assn.list ordTmpP tmp' * Assn.list (ordTmpP + m) (I.ordTmp.drop m) =
          Assn.list ordTmpP (tmp' ++ I.ordTmp.drop m) := by rw [Assn.list_append, hot'_len]
      have hcnt_re : Assn.list cntP cnt' * Assn.list (cntP + (I.nV + 1)) (I.cnt.drop (I.nV + 1)) =
          Assn.list cntP (cnt' ++ I.cnt.drop (I.nV + 1)) := by rw [Assn.list_append, hcnt'_len]
      sep_apply hord_re; sep_apply hot_re; sep_apply hcnt_re
      sep_apply (tubrMultSortAssn_unfold keysP eligP ordP ordTmpP cntP offP edgesP
        keys' elig' (ord' ++ I.ord.drop m) (tmp' ++ I.ordTmp.drop m)
        (cnt' ++ I.cnt.drop (I.nV + 1)) off' edges').symm
      -- Apply `multSplitChain_correct`!
      have hMath := multSplitChain_correct hk hTriv hMR_post.csr hMR_post.nd
        (fun e he => by rw [hlen_ei]; exact hMR_post.sub e he)
        (fun i hi => by
          obtain ⟨hge2, X, hXk, hXall, e', he'd, he'not, he'X⟩ := hMR_post.parts i hi
          exact ⟨hge2, X, hXk, hXall, e', by rw [hlen_ei]; exact he'd, he'not, he'X⟩)
        hMR_post.mult_cover hSF_post.chain
      obtain ⟨hVA', hseps, htorsos⟩ := hMath
      -- Pool growth bounds from `hSF_post`:
      have hcnt_le : csrCntGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts ≤ I.d :=
        le_trans (csrCntGe2_le_i (off'.take (numParts + 1)) (edges'.take pos) numParts) hnp_le_d
      have hslen_le : csrSumLenGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts ≤ I.d := by
        have h1 := csrSumLenGe2_le_off hMR_post.csr numParts (le_refl _)
        rw [hMR_post.csr.2.2.1, hlen_ep] at h1
        exact le_trans h1 hpos_le_d
      have hsinc_le : csrSumIncGe2 I.St0.hg.toHGraph (off'.take (numParts + 1)) (edges'.take pos) numParts ≤ I.St0.hg.totalInc := by
        have h1 := csrSumIncGe2_le_take I.St0.hg.toHGraph hMR_post.csr numParts (le_refl _)
        rw [hMR_post.csr.2.2.1, List.take_length] at h1
        exact le_trans h1 hsumE_le
      have hPost : TubrMultPost I S' :=
        ⟨hVA', hseps, htorsos, hSF_post.caps_eq,
         by have h := hSF_post.nodeNext_eq; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.teNext_eq; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.adhNext_le; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.vNext_le; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.eNext_eq; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.iNext_le; dsimp only [sfIn] at h; wr_omega,
         by have h := hSF_post.totInc_le; dsimp only [sfIn] at h; wr_omega⟩
      have hno'_len : nodeOut'.length = I.nodeOut.length := hSF_post.nodeOut_len
      have hord'_cat : (ord' ++ I.ord.drop m).length = I.ord.length := by
        rw [List.length_append, hord'_len, List.length_drop]; wr_omega
      have hot'_cat : (tmp' ++ I.ordTmp.drop m).length = I.ordTmp.length := by
        rw [List.length_append, hot'_len, List.length_drop]; wr_omega
      have hcnt'_cat : (cnt' ++ I.cnt.drop (I.nV + 1)).length = I.cnt.length := by
        rw [List.length_append, hcnt'_len, List.length_drop]; wr_omega
      have hcost_total := tubrMult_cost_arith I.k I.d I.nV m I.St0.hg.totalInc
        (edgeSetWork sfIn.S0.hg.toHGraph sfIn.edges) sfIn.numParts hm_le hnp_le_d hwork_le
      sep_run

end MinorDecomp
