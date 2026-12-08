module

public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# Splitting by an implicit partition (Korhonen, Lemma 8.4)

`sbdSplitPartitionImplicit` (**Korhonen, Lemma 8.4, `lem:superbdsplittingalgoimplicit`**): given
a partition `𝒞 = 𝒞' ∪ {C_h}` of `E(torso(t))` with `|𝒞| ≥ 3`, specified implicitly by the CSR
family `(off, edges)` of `𝒞'`, checks `rem := nDeg[t] - off[numParts]`:
- if `rem = 1` (`|C_h| = 1`), calls `sbdSplitFamily` (Lemma 8.3) directly on `t` and returns `t`.
  Korhonen's proof calls Lemma 8.2 on `⋃ 𝒞'` here, which needs `|C_h| ≥ 2`;
- if `rem ≥ 2` (`|C_h| ≥ 2`), first calls `sbdSplit` on `⋃ 𝒞'` to split `t` into `t` (carrying `C_h`)
  and `tC` (carrying `⋃ 𝒞'`, with translated edge IDs in `mapOut1`), then calls `sbdSplitFamily` on
  `(tC, off, mapOut1)`, returning `tC`.

It proves `SuperbranchDecomp.IsSplitFamilyOf` for `{C ∈ 𝒞 : |C| ≥ 2}` in deterministic time
`O((adhsize(𝒯) + 1) · (∑_{C ∈ 𝒞'} |C| + 1)) ≤ O((adhsize(𝒯) + adhsize(𝒯 ◁ (t, 𝒞)) + 1) · (∑_{C ∈ 𝒞'} |C| + 1))`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Lemma 8.4 (`lem:superbdsplittingalgoimplicit`): `sbdSplitPartitionImplicit` -/

/-- **Korhonen, Lemma 8.4 (`lem:superbdsplittingalgoimplicit`)**:
Split internal node `t` along an implicit partition `𝒞 = 𝒞' ∪ {C_h}` of `E(torso(t))` (`|𝒞| ≥ 3`)
given by the CSR family `(off, edges)` of `𝒞'` (`numParts = |𝒞'| ≥ 2`, each part nonempty,
`off[numParts] < nDeg[t]`).
- If `nDeg[t] - off[numParts] = 1` (`|C_h| = 1`), calls `sbdSplitFamily` directly on `t` and returns `t`.
- Otherwise (`|C_h| ≥ 2`), first splits `(t, ⋃ 𝒞')` via `sbdSplit` (Lemma 8.2) to create `tC` (with
  translated edge IDs written to `mapOut1`), then calls `sbdSplitFamily` on `(tC, off, mapOut1)` and
  returns `tC`. -/
wram_def sbdSplitPartitionImplicit (splitP splitFamP : ℕ)
    (sbdDescP, t, offP, edgesP, numParts, nodeOutP,
     vOutP, bdOutP, gBdOutP, touchedP, mapOut1P, mapOut2P, outHdrP, out2P, outM2P) {
  nDegP := mem[sbdDescP + 5]
  dt := mem[nDegP + t]
  tot := mem[offP + numParts]
  rem := dt - tot
  if rem == 1 {
    x := splitFamP(sbdDescP, t, offP, edgesP, numParts, nodeOutP,
      vOutP, bdOutP, gBdOutP, touchedP, mapOut1P, outHdrP, out2P, outM2P)
    return t
  } else {
    tC := splitP(sbdDescP, t, edgesP, tot, vOutP, bdOutP, gBdOutP, touchedP,
      mapOut1P, outHdrP, out2P, outM2P)
    x := splitFamP(sbdDescP, tC, offP, mapOut1P, numParts, nodeOutP,
      vOutP, bdOutP, gBdOutP, touchedP, mapOut2P, outHdrP, out2P, outM2P)
    return tC
  }
}

/-- Input bundle for `sbdSplitPartitionImplicitSpec`. -/
structure SplitPartIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  t : ℕ
  off : List ℕ
  edges : List ℕ
  numParts : ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut1 : List ℕ
  mapOut2 : List ℕ

/-- The room that the splits of Lemma 8.4 use in the store, with `sumE` the sum of the sizes of
the listed hyperedges: at most `numParts + 1` new nodes and tree edges, and a linear number of new
entries in the other arrays. The capacities do not change. -/
@[expose] def SplitPartRoom (I : SplitPartIn) (S' : SBDState) : Prop :=
  S'.capN = I.S0.capN ∧ S'.capTE = I.S0.capTE ∧ S'.capA = I.S0.capA ∧
    S'.hg.capV = I.S0.hg.capV ∧ S'.hg.capE = I.S0.hg.capE ∧ S'.hg.capI = I.S0.hg.capI ∧
    S'.nodeNext ≤ I.S0.nodeNext + (I.numParts + 1) ∧
    S'.teNext ≤ I.S0.teNext + (I.numParts + 1) ∧
    S'.adhNext ≤ I.S0.adhNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ∧
    S'.vNext ≤ I.S0.vNext + 4 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ∧
    S'.hg.edgeNext ≤ I.S0.hg.edgeNext + 2 * I.edges.length + 2 * (I.numParts + 1) ∧
    S'.hg.incNext ≤ I.S0.hg.incNext + 6 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ∧
    S'.hg.numEdges ≤ I.S0.hg.numEdges + 2 * (I.numParts + 1) ∧
    S'.hg.totalInc ≤ I.S0.hg.totalInc + 4 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum

/-- Pure post-state relation for `sbdSplitPartitionImplicit` (Lemma 8.4):
establishes `S'.ValidAdh G` and `SuperbranchDecomp.IsSplitFamilyOf` for `{C ∈ 𝒞 : |C| ≥ 2}`
(where `𝒞 = 𝒞' ∪ {C_h}` and `C_h = E(torso(t)) \ ⋃ 𝒞'`). -/
structure SplitPartPost (I : SplitPartIn) (S' : SBDState) (nodeOut' : List ℕ) (tCenter : ℕ) : Prop where
  validAdh' : S'.ValidAdh I.G
  tCenter_act : tCenter < S'.capN ∧ S'.nActive.getD tCenter 0 = 1 ∧ S'.nIsLeaf.getD tCenter 0 = 0
  nodeOut_len : nodeOut'.length = I.nodeOut.length
  isSplitFamily :
    ∀ (hV0 : I.S0.Valid I.G) (ht0_lt : I.t < I.S0.capN) (ht0_act : I.S0.nActive.getD I.t 0 = 1)
      (ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩),
      let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
      let tc' : S'.ActiveNode := ⟨tCenter, tCenter_act.1, tCenter_act.2.1⟩
      let partNbrs : ℕ → Finset I.S0.ActiveNode := fun i =>
        (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)
      let U_nbrs : Finset I.S0.ActiveNode :=
        I.edges.toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)
      let Ch_nbrs : Finset I.S0.ActiveNode := (hV0.toSBD.torso t0).compl U_nbrs
      let 𝒞'_ge2 : Finset (Finset I.S0.ActiveNode) :=
        ((Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length).image partNbrs
      let 𝒞_ge2 : Finset (Finset I.S0.ActiveNode) :=
        if 2 ≤ Ch_nbrs.card then insert Ch_nbrs 𝒞'_ge2 else 𝒞'_ge2
      ∃ nodeOf : Finset I.S0.ActiveNode → S'.ActiveNode,
        SuperbranchDecomp.IsSplitFamilyOf validAdh'.1.toSBD hV0.toSBD t0 𝒞_ge2 tc' nodeOf
  /-- The splits of Lemma 8.2 that make up the result. If `|C_h| = 1`, the chain of the splits of
  `t` by the listed parts with at least two hyperedges. Otherwise, the split of `t` by all listed
  hyperedges, with the new node as the center, and then the chain of the splits of the center by
  the listed parts with at least two hyperedges, under their new numbers. -/
  steps : (tCenter = I.t ∧ I.S0.nDeg.getD I.t 0 - I.edges.length = 1 ∧
      SplitChain I.G I.S0 I.t (csrBigParts I.off I.edges I.numParts) S') ∨
    (tCenter = I.S0.nodeNext ∧ ∃ (S1 : SBDState) (mapOut1 : List ℕ),
      IsSplitState I.S0 S1 I.t I.edges mapOut1 ∧ S1.ValidAdh I.G ∧
      I.edges.length ≤ mapOut1.length ∧
      SplitChain I.G S1 I.S0.nodeNext
        (csrBigParts I.off (mapOut1.take I.edges.length) I.numParts) S')
  /-- The room used in the store. -/
  room : SplitPartRoom I S'

/-- Packed spatial buffer assertion for `sbdSplitPartitionImplicitSpec`. -/
def sbdSplitPartBufAssn (I : SplitPartIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) : Assn :=
  Assn.list offP I.off * Assn.list edgesP I.edges * Assn.list nodeOutP nodeOut' *
  Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
  Assn.list tcP touched' * Assn.list mo1P mapOut1' * Assn.list mo2P mapOut2' *
  (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')

/-- Specification of **Korhonen, Lemma 8.4 (`lem:superbdsplittingalgoimplicit`)**. -/
def sbdSplitPartitionImplicitSpec (w : ℕ) : Spec SplitPartIn where
  pre := fun I args =>
    ⨆ (offP : ℕ) (edgesP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ)
      (tcP : ℕ) (mo1P : ℕ) (mo2P : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      let sumE := (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum
      ⌜args = [I.L.descP, I.t, offP, edgesP, I.numParts, nodeOutP,
          vOutP, bdOutP, gBdOutP, tcP, mo1P, mo2P, ohP, o2P, om2P] ∧
        I.S0.ValidAdh I.G ∧
        I.t < I.S0.capN ∧ I.S0.nActive.getD I.t 0 = 1 ∧ I.S0.nIsLeaf.getD I.t 0 = 0 ∧
        ValidCSROff I.off I.edges I.numParts ∧
        I.edges.Nodup ∧ (∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t) ∧
        2 ≤ I.numParts ∧ (∀ i < I.numParts, 1 ≤ (csrSlice I.off I.edges i).length) ∧
        I.edges.length < I.S0.nDeg.getD I.t 0 ∧
        -- Capacities (room for at most `numParts + 1` splits)
        I.S0.nodeNext + (I.numParts + 1) ≤ I.S0.capN ∧
        I.S0.teNext + (I.numParts + 1) ≤ I.S0.capTE ∧
        I.S0.adhNext + 2 * sumE ≤ I.S0.capA ∧
        I.S0.vNext + 4 * sumE ≤ I.S0.hg.capV ∧
        I.S0.hg.edgeNext + 2 * I.edges.length + 2 * (I.numParts + 1) ≤ I.S0.hg.capE ∧
        I.S0.hg.incNext + 6 * sumE ≤ I.S0.hg.capI ∧
        -- Scratch buffers
        I.numParts ≤ I.nodeOut.length ∧
        sumE ≤ I.vOut.length ∧ sumE ≤ I.bdOut.length ∧ sumE ≤ I.gBdOut.length ∧
        2 * sumE ≤ I.touched.length ∧ I.edges.length ≤ I.mapOut1.length ∧
        I.edges.length ≤ I.mapOut2.length ∧
        -- Word bounds
        I.numParts + 1 < 2 ^ w ∧
        I.S0.nodeNext + (I.numParts + 1) < 2 ^ w ∧
        2 * (I.S0.teNext + (I.numParts + 1)) < 2 ^ w ∧
        I.S0.adhNext + 2 * sumE < 2 ^ w ∧
        I.S0.vNext + 4 * sumE + 1 < 2 ^ w ∧
        2 * sumE + 1 < 2 ^ w ∧
        I.S0.hg.numEdges + 2 * (I.numParts + 1) + 4 < 2 ^ w ∧
        I.S0.hg.totalInc + 5 * sumE < 2 ^ w ∧
        (∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + 2 * I.edges.length + 2 * (I.numParts + 1) + 3 < 2 ^ w) ∧
        I.S0.nSize.getD I.t 0 + 3 * sumE + I.edges.length + 4 < 2 ^ w ∧
        I.edges.length + 2 * sumE + 2 < 2 ^ w ∧
        I.L.AddrsOk I.S0 w ∧
        offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧
        nodeOutP + I.nodeOut.length < 2 ^ w ∧ vOutP + I.vOut.length < 2 ^ w ∧
        bdOutP + I.bdOut.length < 2 ^ w ∧ gBdOutP + I.gBdOut.length < 2 ^ w ∧
        tcP + I.touched.length < 2 ^ w ∧ mo1P + I.mapOut1.length < 2 ^ w ∧
        mo2P + I.mapOut2.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.L I.S0 *
      sbdSplitPartBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
        I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut1 I.mapOut2 a0 a1 b0 b1 c0 c1
  post := fun I args r =>
    ⨆ (offP : ℕ) (edgesP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ)
      (tcP : ℕ) (mo1P : ℕ) (mo2P : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (nodeOut' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut1' : List ℕ) (mapOut2' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
      ⌜args = [I.L.descP, I.t, offP, edgesP, I.numParts, nodeOutP,
          vOutP, bdOutP, gBdOutP, tcP, mo1P, mo2P, ohP, o2P, om2P] ∧
        SplitPartPost I S' nodeOut' r ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        gBdOut'.length = I.gBdOut.length ∧ touched'.length = I.touched.length ∧
        mapOut1'.length = I.mapOut1.length ∧ mapOut2'.length = I.mapOut2.length ∧
        I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' *
      sbdSplitPartBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
        nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' a0' a1' b0' b1' c0' c1'

/-! ### Pure helpers for `sbdSplitPartitionImplicit_meets` -/

private lemma csr_sub_eq_len_sub_parts {off edges : List ℕ} {numParts : ℕ}
    (hCSR : ValidCSROff off edges numParts)
    (hge1 : ∀ i < numParts, 1 ≤ (csrSlice off edges i).length) :
    ∀ k ≤ numParts, csrSumLenGe2 off edges k - csrCntGe2 off edges k + k = off.getD k 0 := by
  intro k hk
  induction k with
  | zero => simp [csrSumLenGe2, csrCntGe2]; exact hCSR.2.1.symm
  | succ k ih =>
    have ih' := ih (by wr_omega)
    have hle := csrCntGe2_le_sumLen off edges k
    have h1 := hge1 k (by wr_omega)
    have hlen := csrSlice_length hCSR (by wr_omega : k < numParts)
    have hmono := hCSR.2.2.2 k (by wr_omega)
    rw [csrSumLenGe2_succ, csrCntGe2_succ]
    split_ifs with hge2 <;> wr_omega

private lemma splitPart_buf_unfold (I : SplitPartIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P : ℕ)
    (nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' : List ℕ)
    (a0' a1' b0' b1' c0' c1' : ℕ) :
    sbdSplitPartBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut1' mapOut2' a0' a1' b0' b1' c0' c1' =
      Assn.list offP I.off * Assn.list edgesP I.edges * Assn.list nodeOutP nodeOut' *
      Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' *
      Assn.list tcP touched' * Assn.list mo1P mapOut1' * Assn.list mo2P mapOut2' *
      (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') *
      (om2P ↦ c0') * (om2P + 1 ↦ c1') := rfl

private lemma splitPart_rem1_post {I : SplitPartIn} {S' : SBDState} {nodeOut' : List ℕ}
    (hEnd : I.edges.Nodup) (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hrem1 : I.S0.nDeg.getD I.t 0 - I.edges.length = 1)
    (hPost : SplitFamilyPost ⟨I.G, I.L, I.S0, I.t, I.off, I.edges, I.numParts, I.nodeOut,
      I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut1⟩ S' nodeOut')
    (hroom : SplitPartRoom I S') :
    SplitPartPost I S' nodeOut' I.t := by
  refine ⟨hPost.validAdh', hPost.t_act', hPost.nodeOut_len, ?_, Or.inl ⟨rfl, hrem1, hPost.chain⟩,
    hroom⟩
  intro hV0 ht0_lt ht0_act ht0_deg
  let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
  let U_nbrs : Finset I.S0.ActiveNode := I.edges.toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)
  have hU_sub : U_nbrs ⊆ (hV0.toSBD.torso t0).edges := fun s hs => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    change _ ∈ I.S0.activeTree.neighborFinset t0
    exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hV0 ht0_deg (hEsub e (List.mem_toFinset.mp he)))
  have hU_card : U_nbrs.card = I.edges.length := by
    rw [Finset.card_image_of_injOn ((arenaEdgeNbr_injOn hV0 ht0_deg).mono
      (Finset.coe_subset.mpr fun e he => hEsub e (List.mem_toFinset.mp he))),
      List.toFinset_card_of_nodup hEnd]
  have hCh_card : ((hV0.toSBD.torso t0).compl U_nbrs).card = 1 := by
    have hsd : ((hV0.toSBD.torso t0).edges \ U_nbrs).card =
        (hV0.toSBD.torso t0).edges.card - U_nbrs.card := Finset.card_sdiff_of_subset hU_sub
    have hdeg : I.S0.nDeg.getD I.t 0 = I.S0.activeTree.degree t0 := sbd_node_deg_eq hV0 t0
    have hEcard : (hV0.toSBD.torso t0).edges.card = I.S0.activeTree.degree t0 :=
      SimpleGraph.card_neighborFinset_eq_degree (G := I.S0.activeTree) (v := t0)
    change ((hV0.toSBD.torso t0).edges \ U_nbrs).card = 1
    rw [hsd, hEcard, ← hdeg, hU_card]; wr_omega
  have hnot2 : ¬ (2 ≤ ((hV0.toSBD.torso t0).compl U_nbrs).card) := by wr_omega
  obtain ⟨nodeOf, hSF, _⟩ := hPost.isSplitFamily hV0 ht0_lt ht0_act ht0_deg
  have hite : (if 2 ≤ ((hV0.toSBD.torso t0).compl U_nbrs).card then
      insert ((hV0.toSBD.torso t0).compl U_nbrs)
        (((Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length).image fun i =>
          (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg))
    else
      ((Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length).image fun i =>
        (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)) =
    ((Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length).image fun i =>
      (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg) := ite_eq_right hnot2
  exact ⟨nodeOf, hite.symm ▸ hSF⟩

/-- Pure bridge for Branch 2 (`|C_h| ≥ 2`) of Lemma 8.4: translates CSR edge slices from `S0` to
`S1` via `mapOut1`, and combines the initial `IsSplitState` with `SplitFamilyPost` on `tC`. -/
private lemma splitPart_rem2_bridge {I : SplitPartIn} {S1 : SBDState} {mapOut1' : List ℕ}
    (hVA0 : I.S0.ValidAdh I.G) (ht0_lt : I.t < I.S0.capN)
    (ht0_act : I.S0.nActive.getD I.t 0 = 1) (ht0_int : I.S0.nIsLeaf.getD I.t 0 = 0)
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hSp : IsSplitState I.S0 S1 I.t I.edges mapOut1') (hVA1 : S1.ValidAdh I.G)
    (hmo1_len : I.edges.length ≤ mapOut1'.length) :
    let edges1 := mapOut1'.take I.edges.length
    ValidCSROff I.off edges1 I.numParts ∧
    edges1.Nodup ∧
    (∀ e ∈ edges1, e ∈ S1.torsoEdgeSet I.S0.nodeNext) ∧
    (∀ i < I.numParts, (csrSlice I.off edges1 i).length = (csrSlice I.off I.edges i).length) ∧
    (∀ k < I.edges.length, (S1.hg.toHGraph.inc (edges1.getD k 0)).card =
      (I.S0.hg.toHGraph.inc (I.edges.getD k 0)).card) ∧
    (edges1.map fun e => (S1.hg.toHGraph.inc e).card).sum =
      (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ∧
    edgeSetWork S1.hg.toHGraph edges1 = edgeSetWork I.S0.hg.toHGraph I.edges ∧
    (∃ eCh ∈ S1.torsoEdgeSet I.S0.nodeNext, eCh ∉ edges1 ∧
      S1.hNode.getD (S1.hOpp.getD (S1.eToH.getD eCh 0) 0) 0 = I.t) := by
  intro edges1
  have hlen1 : edges1.length = I.edges.length := by
    dsimp only [edges1]; rw [List.length_take]; exact Nat.min_eq_left hmo1_len
  have hget1 : ∀ k (hk : k < I.edges.length),
      edges1.getD k 0 = S1.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD k 0) 0) 0 ∧
      edges1.getD k 0 ∈ S1.torsoEdgeSet I.S0.nodeNext := fun k hk => by
    have h1 := hSp.mapOut_spec k hk
    have h2 : edges1.getD k 0 = mapOut1'.getD k 0 := by
      dsimp only [edges1]
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_take]; wr_omega), List.getElem_take,
        ← List.getD_eq_getElem mapOut1' 0 (by wr_omega)]
    rw [h2]; exact h1
  have hCSR1 : ValidCSROff I.off edges1 I.numParts := ⟨hCSR.1, hCSR.2.1, hCSR.2.2.1.trans hlen1.symm, hCSR.2.2.2⟩
  have hV0 := hVA0.1; have hV1 := hVA1.1
  let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
  have ht0_deg : 2 ≤ I.S0.activeTree.degree t0 := by
    by_contra hlt; have h1 := (hV0.leaf_flag t0).1.mpr (by wr_omega); dsimp only [t0] at h1; wr_omega
  have htC_lt : I.S0.nodeNext < S1.capN := by
    have := hSp.struct'.nodeNext_le; rw [hSp.nodeNext_eq] at this; wr_omega
  let tC1 : S1.ActiveNode := ⟨I.S0.nodeNext, htC_lt, hSp.nActive_tC⟩
  have htC_deg : 2 ≤ S1.activeTree.degree tC1 := by
    have hnd : S1.nDeg.getD I.S0.nodeNext 0 = S1.activeTree.degree tC1 := sbd_node_deg_eq hV1 tC1
    rw [hSp.nDeg_tC] at hnd; have := hSp.C_ge2; wr_omega
  have he1_nd : edges1.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Fin.ext; dsimp only
    have ha' : a < I.edges.length := hlen1 ▸ ha
    have hb' : b < I.edges.length := hlen1 ▸ hb
    have hga := (hget1 a ha').1; have hgb := (hget1 b hb').1
    rw [List.getD_eq_getElem edges1 0 ha] at hga; rw [List.getD_eq_getElem edges1 0 hb] at hgb
    have hheq : S1.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD a 0) 0) 0 =
        S1.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD b 0) 0) 0 := hga.symm.trans (hab.trans hgb)
    have hmem_a : I.edges.getD a 0 ∈ I.edges := by rw [List.getD_eq_getElem I.edges 0 ha']; exact List.getElem_mem ha'
    have hmem_b : I.edges.getD b 0 ∈ I.edges := by rw [List.getD_eq_getElem I.edges 0 hb']; exact List.getElem_mem hb'
    have hha : I.S0.eToH.getD (I.edges.getD a 0) 0 ∈ I.S0.nodeHalfEdges I.t ∧
        I.S0.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD a 0) 0) 0 = I.edges.getD a 0 := by
      have hm := hEsub _ hmem_a
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨h', hh', hEq⟩ := hm
      rw [← hEq, (hV0.arena_edge_of_half t0 ht0_deg h' hh').2.1]; exact ⟨hh', rfl⟩
    have hhb : I.S0.eToH.getD (I.edges.getD b 0) 0 ∈ I.S0.nodeHalfEdges I.t ∧
        I.S0.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD b 0) 0) 0 = I.edges.getD b 0 := by
      have hm := hEsub _ hmem_b
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨h', hh', hEq⟩ := hm
      rw [← hEq, (hV0.arena_edge_of_half t0 ht0_deg h' hh').2.1]; exact ⟨hh', rfl⟩
    have hha1 : I.S0.eToH.getD (I.edges.getD a 0) 0 ∈ S1.nodeHalfEdges I.S0.nodeNext :=
      (hSp.dll_tC.2 _).mpr (Or.inr ⟨hha.1, by rwa [hha.2]⟩)
    have hhb1 : I.S0.eToH.getD (I.edges.getD b 0) 0 ∈ S1.nodeHalfEdges I.S0.nodeNext :=
      (hSp.dll_tC.2 _).mpr (Or.inr ⟨hhb.1, by rwa [hhb.2]⟩)
    have hh1a := (hSp.arena_tC _ hha1).2.1; have hh1b := (hSp.arena_tC _ hhb1).2.1
    have hhalf_eq : I.S0.eToH.getD (I.edges.getD a 0) 0 = I.S0.eToH.getD (I.edges.getD b 0) 0 := by
      rw [← hh1a, hheq, hh1b]
    have hed_eq : I.edges[a]'ha' = I.edges[b]'hb' := by
      rw [← List.getD_eq_getElem I.edges 0 ha', ← List.getD_eq_getElem I.edges 0 hb', ← hha.2, hhalf_eq, hhb.2]
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hEnd) (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hed_eq)
  have he1_sub : ∀ e ∈ edges1, e ∈ S1.torsoEdgeSet I.S0.nodeNext := fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    rw [← List.getD_eq_getElem edges1 0 hk]; exact (hget1 k (hlen1 ▸ hk)).2
  have hcard1 : ∀ k < I.edges.length, (S1.hg.toHGraph.inc (edges1.getD k 0)).card =
      (I.S0.hg.toHGraph.inc (I.edges.getD k 0)).card := fun k hk => by
    have hmem_k : I.edges.getD k 0 ∈ I.edges := by rw [List.getD_eq_getElem I.edges 0 hk]; exact List.getElem_mem hk
    have hha : I.S0.eToH.getD (I.edges.getD k 0) 0 ∈ I.S0.nodeHalfEdges I.t ∧
        I.S0.hTorsoE.getD (I.S0.eToH.getD (I.edges.getD k 0) 0) 0 = I.edges.getD k 0 := by
      have hm := hEsub _ hmem_k
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨h', hh', hEq⟩ := hm
      rw [← hEq, (hV0.arena_edge_of_half t0 ht0_deg h' hh').2.1]; exact ⟨hh', rfl⟩
    wr_set h := I.S0.eToH.getD (I.edges.getD k 0) 0
    have hh_lt : h < 2 * I.S0.teNext := ((hV0.node_dll I.t ht0_lt ht0_act).1.bounds h hha.1).2
    have hte_lt : I.S0.hEdge.getD h 0 < I.S0.teNext :=
      (((hV0.node_dll I.t ht0_lt ht0_act).2.2.1 h).mp hha.1).1.1.2.1
    have hh1 : h ∈ S1.nodeHalfEdges I.S0.nodeNext :=
      (hSp.dll_tC.2 h).mpr (Or.inr ⟨hha.1, by rwa [hha.2]⟩)
    rw [(hget1 k hk).1]
    have c1 := SBDState.arena_inc_card_eq_adhLen hV1 htC_deg hh1
    have c0 := SBDState.arena_inc_card_eq_adhLen hV0 ht0_deg hha.1
    rw [hha.2] at c0
    rw [c1, c0, hSp.hEdge_old h hh_lt, (hSp.adh_old _ hte_lt).2]
  have hmap_eq : edges1.map (fun e => (S1.hg.toHGraph.inc e).card) =
      I.edges.map (fun e => (I.S0.hg.toHGraph.inc e).card) := by
    apply List.ext_getElem (by simp [hlen1])
    intro k h1 h2
    simp only [List.getElem_map]
    have hk : k < I.edges.length := by simpa using h2
    rw [← List.getD_eq_getElem edges1 0 (hlen1.symm ▸ hk), ← List.getD_eq_getElem I.edges 0 hk]
    exact hcard1 k hk
  have hwork1 : edgeSetWork S1.hg.toHGraph edges1 = edgeSetWork I.S0.hg.toHGraph I.edges := by
    unfold edgeSetWork
    have hm1 : edges1.map (fun e => (S1.hg.toHGraph.inc e).card + 1) =
        I.edges.map (fun e => (I.S0.hg.toHGraph.inc e).card + 1) := by
      apply List.ext_getElem (by simp [hlen1])
      intro k h1 h2
      simp only [List.getElem_map]
      have hk : k < I.edges.length := by simpa using h2
      rw [← List.getD_eq_getElem edges1 0 (hlen1.symm ▸ hk), ← List.getD_eq_getElem I.edges 0 hk, hcard1 k hk]
    rw [hm1]
  -- Witness the new tree edge's half-edge `2 * I.S0.teNext + 1` in `S1.torsoEdgeSet tC` not in `edges1`.
  have hh2_mem : 2 * I.S0.teNext + 1 ∈ S1.nodeHalfEdges I.S0.nodeNext := (hSp.dll_tC.2 _).mpr (Or.inl rfl)
  wr_set eCh := S1.hTorsoE.getD (2 * I.S0.teNext + 1) 0
  have heCh_mem : eCh ∈ S1.torsoEdgeSet I.S0.nodeNext :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨2 * I.S0.teNext + 1, hh2_mem, rfl⟩)
  have heCh_e2h : S1.eToH.getD eCh 0 = 2 * I.S0.teNext + 1 := (hSp.arena_tC _ hh2_mem).2.1
  have heCh_not : eCh ∉ edges1 := fun hm => by
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hm
    have hk' : k < I.edges.length := hlen1 ▸ hk
    have hga := (hget1 k hk').1
    rw [List.getD_eq_getElem edges1 0 hk, hEq] at hga
    have hmem_k : I.edges.getD k 0 ∈ I.edges := by rw [List.getD_eq_getElem I.edges 0 hk']; exact List.getElem_mem hk'
    have hha_mem := hEsub _ hmem_k
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hha_mem
    obtain ⟨h', hh', hEq'⟩ := hha_mem
    have hhe2h : I.S0.eToH.getD (I.edges.getD k 0) 0 = h' := by
      rw [← hEq']; exact (hV0.arena_edge_of_half t0 ht0_deg h' hh').2.1
    have hh'_lt := ((hV0.node_dll I.t ht0_lt ht0_act).1.bounds h' hh').2
    have hh'_in1 : h' ∈ S1.nodeHalfEdges I.S0.nodeNext :=
      (hSp.dll_tC.2 h').mpr (Or.inr ⟨hh', by rwa [hEq']⟩)
    have h1 := (hSp.arena_tC h' hh'_in1).2.1
    rw [← hhe2h, ← hga, heCh_e2h] at h1; wr_omega
  have heCh_nbr : S1.hNode.getD (S1.hOpp.getD (S1.eToH.getD eCh 0) 0) 0 = I.t := by
    rw [heCh_e2h, hSp.hNew.2.2.2.1, hSp.hNew.1]
  refine ⟨hCSR1, he1_nd, he1_sub,
    fun i hi => by rw [csrSlice_length hCSR1 hi, csrSlice_length hCSR hi],
    hcard1, by rw [hmap_eq], hwork1, ⟨eCh, heCh_mem, heCh_not, heCh_nbr⟩⟩

set_option maxHeartbeats 400000 in
/-- Pure post-assembly for Branch 2 (`|C_h| ≥ 2`) of Lemma 8.4: combines `IsSplitState S0 S1`
and `SplitFamilyPost S1 S'` into `SplitPartPost I S' nodeOut' I.S0.nodeNext`. -/
private lemma splitPart_rem2_post {I : SplitPartIn} {S1 S' : SBDState}
    {mapOut1' nodeOut' vOut1 bdOut1 gBdOut1 touched1 : List ℕ}
    (hVA0 : I.S0.ValidAdh I.G) (ht0_lt : I.t < I.S0.capN)
    (ht0_act : I.S0.nActive.getD I.t 0 = 1) (ht0_int : I.S0.nIsLeaf.getD I.t 0 = 0)
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hSp : IsSplitState I.S0 S1 I.t I.edges mapOut1') (hVA1 : S1.ValidAdh I.G)
    (hmo1_len : I.edges.length ≤ mapOut1'.length)
    (hPost1 : SplitFamilyPost ⟨I.G, I.L, S1, I.S0.nodeNext, I.off, mapOut1'.take I.edges.length,
      I.numParts, I.nodeOut, vOut1, bdOut1, gBdOut1, touched1, I.mapOut2⟩ S' nodeOut')
    (hroom : SplitPartRoom I S') :
    SplitPartPost I S' nodeOut' I.S0.nodeNext := by
  classical
  have hbr := splitPart_rem2_bridge hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hSp hVA1 hmo1_len
  refine ⟨hPost1.validAdh', hPost1.t_act', hPost1.nodeOut_len, ?_,
    Or.inr ⟨rfl, S1, mapOut1', hSp, hVA1, hmo1_len, hPost1.chain⟩, hroom⟩
  intro hV0 ht0_lt' ht0_act' ht0_deg
  have hV0_eq : hV0 = hVA0.1 := Subsingleton.elim _ _; subst hV0_eq
  let t0 : I.S0.ActiveNode := ⟨I.t, ht0_lt, ht0_act⟩
  let tc' : S'.ActiveNode := ⟨I.S0.nodeNext, hPost1.t_act'.1, hPost1.t_act'.2.1⟩
  let edges1 := mapOut1'.take I.edges.length
  obtain ⟨hV1_raw, tC1, tR1, π, htC1, htR1, hπ, _, hSO⟩ := isSplitState_valid hVA0 hSp
  have hV1_eq : hV1_raw = hVA1.1 := Subsingleton.elim _ _; subst hV1_eq
  have htC1_lt : I.S0.nodeNext < S1.capN := htC1 ▸ tC1.2.1
  have htC1_act : S1.nActive.getD I.S0.nodeNext 0 = 1 := htC1 ▸ tC1.2.2
  have htC1_eq : tC1 = ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ := Subtype.ext htC1
  have htC1_deg : 2 ≤ S1.activeTree.degree ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ := by
    have hnd := sbd_node_deg_eq hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩
    dsimp only at hnd; rw [hSp.nDeg_tC] at hnd; have := hSp.C_ge2; wr_omega
  obtain ⟨nodeOf1, hSF1, hno1_val⟩ := hPost1.isSplitFamily hVA1.1 htC1_lt htC1_act htC1_deg
  let U_nbrs : Finset I.S0.ActiveNode := I.edges.toFinset.image (arenaEdgeNbr hVA0.1 t0 ht0_deg)
  let Ch_nbrs : Finset I.S0.ActiveNode := (hVA0.1.toSBD.torso t0).compl U_nbrs
  have hCh_ge2 : 2 ≤ Ch_nbrs.card := hSO.card_compl
  have hpart_len := hbr.2.2.2.1
  have hpi_edge : ∀ k (hk : k < I.edges.length),
      let e0 := I.edges.getD k 0
      let e1 := edges1.getD k 0
      π (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1) =
        arenaEdgeNbr hVA0.1 t0 ht0_deg e0 ∧
      hVA1.1.toSBD.edgeSide (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1)
          ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ =
        hVA0.1.toSBD.edgeSide (arenaEdgeNbr hVA0.1 t0 ht0_deg e0) t0 := by
    intro k hk e0 e1
    have hmem_k : e0 ∈ I.edges := by dsimp only [e0]; rw [List.getD_eq_getElem I.edges 0 hk]; exact List.getElem_mem hk
    have he0_mem : e0 ∈ I.S0.torsoEdgeSet I.t := hEsub e0 hmem_k
    have he1_eq : e1 = S1.hTorsoE.getD (I.S0.eToH.getD e0 0) 0 ∧ e1 ∈ S1.torsoEdgeSet I.S0.nodeNext := by
      have h1 := hSp.mapOut_spec k hk
      have h2 : e1 = mapOut1'.getD k 0 := by
        dsimp only [e1, edges1]
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_take]; wr_omega), List.getElem_take,
          ← List.getD_eq_getElem mapOut1' 0 (by wr_omega)]
      rw [h2]; exact h1
    wr_set h := I.S0.eToH.getD e0 0
    have hha : h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 = e0 := by
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he0_mem
      obtain ⟨h', hh', hEq⟩ := he0_mem
      have hh'_eq := (hVA0.1.arena_edge_of_half t0 ht0_deg h' hh').2.1
      dsimp only [h]; rw [← hEq, hh'_eq]; exact ⟨hh', rfl⟩
    have hh_lt : h < 2 * I.S0.teNext := ((hVA0.1.node_dll I.t ht0_lt ht0_act).1.bounds h hha.1).2
    have hte_act := ((hVA0.1.node_dll I.t ht0_lt ht0_act).2.2.1 h).mp hha.1
    wr_set te := I.S0.hEdge.getD h 0
    have hh1 : h ∈ S1.nodeHalfEdges I.S0.nodeNext :=
      (hSp.dll_tC.2 h).mpr (Or.inr ⟨hha.1, by rwa [hha.2]⟩)
    have he1_e2h : S1.eToH.getD e1 0 = h := by
      have h1 := (hSp.arena_tC h hh1).2.1; rw [← he1_eq.1] at h1; exact h1
    have hopp_ne_t : I.S0.hNode.getD (I.S0.hOpp.getD h 0) 0 ≠ I.t := by
      have hv := hVA0.1.te_valid te hte_act.1.1
      rcases hte_act.1.2 with heq | heq
      · rw [heq, hv.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 ((heq ▸ hte_act.2).trans hEq.symm)
      · rw [heq, hv.2.2.2.2.2.2.1]; intro hEq; exact hv.2.2.2.2.1 (hEq.trans (heq ▸ hte_act.2).symm)
    have hopp_mem : I.S0.hOpp.getD h 0 ∈ [2 * te, 2 * te + 1] := by
      have hv := hVA0.1.te_valid te hte_act.1.1
      rcases hte_act.1.2 with heq | heq
      · rw [heq, hv.2.2.2.2.2.1]; simp
      · rw [heq, hv.2.2.2.2.2.2.1]; simp
    have hval1 : (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1).1 =
        (arenaEdgeNbr hVA0.1 t0 ht0_deg e0).1 := by
      rw [arenaEdgeNbr_val hVA1.1 htC1_deg he1_eq.2, arenaEdgeNbr_val hVA0.1 ht0_deg he0_mem,
        he1_e2h, hSp.hOpp_old h hh_lt, hSp.hNode_old te hte_act.1.1 _ hopp_mem,
        ite_eq_right (fun h0 => hopp_ne_t h0.1)]
    have hne_tC : (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1).1 ≠ I.S0.nodeNext := by
      rw [hval1]; have := hVA0.1.active_lt _ (arenaEdgeNbr hVA0.1 t0 ht0_deg e0).2.1 (arenaEdgeNbr hVA0.1 t0 ht0_deg e0).2.2; wr_omega
    have hpi_eq : π (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1) =
        arenaEdgeNbr hVA0.1 t0 ht0_deg e0 := Subtype.ext (by rw [hπ, ite_eq_right hne_tC, hval1])
    have hne_tR : arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1 ≠ tR1 := by
      intro hEq; have := congrArg Subtype.val hEq; rw [hval1, htR1] at this
      exact (arenaEdgeNbr_adj hVA0.1 ht0_deg he0_mem).ne (Subtype.ext this.symm)
    have hSO_swap : SuperbranchDecomp.IsSplitOf hVA1.1.toSBD hVA0.1.toSBD t0 Ch_nbrs tR1 tC1 π :=
      isSplitOf_swap hSO
    have hadj1 : S1.activeTree.Adj tC1 (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg e1) :=
      htC1_eq.symm ▸ arenaEdgeNbr_adj hVA1.1 htC1_deg he1_eq.2
    have hpres := isSplitOf_edgeSide_preserved hSO_swap hadj1 hne_tR
    rw [hpi_eq, htC1_eq] at hpres
    exact ⟨hpi_eq, hpres⟩
  let idxs := (Finset.range I.numParts).filter fun i => 2 ≤ (csrSlice I.off I.edges i).length
  let partNbrs0 : ℕ → Finset I.S0.ActiveNode := fun i =>
    (csrSlice I.off I.edges i).toFinset.image (arenaEdgeNbr hVA0.1 t0 ht0_deg)
  let partNbrs1 : ℕ → Finset S1.ActiveNode := fun i =>
    (csrSlice I.off edges1 i).toFinset.image (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg)
  have hpart_bd_eq : ∀ i < I.numParts,
      (hVA1.1.toSBD.torso ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩).bd (partNbrs1 i) =
      (hVA0.1.toSBD.torso t0).bd (partNbrs0 i) := by
    intro i hi
    have hsub1 : partNbrs1 i ⊆ (hVA1.1.toSBD.torso ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩).edges := fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      change _ ∈ S1.activeTree.neighborFinset _
      exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hVA1.1 htC1_deg (hbr.2.2.1 e (csrSlice_mem_edges (List.mem_toFinset.mp he))))
    have hsub0 : partNbrs0 i ⊆ (hVA0.1.toSBD.torso t0).edges := fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      change _ ∈ I.S0.activeTree.neighborFinset _
      exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hVA0.1 ht0_deg (hEsub e (csrSlice_mem_edges (List.mem_toFinset.mp he))))
    rw [hVA1.1.toSBD.bd_torso htC1_deg hsub1, hVA0.1.toSBD.bd_torso ht0_deg hsub0]
    congr 1; ext eG
    simp only [SuperbranchDecomp.expandTorso, Finset.mem_biUnion]
    constructor
    · rintro ⟨s1, hs1, heG⟩
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs1).1
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he1)
      have hr' : r < I.off.getD (i + 1) 0 - I.off.getD i 0 := by rwa [csrSlice_length hbr.1 hi] at hr
      have hk : I.off.getD i 0 + r < I.edges.length := by
        have := validCSROff_le_len hCSR (i + 1) (by wr_omega); wr_omega
      have he1_get : (csrSlice I.off edges1 i)[r]'hr = edges1.getD (I.off.getD i 0 + r) 0 := by
        simp only [csrSlice, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem edges1 0 (by rw [List.length_take]; wr_omega)]
      have he0_mem : I.edges.getD (I.off.getD i 0 + r) 0 ∈ csrSlice I.off I.edges i := by
        have hr0 : r < (csrSlice I.off I.edges i).length := by rwa [csrSlice_length hCSR hi]
        have hEq : (csrSlice I.off I.edges i)[r]'hr0 = I.edges.getD (I.off.getD i 0 + r) 0 := by
          simp only [csrSlice, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem I.edges 0 hk]
        rw [← hEq]; exact List.getElem_mem hr0
      have hm0 := Finset.mem_image_of_mem (arenaEdgeNbr hVA0.1 t0 ht0_deg) (List.mem_toFinset.mpr he0_mem)
      refine ⟨arenaEdgeNbr hVA0.1 t0 ht0_deg (I.edges.getD (I.off.getD i 0 + r) 0),
        Finset.mem_inter.mpr ⟨hm0, hsub0 hm0⟩, ?_⟩
      rw [he1_get, (hpi_edge _ hk).2] at heG; exact heG
    · rintro ⟨s0, hs0, heG⟩
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs0).1
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he0)
      have hr' : r < I.off.getD (i + 1) 0 - I.off.getD i 0 := by rwa [csrSlice_length hCSR hi] at hr
      have hk : I.off.getD i 0 + r < I.edges.length := by
        have := validCSROff_le_len hCSR (i + 1) (by wr_omega); wr_omega
      have he0_get : (csrSlice I.off I.edges i)[r]'hr = I.edges.getD (I.off.getD i 0 + r) 0 := by
        simp only [csrSlice, List.getElem_take, List.getElem_drop]
        rw [List.getD_eq_getElem I.edges 0 hk]
      have he1_mem : edges1.getD (I.off.getD i 0 + r) 0 ∈ csrSlice I.off edges1 i := by
        have hr1 : r < (csrSlice I.off edges1 i).length := by rwa [csrSlice_length hbr.1 hi]
        have hEq : (csrSlice I.off edges1 i)[r]'hr1 = edges1.getD (I.off.getD i 0 + r) 0 := by
          simp only [csrSlice, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem edges1 0 (by rw [List.length_take]; wr_omega)]
        rw [← hEq]; exact List.getElem_mem hr1
      have hm1 := Finset.mem_image_of_mem (arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg)
        (List.mem_toFinset.mpr he1_mem)
      refine ⟨arenaEdgeNbr hVA1.1 ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩ htC1_deg (edges1.getD (I.off.getD i 0 + r) 0),
        Finset.mem_inter.mpr ⟨hm1, hsub1 hm1⟩, ?_⟩
      rw [he0_get] at heG; rw [(hpi_edge _ hk).2]; exact heG
  have ht_ne_nN : I.t ≠ I.S0.nodeNext := by have := hVA0.1.active_lt I.t ht0_lt ht0_act; wr_omega
  have ht1_lt : I.t < S1.capN := hSp.capN_eq.symm ▸ ht0_lt
  have ht1_act : S1.nActive.getD I.t 0 = 1 := by rw [hSp.nActive_other I.t ht_ne_nN]; exact ht0_act
  obtain ⟨ht'_lt, ht'_act, ht'_adj, ht'_adh⟩ := hPost1.unsplit_adj_adh I.t ht1_lt ht1_act hbr.2.2.2.2.2.2.2
  have ht_adh_Ch : hPost1.validAdh'.1.toSBD.adh ⟨I.t, ht'_lt, ht'_act⟩ tc' =
      (hVA0.1.toSBD.torso t0).bd Ch_nbrs := by
    rw [ht'_adh hVA1.1 htC1_lt htC1_act ht1_lt ht1_act]
    have htR1_eq : tR1 = ⟨I.t, ht1_lt, ht1_act⟩ := Subtype.ext htR1
    rw [← htR1_eq, ← htC1_eq, hVA1.1.toSBD.adh_symm hSO.contracted.adj_uv, hSO.adh_new]
    exact (HGraph.bd_compl _ _).symm
  have hpart0_sub_U : ∀ i ∈ idxs, partNbrs0 i ⊆ U_nbrs := fun i hi s hs => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (csrSlice_mem_edges (List.mem_toFinset.mp he)))
  have hpart0_ne : ∀ i ∈ idxs, (partNbrs0 i).Nonempty := fun i hi => by
    have hge := (Finset.mem_filter.mp hi).2
    have hne : csrSlice I.off I.edges i ≠ [] := fun h => by simp [h] at hge
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨arenaEdgeNbr hVA0.1 t0 ht0_deg e, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)⟩
  have hpart0_disj : ∀ i ∈ idxs, ∀ j ∈ idxs, i ≠ j → Disjoint (partNbrs0 i) (partNbrs0 j) := fun i hi j hj hne => by
    rw [Finset.disjoint_left]; intro s h1 h2
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e2, he2, heq⟩ := Finset.mem_image.mp h2
    have he12 : e2 = e1 := arenaEdgeNbr_injOn hVA0.1 ht0_deg
      (hEsub e2 (csrSlice_mem_edges (List.mem_toFinset.mp he2)))
      (hEsub e1 (csrSlice_mem_edges (List.mem_toFinset.mp he1))) heq
    subst he12
    exact Finset.disjoint_left.mp
      (csrSlice_disjoint hCSR hEnd (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne) he1 he2
  have hpart0_inj : ∀ i ∈ idxs, ∀ j ∈ idxs, partNbrs0 i = partNbrs0 j → i = j := fun i hi j hj heq => by
    by_contra hne; obtain ⟨s, hs⟩ := hpart0_ne i hi
    exact Finset.disjoint_left.mp (hpart0_disj i hi j hj hne) hs (heq ▸ hs)
  have hCh_disj : ∀ i ∈ idxs, Disjoint Ch_nbrs (partNbrs0 i) := fun i hi =>
    Finset.disjoint_left.mpr fun s hCh hpi => (HGraph.mem_compl.mp hCh).2 (hpart0_sub_U i hi hpi)
  have hCh_not_mem : Ch_nbrs ∉ idxs.image partNbrs0 := fun hm => by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    obtain ⟨s, hs⟩ := hpart0_ne i hi
    exact Finset.disjoint_left.mp (hCh_disj i hi) (heq.symm ▸ hs) hs
  let idxOf (C : Finset I.S0.ActiveNode) : ℕ :=
    if h : ∃ i ∈ idxs, partNbrs0 i = C then h.choose else 0
  have hidxOf_eq : ∀ i ∈ idxs, idxOf (partNbrs0 i) = i := fun i hi => by
    have hex : ∃ j ∈ idxs, partNbrs0 j = partNbrs0 i := ⟨i, hi, rfl⟩
    dsimp only [idxOf]; rw [dite_eq_left hex]
    exact hpart0_inj _ hex.choose_spec.1 i hi hex.choose_spec.2
  let nodeOf (C : Finset I.S0.ActiveNode) : S'.ActiveNode :=
    if C = Ch_nbrs then ⟨I.t, ht'_lt, ht'_act⟩ else nodeOf1 (partNbrs1 (idxOf C))
  have hnodeOf_Ch : nodeOf Ch_nbrs = ⟨I.t, ht'_lt, ht'_act⟩ := ite_eq_left rfl
  have hnodeOf_part : ∀ i ∈ idxs, nodeOf (partNbrs0 i) = nodeOf1 (partNbrs1 i) := fun i hi => by
    have hne : partNbrs0 i ≠ Ch_nbrs := fun h => hCh_not_mem (Finset.mem_image.mpr ⟨i, hi, h⟩)
    dsimp only [nodeOf]; rw [ite_eq_right hne, hidxOf_eq i hi]
  have hmem1 : ∀ i ∈ idxs, partNbrs1 i ∈
      ((Finset.range I.numParts).filter fun j => 2 ≤ (csrSlice I.off edges1 j).length).image partNbrs1 := fun i hi => by
    have hi_r := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_r,
      by rw [hpart_len i hi_r]; exact (Finset.mem_filter.mp hi).2⟩, rfl⟩
  have hSF_main : SuperbranchDecomp.IsSplitFamilyOf hPost1.validAdh'.1.toSBD hVA0.1.toSBD t0
      (insert Ch_nbrs (idxs.image partNbrs0)) tc' nodeOf := by
    refine ⟨ht0_deg, ?_, ?_, ?_, hSF1.deg_t', ?_, ?_, ?_, ?_⟩
    · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact Finset.sdiff_subset
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC'
        exact (hpart0_sub_U i hi).trans hSO.C_sub
    · intro C1 hC1 C2 hC2 hne
      rcases Finset.mem_insert.mp hC1 with rfl | h1 <;> rcases Finset.mem_insert.mp hC2 with rfl | h2
      · exact (hne rfl).elim
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact hCh_disj j hj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1; exact (hCh_disj i hi).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact hpart0_disj i hi j hj (fun h => hne (by rw [h]))
    · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hCh_ge2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC'
        have hsub : (csrSlice I.off I.edges i).toFinset ⊆ I.S0.torsoEdgeSet I.t := fun e he =>
          hEsub e (csrSlice_mem_edges (List.mem_toFinset.mp he))
        have hcard : (partNbrs0 i).card = (csrSlice I.off I.edges i).length := by
          dsimp only [partNbrs0]
          rw [Finset.card_image_of_injOn ((arenaEdgeNbr_injOn hVA0.1 ht0_deg).mono (Finset.coe_subset.mpr hsub)),
            List.toFinset_card_of_nodup (csrSlice_nodup hEnd i)]
        have hge := (Finset.mem_filter.mp hi).2
        change 2 ≤ (partNbrs0 i).card
        rw [hcard]; exact hge
    · intro C1 hC1 C2 hC2 heq
      rcases Finset.mem_insert.mp hC1 with rfl | h1 <;> rcases Finset.mem_insert.mp hC2 with rfl | h2
      · rfl
      · exfalso
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have hj_r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hj_ge : 2 ≤ (csrSlice I.off edges1 j).length := by rw [hpart_len j hj_r]; exact (Finset.mem_filter.mp hj).2
        rw [hnodeOf_Ch, hnodeOf_part j hj] at heq
        have hval := congrArg Subtype.val heq
        have hno_j := hno1_val j hj_r hj_ge
        have hge_j := hPost1.nodeOut_ge2 j hj_r hj_ge
        dsimp only at hno_j hge_j hval
        rw [hno_j, hge_j, hSp.nodeNext_eq] at hval
        have := hVA0.1.active_lt I.t ht0_lt ht0_act; wr_omega
      · exfalso
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        have hi_r := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hi_ge : 2 ≤ (csrSlice I.off edges1 i).length := by rw [hpart_len i hi_r]; exact (Finset.mem_filter.mp hi).2
        rw [hnodeOf_Ch, hnodeOf_part i hi] at heq
        have hval := congrArg Subtype.val heq
        have hno_i := hno1_val i hi_r hi_ge
        have hge_i := hPost1.nodeOut_ge2 i hi_r hi_ge
        dsimp only at hno_i hge_i hval
        rw [hno_i, hge_i, hSp.nodeNext_eq] at hval
        have := hVA0.1.active_lt I.t ht0_lt ht0_act; wr_omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        rw [hnodeOf_part i hi, hnodeOf_part j hj] at heq
        have hi_r := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hj_r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hi_ge : 2 ≤ (csrSlice I.off edges1 i).length := by rw [hpart_len i hi_r]; exact (Finset.mem_filter.mp hi).2
        have hj_ge : 2 ≤ (csrSlice I.off edges1 j).length := by rw [hpart_len j hj_r]; exact (Finset.mem_filter.mp hj).2
        have hval := congrArg Subtype.val heq
        have hno_i := hno1_val i hi_r hi_ge; have hge_i := hPost1.nodeOut_ge2 i hi_r hi_ge
        have hno_j := hno1_val j hj_r hj_ge; have hge_j := hPost1.nodeOut_ge2 j hj_r hj_ge
        dsimp only at hno_i hge_i hno_j hge_j hval
        rw [hno_i, hno_j, hge_i, hge_j] at hval
        have hcnt_eq : csrCntGe2 I.off edges1 i = csrCntGe2 I.off edges1 j := by
          change S1.nodeNext + csrCntGe2 I.off edges1 i = S1.nodeNext + csrCntGe2 I.off edges1 j at hval
          wr_omega
        have hij : i = j := by
          by_contra hne
          have hlt_cnt : ∀ a b, a < b → 2 ≤ (csrSlice I.off edges1 a).length →
              csrCntGe2 I.off edges1 a < csrCntGe2 I.off edges1 b := by
            intro a b hab ha
            have h1' : csrCntGe2 I.off edges1 a + 1 = csrCntGe2 I.off edges1 (a + 1) := by
              rw [csrCntGe2_succ, ite_eq_left ha]
            have hmono : ∀ u v, u ≤ v → csrCntGe2 I.off edges1 u ≤ csrCntGe2 I.off edges1 v := by
              intro u v huv; induction huv with | refl => exact le_rfl | step _ ih => rw [csrCntGe2_succ]; split_ifs <;> wr_omega
            have := hmono (a + 1) b (by wr_omega); wr_omega
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := hlt_cnt i j hlt hi_ge; wr_omega
          · have := hlt_cnt j i hlt hj_ge; wr_omega
        rw [hij]
    · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
      · rw [hnodeOf_Ch]; exact ht'_adj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC'
        rw [hnodeOf_part i hi]; exact hSF1.nodeOf_adj _ (hmem1 i hi)
    · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'
      · rw [hnodeOf_Ch]; exact ht_adh_Ch
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC'
        rw [hnodeOf_part i hi, hSF1.adh_nodeOf _ (hmem1 i hi)]
        exact hpart_bd_eq i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    · rw [hSF1.adhSize_eq, hSO.adhSize_eq]
      have hlam_Ch : (hVA0.1.toSBD.torso t0).lam U_nbrs = (hVA0.1.toSBD.torso t0).lam Ch_nbrs :=
        (HGraph.lam_compl _ _).symm
      have hsup_eq : (((Finset.range I.numParts).filter fun j => 2 ≤ (csrSlice I.off edges1 j).length).image partNbrs1).sup
          (fun C => (hVA1.1.toSBD.torso ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩).lam C) =
          (idxs.image partNbrs0).sup (fun C => (hVA0.1.toSBD.torso t0).lam C) := by
        rw [Finset.sup_image, Finset.sup_image]
        have hfilt : (Finset.range I.numParts).filter (fun j => 2 ≤ (csrSlice I.off edges1 j).length) = idxs := by
          ext j; simp only [idxs, Finset.mem_filter, Finset.mem_range]
          exact and_congr_right fun hj => by rw [hpart_len j hj]
        rw [hfilt]
        refine Finset.sup_congr rfl fun j hj => ?_
        change (hVA1.1.toSBD.torso _).lam (partNbrs1 j) = (hVA0.1.toSBD.torso t0).lam (partNbrs0 j)
        unfold HGraph.lam; exact congrArg Finset.card (hpart_bd_eq j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      change max (max hVA0.1.toSBD.adhSize ((hVA0.1.toSBD.torso t0).lam U_nbrs))
        ((((Finset.range I.numParts).filter fun j => 2 ≤ (csrSlice I.off edges1 j).length).image partNbrs1).sup
          (fun C => (hVA1.1.toSBD.torso ⟨I.S0.nodeNext, htC1_lt, htC1_act⟩).lam C)) = _
      rw [hsup_eq, hlam_Ch]
      have hins : (insert Ch_nbrs (idxs.image partNbrs0)).sup (fun C => (hVA0.1.toSBD.torso t0).lam C) =
          (hVA0.1.toSBD.torso t0).lam Ch_nbrs ⊔
            ((idxs.image partNbrs0).sup (fun C => (hVA0.1.toSBD.torso t0).lam C)) := by
        rw [Finset.sup_insert]
      exact (sup_assoc _ _ _).trans (congrArg (fun x => hVA0.1.toSBD.adhSize ⊔ x) hins.symm)
  refine ⟨nodeOf, ?_⟩
  rw [ite_eq_left hCh_ge2]
  exact hSF_main

/-- Pure arithmetic preconditions for calling `sbdSplitFamily` on `S'` in Branch 2 of Lemma 8.4,
factored out of `sbdSplitPartitionImplicit_meets` so `omega` never scans the `SE` context. -/
private lemma splitPart_rem2_pre {w : ℕ} {I : SplitPartIn} {S' : SBDState}
    {vOut' bdOut' gBdOut' touched' mapOut' : List ℕ}
    (hVA0 : I.S0.ValidAdh I.G) (ht0_lt : I.t < I.S0.capN)
    (ht0_act : I.S0.nActive.getD I.t 0 = 1) (ht0_int : I.S0.nIsLeaf.getD I.t 0 = 0)
    (hCSR : ValidCSROff I.off I.edges I.numParts) (hEnd : I.edges.Nodup)
    (hEsub : ∀ e ∈ I.edges, e ∈ I.S0.torsoEdgeSet I.t)
    (hnp2 : 2 ≤ I.numParts) (hge1 : ∀ i < I.numParts, 1 ≤ (csrSlice I.off I.edges i).length)
    (hnCap : I.S0.nodeNext + (I.numParts + 1) ≤ I.S0.capN)
    (hteCap : I.S0.teNext + (I.numParts + 1) ≤ I.S0.capTE)
    (haCap : I.S0.adhNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.capA)
    (hvCap : I.S0.vNext + 4 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capV)
    (heCap : I.S0.hg.edgeNext + 2 * I.edges.length + 2 * (I.numParts + 1) ≤ I.S0.hg.capE)
    (hiCap : I.S0.hg.incNext + 6 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capI)
    (hvOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.vOut.length)
    (hbdOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.bdOut.length)
    (hgbdOcap : (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.gBdOut.length)
    (htcCap : 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.touched.length)
    (hmo1Cap : I.edges.length ≤ I.mapOut1.length) (hmo2Cap : I.edges.length ≤ I.mapOut2.length)
    (hnW : I.S0.nodeNext + (I.numParts + 1) < 2 ^ w)
    (hteW : 2 * (I.S0.teNext + (I.numParts + 1)) < 2 ^ w)
    (haW : I.S0.adhNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w)
    (hvW : I.S0.vNext + 4 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (h2sumW : 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w)
    (hnumW : I.S0.hg.numEdges + 2 * (I.numParts + 1) + 4 < 2 ^ w)
    (htotW : I.S0.hg.totalInc + 5 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w)
    (hdegW : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + 2 * I.edges.length + 2 * (I.numParts + 1) + 3 < 2 ^ w)
    (hszW : I.S0.nSize.getD I.t 0 + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + I.edges.length + 4 < 2 ^ w)
    (hCsumW : I.edges.length + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w)
    (hSp : IsSplitState I.S0 S' I.t I.edges mapOut') (hVA1 : S'.ValidAdh I.G)
    (hcapV : S'.hg.capV = I.S0.hg.capV) (hcapE : S'.hg.capE = I.S0.hg.capE) (hcapI : S'.hg.capI = I.S0.hg.capI)
    (hadh : S'.adhNext ≤ I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hvN : S'.vNext ≤ I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (heN : S'.hg.edgeNext = I.S0.hg.edgeNext + I.edges.length + 2)
    (hiN : S'.hg.incNext ≤ I.S0.hg.incNext + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hnum : S'.hg.numEdges = I.S0.hg.numEdges + 2)
    (htot : S'.hg.totalInc = I.S0.hg.totalInc + 2 * I.S0.hg.toHGraph.lam I.edges.toFinset)
    (hvDeg : ∀ lv < I.S0.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.S0.hg.vDeg.getD lv 0 + I.edges.length + 2)
    (hvoL : vOut'.length = I.vOut.length) (hbdL : bdOut'.length = I.bdOut.length)
    (hgbL : gBdOut'.length = I.gBdOut.length) (htcL : touched'.length = I.touched.length)
    (hmoL : mapOut'.length = I.mapOut1.length) :
    let edges1 := mapOut'.take I.edges.length
    let sum1 := (edges1.map fun e => (S'.hg.toHGraph.inc e).card).sum
    ValidCSROff I.off edges1 I.numParts ∧ edges1.Nodup ∧
    (∀ e ∈ edges1, e ∈ S'.torsoEdgeSet I.S0.nodeNext) ∧
    3 + (csrSumLenGe2 I.off edges1 I.numParts - csrCntGe2 I.off edges1 I.numParts) ≤ S'.nDeg.getD I.S0.nodeNext 0 ∧
    I.S0.nodeNext < S'.capN ∧ S'.nActive.getD I.S0.nodeNext 0 = 1 ∧ S'.nIsLeaf.getD I.S0.nodeNext 0 = 0 ∧
    S'.nodeNext + I.numParts ≤ S'.capN ∧ S'.teNext + I.numParts ≤ S'.capTE ∧
    S'.adhNext + sum1 ≤ S'.capA ∧ S'.vNext + 2 * sum1 ≤ S'.hg.capV ∧
    S'.hg.edgeNext + edges1.length + 2 * I.numParts ≤ S'.hg.capE ∧ S'.hg.incNext + 3 * sum1 ≤ S'.hg.capI ∧
    sum1 ≤ vOut'.length ∧ sum1 ≤ bdOut'.length ∧ sum1 ≤ gBdOut'.length ∧
    2 * sum1 ≤ touched'.length ∧ edges1.length ≤ I.mapOut2.length ∧
    S'.nodeNext + I.numParts < 2 ^ w ∧ 2 * (S'.teNext + I.numParts) < 2 ^ w ∧
    S'.adhNext + sum1 < 2 ^ w ∧ S'.vNext + 2 * sum1 + 1 < 2 ^ w ∧
    2 * sum1 + 1 < 2 ^ w ∧ S'.hg.numEdges + 2 * I.numParts + 4 < 2 ^ w ∧
    S'.hg.totalInc + 3 * sum1 < 2 ^ w ∧
    (∀ lv < S'.hg.capV, S'.hg.vDeg.getD lv 0 + edges1.length + 2 * I.numParts + 3 < 2 ^ w) ∧
    S'.nSize.getD I.S0.nodeNext 0 + sum1 + 2 < 2 ^ w ∧
    edges1.length + 2 * sum1 + 2 < 2 ^ w ∧
    edges1.length = I.edges.length ∧
    edgeSetWork S'.hg.toHGraph edges1 = edgeSetWork I.S0.hg.toHGraph I.edges := by
  intro edges1 sum1
  have hmo1_len' : I.edges.length ≤ mapOut'.length := by wr_omega
  have hbr := splitPart_rem2_bridge hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hSp hVA1 hmo1_len'
  have hlen1 : edges1.length = I.edges.length := by
    dsimp only [edges1]; rw [List.length_take]; exact Nat.min_eq_left hmo1_len'
  have hsub1_eq := csr_sub_eq_len_sub_parts hbr.1
    (fun i hi => by rw [hbr.2.2.2.1 i hi]; exact hge1 i hi) I.numParts le_rfl
  rw [hbr.1.2.2.1, hlen1] at hsub1_eq
  have hsub1_eq' : csrSumLenGe2 I.off edges1 I.numParts - csrCntGe2 I.off edges1 I.numParts + I.numParts = I.edges.length := hsub1_eq
  have hcnt1_le := csrCntGe2_le_sumLen I.off edges1 I.numParts
  have hsum1 : sum1 = (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := hbr.2.2.2.2.2.1
  have hlam_le : I.S0.hg.toHGraph.lam I.edges.toFinset ≤
      (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
    have ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩ := by
      by_contra hlt; have h1 := (hVA0.1.leaf_flag ⟨I.t, ht0_lt, ht0_act⟩).1.mpr (by wr_omega); dsimp only at h1; wr_omega
    have hIn : ∀ e ∈ I.edges, e ∈ I.S0.hg.toHGraph.edges := fun e he => by
      have heT := hEsub e he; simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
      obtain ⟨h, hh, rfl⟩ := heT; exact (hVA0.1.arena_edge_of_half ⟨I.t, ht0_lt, ht0_act⟩ ht0_deg h hh).1
    have h3 : ∀ L : List ℕ, (I.S0.hg.toHGraph.edgeVerts L.toFinset).card ≤
        (L.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
      intro L; induction L with
      | nil => simp
      | cons e r ih =>
        simp only [List.toFinset_cons, HGraph.edgeVerts, Finset.biUnion_insert, List.map_cons, List.sum_cons]
        exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
    exact le_trans (Finset.card_le_card (I.S0.hg.toHGraph.bd_subset_edgeVerts
      (fun e he => hIn e (List.mem_toFinset.mp he)))) (h3 I.edges)
  refine ⟨hbr.1, hbr.2.1, hbr.2.2.1, by rw [hSp.nDeg_tC]; wr_omega,
    by rw [hSp.capN_eq]; wr_omega, hSp.nActive_tC, hSp.nIsLeaf_tC,
    by rw [hSp.nodeNext_eq, hSp.capN_eq]; wr_omega,
    by rw [hSp.teNext_eq, hSp.capTE_eq]; wr_omega,
    by rw [hsum1, hSp.capA_eq]; wr_omega,
    by rw [hsum1, hcapV]; wr_omega,
    by rw [hlen1, heN, hcapE]; wr_omega,
    by rw [hsum1, hcapI]; wr_omega,
    by rw [hsum1, hvoL]; exact hvOcap,
    by rw [hsum1, hbdL]; exact hbdOcap,
    by rw [hsum1, hgbL]; exact hgbdOcap,
    by rw [hsum1, htcL]; exact htcCap,
    by rw [hlen1]; exact hmo2Cap,
    by rw [hSp.nodeNext_eq]; wr_omega,
    by rw [hSp.teNext_eq]; wr_omega,
    by rw [hsum1]; wr_omega,
    by rw [hsum1]; wr_omega,
    by rw [hsum1]; exact h2sumW,
    by rw [hnum]; wr_omega,
    by rw [htot, hsum1]; wr_omega,
    fun lv hlv => by have h1 := hvDeg lv (hcapV ▸ hlv); have h2 := hdegW lv (hcapV ▸ hlv); rw [hlen1]; wr_omega,
    by rw [hSp.nSize_tC, hsum1]; wr_omega,
    by rw [hlen1, hsum1]; exact hCsumW,
    hlen1, hbr.2.2.2.2.2.2.1⟩

private lemma assn_list_take_drop (p : ℕ) (xs : List ℕ) (n : ℕ) (hn : n ≤ xs.length) :
    Assn.list p xs = Assn.list p (xs.take n) * Assn.list (p + n) (xs.drop n) := by
  have heq : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  conv_lhs => rw [heq]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

/-- The sums of the parts with at least two hyperedges are at most the sums over all listed
hyperedges. -/
private lemma csr_ge2_le {H : HGraph ℕ ℕ} {off edges : List ℕ} {n : ℕ}
    (hCSR : ValidCSROff off edges n) :
    csrCntGe2 off edges n ≤ n ∧ csrSumLenGe2 off edges n ≤ edges.length ∧
      csrSumIncGe2 H off edges n ≤ (edges.map fun e => (H.inc e).card).sum := by
  refine ⟨csrCntGe2_le_i _ _ _, ?_, ?_⟩
  · have := csrSumLenGe2_le_off hCSR n le_rfl
    rw [hCSR.2.2.1] at this
    exact this
  · have := csrSumIncGe2_le_take H hCSR n le_rfl
    rw [hCSR.2.2.1, List.take_length] at this
    exact this

/-- The room of Branch 1 (`|C_h| = 1`) of Lemma 8.4: the splits of Lemma 8.3 on `t`. -/
private lemma splitPart_room_rem1 {I : SplitPartIn} {S' : SBDState} {nodeOut' : List ℕ}
    (hCSR : ValidCSROff I.off I.edges I.numParts)
    (hPost : SplitFamilyPost ⟨I.G, I.L, I.S0, I.t, I.off, I.edges, I.numParts, I.nodeOut,
      I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut1⟩ S' nodeOut') :
    SplitPartRoom I S' := by
  obtain ⟨c1, c2, c3⟩ := csr_ge2_le (H := I.S0.hg.toHGraph) hCSR
  obtain ⟨e1, e2, e3, -, e5, e6, e7⟩ := hPost.caps_eq
  have p1 := hPost.nodeNext_eq; have p2 := hPost.teNext_eq; have p3 := hPost.adhNext_le
  have p4 := hPost.vNext_le; have p5 := hPost.eNext_eq; have p6 := hPost.iNext_le
  have p7 := hPost.numE_eq; have p8 := hPost.totInc_le
  dsimp only at p1 p2 p3 p4 p5 p6 p7 p8 e1 e2 e3 e5 e6 e7
  exact ⟨e1, e2, e3, e5, e6, e7, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega⟩

/-- The room of Branch 2 (`|C_h| ≥ 2`) of Lemma 8.4: the split of Lemma 8.2 by all listed
hyperedges, then the splits of Lemma 8.3 on the new node, whose listed hyperedges have the same
sizes. -/
private lemma splitPart_room_rem2 {I : SplitPartIn} {S1 S' : SBDState}
    {mapOut1' nodeOut' vOut1 bdOut1 gBdOut1 touched1 : List ℕ}
    (hSp : IsSplitState I.S0 S1 I.t I.edges mapOut1')
    (hcapV : S1.hg.capV = I.S0.hg.capV) (hcapE : S1.hg.capE = I.S0.hg.capE)
    (hcapI : S1.hg.capI = I.S0.hg.capI)
    (hadh : S1.adhNext ≤ I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hvN : S1.vNext ≤ I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (heN : S1.hg.edgeNext = I.S0.hg.edgeNext + I.edges.length + 2)
    (hiN : S1.hg.incNext ≤ I.S0.hg.incNext + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hnum : S1.hg.numEdges = I.S0.hg.numEdges + 2)
    (htot : S1.hg.totalInc = I.S0.hg.totalInc + 2 * I.S0.hg.toHGraph.lam I.edges.toFinset)
    (hlam : I.S0.hg.toHGraph.lam I.edges.toFinset ≤
      (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hCSR1 : ValidCSROff I.off (mapOut1'.take I.edges.length) I.numParts)
    (hlen1 : (mapOut1'.take I.edges.length).length = I.edges.length)
    (hsum1 : ((mapOut1'.take I.edges.length).map fun e => (S1.hg.toHGraph.inc e).card).sum =
      (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum)
    (hPost1 : SplitFamilyPost ⟨I.G, I.L, S1, I.S0.nodeNext, I.off, mapOut1'.take I.edges.length,
      I.numParts, I.nodeOut, vOut1, bdOut1, gBdOut1, touched1, I.mapOut2⟩ S' nodeOut') :
    SplitPartRoom I S' := by
  obtain ⟨c1, c2, c3⟩ := csr_ge2_le (H := S1.hg.toHGraph) hCSR1
  obtain ⟨e1, e2, e3, -, e5, e6, e7⟩ := hPost1.caps_eq
  have p1 := hPost1.nodeNext_eq; have p2 := hPost1.teNext_eq; have p3 := hPost1.adhNext_le
  have p4 := hPost1.vNext_le; have p5 := hPost1.eNext_eq; have p6 := hPost1.iNext_le
  have p7 := hPost1.numE_eq; have p8 := hPost1.totInc_le
  dsimp only at p1 p2 p3 p4 p5 p6 p7 p8 e1 e2 e3 e5 e6 e7
  have q1 := hSp.capN_eq; have q2 := hSp.capTE_eq; have q3 := hSp.capA_eq
  have q4 := hSp.nodeNext_eq; have q5 := hSp.teNext_eq
  rw [hsum1] at c3
  rw [hlen1] at c2
  exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, e5.trans hcapV, e6.trans hcapE, e7.trans hcapI,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxHeartbeats 800000 in
/-- **Korhonen, Lemma 8.4 (`lem:superbdsplittingalgoimplicit`)**:
`sbdSplitPartitionImplicit` splits internal node `t` along an implicit partition `𝒞 = 𝒞' ∪ {C_h}`
(`|𝒞| ≥ 3`) in deterministic time `3400 * edgeSetWork S0.hg edges + 4000 * numParts + 2350`
(`≤ O((adhsize(𝒯) + 1) · (∑_{C ∈ 𝒞'} |C| + 1))`). -/
theorem sbdSplitPartitionImplicit_meets {w : ℕ} {p : Program} {f splitP splitFamP : ℕ}
    (hp : p.procs[f]? = some (sbdSplitPartitionImplicit splitP splitFamP))
    (hsplit : Meets w p splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200))
    (hfam : Meets w p splitFamP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((sbdSplitPartitionImplicitSpec w).withCost fun I _ =>
      3400 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 2350) := by
  sep_enter I with hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hnp2 hge1 hE_lt_dt
    hnCap hteCap haCap hvCap heCap hiCap hnoCap hvOcap hbdOcap hgbdOcap htcCap hmo1Cap hmo2Cap
    hnpW hnW hteW haW hvW h2sumW hnumW htotW hdegW hszW hCsumW
    hAddrs hoffP hedgesP hnoP hvOP hbdOP hgbdOP htcP hmo1P hmo2P hohP ho2P hom2P
  sep_apply (splitPart_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
    I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut1 I.mapOut2 a0 a1 b0 b1 c0 c1)
  -- Read `nDegP`, `dt`, `tot := off[numParts]`, compute `rem := dt - tot`.
  have hD23 := hAddrs.descP; have hA_nD := hAddrs.nDegP; have hlen_nD := hVA0.1.len_nDeg
  have hdt_g : I.S0.nDeg[I.t]'(by wr_omega) = I.S0.nDeg.getD I.t 0 :=
    (List.getD_eq_getElem I.S0.nDeg 0 (by wr_omega)).symm
  have hoff_len := hCSR.1
  have htot_g : I.off[I.numParts]'(by wr_omega) = I.edges.length := by
    rw [← hCSR.2.2.1]; exact (List.getD_eq_getElem I.off 0 (by wr_omega)).symm
  sep_apply (sbdAssn_unfold I.L I.S0)
  sep_apply (sbdNodeAssn_unfold I.L I.S0)
  sep_apply (sbd_list_23_eq I.L)
  sep_step -- nDegP := mem[sbdDescP + 5]
  try subst hnDegP
  sep_apply (sbd_list_23_eq I.L).symm
  sep_step
  have hdt_eq : dt = I.S0.nDeg.getD I.t 0 := by rwa [← hdt_g]
  subst hdt_eq
  sep_apply (sbdNodeAssn_unfold I.L I.S0).symm
  sep_apply (sbdAssn_unfold I.L I.S0).symm
  sep_step
  have htot_eq : tot = I.edges.length := by rwa [← htot_g]
  subst htot_eq
  sep_step; try subst hrem
  clear hdt htot hD23 hA_nD hlen_nD hdt_g htot_g
  have hsub_eq := csr_sub_eq_len_sub_parts hCSR hge1 I.numParts le_rfl
  rw [hCSR.2.2.1] at hsub_eq
  sep_step -- if rem == 1
  · -- Case 1 (`|C_h| = 1`): call `splitFamP` directly on `t`, return `t`.
    have hdeg3 : 3 + (csrSumLenGe2 I.off I.edges I.numParts - csrCntGe2 I.off I.edges I.numParts) ≤
        I.S0.nDeg.getD I.t 0 := by wr_omega
    have hnCap1 : I.S0.nodeNext + I.numParts ≤ I.S0.capN := by wr_omega
    have hteCap1 : I.S0.teNext + I.numParts ≤ I.S0.capTE := by wr_omega
    have haCap1 : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.capA := by wr_omega
    have hvCap1 : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capV := by wr_omega
    have heCap1 : I.S0.hg.edgeNext + I.edges.length + 2 * I.numParts ≤ I.S0.hg.capE := by wr_omega
    have hiCap1 : I.S0.hg.incNext + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capI := by wr_omega
    have hnW1 : I.S0.nodeNext + I.numParts < 2 ^ w := by wr_omega
    have hteW1 : 2 * (I.S0.teNext + I.numParts) < 2 ^ w := by wr_omega
    have haW1 : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
    have hvW1 : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by wr_omega
    have hnumW1 : I.S0.hg.numEdges + 2 * I.numParts + 4 < 2 ^ w := by wr_omega
    have htotW1 : I.S0.hg.totalInc + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
    have hdegW1 : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + I.edges.length + 2 * I.numParts + 3 < 2 ^ w :=
      fun lv hlv => by have := hdegW lv hlv; wr_omega
    have hszW1 : I.S0.nSize.getD I.t 0 + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by wr_omega
    let I1 : SplitFamilyIn := ⟨I.G, I.L, I.S0, I.t, I.off, I.edges, I.numParts, I.nodeOut,
      I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut1⟩
    sep_apply (splitFam_buf_unfold I1 offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P ohP o2P om2P
      I.nodeOut I.vOut I.bdOut I.gBdOut I.touched I.mapOut1 a0 a1 b0 b1 c0 c1).symm
    sep_step from I1
    clear hnCap1 hteCap1 haCap1 hvCap1 heCap1 hiCap1 hnW1 hteW1 haW1 hvW1 hnumW1 htotW1 hdegW1 hszW1
    sep_apply (splitFam_buf_unfold I1 offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut' a0' a1' b0' b1' c0' c1')
    sep_apply (splitPart_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
      nodeOut' vOut' bdOut' gBdOut' touched' mapOut' I.mapOut2 a0' a1' b0' b1' c0' c1').symm
    have hrem1 : I.S0.nDeg.getD I.t 0 - I.edges.length = 1 := by assumption
    have hPost := splitPart_rem1_post hEnd hEsub hrem1 ‹SplitFamilyPost I1 S' nodeOut'›
      (splitPart_room_rem1 hCSR ‹SplitFamilyPost I1 S' nodeOut'›)
    sep_run
    · dsimp only [I1]; wr_omega
  · -- Case 2 (`|C_h| ≥ 2`): call `splitP` on `(t, edges)` then `splitFamP` on `(tC, mapOut1)`.
    have hE_ge2 : 2 ≤ I.edges.length := by
      have hle := csrCntGe2_le_sumLen I.off I.edges I.numParts; wr_omega
    have hE_compl : I.edges.length + 2 ≤ I.S0.nDeg.getD I.t 0 := by wr_omega
    have hnCap0 : I.S0.nodeNext + 1 ≤ I.S0.capN := by wr_omega
    have hteCap0 : I.S0.teNext + 1 ≤ I.S0.capTE := by wr_omega
    have haCap0 : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.capA := by wr_omega
    have hvCap0 : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capV := by wr_omega
    have heCap0 : I.S0.hg.edgeNext + I.edges.length + 2 ≤ I.S0.hg.capE := by wr_omega
    have hiCap0 : I.S0.hg.incNext + 3 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum ≤ I.S0.hg.capI := by wr_omega
    have hnW0 : I.S0.nodeNext + 1 < 2 ^ w := by wr_omega
    have hteW0 : 2 * (I.S0.teNext + 1) < 2 ^ w := by wr_omega
    have haW0 : I.S0.adhNext + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
    have hvW0 : I.S0.vNext + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by wr_omega
    have hnumW0 : I.S0.hg.numEdges + 4 < 2 ^ w := by wr_omega
    have htotW0 : I.S0.hg.totalInc + 2 * (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum < 2 ^ w := by wr_omega
    have hdegW0 : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + I.edges.length + 3 < 2 ^ w :=
      fun lv hlv => by have := hdegW lv hlv; wr_omega
    have hszW0 : I.S0.nSize.getD I.t 0 + (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by wr_omega
    sep_step from (I.G, I.L, I.S0, I.t, I.edges, I.vOut, I.bdOut, I.gBdOut, I.touched, I.mapOut1)
    clear hnCap0 hteCap0 haCap0 hvCap0 heCap0 hiCap0 hnW0 hteW0 haW0 hvW0 hnumW0 htotW0 hdegW0 hszW0
    try subst htC
    have hSp : IsSplitState I.S0 S' I.t I.edges mapOut' := by assumption
    have hVA1 : S'.ValidAdh I.G := by assumption
    have hAd1 : I.L.AddrsOk S' w := by assumption
    have hmo1_len' : I.edges.length ≤ mapOut'.length := by rw [‹mapOut'.length = I.mapOut1.length›]; exact hmo1Cap
    obtain ⟨hCSR1, he1_nd, he1_sub, hdeg3_1, htC_lt, htC_act, htC_int,
      hnCap1, hteCap1, haCap1, hvCap1, heCap1, hiCap1,
      hvO1, hbdO1, hgbdO1, htc1, hmo2_1,
      hnW1, hteW1, haW1, hvW1, h2sumW1, hnumW1, htotW1, hvDeg1, hsz1, hCsumW1,
      hlen1, hwork1⟩ :=
      splitPart_rem2_pre hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hnp2 hge1
        hnCap hteCap haCap hvCap heCap hiCap hvOcap hbdOcap hgbdOcap htcCap hmo1Cap hmo2Cap
        hnW hteW haW hvW h2sumW hnumW htotW hdegW hszW hCsumW
        hSp hVA1 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    sep_apply (assn_list_take_drop mo1P mapOut' I.edges.length hmo1_len')
    let I2 : SplitFamilyIn := ⟨I.G, I.L, S', I.S0.nodeNext, I.off, mapOut'.take I.edges.length, I.numParts, I.nodeOut,
      vOut', bdOut', gBdOut', touched', I.mapOut2⟩
    have hmo1P_e : mo1P + (mapOut'.take I.edges.length).length < 2 ^ w := by
      rw [hlen1]; exact lt_of_le_of_lt (Nat.add_le_add_left hmo1Cap mo1P) hmo1P
    have hvOP1 : vOutP + vOut'.length < 2 ^ w := by rw [‹vOut'.length = I.vOut.length›]; exact hvOP
    have hbdOP1 : bdOutP + bdOut'.length < 2 ^ w := by rw [‹bdOut'.length = I.bdOut.length›]; exact hbdOP
    have hgbdOP1 : gBdOutP + gBdOut'.length < 2 ^ w := by rw [‹gBdOut'.length = I.gBdOut.length›]; exact hgbdOP
    have htcP1 : tcP + touched'.length < 2 ^ w := by rw [‹touched'.length = I.touched.length›]; exact htcP
    sep_apply (splitFam_buf_unfold I2 offP mo1P nodeOutP vOutP bdOutP gBdOutP tcP mo2P ohP o2P om2P
      I.nodeOut vOut' bdOut' gBdOut' touched' I.mapOut2 a0' a1' b0' b1' c0' c1').symm
    have hCSR1' := hCSR1
    have hlen1' := hlen1
    sep_step from I2
    clear hCSR1 he1_nd he1_sub hdeg3_1 htC_lt htC_act htC_int
      hnCap1 hteCap1 haCap1 hvCap1 heCap1 hiCap1 hvO1 hbdO1 hgbdO1 htc1 hmo2_1
      hnW1 hteW1 haW1 hvW1 h2sumW1 hnumW1 htotW1 hvDeg1 hsz1 hCsumW1
    sep_apply (splitFam_buf_unfold I2 offP mo1P nodeOutP vOutP bdOutP gBdOutP tcP mo2P ohP o2P om2P
      nodeOut' vOut'_1 bdOut'_1 gBdOut'_1 touched'_1 mapOut'_1 a0'_1 a1'_1 b0'_1 b1'_1 c0'_1 c1'_1)
    sep_apply (assn_list_take_drop mo1P mapOut' I.edges.length hmo1_len').symm
    sep_apply (splitPart_buf_unfold I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP mo1P mo2P ohP o2P om2P
      nodeOut' vOut'_1 bdOut'_1 gBdOut'_1 touched'_1 mapOut' mapOut'_1 a0'_1 a1'_1 b0'_1 b1'_1 c0'_1 c1'_1).symm
    have hbr2 := splitPart_rem2_bridge hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hSp hVA1
      hmo1_len'
    have hlam2 : I.S0.hg.toHGraph.lam I.edges.toFinset ≤
        (I.edges.map fun e => (I.S0.hg.toHGraph.inc e).card).sum := by
      have ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨I.t, ht0_lt, ht0_act⟩ := by
        by_contra hlt
        have h1 := (hVA0.1.leaf_flag ⟨I.t, ht0_lt, ht0_act⟩).1.mpr (by wr_omega)
        dsimp only at h1; wr_omega
      refine lam_le_sumC _ fun e he => ?_
      have heT := hEsub e he
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
      obtain ⟨h, hh, rfl⟩ := heT
      exact (hVA0.1.arena_edge_of_half ⟨I.t, ht0_lt, ht0_act⟩ ht0_deg h hh).1
    have hroom2 := splitPart_room_rem2 hSp ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hlam2 hCSR1' hlen1'
      hbr2.2.2.2.2.2.1 ‹SplitFamilyPost I2 S'_1 nodeOut'›
    have hPost := splitPart_rem2_post hVA0 ht0_lt ht0_act ht0_int hCSR hEnd hEsub hSp hVA1 hmo1_len'
      ‹SplitFamilyPost I2 S'_1 nodeOut'› hroom2
    have hvO_len' : vOut'_1.length = I.vOut.length := ‹vOut'_1.length = I2.vOut.length›.trans ‹vOut'.length = I.vOut.length›
    have hbdO_len' : bdOut'_1.length = I.bdOut.length := ‹bdOut'_1.length = I2.bdOut.length›.trans ‹bdOut'.length = I.bdOut.length›
    have hgbdO_len' : gBdOut'_1.length = I.gBdOut.length := ‹gBdOut'_1.length = I2.gBdOut.length›.trans ‹gBdOut'.length = I.gBdOut.length›
    have htc_len' : touched'_1.length = I.touched.length := ‹touched'_1.length = I2.touched.length›.trans ‹touched'.length = I.touched.length›
    sep_run
    · dsimp only [I2]; rw [hwork1]; wr_omega

end MinorDecomp

