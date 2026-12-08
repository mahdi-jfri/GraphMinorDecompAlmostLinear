module

public import MinorDecomp.Lean.SBDReplaceHelpers
public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Copying one internal tree edge of `𝒯_t` (Korhonen, Lemma 8.5)

Part of the program of Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`), which replaces an
internal node `t` of a stored superbranch decomposition by a decomposition `𝒯_t` of `torso(t)`:

* prefix counters of the internal tree edges and leaves of the store `St` of `𝒯_t`
  (`countIntEdges`, `sumIntEdgeAdh`, `countLeaves`, `sumLeafInc`);
* `sbdCopyOneIntEdge`: copy one internal tree edge of `St` into `S`, with its adhesion mapped
  through `S.vGlob`, its two half-edges linked at the copied end nodes, and its two torso
  hyperedges copied with vertices shifted by `vOff`, in time `O(|adh(te)| + 1)`. This file
  defines the program and its specification, and proves its first phase
  `sbdCopyOneIntEdgeMeta` (the tree edge, half-edges and adhesion). The second phase and the
  whole program are proved in `SBDReplaceOneEdgeHG.lean`.

`SBDReplaceSteps.lean` runs this over all internal tree edges.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure prefix counters for internal edges and leaves of `St` -/

/-- Whether tree edge `te` in `St` is an active internal tree edge (both endpoints internal). -/
def isIntTE (St : SBDState) (te : ℕ) : Prop :=
  1 ≤ te ∧ te < St.teNext ∧ St.teActive.getD te 0 = 1 ∧
  St.nIsLeaf.getD (St.hNode.getD (2 * te) 0) 0 = 0 ∧
  St.nIsLeaf.getD (St.hNode.getD (2 * te + 1) 0) 0 = 0

instance (St : SBDState) (te : ℕ) : Decidable (isIntTE St te) := by
  unfold isIntTE; infer_instance

/-- Number of active internal tree edges `< k` in `St`. -/
def countIntEdges (St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countIntEdges St k + if isIntTE St k then 1 else 0

/-- Sum of adhesion lengths `|adh(te)|` over active internal tree edges `< k` in `St`. -/
def sumIntEdgeAdh (St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumIntEdgeAdh St k + if isIntTE St k then St.teAdhLen.getD k 0 else 0

/-- Number of active leaves `< k` in `St`. -/
def countLeaves (St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countLeaves St k + if St.nActive.getD k 0 = 1 ∧ St.nIsLeaf.getD k 0 = 1 then 1 else 0

/-- Total edge-incidence work over active leaves `< k` of `St` (sum of `|inc_S(e_u)| + |inc_St(he_v)|`). -/
def sumLeafInc (S St : SBDState) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumLeafInc S St k +
      if St.nActive.getD k 0 = 1 ∧ St.nIsLeaf.getD k 0 = 1 then
        let eU := St.nLeafEdge.getD k 0
        let hV := St.hOpp.getD (St.nEdgeHead.getD k 0) 0
        (S.hg.toHGraph.inc eU).card + (St.hg.toHGraph.inc (St.hTorsoE.getD hV 0)).card
      else 0

lemma countIntEdges_le (St : SBDState) : ∀ k, countIntEdges St k ≤ k
  | 0 => le_rfl
  | k + 1 => by simp only [countIntEdges]; split_ifs <;> have := countIntEdges_le St k <;> wr_omega

lemma countIntEdges_mono (St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    countIntEdges St a ≤ countIntEdges St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [countIntEdges]; split_ifs <;> wr_omega

lemma countIntEdges_lt (St : SBDState) {a b : ℕ} (hab : a < b) (ha : isIntTE St a) :
    countIntEdges St a < countIntEdges St b := by
  have h1 : countIntEdges St (a + 1) = countIntEdges St a + 1 := by
    rw [countIntEdges, ite_eq_left ha]
  have h2 := countIntEdges_mono St (show a + 1 ≤ b by wr_omega)
  wr_omega

lemma sumIntEdgeAdh_mono (St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    sumIntEdgeAdh St a ≤ sumIntEdgeAdh St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [sumIntEdgeAdh]; split_ifs <;> wr_omega

lemma countLeaves_le (St : SBDState) : ∀ k, countLeaves St k ≤ k
  | 0 => le_rfl
  | k + 1 => by simp only [countLeaves]; split_ifs <;> have := countLeaves_le St k <;> wr_omega

lemma countLeaves_mono (St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    countLeaves St a ≤ countLeaves St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [countLeaves]; split_ifs <;> wr_omega

lemma sumLeafInc_mono (S St : SBDState) {a b : ℕ} (hab : a ≤ b) :
    sumLeafInc S St a ≤ sumLeafInc S St b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => simp only [sumLeafInc]; split_ifs <;> wr_omega

/-! ## Helper 5a: `sbdCopyOneIntEdge` (`O(|adh(te)| + 1)`) -/

/-- Phase 1 of `sbdCopyOneIntEdge`: allocate `teNew`, set `teActive/hOpp/hEdge`, copy adhesion via
`copyAdhP`, and link `2*teNew, 2*teNew+1` onto `uNew, vNew`. Returns `teNew`. -/
wram_def sbdCopyOneIntEdgeMeta (copyAdhP linkHalfP : ℕ)
    (sbdDescP, stDescP, te, uNew, vNew) {
  hdrP := mem[sbdDescP]
  nHeadP := mem[sbdDescP + 8]
  teActP := mem[sbdDescP + 9]
  teAhP := mem[sbdDescP + 10]
  teAlP := mem[sbdDescP + 11]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  aVertDP := mem[sbdDescP + 18]
  aNextDP := mem[sbdDescP + 19]
  vGlobDP := mem[sbdDescP + 20]
  stTeAhP := mem[stDescP + 10]
  stAVertP := mem[stDescP + 18]
  stANextP := mem[stDescP + 19]
  teNew := mem[hdrP + 1]
  adhNext := mem[hdrP + 2]
  mem[hdrP + 1] := teNew + 1
  mem[teActP + teNew] := 1
  h0 := teNew + teNew
  h1 := h0 + 1
  mem[hOppP + h0] := h1
  mem[hOppP + h1] := h0
  mem[hEdgeP + h0] := teNew
  mem[hEdgeP + h1] := teNew
  headSrc := mem[stTeAhP + te]
  adhNext1 := copyAdhP(teAhP, teAlP, aVertDP, aNextDP, vGlobDP, stAVertP, stANextP, adhNext, teNew, headSrc)
  mem[hdrP + 2] := adhNext1
  x := linkHalfP(nHeadP, hNodeP, hPrevP, hNextP, uNew, h0)
  x := linkHalfP(nHeadP, hNodeP, hPrevP, hNextP, vNew, h1)
  return teNew
}

/-- Phase 2 of `sbdCopyOneIntEdge`: copy both torso hyperedges of internal tree edge `te` shifted
by `+ vOff` into `S.hg` and link `hTorsoE` and `eToH` for `2*teNew, 2*teNew+1`. -/
wram_def sbdCopyOneIntEdgeHG (copyEdgeP : ℕ)
    (sbdDescP, stDescP, te, teNew, vOff) {
  hgDstP := mem[sbdDescP + 1]
  hTorsoP := mem[sbdDescP + 17]
  eToHP := mem[sbdDescP + 21]
  stHgP := mem[stDescP + 1]
  stHTorsoP := mem[stDescP + 17]
  stEIncHP := mem[stHgP + 6]
  stIncVP := mem[stHgP + 8]
  stEiNextP := mem[stHgP + 12]
  h0 := teNew + teNew
  h1 := h0 + 1
  he0Src := mem[stHTorsoP + te + te]
  he0Dst := copyEdgeP(hgDstP, stEIncHP, stIncVP, stEiNextP, he0Src, vOff)
  mem[hTorsoP + h0] := he0Dst
  mem[eToHP + he0Dst] := h0
  he1Src := mem[stHTorsoP + te + te + 1]
  he1Dst := copyEdgeP(hgDstP, stEIncHP, stIncVP, stEiNextP, he1Src, vOff)
  mem[hTorsoP + h1] := he1Dst
  mem[eToHP + he1Dst] := h1
  return 0
}

/-- Copy one active internal tree edge `te` of `St` into fresh tree edge `teNew` of `S` between
`uNew` and `vNew`, copying its adhesion mapped via `S.vGlob`, linking `2*teNew, 2*teNew+1`, and
copying both torso hyperedges shifted by `+ vOff`. Updates `hdr[1] := teNew + 1` and `hdr[2] := adhNext'`. -/
wram_def sbdCopyOneIntEdge (metaP hgP : ℕ)
    (sbdDescP, stDescP, te, uNew, vNew, vOff) {
  teNew := metaP(sbdDescP, stDescP, te, uNew, vNew)
  x := hgP(sbdDescP, stDescP, te, teNew, vOff)
  return teNew
}

/-- Input bundle for `sbdCopyOneIntEdgeSpec`. -/
structure CopyOneIntEdgeIn where
  L : SBDLayout
  Lt : SBDLayout
  S : SBDState
  St : SBDState
  G_t : HGraph ℕ ℕ
  te : ℕ
  uNew : ℕ
  vNew : ℕ
  vOff : ℕ
  slotsU : List ℕ
  slotsV : List ℕ

/-- Post-state relation for `sbdCopyOneIntEdge`: captures exact updated arrays of `S'`. -/
structure CopyOneIntEdgePost (I : CopyOneIntEdgeIn) (S' : SBDState) : Prop where
  structV : S'.StructValid
  caps : S'.capN = I.S.capN ∧ S'.capTE = I.S.capTE ∧ S'.capA = I.S.capA ∧
    S'.capVG = I.S.capVG ∧ S'.hg.capV = I.S.hg.capV ∧ S'.hg.capE = I.S.hg.capE ∧
    S'.hg.capI = I.S.hg.capI
  hdr : S'.nodeNext = I.S.nodeNext ∧ S'.teNext = I.S.teNext + 1 ∧
    S'.adhNext = I.S.adhNext + I.St.teAdhLen.getD I.te 0 ∧
    S'.vNext = I.S.vNext ∧ S'.root = I.S.root
  nodes_pres : S'.nActive = I.S.nActive ∧ S'.nIsLeaf = I.S.nIsLeaf ∧
    S'.nLeafEdge = I.S.nLeafEdge ∧ S'.nDeg = I.S.nDeg ∧ S'.nSize = I.S.nSize ∧
    S'.nParEdge = I.S.nParEdge ∧ S'.vGlob = I.S.vGlob ∧ S'.gMark = I.S.gMark
  te_new : S'.teActive = I.S.teActive.set I.S.teNext 1 ∧
    S'.hOpp = (I.S.hOpp.set (2 * I.S.teNext) (2 * I.S.teNext + 1)).set (2 * I.S.teNext + 1) (2 * I.S.teNext) ∧
    S'.hEdge = (I.S.hEdge.set (2 * I.S.teNext) I.S.teNext).set (2 * I.S.teNext + 1) I.S.teNext ∧
    S'.hNode = (I.S.hNode.set (2 * I.S.teNext) I.uNew).set (2 * I.S.teNext + 1) I.vNew
  adh_new : S'.teAdhLen = I.S.teAdhLen.set I.S.teNext (I.St.teAdhLen.getD I.te 0) ∧
    (∀ te' ≠ I.S.teNext, S'.teAdhHead.getD te' 0 = I.S.teAdhHead.getD te' 0) ∧
    (∀ s < I.S.adhNext, S'.aVert.getD s 0 = I.S.aVert.getD s 0 ∧ S'.aNext.getD s 0 = I.S.aNext.getD s 0) ∧
    ∃ dstSlots : List ℕ,
      ValidSLL (S'.teAdhHead.getD I.S.teNext 0) S'.aNext S'.adhNext dstSlots ∧
      dstSlots.length = I.St.teAdhLen.getD I.te 0 ∧
      dstSlots.map (fun s => S'.aVert.getD s 0) =
        ((I.St.teAdhSlots I.te).map fun s => I.S.vGlob.getD (I.St.aVert.getD s 0) 0).reverse
  dll_u : ValidDLL (S'.nEdgeHead.getD I.uNew 0) S'.hPrev S'.hNext (2 * S'.teNext) ((2 * I.S.teNext) :: I.slotsU)
  dll_v : ValidDLL (S'.nEdgeHead.getD I.vNew 0) S'.hPrev S'.hNext (2 * S'.teNext) ((2 * I.S.teNext + 1) :: I.slotsV)
  dll_other : ∀ y, y ≠ I.uNew → y ≠ I.vNew → S'.nEdgeHead.getD y 0 = I.S.nEdgeHead.getD y 0
  dll_slots_other : ∀ h, h ≠ 2 * I.S.teNext → h ≠ 2 * I.S.teNext + 1 →
    h ∉ I.slotsU → h ∉ I.slotsV →
    S'.hPrev.getD h 0 = I.S.hPrev.getD h 0 ∧ S'.hNext.getD h 0 = I.S.hNext.getD h 0
  hg_res :
    let he0 := I.St.hTorsoE.getD (2 * I.te) 0
    let he1 := I.St.hTorsoE.getD (2 * I.te + 1) 0
    let k := I.St.teAdhLen.getD I.te 0
    S'.hg.edgeNext = I.S.hg.edgeNext + 2 ∧
    S'.hg.incNext = I.S.hg.incNext + 2 * k ∧
    S'.hg.numEdges = I.S.hg.numEdges + 2 ∧
    S'.hg.totalInc = I.S.hg.totalInc + 2 * k ∧
    (∀ lv < I.S.hg.capV, S'.hg.vDeg.getD lv 0 ≤ I.S.hg.vDeg.getD lv 0 + 2) ∧
    S'.hg.toHGraph.edges = insert (I.S.hg.edgeNext + 1) (insert I.S.hg.edgeNext I.S.hg.toHGraph.edges) ∧
    S'.hg.toHGraph.inc I.S.hg.edgeNext = (I.St.hg.toHGraph.inc he0).image (· + I.vOff) ∧
    S'.hg.toHGraph.inc (I.S.hg.edgeNext + 1) = (I.St.hg.toHGraph.inc he1).image (· + I.vOff) ∧
    (∀ e', e' ≠ I.S.hg.edgeNext → e' ≠ I.S.hg.edgeNext + 1 → S'.hg.toHGraph.inc e' = I.S.hg.toHGraph.inc e') ∧
    S'.hTorsoE = (I.S.hTorsoE.set (2 * I.S.teNext) I.S.hg.edgeNext).set (2 * I.S.teNext + 1) (I.S.hg.edgeNext + 1) ∧
    S'.eToH = (I.S.eToH.set I.S.hg.edgeNext (2 * I.S.teNext)).set (I.S.hg.edgeNext + 1) (2 * I.S.teNext + 1)

def sbdCopyOneIntEdgeSpec (w : ℕ) : Spec CopyOneIntEdgeIn where
  pre := fun I args =>
    let k := I.St.teAdhLen.getD I.te 0
    let he0 := I.St.hTorsoE.getD (2 * I.te) 0
    let he1 := I.St.hTorsoE.getD (2 * I.te + 1) 0
    ⌜args = [I.L.descP, I.Lt.descP, I.te, I.uNew, I.vNew, I.vOff] ∧
      I.S.StructValid ∧ I.St.Valid I.G_t ∧ isIntTE I.St I.te ∧
      I.uNew < I.S.capN ∧ I.vNew < I.S.capN ∧ I.uNew ≠ I.vNew ∧
      ValidDLL (I.S.nEdgeHead.getD I.uNew 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) I.slotsU ∧
      ValidDLL (I.S.nEdgeHead.getD I.vNew 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) I.slotsV ∧
      (∀ x ∈ I.slotsU, x ∉ I.slotsV) ∧
      (∀ s ∈ I.St.teAdhSlots I.te, I.St.aVert.getD s 0 < I.S.hg.capV) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc he0, I.vOff + lv < I.S.hg.capV) ∧
      (∀ lv ∈ I.St.hg.toHGraph.inc he1, I.vOff + lv < I.S.hg.capV) ∧
      I.S.teNext < I.S.capTE ∧ I.S.adhNext + k ≤ I.S.capA ∧
      I.S.hg.edgeNext + 2 ≤ I.S.hg.capE ∧ I.S.hg.incNext + 2 * k ≤ I.S.hg.capI ∧
      I.S.hg.numEdges + 2 < 2 ^ w ∧ I.S.hg.totalInc + 2 * k < 2 ^ w ∧
      (∀ lv < I.S.hg.capV, I.S.hg.vDeg.getD lv 0 + 2 < 2 ^ w) ∧
      2 * (I.S.teNext + 1) < 2 ^ w ∧ k + 1 < 2 ^ w ∧
      I.L.AddrsOk I.S w ∧ I.Lt.AddrsOk I.St w⌝ *
    sbdAssn I.L I.S * sbdAssn I.Lt I.St
  post := fun I args r =>
    ⨆ (S' : SBDState),
      ⌜args = [I.L.descP, I.Lt.descP, I.te, I.uNew, I.vNew, I.vOff] ∧
        r = I.S.teNext ∧ CopyOneIntEdgePost I S' ∧ I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * sbdAssn I.Lt I.St

lemma isIntTE_active {St : SBDState} {G_t : HGraph ℕ ℕ} (hVt : St.Valid G_t)
    {te : ℕ} (hint : isIntTE St te) :
    St.isActiveTE te ∧
    St.hTorsoE.getD (2 * te) 0 ∈ St.hg.toHGraph.edges ∧
    St.hTorsoE.getD (2 * te + 1) 0 ∈ St.hg.toHGraph.edges ∧
    (St.hg.toHGraph.inc (St.hTorsoE.getD (2 * te) 0)).card = St.teAdhLen.getD te 0 ∧
    (St.hg.toHGraph.inc (St.hTorsoE.getD (2 * te + 1) 0)).card = St.teAdhLen.getD te 0 := by
  have hte : St.isActiveTE te := ⟨hint.1, hint.2.1, hint.2.2.1⟩
  have hv := hVt.te_valid te hte
  wr_set u := St.hNode.getD (2 * te) 0
  wr_set v := St.hNode.getD (2 * te + 1) 0
  have hu_lt : u < St.capN := lt_of_lt_of_le hv.1 hVt.nodeNext_le
  have hv_lt : v < St.capN := lt_of_lt_of_le hv.2.2.1 hVt.nodeNext_le
  have hu_deg : 2 ≤ St.activeTree.degree ⟨u, hu_lt, hv.2.1⟩ := by
    by_contra hlt
    have h1 := (hVt.leaf_flag ⟨u, hu_lt, hv.2.1⟩).1.mpr (by wr_omega)
    dsimp only [u] at h1; have := hint.2.2.2.1; wr_omega
  have hv_deg : 2 ≤ St.activeTree.degree ⟨v, hv_lt, hv.2.2.2.1⟩ := by
    by_contra hlt
    have h1 := (hVt.leaf_flag ⟨v, hv_lt, hv.2.2.2.1⟩).1.mpr (by wr_omega)
    dsimp only [v] at h1; have := hint.2.2.2.2; wr_omega
  have h2_mem : 2 * te ∈ St.nodeHalfEdges u :=
    ((hVt.node_dll u hu_lt hv.2.1).2.2.1 (2 * te)).mpr ⟨⟨by rw [hv.2.2.2.2.2.2.2.1]; exact hte,
      Or.inl (by rw [hv.2.2.2.2.2.2.2.1])⟩, rfl⟩
  have h21_mem : 2 * te + 1 ∈ St.nodeHalfEdges v :=
    ((hVt.node_dll v hv_lt hv.2.2.2.1).2.2.1 (2 * te + 1)).mpr ⟨⟨by rw [hv.2.2.2.2.2.2.2.2]; exact hte,
      Or.inr (by rw [hv.2.2.2.2.2.2.2.2])⟩, rfl⟩
  have ha0 := hVt.arena_edge_of_half ⟨u, hu_lt, hv.2.1⟩ hu_deg (2 * te) h2_mem
  have ha1 := hVt.arena_edge_of_half ⟨v, hv_lt, hv.2.2.2.1⟩ hv_deg (2 * te + 1) h21_mem
  have hc0 := SBDState.arena_inc_card_eq_adhLen hVt hu_deg h2_mem
  have hc1 := SBDState.arena_inc_card_eq_adhLen hVt hv_deg h21_mem
  rw [hv.2.2.2.2.2.2.2.1] at hc0
  rw [hv.2.2.2.2.2.2.2.2] at hc1
  exact ⟨hte, ha0.1, ha1.1, hc0, hc1⟩

private lemma sbd_list_5_eq (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma validDLL_weaken_bound {head : ℕ} {hPrev hNext : List ℕ} {cap1 cap2 : ℕ}
    {slots : List ℕ} (h : ValidDLL head hPrev hNext cap1 slots) (hle : cap1 ≤ cap2) :
    ValidDLL head hPrev hNext cap2 slots :=
  ⟨⟨h.nodup, fun s hs => ⟨(h.bounds s hs).1, lt_of_lt_of_le (h.bounds s hs).2 hle⟩,
    h.head_eq, h.step, h.last_zero⟩, h.first_prv, h.step_prv⟩

private lemma validDLL_of_eq {head : ℕ} {p1 n1 p2 n2 : List ℕ} {cap : ℕ} {slots : List ℕ}
    (h : ValidDLL head p1 n1 cap slots)
    (heq : ∀ s ∈ slots, p2.getD s 0 = p1.getD s 0 ∧ n2.getD s 0 = n1.getD s 0) :
    ValidDLL head p2 n2 cap slots :=
  ⟨⟨h.nodup, h.bounds, h.head_eq,
    fun j hj => by rw [(heq _ (List.getElem_mem (by wr_omega))).2]; exact h.step j hj,
    fun hne => by rw [(heq _ (List.getLast_mem hne)).2]; exact h.last_zero hne⟩,
   fun hne => by rw [(heq _ (List.head_mem hne)).1]; exact h.first_prv hne,
   fun j hj => by rw [(heq _ (List.getElem_mem hj)).1]; exact h.step_prv j hj⟩

/-- Post-state summary for `sbdCopyOneIntEdgeMeta`. -/
structure CopyOneIntEdgeMetaPost (I : CopyOneIntEdgeIn) (S1 : SBDState) : Prop where
  structV : S1.StructValid
  caps : S1.capN = I.S.capN ∧ S1.capTE = I.S.capTE ∧ S1.capA = I.S.capA ∧
    S1.capVG = I.S.capVG ∧ S1.hg = I.S.hg
  hdr : S1.nodeNext = I.S.nodeNext ∧ S1.teNext = I.S.teNext + 1 ∧
    S1.adhNext = I.S.adhNext + I.St.teAdhLen.getD I.te 0 ∧
    S1.vNext = I.S.vNext ∧ S1.root = I.S.root
  pres : S1.nActive = I.S.nActive ∧ S1.nIsLeaf = I.S.nIsLeaf ∧
    S1.nLeafEdge = I.S.nLeafEdge ∧ S1.nDeg = I.S.nDeg ∧ S1.nSize = I.S.nSize ∧
    S1.nParEdge = I.S.nParEdge ∧ S1.hTorsoE = I.S.hTorsoE ∧ S1.vGlob = I.S.vGlob ∧
    S1.eToH = I.S.eToH ∧ S1.gMark = I.S.gMark
  te_new : S1.teActive = I.S.teActive.set I.S.teNext 1 ∧
    S1.hOpp = (I.S.hOpp.set (2 * I.S.teNext) (2 * I.S.teNext + 1)).set (2 * I.S.teNext + 1) (2 * I.S.teNext) ∧
    S1.hEdge = (I.S.hEdge.set (2 * I.S.teNext) I.S.teNext).set (2 * I.S.teNext + 1) I.S.teNext ∧
    S1.hNode = (I.S.hNode.set (2 * I.S.teNext) I.uNew).set (2 * I.S.teNext + 1) I.vNew
  adh_new : S1.teAdhLen = I.S.teAdhLen.set I.S.teNext (I.St.teAdhLen.getD I.te 0) ∧
    (∀ te' ≠ I.S.teNext, S1.teAdhHead.getD te' 0 = I.S.teAdhHead.getD te' 0) ∧
    (∀ s < I.S.adhNext, S1.aVert.getD s 0 = I.S.aVert.getD s 0 ∧ S1.aNext.getD s 0 = I.S.aNext.getD s 0) ∧
    ∃ dstSlots : List ℕ,
      ValidSLL (S1.teAdhHead.getD I.S.teNext 0) S1.aNext S1.adhNext dstSlots ∧
      dstSlots.length = I.St.teAdhLen.getD I.te 0 ∧
      dstSlots.map (fun s => S1.aVert.getD s 0) =
        ((I.St.teAdhSlots I.te).map fun s => I.S.vGlob.getD (I.St.aVert.getD s 0) 0).reverse
  dll_u : ValidDLL (S1.nEdgeHead.getD I.uNew 0) S1.hPrev S1.hNext (2 * S1.teNext) ((2 * I.S.teNext) :: I.slotsU)
  dll_v : ValidDLL (S1.nEdgeHead.getD I.vNew 0) S1.hPrev S1.hNext (2 * S1.teNext) ((2 * I.S.teNext + 1) :: I.slotsV)
  dll_other : ∀ y, y ≠ I.uNew → y ≠ I.vNew → S1.nEdgeHead.getD y 0 = I.S.nEdgeHead.getD y 0
  dll_slots_other : ∀ h, h ≠ 2 * I.S.teNext → h ≠ 2 * I.S.teNext + 1 →
    h ∉ I.slotsU → h ∉ I.slotsV →
    S1.hPrev.getD h 0 = I.S.hPrev.getD h 0 ∧ S1.hNext.getD h 0 = I.S.hNext.getD h 0

def sbdCopyOneIntEdgeMetaSpec (w : ℕ) : Spec CopyOneIntEdgeIn where
  pre := fun I args =>
    let k := I.St.teAdhLen.getD I.te 0
    ⌜args = [I.L.descP, I.Lt.descP, I.te, I.uNew, I.vNew] ∧
      I.S.StructValid ∧ I.St.Valid I.G_t ∧ isIntTE I.St I.te ∧
      I.uNew < I.S.capN ∧ I.vNew < I.S.capN ∧ I.uNew ≠ I.vNew ∧
      ValidDLL (I.S.nEdgeHead.getD I.uNew 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) I.slotsU ∧
      ValidDLL (I.S.nEdgeHead.getD I.vNew 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) I.slotsV ∧
      (∀ x ∈ I.slotsU, x ∉ I.slotsV) ∧
      (∀ s ∈ I.St.teAdhSlots I.te, I.St.aVert.getD s 0 < I.S.hg.capV) ∧
      I.S.teNext < I.S.capTE ∧ I.S.adhNext + k ≤ I.S.capA ∧
      2 * (I.S.teNext + 1) < 2 ^ w ∧ k + 1 < 2 ^ w ∧
      I.L.AddrsOk I.S w ∧ I.Lt.AddrsOk I.St w⌝ *
    sbdAssn I.L I.S * sbdAssn I.Lt I.St
  post := fun I args r =>
    ⨆ (S1 : SBDState),
      ⌜args = [I.L.descP, I.Lt.descP, I.te, I.uNew, I.vNew] ∧
        r = I.S.teNext ∧ CopyOneIntEdgeMetaPost I S1 ∧ I.L.AddrsOk S1 w⌝ *
      sbdAssn I.L S1 * sbdAssn I.Lt I.St

set_option maxHeartbeats 600000 in
theorem sbdCopyOneIntEdgeMeta_meets {w : ℕ} {p : Program} {f copyAdhP linkHalfP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyOneIntEdgeMeta copyAdhP linkHalfP))
    (hAdh : Meets w p copyAdhP ((sbdCopyAdhMappedSpec w).withCost fun x _ => 70 * x.2.2.2.2.2.2.2.2.2.length + 55))
    (hLink : Meets w p linkHalfP ((sbdLinkHalfSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((sbdCopyOneIntEdgeMetaSpec w).withCost fun I _ =>
      80 * I.St.teAdhLen.getD I.te 0 + 420) := by
  sep_enter I with hS hVt hint huLt hvLt huvNe hdllU hdllV hdisjUV hadhV
    hteCap hadhCap h2teW hkW hAdS hAdSt
  obtain ⟨hte_act, _, _, _, _⟩ := isIntTE_active hVt hint
  have ⟨hsllSt, hlenSt, _, _⟩ := hVt.adh_sll I.te hte_act
  have hsllSt' : ValidSLL ((I.St.teAdhSlots I.te).headD 0) I.St.aNext I.St.aNext.length (I.St.teAdhSlots I.te) := by
    have h1 := hsllSt.head_eq ▸ hsllSt
    refine ⟨h1.nodup, fun s hs => ⟨(h1.bounds s hs).1,
      lt_of_lt_of_le (lt_of_lt_of_le (h1.bounds s hs).2 hVt.adhNext_le) (by rw [hVt.len_aNext])⟩,
      h1.head_eq, h1.step, h1.last_zero⟩
  have hS_lens : I.S.nEdgeHead.length = I.S.capN ∧ I.S.teActive.length = I.S.capTE ∧
      I.S.teAdhHead.length = I.S.capTE ∧ I.S.teAdhLen.length = I.S.capTE ∧
      I.S.hNode.length = 2 * I.S.capTE ∧ I.S.hOpp.length = 2 * I.S.capTE ∧
      I.S.hEdge.length = 2 * I.S.capTE ∧ I.S.hPrev.length = 2 * I.S.capTE ∧
      I.S.hNext.length = 2 * I.S.capTE ∧ I.S.aVert.length = I.S.capA ∧
      I.S.aNext.length = I.S.capA ∧ I.S.vGlob.length = I.S.hg.capV :=
    ⟨hS.len_nEdgeHead, hS.len_teActive, hS.len_teAdhHead, hS.len_teAdhLen,
     hS.len_hNode, hS.len_hOpp, hS.len_hEdge, hS.len_hPrev, hS.len_hNext,
     hS.len_aVert, hS.len_aNext, hS.len_vGlob⟩
  have hSt_lens : I.St.teAdhHead.length = I.St.capTE ∧ I.St.aVert.length = I.St.capA ∧
      I.St.aNext.length = I.St.capA :=
    ⟨hVt.len_teAdhHead, hVt.len_aVert, hVt.len_aNext⟩
  have hD23_S := hAdS.descP; have hH5_S := hAdS.hdrP; have hD23_St := hAdSt.descP
  have hte_lt_St : I.te < I.St.capTE := lt_of_lt_of_le hte_act.2.1 hVt.teNext_le
  have hteAh_g : I.St.teAdhHead[I.te]'(by wr_omega) = (I.St.teAdhSlots I.te).headD 0 := by
    rw [← hsllSt.head_eq]; exact (List.getD_eq_getElem I.St.teAdhHead 0 (by wr_omega)).symm
  sep_apply (sbdAssn_unfold I.L I.S)
  sep_apply (sbd_list_23_eq I.L)
  sep_step; try subst hhdrP
  sep_step; try subst hnHeadP
  sep_step; try subst hteActP
  sep_step; try subst hteAhP
  sep_step; try subst hteAlP
  sep_step; try subst hhNodeP
  sep_step; try subst hhOppP
  sep_step; try subst hhEdgeP
  sep_step; try subst hhPrevP
  sep_step; try subst hhNextP
  sep_step; try subst haVertDP
  sep_step; try subst haNextDP
  sep_step; try subst hvGlobDP
  sep_apply (sbd_list_23_eq I.L).symm
  sep_apply (sbdAssn_unfold I.Lt I.St)
  sep_apply (sbd_list_23_eq I.Lt)
  sep_step; try subst hstTeAhP
  sep_step; try subst hstAVertP
  sep_step; try subst hstANextP
  sep_apply (sbd_list_23_eq I.Lt).symm
  have hA_teAct : I.L.teActiveP + I.S.teActive.length < 2 ^ w := by rw [hS.len_teActive]; exact hAdS.teActiveP
  have hA_hOpp : I.L.hOppP + I.S.hOpp.length < 2 ^ w := by rw [hS.len_hOpp]; exact hAdS.hOppP
  have hA_hEdge : I.L.hEdgeP + I.S.hEdge.length < 2 ^ w := by rw [hS.len_hEdge]; exact hAdS.hEdgeP
  have hA_stAh : I.Lt.teAdhHeadP + I.St.teAdhHead.length < 2 ^ w := by rw [hVt.len_teAdhHead]; exact hAdSt.teAdhHeadP
  have hteNew_pos : 1 ≤ I.S.teNext := hS.teNext_pos
  sep_apply (sbd_list_5_eq I.L.hdrP I.S.nodeNext I.S.teNext I.S.adhNext I.S.vNext I.S.root)
  sep_apply (sbdEdgeAssn_unfold I.L I.S)
  sep_step; try subst hteNew
  sep_step; try subst hadhNext
  sep_step; sep_step
  sep_step; try subst hh0
  sep_step; try subst hh1
  have hh0_eq : I.S.teNext + I.S.teNext = 2 * I.S.teNext := by wr_omega
  rw [hh0_eq]
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbdEdgeAssn_unfold I.Lt I.St)
  sep_step; rw [hteAh_g] at *; try subst headSrc
  sep_apply (sbdEdgeAssn_unfold I.Lt I.St).symm
  sep_apply (sbdAdhAssn_unfold I.L I.S)
  sep_apply (sbdArenaAssn_unfold I.L I.S)
  sep_apply (sbdAdhAssn_unfold I.Lt I.St)
  have hA_teAh : I.L.teAdhHeadP + I.S.teAdhHead.length < 2 ^ w := by rw [hS.len_teAdhHead]; exact hAdS.teAdhHeadP
  have hA_teAl : I.L.teAdhLenP + I.S.teAdhLen.length < 2 ^ w := by rw [hS.len_teAdhLen]; exact hAdS.teAdhLenP
  have hA_aVD : I.L.aVertP + I.S.aVert.length < 2 ^ w := by rw [hS.len_aVert]; exact hAdS.aVertP
  have hA_aND : I.L.aNextP + I.S.aNext.length < 2 ^ w := by rw [hS.len_aNext]; exact hAdS.aNextP
  have hA_vgD : I.L.vGlobP + I.S.vGlob.length < 2 ^ w := by rw [hS.len_vGlob]; exact hAdS.vGlobP
  have hA_aVS : I.Lt.aVertP + I.St.aVert.length < 2 ^ w := by rw [hVt.len_aVert]; exact hAdSt.aVertP
  have hA_aNS : I.Lt.aNextP + I.St.aNext.length < 2 ^ w := by rw [hVt.len_aNext]; exact hAdSt.aNextP
  have hadh1_S := hS.adhNext_pos
  have hadh_cap' : I.S.adhNext + (I.St.teAdhSlots I.te).length ≤ I.S.aVert.length := by
    rw [hlenSt, hS.len_aVert]; exact hadhCap
  have hav_len_eq : I.St.aVert.length = I.St.aNext.length := by rw [hVt.len_aVert, hVt.len_aNext]
  have hlv_vgD : ∀ s ∈ I.St.teAdhSlots I.te, I.St.aVert.getD s 0 < I.S.vGlob.length := fun s hs => by
    rw [hS.len_vGlob]; exact hadhV s hs
  have hlenSt_W : (I.St.teAdhSlots I.te).length < 2 ^ w := by rw [hlenSt]; wr_omega
  sep_step from (I.S.teAdhHead, I.S.teAdhLen, I.S.aVert, I.S.aNext, I.S.vGlob, I.St.aVert, I.St.aNext,
    I.S.adhNext, I.S.teNext, I.St.teAdhSlots I.te)
  try subst adhNext1
  clear hA_teAh hA_teAl hA_aVD hA_aND hA_vgD hA_aVS hA_aNS hadh_cap' hav_len_eq hlv_vgD hlenSt_W
  sep_apply (sbdAdhAssn_unfold I.Lt I.St).symm
  sep_apply (sbdAssn_unfold I.Lt I.St).symm
  sep_apply (sbdArenaAssn_unfold I.L I.S).symm
  have hadhNext1_W : I.S.adhNext + (I.St.teAdhSlots I.te).length < 2 ^ w := by
    rw [hlenSt]; have := hAdS.aVertP; wr_omega
  sep_step -- mem[hdrP + 2] := adhNext1
  sep_apply (sbdNodeAssn_unfold I.L I.S)
  have hA_nEH : I.L.nEdgeHeadP + I.S.nEdgeHead.length < 2 ^ w := by rw [hS.len_nEdgeHead]; exact hAdS.nEdgeHeadP
  have hA_hN : I.L.hNodeP + I.S.hNode.length < 2 ^ w := by rw [hS.len_hNode]; exact hAdS.hNodeP
  have hA_hP : I.L.hPrevP + I.S.hPrev.length < 2 ^ w := by rw [hS.len_hPrev]; exact hAdS.hPrevP
  have hA_hX : I.L.hNextP + I.S.hNext.length < 2 ^ w := by rw [hS.len_hNext]; exact hAdS.hNextP
  have hdllU' := validDLL_weaken_bound hdllU (show 2 * I.S.teNext ≤ 2 * (I.S.teNext + 1) by wr_omega)
  have h2t_not_U : 2 * I.S.teNext ∉ I.slotsU := fun hm => by have := (hdllU.bounds _ hm).2; wr_omega
  have h2t_pos : 1 ≤ 2 * I.S.teNext := by wr_omega
  have h2t_lt : 2 * I.S.teNext < 2 * (I.S.teNext + 1) := by wr_omega
  have hu_lt_eh : I.uNew < I.S.nEdgeHead.length := by rw [hS.len_nEdgeHead]; exact huLt
  have h2te_le_hN : 2 * (I.S.teNext + 1) ≤ I.S.hNode.length := by rw [hS.len_hNode]; wr_omega
  have h2te_le_hP : 2 * (I.S.teNext + 1) ≤ I.S.hPrev.length := by rw [hS.len_hPrev]; wr_omega
  have h2te_le_hX : 2 * (I.S.teNext + 1) ≤ I.S.hNext.length := by rw [hS.len_hNext]; wr_omega
  sep_step from (I.S.nEdgeHead, I.S.hNode, I.S.hPrev, I.S.hNext, 2 * (I.S.teNext + 1), I.uNew,
    2 * I.S.teNext, I.slotsU)
  clear hA_nEH hA_hN hA_hP hA_hX hdllU' h2t_not_U h2t_pos h2t_lt hu_lt_eh h2te_le_hN h2te_le_hP h2te_le_hX
  have hnEH1_len : nEdgeHead'.length = I.S.nEdgeHead.length := by assumption
  have hhN1_eq : hNode' = I.S.hNode.set (2 * I.S.teNext) I.uNew := by assumption
  have hhP1_len : hPrev'.length = I.S.hPrev.length := by assumption
  have hhX1_len : hNext'.length = I.S.hNext.length := by assumption
  have hnEH1_o : ∀ t' ≠ I.uNew, nEdgeHead'.getD t' 0 = I.S.nEdgeHead.getD t' 0 := by assumption
  have hpres1 : ∀ x, x ≠ 2 * I.S.teNext → x ∉ I.slotsU →
      hPrev'.getD x 0 = I.S.hPrev.getD x 0 ∧ hNext'.getD x 0 = I.S.hNext.getD x 0 := by assumption
  have hdllU1 : ValidDLL (nEdgeHead'.getD I.uNew 0) hPrev' hNext' (2 * (I.S.teNext + 1)) (2 * I.S.teNext :: I.slotsU) := by assumption
  have hdllV1 : ValidDLL (nEdgeHead'.getD I.vNew 0) hPrev' hNext' (2 * (I.S.teNext + 1)) I.slotsV := by
    rw [hnEH1_o I.vNew huvNe.symm]
    exact validDLL_of_eq (validDLL_weaken_bound hdllV (by wr_omega))
      fun s hs => hpres1 s (by have := (hdllV.bounds s hs).2; wr_omega) (fun hm => hdisjUV s hm hs)
  have hA_nEH1 : I.L.nEdgeHeadP + nEdgeHead'.length < 2 ^ w := by rw [hnEH1_len, hS.len_nEdgeHead]; exact hAdS.nEdgeHeadP
  have hA_hN1 : I.L.hNodeP + hNode'.length < 2 ^ w := by rw [hhN1_eq, List.length_set, hS.len_hNode]; exact hAdS.hNodeP
  have hA_hP1 : I.L.hPrevP + hPrev'.length < 2 ^ w := by rw [hhP1_len, hS.len_hPrev]; exact hAdS.hPrevP
  have hA_hX1 : I.L.hNextP + hNext'.length < 2 ^ w := by rw [hhX1_len, hS.len_hNext]; exact hAdS.hNextP
  have h2t1_not_V : 2 * I.S.teNext + 1 ∉ I.slotsV := fun hm => by have := (hdllV.bounds _ hm).2; wr_omega
  have h2t1_pos : 1 ≤ 2 * I.S.teNext + 1 := by wr_omega
  have h2t1_lt : 2 * I.S.teNext + 1 < 2 * (I.S.teNext + 1) := by wr_omega
  have hv_lt_eh : I.vNew < nEdgeHead'.length := by rw [hnEH1_len, hS.len_nEdgeHead]; exact hvLt
  have h2te_le_hN1 : 2 * (I.S.teNext + 1) ≤ hNode'.length := by rw [hhN1_eq, List.length_set, hS.len_hNode]; wr_omega
  have h2te_le_hP1 : 2 * (I.S.teNext + 1) ≤ hPrev'.length := by rw [hhP1_len, hS.len_hPrev]; wr_omega
  have h2te_le_hX1 : 2 * (I.S.teNext + 1) ≤ hNext'.length := by rw [hhX1_len, hS.len_hNext]; wr_omega
  sep_step from (nEdgeHead', hNode', hPrev', hNext', 2 * (I.S.teNext + 1), I.vNew,
    2 * I.S.teNext + 1, I.slotsV)
  clear hA_nEH1 hA_hN1 hA_hP1 hA_hX1 hdllV1 h2t1_not_V h2t1_pos h2t1_lt hv_lt_eh
    h2te_le_hN1 h2te_le_hP1 h2te_le_hX1
  have hnEH2_len : nEdgeHead'_1.length = nEdgeHead'.length := by assumption
  have hhN2_eq : hNode'_1 = hNode'.set (2 * I.S.teNext + 1) I.vNew := by assumption
  have hhP2_len : hPrev'_1.length = hPrev'.length := by assumption
  have hhX2_len : hNext'_1.length = hNext'.length := by assumption
  have hnEH2_o : ∀ t' ≠ I.vNew, nEdgeHead'_1.getD t' 0 = nEdgeHead'.getD t' 0 := by assumption
  have hpres2 : ∀ x, x ≠ 2 * I.S.teNext + 1 → x ∉ I.slotsV →
      hPrev'_1.getD x 0 = hPrev'.getD x 0 ∧ hNext'_1.getD x 0 = hNext'.getD x 0 := by assumption
  have hdllV2 : ValidDLL (nEdgeHead'_1.getD I.vNew 0) hPrev'_1 hNext'_1 (2 * (I.S.teNext + 1)) ((2 * I.S.teNext + 1) :: I.slotsV) := by assumption
  have hdllU2 : ValidDLL (nEdgeHead'_1.getD I.uNew 0) hPrev'_1 hNext'_1 (2 * (I.S.teNext + 1)) ((2 * I.S.teNext) :: I.slotsU) := by
    rw [hnEH2_o I.uNew huvNe]
    exact validDLL_of_eq hdllU1 fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hpres2 _ (by wr_omega) (fun hm => by have := (hdllV.bounds _ hm).2; wr_omega)
      · exact hpres2 s (by have := (hdllU.bounds s hs).2; wr_omega) (hdisjUV s hs)
  wr_set S1 : SBDState :=
    { I.S with
      teNext := I.S.teNext + 1
      adhNext := I.S.adhNext + (I.St.teAdhSlots I.te).length
      nEdgeHead := nEdgeHead'_1
      teActive := I.S.teActive.set I.S.teNext 1
      teAdhHead := I.S.teAdhHead.set I.S.teNext (dstSlots.headD 0)
      teAdhLen := I.S.teAdhLen.set I.S.teNext (I.St.teAdhSlots I.te).length
      hNode := hNode'_1
      hOpp := (I.S.hOpp.set (2 * I.S.teNext) (2 * I.S.teNext + 1)).set (2 * I.S.teNext + 1) (2 * I.S.teNext)
      hEdge := (I.S.hEdge.set (2 * I.S.teNext) I.S.teNext).set (2 * I.S.teNext + 1) I.S.teNext
      hPrev := hPrev'_1
      hNext := hNext'_1
      aVert := aVD'
      aNext := aND' }
  sep_apply (sbd_list_5_eq I.L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext S1.root).symm
  sep_apply (sbdNodeAssn_unfold I.L S1).symm
  sep_apply (sbdEdgeAssn_unfold I.L S1).symm
  sep_apply (sbdAdhAssn_unfold I.L S1).symm
  rw [show sbdArenaAssn I.L I.S = sbdArenaAssn I.L S1 from rfl]
  sep_apply (sbdAssn_unfold I.L S1).symm
  have hPost : CopyOneIntEdgeMetaPost I S1 := by
    have hSV1 : S1.StructValid :=
      ⟨hS.len_nActive, hS.len_nIsLeaf, hS.len_nLeafEdge, hS.len_nDeg, hS.len_nSize,
       hS.len_nParEdge, by dsimp only [S1]; rw [hnEH2_len, hnEH1_len, hS.len_nEdgeHead],
       by simp [S1, hS.len_teActive], by simp [S1, hS.len_teAdhHead], by simp [S1, hS.len_teAdhLen],
       by dsimp only [S1]; rw [hhN2_eq, hhN1_eq, List.length_set, List.length_set, hS.len_hNode],
       by simp [S1, hS.len_hOpp], by simp [S1, hS.len_hEdge],
       by dsimp only [S1]; rw [hhP2_len, hhP1_len, hS.len_hPrev],
       by dsimp only [S1]; rw [hhX2_len, hhX1_len, hS.len_hNext],
       hS.len_hTorsoE, by dsimp only [S1]; rw [‹aVD'.length = I.S.aVert.length›, hS.len_aVert],
       by dsimp only [S1]; rw [‹aND'.length = I.S.aNext.length›, hS.len_aNext],
       hS.len_vGlob, hS.len_eToH, hS.len_gMark, hS.nodeNext_le, by dsimp only [S1]; wr_omega,
       by dsimp only [S1]; wr_omega, by dsimp only [S1]; wr_omega, by dsimp only [S1]; rw [hlenSt]; exact hadhCap,
       hS.vNext_le, hS.hg_valid, hS.gMark_zero⟩
    refine ⟨hSV1, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, by dsimp only [S1]; rw [hlenSt], rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, by dsimp only [S1]; rw [hhN2_eq, hhN1_eq]⟩,
      ⟨by dsimp only [S1]; rw [hlenSt],
       fun te' hne => by dsimp only [S1]; exact hg_getD_set_ne (Ne.symm hne),
       ‹∀ s < I.S.adhNext, aVD'.getD s 0 = I.S.aVert.getD s 0 ∧ aND'.getD s 0 = I.S.aNext.getD s 0›,
       ⟨dstSlots, by
         dsimp only [S1]
         rw [hg_getD_set_self (by rw [hS.len_teAdhHead]; exact hteCap)]
         exact ‹ValidSLL (dstSlots.headD 0) aND' (I.S.adhNext + (I.St.teAdhSlots I.te).length) dstSlots›,
        by rw [← hlenSt]; exact ‹dstSlots.length = (I.St.teAdhSlots I.te).length›,
        ‹dstSlots.map (fun s => aVD'.getD s 0) = ((I.St.teAdhSlots I.te).map fun s => I.S.vGlob.getD (I.St.aVert.getD s 0) 0).reverse›⟩⟩,
      hdllU2, hdllV2,
      fun y hy1 hy2 => by dsimp only [S1]; rw [hnEH2_o y hy2, hnEH1_o y hy1],
      fun h h1 h2 h3 h4 => by
        dsimp only [S1]; have hp2 := hpres2 h h2 h4; have hp1 := hpres1 h h1 h3
        exact ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2⟩⟩
  have hAdS1 : I.L.AddrsOk S1 w :=
    ⟨hAdS.descP, hAdS.hdrP, hAdS.hgDescP, hAdS.hgHdrP, hAdS.hgVDegP, hAdS.hgVIncHeadP,
     hAdS.hgVMarkP, hAdS.hgEActiveP, hAdS.hgESizeP, hAdS.hgEIncHeadP, hAdS.hgEMarkP,
     hAdS.hgIncVP, hAdS.hgIncEP, hAdS.hgViPrevP, hAdS.hgViNextP, hAdS.hgEiNextP,
     hAdS.nActiveP, hAdS.nIsLeafP, hAdS.nLeafEdgeP, hAdS.nDegP, hAdS.nSizeP,
     hAdS.nParEdgeP, hAdS.nEdgeHeadP, hAdS.teActiveP, hAdS.teAdhHeadP, hAdS.teAdhLenP,
     hAdS.hNodeP, hAdS.hOppP, hAdS.hEdgeP, hAdS.hPrevP, hAdS.hNextP, hAdS.hTorsoEP,
     hAdS.aVertP, hAdS.aNextP, hAdS.vGlobP, hAdS.eToHP, hAdS.gMarkP⟩
  sep_step -- return teNew

end MinorDecomp
