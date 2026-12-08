module

public import MinorDecomp.Lean.CombineAlgoPhase1
import MinorDecomp.Lean.Bodlaender
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 for Main Lemma 4.8: attachment queries via Lemma 3.16

This file implements and proves the attachment-query phase of **Korhonen, Main Lemma 4.8**
(`the:highlevel:leanimplication`):

* `combineQueryHalfLoop`: traverses the half-edge DLL `S.nodeHalfEdges t` of one active internal
  node `t`, reads each internal incident adhesion mapped through `gMark` (`combineReadAdh`),
  queries `cliqQuery` (Lemma 3.16) for an attachment bag `c < (tds t).Dt.k`, and writes
  `attHalf[h] := nodeOff[t] + c`.
* `combineQueryNode`: opens `torsoTDAssn (tds t)`, runs `cliqInit`, `combineMarkVerts`,
  `combineQueryHalfLoop`, and `combineClearVerts`, restoring `gMark` to all zeros and advancing
  the `cliqInit` tank pointer `hp` by `(tds t).cliqNeed`.
* `combineAttachLoop`: loops over `t = 0 .. S.nodeNext - 1` calling `combineQueryNode` on every
  active internal node `t`, establishing `CombineAttOk S tds attHalf'` in time
  `O(S.nodeNext + ∑_{t ∈ V_int} (‖T_t‖ + ‖torso(t)‖))`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Mathematical helper: every incident adhesion pulls back to a clique in `Pt` -/

/-- Work parameter of scanning a list `hs` of half-edges: `∑_{h ∈ hs} (|adh(h)| + 1)`. -/
def combineNodeHalfWork (S : SBDState) (hs : List ℕ) : ℕ :=
  (hs.map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0 + 1).sum

lemma combineNodeHalfWork_drop_succ (S : SBDState) (hs : List ℕ) {i : ℕ} (hi : i < hs.length) :
    combineNodeHalfWork S (hs.drop i) =
      (S.teAdhLen.getD (S.hEdge.getD (hs.getD i 0) 0) 0 + 1) +
      combineNodeHalfWork S (hs.drop (i + 1)) := by
  unfold combineNodeHalfWork
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons, List.getD_eq_getElem hs 0 hi]

/-- Attachment validity on a list `hs` of half-edges incident to internal node `t`. -/
def CombineHalfAttOk (S : SBDState) (tds : ℕ → TorsoTDData) (t : ℕ) (hs : List ℕ)
    (attHalf : List ℕ) : Prop :=
  ∀ h ∈ hs, S.nIsLeaf.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 0 →
    ∃ c < (tds t).Dt.k,
      attHalf.getD h 0 = combineOffAt S tds t + c ∧
      ∀ s ∈ S.teAdhSlots (S.hEdge.getD h 0),
        S.aVert.getD s 0 ∈ ((tds t).Dt.bag c).image (fun u => (tds t).vMap.getD u 0)

/-- Every active internal node `t`'s incident adhesion `te = hEdge[h]` maps through `gMark`
(marked by `(tds t).vMap`) to a clique of `(tds t).Pt`, hence is contained in some bag of
`(tds t).Dt`. -/
lemma combine_adh_exists_bag {G : HGraph ℕ ℕ} {PG : Graph} {k : ℕ} {S : SBDState}
    {tds : ℕ → TorsoTDData}
    (hPre : CombineMainPre G PG k S tds)
    {t h : ℕ} (ht_mem : t ∈ combineIntNums S S.nodeNext)
    (hh : h ∈ S.nodeHalfEdges t) :
    let T := tds t
    let te := S.hEdge.getD h 0
    let gMark' := markVertsPre T.vMap (List.replicate S.capVG 0) T.vMap.length
    let W := (S.teAdhSlots te).map (fun s => gMark'.getD (S.aVert.getD s 0) 0)
    (∀ s ∈ S.teAdhSlots te, S.aVert.getD s 0 < S.capVG) ∧
    (∀ v ∈ W, v < T.Pt.n) ∧
    (∀ s ∈ S.teAdhSlots te, T.vMap.getD (gMark'.getD (S.aVert.getD s 0) 0) 0 = S.aVert.getD s 0) ∧
    (∃ u : Fin T.Dt.k, ∀ v ∈ W, v ∈ T.Dt.bag u) := by
  classical
  have hVA := hPre.hVA
  have hV := hVA.1
  obtain ⟨ht_cap, ht_act, hPt_val, hvMap_len, hverts, hinj, hadj_iso, hDt_lean, _⟩ :=
    hPre.hTorso t ht_mem
  let tN : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have hdll := hV.node_dll t ht_cap ht_act
  have hactH := (hdll.2.2.1 h).mp hh
  wr_set te := S.hEdge.getD h 0
  have hte_act : S.isActiveTE te := hactH.1.1
  obtain ⟨hu_lt, hu_act, hv_lt, hv_act, huv_ne, hopp0, hopp1, hedge0, hedge1⟩ := hV.te_valid te hte_act
  have hsll := hV.adh_sll te hte_act
  -- Identify the opposite endpoint `yN` adjacent to `tN` in `hV.toSBD.tree`, and show stored adhesion = `adh yN tN`.
  have hadh_nbr : ∃ yN : S.ActiveNode, hV.toSBD.tree.Adj tN yN ∧
      ((S.teAdhSlots te).map (fun s => S.aVert.getD s 0)).toFinset = hV.toSBD.adh yN tN := by
    have hadh_te := hVA.2 te hte_act
    let uN : S.ActiveNode := ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hu_lt hV.nodeNext_le, hu_act⟩
    let vN : S.ActiveNode := ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv_lt hV.nodeNext_le, hv_act⟩
    have huv_adj : hV.toSBD.tree.Adj uN vN :=
      ⟨fun he => huv_ne (congrArg Subtype.val he), te, hte_act, Or.inl ⟨rfl, rfl⟩⟩
    rcases hactH.1.2 with hh_eq | hh_eq
    · have ht_eq : uN = tN := Subtype.ext (by
        change S.hNode.getD (2 * te) 0 = t
        rw [← hh_eq]; exact hactH.2)
      refine ⟨vN, ht_eq ▸ huv_adj, ?_⟩
      have hadh_te' : ((S.teAdhSlots te).map (fun s => S.aVert.getD s 0)).toFinset = hV.toSBD.adh uN vN := hadh_te
      rw [hadh_te', ht_eq]
      exact (hV.toSBD.adh_symm (ht_eq ▸ huv_adj)).symm
    · have ht_eq : vN = tN := Subtype.ext (by
        change S.hNode.getD (2 * te + 1) 0 = t
        rw [← hh_eq]; exact hactH.2)
      refine ⟨uN, (ht_eq ▸ huv_adj).symm, ?_⟩
      have hadh_te' : ((S.teAdhSlots te).map (fun s => S.aVert.getD s 0)).toFinset = hV.toSBD.adh uN vN := hadh_te
      rw [hadh_te', ht_eq]
  obtain ⟨yN, hty_adj, hadh_eq⟩ := hadh_nbr
  -- Every vertex `vMap[u]` is in `(torso tN).verts ⊆ G.verts ⊆ range PG.n ⊆ range S.capVG`.
  have hvMap_lt : ∀ u < (tds t).vMap.length, (tds t).vMap.getD u 0 < S.capVG := by
    intro u hu
    rw [hvMap_len] at hu
    have hm : (tds t).vMap.getD u 0 ∈ (hV.toSBD.torso tN).verts := by
      rw [← hverts]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu)
    obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp hm
    have hmG : (tds t).vMap.getD u 0 ∈ G.verts := G.bd_subset_verts _ hvs
    rw [← hPre.hPG_verts, Finset.mem_range] at hmG
    exact lt_of_lt_of_le hmG hPre.hcapVG
  have h1 : ∀ s ∈ S.teAdhSlots te, S.aVert.getD s 0 < S.capVG := hsll.2.2.2
  have hs_in_adh : ∀ s ∈ S.teAdhSlots te, S.aVert.getD s 0 ∈ hV.toSBD.adh yN tN := by
    intro s hs
    rw [← hadh_eq, List.mem_toFinset, List.mem_map]
    exact ⟨s, hs, rfl⟩
  have hs_pre : ∀ s ∈ S.teAdhSlots te, ∃ u < (tds t).Pt.n, (tds t).vMap.getD u 0 = S.aVert.getD s 0 := by
    intro s hs
    have hmem_inc : S.aVert.getD s 0 ∈ (hV.toSBD.torso tN).inc yN := by
      change S.aVert.getD s 0 ∈ hV.toSBD.adh yN tN
      exact hs_in_adh s hs
    have hmem_v : S.aVert.getD s 0 ∈ (hV.toSBD.torso tN).verts :=
      (hV.toSBD.torso tN).inc_subset_verts ((SimpleGraph.mem_neighborFinset ..).mpr hty_adj) hmem_inc
    rw [← hverts, Finset.mem_image] at hmem_v
    obtain ⟨u, hu, heq⟩ := hmem_v
    exact ⟨u, Finset.mem_range.mp hu, heq⟩
  wr_set gMark' := markVertsPre (tds t).vMap (List.replicate S.capVG 0) (tds t).vMap.length
  have hmark_inv : ∀ s ∈ S.teAdhSlots te,
      gMark'.getD (S.aVert.getD s 0) 0 < (tds t).Pt.n ∧
      (tds t).vMap.getD (gMark'.getD (S.aVert.getD s 0) 0) 0 = S.aVert.getD s 0 := by
    intro s hs
    obtain ⟨u, hu, heq⟩ := hs_pre s hs
    have hgm : gMark'.getD (S.aVert.getD s 0) 0 = u := by
      rw [← heq]
      exact markVertsPre_getD_mem (hvMap_len.symm ▸ hinj) (by simpa using hvMap_lt) (hvMap_len.symm ▸ hu) le_rfl
    exact ⟨hgm ▸ hu, by rw [hgm, heq]⟩
  wr_set W := (S.teAdhSlots te).map (fun s => gMark'.getD (S.aVert.getD s 0) 0)
  have h2 : ∀ v ∈ W, v < (tds t).Pt.n := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    exact (hmark_inv s hs).1
  have h3 : ∀ s ∈ S.teAdhSlots te, (tds t).vMap.getD (gMark'.getD (S.aVert.getD s 0) 0) 0 = S.aVert.getD s 0 :=
    fun s hs => (hmark_inv s hs).2
  have hW_sub : W.toFinset ⊆ Finset.range (tds t).Pt.n := fun v hv =>
    Finset.mem_range.mpr (h2 v (List.mem_toFinset.mp hv))
  have hW_cliq : ∀ u ∈ W.toFinset, ∀ v ∈ W.toFinset, u ≠ v → (tds t).Pt.adj.Adj u v := by
    intro u hu v hv huv
    have hu_lt := h2 u (List.mem_toFinset.mp hu)
    have hv_lt := h2 v (List.mem_toFinset.mp hv)
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hiso := hadj_iso _ hu_lt _ hv_lt
    rw [h3 s₁ hs₁, h3 s₂ hs₂] at hiso
    exact hiso.mpr ⟨fun heq => huv (hinj (Finset.mem_range.mpr hu_lt) (Finset.mem_range.mpr hv_lt)
      (by dsimp only; rw [h3 s₁ hs₁, h3 s₂ hs₂, heq])),
      yN, (SimpleGraph.mem_neighborFinset ..).mpr hty_adj, hs_in_adh s₁ hs₁, hs_in_adh s₂ hs₂⟩
  obtain ⟨u, hu⟩ := hDt_lean.1.exists_bag_containing_clique hW_sub hW_cliq
  exact ⟨h1, h2, h3, u, fun v hv => hu (List.mem_toFinset.mpr hv)⟩

/-! ## Inner loop over half-edges of one internal node (`combineQueryHalfLoop`) -/

/-- Scan the half-edge DLL of one internal node `t` starting at `h0`, running `combineReadAdh` and
`cliqQuery` on every incident internal edge and storing `attHalf[h] := offT + c`. -/
wram_def combineQueryHalfLoop (readAdhP cliqQP : ℕ)
    (nIsLeafP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
     aVertP, aNextP, gMarkP, topP, ordP, adhBufP, attHalfP, offT, h0) {
  h := h0
  while 0 < h {
    opp := mem[hOppP + h]
    y := mem[hNodeP + opp]
    ylf := mem[nIsLeafP + y]
    if ylf == 0 {
      te := mem[hEdgeP + h]
      head := mem[teAdhHeadP + te]
      len := readAdhP(aVertP, aNextP, gMarkP, head, adhBufP)
      c := cliqQP(topP, ordP, adhBufP, len)
      mem[attHalfP + h] := offT + c
    }
    h := mem[hNextP + h]
  }
  return 0
}

/-- Input bundle for `combineQueryHalfLoop`. -/
structure CombineQueryHalfIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  t : ℕ
  ord : List ℕ
  top : List ℕ
  adhBuf0 : List ℕ
  attHalf0 : List ℕ

/-- Address bounds for `combineQueryHalfLoop`. -/
structure CombineQueryHalfAddrs (S : SBDState) (ordLen topLen adhCap attCap : ℕ)
    (nLeafP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP topP ordP adhBufP attHalfP : ℕ)
    (w : ℕ) : Prop where
  nLeafP : nLeafP + S.capN < 2 ^ w
  teHeadP : teHeadP + S.capTE < 2 ^ w
  hOppP : hOppP + 2 * S.capTE < 2 ^ w
  hEdgeP : hEdgeP + 2 * S.capTE < 2 ^ w
  hNodeP : hNodeP + 2 * S.capTE < 2 ^ w
  hNextP : hNextP + 2 * S.capTE < 2 ^ w
  aVertP : aVertP + S.capA < 2 ^ w
  aNextP : aNextP + S.capA < 2 ^ w
  gMarkP : gMarkP + S.capVG < 2 ^ w
  topP : topP + topLen < 2 ^ w
  ordP : ordP + ordLen < 2 ^ w
  adhBufP : adhBufP + adhCap < 2 ^ w
  attHalfP : attHalfP + attCap < 2 ^ w

def combineQueryHalfSpec (w : ℕ) : Spec CombineQueryHalfIn where
  pre := fun x args =>
    ⨆ (nLeafP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ) (hNodeP : ℕ) (hNextP : ℕ)
      (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ) (topP : ℕ) (ordP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ),
    let T := x.tds x.t
    let gMark' := markVertsPre T.vMap (List.replicate x.S.capVG 0) T.vMap.length
    ⌜args = [nLeafP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, topP, ordP, adhBufP, attHalfP,
             combineOffAt x.S x.tds x.t, x.S.nEdgeHead.getD x.t 0] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      x.t ∈ combineIntNums x.S x.S.nodeNext ∧
      CliqData T.Pt T.Dt x.ord x.top ∧
      (∀ h ∈ x.S.nodeHalfEdges x.t, x.S.teAdhLen.getD (x.S.hEdge.getD h 0) 0 ≤ x.adhBuf0.length) ∧
      2 * x.S.teNext ≤ x.attHalf0.length ∧
      combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w ∧
      1 < 2 ^ w ∧
      CombineQueryHalfAddrs x.S x.ord.length x.top.length x.adhBuf0.length x.attHalf0.length
        nLeafP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP topP ordP adhBufP attHalfP w⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP gMark' * Assn.list topP x.top * Assn.list ordP x.ord *
    Assn.list adhBufP x.adhBuf0 * Assn.list attHalfP x.attHalf0
  post := fun x args r =>
    ⨆ (nLeafP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ) (hNodeP : ℕ) (hNextP : ℕ)
      (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ) (topP : ℕ) (ordP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ)
      (adhBuf' : List ℕ) (attHalf' : List ℕ),
    let T := x.tds x.t
    let gMark' := markVertsPre T.vMap (List.replicate x.S.capVG 0) T.vMap.length
    ⌜args = [nLeafP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, topP, ordP, adhBufP, attHalfP,
             combineOffAt x.S x.tds x.t, x.S.nEdgeHead.getD x.t 0] ∧
      r = 0 ∧
      adhBuf'.length = x.adhBuf0.length ∧
      attHalf'.length = x.attHalf0.length ∧
      (∀ h, h ∉ x.S.nodeHalfEdges x.t → attHalf'.getD h 0 = x.attHalf0.getD h 0) ∧
      CombineHalfAttOk x.S x.tds x.t (x.S.nodeHalfEdges x.t) attHalf'⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP gMark' * Assn.list topP x.top * Assn.list ordP x.ord *
    Assn.list adhBufP adhBuf' * Assn.list attHalfP attHalf'

theorem combineQueryHalfLoop_meets {w : ℕ} {p : Program} {f readAdhP cliqQP : ℕ}
    (hp : p.procs[f]? = some (combineQueryHalfLoop readAdhP cliqQP))
    (hread : Meets w p readAdhP ((combineReadAdhSpec w).withCost fun x _ => 45 * x.slots.length + 25))
    (hcliq : Meets w p cliqQP ((cliqQuerySpec w).withCost fun x _ => 30 * x.2.2.2.2.length + 25)) :
    Meets w p f ((combineQueryHalfSpec w).withCost fun x _ =>
      140 * combineNodeHalfWork x.S (x.S.nodeHalfEdges x.t) + 30) := by
  sep_enter x with hPre ht_mem hCliq hadhCap hattCap hOffW h1W hAddrs
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  obtain ⟨ht_cap, ht_act, hPt_val, hvMap_len, hverts, hinj, hadj_iso, hDt_lean, _⟩ :=
    hPre.hTorso x.t ht_mem
  have hdll := hV.node_dll x.t ht_cap ht_act
  have hSLL := hdll.1.toValidSLL
  wr_set T := x.tds x.t
  wr_set hs := x.S.nodeHalfEdges x.t
  wr_set gMark' := markVertsPre T.vMap (List.replicate x.S.capVG 0) T.vMap.length
  have hgMark_len : gMark'.length = x.S.capVG := by
    simp [gMark', markVertsPre_length]
  have hdrop0 : hs.drop 0 = hs := rfl
  sep_step -- h := h0
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nLeafP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
       aVertP, aNextP, gMarkP, topP, ordP, adhBufP, attHalfP,
       combineOffAt x.S x.tds x.t, x.S.nEdgeHead.getD x.t 0,
       if q.1 < hs.length then hs.getD q.1 0 else 0,
       q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2],
      q.1 ≤ hs.length ∧
        q.2.1.length = x.adhBuf0.length ∧
        q.2.2.1.length = x.attHalf0.length ∧
        (∀ h', h' ∉ hs.take q.1 → q.2.2.1.getD h' 0 = x.attHalf0.getD h' 0) ∧
        CombineHalfAttOk x.S x.tds x.t (hs.take q.1) q.2.2.1,
      140 * combineNodeHalfWork x.S (hs.drop q.1) + 15,
      [Assn.list nLeafP x.S.nIsLeaf, Assn.list teHeadP x.S.teAdhHead,
       Assn.list hOppP x.S.hOpp, Assn.list hEdgeP x.S.hEdge,
       Assn.list hNodeP x.S.hNode, Assn.list hNextP x.S.hNext,
       Assn.list aVertP x.S.aVert, Assn.list aNextP x.S.aNext,
       Assn.list gMarkP gMark', Assn.list topP x.top, Assn.list ordP x.ord,
       Assn.list adhBufP q.2.1, Assn.list attHalfP q.2.2.1]⟩ : SInv))
    (fun q => hs.length - q.1)
    from (0, x.adhBuf0, x.attHalf0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨i, adhCur, attCur, opp_r, y_r, ylf_r, te_r, head_r, len_r, c_r⟩
  · have hi_lt : i < hs.length := by
      by_contra hge
      rw [ite_eq_right hge] at hcond; wr_omega
    rw [ite_eq_left hi_lt]
    wr_set h := hs.getD i 0
    have hh_mem : h ∈ hs := by
      dsimp only [h]; rw [List.getD_eq_getElem hs 0 hi_lt]; exact List.getElem_mem hi_lt
    have hh_bd := hSLL.bounds h hh_mem
    have hactH := (hdll.2.2.1 h).mp hh_mem
    wr_set te0 := x.S.hEdge.getD h 0
    have hte_act : x.S.isActiveTE te0 := hactH.1.1
    obtain ⟨hu_lt, hu_act, hv_lt, hv_act, huv_ne, hopp0, hopp1, hedge0, hedge1⟩ := hV.te_valid te0 hte_act
    have hh_lt2cap : h < 2 * x.S.capTE := lt_of_lt_of_le hh_bd.2 (Nat.mul_le_mul_left 2 hV.teNext_le)
    have hh_opp_lt : h < x.S.hOpp.length := by rw [hSV.len_hOpp]; exact hh_lt2cap
    have hh_edge_lt : h < x.S.hEdge.length := by rw [hSV.len_hEdge]; exact hh_lt2cap
    have hh_next_lt : h < x.S.hNext.length := by rw [hSV.len_hNext]; exact hh_lt2cap
    have hopp_eq : x.S.hOpp[h]'hh_opp_lt = x.S.hOpp.getD h 0 := (List.getD_eq_getElem _ 0 hh_opp_lt).symm
    have hopp_lt2te : x.S.hOpp.getD h 0 < 2 * x.S.teNext := by
      rcases hactH.1.2 with hh0 | hh1
      · rw [hh0, hopp0]; have := hte_act.2.1; wr_omega
      · rw [hh1, hopp1]; have := hte_act.2.1; wr_omega
    have hopp_node_lt : x.S.hOpp.getD h 0 < x.S.hNode.length := by
      rw [hSV.len_hNode]
      exact lt_of_lt_of_le hopp_lt2te (Nat.mul_le_mul_left 2 hV.teNext_le)
    have hy_eq : x.S.hNode[x.S.hOpp.getD h 0]'hopp_node_lt = x.S.hNode.getD (x.S.hOpp.getD h 0) 0 :=
      (List.getD_eq_getElem _ 0 hopp_node_lt).symm
    have hy_ltN : x.S.hNode.getD (x.S.hOpp.getD h 0) 0 < x.S.nodeNext := by
      rcases hactH.1.2 with hh0 | hh1
      · rw [hh0, hopp0]; exact hv_lt
      · rw [hh1, hopp1]; exact hu_lt
    have hy_leaf_lt : x.S.hNode.getD (x.S.hOpp.getD h 0) 0 < x.S.nIsLeaf.length := by
      rw [hSV.len_nIsLeaf]; exact lt_of_lt_of_le hy_ltN hV.nodeNext_le
    have hylf_eq : x.S.nIsLeaf[x.S.hNode.getD (x.S.hOpp.getD h 0) 0]'hy_leaf_lt =
        x.S.nIsLeaf.getD (x.S.hNode.getD (x.S.hOpp.getD h 0) 0) 0 :=
      (List.getD_eq_getElem _ 0 hy_leaf_lt).symm
    have hnxt_eq : x.S.hNext[h]'hh_next_lt = if i + 1 < hs.length then hs.getD (i + 1) 0 else 0 := by
      rw [← List.getD_eq_getElem x.S.hNext 0 hh_next_lt]
      by_cases hnext : i + 1 < hs.length
      · rw [ite_eq_left hnext]
        have hstep := hSLL.step i hnext
        dsimp only [h]; rw [List.getD_eq_getElem hs 0 hi_lt, List.getD_eq_getElem hs 0 hnext]; exact hstep
      · rw [ite_eq_right hnext]
        have hne : hs ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hlast : hs.getLast hne = h := by
          rw [List.getLast_eq_getElem]; dsimp only [h]; rw [List.getD_eq_getElem hs 0 hi_lt]; congr 1; wr_omega
        rw [← hlast]; exact hSLL.last_zero hne
    have hwork_step := combineNodeHalfWork_drop_succ x.S hs hi_lt
    have htake_succ : hs.take (i + 1) = hs.take i ++ [h] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
      dsimp only [h]; rw [List.getD_eq_getElem hs 0 hi_lt]
    have hh_not_in_take : h ∉ hs.take i := by
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < i := by simp at hj; wr_omega
      have hget : hs[j]'(by wr_omega) = hs[i]'hi_lt := by
        rw [List.getElem_take] at hjeq
        rw [hjeq]
        dsimp only [h]; rw [List.getD_eq_getElem hs 0 hi_lt]
      have hinj_nd := List.nodup_iff_injective_getElem.mp hSLL.nodup
      have hfeq := hinj_nd (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨i, hi_lt⟩) hget
      have := Fin.mk.inj hfeq; wr_omega
    sep_step -- opp := mem[hOppP + h]
    rw [hopp_eq] at hopp; subst hopp
    sep_step -- y := mem[hNodeP + opp]
    rw [hy_eq] at hy; subst hy
    sep_step -- ylf := mem[nIsLeafP + y]
    rw [hylf_eq] at hylf; subst hylf
    sep_step -- if ylf == 0
    · -- Opposite endpoint is internal: read adhesion, query `cliqQuery`, write `attHalf[h]`.
      have hsll_adh := hV.adh_sll te0 hte_act
      have hte_cap : te0 < x.S.capTE := lt_of_lt_of_le hte_act.2.1 hV.teNext_le
      have hte_head_lt : te0 < x.S.teAdhHead.length := by rw [hSV.len_teAdhHead]; exact hte_cap
      have hedge_eq : x.S.hEdge[h]'hh_edge_lt = te0 := (List.getD_eq_getElem _ 0 hh_edge_lt).symm
      have hhead_eq : x.S.teAdhHead[te0]'hte_head_lt = x.S.teAdhHead.getD te0 0 :=
        (List.getD_eq_getElem _ 0 hte_head_lt).symm
      have hbag := combine_adh_exists_bag hPre ht_mem hh_mem
      have hsll_slots_cap : ValidSLL (x.S.teAdhHead.getD te0 0) x.S.aNext x.S.aVert.length (x.S.teAdhSlots te0) :=
        hsll_adh.1.mono_cap (by rw [hSV.len_aVert]; exact hV.adhNext_le)
      have hsl_len : (x.S.teAdhSlots te0).length = x.S.teAdhLen.getD te0 0 := hsll_adh.2.1
      have hsl_le_buf : (x.S.teAdhSlots te0).length ≤ adhCur.length := by
        rw [hsl_len, hinv_1]; exact hadhCap h hh_mem
      have haLen_eq : x.S.aNext.length = x.S.aVert.length := by rw [hSV.len_aNext, hSV.len_aVert]
      have hgv_lt_gm : ∀ s ∈ x.S.teAdhSlots te0, x.S.aVert.getD s 0 < gMark'.length :=
        fun s hs => by rw [hgMark_len]; exact hbag.1 s hs
      have hAV_w : aVertP + x.S.aVert.length < 2 ^ w := by rw [hSV.len_aVert]; exact hAddrs.aVertP
      have hAN_w : aNextP + x.S.aNext.length < 2 ^ w := by rw [hSV.len_aNext]; exact hAddrs.aNextP
      have hGM_w : gMarkP + gMark'.length < 2 ^ w := by rw [hgMark_len]; exact hAddrs.gMarkP
      have hAB_w : adhBufP + adhCur.length < 2 ^ w := by rw [hinv_1]; exact hAddrs.adhBufP
      sep_step; sep_step -- seq_assoc; te := mem[hEdgeP + h]
      rw [hedge_eq] at hte; subst hte
      sep_step; sep_step -- seq_assoc; head := mem[teAdhHeadP + te]
      rw [hhead_eq] at hhead; subst hhead
      sep_step -- seq_assoc
      let readIn : CombineReadAdhIn :=
        { aVert := x.S.aVert, aNext := x.S.aNext, gMark := gMark',
          head := x.S.teAdhHead.getD te0 0, slots := x.S.teAdhSlots te0, dst0 := adhCur }
      sep_step from readIn with hadh_len hadh_take hlen_eq
      dsimp only [readIn] at hlen_eq hadh_len hadh_take ⊢
      subst hlen_eq
      -- Split `Assn.list adhBufP dst'` at `(x.S.teAdhSlots te0).length` to pass `W` to `cliqQuery`.
      wr_set W := (x.S.teAdhSlots te0).map (fun s => gMark'.getD (x.S.aVert.getD s 0) 0)
      have hW_len : W.length = (x.S.teAdhSlots te0).length := List.length_map _
      have hsplit_buf : Assn.list adhBufP dst' =
          Assn.list adhBufP W * Assn.list (adhBufP + W.length) (dst'.drop (x.S.teAdhSlots te0).length) := by
        have heq_l : dst' = W ++ dst'.drop (x.S.teAdhSlots te0).length := by
          rw [← hadh_take, List.take_append_drop]
        conv_lhs => rw [heq_l]
        rw [Assn.list_append]
      sep_apply hsplit_buf
      rw [← hW_len]
      have hDt_td : T.Dt.IsTreeDecomposition T.Pt := hDt_lean.1
      have hW_lt : ∀ v ∈ W, v < T.Pt.n := hbag.2.1
      sep_step -- seq_assoc
      sep_step from (T.Pt, T.Dt, x.ord, x.top, W) with hc_lt hc_bag
      sep_apply hsplit_buf.symm
      -- Now `offT + c < 2 ^ w` because `offT + T.Dt.k ≤ combineOffAt S tds S.nodeNext < 2 ^ w`.
      have ht_lt_next : x.t < x.S.nodeNext := ((mem_combineIntNums x.S).mp ht_mem).1
      have ht_int : combineIsInt x.S x.t = true := by
        rw [combineIsInt_eq_true]; exact ((mem_combineIntNums x.S).mp ht_mem).2
      have hoff_succ := combineOffAt_succ x.S x.tds x.t
      rw [ite_eq_left ht_int] at hoff_succ
      have hoff_mono : combineOffAt x.S x.tds (x.t + 1) ≤ combineOffAt x.S x.tds x.S.nodeNext :=
        combineIntSum_mono x.S (fun u => (x.tds u).Dt.k) (by wr_omega)
      have hc_lt' : c < (x.tds x.t).Dt.k := hc_lt
      have hoffc_w : combineOffAt x.S x.tds x.t + c < 2 ^ w := by wr_omega
      have hh_att_lt : h < attCur.length := by wr_omega
      sep_step -- mem[attHalfP + h] := offT + c
      sep_step -- h := mem[hNextP + h]
      have hrest_eq : ∀ h', h' ∉ hs.take (i + 1) →
          (attCur.set h (combineOffAt x.S x.tds x.t + c)).getD h' 0 = x.attHalf0.getD h' 0 := by
        intro h' hh'
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at hh'
        rw [hg_getD_set_ne (Ne.symm hh'.2)]
        exact hinv_3 h' hh'.1
      have hatt_next : CombineHalfAttOk x.S x.tds x.t (hs.take (i + 1))
          (attCur.set h (combineOffAt x.S x.tds x.t + c)) := by
        intro h' hh' hlf'
        rw [htake_succ, List.mem_append, List.mem_singleton] at hh'
        rcases hh' with hpre | rfl
        · have hne : h ≠ h' := fun heq => hh_not_in_take (heq ▸ hpre)
          obtain ⟨c₀, hc₀_lt, hc₀_eq, hc₀_bag⟩ := hinv_4 h' hpre hlf'
          exact ⟨c₀, hc₀_lt, by rw [hg_getD_set_ne hne]; exact hc₀_eq, hc₀_bag⟩
        · refine ⟨c, hc_lt, hg_getD_set_self hh_att_lt, fun s hs_s => ?_⟩
          obtain ⟨u, hu⟩ := hbag.2.2.2
          have hcv : gMark'.getD (x.S.aVert.getD s 0) 0 ∈ T.Dt.bag c :=
            hc_bag u hu _ (List.mem_map.mpr ⟨s, hs_s, rfl⟩)
          exact Finset.mem_image.mpr ⟨gMark'.getD (x.S.aVert.getD s 0) 0, hcv, hbag.2.2.1 s hs_s⟩
      have hW_eq_len : W.length = x.S.teAdhLen.getD (x.S.hEdge.getD (hs.getD i 0) 0) 0 := by
        rw [hW_len, hsl_len]
      rw [hnxt_eq, hW_eq_len] at *
      sep_exists (i + 1, dst', attCur.set h (combineOffAt x.S x.tds x.t + c),
        x.S.hOpp.getD h 0, x.S.hNode.getD (x.S.hOpp.getD h 0) 0,
        x.S.nIsLeaf.getD (x.S.hNode.getD (x.S.hOpp.getD h 0) 0) 0,
        te0, x.S.teAdhHead.getD te0 0, x.S.teAdhLen.getD (x.S.hEdge.getD (hs.getD i 0) 0) 0, c)
    · -- Opposite endpoint is a leaf: skip query, just advance `h := hNext[h]`.
      sep_step; sep_step -- skip; h := mem[hNextP + h]
      have hrest_eq : ∀ h', h' ∉ hs.take (i + 1) → attCur.getD h' 0 = x.attHalf0.getD h' 0 := by
        intro h' hh'
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at hh'
        exact hinv_3 h' hh'.1
      have hatt_next : CombineHalfAttOk x.S x.tds x.t (hs.take (i + 1)) attCur := by
        intro h' hh' hlf'
        rw [htake_succ, List.mem_append, List.mem_singleton] at hh'
        rcases hh' with hpre | rfl
        · exact hinv_4 h' hpre hlf'
        · exact absurd hlf' hcond_1
      rw [hnxt_eq] at *
      sep_exists (i + 1, adhCur, attCur,
        x.S.hOpp.getD h 0, x.S.hNode.getD (x.S.hOpp.getD h 0) 0,
        x.S.nIsLeaf.getD (x.S.hNode.getD (x.S.hOpp.getD h 0) 0) 0,
        te_r, head_r, len_r, c_r)
  · have hi_eq : i = hs.length := by
      by_contra hne
      have hlt : i < hs.length := by wr_omega
      rw [ite_eq_left hlt] at hcond
      have hmem : hs.getD i 0 ∈ hs := by
        rw [List.getD_eq_getElem hs 0 hlt]; exact List.getElem_mem hlt
      have := (hSLL.bounds _ hmem).1
      wr_omega
    subst hi_eq
    have hrest_full : ∀ h', h' ∉ hs → attCur.getD h' 0 = x.attHalf0.getD h' 0 := by
      simpa [List.take_length] using hinv_3
    have hatt_full : CombineHalfAttOk x.S x.tds x.t hs attCur := by
      simpa [List.take_length] using hinv_4
    sep_run
  · rw [hdrop0]; wr_omega
  · have hhead : x.S.nEdgeHead.getD x.t 0 = if 0 < hs.length then hs.getD 0 0 else 0 := by
      have key : ∀ l : List ℕ, l.headD 0 = if 0 < l.length then l.getD 0 0 else 0 := by
        intro l; cases l <;> simp
      rw [hSLL.head_eq]; exact key hs
    rw [hh]; exact hhead

/-! ## Processing one internal node (`combineQueryNode`) -/

/-- Run `cliqInit`, `combineMarkVerts`, `combineQueryHalfLoop`, and `combineClearVerts` for one
active internal node `t`, returning the updated tank bump pointer `hp + 2*kt + nt`. -/
wram_def combineQueryNode (cliqInitP markP halfLoopP clearP : ℕ)
    (nIsLeafP, nEdgeHeadP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
     aVertP, aNextP, gMarkP, adhBufP, attHalfP, dP, offT, t, hp) {
  nt := mem[dP]
  kt := mem[dP + 1]
  toP := mem[dP + 2]
  tbP := mem[dP + 3]
  boP := mem[dP + 4]
  bbP := mem[dP + 5]
  vMapP := mem[dP + 8]
  x := cliqInitP(toP, tbP, kt, boP, bbP, nt, hp)
  x := markP(vMapP, gMarkP, nt)
  h0 := mem[nEdgeHeadP + t]
  x := halfLoopP(nIsLeafP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
                 aVertP, aNextP, gMarkP, hp + kt + kt, hp, adhBufP, attHalfP, offT, h0)
  x := clearP(vMapP, gMarkP, nt)
  return hp + kt + kt + nt
}

/-- Input bundle for `combineQueryNode`. -/
structure CombineQueryNodeIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  t : ℕ
  adhBuf0 : List ℕ
  attHalf0 : List ℕ
  tankRem : ℕ

/-- Cost of `combineQueryNode` on one active internal node `t`. -/
def combineQueryNodeCost (S : SBDState) (T : TorsoTDData) (t : ℕ) : ℕ :=
  370 * T.tdSize + 140 * combineNodeHalfWork S (S.nodeHalfEdges t) + 320

/-- Address bounds for `combineQueryNode` on `S` and scratch buffers. -/
structure CombineQueryNodeAddrs (S : SBDState) (adhCap attCap : ℕ)
    (nLeafP nEdgeHeadP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP adhBufP attHalfP : ℕ)
    (w : ℕ) : Prop where
  nLeafP : nLeafP + S.capN < 2 ^ w
  nEdgeHeadP : nEdgeHeadP + S.capN < 2 ^ w
  teHeadP : teHeadP + S.capTE < 2 ^ w
  hOppP : hOppP + 2 * S.capTE < 2 ^ w
  hEdgeP : hEdgeP + 2 * S.capTE < 2 ^ w
  hNodeP : hNodeP + 2 * S.capTE < 2 ^ w
  hNextP : hNextP + 2 * S.capTE < 2 ^ w
  aVertP : aVertP + S.capA < 2 ^ w
  aNextP : aNextP + S.capA < 2 ^ w
  gMarkP : gMarkP + S.capVG < 2 ^ w
  adhBufP : adhBufP + adhCap < 2 ^ w
  attHalfP : attHalfP + attCap < 2 ^ w

def combineQueryNodeSpec (w : ℕ) : Spec CombineQueryNodeIn where
  pre := fun x args =>
    ⨆ (nLeafP : ℕ) (nEdgeHeadP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ)
      (hNodeP : ℕ) (hNextP : ℕ) (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ)
      (adhBufP : ℕ) (attHalfP : ℕ) (hp : ℕ),
    let T := x.tds x.t
    ⌜args = [nLeafP, nEdgeHeadP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, adhBufP, attHalfP, T.layout.descP,
             combineOffAt x.S x.tds x.t, x.t, hp] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      x.t ∈ combineIntNums x.S x.S.nodeNext ∧
      T.AddrsOk w ∧
      (∀ h ∈ x.S.nodeHalfEdges x.t, x.S.teAdhLen.getD (x.S.hEdge.getD h 0) 0 ≤ x.adhBuf0.length) ∧
      2 * x.S.teNext ≤ x.attHalf0.length ∧
      combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w ∧
      hp + T.cliqNeed < 2 ^ w ∧
      1 < 2 ^ w ∧
      CombineQueryNodeAddrs x.S x.adhBuf0.length x.attHalf0.length
        nLeafP nEdgeHeadP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP adhBufP attHalfP w⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list nEdgeHeadP x.S.nEdgeHead *
    Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP (List.replicate x.S.capVG 0) *
    Assn.list adhBufP x.adhBuf0 * Assn.list attHalfP x.attHalf0 *
    torsoTDAssn T * Assn.tank hp (T.cliqNeed + x.tankRem)
  post := fun x args r =>
    ⨆ (nLeafP : ℕ) (nEdgeHeadP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ)
      (hNodeP : ℕ) (hNextP : ℕ) (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ)
      (adhBufP : ℕ) (attHalfP : ℕ) (hp : ℕ)
      (adhBuf' : List ℕ) (attHalf' : List ℕ) (used : List ℕ),
    let T := x.tds x.t
    ⌜args = [nLeafP, nEdgeHeadP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, adhBufP, attHalfP, T.layout.descP,
             combineOffAt x.S x.tds x.t, x.t, hp] ∧
      r = hp + T.cliqNeed ∧
      adhBuf'.length = x.adhBuf0.length ∧
      attHalf'.length = x.attHalf0.length ∧
      used.length = T.cliqNeed ∧
      (∀ h, h ∉ x.S.nodeHalfEdges x.t → attHalf'.getD h 0 = x.attHalf0.getD h 0) ∧
      CombineHalfAttOk x.S x.tds x.t (x.S.nodeHalfEdges x.t) attHalf'⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list nEdgeHeadP x.S.nEdgeHead *
    Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP (List.replicate x.S.capVG 0) *
    Assn.list adhBufP adhBuf' * Assn.list attHalfP attHalf' *
    torsoTDAssn T * Assn.list hp used * Assn.tank (hp + T.cliqNeed) x.tankRem

theorem combineQueryNode_meets {w : ℕ} {p : Program} {f cliqInitP markP halfLoopP clearP : ℕ}
    (hp : p.procs[f]? = some (combineQueryNode cliqInitP markP halfLoopP clearP))
    (hinit : Meets w p cliqInitP ((cliqInitSpec w).withCost fun x _ =>
      cliqInitCost x.G.n x.D.k (start (cliqBags x.D) x.D.k)))
    (hmark : Meets w p markP ((combineMarkVertsSpec w).withCost fun x _ => 40 * x.1.length + 25))
    (hloop : Meets w p halfLoopP ((combineQueryHalfSpec w).withCost fun x _ =>
      140 * combineNodeHalfWork x.S (x.S.nodeHalfEdges x.t) + 30))
    (hclear : Meets w p clearP ((combineClearVertsSpec w).withCost fun x _ => 40 * x.1.length + 25)) :
    Meets w p f ((combineQueryNodeSpec w).withCost fun x _ =>
      combineQueryNodeCost x.S (x.tds x.t) x.t) := by
  sep_enter x with hPre ht_mem hTAd hadhCap hattCap hOffW hHpW h1W hAddrs
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  obtain ⟨ht_cap, ht_act, hPt_val, hvMap_len, hverts, hinj, hadj_iso, hDt_lean, hTadj⟩ :=
    hPre.hTorso x.t ht_mem
  wr_set T := x.tds x.t
  have hvMap_lt : ∀ u < T.vMap.length, T.vMap.getD u 0 < x.S.capVG := by
    intro u hu
    rw [hvMap_len] at hu
    have hm : T.vMap.getD u 0 ∈ (hV.toSBD.torso ⟨x.t, ht_cap, ht_act⟩).verts := by
      rw [← hverts]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu)
    obtain ⟨s, _, hvs⟩ := HGraph.mem_verts.mp hm
    have hmG : T.vMap.getD u 0 ∈ x.G.verts := x.G.bd_subset_verts _ hvs
    rw [← hPre.hPG_verts, Finset.mem_range] at hmG
    exact lt_of_lt_of_le hmG hPre.hcapVG
  have hcliq_eq : T.cliqNeed = T.Dt.k + T.Dt.k + T.Pt.n := rfl
  have hhp_eq : hp_1 + T.Dt.k + T.Dt.k + T.Pt.n = hp_1 + T.cliqNeed := by wr_omega
  have htank_eq : T.cliqNeed + x.tankRem = T.Dt.k + T.Dt.k + T.Pt.n + x.tankRem := by wr_omega
  sep_apply torsoTDAssn_unfold T
  sep_apply torsoTD_descList_eq T.layout T.Pt.n T.Dt.k T.Dt.treeEdges.length
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst_vars
  -- Call `cliqInit`
  rw [htank_eq]
  have hDt_td : T.Dt.IsTreeDecomposition T.Pt := hDt_lean.1
  have hHp_cliq : hp_1 + T.Dt.k + T.Dt.k + T.Pt.n < 2 ^ w := by wr_omega
  let cliqIn : CliqInitIn := { G := T.Pt, D := T.Dt, Tadj := T.Tadj, r := x.tankRem }
  sep_step from cliqIn with hR hCliq
  -- Call `combineMarkVerts`
  have hvMapP_w : T.layout.vMapP + T.vMap.length < 2 ^ w := hTAd.vMapP
  have hgMarkP_w : gMarkP + x.S.capVG < 2 ^ w := hAddrs.gMarkP
  rw [← hvMap_len]
  sep_step from (T.vMap, x.S.capVG)
  -- Read `h0 := mem[nEdgeHeadP + t]`
  have ht_head_lt : x.t < x.S.nEdgeHead.length := by rw [hSV.len_nEdgeHead]; exact ht_cap
  have hh0_eq : x.S.nEdgeHead[x.t]'ht_head_lt = x.S.nEdgeHead.getD x.t 0 :=
    (List.getD_eq_getElem _ 0 ht_head_lt).symm
  sep_step
  rw [hh0_eq] at hh0; subst hh0
  -- Call `combineQueryHalfLoop`
  have hord_len : ord.length = T.Dt.k := hR.ord_len
  have htop_len : top.length = T.Pt.n := hCliq.len_top
  have hHalfAddrs : CombineQueryHalfAddrs x.S ord.length top.length x.adhBuf0.length x.attHalf0.length
      nLeafP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP
      (hp_1 + T.Dt.k + T.Dt.k) hp_1 adhBufP attHalfP w :=
    { nLeafP := hAddrs.nLeafP, teHeadP := hAddrs.teHeadP, hOppP := hAddrs.hOppP,
      hEdgeP := hAddrs.hEdgeP, hNodeP := hAddrs.hNodeP, hNextP := hAddrs.hNextP,
      aVertP := hAddrs.aVertP, aNextP := hAddrs.aNextP, gMarkP := hAddrs.gMarkP,
      topP := by rw [htop_len]; wr_omega, ordP := by rw [hord_len]; wr_omega,
      adhBufP := hAddrs.adhBufP, attHalfP := hAddrs.attHalfP }
  let halfIn : CombineQueryHalfIn :=
    { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds, t := x.t,
      ord := ord, top := top, adhBuf0 := x.adhBuf0, attHalf0 := x.attHalf0 }
  sep_step from halfIn with hadh_l hatt_l hrest hatt_ok
  -- Call `combineClearVerts`
  sep_step from (T.vMap, x.S.capVG)
  -- Merge `ord ++ par ++ top` into one `Assn.list hp_1 (ord ++ par ++ top)` of length `T.cliqNeed`.
  have hpar_len : par.length = T.Dt.k := hR.par_len
  have hmerge : Assn.list hp_1 ord * Assn.list (hp_1 + T.Dt.k) par *
      Assn.list (hp_1 + T.Dt.k + T.Dt.k) top = Assn.list hp_1 (ord ++ par ++ top) := by
    rw [Assn.list_append, Assn.list_append, List.length_append, hord_len, hpar_len]
    simp only [Nat.add_assoc, mul_assoc]
  sep_apply hmerge
  sep_apply (torsoTD_descList_eq T.layout T.Pt.n T.Dt.k T.Dt.treeEdges.length).symm
  sep_apply (torsoTDAssn_unfold T).symm
  dsimp only [cliqIn, halfIn] at *
  rw [hvMap_len, hhp_eq]
  have hused_len : (ord ++ par ++ top).length = T.cliqNeed := by
    simp only [List.length_append, hord_len, hpar_len, htop_len, TorsoTDData.cliqNeed]
  sep_run
  simp only [combineQueryNodeCost, cliqInitCost, TorsoTDData.tdSize]; wr_omega

/-! ## Outer Phase 2 loop over all active internal nodes (`combineAttachLoop`) -/

/-- Loop over `t = 0 .. nodeNext - 1`, calling `combineQueryNode` on every active internal node `t`
to populate `attHalf` for all internal half-edges. -/
wram_def combineAttachLoop (queryNodeP : ℕ)
    (nActiveP, nIsLeafP, nEdgeHeadP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
     aVertP, aNextP, gMarkP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, nodeNext) {
  hp := tankP
  t := 0
  while t < nodeNext {
    act := mem[nActiveP + t]
    if act == 1 {
      lf := mem[nIsLeafP + t]
      if lf == 0 {
        dP := mem[tdDescP + t]
        offT := mem[nodeOffP + t]
        hp := queryNodeP(nIsLeafP, nEdgeHeadP, teAdhHeadP, hOppP, hEdgeP, hNodeP, hNextP,
                         aVertP, aNextP, gMarkP, adhBufP, attHalfP, dP, offT, t, hp)
      }
    }
    t := t + 1
  }
  return hp
}

/-- Input bundle for `combineAttachLoop`. -/
structure CombineAttachLoopIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  nodeOff : List ℕ
  adhBuf0 : List ℕ
  attHalf0 : List ℕ
  tankRem : ℕ

/-- Total work of `combineAttachLoop`. -/
def combineAttachLoopCost (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  370 * combineIntSum S (fun t => (tds t).tdSize) S.nodeNext +
  140 * combineIntSum S (fun t => combineNodeHalfWork S (S.nodeHalfEdges t)) S.nodeNext +
  420 * S.nodeNext + 30

/-- Once every active internal node `t < S.nodeNext` satisfies `CombineHalfAttOk`, the full
`CombineAttOk S tds attHalf` holds on every internal tree edge! -/
lemma combineAttOk_of_all_nodes {G : HGraph ℕ ℕ} {S : SBDState} {tds : ℕ → TorsoTDData}
    {attHalf : List ℕ} (hV : S.Valid G)
    (hall : ∀ t < S.nodeNext, combineIsInt S t = true →
      CombineHalfAttOk S tds t (S.nodeHalfEdges t) attHalf) :
    CombineAttOk S tds attHalf := by
  intro te hte
  have hte' := (mem_combineIntTENums S).mp hte
  have hact : S.isActiveTE te := ⟨hte'.2.1, hte'.1, hte'.2.2.1⟩
  obtain ⟨hu_lt, hu_act, hv_lt, hv_act, huv_ne, hopp0, hopp1, hedge0, hedge1⟩ := hV.te_valid te hact
  wr_set x := S.hNode.getD (2 * te) 0
  wr_set y := S.hNode.getD (2 * te + 1) 0
  have hx_int : combineIsInt S x = true := (combineIsInt_eq_true S x).mpr ⟨hu_act, hte'.2.2.2.1⟩
  have hy_int : combineIsInt S y = true := (combineIsInt_eq_true S y).mpr ⟨hv_act, hte'.2.2.2.2⟩
  have hx_cap : x < S.capN := lt_of_lt_of_le hu_lt hV.nodeNext_le
  have hy_cap : y < S.capN := lt_of_lt_of_le hv_lt hV.nodeNext_le
  have h2te_mem : 2 * te ∈ S.nodeHalfEdges x :=
    ((hV.node_dll x hx_cap hu_act).2.2.1 (2 * te)).mpr
      ⟨⟨hedge0.symm ▸ hact, Or.inl (by rw [hedge0])⟩, rfl⟩
  have h2te1_mem : 2 * te + 1 ∈ S.nodeHalfEdges y :=
    ((hV.node_dll y hy_cap hv_act).2.2.1 (2 * te + 1)).mpr
      ⟨⟨hedge1.symm ▸ hact, Or.inr (by rw [hedge1])⟩, rfl⟩
  have h1 := hall x hu_lt hx_int (2 * te) h2te_mem (by rw [hopp0]; exact hte'.2.2.2.2)
  have h2 := hall y hv_lt hy_int (2 * te + 1) h2te1_mem (by rw [hopp1]; exact hte'.2.2.2.1)
  rw [hedge0] at h1
  rw [hedge1] at h2
  exact ⟨h1, h2⟩

def combineAttachLoopSpec (w : ℕ) : Spec CombineAttachLoopIn where
  pre := fun x args =>
    ⨆ (nActP : ℕ) (nLeafP : ℕ) (nEdgeHeadP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ)
      (hNodeP : ℕ) (hNextP : ℕ) (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ)
      (tdDescP : ℕ) (nodeOffP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ) (tankP : ℕ),
    ⌜args = [nActP, nLeafP, nEdgeHeadP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, x.S.nodeNext] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → (x.tds t).AddrsOk w) ∧
      x.S.nodeNext ≤ x.nodeOff.length ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → x.nodeOff.getD t 0 = combineOffAt x.S x.tds t) ∧
      (∀ te, x.S.isActiveTE te → x.S.teAdhLen.getD te 0 ≤ x.adhBuf0.length) ∧
      2 * x.S.teNext ≤ x.attHalf0.length ∧
      combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w ∧
      tankP + combineCliqTankNeed x.S x.tds x.S.nodeNext < 2 ^ w ∧
      1 < 2 ^ w ∧
      nActP + x.S.capN < 2 ^ w ∧ tdDescP + x.S.nodeNext < 2 ^ w ∧
      nodeOffP + x.nodeOff.length < 2 ^ w ∧
      CombineQueryNodeAddrs x.S x.adhBuf0.length x.attHalf0.length
        nLeafP nEdgeHeadP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP adhBufP attHalfP w⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list nEdgeHeadP x.S.nEdgeHead * Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP (List.replicate x.S.capVG 0) *
    Assn.list tdDescP (combineTDDescList x.S x.tds) *
    Assn.list nodeOffP x.nodeOff *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list adhBufP x.adhBuf0 * Assn.list attHalfP x.attHalf0 *
    Assn.tank tankP (combineCliqTankNeed x.S x.tds x.S.nodeNext + x.tankRem)
  post := fun x args r =>
    ⨆ (nActP : ℕ) (nLeafP : ℕ) (nEdgeHeadP : ℕ) (teHeadP : ℕ) (hOppP : ℕ) (hEdgeP : ℕ)
      (hNodeP : ℕ) (hNextP : ℕ) (aVertP : ℕ) (aNextP : ℕ) (gMarkP : ℕ)
      (tdDescP : ℕ) (nodeOffP : ℕ) (adhBufP : ℕ) (attHalfP : ℕ) (tankP : ℕ)
      (adhBuf' : List ℕ) (attHalf' : List ℕ) (usedTank : List ℕ),
    ⌜args = [nActP, nLeafP, nEdgeHeadP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
             aVertP, aNextP, gMarkP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, x.S.nodeNext] ∧
      r = tankP + combineCliqTankNeed x.S x.tds x.S.nodeNext ∧
      adhBuf'.length = x.adhBuf0.length ∧
      attHalf'.length = x.attHalf0.length ∧
      usedTank.length = combineCliqTankNeed x.S x.tds x.S.nodeNext ∧
      CombineAttOk x.S x.tds attHalf'⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list nEdgeHeadP x.S.nEdgeHead * Assn.list teHeadP x.S.teAdhHead *
    Assn.list hOppP x.S.hOpp * Assn.list hEdgeP x.S.hEdge *
    Assn.list hNodeP x.S.hNode * Assn.list hNextP x.S.hNext *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list gMarkP (List.replicate x.S.capVG 0) *
    Assn.list tdDescP (combineTDDescList x.S x.tds) *
    Assn.list nodeOffP x.nodeOff *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list adhBufP adhBuf' * Assn.list attHalfP attHalf' *
    Assn.list tankP usedTank *
    Assn.tank (tankP + combineCliqTankNeed x.S x.tds x.S.nodeNext) x.tankRem

theorem combineAttachLoop_meets {w : ℕ} {p : Program} {f queryNodeP : ℕ}
    (hp : p.procs[f]? = some (combineAttachLoop queryNodeP))
    (hqn : Meets w p queryNodeP ((combineQueryNodeSpec w).withCost fun x _ =>
      combineQueryNodeCost x.S (x.tds x.t) x.t)) :
    Meets w p f ((combineAttachLoopSpec w).withCost fun x _ =>
      combineAttachLoopCost x.S x.tds) := by
  sep_enter x with hPre hTAd hoffLen hoffEq hadhCap hattCap hOffW hTankW h1W hActP hTdP hOffP hAddrs
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  wr_set totTD := combineIntSum x.S (fun t => (x.tds t).tdSize) x.S.nodeNext
  wr_set totHW := combineIntSum x.S (fun t => combineNodeHalfWork x.S (x.S.nodeHalfEdges t)) x.S.nodeNext
  wr_set totTank := combineCliqTankNeed x.S x.tds x.S.nodeNext
  sep_step; sep_step
  have htank_nil : Assn.tank tankP (totTank + x.tankRem) =
      Assn.list tankP ([] : List ℕ) * Assn.tank tankP (totTank + x.tankRem) := (one_mul _).symm
  sep_apply htank_nil
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nActP, nLeafP, nEdgeHeadP, teHeadP, hOppP, hEdgeP, hNodeP, hNextP,
       aVertP, aNextP, gMarkP, tdDescP, nodeOffP, adhBufP, attHalfP, tankP, x.S.nodeNext,
       tankP + combineCliqTankNeed x.S x.tds q.1, q.1,
       q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      q.1 ≤ x.S.nodeNext ∧
        q.2.1.length = x.adhBuf0.length ∧
        q.2.2.1.length = x.attHalf0.length ∧
        q.2.2.2.1.length = combineCliqTankNeed x.S x.tds q.1 ∧
        (∀ t' < q.1, combineIsInt x.S t' = true →
          CombineHalfAttOk x.S x.tds t' (x.S.nodeHalfEdges t') q.2.2.1),
      370 * (totTD - combineIntSum x.S (fun t => (x.tds t).tdSize) q.1) +
      140 * (totHW - combineIntSum x.S (fun t => combineNodeHalfWork x.S (x.S.nodeHalfEdges t)) q.1) +
      420 * (x.S.nodeNext - q.1) + 15,
      [Assn.list nActP x.S.nActive, Assn.list nLeafP x.S.nIsLeaf,
       Assn.list nEdgeHeadP x.S.nEdgeHead, Assn.list teHeadP x.S.teAdhHead,
       Assn.list hOppP x.S.hOpp, Assn.list hEdgeP x.S.hEdge,
       Assn.list hNodeP x.S.hNode, Assn.list hNextP x.S.hNext,
       Assn.list aVertP x.S.aVert, Assn.list aNextP x.S.aNext,
       Assn.list gMarkP (List.replicate x.S.capVG 0),
       Assn.list tdDescP (combineTDDescList x.S x.tds),
       Assn.list nodeOffP x.nodeOff,
       torsoTDPrefixAssn x.S x.tds x.S.nodeNext,
       Assn.list adhBufP q.2.1, Assn.list attHalfP q.2.2.1,
       Assn.list tankP q.2.2.2.1,
       Assn.tank (tankP + combineCliqTankNeed x.S x.tds q.1)
         (totTank - combineCliqTankNeed x.S x.tds q.1 + x.tankRem)]⟩ : SInv))
    (fun q => x.S.nodeNext - q.1)
    from (0, x.adhBuf0, x.attHalf0, [], 0, 0, 0, 0)
    with ⟨t, adhCur, attCur, usedCur, act_r, lf_r, dP_r, offT_r⟩
  · have ht_cap : t < x.S.capN := lt_of_lt_of_le hcond hV.nodeNext_le
    have hact_len : t < x.S.nActive.length := by rw [hSV.len_nActive]; exact ht_cap
    have hlf_len : t < x.S.nIsLeaf.length := by rw [hSV.len_nIsLeaf]; exact ht_cap
    have htd_len : t < (combineTDDescList x.S x.tds).length := by simp [combineTDDescList, hcond]
    have hoff_l : t < x.nodeOff.length := by wr_omega
    sep_step -- act := mem[nActP + t]
    rw [← List.getD_eq_getElem x.S.nActive 0 hact_len] at hact; subst hact
    sep_step -- if act == 1
    · have hact1 : x.S.nActive.getD t 0 = 1 := hcond_1
      sep_step; sep_step -- seq_assoc; lf := mem[nLeafP + t]
      rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hlf_len] at hlf; subst hlf
      sep_step -- if lf == 0
      · have hlf0 : x.S.nIsLeaf.getD t 0 = 0 := hcond_2
        have hint : combineIsInt x.S t = true := (combineIsInt_eq_true x.S t).mpr ⟨hact1, hlf0⟩
        have ht_mem : t ∈ combineIntNums x.S x.S.nodeNext := (mem_combineIntNums x.S).mpr ⟨hcond, hact1, hlf0⟩
        have hsucc_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t + (x.tds t).tdSize := by
          rw [combineIntSum_succ, ite_eq_left hint]
        have hsucc_hw : combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) (t + 1) =
            combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) t +
            combineNodeHalfWork x.S (x.S.nodeHalfEdges t) := by
          rw [combineIntSum_succ, ite_eq_left hint]
        have hsucc_tank : combineCliqTankNeed x.S x.tds (t + 1) =
            combineCliqTankNeed x.S x.tds t + (x.tds t).cliqNeed := by
          unfold combineCliqTankNeed; rw [combineIntSum_succ, ite_eq_left hint]
        have hle_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) ≤ totTD :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_hw : combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) (t + 1) ≤ totHW :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_tank : combineCliqTankNeed x.S x.tds (t + 1) ≤ totTank :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hrem_eq : totTank - combineCliqTankNeed x.S x.tds t + x.tankRem =
            (x.tds t).cliqNeed + (totTank - combineCliqTankNeed x.S x.tds (t + 1) + x.tankRem) := by wr_omega
        have hdP_val : (combineTDDescList x.S x.tds)[t]'htd_len = (x.tds t).layout.descP := by
          simp [combineTDDescList]
        have hoff_val : x.nodeOff[t]'hoff_l = combineOffAt x.S x.tds t := by
          rw [← List.getD_eq_getElem x.nodeOff 0 hoff_l]; exact hoffEq t hcond hint
        sep_step; sep_step -- seq_assoc; dP := mem[tdDescP + t]
        rw [hdP_val] at hdP; subst hdP
        sep_step; sep_step -- seq_assoc; offT := mem[nodeOffP + t]
        rw [hoff_val] at hoffT; subst hoffT
        sep_apply torsoTDPrefixAssn_split x.S x.tds hcond hint
        rw [hrem_eq]
        have hTAdt : (x.tds t).AddrsOk w := hTAd t hcond hint
        have hadhCap_t : ∀ h ∈ x.S.nodeHalfEdges t, x.S.teAdhLen.getD (x.S.hEdge.getD h 0) 0 ≤ adhCur.length :=
          fun h hh => by rw [hinv_1]; exact hadhCap _ (((hV.node_dll t ht_cap hact1).2.2.1 h).mp hh).1.1
        have hattCap_t : 2 * x.S.teNext ≤ attCur.length := by wr_omega
        have hHp_t : tankP + combineCliqTankNeed x.S x.tds t + (x.tds t).cliqNeed < 2 ^ w := by wr_omega
        have hQNAddrs : CombineQueryNodeAddrs x.S adhCur.length attCur.length
            nLeafP nEdgeHeadP teHeadP hOppP hEdgeP hNodeP hNextP aVertP aNextP gMarkP adhBufP attHalfP w :=
          { nLeafP := hAddrs.nLeafP, nEdgeHeadP := hAddrs.nEdgeHeadP, teHeadP := hAddrs.teHeadP,
            hOppP := hAddrs.hOppP, hEdgeP := hAddrs.hEdgeP, hNodeP := hAddrs.hNodeP,
            hNextP := hAddrs.hNextP, aVertP := hAddrs.aVertP, aNextP := hAddrs.aNextP,
            gMarkP := hAddrs.gMarkP, adhBufP := by rw [hinv_1]; exact hAddrs.adhBufP,
            attHalfP := by rw [hinv_2]; exact hAddrs.attHalfP }
        let qnIn : CombineQueryNodeIn :=
          { G := x.G, PG := x.PG, k := x.k, S := x.S, tds := x.tds, t := t,
            adhBuf0 := adhCur, attHalf0 := attCur,
            tankRem := totTank - combineCliqTankNeed x.S x.tds (t + 1) + x.tankRem }
        sep_step from qnIn with hadh_l' hatt_l' hused_l' hrest' hatt_t' hhp_res
        dsimp only [qnIn] at hhp_res hadh_l' hatt_l' hused_l' hrest' hatt_t' ⊢
        sep_apply (torsoTDPrefixAssn_split x.S x.tds hcond hint).symm
        -- Merge `usedCur ++ used` into `Assn.list tankP (usedCur ++ used)`.
        have hmerge : Assn.list tankP usedCur *
            Assn.list (tankP + combineCliqTankNeed x.S x.tds t) used =
            Assn.list tankP (usedCur ++ used) := by
          rw [Assn.list_append, hinv_3]
        sep_apply hmerge
        have hhp_next : tankP + combineCliqTankNeed x.S x.tds t + (x.tds t).cliqNeed =
            tankP + combineCliqTankNeed x.S x.tds (t + 1) := by wr_omega
        rw [hhp_next] at hhp_res ⊢
        subst hhp_res
        have hall_next : ∀ t' < t + 1, combineIsInt x.S t' = true →
            CombineHalfAttOk x.S x.tds t' (x.S.nodeHalfEdges t') attHalf' := by
          intro t' ht' hint'
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | rfl
          · intro h hh hlf_opp
            have ht'_cap : t' < x.S.capN := lt_of_lt_of_le (by wr_omega) hV.nodeNext_le
            have ht'_act : x.S.nActive.getD t' 0 = 1 := ((combineIsInt_eq_true x.S t').mp hint').1
            have hh_node_t' : x.S.hNode.getD h 0 = t' :=
              (((hV.node_dll t' ht'_cap ht'_act).2.2.1 h).mp hh).2
            have hh_not_t : h ∉ x.S.nodeHalfEdges t := fun hh_in_t => by
              have := (((hV.node_dll t ht_cap hact1).2.2.1 h).mp hh_in_t).2
              wr_omega
            obtain ⟨c, hc_lt, hc_eq, hc_bag⟩ := hinv_4 t' hlt' hint' h hh hlf_opp
            exact ⟨c, hc_lt, by rw [hrest' h hh_not_t]; exact hc_eq, hc_bag⟩
          · exact hatt_t'
        have hused_len_next : (usedCur ++ used).length = combineCliqTankNeed x.S x.tds (t + 1) := by
          simp [hinv_3, hused_l', hsucc_tank]
        sep_run
        · simp only [combineQueryNodeCost]; wr_omega
      · -- Leaf node: skip
        have hlf_ne : x.S.nIsLeaf.getD t 0 ≠ 0 := hcond_2
        have hnint : combineIsInt x.S t ≠ true := by
          rw [ne_eq, combineIsInt_eq_true]; exact fun h => hlf_ne h.2
        have hsucc_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
          rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have hsucc_hw : combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) (t + 1) =
            combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) t := by
          rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have hsucc_tank : combineCliqTankNeed x.S x.tds (t + 1) = combineCliqTankNeed x.S x.tds t := by
          unfold combineCliqTankNeed; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have hall_next : ∀ t' < t + 1, combineIsInt x.S t' = true →
            CombineHalfAttOk x.S x.tds t' (x.S.nodeHalfEdges t') attCur := by
          intro t' ht' hint'
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | rfl
          · exact hinv_4 t' hlt' hint'
          · exact absurd hint' hnint
        rw [← hsucc_td, ← hsucc_hw, ← hsucc_tank]
        sep_run
    · -- Inactive node: skip
      have hact_ne : x.S.nActive.getD t 0 ≠ 1 := hcond_1
      have hnint : combineIsInt x.S t ≠ true := by
        rw [ne_eq, combineIsInt_eq_true]; exact fun h => hact_ne h.1
      have hsucc_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
          combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
        rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have hsucc_hw : combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) (t + 1) =
          combineIntSum x.S (fun u => combineNodeHalfWork x.S (x.S.nodeHalfEdges u)) t := by
        rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have hsucc_tank : combineCliqTankNeed x.S x.tds (t + 1) = combineCliqTankNeed x.S x.tds t := by
        unfold combineCliqTankNeed; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have hall_next : ∀ t' < t + 1, combineIsInt x.S t' = true →
          CombineHalfAttOk x.S x.tds t' (x.S.nodeHalfEdges t') attCur := by
        intro t' ht' hint'
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | rfl
        · exact hinv_4 t' hlt' hint'
        · exact absurd hint' hnint
      rw [← hsucc_td, ← hsucc_hw, ← hsucc_tank]
      sep_run
  · have ht_eq : t = x.S.nodeNext := by wr_omega
    subst ht_eq
    have hsub0 : totTank - combineCliqTankNeed x.S x.tds x.S.nodeNext + x.tankRem = x.tankRem := by
      dsimp only [totTank]; wr_omega
    rw [hsub0]
    sep_run
    exact combineAttOk_of_all_nodes hV hinv_4
  · simp only [combineCliqTankNeed, combineIntSum_zero, Nat.add_zero, Nat.sub_zero,
      combineAttachLoopCost]
    sep_entail

end MinorDecomp
