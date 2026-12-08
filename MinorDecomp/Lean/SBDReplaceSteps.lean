module

public import MinorDecomp.Lean.SBDReplaceOneEdgeHG
import MinorDecomp.Wram.FastArithHook

/-!
# Copying the internal tree edges of `𝒯_t` (Korhonen, Lemma 8.5)

Part of the program of Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`):
`sbdCopyIntEdges` copies every active internal tree edge of the store `St` of `𝒯_t` into `S` by
calling `sbdCopyOneIntEdge` (`SBDReplaceOneEdge.lean`), in time
`O(St.teNext + Σ_{te internal} (|adh(te)| + 1) + 1)`. The leaf rewiring and the parent
recomputation are in `SBDReplaceRewire.lean` and `SBDReplaceBfs.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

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


/-! ## Helper 5b: `sbdCopyIntEdges` (`O(St.teNext + ∑_{te int} |adh(te)| + 1)`) -/

/-- Copy every active internal tree edge `te ∈ [1, St.teNext)` of `St` into `S`, calling
`copyOneP` on each internal edge. -/
wram_def sbdCopyIntEdges (copyOneP : ℕ) (sbdDescP, stDescP, nodeMapP, vOff) {
  stHdrP := mem[stDescP]
  stLeafP := mem[stDescP + 3]
  stTeActP := mem[stDescP + 9]
  stHNodeP := mem[stDescP + 12]
  stTeNext := mem[stHdrP + 1]
  te := 1
  while te < stTeNext {
    act := mem[stTeActP + te]
    if act == 1 {
      u := mem[stHNodeP + te + te]
      v := mem[stHNodeP + te + te + 1]
      lu := mem[stLeafP + u]
      lv := mem[stLeafP + v]
      if lu == 0 {
        if lv == 0 {
          uNew := mem[nodeMapP + u]
          vNew := mem[nodeMapP + v]
          x := copyOneP(sbdDescP, stDescP, te, uNew, vNew, vOff)
        }
      }
    }
    te := te + 1
  }
  return 0
}

/-- Input bundle for `sbdCopyIntEdgesSpec`. -/
structure CopyIntEdgesIn where
  L : SBDLayout
  Lt : SBDLayout
  S0 : SBDState
  St : SBDState
  G_t : HGraph ℕ ℕ
  nodeMap : List ℕ
  vOff : ℕ

/-- Prefix invariant / post-relation for `sbdCopyIntEdges` after scanning `te ∈ [1, k)`. -/
structure CopyIntEdgesRel (I : CopyIntEdgesIn) (k : ℕ) (S : SBDState) : Prop where
  structV : S.StructValid
  caps : S.capN = I.S0.capN ∧ S.capTE = I.S0.capTE ∧ S.capA = I.S0.capA ∧
    S.capVG = I.S0.capVG ∧ S.hg.capV = I.S0.hg.capV ∧ S.hg.capE = I.S0.hg.capE ∧
    S.hg.capI = I.S0.hg.capI
  hdr : S.nodeNext = I.S0.nodeNext ∧
    S.teNext = I.S0.teNext + countIntEdges I.St k ∧
    S.adhNext = I.S0.adhNext + sumIntEdgeAdh I.St k ∧
    S.vNext = I.S0.vNext ∧ S.root = I.S0.root
  nodes_pres : S.nActive = I.S0.nActive ∧ S.nIsLeaf = I.S0.nIsLeaf ∧
    S.nLeafEdge = I.S0.nLeafEdge ∧ S.nDeg = I.S0.nDeg ∧ S.nSize = I.S0.nSize ∧
    S.nParEdge = I.S0.nParEdge ∧ S.vGlob = I.S0.vGlob ∧ S.gMark = I.S0.gMark
  hg_cnt : S.hg.edgeNext = I.S0.hg.edgeNext + 2 * countIntEdges I.St k ∧
    S.hg.incNext = I.S0.hg.incNext + 2 * sumIntEdgeAdh I.St k ∧
    S.hg.numEdges = I.S0.hg.numEdges + 2 * countIntEdges I.St k ∧
    S.hg.totalInc = I.S0.hg.totalInc + 2 * sumIntEdgeAdh I.St k ∧
    ∀ lv < I.S0.hg.capV, S.hg.vDeg.getD lv 0 ≤ I.S0.hg.vDeg.getD lv 0 + 2 * countIntEdges I.St k
  old_te_pres : ∀ te < I.S0.teNext,
    S.teActive.getD te 0 = I.S0.teActive.getD te 0 ∧
    S.teAdhHead.getD te 0 = I.S0.teAdhHead.getD te 0 ∧
    S.teAdhLen.getD te 0 = I.S0.teAdhLen.getD te 0 ∧
    S.hNode.getD (2 * te) 0 = I.S0.hNode.getD (2 * te) 0 ∧
    S.hNode.getD (2 * te + 1) 0 = I.S0.hNode.getD (2 * te + 1) 0 ∧
    S.hOpp.getD (2 * te) 0 = I.S0.hOpp.getD (2 * te) 0 ∧
    S.hOpp.getD (2 * te + 1) 0 = I.S0.hOpp.getD (2 * te + 1) 0 ∧
    S.hEdge.getD (2 * te) 0 = I.S0.hEdge.getD (2 * te) 0 ∧
    S.hEdge.getD (2 * te + 1) 0 = I.S0.hEdge.getD (2 * te + 1) 0 ∧
    S.hTorsoE.getD (2 * te) 0 = I.S0.hTorsoE.getD (2 * te) 0 ∧
    S.hTorsoE.getD (2 * te + 1) 0 = I.S0.hTorsoE.getD (2 * te + 1) 0
  old_adh_pres : ∀ s < I.S0.adhNext,
    S.aVert.getD s 0 = I.S0.aVert.getD s 0 ∧ S.aNext.getD s 0 = I.S0.aNext.getD s 0
  old_dll_pres : ∀ y < I.S0.capN, (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 →
      I.St.nIsLeaf.getD x 0 = 0 → y ≠ I.nodeMap.getD x 0) →
    S.nEdgeHead.getD y 0 = I.S0.nEdgeHead.getD y 0
  old_hpn_pres : ∀ h < 2 * I.S0.teNext,
    S.hPrev.getD h 0 = I.S0.hPrev.getD h 0 ∧ S.hNext.getD h 0 = I.S0.hNext.getD h 0
  old_hg_pres : ∀ e < I.S0.hg.edgeNext,
    (e ∈ S.hg.toHGraph.edges ↔ e ∈ I.S0.hg.toHGraph.edges) ∧
    S.hg.toHGraph.inc e = I.S0.hg.toHGraph.inc e ∧
    S.eToH.getD e 0 = I.S0.eToH.getD e 0
  copied_te : ∀ te < k, isIntTE I.St te →
    let te' := I.S0.teNext + countIntEdges I.St te
    let he0' := I.S0.hg.edgeNext + 2 * countIntEdges I.St te
    let he1' := he0' + 1
    S.teActive.getD te' 0 = 1 ∧
    S.hNode.getD (2 * te') 0 = I.nodeMap.getD (I.St.hNode.getD (2 * te) 0) 0 ∧
    S.hNode.getD (2 * te' + 1) 0 = I.nodeMap.getD (I.St.hNode.getD (2 * te + 1) 0) 0 ∧
    S.hOpp.getD (2 * te') 0 = 2 * te' + 1 ∧ S.hOpp.getD (2 * te' + 1) 0 = 2 * te' ∧
    S.hEdge.getD (2 * te') 0 = te' ∧ S.hEdge.getD (2 * te' + 1) 0 = te' ∧
    S.teAdhLen.getD te' 0 = I.St.teAdhLen.getD te 0 ∧
    (∃ dstSlots, ValidSLL (S.teAdhHead.getD te' 0) S.aNext S.adhNext dstSlots ∧
      dstSlots.length = I.St.teAdhLen.getD te 0 ∧
      dstSlots.map (fun s => S.aVert.getD s 0) =
        ((I.St.teAdhSlots te).map fun s => I.S0.vGlob.getD (I.St.aVert.getD s 0) 0).reverse) ∧
    he0' ∈ S.hg.toHGraph.edges ∧ he1' ∈ S.hg.toHGraph.edges ∧
    S.hTorsoE.getD (2 * te') 0 = he0' ∧ S.hTorsoE.getD (2 * te' + 1) 0 = he1' ∧
    S.eToH.getD he0' 0 = 2 * te' ∧ S.eToH.getD he1' 0 = 2 * te' + 1 ∧
    S.hg.toHGraph.inc he0' = (I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te) 0)).image (· + I.vOff) ∧
    S.hg.toHGraph.inc he1' = (I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te + 1) 0)).image (· + I.vOff)
  new_hg_edges : ∀ e ∈ S.hg.toHGraph.edges,
    e ∈ I.S0.hg.toHGraph.edges ∨
    ∃ te < k, isIntTE I.St te ∧
      (e = I.S0.hg.edgeNext + 2 * countIntEdges I.St te ∨
       e = I.S0.hg.edgeNext + 2 * countIntEdges I.St te + 1)
  new_dll : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
    ∃ slots : List ℕ,
      ValidDLL (S.nEdgeHead.getD (I.nodeMap.getD x 0) 0) S.hPrev S.hNext (2 * S.teNext) slots ∧
      (∀ h ∈ slots, 2 * I.S0.teNext ≤ h ∧ h < 2 * S.teNext) ∧
      ∀ h, h ∈ slots ↔
        ∃ te < k, isIntTE I.St te ∧
          ((I.St.hNode.getD (2 * te) 0 = x ∧ h = 2 * (I.S0.teNext + countIntEdges I.St te)) ∨
           (I.St.hNode.getD (2 * te + 1) 0 = x ∧ h = 2 * (I.S0.teNext + countIntEdges I.St te) + 1))

def sbdCopyIntEdgesSpec (w : ℕ) : Spec CopyIntEdgesIn where
  pre := fun I args =>
    ⨆ (nmP : ℕ),
      let nE := countIntEdges I.St I.St.teNext
      let sA := sumIntEdgeAdh I.St I.St.teNext
      ⌜args = [I.L.descP, I.Lt.descP, nmP, I.vOff] ∧
        I.S0.StructValid ∧ I.St.Valid I.G_t ∧
        I.St.nodeNext ≤ I.nodeMap.length ∧
        (∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
          I.nodeMap.getD x 0 < I.S0.capN ∧ I.S0.nEdgeHead.getD (I.nodeMap.getD x 0) 0 = 0) ∧
        (∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
          I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
          I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
          I.nodeMap.getD x₁ 0 = I.nodeMap.getD x₂ 0 → x₁ = x₂) ∧
        (∀ te < I.St.teNext, isIntTE I.St te →
          (∀ s ∈ I.St.teAdhSlots te, I.St.aVert.getD s 0 < I.S0.hg.capV) ∧
          (∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te) 0), I.vOff + lv < I.S0.hg.capV) ∧
          (∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * te + 1) 0), I.vOff + lv < I.S0.hg.capV)) ∧
        I.S0.teNext + nE ≤ I.S0.capTE ∧ I.S0.adhNext + sA ≤ I.S0.capA ∧
        I.S0.hg.edgeNext + 2 * nE ≤ I.S0.hg.capE ∧ I.S0.hg.incNext + 2 * sA ≤ I.S0.hg.capI ∧
        I.S0.hg.numEdges + 2 * nE < 2 ^ w ∧ I.S0.hg.totalInc + 2 * sA < 2 ^ w ∧
        (∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + 2 * nE < 2 ^ w) ∧
        2 * (I.S0.teNext + nE) < 2 ^ w ∧ sA + 1 < 2 ^ w ∧
        1 < 2 ^ w ∧
        I.L.AddrsOk I.S0 w ∧ I.Lt.AddrsOk I.St w ∧ nmP + I.nodeMap.length < 2 ^ w⌝ *
      sbdAssn I.L I.S0 * sbdAssn I.Lt I.St * Assn.list nmP I.nodeMap
  post := fun I args r =>
    ⨆ (nmP : ℕ) (S' : SBDState),
      ⌜args = [I.L.descP, I.Lt.descP, nmP, I.vOff] ∧ r = 0 ∧
        CopyIntEdgesRel I I.St.teNext S' ∧ I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * sbdAssn I.Lt I.St * Assn.list nmP I.nodeMap

private lemma copyIntEdgesRel_init {I : CopyIntEdgesIn}
    (hS0 : I.S0.StructValid)
    (hnm : ∀ x < I.St.nodeNext, I.St.nActive.getD x 0 = 1 → I.St.nIsLeaf.getD x 0 = 0 →
      I.nodeMap.getD x 0 < I.S0.capN ∧ I.S0.nEdgeHead.getD (I.nodeMap.getD x 0) 0 = 0) :
    CopyIntEdgesRel I 1 I.S0 := by
  have hc1 : countIntEdges I.St 1 = 0 := by
    have h0 : ¬ isIntTE I.St 0 := fun h => by have := h.1; wr_omega
    simp [countIntEdges, h0]
  have hs1 : sumIntEdgeAdh I.St 1 = 0 := by
    have h0 : ¬ isIntTE I.St 0 := fun h => by have := h.1; wr_omega
    simp [sumIntEdgeAdh, h0]
  refine ⟨hS0, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, by rw [hc1]; wr_omega, by rw [hs1]; wr_omega, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨by rw [hc1]; wr_omega, by rw [hs1]; wr_omega, by rw [hc1]; wr_omega, by rw [hs1]; wr_omega,
     fun _ _ => by rw [hc1]; wr_omega⟩,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨Iff.rfl, rfl, rfl⟩,
    fun te hte hint => by have := hint.1; wr_omega,
    fun e he => Or.inl he,
    fun x hx hA hL => ⟨[], by rw [(hnm x hx hA hL).2]; exact ValidDLL.nil _ _ _,
      fun _ hm => (List.not_mem_nil hm).elim, fun h => ⟨fun hm => (List.not_mem_nil hm).elim,
        by rintro ⟨te, hte, hint, _⟩; have := hint.1; wr_omega⟩⟩⟩

private lemma copyIntEdgesRel_step_skip {I : CopyIntEdgesIn} {te : ℕ} {S : SBDState}
    (hRel : CopyIntEdgesRel I te S) (hskip : ¬ isIntTE I.St te) :
    CopyIntEdgesRel I (te + 1) S := by
  have hc : countIntEdges I.St (te + 1) = countIntEdges I.St te := by
    rw [countIntEdges, ite_eq_right hskip, Nat.add_zero]
  have hs : sumIntEdgeAdh I.St (te + 1) = sumIntEdgeAdh I.St te := by
    rw [sumIntEdgeAdh, ite_eq_right hskip, Nat.add_zero]
  refine ⟨hRel.structV, hRel.caps,
    ⟨hRel.hdr.1, by rw [hc]; exact hRel.hdr.2.1, by rw [hs]; exact hRel.hdr.2.2.1,
     hRel.hdr.2.2.2.1, hRel.hdr.2.2.2.2⟩,
    hRel.nodes_pres,
    ⟨by rw [hc]; exact hRel.hg_cnt.1, by rw [hs]; exact hRel.hg_cnt.2.1,
     by rw [hc]; exact hRel.hg_cnt.2.2.1, by rw [hs]; exact hRel.hg_cnt.2.2.2.1,
     fun lv hlv => by rw [hc]; exact hRel.hg_cnt.2.2.2.2 lv hlv⟩,
    hRel.old_te_pres, hRel.old_adh_pres, hRel.old_dll_pres, hRel.old_hpn_pres, hRel.old_hg_pres,
    fun te' hte' hint' => hRel.copied_te te' (by
      have hne : te' ≠ te := fun h => hskip (h ▸ hint'); wr_omega) hint',
    fun e he => (hRel.new_hg_edges e he).imp id (fun ⟨t', ht', hi', hor⟩ => ⟨t', by wr_omega, hi', hor⟩),
    fun x hx hA hL => by
      obtain ⟨slots, hdll, hbd, hiff⟩ := hRel.new_dll x hx hA hL
      refine ⟨slots, hdll, hbd, fun h => (hiff h).trans ⟨fun ⟨t', ht', hi', hor⟩ => ⟨t', by wr_omega, hi', hor⟩,
        fun ⟨t', ht', hi', hor⟩ => ⟨t', by
          have hne : t' ≠ te := fun h0 => hskip (h0 ▸ hi'); wr_omega, hi', hor⟩⟩⟩⟩

private lemma copyIntEdgesRel_step_copy {I : CopyIntEdgesIn} {te : ℕ} {S S' : SBDState}
    {slotsU slotsV : List ℕ}
    (hVt : I.St.Valid I.G_t) (hint : isIntTE I.St te)
    (hnm_inj : ∀ x₁ < I.St.nodeNext, ∀ x₂ < I.St.nodeNext,
      I.St.nActive.getD x₁ 0 = 1 → I.St.nIsLeaf.getD x₁ 0 = 0 →
      I.St.nActive.getD x₂ 0 = 1 → I.St.nIsLeaf.getD x₂ 0 = 0 →
      I.nodeMap.getD x₁ 0 = I.nodeMap.getD x₂ 0 → x₁ = x₂)
    (hRel : CopyIntEdgesRel I te S)
    (hU_iff : ∀ h, h ∈ slotsU ↔ ∃ t' < te, isIntTE I.St t' ∧
      ((I.St.hNode.getD (2 * t') 0 = I.St.hNode.getD (2 * te) 0 ∧ h = 2 * (I.S0.teNext + countIntEdges I.St t')) ∨
       (I.St.hNode.getD (2 * t' + 1) 0 = I.St.hNode.getD (2 * te) 0 ∧ h = 2 * (I.S0.teNext + countIntEdges I.St t') + 1)))
    (hV_iff : ∀ h, h ∈ slotsV ↔ ∃ t' < te, isIntTE I.St t' ∧
      ((I.St.hNode.getD (2 * t') 0 = I.St.hNode.getD (2 * te + 1) 0 ∧ h = 2 * (I.S0.teNext + countIntEdges I.St t')) ∨
       (I.St.hNode.getD (2 * t' + 1) 0 = I.St.hNode.getD (2 * te + 1) 0 ∧ h = 2 * (I.S0.teNext + countIntEdges I.St t') + 1)))
    (hPost : CopyOneIntEdgePost
      ⟨I.L, I.Lt, S, I.St, I.G_t, te,
       I.nodeMap.getD (I.St.hNode.getD (2 * te) 0) 0,
       I.nodeMap.getD (I.St.hNode.getD (2 * te + 1) 0) 0,
       I.vOff, slotsU, slotsV⟩ S') :
    CopyIntEdgesRel I (te + 1) S' := by
  have hc : countIntEdges I.St (te + 1) = countIntEdges I.St te + 1 := by
    rw [countIntEdges, ite_eq_left hint]
  have hs : sumIntEdgeAdh I.St (te + 1) = sumIntEdgeAdh I.St te + I.St.teAdhLen.getD te 0 := by
    rw [sumIntEdgeAdh, ite_eq_left hint]
  wr_set u := I.St.hNode.getD (2 * te) 0
  wr_set v := I.St.hNode.getD (2 * te + 1) 0
  have hv_te := hVt.te_valid te ⟨hint.1, hint.2.1, hint.2.2.1⟩
  have hteN : S.teNext = I.S0.teNext + countIntEdges I.St te := hRel.hdr.2.1
  have heN : S.hg.edgeNext = I.S0.hg.edgeNext + 2 * countIntEdges I.St te := hRel.hg_cnt.1
  have hteN' : S'.teNext = S.teNext + 1 := hPost.hdr.2.1
  have hadhN' : S'.adhNext = S.adhNext + I.St.teAdhLen.getD te 0 := hPost.hdr.2.2.1
  have heN' : S'.hg.edgeNext = S.hg.edgeNext + 2 := hPost.hg_res.1
  have hiN' : S'.hg.incNext = S.hg.incNext + 2 * I.St.teAdhLen.getD te 0 := hPost.hg_res.2.1
  have hnum' : S'.hg.numEdges = S.hg.numEdges + 2 := hPost.hg_res.2.2.1
  have htot' : S'.hg.totalInc = S.hg.totalInc + 2 * I.St.teAdhLen.getD te 0 := hPost.hg_res.2.2.2.1
  have hcapTE' : S'.capTE = S.capTE := hPost.caps.2.1
  have hcapE' : S'.hg.capE = S.hg.capE := hPost.caps.2.2.2.2.2.1
  have hS_capTE : S.capTE = I.S0.capTE := hRel.caps.2.1
  have hS_capE : S.hg.capE = I.S0.hg.capE := hRel.caps.2.2.2.2.2.1
  have hS_len_teA := hRel.structV.len_teActive
  have hS_len_teAL := hRel.structV.len_teAdhLen
  have hS_len_hN := hRel.structV.len_hNode
  have hS_len_hO := hRel.structV.len_hOpp
  have hS_len_hE := hRel.structV.len_hEdge
  have hS_len_hT := hRel.structV.len_hTorsoE
  have hS_len_e2H := hRel.structV.len_eToH
  have hte_lt_cap : S.teNext < S.capTE := by
    have := hPost.structV.teNext_le; rw [hteN', hcapTE'] at this; wr_omega
  have he_lt_cap : S.hg.edgeNext + 1 < S.hg.capE := by
    have := hPost.structV.hg_valid.edgeNext_le; rw [heN', hcapE'] at this; wr_omega
  have hpres_aNext : ∀ s < S.adhNext, S'.aVert.getD s 0 = S.aVert.getD s 0 ∧ S'.aNext.getD s 0 = S.aNext.getD s 0 :=
    hPost.adh_new.2.2.1
  have hsll_pres : ∀ {head : ℕ} {sl : List ℕ}, ValidSLL head S.aNext S.adhNext sl →
      ValidSLL head S'.aNext S'.adhNext sl ∧
      sl.map (fun s => S'.aVert.getD s 0) = sl.map (fun s => S.aVert.getD s 0) := by
    intro head sl hsl
    refine ⟨⟨hsl.nodup, fun s hs => ⟨(hsl.bounds s hs).1, by have := (hsl.bounds s hs).2; rw [hadhN']; wr_omega⟩,
      hsl.head_eq, fun j hj => by rw [(hpres_aNext _ (hsl.bounds _ (List.getElem_mem (by wr_omega))).2).2]; exact hsl.step j hj,
      fun hne => by rw [(hpres_aNext _ (hsl.bounds _ (List.getLast_mem hne)).2).2]; exact hsl.last_zero hne⟩,
      List.map_congr_left fun s hs => (hpres_aNext s (hsl.bounds s hs).2).1⟩
  refine ⟨hPost.structV,
    ⟨hPost.caps.1.trans hRel.caps.1, hPost.caps.2.1.trans hRel.caps.2.1,
     hPost.caps.2.2.1.trans hRel.caps.2.2.1, hPost.caps.2.2.2.1.trans hRel.caps.2.2.2.1,
     hPost.caps.2.2.2.2.1.trans hRel.caps.2.2.2.2.1, hPost.caps.2.2.2.2.2.1.trans hRel.caps.2.2.2.2.2.1,
     hPost.caps.2.2.2.2.2.2.trans hRel.caps.2.2.2.2.2.2⟩,
    ⟨hPost.hdr.1.trans hRel.hdr.1, by rw [hteN', hteN, hc]; wr_omega,
     by rw [hadhN', hRel.hdr.2.2.1, hs]; wr_omega,
     hPost.hdr.2.2.2.1.trans hRel.hdr.2.2.2.1, hPost.hdr.2.2.2.2.trans hRel.hdr.2.2.2.2⟩,
    ⟨hPost.nodes_pres.1.trans hRel.nodes_pres.1, hPost.nodes_pres.2.1.trans hRel.nodes_pres.2.1,
     hPost.nodes_pres.2.2.1.trans hRel.nodes_pres.2.2.1, hPost.nodes_pres.2.2.2.1.trans hRel.nodes_pres.2.2.2.1,
     hPost.nodes_pres.2.2.2.2.1.trans hRel.nodes_pres.2.2.2.2.1, hPost.nodes_pres.2.2.2.2.2.1.trans hRel.nodes_pres.2.2.2.2.2.1,
     hPost.nodes_pres.2.2.2.2.2.2.1.trans hRel.nodes_pres.2.2.2.2.2.2.1, hPost.nodes_pres.2.2.2.2.2.2.2.trans hRel.nodes_pres.2.2.2.2.2.2.2⟩,
    ⟨by rw [heN', heN, hc]; wr_omega,
     by rw [hiN', hRel.hg_cnt.2.1, hs]; wr_omega,
     by rw [hnum', hRel.hg_cnt.2.2.1, hc]; wr_omega,
     by rw [htot', hRel.hg_cnt.2.2.2.1, hs]; wr_omega,
     fun lv hlv => by
       have h2 : S'.hg.vDeg.getD lv 0 ≤ S.hg.vDeg.getD lv 0 + 2 :=
         hPost.hg_res.2.2.2.2.1 lv (hRel.caps.2.2.2.2.1.symm ▸ hlv)
       have h1 := hRel.hg_cnt.2.2.2.2 lv hlv
       rw [hc]; wr_omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `old_te_pres`
    intro t0 ht0
    have hne : t0 ≠ S.teNext := by wr_omega
    have hne0 : 2 * t0 ≠ 2 * S.teNext := by wr_omega
    have hne01 : 2 * t0 ≠ 2 * S.teNext + 1 := by wr_omega
    have hne10 : 2 * t0 + 1 ≠ 2 * S.teNext := by wr_omega
    have hne11 : 2 * t0 + 1 ≠ 2 * S.teNext + 1 := by wr_omega
    have ho := hRel.old_te_pres t0 ht0
    refine ⟨by rw [hPost.te_new.1, hg_getD_set_ne (Ne.symm hne)]; exact ho.1,
      by rw [hPost.adh_new.2.1 t0 hne]; exact ho.2.1,
      by rw [hPost.adh_new.1, hg_getD_set_ne (Ne.symm hne)]; exact ho.2.2.1,
      by rw [hPost.te_new.2.2.2, hg_getD_set_ne (Ne.symm hne01), hg_getD_set_ne (Ne.symm hne0)]; exact ho.2.2.2.1,
      by rw [hPost.te_new.2.2.2, hg_getD_set_ne (Ne.symm hne11), hg_getD_set_ne (Ne.symm hne10)]; exact ho.2.2.2.2.1,
      by rw [hPost.te_new.2.1, hg_getD_set_ne (Ne.symm hne01), hg_getD_set_ne (Ne.symm hne0)]; exact ho.2.2.2.2.2.1,
      by rw [hPost.te_new.2.1, hg_getD_set_ne (Ne.symm hne11), hg_getD_set_ne (Ne.symm hne10)]; exact ho.2.2.2.2.2.2.1,
      by rw [hPost.te_new.2.2.1, hg_getD_set_ne (Ne.symm hne01), hg_getD_set_ne (Ne.symm hne0)]; exact ho.2.2.2.2.2.2.2.1,
      by rw [hPost.te_new.2.2.1, hg_getD_set_ne (Ne.symm hne11), hg_getD_set_ne (Ne.symm hne10)]; exact ho.2.2.2.2.2.2.2.2.1,
      by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_ne (Ne.symm hne01), hg_getD_set_ne (Ne.symm hne0)]; exact ho.2.2.2.2.2.2.2.2.2.1,
      by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_ne (Ne.symm hne11), hg_getD_set_ne (Ne.symm hne10)]; exact ho.2.2.2.2.2.2.2.2.2.2⟩
  · -- `old_adh_pres`
    intro s hs0
    have hs1 : s < S.adhNext := by rw [hRel.hdr.2.2.1]; wr_omega
    exact ⟨(hpres_aNext s hs1).1.trans (hRel.old_adh_pres s hs0).1,
           (hpres_aNext s hs1).2.trans (hRel.old_adh_pres s hs0).2⟩
  · -- `old_dll_pres`
    intro y hy hall
    have hneU : y ≠ I.nodeMap.getD u 0 := hall u hv_te.1 hv_te.2.1 hint.2.2.2.1
    have hneV : y ≠ I.nodeMap.getD v 0 := hall v hv_te.2.2.1 hv_te.2.2.2.1 hint.2.2.2.2
    exact (hPost.dll_other y hneU hneV).trans (hRel.old_dll_pres y hy hall)
  · -- `old_hpn_pres`
    intro h hh
    have hnotU : h ∉ slotsU := fun hm => by
      obtain ⟨t', ht', hi', hor⟩ := (hU_iff h).mp hm
      rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> wr_omega
    have hnotV : h ∉ slotsV := fun hm => by
      obtain ⟨t', ht', hi', hor⟩ := (hV_iff h).mp hm
      rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> wr_omega
    have hPost_dllO : ∀ x, x ≠ 2 * S.teNext → x ≠ 2 * S.teNext + 1 → x ∉ slotsU → x ∉ slotsV →
        S'.hPrev.getD x 0 = S.hPrev.getD x 0 ∧ S'.hNext.getD x 0 = S.hNext.getD x 0 :=
      hPost.dll_slots_other
    have hp := hPost_dllO h (by wr_omega) (by wr_omega) hnotU hnotV
    exact ⟨hp.1.trans (hRel.old_hpn_pres h hh).1, hp.2.trans (hRel.old_hpn_pres h hh).2⟩
  · -- `old_hg_pres`
    intro e he
    have hne0 : e ≠ S.hg.edgeNext := by wr_omega
    have hne1 : e ≠ S.hg.edgeNext + 1 := by wr_omega
    have ho := hRel.old_hg_pres e he
    refine ⟨by rw [hPost.hg_res.2.2.2.2.2.1, Finset.mem_insert, Finset.mem_insert]; simp [hne0, hne1, ho.1],
      (hPost.hg_res.2.2.2.2.2.2.2.2.1 e hne0 hne1).trans ho.2.1,
      by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.2, hg_getD_set_ne (Ne.symm hne1), hg_getD_set_ne (Ne.symm hne0)]; exact ho.2.2⟩
  · -- `copied_te`
    intro te' hte' hint'
    by_cases hteq : te' = te
    · subst hteq
      dsimp only
      rw [← hteN, ← heN]
      have h2t_lt_hN : 2 * S.teNext < S.hNode.length := by rw [hS_len_hN]; wr_omega
      have h2t1_lt_hN : 2 * S.teNext + 1 < S.hNode.length := by rw [hS_len_hN]; wr_omega
      have h2t_lt_hO : 2 * S.teNext < S.hOpp.length := by rw [hS_len_hO]; wr_omega
      have h2t1_lt_hO : 2 * S.teNext + 1 < S.hOpp.length := by rw [hS_len_hO]; wr_omega
      have h2t_lt_hE : 2 * S.teNext < S.hEdge.length := by rw [hS_len_hE]; wr_omega
      have h2t1_lt_hE : 2 * S.teNext + 1 < S.hEdge.length := by rw [hS_len_hE]; wr_omega
      have h2t_lt_hT : 2 * S.teNext < S.hTorsoE.length := by rw [hS_len_hT]; wr_omega
      have h2t1_lt_hT : 2 * S.teNext + 1 < S.hTorsoE.length := by rw [hS_len_hT]; wr_omega
      have he0_lt : S.hg.edgeNext < S.eToH.length := by rw [hS_len_e2H]; wr_omega
      have he1_lt : S.hg.edgeNext + 1 < S.eToH.length := by rw [hS_len_e2H]; wr_omega
      refine ⟨by rw [hPost.te_new.1, hg_getD_set_self (by rw [hS_len_teA]; exact hte_lt_cap)],
        by rw [hPost.te_new.2.2.2, hg_getD_set_ne (by wr_omega), hg_getD_set_self h2t_lt_hN],
        by rw [hPost.te_new.2.2.2, hg_getD_set_self (by rw [List.length_set]; exact h2t1_lt_hN)],
        by rw [hPost.te_new.2.1, hg_getD_set_ne (by wr_omega), hg_getD_set_self h2t_lt_hO],
        by rw [hPost.te_new.2.1, hg_getD_set_self (by rw [List.length_set]; exact h2t1_lt_hO)],
        by rw [hPost.te_new.2.2.1, hg_getD_set_ne (by wr_omega), hg_getD_set_self h2t_lt_hE],
        by rw [hPost.te_new.2.2.1, hg_getD_set_self (by rw [List.length_set]; exact h2t1_lt_hE)],
        by rw [hPost.adh_new.1, hg_getD_set_self (by rw [hS_len_teAL]; exact hte_lt_cap)],
        by obtain ⟨sl, h1, h2, h3⟩ := hPost.adh_new.2.2.2
           rw [hRel.nodes_pres.2.2.2.2.2.2.1] at h3
           exact ⟨sl, h1, h2, h3⟩,
        by rw [hPost.hg_res.2.2.2.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
        by rw [hPost.hg_res.2.2.2.2.2.1]; exact Finset.mem_insert_self ..,
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_ne (by wr_omega), hg_getD_set_self h2t_lt_hT],
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_self (by rw [List.length_set]; exact h2t1_lt_hT)],
        by have hpe2h : S'.eToH = (S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1) :=
             hPost.hg_res.2.2.2.2.2.2.2.2.2.2
           rw [hpe2h, hg_getD_set_ne (by wr_omega), hg_getD_set_self he0_lt],
        by have hpe2h : S'.eToH = (S.eToH.set S.hg.edgeNext (2 * S.teNext)).set (S.hg.edgeNext + 1) (2 * S.teNext + 1) :=
             hPost.hg_res.2.2.2.2.2.2.2.2.2.2
           rw [hpe2h, hg_getD_set_self (by rw [List.length_set]; exact he1_lt)],
        hPost.hg_res.2.2.2.2.2.2.1, hPost.hg_res.2.2.2.2.2.2.2.1⟩
    · have hlt : te' < te := by wr_omega
      have hcnt_lt : countIntEdges I.St te' < countIntEdges I.St te := countIntEdges_lt I.St hlt hint'
      have hprev := hRel.copied_te te' hlt hint'
      wr_set t' := I.S0.teNext + countIntEdges I.St te'
      wr_set e0' := I.S0.hg.edgeNext + 2 * countIntEdges I.St te'
      have hne_t : t' ≠ S.teNext := by wr_omega
      have hne_2t0 : 2 * t' ≠ 2 * S.teNext := by wr_omega
      have hne_2t1 : 2 * t' ≠ 2 * S.teNext + 1 := by wr_omega
      have hne_2t10 : 2 * t' + 1 ≠ 2 * S.teNext := by wr_omega
      have hne_2t11 : 2 * t' + 1 ≠ 2 * S.teNext + 1 := by wr_omega
      have hne_e00 : e0' ≠ S.hg.edgeNext := by wr_omega
      have hne_e01 : e0' ≠ S.hg.edgeNext + 1 := by wr_omega
      have hne_e10 : e0' + 1 ≠ S.hg.edgeNext := by wr_omega
      have hne_e11 : e0' + 1 ≠ S.hg.edgeNext + 1 := by wr_omega
      refine ⟨by rw [hPost.te_new.1, hg_getD_set_ne (Ne.symm hne_t)]; exact hprev.1,
        by rw [hPost.te_new.2.2.2, hg_getD_set_ne (Ne.symm hne_2t1), hg_getD_set_ne (Ne.symm hne_2t0)]; exact hprev.2.1,
        by rw [hPost.te_new.2.2.2, hg_getD_set_ne (Ne.symm hne_2t11), hg_getD_set_ne (Ne.symm hne_2t10)]; exact hprev.2.2.1,
        by rw [hPost.te_new.2.1, hg_getD_set_ne (Ne.symm hne_2t1), hg_getD_set_ne (Ne.symm hne_2t0)]; exact hprev.2.2.2.1,
        by rw [hPost.te_new.2.1, hg_getD_set_ne (Ne.symm hne_2t11), hg_getD_set_ne (Ne.symm hne_2t10)]; exact hprev.2.2.2.2.1,
        by rw [hPost.te_new.2.2.1, hg_getD_set_ne (Ne.symm hne_2t1), hg_getD_set_ne (Ne.symm hne_2t0)]; exact hprev.2.2.2.2.2.1,
        by rw [hPost.te_new.2.2.1, hg_getD_set_ne (Ne.symm hne_2t11), hg_getD_set_ne (Ne.symm hne_2t10)]; exact hprev.2.2.2.2.2.2.1,
        by rw [hPost.adh_new.1, hg_getD_set_ne (Ne.symm hne_t)]; exact hprev.2.2.2.2.2.2.2.1,
        by obtain ⟨sl, hsll, hslen, hsmap⟩ := hprev.2.2.2.2.2.2.2.2.1
           have hpr := hsll_pres hsll
           refine ⟨sl, by rw [hPost.adh_new.2.1 t' hne_t]; exact hpr.1, hslen, hpr.2.trans hsmap⟩,
        by rw [hPost.hg_res.2.2.2.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hprev.2.2.2.2.2.2.2.2.2.1),
        by rw [hPost.hg_res.2.2.2.2.2.1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hprev.2.2.2.2.2.2.2.2.2.2.1),
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_ne (Ne.symm hne_2t1), hg_getD_set_ne (Ne.symm hne_2t0)]; exact hprev.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.1, hg_getD_set_ne (Ne.symm hne_2t11), hg_getD_set_ne (Ne.symm hne_2t10)]; exact hprev.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.2, hg_getD_set_ne (Ne.symm hne_e01), hg_getD_set_ne (Ne.symm hne_e00)]; exact hprev.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hPost.hg_res.2.2.2.2.2.2.2.2.2.2, hg_getD_set_ne (Ne.symm hne_e11), hg_getD_set_ne (Ne.symm hne_e10)]; exact hprev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hPost.hg_res.2.2.2.2.2.2.2.2.1 e0' hne_e00 hne_e01).trans hprev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hPost.hg_res.2.2.2.2.2.2.2.2.1 (e0' + 1) hne_e10 hne_e11).trans hprev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · -- `new_hg_edges`
    intro e he
    rw [hPost.hg_res.2.2.2.2.2.1, Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | heS
    · exact Or.inr ⟨te, by wr_omega, hint, Or.inr (by dsimp only; rw [heN])⟩
    · exact Or.inr ⟨te, by wr_omega, hint, Or.inl (by dsimp only; rw [heN])⟩
    · exact (hRel.new_hg_edges e heS).imp id (fun ⟨t', ht', hi', hor⟩ => ⟨t', by wr_omega, hi', hor⟩)
  · -- `new_dll`
    intro x hx hA hL
    by_cases hxu : x = u
    · subst hxu
      refine ⟨2 * S.teNext :: slotsU, hPost.dll_u, ?_, ?_⟩
      · intro h hh; rcases List.mem_cons.mp hh with rfl | hh
        · rw [hteN']; wr_omega
        · obtain ⟨t', ht', hi', hor⟩ := (hU_iff h).mp hh
          have := countIntEdges_lt I.St ht' hi'
          rw [hteN']; rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> wr_omega
      · intro h; rw [List.mem_cons, hU_iff]
        constructor
        · rintro (rfl | ⟨t', ht', hi', hor⟩)
          · exact ⟨te, by wr_omega, hint, Or.inl ⟨rfl, by rw [hteN]⟩⟩
          · exact ⟨t', by wr_omega, hi', hor⟩
        · rintro ⟨t', ht', hi', hor⟩
          by_cases hteq : t' = te
          · subst hteq
            rcases hor with ⟨_, rfl⟩ | ⟨hv_eq, _⟩
            · exact Or.inl (by rw [hteN])
            · exact (hv_te.2.2.2.2.1 hv_eq.symm).elim
          · exact Or.inr ⟨t', by wr_omega, hi', hor⟩
    · by_cases hxv : x = v
      · subst hxv
        refine ⟨(2 * S.teNext + 1) :: slotsV, hPost.dll_v, ?_, ?_⟩
        · intro h hh; rcases List.mem_cons.mp hh with rfl | hh
          · rw [hteN']; wr_omega
          · obtain ⟨t', ht', hi', hor⟩ := (hV_iff h).mp hh
            have := countIntEdges_lt I.St ht' hi'
            rw [hteN']; rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> wr_omega
        · intro h; rw [List.mem_cons, hV_iff]
          constructor
          · rintro (rfl | ⟨t', ht', hi', hor⟩)
            · exact ⟨te, by wr_omega, hint, Or.inr ⟨rfl, by rw [hteN]⟩⟩
            · exact ⟨t', by wr_omega, hi', hor⟩
          · rintro ⟨t', ht', hi', hor⟩
            by_cases hteq : t' = te
            · subst hteq
              rcases hor with ⟨hu_eq, _⟩ | ⟨_, rfl⟩
              · exact (hv_te.2.2.2.2.1 hu_eq).elim
              · exact Or.inl (by rw [hteN])
            · exact Or.inr ⟨t', by wr_omega, hi', hor⟩
      · obtain ⟨slotsX, hdllX, hbdX, hiffX⟩ := hRel.new_dll x hx hA hL
        have hneU : I.nodeMap.getD x 0 ≠ I.nodeMap.getD u 0 := fun hEq =>
          hxu (hnm_inj x hx u hv_te.1 hA hL hv_te.2.1 hint.2.2.2.1 hEq)
        have hneV : I.nodeMap.getD x 0 ≠ I.nodeMap.getD v 0 := fun hEq =>
          hxv (hnm_inj x hx v hv_te.2.2.1 hA hL hv_te.2.2.2.1 hint.2.2.2.2 hEq)
        have hslot : ∀ s ∈ slotsX, S'.hPrev.getD s 0 = S.hPrev.getD s 0 ∧ S'.hNext.getD s 0 = S.hNext.getD s 0 := by
          intro s hs
          have h1 : s ≠ 2 * S.teNext := by have := (hbdX s hs).2; wr_omega
          have h2 : s ≠ 2 * S.teNext + 1 := by have := (hbdX s hs).2; wr_omega
          have h3 : s ∉ slotsU := fun hm => by
            obtain ⟨t1, ht1, hi1, hor1⟩ := (hiffX s).mp hs
            obtain ⟨t2, ht2, hi2, hor2⟩ := (hU_iff s).mp hm
            have ht12 : t1 = t2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have := countIntEdges_lt I.St hlt hi1; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
              · have := countIntEdges_lt I.St hlt hi2; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
            subst ht12
            rcases hor1 with ⟨hux, rfl⟩ | ⟨hvx, rfl⟩ <;> rcases hor2 with ⟨huu, h0⟩ | ⟨hvu, h0⟩
            · exact hxu (hux.symm.trans huu)
            · wr_omega
            · wr_omega
            · exact hxu (hvx.symm.trans hvu)
          have h4 : s ∉ slotsV := fun hm => by
            obtain ⟨t1, ht1, hi1, hor1⟩ := (hiffX s).mp hs
            obtain ⟨t2, ht2, hi2, hor2⟩ := (hV_iff s).mp hm
            have ht12 : t1 = t2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have := countIntEdges_lt I.St hlt hi1; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
              · have := countIntEdges_lt I.St hlt hi2; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
            subst ht12
            rcases hor1 with ⟨hux, rfl⟩ | ⟨hvx, rfl⟩ <;> rcases hor2 with ⟨huv, h0⟩ | ⟨hvv, h0⟩
            · exact hxv (hux.symm.trans huv)
            · wr_omega
            · wr_omega
            · exact hxv (hvx.symm.trans hvv)
          exact hPost.dll_slots_other s h1 h2 h3 h4
        have hdllX' : ValidDLL (S'.nEdgeHead.getD (I.nodeMap.getD x 0) 0) S'.hPrev S'.hNext (2 * S'.teNext) slotsX := by
          rw [hPost.dll_other _ hneU hneV]
          exact validDLL_of_eq (validDLL_weaken_bound hdllX (by rw [hteN']; wr_omega)) hslot
        refine ⟨slotsX, hdllX', fun h hh => ⟨(hbdX h hh).1, by have := (hbdX h hh).2; rw [hteN']; wr_omega⟩,
          fun h => (hiffX h).trans ⟨fun ⟨t', ht', hi', hor⟩ => ⟨t', by wr_omega, hi', hor⟩,
            fun ⟨t', ht', hi', hor⟩ => ⟨t', by
              have hne : t' ≠ te := by
                rintro rfl; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxu h1.symm
                · exact hxv h1.symm
              wr_omega, hi', hor⟩⟩⟩

private structure CopyIntEdgesLoopState where
  te : ℕ
  S : SBDState
  act : ℕ
  u : ℕ
  v : ℕ
  lu : ℕ
  lv : ℕ
  uNew : ℕ
  vNew : ℕ
  x : ℕ

set_option maxHeartbeats 500000 in
theorem sbdCopyIntEdges_meets {w : ℕ} {p : Program} {f copyOneP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyIntEdges copyOneP))
    (hOne : Meets w p copyOneP ((sbdCopyOneIntEdgeSpec w).withCost fun I _ =>
      600 * I.St.teAdhLen.getD I.te 0 + 850)) :
    Meets w p f ((sbdCopyIntEdgesSpec w).withCost fun I _ =>
      600 * sumIntEdgeAdh I.St I.St.teNext + 1050 * I.St.teNext + 120) := by
  sep_enter I with hS0 hVt hnmL hnmOk hnmInj hteOk hteCap hadhCap heCap hiCap
    hnumW htotW hvDegW h2teW hsAW h1W hAdS0 hAdSt hnmP
  -- Load `stHdrP`, `stLeafP`, `stTeActP`, `stHNodeP`, `stTeNext`, init `te := 1`
  have hD23 := hAdSt.descP; have hH5 := hAdSt.hdrP
  sep_apply (sbdAssn_unfold I.Lt I.St)
  sep_apply (sbd_list_23_eq I.Lt)
  sep_apply (sbd_list_5_eq I.Lt.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root)
  sep_step; try subst hstHdrP
  sep_step; try subst hstLeafP
  sep_step; try subst hstTeActP
  sep_step; try subst hstHNodeP
  sep_step; try subst hstTeNext
  sep_apply (sbd_list_5_eq I.Lt.hdrP I.St.nodeNext I.St.teNext I.St.adhNext I.St.vNext I.St.root).symm
  sep_apply (sbd_list_23_eq I.Lt).symm
  sep_apply (sbdAssn_unfold I.Lt I.St).symm
  sep_step -- te := 1
  -- Registers: [sbdDescP, stDescP, nodeMapP, vOff, stHdrP, stLeafP, stTeActP, stHNodeP, stTeNext,
  --             te, act, u, v, lu, lv, uNew, vNew, x]
  sep_while (fun (q : CopyIntEdgesLoopState) =>
    (⟨[I.L.descP, I.Lt.descP, nmP, I.vOff, I.Lt.hdrP, I.Lt.nIsLeafP, I.Lt.teActiveP,
       I.Lt.hNodeP, I.St.teNext, q.te, q.act, q.u, q.v, q.lu, q.lv, q.uNew, q.vNew, q.x],
      1 ≤ q.te ∧ q.te ≤ I.St.teNext ∧ CopyIntEdgesRel I q.te q.S ∧ I.L.AddrsOk q.S w,
      600 * (sumIntEdgeAdh I.St I.St.teNext - sumIntEdgeAdh I.St q.te) +
        1050 * (I.St.teNext - q.te) + 25,
      [sbdAssn I.L q.S, sbdAssn I.Lt I.St, Assn.list nmP I.nodeMap]⟩ : SInv))
    (fun q => I.St.teNext - q.te)
    from ⟨1, I.S0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    with ⟨qte, qS, qact, qu, qv, qlu, qlv, quN, qvN, qx⟩
  · have hte1 : 1 ≤ qte := hinv
    have hte_lt : qte < I.St.teNext := hcond
    have hRel := hinv_2
    have hAdS := hinv_3
    have hte_capSt : qte < I.St.capTE := lt_of_lt_of_le hte_lt hVt.teNext_le
    have hte_actLen : qte < I.St.teActive.length := by rw [hVt.len_teActive]; exact hte_capSt
    have hact_g : I.St.teActive[qte]'hte_actLen = I.St.teActive.getD qte 0 :=
      (List.getD_eq_getElem I.St.teActive 0 hte_actLen).symm
    have hA_stAct : I.Lt.teActiveP + I.St.teActive.length < 2 ^ w := by rw [hVt.len_teActive]; exact hAdSt.teActiveP
    have hA_stHN : I.Lt.hNodeP + I.St.hNode.length < 2 ^ w := by rw [hVt.len_hNode]; exact hAdSt.hNodeP
    have hA_stLf : I.Lt.nIsLeafP + I.St.nIsLeaf.length < 2 ^ w := by rw [hVt.len_nIsLeaf]; exact hAdSt.nIsLeafP
    sep_apply (sbdAssn_unfold I.Lt I.St)
    sep_apply (sbdNodeAssn_unfold I.Lt I.St)
    sep_apply (sbdEdgeAssn_unfold I.Lt I.St)
    sep_step; rw [hact_g] at *; try subst act
    sep_step -- if act == 1
    · have hact1 : I.St.teActive.getD qte 0 = 1 := by assumption
      have hte_actSt : I.St.isActiveTE qte := ⟨hte1, hte_lt, hact1⟩
      have hv_te := hVt.te_valid qte hte_actSt
      have h2t_lt : qte + qte < I.St.hNode.length := by rw [hVt.len_hNode]; wr_omega
      have h2t1_lt : qte + qte + 1 < I.St.hNode.length := by rw [hVt.len_hNode]; wr_omega
      have hu_lt : I.St.hNode.getD (2 * qte) 0 < I.St.nIsLeaf.length := by
        rw [hVt.len_nIsLeaf]; exact lt_of_lt_of_le hv_te.1 hVt.nodeNext_le
      have hv_lt : I.St.hNode.getD (2 * qte + 1) 0 < I.St.nIsLeaf.length := by
        rw [hVt.len_nIsLeaf]; exact lt_of_lt_of_le hv_te.2.2.1 hVt.nodeNext_le
      have hu_g : I.St.hNode[qte + qte]'h2t_lt = I.St.hNode.getD (2 * qte) 0 := by
        rw [← List.getD_eq_getElem I.St.hNode 0 h2t_lt]; congr 1; wr_omega
      have hv_g : I.St.hNode[qte + qte + 1]'h2t1_lt = I.St.hNode.getD (2 * qte + 1) 0 := by
        rw [← List.getD_eq_getElem I.St.hNode 0 h2t1_lt]; congr 1; wr_omega
      have hlu_g : I.St.nIsLeaf[I.St.hNode.getD (2 * qte) 0]'hu_lt =
          I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte) 0) 0 :=
        (List.getD_eq_getElem I.St.nIsLeaf 0 hu_lt).symm
      have hlv_g : I.St.nIsLeaf[I.St.hNode.getD (2 * qte + 1) 0]'hv_lt =
          I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte + 1) 0) 0 :=
        (List.getD_eq_getElem I.St.nIsLeaf 0 hv_lt).symm
      sep_step; sep_step; rw [hu_g] at *; try subst u -- assoc + u := ...
      sep_step; sep_step; rw [hv_g] at *; try subst v -- assoc + v := ...
      sep_step; sep_step; rw [hlu_g] at *; try subst lu -- assoc + lu := ...
      sep_step; sep_step; rw [hlv_g] at *; try subst lv -- assoc + lv := ...
      sep_apply (sbdEdgeAssn_unfold I.Lt I.St).symm
      sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
      sep_apply (sbdAssn_unfold I.Lt I.St).symm
      sep_step -- if lu == 0
      · have hlu0 : I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte) 0) 0 = 0 := by assumption
        sep_step -- if lv == 0
        · have hlv0 : I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte + 1) 0) 0 = 0 := by assumption
          have hint : isIntTE I.St qte := ⟨hte1, hte_lt, hact1, hlu0, hlv0⟩
          have hc_step : countIntEdges I.St (qte + 1) = countIntEdges I.St qte + 1 := by
            rw [countIntEdges, ite_eq_left hint]
          have hs_step : sumIntEdgeAdh I.St (qte + 1) = sumIntEdgeAdh I.St qte + I.St.teAdhLen.getD qte 0 := by
            rw [sumIntEdgeAdh, ite_eq_left hint]
          have hc_le : countIntEdges I.St (qte + 1) ≤ countIntEdges I.St I.St.teNext :=
            countIntEdges_mono I.St (by wr_omega)
          have hs_le : sumIntEdgeAdh I.St (qte + 1) ≤ sumIntEdgeAdh I.St I.St.teNext :=
            sumIntEdgeAdh_mono I.St (by wr_omega)
          have hu_nm : I.St.hNode.getD (2 * qte) 0 < I.nodeMap.length := by have := hv_te.1; wr_omega
          have hv_nm : I.St.hNode.getD (2 * qte + 1) 0 < I.nodeMap.length := by have := hv_te.2.2.1; wr_omega
          have huN_g : I.nodeMap[I.St.hNode.getD (2 * qte) 0]'hu_nm =
              I.nodeMap.getD (I.St.hNode.getD (2 * qte) 0) 0 :=
            (List.getD_eq_getElem I.nodeMap 0 hu_nm).symm
          have hvN_g : I.nodeMap[I.St.hNode.getD (2 * qte + 1) 0]'hv_nm =
              I.nodeMap.getD (I.St.hNode.getD (2 * qte + 1) 0) 0 :=
            (List.getD_eq_getElem I.nodeMap 0 hv_nm).symm
          sep_step; sep_step; rw [huN_g] at *; try subst uNew
          sep_step; sep_step; rw [hvN_g] at *; try subst vNew
          obtain ⟨slotsU, hdllU, _, hU_iff⟩ := hRel.new_dll _ hv_te.1 hv_te.2.1 hlu0
          obtain ⟨slotsV, hdllV, _, hV_iff⟩ := hRel.new_dll _ hv_te.2.2.1 hv_te.2.2.2.1 hlv0
          have hdisjUV : ∀ s ∈ slotsU, s ∉ slotsV := fun s hs hm => by
            obtain ⟨t1, ht1, hi1, hor1⟩ := (hU_iff s).mp hs
            obtain ⟨t2, ht2, hi2, hor2⟩ := (hV_iff s).mp hm
            have ht12 : t1 = t2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have := countIntEdges_lt I.St hlt hi1; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
              · have := countIntEdges_lt I.St hlt hi2; rcases hor1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hor2 with ⟨_, h0⟩ | ⟨_, h0⟩ <;> wr_omega
            subst ht12
            rcases hor1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hor2 with ⟨h2, h0⟩ | ⟨h2, h0⟩
            · exact hv_te.2.2.2.2.1 (h1.symm.trans h2)
            · wr_omega
            · wr_omega
            · exact hv_te.2.2.2.2.1 (h1.symm.trans h2)
          have hSV_q := hRel.structV
          have huN_lt : I.nodeMap.getD (I.St.hNode.getD (2 * qte) 0) 0 < qS.capN := by
            rw [hRel.caps.1]; exact (hnmOk _ hv_te.1 hv_te.2.1 hlu0).1
          have hvN_lt : I.nodeMap.getD (I.St.hNode.getD (2 * qte + 1) 0) 0 < qS.capN := by
            rw [hRel.caps.1]; exact (hnmOk _ hv_te.2.2.1 hv_te.2.2.2.1 hlv0).1
          have huvN_ne : I.nodeMap.getD (I.St.hNode.getD (2 * qte) 0) 0 ≠
              I.nodeMap.getD (I.St.hNode.getD (2 * qte + 1) 0) 0 := fun hEq =>
            hv_te.2.2.2.2.1 (hnmInj _ hv_te.1 _ hv_te.2.2.1 hv_te.2.1 hlu0 hv_te.2.2.2.1 hlv0 hEq)
          have hadhV1 : ∀ s ∈ I.St.teAdhSlots qte, I.St.aVert.getD s 0 < qS.hg.capV := fun s hs => by
            rw [hRel.caps.2.2.2.2.1]; exact (hteOk qte hte_lt hint).1 s hs
          have hinc0V1 : ∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * qte) 0), I.vOff + lv < qS.hg.capV :=
            fun lv hlv => by rw [hRel.caps.2.2.2.2.1]; exact (hteOk qte hte_lt hint).2.1 lv hlv
          have hinc1V1 : ∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * qte + 1) 0), I.vOff + lv < qS.hg.capV :=
            fun lv hlv => by rw [hRel.caps.2.2.2.2.1]; exact (hteOk qte hte_lt hint).2.2 lv hlv
          have hteCap1 : qS.teNext < qS.capTE := by rw [hRel.hdr.2.1, hRel.caps.2.1]; wr_omega
          have hadhCap1 : qS.adhNext + I.St.teAdhLen.getD qte 0 ≤ qS.capA := by
            rw [hRel.hdr.2.2.1, hRel.caps.2.2.1]; wr_omega
          have heCap1 : qS.hg.edgeNext + 2 ≤ qS.hg.capE := by rw [hRel.hg_cnt.1, hRel.caps.2.2.2.2.2.1]; wr_omega
          have hiCap1 : qS.hg.incNext + 2 * I.St.teAdhLen.getD qte 0 ≤ qS.hg.capI := by
            rw [hRel.hg_cnt.2.1, hRel.caps.2.2.2.2.2.2]; wr_omega
          have hnumW1 : qS.hg.numEdges + 2 < 2 ^ w := by rw [hRel.hg_cnt.2.2.1]; wr_omega
          have htotW1 : qS.hg.totalInc + 2 * I.St.teAdhLen.getD qte 0 < 2 ^ w := by rw [hRel.hg_cnt.2.2.2.1]; wr_omega
          have hvDegW1 : ∀ lv < qS.hg.capV, qS.hg.vDeg.getD lv 0 + 2 < 2 ^ w := fun lv hlv => by
            have h1 := hRel.hg_cnt.2.2.2.2 lv (hRel.caps.2.2.2.2.1 ▸ hlv)
            have h2 := hvDegW lv (hRel.caps.2.2.2.2.1 ▸ hlv); wr_omega
          have h2teW1 : 2 * (qS.teNext + 1) < 2 ^ w := by rw [hRel.hdr.2.1]; wr_omega
          have hkW1 : I.St.teAdhLen.getD qte 0 + 1 < 2 ^ w := by wr_omega
          sep_step from (⟨I.L, I.Lt, qS, I.St, I.G_t, qte,
            I.nodeMap.getD (I.St.hNode.getD (2 * qte) 0) 0,
            I.nodeMap.getD (I.St.hNode.getD (2 * qte + 1) 0) 0,
            I.vOff, slotsU, slotsV⟩ : CopyOneIntEdgeIn)
          clear hSV_q huN_lt hvN_lt huvN_ne hdllU hdllV hdisjUV hadhV1 hinc0V1 hinc1V1
            hteCap1 hadhCap1 heCap1 hiCap1 hnumW1 htotW1 hvDegW1 h2teW1 hkW1
          have hRel' := copyIntEdgesRel_step_copy hVt hint hnmInj hRel hU_iff hV_iff ‹_›
          sep_step -- te := te + 1
          sep_exists ⟨qte + 1, S', 1, I.St.hNode.getD (2 * qte) 0, I.St.hNode.getD (2 * qte + 1) 0,
            0, 0, I.nodeMap.getD (I.St.hNode.getD (2 * qte) 0) 0,
            I.nodeMap.getD (I.St.hNode.getD (2 * qte + 1) 0) 0, qS.teNext⟩
        · -- `lv ≠ 0`
          have hskip : ¬ isIntTE I.St qte := fun h => by have := h.2.2.2.2; wr_omega
          have hs_step : sumIntEdgeAdh I.St (qte + 1) = sumIntEdgeAdh I.St qte := by
            rw [sumIntEdgeAdh, ite_eq_right hskip, Nat.add_zero]
          have hRel' := copyIntEdgesRel_step_skip hRel hskip
          sep_step; sep_step -- skip + te := te + 1
          sep_exists ⟨qte + 1, qS, 1, I.St.hNode.getD (2 * qte) 0, I.St.hNode.getD (2 * qte + 1) 0,
            0, I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte + 1) 0) 0, quN, qvN, qx⟩
      · -- `lu ≠ 0`
        have hskip : ¬ isIntTE I.St qte := fun h => by have := h.2.2.2.1; wr_omega
        have hs_step : sumIntEdgeAdh I.St (qte + 1) = sumIntEdgeAdh I.St qte := by
          rw [sumIntEdgeAdh, ite_eq_right hskip, Nat.add_zero]
        have hRel' := copyIntEdgesRel_step_skip hRel hskip
        sep_step; sep_step -- skip + te := te + 1
        sep_exists ⟨qte + 1, qS, 1, I.St.hNode.getD (2 * qte) 0, I.St.hNode.getD (2 * qte + 1) 0,
          I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte) 0) 0,
          I.St.nIsLeaf.getD (I.St.hNode.getD (2 * qte + 1) 0) 0, quN, qvN, qx⟩
    · -- `act ≠ 1`
      sep_apply (sbdEdgeAssn_unfold I.Lt I.St).symm
      sep_apply (sbdNodeAssn_unfold I.Lt I.St).symm
      sep_apply (sbdAssn_unfold I.Lt I.St).symm
      have hskip : ¬ isIntTE I.St qte := fun h => by have := h.2.2.1; wr_omega
      have hs_step : sumIntEdgeAdh I.St (qte + 1) = sumIntEdgeAdh I.St qte := by
        rw [sumIntEdgeAdh, ite_eq_right hskip, Nat.add_zero]
      have hRel' := copyIntEdgesRel_step_skip hRel hskip
      sep_step; sep_step -- skip + te := te + 1
      sep_exists ⟨qte + 1, qS, I.St.teActive.getD qte 0, qu, qv, qlu, qlv, quN, qvN, qx⟩
  · -- Loop exit: `qte = I.St.teNext`
    have hte_eq : qte = I.St.teNext := by wr_omega
    subst hte_eq
    sep_run
  · exact hVt.teNext_pos
  · exact copyIntEdgesRel_init hS0 hnmOk

end MinorDecomp
