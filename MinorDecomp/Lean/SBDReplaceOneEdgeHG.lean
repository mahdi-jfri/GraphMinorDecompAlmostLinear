module

public import MinorDecomp.Lean.SBDReplaceOneEdge
import MinorDecomp.Wram.FastArithHook

/-!
# Copying the torso hyperedges of one internal tree edge of `𝒯_t` (Korhonen, Lemma 8.5)

Part of the program of Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`).
`sbdCopyOneIntEdgeHG_meets` proves the second phase of `sbdCopyOneIntEdge`, which copies the two
torso hyperedges of an internal tree edge with vertices shifted by `vOff`, and
`sbdCopyOneIntEdge_meets` combines it with the first phase (`SBDReplaceOneEdge.lean`) at cost
`O(|adh(te)| + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma hg_list_13_eq (L : HGLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.vDegP) * (L.descP + 2 ↦ L.vIncHeadP) *
      (L.descP + 3 ↦ L.vMarkP) * (L.descP + 4 ↦ L.eActiveP) * (L.descP + 5 ↦ L.eSizeP) *
      (L.descP + 6 ↦ L.eIncHeadP) * (L.descP + 7 ↦ L.eMarkP) * (L.descP + 8 ↦ L.incVP) *
      (L.descP + 9 ↦ L.incEP) * (L.descP + 10 ↦ L.viPrevP) * (L.descP + 11 ↦ L.viNextP) *
      (L.descP + 12 ↦ L.eiNextP) := by
  simp only [HGLayout.descList, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma hgAssn_unfold_rep (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext := rfl


/-- Input bundle for `sbdCopyOneIntEdgeHGSpec`. -/
structure CopyOneIntEdgeHGIn where
  L : SBDLayout
  Lt : SBDLayout
  S1 : SBDState
  St : SBDState
  G_t : HGraph ℕ ℕ
  te : ℕ
  teNew : ℕ
  vOff : ℕ

/-- Post-state summary for `sbdCopyOneIntEdgeHG`. -/
structure CopyOneIntEdgeHGPost (J : CopyOneIntEdgeHGIn) (S' : SBDState) : Prop where
  structV : S'.StructValid
  caps : S'.capN = J.S1.capN ∧ S'.capTE = J.S1.capTE ∧ S'.capA = J.S1.capA ∧
    S'.capVG = J.S1.capVG ∧ S'.hg.capV = J.S1.hg.capV ∧ S'.hg.capE = J.S1.hg.capE ∧
    S'.hg.capI = J.S1.hg.capI
  pres_meta : S'.nodeNext = J.S1.nodeNext ∧ S'.teNext = J.S1.teNext ∧ S'.adhNext = J.S1.adhNext ∧
    S'.vNext = J.S1.vNext ∧ S'.root = J.S1.root ∧
    S'.nActive = J.S1.nActive ∧ S'.nIsLeaf = J.S1.nIsLeaf ∧ S'.nLeafEdge = J.S1.nLeafEdge ∧
    S'.nDeg = J.S1.nDeg ∧ S'.nSize = J.S1.nSize ∧ S'.nParEdge = J.S1.nParEdge ∧
    S'.nEdgeHead = J.S1.nEdgeHead ∧ S'.teActive = J.S1.teActive ∧ S'.teAdhHead = J.S1.teAdhHead ∧
    S'.teAdhLen = J.S1.teAdhLen ∧ S'.hNode = J.S1.hNode ∧ S'.hOpp = J.S1.hOpp ∧
    S'.hEdge = J.S1.hEdge ∧ S'.hPrev = J.S1.hPrev ∧ S'.hNext = J.S1.hNext ∧
    S'.aVert = J.S1.aVert ∧ S'.aNext = J.S1.aNext ∧ S'.vGlob = J.S1.vGlob ∧ S'.gMark = J.S1.gMark
  hg_res :
    let he0 := J.St.hTorsoE.getD (2 * J.te) 0
    let he1 := J.St.hTorsoE.getD (2 * J.te + 1) 0
    let k := J.St.teAdhLen.getD J.te 0
    S'.hg.edgeNext = J.S1.hg.edgeNext + 2 ∧
    S'.hg.incNext = J.S1.hg.incNext + 2 * k ∧
    S'.hg.numEdges = J.S1.hg.numEdges + 2 ∧
    S'.hg.totalInc = J.S1.hg.totalInc + 2 * k ∧
    (∀ lv < J.S1.hg.capV, S'.hg.vDeg.getD lv 0 ≤ J.S1.hg.vDeg.getD lv 0 + 2) ∧
    S'.hg.toHGraph.edges = insert (J.S1.hg.edgeNext + 1) (insert J.S1.hg.edgeNext J.S1.hg.toHGraph.edges) ∧
    S'.hg.toHGraph.inc J.S1.hg.edgeNext = (J.St.hg.toHGraph.inc he0).image (· + J.vOff) ∧
    S'.hg.toHGraph.inc (J.S1.hg.edgeNext + 1) = (J.St.hg.toHGraph.inc he1).image (· + J.vOff) ∧
    (∀ e', e' ≠ J.S1.hg.edgeNext → e' ≠ J.S1.hg.edgeNext + 1 → S'.hg.toHGraph.inc e' = J.S1.hg.toHGraph.inc e') ∧
    S'.hTorsoE = (J.S1.hTorsoE.set (2 * J.teNew) J.S1.hg.edgeNext).set (2 * J.teNew + 1) (J.S1.hg.edgeNext + 1) ∧
    S'.eToH = (J.S1.eToH.set J.S1.hg.edgeNext (2 * J.teNew)).set (J.S1.hg.edgeNext + 1) (2 * J.teNew + 1)

def sbdCopyOneIntEdgeHGSpec (w : ℕ) : Spec CopyOneIntEdgeHGIn where
  pre := fun J args =>
    let k := J.St.teAdhLen.getD J.te 0
    let he0 := J.St.hTorsoE.getD (2 * J.te) 0
    let he1 := J.St.hTorsoE.getD (2 * J.te + 1) 0
    ⌜args = [J.L.descP, J.Lt.descP, J.te, J.teNew, J.vOff] ∧
      J.S1.StructValid ∧ J.St.Valid J.G_t ∧ isIntTE J.St J.te ∧
      J.teNew < J.S1.capTE ∧
      (∀ lv ∈ J.St.hg.toHGraph.inc he0, J.vOff + lv < J.S1.hg.capV) ∧
      (∀ lv ∈ J.St.hg.toHGraph.inc he1, J.vOff + lv < J.S1.hg.capV) ∧
      J.S1.hg.edgeNext + 2 ≤ J.S1.hg.capE ∧ J.S1.hg.incNext + 2 * k ≤ J.S1.hg.capI ∧
      J.S1.hg.numEdges + 2 < 2 ^ w ∧ J.S1.hg.totalInc + 2 * k < 2 ^ w ∧
      (∀ lv < J.S1.hg.capV, J.S1.hg.vDeg.getD lv 0 + 2 < 2 ^ w) ∧
      2 * (J.teNew + 1) < 2 ^ w ∧ k + 1 < 2 ^ w ∧
      J.L.AddrsOk J.S1 w ∧ J.Lt.AddrsOk J.St w⌝ *
    sbdAssn J.L J.S1 * sbdAssn J.Lt J.St
  post := fun J args r =>
    ⨆ (S' : SBDState),
      ⌜args = [J.L.descP, J.Lt.descP, J.te, J.teNew, J.vOff] ∧ r = 0 ∧
        CopyOneIntEdgeHGPost J S' ∧ J.L.AddrsOk S' w⌝ *
      sbdAssn J.L S' * sbdAssn J.Lt J.St

set_option maxHeartbeats 600000 in
theorem sbdCopyOneIntEdgeHG_meets {w : ℕ} {p : Program} {f copyEdgeP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyOneIntEdgeHG copyEdgeP))
    (hEdge : Meets w p copyEdgeP ((sbdCopyEdgeShiftedSpec w).withCost fun x _ =>
      250 * (x.2.2.1.toHGraph.inc x.2.2.2.1).card + 130)) :
    Meets w p f ((sbdCopyOneIntEdgeHGSpec w).withCost fun J _ =>
      500 * J.St.teAdhLen.getD J.te 0 + 400) := by
  sep_enter J with hS1 hVt hint hteNew_cap hinc0V hinc1V heCap hiCap hnumW htotW hvDegW h2teW hkW hAdS1 hAdSt
  obtain ⟨hte_act, hhe0_e, hhe1_e, hcard0, hcard1⟩ := isIntTE_active hVt hint
  have hte_lt_St : J.te < J.St.capTE := lt_of_lt_of_le hte_act.2.1 hVt.teNext_le
  have h2te_lt_St : 2 * J.te < 2 * J.St.capTE := by wr_omega
  have h2te1_lt_St : 2 * J.te + 1 < 2 * J.St.capTE := by wr_omega
  have hSt_len_hT := hVt.len_hTorsoE
  have hS1_len_hT := hS1.len_hTorsoE
  have hS1_len_e2H := hS1.len_eToH
  have hht0_g : J.St.hTorsoE[J.te + J.te]'(by wr_omega) = J.St.hTorsoE.getD (2 * J.te) 0 := by
    rw [← List.getD_eq_getElem J.St.hTorsoE 0 (by wr_omega)]; congr 1; wr_omega
  have hht1_g : J.St.hTorsoE[J.te + J.te + 1]'(by wr_omega) = J.St.hTorsoE.getD (2 * J.te + 1) 0 := by
    rw [← List.getD_eq_getElem J.St.hTorsoE 0 (by wr_omega)]; congr 1; wr_omega
  have hD23_S := hAdS1.descP; have hD23_St := hAdSt.descP; have hHgD_St := hAdSt.hgDescP
  sep_apply (sbdAssn_unfold J.L J.S1)
  sep_apply (sbd_list_23_eq J.L)
  sep_step; try subst hhgDstP
  sep_step; try subst hhTorsoP
  sep_step; try subst heToHP
  sep_apply (sbd_list_23_eq J.L).symm
  sep_apply (sbdAssn_unfold J.Lt J.St)
  sep_apply (sbd_list_23_eq J.Lt)
  sep_step; try subst hstHgP
  sep_step; try subst hstHTorsoP
  sep_apply (sbd_list_23_eq J.Lt).symm
  sep_apply (sbdArenaAssn_unfold J.Lt J.St)
  sep_apply (hgAssn_unfold_rep J.Lt.hgL J.St.hg)
  sep_apply (hg_list_13_eq J.Lt.hgL)
  sep_step; try subst hstEIncHP
  sep_step; try subst hstIncVP
  sep_step; try subst hstEiNextP
  sep_apply (hg_list_13_eq J.Lt.hgL).symm
  sep_step; try subst hh0
  sep_step; try subst hh1
  have hh0_eq : J.teNew + J.teNew = 2 * J.teNew := by wr_omega
  rw [hh0_eq]
  sep_apply (sbdEdgeAssn_unfold J.Lt J.St)
  sep_apply (sbdEdgeAssn_unfold J.L J.S1)
  sep_apply (sbdArenaAssn_unfold J.L J.S1)
  have hA_stHT : J.Lt.hTorsoEP + J.St.hTorsoE.length < 2 ^ w := by rw [hVt.len_hTorsoE]; exact hAdSt.hTorsoEP
  have hA_hT : J.L.hTorsoEP + J.S1.hTorsoE.length < 2 ^ w := by rw [hS1.len_hTorsoE]; exact hAdS1.hTorsoEP
  have hA_e2H : J.L.eToHP + J.S1.eToH.length < 2 ^ w := by rw [hS1.len_eToH]; exact hAdS1.eToHP
  sep_step; rw [hht0_g] at *; try subst he0Src
  have hhgV_S := hS1.hg_valid; have hhgV_St := hVt.hg_valid
  have hiCap0 : J.S1.hg.incNext + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).card ≤ J.S1.hg.capI := by
    rw [hcard0]; wr_omega
  have hnumW0 : J.S1.hg.numEdges + 1 < 2 ^ w := by wr_omega
  have htotW0 : J.S1.hg.totalInc + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).card < 2 ^ w := by
    rw [hcard0]; wr_omega
  have hvDegW0 : ∀ lv ∈ J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0),
      J.S1.hg.vDeg.getD (J.vOff + lv) 0 + 1 < 2 ^ w := fun lv hlv => by
    have := hvDegW (J.vOff + lv) (hinc0V lv hlv); wr_omega
  have hkW0 : (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).card + 1 < 2 ^ w := by rw [hcard0]; exact hkW
  have hAdHgS_d := hAdS1.hgDescP; have hAdHgS_h := hAdS1.hgHdrP
  have hAdHgS_vD := hAdS1.hgVDegP; have hAdHgS_vH := hAdS1.hgVIncHeadP
  have hAdHgS_eA := hAdS1.hgEActiveP; have hAdHgS_eS := hAdS1.hgESizeP; have hAdHgS_eH := hAdS1.hgEIncHeadP
  have hAdHgS_iV := hAdS1.hgIncVP; have hAdHgS_iE := hAdS1.hgIncEP
  have hAdHgS_viP := hAdS1.hgViPrevP; have hAdHgS_viN := hAdS1.hgViNextP; have hAdHgS_eiN := hAdS1.hgEiNextP
  have hAdHgSt_eH := hAdSt.hgEIncHeadP; have hAdHgSt_iV := hAdSt.hgIncVP; have hAdHgSt_eiN := hAdSt.hgEiNextP
  sep_step from (J.L.hgL, J.S1.hg, J.St.hg, J.St.hTorsoE.getD (2 * J.te) 0, J.vOff)
  try subst he0Dst
  clear hiCap0 hnumW0 htotW0 hvDegW0 hkW0
  have hhg1_V : Sdst'.Valid := by assumption
  have hhg1_cV : Sdst'.capV = J.S1.hg.capV := by assumption
  have hhg1_cE : Sdst'.capE = J.S1.hg.capE := by assumption
  have hhg1_cI : Sdst'.capI = J.S1.hg.capI := by assumption
  have hhg1_eN : Sdst'.edgeNext = J.S1.hg.edgeNext + 1 := by assumption
  have hhg1_iN : Sdst'.incNext = J.S1.hg.incNext + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).card := by assumption
  have hhg1_num : Sdst'.numEdges = J.S1.hg.numEdges + 1 := by assumption
  have hhg1_tot : Sdst'.totalInc = J.S1.hg.totalInc + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).card := by assumption
  have hhg1_vD : ∀ v < J.S1.hg.capV, Sdst'.vDeg.getD v 0 ≤ J.S1.hg.vDeg.getD v 0 +
      if v ∈ (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).image (· + J.vOff) then 1 else 0 := by assumption
  have hhg1_ed : Sdst'.toHGraph.edges = insert J.S1.hg.edgeNext J.S1.hg.toHGraph.edges := by assumption
  have hhg1_i0 : Sdst'.toHGraph.inc J.S1.hg.edgeNext =
      (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te) 0)).image (· + J.vOff) := by assumption
  have hhg1_o : ∀ e' ≠ J.S1.hg.edgeNext, Sdst'.toHGraph.inc e' = J.S1.hg.toHGraph.inc e' := by assumption
  have he0_W : J.S1.hg.edgeNext < 2 ^ w := by have := hAdS1.eToHP; wr_omega
  sep_step -- mem[hTorsoP + h0] := he0Dst
  sep_step -- mem[eToHP + he0Dst] := h0
  sep_step; rw [hht1_g] at *; try subst he1Src
  have hinc1V' : ∀ lv ∈ J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0), J.vOff + lv < Sdst'.capV :=
    fun lv hlv => hhg1_cV.symm ▸ hinc1V lv hlv
  have heCap1 : Sdst'.edgeNext < Sdst'.capE := by rw [hhg1_eN, hhg1_cE]; wr_omega
  have hiCap1 : Sdst'.incNext + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).card ≤ Sdst'.capI := by
    rw [hhg1_iN, hhg1_cI, hcard0, hcard1]; wr_omega
  have hnumW1 : Sdst'.numEdges + 1 < 2 ^ w := by rw [hhg1_num]; wr_omega
  have htotW1 : Sdst'.totalInc + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).card < 2 ^ w := by
    rw [hhg1_tot, hcard0, hcard1]; wr_omega
  have hvDegW1 : ∀ lv ∈ J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0),
      Sdst'.vDeg.getD (J.vOff + lv) 0 + 1 < 2 ^ w := fun lv hlv => by
    have h1 := hhg1_vD (J.vOff + lv) (hinc1V lv hlv)
    have h2 := hvDegW (J.vOff + lv) (hinc1V lv hlv)
    split_ifs at h1 <;> wr_omega
  have hkW1 : (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).card + 1 < 2 ^ w := by rw [hcard1]; exact hkW
  have hAdHg1_vD : J.L.hgL.vDegP + Sdst'.capV < 2 ^ w := by rw [hhg1_cV]; exact hAdHgS_vD
  have hAdHg1_vH : J.L.hgL.vIncHeadP + Sdst'.capV < 2 ^ w := by rw [hhg1_cV]; exact hAdHgS_vH
  have hAdHg1_eA : J.L.hgL.eActiveP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eA
  have hAdHg1_eS : J.L.hgL.eSizeP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eS
  have hAdHg1_eH : J.L.hgL.eIncHeadP + Sdst'.capE < 2 ^ w := by rw [hhg1_cE]; exact hAdHgS_eH
  have hAdHg1_iV : J.L.hgL.incVP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_iV
  have hAdHg1_iE : J.L.hgL.incEP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_iE
  have hAdHg1_viP : J.L.hgL.viPrevP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_viP
  have hAdHg1_viN : J.L.hgL.viNextP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_viN
  have hAdHg1_eiN : J.L.hgL.eiNextP + Sdst'.capI < 2 ^ w := by rw [hhg1_cI]; exact hAdHgS_eiN
  sep_step from (J.L.hgL, Sdst', J.St.hg, J.St.hTorsoE.getD (2 * J.te + 1) 0, J.vOff)
  clear hinc1V' heCap1 hiCap1 hnumW1 htotW1 hvDegW1 hkW1
    hAdHg1_vD hAdHg1_vH hAdHg1_eA hAdHg1_eS hAdHg1_eH hAdHg1_iV hAdHg1_iE hAdHg1_viP hAdHg1_viN hAdHg1_eiN
  have he1_W : J.S1.hg.edgeNext + 1 < 2 ^ w := by have := hAdS1.eToHP; wr_omega
  rw [hhg1_eN]
  sep_step -- mem[hTorsoP + h1] := he1Dst
  sep_step -- mem[eToHP + he1Dst] := h1
  wr_set S' : SBDState :=
    { J.S1 with
      hTorsoE := (J.S1.hTorsoE.set (2 * J.teNew) J.S1.hg.edgeNext).set (2 * J.teNew + 1) (J.S1.hg.edgeNext + 1)
      hg := Sdst'_1
      eToH := (J.S1.eToH.set J.S1.hg.edgeNext (2 * J.teNew)).set (J.S1.hg.edgeNext + 1) (2 * J.teNew + 1) }
  have hPost : CopyOneIntEdgeHGPost J S' := by
    have hhg2_V : Sdst'_1.Valid := by assumption
    have hhg2_cV : Sdst'_1.capV = Sdst'.capV := by assumption
    have hhg2_cE : Sdst'_1.capE = Sdst'.capE := by assumption
    have hhg2_cI : Sdst'_1.capI = Sdst'.capI := by assumption
    have hhg2_eN : Sdst'_1.edgeNext = Sdst'.edgeNext + 1 := by assumption
    have hhg2_iN : Sdst'_1.incNext = Sdst'.incNext + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).card := by assumption
    have hhg2_num : Sdst'_1.numEdges = Sdst'.numEdges + 1 := by assumption
    have hhg2_tot : Sdst'_1.totalInc = Sdst'.totalInc + (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).card := by assumption
    have hhg2_vD : ∀ v < Sdst'.capV, Sdst'_1.vDeg.getD v 0 ≤ Sdst'.vDeg.getD v 0 +
        if v ∈ (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).image (· + J.vOff) then 1 else 0 := by assumption
    have hhg2_ed : Sdst'_1.toHGraph.edges = insert Sdst'.edgeNext Sdst'.toHGraph.edges := by assumption
    have hhg2_i1 : Sdst'_1.toHGraph.inc Sdst'.edgeNext =
        (J.St.hg.toHGraph.inc (J.St.hTorsoE.getD (2 * J.te + 1) 0)).image (· + J.vOff) := by assumption
    have hhg2_o : ∀ e' ≠ Sdst'.edgeNext, Sdst'_1.toHGraph.inc e' = Sdst'.toHGraph.inc e' := by assumption
    have hSV' : S'.StructValid :=
      ⟨hS1.len_nActive, hS1.len_nIsLeaf, hS1.len_nLeafEdge, hS1.len_nDeg, hS1.len_nSize,
       hS1.len_nParEdge, hS1.len_nEdgeHead, hS1.len_teActive, hS1.len_teAdhHead, hS1.len_teAdhLen,
       hS1.len_hNode, hS1.len_hOpp, hS1.len_hEdge, hS1.len_hPrev, hS1.len_hNext,
       by simp [S', hS1.len_hTorsoE], hS1.len_aVert, hS1.len_aNext,
       by dsimp only [S']; rw [hhg2_cV, hhg1_cV, hS1.len_vGlob],
       by dsimp only [S']; rw [hhg2_cE, hhg1_cE, List.length_set, List.length_set, hS1.len_eToH],
       hS1.len_gMark, hS1.nodeNext_le, hS1.teNext_pos, hS1.teNext_le, hS1.adhNext_pos, hS1.adhNext_le,
       by dsimp only [S']; rw [hhg2_cV, hhg1_cV]; exact hS1.vNext_le, hhg2_V, hS1.gMark_zero⟩
    refine ⟨hSV', ⟨rfl, rfl, rfl, rfl, hhg2_cV.trans hhg1_cV, hhg2_cE.trans hhg1_cE, hhg2_cI.trans hhg1_cI⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨by dsimp only [S']; rw [hhg2_eN, hhg1_eN],
       by dsimp only [S']; rw [hhg2_iN, hhg1_iN, hcard0, hcard1]; wr_omega,
       by dsimp only [S']; rw [hhg2_num, hhg1_num],
       by dsimp only [S']; rw [hhg2_tot, hhg1_tot, hcard0, hcard1]; wr_omega,
       fun lv hlv => by
         dsimp only [S']
         have h2 := hhg2_vD lv (hhg1_cV.symm ▸ hlv)
         have h1 := hhg1_vD lv hlv
         split_ifs at h1 h2 <;> wr_omega,
       by dsimp only [S']; rw [hhg2_ed, hhg1_eN, hhg1_ed],
       by dsimp only [S']; rw [hhg2_o J.S1.hg.edgeNext (by rw [hhg1_eN]; wr_omega), hhg1_i0],
       by dsimp only [S']; rw [← hhg1_eN, hhg2_i1],
       fun e' h1 h2 => by dsimp only [S']; rw [hhg2_o e' (by rw [hhg1_eN]; exact h2), hhg1_o e' h1],
       rfl, rfl⟩⟩
  have hAdS' : J.L.AddrsOk S' w :=
    ⟨hAdS1.descP, hAdS1.hdrP, hAdS1.hgDescP, hAdS1.hgHdrP,
     by rw [hPost.caps.2.2.2.2.1]; exact hAdS1.hgVDegP,
     by rw [hPost.caps.2.2.2.2.1]; exact hAdS1.hgVIncHeadP,
     by rw [hPost.caps.2.2.2.2.1]; exact hAdS1.hgVMarkP,
     by rw [hPost.caps.2.2.2.2.2.1]; exact hAdS1.hgEActiveP,
     by rw [hPost.caps.2.2.2.2.2.1]; exact hAdS1.hgESizeP,
     by rw [hPost.caps.2.2.2.2.2.1]; exact hAdS1.hgEIncHeadP,
     by rw [hPost.caps.2.2.2.2.2.1]; exact hAdS1.hgEMarkP,
     by rw [hPost.caps.2.2.2.2.2.2]; exact hAdS1.hgIncVP,
     by rw [hPost.caps.2.2.2.2.2.2]; exact hAdS1.hgIncEP,
     by rw [hPost.caps.2.2.2.2.2.2]; exact hAdS1.hgViPrevP,
     by rw [hPost.caps.2.2.2.2.2.2]; exact hAdS1.hgViNextP,
     by rw [hPost.caps.2.2.2.2.2.2]; exact hAdS1.hgEiNextP,
     hAdS1.nActiveP, hAdS1.nIsLeafP, hAdS1.nLeafEdgeP, hAdS1.nDegP, hAdS1.nSizeP,
     hAdS1.nParEdgeP, hAdS1.nEdgeHeadP, hAdS1.teActiveP, hAdS1.teAdhHeadP, hAdS1.teAdhLenP,
     hAdS1.hNodeP, hAdS1.hOppP, hAdS1.hEdgeP, hAdS1.hPrevP, hAdS1.hNextP, hAdS1.hTorsoEP,
     hAdS1.aVertP, hAdS1.aNextP, by rw [hPost.caps.2.2.2.2.1]; exact hAdS1.vGlobP,
     by rw [hPost.caps.2.2.2.2.2.1]; exact hAdS1.eToHP, hAdS1.gMarkP⟩
  refine SE.ret (v := 0) (n := 2) (c' := _)
    (EvalsTo.const (by have := hAdS1.descP; wr_omega)) rfl rfl ?_
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (le_of_eq (show _ = sbdAssn J.L S' * sbdAssn J.Lt J.St from by
    simp only [List.prod_cons, List.prod_nil, mul_one,
      sbdAssn_unfold, sbdEdgeAssn_unfold, sbdArenaAssn_unfold, hgAssn_unfold_rep]
    dsimp only [S']
    ac_rfl))) ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of S' le_rfl) le_rfl)
  rw [mul_assoc, mul_assoc]
  refine Assn.le_pure_mul ⟨rfl, rfl, hPost, hAdS'⟩ ?_
  rw [← mul_assoc (sbdAssn J.L S'), mul_comm ($ _)]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by rw [hcard0, hcard1]; push_cast; wr_omega))

theorem sbdCopyOneIntEdge_meets {w : ℕ} {p : Program} {f metaP hgP : ℕ}
    (hp : p.procs[f]? = some (sbdCopyOneIntEdge metaP hgP))
    (hMeta : Meets w p metaP ((sbdCopyOneIntEdgeMetaSpec w).withCost fun I _ =>
      80 * I.St.teAdhLen.getD I.te 0 + 420))
    (hHG : Meets w p hgP ((sbdCopyOneIntEdgeHGSpec w).withCost fun J _ =>
      500 * J.St.teAdhLen.getD J.te 0 + 400)) :
    Meets w p f ((sbdCopyOneIntEdgeSpec w).withCost fun I _ =>
      600 * I.St.teAdhLen.getD I.te 0 + 850) := by
  sep_enter I with hS hVt hint huLt hvLt huvNe hdllU hdllV hdisjUV hadhV hinc0V hinc1V
    hteCap hadhCap heCap hiCap hnumW htotW hvDegW h2teW hkW hAdS hAdSt
  sep_step from I
  have hM : CopyOneIntEdgeMetaPost I S1 := by assumption
  have hAd1 : I.L.AddrsOk S1 w := by assumption
  have hSV1 := hM.structV
  have hteCap1 : I.S.teNext < S1.capTE := by rw [hM.caps.2.1]; exact hteCap
  have hinc0V1 : ∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * I.te) 0), I.vOff + lv < S1.hg.capV := by
    rw [hM.caps.2.2.2.2]; exact hinc0V
  have hinc1V1 : ∀ lv ∈ I.St.hg.toHGraph.inc (I.St.hTorsoE.getD (2 * I.te + 1) 0), I.vOff + lv < S1.hg.capV := by
    rw [hM.caps.2.2.2.2]; exact hinc1V
  have heCap1 : S1.hg.edgeNext + 2 ≤ S1.hg.capE := by rw [hM.caps.2.2.2.2]; exact heCap
  have hiCap1 : S1.hg.incNext + 2 * I.St.teAdhLen.getD I.te 0 ≤ S1.hg.capI := by rw [hM.caps.2.2.2.2]; exact hiCap
  have hnumW1 : S1.hg.numEdges + 2 < 2 ^ w := by rw [hM.caps.2.2.2.2]; exact hnumW
  have htotW1 : S1.hg.totalInc + 2 * I.St.teAdhLen.getD I.te 0 < 2 ^ w := by rw [hM.caps.2.2.2.2]; exact htotW
  have hvDegW1 : ∀ lv < S1.hg.capV, S1.hg.vDeg.getD lv 0 + 2 < 2 ^ w := by rw [hM.caps.2.2.2.2]; exact hvDegW
  sep_step from (⟨I.L, I.Lt, S1, I.St, I.G_t, I.te, I.S.teNext, I.vOff⟩ : CopyOneIntEdgeHGIn)
  have hH : CopyOneIntEdgeHGPost ⟨I.L, I.Lt, S1, I.St, I.G_t, I.te, I.S.teNext, I.vOff⟩ S' := by assumption
  have hAd' : I.L.AddrsOk S' w := by assumption
  have hPost : CopyOneIntEdgePost I S' := by
    have hhg_eq : S1.hg = I.S.hg := hM.caps.2.2.2.2
    have hP := hH.pres_meta
    have hR := hH.hg_res; dsimp only at hR
    rw [hhg_eq, hM.pres.2.2.2.2.2.2.1, hM.pres.2.2.2.2.2.2.2.2.1] at hR
    refine ⟨hH.structV,
      ⟨hH.caps.1.trans hM.caps.1, hH.caps.2.1.trans hM.caps.2.1, hH.caps.2.2.1.trans hM.caps.2.2.1,
       hH.caps.2.2.2.1.trans hM.caps.2.2.2.1, by rw [hH.caps.2.2.2.2.1, hhg_eq],
       by rw [hH.caps.2.2.2.2.2.1, hhg_eq], by rw [hH.caps.2.2.2.2.2.2, hhg_eq]⟩,
      ⟨hP.1.trans hM.hdr.1, hP.2.1.trans hM.hdr.2.1, hP.2.2.1.trans hM.hdr.2.2.1,
       hP.2.2.2.1.trans hM.hdr.2.2.2.1, hP.2.2.2.2.1.trans hM.hdr.2.2.2.2⟩,
      ⟨hP.2.2.2.2.2.1.trans hM.pres.1, hP.2.2.2.2.2.2.1.trans hM.pres.2.1,
       hP.2.2.2.2.2.2.2.1.trans hM.pres.2.2.1, hP.2.2.2.2.2.2.2.2.1.trans hM.pres.2.2.2.1,
       hP.2.2.2.2.2.2.2.2.2.1.trans hM.pres.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1.trans hM.pres.2.2.2.2.2.1,
       hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.pres.2.2.2.2.2.2.2.1,
       hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hM.pres.2.2.2.2.2.2.2.2.2⟩,
      ⟨hP.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.te_new.1,
       hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.te_new.2.1,
       hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.te_new.2.2.1,
       hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.te_new.2.2.2⟩,
      ⟨hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.adh_new.1,
       fun te' hne => by rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hM.adh_new.2.1 te' hne,
       fun s hs => by rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hM.adh_new.2.2.1 s hs,
       by rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hM.adh_new.2.2.2⟩,
      by rw [hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.1]; exact hM.dll_u,
      by rw [hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.1]; exact hM.dll_v,
      fun y hy1 hy2 => by rw [hP.2.2.2.2.2.2.2.2.2.2.2.1]; exact hM.dll_other y hy1 hy2,
      fun h h1 h2 h3 h4 => by rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hM.dll_slots_other h h1 h2 h3 h4,
      hR⟩
  sep_step -- return teNew

end MinorDecomp
