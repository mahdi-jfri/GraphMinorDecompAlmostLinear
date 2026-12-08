module

public import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Wram.FastArithHook

/-!
# The two new arena hyperedges of a split (Korhonen, Lemma 8.2)

Part of the setup step of `sbdSplit` (Korhonen, Lemma 8.2, `lem:sbdchippingalgo`). When a node
`t` is split by a set `C`, the new tree edge gets two half-edges `h₁ = 2·teNew` (at `t`) and
`h₂ = h₁ + 1` (at the new node `t_C`). Each half-edge stands for one new hyperedge of the torso
arena: `heT` at `t` with vertex set `bd(C)`, and `heTC` at `t_C`, a copy of `heT` on fresh local
vertices of `t_C`. The procedure `sbdSplitSetupArena` adds both hyperedges and records the links
`hTorsoE[h] = e` and `eToH[e] = h`. Its cost is linear in `|bd(C)|`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Adds the arena hyperedge `heT` on the local vertices `bd[0..bdLen-1]`, links it to the
half-edge `h1`, then adds `heTC` as a copy of `heT` on fresh local vertices and links it to
`h1 + 1`. -/
wram_def sbdSplitSetupArena (addEdgeP addIncListP copyGlobP : ℕ)
    (hgDescP, bdOutP, bdLen, hTorsoEP, eToHP, h1, vGlobP, gMarkP, touchedP, vNext, out2P) {
  heT := addEdgeP(hgDescP)
  x := addIncListP(hgDescP, heT, bdOutP, bdLen)
  mem[hTorsoEP + h1] := heT
  mem[eToHP + heT] := h1
  heTC := addEdgeP(hgDescP)
  x := copyGlobP(hgDescP, vGlobP, gMarkP, touchedP, heT, heTC, vNext, 0, out2P)
  h2 := h1 + 1
  mem[hTorsoEP + h2] := heTC
  mem[eToHP + heTC] := h2
  return 0
}

/-- Input of `sbdSplitSetupArenaSpec`: the arena store, the buffer holding `bd(C)` in its first
`bdLen` cells, the half-edge links, the global-vertex tables and the first free local vertex. -/
structure SplitArenaIn where
  hgL : HGLayout
  hg : HGState
  bd : List ℕ
  bdLen : ℕ
  hTorsoE : List ℕ
  eToH : List ℕ
  h1 : ℕ
  vGlob : List ℕ
  gMark : List ℕ
  touched : List ℕ
  vNext : ℕ

/-- What `sbdSplitSetupArena` guarantees about the new arena `hg'`, the new global-vertex tables
and the new values `vNext'`, `tLen'`. The hyperedge `heT = I.hg.edgeNext` has vertex set
`bd[0..bdLen-1]`, and `heTC = heT + 1` has fresh local vertices with the same global vertices. -/
structure SplitArenaPost (I : SplitArenaIn) (hg' : HGState) (vGlob' gMark' touched' : List ℕ)
    (vNext' tLen' : ℕ) : Prop where
  valid : hg'.Valid
  capV : hg'.capV = I.hg.capV
  capE : hg'.capE = I.hg.capE
  capI : hg'.capI = I.hg.capI
  eN : hg'.edgeNext = I.hg.edgeNext + 2
  iN : hg'.incNext = I.hg.incNext + 2 * I.bdLen
  num : hg'.numEdges = I.hg.numEdges + 2
  tot : hg'.totalInc = I.hg.totalInc + 2 * I.bdLen
  edges : hg'.toHGraph.edges =
    insert (I.hg.edgeNext + 1) (insert I.hg.edgeNext I.hg.toHGraph.edges)
  inc_heT : hg'.toHGraph.inc I.hg.edgeNext = (I.bd.take I.bdLen).toFinset
  inc_old : ∀ e ∈ I.hg.toHGraph.edges, hg'.toHGraph.inc e = I.hg.toHGraph.inc e
  vDeg : ∀ v < I.hg.capV, hg'.vDeg.getD v 0 ≤ I.hg.vDeg.getD v 0 + 2
  vG_len : vGlob'.length = I.vGlob.length
  gM_len : gMark'.length = I.gMark.length
  tc_len : touched'.length = I.touched.length
  vN_lo : I.vNext ≤ vNext'
  vN_hi : vNext' ≤ I.vNext + I.bdLen
  tL_hi : tLen' ≤ I.bdLen
  vG_old : ∀ lv < I.vNext, vGlob'.getD lv 0 = I.vGlob.getD lv 0
  dst_p : ∀ lv ∈ hg'.toHGraph.inc (I.hg.edgeNext + 1),
    lv < vNext' ∧ vGlob'.getD lv 0 < I.gMark.length ∧ gMark'.getD (vGlob'.getD lv 0) 0 = lv + 1
  dst_img : (hg'.toHGraph.inc (I.hg.edgeNext + 1)).image (fun lv => vGlob'.getD lv 0) =
    (I.bd.take I.bdLen).toFinset.image (fun lu => I.vGlob.getD lu 0)
  gM_inv : ∀ gx < I.gMark.length, 0 < gMark'.getD gx 0 →
    gMark'.getD gx 0 - 1 < vNext' ∧ vGlob'.getD (gMark'.getD gx 0 - 1) 0 = gx
  gM_new : ∀ gx < I.gMark.length, I.gMark.getD gx 0 = 0 → 0 < gMark'.getD gx 0 →
    I.vNext ≤ gMark'.getD gx 0 - 1
  tc_b : ∀ j < tLen', touched'.getD j 0 < I.gMark.length
  tc_nz : ∀ gx < I.gMark.length, gMark'.getD gx 0 ≠ 0 → ∃ j < tLen', touched'.getD j 0 = gx

/-- Specification of `sbdSplitSetupArena`. The local vertices of `bd[0..bdLen-1]` are distinct,
lie below `vNext`, and have distinct global vertices. All marks of `gMark` are zero. -/
def sbdSplitSetupArenaSpec (w : ℕ) : Spec SplitArenaIn where
  pre := fun I args =>
    ⨆ (bdP : ℕ) (hteP : ℕ) (etP : ℕ) (vgP : ℕ) (gmP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [I.hgL.descP, bdP, I.bdLen, hteP, etP, I.h1, vgP, gmP, tcP, I.vNext, o2P] ∧
        I.hg.Valid ∧ I.bdLen ≤ I.bd.length ∧ (I.bd.take I.bdLen).Nodup ∧
        (∀ v ∈ I.bd.take I.bdLen, v < I.vNext ∧ I.vGlob.getD v 0 < I.gMark.length) ∧
        (∀ v₁ ∈ I.bd.take I.bdLen, ∀ v₂ ∈ I.bd.take I.bdLen,
          I.vGlob.getD v₁ 0 = I.vGlob.getD v₂ 0 → v₁ = v₂) ∧
        (∀ gx < I.gMark.length, I.gMark.getD gx 0 = 0) ∧
        I.vGlob.length = I.hg.capV ∧ I.vNext + I.bdLen ≤ I.hg.capV ∧
        I.bdLen ≤ I.touched.length ∧
        I.hg.edgeNext + 2 ≤ I.hg.capE ∧ I.hg.incNext + 2 * I.bdLen ≤ I.hg.capI ∧
        I.hg.totalInc + 2 * I.bdLen < 2 ^ w ∧
        (∀ v < I.hg.capV, I.hg.vDeg.getD v 0 + 2 < 2 ^ w) ∧
        I.hg.numEdges + 2 < 2 ^ w ∧ I.vNext + I.bdLen + 1 < 2 ^ w ∧
        I.h1 + 1 < I.hTorsoE.length ∧ I.hg.edgeNext + 1 < I.eToH.length ∧
        I.hgL.descP + 13 < 2 ^ w ∧ I.hgL.hdrP + 4 < 2 ^ w ∧
        I.hgL.vDegP + I.hg.capV < 2 ^ w ∧ I.hgL.vIncHeadP + I.hg.capV < 2 ^ w ∧
        I.hgL.eActiveP + I.hg.capE < 2 ^ w ∧ I.hgL.eSizeP + I.hg.capE < 2 ^ w ∧
        I.hgL.eIncHeadP + I.hg.capE < 2 ^ w ∧
        I.hgL.incVP + I.hg.capI < 2 ^ w ∧ I.hgL.incEP + I.hg.capI < 2 ^ w ∧
        I.hgL.viPrevP + I.hg.capI < 2 ^ w ∧ I.hgL.viNextP + I.hg.capI < 2 ^ w ∧
        I.hgL.eiNextP + I.hg.capI < 2 ^ w ∧
        bdP + I.bd.length < 2 ^ w ∧ hteP + I.hTorsoE.length < 2 ^ w ∧
        etP + I.eToH.length < 2 ^ w ∧ vgP + I.vGlob.length < 2 ^ w ∧
        gmP + I.gMark.length < 2 ^ w ∧ tcP + I.touched.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
      hgAssn I.hgL I.hg * Assn.list bdP I.bd * Assn.list hteP I.hTorsoE *
      Assn.list etP I.eToH * Assn.list vgP I.vGlob * Assn.list gmP I.gMark *
      Assn.list tcP I.touched * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun I args r =>
    ⨆ (bdP : ℕ) (hteP : ℕ) (etP : ℕ) (vgP : ℕ) (gmP : ℕ) (tcP : ℕ) (o2P : ℕ)
      (hg' : HGState) (vGlob' : List ℕ) (gMark' : List ℕ) (touched' : List ℕ)
      (vNext' : ℕ) (tLen' : ℕ),
      ⌜args = [I.hgL.descP, bdP, I.bdLen, hteP, etP, I.h1, vgP, gmP, tcP, I.vNext, o2P] ∧
        r = 0 ∧ SplitArenaPost I hg' vGlob' gMark' touched' vNext' tLen'⌝ *
      hgAssn I.hgL hg' * Assn.list bdP I.bd *
      Assn.list hteP ((I.hTorsoE.set I.h1 I.hg.edgeNext).set (I.h1 + 1) (I.hg.edgeNext + 1)) *
      Assn.list etP ((I.eToH.set I.hg.edgeNext I.h1).set (I.hg.edgeNext + 1) (I.h1 + 1)) *
      Assn.list vgP vGlob' * Assn.list gmP gMark' * Assn.list tcP touched' *
      (o2P ↦ vNext') * (o2P + 1 ↦ tLen')

set_option maxHeartbeats 800000 in
/-- Verification of `sbdSplitSetupArena`, with cost linear in `bdLen`. -/
theorem sbdSplitSetupArena_meets {w : ℕ} {p : Program} {f addEdgeP addIncListP copyGlobP : ℕ}
    (hp : p.procs[f]? = some (sbdSplitSetupArena addEdgeP addIncListP copyGlobP))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (haddL : Meets w p addIncListP ((hgAddIncListSpec w).withCost fun x _ => 240 * x.2.2.2.2 + 50))
    (hcopy : Meets w p copyGlobP ((sbdCopyEdgeGlobSpec w).withCost fun x _ =>
      320 * (x.2.1.toHGraph.inc x.2.2.2.2.2.1).card + 120)) :
    Meets w p f ((sbdSplitSetupArenaSpec w).withCost fun I _ => 560 * I.bdLen + 390) := by
  sep_enter ⟨L, S, bd, bdLen, hTE, eTH, h1, vGlob, gMark, touched, vNext⟩
    with hhgV hbdLen hnd hbd_p hbd_inj hgM0 hlenVG hvNcap htcCap heCap hiCap htotW hdegW hnumW
      hvNW hh1_lt heN_lt hA_d hA_h hA_vD hA_vH hA_eA hA_eS hA_eH hA_iV hA_iE hA_viP hA_viN hA_eiN
      hbdP hteP hetP hvgP hgmP htcP ho2P
  -- `heT := addEdgeP(hgDescP)`
  have heN_lt_cap : S.edgeNext < S.capE := by wr_omega
  have hnum1 : S.numEdges + 1 < 2 ^ w := by wr_omega
  sep_step from (L, S)
  clear heN_lt_cap hnum1
  have hfA := hg_addEdge_fields S
  have hhg_aV : S.addEdge.Valid := by assumption
  have hhg_a_edges : S.addEdge.toHGraph.edges = insert S.edgeNext S.toHGraph.edges := by assumption
  have hhg_a_emp : S.addEdge.toHGraph.inc S.edgeNext = ∅ := by assumption
  have hhg_a_other : ∀ e' ≠ S.edgeNext, S.addEdge.toHGraph.inc e' = S.toHGraph.inc e' := by
    assumption
  generalize S.addEdge = hg_a at hfA hhg_aV hhg_a_edges hhg_a_emp hhg_a_other ⊢
  -- `x := addIncListP(hgDescP, heT, bdOutP, bdLen)`
  have hbd_lt_capV : ∀ v ∈ bd.take bdLen, v < hg_a.capV := fun v hv => by
    rw [hfA.1]; have := (hbd_p v hv).1; wr_omega
  have hA_vDa : L.vDegP + hg_a.capV < 2 ^ w := hfA.1.symm ▸ hA_vD
  have hA_vHa : L.vIncHeadP + hg_a.capV < 2 ^ w := hfA.1.symm ▸ hA_vH
  have hA_eSa : L.eSizeP + hg_a.capE < 2 ^ w := hfA.2.1.symm ▸ hA_eS
  have hA_eHa : L.eIncHeadP + hg_a.capE < 2 ^ w := hfA.2.1.symm ▸ hA_eH
  have hA_iVa : L.incVP + hg_a.capI < 2 ^ w := hfA.2.2.1.symm ▸ hA_iV
  have hA_iEa : L.incEP + hg_a.capI < 2 ^ w := hfA.2.2.1.symm ▸ hA_iE
  have hA_viPa : L.viPrevP + hg_a.capI < 2 ^ w := hfA.2.2.1.symm ▸ hA_viP
  have hA_viNa : L.viNextP + hg_a.capI < 2 ^ w := hfA.2.2.1.symm ▸ hA_viN
  have hA_eiNa : L.eiNextP + hg_a.capI < 2 ^ w := hfA.2.2.1.symm ▸ hA_eiN
  have hheT_in_a : S.edgeNext ∈ hg_a.toHGraph.edges := by
    rw [hhg_a_edges]; exact Finset.mem_insert_self _ _
  have hiN_a : hg_a.incNext + bdLen ≤ hg_a.capI := by rw [hfA.2.2.2.2.1, hfA.2.2.1]; wr_omega
  have hbdW_a : bdLen < 2 ^ w := by wr_omega
  have htot_a : hg_a.totalInc + bdLen < 2 ^ w := by rw [hfA.2.2.2.2.2.2.1]; wr_omega
  have hdeg_a : ∀ lv < hg_a.capV, hg_a.vDeg.getD lv 0 + 1 < 2 ^ w := fun lv hlv => by
    rw [hfA.2.2.2.2.2.2.2]; have := hdegW lv (hfA.1 ▸ hlv); wr_omega
  sep_step from (L, hg_a, S.edgeNext, bd, bdLen)
  clear hA_vDa hA_vHa hA_eSa hA_eHa hA_iVa hA_iEa hA_viPa hA_viNa hA_eiNa hdeg_a hbd_lt_capV
    hheT_in_a hiN_a hbdW_a htot_a
  have hhg_bV : S'.Valid := by assumption
  have hhg_b_capV : S'.capV = S.capV := by rw [‹S'.capV = hg_a.capV›, hfA.1]
  have hhg_b_capE : S'.capE = S.capE := by rw [‹S'.capE = hg_a.capE›, hfA.2.1]
  have hhg_b_capI : S'.capI = S.capI := by rw [‹S'.capI = hg_a.capI›, hfA.2.2.1]
  have hhg_b_eN : S'.edgeNext = S.edgeNext + 1 := by
    rw [‹S'.edgeNext = hg_a.edgeNext›, hfA.2.2.2.1]
  have hhg_b_iN : S'.incNext = S.incNext + bdLen := by
    rw [‹S'.incNext = hg_a.incNext + bdLen›, hfA.2.2.2.2.1]
  have hhg_b_tot : S'.totalInc = S.totalInc + bdLen := by
    rw [‹S'.totalInc = hg_a.totalInc + bdLen›, hfA.2.2.2.2.2.2.1]
  have hhg_b_edges : S'.toHGraph.edges = insert S.edgeNext S.toHGraph.edges := by
    rw [‹S'.toHGraph.edges = hg_a.toHGraph.edges›, hhg_a_edges]
  have hhg_b_inc_heT : S'.toHGraph.inc S.edgeNext = (bd.take bdLen).toFinset := by assumption
  have hhg_b_inc_other : ∀ e' ≠ S.edgeNext, S'.toHGraph.inc e' = S.toHGraph.inc e' :=
    fun e' hne => by
      rw [‹∀ e' ≠ S.edgeNext, S'.toHGraph.inc e' = hg_a.toHGraph.inc e'› e' hne,
        hhg_a_other e' hne]
  -- `mem[hTorsoEP + h1] := heT`, `mem[eToHP + heT] := h1`
  sep_step
  sep_step
  -- `heTC := addEdgeP(hgDescP)`
  have hhg_b_num : S'.numEdges = S.numEdges + 1 := by
    rw [hhg_bV.numEdges_eq, hhg_b_edges, Finset.card_insert_of_notMem
      (fun hm => Nat.lt_irrefl _ (hhgV.mem_edges_iff.mp hm).1), ← hhgV.numEdges_eq]
  have hvDeg_b_le : ∀ lv < S.capV, S'.vDeg.getD lv 0 ≤ S.vDeg.getD lv 0 + 1 := fun lv hlv => by
    rw [hhg_bV.vDeg_eq_card_incEdges (hhg_b_capV.symm ▸ hlv), hhgV.vDeg_eq_card_incEdges hlv]
    have hsub : S'.toHGraph.incEdges lv ⊆ insert S.edgeNext (S.toHGraph.incEdges lv) := by
      intro e he; rw [HGraph.incEdges, Finset.mem_filter, hhg_b_edges, Finset.mem_insert] at he
      rcases he.1 with rfl | heS
      · exact Finset.mem_insert_self _ _
      · have h2 := he.2
        rw [hhg_b_inc_other e (Nat.ne_of_lt (hhgV.mem_edges_iff.mp heS).1)] at h2
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heS, h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hA_eA_b : L.eActiveP + S'.capE < 2 ^ w := hhg_b_capE.symm ▸ hA_eA
  have hA_eS_b : L.eSizeP + S'.capE < 2 ^ w := hhg_b_capE.symm ▸ hA_eS
  have hA_eH_b : L.eIncHeadP + S'.capE < 2 ^ w := hhg_b_capE.symm ▸ hA_eH
  have heN_b_lt : S'.edgeNext < S'.capE := by rw [hhg_b_eN, hhg_b_capE]; wr_omega
  have hnum_b_W : S'.numEdges + 1 < 2 ^ w := by rw [hhg_b_num]; wr_omega
  sep_step from (L, S')
  clear hA_eA_b hA_eS_b hA_eH_b hfA hhg_aV hhg_a_edges hhg_a_emp hhg_a_other heN_b_lt hnum_b_W
  have hfC := hg_addEdge_fields S'
  have hhg_cV : S'.addEdge.Valid := by assumption
  have hhg_c_edges : S'.addEdge.toHGraph.edges = insert S'.edgeNext S'.toHGraph.edges := by
    assumption
  have hhg_c_emp : S'.addEdge.toHGraph.inc S'.edgeNext = ∅ := by assumption
  have hhg_c_other : ∀ e' ≠ S'.edgeNext, S'.addEdge.toHGraph.inc e' = S'.toHGraph.inc e' := by
    assumption
  generalize S'.addEdge = hg_c at hfC hhg_cV hhg_c_edges hhg_c_emp hhg_c_other ⊢
  -- `x := copyGlobP(hgDescP, vGlobP, gMarkP, touchedP, heT, heTC, vNext, 0, out2P)`
  have hne_st_c : S.edgeNext ≠ S'.edgeNext := by rw [hhg_b_eN]; exact (Nat.succ_ne_self _).symm
  have hheT_in_c : S.edgeNext ∈ hg_c.toHGraph.edges := by
    rw [hhg_c_edges, hhg_b_edges]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hheTC_in_c : S'.edgeNext ∈ hg_c.toHGraph.edges := by
    rw [hhg_c_edges]; exact Finset.mem_insert_self _ _
  have hheT_inc_c : hg_c.toHGraph.inc S.edgeNext = (bd.take bdLen).toFinset := by
    rw [hhg_c_other _ hne_st_c, hhg_b_inc_heT]
  have hheT_card_c : (hg_c.toHGraph.inc S.edgeNext).card = bdLen := by
    rw [hheT_inc_c, List.toFinset_card_of_nodup hnd, List.length_take]; wr_omega
  have hhg_c_capV : hg_c.capV = S.capV := hfC.1.trans hhg_b_capV
  have hhg_c_capE : hg_c.capE = S.capE := hfC.2.1.trans hhg_b_capE
  have hhg_c_capI : hg_c.capI = S.capI := hfC.2.2.1.trans hhg_b_capI
  have hdeg_c : ∀ lv < hg_c.capV, hg_c.vDeg.getD lv 0 + 1 < 2 ^ w := fun lv hlv => by
    rw [hfC.2.2.2.2.2.2.2]
    have h1' := hvDeg_b_le lv (hhg_c_capV ▸ hlv); have h2' := hdegW lv (hhg_c_capV ▸ hlv)
    wr_omega
  have hSrcB_c : ∀ lu ∈ hg_c.toHGraph.inc S.edgeNext,
      lu < vNext ∧ vGlob.getD lu 0 < gMark.length := fun lu hlu => by
    rw [hheT_inc_c, List.mem_toFinset] at hlu; exact hbd_p lu hlu
  have hSrcInj_c : ∀ lu₁ ∈ hg_c.toHGraph.inc S.edgeNext, ∀ lu₂ ∈ hg_c.toHGraph.inc S.edgeNext,
      vGlob.getD lu₁ 0 = vGlob.getD lu₂ 0 → lu₁ = lu₂ := fun lu₁ h1' lu₂ h2' heq => by
    rw [hheT_inc_c, List.mem_toFinset] at h1' h2'
    exact hbd_inj lu₁ h1' lu₂ h2' heq
  have hA_vDc : L.vDegP + hg_c.capV < 2 ^ w := hhg_c_capV.symm ▸ hA_vD
  have hA_vHc : L.vIncHeadP + hg_c.capV < 2 ^ w := hhg_c_capV.symm ▸ hA_vH
  have hA_eSc : L.eSizeP + hg_c.capE < 2 ^ w := hhg_c_capE.symm ▸ hA_eS
  have hA_eHc : L.eIncHeadP + hg_c.capE < 2 ^ w := hhg_c_capE.symm ▸ hA_eH
  have hA_iVc : L.incVP + hg_c.capI < 2 ^ w := hhg_c_capI.symm ▸ hA_iV
  have hA_iEc : L.incEP + hg_c.capI < 2 ^ w := hhg_c_capI.symm ▸ hA_iE
  have hA_viPc : L.viPrevP + hg_c.capI < 2 ^ w := hhg_c_capI.symm ▸ hA_viP
  have hA_viNc : L.viNextP + hg_c.capI < 2 ^ w := hhg_c_capI.symm ▸ hA_viN
  have hA_eiNc : L.eiNextP + hg_c.capI < 2 ^ w := hhg_c_capI.symm ▸ hA_eiN
  have hlenVG_c : vGlob.length = hg_c.capV := by rw [hlenVG, hhg_c_capV]
  have hvN_cap_c : vNext + (hg_c.toHGraph.inc S.edgeNext).card ≤ hg_c.capV := by
    rw [hheT_card_c, hhg_c_capV]; wr_omega
  have htc_cap_c : 0 + (hg_c.toHGraph.inc S.edgeNext).card ≤ touched.length := by
    rw [hheT_card_c]; wr_omega
  have hiN_cap_c : hg_c.incNext + (hg_c.toHGraph.inc S.edgeNext).card ≤ hg_c.capI := by
    rw [hheT_card_c, hfC.2.2.2.2.1, hhg_b_iN, hhg_c_capI]; wr_omega
  have htot_c : hg_c.totalInc + (hg_c.toHGraph.inc S.edgeNext).card < 2 ^ w := by
    rw [hheT_card_c, hfC.2.2.2.2.2.2.1, hhg_b_tot]; wr_omega
  have hvNW_c : vNext + (hg_c.toHGraph.inc S.edgeNext).card + 1 < 2 ^ w := by
    rw [hheT_card_c]; wr_omega
  have htcW_c : 0 + (hg_c.toHGraph.inc S.edgeNext).card < 2 ^ w := by rw [hheT_card_c]; wr_omega
  have hgm_inv0 : ∀ gx < gMark.length, 0 < gMark.getD gx 0 →
      gMark.getD gx 0 - 1 < vNext ∧ vGlob.getD (gMark.getD gx 0 - 1) 0 = gx := fun gx hgx hp => by
    rw [hgM0 gx hgx] at hp; exact (Nat.not_lt_zero 0 hp).elim
  have htc_b0 : ∀ i < 0, touched.getD i 0 < gMark.length := fun _ h => (Nat.not_lt_zero _ h).elim
  have htc_nz0 : ∀ gx < gMark.length, gMark.getD gx 0 ≠ 0 → ∃ i < 0, touched.getD i 0 = gx :=
    fun gx hgx hne => (hne (hgM0 gx hgx)).elim
  sep_step from (L, hg_c, vGlob, gMark, touched, S.edgeNext, S'.edgeNext, vNext, 0)
  clear hA_d hA_h hA_vD hA_vH hA_eS hA_eH hA_iV hA_iE hA_viP hA_viN hA_eiN
    hA_vDc hA_vHc hA_eSc hA_eHc hA_iVc hA_iEc hA_viPc hA_viNc hA_eiNc
    hdeg_c hSrcB_c hSrcInj_c hlenVG_c hvN_cap_c htc_cap_c hiN_cap_c htot_c hvNW_c htcW_c
    hne_st_c hgm_inv0 htc_b0 htc_nz0
  -- `h2 := h1 + 1`, `mem[hTorsoEP + h2] := heTC`, `mem[eToHP + heTC] := h2`
  sep_step
  rw [hhg_b_eN]
  sep_step
  sep_step
  have hPost : SplitArenaPost ⟨L, S, bd, bdLen, hTE, eTH, h1, vGlob, gMark, touched, vNext⟩
      S'_1 vGlob' gMark' touched' vNext' tLen' := by
    refine ⟨by assumption, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by assumption,
      by assumption, by assumption, by assumption, ?_, ?_, by assumption, ?_, ?_, by assumption,
      ?_, by assumption, by assumption⟩
    all_goals dsimp only
    · rw [‹S'_1.capV = hg_c.capV›, hhg_c_capV]
    · rw [‹S'_1.capE = hg_c.capE›, hhg_c_capE]
    · rw [‹S'_1.capI = hg_c.capI›, hhg_c_capI]
    · rw [‹S'_1.edgeNext = hg_c.edgeNext›, hfC.2.2.2.1, hhg_b_eN]
    · rw [‹S'_1.incNext = hg_c.incNext + (hg_c.toHGraph.inc S.edgeNext).card›, hfC.2.2.2.2.1,
        hhg_b_iN, hheT_card_c]; wr_omega
    · have hdV : S'_1.Valid := by assumption
      have hdE : S'_1.toHGraph.edges = insert (S.edgeNext + 1) (insert S.edgeNext S.toHGraph.edges) := by
        rw [‹S'_1.toHGraph.edges = hg_c.toHGraph.edges›, hhg_c_edges, hhg_b_edges, hhg_b_eN]
      rw [hdV.numEdges_eq, hdE,
        Finset.card_insert_of_notMem (fun hm => by
          rw [Finset.mem_insert] at hm
          rcases hm with h | h
          · exact Nat.succ_ne_self _ h
          · exact Nat.not_lt_of_ge (Nat.le_succ _) (hhgV.mem_edges_iff.mp h).1),
        Finset.card_insert_of_notMem (fun hm => Nat.lt_irrefl _ (hhgV.mem_edges_iff.mp hm).1),
        ← hhgV.numEdges_eq]
    · rw [‹S'_1.totalInc = hg_c.totalInc + (hg_c.toHGraph.inc S.edgeNext).card›,
        hfC.2.2.2.2.2.2.1, hhg_b_tot, hheT_card_c]; wr_omega
    · rw [‹S'_1.toHGraph.edges = hg_c.toHGraph.edges›, hhg_c_edges, hhg_b_edges, hhg_b_eN]
    · rw [‹∀ e' ≠ S'.edgeNext, S'_1.toHGraph.inc e' = hg_c.toHGraph.inc e'› _
        (by rw [hhg_b_eN]; exact (Nat.succ_ne_self _).symm), hheT_inc_c]
    · intro e heS
      have hlt := (hhgV.mem_edges_iff.mp heS).1
      have hne1 : e ≠ S'.edgeNext := by rw [hhg_b_eN]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
      rw [‹∀ e' ≠ S'.edgeNext, S'_1.toHGraph.inc e' = hg_c.toHGraph.inc e'› e hne1,
        hhg_c_other e hne1, hhg_b_inc_other e (Nat.ne_of_lt hlt)]
    · intro v hv
      have h1' := ‹∀ v < hg_c.capV, S'_1.vDeg.getD v 0 ≤ hg_c.vDeg.getD v 0 + 1› v
        (hhg_c_capV.symm ▸ hv)
      rw [hfC.2.2.2.2.2.2.2] at h1'
      exact le_trans h1' (Nat.add_le_add_right (hvDeg_b_le v hv) 1)
    · rw [← hheT_card_c]; assumption
    · have h := ‹tLen' ≤ 0 + (hg_c.toHGraph.inc S.edgeNext).card›
      rw [hheT_card_c, Nat.zero_add] at h; exact h
    · rw [← hhg_b_eN]; assumption
    · rw [← hhg_b_eN, ‹(S'_1.toHGraph.inc S'.edgeNext).image (fun lv => vGlob'.getD lv 0) =
        (hg_c.toHGraph.inc S.edgeNext).image (fun lu => vGlob.getD lu 0)›, hheT_inc_c]
    · exact fun gx hgx hz hp => (‹∀ gx < gMark.length, gMark.getD gx 0 = 0 →
        0 < gMark'.getD gx 0 → vNext ≤ gMark'.getD gx 0 - 1 ∧
        ∃ lu ∈ hg_c.toHGraph.inc S.edgeNext, vGlob.getD lu 0 = gx› gx hgx hz hp).1
  sep_step

end MinorDecomp
