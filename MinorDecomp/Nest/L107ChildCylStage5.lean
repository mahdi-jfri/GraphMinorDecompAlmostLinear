module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import MinorDecomp.Nest.L107ChildCylStage5Facts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 5 of `l107ChildCylCore` (`L107ChildCylStage5`)

Proves `l107ChildCylStage5_meets`: `l107ChildCylStage5` meets `l107ChildCylStage5Spec w` with cost
`l107ChildCylStage5Cost`, emitting the child-cylinder `encParts` header and parts `0..3` via
`l107EmitCylP0To3` and returning `cur1`.

Uses the plain-variable proof `s5Plain_meets` and heap-split lemmas from `L107ChildCylStage5Facts`,
lifting `s5PlainSpec` to `l107ChildCylStage5Spec` via `Tri.frame` and `Tri.conseq`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

private lemma s5_sz_defs (sphLen nV nE : ℕ) :
    l107CylSzLoad sphLen = 6 * sphLen + 6 ∧
    l107CylSzPeel sphLen = 17 * sphLen + 3 ∧
    l107CylSzSets sphLen nV nE =
      4 * nV + 4 * nE + 2 * sphLen + 5 + l107ChildBuildSetsScratch nV nE sphLen ∧
    l107CylSzMaps sphLen = 6 * sphLen + 4 * (3 * sphLen + 4) + 2 ∧
    l107CylCap sphLen = 3 * sphLen + 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma s5_sph_words_eq {G : Graph} {n : ℕ} (B : BandSphere G n) :
    encParts B.parts = B.words := rfl

private lemma s5_p03_parts_cap_eq (s : L107CylCoreInput) (otn : List ℕ) (c : ℕ) :
    l107CylP0To3Parts (s.emitP03In otn c) = l107CylP0To3Parts (s.emitP03In otn 0) := rfl

private lemma s5_cost_bound {n cylLen sphLen nG eLen topLen Fc ctrPortsLen vCtrLen eCtrLen
    survOutLen nSurv Ftr tailFlatLen q : ℕ}
    (hAll : l107EmitCylP0To3Cost eLen topLen Fc ctrPortsLen vCtrLen eCtrLen survOutLen nSurv +
      l107EmitCylP4To8Cost Ftr nSurv + l107EmitCylTailCost tailFlatLen q nG nSurv + 200 ≤
      12000 * (n + 1) * (cylLen + sphLen + nG + 1)) :
    l107EmitCylP0To3Cost eLen topLen Fc ctrPortsLen vCtrLen eCtrLen survOutLen nSurv + 400 ≤
      l107ChildCylStage5Cost n cylLen sphLen nG := by
  unfold l107ChildCylStage5Cost
  have h1 : 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.mul_pos (by wr_omega) (by wr_omega)
  rw [mul_assoc] at hAll ⊢
  wr_omega

private lemma s5_stage5_emit_heap_eq (s : L107CylCoreInput) (otn : List ℕ) (outP outRem : ℕ) :
    let B := s.d.sph s.o
    let nSurv := (B.l107PeelSurvKs s.m).length
    let nParts := 9 + 3 * s.q + 2 * s.nG s.o + (1 + nSurv)
    let hdrLen := nParts + 2
    let p03 := l107CylP0To3Parts (s.emitP03In otn 0)
    l107Stage5EmitHeap s otn outP outRem =
      (outP ↦ nParts) * (outP + 1 ↦ hdrLen) *
      Assn.list (outP + 2) (partEnds hdrLen p03) *
      Assn.free (outP + 6) 5 *
      Assn.free (outP + 11) (3 * s.q + 2 * s.nG s.o + (1 + nSurv)) *
      Assn.list (outP + hdrLen) p03.flatten *
      Assn.free (outP + hdrLen + p03.flatten.length) (outRem - (hdrLen + p03.flatten.length)) := rfl

attribute [local irreducible] l107EmitCylP0To3Cost l107ChildCylStage5Cost
  l107Stage1LoadHeap l107Stage1PeelHeap l107Stage2SetsHeap l107Stage4MapsHeap l107Stage5EmitHeap
  l107CylSzLoad l107CylSzPeel l107CylSzSets l107CylSzMaps l107CylCap l107CylOutCap
  l107CylP0To3Parts BandSphere.words encodeCylinder

set_option maxHeartbeats 800000 in
/-- Stage 5 (`l107ChildCylStage5`) meets `l107ChildCylStage5Spec w` with cost
`l107ChildCylStage5Cost`, given `l107EmitCylP0To3` by its specification. -/
public theorem l107ChildCylStage5_meets {w : ℕ} {p : Program} {f emitP03P : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage5 emitP03P))
    (hE03 : Meets w p emitP03P ((l107EmitCylP0To3Spec w).withCost fun s _ =>
      l107EmitCylP0To3Cost s.eList.length s.top.length s.rcT0.length s.ctrPorts.length
        s.vCtr.length s.eCtr.length
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length)) :
    Meets w p f ((l107ChildCylStage5Spec w).withCost fun s _ =>
      l107ChildCylStage5Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)) := by
  have hplain := s5Plain_meets hp hE03
  obtain ⟨b, hb, htri⟩ := hplain
  refine ⟨b, hb, fun s args => ?_⟩
  let B := s.d.sph s.o
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let cylPartsL := cylParts s.T s.hR s.arcChoice s.hN s.P
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nG := s.nG s.o
  let outReg := s.outReg
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
  let eInv := List.ofFn fun e : Fin nE => l107ChildEInv eList e.1
  let survKs := B.l107PeelSurvKs s.m
  let M_c := B.l107PeelMap s.m hm
  let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let T_map := s.chData.ch.T_c.map
  let nSurv := survKs.length
  let nParts := 9 + 3 * s.q + 2 * nG + (1 + nSurv)
  let hdrLen := nParts + 2
  let outRem := outReg - (vList.length + eList.length + nG)
  let p1 := partStart cylPartsL 1
  let cylPre := (encParts cylPartsL).take p1
  let gFlat := s.S.graph.edges.flatMap fun p => [p.1, p.2]
  dsimp only [Spec.withCost, l107ChildCylStage5Spec]
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine Tri.exists_pre fun cylP => Tri.exists_pre fun sphP => Tri.exists_pre fun bLoad =>
    Tri.exists_pre fun bPeel => Tri.exists_pre fun bSets => Tri.exists_pre fun bMaps =>
    Tri.exists_pre fun hp_1 => Tri.exists_pre fun outM => Tri.exists_pre fun inTop =>
    Tri.exists_pre fun otn => ?_
  refine Tri.conseq (P := fun ρ =>
    ⌜args = [s.n, s.m, (s.d.rev s.o).toNat, nV, nE, nG,
             cylP, sphP, sphLen, bLoad, bPeel, bSets, bMaps, hp_1] ∧
      s.S.graph.IsValid ∧ L107Stage1OutValid s.toPeelInput outM inTop otn ∧
      2 < 2 ^ w ∧ 3 * s.n < 2 ^ w ∧
      cylP + cylEnc.length < 2 ^ w ∧
      sphP + sphLen < 2 ^ w ∧
      bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
      bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
      bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
      bMaps + l107CylSzMaps sphLen < 2 ^ w ∧
      hp_1 + 8 + outReg < 2 ^ w⌝ *
    (⌜ρ = argRegs args⌝ *
      ((Assn.list cylP cylEnc *
        Assn.list sphP B.words *
        l107Stage1LoadHeap s.toPeelInput bLoad *
        l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
        l107Stage2SetsHeap s bSets *
        l107Stage4MapsHeap s bMaps *
        Assn.free (hp_1 + 8 + vList.length + eList.length + nG) outRem) *
        $ (l107ChildCylStage5Cost s.n cylEnc.length sphLen nG : ℤ))))
    ?_ (fun _ => by
      refine le_trans (le_of_eq (s5_pull_pure ..)) (Assn.le_mul_gc _))
    (fun _ _ => Assn.le_mul_gc _)
  refine Tri.pure_pre fun ⟨hargs, hGv, hst1, hw2, h3nW, hcylP, hsphP, hbLoadW, hbPeelW,
      hbSetsW, hbMapsW, hhpOutW⟩ => ?_
  let outP := hp_1 + 8 + vList.length + eList.length + nG
  obtain ⟨hszLoad, hszPeel, hszSets, hszMaps, hszCap⟩ := s5_sz_defs sphLen nV nE
  rw [hszLoad] at hbLoadW
  rw [hszPeel] at hbPeelW
  rw [hszSets] at hbSetsW
  rw [hszMaps] at hbMapsW
  -- Extract domain preconditions & bounds
  have hotnV : L107PeelOtnValid s.toPeelInput otn := hst1.2.2.2.2.2.2
  have hmeta := l107_cyl_meta_get s.T s.hR s.arcChoice s.hN s.P
  have hemit := l107CylCore_emit_pre s hGv hotnV s.chData
  obtain ⟨hallLen, hencEq, heListDom, htopDom, hctrPDom, hvCtrDom, heCtrDom, hsurvDom,
    _, _, _, _, _, _, _⟩ := hemit
  have houtLenLe := l107ChildCyl_length_le_parts s.d s.hP s.hgap s.hmq s.hA s.o s.chData
  have hF_le : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hC_le : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hFc_le_F : M_c.F ≤ B.M.F := B.l107PeelMap_F_le s.m hm
  have hFc_le : 4 * M_c.F + 1 ≤ sphLen := by wr_omega
  have hsurv_le : nSurv ≤ B.cells.length := by
    dsimp only [nSurv, survKs]; unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp)
  have hnSurv_le : 2 * nSurv ≤ sphLen := by wr_omega
  have hFtr_le : T_map.F ≤ M_c.F + 4 * nSurv := by
    dsimp only [T_map]; rw [s.chData.hT_map]; unfold l107ChildTracedMap
    have hbdry : (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤
        nSurv := by
      unfold l107ChildBdryKs
      exact (List.length_filter_le _ _).trans (by simp [nSurv, survKs, BandSphere.l107PeelOrdCells_length])
    dsimp only; rw [l107ChildRefineList_F, List.length_map]
    change M_c.F + 4 * (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤ _
    wr_omega
  have htopm := l107CylCore_top_m_le B s.m hm
  have htopLen : B.topList.length = ((B.Γ (BandSphere.top s.n)).map Fin.val).length := by
    simp [BandSphere.topList]
  have htop_le : B.topList.length ≤ sphLen := by rw [htopLen]; exact htopm.1
  have hctrP_le : ctrPorts.length ≤ sphLen := by
    dsimp only [ctrPorts, BandSphere.l107PeelCtrPorts]
    split_ifs with h0
    · have h2 : 2 < B.parts.length := by have := B.sphParts_length; wr_omega
      have h := partStart_add_le B.parts h2
      rw [B.sphParts_getD_ports, s5_sph_words_eq B] at h; wr_omega
    · have hmL := htopm.2
      simp only [L107PeelInput.mCycWords, h0, ↓reduceDIte, List.length_map] at hmL ⊢
      exact hmL
  have hvList_le : vList.length ≤ nV := (List.length_filter_le _ _).trans (by simp)
  have heList_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hVctr_le : V_ctr.length ≤ nV := (List.length_filter_le _ _).trans (by simp)
  have hEctr_le : E_ctr.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hnV_le : nV ≤ cylEnc.length := l107CylCore_graph_n_le s.hR s.arcChoice s.hN s.P
  have hp1_end_le : p1 + 2 + 2 * nE ≤ cylEnc.length := hmeta.2.2.2.2.2.2.2
  have hnE_le : nE ≤ cylEnc.length := by wr_omega
  have hgFlat_len : gFlat.length = 2 * nE := by
    dsimp only [gFlat, nE, Graph.m]
    induction s.S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
  have hp1_gt2 : 2 < p1 := by
    have h0 : 0 < cylPartsL.length := by rw [cylParts_length]; wr_omega
    have hsucc := partStart_succ cylPartsL h0
    have hs0 : partStart cylPartsL 0 = cylPartsL.length + 2 := by simp [partStart]
    have hlen : cylPartsL.length ≥ 9 := by rw [cylParts_length]; wr_omega
    have h1eq : p1 = partStart cylPartsL (0 + 1) := rfl
    rw [h1eq, hsucc]; wr_omega
  have hp1_le : p1 ≤ cylEnc.length := by wr_omega
  have hcylEnc_eq : encParts cylPartsL = cylEnc := by
    dsimp only [cylEnc, cylPartsL]; unfold encodeCylinder; rfl
  have hcylPre_len : cylPre.length = p1 := by
    dsimp only [cylPre]; rw [List.length_take, hcylEnc_eq]; exact Nat.min_eq_left hp1_le
  have hcylPre_get2 : cylPre.getD 2 0 = p1 := by
    dsimp only [cylPre]
    rw [List.getD_eq_getElem _ 0 (by rw [hcylPre_len]; exact hp1_gt2), List.getElem_take]
    have hget : cylEnc.getD 2 0 = p1 := hmeta.2.1
    rw [← hcylEnc_eq, List.getD_eq_getElem _ 0 (by rw [hcylEnc_eq]; wr_omega)] at hget
    exact hget
  -- Relate `p03` lengths to `out.length` and `outRem`
  let p03In : L107EmitP0To3Input := s.emitP03In otn (outRem - hdrLen)
  let p03 := l107CylP0To3Parts p03In
  let p48In : L107EmitP4To8Input :=
    { sphW := B.words, nCells := B.cells.length, survKs := survKs.map Fin.val,
      isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat,
      otn := otn, Fc := M_c.F, outerF := (B.l107PeelOuterF s.m hm).1,
      ctrF := (B.l107PeelCenterF s.m hm).1,
      trT0 := mapT0Table T_map.toMap, trT1 := mapT1Table T_map.toMap,
      trT2 := mapT2Table T_map.toMap, trLab := nodeMapLabEnc T_map,
      cur0 := 0, cap := 0 }
  let pTailIn : L107EmitTailInput :=
    { n := s.n, m := s.m, q := s.q, s := s.s, K := s.K, nCells := B.cells.length,
      eLen := eList.length, Fc := M_c.F, cylPartsL := cylPartsL, sphParts := B.parts,
      vInv := vInv, eInv := eInv, survKs := survKs.map Fin.val,
      isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat, otn := otn,
      gapL := List.ofFn (fun k => (s.gap s.o k).1), joinL := List.ofFn (fun k => s.d.join s.o k),
      rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k,
      masks := List.ofFn fun i : Fin s.q =>
        l107ChildInnerMask B s.m s.q (by have := s.hmq; wr_omega) E_ctr eList i,
      cur0 := 0, cap := 0 }
  let p48 := l107CylP4To8Parts p48In
  let pTail := l107CylTailParts pTailIn
  have hp03_cap : p03 = l107CylP0To3Parts (s.emitP03In otn 0) :=
    s5_p03_parts_cap_eq s otn (outRem - hdrLen)
  have hallLen' : (p03 ++ p48 ++ pTail).length = nParts := by
    rw [hp03_cap]
    exact hallLen.trans (by simp only [List.length_map]; rfl)
  have hencEq' : encParts (p03 ++ p48 ++ pTail) = s.outWords := by
    rw [hp03_cap]; exact hencEq
  have hsumOut : hdrLen + p03.flatten.length + p48.flatten.length +
      pTail.flatten.length = s.outWords.length := by
    rw [← hencEq']; unfold encParts
    simp only [List.length_append, List.length_cons, partStarts_length, hallLen',
      List.flatten_append, List.length_append]
    dsimp only [hdrLen]; wr_omega
  have houtCap_eq : l107CylOutCap s.n cylEnc.length sphLen nG =
      40 * (s.n + 1) * (cylEnc.length + sphLen + nG + 1) := by
    unfold l107CylOutCap; rfl
  have houtCap_le_rem : 40 * (s.n + 1) * (cylEnc.length + sphLen + nG + 1) ≤ outRem := by
    rw [← houtCap_eq]
    dsimp only [outRem, outReg, L107CylCoreInput.outReg, cylEnc, sphLen, B, nG]; wr_omega
  have houtLen_le_cap : s.outWords.length ≤ 40 * (s.n + 1) * (cylEnc.length + sphLen + nG + 1) := by
    dsimp only [L107CylCoreInput.outWords]; exact houtLenLe
  have hhdr_le_rem : hdrLen ≤ outRem := by wr_omega
  have hp03_le_cap : p03.flatten.length ≤ outRem - hdrLen := by wr_omega
  have hcostAll := l107CylCore_emit_cost_le (by have := s.hmq; wr_omega)
    (heList_le.trans hnE_le) htop_le hFc_le hctrP_le (hVctr_le.trans hnV_le) (hEctr_le.trans hnE_le)
    hnSurv_le hFtr_le (s5_survOut_le_p03 p03In)
    (by dsimp only [hdrLen] at hsumOut; exact hsumOut) houtLen_le_cap
  have hcost5 :
      l107EmitCylP0To3Cost p03In.eList.length p03In.top.length p03In.rcT0.length
        p03In.ctrPorts.length p03In.vCtr.length p03In.eCtr.length
        (l107SurvCellsOut p03In.sphParts p03In.nCells p03In.cells p03In.survKs
          p03In.otn p03In.vInv p03In.eInv).length p03In.survKs.length + 400 ≤
        l107ChildCylStage5Cost s.n cylEnc.length sphLen nG := by
    dsimp only [p03In, L107CylCoreInput.emitP03In,
      eList, B, M_c, ctrPorts, V_ctr, E_ctr, nSurv, survKs, vInv, eInv, vList, nV, nE] at hcostAll ⊢
    simp only [mapT0Table_length, List.length_map] at hcostAll ⊢
    exact s5_cost_bound hcostAll
  -- Instantiate `S5Plain`
  let x : S5Plain :=
    { p03In := p03In,
      n := s.n, m := s.m, nV := nV, nE := nE, sphLen := sphLen, p1 := p1, cylPre := cylPre,
      meta0 := B.M.F, meta1 := B.fOpen.1, meta2 := B.fOut.1,
      meta5 := s.toPeelInput.mCycWords.length, Ftr := T_map.F,
      budget := l107ChildCylStage5Cost s.n cylEnc.length sphLen nG }
  let hdrTail := 3 * s.q + 2 * nG + (1 + nSurv)
  let R : Assn :=
    (cylP + p1 ↦ nV) * (cylP + p1 + 1 ↦ nE) *
    Assn.list (cylP + p1 + (2 + 2 * nE)) ((encParts cylPartsL).drop (p1 + (2 + 2 * nE))) *
    s5LoadRest s.toPeelInput bLoad *
    s5PeelRest s.toPeelInput bPeel outM inTop *
    s5SetsRest s bSets *
    s5MapsRest s bMaps *
    Assn.free (outP + 6) 5 *
    Assn.free (outP + 11) hdrTail
  have hcylFoc := l107_cyl_focus_gEdges s.T s.hR s.arcChoice s.hN s.P cylP
  have hfreeOut : Assn.free outP outRem =
      Assn.free outP 6 * Assn.free (outP + 6) 5 * Assn.free (outP + 11) hdrTail *
      Assn.free (outP + hdrLen) (outRem - hdrLen) := by
    have h11 : 11 + hdrTail = hdrLen := by dsimp only [hdrLen, nParts, hdrTail]; wr_omega
    rw [← h11]; exact s5_free_out_split outP hdrTail outRem (by wr_omega)
  have hskLen : (survKs.map Fin.val).length = nSurv := List.length_map ..
  have hrcT0L : (mapT0Table R_c_map.toMap).length = M_c.F := mapT0Table_length _
  have hrcT1L : (mapT1Table R_c_map.toMap).length = M_c.F := mapT1Table_length _
  have hrcT2L : (mapT2Table R_c_map.toMap).length = M_c.F := mapT2Table_length _
  have hrcLabL : (nodeMapLabEnc R_c_map).length = M_c.F := nodeMapLabEnc_length _
  have hvInvL : vInv.length = nV := List.length_ofFn
  have heInvL : eInv.length = nE := List.length_ofFn
  have hotnL : otn.length = B.M.F := hotnV.1
  have htopLen' : ((s.toPeelInput.B.Γ (BandSphere.top s.toPeelInput.n)).map Fin.val).length =
      B.topList.length := htopLen.symm
  -- Apply `htri x args` framed with `R`
  refine ((htri x args).frame R).conseq (fun ρ => ?_) (fun o _ => ?_)
  · -- Precondition entailment
    dsimp only [s5PlainSpec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad
      (Assn.le_iSup_of bPeel (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps
        (Assn.le_iSup_of hp_1 ?_))))))
    have hpreFact :
        args = [x.n, x.m, x.p03In.rev.toNat, x.nV, x.nE, x.p03In.nG, cylP, sphP, x.sphLen,
                bLoad, bPeel, bSets, bMaps, hp_1] ∧
        2 < x.cylPre.length ∧ x.cylPre.getD 2 0 = x.p1 ∧
        2 < 2 ^ w ∧ 3 * x.n < 2 ^ w ∧ x.m + x.p03In.q = 3 * x.n ∧
        x.p03In.nParts = 9 + 3 * x.p03In.q + 2 * x.p03In.nG + (1 + x.p03In.survKs.length) ∧
        cylP + x.cylPre.length < 2 ^ w ∧
        cylP + x.p1 + 2 + (x.p03In.gEdges.flatMap fun p => [p.1, p.2]).length < 2 ^ w ∧
        sphP + (encParts x.p03In.sphParts).length < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bPeel + 2 * x.sphLen + x.p03In.otn.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bSets + x.nV + x.p03In.eList.length < 2 ^ w ∧
        bSets + x.nV + x.nE + x.p03In.vCtr.length < 2 ^ w ∧
        bSets + 2 * x.nV + x.nE + x.p03In.eCtr.length < 2 ^ w ∧
        bSets + 2 * x.nV + 2 * x.nE + x.p03In.vInv.length < 2 ^ w ∧
        bSets + 3 * x.nV + 2 * x.nE + x.p03In.eInv.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + x.p03In.survKs.length < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * (3 * x.sphLen + 4) + 2 < 2 ^ w ∧
        bMaps + x.p03In.top.length < 2 ^ w ∧
        bMaps + x.sphLen + x.p03In.ctrPorts.length < 2 ^ w ∧
        (hp_1 + 8 + x.p03In.vLen + x.p03In.eList.length + x.p03In.nG) +
          (x.p03In.nParts + 2) + x.p03In.bodyCap < 2 ^ w ∧
        x.p03In.rcT1.length = x.p03In.rcT0.length ∧
        x.p03In.rcT2.length = x.p03In.rcT0.length ∧
        x.p03In.rcLab.length = x.p03In.rcT0.length ∧
        (l107CylP0To3Parts x.p03In).flatten.length ≤ x.p03In.bodyCap ∧
        (∀ e ∈ x.p03In.eList, e < x.p03In.gEdges.length ∧
          (x.p03In.gEdges.getD e (0, 0)).1 < x.p03In.vInv.length ∧
          (x.p03In.gEdges.getD e (0, 0)).2 < x.p03In.vInv.length) ∧
        (∀ v ∈ x.p03In.top, v < x.p03In.vInv.length) ∧
        (∀ v ∈ x.p03In.ctrPorts, v < x.p03In.vInv.length) ∧
        (∀ v ∈ x.p03In.vCtr, v < x.p03In.vInv.length) ∧
        (∀ e ∈ x.p03In.eCtr, e < x.p03In.eInv.length) ∧
        (∀ k ∈ x.p03In.survKs,
          k < x.p03In.nCells ∧ k < x.p03In.cells.length ∧
          3 + x.p03In.nCells + k < x.p03In.sphParts.length ∧
          x.p03In.sphParts.getD (3 + k) [] = (x.p03In.cells.getD k ⟨[], [], [], 0⟩).encode ∧
          0 < (x.p03In.sphParts.getD (3 + x.p03In.nCells + k) []).length ∧
          (x.p03In.sphParts.getD (3 + x.p03In.nCells + k) []).getD 0 0 < x.p03In.otn.length ∧
          (∀ v ∈ (x.p03In.cells.getD k ⟨[], [], [], 0⟩).ports, v < x.p03In.vInv.length) ∧
          (∀ v ∈ (x.p03In.cells.getD k ⟨[], [], [], 0⟩).verts, v < x.p03In.vInv.length) ∧
          (∀ e ∈ (x.p03In.cells.getD k ⟨[], [], [], 0⟩).edges, e < x.p03In.eInv.length)) ∧
        l107EmitCylP0To3Cost x.p03In.eList.length x.p03In.top.length x.p03In.rcT0.length
          x.p03In.ctrPorts.length x.p03In.vCtr.length x.p03In.eCtr.length
          (l107SurvCellsOut x.p03In.sphParts x.p03In.nCells x.p03In.cells x.p03In.survKs
            x.p03In.otn x.p03In.vInv x.p03In.eInv).length x.p03In.survKs.length + 400 ≤
          x.budget := by
      refine ⟨hargs, by rw [hcylPre_len]; exact hp1_gt2, hcylPre_get2, hw2, h3nW, s.hmq, rfl,
        by change cylP + cylPre.length < 2 ^ w; wr_omega,
        by change cylP + p1 + 2 + gFlat.length < 2 ^ w; wr_omega,
        by change sphP + (encParts B.parts).length < 2 ^ w; rw [s5_sph_words_eq B]; exact hsphP,
        by dsimp only [x]; wr_omega, by dsimp only [x]; wr_omega,
        by change bPeel + 2 * sphLen + otn.length < 2 ^ w; wr_omega,
        by dsimp only [x]; wr_omega, by change bSets + nV + eList.length < 2 ^ w; wr_omega,
        by change bSets + nV + nE + V_ctr.length < 2 ^ w; wr_omega,
        by change bSets + 2 * nV + nE + E_ctr.length < 2 ^ w; wr_omega,
        by change bSets + 2 * nV + 2 * nE + vInv.length < 2 ^ w; wr_omega,
        by change bSets + 3 * nV + 2 * nE + eInv.length < 2 ^ w; wr_omega,
        by change bSets + 4 * nV + 4 * nE + (survKs.map Fin.val).length < 2 ^ w; wr_omega,
        by dsimp only [x]; wr_omega, by change bMaps + B.topList.length < 2 ^ w; wr_omega,
        by change bMaps + sphLen + ctrPorts.length < 2 ^ w; wr_omega,
        by change outP + (9 + 3 * s.q + 2 * nG + (1 + (survKs.map Fin.val).length) + 2) + (outRem - hdrLen) < 2 ^ w
           rw [hskLen]; dsimp only [outP, outRem, hdrLen, nParts] at *; wr_omega,
        by change (mapT1Table R_c_map.toMap).length = (mapT0Table R_c_map.toMap).length; wr_omega,
        by change (mapT2Table R_c_map.toMap).length = (mapT0Table R_c_map.toMap).length; wr_omega,
        by change (nodeMapLabEnc R_c_map).length = (mapT0Table R_c_map.toMap).length; wr_omega,
        hp03_le_cap, heListDom, htopDom, hctrPDom, hvCtrDom, heCtrDom, hsurvDom, hcost5⟩
    rw [hcylFoc, s5_split_load s.toPeelInput bLoad, s5_split_peel s.toPeelInput bPeel outM inTop otn,
      s5_split_sets s bSets, s5_split_maps s bMaps, hfreeOut, htopLen', hszCap]
    rw [s5_pre_rhs_reassoc]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    refine Assn.le_pure_mul hpreFact ?_
    dsimp only [x, p03In, L107CylCoreInput.emitP03In, R, cylPre, cylPartsL, gFlat, p1, hdrTail,
      outP, outRem, hdrLen, nParts, nSurv, survKs, vList, eList, V_ctr, E_ctr, vInv, eInv,
      M_c, R_c_map, ctrPorts, T_map, B, sphLen, nV, nE, nG, outReg]
    rw [s5_sph_words_eq, hrcT0L, hskLen]
    exact le_of_eq (s5_pre_ac ..)
  · -- Postcondition entailment
    dsimp only [s5PlainSpec]
    conv_lhs => simp only [Assn.iSup_mul]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun bLoad' =>
      iSup_le fun bPeel' => iSup_le fun bSets' => iSup_le fun bMaps' => iSup_le fun hp' => ?_
    have hmulA : ∀ a b c : Assn, (a * b) * c = a * (b * c) := mul_assoc
    conv_lhs => simp only [hmulA]
    refine Assn.pure_mul_le.mpr fun ⟨ha', hret'⟩ => ?_
    have heq := hargs.symm.trans ha'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad
      (Assn.le_iSup_of bPeel (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps
        (Assn.le_iSup_of hp_1 (Assn.le_iSup_of outM (Assn.le_iSup_of inTop
          (Assn.le_iSup_of otn ?_)))))))))
    have hp03_x : l107CylP0To3Parts x.p03In = l107CylP0To3Parts (s.emitP03In otn 0) := hp03_cap
    have hretEq : o.value = hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length := by
      rw [hret', hp03_x]; dsimp only [x, p03In, L107CylCoreInput.emitP03In, hdrLen, nParts, nSurv, survKs]
      rw [List.length_map]
    conv_rhs => simp only [hmulA]
    refine Assn.le_pure_mul ⟨hargs, hretEq, hst1⟩ ?_
    rw [hcylFoc, s5_split_load s.toPeelInput bLoad, s5_split_peel s.toPeelInput bPeel outM inTop otn,
      s5_split_sets s bSets, s5_split_maps s bMaps, htopLen', hszCap, s5_stage5_emit_heap_eq]
    rw [hp03_x]
    generalize l107CylP0To3Parts (s.emitP03In otn 0) = p03_0
    have hsubRem : x.p03In.bodyCap - p03_0.flatten.length =
        outRem - (hdrLen + p03_0.flatten.length) :=
      Nat.sub_sub outRem hdrLen p03_0.flatten.length
    rw [hsubRem]
    dsimp only [x, p03In, L107CylCoreInput.emitP03In, R, cylPre, cylPartsL, gFlat, p1, hdrTail,
      outP, outRem, hdrLen, nParts, nSurv, survKs, vList, eList, V_ctr, E_ctr, vInv, eInv,
      M_c, R_c_map, ctrPorts, T_map, B, sphLen, nV, nE, nG, outReg]
    rw [s5_sph_words_eq, hrcT0L, hskLen]
    simp only [hmulA]
    apply le_of_eq
    apply s5_post_ac

end MinorDecomp
