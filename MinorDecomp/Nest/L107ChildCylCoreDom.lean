module

public import MinorDecomp.Nest.L107ChildCylCoreSpec
public import MinorDecomp.Nest.L107ChildCylPrep
import MinorDecomp.Wram.FastArithHook

/-!
# Domain, Cost, and Bridge Helpers for `l107ChildCylCore` (`L107ChildCylCoreDom`)

Pure mathematical lemmas proving all domain preconditions, output-length bounds, and cost
inequalities for each callee invoked by `l107ChildCylCore` (`l107LoadPeelSlices`,
`l107ChildPeel1Or2`, `l107ChildBuildOpeningSets`, `l107ChildRayEndsAndInner`,
`l107ChildCylBuildMaps`, `l107EmitCylP0To3`, `l107EmitCylP4To8`, `l107EmitCylTail`).

Keeping these pure-math derivations separate from `L107ChildCylProg` keeps `l107ChildCylCore_meets`
short and fast to verify.
-/

namespace MinorDecomp

open scoped Classical
open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

public section

/-! ## 1. Arithmetic bounds for peeling and total cost -/

lemma l107CylCore_peel_cost_le {F topLen mLen sphLen : ℕ}
    (hF : 4 * F + 1 ≤ sphLen) (htop : topLen ≤ sphLen) (hm : mLen ≤ sphLen) :
    l107ChildPeel1Or2Cost F topLen mLen ≤ 2000 * (sphLen + 1) := by
  unfold l107ChildPeel1Or2Cost l107PeelTwoCutCost l107PeelTwoP1Cost l107PeelTwoP2Cost
    peelMapSideCost peelMapScanCost peelMapBuildCost
    markCycleFlagsCost traceSideScanCost alignCycleBySideCost
    collectKeptFlagsCost copyPeeledTablesCost rewirePeelT1Cost
    l107LiftCycleCost l107CopyComposeCost
  wr_omega

lemma l107CylCore_peel_scratch_le {F topLen mLen sphLen : ℕ}
    (hF : 4 * F + 1 ≤ sphLen) (htop : topLen ≤ sphLen) (hm : mLen ≤ sphLen) :
    l107PeelTwoScratch F topLen mLen ≤ 10 * sphLen := by
  unfold l107PeelTwoScratch; wr_omega

lemma l107CylCore_top_m_le {G : Graph} {n : ℕ} (B : BandSphere G n) (m : ℕ) (hm : m ≤ 3 * n) :
    ((B.Γ (BandSphere.top n)).map Fin.val).length ≤ B.words.length ∧
    (L107PeelInput.mCycWords ⟨G, n, B, m, hm⟩).length ≤ B.words.length := by
  have hplen := B.sphParts_length
  have htopIdx : 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (BandSphere.top n).1 < B.parts.length := by
    simp [BandSphere.top]; wr_omega
  have htop : ((B.Γ (BandSphere.top n)).map Fin.val).length ≤ B.words.length := by
    have h := partStart_add_le B.parts htopIdx
    rw [B.sphParts_getD_Γ (BandSphere.top n)] at h
    change _ ≤ (encParts B.parts).length; wr_omega
  have hmL : (L107PeelInput.mCycWords ⟨G, n, B, m, hm⟩).length ≤ B.words.length := by
    by_cases h0 : m = 0
    · simp [L107PeelInput.mCycWords, h0]
    · have hmIdx : 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) < B.parts.length := by wr_omega
      have h := partStart_add_le B.parts hmIdx
      rw [B.sphParts_getD_Γ ⟨m - 1, by wr_omega⟩] at h
      simp only [L107PeelInput.mCycWords, h0, ↓reduceDIte]
      change _ ≤ (encParts B.parts).length; wr_omega
  exact ⟨htop, hmL⟩

/-! ## 2. Domain preconditions for `l107ChildCylBuildMaps` -/

lemma l107CylCore_buildMaps_pre (s : L107CylCoreInput)
    {w : ℕ} (hw : s.S.graph.n + 1 < 2 ^ w)
    {otn : List ℕ}
    (hotn : L107PeelOtnValid ⟨s.S.graph, s.n, s.d.sph s.o, s.m, by have := s.hmq; wr_omega⟩ otn)
    (chData : (s.d.sph s.o).L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
      (setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o))
      (setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o)) (s.d.rev s.o)
      (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
      (l107ChildTracedMap (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
        (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
        ((s.d.sph s.o).l107PeelMap s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelOuterF s.m (by have := s.hmq; wr_omega)).1
        ⟨(s.d.sph s.o).l107PeelCtrPorts s.m (by have := s.hmq; wr_omega),
          setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o),
          setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o),
          ((s.d.sph s.o).l107PeelCenterF s.m (by have := s.hmq; wr_omega)).1⟩
        ((s.d.sph s.o).l107PeelOrdCells s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelIsInt s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelOrdCells_face_lt s.m (by have := s.hmq; wr_omega)))) :
    let B := s.d.sph s.o
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let nV := s.S.graph.n
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
    let survKs := (B.l107PeelSurvKs s.m).map Fin.val
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
    let M_c := B.l107PeelMap s.m hm
    let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
    let topCyc := (B.Γ (BandSphere.top s.n)).map Fin.val
    let mCyc := L107PeelInput.mCycWords ⟨s.S.graph, s.n, B, s.m, hm⟩
    let bdryKs := l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)
    let bdryCells : List Cell := bdryKs.map fun j =>
      chData.ch.R_c.cells[j.1 + 1]'(by rw [chData.hRc_len, ← B.l107PeelOrdCells_length s.m hm]; have := j.2; wr_omega)
    let bdryFaces : Fin bdryCells.length → Fin R_c_map.F := fun p =>
      let j := bdryKs[p.1]'(by simpa [bdryCells] using p.2)
      ⟨((B.l107PeelOrdCells s.m hm)[j.1]'j.2).face, B.l107PeelOrdCells_face_lt s.m hm j⟩
    let outPR := l107PrepRefineLists B.words B.cells.length survKs isIntW otn vInv
    (((nodeMapLabEnc M_c).map fun c => if c = 0 then 0 else vInv.getD (c - 1) 0 + 1) =
        nodeMapLabEnc R_c_map) ∧
      (∀ c ∈ nodeMapLabEnc M_c, c = 0 ∨ c - 1 < vInv.length) ∧
      (∀ v < vInv.length, vInv.getD v 0 + 1 < 2 ^ w) ∧
      (∀ z ∈ topCyc, z < (nodeMapLabEnc B.M).length) ∧
      (topCyc.map (fun z => (nodeMapLabEnc B.M).getD z 0 - 1) = B.topList) ∧
      (s.m = 0 → 4 < B.words.length ∧ B.words.getD 3 0 = partStart B.parts 2 ∧
        B.words.getD 4 0 = partStart B.parts 2 + B.ports.length ∧
        partStart B.parts 2 + B.ports.length ≤ B.words.length ∧
        (B.words.drop (partStart B.parts 2)).take B.ports.length = B.ports) ∧
      (s.m ≠ 0 → ∀ z ∈ mCyc, z < (nodeMapLabEnc B.M).length) ∧
      ((if s.m = 0 then B.ports else mCyc.map fun z => (nodeMapLabEnc B.M).getD z 0 - 1) =
        B.l107PeelCtrPorts s.m hm) ∧
      outPR.1 = (List.ofFn fun p : Fin bdryCells.length => (bdryFaces p).1) ∧
      outPR.2.1 = (bdryCells.map fun c => c.ports.getD 0 0) ∧
      outPR.2.2 = (bdryCells.map fun c => c.ports.getD 1 0) ∧
      (∀ j < survKs.length, isIntW.getD j 0 = 0 →
        let k := survKs.getD j 0
        4 + B.cells.length + k < B.words.length ∧
        B.words.getD (4 + B.cells.length + k) 0 < B.words.length ∧
        B.words.getD (B.words.getD (4 + B.cells.length + k) 0) 0 < otn.length ∧
        4 + k < B.words.length ∧
        B.words.getD (4 + k) 0 + 2 < B.words.length ∧
        B.words.getD (B.words.getD (4 + k) 0 + 1) 0 < vInv.length ∧
        B.words.getD (B.words.getD (4 + k) 0 + 2) 0 < vInv.length) ∧
      R_c_map.IsValid ∧
      (∀ i : Fin bdryCells.length, bdryCells[i].ports.length = 2) ∧
      (∀ i : Fin bdryCells.length, bdryCells[i].ports.Nodup) ∧
      (∀ i : Fin bdryCells.length, R_c_map.AppearsAround (bdryFaces i) bdryCells[i].ports) ∧
      (∀ i j : Fin bdryCells.length, i ≠ j → ¬ R_c_map.SameFace (bdryFaces i) (bdryFaces j)) ∧
      (∀ i : Fin bdryCells.length, bdryCells[i].ports.getD 0 0 + 1 < 2 ^ w ∧
        bdryCells[i].ports.getD 1 0 + 1 < 2 ^ w) ∧
      l107ChildRefineList R_c_map bdryCells bdryFaces = chData.ch.T_c.map := by
  intro B hm nV vList vInv survKs isIntW M_c R_c_map topCyc mCyc bdryKs bdryCells bdryFaces outPR
  have href := s.d.l107ChildPrepRefine_bridge s.hmq s.hA s.o chData hotn
  obtain ⟨ho1, ho21, ho22, hRcV, hlen2, hnd2, happ2, hdisj2, hrefEq, hportLt⟩ := href
  have hvList_le : vList.length ≤ nV :=
    (List.length_filter_le _ _).trans (by simp)
  have hMc_lab_lt : ∀ z : Fin M_c.F, ∀ v, M_c.lab z = some v → v < nV := fun z v hl => by
    have htr_lab : ∀ (M1 M2 : NodeMap) (_ : M1 = M2) (x : Fin M1.F),
        ∃ y : Fin M2.F, M1.lab x = M2.lab y := by
      rintro _ _ rfl x; exact ⟨x, rfl⟩
    by_cases h0 : s.m = 0
    · obtain ⟨y, hy⟩ := htr_lab M_c B.l107Peel0Map (by simp [M_c, BandSphere.l107PeelMap, h0]) z
      rw [hy] at hl; exact B.nodes_lt v ⟨B.l107Peel0Kept[y.1]'y.2, hl⟩
    · obtain ⟨y, hy⟩ := htr_lab M_c (B.l107Peel2Map s.m (by wr_omega))
        (by simp [M_c, BandSphere.l107PeelMap, h0]) z
      rw [hy] at hl
      exact B.nodes_lt v ⟨(B.l107Peel1Kept s.m (by wr_omega))[(B.l107Peel2Kept s.m (by wr_omega))[y.1]'y.2], hl⟩
  have hrelabel : ((nodeMapLabEnc M_c).map fun c => if c = 0 then 0 else vInv.getD (c - 1) 0 + 1) =
      nodeMapLabEnc R_c_map := by
    symm
    exact nodeMapLabEnc_relabel M_c vInv (l107ChildVInv vList) fun z v hl => by
      have hv := hMc_lab_lt z v hl
      refine ⟨by simp [vInv, hv], ?_⟩
      dsimp only [vInv]; rw [List.getD_eq_getElem _ 0 (by simp [hv]), List.getElem_ofFn]
  have hdom_c : ∀ c ∈ nodeMapLabEnc M_c, c = 0 ∨ c - 1 < vInv.length := by
    simpa [vInv] using nodeMapLabEnc_dom M_c nV hMc_lab_lt
  have hvInv_w : ∀ v < vInv.length, vInv.getD v 0 + 1 < 2 ^ w := fun v hv => by
    have hv' : v < nV := by simpa [vInv] using hv
    have heq : vInv.getD v 0 = l107ChildVInv vList v := by
      dsimp only [vInv]; rw [List.getD_eq_getElem _ 0 (by simp [hv']), List.getElem_ofFn]
    rw [heq]
    have hle : l107ChildVInv vList v ≤ vList.length := List.idxOf_le_length
    wr_omega
  have htop_lt : ∀ z ∈ topCyc, z < (nodeMapLabEnc B.M).length := fun z hz => by
    rw [nodeMapLabEnc_length]
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact x.2
  have htop_eq : topCyc.map (fun z => (nodeMapLabEnc B.M).getD z 0 - 1) = B.topList := by
    rw [traceLabels_eq_map B.M (B.Γ (BandSphere.top s.n)) (fun z hz => by
      obtain ⟨⟨u, _, hzu⟩, _⟩ := B.Γ_lab (BandSphere.top s.n) z hz
      simp [hzu])]
    rfl
  have hm0_ports : s.m = 0 → 4 < B.words.length ∧ B.words.getD 3 0 = partStart B.parts 2 ∧
      B.words.getD 4 0 = partStart B.parts 2 + B.ports.length ∧
      partStart B.parts 2 + B.ports.length ≤ B.words.length ∧
      (B.words.drop (partStart B.parts 2)).take B.ports.length = B.ports := fun _ => by
    have hplen := B.sphParts_length
    have h2 : 2 < B.parts.length := by wr_omega
    have hparts_le : B.parts.length + 2 ≤ B.words.length := by
      unfold BandSphere.words encParts; simp [partStarts_length]
    have hadd := partStart_add_le B.parts h2
    rw [B.sphParts_getD_ports] at hadd
    have hsucc := partStart_succ B.parts h2
    rw [B.sphParts_getD_ports] at hsucc
    have hs3 : B.words.getD 3 0 = partStart B.parts 2 := encParts_getD_start B.parts (by wr_omega)
    have hs4 : B.words.getD 4 0 = partStart B.parts 3 := encParts_getD_start B.parts (by wr_omega)
    have hsl := l107_sph_slice_part B h2
    rw [B.sphParts_getD_ports] at hsl
    refine ⟨by wr_omega, hs3, by rw [hs4, hsucc], hadd, hsl⟩
  have hmne_lt : s.m ≠ 0 → ∀ z ∈ mCyc, z < (nodeMapLabEnc B.M).length := fun hne z hz => by
    rw [nodeMapLabEnc_length]
    simp only [mCyc, L107PeelInput.mCycWords, hne, ↓reduceDIte] at hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact x.2
  have hctr_eq : (if s.m = 0 then B.ports else mCyc.map fun z => (nodeMapLabEnc B.M).getD z 0 - 1) =
      B.l107PeelCtrPorts s.m hm := by
    unfold BandSphere.l107PeelCtrPorts
    split_ifs with h0
    · rfl
    · simp only [mCyc, L107PeelInput.mCycWords, h0, ↓reduceDIte]
      exact traceLabels_eq_map B.M (B.Γ ⟨s.m - 1, by wr_omega⟩) (fun z hz => by
        obtain ⟨⟨u, _, hzu⟩, _⟩ := B.Γ_lab ⟨s.m - 1, by wr_omega⟩ z hz
        simp [hzu])
  have hprep_dom : ∀ j < survKs.length, isIntW.getD j 0 = 0 →
      let k := survKs.getD j 0
      4 + B.cells.length + k < B.words.length ∧
      B.words.getD (4 + B.cells.length + k) 0 < B.words.length ∧
      B.words.getD (B.words.getD (4 + B.cells.length + k) 0) 0 < otn.length ∧
      4 + k < B.words.length ∧
      B.words.getD (4 + k) 0 + 2 < B.words.length ∧
      B.words.getD (B.words.getD (4 + k) 0 + 1) 0 < vInv.length ∧
      B.words.getD (B.words.getD (4 + k) 0 + 2) 0 < vInv.length := fun j hj hj0 => by
    have hjS : j < (B.l107PeelSurvKs s.m).length := by simpa [survKs] using hj
    let k := (B.l107PeelSurvKs s.m)[j]'hjS
    have hk_eq : survKs.getD j 0 = k.1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    dsimp only
    rw [hk_eq]
    have hplen := B.sphParts_length
    have hparts_le : B.parts.length + 2 ≤ B.words.length := by
      unfold BandSphere.words encParts; simp [partStarts_length]
    have hp_ref : 3 + B.cells.length + k.1 < B.parts.length := by wr_omega
    have hp_cell : 3 + k.1 < B.parts.length := by wr_omega
    have hs_ref : B.words.getD (4 + B.cells.length + k.1) 0 = partStart B.parts (3 + B.cells.length + k.1) := by
      have h := encParts_getD_start B.parts (Nat.le_of_lt hp_ref)
      rwa [show 3 + B.cells.length + k.1 + 1 = 4 + B.cells.length + k.1 by wr_omega] at h
    have hs_cell : B.words.getD (4 + k.1) 0 = partStart B.parts (3 + k.1) := by
      have h := encParts_getD_start B.parts (Nat.le_of_lt hp_cell)
      rwa [show 3 + k.1 + 1 = 4 + k.1 by wr_omega] at h
    have href_add : partStart B.parts (3 + B.cells.length + k.1) + 2 ≤ B.words.length := by
      have h := partStart_add_le B.parts hp_ref
      rw [B.sphParts_getD_ref k] at h; simp [BandSphere.refWords] at h
      change _ ≤ (encParts B.parts).length; wr_omega
    have href0 : B.words.getD (partStart B.parts (3 + B.cells.length + k.1)) 0 = (B.refs k).faceA.1 := by
      have h := encParts_getD_part B.parts hp_ref (j := 0) (by rw [B.sphParts_getD_ref k]; simp [BandSphere.refWords])
      rw [show B.words = encParts B.parts from rfl, ← Nat.add_zero (partStart B.parts _), h, B.sphParts_getD_ref k]
      simp [BandSphere.refWords]
    have hjOrd : j < (B.l107PeelOrdCells s.m hm).length := by rw [B.l107PeelOrdCells_length]; exact hjS
    have hisFalse : B.l107PeelIsInt s.m hm ⟨j, hjOrd⟩ = false := by
      have hget : isIntW.getD j 0 = (B.l107PeelIsInt s.m hm ⟨j, hjOrd⟩).toNat := by
        dsimp only [isIntW]; rw [List.getD_eq_getElem _ 0 (by simp [hjOrd]), List.getElem_ofFn]
      rw [hget] at hj0; cases hb : B.l107PeelIsInt s.m hm ⟨j, hjOrd⟩ <;> simp [hb] at hj0 ⊢
    have hpl2 : B.cells[k].ports.length = 2 := by
      have hmem : (⟨j, hjOrd⟩ : Fin (B.l107PeelOrdCells s.m hm).length) ∈ bdryKs := by
        simp [bdryKs, l107ChildBdryKs, hisFalse]
      obtain ⟨idx, hidx, hget_idx⟩ := List.mem_iff_getElem.mp hmem
      have hidx_bc : idx < bdryCells.length := by simpa [bdryCells] using hidx
      have h2 := hlen2 ⟨idx, hidx_bc⟩
      have hbc_eq : (bdryCells[idx]'hidx_bc).ports.length = (B.l107PeelOrdCells s.m hm)[j].ports.length := by
        simp only [bdryCells, List.getElem_map]
        have hcellEq : ∀ (R1 R2 : Rendition) (he : R1 = R2) (p : ℕ)
            (ha : p < R1.cells.length) (hb : p < R2.cells.length),
            R1.cells[p]'ha = R2.cells[p]'hb := by rintro _ _ rfl _ _ _; rfl
        rw [hget_idx, hcellEq _ _ chData.hR_eq _ _ (by simp [l107ChildRend, Rendition.relabel]; exact hjOrd)]
        simp [l107ChildRend, Rendition.relabel]; rfl
      rw [← congrArg Cell.ports (B.l107PeelOrdCells_get_eq s.m hm ⟨j, hjOrd⟩)]
      exact hbc_eq.symm.trans h2
    have hcell_add : partStart B.parts (3 + k.1) + 3 ≤ B.words.length := by
      have h := partStart_add_le B.parts hp_cell
      rw [B.sphParts_getD_cell k] at h; simp [Cell.encode, encList] at h
      change _ ≤ (encParts B.parts).length; wr_omega
    have hport_get : ∀ idx < 2, B.words.getD (partStart B.parts (3 + k.1) + (idx + 1)) 0 < vInv.length := fun idx hidx => by
      have h := encParts_getD_part B.parts hp_cell (j := idx + 1)
        (by rw [B.sphParts_getD_cell k]; simp [Cell.encode, encList]; wr_omega)
      rw [show B.words = encParts B.parts from rfl, h, B.sphParts_getD_cell k]
      simp only [Cell.encode, encList, List.append_assoc, List.cons_append, List.getD_cons_succ]
      rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
      simp only [vInv, List.length_ofFn]
      exact (B.cell_nd _ (List.getElem_mem k.2)).2.2 _
        ((B.cell_nd _ (List.getElem_mem k.2)).2.1 _ (List.getElem_mem _))
    refine ⟨by wr_omega, by rw [hs_ref]; wr_omega, by rw [hs_ref, href0, hotn.1]; exact (B.refs k).faceA.2,
      by wr_omega, by rw [hs_cell]; wr_omega, by rw [hs_cell]; exact hport_get 0 (by wr_omega),
      by rw [hs_cell]; exact hport_get 1 (by wr_omega)⟩
  have hmap_eq : chData.ch.R_c.map = R_c_map := by rw [chData.hR_eq]; rfl
  have htr : ∀ (M1 M2 : NodeMap) (hM : M1 = M2) (bf1 : Fin bdryCells.length → Fin M1.F)
      (bf2 : Fin bdryCells.length → Fin M2.F) (hbf : ∀ p, (bf1 p).1 = (bf2 p).1),
      M1.IsValid → (∀ i, M1.AppearsAround (bf1 i) bdryCells[i].ports) →
      (∀ i j, i ≠ j → ¬ M1.SameFace (bf1 i) (bf1 j)) →
      l107ChildRefineList M1 bdryCells bf1 = chData.ch.T_c.map →
      M2.IsValid ∧ (∀ i, M2.AppearsAround (bf2 i) bdryCells[i].ports) ∧
      (∀ i j, i ≠ j → ¬ M2.SameFace (bf2 i) (bf2 j)) ∧
      l107ChildRefineList M2 bdryCells bf2 = chData.ch.T_c.map := by
    intro M1 M2 hM bf1 bf2 hbf hv ha hd he
    subst hM
    have hbf_eq : bf1 = bf2 := funext fun p => Fin.ext (hbf p)
    subst hbf_eq
    exact ⟨hv, ha, hd, he⟩
  obtain ⟨hRcV', happ2', hdisj2', hrefEq'⟩ :=
    htr chData.ch.R_c.map R_c_map hmap_eq _ bdryFaces (fun _ => rfl) hRcV happ2 hdisj2 hrefEq
  have hportW : ∀ i : Fin bdryCells.length,
      bdryCells[i].ports.getD 0 0 + 1 < 2 ^ w ∧ bdryCells[i].ports.getD 1 0 + 1 < 2 ^ w := fun i => by
    obtain ⟨h0, h1⟩ := hportLt i
    change bdryCells[i].ports.getD 0 0 < vList.length at h0
    change bdryCells[i].ports.getD 1 0 < vList.length at h1
    exact ⟨by wr_omega, by wr_omega⟩
  exact ⟨hrelabel, hdom_c, hvInv_w, htop_lt, htop_eq, hm0_ports, hmne_lt, hctr_eq,
    ho1, ho21, ho22, hprep_dom, hRcV', hlen2, hnd2, happ2', hdisj2', hportW, hrefEq'⟩

/-! ## 3. Domain preconditions and bridge for the 3 child cylinder emitters -/

private lemma refWords_mem_lt {G : Graph} {n : ℕ} (B : BandSphere G n) (k : Fin B.cells.length) :
    ∀ x ∈ B.refWords k, x < B.M.F := by
  intro x hx
  unfold BandSphere.refWords at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (rfl | rfl) | ⟨_, _, _, _, rfl⟩
  · exact (B.refs k).faceA.2
  · exact (B.refs k).faceB.2
  · exact ((B.refs k).chord _ _).2

set_option maxHeartbeats 600000 in
lemma l107CylCore_emit_pre (s : L107CylCoreInput)
    (hGv : s.S.graph.IsValid)
    {otn : List ℕ}
    (hotn : L107PeelOtnValid ⟨s.S.graph, s.n, s.d.sph s.o, s.m, by have := s.hmq; wr_omega⟩ otn)
    (chData : (s.d.sph s.o).L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
      (setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o))
      (setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o)) (s.d.rev s.o)
      (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
      (l107ChildTracedMap (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o))
        (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))
        ((s.d.sph s.o).l107PeelMap s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelOuterF s.m (by have := s.hmq; wr_omega)).1
        ⟨(s.d.sph s.o).l107PeelCtrPorts s.m (by have := s.hmq; wr_omega),
          setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o),
          setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o),
          ((s.d.sph s.o).l107PeelCenterF s.m (by have := s.hmq; wr_omega)).1⟩
        ((s.d.sph s.o).l107PeelOrdCells s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelIsInt s.m (by have := s.hmq; wr_omega))
        ((s.d.sph s.o).l107PeelOrdCells_face_lt s.m (by have := s.hmq; wr_omega)))) :
    let B := s.d.sph s.o
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
    let eInv := List.ofFn fun e : Fin nE => l107ChildEInv eList e.1
    let survKs := (B.l107PeelSurvKs s.m).map Fin.val
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
    let M_c := B.l107PeelMap s.m hm
    let outerF := (B.l107PeelOuterF s.m hm).1
    let ctrF := (B.l107PeelCenterF s.m hm).1
    let ctrPorts := B.l107PeelCtrPorts s.m hm
    let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
    let cylPartsL := cylParts s.T s.hR s.arcChoice s.hN s.P
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let masks := List.ofFn fun i : Fin s.q =>
      l107ChildInnerMask B s.m s.q (by have := s.hmq; wr_omega) E_ctr eList i
    let nParts := 9 + 3 * s.q + 2 * s.nG s.o + (1 + survKs.length)
    let p03In : L107EmitP0To3Input :=
      { nParts := nParts, q := s.q, nG := s.nG s.o, nCells := B.cells.length,
        cells := B.cells, sphParts := B.parts, gEdges := s.S.graph.edges,
        vLen := vList.length, eList := eList, rev := s.d.rev s.o, top := B.topList,
        ctrPorts := ctrPorts, vCtr := V_ctr, eCtr := E_ctr, vInv := vInv, eInv := eInv,
        survKs := survKs, otn := otn, rcT0 := mapT0Table R_c_map.toMap,
        rcT1 := mapT1Table R_c_map.toMap, rcT2 := mapT2Table R_c_map.toMap,
        rcLab := nodeMapLabEnc R_c_map, outerF := outerF, ctrF := ctrF, bodyCap := 0 }
    let p48In : L107EmitP4To8Input :=
      { sphW := B.words, nCells := B.cells.length, survKs := survKs, isIntW := isIntW,
        otn := otn, Fc := M_c.F, outerF := outerF, ctrF := ctrF,
        trT0 := mapT0Table chData.ch.T_c.map.toMap, trT1 := mapT1Table chData.ch.T_c.map.toMap,
        trT2 := mapT2Table chData.ch.T_c.map.toMap, trLab := nodeMapLabEnc chData.ch.T_c.map,
        cur0 := 0, cap := 0 }
    let pTailIn : L107EmitTailInput :=
      { n := s.n, m := s.m, q := s.q, s := s.s, K := s.K, nCells := B.cells.length,
        eLen := eList.length, Fc := M_c.F, cylPartsL := cylPartsL, sphParts := B.parts,
        vInv := vInv, eInv := eInv, survKs := survKs, isIntW := isIntW, otn := otn,
        gapL := List.ofFn (fun k => (s.gap s.o k).1), joinL := List.ofFn (fun k => s.d.join s.o k),
        rayEnds := rayEnds, masks := masks, cur0 := 0, cap := 0 }
    let allParts := l107CylP0To3Parts p03In ++ l107CylP4To8Parts p48In ++ l107CylTailParts pTailIn
    -- 1. Output equality with encodeCylinder
    (allParts.length = nParts) ∧
    (encParts allParts = encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false)
      chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch)) ∧
    -- 2. P0..P3 domain preconditions
    (∀ e ∈ eList, e < s.S.graph.edges.length ∧
      (s.S.graph.edges.getD e (0, 0)).1 < vInv.length ∧
      (s.S.graph.edges.getD e (0, 0)).2 < vInv.length) ∧
    (∀ v ∈ B.topList, v < vInv.length) ∧
    (∀ v ∈ ctrPorts, v < vInv.length) ∧
    (∀ v ∈ V_ctr, v < vInv.length) ∧
    (∀ e ∈ E_ctr, e < eInv.length) ∧
    (∀ k ∈ survKs,
      k < B.cells.length ∧ k < B.cells.length ∧
      3 + B.cells.length + k < B.parts.length ∧
      B.parts.getD (3 + k) [] = (B.cells.getD k ⟨[], [], [], 0⟩).encode ∧
      0 < (B.parts.getD (3 + B.cells.length + k) []).length ∧
      (B.parts.getD (3 + B.cells.length + k) []).getD 0 0 < otn.length ∧
      (∀ v ∈ (B.cells.getD k ⟨[], [], [], 0⟩).ports, v < vInv.length) ∧
      (∀ v ∈ (B.cells.getD k ⟨[], [], [], 0⟩).verts, v < vInv.length) ∧
      (∀ e ∈ (B.cells.getD k ⟨[], [], [], 0⟩).edges, e < eInv.length)) ∧
    -- 3. P4..P8 domain precondition
    (∀ j < survKs.length, isIntW.getD j 0 = 1 →
      let k := survKs.getD j 0
      4 + B.cells.length + k < B.words.length ∧
      B.words.getD (4 + B.cells.length + k) 0 + 1 < B.words.length ∧
      B.words.getD (B.words.getD (4 + B.cells.length + k) 0) 0 < otn.length ∧
      B.words.getD (B.words.getD (4 + B.cells.length + k) 0 + 1) 0 < otn.length) ∧
    -- 4. Tail domain preconditions
    (3 + 2 * B.cells.length + (3 * s.n + 2) + s.m + s.q ≤ B.parts.length) ∧
    (9 + 2 * s.s + s.K ≤ cylPartsL.length) ∧
    (∀ i < s.q, ∀ v ∈ B.parts.getD (3 + 2 * B.cells.length + s.m + i) [], v < vInv.length) ∧
    (∀ i < s.q, ∀ e ∈ B.parts.getD (3 + 2 * B.cells.length + (3 * s.n + 2) + s.m + i) [],
      e < eInv.length) ∧
    (∀ k < s.nG s.o,
      let g := (List.ofFn fun k => (s.gap s.o k).1).getD k 0
      let rayV := cylPartsL.getD (9 + 2 * s.s + g) []
      let rayE := cylPartsL.getD (9 + 2 * s.s + s.K + g) []
      let lo := (List.ofFn fun k => s.d.join s.o k).getD k 0
      let hi := rayEnds.getD k 0
      9 + 2 * s.s + s.K + g < cylPartsL.length ∧ lo ≤ hi ∧
      lo + (hi - lo + 1) ≤ rayV.length ∧
      lo + (hi - lo) ≤ rayE.length ∧
      (∀ v ∈ (rayV.drop lo).take (hi - lo + 1), v < vInv.length) ∧
      (∀ e ∈ (rayE.drop lo).take (hi - lo), e < eInv.length)) ∧
    (∀ j < survKs.length, isIntW.getD j 0 = 1 →
      let k := survKs.getD j 0
      let cP := B.parts.getD (3 + k) []
      let rP := B.parts.getD (3 + B.cells.length + k) []
      let d0 := cP.getD 0 0
      k < B.cells.length ∧ 3 + B.cells.length + k < B.parts.length ∧
      0 < cP.length ∧ 2 + d0 * d0 ≤ rP.length ∧
      rP.getD 0 0 < otn.length ∧
      ∀ r < d0, ∀ c < d0, c ≠ r → rP.getD (2 + r * d0 + c) 0 < otn.length) := by
  intro B hm nV nE vList eList V_ctr E_ctr vInv eInv survKs isIntW M_c outerF ctrF ctrPorts
    R_c_map cylPartsL rayEnds masks nParts p03In p48In pTailIn allParts
  have hbr := s.d.l107ChildCyl_emit_bridge s.hP s.hgap s.hmq s.hA s.o chData hotn
  have hpart_eq : allParts = cylParts chData.ch.T_c chData.ch.hR_c (fun _ => false)
      chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch) := by
    rw [← hbr]
    dsimp only [allParts, l107CylP0To3Parts, l107CylP4To8Parts, l107CylTailParts, p03In, p48In, pTailIn]
    simp only [mapT0Table_length, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hall_len : allParts.length = nParts := by
    rw [hpart_eq, cylParts_length, chData.hRc_len]
    dsimp only [nParts, survKs, B]; simp only [List.length_map]
  have henc_eq : encParts allParts = encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false)
      chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch) := by
    rw [hpart_eq]; rfl
  have hplen := B.sphParts_length
  have hparts_le : B.parts.length + 2 ≤ B.words.length := by
    unfold BandSphere.words encParts; simp [partStarts_length]
  have heList_dom : ∀ e ∈ eList, e < s.S.graph.edges.length ∧
      (s.S.graph.edges.getD e (0, 0)).1 < vInv.length ∧
      (s.S.graph.edges.getD e (0, 0)).2 < vInv.length := fun e he => by
    have helt : e < nE := List.mem_range.mp (List.mem_of_mem_filter he)
    have hmem : s.S.graph.edges[e]'helt ∈ s.S.graph.edges := List.getElem_mem helt
    have ⟨hu, hv⟩ := hGv _ hmem
    rw [List.getD_eq_getElem _ _ helt]
    exact ⟨helt, by simpa [vInv] using hu, by simpa [vInv] using hv⟩
  have htop_dom : ∀ v ∈ B.topList, v < vInv.length := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨u, _, hzu⟩, _⟩ := B.Γ_lab (BandSphere.top s.n) z hz
    rw [hzu]; simp only [Option.getD_some, vInv, List.length_ofFn]
    exact B.nodes_lt u ⟨z, hzu⟩
  have hctrP_dom : ∀ v ∈ ctrPorts, v < vInv.length := fun v hv => by
    dsimp only [ctrPorts, BandSphere.l107PeelCtrPorts] at hv
    split_ifs at hv with h0
    · obtain ⟨_, _, _, _, _, hlab⟩ := B.ports_app
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      simp only [vInv, List.length_ofFn]
      exact B.nodes_lt _ ⟨_, hlab ⟨i, hi⟩⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
      obtain ⟨⟨u, _, hzu⟩, _⟩ := B.Γ_lab ⟨s.m - 1, by wr_omega⟩ z hz
      rw [hzu]; simp only [Option.getD_some, vInv, List.length_ofFn]
      exact B.nodes_lt u ⟨z, hzu⟩
  have hVctr_dom : ∀ v ∈ V_ctr, v < vInv.length := fun v hv => by
    simp only [vInv, List.length_ofFn]
    exact s.d.ctrV_lt v ((mem_setList s.d.ctrV_lt).mp hv)
  have hEctr_dom : ∀ e ∈ E_ctr, e < eInv.length := fun e he => by
    simp only [eInv, List.length_ofFn]
    exact s.d.ctrE_lt e ((mem_setList s.d.ctrE_lt).mp he)
  have hsurv_dom : ∀ k ∈ survKs,
      k < B.cells.length ∧ k < B.cells.length ∧
      3 + B.cells.length + k < B.parts.length ∧
      B.parts.getD (3 + k) [] = (B.cells.getD k ⟨[], [], [], 0⟩).encode ∧
      0 < (B.parts.getD (3 + B.cells.length + k) []).length ∧
      (B.parts.getD (3 + B.cells.length + k) []).getD 0 0 < otn.length ∧
      (∀ v ∈ (B.cells.getD k ⟨[], [], [], 0⟩).ports, v < vInv.length) ∧
      (∀ v ∈ (B.cells.getD k ⟨[], [], [], 0⟩).verts, v < vInv.length) ∧
      (∀ e ∈ (B.cells.getD k ⟨[], [], [], 0⟩).edges, e < eInv.length) := fun k hk => by
    obtain ⟨kf, _, rfl⟩ := List.mem_map.mp hk
    have hcell_eq : B.cells.getD kf.1 ⟨[], [], [], 0⟩ = B.cells[kf] :=
      List.getD_eq_getElem _ _ kf.2
    have hcnd := B.cell_nd _ (List.getElem_mem kf.2)
    have href_eq := B.sphParts_getD_ref kf
    refine ⟨kf.2, kf.2, by wr_omega, by rw [B.sphParts_getD_cell kf, hcell_eq],
      by rw [href_eq]; simp [BandSphere.refWords],
      by rw [href_eq]; simp only [BandSphere.refWords, hotn.1, List.cons_append, List.getD_cons_zero]; exact (B.refs kf).faceA.2,
      fun v hv => by rw [hcell_eq] at hv; simp only [vInv, List.length_ofFn]; exact hcnd.2.2 _ (hcnd.2.1 _ hv),
      fun v hv => by rw [hcell_eq] at hv; simp only [vInv, List.length_ofFn]; exact hcnd.2.2 _ hv,
      fun e he => by rw [hcell_eq] at he; simp only [eInv, List.length_ofFn]; exact (B.cell_edges _ (List.getElem_mem kf.2) e he).1⟩
  have hp48_dom : ∀ j < survKs.length, isIntW.getD j 0 = 1 →
      let k := survKs.getD j 0
      4 + B.cells.length + k < B.words.length ∧
      B.words.getD (4 + B.cells.length + k) 0 + 1 < B.words.length ∧
      B.words.getD (B.words.getD (4 + B.cells.length + k) 0) 0 < otn.length ∧
      B.words.getD (B.words.getD (4 + B.cells.length + k) 0 + 1) 0 < otn.length := fun j hj _ => by
    have hjS : j < (B.l107PeelSurvKs s.m).length := by simpa [survKs] using hj
    let k := (B.l107PeelSurvKs s.m)[j]'hjS
    have hk_eq : survKs.getD j 0 = k.1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    dsimp only; rw [hk_eq]
    have hp_ref : 3 + B.cells.length + k.1 < B.parts.length := by wr_omega
    have hs_ref : B.words.getD (4 + B.cells.length + k.1) 0 = partStart B.parts (3 + B.cells.length + k.1) := by
      have h := encParts_getD_start B.parts (Nat.le_of_lt hp_ref)
      rwa [show 3 + B.cells.length + k.1 + 1 = 4 + B.cells.length + k.1 by wr_omega] at h
    have href_add : partStart B.parts (3 + B.cells.length + k.1) + 2 ≤ B.words.length := by
      have h := partStart_add_le B.parts hp_ref
      rw [B.sphParts_getD_ref k] at h; simp [BandSphere.refWords] at h
      change _ ≤ (encParts B.parts).length; wr_omega
    have hr0 : B.words.getD (partStart B.parts (3 + B.cells.length + k.1)) 0 = (B.refs k).faceA.1 := by
      have h := encParts_getD_part B.parts hp_ref (j := 0) (by rw [B.sphParts_getD_ref k]; simp [BandSphere.refWords])
      rw [show B.words = encParts B.parts from rfl, ← Nat.add_zero (partStart B.parts _), h, B.sphParts_getD_ref k]
      simp [BandSphere.refWords]
    have hr1 : B.words.getD (partStart B.parts (3 + B.cells.length + k.1) + 1) 0 = (B.refs k).faceB.1 := by
      have h := encParts_getD_part B.parts hp_ref (j := 1) (by rw [B.sphParts_getD_ref k]; simp [BandSphere.refWords])
      rw [show B.words = encParts B.parts from rfl, h, B.sphParts_getD_ref k]
      simp [BandSphere.refWords]
    refine ⟨by wr_omega, by rw [hs_ref]; wr_omega,
      by rw [hs_ref, hr0, hotn.1]; exact (B.refs k).faceA.2,
      by rw [hs_ref, hr1, hotn.1]; exact (B.refs k).faceB.2⟩
  have hcyl_len : 9 + 2 * s.s + s.K ≤ cylPartsL.length := by
    rw [cylParts_length]; wr_omega
  have hringsV : ∀ i < s.q, ∀ v ∈ B.parts.getD (3 + 2 * B.cells.length + s.m + i) [], v < vInv.length := by
    intro i hi v hv
    have hi' : s.m + i < 3 * s.n + 2 := by have := s.hmq; wr_omega
    have hidx : 3 + 2 * B.cells.length + s.m + i = 3 + 2 * B.cells.length + (⟨s.m + i, hi'⟩ : Fin (3 * s.n + 2)).1 := by
      simp [Nat.add_assoc]
    rw [hidx, B.sphParts_getD_Dverts ⟨s.m + i, hi'⟩] at hv
    simp only [vInv, List.length_ofFn]
    exact (B.D_cyc ⟨s.m + i, hi'⟩).2.2.2.2.1 v hv
  have hringsE : ∀ i < s.q, ∀ e ∈ B.parts.getD (3 + 2 * B.cells.length + (3 * s.n + 2) + s.m + i) [],
      e < eInv.length := by
    intro i hi e he
    have hi' : s.m + i < 3 * s.n + 2 := by have := s.hmq; wr_omega
    have hidx : 3 + 2 * B.cells.length + (3 * s.n + 2) + s.m + i =
        3 + 2 * B.cells.length + (3 * s.n + 2) + (⟨s.m + i, hi'⟩ : Fin (3 * s.n + 2)).1 := by
      simp [Nat.add_assoc]
    rw [hidx, B.sphParts_getD_Dedges ⟨s.m + i, hi'⟩] at he
    simp only [eInv, List.length_ofFn]
    obtain ⟨kc, hkc⟩ := B.D_cov ⟨s.m + i, hi'⟩ e he
    exact (B.cell_edges _ (List.getElem_mem kc.2) e hkc).1
  have hrays : ∀ k < s.nG s.o,
      let g := (List.ofFn fun k => (s.gap s.o k).1).getD k 0
      let rayV := cylPartsL.getD (9 + 2 * s.s + g) []
      let rayE := cylPartsL.getD (9 + 2 * s.s + s.K + g) []
      let lo := (List.ofFn fun k => s.d.join s.o k).getD k 0
      let hi := rayEnds.getD k 0
      9 + 2 * s.s + s.K + g < cylPartsL.length ∧ lo ≤ hi ∧
      lo + (hi - lo + 1) ≤ rayV.length ∧
      lo + (hi - lo) ≤ rayE.length ∧
      (∀ v ∈ (rayV.drop lo).take (hi - lo + 1), v < vInv.length) ∧
      (∀ e ∈ (rayE.drop lo).take (hi - lo), e < eInv.length) := by
    intro k hk
    let kf : Fin (s.nG s.o) := ⟨k, hk⟩
    have hg : (List.ofFn fun k => (s.gap s.o k).1).getD k 0 = (s.gap s.o kf).1 := by
      rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_ofFn]
    have hlo : (List.ofFn fun k => s.d.join s.o k).getD k 0 = s.d.join s.o kf := by
      rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_ofFn]
    have hhi : rayEnds.getD k 0 = s.d.rayEnd (m := s.m) s.hP hm s.o kf := by
      dsimp only [rayEnds]; rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_ofFn]
    dsimp only; rw [hg, hlo, hhi]
    have hrayV := cylParts_getD_rayVerts s.T s.hR s.arcChoice s.hN s.P (s.gap s.o kf)
    have hrayE := cylParts_getD_rayEdges s.T s.hR s.arcChoice s.hN s.P (s.gap s.o kf)
    have hrayP := (s.hP.1 (s.gap s.o kf)).1.1
    have hb := s.d.seg_bounds s.hP hm s.o kf
    have he_len : (s.P (s.gap s.o kf)).edges.length + 1 = (s.P (s.gap s.o kf)).verts.length :=
      hrayP.2.2.1
    refine ⟨by rw [cylParts_length]; wr_omega, hb.1, by rw [hrayV]; wr_omega, by rw [hrayE]; wr_omega,
      fun v hv => by
        rw [hrayV] at hv
        have hv' := List.mem_of_mem_drop (List.mem_of_mem_take hv)
        simp only [vInv, List.length_ofFn]
        exact hrayP.2.2.2.1 v hv',
      fun e he => by
        rw [hrayE] at he
        have he' := List.mem_of_mem_drop (List.mem_of_mem_take he)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
        simp only [eInv, List.length_ofFn]
        exact (hrayP.2.2.2.2 ⟨i, hi⟩).1⟩
  have hchords : ∀ j < survKs.length, isIntW.getD j 0 = 1 →
      let k := survKs.getD j 0
      let cP := B.parts.getD (3 + k) []
      let rP := B.parts.getD (3 + B.cells.length + k) []
      let d0 := cP.getD 0 0
      k < B.cells.length ∧ 3 + B.cells.length + k < B.parts.length ∧
      0 < cP.length ∧ 2 + d0 * d0 ≤ rP.length ∧
      rP.getD 0 0 < otn.length ∧
      ∀ r < d0, ∀ c < d0, c ≠ r → rP.getD (2 + r * d0 + c) 0 < otn.length := by
    intro j hj _
    have hjS : j < (B.l107PeelSurvKs s.m).length := by simpa [survKs] using hj
    let k := (B.l107PeelSurvKs s.m)[j]'hjS
    have hk_eq : survKs.getD j 0 = k.1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    dsimp only; rw [hk_eq, B.sphParts_getD_cell k, B.sphParts_getD_ref k]
    have hd0 : (B.cells[k].encode).getD 0 0 = B.cells[k].ports.length := by
      simp [Cell.encode, encList]
    have hrlen : (B.refWords k).length = 2 + B.cells[k].ports.length * B.cells[k].ports.length := by
      simp [BandSphere.refWords]; wr_omega
    refine ⟨k.2, by wr_omega, by simp [Cell.encode, encList], by rw [hd0, hrlen],
      by simp only [BandSphere.refWords, hotn.1, List.cons_append, List.getD_cons_zero]; exact (B.refs k).faceA.2, fun r hr c hc _ => ?_⟩
    rw [hd0] at hr hc ⊢
    have hidx_lt : 2 + r * B.cells[k].ports.length + c < (B.refWords k).length := by
      rw [hrlen]; wr_nlinarith
    rw [List.getD_eq_getElem _ 0 hidx_lt, hotn.1]
    exact refWords_mem_lt B k _ (List.getElem_mem hidx_lt)
  exact ⟨hall_len, henc_eq, heList_dom, htop_dom, hctrP_dom, hVctr_dom, hEctr_dom,
    hsurv_dom, hp48_dom, by have := s.hmq; wr_omega, hcyl_len, hringsV, hringsE, hrays, hchords⟩

/-! ## 4. Combined emitter cost and total core cost bounds -/

lemma l107CylCore_emit_cost_le {n cylLen sphLen nG nParts q nSurv eLen topLen Fc Ftr
    ctrPortsLen vCtrLen eCtrLen survOutLen p03FlatLen p48FlatLen tailFlatLen outLen : ℕ}
    (hq : q ≤ 3 * n)
    (heLen : eLen ≤ cylLen) (htop : topLen ≤ sphLen)
    (hFc : 4 * Fc + 1 ≤ sphLen) (hctrP : ctrPortsLen ≤ sphLen)
    (hvCtr : vCtrLen ≤ cylLen) (heCtr : eCtrLen ≤ cylLen)
    (hnSurv : 2 * nSurv ≤ sphLen) (hFtr : Ftr ≤ Fc + 4 * nSurv)
    (hsurv : survOutLen ≤ p03FlatLen)
    (hsum : nParts + 2 + p03FlatLen + p48FlatLen + tailFlatLen = outLen)
    (hout : outLen ≤ 40 * (n + 1) * (cylLen + sphLen + nG + 1)) :
    l107EmitCylP0To3Cost eLen topLen Fc ctrPortsLen vCtrLen eCtrLen survOutLen nSurv +
    l107EmitCylP4To8Cost Ftr nSurv +
    l107EmitCylTailCost tailFlatLen q nG nSurv + 200 ≤
      12000 * (n + 1) * (cylLen + sphLen + nG + 1) := by
  unfold l107EmitCylP0To3Cost l107EmitCylP4To8Cost l107EmitCylTailCost
  have hL : 1 ≤ cylLen + sphLen + nG + 1 := by wr_omega
  have h1 : (n + 1) * (cylLen + sphLen + nG + 1) ≥ cylLen + sphLen + nG + 1 :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2 : n ≤ (n + 1) * (cylLen + sphLen + nG + 1) := by wr_nlinarith
  wr_nlinarith

end

end MinorDecomp
