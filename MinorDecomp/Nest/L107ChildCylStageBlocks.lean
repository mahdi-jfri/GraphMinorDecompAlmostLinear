module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# Stage Heap Collapse and Cost-Sum Lemmas (`L107ChildCylStageBlocks`)

Pure mathematical lemmas accompanying `L107ChildCylStageSpecs.lean`:
1. `l107Stage1LoadHeap_le_block`, `l107Stage1PeelHeap_le_block`, `l107Stage2SetsHeap_le_block`,
   `l107Stage3RayHeap_le_block`, `l107Stage4MapsHeap_le_block`: collapse each stage's named heap
   assertion into its single `Assn.block` of the fixed layout.
2. `l107ChildCylStages_cost_le`: shows that the sum of Stages 1–6 cost bounds plus overhead fits
   inside `l107ChildCylCoreCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

public section

lemma l107Stage1LoadHeap_le_block (s : L107PeelInput) (bLoad : ℕ) :
    l107Stage1LoadHeap s bLoad ≤ Assn.block bLoad (l107CylSzLoad s.B.words.length) := by
  have hF : 4 * s.B.M.F + 1 ≤ s.B.words.length := s.B.sph_F_le_words
  obtain ⟨htop, hmL⟩ := l107CylCore_top_m_le s.B s.m s.hm
  dsimp only [l107Stage1LoadHeap]
  have h0 : Assn.list bLoad (mapT0Table s.B.M.toMap) * Assn.free (bLoad + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block bLoad s.B.words.length := by
    have hl := mapT0Table_length s.B.M.toMap
    simpa [hl] using l107_list_free_le_block (a := bLoad) (n := s.B.words.length)
      (L := mapT0Table s.B.M.toMap) (by wr_omega)
  have h1 : Assn.list (bLoad + s.B.words.length) (mapT1Table s.B.M.toMap) *
      Assn.free (bLoad + s.B.words.length + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block (bLoad + s.B.words.length) s.B.words.length := by
    have hl := mapT1Table_length s.B.M.toMap
    simpa [hl] using l107_list_free_le_block (a := bLoad + s.B.words.length) (n := s.B.words.length)
      (L := mapT1Table s.B.M.toMap) (by wr_omega)
  have h2 : Assn.list (bLoad + 2 * s.B.words.length) (mapT2Table s.B.M.toMap) *
      Assn.free (bLoad + 2 * s.B.words.length + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block (bLoad + 2 * s.B.words.length) s.B.words.length := by
    have hl := mapT2Table_length s.B.M.toMap
    simpa [hl] using l107_list_free_le_block (a := bLoad + 2 * s.B.words.length) (n := s.B.words.length)
      (L := mapT2Table s.B.M.toMap) (by wr_omega)
  have h3 : Assn.list (bLoad + 3 * s.B.words.length) (nodeMapLabEnc s.B.M) *
      Assn.free (bLoad + 3 * s.B.words.length + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block (bLoad + 3 * s.B.words.length) s.B.words.length := by
    have hl := nodeMapLabEnc_length s.B.M
    simpa [hl] using l107_list_free_le_block (a := bLoad + 3 * s.B.words.length) (n := s.B.words.length)
      (L := nodeMapLabEnc s.B.M) (by wr_omega)
  have h4 := l107_list_free_le_block (a := bLoad + 4 * s.B.words.length) (n := s.B.words.length) htop
  have h5 := l107_list_free_le_block (a := bLoad + 5 * s.B.words.length) (n := s.B.words.length) hmL
  have h6 : Assn.list (bLoad + 6 * s.B.words.length)
      [s.B.M.F, s.B.fOpen.1, s.B.fOut.1, s.B.cells.length,
       (List.map Fin.val (s.B.Γ (BandSphere.top s.n))).length, s.mCycWords.length] ≤
      Assn.block (bLoad + 6 * s.B.words.length) 6 := Assn.list_le_block rfl
  rw [← l107_merge_load bLoad s.B.words.length]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h0 h1) h2) h3) h4) h5) h6

lemma l107Stage1PeelHeap_le_block (s : L107PeelInput) (bPeel : ℕ)
    {outM inTop otn : List ℕ} (hv : L107Stage1OutValid s outM inTop otn) :
    l107Stage1PeelHeap s bPeel outM inTop otn ≤ Assn.block bPeel (l107CylSzPeel s.B.words.length) := by
  have hF : 4 * s.B.M.F + 1 ≤ s.B.words.length := s.B.sph_F_le_words
  have hFc : (s.B.l107PeelMap s.m s.hm).F ≤ s.B.M.F := s.B.l107PeelMap_F_le s.m s.hm
  have haux : ∀ (a : ℕ) (L : List ℕ), L.length = (s.B.l107PeelMap s.m s.hm).F →
      Assn.list a L * Assn.free (a + (s.B.l107PeelMap s.m s.hm).F) (s.B.M.F - (s.B.l107PeelMap s.m s.hm).F) *
      Assn.free (a + s.B.M.F) (s.B.words.length - s.B.M.F) ≤ Assn.block a s.B.words.length := fun a L hL => by
    have h1 : Assn.list a L * Assn.free (a + (s.B.l107PeelMap s.m s.hm).F) (s.B.M.F - (s.B.l107PeelMap s.m s.hm).F) ≤
        Assn.block a s.B.M.F := by
      simpa [hL] using l107_list_free_le_block (a := a) (n := s.B.M.F) (L := L) (by wr_omega)
    exact (Assn.mul_le_mul_of_le h1 le_rfl).trans (l107_block_free_le_block (by wr_omega))
  have houtL : outM.length = s.B.M.F := hv.1
  have hinL : inTop.length = s.B.M.F := hv.2.2.2.1
  have hotnL : otn.length = s.B.M.F := hv.2.2.2.2.2.2.1
  dsimp only [l107Stage1PeelHeap]
  have h0 : Assn.list bPeel outM * Assn.free (bPeel + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block bPeel s.B.words.length := by
    simpa [houtL] using l107_list_free_le_block (a := bPeel) (n := s.B.words.length) (L := outM) (by wr_omega)
  have h1 : Assn.list (bPeel + s.B.words.length) inTop *
      Assn.free (bPeel + s.B.words.length + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block (bPeel + s.B.words.length) s.B.words.length := by
    simpa [hinL] using l107_list_free_le_block (a := bPeel + s.B.words.length)
      (n := s.B.words.length) (L := inTop) (by wr_omega)
  have h2 : Assn.list (bPeel + 2 * s.B.words.length) otn *
      Assn.free (bPeel + 2 * s.B.words.length + s.B.M.F) (s.B.words.length - s.B.M.F) ≤
      Assn.block (bPeel + 2 * s.B.words.length) s.B.words.length := by
    simpa [hotnL] using l107_list_free_le_block (a := bPeel + 2 * s.B.words.length)
      (n := s.B.words.length) (L := otn) (by wr_omega)
  have h3 := haux (bPeel + 3 * s.B.words.length) (mapT0Table (s.B.l107PeelMap s.m s.hm).toMap) (mapT0Table_length _)
  have h4 := haux (bPeel + 4 * s.B.words.length) (mapT1Table (s.B.l107PeelMap s.m s.hm).toMap) (mapT1Table_length _)
  have h5 := haux (bPeel + 5 * s.B.words.length) (mapT2Table (s.B.l107PeelMap s.m s.hm).toMap) (mapT2Table_length _)
  have h6 := haux (bPeel + 6 * s.B.words.length) (nodeMapLabEnc (s.B.l107PeelMap s.m s.hm)) (nodeMapLabEnc_length _)
  have h7 : Assn.list (bPeel + 7 * s.B.words.length)
      [(s.B.l107PeelMap s.m s.hm).F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] ≤
      Assn.block (bPeel + 7 * s.B.words.length) 3 := Assn.list_le_block rfl
  rw [← l107_merge_peel bPeel s.B.words.length]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h0 h1) h2) h3) h4) h5) h6) h7) le_rfl

lemma l107Stage2SetsHeap_le_block (s : L107CylCoreInput) (bSets : ℕ) :
    l107Stage2SetsHeap s bSets ≤
      Assn.block bSets (l107CylSzSets (s.d.sph s.o).words.length s.S.graph.n s.S.graph.m) := by
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nC := B.cells.length
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  have hC_le : nC ≤ sphLen := by have := B.sph_cells_le_words; wr_omega
  have hvList_le : (l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)).length ≤ nV :=
    (List.length_filter_le _ _).trans (by simp)
  have heList_le : (l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)).length ≤ nE :=
    (List.length_filter_le _ _).trans (by simp)
  have hVctr_le : (setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)).length ≤ nV :=
    (List.length_filter_le _ _).trans (by simp)
  have hEctr_le : (setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)).length ≤ nE :=
    (List.length_filter_le _ _).trans (by simp)
  have hsurv_le : (B.l107PeelSurvKs s.m).length ≤ nC := by
    unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp [nC])
  have hisInt_len : (List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat).length =
      (B.l107PeelSurvKs s.m).length := by
    simp [BandSphere.l107PeelOrdCells_length]
  dsimp only [l107Stage2SetsHeap, l107Stage2SetsBody]
  have h0 := l107_list_free_le_block (a := bSets) hvList_le
  have h1 := l107_list_free_le_block (a := bSets + nV) heList_le
  have h2 := l107_list_free_le_block (a := bSets + nV + nE) hVctr_le
  have h3 := l107_list_free_le_block (a := bSets + 2 * nV + nE) hEctr_le
  have h4 : Assn.list (bSets + 2 * nV + 2 * nE)
      (List.ofFn fun v : Fin nV => l107ChildVInv (l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)) v.1) ≤
      Assn.block (bSets + 2 * nV + 2 * nE) nV := Assn.list_le_block (by simp)
  have h5 : Assn.list (bSets + 3 * nV + 2 * nE)
      (List.ofFn fun e : Fin nE => l107ChildEInv (l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)) e.1) ≤
      Assn.block (bSets + 3 * nV + 2 * nE) nE := Assn.list_le_block (by simp)
  have h6 : Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) ≤
      Assn.block (bSets + 3 * nV + 3 * nE) nE := Assn.list_le_block (by simp [setMask])
  have h7 : Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) ≤
      Assn.block (bSets + 3 * nV + 4 * nE) nV := Assn.list_le_block (by simp [setMask])
  have h8 : Assn.list (bSets + 4 * nV + 4 * nE) ((B.l107PeelSurvKs s.m).map Fin.val) *
      Assn.free (bSets + 4 * nV + 4 * nE + (B.l107PeelSurvKs s.m).length)
        (nC - (B.l107PeelSurvKs s.m).length) *
      Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC) ≤
      Assn.block (bSets + 4 * nV + 4 * nE) sphLen := by
    have ha : Assn.list (bSets + 4 * nV + 4 * nE) ((B.l107PeelSurvKs s.m).map Fin.val) *
        Assn.free (bSets + 4 * nV + 4 * nE + (B.l107PeelSurvKs s.m).length)
          (nC - (B.l107PeelSurvKs s.m).length) ≤ Assn.block (bSets + 4 * nV + 4 * nE) nC := by
      simpa using l107_list_free_le_block (a := bSets + 4 * nV + 4 * nE) (n := nC)
        (L := (B.l107PeelSurvKs s.m).map Fin.val) (by simpa using hsurv_le)
    exact (Assn.mul_le_mul_of_le ha le_rfl).trans (l107_block_free_le_block hC_le)
  have h9 : Assn.list (bSets + 4 * nV + 4 * nE + sphLen)
        (List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat) *
      Assn.free (bSets + 4 * nV + 4 * nE + sphLen +
        (List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat).length)
        (nC - (List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat).length) *
      Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC) ≤
      Assn.block (bSets + 4 * nV + 4 * nE + sphLen) sphLen := by
    have ha := l107_list_free_le_block (a := bSets + 4 * nV + 4 * nE + sphLen) (n := nC)
      (L := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat) (by wr_omega)
    exact (Assn.mul_le_mul_of_le ha le_rfl).trans (l107_block_free_le_block hC_le)
  have h10 : Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
      [(l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)).length,
       (l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)).length,
       (setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)).length,
       (setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)).length,
       (B.l107PeelSurvKs s.m).length] ≤
      Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen) 5 := Assn.list_le_block rfl
  rw [← l107_merge_sets bSets sphLen nV nE]
  calc _ ≤ Assn.block bSets nV * Assn.block (bSets + nV) nE *
        Assn.block (bSets + nV + nE) nV * Assn.block (bSets + 2 * nV + nE) nE *
        Assn.block (bSets + 2 * nV + 2 * nE) nV * Assn.block (bSets + 3 * nV + 2 * nE) nE *
        Assn.block (bSets + 3 * nV + 3 * nE) nE * Assn.block (bSets + 3 * nV + 4 * nE) nV *
        Assn.block (bSets + 4 * nV + 4 * nE) sphLen * Assn.block (bSets + 4 * nV + 4 * nE + sphLen) sphLen *
        Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) *
        Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen) 5 :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h0 h1) h2) h3) h4)
          h5) h6) h7) h8) h9) le_rfl) h10
    _ = _ := by ac_rfl

lemma l107Stage3RayHeap_le_block (s : L107CylCoreInput) (bRay : ℕ) :
    l107Stage3RayHeap s bRay ≤
      Assn.block bRay (l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m) := by
  let B := s.d.sph s.o
  let nE := s.S.graph.m
  let hmq : s.m + s.q ≤ 3 * s.n := by have := s.hmq; wr_omega
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let masksFlat := (List.ofFn fun i : Fin s.q =>
    l107ChildInnerMask B s.m s.q hmq E_ctr eList i).flatten
  have heList_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hq_eq : s.q = 3 * s.n - s.m := by have := s.hmq; wr_omega
  have hmLen : masksFlat.length = s.q * eList.length := by
    simp only [masksFlat, List.length_flatten, List.map_ofFn, Function.comp_def,
      l107ChildInnerMask, List.length_map, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hle : s.q * eList.length ≤ (3 * s.n - s.m) * nE := by
    rw [hq_eq]; exact Nat.mul_le_mul_left _ heList_le
  dsimp only [l107Stage3RayHeap]
  have h0 : Assn.list bRay masksFlat *
      Assn.free (bRay + s.q * eList.length) ((3 * s.n - s.m) * nE - s.q * eList.length) ≤
      Assn.block bRay ((3 * s.n - s.m) * nE) := by
    simpa [hmLen] using l107_list_free_le_block (a := bRay) (n := (3 * s.n - s.m) * nE)
      (L := masksFlat) (by wr_omega)
  rw [← l107_merge_ray bRay s.n s.m B.words.length nE]
  exact Assn.mul_le_mul_of_le h0 le_rfl

lemma l107Stage4MapsHeap_le_block (s : L107CylCoreInput) (bMaps : ℕ) :
    l107Stage4MapsHeap s bMaps ≤ Assn.block bMaps (l107CylSzMaps (s.d.sph s.o).words.length) := by
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let cap := l107CylCap sphLen
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let nV := s.S.graph.n
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let M_c := B.l107PeelMap s.m hm
  let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let T_map := s.chData.ch.T_c.map
  have hF : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hC : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hMcF : M_c.F ≤ B.M.F := B.l107PeelMap_F_le s.m hm
  have htop_le : B.topList.length ≤ sphLen := by
    have h1 := (l107CylCore_top_m_le B s.m hm).1
    have h2 : B.topList.length = (B.Γ (BandSphere.top s.n)).length := by
      simp [BandSphere.topList]
    simp only [List.length_map] at h1; wr_omega
  have hctr_le : ctrPorts.length ≤ sphLen := by
    dsimp only [ctrPorts, BandSphere.l107PeelCtrPorts]
    split_ifs with h0
    · exact B.sph_ports_le_words
    · have h1 := (l107CylCore_top_m_le B s.m hm).2
      simp only [L107PeelInput.mCycWords, h0, ↓reduceDIte, List.length_map] at h1
      simpa only [List.length_map] using h1
  have hsurv_le : (B.l107PeelSurvKs s.m).length ≤ B.cells.length := by
    unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp)
  have hTF_le : T_map.F ≤ cap := by
    have h1 : T_map.F ≤ B.M.F + 4 * B.cells.length := by
      dsimp only [T_map]; rw [s.chData.hT_map]; unfold l107ChildTracedMap
      have hbdry : (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤
          B.cells.length := by
        unfold l107ChildBdryKs
        exact ((List.length_filter_le _ _).trans (by simp [BandSphere.l107PeelOrdCells_length])).trans hsurv_le
      dsimp only; rw [l107ChildRefineList_F, List.length_map]
      change M_c.F + 4 * (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤ _
      wr_omega
    dsimp only [cap, l107CylCap]; wr_omega
  dsimp only [l107Stage4MapsHeap]
  have h0 := l107_list_free_le_block (a := bMaps) htop_le
  have h1 := l107_list_free_le_block (a := bMaps + sphLen) hctr_le
  have h2 : Assn.list (bMaps + 2 * sphLen) (nodeMapLabEnc R_c_map) *
      Assn.free (bMaps + 2 * sphLen + M_c.F) (sphLen - M_c.F) ≤
      Assn.block (bMaps + 2 * sphLen) sphLen := by
    have hl : (nodeMapLabEnc R_c_map).length = M_c.F := nodeMapLabEnc_length R_c_map
    simpa [hl] using l107_list_free_le_block (a := bMaps + 2 * sphLen) (n := sphLen)
      (L := nodeMapLabEnc R_c_map) (by wr_omega)
  have h3 : Assn.list (bMaps + 3 * sphLen) (mapT0Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + T_map.F) (cap - T_map.F) ≤
      Assn.block (bMaps + 3 * sphLen) cap := by
    simpa [mapT0Table_length] using l107_list_free_le_block (a := bMaps + 3 * sphLen) (n := cap)
      (L := mapT0Table T_map.toMap) (by rw [mapT0Table_length]; exact hTF_le)
  have h4 : Assn.list (bMaps + 3 * sphLen + cap) (mapT1Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + cap + T_map.F) (cap - T_map.F) ≤
      Assn.block (bMaps + 3 * sphLen + cap) cap := by
    simpa [mapT1Table_length] using l107_list_free_le_block (a := bMaps + 3 * sphLen + cap) (n := cap)
      (L := mapT1Table T_map.toMap) (by rw [mapT1Table_length]; exact hTF_le)
  have h5 : Assn.list (bMaps + 3 * sphLen + 2 * cap) (mapT2Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + 2 * cap + T_map.F) (cap - T_map.F) ≤
      Assn.block (bMaps + 3 * sphLen + 2 * cap) cap := by
    simpa [mapT2Table_length] using l107_list_free_le_block (a := bMaps + 3 * sphLen + 2 * cap) (n := cap)
      (L := mapT2Table T_map.toMap) (by rw [mapT2Table_length]; exact hTF_le)
  have h6 : Assn.list (bMaps + 3 * sphLen + 3 * cap) (nodeMapLabEnc T_map) *
      Assn.free (bMaps + 3 * sphLen + 3 * cap + T_map.F) (cap - T_map.F) ≤
      Assn.block (bMaps + 3 * sphLen + 3 * cap) cap := by
    simpa [nodeMapLabEnc_length] using l107_list_free_le_block (a := bMaps + 3 * sphLen + 3 * cap) (n := cap)
      (L := nodeMapLabEnc T_map) (by rw [nodeMapLabEnc_length]; exact hTF_le)
  have h10 : Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F] ≤
      Assn.block (bMaps + 6 * sphLen + 4 * cap) 2 := Assn.list_le_block rfl
  rw [← l107_merge_maps bMaps sphLen]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le h0 h1) h2) h3) h4) h5) h6) le_rfl) le_rfl) le_rfl) h10

lemma l107ChildCylStages_cost_le {n cylLen sphLen nG nV nE : ℕ}
    (hnV : nV ≤ cylLen) (hnE : nE ≤ cylLen) :
    l107ChildCylStage1Cost sphLen +
    l107ChildCylStage2Cost nV nE sphLen +
    l107ChildCylStage3Cost n cylLen sphLen +
    l107ChildCylStage4Cost sphLen +
    l107ChildCylStage5Cost n cylLen sphLen nG +
    l107ChildCylStage6Cost n cylLen sphLen nG + 2000 ≤
      l107ChildCylCoreCost n cylLen sphLen nG := by
  unfold l107ChildCylStage1Cost l107ChildCylStage2Cost l107ChildBuildSetsCost
    l107ChildCylStage3Cost l107ChildRayInnerCost l107ChildCylStage4Cost
    l107ChildCylStage5Cost l107ChildCylStage6Cost l107ChildCylCoreCost
  have h1 : cylLen + sphLen + nG + 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2 : (n + 1) * (cylLen + sphLen + 1) ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_nlinarith

end

end MinorDecomp
