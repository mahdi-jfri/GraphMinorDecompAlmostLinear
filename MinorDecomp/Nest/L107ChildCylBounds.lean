module

public import MinorDecomp.Nest.L107ChildCylBridge
public import MinorDecomp.Nest.L107ChildCylEmitTail
public import MinorDecomp.Nest.L107ChildPrepRay
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Parts-Only Bounds, Sphere Slice Loader, and Map Refinement Helper (`L107ChildCylPrep`)

Supporting pure-math bounds and two self-contained Word-RAM helpers for `l107ChildCylCore`:

1. `l107ChildCyl_length_le_parts`: bounds the encoded child cylinder length purely in terms of
   `cylLen`, `(d.sph o).words.length`, and `nG o` (no dependence on `d.words`).
2. `l107_cyl_focus_gEdges`: zero-copy focus of the flat graph-edge array inside `encodeCylinder`.
3. `l107LoadPeelSlices`: reads `(F, fOpen, fOut, nCells, topLen, mLen)` from `sphP` (`B.words`)
   and copies `t0, t1, t2, lab, topCyc, mCyc` into contiguous scratch buffers via `l107CopySlice`.
4. `l107ChildCylBuildMaps`: extracts `topList` and `ctrPorts`, relabels `M_c.lab` into `rcLab`,
   copies the host tables into `tr*`, prepares boundary 2-terminal refinement via `l107PrepRefine`,
   and runs `l107ChildRefineBdry` in place to build `T_c.map`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Parts-only bounds and zero-copy focus helpers -/

public section

lemma l107_sph_slice_lab {G : Graph} {n : ℕ} (B : BandSphere G n) :
    ((B.words.drop (partStart B.parts 0 + 1 + 3 * B.M.F)).take B.M.F) =
      nodeMapLabEnc B.M := by
  have hplen := B.sphParts_length
  have h0 : 0 < B.parts.length := by wr_omega
  have hF_le : 4 * B.M.F + 1 ≤ B.words.length := B.sph_F_le_words
  have hadd : partStart B.parts 0 + B.M.encode.length ≤ B.words.length := by
    have h := partStart_add_le B.parts h0
    rwa [B.sphParts_getD_map] at h
  have hmlen : B.M.encode.length = 4 * B.M.F + 1 := by
    rw [nodeMap_encode_eq_tables]
    simp [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length]; wr_omega
  apply List.ext_getElem (by simp [nodeMapLabEnc_length]; wr_omega)
  intro i h1 _
  have hi : i < B.M.F := by simp at h1; wr_omega
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts h0 (j := 1 + 3 * B.M.F + i)
    (by rw [B.sphParts_getD_map, hmlen]; wr_omega)
  rw [show partStart B.parts 0 + (1 + 3 * B.M.F + i) = partStart B.parts 0 + 1 + 3 * B.M.F + i by wr_omega] at h
  change (encParts B.parts).getD _ 0 = _
  rw [h, B.sphParts_getD_map, nodeMap_encode_eq_tables,
    show 1 + 3 * B.M.F + i = (3 * B.M.F + i) + 1 by wr_omega, List.getD_cons_succ]
  have h3 : (mapT0Table B.M.toMap ++ mapT1Table B.M.toMap ++ mapT2Table B.M.toMap).length = 3 * B.M.F := by
    simp [mapT0Table_length, mapT1Table_length, mapT2Table_length]; wr_omega
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc (mapT0Table B.M.toMap),
    ← List.append_assoc (mapT0Table B.M.toMap ++ mapT1Table B.M.toMap),
    List.getD_append_right _ _ _ _ (by rw [h3]; wr_omega)]
  rw [h3, Nat.add_sub_cancel_left]
  exact List.getD_eq_getElem _ _ (by rw [nodeMapLabEnc_length]; exact hi)

lemma l107_sph_slice_part {G : Graph} {n : ℕ} (B : BandSphere G n) {idx : ℕ}
    (hidx : idx < B.parts.length) :
    ((B.words.drop (partStart B.parts idx)).take (B.parts.getD idx []).length) =
      B.parts.getD idx [] :=
  l107_encParts_drop_take B.parts hidx

lemma l107_cyl_focus_gEdges {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (cylP : ℕ) :
    let ps := cylParts T hR arcChoice hN P
    let gFlat := S.graph.edges.flatMap fun p => [p.1, p.2]
    let p1 := partStart ps 1
    Assn.list cylP (encodeCylinder T hR arcChoice hN P) =
      Assn.list cylP ((encParts ps).take p1) *
      (cylP + p1 ↦ S.graph.n) * (cylP + p1 + 1 ↦ S.graph.m) *
      Assn.list (cylP + p1 + 2) gFlat *
      Assn.list (cylP + p1 + (2 + 2 * S.graph.m)) ((encParts ps).drop (p1 + (2 + 2 * S.graph.m))) := by
  intro ps gFlat p1
  have h1 : 1 < ps.length := by rw [cylParts_length]; wr_omega
  have hge : ps.getD 1 [] = S.graph.encode := cylParts_getD_graph T hR arcChoice hN P
  have hfm : gFlat.length = 2 * S.graph.m := by
    dsimp only [gFlat, Graph.m]
    induction S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
  have hglen : S.graph.encode.length = 2 + 2 * S.graph.m := by
    dsimp only [gFlat] at hfm
    simp only [Graph.encode, encPairs, List.length_cons, hfm]; wr_omega
  have hfoc := assn_list_encParts_focus cylP ps h1
  change Assn.list cylP (encParts ps) = _
  rw [hfoc, hge, hglen]
  have hge_eq : S.graph.encode = S.graph.n :: S.graph.m :: gFlat := rfl
  rw [hge_eq, Assn.list_cons, Assn.list_cons]
  simp only [mul_assoc]
  rfl

lemma l107_cyl_meta_get {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) :
    let ps := cylParts T hR arcChoice hN P
    let cylW := encodeCylinder T hR arcChoice hN P
    cylW.getD 1 0 = partStart ps 0 ∧
    cylW.getD 2 0 = partStart ps 1 ∧
    cylW.getD (partStart ps 0) 0 = s ∧
    cylW.getD (partStart ps 0 + 1) 0 = K ∧
    cylW.getD (partStart ps 1) 0 = S.graph.n ∧
    cylW.getD (partStart ps 1 + 1) 0 = S.graph.m ∧
    partStart ps 0 + 2 < cylW.length ∧
    partStart ps 1 + 2 + 2 * S.graph.m ≤ cylW.length := by
  intro ps cylW
  have h0 : 0 < ps.length := by rw [cylParts_length]; wr_omega
  have h1 : 1 < ps.length := by rw [cylParts_length]; wr_omega
  have hp0 : ps.getD 0 [] = [s, K, R.cells.length] := by simp [ps, cylParts]
  have hp1 : ps.getD 1 [] = S.graph.encode := cylParts_getD_graph T hR arcChoice hN P
  have hfm : (S.graph.edges.flatMap fun p => [p.1, p.2]).length = 2 * S.graph.m := by
    unfold Graph.m; induction S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
  have hglen : S.graph.encode.length = 2 + 2 * S.graph.m := by
    simp only [Graph.encode, encPairs, List.length_cons, hfm]; wr_omega
  have hcw : cylW = encParts ps := rfl
  have hs0 := partStart_add_le ps h0; rw [hp0] at hs0
  have hs1 := partStart_add_le ps h1; rw [hp1, hglen] at hs1
  refine ⟨encParts_getD_start ps (Nat.le_of_lt h0),
    encParts_getD_start ps (Nat.le_of_lt h1), ?_, ?_, ?_, ?_,
    by rw [hcw]; simp at hs0; wr_omega, by rw [hcw]; wr_omega⟩
  · have h := encParts_getD_part ps h0 (j := 0) (by rw [hp0]; simp)
    rw [hcw, ← Nat.add_zero (partStart ps 0), h, hp0]; rfl
  · have h := encParts_getD_part ps h0 (j := 1) (by rw [hp0]; simp)
    rw [hcw, h, hp0]; rfl
  · have h := encParts_getD_part ps h1 (j := 0) (by rw [hp1, hglen]; wr_omega)
    rw [hcw, ← Nat.add_zero (partStart ps 1), h, hp1]; rfl
  · have h := encParts_getD_part ps h1 (j := 1) (by rw [hp1, hglen]; wr_omega)
    rw [hcw, h, hp1]; rfl

/-- Parts-only child-cylinder output size bound (no mention of `d.words`). -/
theorem l107ChildCyl_length_le_parts {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path}
    {c : ℕ} {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
    {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
    {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
    (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)
    {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (hgap : ∀ o, StrictMono (gap o))
    {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (_hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (chData : (d.sph o).L107SphereChildData m q (by wr_omega)
      (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o))
      (d.rev o) (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
      (l107ChildTracedMap (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
        ((d.sph o).l107PeelMap m (by wr_omega)) ((d.sph o).l107PeelOuterF m (by wr_omega)).1
        ⟨(d.sph o).l107PeelCtrPorts m (by wr_omega),
          setList S.graph.n (d.ctrV m Z₂ side o),
          setList S.graph.m (d.ctrE m Z₂ side o),
          ((d.sph o).l107PeelCenterF m (by wr_omega)).1⟩
        ((d.sph o).l107PeelOrdCells m (by wr_omega)) ((d.sph o).l107PeelIsInt m (by wr_omega))
        ((d.sph o).l107PeelOrdCells_face_lt m (by wr_omega)))) :
    let cylLen := (encodeCylinder T hR arcChoice hN P).length
    let sphLen := (d.sph o).words.length
    (encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false) chData.ch.hN_c
      (d.childRay hP hmq chData.ch)).length ≤
      40 * (n + 1) * (cylLen + sphLen + nG o + 1) := by
  intro cylLen sphLen
  let B := d.sph o
  let hm : m ≤ 3 * n := by wr_omega
  let ps := cylParts chData.ch.T_c chData.ch.hR_c (fun _ => false) chData.ch.hN_c
    (d.childRay hP hmq chData.ch)
  have henc : (encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false) chData.ch.hN_c
      (d.childRay hP hmq chData.ch)).length = ps.length + 2 + (ps.map List.length).sum := by
    unfold encodeCylinder encParts
    simp [List.length_append, partStarts_length, List.length_flatten, ps]; wr_omega
  rw [henc]
  have hsurv_le : (B.l107PeelSurvKs m).length ≤ B.cells.length := by
    unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp)
  have hF_le : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hcells_le : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hnE_le : 2 + 2 * S.graph.m ≤ cylLen :=
    BandSphereData.cylEnc_graph_m_le (T := T) (hR := hR) (arcChoice := arcChoice) (hN := hN) (P := P)
  have hnV_le_sum : ∀ v ∈ d.holeV m Z₂ side o, v < S.graph.n := fun v hv => by
    rcases hv with ⟨hcore, _⟩ | ⟨hreg, _, _⟩
    · exact B.insideV_lt (B.coreV_sub_insideV hcore)
    · exact (d.regV_lt_Z hreg).1
  have hVctr_le : (setList S.graph.n (d.ctrV m Z₂ side o)).length ≤ S.graph.n := by
    unfold setList; exact (List.length_filter_le _ _).trans (by simp)
  have hEctr_le : (setList S.graph.m (d.ctrE m Z₂ side o)).length ≤ S.graph.m := by
    unfold setList; exact (List.length_filter_le _ _).trans (by simp)
  have hnV_le_cyl : S.graph.n ≤ cylLen := by
    have hcover : ∀ v ∈ Finset.range S.graph.n,
        (∃ z : Fin R.map.F, R.map.lab z = some v) ∨ ∃ c ∈ R.cells, v ∈ c.verts := fun v hv =>
      hR.2.2.2.2.2.2.2.2.2.1 v (Finset.mem_range.mp hv)
    let gLab : Fin R.map.F → Finset ℕ := fun z =>
      match R.map.lab z with | some v => {v} | none => ∅
    let S1 : Finset ℕ := Finset.univ.biUnion gLab
    let S2 : Finset ℕ := (R.cells.flatMap Cell.verts).toFinset
    have hsub : Finset.range S.graph.n ⊆ S1 ∪ S2 := by
      intro v hv
      rcases hcover v hv with ⟨z, hz⟩ | ⟨c, hc, hvc⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, by simp [gLab, hz]⟩)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hvc⟩))
    have hcard : S.graph.n ≤ S1.card + S2.card := by
      calc S.graph.n = (Finset.range S.graph.n).card := (Finset.card_range _).symm
        _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    have hS1 : S1.card ≤ R.map.F := by
      calc S1.card ≤ ∑ z : Fin R.map.F, (gLab z).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin R.map.F, 1 := Finset.sum_le_sum fun z _ => by
            dsimp only [gLab]; cases R.map.lab z <;> simp
        _ = R.map.F := by simp
    have hS2 : S2.card ≤ (R.cells.flatMap Cell.encode).length := by
      calc S2.card ≤ (R.cells.flatMap Cell.verts).length := List.toFinset_card_le _
        _ ≤ (R.cells.flatMap Cell.encode).length := by
            induction R.cells with
            | nil => simp
            | cons c cs ih =>
              simp only [List.flatMap_cons, List.length_append]
              have hc : c.verts.length ≤ c.encode.length := by simp [Cell.encode, encList]; wr_omega
              wr_omega
    have hrend_le : R.encode.length ≤ cylLen := by
      have h := part_length_le_encParts (cylParts T hR arcChoice hN P) (i := 3)
        (by rw [cylParts_length]; wr_omega)
      have hp3 : (cylParts T hR arcChoice hN P).getD 3 [] = R.encode := by
        simp [cylParts]
      rwa [hp3] at h
    have hrend_eq : R.encode.length = 4 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length := by
      unfold Rendition.encode
      rw [nodeMap_encode_eq_tables]
      simp [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length]; wr_omega
    wr_omega
  have hMcF_le : (B.l107PeelMap m hm).F ≤ B.M.F := B.l107PeelMap_F_le m hm
  have hT_F_le : chData.ch.T_c.map.F ≤ B.M.F + 4 * B.cells.length := by
    rw [chData.hT_map]; unfold l107ChildTracedMap
    have hbdry_le : (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length ≤
        B.cells.length := by
      unfold l107ChildBdryKs
      exact ((List.length_filter_le _ _).trans (by simp [BandSphere.l107PeelOrdCells_length])).trans hsurv_le
    dsimp only
    rw [l107ChildRefineList_F, List.length_map]
    change (B.l107PeelMap m hm).F + 4 * (l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)).length ≤ _
    wr_omega
  -- Bound each part family of `ps`
  have hps_len : ps.length = 9 + 3 * q + 2 * nG o + (1 + (B.l107PeelSurvKs m).length) := by
    dsimp only [ps]; rw [cylParts_length, chData.hRc_len]
  have hsum_parts : (ps.map List.length).sum ≤
      3 + (2 + 2 * S.graph.m) + sphLen +
      (4 * B.M.F + 1 + 2 + (4 + sphLen + S.graph.n + S.graph.m) + sphLen + 1) +
      (4 * (B.M.F + 4 * B.cells.length) + 1) + 2 + 3 * (1 + B.cells.length) +
      sphLen + sphLen + cylLen + cylLen + q * S.graph.m +
      (sphLen + 4 * B.cells.length) := by
    dsimp only [ps]; unfold cylParts
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.length_ofFn]
    -- Part 1: S_c.graph.encode
    have h1 : chData.ch.S_c.graph.encode.length ≤ 2 + 2 * S.graph.m := by
      rw [chData.hS_eq]
      have hfm : ∀ ls : List (ℕ × ℕ), (ls.flatMap fun p => [p.1, p.2]).length = 2 * ls.length := by
        intro ls; induction ls with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
      simp only [l107ChildSociety, l107ChildGraph, Graph.encode, encPairs, List.length_cons, hfm,
        List.length_map]
      have := l107ChildSetList_length_le S.graph.m (d.holeE m Z₂ side o); wr_omega
    -- Part 2: S_c.sites
    have h2 : chData.ch.S_c.sites.length ≤ sphLen := by
      rw [chData.hS_eq]; simp only [l107ChildSociety, List.length_map]
      have htop_le : B.topList.length ≤ sphLen := by
        have h := part_length_le_encParts B.parts
          (i := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (BandSphere.top n).1)
          (by rw [B.sphParts_length]; have := (BandSphere.top n).2; wr_omega)
        rw [B.sphParts_getD_Γ] at h
        change B.topList.length ≤ (encParts B.parts).length
        simpa [BandSphere.topList] using h
      cases d.rev o <;> simpa using htop_le
    -- Part 3: R_c.encode
    have h3 : chData.ch.R_c.encode.length ≤
        4 * B.M.F + 1 + 2 + (4 + sphLen + S.graph.n + S.graph.m) + sphLen + 1 := by
      rw [chData.hR_eq]
      unfold l107ChildRend Rendition.encode Rendition.relabel
      rw [nodeMap_encode_eq_tables]
      simp only [List.length_append, List.length_cons, List.length_nil,
        mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length,
        List.map_cons, List.flatMap_cons]
      have hctr_p : (B.l107PeelCtrPorts m hm).length ≤ sphLen := by
        unfold BandSphere.l107PeelCtrPorts
        split_ifs with hm0
        · exact B.sph_ports_le_words
        · have h := part_length_le_encParts B.parts
            (i := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1))
            (by rw [B.sphParts_length]; wr_omega)
          rw [B.sphParts_getD_Γ ⟨m - 1, by wr_omega⟩] at h
          change ((B.Γ ⟨m - 1, by wr_omega⟩).map fun c => (B.M.lab c).getD 0).length ≤ (encParts B.parts).length
          simpa using h
      let fV := l107ChildVInv (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      let fE := l107ChildEInv (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
      have hctr_c : (Cell.mk ((B.l107PeelCtrPorts m hm).map fV) ((setList S.graph.n (d.ctrV m Z₂ side o)).map fV)
          ((setList S.graph.m (d.ctrE m Z₂ side o)).map fE) (B.l107PeelCenterF m hm).1).encode.length ≤
          4 + sphLen + S.graph.n + S.graph.m := by
        simp [Cell.encode, encList]; wr_omega
      have hord_c : (((B.l107PeelOrdCells m hm).map (fun c => (Cell.mk (c.ports.map fV)
          (c.verts.map fV) (c.edges.map fE) c.face))).flatMap Cell.encode).length ≤ sphLen := by
        have hlen_eq : ∀ cs : List Cell, ∀ gV gE,
            ((cs.map fun c => Cell.mk (c.ports.map gV) (c.verts.map gV) (c.edges.map gE) c.face).flatMap
              Cell.encode).length = (cs.flatMap Cell.encode).length := by
          intro cs gV gE
          induction cs with | nil => simp | cons c tl ih =>
            simp only [List.map_cons, List.flatMap_cons, List.length_append, ih, Cell.encode, encList]
            simp
        rw [hlen_eq, BandSphere.l107PeelOrdCells]
        have h1 : ((B.l107PeelSurvKs m).map fun k =>
            (Cell.mk B.cells[k].ports B.cells[k].verts B.cells[k].edges
              (B.l107PeelOtn m hm (B.refs k).faceA).1).encode.length).sum =
            ((B.l107PeelSurvKs m).map fun k => B.cells[k].encode.length).sum := by
          congr 1; apply List.map_congr_left; intro k _; simp [Cell.encode]
        rw [List.length_flatMap, List.map_map]
        change ((B.l107PeelSurvKs m).map fun k =>
            (Cell.mk B.cells[k].ports B.cells[k].verts B.cells[k].edges
              (B.l107PeelOtn m hm (B.refs k).faceA).1).encode.length).sum ≤ sphLen
        rw [h1]
        have hsub := l107p_survKs_encode_sum_le B m
        have hsum_B : ((List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length).sum ≤ sphLen :=
          B.sph_cells_sum_encode_le_words
        have hmap_B : ((List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length).sum =
            (B.cells.flatMap Cell.encode).length := by
          rw [List.length_flatMap]; congr 1
          apply List.ext_getElem (by simp); intro i hi _; simp
        wr_omega
      have hMcF_le' : ((d.sph o).l107PeelMap m hm).F ≤ B.M.F := hMcF_le
      dsimp only [fV, fE, B] at hctr_c hord_c hMcF_le' ⊢
      wr_omega
    -- Part 4: T_c.map.encode
    have h4 : chData.ch.T_c.map.encode.length ≤ 4 * (B.M.F + 4 * B.cells.length) + 1 := by
      rw [nodeMap_encode_eq_tables]
      simp [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length]; wr_omega
    -- Cycles V and E
    have hringsV : ((List.ofFn fun i : Fin q => (chData.ch.C_c i).verts).map List.length).sum ≤ sphLen := by
      have hsub := sum_ofFn_inj_le (fun i : Fin (3 * n + 2) => (B.D i).verts.length)
        (fun i : Fin q => (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)))
        (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; wr_omega))
      have heq : ((List.ofFn fun i : Fin q => (chData.ch.C_c i).verts).map List.length).sum =
          (List.ofFn fun i : Fin q => (B.D ⟨m + i.1, by wr_omega⟩).verts.length).sum := by
        simp only [List.map_ofFn, Function.comp_def]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_ofFn]; rw [chData.ch.hCc_eq ⟨i, by simpa using hi⟩]; simp [pullCycle, B]
      rw [heq]
      have hB := B.sph_Dverts_sum_le_words
      simp only [List.map_ofFn, Function.comp_def] at hB
      exact hsub.trans hB
    have hringsE : ((List.ofFn fun i : Fin q => (chData.ch.C_c i).edges).map List.length).sum ≤ sphLen := by
      have hsub := sum_ofFn_inj_le (fun i : Fin (3 * n + 2) => (B.D i).edges.length)
        (fun i : Fin q => (⟨m + i.1, by wr_omega⟩ : Fin (3 * n + 2)))
        (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; wr_omega))
      have heq : ((List.ofFn fun i : Fin q => (chData.ch.C_c i).edges).map List.length).sum =
          (List.ofFn fun i : Fin q => (B.D ⟨m + i.1, by wr_omega⟩).edges.length).sum := by
        simp only [List.map_ofFn, Function.comp_def]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_ofFn]; rw [chData.ch.hCc_eq ⟨i, by simpa using hi⟩]; simp [pullCycle, B]
      rw [heq]
      have hB := B.sph_Dedges_sum_le_words
      simp only [List.map_ofFn, Function.comp_def] at hB
      exact hsub.trans hB
    -- Radial Paths V and E
    have hraysV : ((List.ofFn fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).verts).map List.length).sum ≤ cylLen := by
      have hle : ((List.ofFn fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).verts).map List.length).sum ≤
          (List.ofFn fun k : Fin (nG o) => (P (gap o k)).verts.length).sum := by
        simp only [List.map_ofFn, Function.comp_def]
        have hstep : ∀ (a b : List ℕ), a.length = b.length →
            (∀ (i : ℕ) (h1 : i < a.length) (h2 : i < b.length), a[i]'h1 ≤ b[i]'h2) → a.sum ≤ b.sum := by
          intro a b hl hle; induction a generalizing b with
          | nil => cases b <;> simp at hl ⊢
          | cons x xs ih =>
            cases b with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.sum_cons]
              have hxy : x ≤ y := hle 0 (by simp) (by simp)
              have htl := ih ys (by simpa using hl) (fun i h1 h2 => hle (i + 1) (by simpa using h1) (by simpa using h2))
              wr_omega
        apply hstep _ _ (by simp)
        intro i h1 _
        have hi : i < nG o := by simpa using h1
        simp only [List.getElem_ofFn]
        rw [d.childRay_verts_eq hP hmq chData ⟨i, hi⟩]
        simp only [List.length_map]
        have := d.seg_bounds hP hm o ⟨i, hi⟩; simp; wr_omega
      exact hle.trans (BandSphereData.cylEnc_sum_rayVerts_le (T := T) (hR := hR)
        (arcChoice := arcChoice) (hN := hN) (P := P) (gap := gap) o (hgap o))
    have hraysE : ((List.ofFn fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).edges).map List.length).sum ≤ cylLen := by
      have hle : ((List.ofFn fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).edges).map List.length).sum ≤
          ((List.ofFn fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).verts).map List.length).sum := by
        simp only [List.map_ofFn, Function.comp_def]
        have hstep : ∀ (a b : List ℕ), a.length = b.length →
            (∀ (i : ℕ) (h1 : i < a.length) (h2 : i < b.length), a[i]'h1 ≤ b[i]'h2) → a.sum ≤ b.sum := by
          intro a b hl hle; induction a generalizing b with
          | nil => cases b <;> simp at hl ⊢
          | cons x xs ih =>
            cases b with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.sum_cons]
              have hxy : x ≤ y := hle 0 (by simp) (by simp)
              have htl := ih ys (by simpa using hl) (fun i h1 h2 => hle (i + 1) (by simpa using h1) (by simpa using h2))
              wr_omega
        apply hstep _ _ (by simp)
        intro i h1 _
        have hi : i < nG o := by simpa using h1
        simp only [List.getElem_ofFn]
        rw [d.childRay_edges_eq hP hmq chData ⟨i, hi⟩, d.childRay_verts_eq hP hmq chData ⟨i, hi⟩]
        simp only [List.length_map]
        have := (hP.1 (gap o ⟨i, hi⟩)).1.1.2.2.1; simp
      exact hle.trans hraysV
    -- Masks
    have hmasks : ((List.ofFn fun i : Fin q =>
        chData.ch.T_c.innerMask (fun _ => false)
          (chData.ch.T_c.fullTrace chData.ch.hR_c (chData.ch.hN_c.grounded i)
            (chData.ch.hN_c.avoids_center i))).map List.length).sum ≤ q * S.graph.m := by
      have hlen : ∀ i : Fin q,
          (chData.ch.T_c.innerMask (fun _ => false)
            (chData.ch.T_c.fullTrace chData.ch.hR_c (chData.ch.hN_c.grounded i)
              (chData.ch.hN_c.avoids_center i))).length ≤ S.graph.m := fun i => by
        rw [← chData.harc, chData.hinnerMask i]
        simp only [l107ChildInnerMask, List.length_map]
        exact l107ChildSetList_length_le S.graph.m (d.holeE m Z₂ side o)
      have hsum_le : ∀ (f : Fin q → ℕ), (∀ i, f i ≤ S.graph.m) → (List.ofFn f).sum ≤ q * S.graph.m := by
        intro f hf; rw [List.sum_ofFn]
        calc (∑ i : Fin q, f i) ≤ ∑ _ : Fin q, S.graph.m := Finset.sum_le_sum fun i _ => hf i
          _ = q * S.graph.m := by simp
      simpa [List.map_ofFn, Function.comp_def] using hsum_le _ hlen
    -- Chords
    have hchords : ((List.ofFn chData.ch.T_c.chordWords).map List.length).sum ≤
        sphLen + 4 * B.cells.length := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_def]
      have hsum_eq : (∑ i : Fin chData.ch.R_c.cells.length, (chData.ch.T_c.chordWords i).length) =
          ∑ j : Fin (B.l107PeelOrdCells m hm).length,
            (chData.ch.T_c.chordWords ⟨j.1 + 1, by rw [chData.hRc_len, ← B.l107PeelOrdCells_length m hm]; wr_omega⟩).length := by
        have hlen : chData.ch.R_c.cells.length = 1 + (B.l107PeelSurvKs m).length := chData.hRc_len
        have hordL : (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
          B.l107PeelOrdCells_length m hm
        have h0 : 0 < chData.ch.R_c.cells.length := by wr_omega
        have hsplit : ∀ (N : ℕ) (f : Fin (N + 1) → ℕ),
            (∑ i : Fin (N + 1), f i) = f ⟨0, by wr_omega⟩ + ∑ j : Fin N, f ⟨j.1 + 1, by wr_omega⟩ := by
          intro N f; rw [Fin.sum_univ_succ]; rfl
        have hrew : ∀ (N1 N2 : ℕ) (hN12 : N1 = N2) (f : Fin N1 → ℕ),
            (∑ i : Fin N1, f i) = ∑ i : Fin N2, f ⟨i.1, hN12 ▸ i.2⟩ := by
          rintro _ _ rfl _; rfl
        rw [hrew _ ((B.l107PeelOrdCells m hm).length + 1) (by wr_omega), hsplit]
        have hz := chData.hchord_zero h0
        simp [hz]
      rw [hsum_eq]
      have hbound : ∀ j : Fin (B.l107PeelOrdCells m hm).length,
          (chData.ch.T_c.chordWords ⟨j.1 + 1, by rw [chData.hRc_len, ← B.l107PeelOrdCells_length m hm]; wr_omega⟩).length ≤
          (B.refWords ((B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2))).length + 4 := by
        intro j
        cases hbi : B.l107PeelIsInt m hm j with
        | true =>
          rw [chData.hchord_int j hbi]
          simp only [l107ChildIntChordWords, BandSphere.refWords, List.length_append, List.length_cons,
            List.length_nil, List.length_flatMap, List.length_map]
          dsimp only [B]; wr_omega
        | false =>
          rw [chData.hchord_bdry j hbi]
          simp [l107ChildBdryChordWords]
      have h1 : (∑ j : Fin (B.l107PeelOrdCells m hm).length,
          (chData.ch.T_c.chordWords ⟨j.1 + 1, by rw [chData.hRc_len, ← B.l107PeelOrdCells_length m hm]; wr_omega⟩).length) ≤
          (∑ j : Fin (B.l107PeelOrdCells m hm).length,
            (B.refWords ((B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2))).length) +
          4 * B.cells.length := by
        calc _ ≤ ∑ j : Fin (B.l107PeelOrdCells m hm).length,
              ((B.refWords ((B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2))).length + 4) :=
              Finset.sum_le_sum fun j _ => hbound j
          _ = (∑ j : Fin (B.l107PeelOrdCells m hm).length,
                (B.refWords ((B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2))).length) +
              (B.l107PeelOrdCells m hm).length * 4 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
          _ ≤ _ := by
            have hordL : (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
              B.l107PeelOrdCells_length m hm
            wr_omega
      have h2 : (∑ j : Fin (B.l107PeelOrdCells m hm).length,
            (B.refWords ((B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2))).length) ≤
          sphLen := by
        have hinj : Function.Injective (fun j : Fin (B.l107PeelOrdCells m hm).length =>
            (B.l107PeelSurvKs m)[j.1]'(by simpa [BandSphere.l107PeelOrdCells_length] using j.2)) := by
          intro a b hab
          exact Fin.ext ((List.Nodup.getElem_inj_iff (B.l107PeelSurvKs_nodup m)).mp hab)
        have hsub := sum_ofFn_inj_le (fun k : Fin B.cells.length => (B.refWords k).length) _ hinj
        rw [List.sum_ofFn] at hsub
        have hB := B.sph_refs_sum_le_words
        simp only [List.map_ofFn, Function.comp_def] at hB
        exact hsub.trans hB
      wr_omega
    have hRcL : chData.ch.R_c.cells.length = 1 + (B.l107PeelSurvKs m).length := chData.hRc_len
    wr_omega
  have hqS : q * S.graph.m ≤ 3 * (n * cylLen) := by
    have h1 : q * S.graph.m ≤ (3 * n) * cylLen := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have h2 : (3 * n) * cylLen = 3 * (n * cylLen) := by ring
    wr_omega
  have hmul : 40 * (n + 1) * (cylLen + sphLen + nG o + 1) =
      40 * (n * cylLen) + 40 * cylLen + 40 * (n * sphLen) + 40 * sphLen +
      40 * (n * nG o) + 40 * nG o + 40 * n + 40 := by ring
  wr_omega

end

end MinorDecomp
