module

public import MinorDecomp.Nest.Lemma107LetterInput
import MinorDecomp.Nest.PlanarGapRadials
import MinorDecomp.Wram.FastArithHook

/-!
# Sources and chords for the host input of a crosscap band

Supports the proof of `LetterCrossInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file constructs the two `LetterSource` instances (`Ma` for the refined annulus outside `C_g`,
`Mr` for the refined rectangle inside `C_g`) and proves their face, cell, boundary-sharing,
chord-end, boundary-ordering, disjointness, and far-side (`far_W1`, `far_W2`) properties required by
`LetterCrossHostInput`.
-/

namespace MinorDecomp

namespace CrossInput

section Sources

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

private theorem Γg_isCycle : T.map.IsCycle su.ext.rc.Γ_g :=
  su.ext.rc.hΓ_eq ▸
    T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR))

private theorem Γg_sep : T.SeparatesCenter su.ext.rc.Γ_g := fun h =>
  hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp (su.ext.rc.hΓ_eq ▸ h))

public section

/-- Partition of `S.graph` into the inner and outer subgraphs of `su.ext.rc.Γ_g`. -/
theorem part_g :
    let I := T.innerSubgraph arcChoice su.ext.rc.Γ_g
    let O := T.outerSubgraph arcChoice su.ext.rc.Γ_g
    I.IsSubgraphOf S.graph ∧ O.IsSubgraphOf S.graph ∧
    I.verts ∩ O.verts = T.trackNodes su.ext.rc.Γ_g ∧
    I.verts ∪ O.verts = {v | v < S.graph.n} ∧
    Disjoint I.edges O.edges ∧
    I.edges ∪ O.edges = {e | e < S.graph.m} ∧
    (∀ v ∈ S.sites, v ∈ O.verts) ∧
    (∀ v ∈ R.cells[R.center]'su.hCyl.1 |>.verts, v ∈ I.verts) ∧
    (∀ e ∈ R.cells[R.center]'su.hCyl.1 |>.edges, e ∈ I.edges) :=
  T.inner_outer_partition hR su.hCyl arcChoice (Γg_isCycle su) (Γg_sep su)

/-- The refined annulus outside `C_g` as a `LetterSource S.graph`. -/
@[expose] def Ma : LetterSource S.graph where
  M := su.msA.M'.toNodeMap
  valid := (letterAnnulus_props su.ext.rc su.msA).1
  sphere := (letterAnnulus_props su.ext.rc su.msA).2.1
  nodes_lt := fun v hv => (part_g su).2.1.1 v (su.MA_out hv)
  cells := su.ext.rc.outerCells
  refs := su.msA.refs
  cell_ord := su.ext.rc.houterCells_ord
  cell_nd := fun c hc =>
    let ⟨hnd, hpv, hvo, _⟩ := su.ext.rc.houterCells_props c hc
    ⟨hnd, hpv, fun v hv => (part_g su).2.1.1 v (hvo v hv)⟩
  cell_faces := su.msA.faces_disjoint
  cell_chords := su.msA.chords_disjoint
  cell_edges := (letterAnnulus_cells su.ext.rc su.msA).1
  cell_edisj := fun k₁ k₂ hne e he1 he2 => by
    obtain ⟨i, _, huniq⟩ :=
      (letterAnnulus_cells su.ext.rc su.msA).2.1 e ⟨_, List.getElem_mem k₁.2, he1⟩
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  cell_np := (letterAnnulus_cells su.ext.rc su.msA).2.2.1
  cell_sh := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1

/-- The refined rectangle inside `C_g` as a `LetterSource S.graph`. -/
@[expose] def Mr : LetterSource S.graph where
  M := su.msR.M'.toNodeMap
  valid := (letterRect_props su.ext.rc su.prep.rect su.msR).1
  sphere := (letterRect_props su.ext.rc su.prep.rect su.msR).2.1
  nodes_lt := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := (su.MR_in hv).1
    exact su.ext.rc.emb.hv_lt u hu
  cells := liftRectCells su.ext.rc su.prep.rect
  refs := su.msR.refs
  cell_ord := fun c hc =>
    ((rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.1 c hc).2.1
  cell_nd := fun c hc => by
    obtain ⟨hnd, _, hpv, hvr, _⟩ :=
      (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.1 c hc
    refine ⟨hnd, hpv, fun v hv => ?_⟩
    obtain ⟨u, huV, rfl⟩ := hvr v hv
    exact su.ext.rc.emb.hv_lt u (su.ext.st.hV_sub (su.prep.rect.hV_sub_st huV)).1
  cell_faces := su.msR.faces_disjoint
  cell_chords := su.msR.chords_disjoint
  cell_edges := (letterRect_cells su.ext.rc su.prep.rect su.msR).1
  cell_edisj := fun k₁ k₂ hne e he1 he2 => by
    obtain ⟨i, _, huniq⟩ :=
      (letterRect_cells su.ext.rc su.prep.rect su.msR).2.1 e ⟨_, List.getElem_mem k₁.2, he1⟩
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  cell_np := (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.1
  cell_sh := (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.1

/-- `Ma.HasVert` coincides with membership in the outer subgraph of `C_g`. -/
theorem Ma_hasVert_iff (v : ℕ) :
    (Ma su).HasVert v ↔ v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  constructor
  · rintro (hnode | ⟨c, hc, hvc⟩)
    · exact su.MA_out hnode
    · exact (su.ext.rc.houterCells_props c hc).2.2.1 v hvc
  · intro hv
    rcases su.ext.rc.houterCells_verts v hv with hnode | ⟨c, hc, hvc⟩
    · exact Or.inl (((letterAnnulus_props su.ext.rc su.msA).2.2.2.1 v).mpr hnode)
    · exact Or.inr ⟨c, hc, hvc⟩

/-- `Mr.HasVert` coincides with membership in the pushed vertex set `V_rect` of the rectangle. -/
theorem Mr_hasVert_iff (v : ℕ) :
    (Mr su).HasVert v ↔ v ∈ su.ext.rc.emb.vEmb '' su.prep.rect.V_rect := by
  have hlift := rectMapLift_props su.ext.rc su.prep.rect
  constructor
  · rintro (hnode | ⟨c, hc, hvc⟩)
    · obtain ⟨u, hu, rfl⟩ :=
        ((letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.1 v).mp hnode
      exact ⟨u, su.prep.rect.hnodes_sub u hu, rfl⟩
    · exact (hlift.2.2.2.2.2.2.2.2.2.1 c hc).2.2.2.1 v hvc
  · intro hv
    rcases hlift.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv with hnode | ⟨c, hc, hvc⟩
    · exact Or.inl ((su.msR.isNode_iff v).mpr hnode)
    · exact Or.inr ⟨c, hc, hvc⟩

theorem fa_simple : (Ma su).M.IsSimpleFace su.fa :=
  isSimpleFace_rotate' (letterAnnulus_props su.ext.rc su.msA).1
    (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.1 su.prep.shift

theorem fa_fsite : ¬ (Ma su).M.SameFace su.fa (letterOuter su.ext.rc su.msA) := by
  intro h
  have hsf : su.msA.M'.toMap.SameFace (letterHole su.ext.rc su.msA) su.fa :=
    su.msA.M'.toMap.sameFace_faceStep_iterate _ _
  exact (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.2.2 (hsf.trans h)

theorem Ma_off :
    (Ma su).CellsOff su.fa ∧ (Ma su).CellsOff (letterOuter su.ext.rc su.msA) := by
  have hsf : su.msA.M'.toMap.SameFace (letterHole su.ext.rc su.msA) su.fa :=
    su.msA.M'.toMap.sameFace_faceStep_iterate _ _
  constructor
  · intro k
    have hne := su.msA.refs_ne_untouched k su.ext.rc.hole_out (letterAnnulus_hole_unt su.ext.rc)
    refine ⟨fun h => hne.1 (h.trans hsf.symm), fun h => hne.2 (h.trans hsf.symm),
      fun a ha b hb hab h => ?_⟩
    exact (letterAnnulus_chord_off su.ext.rc su.msA k ha hb hab).2.1 (hsf.trans h)
  · intro k
    have hne := su.msA.refs_ne_untouched k su.ext.rc.outer_out (letterAnnulus_outer_unt su.ext.rc)
    refine ⟨hne.1, hne.2, fun a ha b hb hab h => ?_⟩
    exact (letterAnnulus_chord_off su.ext.rc su.msA k ha hb hab).2.2.2 h

theorem Mr_off : (Mr su).CellsOff su.fr := by
  intro k
  have hne :=
    su.msR.refs_ne_untouched k su.prep.rect.f_rect (letterRect_cap_unt su.ext.rc su.prep.rect)
  refine ⟨hne.1, hne.2, fun a ha b hb hab h => ?_⟩
  exact (letterRect_chord_off su.ext.rc su.prep.rect su.msR k ha hb hab).2 h

theorem Ωa_eq :
    su.Ωc.rotate 0 =
      [su.x1'] ++ su.inX' ++ [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.inY'.reverse ++
        [su.yR'] ++ su.prep.inG2 := by
  rw [List.rotate_zero, su.Ωc_eq]
  simp only [LetterCrossSetup.Xb, LetterCrossSetup.Yb, List.map_reverse, List.append_assoc]

/-- The annulus and the rectangle share only vertices of the two boundaries. -/
theorem shared (v : ℕ) (hA : (Ma su).HasVert v) (hR' : (Mr su).HasVert v) :
    v ∈ [su.x1'] ++ su.inX' ++ [su.xR'] ++ [su.yR'] ++ su.inY' ++ [su.y1'] := by
  have hvO : v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := (Ma_hasVert_iff su v).mp hA
  obtain ⟨u, huV, rfl⟩ := (Mr_hasVert_iff su v).mp hR'
  have hu_lt : u < su.ext.rc.S_g.graph.n :=
    (su.ext.st.hV_sub (su.prep.rect.hV_sub_st huV)).1
  have hvI : su.ext.rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
    (su.ext.rc.emb.hv_img _).mpr ⟨u, hu_lt, rfl⟩
  have hvΩ : su.ext.rc.emb.vEmb u ∈ su.ext.rc.Ω_g := su.inOut hvI hvO
  have hu_site : u ∈ su.ext.rc.S_g.sites := su.site_of_Ω hu_lt hvΩ
  have hu_b := su.prep.rect.hV_sites u huV hu_site
  have hmem := List.mem_map_of_mem (f := su.ext.rc.emb.vEmb) hu_b
  simpa only [List.map_append, List.map_cons, List.map_nil] using hmem

/-- The cells of the annulus and of the rectangle have disjoint edge sets. -/
theorem shared_edges (c : Cell) (hc : c ∈ (Ma su).cells) (c' : Cell) (hc' : c' ∈ (Mr su).cells)
    (e : ℕ) (he : e ∈ c.edges) (he' : e ∈ c'.edges) : False := by
  have heO : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.houterCells_edges c hc e he).2.1
  have heR : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect :=
    ((rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.2.2.1 c' hc' e he').2.1
  obtain ⟨e₀, he₀, rfl⟩ := heR
  have he₀_lt : e₀ < su.ext.rc.S_g.graph.m :=
    (su.ext.st.hE_sub (su.prep.rect.hE_sub_st he₀)).1
  have heI : su.ext.rc.emb.eEmb e₀ ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.emb.he_img _).mpr ⟨e₀, he₀_lt, rfl⟩
  exact Set.disjoint_left.mp (part_g su).2.2.2.2.1 heI heO

end

section Chords

variable (ch : su.Chords)

public section

theorem W1_startLab : ch.W1.startLab = su.wY su.aS := by
  unfold LetterChord.startLab
  have hi := ch.W1.hi₁
  simp only [ch.W1_i₁, List.getElem_idxOf]

theorem W1_endLab : ch.W1.endLab = su.wX su.bS := by
  unfold LetterChord.endLab
  have hi := ch.W1.hi₂
  simp only [ch.W1_i₂, List.getElem_idxOf]

theorem S1_startLab : ch.S1.startLab = su.cX su.aS := by
  unfold LetterChord.startLab
  have hi := ch.S1.hi₁
  simp only [ch.S1_i₁, List.getElem_idxOf]

theorem S1_endLab : ch.S1.endLab = su.cY su.aS := by
  unfold LetterChord.endLab
  have hi := ch.S1.hi₂
  simp only [ch.S1_i₂, List.getElem_idxOf]

theorem W2_startLab : ch.W2.startLab = su.wX su.aS := by
  unfold LetterChord.startLab
  have hi := ch.W2.hi₁
  simp only [ch.W2_i₁, List.getElem_idxOf]

theorem W2_endLab : ch.W2.endLab = su.wY su.bS := by
  unfold LetterChord.endLab
  have hi := ch.W2.hi₂
  simp only [ch.W2_i₂, List.getElem_idxOf]

theorem S2_startLab : ch.S2.startLab = su.cY su.bS := by
  unfold LetterChord.startLab
  have hi := ch.S2.hi₁
  simp only [ch.S2_i₁, List.getElem_idxOf]

theorem S2_endLab : ch.S2.endLab = su.cX su.bS := by
  unfold LetterChord.endLab
  have hi := ch.S2.hi₂
  simp only [ch.S2_i₂, List.getElem_idxOf]

theorem W1_ends : ch.W1.startLab ∈ su.inY' ∧ ch.W1.endLab ∈ su.inX' := by
  rw [W1_startLab, W1_endLab]
  exact ⟨su.wY_inY su.aS_inner, su.wX_inX su.bS_inner⟩

theorem S1_ends : ch.S1.startLab ∈ su.inX' ∧ ch.S1.endLab ∈ su.inY' := by
  rw [S1_startLab, S1_endLab]
  exact ⟨su.cX_inX su.aS_inner, su.cY_inY su.aS_inner⟩

theorem W2_ends : ch.W2.startLab ∈ su.inX' ∧ ch.W2.endLab ∈ su.inY' := by
  rw [W2_startLab, W2_endLab]
  exact ⟨su.wX_inX su.aS_inner, su.wY_inY su.bS_inner⟩

theorem S2_ends : ch.S2.startLab ∈ su.inY' ∧ ch.S2.endLab ∈ su.inX' := by
  rw [S2_startLab, S2_endLab]
  exact ⟨su.cY_inY su.bS_inner, su.cX_inX su.bS_inner⟩

theorem order_X :
    max (su.inX'.idxOf ch.W2.startLab) (su.inX'.idxOf ch.S1.startLab) <
      min (su.inX'.idxOf ch.W1.endLab) (su.inX'.idxOf ch.S2.endLab) := by
  rw [W2_startLab, S1_startLab, W1_endLab, S2_endLab]
  have h1 := (letterIdxOf_mid su.Xb_nodup (su.wX_inX su.aS_inner)).1
  have h2 := (letterIdxOf_mid su.Xb_nodup (su.cX_inX su.aS_inner)).1
  have h3 := (letterIdxOf_mid su.Xb_nodup (su.wX_inX su.bS_inner)).1
  have h4 := (letterIdxOf_mid su.Xb_nodup (su.cX_inX su.bS_inner)).1
  have ho := su.ends_order
  change su.pwA = _ at h1
  change su.pcA = _ at h2
  change su.pwB = _ at h3
  change su.pcB = _ at h4
  dsimp only [LetterCrossSetup.inX']
  wr_omega

private theorem Yb_idxOf_inY {v : ℕ} (hv : v ∈ su.inY') :
    su.Yb.idxOf v = su.inY'.length - su.inY'.idxOf v ∧ su.inY'.idxOf v < su.inY'.length := by
  have hv' : v ∈ su.inY'.reverse := List.mem_reverse.mpr hv
  have hnd_rev : ([su.y1'] ++ su.inY'.reverse ++ [su.yR']).Nodup := by
    have h := su.Yb_nodup
    simpa only [LetterCrossSetup.Yb, List.map_reverse] using h
  have hmid := letterIdxOf_mid hnd_rev hv'
  have hnd_inY : su.inY'.Nodup := by
    have h := (List.nodup_append.mp (List.nodup_append.mp hnd_rev).1).2.1
    exact List.nodup_reverse.mp h
  have hlt : su.inY'.idxOf v < su.inY'.length := List.idxOf_lt_length_of_mem hv
  have hrev : su.inY'.reverse.idxOf v = su.inY'.length - 1 - su.inY'.idxOf v := by
    conv_lhs => rw [← List.getElem_idxOf hlt]
    exact letterIdxOf_reverse hnd_inY hlt
  have hYb : su.Yb = [su.y1'] ++ su.inY'.reverse ++ [su.yR'] := by
    simp only [LetterCrossSetup.Yb, List.map_reverse]
  rw [hYb, hmid.1, hrev]
  exact ⟨by wr_omega, hlt⟩

theorem order_Y :
    max (su.inY'.idxOf ch.W2.endLab) (su.inY'.idxOf ch.S2.startLab) <
      min (su.inY'.idxOf ch.W1.startLab) (su.inY'.idxOf ch.S1.endLab) := by
  rw [W2_endLab, S2_startLab, W1_startLab, S1_endLab]
  have h1 := Yb_idxOf_inY su (su.wY_inY su.bS_inner)
  have h2 := Yb_idxOf_inY su (su.cY_inY su.bS_inner)
  have h3 := Yb_idxOf_inY su (su.wY_inY su.aS_inner)
  have h4 := Yb_idxOf_inY su (su.cY_inY su.aS_inner)
  have ho := su.ends_order
  change su.qwB = _ ∧ _ at h1
  change su.qcB = _ ∧ _ at h2
  change su.qwA = _ ∧ _ at h3
  change su.qcA = _ ∧ _ at h4
  wr_omega

theorem W_disj : ∀ v ∈ ch.W1.nds, v ∉ ch.W2.nds := fun v h1 h2 =>
  su.pathW_disj ((ch.W1_nds v).mp h1).1 ((ch.W2_nds v).mp h2).1

theorem S_disj : ∀ v ∈ ch.S1.nds, v ∉ ch.S2.nds := by
  intro v h1 h2
  have hP1 := ((ch.S1_nds v).mp h1).1
  have hP2 : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts := by
    simpa [LetterCrossSetup.pathS2, Path.reverse] using ((ch.S2_nds v).mp h2).1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hP1
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hP2
  have heq : u' = u := su.ext.rc.emb.hv_inj ((su.ext.hst_paths _).2.2.2.1 u' hu')
    ((su.ext.hst_paths _).2.2.2.1 u hu) he
  subst heq
  exact Set.disjoint_left.mp (su.ext.hst_disj su.aS su.bS (ne_of_lt su.aS_lt_bS)) hu hu'

/-! ## Far side of `W1` and `W2` -/

/-- Helper: if the prefix of `radX k_mid` up to `Ω_g` avoids the cut labels `W.ν` of an annulus
chord `W`, then `letterOuter` lies on the far (non-kept) side of `W`. -/
private theorem far_of_mid_miss (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc)
    {k_mid : Fin (8 * n)}
    (hmiss : ∀ v ∈ ((su.radX k_mid).subpath 0 (su.fX k_mid)).verts, v ∉ W.ν) :
    ¬ onChosenSide su.msA.M'.toMap W.C W.side (letterOuter su.ext.rc su.msA) := by
  obtain ⟨hf_lt, -, -, hU_out, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k_mid))
  let U := (su.radX k_mid).subpath 0 (su.fX k_mid)
  have hU_path : U.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    letterIsPathIn_mono hU_out (fun v hv => (part_g su).2.1.1 v hv)
      (fun e he => ((part_g su).2.1.2 e he).1)
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  have hU_cov : ∀ e ∈ U.edges,
      ∃ i : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[i].edges := by
    intro e he
    have heO : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
      letterPath_edge_mem hU_out e he
    obtain ⟨i, hi, _⟩ := su.ext.rc.houterCells_cov e heO
    exact ⟨i, hi⟩
  have hU_miss : ∀ v ∈ U.verts, ∀ c ∈ W.C, su.msA.M'.lab c ≠ some v := by
    intro v hv c hc hlab
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := W.lab_mem c hc
    rw [hlab, Option.some.injEq] at hlu
    exact hmiss v hv (hlu ▸ hu)
  have hU_first_site : U.first ∈ S.sites := by
    have hfirst : U.first = (su.radX k_mid).first := by
      dsimp only [U]
      rw [Path.subpath_first (Nat.zero_le _) (su.fX_lt k_mid)]
      exact (letterPath_first_eq (by have := su.fX_lt k_mid; wr_omega)).symm
    rw [hfirst]
    exact (su.hX_orth (su.ext.sel k_mid)).1.2.1
  obtain ⟨r_o, hro, pos_o, -, -, hlab_o⟩ := hA.2.2.2.2.2.2.1
  obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hU_first_site
  let zs : Fin su.msA.M'.F := su.msA.M'.faceStep^[pos_o ⟨io, hio⟩] r_o
  have hzs_f : su.msA.M'.SameFace (letterOuter su.ext.rc su.msA) zs :=
    hro.trans (su.msA.M'.toMap.sameFace_faceStep_iterate r_o _)
  have hzs_lab : su.msA.M'.lab zs = some U.first := (hlab_o ⟨io, hio⟩).trans (congrArg some hio_eq)
  have hU_last_Ωc : U.last ∈ su.Ωc := by
    dsimp only [U]
    rw [Path.subpath_last (Nat.zero_le _) (su.fX_lt k_mid)]
    exact su.mem_Ωc.mpr (su.wX_Ω k_mid)
  have hlast_fl : some U.last ∈ su.msA.M'.toNodeMap.faceLabs su.fa := by
    rw [su.hole_labs]
    exact List.mem_map_of_mem hU_last_Ωc
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hlast_fl
  obtain ⟨ze, ⟨ie, rfl⟩, hze_lab⟩ := hlast_fl
  have hze_f : su.msA.M'.SameFace su.fa (su.msA.M'.faceStep^[ie.1] su.fa) :=
    su.msA.M'.toMap.sameFace_faceStep_iterate su.fa ie.1
  have hed : ∀ k₁ k₂ : Fin su.ext.rc.outerCells.length, k₁ ≠ k₂ → ∀ e,
      e ∈ su.ext.rc.outerCells[k₁].edges → e ∉ su.ext.rc.outerCells[k₂].edges :=
    (Ma su).cell_edisj
  have hsfs := sameFaceSide_of_path_miss_cycle hA.1 su.msA.refs hC.1 hed hC.2.2.1 hC.2.2.2.1
    su.msA.chords_disjoint W.isCycle
    (fun c hc => let ⟨⟨v, _, hl⟩, _⟩ := W.lab_mem c hc; ⟨v, hl⟩)
    hU_path hU_cov hU_miss hzs_lab hze_lab
  intro hkept
  have hfa_kept : onChosenSide su.msA.M'.toMap W.C W.side su.fa :=
    Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace hze_f)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsfs)
        (Relation.EqvGen.trans _ _ _
          (LetterChord.sameFaceSide_of_sameFace hzs_f.symm) hkept))
  exact W.face_not_side (su.msA.M'.toMap.sameFace_refl su.fa) hfa_kept

/-- The outer face of the refined annulus lies on the far side of `ch.W1`. -/
theorem far_W1 :
    ¬ onChosenSide su.msA.M'.toMap ch.W1.C ch.W1.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, -, hpre, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k_mid))
  refine far_of_mid_miss su ch.W1 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W1_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hXd | hG1) | hYt)
  · have hv_aS : su.wY su.aS ∈ (su.radY su.aS).verts := List.getElem_mem _
    exact Set.disjoint_left.mp (su.disj_XY _ _) (List.getElem_mem ht_lt) (h1 ▸ hv_aS)
  · have hvP : (su.radX k_mid).verts[t]'ht_lt ∈ su.pathW1.verts :=
      ((ch.W1_nds _).mp (ch.W1.mem_nds_of_mid hmid)).1
    rcases (su.pathW1_props.2.2.2.2.1 _).mp hvP with hY | hG | hX
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) su.aS)) (su.fY_lt su.aS) _).mp hY
      exact Set.disjoint_left.mp (su.disj_XY _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · have hv_D : (su.radX k_mid).verts[t]'ht_lt ∈ (su.cyc.D (letterEx n)).verts :=
        (su.cyc.hD_verts (letterEx n) _).mpr (Or.inr (Or.inl hG))
      have hv_pre : (su.radX k_mid).verts[t]'ht_lt ∈
          ((su.radX k_mid).subpath 0 (su.ext.bX0 (su.ext.sel k_mid))).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _)
          (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
          ⟨t, Nat.zero_le _, le_trans ht_le (su.fX_le k_mid), ht_lt, rfl⟩
      have hv_mid : (su.radX k_mid).verts[t]'ht_lt ∈
          (letterMid (su.radX k_mid) 0 (su.ext.bX0 (su.ext.sel k_mid))
            (su.ext.rc.emb.pushPath (su.ext.st.rails k_mid)) (su.radY k_mid) 0
            (su.ext.bY0 (su.ext.sel k_mid))).verts := by
        unfold letterMid Path.append
        simp only [List.mem_append]
        exact Or.inl (Or.inl hv_pre)
      exact Set.disjoint_left.mp (su.cyc.hfull_miss (letterEx n) k_mid hk_a hk_b) hv_mid hv_D
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) su.bS)) (su.fX_lt su.bS) _).mp hX
      have hne : su.ext.sel k_mid ≠ su.ext.sel su.bS := fun h =>
        ne_of_lt hk_b (su.ext.hsel_mono.injective h)
      exact Set.disjoint_left.mp (su.disj_XX hne) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := List.mem_of_mem_drop hXd
    have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvX])
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hord : su.Xb.idxOf (su.wX k_mid) < su.pwB :=
      su.X_order hk_in.1 hk_b su.bS_inner.2 (su.wX_mem_pre k_mid) (su.wX_Ω k_mid)
        (su.wX_mem_pre su.bS) (su.wX_Ω su.bS)
    have hXd' : su.wX k_mid ∈ su.Xb.drop su.pwB := by subst hteq; exact hXd
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hXd'
    have hq_lt : su.pwB + q < su.Xb.length := by simp only [List.length_drop] at hq; wr_omega
    have hget : su.Xb[su.pwB + q]'hq_lt = su.wX k_mid := by
      simpa only [List.getElem_drop] using hqeq
    have hidx : su.Xb.idxOf (su.wX k_mid) = su.pwB + q := by
      rw [← hget]
      exact List.Nodup.idxOf_getElem su.Xb_nodup (su.pwB + q) hq_lt
    wr_omega
  · have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by
        rw [su.Ωc_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hG1)))
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := by
      subst hteq
      exact su.mem_Xb_of_inX (su.wX_inX hk_in)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hnd1 : (su.Xb ++ su.prep.inG1).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
    exact (List.nodup_append.mp hnd1).2.2 _ hvX _ hG1 rfl
  · have hvY : (su.radX k_mid).verts[t]'ht_lt ∈ su.Yb := List.mem_of_mem_take hYt
    have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvY])
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := by
      subst hteq
      exact su.mem_Xb_of_inX (su.wX_inX hk_in)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
      simpa only [List.append_assoc] using hnd
    exact (List.nodup_append.mp hnd2).2.2 _ (List.mem_append_left _ hvX) _
      (List.mem_append_left _ hvY) rfl

/-- The outer face of the refined annulus lies on the far side of `ch.W2`. -/
theorem far_W2 :
    ¬ onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, -, hpre, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k_mid))
  refine far_of_mid_miss su ch.W2 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W2_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hY | hG2) | hXt)
  · have hne : su.ext.sel k_mid ≠ su.ext.sel su.aS := fun h =>
      ne_of_gt hk_a (su.ext.hsel_mono.injective h)
    exact Set.disjoint_left.mp (su.disj_XX hne) (List.getElem_mem ht_lt)
      (h1 ▸ (List.getElem_mem _ : su.wX su.aS ∈ (su.radX su.aS).verts))
  · have hvP : (su.radX k_mid).verts[t]'ht_lt ∈ su.pathW2.verts :=
      ((ch.W2_nds _).mp (ch.W2.mem_nds_of_mid hmid)).1
    rcases (su.pathW2_props.2.2.2.2.1 _).mp hvP with hX | hW | hY
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) su.aS)) (su.fX_lt su.aS) _).mp hX
      have hne : su.ext.sel k_mid ≠ su.ext.sel su.aS := fun h =>
        ne_of_gt hk_a (su.ext.hsel_mono.injective h)
      exact Set.disjoint_left.mp (su.disj_XX hne) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · have hv_D : (su.radX k_mid).verts[t]'ht_lt ∈ (su.cyc.D (letterEx n)).verts :=
        (su.cyc.hD_verts (letterEx n) _).mpr (Or.inr (Or.inr (Or.inr hW)))
      have hv_pre : (su.radX k_mid).verts[t]'ht_lt ∈
          ((su.radX k_mid).subpath 0 (su.ext.bX0 (su.ext.sel k_mid))).verts :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _)
          (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
          ⟨t, Nat.zero_le _, le_trans ht_le (su.fX_le k_mid), ht_lt, rfl⟩
      have hv_mid : (su.radX k_mid).verts[t]'ht_lt ∈
          (letterMid (su.radX k_mid) 0 (su.ext.bX0 (su.ext.sel k_mid))
            (su.ext.rc.emb.pushPath (su.ext.st.rails k_mid)) (su.radY k_mid) 0
            (su.ext.bY0 (su.ext.sel k_mid))).verts := by
        unfold letterMid Path.append
        simp only [List.mem_append]
        exact Or.inl (Or.inl hv_pre)
      exact Set.disjoint_left.mp (su.cyc.hfull_miss (letterEx n) k_mid hk_a hk_b) hv_mid hv_D
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) su.bS)) (su.fY_lt su.bS) _).mp hY
      exact Set.disjoint_left.mp (su.disj_XY _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvY : (su.radX k_mid).verts[t]'ht_lt ∈ su.Yb := List.mem_of_mem_drop hY
    have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvY])
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := by
      subst hteq
      exact su.mem_Xb_of_inX (su.wX_inX hk_in)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
      simpa only [List.append_assoc] using hnd
    exact (List.nodup_append.mp hnd2).2.2 _ (List.mem_append_left _ hvX) _
      (List.mem_append_left _ hvY) rfl
  · have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; exact List.mem_append_right _ hG2)
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := by
      subst hteq
      exact su.mem_Xb_of_inX (su.wX_inX hk_in)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    exact (List.nodup_append.mp hnd).2.2 _
      (List.mem_append_left _ (List.mem_append_left _ hvX)) _ hG2 rfl
  · have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := List.mem_of_mem_take hXt
    have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvX])
    have hteq : t = su.fX k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hord : su.pwA < su.Xb.idxOf (su.wX k_mid) :=
      su.X_order su.aS_inner.1 hk_a hk_in.2 (su.wX_mem_pre su.aS) (su.wX_Ω su.aS)
        (su.wX_mem_pre k_mid) (su.wX_Ω k_mid)
    have hXt' : su.wX k_mid ∈ su.Xb.take su.pwA := by subst hteq; exact hXt
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hXt'
    have hq_lt : q < su.pwA := by simp only [List.length_take] at hq; wr_omega
    have hget : su.Xb[q]'(by have := su.ends_pos; wr_omega) = su.wX k_mid := by
      simpa only [List.getElem_take] using hqeq
    have hidx : su.Xb.idxOf (su.wX k_mid) = q := by
      rw [← hget]
      exact List.Nodup.idxOf_getElem su.Xb_nodup q (by have := su.ends_pos; wr_omega)
    wr_omega

end

end Chords

end Sources

end CrossInput

end MinorDecomp
