module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.Lemma107LetterHandleCells
import MinorDecomp.Nest.Lemma107LetterHandleNodup
import MinorDecomp.Nest.PlanarGapRadials
import MinorDecomp.Wram.FastArithHook

/-!
# Sources and chords for the host input of a handle band

Supports the proof of `LetterHandleInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file constructs the three `LetterSource` instances (`Ma` for the refined annulus outside
`C_g`, and `MR 0`, `MR 1` for the two refined rectangles inside `C_g`) and proves their face, cell,
boundary-sharing, chord-end, boundary-ordering, disjointness, and far-side (`far_W1`–`far_W4`)
properties required by `LetterHandleHostInput`.
-/

namespace MinorDecomp

namespace HandleInput

section Sources

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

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

theorem Ma_nodes_lt {v : ℕ} (hv : su.msA.M'.toNodeMap.IsNode v) : v < S.graph.n :=
  (part_g su).2.1.1 v (su.MA_out hv)

theorem MR_nodes_lt (φ : Fin 2) {v : ℕ} (hv : (su.msR φ).M'.toNodeMap.IsNode v) :
    v < S.graph.n := by
  obtain ⟨u, hu, rfl⟩ := (su.MR_in hv).1.isIn
  exact su.ext.rc.emb.hv_lt u hu

/-- The refined annulus outside `C_g` as a `LetterSource S.graph`. -/
@[expose] def Ma : LetterSource S.graph where
  M := su.msA.M'.toNodeMap
  valid := (letterAnnulus_props su.ext.rc su.msA).1
  sphere := (letterAnnulus_props su.ext.rc su.msA).2.1
  nodes_lt := fun _ hv => Ma_nodes_lt su hv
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

/-- The refined rectangle of family `φ` inside `C_g` as a `LetterSource S.graph`. -/
@[expose] def MR (φ : Fin 2) : LetterSource S.graph where
  M := (su.msR φ).M'.toNodeMap
  valid := (letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).1
  sphere := (letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).2.1
  nodes_lt := fun _ hv => MR_nodes_lt su φ hv
  cells := liftRectCells su.ext.rc (su.prep.rect φ)
  refs := (su.msR φ).refs
  cell_ord := fun c hc =>
    ((rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.1 c hc).2.1
  cell_nd := fun c hc => by
    obtain ⟨hnd, _, hpv, hvr, _⟩ :=
      (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.1 c hc
    refine ⟨hnd, hpv, fun v hv => ?_⟩
    obtain ⟨u, huV, rfl⟩ := hvr v hv
    exact su.ext.rc.emb.hv_lt u ((su.ext.st φ).hV_sub ((su.prep.rect φ).hV_sub_st huV)).1
  cell_faces := (su.msR φ).faces_disjoint
  cell_chords := (su.msR φ).chords_disjoint
  cell_edges := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).1
  cell_edisj := fun k₁ k₂ hne e he1 he2 => by
    obtain ⟨i, _, huniq⟩ :=
      (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.1 e ⟨_, List.getElem_mem k₁.2, he1⟩
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  cell_np := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.1
  cell_sh := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.1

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

/-- `(MR φ).HasVert` coincides with membership in the pushed vertex set `V_rect` of family `φ`. -/
theorem MR_hasVert_iff (φ : Fin 2) (v : ℕ) :
    (MR su φ).HasVert v ↔ v ∈ su.ext.rc.emb.vEmb '' (su.prep.rect φ).V_rect := by
  have hlift := rectMapLift_props su.ext.rc (su.prep.rect φ)
  constructor
  · rintro (hnode | ⟨c, hc, hvc⟩)
    · obtain ⟨u, hu, rfl⟩ :=
        ((letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.1 v).mp hnode
      exact ⟨u, (su.prep.rect φ).hnodes_sub u hu, rfl⟩
    · exact (hlift.2.2.2.2.2.2.2.2.2.1 c hc).2.2.2.1 v hvc
  · intro hv
    rcases hlift.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv with hnode | ⟨c, hc, hvc⟩
    · exact Or.inl (((su.msR φ).isNode_iff v).mpr hnode)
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

theorem MR_off (φ : Fin 2) : (MR su φ).CellsOff (su.fr φ) := by
  intro k
  have hne := (su.msR φ).refs_ne_untouched k (su.prep.rect φ).f_rect
    (letterRect_cap_unt su.ext.rc (su.prep.rect φ))
  refine ⟨hne.1, hne.2, fun a ha b hb hab h => ?_⟩
  exact (letterRect_chord_off su.ext.rc (su.prep.rect φ) (su.msR φ) k ha hb hab).2 h

theorem Ωa_eq :
    su.Ωc.rotate 0 =
      [su.x1' 0] ++ su.inX' 0 ++ [su.xR' 0] ++ su.prep.inG1 ++
      [su.x1' 1] ++ su.inX' 1 ++ [su.xR' 1] ++ su.prep.inG2 ++
      [su.yR' 0] ++ su.inY' 0 ++ [su.y1' 0] ++ su.prep.inG3 ++
      [su.yR' 1] ++ su.inY' 1 ++ [su.y1' 1] ++ su.prep.inG4 := by
  rw [List.rotate_zero, su.Ωc_eq]
  simp only [LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc]

theorem ΩR_eq (φ : Fin 2) :
    su.Λ φ = [su.x1' φ] ++ su.inX' φ ++ [su.xR' φ] ++ su.Rs φ ++
      [su.yR' φ] ++ su.inY' φ ++ [su.y1' φ] ++ su.Ls φ := by
  simp only [LetterHandleSetup.Λ, LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc]

/-- The annulus and rectangle `φ` share only vertices of the two boundaries of `φ`. -/
theorem shared_R (φ : Fin 2) (v : ℕ) (hA : (Ma su).HasVert v) (hR' : (MR su φ).HasVert v) :
    v ∈ [su.x1' φ] ++ su.inX' φ ++ [su.xR' φ] ++ [su.yR' φ] ++ su.inY' φ ++ [su.y1' φ] := by
  have hvO : v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := (Ma_hasVert_iff su v).mp hA
  obtain ⟨u, huV, rfl⟩ := (MR_hasVert_iff su φ v).mp hR'
  have hu_lt : u < su.ext.rc.S_g.graph.n :=
    ((su.ext.st φ).hV_sub ((su.prep.rect φ).hV_sub_st huV)).1
  have hvI : su.ext.rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
    (su.ext.rc.emb.hv_img _).mpr ⟨u, hu_lt, rfl⟩
  have hvΩ : su.ext.rc.emb.vEmb u ∈ su.ext.rc.Ω_g := su.inOut hvI hvO
  have hu_site : u ∈ su.ext.rc.S_g.sites := su.site_of_Ω hu_lt hvΩ
  have hu_b := (su.prep.rect φ).hV_sites u huV hu_site
  have hmem := List.mem_map_of_mem (f := su.ext.rc.emb.vEmb) hu_b
  simpa only [List.map_append, List.map_cons, List.map_nil] using hmem

/-- The two rectangles `MR 0` and `MR 1` have disjoint vertex sets. -/
theorem shared_AB (v : ℕ) (h0 : (MR su 0).HasVert v) (h1 : (MR su 1).HasVert v) : False := by
  obtain ⟨u0, hu0, rfl⟩ := (MR_hasVert_iff su 0 v).mp h0
  obtain ⟨u1, hu1, heq⟩ := (MR_hasVert_iff su 1 _).mp h1
  have hu0_st : u0 ∈ (su.ext.st 0).V_st := (su.prep.rect 0).hV_sub_st hu0
  have hu1_st : u1 ∈ (su.ext.st 1).V_st := (su.prep.rect 1).hV_sub_st hu1
  have hu_eq : u1 = u0 := su.ext.rc.emb.hv_inj
    ((su.ext.st 1).hV_sub hu1_st).1 ((su.ext.st 0).hV_sub hu0_st).1 heq
  subst hu_eq
  exact Set.disjoint_left.mp su.ext.hst_V hu0_st hu1_st

/-- The cells of the annulus and of either rectangle have disjoint edge sets. -/
theorem shared_edges (c : Cell) (hc : c ∈ (Ma su).cells)
    (c' : Cell) (hc' : c' ∈ (MR su 0).cells ++ (MR su 1).cells)
    (e : ℕ) (he : e ∈ c.edges) (he' : e ∈ c'.edges) : False := by
  have heO : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.houterCells_edges c hc e he).2.1
  have hmemR : ∃ φ : Fin 2, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect := by
    rcases List.mem_append.mp hc' with hc0 | hc1
    · exact ⟨0, ((rectMapLift_props su.ext.rc (su.prep.rect 0)).2.2.2.2.2.2.2.2.2.2.2.1
        c' hc0 e he').2.1⟩
    · exact ⟨1, ((rectMapLift_props su.ext.rc (su.prep.rect 1)).2.2.2.2.2.2.2.2.2.2.2.1
        c' hc1 e he').2.1⟩
  obtain ⟨φ, e₀, he₀, rfl⟩ := hmemR
  have he₀_lt : e₀ < su.ext.rc.S_g.graph.m :=
    ((su.ext.st φ).hE_sub ((su.prep.rect φ).hE_sub_st he₀)).1
  have heI : su.ext.rc.emb.eEmb e₀ ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.emb.he_img _).mpr ⟨e₀, he₀_lt, rfl⟩
  exact Set.disjoint_left.mp (part_g su).2.2.2.2.1 heI heO

/-- The cells of the two rectangles have disjoint edge sets. -/
theorem shared_edges_AB (c : Cell) (hc : c ∈ (MR su 0).cells)
    (c' : Cell) (hc' : c' ∈ (MR su 1).cells)
    (e : ℕ) (he : e ∈ c.edges) (he' : e ∈ c'.edges) : False := by
  obtain ⟨e0, he0, rfl⟩ :=
    ((rectMapLift_props su.ext.rc (su.prep.rect 0)).2.2.2.2.2.2.2.2.2.2.2.1 c hc e he).2.1
  obtain ⟨e1, he1, heq⟩ :=
    ((rectMapLift_props su.ext.rc (su.prep.rect 1)).2.2.2.2.2.2.2.2.2.2.2.1 c' hc' _ he').2.1
  have he0_st : e0 ∈ (su.ext.st 0).E_st := (su.prep.rect 0).hE_sub_st he0
  have he1_st : e1 ∈ (su.ext.st 1).E_st := (su.prep.rect 1).hE_sub_st he1
  have he_eq : e1 = e0 := su.ext.rc.emb.he_inj
    ((su.ext.st 1).hE_sub he1_st).1 ((su.ext.st 0).hE_sub he0_st).1 heq
  subst he_eq
  exact Set.disjoint_left.mp su.ext.hst_E he0_st he1_st

end

section Chords

variable (ch : su.Chords)

public section

theorem W1_startLab : ch.W1.startLab = su.wX 1 su.aS := by
  unfold LetterChord.startLab
  have hi := ch.W1.hi₁
  simp only [ch.W1_i₁, List.getElem_idxOf]

theorem W1_endLab : ch.W1.endLab = su.wX 0 su.bS := by
  unfold LetterChord.endLab
  have hi := ch.W1.hi₂
  simp only [ch.W1_i₂, List.getElem_idxOf]

theorem W2_startLab : ch.W2.startLab = su.wY 0 su.bS := by
  unfold LetterChord.startLab
  have hi := ch.W2.hi₁
  simp only [ch.W2_i₁, List.getElem_idxOf]

theorem W2_endLab : ch.W2.endLab = su.wX 1 su.bS := by
  unfold LetterChord.endLab
  have hi := ch.W2.hi₂
  simp only [ch.W2_i₂, List.getElem_idxOf]

theorem W3_startLab : ch.W3.startLab = su.wY 1 su.bS := by
  unfold LetterChord.startLab
  have hi := ch.W3.hi₁
  simp only [ch.W3_i₁, List.getElem_idxOf]

theorem W3_endLab : ch.W3.endLab = su.wY 0 su.aS := by
  unfold LetterChord.endLab
  have hi := ch.W3.hi₂
  simp only [ch.W3_i₂, List.getElem_idxOf]

theorem W4_startLab : ch.W4.startLab = su.wX 0 su.aS := by
  unfold LetterChord.startLab
  have hi := ch.W4.hi₁
  simp only [ch.W4_i₁, List.getElem_idxOf]

theorem W4_endLab : ch.W4.endLab = su.wY 1 su.aS := by
  unfold LetterChord.endLab
  have hi := ch.W4.hi₂
  simp only [ch.W4_i₂, List.getElem_idxOf]

theorem S1_startLab (φ : Fin 2) : (ch.S1 φ).startLab = su.cX φ su.aS := by
  unfold LetterChord.startLab
  have hi := (ch.S1 φ).hi₁
  simp only [ch.S1_i₁, List.getElem_idxOf]

theorem S1_endLab (φ : Fin 2) : (ch.S1 φ).endLab = su.cY φ su.aS := by
  unfold LetterChord.endLab
  have hi := (ch.S1 φ).hi₂
  simp only [ch.S1_i₂, List.getElem_idxOf]

theorem S2_startLab (φ : Fin 2) : (ch.S2 φ).startLab = su.cY φ su.bS := by
  unfold LetterChord.startLab
  have hi := (ch.S2 φ).hi₁
  simp only [ch.S2_i₁, List.getElem_idxOf]

theorem S2_endLab (φ : Fin 2) : (ch.S2 φ).endLab = su.cX φ su.bS := by
  unfold LetterChord.endLab
  have hi := (ch.S2 φ).hi₂
  simp only [ch.S2_i₂, List.getElem_idxOf]

theorem W1_ends : ch.W1.startLab ∈ su.inX' 1 ∧ ch.W1.endLab ∈ su.inX' 0 := by
  rw [W1_startLab, W1_endLab]; exact ⟨su.wX_inX 1 su.aS_inner, su.wX_inX 0 su.bS_inner⟩

theorem W2_ends : ch.W2.startLab ∈ su.inY' 0 ∧ ch.W2.endLab ∈ su.inX' 1 := by
  rw [W2_startLab, W2_endLab]; exact ⟨su.wY_inY 0 su.bS_inner, su.wX_inX 1 su.bS_inner⟩

theorem W3_ends : ch.W3.startLab ∈ su.inY' 1 ∧ ch.W3.endLab ∈ su.inY' 0 := by
  rw [W3_startLab, W3_endLab]; exact ⟨su.wY_inY 1 su.bS_inner, su.wY_inY 0 su.aS_inner⟩

theorem W4_ends : ch.W4.startLab ∈ su.inX' 0 ∧ ch.W4.endLab ∈ su.inY' 1 := by
  rw [W4_startLab, W4_endLab]; exact ⟨su.wX_inX 0 su.aS_inner, su.wY_inY 1 su.aS_inner⟩

theorem S1_ends (φ : Fin 2) : (ch.S1 φ).startLab ∈ su.inX' φ ∧ (ch.S1 φ).endLab ∈ su.inY' φ := by
  rw [S1_startLab, S1_endLab]; exact ⟨su.cX_inX φ su.aS_inner, su.cY_inY φ su.aS_inner⟩

theorem S2_ends (φ : Fin 2) : (ch.S2 φ).startLab ∈ su.inY' φ ∧ (ch.S2 φ).endLab ∈ su.inX' φ := by
  rw [S2_startLab, S2_endLab]; exact ⟨su.cY_inY φ su.bS_inner, su.cX_inX φ su.bS_inner⟩

theorem order_XA :
    max ((su.inX' 0).idxOf ch.W4.startLab) ((su.inX' 0).idxOf (ch.S1 0).startLab) <
      min ((su.inX' 0).idxOf ch.W1.endLab) ((su.inX' 0).idxOf (ch.S2 0).endLab) := by
  rw [W4_startLab, S1_startLab, W1_endLab, S2_endLab]
  have h1 := (letterIdxOf_mid (su.Xb_nodup 0) (su.wX_inX 0 su.aS_inner)).1
  have h2 := (letterIdxOf_mid (su.Xb_nodup 0) (su.cX_inX 0 su.aS_inner)).1
  have h3 := (letterIdxOf_mid (su.Xb_nodup 0) (su.wX_inX 0 su.bS_inner)).1
  have h4 := (letterIdxOf_mid (su.Xb_nodup 0) (su.cX_inX 0 su.bS_inner)).1
  have ho := su.ends_order 0
  change su.pwA 0 = _ at h1
  change su.pcA 0 = _ at h2
  change su.pwB 0 = _ at h3
  change su.pcB 0 = _ at h4
  dsimp only [LetterHandleSetup.inX']
  wr_omega

theorem order_XB :
    max ((su.inX' 1).idxOf ch.W1.startLab) ((su.inX' 1).idxOf (ch.S1 1).startLab) <
      min ((su.inX' 1).idxOf ch.W2.endLab) ((su.inX' 1).idxOf (ch.S2 1).endLab) := by
  rw [W1_startLab, S1_startLab, W2_endLab, S2_endLab]
  have h1 := (letterIdxOf_mid (su.Xb_nodup 1) (su.wX_inX 1 su.aS_inner)).1
  have h2 := (letterIdxOf_mid (su.Xb_nodup 1) (su.cX_inX 1 su.aS_inner)).1
  have h3 := (letterIdxOf_mid (su.Xb_nodup 1) (su.wX_inX 1 su.bS_inner)).1
  have h4 := (letterIdxOf_mid (su.Xb_nodup 1) (su.cX_inX 1 su.bS_inner)).1
  have ho := su.ends_order 1
  change su.pwA 1 = _ at h1
  change su.pcA 1 = _ at h2
  change su.pwB 1 = _ at h3
  change su.pcB 1 = _ at h4
  dsimp only [LetterHandleSetup.inX']
  wr_omega

theorem order_YA :
    max ((su.inY' 0).idxOf ch.W2.startLab) ((su.inY' 0).idxOf (ch.S2 0).startLab) <
      min ((su.inY' 0).idxOf ch.W3.endLab) ((su.inY' 0).idxOf (ch.S1 0).endLab) := by
  rw [W2_startLab, S2_startLab, W3_endLab, S1_endLab]
  have h1 := (letterIdxOf_mid (su.Yb_nodup 0) (su.wY_inY 0 su.bS_inner)).1
  have h2 := (letterIdxOf_mid (su.Yb_nodup 0) (su.cY_inY 0 su.bS_inner)).1
  have h3 := (letterIdxOf_mid (su.Yb_nodup 0) (su.wY_inY 0 su.aS_inner)).1
  have h4 := (letterIdxOf_mid (su.Yb_nodup 0) (su.cY_inY 0 su.aS_inner)).1
  have ho := su.ends_order 0
  change su.qwB 0 = _ at h1
  change su.qcB 0 = _ at h2
  change su.qwA 0 = _ at h3
  change su.qcA 0 = _ at h4
  dsimp only [LetterHandleSetup.inY']
  wr_omega

theorem order_YB :
    max ((su.inY' 1).idxOf ch.W3.startLab) ((su.inY' 1).idxOf (ch.S2 1).startLab) <
      min ((su.inY' 1).idxOf ch.W4.endLab) ((su.inY' 1).idxOf (ch.S1 1).endLab) := by
  rw [W3_startLab, S2_startLab, W4_endLab, S1_endLab]
  have h1 := (letterIdxOf_mid (su.Yb_nodup 1) (su.wY_inY 1 su.bS_inner)).1
  have h2 := (letterIdxOf_mid (su.Yb_nodup 1) (su.cY_inY 1 su.bS_inner)).1
  have h3 := (letterIdxOf_mid (su.Yb_nodup 1) (su.wY_inY 1 su.aS_inner)).1
  have h4 := (letterIdxOf_mid (su.Yb_nodup 1) (su.cY_inY 1 su.aS_inner)).1
  have ho := su.ends_order 1
  change su.qwB 1 = _ at h1
  change su.qcB 1 = _ at h2
  change su.qwA 1 = _ at h3
  change su.qcA 1 = _ at h4
  dsimp only [LetterHandleSetup.inY']
  wr_omega

theorem W_disj :
    [ch.W1.nds, ch.W2.nds, ch.W3.nds, ch.W4.nds].Pairwise fun P Q => ∀ v ∈ P, v ∉ Q := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨fun v h1 h2 => su.pathW12_disj ((ch.W1_nds v).mp h1).1 ((ch.W2_nds v).mp h2).1,
      fun v h1 h3 => su.pathW13_disj ((ch.W1_nds v).mp h1).1 ((ch.W3_nds v).mp h3).1,
      fun v h1 h4 => su.pathW14_disj ((ch.W1_nds v).mp h1).1 ((ch.W4_nds v).mp h4).1⟩,
    ⟨fun v h2 h3 => su.pathW23_disj ((ch.W2_nds v).mp h2).1 ((ch.W3_nds v).mp h3).1,
      fun v h2 h4 => su.pathW24_disj ((ch.W2_nds v).mp h2).1 ((ch.W4_nds v).mp h4).1⟩,
    ⟨fun v h3 h4 => su.pathW34_disj ((ch.W3_nds v).mp h3).1 ((ch.W4_nds v).mp h4).1,
      fun _ h => h.elim⟩⟩

theorem S_disj (φ : Fin 2) : ∀ v ∈ (ch.S1 φ).nds, v ∉ (ch.S2 φ).nds := by
  intro v h1 h2
  have hP1 := ((ch.S1_nds φ v).mp h1).1
  have hP2 : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts := by
    simpa [LetterHandleSetup.pathS2, Path.reverse] using ((ch.S2_nds φ v).mp h2).1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hP1
  obtain ⟨u', hu', he⟩ := List.mem_map.mp hP2
  have heq : u' = u := su.ext.rc.emb.hv_inj ((su.ext.hst_paths φ _).2.2.2.1 u' hu')
    ((su.ext.hst_paths φ _).2.2.2.1 u hu) he
  subst heq
  exact Set.disjoint_left.mp (su.ext.hst_disj φ su.aS su.bS (ne_of_lt su.aS_lt_bS)) hu hu'

/-! ## Far side of `W1`, `W2`, `W3`, and `W4` -/

/-- Helper: if the prefix of `radX 0 k_mid` up to `Ω_g` avoids the cut labels `W.ν` of an annulus
chord `W`, then `letterOuter` lies on the far (non-kept) side of `W`. -/
private theorem far_of_mid_miss (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc)
    {k_mid : Fin (8 * n)}
    (hmiss : ∀ v ∈ ((su.radX 0 k_mid).subpath 0 (su.fX 0 k_mid)).verts, v ∉ W.ν) :
    ¬ onChosenSide su.msA.M'.toMap W.C W.side (letterOuter su.ext.rc su.msA) := by
  obtain ⟨hf_lt, -, -, hU_out, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  let U := (su.radX 0 k_mid).subpath 0 (su.fX 0 k_mid)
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
    have hfirst : U.first = (su.radX 0 k_mid).first := by
      dsimp only [U]
      rw [Path.subpath_first (Nat.zero_le _) (su.fX_lt 0 k_mid)]
      exact (letterPath_first_eq (by have := su.fX_lt 0 k_mid; wr_omega)).symm
    rw [hfirst]
    exact (su.hX_orth 0 (su.ext.sel 0 k_mid)).1.2.1
  obtain ⟨r_o, hro, pos_o, -, -, hlab_o⟩ := hA.2.2.2.2.2.2.1
  obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hU_first_site
  let zs : Fin su.msA.M'.F := su.msA.M'.faceStep^[pos_o ⟨io, hio⟩] r_o
  have hzs_f : su.msA.M'.SameFace (letterOuter su.ext.rc su.msA) zs :=
    hro.trans (su.msA.M'.toMap.sameFace_faceStep_iterate r_o _)
  have hzs_lab : su.msA.M'.lab zs = some U.first := (hlab_o ⟨io, hio⟩).trans (congrArg some hio_eq)
  have hU_last_Ωc : U.last ∈ su.Ωc := by
    dsimp only [U]
    rw [Path.subpath_last (Nat.zero_le _) (su.fX_lt 0 k_mid)]
    exact su.mem_Ωc.mpr (su.wX_Ω 0 k_mid)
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

/-- A vertex on the prefix of `radX 0 k_mid` up to `Ω_g` cannot lie in the tail of `Ωc` after
`Xb 0`. -/
private theorem mid_not_Ωc_tail {k_mid : Fin (8 * n)} (hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3)
    {t : ℕ} (ht_le : t ≤ su.fX 0 k_mid) (ht_lt : t < (su.radX 0 k_mid).verts.length)
    (htail : (su.radX 0 k_mid).verts[t]'ht_lt ∈
      su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
        su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4) : False := by
  obtain ⟨_, _, hpre, _, _⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  have hvΩ : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g := by
    apply su.mem_Ωc.mp
    rw [su.Ωc_eq]
    have hsplit : su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++
        su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4 =
        su.Xb 0 ++ (su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
          su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4) := by
      simp only [List.append_assoc]
    rw [hsplit]
    exact List.mem_append_right _ htail
  have hteq : t = su.fX 0 k_mid := by
    rcases lt_or_eq_of_le ht_le with hlt | h
    · exact (hpre t hlt hvΩ).elim
    · exact h
  have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := by
    subst hteq
    exact su.mem_Xb_of_inX (su.wX_inX 0 hk_in)
  have hnd := su.Ωc_nodup
  rw [su.Ωc_eq] at hnd
  have hnd' : (su.Xb 0 ++ (su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
      su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4)).Nodup := by
    simpa only [List.append_assoc] using hnd
  exact (List.nodup_append.mp hnd').2.2 _ hvX _ htail rfl

/-- A vertex on the prefix of `radX 0 k_mid` (for `a* < k_mid < b*`) cannot lie on the extra level
cycle `su.cyc.D (letterEx n)`. -/
private theorem mid_not_D_ex {k_mid : Fin (8 * n)} (hk_a : su.aS < k_mid) (hk_b : k_mid < su.bS)
    {t : ℕ} (ht_le : t ≤ su.fX 0 k_mid) (ht_lt : t < (su.radX 0 k_mid).verts.length)
    (hvD : (su.radX 0 k_mid).verts[t]'ht_lt ∈ (su.cyc.D (letterEx n)).verts) : False := by
  have hv_pre : (su.radX 0 k_mid).verts[t]'ht_lt ∈
      ((su.radX 0 k_mid).subpath 0 (su.ext.bX0 0 (su.ext.sel 0 k_mid))).verts :=
    (Path.mem_subpath_verts_iff (Nat.zero_le _)
      (Nat.lt_of_succ_lt (su.ext.hbX0 0 _)) _).mpr
      ⟨t, Nat.zero_le _, le_trans ht_le (su.fX_le 0 k_mid), ht_lt, rfl⟩
  have hv_mid : (su.radX 0 k_mid).verts[t]'ht_lt ∈
      (letterMid (su.radX 0 k_mid) 0 (su.ext.bX0 0 (su.ext.sel 0 k_mid))
        (su.ext.rc.emb.pushPath ((su.ext.st 0).rails k_mid)) (su.radY 0 k_mid) 0
        (su.ext.bY0 0 (su.ext.sel 0 k_mid))).verts := by
    unfold letterMid Path.append
    simp only [List.mem_append]
    exact Or.inl (Or.inl hv_pre)
  exact Set.disjoint_left.mp (su.cyc.hfull_miss (letterEx n) 0 k_mid hk_a hk_b) hv_mid hvD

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
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  refine far_of_mid_miss su ch.W1 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W1_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hXd | hG1) | hXt)
  · have hget : (su.Xb 1).getD (su.pwA 1) 0 = su.wX 1 su.aS :=
      LetterHandleSetup.getD_idxOf (su.mem_Xb_of_inX (su.wX_inX 1 su.aS_inner))
    rw [hget] at h1
    have hdisj := su.disj_XX (φ := 0) (ψ := 1) (i := su.ext.sel 0 k_mid) (j := su.ext.sel 1 su.aS)
      (Or.inl (by decide))
    exact Set.disjoint_left.mp hdisj (List.getElem_mem ht_lt) (h1 ▸ List.getElem_mem _)
  · have hvP : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.pathW1.verts :=
      ((ch.W1_nds _).mp (ch.W1.mem_nds_of_mid hmid)).1
    rcases (su.pathW1_props.2.2.2.2.1 _).mp hvP with hX1 | hA1 | hX0
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) 1 su.aS)) (su.fX_lt 1 su.aS) _).mp hX1
      exact Set.disjoint_left.mp (su.disj_XX (Or.inl (by decide))) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · exact mid_not_D_ex su hk_a hk_b ht_le ht_lt
        ((su.cyc.hD_verts (letterEx n) _).mpr (Or.inr ⟨_, by simp, hA1⟩))
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) 0 su.bS)) (su.fX_lt 0 su.bS) _).mp hX0
      have hne : su.ext.sel 0 k_mid ≠ su.ext.sel 0 su.bS := fun h =>
        ne_of_lt hk_b ((su.ext.hsel_mono 0).injective h)
      exact Set.disjoint_left.mp (su.disj_XX (Or.inr hne)) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := List.mem_of_mem_drop hXd
    have hvΩ : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g := su.Xb_Ω hvX
    have hteq : t = su.fX 0 k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hord : (su.Xb 0).idxOf (su.wX 0 k_mid) < su.pwB 0 :=
      su.X_order hk_in.1 hk_b su.bS_inner.2 (su.wX_mem_pre 0 k_mid) (su.wX_Ω 0 k_mid)
        (su.wX_mem_pre 0 su.bS) (su.wX_Ω 0 su.bS)
    have hXd' : su.wX 0 k_mid ∈ (su.Xb 0).drop (su.pwB 0) := by subst hteq; exact hXd
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hXd'
    have hq_lt : su.pwB 0 + q < (su.Xb 0).length := by simp only [List.length_drop] at hq; wr_omega
    have hget : (su.Xb 0)[su.pwB 0 + q]'hq_lt = su.wX 0 k_mid := by
      simpa only [List.getElem_drop] using hqeq
    have hidx : (su.Xb 0).idxOf (su.wX 0 k_mid) = su.pwB 0 + q := by
      rw [← hget]
      exact List.Nodup.idxOf_getElem (su.Xb_nodup 0) (su.pwB 0 + q) hq_lt
    wr_omega
  · exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · have hvX1 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 1 := List.mem_of_mem_take hXt
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)

/-- The outer face of the refined annulus lies on the far side of `ch.W2`. -/
theorem far_W2 :
    ¬ onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, -, -, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  refine far_of_mid_miss su ch.W2 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W2_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hXd | hG2) | hYt)
  · have hget : (su.Yb 0).getD (su.qwB 0) 0 = su.wY 0 su.bS :=
      LetterHandleSetup.getD_idxOf (su.mem_Yb_of_inY (su.wY_inY 0 su.bS_inner))
    rw [hget] at h1
    exact Set.disjoint_left.mp (su.disj_XY 0 0 _ _) (List.getElem_mem ht_lt)
      (by rw [h1]; exact List.getElem_mem (su.fY_lt 0 su.bS))
  · have hvP : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.pathW2.verts :=
      ((ch.W2_nds _).mp (ch.W2.mem_nds_of_mid hmid)).1
    rcases (su.pathW2_props.2.2.2.2.1 _).mp hvP with hY0 | hA2 | hX1
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) 0 su.bS)) (su.fY_lt 0 su.bS) _).mp hY0
      exact Set.disjoint_left.mp (su.disj_XY 0 0 _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · exact mid_not_D_ex su hk_a hk_b ht_le ht_lt
        ((su.cyc.hD_verts (letterEx n) _).mpr (Or.inr ⟨_, by simp, hA2⟩))
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) 1 su.bS)) (su.fX_lt 1 su.bS) _).mp hX1
      exact Set.disjoint_left.mp (su.disj_XX (Or.inl (by decide))) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvX1 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 1 := List.mem_of_mem_drop hXd
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · have hvY0 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Yb 0 := List.mem_of_mem_take hYt
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)

/-- The outer face of the refined annulus lies on the far side of `ch.W3`. -/
theorem far_W3 :
    ¬ onChosenSide su.msA.M'.toMap ch.W3.C ch.W3.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, -, -, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  refine far_of_mid_miss su ch.W3 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W3_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hYd | hG3) | hYt)
  · have hget : (su.Yb 1).getD (su.qwB 1) 0 = su.wY 1 su.bS :=
      LetterHandleSetup.getD_idxOf (su.mem_Yb_of_inY (su.wY_inY 1 su.bS_inner))
    rw [hget] at h1
    exact Set.disjoint_left.mp (su.disj_XY 0 1 _ _) (List.getElem_mem ht_lt)
      (by rw [h1]; exact List.getElem_mem (su.fY_lt 1 su.bS))
  · have hvP : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.pathW3.verts :=
      ((ch.W3_nds _).mp (ch.W3.mem_nds_of_mid hmid)).1
    rcases (su.pathW3_props.2.2.2.2.1 _).mp hvP with hY1 | hA3 | hY0
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) 1 su.bS)) (su.fY_lt 1 su.bS) _).mp hY1
      exact Set.disjoint_left.mp (su.disj_XY 0 1 _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · exact mid_not_D_ex su hk_a hk_b ht_le ht_lt
        ((su.cyc.hD_verts (letterEx n) _).mpr (Or.inr ⟨_, by simp, hA3⟩))
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) 0 su.aS)) (su.fY_lt 0 su.aS) _).mp hY0
      exact Set.disjoint_left.mp (su.disj_XY 0 0 _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvY0 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Yb 0 := List.mem_of_mem_drop hYd
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · have hvY1 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Yb 1 := List.mem_of_mem_take hYt
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)

/-- The outer face of the refined annulus lies on the far side of `ch.W4`. -/
theorem far_W4 :
    ¬ onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, -, hpre, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  refine far_of_mid_miss su ch.W4 (k_mid := k_mid) fun v hv hvν => ?_
  obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
  rw [ch.W4_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hYd | hG4) | hXt)
  · have hget : (su.Xb 0).getD (su.pwA 0) 0 = su.wX 0 su.aS :=
      LetterHandleSetup.getD_idxOf (su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner))
    rw [hget] at h1
    have hne : su.ext.sel 0 k_mid ≠ su.ext.sel 0 su.aS := fun h =>
      ne_of_gt hk_a ((su.ext.hsel_mono 0).injective h)
    exact Set.disjoint_left.mp (su.disj_XX (Or.inr hne)) (List.getElem_mem ht_lt)
      (by rw [h1]; exact List.getElem_mem (su.fX_lt 0 su.aS))
  · have hvP : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.pathW4.verts :=
      ((ch.W4_nds _).mp (ch.W4.mem_nds_of_mid hmid)).1
    rcases (su.pathW4_props.2.2.2.2.1 _).mp hvP with hX0 | hA4 | hY1
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) 0 su.aS)) (su.fX_lt 0 su.aS) _).mp hX0
      have hne : su.ext.sel 0 k_mid ≠ su.ext.sel 0 su.aS := fun h =>
        ne_of_gt hk_a ((su.ext.hsel_mono 0).injective h)
      exact Set.disjoint_left.mp (su.disj_XX (Or.inr hne)) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
    · exact mid_not_D_ex su hk_a hk_b ht_le ht_lt
        ((su.cyc.hD_verts (letterEx n) _).mpr (Or.inr ⟨_, by simp, hA4⟩))
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) 1 su.aS)) (su.fY_lt 1 su.aS) _).mp hY1
      exact Set.disjoint_left.mp (su.disj_XY 0 1 _ _) (List.getElem_mem ht_lt)
        (hq_eq ▸ List.getElem_mem hq_lt)
  · have hvY1 : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Yb 1 := List.mem_of_mem_drop hYd
    exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · exact mid_not_Ωc_tail su hk_in ht_le ht_lt (by simp only [List.mem_append]; tauto)
  · have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := List.mem_of_mem_take hXt
    have hvΩ : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g := su.Xb_Ω hvX
    have hteq : t = su.fX 0 k_mid := by
      rcases lt_or_eq_of_le ht_le with hlt | h
      · exact (hpre t hlt hvΩ).elim
      · exact h
    have hord : su.pwA 0 < (su.Xb 0).idxOf (su.wX 0 k_mid) :=
      su.X_order su.aS_inner.1 hk_a hk_in.2 (su.wX_mem_pre 0 su.aS) (su.wX_Ω 0 su.aS)
        (su.wX_mem_pre 0 k_mid) (su.wX_Ω 0 k_mid)
    have hXt' : su.wX 0 k_mid ∈ (su.Xb 0).take (su.pwA 0) := by subst hteq; exact hXt
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hXt'
    have hq_lt : q < su.pwA 0 := by simp only [List.length_take] at hq; wr_omega
    have hget : (su.Xb 0)[q]'(by have := su.ends_pos 0; wr_omega) = su.wX 0 k_mid := by
      simpa only [List.getElem_take] using hqeq
    have hidx : (su.Xb 0).idxOf (su.wX 0 k_mid) = q := by
      rw [← hget]
      exact List.Nodup.idxOf_getElem (su.Xb_nodup 0) q (by have := su.ends_pos 0; wr_omega)
    wr_omega

end

end Chords

end Sources

end HandleInput

end MinorDecomp
