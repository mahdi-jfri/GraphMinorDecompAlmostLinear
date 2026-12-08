module

public import MinorDecomp.Nest.Lemma107LetterHandleRingEx
public import MinorDecomp.Nest.Lemma107LetterCrossCells
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Wram.FastArithHook

/-!
# The cells of the child sphere of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the graph in the child
sphere of a handle band through the cells of the refined annulus and of the two refined rectangles
that the eight cuts keep. Here we check the cell conditions of a traced sphere for them
(`PieceRing.cell_*`), as for a crosscap (`Nest/Lemma107LetterCrossCells.lean`).

The annulus meets each rectangle only on `Ω_g`: the annulus lies in the graph outside `C_g`, the
rectangles in the graph inside, and these two graphs share only `Ω_g` and no edge. The two
rectangles share no vertex, since their strips are disjoint. Two pieces of one source keep
disjoint sets of cells, since their kept sides are disjoint. Two chords of different pieces never
join the same two consecutive nodes: for one source their cuts are disjoint, for the two
rectangles their nodes differ, and a chord of the annulus has its two ends on the boundaries of
different families, while a chord of a rectangle has its nodes in one family.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## Inside and outside `C_g` -/

/-- The partition of the graph by the trace of `C_g` (`inner_outer_partition`). -/
theorem partition :
    (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts = {v | v < S.graph.n} ∧
      Disjoint (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  have hΓg_cyc : T.map.IsCycle su.ext.rc.Γ_g := su.ext.rc.hΓ_eq ▸
    T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR))
  have hΓg_sep : T.SeparatesCenter su.ext.rc.Γ_g := fun h =>
    hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp (su.ext.rc.hΓ_eq ▸ h))
  have h := T.inner_outer_partition hR su.hCyl arcChoice hΓg_cyc hΓg_sep
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- A vertex outside `C_g` is a vertex of `G`. -/
theorem out_lt {v : ℕ} (h : v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts) :
    v < S.graph.n := by
  have : v ∈ {v | v < S.graph.n} := su.partition.1 ▸ Or.inr h
  exact this

/-- A vertex of a cell of the annulus is outside `C_g`. -/
theorem annCell_out {c : Cell} (hc : c ∈ su.ext.rc.outerCells) {v : ℕ} (hv : v ∈ c.verts) :
    v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
  (su.ext.rc.houterCells_props c hc).2.2.1 v hv

/-- A vertex of a cell of the rectangle of `φ` is pushed from the strip of `φ`. -/
theorem rectCell_in {φ : Fin 2} {c : Cell} (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ))
    {v : ℕ} (hv : v ∈ c.verts) :
    su.IsInR φ v ∧ ∃ u ∈ (su.prep.rect φ).V_rect, su.ext.rc.emb.vEmb u = v := by
  obtain ⟨u, hu, rfl⟩ :=
    ((rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.1 c hc).2.2.2.1 v hv
  exact ⟨⟨u, (su.prep.rect φ).hV_sub_st hu, rfl⟩, u, hu, rfl⟩

/-- An edge of a cell of the annulus and an edge of a cell of a rectangle differ: one is outside
`C_g`, the other inside. -/
theorem annRect_edges {φ : Fin 2} {c c' : Cell} (hc : c ∈ su.ext.rc.outerCells)
    (hc' : c' ∈ liftRectCells su.ext.rc (su.prep.rect φ)) {e : ℕ} (he : e ∈ c.edges) :
    e ∉ c'.edges := by
  intro he'
  have hO := (su.ext.rc.houterCells_edges c hc e he).2.1
  obtain ⟨-, ⟨i, hi, rfl⟩, -⟩ :=
    (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.2.2.1 c' hc' _ he'
  have hI : su.ext.rc.emb.eEmb i ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.emb.he_img _).mpr
      ⟨i, ((su.ext.st φ).hE_sub ((su.prep.rect φ).hE_sub_st hi)).1, rfl⟩
  exact Set.disjoint_left.mp su.partition.2 hI hO

/-- Cells of the two rectangles share no vertex, since the strips are disjoint. -/
theorem rectRect_verts {φ ψ : Fin 2} (hφψ : φ ≠ ψ) {c c' : Cell}
    (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ))
    (hc' : c' ∈ liftRectCells su.ext.rc (su.prep.rect ψ)) {v : ℕ} (hv : v ∈ c.verts)
    (hv' : v ∈ c'.verts) : False :=
  su.IsInR_ne hφψ (su.rectCell_in hc hv).1 (su.rectCell_in hc' hv').1

/-- Cells of the two rectangles share no edge: an edge of a cell joins vertices of the cell. -/
theorem rectRect_edges {φ ψ : Fin 2} (hφψ : φ ≠ ψ) {c c' : Cell}
    (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ))
    (hc' : c' ∈ liftRectCells su.ext.rc (su.prep.rect ψ)) {e : ℕ} (he : e ∈ c.edges) :
    e ∉ c'.edges := by
  intro he'
  obtain ⟨h, h1, -⟩ := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).1 c hc e he
  obtain ⟨h', h1', -⟩ := (letterRect_cells su.ext.rc (su.prep.rect ψ) (su.msR ψ)).1 c' hc' e he'
  exact su.rectRect_verts hφψ hc hc' h1 h1'

/-- A vertex of `Ω_g` is a node of the refined annulus: it labels the hole. -/
theorem annNode_of_Ω {v : ℕ} (hv : v ∈ su.ext.rc.Ω_g) : su.msA.M'.IsNode v := by
  have hm : some v ∈ su.ext.rc.M_out.faceLabs su.ext.rc.hole_out := by
    rw [su.ext.rc.hM_out_hole_labs]; exact List.mem_map_of_mem hv
  obtain ⟨z, -, hz⟩ := letterFlag_of_mem_faceLabs hm
  exact ((letterAnnulus_props su.ext.rc su.msA).2.2.2.1 v).mpr ⟨z, hz⟩

/-- A vertex of a cell of the rectangle of `φ` on `Ω_g` is a node of the refined rectangle. It is
a society vertex of the inner society, so it is on a boundary, which labels the cap. -/
theorem rectNode_of_Ω {φ : Fin 2} {c : Cell} (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ))
    {v : ℕ} (hv : v ∈ c.verts) (hΩ : v ∈ su.ext.rc.Ω_g) : (su.msR φ).M'.IsNode v := by
  obtain ⟨-, u, hu, rfl⟩ := su.rectCell_in hc hv
  have hu_lt : u < su.ext.rc.S_g.graph.n :=
    ((su.ext.st φ).hV_sub ((su.prep.rect φ).hV_sub_st hu)).1
  -- `u` is a society vertex of the inner society.
  have hsite : u ∈ su.ext.rc.S_g.sites := by
    have hΩ' : su.ext.rc.emb.vEmb u ∈ su.ext.rc.S_g.sites.map su.ext.rc.emb.vEmb := by
      rw [su.ext.rc.emb.hsites]; exact hΩ
    obtain ⟨w, hw, hwu⟩ := List.mem_map.mp hΩ'
    have hw_lt : w < su.ext.rc.S_g.graph.n := su.ext.rc.hS_g.2.2 w hw
    rw [su.ext.rc.emb.hv_inj hw_lt hu_lt hwu] at hw
    exact hw
  have hbank := (su.prep.rect φ).hV_sites u hu hsite
  have hlab : some u ∈ (su.prep.rect φ).M_rect.faceLabs (su.prep.rect φ).f_rect := by
    rw [(su.prep.rect φ).hf_labs]
    refine List.mem_map_of_mem ?_
    simp only [List.mem_append, List.mem_singleton] at hbank ⊢
    tauto
  obtain ⟨z, -, hz⟩ := letterFlag_of_mem_faceLabs hlab
  exact ((letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.1 _).mpr ⟨u, ⟨z, hz⟩, rfl⟩

/-- A node of a source is a vertex of `G`. -/
theorem srcNode_lt {v : ℕ}
    (h : su.msA.M'.IsNode v ∨ (su.msR 0).M'.IsNode v ∨ (su.msR 1).M'.IsNode v) :
    v < S.graph.n := by
  rcases h with h | h | h
  · exact su.out_lt (su.MA_out h)
  · obtain ⟨u, hu, rfl⟩ := (su.MR_in h).1.isIn
    exact su.ext.rc.emb.hv_lt u hu
  · obtain ⟨u, hu, rfl⟩ := (su.MR_in h).1.isIn
    exact su.ext.rc.emb.hv_lt u hu

/-- An inner node of a boundary `X` is pushed from the strip of its family. -/
theorem inX_inR {φ : Fin 2} {v : ℕ} (hv : v ∈ su.inX' φ) : su.IsInR φ v := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact ⟨u, (su.ext.st φ).hsites_in u (Or.inl ((su.prep.rect φ).hX_sub u hu)), rfl⟩

/-- An inner node of a boundary `Y` is pushed from the strip of its family. -/
theorem inY_inR {φ : Fin 2} {v : ℕ} (hv : v ∈ su.inY' φ) : su.IsInR φ v := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact ⟨u, (su.ext.st φ).hsites_in u (Or.inr ((su.prep.rect φ).hY_sub u hu)), rfl⟩

/-! ## Cells of one source -/

/-- Distinct cells of the annulus share no edge. -/
theorem ann_edisj {j j' : Fin su.ext.rc.outerCells.length} (h : j ≠ j') :
    ∀ e, e ∈ su.ext.rc.outerCells[j].edges → e ∉ su.ext.rc.outerCells[j'].edges := by
  intro e he he'
  obtain ⟨i, -, hu⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.1 e
    ⟨_, List.getElem_mem j.2, he⟩
  exact h ((hu j he).trans (hu j' he').symm)

/-- Distinct cells of a rectangle share no edge. -/
theorem rect_edisj (φ : Fin 2) {j j' : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length}
    (h : j ≠ j') :
    ∀ e, e ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[j].edges →
      e ∉ (liftRectCells su.ext.rc (su.prep.rect φ))[j'].edges := by
  intro e he he'
  obtain ⟨i, -, hu⟩ := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.1 e
    ⟨_, List.getElem_mem j.2, he⟩
  exact h ((hu j he).trans (hu j' he').symm)

/-- A vertex of a cell of the annulus that is a node of a source is a node of the annulus: a
node of a rectangle is inside `C_g`, so on `Ω_g`. -/
theorem annCell_node {c : Cell} (hc : c ∈ su.ext.rc.outerCells) {v : ℕ} (hv : v ∈ c.verts)
    (h : su.msA.M'.IsNode v ∨ (su.msR 0).M'.IsNode v ∨ (su.msR 1).M'.IsNode v) :
    su.msA.M'.IsNode v := by
  rcases h with h | h | h
  · exact h
  · exact su.annNode_of_Ω (su.inOut (su.MR_in h).1.isIn.inner (su.annCell_out hc hv))
  · exact su.annNode_of_Ω (su.inOut (su.MR_in h).1.isIn.inner (su.annCell_out hc hv))

/-- A vertex of a cell of the rectangle of `φ` that is a node of a source is a node of that
rectangle: a node of the annulus is outside `C_g`, so on `Ω_g`, and the other rectangle has no
vertex in common with this one. -/
theorem rectCell_node {φ : Fin 2} {c : Cell} (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ))
    {v : ℕ} (hv : v ∈ c.verts)
    (h : su.msA.M'.IsNode v ∨ (su.msR 0).M'.IsNode v ∨ (su.msR 1).M'.IsNode v) :
    (su.msR φ).M'.IsNode v := by
  have hin := (su.rectCell_in hc hv).1
  rcases h with h | h | h
  · exact su.rectNode_of_Ω hc hv (su.inOut hin.isIn.inner (su.MA_out h))
  · by_cases hφ : φ = 0
    · subst hφ; exact h
    · exact (su.IsInR_ne hφ hin (su.MR_in h).1).elim
  · by_cases hφ : φ = 1
    · subst hφ; exact h
    · exact (su.IsInR_ne hφ hin (su.MR_in h).1).elim

/-- A vertex of a cell of the annulus and of a cell of a rectangle is on `Ω_g`. -/
theorem annRect_Ω {φ : Fin 2} {c c' : Cell} (hc : c ∈ su.ext.rc.outerCells)
    (hc' : c' ∈ liftRectCells su.ext.rc (su.prep.rect φ)) {v : ℕ} (hv : v ∈ c.verts)
    (hv' : v ∈ c'.verts) : v ∈ su.ext.rc.Ω_g :=
  su.inOut (su.rectCell_in hc' hv').1.isIn.inner (su.annCell_out hc hv)

/-- The chords of the annulus miss the face `fa` on both sides. -/
theorem ann_chord_off (j : Fin su.ext.rc.outerCells.length) :
    ∀ a ∈ su.ext.rc.outerCells[j].ports, ∀ b ∈ su.ext.rc.outerCells[j].ports, a ≠ b →
      ¬ su.msA.M'.toNodeMap.SameFace su.fa ((su.msA.refs j).chord a b) ∧
      ¬ su.msA.M'.toNodeMap.SameFace su.fa (su.msA.M'.t2 ((su.msA.refs j).chord a b)) := by
  intro a ha b hb hab
  have hf : su.msA.M'.SameFace (letterHole su.ext.rc su.msA) su.fa :=
    su.msA.M'.sameFace_faceStep_iterate _ _
  have h := letterAnnulus_chord_off su.ext.rc su.msA j ha hb hab
  exact ⟨fun h' => h.1 (hf.trans h'), fun h' => h.2.1 (hf.trans h')⟩

/-- The chords of a rectangle miss its cap on both sides. -/
theorem rect_chord_off (φ : Fin 2) (j : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length) :
    ∀ a ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[j].ports,
      ∀ b ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[j].ports, a ≠ b →
      ¬ (su.msR φ).M'.toNodeMap.SameFace (su.fr φ) (((su.msR φ).refs j).chord a b) ∧
      ¬ (su.msR φ).M'.toNodeMap.SameFace (su.fr φ)
        ((su.msR φ).M'.t2 (((su.msR φ).refs j).chord a b)) :=
  fun _ ha _ hb hab => letterRect_chord_off su.ext.rc (su.prep.rect φ) (su.msR φ) j ha hb hab

namespace Chords

variable {su} (ch : su.Chords)

/-! ## Steps of chords of different pieces -/

/-- **A chord of the annulus whose ends lie in the two families shares no step with a chord of a
rectangle.** The two nodes of a common step are nodes of both sources, so on `Ω_g`, where the
chord of the annulus has only its ends. So they are its two ends, one in each family. But both
are nodes of one rectangle. -/
theorem step_WS (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {ψ₁ ψ₂ : Fin 2}
    (hψ : ψ₁ ≠ ψ₂) (h₁ : su.IsInR ψ₁ (su.Ωc[W.i₁]'W.hi₁))
    (h₂ : su.IsInR ψ₂ (su.Ωc[W.i₂]'W.hi₂)) {φ : Fin 2}
    (Sc : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ)) {a b : ℕ} (h : W.IsStep a b)
    (h' : Sc.IsStep a b) : False := by
  have hA : ∀ v ∈ W.nds, su.msA.M'.IsNode v := fun v hv => W.src_node_of_ν (W.mem_ν_of_nds hv)
  have hR' : ∀ v ∈ Sc.nds, (su.msR φ).M'.IsNode v := fun v hv =>
    Sc.src_node_of_ν (Sc.mem_ν_of_nds hv)
  have ha := su.MR_in (hR' a h'.mem.1)
  have hb := su.MR_in (hR' b h'.mem.2)
  have hends := LetterChord.IsStep.ends W h (su.AR_Ωc (hA a h.mem.1) (hR' a h'.mem.1))
    (su.AR_Ωc (hA b h.mem.2) (hR' b h'.mem.2))
  have hφ : ∀ {ψ : Fin 2} {v : ℕ}, su.IsInR ψ v → su.IsInR φ v → φ = ψ := fun hψv hφv => by
    by_contra hne
    exact su.IsInR_ne hne hφv hψv
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hψ ((hφ h₁ ha.1).symm.trans (hφ h₂ hb.1))
  · exact hψ ((hφ h₁ hb.1).symm.trans (hφ h₂ ha.1))

theorem W1_ends : su.IsInR 1 (su.Ωc[ch.W1.i₁]'ch.W1.hi₁) ∧
    su.IsInR 0 (su.Ωc[ch.W1.i₂]'ch.W1.hi₂) := by
  constructor
  · simp only [ch.W1_i₁, List.getElem_idxOf]; exact su.inX_inR (su.wX_inX 1 su.aS_inner)
  · simp only [ch.W1_i₂, List.getElem_idxOf]; exact su.inX_inR (su.wX_inX 0 su.bS_inner)

theorem W2_ends : su.IsInR 0 (su.Ωc[ch.W2.i₁]'ch.W2.hi₁) ∧
    su.IsInR 1 (su.Ωc[ch.W2.i₂]'ch.W2.hi₂) := by
  constructor
  · simp only [ch.W2_i₁, List.getElem_idxOf]; exact su.inY_inR (su.wY_inY 0 su.bS_inner)
  · simp only [ch.W2_i₂, List.getElem_idxOf]; exact su.inX_inR (su.wX_inX 1 su.bS_inner)

theorem W3_ends : su.IsInR 1 (su.Ωc[ch.W3.i₁]'ch.W3.hi₁) ∧
    su.IsInR 0 (su.Ωc[ch.W3.i₂]'ch.W3.hi₂) := by
  constructor
  · simp only [ch.W3_i₁, List.getElem_idxOf]; exact su.inY_inR (su.wY_inY 1 su.bS_inner)
  · simp only [ch.W3_i₂, List.getElem_idxOf]; exact su.inY_inR (su.wY_inY 0 su.aS_inner)

theorem W4_ends : su.IsInR 0 (su.Ωc[ch.W4.i₁]'ch.W4.hi₁) ∧
    su.IsInR 1 (su.Ωc[ch.W4.i₂]'ch.W4.hi₂) := by
  constructor
  · simp only [ch.W4_i₁, List.getElem_idxOf]; exact su.inX_inR (su.wX_inX 0 su.aS_inner)
  · simp only [ch.W4_i₂, List.getElem_idxOf]; exact su.inY_inR (su.wY_inY 1 su.aS_inner)

/-- **No two chords of different pieces share a step.** -/
theorem handleCh_steps : ∀ i i' : Fin 8, i ≠ i' → ∀ a b, (ch.handleCh i).IsStep a b →
    ¬ (ch.handleCh i').IsStep a b := by
  intro i i' hii a b h h'
  fin_cases i <;> fin_cases i' 
  · exact hii rfl
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S1 1) h h'
  · exact LetterChord.IsStep.disj ch.W1 ch.W4 ch.ν_disj_0_2 h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S1 0) h h'
  · exact LetterChord.IsStep.disj ch.W1 ch.W3 ch.ν_disj_0_4 h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S2 1) h h'
  · exact LetterChord.IsStep.disj ch.W1 ch.W2 ch.ν_disj_0_6 h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S2 0) h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S1 1) h' h
  · exact hii rfl
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S1 1) h' h
  · exact su.RR ((ch.S1 0).src_node_of_ν ((ch.S1 0).mem_ν_of_nds h'.mem.1)) ((ch.S1
      1).src_node_of_ν ((ch.S1 1).mem_ν_of_nds h.mem.1))
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S1 1) h' h
  · exact LetterChord.IsStep.disj (ch.S1 1) (ch.S2 1) ch.ν_disj_1_5 h h'
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S1 1) h' h
  · exact su.RR ((ch.S2 0).src_node_of_ν ((ch.S2 0).mem_ν_of_nds h'.mem.1)) ((ch.S1
      1).src_node_of_ν ((ch.S1 1).mem_ν_of_nds h.mem.1))
  · exact LetterChord.IsStep.disj ch.W4 ch.W1 ch.ν_disj_2_0 h h'
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S1 1) h h'
  · exact hii rfl
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S1 0) h h'
  · exact LetterChord.IsStep.disj ch.W4 ch.W3 ch.ν_disj_2_4 h h'
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S2 1) h h'
  · exact LetterChord.IsStep.disj ch.W4 ch.W2 ch.ν_disj_2_6 h h'
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S2 0) h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S1 0) h' h
  · exact su.RR ((ch.S1 0).src_node_of_ν ((ch.S1 0).mem_ν_of_nds h.mem.1)) ((ch.S1 1).src_node_of_ν
      ((ch.S1 1).mem_ν_of_nds h'.mem.1))
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S1 0) h' h
  · exact hii rfl
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S1 0) h' h
  · exact su.RR ((ch.S1 0).src_node_of_ν ((ch.S1 0).mem_ν_of_nds h.mem.1)) ((ch.S2 1).src_node_of_ν
      ((ch.S2 1).mem_ν_of_nds h'.mem.1))
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S1 0) h' h
  · exact LetterChord.IsStep.disj (ch.S1 0) (ch.S2 0) ch.ν_disj_3_7 h h'
  · exact LetterChord.IsStep.disj ch.W3 ch.W1 ch.ν_disj_4_0 h h'
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S1 1) h h'
  · exact LetterChord.IsStep.disj ch.W3 ch.W4 ch.ν_disj_4_2 h h'
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S1 0) h h'
  · exact hii rfl
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S2 1) h h'
  · exact LetterChord.IsStep.disj ch.W3 ch.W2 ch.ν_disj_4_6 h h'
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S2 0) h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S2 1) h' h
  · exact LetterChord.IsStep.disj (ch.S2 1) (ch.S1 1) ch.ν_disj_5_1 h h'
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S2 1) h' h
  · exact su.RR ((ch.S1 0).src_node_of_ν ((ch.S1 0).mem_ν_of_nds h'.mem.1)) ((ch.S2
      1).src_node_of_ν ((ch.S2 1).mem_ν_of_nds h.mem.1))
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S2 1) h' h
  · exact hii rfl
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S2 1) h' h
  · exact su.RR ((ch.S2 0).src_node_of_ν ((ch.S2 0).mem_ν_of_nds h'.mem.1)) ((ch.S2
      1).src_node_of_ν ((ch.S2 1).mem_ν_of_nds h.mem.1))
  · exact LetterChord.IsStep.disj ch.W2 ch.W1 ch.ν_disj_6_0 h h'
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S1 1) h h'
  · exact LetterChord.IsStep.disj ch.W2 ch.W4 ch.ν_disj_6_2 h h'
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S1 0) h h'
  · exact LetterChord.IsStep.disj ch.W2 ch.W3 ch.ν_disj_6_4 h h'
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S2 1) h h'
  · exact hii rfl
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S2 0) h h'
  · exact step_WS ch.W1 (by decide) ch.W1_ends.1 ch.W1_ends.2 (ch.S2 0) h' h
  · exact su.RR ((ch.S2 0).src_node_of_ν ((ch.S2 0).mem_ν_of_nds h.mem.1)) ((ch.S1 1).src_node_of_ν
      ((ch.S1 1).mem_ν_of_nds h'.mem.1))
  · exact step_WS ch.W4 (by decide) ch.W4_ends.1 ch.W4_ends.2 (ch.S2 0) h' h
  · exact LetterChord.IsStep.disj (ch.S2 0) (ch.S1 0) ch.ν_disj_7_3 h h'
  · exact step_WS ch.W3 (by decide) ch.W3_ends.1 ch.W3_ends.2 (ch.S2 0) h' h
  · exact su.RR ((ch.S2 0).src_node_of_ν ((ch.S2 0).mem_ν_of_nds h.mem.1)) ((ch.S2 1).src_node_of_ν
      ((ch.S2 1).mem_ν_of_nds h'.mem.1))
  · exact step_WS ch.W2 (by decide) ch.W2_ends.1 ch.W2_ends.2 (ch.S2 0) h' h
  · exact hii rfl

/-! ## The cells of the cycle of pieces -/

namespace PieceRing

variable {ch} (X : ch.PieceRing)

/-- The cells of the annulus have at most three terminals, no repeated terminal, terminals among
their vertices, and vertices in `G`. -/
theorem ann_nd {c : Cell} (hc : c ∈ su.ext.rc.outerCells) :
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
      ∀ v ∈ c.verts, v < S.graph.n :=
  ⟨su.ext.rc.houterCells_ord c hc, (su.ext.rc.houterCells_props c hc).1,
    (su.ext.rc.houterCells_props c hc).2.1, fun _ hv => su.out_lt (su.annCell_out hc hv)⟩

/-- The cells of a rectangle have at most three terminals, no repeated terminal, terminals among
their vertices, and vertices in `G`. -/
theorem rect_nd {φ : Fin 2} {c : Cell} (hc : c ∈ liftRectCells su.ext.rc (su.prep.rect φ)) :
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
      ∀ v ∈ c.verts, v < S.graph.n := by
  have h := (rectMapLift_props su.ext.rc (su.prep.rect φ)).2.2.2.2.2.2.2.2.2.1 c hc
  refine ⟨h.2.1, h.1, h.2.2.1, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := (su.rectCell_in hc hv).1.isIn
  exact su.ext.rc.emb.hv_lt u hu

/-- A node of the child sphere is a node of one of the three sources. -/
theorem node_or {v : ℕ} (hv : X.toChordRing.toRing.fin.A.IsNode v) :
    su.msA.M'.IsNode v ∨ (su.msR 0).M'.IsNode v ∨ (su.msR 1).M'.IsNode v := by
  obtain ⟨i, hi⟩ := X.toChordRing.node_src hv
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inr hi), Or.inl hi, Or.inr (Or.inl hi), Or.inl hi,
    Or.inr (Or.inr hi), Or.inl hi, Or.inr (Or.inl hi)]

/-- The nodes of the child sphere are vertices of `G`. -/
theorem nodes_lt (v : ℕ) (hv : X.toChordRing.toRing.fin.A.IsNode v) : v < S.graph.n :=
  su.srcNode_lt (X.node_or hv)

/-- Each cell of the child sphere has at most three terminals. -/
theorem cell_ord : ∀ c ∈ X.toChordRing.cells, c.ports.length ≤ 3 := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(ann_nd hc).1, (rect_nd hc).1, (ann_nd hc).1, (rect_nd hc).1, (ann_nd hc).1, (rect_nd
      hc).1, (ann_nd hc).1, (rect_nd hc).1]

/-- The terminals of each cell of the child sphere are distinct vertices of the cell, and its
vertices are in `G`. -/
theorem cell_nd : ∀ c ∈ X.toChordRing.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    ∀ v ∈ c.verts, v < S.graph.n := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(ann_nd hc).2, (rect_nd hc).2, (ann_nd hc).2, (rect_nd hc).2, (ann_nd hc).2, (rect_nd
      hc).2, (ann_nd hc).2, (rect_nd hc).2]

/-- The edges of each cell of the child sphere join vertices of the cell. -/
theorem cell_edges : ∀ c ∈ X.toChordRing.cells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).1 c hc, (letterRect_cells su.ext.rc (su.prep.rect
      1) (su.msR 1)).1 c hc, (letterAnnulus_cells su.ext.rc su.msA).1 c hc, (letterRect_cells
          su.ext.rc (su.prep.rect 0) (su.msR 0)).1 c hc, (letterAnnulus_cells su.ext.rc su.msA).1 c
              hc, (letterRect_cells su.ext.rc (su.prep.rect 1) (su.msR 1)).1 c hc,
                  (letterAnnulus_cells su.ext.rc su.msA).1 c hc, (letterRect_cells su.ext.rc
                      (su.prep.rect 0) (su.msR 0)).1 c hc]

/-- In each source, a node in a cell is a terminal of the cell. -/
theorem src_np : ∀ i, ∀ c ∈ X.toChordRing.cs i, ∀ v ∈ c.verts,
    (X.toChordRing.Ms i).IsNode v → v ∈ c.ports := by
  intro i
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).2.2.1, (letterRect_cells su.ext.rc (su.prep.rect
      1) (su.msR 1)).2.2.1, (letterAnnulus_cells su.ext.rc su.msA).2.2.1, (letterRect_cells
          su.ext.rc (su.prep.rect 0) (su.msR 0)).2.2.1, (letterAnnulus_cells su.ext.rc
              su.msA).2.2.1, (letterRect_cells su.ext.rc (su.prep.rect 1) (su.msR 1)).2.2.1,
                  (letterAnnulus_cells su.ext.rc su.msA).2.2.1, (letterRect_cells su.ext.rc
                      (su.prep.rect 0) (su.msR 0)).2.2.1]

/-- In each source, distinct cells share only nodes. -/
theorem src_sh : ∀ i (j j' : Fin (X.toChordRing.cs i).length), j ≠ j' →
    ∀ v ∈ (X.toChordRing.cs i)[j].verts, v ∈ (X.toChordRing.cs i)[j'].verts →
      (X.toChordRing.Ms i).IsNode v := by
  intro i
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).2.2.2.1, (letterRect_cells su.ext.rc (su.prep.rect
      1) (su.msR 1)).2.2.2.1, (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1, (letterRect_cells
          su.ext.rc (su.prep.rect 0) (su.msR 0)).2.2.2.1, (letterAnnulus_cells su.ext.rc
              su.msA).2.2.2.1, (letterRect_cells su.ext.rc (su.prep.rect 1) (su.msR 1)).2.2.2.1,
                  (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1, (letterRect_cells su.ext.rc
                      (su.prep.rect 0) (su.msR 0)).2.2.2.1]

/-- A node of a source in a kept cell is a node of the child sphere: it is a terminal of the cell.
-/
theorem kept_node {i : Fin 8} {j : Fin (X.toChordRing.cs i).length}
    (hj : (X.toChordRing.ch i).KeptCell (X.toChordRing.refs i) j) {v : ℕ}
    (hv : v ∈ (X.toChordRing.cs i)[j].verts) (hn : (X.toChordRing.Ms i).IsNode v) :
    X.toChordRing.toRing.fin.A.IsNode v :=
  X.toChordRing.port_node (X.toChordRing.kept_mem_cells hj)
    (X.src_np i _ (List.getElem_mem _) v hv hn)

/-- **Distinct cells of the child sphere have distinct faces.** -/
theorem cell_faces (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ¬ X.toChordRing.toRing.fin.A.SameFace (X.toChordRing.cellRefs t).faceA
        (X.toChordRing.cellRefs t').faceA ∧
    ¬ X.toChordRing.toRing.fin.A.SameFace (X.toChordRing.cellRefs t).faceA
        (X.toChordRing.cellRefs t').faceB ∧
    ¬ X.toChordRing.toRing.fin.A.SameFace (X.toChordRing.cellRefs t).faceB
        (X.toChordRing.cellRefs t').faceA ∧
    ¬ X.toChordRing.toRing.fin.A.SameFace (X.toChordRing.cellRefs t).faceB
        (X.toChordRing.cellRefs t').faceB := by
  refine X.toChordRing.cells_faces (fun i => ?_) t t' htt
  fin_cases i
  exacts [su.msA.faces_disjoint, (su.msR 1).faces_disjoint, su.msA.faces_disjoint, (su.msR
      0).faces_disjoint, su.msA.faces_disjoint, (su.msR 1).faces_disjoint, su.msA.faces_disjoint,
          (su.msR 0).faces_disjoint]

/-- **Edges of distinct cells of the child sphere are distinct.** Two cells kept by two cuts of
one source are different cells (`LetterChord.kept_ne`). The cells of the annulus are outside
`C_g` and those of the rectangles inside, and the two rectangles are disjoint. -/
theorem cell_edisj (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ e, e ∈ X.toChordRing.cells[t].edges → e ∉ X.toChordRing.cells[t'].edges := by
  refine X.toChordRing.cells_edisj (fun i => ?_) (fun i i' hii j j' hj hj' e he => ?_) t t' htt
  · fin_cases i
    exacts [fun _ _ h => su.ann_edisj h, fun _ _ h => su.rect_edisj 1 h, fun _ _ h => su.ann_edisj
        h, fun _ _ h => su.rect_edisj 0 h, fun _ _ h => su.ann_edisj h, fun _ _ h => su.rect_edisj
            1 h, fun _ _ h => su.ann_edisj h, fun _ _ h => su.rect_edisj 0 h]
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W1 ch.W4 ch.ν_disj_0_2 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W1 ch.W3 ch.ν_disj_0_4 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W1 ch.W2 ch.ν_disj_0_6 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact absurd rfl hii
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rect_edisj 1 (LetterChord.kept_ne (ch.S1 1) (ch.S2 1) ch.ν_disj_1_5 (su.msR 1).refs hj
      hj') e he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W4 ch.W1 ch.ν_disj_2_0 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact absurd rfl hii
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W4 ch.W3 ch.ν_disj_2_4 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W4 ch.W2 ch.ν_disj_2_6 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact absurd rfl hii
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rect_edisj 0 (LetterChord.kept_ne (ch.S1 0) (ch.S2 0) ch.ν_disj_3_7 (su.msR 0).refs hj
      hj') e he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W3 ch.W1 ch.ν_disj_4_0 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W3 ch.W4 ch.ν_disj_4_2 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact absurd rfl hii
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W3 ch.W2 ch.ν_disj_4_6 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rect_edisj 1 (LetterChord.kept_ne (ch.S2 1) (ch.S1 1) ch.ν_disj_5_1 (su.msR 1).refs hj
      hj') e he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact absurd rfl hii
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W2 ch.W1 ch.ν_disj_6_0 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W2 ch.W4 ch.ν_disj_6_2 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact su.ann_edisj (LetterChord.kept_ne ch.W2 ch.W3 ch.ν_disj_6_4 su.msA.refs hj hj') e he
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact absurd rfl hii
  · exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rect_edisj 0 (LetterChord.kept_ne (ch.S2 0) (ch.S1 0) ch.ν_disj_7_3 (su.msR 0).refs hj
      hj') e he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact su.rectRect_edges (by decide) (List.getElem_mem _) (List.getElem_mem _) he
  · exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
  · exact absurd rfl hii

/-- **Distinct cells of the child sphere share only nodes.** Two cells kept by two cuts of one
source are different cells, so they share only nodes of the source. A cell of the annulus and a
cell of a rectangle share only vertices of `Ω_g`, which are nodes of both sources. Cells of the
two rectangles share no vertex. -/
theorem cell_sh (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ v ∈ X.toChordRing.cells[t].verts, v ∈ X.toChordRing.cells[t'].verts →
      X.toChordRing.toRing.fin.A.IsNode v := by
  refine X.toChordRing.cells_sh X.src_np X.src_sh
    (fun i i' hii j j' hj hj' v hv hv' => X.kept_node hj hv ?_) t t' htt
  have hA := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1
  have hR' := fun φ => (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.1
  fin_cases i <;> fin_cases i' 
  · exact absurd rfl hii
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W1 ch.W4 ch.ν_disj_0_2 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W1 ch.W3 ch.ν_disj_0_4 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W1 ch.W2 ch.ν_disj_0_6 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact absurd rfl hii
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (hR' 1) _ _ (LetterChord.kept_ne (ch.S1 1) (ch.S2 1) ch.ν_disj_1_5 (su.msR 1).refs hj
      hj') v hv hv'
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact hA _ _ (LetterChord.kept_ne ch.W4 ch.W1 ch.ν_disj_2_0 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact absurd rfl hii
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W4 ch.W3 ch.ν_disj_2_4 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W4 ch.W2 ch.ν_disj_2_6 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact absurd rfl hii
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (hR' 0) _ _ (LetterChord.kept_ne (ch.S1 0) (ch.S2 0) ch.ν_disj_3_7 (su.msR 0).refs hj
      hj') v hv hv'
  · exact hA _ _ (LetterChord.kept_ne ch.W3 ch.W1 ch.ν_disj_4_0 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W3 ch.W4 ch.ν_disj_4_2 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact absurd rfl hii
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W3 ch.W2 ch.ν_disj_4_6 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (hR' 1) _ _ (LetterChord.kept_ne (ch.S2 1) (ch.S1 1) ch.ν_disj_5_1 (su.msR 1).refs hj
      hj') v hv hv'
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact absurd rfl hii
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact hA _ _ (LetterChord.kept_ne ch.W2 ch.W1 ch.ν_disj_6_0 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W2 ch.W4 ch.ν_disj_6_2 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact hA _ _ (LetterChord.kept_ne ch.W2 ch.W3 ch.ν_disj_6_4 su.msA.refs hj hj') v hv hv'
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact absurd rfl hii
  · exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (hR' 0) _ _ (LetterChord.kept_ne (ch.S2 0) (ch.S1 0) ch.ν_disj_7_3 (su.msR 0).refs hj
      hj') v hv hv'
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact (su.rectRect_verts (by decide) (List.getElem_mem _) (List.getElem_mem _) hv
      hv').elim
  · exact su.rectNode_of_Ω (List.getElem_mem _) hv
      (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)
  · exact absurd rfl hii

/-- **A node of the child sphere in a cell is a terminal.** A node of the child sphere is a node of
a source, and a node of a source in a cell is a node of the source of the cell. -/
theorem cell_np : ∀ c ∈ X.toChordRing.cells, ∀ v ∈ c.verts,
    X.toChordRing.toRing.fin.A.IsNode v → v ∈ c.ports := by
  refine X.toChordRing.cells_np X.src_np (fun i j _ v hv hA => ?_)
  have h := X.node_or hA
  fin_cases i
  exacts [su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h,
      su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h,
          su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h,
              su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h]

theorem cr_hon : ∀ i, (X.toChordRing.ch i).OnCells (X.toChordRing.refs i) := fun i => by
  fin_cases i
  exacts [ch.W1_cells, ch.S1_cells 1, ch.W4_cells, ch.S1_cells 0, ch.W3_cells, ch.S2_cells 1,
    ch.W2_cells, ch.S2_cells 0]

theorem cr_hsrc : ∀ i (j j' : Fin (X.toChordRing.cs i).length), j ≠ j' →
    ∀ a ∈ (X.toChordRing.cs i)[j].ports, ∀ b ∈ (X.toChordRing.cs i)[j].ports, a ≠ b →
    ∀ a' ∈ (X.toChordRing.cs i)[j'].ports, ∀ b' ∈ (X.toChordRing.cs i)[j'].ports, a' ≠ b' →
      ¬ (X.toChordRing.Ms i).SameEdge ((X.toChordRing.refs i j).chord a b)
        ((X.toChordRing.refs i j').chord a' b') := fun i => by
  fin_cases i
  exacts [su.msA.chords_disjoint, (su.msR 1).chords_disjoint, su.msA.chords_disjoint, (su.msR
      0).chords_disjoint, su.msA.chords_disjoint, (su.msR 1).chords_disjoint,
          su.msA.chords_disjoint, (su.msR 0).chords_disjoint]

theorem cr_hoff : ∀ i (j : Fin (X.toChordRing.cs i).length),
    ∀ a ∈ (X.toChordRing.cs i)[j].ports, ∀ b ∈ (X.toChordRing.cs i)[j].ports, a ≠ b →
      ¬ (X.toChordRing.Ms i).SameFace (X.toChordRing.f i) ((X.toChordRing.refs i j).chord a b) ∧
      ¬ (X.toChordRing.Ms i).SameFace (X.toChordRing.f i)
        ((X.toChordRing.Ms i).t2 ((X.toChordRing.refs i j).chord a b)) := fun i => by
  fin_cases i
  exacts [su.ann_chord_off, su.rect_chord_off 1, su.ann_chord_off, su.rect_chord_off 0,
      su.ann_chord_off, su.rect_chord_off 1, su.ann_chord_off, su.rect_chord_off 0]

/-- **Chords of distinct cells of the child sphere are on distinct edges.** -/
theorem cell_chords (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ a ∈ X.toChordRing.cells[t].ports, ∀ b ∈ X.toChordRing.cells[t].ports, a ≠ b →
    ∀ a' ∈ X.toChordRing.cells[t'].ports, ∀ b' ∈ X.toChordRing.cells[t'].ports, a' ≠ b' →
      ¬ X.toChordRing.toRing.fin.A.SameEdge ((X.toChordRing.cellRefs t).chord a b)
        ((X.toChordRing.cellRefs t').chord a' b') :=
  X.toChordRing.cells_chords X.cr_hon X.cr_hsrc X.cr_hoff ch.handleCh_steps t t' htt

end PieceRing

end Chords

end LetterHandleSetup

end

end MinorDecomp
