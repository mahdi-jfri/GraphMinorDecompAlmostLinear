module

public import MinorDecomp.Nest.Lemma107LetterRingCells
public import MinorDecomp.Nest.Lemma107LetterCrossRing
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Wram.FastArithHook

/-!
# The cells of the child sphere of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the graph in the child
sphere of a crosscap band through the cells of the refined annulus and the refined rectangle that
the four cuts keep. Here we check the cell conditions of a traced sphere for them
(`PieceRing.cell_*`), with `LetterChordRing.cells_*`.

The two sources meet only on `Ω_g`: the annulus lies in the graph outside `C_g`, the rectangle in
the graph inside, and these two graphs share only `Ω_g` and no edge. On `Ω_g` every vertex of a
cell of either source is a node of it: `Ω_g` labels the hole of the annulus, and a vertex of the
rectangle on `Ω_g` is on a boundary, which labels its cap. Two pieces of one source keep disjoint
sets of cells, since their kept sides are disjoint. Two chords of different pieces never join the
same two consecutive nodes: for one source their cuts are disjoint, and for two sources the nodes
would be the two ends of both chords, which differ.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- Every node of the chord is a label of the cut. -/
theorem mem_ν_of_nds {v : ℕ} (hv : v ∈ ch.nds) : v ∈ ch.ν := by
  rw [ch.nds_eq] at hv
  rw [ch.ν_eq]
  rcases List.mem_append.mp hv with h | h
  · exact List.mem_append_left _ h
  · rw [List.mem_singleton.mp h]
    refine List.mem_append_right _ ?_
    have hpos : 0 < Ω.length := by have := ch.hi₂; wr_omega
    have hs := ch.steps_spec.1
    have h0 : 0 < ((Ω.rotate ch.i₂).take ch.steps).length := by simp; wr_omega
    have hget : ((Ω.rotate ch.i₂).take ch.steps)[0] = Ω[ch.i₂]'ch.hi₂ := by
      rw [List.getElem_take, List.getElem_rotate]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt ch.hi₂]
    rw [← hget]
    exact List.getElem_mem _

/-- **Two consecutive nodes of the chord on `f` are its two ends.** The inner nodes of the chord
are off `f`, so both nodes are ends, and the chord has one step. -/
theorem IsStep.ends {a b : ℕ} (h : ch.IsStep a b) (ha : a ∈ Ω) (hb : b ∈ Ω) :
    (a = Ω[ch.i₁]'ch.hi₁ ∧ b = Ω[ch.i₂]'ch.hi₂) ∨ (a = Ω[ch.i₂]'ch.hi₂ ∧ b = Ω[ch.i₁]'ch.hi₁) := by
  have hlen := ch.hlen
  -- A node of the chord on `f` is its first or its last node.
  have hend : ∀ m (hm : m < ch.nds.length), ch.nds[m] ∈ Ω → m = 0 ∨ m = ch.Φ.length := by
    intro m hm hmΩ
    by_contra hne
    push Not at hne
    exact ch.hinner m (by wr_omega) (by wr_omega) hmΩ
  have h0 : ch.nds[0]'(by wr_omega) = Ω[ch.i₁]'ch.hi₁ := ch.hfirst
  have h1 : ch.nds[ch.Φ.length]'(by wr_omega) = Ω[ch.i₂]'ch.hi₂ := ch.hlast
  obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rcases hend k (by wr_omega) ha with hk0 | hk0 <;> rcases hend (k + 1) hk hb with hk1 | hk1
    all_goals try wr_omega
    subst hk0
    left
    exact ⟨h0, by simp only [Nat.zero_add] at hk1 ⊢; simp only [hk1] at h1 ⊢; exact h1⟩
  · rcases hend (k + 1) hk ha with hk1 | hk1 <;> rcases hend k (by wr_omega) hb with hk0 | hk0
    all_goals try wr_omega
    subst hk0
    right
    exact ⟨by simp only [Nat.zero_add] at hk1 ⊢; simp only [hk1] at h1 ⊢; exact h1, h0⟩

/-- A terminal of a step is a node of the chord. -/
theorem IsStep.mem {a b : ℕ} (h : ch.IsStep a b) : a ∈ ch.nds ∧ b ∈ ch.nds := by
  obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

/-- Two chords of one face with disjoint cuts share no step. -/
theorem IsStep.disj (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {a b : ℕ}
    (h : ch.IsStep a b) (h' : ch'.IsStep a b) : False :=
  hν a (ch'.mem_ν_of_nds h'.mem.1) (ch.mem_ν_of_nds h.mem.1)

/-- Two chords of one face with disjoint cuts keep different cells. -/
theorem kept_ne (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {cs : List Cell}
    (refs : ∀ t : Fin cs.length, CellRefinement M cs[t]) {t t' : Fin cs.length}
    (ht : ch.KeptCell refs t) (ht' : ch'.KeptCell refs t') : t ≠ t' := by
  rintro rfl
  exact ch.kept_disj ch' hν ht.1 ht'.1

/-- If two pairs `{s, e}` and `{s', e'}` are both the pair `{a, b}`, then `s` and `e` lie in
`{s', e'}`. -/
theorem letterPair_mem {a b s e s' e' : ℕ} (h : (a = s ∧ b = e) ∨ (a = e ∧ b = s))
    (h' : (a = s' ∧ b = e') ∨ (a = e' ∧ b = s')) :
    (s = s' ∨ s = e') ∧ (e = s' ∨ e = e') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2, true_or, or_true, and_self]

end LetterChord

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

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

/-- A vertex of a cell of the rectangle is pushed from inside `C_g`. -/
theorem rectCell_in {c : Cell} (hc : c ∈ liftRectCells su.ext.rc su.prep.rect) {v : ℕ}
    (hv : v ∈ c.verts) : su.IsIn v ∧ ∃ u ∈ su.prep.rect.V_rect, su.ext.rc.emb.vEmb u = v := by
  obtain ⟨u, hu, rfl⟩ :=
    ((rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.1 c hc).2.2.2.1 v hv
  exact ⟨⟨u, (su.ext.st.hV_sub (su.prep.rect.hV_sub_st hu)).1, rfl⟩, u, hu, rfl⟩

/-- An edge of a cell of the annulus and an edge of a cell of the rectangle differ: one is
outside `C_g`, the other inside. -/
theorem annRect_edges {c c' : Cell} (hc : c ∈ su.ext.rc.outerCells)
    (hc' : c' ∈ liftRectCells su.ext.rc su.prep.rect) {e : ℕ} (he : e ∈ c.edges) :
    e ∉ c'.edges := by
  intro he'
  have hO := (su.ext.rc.houterCells_edges c hc e he).2.1
  obtain ⟨-, ⟨i, hi, rfl⟩, -⟩ :=
    (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.2.2.1 c' hc' _ he'
  have hI : su.ext.rc.emb.eEmb i ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges :=
    (su.ext.rc.emb.he_img _).mpr
      ⟨i, (su.ext.st.hE_sub (su.prep.rect.hE_sub_st hi)).1, rfl⟩
  exact Set.disjoint_left.mp su.partition.2 hI hO

/-- A vertex of `Ω_g` is a node of the refined annulus: it labels the hole. -/
theorem annNode_of_Ω {v : ℕ} (hv : v ∈ su.ext.rc.Ω_g) : su.msA.M'.IsNode v := by
  have hm : some v ∈ su.ext.rc.M_out.faceLabs su.ext.rc.hole_out := by
    rw [su.ext.rc.hM_out_hole_labs]; exact List.mem_map_of_mem hv
  obtain ⟨z, -, hz⟩ := letterFlag_of_mem_faceLabs hm
  exact ((letterAnnulus_props su.ext.rc su.msA).2.2.2.1 v).mpr ⟨z, hz⟩

/-- A vertex of a cell of the rectangle on `Ω_g` is a node of the refined rectangle. It is a
society vertex of the inner society, so it is on a boundary, which labels the cap. -/
theorem rectNode_of_Ω {c : Cell} (hc : c ∈ liftRectCells su.ext.rc su.prep.rect) {v : ℕ}
    (hv : v ∈ c.verts) (hΩ : v ∈ su.ext.rc.Ω_g) : su.msR.M'.IsNode v := by
  obtain ⟨-, u, hu, rfl⟩ := su.rectCell_in hc hv
  have hu_lt : u < su.ext.rc.S_g.graph.n := (su.ext.st.hV_sub (su.prep.rect.hV_sub_st hu)).1
  -- `u` is a society vertex of the inner society.
  have hsite : u ∈ su.ext.rc.S_g.sites := by
    have hΩ' : su.ext.rc.emb.vEmb u ∈ su.ext.rc.S_g.sites.map su.ext.rc.emb.vEmb := by
      rw [su.ext.rc.emb.hsites]; exact hΩ
    obtain ⟨w, hw, hwu⟩ := List.mem_map.mp hΩ'
    have hw_lt : w < su.ext.rc.S_g.graph.n := su.ext.rc.hS_g.2.2 w hw
    rw [su.ext.rc.emb.hv_inj hw_lt hu_lt hwu] at hw
    exact hw
  have hbank := su.prep.rect.hV_sites u hu hsite
  have hlab : some u ∈ su.prep.rect.M_rect.faceLabs su.prep.rect.f_rect := by
    rw [su.prep.rect.hf_labs]
    refine List.mem_map_of_mem ?_
    simp only [List.mem_append, List.mem_singleton] at hbank ⊢
    tauto
  obtain ⟨z, -, hz⟩ := letterFlag_of_mem_faceLabs hlab
  exact ((letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.1 _).mpr ⟨u, ⟨z, hz⟩, rfl⟩

/-- A node of either source is a vertex of `G`. -/
theorem srcNode_lt {v : ℕ} (h : su.msA.M'.IsNode v ∨ su.msR.M'.IsNode v) : v < S.graph.n := by
  rcases h with h | h
  · exact su.out_lt (su.MA_out h)
  · obtain ⟨u, hu, rfl⟩ := (su.MR_in h).1
    exact su.ext.rc.emb.hv_lt u hu

/-- The boundaries are disjoint. -/
theorem XY_disj {v : ℕ} (hX : v ∈ su.Xb) (hY : v ∈ su.Yb) : False := by
  have h := su.Ωc_nodup
  rw [su.Ωc_eq] at h
  simp only [List.nodup_append, List.mem_append] at h
  exact h.1.2.2 v (Or.inl hX) v hY rfl

/-! ## Cells of one source -/

/-- Distinct cells of the annulus share no edge. -/
theorem ann_edisj {j j' : Fin su.ext.rc.outerCells.length} (h : j ≠ j') :
    ∀ e, e ∈ su.ext.rc.outerCells[j].edges → e ∉ su.ext.rc.outerCells[j'].edges := by
  intro e he he'
  obtain ⟨i, -, hu⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.1 e
    ⟨_, List.getElem_mem j.2, he⟩
  exact h ((hu j he).trans (hu j' he').symm)

/-- Distinct cells of the rectangle share no edge. -/
theorem rect_edisj {j j' : Fin (liftRectCells su.ext.rc su.prep.rect).length} (h : j ≠ j') :
    ∀ e, e ∈ (liftRectCells su.ext.rc su.prep.rect)[j].edges →
      e ∉ (liftRectCells su.ext.rc su.prep.rect)[j'].edges := by
  intro e he he'
  obtain ⟨i, -, hu⟩ := (letterRect_cells su.ext.rc su.prep.rect su.msR).2.1 e
    ⟨_, List.getElem_mem j.2, he⟩
  exact h ((hu j he).trans (hu j' he').symm)

/-- A vertex of a cell of the annulus that is a node of either source is a node of the
annulus: a node of the rectangle is inside `C_g`, so on `Ω_g`. -/
theorem annCell_node {c : Cell} (hc : c ∈ su.ext.rc.outerCells) {v : ℕ} (hv : v ∈ c.verts)
    (h : su.msA.M'.IsNode v ∨ su.msR.M'.IsNode v) : su.msA.M'.IsNode v := by
  rcases h with h | h
  · exact h
  · exact su.annNode_of_Ω (su.inOut (su.MR_in h).1.inner (su.annCell_out hc hv))

/-- A vertex of a cell of the rectangle that is a node of either source is a node of the
rectangle: a node of the annulus is outside `C_g`, so on `Ω_g`. -/
theorem rectCell_node {c : Cell} (hc : c ∈ liftRectCells su.ext.rc su.prep.rect) {v : ℕ}
    (hv : v ∈ c.verts) (h : su.msA.M'.IsNode v ∨ su.msR.M'.IsNode v) : su.msR.M'.IsNode v := by
  rcases h with h | h
  · exact su.rectNode_of_Ω hc hv (su.inOut (su.rectCell_in hc hv).1.inner (su.MA_out h))
  · exact h

/-- A vertex of a cell of the annulus and of a cell of the rectangle is on `Ω_g`. -/
theorem annRect_Ω {c c' : Cell} (hc : c ∈ su.ext.rc.outerCells)
    (hc' : c' ∈ liftRectCells su.ext.rc su.prep.rect) {v : ℕ} (hv : v ∈ c.verts)
    (hv' : v ∈ c'.verts) : v ∈ su.ext.rc.Ω_g :=
  su.inOut (su.rectCell_in hc' hv').1.inner (su.annCell_out hc hv)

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

/-- The chords of the rectangle miss the cap on both sides. -/
theorem rect_chord_off (j : Fin (liftRectCells su.ext.rc su.prep.rect).length) :
    ∀ a ∈ (liftRectCells su.ext.rc su.prep.rect)[j].ports,
      ∀ b ∈ (liftRectCells su.ext.rc su.prep.rect)[j].ports, a ≠ b →
      ¬ su.msR.M'.toNodeMap.SameFace su.fr ((su.msR.refs j).chord a b) ∧
      ¬ su.msR.M'.toNodeMap.SameFace su.fr (su.msR.M'.t2 ((su.msR.refs j).chord a b)) :=
  fun _ ha _ hb hab => letterRect_chord_off su.ext.rc su.prep.rect su.msR j ha hb hab

namespace Chords

variable {su} (ch : su.Chords)

/-! ## Steps of chords of different pieces -/

/-- A step of a chord of the annulus that is also a step of a chord of the rectangle joins the
two ends of both: its terminals are nodes of both sources, so on `Ω_g`, where the chords have only
their ends. -/
theorem step_WS (W : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc)
    (Sc : LetterChord su.msR.M'.toNodeMap su.fr su.Λ) {a b : ℕ} (h : W.IsStep a b)
    (h' : Sc.IsStep a b) :
    (su.Ωc[W.i₁]'W.hi₁ = su.Λ[Sc.i₁]'Sc.hi₁ ∨ su.Ωc[W.i₁]'W.hi₁ = su.Λ[Sc.i₂]'Sc.hi₂) ∧
      (su.Ωc[W.i₂]'W.hi₂ = su.Λ[Sc.i₁]'Sc.hi₁ ∨ su.Ωc[W.i₂]'W.hi₂ = su.Λ[Sc.i₂]'Sc.hi₂) := by
  have hA : ∀ v ∈ W.nds, su.msA.M'.IsNode v := fun v hv => W.src_node_of_ν (W.mem_ν_of_nds hv)
  have hR' : ∀ v ∈ Sc.nds, su.msR.M'.IsNode v := fun v hv =>
    Sc.src_node_of_ν (Sc.mem_ν_of_nds hv)
  have ha1 := hA a h.mem.1
  have hb1 := hA b h.mem.2
  have ha2 := hR' a h'.mem.1
  have hb2 := hR' b h'.mem.2
  exact LetterChord.letterPair_mem
    (LetterChord.IsStep.ends W h (su.AR_Ωc ha1 ha2) (su.AR_Ωc hb1 hb2))
    (LetterChord.IsStep.ends Sc h' (su.AR_Λ ha1 ha2) (su.AR_Λ hb1 hb2))

/-- **No two chords of different pieces share a step.** -/
theorem crossCh_steps : ∀ i i' : Fin 4, i ≠ i' → ∀ a b, (ch.crossCh i).IsStep a b →
    ¬ (ch.crossCh i').IsStep a b := by
  have hp := su.ends_pos
  have ho := su.ends_order
  -- The ends of the four chords.
  have eW1₁ : su.Ωc[ch.W1.i₁]'ch.W1.hi₁ = su.wY su.aS := by
    simp only [ch.W1_i₁]; exact List.getElem_idxOf _
  have eW1₂ : su.Ωc[ch.W1.i₂]'ch.W1.hi₂ = su.wX su.bS := by
    simp only [ch.W1_i₂]; exact List.getElem_idxOf _
  have eW2₁ : su.Ωc[ch.W2.i₁]'ch.W2.hi₁ = su.wX su.aS := by
    simp only [ch.W2_i₁]; exact List.getElem_idxOf _
  have eW2₂ : su.Ωc[ch.W2.i₂]'ch.W2.hi₂ = su.wY su.bS := by
    simp only [ch.W2_i₂]; exact List.getElem_idxOf _
  have eS1₁ : su.Λ[ch.S1.i₁]'ch.S1.hi₁ = su.cX su.aS := by
    simp only [ch.S1_i₁]; exact List.getElem_idxOf _
  have eS1₂ : su.Λ[ch.S1.i₂]'ch.S1.hi₂ = su.cY su.aS := by
    simp only [ch.S1_i₂]; exact List.getElem_idxOf _
  have eS2₁ : su.Λ[ch.S2.i₁]'ch.S2.hi₁ = su.cY su.bS := by
    simp only [ch.S2_i₁]; exact List.getElem_idxOf _
  have eS2₂ : su.Λ[ch.S2.i₂]'ch.S2.hi₂ = su.cX su.bS := by
    simp only [ch.S2_i₂]; exact List.getElem_idxOf _
  -- The boundary nodes at the ends.
  have mX : ∀ v ∈ [su.wX su.aS, su.wX su.bS, su.cX su.aS, su.cX su.bS], v ∈ su.Xb := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl)
    · rw [← su.Xb_get_pwA]; exact List.getElem_mem _
    · rw [← su.Xb_get_pwB]; exact List.getElem_mem _
    · rw [← su.Xb_get_pcA]; exact List.getElem_mem _
    · rw [← su.Xb_get_pcB]; exact List.getElem_mem _
  have mY : ∀ v ∈ [su.wY su.aS, su.wY su.bS, su.cY su.aS, su.cY su.bS], v ∈ su.Yb := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl)
    · rw [← su.Yb_get_qwA]; exact List.getElem_mem _
    · rw [← su.Yb_get_qwB]; exact List.getElem_mem _
    · rw [← su.Yb_get_qcA]; exact List.getElem_mem _
    · rw [← su.Yb_get_qcB]; exact List.getElem_mem _
  have hXY : ∀ x ∈ [su.wX su.aS, su.wX su.bS, su.cX su.aS, su.cX su.bS],
      ∀ y ∈ [su.wY su.aS, su.wY su.bS, su.cY su.aS, su.cY su.bS], x ≠ y := by
    intro x hx y hy hxy
    exact su.XY_disj (mX x hx) (hxy ▸ mY y hy)
  have nWB : su.wX su.bS ≠ su.cX su.aS := fun h => by
    have : su.pwB = su.pcA := by simp only [pwB, pcA, h]
    wr_omega
  have nWA : su.wX su.aS ≠ su.cX su.bS := fun h => by
    have : su.pwA = su.pcB := by simp only [pwA, pcB, h]
    wr_omega
  have nYA : su.wY su.aS ≠ su.cY su.bS := fun h => by
    have : su.qwA = su.qcB := by simp only [qwA, qcB, h]
    wr_omega
  have nYB : su.wY su.bS ≠ su.cY su.aS := fun h => by
    have : su.qwB = su.qcA := by simp only [qwB, qcA, h]
    wr_omega
  have hWS : ∀ a b, ch.W1.IsStep a b → ch.S1.IsStep a b → False := fun a b h h' => by
    have := (step_WS ch.W1 ch.S1 h h').2
    rw [eW1₂, eS1₁, eS1₂] at this
    rcases this with h1 | h1
    · exact nWB h1
    · exact hXY _ (by simp) _ (by simp) h1
  have hWS2 : ∀ a b, ch.W1.IsStep a b → ch.S2.IsStep a b → False := fun a b h h' => by
    have := (step_WS ch.W1 ch.S2 h h').1
    rw [eW1₁, eS2₁, eS2₂] at this
    rcases this with h1 | h1
    · exact nYA h1
    · exact hXY _ (by simp) _ (by simp) h1.symm
  have hW2S : ∀ a b, ch.W2.IsStep a b → ch.S1.IsStep a b → False := fun a b h h' => by
    have := (step_WS ch.W2 ch.S1 h h').2
    rw [eW2₂, eS1₁, eS1₂] at this
    rcases this with h1 | h1
    · exact hXY _ (by simp) _ (by simp) h1.symm
    · exact nYB h1
  have hW2S2 : ∀ a b, ch.W2.IsStep a b → ch.S2.IsStep a b → False := fun a b h h' => by
    have := (step_WS ch.W2 ch.S2 h h').1
    rw [eW2₁, eS2₁, eS2₂] at this
    rcases this with h1 | h1
    · exact hXY _ (by simp) _ (by simp) h1
    · exact nWA h1
  have hWW : ∀ a b, ch.W1.IsStep a b → ch.W2.IsStep a b → False := fun a b h h' =>
    LetterChord.IsStep.disj ch.W1 ch.W2 ch.W_ν_disj h h'
  have hSS : ∀ a b, ch.S1.IsStep a b → ch.S2.IsStep a b → False := fun a b h h' =>
    LetterChord.IsStep.disj ch.S1 ch.S2 ch.S_ν_disj h h'
  intro i i' hii a b h h'
  fin_cases i <;> fin_cases i' <;> first
    | exact hii rfl
    | exact hWS a b h h' | exact hWS a b h' h | exact hWS2 a b h h' | exact hWS2 a b h' h
    | exact hW2S a b h h' | exact hW2S a b h' h | exact hW2S2 a b h h' | exact hW2S2 a b h' h
    | exact hWW a b h h' | exact hWW a b h' h | exact hSS a b h h' | exact hSS a b h' h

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

/-- The cells of the rectangle have at most three terminals, no repeated terminal, terminals among
their vertices, and vertices in `G`. -/
theorem rect_nd {c : Cell} (hc : c ∈ liftRectCells su.ext.rc su.prep.rect) :
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
      ∀ v ∈ c.verts, v < S.graph.n := by
  have h := (rectMapLift_props su.ext.rc su.prep.rect).2.2.2.2.2.2.2.2.2.1 c hc
  refine ⟨h.2.1, h.1, h.2.2.1, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := (su.rectCell_in hc hv).1
  exact su.ext.rc.emb.hv_lt u hu

/-- A node of the child sphere is a node of the annulus or of the rectangle. -/
theorem node_or {v : ℕ} (hv : X.toChordRing.toRing.fin.A.IsNode v) :
    su.msA.M'.IsNode v ∨ su.msR.M'.IsNode v := by
  obtain ⟨i, hi⟩ := X.toChordRing.node_src hv
  fin_cases i
  exacts [Or.inl hi, Or.inr hi, Or.inl hi, Or.inr hi]

/-- The nodes of the child sphere are vertices of `G`. -/
theorem nodes_lt (v : ℕ) (hv : X.toChordRing.toRing.fin.A.IsNode v) : v < S.graph.n :=
  su.srcNode_lt (X.node_or hv)

/-- Each cell of the child sphere has at most three terminals. -/
theorem cell_ord : ∀ c ∈ X.toChordRing.cells, c.ports.length ≤ 3 := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(ann_nd hc).1, (rect_nd hc).1, (ann_nd hc).1, (rect_nd hc).1]

/-- The terminals of each cell of the child sphere are distinct vertices of the cell, and its
vertices are in `G`. -/
theorem cell_nd : ∀ c ∈ X.toChordRing.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    ∀ v ∈ c.verts, v < S.graph.n := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(ann_nd hc).2, (rect_nd hc).2, (ann_nd hc).2, (rect_nd hc).2]

/-- The edges of each cell of the child sphere join vertices of the cell. -/
theorem cell_edges : ∀ c ∈ X.toChordRing.cells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts := by
  refine X.toChordRing.cells_forall fun i c hc => ?_
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).1 c hc,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).1 c hc,
    (letterAnnulus_cells su.ext.rc su.msA).1 c hc,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).1 c hc]

/-- In each source, a node in a cell is a terminal of the cell. -/
theorem src_np : ∀ i, ∀ c ∈ X.toChordRing.cs i, ∀ v ∈ c.verts,
    (X.toChordRing.Ms i).IsNode v → v ∈ c.ports := by
  intro i
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).2.2.1,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.1,
    (letterAnnulus_cells su.ext.rc su.msA).2.2.1,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.1]

/-- In each source, distinct cells share only nodes. -/
theorem src_sh : ∀ i (j j' : Fin (X.toChordRing.cs i).length), j ≠ j' →
    ∀ v ∈ (X.toChordRing.cs i)[j].verts, v ∈ (X.toChordRing.cs i)[j'].verts →
      (X.toChordRing.Ms i).IsNode v := by
  intro i
  fin_cases i
  exacts [(letterAnnulus_cells su.ext.rc su.msA).2.2.2.1,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.1,
    (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1,
    (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.1]

/-- A node of a source in a kept cell is a node of the child sphere: it is a terminal of the cell.
-/
theorem kept_node {i : Fin 4} {j : Fin (X.toChordRing.cs i).length}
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
  exacts [su.msA.faces_disjoint, su.msR.faces_disjoint, su.msA.faces_disjoint,
    su.msR.faces_disjoint]

/-- **Edges of distinct cells of the child sphere are distinct.** Two cells kept by the two cuts
of one source are different cells (`LetterChord.kept_ne`), and the cells of the annulus and of
the rectangle are outside and inside `C_g`. -/
theorem cell_edisj (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ e, e ∈ X.toChordRing.cells[t].edges → e ∉ X.toChordRing.cells[t'].edges := by
  refine X.toChordRing.cells_edisj (fun i => ?_) (fun i i' hii j j' hj hj' e he => ?_) t t' htt
  · fin_cases i
    exacts [fun _ _ h => su.ann_edisj h, fun _ _ h => su.rect_edisj h,
      fun _ _ h => su.ann_edisj h, fun _ _ h => su.rect_edisj h]
  have hW : ∀ (j j' : Fin su.ext.rc.outerCells.length), ch.W1.KeptCell su.msA.refs j →
      ch.W2.KeptCell su.msA.refs j' → ∀ e, e ∈ su.ext.rc.outerCells[j].edges →
        e ∉ su.ext.rc.outerCells[j'].edges := fun j j' hj hj' =>
    su.ann_edisj (LetterChord.kept_ne ch.W1 ch.W2 ch.W_ν_disj su.msA.refs hj hj')
  have hS : ∀ (j j' : Fin (liftRectCells su.ext.rc su.prep.rect).length),
      ch.S1.KeptCell su.msR.refs j → ch.S2.KeptCell su.msR.refs j' →
      ∀ e, e ∈ (liftRectCells su.ext.rc su.prep.rect)[j].edges →
        e ∉ (liftRectCells su.ext.rc su.prep.rect)[j'].edges := fun j j' hj hj' =>
    su.rect_edisj (LetterChord.kept_ne ch.S1 ch.S2 ch.S_ν_disj su.msR.refs hj hj')
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd rfl hii
    | exact su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he
    | exact fun he' => su.annRect_edges (List.getElem_mem _) (List.getElem_mem _) he' he
    | exact hW _ _ hj hj' e he
    | exact fun he' => hW _ _ hj' hj e he' he
    | exact hS _ _ hj hj' e he
    | exact fun he' => hS _ _ hj' hj e he' he

/-- **Distinct cells of the child sphere share only nodes.** Two cells kept by the two cuts of one
source are different cells, so they share only nodes of the source. A cell of the annulus and a
cell of the rectangle share only vertices of `Ω_g`, which are nodes of both sources. -/
theorem cell_sh (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ v ∈ X.toChordRing.cells[t].verts, v ∈ X.toChordRing.cells[t'].verts →
      X.toChordRing.toRing.fin.A.IsNode v := by
  refine X.toChordRing.cells_sh X.src_np X.src_sh
    (fun i i' hii j j' hj hj' v hv hv' => X.kept_node hj hv ?_) t t' htt
  have hA := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.1
  have hR' := (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.1
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd rfl hii
    | exact hA _ _ (LetterChord.kept_ne ch.W1 ch.W2 ch.W_ν_disj su.msA.refs hj hj') v hv hv'
    | exact hA _ _ (LetterChord.kept_ne ch.W1 ch.W2 ch.W_ν_disj su.msA.refs hj' hj).symm v hv hv'
    | exact hR' _ _ (LetterChord.kept_ne ch.S1 ch.S2 ch.S_ν_disj su.msR.refs hj hj') v hv hv'
    | exact hR' _ _ (LetterChord.kept_ne ch.S1 ch.S2 ch.S_ν_disj su.msR.refs hj' hj).symm v hv
        hv'
    | exact su.annNode_of_Ω (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv hv')
    | exact su.rectNode_of_Ω (List.getElem_mem _) hv
        (su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _) hv' hv)

/-- **A node of the child sphere in a cell is a terminal.** A node of the child sphere is a node of
a source, and a node of either source in a cell is a node of the source of the cell. -/
theorem cell_np : ∀ c ∈ X.toChordRing.cells, ∀ v ∈ c.verts,
    X.toChordRing.toRing.fin.A.IsNode v → v ∈ c.ports := by
  refine X.toChordRing.cells_np X.src_np (fun i j _ v hv hA => ?_)
  have h := X.node_or hA
  fin_cases i
  exacts [su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h,
    su.annCell_node (List.getElem_mem _) hv h, su.rectCell_node (List.getElem_mem _) hv h]

/-- **Chords of distinct cells of the child sphere are on distinct edges.** -/
theorem cell_chords (t t' : Fin X.toChordRing.cells.length) (htt : t ≠ t') :
    ∀ a ∈ X.toChordRing.cells[t].ports, ∀ b ∈ X.toChordRing.cells[t].ports, a ≠ b →
    ∀ a' ∈ X.toChordRing.cells[t'].ports, ∀ b' ∈ X.toChordRing.cells[t'].ports, a' ≠ b' →
      ¬ X.toChordRing.toRing.fin.A.SameEdge ((X.toChordRing.cellRefs t).chord a b)
        ((X.toChordRing.cellRefs t').chord a' b') := by
  refine X.toChordRing.cells_chords (fun i => ?_) (fun i => ?_) (fun i => ?_) ch.crossCh_steps
    t t' htt
  · fin_cases i
    exacts [ch.W1_cells, ch.S1_cells, ch.W2_cells, ch.S2_cells]
  · fin_cases i
    exacts [su.msA.chords_disjoint, su.msR.chords_disjoint, su.msA.chords_disjoint,
      su.msR.chords_disjoint]
  · fin_cases i
    exacts [su.ann_chord_off, su.rect_chord_off, su.ann_chord_off, su.rect_chord_off]

end PieceRing

end Chords

end LetterCrossSetup

end

end MinorDecomp
