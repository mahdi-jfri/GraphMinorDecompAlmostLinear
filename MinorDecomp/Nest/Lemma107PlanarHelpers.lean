module

public import MinorDecomp.Nest.Lemma107Layers
public import MinorDecomp.Nest.Lemma107PlanarCore
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Helpers for the Refined Planar Band Surface (`AA^R`, Lemma 10.7)

Defines `RefinedPlanarBand` and its lifted cell-partition, face-disjointness, chord-disjointness,
and abstract piece-chord-matching helpers used by `Lemma107PlanarBand` and `Lemma107Planar`.
-/

namespace MinorDecomp

public section

/-- Refined planar band surface (`AA^R`, Lemma 10.7): bundles the orientable sphere map `M_ref`
(`χ = 2`) obtained by refining `rc.M_out` and `rectMapLift rc rect` before pasting with
`planarBandSkeleton_full`, together with its lifted non-vortex cell refinements `surfRefs` and the
`traceTwoPieceCycle` operation producing simple chord cycles and separating 2-colorings. -/
structure RefinedPlanarBand {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ) where
  M_ref : NodeMap
  outer_ref : Fin M_ref.F
  f_open₁ : Fin M_ref.F
  f_open₂ : Fin M_ref.F
  surfCells : List Cell
  surfRefs : ∀ i : Fin surfCells.length, CellRefinement M_ref surfCells[i]
  hvalid : M_ref.IsValid
  hchi : M_ref.eulerChar = 2
  hori : M_ref.IsOrientable
  houter : M_ref.AppearsAround outer_ref S.sites
  hsop1 : M_ref.IsSimpleFace f_open₁
  hsop2 : M_ref.IsSimpleFace f_open₂
  hne_o1 : ¬ M_ref.SameFace outer_ref f_open₁
  hne_o2 : ¬ M_ref.SameFace outer_ref f_open₂
  hne_12 : ¬ M_ref.SameFace f_open₁ f_open₂
  hdisj12 : ∀ z₁ z₂, M_ref.SameFace f_open₁ z₁ → M_ref.SameFace f_open₂ z₂ → ¬ M_ref.SameVertex z₁ z₂
  hlop1 : M_ref.faceLabs f_open₁ =
    ([rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ inG1.reverse).map some
  hlop2 : M_ref.faceLabs f_open₂ =
    ([rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ inG2.reverse).map some
  hnodes : ∀ v, M_ref.IsNode v ↔ rc.M_out.IsNode v ∨ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v
  hcells_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3
  hcells_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts)
  hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts
  hcells_cov : ∀ e, (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
    ∃ i : Fin surfCells.length, e ∈ surfCells[i].edges ∧
      ∀ i' : Fin surfCells.length, e ∈ surfCells[i'].edges → i' = i
  hcells_verts : ∀ v, (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) →
    M_ref.IsNode v ∨ ∃ c ∈ surfCells, v ∈ c.verts
  hcells_verts_sub : ∀ c ∈ surfCells, ∀ v ∈ c.verts,
    v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect
  hcells_node_port : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M_ref.IsNode v → v ∈ c.ports
  hcells_shared : ∀ i j : Fin surfCells.length, i ≠ j →
    ∀ v ∈ surfCells[i].verts, v ∈ surfCells[j].verts → M_ref.IsNode v
  hrefs_faces_disj : ∀ i j : Fin surfCells.length, i ≠ j →
    ¬ M_ref.SameFace (surfRefs i).faceA (surfRefs j).faceA ∧
    ¬ M_ref.SameFace (surfRefs i).faceA (surfRefs j).faceB ∧
    ¬ M_ref.SameFace (surfRefs i).faceB (surfRefs j).faceA ∧
    ¬ M_ref.SameFace (surfRefs i).faceB (surfRefs j).faceB
  hrefs_ne_spec : ∀ i : Fin surfCells.length,
    ¬ M_ref.SameFace (surfRefs i).faceA outer_ref ∧ ¬ M_ref.SameFace (surfRefs i).faceB outer_ref ∧
    ¬ M_ref.SameFace (surfRefs i).faceA f_open₁ ∧ ¬ M_ref.SameFace (surfRefs i).faceB f_open₁ ∧
    ¬ M_ref.SameFace (surfRefs i).faceA f_open₂ ∧ ¬ M_ref.SameFace (surfRefs i).faceB f_open₂
  hchords_disj : ∀ i j : Fin surfCells.length, i ≠ j →
    ∀ a ∈ surfCells[i].ports, ∀ b ∈ surfCells[i].ports, a ≠ b →
    ∀ a' ∈ surfCells[j].ports, ∀ b' ∈ surfCells[j].ports, a' ≠ b' →
      ¬ M_ref.SameEdge ((surfRefs i).chord a b) ((surfRefs j).chord a' b')
  traceTwoPieceCycle :
    ∀ {P_out P_rect : Path} (pX : Fin rect.inX.length) (pY : Fin rect.inY.length),
      let uX := rc.emb.vEmb (rect.inX[pX.1]'pX.2)
      let uY := rc.emb.vEmb (rect.inY[pY.1]'pY.2)
      P_out.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges →
      2 ≤ P_out.verts.length →
      P_out.first = uX → P_out.last = uY →
      P_rect.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      2 ≤ P_rect.verts.length →
      (∀ e ∈ P_rect.edges, e ∈ rc.emb.eEmb '' rect.E_rect) →
      P_rect.first = uX → P_rect.last = uY →
      (∀ v, v ∈ P_out.verts → v ∈ P_rect.verts → v = uX ∨ v = uY) →
      ∃ (Γ : List (Fin M_ref.F)) (col : Fin M_ref.F → Bool),
        M_ref.IsCycle Γ ∧
        (∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c) ∧
        (∀ c ∈ Γ, (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab c = some v) ∧
          (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab (M_ref.t0 c) = some v)) ∧
        (∀ v, (∃ c ∈ Γ, M_ref.lab c = some v) ↔ (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.IsNode v) ∧
        col f_open₁ = true ∧ col f_open₂ = false ∧
        (∀ a b : Fin M_ref.F, M_ref.SameFaceSide Γ a b → col a = col b) ∧
        (∃ nds₁ : List ℕ, nds₁.Sublist P_out.verts ∧ (∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ M_ref.IsNode v) ∧
          nds₁.Sublist (Γ.map fun c => (M_ref.lab c).getD 0)) ∧
        (∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
          M_ref.IsNode (P_out.verts[p]'(by omega)) → M_ref.IsNode (P_out.verts[q]'hq) →
          (∀ t (_ht : p < t) (_htq : t < q), ¬ M_ref.IsNode (P_out.verts[t]'(by omega))) →
          ∀ (k : Fin surfCells.length), P_out.edges[p]'he ∈ surfCells[k].edges →
            M_ref.OnCycle Γ ((surfRefs k).chord (P_out.verts[p]'(by omega)) (P_out.verts[q]'hq))) ∧
        (∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
          M_ref.IsNode (P_rect.verts[p]'(by omega)) → M_ref.IsNode (P_rect.verts[q]'hq) →
          (∀ t (_ht : p < t) (_htq : t < q), ¬ M_ref.IsNode (P_rect.verts[t]'(by omega))) →
          ∀ (k : Fin surfCells.length), P_rect.edges[p]'he ∈ surfCells[k].edges →
            M_ref.OnCycle Γ ((surfRefs k).chord (P_rect.verts[p]'(by omega)) (P_rect.verts[q]'hq)))

end

public section

/-- Cell-partition properties of `rc.outerCells ++ liftRectCells rc rect` over an opaque `M_ref`. -/
theorem planarBand_cells_aux {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (M_ref : NodeMap)
    (hnodes : ∀ v, M_ref.IsNode v ↔ rc.M_out.IsNode v ∨ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v)
    (h1_V_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts,
      (∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v) → rc.M_out.IsNode v)
    (h2_V_node : ∀ v ∈ rc.emb.vEmb '' rect.V_rect,
      rc.M_out.IsNode v → ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v) :
    let surfCells := rc.outerCells ++ liftRectCells rc rect
    (∀ c ∈ surfCells, c.ports.length ≤ 3) ∧
    (∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts)) ∧
    (∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < S.graph.m, (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) ∧
        (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts) ∧
    (∀ e, (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      ∃ i : Fin surfCells.length, e ∈ surfCells[i].edges ∧
        ∀ i' : Fin surfCells.length, e ∈ surfCells[i'].edges → i' = i) ∧
    (∀ v, (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) →
      M_ref.IsNode v ∨ ∃ c ∈ surfCells, v ∈ c.verts) ∧
    (∀ c ∈ surfCells, ∀ v ∈ c.verts,
      v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) ∧
    (∀ c ∈ surfCells, ∀ v ∈ c.verts, M_ref.IsNode v → v ∈ c.ports) ∧
    (∀ i j : Fin surfCells.length, i ≠ j →
      ∀ v ∈ surfCells[i].verts, v ∈ surfCells[j].verts → M_ref.IsNode v) := by
  intro surfCells
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, hIO_edisj, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  obtain ⟨_, _, _, _, hMr_node, _, _, _, _, hcsr_props, _, hcsr_edges, hcsr_cov, hcsr_verts, hcsr_np, hcsr_sh⟩ :=
    rectMapLift_props rc rect
  have hE_disj : Disjoint (T.outerSubgraph arcChoice rc.Γ_g).edges (rc.emb.eEmb '' rect.E_rect) := by
    rw [Set.disjoint_left]; rintro e heO ⟨e0, he0, rfl⟩
    exact Set.disjoint_left.mp hIO_edisj ((rc.emb.he_img _).mpr ⟨e0, (st.hE_sub (rect.hE_sub_st he0)).1, rfl⟩) heO
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc; rcases List.mem_append.mp hc with h | h
    · exact rc.houterCells_ord c h
    · exact (hcsr_props c h).2.1
  · intro c hc; rcases List.mem_append.mp hc with h | h
    · exact ⟨(rc.houterCells_props c h).1, (rc.houterCells_props c h).2.1⟩
    · exact ⟨(hcsr_props c h).1, (hcsr_props c h).2.2.1⟩
  · intro c hc e he; rcases List.mem_append.mp hc with h | h
    · obtain ⟨hlt, hO, hv1, hv2⟩ := rc.houterCells_edges c h e he; exact ⟨hlt, Or.inl hO, hv1, hv2⟩
    · obtain ⟨hlt, hR', hv1, hv2⟩ := hcsr_edges c h e he; exact ⟨hlt, Or.inr hR', hv1, hv2⟩
  · intro e he; rcases he with heO | heR
    · obtain ⟨i, hi, huniq⟩ := rc.houterCells_cov e heO
      refine ⟨⟨i.1, by simp only [surfCells, List.length_append]; omega⟩,
        by simpa [surfCells, List.getElem_append_left i.2, Fin.getElem_fin] using hi, fun i' hi' => ?_⟩
      by_cases h1' : i'.1 < rc.outerCells.length
      · rw [Fin.getElem_fin, List.getElem_append_left h1'] at hi'
        have heq : i'.1 = i.1 := congrArg Fin.val (huniq ⟨i'.1, h1'⟩ (by simpa [Fin.getElem_fin] using hi'))
        exact Fin.ext heq
      · rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp h1')] at hi'
        exact (Set.disjoint_left.mp hE_disj heO (hcsr_edges _ (List.getElem_mem _) e hi').2.1).elim
    · obtain ⟨i, hi, huniq⟩ := hcsr_cov e heR
      refine ⟨⟨rc.outerCells.length + i.1, by simp only [surfCells, List.length_append]; omega⟩,
        by simpa [surfCells, List.getElem_append_right (Nat.le_add_right _ _), Fin.getElem_fin] using hi, fun i' hi' => ?_⟩
      by_cases h1' : i'.1 < rc.outerCells.length
      · rw [Fin.getElem_fin, List.getElem_append_left h1'] at hi'
        exact (Set.disjoint_left.mp hE_disj (rc.houterCells_edges _ (List.getElem_mem h1') e hi').2.1 heR).elim
      · rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp h1')] at hi'
        have hsub_lt : i'.1 - rc.outerCells.length < (liftRectCells rc rect).length := by
          have := i'.2; simp only [surfCells, List.length_append] at this; omega
        have heq : i'.1 - rc.outerCells.length = i.1 :=
          congrArg Fin.val (huniq ⟨i'.1 - rc.outerCells.length, hsub_lt⟩ (by simpa [Fin.getElem_fin] using hi'))
        apply Fin.ext; dsimp only; omega
  · intro v hv; rcases hv with hvO | hvR
    · rcases rc.houterCells_verts v hvO with hn | ⟨c, hc, hvc⟩
      · exact Or.inl ((hnodes v).mpr (Or.inl hn))
      · exact Or.inr ⟨c, List.mem_append_left _ hc, hvc⟩
    · rcases hcsr_verts v hvR with hn | ⟨c, hc, hvc⟩
      · exact Or.inl ((hnodes v).mpr (Or.inr ((hMr_node v).mp hn)))
      · exact Or.inr ⟨c, List.mem_append_right _ hc, hvc⟩
  · intro c hc v hv; rcases List.mem_append.mp hc with h | h
    · exact Or.inl ((rc.houterCells_props c h).2.2.1 v hv)
    · exact Or.inr ((hcsr_props c h).2.2.2.1 v hv)
  · intro c hc v hv hn; rcases List.mem_append.mp hc with h | h
    · rcases (hnodes v).mp hn with h1n | h2n
      · exact rc.houterCells_node_port c h v hv h1n
      · exact rc.houterCells_node_port c h v hv (h1_V_node v ((rc.houterCells_props c h).2.2.1 v hv) h2n)
    · rcases (hnodes v).mp hn with h1n | h2n
      · exact hcsr_np c h v hv ((hMr_node v).mpr (h2_V_node v ((hcsr_props c h).2.2.2.1 v hv) h1n))
      · exact hcsr_np c h v hv ((hMr_node v).mpr h2n)
  · intro i j hij v hvi hvj
    have hcross : ∀ (c₁ : Cell), c₁ ∈ rc.outerCells → ∀ (c₂ : Cell), c₂ ∈ liftRectCells rc rect →
        v ∈ c₁.verts → v ∈ c₂.verts → M_ref.IsNode v := fun c₁ hc₁ c₂ hc₂ hva hvb => by
      obtain ⟨u, huV, rfl⟩ := (hcsr_props c₂ hc₂).2.2.2.1 v hvb
      have hvI : rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
        (rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st huV)).1, rfl⟩
      have hvΩ : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hvI, (rc.houterCells_props c₁ hc₁).2.2.1 _ hva⟩)
      have hm : some (rc.emb.vEmb u) ∈ rc.M_out.faceLabs rc.hole_out := by rw [rc.hM_out_hole_labs]; exact List.mem_map_of_mem hvΩ
      simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
      exact (hnodes _).mpr (Or.inl ⟨z, hz⟩)
    by_cases hi : i.1 < rc.outerCells.length <;> by_cases hj : j.1 < rc.outerCells.length
    · rw [Fin.getElem_fin, List.getElem_append_left hi] at hvi
      rw [Fin.getElem_fin, List.getElem_append_left hj] at hvj
      exact (hnodes v).mpr (Or.inl (rc.houterCells_shared ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h))) v hvi hvj))
    · rw [Fin.getElem_fin, List.getElem_append_left hi] at hvi
      rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hj)] at hvj
      exact hcross _ (List.getElem_mem hi) _ (List.getElem_mem _) hvi hvj
    · rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi)] at hvi
      rw [Fin.getElem_fin, List.getElem_append_left hj] at hvj
      exact hcross _ (List.getElem_mem hj) _ (List.getElem_mem _) hvj hvi
    · rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi)] at hvi
      rw [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hj)] at hvj
      have hi' : i.1 - rc.outerCells.length < (liftRectCells rc rect).length := by
        have := i.2; simp only [surfCells, List.length_append] at this; omega
      have hj' : j.1 - rc.outerCells.length < (liftRectCells rc rect).length := by
        have := j.2; simp only [surfCells, List.length_append] at this; omega
      exact (hnodes v).mpr (Or.inr ((hMr_node v).mp (hcsr_sh ⟨i.1 - rc.outerCells.length, hi'⟩
        ⟨j.1 - rc.outerCells.length, hj'⟩ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))) v hvi hvj)))

/-- Lifted cell refinements across `M_ref = paste (paste M₁ B) M₂`. -/
noncomputable def planarBand_surfRefs {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂) (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (i : Fin (cs₁ ++ cs₂).length) :
    CellRefinement ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂)
      (cs₁ ++ cs₂)[i] :=
  if h : i.1 < cs₁.length then
    let r1 := (refs₁ ⟨i.1, h⟩).pasteL h1_val hB_val hL₁ hSb₁ (h1_ne_x ⟨i.1, h⟩).1 (h1_ne_x ⟨i.1, h⟩).2 (h1_ch_off ⟨i.1, h⟩)
    have hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
    let rL := r1.pasteL hP1_val h2_val hL₂ hS₂
      (by rw [CellRefinement.pasteL_faceA]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
      (by rw [CellRefinement.pasteL_faceB]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
      (fun a ha b hb hab => by
        have hch_eq := CellRefinement.pasteL_chord h1_val hB_val hL₁ hSb₁ (refs₁ ⟨i.1, h⟩)
          (h1_ne_x ⟨i.1, h⟩).1 (h1_ne_x ⟨i.1, h⟩).2 (h1_ch_off ⟨i.1, h⟩) ha hb hab
        refine ⟨by rw [hch_eq]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm, ?_⟩
        rw [hch_eq, Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ _ _ (h1_ch_off ⟨i.1, h⟩ a ha b hb hab).2]
        exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
    cellRefCast (show (cs₁ ++ cs₂)[i] = cs₁[i.1]'h by simp [List.getElem_append_left h]) rL
  else
    have h' : i.1 - cs₁.length < cs₂.length := by have := i.2; simp only [List.length_append] at this; omega
    let rR := (refs₂ ⟨i.1 - cs₁.length, h'⟩).pasteR hP1_val h2_val hL₂ hS₂
      (h2_ne_x ⟨i.1 - cs₁.length, h'⟩).1 (h2_ne_x ⟨i.1 - cs₁.length, h'⟩).2 (h2_ch_off ⟨i.1 - cs₁.length, h'⟩)
    cellRefCast (show (cs₁ ++ cs₂)[i] = cs₂[i.1 - cs₁.length]'h' by simp [List.getElem_append_right (Nat.not_lt.mp h)]) rR

/-- Face disjointness and off-special-face properties of `planarBand_surfRefs`. -/
theorem planarBand_refs_faces_aux {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ outer₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hout1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ outer₁ h1_o_ne_x))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op2 hb1_op2))
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_fd : ∀ i j : Fin cs₁.length, i ≠ j →
      ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceB ∧
      ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceB)
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ne_o : ∀ i : Fin cs₁.length, ¬ M₁.SameFace (refs₁ i).faceA outer₁ ∧ ¬ M₁.SameFace (refs₁ i).faceB outer₁)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_fd : ∀ i j : Fin cs₂.length, i ≠ j →
      ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceB ∧
      ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceB)
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let outer_ref := inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    let surfRefs := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off
    (∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ¬ M_ref.SameFace (surfRefs i).faceA (surfRefs j).faceA ∧
      ¬ M_ref.SameFace (surfRefs i).faceA (surfRefs j).faceB ∧
      ¬ M_ref.SameFace (surfRefs i).faceB (surfRefs j).faceA ∧
      ¬ M_ref.SameFace (surfRefs i).faceB (surfRefs j).faceB) ∧
    (∀ i : Fin (cs₁ ++ cs₂).length,
      ¬ M_ref.SameFace (surfRefs i).faceA outer_ref ∧ ¬ M_ref.SameFace (surfRefs i).faceB outer_ref ∧
      ¬ M_ref.SameFace (surfRefs i).faceA f_open₁ ∧ ¬ M_ref.SameFace (surfRefs i).faceB f_open₁ ∧
      ¬ M_ref.SameFace (surfRefs i).faceA f_open₂ ∧ ¬ M_ref.SameFace (surfRefs i).faceB f_open₂) := by
  intro P₁ inL1 inR1 b₂' M_ref inL2 outer_ref f_open₁ f_open₂ surfRefs
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  obtain ⟨hP1_SFL, _, hP1_SFLR⟩ := pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁
  obtain ⟨hP2_SFL, hP2_SFR, hP2_SFLR⟩ := pasteFace_sameFace_characterization hP1_val.1 h2_val.1 hL₂ hS₂
  have hL_f : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk : k.1 < cs₁.length),
      (surfRefs k).faceA = inL2 (inL1 (refs₁ ⟨k.1, hk⟩).faceA (h1_ne_x ⟨k.1, hk⟩).1) (fun h => hP1_SFLR _ _ b₂ hb12 h.symm) ∧
      (surfRefs k).faceB = inL2 (inL1 (refs₁ ⟨k.1, hk⟩).faceB (h1_ne_x ⟨k.1, hk⟩).2) (fun h => hP1_SFLR _ _ b₂ hb12 h.symm) := fun k hk => by
    dsimp only [surfRefs, planarBand_surfRefs]; rw [dite_eq_left hk, cellRefCast_faceA, cellRefCast_faceB]
    exact ⟨by simp only [CellRefinement.pasteL_faceA]; rfl, by simp only [CellRefinement.pasteL_faceB]; rfl⟩
  have hR_f : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk : ¬ k.1 < cs₁.length),
      let k' : Fin cs₂.length := ⟨k.1 - cs₁.length, by have := k.2; simp only [List.length_append] at this; omega⟩
      (surfRefs k).faceA = inR2 (refs₂ k').faceA (h2_ne_x k').1 ∧
      (surfRefs k).faceB = inR2 (refs₂ k').faceB (h2_ne_x k').2 := fun k hk => by
    dsimp only [surfRefs, planarBand_surfRefs]; rw [dite_eq_right hk, cellRefCast_faceA, cellRefCast_faceB]
    exact ⟨CellRefinement.pasteR_faceA .., CellRefinement.pasteR_faceB ..⟩
  constructor
  · intro i j hij
    by_cases hi : i.1 < cs₁.length <;> by_cases hj : j.1 < cs₁.length
    · rw [(hL_f i hi).1, (hL_f i hi).2, (hL_f j hj).1, (hL_f j hj).2]
      have hfd := h1_fd ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      exact ⟨fun h => hfd.1 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h)),
        fun h => hfd.2.1 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h)),
        fun h => hfd.2.2.1 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h)),
        fun h => hfd.2.2.2 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h))⟩
    · rw [(hL_f i hi).1, (hL_f i hi).2, (hR_f j hj).1, (hR_f j hj).2]
      exact ⟨fun h => hP2_SFLR _ _ _ _ h, fun h => hP2_SFLR _ _ _ _ h,
        fun h => hP2_SFLR _ _ _ _ h, fun h => hP2_SFLR _ _ _ _ h⟩
    · rw [(hR_f i hi).1, (hR_f i hi).2, (hL_f j hj).1, (hL_f j hj).2]
      exact ⟨fun h => hP2_SFLR _ _ _ _ h.symm, fun h => hP2_SFLR _ _ _ _ h.symm,
        fun h => hP2_SFLR _ _ _ _ h.symm, fun h => hP2_SFLR _ _ _ _ h.symm⟩
    · rw [(hR_f i hi).1, (hR_f i hi).2, (hR_f j hj).1, (hR_f j hj).2]
      have hfd := h2_fd
        ⟨i.1 - cs₁.length, by have := i.2; simp only [List.length_append] at this; omega⟩
        ⟨j.1 - cs₁.length, by have := j.2; simp only [List.length_append] at this; omega⟩
        (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
      exact ⟨fun h => hfd.1 ((hP2_SFR _ _ _ _).mp h), fun h => hfd.2.1 ((hP2_SFR _ _ _ _).mp h),
        fun h => hfd.2.2.1 ((hP2_SFR _ _ _ _).mp h), fun h => hfd.2.2.2 ((hP2_SFR _ _ _ _).mp h)⟩
  · intro i
    by_cases hi : i.1 < cs₁.length
    · rw [(hL_f i hi).1, (hL_f i hi).2]
      have hno := h1_ne_o ⟨i.1, hi⟩
      exact ⟨fun h => hno.1 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h)),
        fun h => hno.2 ((hP1_SFL _ _ _ _).mp ((hP2_SFL _ _ _ _).mp h)),
        fun h => hP1_SFLR _ _ _ hb1_op1 ((hP2_SFL _ _ _ _).mp h),
        fun h => hP1_SFLR _ _ _ hb1_op1 ((hP2_SFL _ _ _ _).mp h),
        fun h => hP1_SFLR _ _ _ hb1_op2 ((hP2_SFL _ _ _ _).mp h),
        fun h => hP1_SFLR _ _ _ hb1_op2 ((hP2_SFL _ _ _ _).mp h)⟩
    · rw [(hR_f i hi).1, (hR_f i hi).2]
      exact ⟨fun h => hP2_SFLR _ _ _ _ h.symm, fun h => hP2_SFLR _ _ _ _ h.symm,
        fun h => hP2_SFLR _ _ _ _ h.symm, fun h => hP2_SFLR _ _ _ _ h.symm,
        fun h => hP2_SFLR _ _ _ _ h.symm, fun h => hP2_SFLR _ _ _ _ h.symm⟩

/-- Pairwise chord disjointness of `planarBand_surfRefs`. -/
theorem planarBand_refs_chords_aux {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂) (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_cd : ∀ i j : Fin cs₁.length, i ≠ j → ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ∀ a' ∈ cs₁[j].ports, ∀ b' ∈ cs₁[j].ports, a' ≠ b' → ¬ M₁.SameEdge ((refs₁ i).chord a b) ((refs₁ j).chord a' b'))
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_cd : ∀ i j : Fin cs₂.length, i ≠ j → ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ∀ a' ∈ cs₂[j].ports, ∀ b' ∈ cs₂[j].ports, a' ≠ b' → ¬ M₂.SameEdge ((refs₂ i).chord a b) ((refs₂ j).chord a' b'))
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let surfRefs := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off
    ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ∀ a ∈ (cs₁ ++ cs₂)[i].ports, ∀ b ∈ (cs₁ ++ cs₂)[i].ports, a ≠ b →
      ∀ a' ∈ (cs₁ ++ cs₂)[j].ports, ∀ b' ∈ (cs₁ ++ cs₂)[j].ports, a' ≠ b' →
        ¬ M_ref.SameEdge ((surfRefs i).chord a b) ((surfRefs j).chord a' b') := by
  intro P₁ b₂' M_ref surfRefs i j hij a ha b hb hab a' ha' b' hb' hab' hse
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  have hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
  have hch_L : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk : k.1 < cs₁.length) (u v : ℕ)
      (hu : u ∈ (cs₁ ++ cs₂)[k].ports) (hv : v ∈ (cs₁ ++ cs₂)[k].ports) (huv : u ≠ v),
      let k' : Fin cs₁.length := ⟨k.1, hk⟩
      have hu' : u ∈ cs₁[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hk] at hu
      have hv' : v ∈ cs₁[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hk] at hv
      (surfRefs k).chord u v = inL2 (inL1 ((refs₁ k').chord u v) (h1_ch_off k' u hu' v hv' huv).1)
        (fun h => hP1_SFLR _ _ b₂ hb12 h.symm) := fun k hk u v hu hv huv => by
    dsimp only [surfRefs, planarBand_surfRefs]; rw [dite_eq_left hk, cellRefCast_chord]
    let k' : Fin cs₁.length := ⟨k.1, hk⟩
    have hu' : u ∈ cs₁[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hk] at hu
    have hv' : v ∈ cs₁[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hk] at hv
    rw [CellRefinement.pasteL_chord (ha := hu') (hb := hv') (hab := huv)]
    have hch1 := CellRefinement.pasteL_chord h1_val hB_val hL₁ hSb₁ (refs₁ k')
      (h1_ne_x k').1 (h1_ne_x k').2 (h1_ch_off k') hu' hv' huv
    have hsub :
        (⟨((refs₁ k').pasteL h1_val hB_val hL₁ hSb₁ (h1_ne_x k').1 (h1_ne_x k').2 (h1_ch_off k')).chord u v,
          by rw [hch1]; exact fun h => hP1_SFLR _ _ b₂ hb12 h.symm⟩ : {z : Fin P₁.F // ¬ P₁.SameFace b₂' z}) =
        ⟨inL1 ((refs₁ k').chord u v) (h1_ch_off k' u hu' v hv' huv).1,
          fun h => hP1_SFLR _ _ b₂ hb12 h.symm⟩ := Subtype.ext hch1
    exact congrArg (fun p : {z : Fin P₁.F // ¬ P₁.SameFace b₂' z} => inL2 p.1 p.2) hsub
  have hch_R : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk : ¬ k.1 < cs₁.length) (u v : ℕ)
      (hu : u ∈ (cs₁ ++ cs₂)[k].ports) (hv : v ∈ (cs₁ ++ cs₂)[k].ports) (huv : u ≠ v),
      let k' : Fin cs₂.length := ⟨k.1 - cs₁.length, by have := k.2; simp only [List.length_append] at this; omega⟩
      have hu' : u ∈ cs₂[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hk)] at hu
      have hv' : v ∈ cs₂[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hk)] at hv
      (surfRefs k).chord u v = inR2 ((refs₂ k').chord u v) (h2_ch_off k' u hu' v hv' huv).1 := fun k hk u v hu hv huv => by
    dsimp only [surfRefs, planarBand_surfRefs]; rw [dite_eq_right hk, cellRefCast_chord]
    let k' : Fin cs₂.length := ⟨k.1 - cs₁.length, by have := k.2; simp only [List.length_append] at this; omega⟩
    have hu' : u ∈ cs₂[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hk)] at hu
    have hv' : v ∈ cs₂[k'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hk)] at hv
    exact CellRefinement.pasteR_chord hP1_val h2_val hL₂ hS₂ (refs₂ k')
      (h2_ne_x k').1 (h2_ne_x k').2 (h2_ch_off k') hu' hv' huv
  by_cases hi : i.1 < cs₁.length <;> by_cases hj : j.1 < cs₁.length
  · rw [hch_L i hi a b ha hb hab, hch_L j hj a' b' ha' hb' hab'] at hse
    let i' : Fin cs₁.length := ⟨i.1, hi⟩
    let j' : Fin cs₁.length := ⟨j.1, hj⟩
    have ha1 : a ∈ cs₁[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hi] at ha
    have hb1 : b ∈ cs₁[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hi] at hb
    have ha2 : a' ∈ cs₁[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hj] at ha'
    have hb2 : b' ∈ cs₁[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hj] at hb'
    have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 ((refs₁ i').chord a b) (h1_ch_off i' a ha1 b hb1 hab).1)) := by
      rw [Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ _ _ (h1_ch_off i' a ha1 b hb1 hab).2]
      exact fun h => hP1_SFLR _ _ b₂ hb12 h.symm
    have hse1 := (pasteFace_sameEdge_L hP1_val.1 h2_val.1 hL₂ hS₂ _ ht2_nb2 _).mp hse
    have hse0 := (pasteFace_sameEdge_L h1_val.1 hB_val.1 hL₁ hSb₁ _ (h1_ch_off i' a ha1 b hb1 hab).2 _).mp hse1
    exact h1_cd i' j' (fun h => hij (Fin.ext (Fin.mk.inj h))) a ha1 b hb1 hab a' ha2 b' hb2 hab' hse0
  · rw [hch_L i hi a b ha hb hab, hch_R j hj a' b' ha' hb' hab'] at hse
    let i' : Fin cs₁.length := ⟨i.1, hi⟩
    have ha1 : a ∈ cs₁[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hi] at ha
    have hb1 : b ∈ cs₁[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hi] at hb
    have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 ((refs₁ i').chord a b) (h1_ch_off i' a ha1 b hb1 hab).1)) := by
      rw [Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ _ _ (h1_ch_off i' a ha1 b hb1 hab).2]
      exact fun h => hP1_SFLR _ _ b₂ hb12 h.symm
    exact pasteFace_not_sameEdge_LR hP1_val.1 h2_val.1 hL₂ hS₂ _ ht2_nb2 _ hse
  · rw [hch_R i hi a b ha hb hab, hch_L j hj a' b' ha' hb' hab'] at hse
    let j' : Fin cs₁.length := ⟨j.1, hj⟩
    have ha2 : a' ∈ cs₁[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hj] at ha'
    have hb2 : b' ∈ cs₁[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_left hj] at hb'
    have ht2_nb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 ((refs₁ j').chord a' b') (h1_ch_off j' a' ha2 b' hb2 hab').1)) := by
      rw [Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ _ _ (h1_ch_off j' a' ha2 b' hb2 hab').2]
      exact fun h => hP1_SFLR _ _ b₂ hb12 h.symm
    exact pasteFace_not_sameEdge_LR hP1_val.1 h2_val.1 hL₂ hS₂ _ ht2_nb2 _ hse.symm
  · rw [hch_R i hi a b ha hb hab, hch_R j hj a' b' ha' hb' hab'] at hse
    let i' : Fin cs₂.length := ⟨i.1 - cs₁.length, by have := i.2; simp only [List.length_append] at this; omega⟩
    let j' : Fin cs₂.length := ⟨j.1 - cs₁.length, by have := j.2; simp only [List.length_append] at this; omega⟩
    have ha1 : a ∈ cs₂[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi)] at ha
    have hb1 : b ∈ cs₂[i'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hi)] at hb
    have ha2 : a' ∈ cs₂[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hj)] at ha'
    have hb2 : b' ∈ cs₂[j'].ports := by rwa [Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hj)] at hb'
    have hse2 := (pasteFace_sameEdge_R hP1_val.1 h2_val.1 hL₂ hS₂ _ (h2_ch_off i' a ha1 b hb1 hab).2 _).mp hse
    exact h2_cd i' j' (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))) a ha1 b hb1 hab a' ha2 b' hb2 hab' hse2


/-- `faceA` evaluation of `planarBand_surfRefs` on left (`M₁`) cells. -/
theorem planarBand_surfRefs_faceA_L {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (k : Fin (cs₁ ++ cs₂).length) (hk1 : k.1 < cs₁.length) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    (planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k).faceA =
      inL2 (inL1 (refs₁ ⟨k.1, hk1⟩).faceA (h1_ne_x ⟨k.1, hk1⟩).1)
        (fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm) := by
  dsimp only [planarBand_surfRefs]; rw [dite_eq_left hk1, cellRefCast_faceA]
  simp only [CellRefinement.pasteL_faceA]

/-- Chord evaluation of `planarBand_surfRefs` on left (`M₁`) cells. -/
theorem planarBand_surfRefs_chord_L {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (k : Fin (cs₁ ++ cs₂).length) (hk1 : k.1 < cs₁.length)
    {a b : ℕ} (ha : a ∈ (cs₁[k.1]'hk1).ports) (hb : b ∈ (cs₁[k.1]'hk1).ports) (hab : a ≠ b) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    (planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k).chord a b =
      inL2 (inL1 ((refs₁ ⟨k.1, hk1⟩).chord a b) (h1_ch_off ⟨k.1, hk1⟩ a ha b hb hab).1)
        (fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm) := by
  intro P₁ inL1 b₂' inL2
  let k' : Fin cs₁.length := ⟨k.1, hk1⟩
  dsimp only [planarBand_surfRefs]; rw [dite_eq_left hk1, cellRefCast_chord]
  rw [CellRefinement.pasteL_chord (ha := ha) (hb := hb) (hab := hab)]
  have hch1 := CellRefinement.pasteL_chord h1_val hB_val hL₁ hSb₁ (refs₁ k')
    (h1_ne_x k').1 (h1_ne_x k').2 (h1_ch_off k') ha hb hab
  have hsub1 : (⟨((refs₁ k').pasteL h1_val hB_val hL₁ hSb₁ (h1_ne_x k').1 (h1_ne_x k').2 (h1_ch_off k')).chord a b,
      by rw [hch1]; exact fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm⟩ :
      {z : Fin P₁.F // ¬ P₁.SameFace b₂' z}) =
    ⟨inL1 ((refs₁ k').chord a b) (h1_ch_off k' a ha b hb hab).1,
      fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm⟩ :=
    Subtype.ext hch1
  exact congrArg (fun z => inL2 z.1 z.2) hsub1

/-- Chord evaluation of `planarBand_surfRefs` on right (`M₂`) cells. -/
theorem planarBand_surfRefs_chord_R {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (k : Fin (cs₁ ++ cs₂).length) (hk2 : ¬ k.1 < cs₁.length)
    (hk2' : k.1 - cs₁.length < cs₂.length)
    {a b : ℕ} (ha : a ∈ (cs₂[k.1 - cs₁.length]'hk2').ports) (hb : b ∈ (cs₂[k.1 - cs₁.length]'hk2').ports) (hab : a ≠ b) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    (planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k).chord a b =
      Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
        ((refs₂ ⟨k.1 - cs₁.length, hk2'⟩).chord a b) (h2_ch_off ⟨k.1 - cs₁.length, hk2'⟩ a ha b hb hab).1 := by
  intro P₁ b₂'
  dsimp only [planarBand_surfRefs]; rw [dite_eq_right hk2, cellRefCast_chord]
  exact CellRefinement.pasteR_chord hP1_val h2_val hL₂ hS₂ (refs₂ ⟨k.1 - cs₁.length, hk2'⟩)
    (h2_ne_x _).1 (h2_ne_x _).2 (h2_ch_off _) ha hb hab

end

end MinorDecomp
