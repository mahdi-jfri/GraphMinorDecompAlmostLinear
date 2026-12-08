module

public import MinorDecomp.Nest.LetterCrossInputFt
import MinorDecomp.Wram.FastArithHook

/-!
# Graph coverage, enclosure, and middle-path avoidance for the host input of a crosscap band

Supports the proof of `LetterCrossInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file proves:
1. The graph fields of `LetterCrossHostInput`: `src_Z`, `src_Eout`, `Vout_src`, `cover_V`,
   `cover_E` (using `RetainedRectData.hisolated`), and `sites_not_Vout`.
2. `enclose_out`: every outstanding vertex and edge lies in the inner subgraph of the cycle
   `C (g + 2)`.
3. `mid_rails_not_Vout`: the middle paths `3n + 4, …, 4n + 3` miss `su.Vout`.
-/

namespace MinorDecomp

namespace CrossInput

section Graph

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## Inner subgraph comparison between `Γ_g` and `fullTrace g` -/

private theorem inner_posTrace_verts {v : ℕ}
    (hv : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts) :
    v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts := by
  rw [su.ext.rc.hΓ_eq] at hv
  rcases hv with (⟨c, hc, hlc⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
  · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
    have hF := T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR)
    left; left
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact ⟨d, hd, h ▸ hlc⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      exact ⟨_, List.getElem_mem _,
        (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
    · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
      rw [T.valid.1.t0_t2] at h1
      exact ⟨_, List.getElem_mem _,
        (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
          ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
  · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
  · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩

private theorem inner_posTrace_edges {e : ℕ}
    (he : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    e ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).edges := by
  rw [su.ext.rc.hΓ_eq] at he
  obtain ⟨idx, hd, hei⟩ := he
  exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hei⟩

/-- Every opening terminal lies in the inner subgraph of `Γ_g`. -/
private theorem openPort_mem_inner {v : ℕ} (hv : v ∈ su.openPorts) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  have hΩ_in : ∀ u ∈ su.ext.rc.Ω_g, u ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
    intro u hu
    have htr : u ∈ T.trackNodes su.ext.rc.Γ_g := (su.ext.rc.hΩ_track u).mp hu
    exact ((part_g su).2.2.1 ▸ htr).1
  have hΩc : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
  rw [su.Ωc_eq] at hΩc
  simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hv
  rcases hv with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
  · exact hΩ_in _ (hΩc _ (by simp [LetterCrossSetup.Xb]))
  · exact hΩ_in _ (hΩc _ (by simp [h]))
  · exact hΩ_in _ (hΩc _ (by simp [LetterCrossSetup.Yb]))
  · exact (su.side_in (Or.inr h)).inner
  · exact hΩ_in _ (hΩc _ (by simp [LetterCrossSetup.Xb]))
  · exact hΩ_in _ (hΩc _ (by simp [h]))
  · exact hΩ_in _ (hΩc _ (by simp [LetterCrossSetup.Yb]))
  · exact (su.side_in (Or.inl h)).inner

/-- Every outstanding vertex lies in the inner subgraph of `Γ_g`. -/
private theorem Vout_mem_inner {v : ℕ} (hv : v ∈ su.Vout) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  rcases hv.2.2 with ⟨hnotA, -⟩ | hport
  · have hnotO : v ∉ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := fun hO =>
      hnotA ((Ma_hasVert_iff su v).mpr hO)
    have hu : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
      rw [(part_g su).2.2.2.1]; exact hv.1
    exact hu.resolve_right hnotO
  · exact openPort_mem_inner su hport

public section

/-! ## Graph fields of `LetterCrossHostInput` -/

/-- Vertices of either source miss the deletion set `su.Zs`. -/
theorem src_Z : ∀ v, (Ma su).HasVert v ∨ (Mr su).HasVert v → v ∉ su.Zs := by
  intro v hsrc hvZ
  rcases hsrc with hA | hR'
  · exact su.prep.hZ1_miss_Og v hvZ ((Ma_hasVert_iff su v).mp hA)
  · obtain ⟨u, huV, rfl⟩ := (Mr_hasVert_iff su v).mp hR'
    obtain ⟨w, hwZ, hweq⟩ := Finset.mem_image.mp hvZ
    have hu_sub := su.ext.st.hV_sub (su.prep.rect.hV_sub_st huV)
    have hw_lt := (su.ext.hZg_props w hwZ).1
    have hwu : w = u := su.ext.rc.emb.hv_inj hw_lt hu_sub.1 hweq
    exact hu_sub.2 (hwu ▸ hwZ)

/-- Edges of cells of either source miss `su.Eout`. -/
theorem src_Eout : ∀ c ∈ (Ma su).cells ++ (Mr su).cells, ∀ e ∈ c.edges, e ∉ su.Eout := by
  intro c hc e he hE
  rcases List.mem_append.mp hc with hA | hR'
  · exact hE.choose_spec.2.2.1 c hA he
  · exact hE.choose_spec.2.2.2 c hR' he

/-- Any vertex of a source that belongs to `su.Vout` is an opening terminal. -/
theorem Vout_src (sph : BandSphere S.graph n) (hports : sph.ports = su.openPorts) :
    ∀ v ∈ su.Vout, (Ma su).HasVert v ∨ (Mr su).HasVert v → v ∈ sph.ports := by
  intro v hv hsrc
  rw [hports]
  rcases hv.2.2 with ⟨hnotA, hnotR⟩ | hport
  · rcases hsrc with hA | hR'
    · exact absurd hA hnotA
    · exact absurd hR' hnotR
  · exact hport

/-- Every surviving vertex of `S - Z` outside `su.Vout` lies in one of the two sources. -/
theorem cover_V :
    ∀ v, v < S.graph.n → v ∉ su.Zs → v ∉ su.Vout → (Ma su).HasVert v ∨ (Mr su).HasVert v := by
  intro v hvlt hvZ hnotV
  by_contra h
  exact hnotV ⟨hvlt, hvZ, Or.inl ⟨fun hA => h (Or.inl hA), fun hR' => h (Or.inr hR')⟩⟩

/-- Every surviving edge of `S - Z` outside `su.Eout` lies in a cell of one of the two sources. -/
theorem cover_E :
    ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ su.Zs → (S.graph.edge ⟨e, h⟩).2 ∉ su.Zs →
      e ∉ su.Eout → (∃ c ∈ (Ma su).cells, e ∈ c.edges) ∨ ∃ c ∈ (Mr su).cells, e ∈ c.edges := by
  intro e h hz1 hz2 hnotE
  -- Partition `e` between `outerSubgraph` and `innerSubgraph` of `Γ_g`.
  have heU : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges ∪
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
    rw [(part_g su).2.2.2.2.2.1]; exact h
  rcases heU with heI | heO
  · -- `e` lies in `innerSubgraph(Γ_g)`, hence is pushed from an edge `j₀` of `S_g`.
    obtain ⟨j₀, hj₀, rfl⟩ := (su.ext.rc.emb.he_img e).mp heI
    have hends := su.ext.rc.emb.he_ends j₀ hj₀
    wr_set u₀ := (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩).1
    wr_set w₀ := (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩).2
    have hu₀_lt : u₀ < su.ext.rc.S_g.graph.n := (su.ext.rc.hS_g.1 _ (List.getElem_mem hj₀)).1
    have hw₀_lt : w₀ < su.ext.rc.S_g.graph.n := (su.ext.rc.hS_g.1 _ (List.getElem_mem hj₀)).2
    have h1eq : (S.graph.edge ⟨su.ext.rc.emb.eEmb j₀, h⟩).1 = su.ext.rc.emb.vEmb u₀ := by
      simp only [hends]
    have h2eq : (S.graph.edge ⟨su.ext.rc.emb.eEmb j₀, h⟩).2 = su.ext.rc.emb.vEmb w₀ := by
      simp only [hends]
    have hu₀_notZ : u₀ ∉ su.ext.Z_g := fun huZ =>
      hz1 (h1eq ▸ Finset.mem_image.mpr ⟨u₀, huZ, rfl⟩)
    have hw₀_notZ : w₀ ∉ su.ext.Z_g := fun hwZ =>
      hz2 (h2eq ▸ Finset.mem_image.mpr ⟨w₀, hwZ, rfl⟩)
    -- Helper: if an endpoint `emb.vEmb x₀` is not in `su.Vout`, then `x₀` lies in `V_rect` off
    -- the corners and long sides, so `hisolated` places `j₀` in `E_rect`.
    have hfrom_end : ∀ {x₀ y₀ : ℕ}, x₀ < su.ext.rc.S_g.graph.n → x₀ ∉ su.ext.Z_g →
        y₀ ∉ su.ext.Z_g → Joins (su.ext.rc.S_g.graph.edge ⟨j₀, hj₀⟩) x₀ y₀ →
        su.ext.rc.emb.vEmb x₀ ∉ su.Vout →
        ∃ c ∈ (Mr su).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges := by
      intro x₀ y₀ hx₀_lt hx₀_Z hy₀_Z hjoin hx_notV
      have hx_lt : su.ext.rc.emb.vEmb x₀ < S.graph.n := su.ext.rc.emb.hv_lt x₀ hx₀_lt
      have hx_notZ : su.ext.rc.emb.vEmb x₀ ∉ su.Zs := fun hZ => by
        obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hZ
        exact hx₀_Z ((su.ext.rc.emb.hv_inj (su.ext.hZg_props z hz).1 hx₀_lt hze) ▸ hz)
      have hx_notPort : su.ext.rc.emb.vEmb x₀ ∉ su.openPorts := fun hp =>
        hx_notV ⟨hx_lt, hx_notZ, Or.inr hp⟩
      have hx_src : (Ma su).HasVert (su.ext.rc.emb.vEmb x₀) ∨
          (Mr su).HasVert (su.ext.rc.emb.vEmb x₀) :=
        cover_V su _ hx_lt hx_notZ hx_notV
      -- Show `x₀ ∈ su.prep.rect.V_rect`.
      have hx₀_V : x₀ ∈ su.prep.rect.V_rect := by
        rcases hx_src with hA | hR'
        · have hxO : su.ext.rc.emb.vEmb x₀ ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
            (Ma_hasVert_iff su _).mp hA
          have hxI : su.ext.rc.emb.vEmb x₀ ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
            (su.ext.rc.emb.hv_img _).mpr ⟨x₀, hx₀_lt, rfl⟩
          have hxΩ : su.ext.rc.emb.vEmb x₀ ∈ su.ext.rc.Ω_g := su.inOut hxI hxO
          have hxΩc : su.ext.rc.emb.vEmb x₀ ∈ su.Ωc := su.mem_Ωc.mpr hxΩ
          rw [su.Ωc_eq] at hxΩc
          have hinXY : su.ext.rc.emb.vEmb x₀ ∈ su.inX' ∨ su.ext.rc.emb.vEmb x₀ ∈ su.inY' := by
            simp only [LetterCrossSetup.Xb, LetterCrossSetup.Yb, List.mem_append,
              List.mem_singleton, List.map_reverse, List.mem_reverse] at hxΩc
            have hopen : ∀ {v : ℕ}, v = su.xR' ∨ v ∈ su.prep.inG1 ∨ v = su.y1' ∨
                v = su.x1' ∨ v ∈ su.prep.inG2 ∨ v = su.yR' → v ∈ su.openPorts := by
              intro v hv
              simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
                List.mem_reverse]
              rcases hv with rfl | h | rfl | rfl | h | rfl
              · left; left; left; left; left; left; left; rfl
              · left; left; left; left; left; left; right; exact h
              · left; left; left; left; left; right; rfl
              · left; left; left; right; rfl
              · left; left; right; exact h
              · left; right; rfl
            rcases hxΩc with (((((h | h) | h) | h) | ((h | h) | h)) | h)
            · exact (hx_notPort (hopen (Or.inr (Or.inr (Or.inr (Or.inl h)))))).elim
            · exact Or.inl h
            · exact (hx_notPort (hopen (Or.inl h))).elim
            · exact (hx_notPort (hopen (Or.inr (Or.inl h)))).elim
            · exact (hx_notPort (hopen (Or.inr (Or.inr (Or.inl h))))).elim
            · exact Or.inr h
            · exact (hx_notPort (hopen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))).elim
            · exact (hx_notPort (hopen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
          -- Every label of `rect.inX` or `rect.inY` is a node of `rect.M_rect`, hence in `V_rect`.
          have hmem_bdry : ∃ u, (u ∈ su.prep.rect.inX ∨ u ∈ su.prep.rect.inY) ∧
              su.ext.rc.emb.vEmb u = su.ext.rc.emb.vEmb x₀ := by
            rcases hinXY with hX | hY
            · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hX; exact ⟨u, Or.inl hu, heq⟩
            · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hY; exact ⟨u, Or.inr hu, heq⟩
          obtain ⟨u, huXY, hueq⟩ := hmem_bdry
          have hu_fl : some u ∈ su.prep.rect.M_rect.faceLabs su.prep.rect.f_rect := by
            rw [su.prep.rect.hf_labs]
            refine List.mem_map_of_mem ?_
            rcases huXY with hX | hY
            · simp [hX]
            · simp [hY]
          simp only [NodeMap.faceLabs, List.mem_map] at hu_fl
          obtain ⟨z, -, hzl⟩ := hu_fl
          have huV : u ∈ su.prep.rect.V_rect := su.prep.rect.hnodes_sub u ⟨z, hzl⟩
          have hu_lt : u < su.ext.rc.S_g.graph.n :=
            (su.ext.st.hV_sub (su.prep.rect.hV_sub_st huV)).1
          exact (su.ext.rc.emb.hv_inj hu_lt hx₀_lt hueq) ▸ huV
        · obtain ⟨u, huV, hueq⟩ := (Mr_hasVert_iff su _).mp hR'
          have hu_lt : u < su.ext.rc.S_g.graph.n :=
            (su.ext.st.hV_sub (su.prep.rect.hV_sub_st huV)).1
          exact (su.ext.rc.emb.hv_inj hu_lt hx₀_lt hueq) ▸ huV
      -- Show `x₀` is off the corners and long sides of the rectangle.
      have hx₀_off : x₀ ∉ [su.prep.rect.x1] ++ [su.prep.rect.xR] ++ su.prep.rect.inR ++
          [su.prep.rect.yR] ++ [su.prep.rect.y1] ++ su.prep.rect.inL := by
        intro hmem
        apply hx_notPort
        have hmap := List.mem_map_of_mem (f := su.ext.rc.emb.vEmb) hmem
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hmap
        simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
          List.mem_reverse]
        rcases hmap with ((((h | h) | h) | h) | h) | h
        · left; left; left; right; exact h
        · left; left; left; left; left; left; left; exact h
        · right; exact h
        · left; right; exact h
        · left; left; left; left; left; right; exact h
        · left; left; left; left; right; exact h
      have hiso := su.prep.rect.hisolated ⟨j₀, hj₀⟩ x₀ y₀ hjoin hx₀_Z hy₀_Z hx₀_V hx₀_off
      exact (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.2 _ ⟨j₀, hiso.2, rfl⟩
    by_cases hcA : ∃ c ∈ (Ma su).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges
    · exact Or.inl hcA
    by_cases hcR : ∃ c ∈ (Mr su).cells, su.ext.rc.emb.eEmb j₀ ∈ c.edges
    · exact Or.inr hcR
    have hnotA : ∀ c ∈ su.ext.rc.outerCells, su.ext.rc.emb.eEmb j₀ ∉ c.edges :=
      fun c hc hec => hcA ⟨c, hc, hec⟩
    have hnotR : ∀ c ∈ liftRectCells su.ext.rc su.prep.rect, su.ext.rc.emb.eEmb j₀ ∉ c.edges :=
      fun c hc hec => hcR ⟨c, hc, hec⟩
    by_cases h1V : su.ext.rc.emb.vEmb u₀ ∈ su.Vout
    · by_cases h2V : su.ext.rc.emb.vEmb w₀ ∈ su.Vout
      · exact (hnotE ⟨h, h1eq.symm ▸ h1V, h2eq.symm ▸ h2V, hnotA, hnotR⟩).elim
      · exact Or.inr (hfrom_end hw₀_lt hw₀_notZ hu₀_notZ (Or.inr ⟨rfl, rfl⟩) h2V)
    · exact Or.inr (hfrom_end hu₀_lt hu₀_notZ hw₀_notZ (Or.inl ⟨rfl, rfl⟩) h1V)
  · exact Or.inl ((letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e heO)

/-- No society vertex of `S` belongs to `su.Vout`. -/
theorem sites_not_Vout : ∀ v ∈ S.sites, v ∉ su.Vout := by
  intro v hvS hvV
  have hvI_g : v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts :=
    inner_posTrace_verts su (Vout_mem_inner su hvV)
  let g1 : Fin s := ⟨su.gR.1 + 1, by
    have := bandStep_g_room hn hc_room; dsimp [LetterCrossSetup.gR]; wr_omega⟩
  have hg_le : su.gR ≤ g1 := Fin.le_def.mpr (by dsimp [g1]; wr_omega)
  have hg_ne : su.gR ≠ g1 := fun h => by
    have := congrArg Fin.val h; dsimp [g1] at this; wr_omega
  have hvI_g1 : v ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded g1) (hN.avoids_center g1))).verts :=
    (hN.fullTrace_inner_mono arcChoice hg_le).1 hvI_g
  have hpart_g1 := T.inner_outer_partition hR su.hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded g1) (hN.avoids_center g1)) (hN.separates g1)
  have hvO_g1 : v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded g1) (hN.avoids_center g1))).verts :=
    hpart_g1.2.2.2.2.2.2.1 v hvS
  have hvCg1 : v ∈ (C g1).verts :=
    T.trackNodes_fullTrace_subset hR (hN.grounded g1) (hN.avoids_center g1)
      (hpart_g1.2.2.1 ▸ ⟨hvI_g1, hvO_g1⟩)
  have hvO_g : v ∈ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded su.gR) (hN.avoids_center su.gR))).verts :=
    (hN.fullTrace_outer_anti arcChoice hg_le).1 hvO_g1
  have hpart_fg := T.inner_outer_partition hR su.hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR)) (hN.separates su.gR)
  have hvCg : v ∈ (C su.gR).verts :=
    T.trackNodes_fullTrace_subset hR (hN.grounded su.gR) (hN.avoids_center su.gR)
      (hpart_fg.2.2.1 ▸ ⟨hvI_g, hvO_g⟩)
  exact Set.disjoint_left.mp (hN.disjoint su.gR g1 hg_ne) hvCg hvCg1

/-! ## Enclosure of the outstanding graph -/

/-- The outstanding graph `(su.Vout, su.Eout)` lies in the inner subgraph of `C (g + 2)`. -/
theorem enclose_out :
    (∀ v ∈ su.Vout, v ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
    (∀ e ∈ su.Eout, e ∈ (T.ringInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 2, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).edges) := by
  let g2 : Fin s := ⟨c + Wall.lemma106L p + 1 + 2, by
    have := bandStep_g_room hn hc_room; wr_omega⟩
  have hg_le : su.gR ≤ g2 := Fin.le_def.mpr (by dsimp [LetterCrossSetup.gR, g2]; wr_omega)
  have hmono := hN.fullTrace_inner_mono arcChoice hg_le
  constructor
  · intro v hv
    exact hmono.1 (inner_posTrace_verts su (Vout_mem_inner su hv))
  · intro e he
    obtain ⟨hlt, -, -, hnotA, -⟩ := he
    have hnotO : e ∉ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := fun hO => by
      obtain ⟨c, hc, hec⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e hO
      exact hnotA c hc hec
    have heU : e ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
      rw [(part_g su).2.2.2.2.2.1]; exact hlt
    exact hmono.2 (inner_posTrace_edges su (heU.resolve_right hnotO))

/-! ## Middle paths miss `su.Vout` -/

/-- The middle paths `3n + 4, …, 4n + 3` miss `su.Vout`. -/
theorem mid_rails_not_Vout :
    ∀ t : Fin n, ∀ v ∈ (P_paths (su.ext.sel ⟨3 * n + 4 + t.1, by wr_omega⟩)).verts,
      v ∉ su.Vout := by
  intro t v hv hvV
  let k : Fin (8 * n) := ⟨3 * n + 4 + t.1, by wr_omega⟩
  have hk_in : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by dsimp [k]; have := t.2; wr_omega
  have hsrc : su.InA v ∨ su.InR v := by
    rcases su.prep.hmid_verts_or t v hv with hO | hR'
    · exact Or.inl ((Ma_hasVert_iff su v).mpr hO)
    · exact Or.inr ((Mr_hasVert_iff su v).mpr hR')
  have hvPort : v ∈ su.openPorts := by
    rcases hvV.2.2 with ⟨hnotA, hnotR⟩ | hport
    · rcases hsrc with hA | hR'
      · exact absurd hA hnotA
      · exact absurd hR' hnotR
    · exact hport
  by_cases hvΩ : v ∈ su.ext.rc.Ω_g
  · have hnotXY := openPort_not_inXY su hvPort hvΩ
    have hfull := (su.prep.hfull_verts k v).mpr hv
    unfold Path.append at hfull
    simp only [List.mem_append] at hfull
    rcases hfull with (hX | hR_tail) | hY_tail
    · exact hnotXY.1 (su.mem_inX hk_in.1 hk_in.2 hX hvΩ)
    · have hR' : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts :=
        List.mem_of_mem_tail hR_tail
      by_cases hx : v = su.cX k
      · exact hnotXY.1 (hx ▸ su.cX_inX hk_in)
      · by_cases hy : v = su.cY k
        · exact hnotXY.2 (hy ▸ su.cY_inY hk_in)
        · exact (su.rail_inner hR' hx hy).2 hvΩ
    · have hY : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts := by
        simpa [Path.reverse, LetterCrossSetup.radY] using List.mem_of_mem_tail hY_tail
      exact hnotXY.2 (su.mem_inY hk_in.1 hk_in.2 hY hvΩ)
  · -- `v ∈ su.openPorts` and `v ∉ Ω_g`, so `v ∈ su.Rs ∨ v ∈ su.Ls`, contradicting `hP_disj`.
    have hside : v ∈ su.Rs ∨ v ∈ su.Ls := by
      simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
        List.mem_reverse] at hvPort
      have hΩ : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
      rw [su.Ωc_eq] at hΩ
      rcases hvPort with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
      · exact (hvΩ (hΩ _ (by simp [LetterCrossSetup.Xb]))).elim
      · exact (hvΩ (hΩ _ (by simp [h]))).elim
      · exact (hvΩ (hΩ _ (by simp [LetterCrossSetup.Yb]))).elim
      · exact Or.inr h
      · exact (hvΩ (hΩ _ (by simp [LetterCrossSetup.Xb]))).elim
      · exact (hvΩ (hΩ _ (by simp [h]))).elim
      · exact (hvΩ (hΩ _ (by simp [LetterCrossSetup.Yb]))).elim
      · exact Or.inl h
    rcases hside with hR' | hL'
    · have hne : su.ext.sel k ≠ su.ext.sel ⟨8 * n - 2, by wr_omega⟩ := fun h => by
        have h1 := congrArg Fin.val (su.ext.hsel_mono.injective h); dsimp only [k] at h1; wr_omega
      exact Set.disjoint_left.mp (su.hP_disj _ _ hne) hv ((side_mem_full su).1 hR')
    · have hne : su.ext.sel k ≠ su.ext.sel ⟨1, by wr_omega⟩ := fun h => by
        have h1 := congrArg Fin.val (su.ext.hsel_mono.injective h); dsimp only [k] at h1; wr_omega
      exact Set.disjoint_left.mp (su.hP_disj _ _ hne) hv ((side_mem_full su).2 hL')

end

end Graph

end CrossInput

end MinorDecomp
