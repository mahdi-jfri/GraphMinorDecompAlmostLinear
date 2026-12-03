module

public import MinorDecomp.Nest.LetterCrossRaysUnpack
import MinorDecomp.Nest.PlanarGapRadials

/-!
# Kept-side tracing of crosscap gap radial paths

Supports the proof of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
for a crosscap band (`MinorDecomp/Nest/Lemma107LetterRays.lean`).

This file handles the topological kept-side step for the annulus chord `ch.W2`:
1. Every vertex of `su.prep.inG2` lies strictly inside the kept arc of `ch.W2` (`inG2_arc_pos`).
2. The outer face `letterOuter` of the refined annulus lies on the far (non-kept) side of `ch.W2`
   (`outer_not_W2_side`), witnessed by the middle path `a* + 1`.
3. Any subpath of `radG2 k` from an annulus node `t₀ < su.cyc.fg2 k` to `su.cyc.fg2 k` whose
   strictly interior vertices avoid `ch.W2.ν` traces onto the kept side of `ch.W2`, placing both
   faces of every crossed cell on the kept side (hence in `sph.cells`) and making `(radG2 k)[t₀]`
   a node of `ch.W2.piece` (`cell_edges_kept_of_trace`).
4. Consequent equivalence of `sph.M.IsNode`, `su.msA.M'.IsNode`, and `su.ext.rc.M_out.IsNode` on
   `radG2 k` from `D_{3n+2}` to `su.cyc.fg2 k` (`sph_node_iff_out`), existence of a node of `sph.M`
   on `radG2 k ∩ sph.D (top n)` (`exists_sph_node_on_top`), and `ray_cells`.
-/

namespace MinorDecomp

namespace CrossRays

section Side

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0 radG2)
  (ch : su.Chords)

public section

/-- Every vertex of `su.prep.inG2` sits strictly inside the kept arc of `ch.W2` on `su.Ωc`. -/
theorem inG2_arc_pos {v : ℕ} (hv : v ∈ su.prep.inG2) :
    ∃ d : ℕ, 0 < d ∧ d < ch.W2.steps ∧
      su.Ωc.getD ((ch.W2.i₂ + d) % su.Ωc.length) 0 = v := by
  have hp := su.ends_pos
  have hmX := su.mem_Xb_of_inX (su.wX_inX su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.wY_inY su.bS_inner)
  have hi1 : ch.W2.i₁ = su.pwA := by rw [ch.W2_i₁, su.Ωc_idx_X hmX]; rfl
  have hi2 : ch.W2.i₂ = su.Xb.length + su.prep.inG1.length + su.qwB := by
    rw [ch.W2_i₂, su.Ωc_idx_Y hmY]; rfl
  have hlen : su.Ωc.length =
      su.Xb.length + su.prep.inG1.length + su.Yb.length + su.prep.inG2.length := su.Ωc_length
  have hst : ch.W2.steps = su.pwA + su.Ωc.length -
      (su.Xb.length + su.prep.inG1.length + su.qwB) := by
    rw [LetterChord.steps, hi1, hi2, letterSteps_of_gt (by wr_omega) (by wr_omega)]
  have hidx_lt : su.prep.inG2.idxOf v < su.prep.inG2.length := List.idxOf_lt_length_of_mem hv
  let d := (su.Yb.length - su.qwB) + su.prep.inG2.idxOf v
  have hd_pos : 0 < d := by wr_omega
  have hd_lt : d < ch.W2.steps := by wr_omega
  have hsum_lt : ch.W2.i₂ + d < su.Ωc.length := by wr_omega
  refine ⟨d, hd_pos, hd_lt, ?_⟩
  rw [Nat.mod_eq_of_lt hsum_lt, List.getD_eq_getElem _ _ hsum_lt]
  have hget : su.Ωc[ch.W2.i₂ + d]'hsum_lt =
      (su.Xb ++ su.prep.inG1 ++ su.Yb ++ su.prep.inG2)[ch.W2.i₂ + d]'(by
        rw [← su.Ωc_eq]; exact hsum_lt) := by
    simp only [su.Ωc_eq]
  rw [hget, List.getElem_append_right (by simp; wr_omega)]
  have hidx_eq : ch.W2.i₂ + d - (su.Xb ++ su.prep.inG1 ++ su.Yb).length =
      su.prep.inG2.idxOf v := by simp [hi2, d]; wr_omega
  simp only [hidx_eq, List.getElem_idxOf]

/-- Every vertex of `su.prep.inG2` is off `ch.W2.nds`. -/
private theorem inG2_not_W2_nds {v : ℕ} (hv : v ∈ su.prep.inG2) : v ∉ ch.W2.nds := by
  intro hnds
  have hvP : v ∈ su.pathW2.verts := ((ch.W2_nds v).mp hnds).1
  have hvΩc : v ∈ su.Ωc := by rw [su.Ωc_eq]; simp [hv]
  have hW2 := su.pathW2_props
  rcases hW2.2.2.2.2.2.2 v hvP (su.mem_Ωc.mp hvΩc) with hf | hl
  · rw [hW2.2.2.1] at hf
    have hx : su.wX su.aS ∈ su.Xb := su.mem_Xb_of_inX (su.wX_inX su.aS_inner)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj v (by simp [hf, hx]) v hv rfl
  · rw [hW2.2.2.2.1] at hl
    have hy : su.wY su.bS ∈ su.Yb := su.mem_Yb_of_inY (su.wY_inY su.bS_inner)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj v (by simp [hl, hy]) v hv rfl

/-- The outer face `letterOuter` of the refined annulus lies on the far (non-kept) side of
`ch.W2`. -/
theorem outer_not_W2_side :
    ¬ onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, hf_Ω, hpre, hU_out, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k_mid))
  let U := (su.radX k_mid).subpath 0 (su.fX k_mid)
  have hU_path : U.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    letterIsPathIn_mono hU_out (fun v hv => by
      have hsub := (T.inner_outer_partition hR su.hCyl arcChoice
        (su.ext.rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR)
          (hN.avoids_center su.gR)))
        (fun h => hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp
          (su.ext.rc.hΓ_eq ▸ h)))).2.1
      exact hsub.1 v hv)
      (fun e he => by
        have hsub := (T.inner_outer_partition hR su.hCyl arcChoice
          (su.ext.rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR)
            (hN.avoids_center su.gR)))
          (fun h => hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp
            (su.ext.rc.hΓ_eq ▸ h)))).2.1
        exact (hsub.2 e he).1)
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  have hU_cov : ∀ e ∈ U.edges, ∃ i : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[i].edges := by
    intro e he
    have heO : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := letterPath_edge_mem hU_out e he
    obtain ⟨i, hi, _⟩ := su.ext.rc.houterCells_cov e heO
    exact ⟨i, hi⟩
  -- `U` avoids `ch.W2.ν`.
  have hU_miss_ν : ∀ v ∈ U.verts, v ∉ ch.W2.ν := by
    intro v hv hvν
    obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
    rw [ch.W2_ν] at hvν
    simp only [List.mem_append, List.mem_singleton] at hvν
    rcases hvν with (h1 | hmid) | ((hY | hG2) | hXt)
    · -- `v = su.wX su.aS`: contradicts `su.disj_XX`.
      have hv_aS : su.wX su.aS ∈ (su.radX su.aS).verts := List.getElem_mem _
      have hne : su.ext.sel k_mid ≠ su.ext.sel su.aS := fun h =>
        ne_of_gt hk_a (su.ext.hsel_mono.injective h)
      exact Set.disjoint_left.mp (su.disj_XX hne) (List.getElem_mem ht_lt) (h1 ▸ hv_aS)
    · -- `v ∈ ch.W2.mid ⊆ su.pathW2.verts`.
      have hvP : (su.radX k_mid).verts[t]'ht_lt ∈ su.pathW2.verts :=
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
        have hdisj := su.cyc.hfull_miss (letterEx n) k_mid hk_a hk_b
        exact Set.disjoint_left.mp hdisj hv_mid hv_D
      · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
          (le_of_lt (su.ay_lt_fY (letterEx n) su.bS)) (su.fY_lt su.bS) _).mp hY
        exact Set.disjoint_left.mp (su.disj_XY _ _) (List.getElem_mem ht_lt)
          (hq_eq ▸ List.getElem_mem hq_lt)
    · -- `v ∈ su.Yb.drop su.qwB ⊆ su.Yb ⊆ su.Ω_g`.
      have hvY : (su.radX k_mid).verts[t]'ht_lt ∈ su.Yb := List.mem_of_mem_drop hY
      have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g := su.Yb_Ω hvY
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
    · -- `v ∈ su.prep.inG2 ⊆ su.Ω_g`.
      have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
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
    · -- `v ∈ su.Xb.take su.pwA`: contradicts `su.pwA < su.Xb.idxOf (su.wX k_mid)`.
      have hvX : (su.radX k_mid).verts[t]'ht_lt ∈ su.Xb := List.mem_of_mem_take hXt
      have hvΩ : (su.radX k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g := su.Xb_Ω hvX
      have hteq : t = su.fX k_mid := by
        rcases lt_or_eq_of_le ht_le with hlt | h
        · exact (hpre t hlt hvΩ).elim
        · exact h
      have hord : su.pwA < su.Xb.idxOf (su.wX k_mid) :=
        su.X_order su.aS_inner.1 hk_a hk_in.2 (su.wX_mem_pre su.aS) (su.wX_Ω su.aS)
          (su.wX_mem_pre k_mid) (su.wX_Ω k_mid)
      have hXt' : su.wX k_mid ∈ su.Xb.take su.pwA := by
        subst hteq
        exact hXt
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hXt'
      have hp_lt : p < su.pwA := by simp only [List.length_take] at hp; wr_omega
      have hget : su.Xb[p]'(by have := su.ends_pos; wr_omega) = su.wX k_mid := by
        simpa only [List.getElem_take] using hpeq
      have hidx : su.Xb.idxOf (su.wX k_mid) = p := by
        rw [← hget]
        exact List.Nodup.idxOf_getElem su.Xb_nodup p (by have := su.ends_pos; wr_omega)
      wr_omega
  have hU_miss : ∀ v ∈ U.verts, ∀ c ∈ ch.W2.C, su.msA.M'.lab c ≠ some v := by
    intro v hv c hc hlab
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := ch.W2.lab_mem c hc
    rw [hlab, Option.some.injEq] at hlu
    exact hU_miss_ν v hv (hlu ▸ hu)
  -- Endpoints of `U` lie on `letterOuter` and `su.fa`.
  have hU_first_site : U.first ∈ S.sites := by
    have hfirst : U.first = (su.radX k_mid).first := by
      dsimp only [U]
      rw [Path.subpath_first (Nat.zero_le _) (su.fX_lt k_mid)]
      exact (letterPath_first_eq (by have := su.fX_lt k_mid; wr_omega)).symm
    rw [hfirst]
    exact (su.hX_orth (su.ext.sel k_mid)).1.2.1
  obtain ⟨r_o, hro, pos_o, _, _, hlab_o⟩ := hA.2.2.2.2.2.2.1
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
      e ∈ su.ext.rc.outerCells[k₁].edges → e ∉ su.ext.rc.outerCells[k₂].edges := by
    intro k₁ k₂ hne e he1 he2
    obtain ⟨i, _, huniq⟩ := hC.2.1 e ⟨_, List.getElem_mem k₁.2, he1⟩
    exact hne ((huniq k₁ he1).trans (huniq k₂ he2).symm)
  have hsfs := sameFaceSide_of_path_miss_cycle hA.1 su.msA.refs hC.1 hed hC.2.2.1 hC.2.2.2.1
    su.msA.chords_disjoint ch.W2.isCycle
    (fun c hc => let ⟨⟨v, _, hl⟩, _⟩ := ch.W2.lab_mem c hc; ⟨v, hl⟩)
    hU_path hU_cov hU_miss hzs_lab hze_lab
  intro hkept
  have hfa_kept : onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side su.fa :=
    Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace hze_f)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsfs)
        (Relation.EqvGen.trans _ _ _
          (LetterChord.sameFaceSide_of_sameFace hzs_f.symm) hkept))
  exact ch.W2.face_not_side (su.msA.M'.toMap.sameFace_refl su.fa) hfa_kept

/-- A chord of an outer-annulus cell with at least one terminal off `ch.W2.nds` is not on the cut
cycle `ch.W2.C`. -/
private theorem chord_not_onCycle_W2 (i : Fin su.ext.rc.outerCells.length)
    {a b : ℕ} (ha : a ∈ su.ext.rc.outerCells[i].ports)
    (hb : b ∈ su.ext.rc.outerCells[i].ports) (hab : a ≠ b)
    (hoff : a ∉ ch.W2.nds ∨ b ∉ ch.W2.nds) :
    ¬ su.msA.M'.OnCycle ch.W2.C ((su.msA.refs i).chord a b) := by
  have hch_off := letterAnnulus_chord_off su.ext.rc su.msA i ha hb hab
  have hfa_hole : su.msA.M'.SameFace (letterHole su.ext.rc su.msA) su.fa :=
    su.msA.M'.toMap.sameFace_faceStep_iterate _ _
  apply ch.W2.not_onCycle
  · intro h; exact hch_off.1 (hfa_hole.trans h)
  · intro h; exact hch_off.2.1 (hfa_hole.trans h)
  · intro c hc hse
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlab_c := ch.W2.hlab ⟨m, hm⟩
    have hlab_ch := (su.msA.refs i).chord_lab a ha b hb hab
    have hA := (letterAnnulus_props su.ext.rc su.msA).1
    have hmem_a : a ∈ ch.W2.nds ∧ b ∈ ch.W2.nds := by
      rcases (Map.sameEdge_iff hA.1).mp hse with h | h | h | h
      · have h1 : some a = some (ch.W2.nds[m]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.1.symm.trans (h.symm ▸ hlab_c.1)
        have h2 : some b = some (ch.W2.nds[m + 1]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.2.symm.trans (by rw [h]; exact hlab_c.2)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (ch.W2.nds[m + 1]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.1.symm.trans (h.symm ▸ hlab_c.2)
        have h2 : some b = some (ch.W2.nds[m]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t0]; exact hlab_c.1)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (ch.W2.nds[m]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.1.symm.trans (by rw [h, (hA.2.1 _).2]; exact hlab_c.1)
        have h2 : some b = some (ch.W2.nds[m + 1]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t2, (hA.2.1 _).2]; exact hlab_c.2)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
      · have h1 : some a = some (ch.W2.nds[m + 1]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.1.symm.trans (by rw [h, hA.1.t0_t2, (hA.2.1 _).2]; exact hlab_c.2)
        have h2 : some b = some (ch.W2.nds[m]'(by have := ch.W2.hlen; wr_omega)) :=
          hlab_ch.2.symm.trans (by rw [h, hA.1.t0_t0, (hA.2.1 _).2]; exact hlab_c.1)
        exact ⟨Option.some.inj h1 ▸ List.getElem_mem _, Option.some.inj h2 ▸ List.getElem_mem _⟩
    rcases hoff with h | h
    · exact h hmem_a.1
    · exact h hmem_a.2

/-- If a chord of cell `i` lies on the kept side of `ch.W2` and has a terminal off `ch.W2.nds`, then
both `faceA` and `faceB` of cell `i` lie on the kept side of `ch.W2`. -/
private theorem cell_faces_kept_W2 (i : Fin su.ext.rc.outerCells.length)
    {a b : ℕ} (ha : a ∈ su.ext.rc.outerCells[i].ports)
    (hb : b ∈ su.ext.rc.outerCells[i].ports) (hab : a ≠ b)
    (hside : onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side ((su.msA.refs i).chord a b))
    (hoff : a ∉ ch.W2.nds ∨ b ∉ ch.W2.nds) :
    onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (su.msA.refs i).faceA ∧
    onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (su.msA.refs i).faceB := by
  have hfA : onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (su.msA.refs i).faceA :=
    Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace ((su.msA.refs i).chord_sameFace_faceA a ha b hb hab).symm)
      hside
  refine ⟨hfA, ?_⟩
  by_cases h2 : su.ext.rc.outerCells[i].ports.length = 2
  · have ht2 := ch.W2.t2_side hside (chord_not_onCycle_W2 su ch i ha hb hab hoff)
    exact Relation.EqvGen.trans _ _ _
      (LetterChord.sameFaceSide_of_sameFace ((su.msA.refs i).chord_t2_faceB_of_two h2 a ha b hb hab).symm)
      ht2
  · rw [(su.msA.refs i).faceB_eq_of_ne_two h2]
    exact hfA

end

end Side

/-- For any edge `e` of a simple path `P` whose endpoints are nodes of `M`, there is a maximal
node-free index interval `[p, q]` around `e` such that every edge of `P` in `[p, q)` lies in the
same cell as `e`. -/
private theorem edge_in_maximal_node_seg {G : Graph} {M : NodeMap}
    {cs : List Cell}
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hfirst_n : M.IsNode P.first) (hlast_n : M.IsNode P.last)
    (hP_edges : ∀ e ∈ P.edges, ∃ c ∈ cs, e ∈ c.edges)
    {t : ℕ} (ht : t < P.edges.length) :
    ∃ (p q : ℕ) (hp : p < q) (hq : q < P.verts.length) (i : Fin cs.length),
      p ≤ t ∧ t < q ∧
      M.IsNode (P.verts[p]'(by wr_omega)) ∧ M.IsNode (P.verts[q]'hq) ∧
      (∀ r (_ : p < r) (_ : r < q), ¬ M.IsNode (P.verts[r]'(by wr_omega))) ∧
      P.edges[p]'(by have := hP.2.2.1; wr_omega) ∈ cs[i].edges ∧
      P.edges[t]'ht ∈ cs[i].edges := by
  classical
  have hEL := hP.2.2.1
  have h0_n : M.IsNode (P.verts[0]'(by wr_omega)) := by
    rw [← letterPath_first_eq (by wr_omega)]; exact hfirst_n
  have hl_n : M.IsNode (P.verts[P.verts.length - 1]'(by wr_omega)) := by
    rw [← letterPath_last_eq (by wr_omega)]; exact hlast_n
  -- `p` = largest node index `≤ t`.
  let preSet := (Finset.range (t + 1)).filter fun r =>
    ∃ hr : r < P.verts.length, M.IsNode (P.verts[r]'hr)
  have hpre_ne : preSet.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by wr_omega), by wr_omega, h0_n⟩⟩
  let p := preSet.max' hpre_ne
  have hp_mem := Finset.mem_filter.mp (Finset.max'_mem preSet hpre_ne)
  have hp_le : p ≤ t := by have := Finset.mem_range.mp hp_mem.1; wr_omega
  have hp_n : M.IsNode (P.verts[p]'(by wr_omega)) := hp_mem.2.2
  have hp_max : ∀ r (hr : r < P.verts.length), p < r → r ≤ t → ¬ M.IsNode (P.verts[r]'hr) := by
    intro r hr h1 h2 hn
    have hle := Finset.le_max' preSet r (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by wr_omega), hr, hn⟩)
    wr_omega
  -- `q` = smallest node index `> t`.
  have hq_ex : ∃ q : ℕ, t < q ∧ ∃ hq : q < P.verts.length, M.IsNode (P.verts[q]'hq) :=
    ⟨P.verts.length - 1, by wr_omega, by wr_omega, hl_n⟩
  let q := Nat.find hq_ex
  have hq_spec := Nat.find_spec hq_ex
  have hq_gt : t < q := hq_spec.1
  have hq_lt : q < P.verts.length := hq_spec.2.1
  have hq_n : M.IsNode (P.verts[q]'hq_lt) := hq_spec.2.2
  have hq_min : ∀ r (hr : r < P.verts.length), t < r → r < q → ¬ M.IsNode (P.verts[r]'hr) := by
    intro r hr h1 h2 hn
    exact Nat.find_min hq_ex h2 ⟨h1, hr, hn⟩
  have hmid : ∀ r (hr1 : p < r) (hr2 : r < q), ¬ M.IsNode (P.verts[r]'(by wr_omega)) := by
    intro r hr1 hr2
    by_cases hrt : r ≤ t
    · exact hp_max r (by wr_omega) hr1 hrt
    · exact hq_min r (by wr_omega) (by wr_omega) hr2
  obtain ⟨i, hi_mem, _⟩ := hcells_cov (P.edges[p]'(by wr_omega))
    (hP_edges _ (List.getElem_mem (by wr_omega)))
  -- By induction on `d` from `0` to `t - p`, `P.edges[p + d] ∈ cs[i].edges`.
  have hsame : ∀ d, ∀ _hd : p + d ≤ t, P.edges[p + d]'(by wr_omega) ∈ cs[i].edges := by
    intro d
    induction d with
    | zero => intro _; simpa using hi_mem
    | succ d ih =>
      intro hd
      have hprev := ih (by wr_omega)
      obtain ⟨j, hj_mem, _⟩ := hcells_cov (P.edges[p + (d + 1)]'(by wr_omega))
        (hP_edges _ (List.getElem_mem (by wr_omega)))
      by_cases hij : i = j
      · exact hij ▸ hj_mem
      · exfalso
        have hv1 : P.verts[p + d + 1]'(by wr_omega) ∈ cs[i].verts := by
          obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem i.2) _ hprev
          have hJ := (hP.2.2.2.2 ⟨p + d, by wr_omega⟩).2.2
          simp only [Fin.getElem_fin] at hJ
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
          have heq : G.edge ⟨P.edges[p + d]'(by wr_omega), (hP.2.2.2.2 ⟨p + d, by wr_omega⟩).1⟩ =
              G.edge ⟨P.edges[p + d]'(by wr_omega), hlt⟩ := rfl
          rw [heq] at hJ
          rcases hJ with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hb ▸ h2
          · exact ha ▸ h1
        have hv2 : P.verts[p + d + 1]'(by wr_omega) ∈ cs[j].verts := by
          obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem j.2) _ hj_mem
          have hJ := (hP.2.2.2.2 ⟨p + (d + 1), by wr_omega⟩).2.2
          simp only [Fin.getElem_fin] at hJ
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
          have heq : G.edge ⟨P.edges[p + (d + 1)]'(by wr_omega), (hP.2.2.2.2 ⟨p + (d + 1), by wr_omega⟩).1⟩ =
              G.edge ⟨P.edges[p + (d + 1)]'(by wr_omega), hlt⟩ := rfl
          rw [heq] at hJ
          rcases hJ with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact ha ▸ h1
          · exact hb ▸ h2
        exact hmid (p + d + 1) (by wr_omega) (by wr_omega) (hcells_shared i j hij _ hv1 hv2)
  have ht_in : P.edges[t]'ht ∈ cs[i].edges := by
    have h := hsame (t - p) (by wr_omega)
    exact (show P.edges[t]'ht = P.edges[p + (t - p)]'(by wr_omega) by congr 1; wr_omega) ▸ h
  exact ⟨p, q, by wr_omega, hq_lt, i, hp_le, hq_gt, hp_n, hq_n, hmid, hi_mem, ht_in⟩

section Trace

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0 radG2)
  (ch : su.Chords)

public section

/-- **Core kept-side tracing lemma.** Let `t₀ < su.cyc.fg2 k` be an annulus node on `radG2 k` such
that all strictly intermediate vertices `(radG2 k)[t]` (`t₀ < t < su.cyc.fg2 k`) miss `ch.W2.ν`.
Then:
1. `(radG2 k)[t₀]` is a node of `ch.W2.piece`;
2. every edge of `(radG2 k).subpath t₀ (su.cyc.fg2 k)` belongs to an outer-annulus cell whose two
   faces lie on the kept side of `ch.W2`. -/
theorem trace_subpath_kept_W2 (k : Fin g2) {t₀ : ℕ} (ht₀ : t₀ < su.cyc.fg2 k)
    (ht₀_node : su.msA.M'.IsNode ((radG2 k).verts[t₀]'(lt_trans ht₀ (su.cyc.hfg2 k))))
    (hmiss : ∀ t (ht : t < su.cyc.fg2 k), t₀ < t →
      (radG2 k).verts[t]'(lt_trans ht (su.cyc.hfg2 k)) ∉ ch.W2.ν) :
    ch.W2.piece.IsNode ((radG2 k).verts[t₀]'(lt_trans ht₀ (su.cyc.hfg2 k))) ∧
    ∀ e ∈ ((radG2 k).subpath t₀ (su.cyc.fg2 k)).edges,
      ∃ i : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[i].edges ∧
        onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (su.msA.refs i).faceA ∧
        onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side (su.msA.refs i).faceB := by
  have hfg := su.cyc.hfg2 k
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  obtain ⟨hΩ_fg, -, -, hPout, -⟩ := su.cyc.hG2_trim k
  have hinG2 : (radG2 k).verts[su.cyc.fg2 k]'hfg ∈ su.prep.inG2 :=
    su.prep.hG2_mem_inG2 k _ (List.getElem_mem hfg) hΩ_fg
  obtain ⟨d, hd0, hd_lt, hd_eq⟩ := inG2_arc_pos su ch hinG2
  let Psub := (radG2 k).subpath t₀ (su.cyc.fg2 k)
  let Prev := Psub.reverse
  have hPsub_path : Psub.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn (su.hG2_orth k).1.1 (le_of_lt ht₀) hfg
  have hPrev_path : Prev.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hPsub_path
  have hPsub_vlen : Psub.verts.length = su.cyc.fg2 k - t₀ + 1 :=
    Path.subpath_verts_length (radG2 k) t₀ (su.cyc.fg2 k)
  have hPrev_vlen : Prev.verts.length = su.cyc.fg2 k - t₀ + 1 := by
    simp [Prev, Path.reverse, hPsub_vlen]
  have hPrev_len : 2 ≤ Prev.verts.length := by wr_omega
  have hPrev_first : Prev.first = (radG2 k).verts[su.cyc.fg2 k]'hfg := by
    rw [Path.reverse_first hPsub_path.1, Path.subpath_last (le_of_lt ht₀) hfg]
  have hPrev_last : Prev.last = (radG2 k).verts[t₀]'(lt_trans ht₀ hfg) := by
    rw [Path.reverse_last hPsub_path.1, Path.subpath_first (le_of_lt ht₀) hfg]
  have hPrev_first_n : su.msA.M'.IsNode Prev.first := by
    rw [hPrev_first]
    have hm : some ((radG2 k).verts[su.cyc.fg2 k]'hfg) ∈ su.msA.M'.toNodeMap.faceLabs su.fa := by
      rw [su.hole_labs]
      exact List.mem_map_of_mem (su.mem_Ωc.mpr hΩ_fg)
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨z, -, hlab⟩ := hm
    exact ⟨z, hlab⟩
  have hPrev_last_n : su.msA.M'.IsNode Prev.last := hPrev_last.symm ▸ ht₀_node
  have hPrev_edges : ∀ e ∈ Prev.edges, ∃ c ∈ su.ext.rc.outerCells, e ∈ c.edges := by
    intro e he
    have he_sub : e ∈ Psub.edges := List.mem_reverse.mp he
    have he_out : e ∈ ((radG2 k).subpath 0 (su.cyc.fg2 k)).edges :=
      letterSubpath_edges_mono (Nat.zero_le _) (le_of_lt ht₀)
        (by have := (su.hG2_orth k).1.1.2.2.1; wr_omega) e he_sub
    exact hC.2.2.2.2 e (letterPath_edge_mem hPout e he_out)
  obtain ⟨Ψ, nds, hΨ_pos, hnds_len, hnds_nd, hhead, hlast, hnds_iff, hΨ_props, _, _, _,
      hΨ_link, _, hΨ_seg⟩ :=
    traceSimplePath_in_cells hA.1 su.msA.refs hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
      su.msA.chords_disjoint hPrev_path hPrev_len hPrev_first_n hPrev_last_n hPrev_edges
  have hnds0 : nds[0]'(by wr_omega) = (radG2 k).verts[su.cyc.fg2 k]'hfg := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hhead
    exact (Option.some.inj hhead).trans hPrev_first
  have hndsL : nds[Ψ.length]'(by wr_omega) = (radG2 k).verts[t₀]'(lt_trans ht₀ hfg) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hlast
    have hidx : nds[nds.length - 1]'(by wr_omega) = nds[Ψ.length]'(by wr_omega) := by congr 1; wr_omega
    exact (hidx.symm.trans (Option.some.inj hlast)).trans hPrev_last
  -- Inner nodes `nds[m]` (`0 < m < Ψ.length`) miss `ch.W2.ν`.
  have hinner_miss : ∀ m (hm0 : 0 < m) (hmL : m < Ψ.length), nds[m]'(by wr_omega) ∉ ch.W2.ν := by
    intro m hm0 hmL
    have hv_prev : nds[m]'(by wr_omega) ∈ Prev.verts := ((hnds_iff _).mp (List.getElem_mem _)).1
    have hv_sub : nds[m]'(by wr_omega) ∈ Psub.verts := List.mem_reverse.mp hv_prev
    obtain ⟨t, ht1, ht2, ht_lt, hteq⟩ := (Path.mem_subpath_verts_iff (le_of_lt ht₀) hfg _).mp hv_sub
    have ht_ne0 : t ≠ t₀ := by
      rintro rfl
      have h1 : nds[m]'(by wr_omega) = nds[Ψ.length]'(by wr_omega) := hteq.symm.trans hndsL.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      wr_omega
    have ht_nefg : t ≠ su.cyc.fg2 k := by
      rintro rfl
      have h1 : nds[m]'(by wr_omega) = nds[0]'(by wr_omega) := hteq.symm.trans hnds0.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      wr_omega
    rw [← hteq]
    exact hmiss t (by wr_omega) (by wr_omega)
  -- Apply `ch.W2.path_side` to `Ψ`.
  have hΨ_side : ∀ c ∈ Ψ, onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side c := by
    let f0 : Fin Ψ.length := ⟨0, hΨ_pos⟩
    have h0_eq : Ψ[0]'hΨ_pos = Ψ[f0] := rfl
    apply ch.W2.path_side d hd0 hd_lt hΨ_pos
    · rw [h0_eq, (hΨ_props f0).1]
      change some (nds[0]'(by wr_omega)) = _
      rw [hnds0, hd_eq]
    · obtain ⟨i₀, -, ha₀, hb₀, hch₀⟩ := (hΨ_props f0).2.2
      have hne₀ : nds[0]'(by wr_omega) ≠ nds[1]'(by wr_omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnds_nd).mp h; wr_omega
      have hfa_hole : su.msA.M'.SameFace (letterHole su.ext.rc su.msA) su.fa :=
        su.msA.M'.toMap.sameFace_faceStep_iterate _ _
      rw [h0_eq, hch₀]
      intro hsf
      exact (letterAnnulus_chord_off su.ext.rc su.msA i₀ ha₀ hb₀ hne₀).1 (hfa_hole.trans hsf)
    · intro m hm
      exact hΨ_link ⟨m, by wr_omega⟩ hm
    · intro m hm
      exact ⟨nds[m + 1]'(by wr_omega), (hΨ_props ⟨m, by wr_omega⟩).2.1,
        hinner_miss (m + 1) (by wr_omega) hm⟩
  constructor
  · -- `(radG2 k)[t₀]` is a node of `ch.W2.piece`.
    have hlast_side : onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side
        (su.msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) :=
      Relation.EqvGen.trans _ _ _
        (LetterChord.sameFaceSide_of_sameFace (su.msA.M'.toMap.sameFace_t0 _).symm)
        (hΨ_side _ (List.getElem_mem _))
    have hlast_lab : su.msA.M'.lab (su.msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) =
        some ((radG2 k).verts[t₀]'(lt_trans ht₀ hfg)) := by
      have h := (hΨ_props ⟨Ψ.length - 1, by wr_omega⟩).2.1
      dsimp only at h
      have hidx : nds[Ψ.length - 1 + 1]'(by wr_omega) = nds[Ψ.length]'(by wr_omega) := by congr 1; wr_omega
      exact h.trans (congrArg some (hidx.trans hndsL))
    exact ch.W2.node_of hlast_side hlast_lab
  · -- Every edge of `Psub` lies in an outer-annulus cell whose two faces are on `ch.W2.side`.
    intro e he
    have he_rev : e ∈ Prev.edges := List.mem_reverse.mpr he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he_rev
    obtain ⟨p, q, hpq, hq_lt, i, -, -, hp_n, hq_n, hmid, hp_edge, ht_edge⟩ :=
      edge_in_maximal_node_seg hC.1 hC.2.1 hC.2.2.2.1 hPrev_path hPrev_first_n hPrev_last_n
        hPrev_edges ht
    obtain ⟨hp_port, hq_port, m, hΨm⟩ := hΨ_seg p q hpq hq_lt hp_n hq_n hmid i hp_edge
    have hne_pq : Prev.verts[p]'(by wr_omega) ≠ Prev.verts[q]'hq_lt := fun h => by
      have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp h; wr_omega
    have hside_ch : onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side
        ((su.msA.refs i).chord (Prev.verts[p]'(by wr_omega)) (Prev.verts[q]'hq_lt)) :=
      hΨm ▸ hΨ_side _ (List.getElem_mem m.2)
    -- `Prev.verts[p]` is not in `ch.W2.nds`: either `p = 0` (`inG2_not_W2_nds`) or `0 < p < Prev.verts.length - 1` (`hmiss`).
    have hp_not_nds : Prev.verts[p]'(by wr_omega) ∉ ch.W2.nds := by
      by_cases hp0 : p = 0
      · have h0 : Prev.verts[p]'(by wr_omega) = (radG2 k).verts[su.cyc.fg2 k]'hfg := by
          subst hp0
          exact (letterPath_first_eq (by wr_omega)).symm.trans hPrev_first
        rw [h0]
        exact inG2_not_W2_nds su ch hinG2
      · have hpmem : Prev.verts[p]'(by wr_omega) ∈ Psub.verts :=
          List.mem_reverse.mp (List.getElem_mem (l := Prev.verts) (by wr_omega))
        obtain ⟨r, hr1, hr2, hr_lt, hreq⟩ :=
          (Path.mem_subpath_verts_iff (le_of_lt ht₀) hfg _).mp hpmem
        have hr_ne0 : r ≠ t₀ := by
          rintro rfl
          have hlast_eq : Prev.verts[Prev.verts.length - 1]'(by wr_omega) = Prev.verts[p]'(by wr_omega) :=
            (letterPath_last_eq (by wr_omega)).symm.trans (hPrev_last.trans hreq)
          have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp hlast_eq
          wr_omega
        have hr_nefg : r ≠ su.cyc.fg2 k := by
          rintro rfl
          have hfirst_eq : Prev.verts[0]'(by wr_omega) = Prev.verts[p]'(by wr_omega) :=
            (letterPath_first_eq (by wr_omega)).symm.trans (hPrev_first.trans hreq)
          have := (List.Nodup.getElem_inj_iff hPrev_path.2.1).mp hfirst_eq
          wr_omega
        intro hnds_p
        have hvν_p : Prev.verts[p]'(by wr_omega) ∈ ch.W2.ν := by
          rw [ch.W2.nds_eq] at hnds_p
          rw [ch.W2.ν_eq]
          simp only [List.mem_append, List.mem_singleton] at hnds_p ⊢
          rcases hnds_p with (h1 | hmid) | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr hmid)
          · right
            have hst_pos : 0 < ch.W2.steps := ch.W2.steps_spec.1
            have hst_le : ch.W2.steps ≤ su.Ωc.length := le_of_lt ch.W2.steps_spec.2.1
            have h0_lt : 0 < ((su.Ωc.rotate ch.W2.i₂).take ch.W2.steps).length := by
              simp only [List.length_take, List.length_rotate]; wr_omega
            have h0_eq : ((su.Ωc.rotate ch.W2.i₂).take ch.W2.steps)[0]'h0_lt =
                su.Ωc[ch.W2.i₂]'ch.W2.hi₂ := by
              rw [List.getElem_take, List.getElem_rotate]
              congr 1
              rw [Nat.zero_add, Nat.mod_eq_of_lt ch.W2.hi₂]
            rw [h2, ← h0_eq]
            exact List.getElem_mem h0_lt
        exact hmiss r (by wr_omega) (by wr_omega) (hreq.symm ▸ hvν_p)
    obtain ⟨hfA, hfB⟩ := cell_faces_kept_W2 su ch i hp_port hq_port hne_pq hside_ch (Or.inl hp_not_nds)
    exact ⟨i, ht_edge, hfA, hfB⟩


end

end Trace

end CrossRays

end MinorDecomp
