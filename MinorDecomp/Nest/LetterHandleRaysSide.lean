module

public import MinorDecomp.Nest.LetterHandleRaysUnpack
import MinorDecomp.Nest.LetterRaysSideCommon
import MinorDecomp.Wram.FastArithHook

/-!
# Kept-side tracing of handle gap radial paths

Supports the proof of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
for a handle band (`MinorDecomp/Nest/Lemma107LetterHandleInput.lean`).

This file handles the topological kept-side step for the annulus chord `ch.W4`, delegating the
generic annulus-chord tracing to `MinorDecomp/Nest/LetterRaysSideCommon.lean`.
-/

namespace MinorDecomp

namespace HandleRays

section Side

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
  (ch : su.Chords)

public section

/-- Every vertex of `su.prep.inG4` sits strictly inside the kept arc of `ch.W4` on `su.Ωc`. -/
theorem inG4_arc_pos {v : ℕ} (hv : v ∈ su.prep.inG4) :
    ∃ d : ℕ, 0 < d ∧ d < ch.W4.steps ∧
      su.Ωc.getD ((ch.W4.i₂ + d) % su.Ωc.length) 0 = v := by
  have hp0 := su.ends_pos 0
  have hp1 := su.ends_pos 1
  have hmX := su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.wY_inY 1 su.aS_inner)
  have hi1 : ch.W4.i₁ = su.pwA 0 := by
    rw [ch.W4_i₁, su.Ωc_idx_X hmX, su.offX_zero]; simp [LetterHandleSetup.pwA]
  have hi2 : ch.W4.i₂ = su.offY 1 + su.qwA 1 := by
    rw [ch.W4_i₂, su.Ωc_idx_Y hmY]; rfl
  have hoffY1 := su.offY_one
  have hlen := su.Ωc_length
  have hst : ch.W4.steps = su.pwA 0 + su.Ωc.length - (su.offY 1 + su.qwA 1) := by
    rw [LetterChord.steps, hi1, hi2, letterSteps_of_gt (by wr_omega) (by wr_omega)]
  have hidx_lt : su.prep.inG4.idxOf v < su.prep.inG4.length := List.idxOf_lt_length_of_mem hv
  let d := ((su.Yb 1).length - su.qwA 1) + su.prep.inG4.idxOf v
  have hd_pos : 0 < d := by wr_omega
  have hd_lt : d < ch.W4.steps := by wr_omega
  have hsum_lt : ch.W4.i₂ + d < su.Ωc.length := by wr_omega
  refine ⟨d, hd_pos, hd_lt, ?_⟩
  rw [Nat.mod_eq_of_lt hsum_lt, List.getD_eq_getElem _ _ hsum_lt]
  have hget : su.Ωc[ch.W4.i₂ + d]'hsum_lt =
      (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
        su.prep.inG3 ++ su.Yb 1 ++ su.prep.inG4)[ch.W4.i₂ + d]'(by
        rw [← su.Ωc_eq]; exact hsum_lt) := by
    simp only [su.Ωc_eq]
  rw [hget, List.getElem_append_right (by simp only [List.length_append]; wr_omega)]
  have hidx_eq : ch.W4.i₂ + d -
      (su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
        su.prep.inG3 ++ su.Yb 1).length = su.prep.inG4.idxOf v := by
    simp only [List.length_append, hi2, hoffY1, d]; wr_omega
  simp only [hidx_eq, List.getElem_idxOf]

/-- Every vertex of `su.prep.inG4` is off `ch.W4.nds`. -/
private theorem inG4_not_W4_nds {v : ℕ} (hv : v ∈ su.prep.inG4) : v ∉ ch.W4.nds := by
  intro hnds
  have hvP : v ∈ su.pathW4.verts := ((ch.W4_nds v).mp hnds).1
  have hvΩc : v ∈ su.Ωc := by rw [su.Ωc_eq]; simp [hv]
  have hW4 := su.pathW4_props
  rcases hW4.2.2.2.2.2.2 v hvP (su.mem_Ωc.mp hvΩc) with hf | hl
  · rw [hW4.2.2.1] at hf
    have hx : su.wX 0 su.aS ∈ su.Xb 0 := su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    exact (List.nodup_append.mp hnd).2.2 v (by simp [hf, hx]) v hv rfl
  · rw [hW4.2.2.2.1] at hl
    have hy : su.wY 1 su.aS ∈ su.Yb 1 := su.mem_Yb_of_inY (su.wY_inY 1 su.aS_inner)
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    exact (List.nodup_append.mp hnd).2.2 v (by simp [hl, hy]) v hv rfl

/-- The outer face `letterOuter` of the refined annulus lies on the far (non-kept) side of
`ch.W4`. -/
theorem outer_not_W4_side :
    ¬ onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (letterOuter su.ext.rc su.msA) := by
  have haS := su.aS_val
  have hbS := su.bS_val
  let k_mid : Fin (8 * n) := ⟨su.aS.1 + 1, by wr_omega⟩
  have hk_a : su.aS < k_mid := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_b : k_mid < su.bS := Fin.mk_lt_mk.mpr (by wr_omega)
  have hk_in : 2 ≤ k_mid.1 ∧ k_mid.1 ≤ 8 * n - 3 := by dsimp only [k_mid]; wr_omega
  obtain ⟨hf_lt, hf_Ω, hpre, hU_out, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth 0 (su.ext.sel 0 k_mid))
  let U := (su.radX 0 k_mid).subpath 0 (su.fX 0 k_mid)
  have hpart := T.inner_outer_partition hR su.hCyl arcChoice
    (su.ext.rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR)
      (hN.avoids_center su.gR)))
    (fun h => hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp
      (su.ext.rc.hΓ_eq ▸ h)))
  have hU_path : U.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    letterIsPathIn_mono hU_out (fun v hv => hpart.2.1.1 v hv) (fun e he => (hpart.2.1.2 e he).1)
  have hU_cov : ∀ e ∈ U.edges, ∃ i : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[i].edges := by
    intro e he
    obtain ⟨i, hi, _⟩ := su.ext.rc.houterCells_cov e (letterPath_edge_mem hU_out e he)
    exact ⟨i, hi⟩
  have hU_miss_ν : ∀ v ∈ U.verts, v ∉ ch.W4.ν := by
    intro v hv hvν
    obtain ⟨t, -, ht_le, ht_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf_lt v).mp hv
    rw [ch.W4_ν] at hvν
    simp only [List.mem_append, List.mem_singleton] at hvν
    rcases hvν with (h1 | hmid) | ((hY | hG4) | hXt)
    · have hw0 : (su.Xb 0).getD (su.pwA 0) 0 = su.wX 0 su.aS :=
        LetterHandleSetup.getD_idxOf (su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner))
      rw [hw0] at h1
      have hv_aS : su.wX 0 su.aS ∈ (su.radX 0 su.aS).verts := List.getElem_mem _
      have hne : su.ext.sel 0 k_mid ≠ su.ext.sel 0 su.aS := fun h =>
        ne_of_gt hk_a ((su.ext.hsel_mono 0).injective h)
      exact Set.disjoint_left.mp (su.disj_XX (Or.inr hne)) (List.getElem_mem ht_lt) (h1 ▸ hv_aS)
    · have hvP : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.pathW4.verts :=
        ((ch.W4_nds _).mp (ch.W4.mem_nds_of_mid hmid)).1
      rcases (su.pathW4_props.2.2.2.2.1 _).mp hvP with hX | hW | hY
      · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
          (le_of_lt (su.ax_lt_fX (letterEx n) 0 su.aS)) (su.fX_lt 0 su.aS) _).mp hX
        have hne : su.ext.sel 0 k_mid ≠ su.ext.sel 0 su.aS := fun h =>
          ne_of_gt hk_a ((su.ext.hsel_mono 0).injective h)
        exact Set.disjoint_left.mp (su.disj_XX (Or.inr hne)) (List.getElem_mem ht_lt)
          (hq_eq ▸ List.getElem_mem hq_lt)
      · have hv_D : (su.radX 0 k_mid).verts[t]'ht_lt ∈ (su.cyc.D (letterEx n)).verts :=
          (su.cyc.hD_verts (letterEx n) _).mpr (Or.inr ⟨su.cyc.arc4 (letterEx n), by simp, hW⟩)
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
        exact Set.disjoint_left.mp (su.cyc.hfull_miss (letterEx n) 0 k_mid hk_a hk_b) hv_mid hv_D
      · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
          (le_of_lt (su.ay_lt_fY (letterEx n) 1 su.aS)) (su.fY_lt 1 su.aS) _).mp hY
        exact Set.disjoint_left.mp (su.disj_XY 0 1 _ _) (List.getElem_mem ht_lt)
          (hq_eq ▸ List.getElem_mem hq_lt)
    · have hvY : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Yb 1 := List.mem_of_mem_drop hY
      have hteq : t = su.fX 0 k_mid := by
        rcases lt_or_eq_of_le ht_le with hlt | h
        · exact (hpre t hlt (su.Yb_Ω hvY)).elim
        · exact h
      have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := by
        subst hteq; exact su.mem_Xb_of_inX (su.wX_inX 0 hk_in)
      have hnd := su.Ωc_nodup
      rw [su.Ωc_eq] at hnd
      have hnd2 : ((su.Xb 0 ++ su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++
          su.prep.inG3) ++ (su.Yb 1 ++ su.prep.inG4)).Nodup := by
        simpa only [List.append_assoc] using hnd
      exact (List.nodup_append.mp hnd2).2.2 _ (by simp [hvX]) _ (List.mem_append_left _ hvY) rfl
    · have hvΩ : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.ext.rc.Ω_g :=
        su.mem_Ωc.mp (by rw [su.Ωc_eq]; exact List.mem_append_right _ hG4)
      have hteq : t = su.fX 0 k_mid := by
        rcases lt_or_eq_of_le ht_le with hlt | h
        · exact (hpre t hlt hvΩ).elim
        · exact h
      have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := by
        subst hteq; exact su.mem_Xb_of_inX (su.wX_inX 0 hk_in)
      have hnd := su.Ωc_nodup
      rw [su.Ωc_eq] at hnd
      exact (List.nodup_append.mp hnd).2.2 _
        (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hvX))))))
        _ hG4 rfl
    · have hvX : (su.radX 0 k_mid).verts[t]'ht_lt ∈ su.Xb 0 := List.mem_of_mem_take hXt
      have hteq : t = su.fX 0 k_mid := by
        rcases lt_or_eq_of_le ht_le with hlt | h
        · exact (hpre t hlt (su.Xb_Ω hvX)).elim
        · exact h
      have hord : su.pwA 0 < (su.Xb 0).idxOf (su.wX 0 k_mid) :=
        su.X_order su.aS_inner.1 hk_a hk_in.2 (su.wX_mem_pre 0 su.aS) (su.wX_Ω 0 su.aS)
          (su.wX_mem_pre 0 k_mid) (su.wX_Ω 0 k_mid)
      have hXt' : su.wX 0 k_mid ∈ (su.Xb 0).take (su.pwA 0) := by subst hteq; exact hXt
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hXt'
      have hp_lt : p < su.pwA 0 := by simp only [List.length_take] at hp; wr_omega
      have hget : (su.Xb 0)[p]'(by have := su.ends_pos 0; wr_omega) = su.wX 0 k_mid := by
        simpa only [List.getElem_take] using hpeq
      have hidx : (su.Xb 0).idxOf (su.wX 0 k_mid) = p := by
        rw [← hget]
        exact List.Nodup.idxOf_getElem (su.Xb_nodup 0) p (by have := su.ends_pos 0; wr_omega)
      wr_omega
  have hU_first_site : U.first ∈ S.sites := by
    have hfirst : U.first = (su.radX 0 k_mid).first := by
      dsimp only [U]
      rw [Path.subpath_first (Nat.zero_le _) (su.fX_lt 0 k_mid)]
      exact (letterPath_first_eq (by have := su.fX_lt 0 k_mid; wr_omega)).symm
    rw [hfirst]
    exact (su.hX_orth 0 (su.ext.sel 0 k_mid)).1.2.1
  have hU_last_Ωc : U.last ∈ su.Ωc := by
    dsimp only [U]
    rw [Path.subpath_last (Nat.zero_le _) (su.fX_lt 0 k_mid)]
    exact su.mem_Ωc.mpr (su.wX_Ω 0 k_mid)
  exact letterOuter_not_chord_side su.ext.rc su.msA ch.W4 su.hole_labs
    hU_path hU_cov hU_miss_ν hU_first_site hU_last_Ωc

/-- **Core kept-side tracing lemma.** Let `t₀ < su.cyc.fg k` be an annulus node on `radG k` such
that all strictly intermediate vertices `(radG k)[t]` (`t₀ < t < su.cyc.fg k`) miss `ch.W4.ν`.
Then:
1. `(radG k)[t₀]` is a node of `ch.W4.piece`;
2. every edge of `(radG k).subpath t₀ (su.cyc.fg k)` belongs to an outer-annulus cell whose two
   faces lie on the kept side of `ch.W4`. -/
theorem trace_subpath_kept_W4 (k : Fin g) {t₀ : ℕ} (ht₀ : t₀ < su.cyc.fg k)
    (ht₀_node : su.msA.M'.IsNode ((radG k).verts[t₀]'(lt_trans ht₀ (su.cyc.hfg k))))
    (hmiss : ∀ t (ht : t < su.cyc.fg k), t₀ < t →
      (radG k).verts[t]'(lt_trans ht (su.cyc.hfg k)) ∉ ch.W4.ν) :
    ch.W4.piece.IsNode ((radG k).verts[t₀]'(lt_trans ht₀ (su.cyc.hfg k))) ∧
    ∀ e ∈ ((radG k).subpath t₀ (su.cyc.fg k)).edges,
      ∃ i : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[i].edges ∧
        onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs i).faceA ∧
        onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs i).faceB := by
  have hfg := su.cyc.hfg k
  have hC := letterAnnulus_cells su.ext.rc su.msA
  obtain ⟨hΩ_fg, -, -, hPout, -⟩ := su.cyc.hG_trim k
  have hinG4 : (radG k).verts[su.cyc.fg k]'hfg ∈ su.prep.inG4 :=
    su.prep.hG_mem_inG4 k _ (List.getElem_mem hfg) hΩ_fg
  exact letter_trace_subpath_kept su.ext.rc su.msA ch.W4
    (su.msA.M'.toMap.sameFace_faceStep_iterate _ _) su.hole_labs
    hfg (su.hG_orth k).1.1 (su.mem_Ωc.mpr hΩ_fg)
    (inG4_arc_pos su ch hinG4) (inG4_not_W4_nds su ch hinG4)
    ht₀ ht₀_node hmiss fun e he_sub =>
      hC.2.2.2.2 e (letterPath_edge_mem hPout e (letterSubpath_edges_mono
        (Nat.zero_le _) (le_of_lt ht₀) (by have := (su.hG_orth k).1.1.2.2.1; wr_omega) e he_sub))

end

end Side

end HandleRays

end MinorDecomp
