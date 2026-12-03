module

public import MinorDecomp.Nest.LetterHandleRaysSide
import MinorDecomp.Nest.Lemma107LetterHandleCells
import MinorDecomp.Nest.Lemma107LetterFar
import MinorDecomp.Nest.PlanarGapRadials

/-!
# Join-node existence, equivalence, and cell coverage for handle gap radial paths

Supports the proof of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
for a handle band (`MinorDecomp/Nest/Lemma107LetterHandleInput.lean`).

Using `HandleRays.trace_subpath_kept_W4` and `HandleRays.outer_not_W4_side` from
`LetterHandleRaysSide.lean`, this file proves:
1. `Q_miss_W4_ν`: from its contact with `C (g + 3n + 2)` to strictly before `su.cyc.fg k`,
   `radG k` misses `ch.W4.ν`.
2. `sph_node_iff_out`: at any contact of `radG k` with `sph.D (BandSphere.top n)` before
   `su.cyc.fg k`, `sph.M.IsNode` coincides with `su.ext.rc.M_out.IsNode`.
3. `ray_cells`: for any node `j ≤ su.cyc.fg k` of `sph.M` on `sph.D (BandSphere.top n)`, every
   edge of `(radG k).subpath j (su.cyc.fg k)` lies in a cell of `sph.cells`.
4. `exists_sph_node_on_top`: `radG k` meets `sph.D (BandSphere.top n)` at some node of `sph.M`
   strictly before `su.cyc.fg k`.
-/

namespace MinorDecomp

namespace HandleRays

section Join

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
  (ch : su.Chords)

/-- Every vertex of `radG k` at or after its contact with `C (g + 3n + 2)` and strictly before
`su.cyc.fg k` misses `ch.W4.ν`. -/
private theorem Q_miss_W4_ν (k : Fin g) {j₀ : ℕ} (hj₀ : j₀ < su.cyc.fg k)
    (hj₀_C : (radG k).verts[j₀]'(lt_trans hj₀ (su.cyc.hfg k)) ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)
    {t : ℕ} (ht_ge : j₀ ≤ t) (ht_lt : t < su.cyc.fg k) :
    (radG k).verts[t]'(lt_trans ht_lt (su.cyc.hfg k)) ∉ ch.W4.ν := by
  have hfg := su.cyc.hfg k
  have ht_vlt : t < (radG k).verts.length := lt_trans ht_lt hfg
  have hnotΩ : (radG k).verts[t]'ht_vlt ∉ su.ext.rc.Ω_g := (su.cyc.hG_trim k).2.2.1 t ht_lt
  let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
    have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
  let r₃ : Fin s := su.ring (letterEx n)
  have hr23 : r₂ < r₃ := Fin.mk_lt_mk.mpr (by
    dsimp only [r₂, r₃, LetterHandleSetup.ring, BandSphere.top, letterEx]; wr_omega)
  obtain ⟨a₀_2, _, _, a₁_3, _, hlt23, _, _, hV2, hV3, _, _⟩ :=
    T.lemma_10_3_part2_prefix hR su.hCyl arcChoice hs hN (su.hG_orth k) hr23
  have ha02_le : a₀_2 ≤ j₀ := ((hV2 ⟨j₀, lt_trans hj₀ hfg⟩).mp hj₀_C).1
  have hnotC3 : (radG k).verts[t]'ht_vlt ∉ (C r₃).verts := fun hC3 => by
    have hle := ((hV3 ⟨t, ht_vlt⟩).mp hC3).2
    dsimp only at hle
    wr_omega
  intro hvν
  rw [ch.W4_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hY | hG4) | hXt)
  · have hget : (su.Xb 0).getD (su.pwA 0) 0 = su.wX 0 su.aS :=
      LetterHandleSetup.getD_idxOf (su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner))
    exact hnotΩ (h1 ▸ hget ▸ su.wX_Ω 0 su.aS)
  · have hvP : (radG k).verts[t]'ht_vlt ∈ su.pathW4.verts :=
      ((ch.W4_nds _).mp (ch.W4.mem_nds_of_mid hmid)).1
    rcases (su.pathW4_props.2.2.2.2.1 _).mp hvP with hX | hW | hY
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) 0 su.aS)) (su.fX_lt 0 su.aS) _).mp hX
      have hdisj := su.allRad_disj ((0 : Fin 2).1 * mP + (su.ext.sel 0 su.aS).1) (4 * mP + k.1)
        (by have := (su.ext.sel 0 su.aS).2; wr_omega)
        (by have := k.2; wr_omega)
        (by have := (su.ext.sel 0 su.aS).2; wr_omega)
      rw [letterHandleAll_X, letterHandleAll_G] at hdisj
      exact Set.disjoint_left.mp hdisj (hq_eq ▸ List.getElem_mem hq_lt) (List.getElem_mem ht_vlt)
    · exact hnotC3 ((su.arc_props (su.cyc.arc4 (letterEx n)) (by simp)).2.2.1 _ hW)
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) 1 su.aS)) (su.fY_lt 1 su.aS) _).mp hY
      have hdisj := su.allRad_disj ((2 + (1 : Fin 2).1) * mP + (mP - 1 - (su.ext.sel 1 su.aS).1))
        (4 * mP + k.1)
        (by have := (su.ext.sel 1 su.aS).2; wr_omega)
        (by have := k.2; wr_omega)
        (by have := (su.ext.sel 1 su.aS).2; wr_omega)
      rw [letterHandleAll_Y, letterHandleAll_G] at hdisj
      exact Set.disjoint_left.mp hdisj (hq_eq ▸ List.getElem_mem hq_lt) (List.getElem_mem ht_vlt)
  · exact hnotΩ (su.Yb_Ω (List.mem_of_mem_drop hY))
  · exact hnotΩ (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hG4]))
  · exact hnotΩ (su.Xb_Ω (List.mem_of_mem_take hXt))

public section

/-- On `radG k` at any contact with `sph.D (BandSphere.top n)` before `su.cyc.fg k`, the nodes
of `sph.M`, `su.msA.M'`, and `su.ext.rc.M_out` coincide. -/
theorem sph_node_iff_out (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) {j : ℕ} (hj : j ≤ su.cyc.fg k)
    (hj_D : (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts) :
    sph.M.IsNode ((radG k).verts.getD j 0) ↔
      su.ext.rc.M_out.IsNode ((radG k).verts.getD j 0) := by
  have hfg := su.cyc.hfg k
  have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
  have hj_C : (radG k).verts.getD j 0 ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts :=
    ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
  have hj_strict : j < su.cyc.fg k := (contacts su sph hD k (BandSphere.top n)).2 j hj_lt hj_C
  rw [List.getD_eq_getElem _ _ hj_lt] at hj_C ⊢
  have hA_iff := (letterAnnulus_props su.ext.rc su.msA).2.2.2.1
  rw [← hA_iff]
  have hv_out : (radG k).verts[j]'hj_lt ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
    (su.cyc.hG_trim k).2.2.2.1.2.2.2.1 _
      ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
  constructor
  · intro hsph
    obtain ⟨i, hi⟩ := (sph_isNode_iff X sph hsM hsft hscs _).mp hsph
    fin_cases i
    · exact ch.W1.node_of_piece hi
    · exfalso
      have hv_in := (su.MR_in ((ch.S1 1).node_of_piece hi)).1.isIn.inner
      exact (su.cyc.hG_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
    · exact ch.W4.node_of_piece hi
    · exfalso
      have hv_in := (su.MR_in ((ch.S1 0).node_of_piece hi)).1.isIn.inner
      exact (su.cyc.hG_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
    · exact ch.W3.node_of_piece hi
    · exfalso
      have hv_in := (su.MR_in ((ch.S2 1).node_of_piece hi)).1.isIn.inner
      exact (su.cyc.hG_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
    · exact ch.W2.node_of_piece hi
    · exfalso
      have hv_in := (su.MR_in ((ch.S2 0).node_of_piece hi)).1.isIn.inner
      exact (su.cyc.hG_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
  · intro hann
    have hW4 := (trace_subpath_kept_W4 su ch k hj_strict hann
      (fun t ht hgt => Q_miss_W4_ν su ch k hj_strict hj_C (le_of_lt hgt) ht)).1
    exact (sph_isNode_iff X sph hsM hsft hscs _).mpr ⟨⟨2, by decide⟩, hW4⟩

/-- For any node `j ≤ su.cyc.fg k` of `sph.M` on `sph.D (BandSphere.top n)`, every edge of
`(radG k).subpath j (su.cyc.fg k)` lies in a cell of `sph.cells`. -/
theorem ray_cells (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) {j : ℕ} (hj : j ≤ su.cyc.fg k)
    (hj_D : (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (hj_node : sph.M.IsNode ((radG k).verts.getD j 0)) :
    ∀ e ∈ ((radG k).subpath j (su.cyc.fg k)).edges,
      ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges := by
  have hfg := su.cyc.hfg k
  have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
  have hj_C : (radG k).verts.getD j 0 ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts :=
    ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
  have hj_strict : j < su.cyc.fg k := (contacts su sph hD k (BandSphere.top n)).2 j hj_lt hj_C
  have hj_ann : su.msA.M'.IsNode ((radG k).verts[j]'(lt_trans hj_strict hfg)) := by
    rw [← List.getD_eq_getElem _ _ hj_lt]
    exact (letterAnnulus_props su.ext.rc su.msA).2.2.2.1 _ |>.mpr
      ((sph_node_iff_out su ch X sph hsM hsft hscs hD k hj hj_D).mp hj_node)
  rw [List.getD_eq_getElem _ _ hj_lt] at hj_C
  have hkept := (trace_subpath_kept_W4 su ch k hj_strict hj_ann
    (fun t ht hgt => Q_miss_W4_ν su ch k hj_strict hj_C (le_of_lt hgt) ht)).2
  intro e he
  obtain ⟨i, hei, hfA, hfB⟩ := hkept e he
  obtain ⟨t, ht_eq⟩ := keptW4_mem_sph X sph hsM hsft hscs i ⟨hfA, hfB⟩
  exact ⟨t, ht_eq ▸ hei⟩

/-- Existence of a node of `sph.M` on `radG k ∩ sph.D (BandSphere.top n)` strictly before
`su.cyc.fg k`. -/
theorem exists_sph_node_on_top (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts)
    (k : Fin g) :
    ∃ j < su.cyc.fg k,
      (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((radG k).verts.getD j 0) := by
  classical
  have hfg := su.cyc.hfg k
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  obtain ⟨hΩ_fg, -, hpre_fg, hPout, -⟩ := su.cyc.hG_trim k
  have hinG4 : (radG k).verts[su.cyc.fg k]'hfg ∈ su.prep.inG4 :=
    su.prep.hG_mem_inG4 k _ (List.getElem_mem hfg) hΩ_fg
  obtain ⟨d, hd0, hd_lt, hd_eq⟩ := inG4_arc_pos su ch hinG4
  let Pout := (radG k).subpath 0 (su.cyc.fg k)
  let Prev := Pout.reverse
  have hfg_pos : 0 < su.cyc.fg k := by
    by_contra h0
    have hfg0 : su.cyc.fg k = 0 := by wr_omega
    have hfirst_eq : (radG k).first = (radG k).verts[su.cyc.fg k]'hfg := by
      rw [letterPath_first_eq (by wr_omega)]; simp [hfg0]
    have hsite : (radG k).verts[su.cyc.fg k]'hfg ∈ S.sites :=
      hfirst_eq ▸ (su.hG_orth k).1.2.1
    obtain ⟨ro, hro, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp hsite
    let zo := su.msA.M'.faceStep^[poso ⟨io, hio⟩] ro
    have hzo_f : su.msA.M'.SameFace (letterOuter su.ext.rc su.msA) zo :=
      hro.trans (su.msA.M'.toMap.sameFace_faceStep_iterate ro _)
    have hzo_lab : su.msA.M'.lab zo = some (su.Ωc.getD ((ch.W4.i₂ + d) % su.Ωc.length) 0) :=
      (hlabo ⟨io, hio⟩).trans (congrArg some (hio_eq.trans hd_eq.symm))
    have hzo_not_fa : ¬ su.msA.M'.SameFace su.fa zo := fun h =>
      hA.2.2.2.2.2.2.2 (((su.msA.M'.toMap.sameFace_faceStep_iterate _ _).trans h).trans hzo_f.symm)
    have hzo_side := ch.W4.corner_side d hd0 hd_lt hzo_lab hzo_not_fa
    exact outer_not_W4_side su ch
      (Relation.EqvGen.trans _ _ _ (LetterChord.sameFaceSide_of_sameFace hzo_f) hzo_side)
  have hPout_path : Pout.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn (su.hG_orth k).1.1 (Nat.zero_le _) hfg
  have hPrev_path : Prev.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hPout_path
  have hPout_vlen : Pout.verts.length = su.cyc.fg k + 1 := by
    simpa using Path.subpath_verts_length (radG k) 0 (su.cyc.fg k)
  have hPrev_vlen : Prev.verts.length = su.cyc.fg k + 1 := by
    simp [Prev, Path.reverse, hPout_vlen]
  have hPrev_len : 2 ≤ Prev.verts.length := by wr_omega
  have hPrev_first : Prev.first = (radG k).verts[su.cyc.fg k]'hfg := by
    rw [Path.reverse_first hPout_path.1, Path.subpath_last (Nat.zero_le _) hfg]
  have hPrev_last : Prev.last = (radG k).first := by
    rw [Path.reverse_last hPout_path.1, Path.subpath_first (Nat.zero_le _) hfg]
    exact (letterPath_first_eq (by wr_omega)).symm
  have hPrev_first_n : su.msA.M'.IsNode Prev.first := by
    rw [hPrev_first]
    have hm : some ((radG k).verts[su.cyc.fg k]'hfg) ∈ su.msA.M'.toNodeMap.faceLabs su.fa := by
      rw [su.hole_labs]; exact List.mem_map_of_mem (su.mem_Ωc.mpr hΩ_fg)
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨z, -, hlab⟩ := hm; exact ⟨z, hlab⟩
  have hPrev_last_n : su.msA.M'.IsNode Prev.last := by
    rw [hPrev_last]
    obtain ⟨ro, _, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp (su.hG_orth k).1.2.1
    exact ⟨_, (hlabo ⟨io, hio⟩).trans (congrArg some hio_eq)⟩
  have hPrev_edges : ∀ e ∈ Prev.edges, ∃ c ∈ su.ext.rc.outerCells, e ∈ c.edges := fun e he =>
    hC.2.2.2.2 e (letterPath_edge_mem hPout e (List.mem_reverse.mp he))
  obtain ⟨Ψ, nds, hΨ_pos, hnds_len, hnds_nd, hhead, hlast, hnds_iff, hΨ_props, _, _, _,
      hΨ_link, _, _⟩ :=
    traceSimplePath_in_cells hA.1 su.msA.refs hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
      su.msA.chords_disjoint hPrev_path hPrev_len hPrev_first_n hPrev_last_n hPrev_edges
  have hnds0 : nds[0]'(by wr_omega) = (radG k).verts[su.cyc.fg k]'hfg := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hhead
    exact (Option.some.inj hhead).trans hPrev_first
  have hndsL : nds[Ψ.length]'(by wr_omega) = (radG k).first := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hlast
    have hidx : nds[nds.length - 1]'(by wr_omega) = nds[Ψ.length]'(by wr_omega) := by congr 1; wr_omega
    exact (hidx.symm.trans (Option.some.inj hlast)).trans hPrev_last
  -- Some `m < Ψ.length` has `nds[m + 1] ∈ ch.W4.ν`; otherwise `letterOuter` is on `ch.W4.side`.
  have hex_hit : ∃ (m : ℕ) (_hm : m < Ψ.length), nds[m + 1]'(by wr_omega) ∈ ch.W4.ν := by
    by_contra hnone
    push Not at hnone
    have hΨ_side : ∀ c ∈ Ψ, onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side c := by
      let f0 : Fin Ψ.length := ⟨0, hΨ_pos⟩
      have h0_eq : Ψ[0]'hΨ_pos = Ψ[f0] := rfl
      apply ch.W4.path_side d hd0 hd_lt hΨ_pos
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
      · intro m hm; exact hΨ_link ⟨m, by wr_omega⟩ hm
      · intro m hm; exact ⟨nds[m + 1]'(by wr_omega), (hΨ_props ⟨m, by wr_omega⟩).2.1, hnone m (by wr_omega)⟩
    have hlast_not_ν : (radG k).first ∉ ch.W4.ν := by
      have h := hnone (Ψ.length - 1) (by wr_omega)
      have hidx : nds[Ψ.length - 1 + 1]'(by wr_omega) = (radG k).first := by
        convert hndsL using 2; wr_omega
      exact hidx ▸ h
    have hlast_side : onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side
        (su.msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) :=
      Relation.EqvGen.trans _ _ _
        (LetterChord.sameFaceSide_of_sameFace (su.msA.M'.toMap.sameFace_t0 _).symm)
        (hΨ_side _ (List.getElem_mem _))
    have hlast_lab : su.msA.M'.lab (su.msA.M'.t0 (Ψ[Ψ.length - 1]'(by wr_omega))) =
        some (radG k).first := by
      have h := (hΨ_props ⟨Ψ.length - 1, by wr_omega⟩).2.1
      dsimp only at h
      have hidx : nds[Ψ.length - 1 + 1]'(by wr_omega) = (radG k).first := by
        convert hndsL using 2; wr_omega
      exact h.trans (congrArg some hidx)
    have hfirst_piece : ch.W4.piece.IsNode (radG k).first := ch.W4.node_of hlast_side hlast_lab
    obtain ⟨ro, hro, poso, _, _, hlabo⟩ := hA.2.2.2.2.2.2.1
    obtain ⟨io, hio, hio_eq⟩ := List.mem_iff_getElem.mp (su.hG_orth k).1.2.1
    let zo := su.msA.M'.faceStep^[poso ⟨io, hio⟩] ro
    have hzo_side := ch.W4.node_off hfirst_piece hlast_not_ν
      ((hlabo ⟨io, hio⟩).trans (congrArg some hio_eq))
    have hzo_f : su.msA.M'.SameFace (letterOuter su.ext.rc su.msA) zo :=
      hro.trans (su.msA.M'.toMap.sameFace_faceStep_iterate ro _)
    exact outer_not_W4_side su ch
      (Relation.EqvGen.trans _ _ _ (LetterChord.sameFaceSide_of_sameFace hzo_f) hzo_side)
  -- Take the largest `t₀ < su.cyc.fg k` with `(radG k)[t₀] ∈ ch.W4.ν`.
  let hitSet := (Finset.range (su.cyc.fg k)).filter fun t =>
    ∃ ht : t < su.cyc.fg k, (radG k).verts[t]'(lt_trans ht hfg) ∈ ch.W4.ν
  have hhit_ne : hitSet.Nonempty := by
    obtain ⟨m, hm, hm_ν⟩ := hex_hit
    have hv_sub : nds[m + 1]'(by wr_omega) ∈ Pout.verts :=
      List.mem_reverse.mp ((hnds_iff _).mp (List.getElem_mem _)).1
    obtain ⟨t, -, ht_le, ht_lt, hteq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mp hv_sub
    have ht_ne : t ≠ su.cyc.fg k := by
      rintro rfl
      have h1 : nds[m + 1]'(by wr_omega) = nds[0]'(by wr_omega) := hteq.symm.trans hnds0.symm
      have := (List.Nodup.getElem_inj_iff hnds_nd).mp h1
      wr_omega
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), by wr_omega, hteq ▸ hm_ν⟩⟩
  let t₀ := hitSet.max' hhit_ne
  have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem hitSet hhit_ne)
  have ht₀_lt : t₀ < su.cyc.fg k := Finset.mem_range.mp ht₀_mem.1
  have ht₀_ν : (radG k).verts[t₀]'(lt_trans ht₀_lt hfg) ∈ ch.W4.ν := ht₀_mem.2.2
  have ht₀_max : ∀ t (ht : t < su.cyc.fg k), t₀ < t →
      (radG k).verts[t]'(lt_trans ht hfg) ∉ ch.W4.ν := by
    intro t ht hgt hvν
    have hle := Finset.le_max' hitSet t (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, ht, hvν⟩)
    wr_omega
  have ht₀_mid : (radG k).verts[t₀]'(lt_trans ht₀_lt hfg) ∈ ch.W4.mid := by
    have hnotΩ := hpre_fg t₀ ht₀_lt
    have hν := ht₀_ν
    rw [ch.W4_ν] at hν
    simp only [List.mem_append, List.mem_singleton] at hν
    rcases hν with (h1 | hmid) | ((hY | hG4) | hXt)
    · have hget : (su.Xb 0).getD (su.pwA 0) 0 = su.wX 0 su.aS :=
        LetterHandleSetup.getD_idxOf (su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner))
      exact (hnotΩ (h1 ▸ hget ▸ su.wX_Ω 0 su.aS)).elim
    · exact hmid
    · exact (hnotΩ (su.Yb_Ω (List.mem_of_mem_drop hY))).elim
    · exact (hnotΩ (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hG4]))).elim
    · exact (hnotΩ (su.Xb_Ω (List.mem_of_mem_take hXt))).elim
  have ht₀_ann : su.msA.M'.IsNode ((radG k).verts[t₀]'(lt_trans ht₀_lt hfg)) :=
    ch.W4.src_node_of_ν ht₀_ν
  have hkept := (trace_subpath_kept_W4 su ch k ht₀_lt ht₀_ann ht₀_max).2
  -- Apply `path_hits_cycle_of_sep` on `sph` to `Pseg := (radG k).subpath t₀ (su.cyc.fg k)`.
  let Pseg := (radG k).subpath t₀ (su.cyc.fg k)
  have hPseg_path : Pseg.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.subpath_isPathIn (su.hG_orth k).1.1 (le_of_lt ht₀_lt) hfg
  have hPseg_cov : ∀ e ∈ Pseg.edges, ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges := by
    intro e he
    obtain ⟨i, hei, hfA, hfB⟩ := hkept e he
    obtain ⟨t, ht_eq⟩ := keptW4_mem_sph X sph hsM hsft hscs i ⟨hfA, hfB⟩
    exact ⟨t, ht_eq ▸ hei⟩
  obtain ⟨zs, hzs_f, hzs_lab⟩ := fOut_lab_of_W4_mid X sph hsM hsft hscs ht₀_mid
  obtain ⟨ze, hze_f, hze_lab⟩ := fOpen_lab_of_inG4 sph hports hinG4
  have hPseg_first : Pseg.first = (radG k).verts[t₀]'(lt_trans ht₀_lt hfg) :=
    Path.subpath_first (le_of_lt ht₀_lt) hfg
  have hPseg_last : Pseg.last = (radG k).verts[su.cyc.fg k]'hfg :=
    Path.subpath_last (le_of_lt ht₀_lt) hfg
  have hsep : ¬ sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) sph.fOut sph.fOpen := fun h =>
    sph.Γ_sep (BandSphere.top n) (Relation.EqvGen.symm _ _ h)
  obtain ⟨idx, c_top, hc_top, hlc_top⟩ := path_hits_cycle_of_sep sph.valid sph.refs
    sph.cell_edges sph.cell_edisj sph.cell_np sph.cell_sh sph.cell_chords
    (sph.Γ_cyc (BandSphere.top n))
    (fun c hc => let ⟨⟨v, _, hl⟩, _⟩ := sph.Γ_lab (BandSphere.top n) c hc; ⟨v, hl⟩)
    hsep hPseg_path hPseg_cov hzs_f (hzs_lab.trans (congrArg some hPseg_first.symm))
    hze_f (hze_lab.trans (congrArg some hPseg_last.symm))
  have hPseg_vlen : Pseg.verts.length = su.cyc.fg k - t₀ + 1 :=
    Path.subpath_verts_length (radG k) t₀ (su.cyc.fg k)
  have hget : Pseg.verts[idx] = (radG k).verts[t₀ + idx.1]'(by wr_omega) :=
    Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
  rw [hget] at hlc_top
  obtain ⟨hD_top, hnode_top⟩ := (sph.Γ_nodes (BandSphere.top n) _).mp ⟨c_top, hc_top, hlc_top⟩
  have hj_le : t₀ + idx.1 ≤ su.cyc.fg k := by wr_omega
  have hj_vlt : t₀ + idx.1 < (radG k).verts.length := lt_of_le_of_lt hj_le hfg
  have hj_D_getD : (radG k).verts.getD (t₀ + idx.1) 0 ∈ (sph.D (BandSphere.top n)).verts := by
    rw [List.getD_eq_getElem _ _ hj_vlt]; exact hD_top
  have hj_C := ((contacts su sph hD k (BandSphere.top n)).1 (t₀ + idx.1) hj_le).mp hj_D_getD
  have hj_lt : t₀ + idx.1 < su.cyc.fg k :=
    (contacts su sph hD k (BandSphere.top n)).2 (t₀ + idx.1) hj_vlt hj_C
  refine ⟨t₀ + idx.1, hj_lt, hj_D_getD, ?_⟩
  rw [List.getD_eq_getElem _ _ hj_vlt]; exact hnode_top

end

end Join

end HandleRays

end MinorDecomp
