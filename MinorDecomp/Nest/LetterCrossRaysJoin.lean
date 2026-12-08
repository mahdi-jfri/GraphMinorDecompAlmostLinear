module

public import MinorDecomp.Nest.LetterCrossRaysSide
import MinorDecomp.Nest.LetterRaysSideCommon
import MinorDecomp.Wram.FastArithHook

/-!
# Join-node existence, equivalence, and cell coverage for crosscap gap radial paths

Supports the proof of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
for a crosscap band (`MinorDecomp/Nest/Lemma107LetterRays.lean`).

Using `CrossRays.trace_subpath_kept_W2` and `CrossRays.outer_not_W2_side` from
`LetterCrossRaysSide.lean`, this file proves:
1. `Q_miss_W2_ν`: from its contact with `C (g + 3n + 2)` to strictly before `su.cyc.fg2 k`,
   `radG2 k` misses `ch.W2.ν`.
2. `sph_node_iff_out`: at any contact of `radG2 k` with `sph.D (BandSphere.top n)` before
   `su.cyc.fg2 k`, `sph.M.IsNode` coincides with `su.ext.rc.M_out.IsNode`.
3. `ray_cells`: for any node `j ≤ su.cyc.fg2 k` of `sph.M` on `sph.D (BandSphere.top n)`, every
   edge of `(radG2 k).subpath j (su.cyc.fg2 k)` lies in a cell of `sph.cells`.
4. `exists_sph_node_on_top`: `radG2 k` meets `sph.D (BandSphere.top n)` at some node of `sph.M`
   strictly before `su.cyc.fg2 k`.
-/

namespace MinorDecomp

namespace CrossRays

section Join

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ Fin.elim0 radG2)
  (ch : su.Chords)

/-- Every vertex of `radG2 k` at or after its contact with `C (g + 3n + 2)` and strictly before
`su.cyc.fg2 k` misses `ch.W2.ν`. -/
private theorem Q_miss_W2_ν (k : Fin g2) {j₀ : ℕ} (hj₀ : j₀ < su.cyc.fg2 k)
    (hj₀_C : (radG2 k).verts[j₀]'(lt_trans hj₀ (su.cyc.hfg2 k)) ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)
    {t : ℕ} (ht_ge : j₀ ≤ t) (ht_lt : t < su.cyc.fg2 k) :
    (radG2 k).verts[t]'(lt_trans ht_lt (su.cyc.hfg2 k)) ∉ ch.W2.ν := by
  have hfg := su.cyc.hfg2 k
  have ht_vlt : t < (radG2 k).verts.length := lt_trans ht_lt hfg
  have hnotΩ : (radG2 k).verts[t]'ht_vlt ∉ su.ext.rc.Ω_g := (su.cyc.hG2_trim k).2.2.1 t ht_lt
  let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
    have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
  let r₃ : Fin s := su.ring (letterEx n)
  have hr23 : r₂ < r₃ := Fin.mk_lt_mk.mpr (by
    dsimp only [r₂, r₃, LetterCrossSetup.ring, BandSphere.top, letterEx]; wr_omega)
  obtain ⟨a₀_2, _, _, a₁_3, _, hlt23, _, _, hV2, hV3, _, _⟩ :=
    T.lemma_10_3_part2_prefix hR su.hCyl arcChoice hs hN (su.hG2_orth k) hr23
  have ha02_le : a₀_2 ≤ j₀ := ((hV2 ⟨j₀, lt_trans hj₀ hfg⟩).mp hj₀_C).1
  have hnotC3 : (radG2 k).verts[t]'ht_vlt ∉ (C r₃).verts := fun hC3 => by
    have hle := ((hV3 ⟨t, ht_vlt⟩).mp hC3).2
    dsimp only at hle
    wr_omega
  intro hvν
  rw [ch.W2_ν] at hvν
  simp only [List.mem_append, List.mem_singleton] at hvν
  rcases hvν with (h1 | hmid) | ((hY | hG2) | hXt)
  · exact hnotΩ (h1 ▸ su.wX_Ω su.aS)
  · have hvP : (radG2 k).verts[t]'ht_vlt ∈ su.pathW2.verts :=
      ((ch.W2_nds _).mp (ch.W2.mem_nds_of_mid hmid)).1
    rcases (su.pathW2_props.2.2.2.2.1 _).mp hvP with hX | hW | hY
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ax_lt_fX (letterEx n) su.aS)) (su.fX_lt su.aS) _).mp hX
      have hdisj := su.allRad_disj (su.ext.sel su.aS).1 (mP + 0 + mP + k.1)
        (by wr_omega) (by wr_omega) (by wr_omega)
      rw [letterAllRad_X, letterAllRad_G2] at hdisj
      exact Set.disjoint_left.mp hdisj (hq_eq ▸ List.getElem_mem hq_lt) (List.getElem_mem ht_vlt)
    · exact hnotC3 ((su.cyc.harcW (letterEx n)).2.2.2.2.1 _ hW)
    · obtain ⟨q, -, -, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff
        (le_of_lt (su.ay_lt_fY (letterEx n) su.bS)) (su.fY_lt su.bS) _).mp hY
      have hdisj := su.allRad_disj (mP + 0 + (su.ext.sel su.bS).1) (mP + 0 + mP + k.1)
        (by wr_omega) (by wr_omega) (by wr_omega)
      rw [letterAllRad_Y, letterAllRad_G2] at hdisj
      exact Set.disjoint_left.mp hdisj (hq_eq ▸ List.getElem_mem hq_lt) (List.getElem_mem ht_vlt)
  · exact hnotΩ (su.Yb_Ω (List.mem_of_mem_drop hY))
  · exact hnotΩ (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hG2]))
  · exact hnotΩ (su.Xb_Ω (List.mem_of_mem_take hXt))

public section

/-- On `radG2 k` at any contact with `sph.D (BandSphere.top n)` before `su.cyc.fg2 k`, the nodes
of `sph.M`, `su.msA.M'`, and `su.ext.rc.M_out` coincide. -/
theorem sph_node_iff_out (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g2) {j : ℕ} (hj : j ≤ su.cyc.fg2 k)
    (hj_D : (radG2 k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts) :
    sph.M.IsNode ((radG2 k).verts.getD j 0) ↔
      su.ext.rc.M_out.IsNode ((radG2 k).verts.getD j 0) := by
  have hfg := su.cyc.hfg2 k
  have hj_lt : j < (radG2 k).verts.length := lt_of_le_of_lt hj hfg
  have hj_C : (radG2 k).verts.getD j 0 ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts :=
    ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
  have hj_strict : j < su.cyc.fg2 k := (contacts su sph hD k (BandSphere.top n)).2 j hj_lt hj_C
  rw [List.getD_eq_getElem _ _ hj_lt] at hj_C ⊢
  have hA_iff := (letterAnnulus_props su.ext.rc su.msA).2.2.2.1
  rw [← hA_iff]
  constructor
  · intro hsph
    rcases (sph_isNode_iff X sph hsM hsft hscs _).mp hsph with h1 | h2 | h3 | h4
    · exact ch.W1.node_of_piece h1
    · exfalso
      have hv_in := (su.MR_in (ch.S1.node_of_piece h2)).1.inner
      have hv_out := (su.cyc.hG2_trim k).2.2.2.1.2.2.2.1 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
      exact (su.cyc.hG2_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
    · exact ch.W2.node_of_piece h3
    · exfalso
      have hv_in := (su.MR_in (ch.S2.node_of_piece h4)).1.inner
      have hv_out := (su.cyc.hG2_trim k).2.2.2.1.2.2.2.1 _
        ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
      exact (su.cyc.hG2_trim k).2.2.1 j hj_strict (su.inOut hv_in hv_out)
  · intro hann
    have hW2 := (trace_subpath_kept_W2 su ch k hj_strict hann
      (fun t ht hgt => Q_miss_W2_ν su ch k hj_strict hj_C (le_of_lt hgt) ht)).1
    exact (sph_isNode_iff X sph hsM hsft hscs _).mpr (Or.inr (Or.inr (Or.inl hW2)))

/-- Step 6 (`ray_cells`): for any node `j ≤ su.cyc.fg2 k` of `sph.M` on `sph.D (BandSphere.top n)`,
every edge of `(radG2 k).subpath j (su.cyc.fg2 k)` lies in a cell of `sph.cells`. -/
theorem ray_cells (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g2) {j : ℕ} (hj : j ≤ su.cyc.fg2 k)
    (hj_D : (radG2 k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (hj_node : sph.M.IsNode ((radG2 k).verts.getD j 0)) :
    ∀ e ∈ ((radG2 k).subpath j (su.cyc.fg2 k)).edges,
      ∃ k' : Fin sph.cells.length, e ∈ sph.cells[k'].edges := by
  have hfg := su.cyc.hfg2 k
  have hj_lt : j < (radG2 k).verts.length := lt_of_le_of_lt hj hfg
  have hj_C : (radG2 k).verts.getD j 0 ∈
      (C ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
        have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts :=
    ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
  have hj_strict : j < su.cyc.fg2 k := (contacts su sph hD k (BandSphere.top n)).2 j hj_lt hj_C
  have hj_ann : su.msA.M'.IsNode ((radG2 k).verts[j]'(lt_trans hj_strict hfg)) := by
    rw [← List.getD_eq_getElem _ _ hj_lt]
    exact (letterAnnulus_props su.ext.rc su.msA).2.2.2.1 _ |>.mpr
      ((sph_node_iff_out su ch X sph hsM hsft hscs hD k hj hj_D).mp hj_node)
  rw [List.getD_eq_getElem _ _ hj_lt] at hj_C
  have hkept := (trace_subpath_kept_W2 su ch k hj_strict hj_ann
    (fun t ht hgt => Q_miss_W2_ν su ch k hj_strict hj_C (le_of_lt hgt) ht)).2
  intro e he
  obtain ⟨i, hei, hfA, hfB⟩ := hkept e he
  obtain ⟨t, ht_eq⟩ := keptW2_mem_sph X sph hsM hsft hscs i ⟨hfA, hfB⟩
  exact ⟨t, ht_eq ▸ hei⟩

/-- Existence of a node of `sph.M` on `radG2 k ∩ sph.D (BandSphere.top n)` strictly before
`su.cyc.fg2 k`. -/
theorem exists_sph_node_on_top (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = [su.xR'] ++ su.prep.inG1 ++ [su.y1'] ++ su.Ls ++ [su.x1'] ++
      su.prep.inG2.reverse ++ [su.yR'] ++ su.Rs.reverse)
    (k : Fin g2) :
    ∃ j < su.cyc.fg2 k,
      (radG2 k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts ∧
      sph.M.IsNode ((radG2 k).verts.getD j 0) := by
  have hfg := su.cyc.hfg2 k
  obtain ⟨hΩ_fg, -, hpre_fg, hPout, -⟩ := su.cyc.hG2_trim k
  have hinG2 : (radG2 k).verts[su.cyc.fg2 k]'hfg ∈ su.prep.inG2 :=
    su.prep.hG2_mem_inG2 k _ (List.getElem_mem hfg) hΩ_fg
  exact letter_exists_sph_node_on_top (hn := hn) (hc_room := hc_room) su.ext.rc su.msA ch.W2
    (su.msA.M'.toMap.sameFace_faceStep_iterate _ _) su.hole_labs (outer_not_W2_side su ch) sph
    hfg (su.hG2_orth k).1.1 (su.hG2_orth k).1.2.1 (su.mem_Ωc.mpr hΩ_fg)
    (inG2_arc_pos su ch hinG2) (fun e he => letterPath_edge_mem hPout e he)
    (fun t ht hν => by
      have hnotΩ := hpre_fg t ht
      rw [ch.W2_ν] at hν; simp only [List.mem_append, List.mem_singleton] at hν
      rcases hν with (h1 | hmid) | ((hY | hG2) | hXt)
      · exact (hnotΩ (h1 ▸ su.wX_Ω su.aS)).elim
      · exact hmid
      · exact (hnotΩ (su.Yb_Ω (List.mem_of_mem_drop hY))).elim
      · exact (hnotΩ (su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hG2]))).elim
      · exact (hnotΩ (su.Xb_Ω (List.mem_of_mem_take hXt))).elim)
    (fun ht₀ ht₀_ann ht₀_max => (trace_subpath_kept_W2 su ch k ht₀ ht₀_ann ht₀_max).2)
    (fun i hi => keptW2_mem_sph X sph hsM hsft hscs i hi)
    (fun hv => fOut_lab_of_W2_mid X sph hsM hsft hscs hv)
    (fOpen_lab_of_inG2 sph hports hinG2)
    (contacts su sph hD k (BandSphere.top n))

end

end Join

end CrossRays

end MinorDecomp
