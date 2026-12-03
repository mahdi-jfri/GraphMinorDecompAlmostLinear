module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.Lemma107LetterHandleRingEx
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Nest.PlanarGapRadials

/-!
# Unpacking and direct gap radial path facts for a handle band

Supports the proof of Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
for a handle band (`MinorDecomp/Nest/Lemma107LetterHandleInput.lean`).

This file provides:
1. `HEq`-free unpacking of a `BandSphere` built on `X : ch.PieceRing`: node characterization
   (`sph_isNode_iff`), lifting of kept cells of `ch.W4` into `sph.cells` (`keptW4_mem_sph`), and
   face-incidence of `ch.W4.mid` on `sph.fOut` and `su.prep.inG4` on `sph.fOpen`.
2. Direct proofs of the restriction-level gap radial path properties: `cut_opening`, `contacts`,
   `ray_off`, `gap_order`, `leg_outside`, and `ray_orth`.
-/

namespace MinorDecomp

namespace HandleRays

section Unpack

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  {su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG}
  {ch : su.Chords}

private theorem ring_B_node_in_piece (X : ch.PieceRing) {v : ℕ} (hv : X.B.IsNode v) :
    ∃ i : Fin 8, (ch.handleCh i).piece.IsNode v := by
  have hall : v ∈ ch.labels.all := (X.hB_node v).mp hv
  rcases ch.mem_cut hall with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact ⟨⟨0, by decide⟩, ch.W1.node_of_ν h0⟩
  · exact ⟨⟨1, by decide⟩, (ch.S1 1).node_of_ν h1⟩
  · exact ⟨⟨2, by decide⟩, ch.W4.node_of_ν h2⟩
  · exact ⟨⟨3, by decide⟩, (ch.S1 0).node_of_ν h3⟩
  · exact ⟨⟨4, by decide⟩, ch.W3.node_of_ν h4⟩
  · exact ⟨⟨5, by decide⟩, (ch.S2 1).node_of_ν h5⟩
  · exact ⟨⟨6, by decide⟩, ch.W2.node_of_ν h6⟩
  · exact ⟨⟨7, by decide⟩, (ch.S2 0).node_of_ν h7⟩

private theorem mem_faceLabs_exists_sameFace {M : NodeMap} {f : Fin M.F} {v : ℕ}
    (h : some v ∈ M.faceLabs f) : ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at h
  obtain ⟨z, ⟨i, rfl⟩, hl⟩ := h
  exact ⟨_, M.toMap.sameFace_faceStep_iterate f i.1, hl⟩

private theorem unpack_sph_core (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) :
    (∀ v, sph.M.IsNode v ↔ ∃ i : Fin 8, (ch.handleCh i).piece.IsNode v) ∧
    (∀ k : Fin su.ext.rc.outerCells.length,
      (onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs k).faceA ∧
       onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs k).faceB) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = su.ext.rc.outerCells[k]) ∧
    (∀ v ∈ ch.W4.mid, ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOut z ∧ sph.M.lab z = some v) := by
  cases sph
  dsimp only at hsM hsft hscs
  subst hsM; subst hsft; subst hscs
  dsimp only
  refine ⟨fun v => ?_, fun k hk => ?_, fun v hv => ?_⟩
  · constructor
    · intro hv
      rcases (X.toChordRing.toRing.fin.nodes v).mp hv with hB | ⟨i, _, hp⟩
      · exact ring_B_node_in_piece X hB
      · exact ⟨i, hp⟩
    · rintro ⟨i, hi⟩
      exact (X.toChordRing.toRing.fin.nodes v).mpr (Or.inr ⟨i, i.2, hi⟩)
  · obtain ⟨j, hj⟩ := letterKeptAt_surj ch.W4 su.ext.rc.outerCells su.msA.refs k hk
    have hget : (letterKeptCells ch.W4 su.ext.rc.outerCells su.msA.refs)[j] =
        su.ext.rc.outerCells[k] :=
      (letterKeptCells_getElem ch.W4 su.ext.rc.outerCells su.msA.refs j).trans (by subst hj; rfl)
    have hmem : su.ext.rc.outerCells[k] ∈ X.toChordRing.cells :=
      (mem_letterCells X.toChordRing.keptCells).mpr
        ⟨⟨2, by decide⟩, by
          change su.ext.rc.outerCells[k] ∈ letterKeptCells ch.W4 su.ext.rc.outerCells su.msA.refs
          rw [← hget]
          exact List.getElem_mem _⟩
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨t, ht⟩, hteq⟩
  · apply mem_faceLabs_exists_sameFace
    rw [X.toChordRing.toRing.ft_faceLabs]
    change some v ∈ X.B.faceLabs (X.fs 1)
    rw [X.hfs1]
    refine List.mem_map_of_mem ?_
    have hvO2 : v ∈ ch.labels.inO 2 := by
      simp only [LetterHandleSetup.Chords.labels, letterFin8, LetterHandleSetup.Chords.outerF,
        List.mem_reverse, List.mem_append]
      exact Or.inl (Or.inr hv)
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr hvO2))))))))))

public section

/-- The nodes of `sph.M` are the nodes of the eight chord pieces. -/
theorem sph_isNode_iff (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) (v : ℕ) :
    sph.M.IsNode v ↔ ∃ i : Fin 8, (ch.handleCh i).piece.IsNode v :=
  (unpack_sph_core X sph hsM hsft hscs).1 v

/-- An outer-annulus cell whose two faces lie on the kept side of `ch.W4` appears in `sph.cells`. -/
theorem keptW4_mem_sph (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) (k : Fin su.ext.rc.outerCells.length)
    (hk : onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs k).faceA ∧
      onChosenSide su.msA.M'.toMap ch.W4.C ch.W4.side (su.msA.refs k).faceB) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = su.ext.rc.outerCells[k] :=
  (unpack_sph_core X sph hsM hsft hscs).2.1 k hk

/-- Every inner node of `ch.W4` labels a flag on `sph.fOut`. -/
theorem fOut_lab_of_W4_mid (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) {v : ℕ} (hv : v ∈ ch.W4.mid) :
    ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOut z ∧ sph.M.lab z = some v :=
  (unpack_sph_core X sph hsM hsft hscs).2.2 v hv

/-- Every vertex of `su.prep.inG4` labels a flag on `sph.fOpen`. -/
theorem fOpen_lab_of_inG4 (sph : BandSphere S.graph n) (hports : sph.ports = su.openPorts)
    {v : ℕ} (hv : v ∈ su.prep.inG4) :
    ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOpen z ∧ sph.M.lab z = some v := by
  have hvp : v ∈ sph.ports := by
    rw [hports]
    simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_reverse]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr hv))))))))))
  obtain ⟨r, hr, pos, _, _, hlab⟩ := sph.ports_app
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvp
  exact ⟨sph.M.faceStep^[pos ⟨i, hi⟩] r,
    hr.trans (sph.M.toMap.sameFace_faceStep_iterate r _), hlab ⟨i, hi⟩⟩

end

end Unpack

/-! ## Direct gap radial path properties from the restriction -/

section Direct

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
  (sph : BandSphere S.graph n)

private theorem sublist_dropLast_of_not_last {l a : List ℕ} (hane : a ≠ [])
    (hsub : l.Sublist a) (hnl : a.getLast hane ∉ l) : l.Sublist a.dropLast := by
  have hsp : a.dropLast ++ [a.getLast hane] = a := List.dropLast_append_getLast hane
  rw [← hsp] at hsub
  obtain ⟨l₁, l₂, hl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub
  have hl₂ : l₂ = [] := by
    rcases List.sublist_singleton.mp hs₂ with h | h
    · exact h
    · exfalso; apply hnl; rw [hl, h]; simp
  rw [hl, hl₂, List.append_nil]
  exact hs₁

private theorem firstContact_eq_getElem {Q : Path} {Cy : Cycle}
    {t : ℕ} (ht : t < Q.verts.length) (htC : Q.verts[t]'ht ∈ Cy.verts) :
    let idx := Q.verts.findIdx (fun v => decide (v ∈ Cy.verts))
    idx ≤ t ∧ (∃ hidx : idx < Q.verts.length,
      (firstContactPrefix Q Cy).last = Q.verts[idx]'hidx ∧ Q.verts[idx]'hidx ∈ Cy.verts) := by
  intro idx
  have hle : idx ≤ t := by
    by_contra hlt
    have hnot := List.not_of_lt_findIdx (p := fun v => decide (v ∈ Cy.verts)) (xs := Q.verts)
      (i := t) (by wr_omega)
    simp only [decide_eq_false_iff_not] at hnot
    exact hnot htC
  have hidx_lt : idx < Q.verts.length := lt_of_le_of_lt hle ht
  have hidx_mem : Q.verts[idx]'hidx_lt ∈ Cy.verts := by
    have h := List.findIdx_getElem (p := fun v => decide (v ∈ Cy.verts)) (xs := Q.verts)
      (w := hidx_lt)
    simpa only [decide_eq_true_eq] using h
  refine ⟨hle, hidx_lt, ?_, hidx_mem⟩
  have hlen : (firstContactPrefix Q Cy).verts.length = idx + 1 := by
    unfold firstContactPrefix; simp only [List.length_take]; wr_omega
  rw [letterPath_last_eq (by wr_omega)]
  unfold firstContactPrefix
  simp only [List.getElem_take]
  congr 1; simp only [List.length_take]; wr_omega

private theorem mem_inner_of_side {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Ls φ ∨ v ∈ su.Rs φ) :
    v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  rcases hv with hL | hR'
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hL
    have huP := su.ext.hst_paths φ ⟨1, by wr_omega⟩
    have huv : u ∈ ((su.ext.st φ).rails ⟨1, by wr_omega⟩).verts :=
      ((Path.mem_inner_iff huP.2.1 huP.1 u).mp ((su.prep.rect φ).hL_sub u hu)).1
    exact (su.ext.rc.emb.hv_img _).mpr ⟨u, huP.2.2.2.1 u huv, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hR'
    have huP := su.ext.hst_paths φ ⟨8 * n - 2, by wr_omega⟩
    have huv : u ∈ ((su.ext.st φ).rails ⟨8 * n - 2, by wr_omega⟩).verts :=
      ((Path.mem_inner_iff huP.2.1 huP.1 u).mp ((su.prep.rect φ).hR_sub u hu)).1
    exact (su.ext.rc.emb.hv_img _).mpr ⟨u, huP.2.2.2.1 u huv, rfl⟩

public section

/-- `su.cyc.fg k` is the first contact of `radG k` with `sph.ports`, and it lies on `C_g`. -/
theorem cut_opening (hports : sph.ports = su.openPorts) (k : Fin g) :
    (radG k).verts.getD (su.cyc.fg k) 0 ∈ sph.ports ∧
    (radG k).verts.getD (su.cyc.fg k) 0 ∈
      (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts ∧
    ∀ j < su.cyc.fg k, (radG k).verts.getD j 0 ∉ sph.ports := by
  have hfg := su.cyc.hfg k
  obtain ⟨hΩ, hCg, hpre, hPout, -⟩ := su.cyc.hG_trim k
  rw [List.getD_eq_getElem _ _ hfg]
  have hinG4 : (radG k).verts[su.cyc.fg k]'hfg ∈ su.prep.inG4 :=
    su.prep.hG_mem_inG4 k _ (List.getElem_mem hfg) hΩ
  refine ⟨?_, hCg, ?_⟩
  · rw [hports]
    simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_reverse]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr hinG4))))))))))
  · intro j hj hmem
    have hj_lt : j < (radG k).verts.length := lt_trans hj hfg
    rw [List.getD_eq_getElem _ _ hj_lt] at hmem
    have hnotΩ : (radG k).verts[j]'hj_lt ∉ su.ext.rc.Ω_g := hpre j hj
    have hv_out : (radG k).verts[j]'hj_lt ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
      hPout.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr
        ⟨j, Nat.zero_le _, le_of_lt hj, hj_lt, rfl⟩)
    rw [hports] at hmem
    simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_singleton,
      List.mem_reverse] at hmem
    have hx1Ω : ∀ φ, su.x1' φ ∈ su.ext.rc.Ω_g := fun φ =>
      su.Xb_Ω (φ := φ) (by simp [LetterHandleSetup.Xb])
    have hxRΩ : ∀ φ, su.xR' φ ∈ su.ext.rc.Ω_g := fun φ =>
      su.Xb_Ω (φ := φ) (by simp [LetterHandleSetup.Xb])
    have hy1Ω : ∀ φ, su.y1' φ ∈ su.ext.rc.Ω_g := fun φ =>
      su.Yb_Ω (φ := φ) (by simp [LetterHandleSetup.Yb])
    have hyRΩ : ∀ φ, su.yR' φ ∈ su.ext.rc.Ω_g := fun φ =>
      su.Yb_Ω (φ := φ) (by simp [LetterHandleSetup.Yb])
    have hG1Ω : ∀ x ∈ su.prep.inG1, x ∈ su.ext.rc.Ω_g := fun x hx =>
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hx])
    have hG2Ω : ∀ x ∈ su.prep.inG2, x ∈ su.ext.rc.Ω_g := fun x hx =>
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hx])
    have hG3Ω : ∀ x ∈ su.prep.inG3, x ∈ su.ext.rc.Ω_g := fun x hx =>
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hx])
    have hG4Ω : ∀ x ∈ su.prep.inG4, x ∈ su.ext.rc.Ω_g := fun x hx =>
      su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hx])
    rcases hmem with
      ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact hnotΩ (h ▸ hxRΩ 0)
    · exact hnotΩ (hG1Ω _ h)
    · exact hnotΩ (h ▸ hx1Ω 1)
    · exact hnotΩ (su.inOut (mem_inner_of_side su (Or.inl h)) hv_out)
    · exact hnotΩ (h ▸ hy1Ω 1)
    · exact hnotΩ (hG4Ω _ h)
    · exact hnotΩ (h ▸ hx1Ω 0)
    · exact hnotΩ (su.inOut (mem_inner_of_side su (Or.inl h)) hv_out)
    · exact hnotΩ (h ▸ hy1Ω 0)
    · exact hnotΩ (hG3Ω _ h)
    · exact hnotΩ (h ▸ hyRΩ 1)
    · exact hnotΩ (su.inOut (mem_inner_of_side su (Or.inr h)) hv_out)
    · exact hnotΩ (h ▸ hxRΩ 1)
    · exact hnotΩ (hG2Ω _ h)
    · exact hnotΩ (h ▸ hyRΩ 0)
    · exact hnotΩ (su.inOut (mem_inner_of_side su (Or.inr h)) hv_out)

/-- Up to `su.cyc.fg k`, `radG k` meets `sph.D i` exactly in its contact with `C (g + i + 1)`,
and every contact of `radG k` with `C (g + i + 1)` precedes `su.cyc.fg k`. -/
theorem contacts (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) (i : Fin (3 * n + 2)) :
    (∀ j ≤ su.cyc.fg k, ((radG k).verts.getD j 0 ∈ (sph.D i).verts ↔
      (radG k).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts)) ∧
    ∀ j < (radG k).verts.length,
      (radG k).verts.getD j 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts →
      j < su.cyc.fg k := by
  have hfg := su.cyc.hfg k
  obtain ⟨_, hCg, _, _, hrings⟩ := su.cyc.hG_trim k
  let i3 : Fin (3 * n + 3) := ⟨i.1, by wr_omega⟩
  have hiff := (hrings i3).2
  have hr_eq : (⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩ : Fin s) =
      ⟨c + Wall.lemma106L p + 1 + 1 + i3.1, by
        have := i3.2; have := bandStep_g_room hn hc_room; wr_omega⟩ := by
    ext; dsimp only [i3]; wr_omega
  rw [hD i, hr_eq]
  constructor
  · intro j hj
    have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
    rw [List.getD_eq_getElem _ _ hj_lt]
    have hv_out : (radG k).verts[j]'hj_lt ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts :=
      (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩
    have hv_full : (radG k).verts[j]'hj_lt ∈ (radG k).verts := List.getElem_mem hj_lt
    have h := hiff ((radG k).verts[j]'hj_lt)
    exact ⟨fun hD' => (h.mp ⟨hv_out, hD'⟩).2, fun hC' => (h.mpr ⟨hv_full, hC'⟩).2⟩
  · intro j hj hC
    rw [List.getD_eq_getElem _ _ hj] at hC
    have hv_out : (radG k).verts[j]'hj ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts :=
      ((hiff _).mpr ⟨List.getElem_mem hj, hC⟩).1
    obtain ⟨q, -, hq_le, hq_lt, hq_eq⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mp hv_out
    have hqj : q = j := (List.Nodup.getElem_inj_iff (su.hG_orth k).1.1.2.1).mp hq_eq
    subst hqj
    rcases lt_or_eq_of_le hq_le with hlt | rfl
    · exact hlt
    · exfalso
      have hne : (⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ : Fin s) ≠
          ⟨c + Wall.lemma106L p + 1 + 1 + i3.1, by
            have := i3.2; have := bandStep_g_room hn hc_room; wr_omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; wr_omega
      exact Set.disjoint_left.mp (hN.disjoint _ _ hne) hCg hC

/-- Up to `su.cyc.fg k`, `radG k` avoids the deletions `Z`. -/
theorem ray_off (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u)
    (k : Fin g) (j : ℕ) (hj : j ≤ su.cyc.fg k) :
    (radG k).verts.getD j 0 ∉ Z := by
  intro hvZ
  have hfg := su.cyc.hfg k
  have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
  rw [List.getD_eq_getElem _ _ hj_lt] at hvZ
  obtain ⟨u, hu, heq⟩ := hZ _ hvZ
  have hv_img : (radG k).verts[j]'hj_lt ∈ su.ext.Z_g.image su.ext.rc.emb.vEmb :=
    Finset.mem_image.mpr ⟨u, hu, heq.symm⟩
  have hv_out : (radG k).verts[j]'hj_lt ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts :=
    (su.cyc.hG_trim k).2.2.2.1.2.2.2.1 _ ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr
      ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)
  exact su.prep.hZ1_miss_Og _ hv_img hv_out

/-- The first contacts of the gap radial paths with `sph.D i` appear in order along `sph.D i`. -/
theorem gap_order (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (i : Fin (3 * n + 2)) :
    CyclicSublist (List.ofFn fun k : Fin g => (firstContactPrefix (radG k) (sph.D i)).last)
      (sph.D i).verts := by
  let i3 : Fin (3 * n + 3) := ⟨i.1, by wr_omega⟩
  let w : Fin g → ℕ := fun k => (firstContactPrefix (radG k) (sph.D i)).last
  have hw_props : ∀ k : Fin g,
      w k ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts ∧ w k ∈ (su.cyc.D i3).verts := by
    intro k
    have hfg := su.cyc.hfg k
    have hcont := contacts su sph hD k i
    obtain ⟨a₀, a₁, ha01, ha1_lt, ha_iff, _⟩ := (su.hG_orth k).2
      ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩
    have ha0_lt : a₀ < (radG k).verts.length := lt_of_le_of_lt ha01 ha1_lt
    have ha0_C : (radG k).verts.getD a₀ 0 ∈ (C ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
        have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩).verts := by
      rw [List.getD_eq_getElem _ _ ha0_lt]
      exact (ha_iff ⟨a₀, ha0_lt⟩).mpr ⟨le_refl _, ha01⟩
    have ha0_lt_fg : a₀ < su.cyc.fg k := hcont.2 a₀ ha0_lt ha0_C
    have ha0_D : (radG k).verts[a₀]'ha0_lt ∈ (sph.D i).verts := by
      rw [← List.getD_eq_getElem _ _ ha0_lt]
      exact (hcont.1 a₀ (le_of_lt ha0_lt_fg)).mpr ha0_C
    obtain ⟨hidx_le, hidx_lt, hlast_eq, hidx_D⟩ := firstContact_eq_getElem ha0_lt ha0_D
    refine ⟨?_, by
      change (firstContactPrefix (radG k) (sph.D i)).last ∈ _
      rw [hlast_eq, ← hD i]
      exact hidx_D⟩
    change (firstContactPrefix (radG k) (sph.D i)).last ∈ _
    rw [hlast_eq]
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr
      ⟨_, Nat.zero_le _, le_of_lt (lt_of_le_of_lt hidx_le ha0_lt_fg), hidx_lt, rfl⟩
  have hsub_arc4 : (List.ofFn w).Sublist (su.cyc.arc4 i3).verts := su.cyc.hG_order i3 w hw_props
  have harc4_p := su.cyc.harc i3 (su.cyc.arc4 i3) (by simp)
  have hne_arc4 : (su.cyc.arc4 i3).verts ≠ [] := harc4_p.1.1
  have hlast_not : (su.cyc.arc4 i3).verts.getLast hne_arc4 ∉ List.ofFn w := by
    intro hmem
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hmem
    have hlast_eq : (su.cyc.arc4 i3).verts.getLast hne_arc4 = (su.cyc.arc4 i3).last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne_arc4]
      rfl
    have hradX : w k ∈ (su.radX 0 (letterRailA hn i3)).verts := by
      rw [hk, hlast_eq, (su.cyc.harc4 i3).2]
      exact List.getElem_mem _
    have hradG : w k ∈ (radG k).verts := by
      obtain ⟨q, -, -, hq_lt, hq_eq⟩ :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg k) _).mp (hw_props k).1
      exact hq_eq ▸ List.getElem_mem hq_lt
    have hdisj := su.allRad_disj ((0 : Fin 2).1 * mP + (su.ext.sel 0 (letterRailA hn i3)).1)
      (4 * mP + k.1) (by have := (su.ext.sel 0 (letterRailA hn i3)).2; simp; wr_omega) (by wr_omega)
      (by have := (su.ext.sel 0 (letterRailA hn i3)).2; simp; wr_omega)
    rw [letterHandleAll_X, letterHandleAll_G] at hdisj
    exact Set.disjoint_left.mp hdisj hradX hradG
  have hsub_dl : (List.ofFn w).Sublist (su.cyc.arc4 i3).verts.dropLast :=
    sublist_dropLast_of_not_last hne_arc4 hsub_arc4 hlast_not
  have hsub_D : (List.ofFn w).Sublist (sph.D i).verts := by
    rw [hD i, su.cyc.hD_eq i3]
    unfold gluePathsToCycle
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ((((((hsub_dl.trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  exact ⟨0, by simpa using hsub_D⟩

/-- If `j ≤ su.cyc.fg k` lies on `sph.D (BandSphere.top n)`, then the prefix of `radG k` up to
`j` misses the closed inner graph of `C (g + 3n + 1)`. -/
theorem leg_outside (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) {j : ℕ} (hj : j ≤ su.cyc.fg k)
    (hj_D : (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts) :
    ∀ v ∈ ((radG k).subpath 0 j).verts,
      v ∉ (T.ringClosedInner hR arcChoice hN ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts := by
  have hfg := su.cyc.hfg k
  have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
  let r₁ : Fin s := ⟨c + Wall.lemma106L p + 1 + 3 * n + 1, by
    have := bandStep_g_room hn hc_room; wr_omega⟩
  let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
    have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
  have hr12 : r₁ < r₂ := Fin.mk_lt_mk.mpr (by dsimp only [r₁, r₂, BandSphere.top]; wr_omega)
  have hj_C2 : (radG k).verts[j]'hj_lt ∈ (C r₂).verts := by
    rw [← List.getD_eq_getElem _ _ hj_lt]
    exact ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
  obtain ⟨a₀_1, a₁_1, a₀_2, a₁_2, _, hlt12, _, _, hV1, hV2, hpref, _⟩ :=
    T.lemma_10_3_part2_prefix hR su.hCyl arcChoice hs hN (su.hG_orth k) hr12
  have hj_le : j ≤ a₁_2 := ((hV2 ⟨j, hj_lt⟩).mp hj_C2).2
  intro v hv hmem
  obtain ⟨q, -, hqj, hq_lt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hj_lt v).mp hv
  have hq_le : q ≤ a₁_2 := le_trans hqj hj_le
  rcases hmem with hI | hC1
  · exact (hpref q hq_le).2 hI
  · have hq1 := ((hV1 ⟨q, hq_lt⟩).mp hC1).1
    dsimp only at hq1
    wr_omega

/-- If `j ≤ su.cyc.fg k` lies on `sph.D (BandSphere.top n)`, then the subpath of `radG k` from
`j` to `su.cyc.fg k` is orthogonal to every level cycle `sph.D i`. -/
theorem ray_orth (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) {j : ℕ} (hj : j ≤ su.cyc.fg k)
    (hj_D : (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (i : Fin (3 * n + 2)) :
    IsOrthogonalToCycle ((radG k).subpath j (su.cyc.fg k)) (sph.D i) := by
  have hfg := su.cyc.hfg k
  have hj_lt : j < (radG k).verts.length := lt_of_le_of_lt hj hfg
  have hEL : (radG k).edges.length + 1 = (radG k).verts.length := (su.hG_orth k).1.1.2.2.1
  let i3 : Fin (3 * n + 3) := ⟨i.1, by wr_omega⟩
  have hPout_orth : IsOrthogonalToCycle ((radG k).subpath 0 (su.cyc.fg k)) (sph.D i) := by
    rw [hD i]
    exact ((su.cyc.hG_trim k).2.2.2.2 i3).1
  obtain ⟨a₀, a₁, ha01, ha1_lt, hv_iff, he_iff⟩ := hPout_orth
  have hPout_vlen : ((radG k).subpath 0 (su.cyc.fg k)).verts.length = su.cyc.fg k + 1 := by
    simpa using Path.subpath_verts_length (radG k) 0 (su.cyc.fg k)
  have hPout_elen : ((radG k).subpath 0 (su.cyc.fg k)).edges.length = su.cyc.fg k := by
    simpa using Path.subpath_edges_length (radG k) 0 (su.cyc.fg k)
  have hsub_vlen : ((radG k).subpath j (su.cyc.fg k)).verts.length = su.cyc.fg k - j + 1 :=
    Path.subpath_verts_length (radG k) j (su.cyc.fg k)
  have hsub_elen : ((radG k).subpath j (su.cyc.fg k)).edges.length = su.cyc.fg k - j :=
    Path.subpath_edges_length (radG k) j (su.cyc.fg k)
  have hv_iff' : ∀ q (hq : q ≤ su.cyc.fg k),
      (radG k).verts[q]'(lt_of_le_of_lt hq hfg) ∈ (sph.D i).verts ↔ a₀ ≤ q ∧ q ≤ a₁ := by
    intro q hq
    have hget : ((radG k).subpath 0 (su.cyc.fg k)).verts[q]'(by wr_omega) =
        (radG k).verts[q]'(lt_of_le_of_lt hq hfg) := by
      simpa using Path.subpath_verts_getElem (P := radG k) (lo := 0) (hi := su.cyc.fg k)
        (d := q) (by wr_omega) (by wr_omega)
    rw [← hget]
    exact hv_iff ⟨q, by wr_omega⟩
  have he_iff' : ∀ q (hq : q < su.cyc.fg k),
      (radG k).edges[q]'(by wr_omega) ∈ (sph.D i).edges ↔ a₀ ≤ q ∧ q < a₁ := by
    intro q hq
    have hget : ((radG k).subpath 0 (su.cyc.fg k)).edges[q]'(by wr_omega) =
        (radG k).edges[q]'(by wr_omega) := by
      simpa using Path.subpath_edges_getElem (P := radG k) (lo := 0) (hi := su.cyc.fg k)
        (d := q) (by wr_omega) (by wr_omega)
    rw [← hget]
    exact he_iff ⟨q, by wr_omega⟩
  by_cases hitop : i = BandSphere.top n
  · subst hitop
    have hj_in : a₀ ≤ j ∧ j ≤ a₁ := by
      rw [List.getD_eq_getElem _ _ hj_lt] at hj_D
      exact (hv_iff' j hj).mp hj_D
    refine ⟨0, a₁ - j, Nat.zero_le _, by wr_omega, ?_, ?_⟩
    · intro q
      have hget : ((radG k).subpath j (su.cyc.fg k)).verts[q] =
          (radG k).verts[j + q.1]'(by wr_omega) :=
        Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
      rw [hget, hv_iff' (j + q.1) (by wr_omega)]
      wr_omega
    · intro q
      have hget : ((radG k).subpath j (su.cyc.fg k)).edges[q] =
          (radG k).edges[j + q.1]'(by wr_omega) :=
        Path.subpath_edges_getElem (by wr_omega) (by wr_omega)
      rw [hget, he_iff' (j + q.1) (by wr_omega)]
      wr_omega
  · have hi_lt : i.1 < (BandSphere.top n).1 := by
      have hi2 := i.2
      have hne : i.1 ≠ 3 * n + 1 := fun h => hitop (Fin.ext h)
      change i.1 < 3 * n + 1
      wr_omega
    let r₁ : Fin s := ⟨c + Wall.lemma106L p + 1 + i.1 + 1, by
      have := i.2; have := bandStep_g_room hn hc_room; wr_omega⟩
    let r₂ : Fin s := ⟨c + Wall.lemma106L p + 1 + (BandSphere.top n).1 + 1, by
      have := (BandSphere.top n).2; have := bandStep_g_room hn hc_room; wr_omega⟩
    have hr12 : r₁ < r₂ := Fin.mk_lt_mk.mpr (by wr_omega)
    obtain ⟨b₀_1, b₁_1, b₀_2, b₁_2, _, hlt12, _, _, hV1, hV2, _, _⟩ :=
      T.lemma_10_3_part2_prefix hR su.hCyl arcChoice hs hN (su.hG_orth k) hr12
    have hj_C2 : (radG k).verts[j]'hj_lt ∈ (C r₂).verts := by
      rw [← List.getD_eq_getElem _ _ hj_lt]
      exact ((contacts su sph hD k (BandSphere.top n)).1 j hj).mp hj_D
    have hj_le_b12 : j ≤ b₁_2 := ((hV2 ⟨j, hj_lt⟩).mp hj_C2).2
    have ha0_le_fg : a₀ ≤ su.cyc.fg k := by wr_omega
    have ha0_C1 : (radG k).verts[a₀]'(lt_of_le_of_lt ha0_le_fg hfg) ∈ (C r₁).verts := by
      have ha0_D : (radG k).verts[a₀]'(lt_of_le_of_lt ha0_le_fg hfg) ∈ (sph.D i).verts :=
        (hv_iff' a₀ ha0_le_fg).mpr ⟨le_refl _, ha01⟩
      rw [← List.getD_eq_getElem _ _ (lt_of_le_of_lt ha0_le_fg hfg)]
      exact ((contacts su sph hD k i).1 a₀ ha0_le_fg).mp (by
        rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt ha0_le_fg hfg)]; exact ha0_D)
    have hb01_le_a0 : b₀_1 ≤ a₀ := ((hV1 ⟨a₀, lt_of_le_of_lt ha0_le_fg hfg⟩).mp ha0_C1).1
    have hj_lt_a0 : j < a₀ := by wr_omega
    refine ⟨a₀ - j, a₁ - j, by wr_omega, by wr_omega, ?_, ?_⟩
    · intro q
      have hget : ((radG k).subpath j (su.cyc.fg k)).verts[q] =
          (radG k).verts[j + q.1]'(by wr_omega) :=
        Path.subpath_verts_getElem (by wr_omega) (by wr_omega)
      rw [hget, hv_iff' (j + q.1) (by wr_omega)]
      wr_omega
    · intro q
      have hget : ((radG k).subpath j (su.cyc.fg k)).edges[q] =
          (radG k).edges[j + q.1]'(by wr_omega) :=
        Path.subpath_edges_getElem (by wr_omega) (by wr_omega)
      rw [hget, he_iff' (j + q.1) (by wr_omega)]
      wr_omega

end

end Direct

end HandleRays

end MinorDecomp
