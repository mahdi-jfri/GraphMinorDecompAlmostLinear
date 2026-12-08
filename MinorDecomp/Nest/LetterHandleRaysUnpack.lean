module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.Lemma107LetterHandleRingEx
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Nest.LetterRaysSideCommon
import MinorDecomp.Wram.FastArithHook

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
  · apply letter_mem_faceLabs_exists_sameFace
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
    ∃ z : Fin sph.M.F, sph.M.SameFace sph.fOpen z ∧ sph.M.lab z = some v :=
  letter_fOpen_lab_of_mem_ports sph <| by
    rw [hports]
    simp only [LetterHandleSetup.openPorts, List.mem_append, List.mem_reverse]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr hv))))))))))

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
      j < su.cyc.fg k :=
  letter_ray_contacts (hn := hn) (hN := hN) (hc_room := hc_room) sph su.cyc.D hD (su.cyc.hfg k)
    (su.hG_orth k) (su.cyc.hG_trim k).2.1 (fun i3 => ((su.cyc.hG_trim k).2.2.2.2 i3).2) i

/-- Up to `su.cyc.fg k`, `radG k` avoids the deletions `Z`. -/
theorem ray_off (Z : Finset ℕ) (hZ : ∀ z ∈ Z, ∃ u ∈ su.ext.Z_g, z = su.ext.rc.emb.vEmb u)
    (k : Fin g) (j : ℕ) (hj : j ≤ su.cyc.fg k) :
    (radG k).verts.getD j 0 ∉ Z :=
  letter_ray_off su.ext.rc hZ su.prep.hZ1_miss_Og (su.cyc.hfg k)
    (su.cyc.hG_trim k).2.2.2.1.2.2.2.1 hj

/-- The first contacts of the gap radial paths with `sph.D i` appear in order along `sph.D i`. -/
theorem gap_order (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (i : Fin (3 * n + 2)) :
    CyclicSublist (List.ofFn fun k : Fin g => (firstContactPrefix (radG k) (sph.D i)).last)
      (sph.D i).verts := by
  let i3 : Fin (3 * n + 3) := ⟨i.1, by wr_omega⟩
  let w : Fin g → ℕ := fun k => (firstContactPrefix (radG k) (sph.D i)).last
  have hw_props : ∀ k : Fin g,
      w k ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts ∧ w k ∈ (su.cyc.D i3).verts := fun k =>
    letter_ray_gap_hw (hn := hn) (hN := hN) (hc_room := hc_room) sph su.cyc.D hD (su.cyc.hfg k)
      (su.hG_orth k) i (contacts su sph hD k i)
  have hsub_arc4 : (List.ofFn w).Sublist (su.cyc.arc4 i3).verts := su.cyc.hG_order i3 w hw_props
  have harc4_p := su.cyc.harc i3 (su.cyc.arc4 i3) (by simp)
  have hne_arc4 : (su.cyc.arc4 i3).verts ≠ [] := harc4_p.1.1
  have hlast_not : (su.cyc.arc4 i3).verts.getLast hne_arc4 ∉ List.ofFn w := by
    intro hmem
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hmem
    have hlast_eq : (su.cyc.arc4 i3).verts.getLast hne_arc4 = (su.cyc.arc4 i3).last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne_arc4]; rfl
    have hradX : w k ∈ (su.radX 0 (letterRailA hn i3)).verts := by
      rw [hk, hlast_eq, (su.cyc.harc4 i3).2]; exact List.getElem_mem _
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
    letter_sublist_dropLast_of_not_last hne_arc4 hsub_arc4 hlast_not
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
        have := bandStep_g_room hn hc_room; wr_omega⟩).verts :=
  letter_ray_leg_outside su.hCyl (hn := hn) (hs := hs) (hc_room := hc_room) sph (su.cyc.hfg k)
    (su.hG_orth k) hj hj_D (contacts su sph hD k (BandSphere.top n)).1

/-- If `j ≤ su.cyc.fg k` lies on `sph.D (BandSphere.top n)`, then the subpath of `radG k` from
`j` to `su.cyc.fg k` is orthogonal to every level cycle `sph.D i`. -/
theorem ray_orth (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (k : Fin g) {j : ℕ} (hj : j ≤ su.cyc.fg k)
    (hj_D : (radG k).verts.getD j 0 ∈ (sph.D (BandSphere.top n)).verts)
    (i : Fin (3 * n + 2)) :
    IsOrthogonalToCycle ((radG k).subpath j (su.cyc.fg k)) (sph.D i) :=
  letter_ray_orth su.hCyl (hn := hn) (hs := hs) (hN := hN) (hc_room := hc_room) sph (su.cyc.hfg k)
    (su.hG_orth k) (fun i' => (contacts su sph hD k i').1) hj hj_D i
    (by rw [hD i]; exact ((su.cyc.hG_trim k).2.2.2.2 ⟨i.1, by wr_omega⟩).1)

end

end Direct

end HandleRays

end MinorDecomp
