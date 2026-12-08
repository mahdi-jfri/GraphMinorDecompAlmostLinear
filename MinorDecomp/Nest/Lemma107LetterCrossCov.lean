module

public import MinorDecomp.Nest.Lemma107LetterCrossCells
public import MinorDecomp.Nest.Lemma107LetterCrossData
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a crosscap band run in the kept cells

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws each level cycle `D_l`,
`l < 3n + 2`, in the child sphere of a crosscap band. So every edge of `D_l` must lie in a cell
kept by one of the four cuts (`BandSphere.D_cov`). This is `Chords.D_cov`.

The cycle `D_l` uses the paths `A = 2 + l` and `B = 8n - 3 - l`, which lie outside the paths
`a* < b*` of the cuts. We split its edges into four groups:

- the edges in the rectangle on the middle of path `A`, kept by `S1`;
- the edges in the rectangle on the middle of path `B`, kept by `S2`;
- the edges outside `C_g` down `radY B`, along the arc `arcW`, and up `radX A`, kept by `W2`;
- the edges outside `C_g` down `radY A`, back along the arc `arcG`, and up `radX B`, kept by `W1`.

On the radial paths, before the restriction point, the cycle may go in and out of the rectangle. So
we walk along each path from a restriction point (`LetterChord.keptCell_walk`). The walk changes
source only at points of `Ω_g` on the boundaries (`switch_Ω`). These are inner corners of the arcs
of the cuts, by the order of the radial paths on the boundaries. Inside a run, a node off `Ω_g` is
off the cut, since the cycle misses the paths of the cuts.
-/

namespace MinorDecomp

@[expose] public section

/-- A member of a list with index below `m` is in the first `m` members. -/
theorem letterMem_take_of_idx {l : List ℕ} {v m : ℕ} (hv : v ∈ l) (h : l.idxOf v < m) :
    v ∈ l.take m := by
  have hlt : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hv
  rw [List.mem_iff_getElem]
  exact ⟨l.idxOf v, by rw [List.length_take]; wr_omega, by
    rw [List.getElem_take, List.getElem_idxOf]⟩

/-- A member of a list with index at least `m` is in the list with its first `m` members
dropped. -/
theorem letterMem_drop_of_idx {l : List ℕ} {v m : ℕ} (hv : v ∈ l) (h : m ≤ l.idxOf v) :
    v ∈ l.drop m := by
  have hlt : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hv
  rw [List.mem_iff_getElem]
  exact ⟨l.idxOf v - m, by rw [List.length_drop]; wr_omega, by
    simp only [List.getElem_drop, Nat.add_sub_cancel' h, List.getElem_idxOf]⟩

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- A label of `f` on the cut, other than the two ends of the chord, is an inner corner of the
arc: the chord meets `f` only at its ends. -/
theorem isCorner_of_mem_ν {v : ℕ} (hv : v ∈ ch.ν) (hΩ : v ∈ Ω) (h₁ : v ≠ Ω[ch.i₁]'ch.hi₁)
    (h₂ : v ≠ Ω[ch.i₂]'ch.hi₂) : ch.IsCorner v := by
  have hst := ch.steps_spec
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take] at hk
    rw [List.getElem_take] at hΩ h₁
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd ch.hfirst h₁
    · exact absurd hΩ (ch.hinner k hk0 (by wr_omega))
  · rw [letterArcLabs_eq hst.2.1.le] at h
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take, List.length_rotate] at hd
    have hlen : 0 < Ω.length := by have := ch.hi₁; wr_omega
    rw [List.getElem_take, List.getElem_rotate] at h₂ ⊢
    refine ⟨d, ?_, by wr_omega, ?_⟩
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · exfalso; apply h₂; congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt ch.hi₂]
      · exact hd0
    · rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hlen), Nat.add_comm]

/-- A vertex off `f` and off the nodes of the chord is off the cut. -/
theorem not_mem_ν {v : ℕ} (hnds : v ∉ ch.nds) (hΩ : v ∉ Ω) : v ∉ ch.ν := by
  intro hv
  rcases List.mem_append.mp hv with h | h
  · exact hnds (List.mem_of_mem_take h)
  · rw [letterArcLabs_eq ch.steps_spec.2.1.le] at h
    exact hΩ (List.mem_rotate.mp (List.mem_of_mem_take h))

end LetterChord

/-- A vertex of a shorter subpath is a vertex of a longer one with the same start. -/
theorem letterSub_mono {P : Path} {lo hi hi' : ℕ} (hlh : lo ≤ hi) (hh : hi ≤ hi')
    (hhi' : hi' < P.verts.length) {v : ℕ} (hv : v ∈ (P.subpath lo hi).verts) :
    v ∈ (P.subpath lo hi').verts := by
  obtain ⟨q, h1, h2, hq, rfl⟩ := (Path.mem_subpath_verts_iff hlh (by wr_omega) _).mp hv
  exact (Path.mem_subpath_verts_iff (by wr_omega) hhi' _).mpr ⟨q, h1, by wr_omega, hq, rfl⟩

/-- A vertex of a subpath is a vertex of a subpath with smaller start and larger end. -/
theorem letterSub_mono₂ {P : Path} {lo lo' hi hi' : ℕ} (hl : lo' ≤ lo) (hlh : lo ≤ hi)
    (hh : hi ≤ hi') (hhi' : hi' < P.verts.length) {v : ℕ} (hv : v ∈ (P.subpath lo hi).verts) :
    v ∈ (P.subpath lo' hi').verts := by
  obtain ⟨q, h1, h2, hq, rfl⟩ := (Path.mem_subpath_verts_iff hlh (by wr_omega) _).mp hv
  exact (Path.mem_subpath_verts_iff (by wr_omega) hhi' _).mpr ⟨q, by wr_omega, by wr_omega, hq, rfl⟩

/-- The first entry of a list, read with `getD`. -/
theorem letterGetD_zero (l : List ℕ) : l.getD 0 0 = l.headD 0 := by
  cases l <;> rfl

/-- **A path down one radial path, along a path, and up another.** Let `U`, `V`, `A` be paths with
`U` and `V` disjoint, `A` from `U[aU]` to `V[aV]`, and suppose `U` misses `A` after `aU` up to
`bU`, and `V` misses `A` after `aV` up to `bV`. Then down `U` from `bU` to `aU`, along `A`, and
up `V` to `bV` is a path. -/
theorem letterPart {G : Graph} {Vs Es : Set ℕ} {U V A : Path} (hUp : U.IsPathIn G Vs Es)
    (hVp : V.IsPathIn G Vs Es) (hA : A.IsPathIn G Vs Es) (hUV : ∀ v ∈ U.verts, v ∉ V.verts)
    {aU bU aV bV : ℕ} (haU : aU ≤ bU) (hbU : bU < U.verts.length) (haV : aV ≤ bV)
    (hbV : bV < V.verts.length)
    (hU_off : ∀ t (ht : t < U.verts.length), aU < t → t ≤ bU → U.verts[t] ∉ A.verts)
    (hV_off : ∀ t (ht : t < V.verts.length), aV < t → t ≤ bV → V.verts[t] ∉ A.verts)
    (hAf : A.first = U.verts[aU]) (hAl : A.last = V.verts[aV]) :
    (((U.subpath aU bU).reverse.append A).append (V.subpath aV bV)).IsPathIn G Vs Es ∧
    (((U.subpath aU bU).reverse.append A).append (V.subpath aV bV)).first = U.verts[bU] ∧
    (∀ v, v ∈ (((U.subpath aU bU).reverse.append A).append (V.subpath aV bV)).verts ↔
      v ∈ (U.subpath aU bU).verts ∨ v ∈ A.verts ∨ v ∈ (V.subpath aV bV).verts) ∧
    (∀ e, e ∈ (((U.subpath aU bU).reverse.append A).append (V.subpath aV bV)).edges ↔
      e ∈ (U.subpath aU bU).edges ∨ e ∈ A.edges ∨ e ∈ (V.subpath aV bV).edges) := by
  have hUs := Path.subpath_isPathIn hUp haU hbU
  have hVs := Path.subpath_isPathIn hVp haV hbV
  have hUr := Path.reverse_isPathIn hUs
  have hUr_ne : (U.subpath aU bU).reverse.verts ≠ [] := hUr.1
  have hA_ne : A.verts ≠ [] := hA.1
  have hVs_ne : (V.subpath aV bV).verts ≠ [] := hVs.1
  have hUs_ne : (U.subpath aU bU).verts ≠ [] := hUs.1
  have j1 : (U.subpath aU bU).reverse.last = A.first := by
    rw [Path.reverse_last hUs_ne, Path.subpath_first haU hbU, hAf]
  have j2 : A.last = (V.subpath aV bV).first := by
    rw [Path.subpath_first haV hbV, hAl]
  have hmemU : ∀ v, v ∈ (U.subpath aU bU).reverse.verts ↔ v ∈ (U.subpath aU bU).verts :=
    fun v => List.mem_reverse
  have hd1 : ∀ v ∈ (U.subpath aU bU).reverse.verts, v ∈ A.verts →
      v = (U.subpath aU bU).reverse.last := by
    intro v hv hvA
    obtain ⟨t, ht1, ht2, ht, rfl⟩ :=
      (Path.mem_subpath_verts_iff haU hbU v).mp ((hmemU v).mp hv)
    rw [j1, hAf]
    rcases Nat.lt_or_eq_of_le ht1 with h | h
    · exact (hU_off t ht h ht2 hvA).elim
    · subst h; rfl
  have hUA := Path.append_isPathIn hUr hA j1 hd1
  have hUA_ne : ((U.subpath aU bU).reverse.append A).verts ≠ [] := hUA.1
  have hUA_last : ((U.subpath aU bU).reverse.append A).last = A.last :=
    Path.append_last hUr_ne hA_ne j1
  have j12 : ((U.subpath aU bU).reverse.append A).last = (V.subpath aV bV).first :=
    hUA_last.trans j2
  have hd2 : ∀ v ∈ ((U.subpath aU bU).reverse.append A).verts, v ∈ (V.subpath aV bV).verts →
      v = ((U.subpath aU bU).reverse.append A).last := by
    intro v hv hvV
    obtain ⟨t, ht1, ht2, ht, rfl⟩ := (Path.mem_subpath_verts_iff haV hbV v).mp hvV
    rcases (Path.mem_append_verts_iff hUr_ne hA_ne j1 _).mp hv with hvU | hvA
    · obtain ⟨t', -, -, ht', he⟩ :=
        (Path.mem_subpath_verts_iff haU hbU _).mp ((hmemU _).mp hvU)
      exact (hUV _ (he ▸ List.getElem_mem ht') (List.getElem_mem ht)).elim
    · rw [hUA_last, hAl]
      rcases Nat.lt_or_eq_of_le ht1 with h | h
      · exact (hV_off t ht h ht2 hvA).elim
      · subst h; rfl
  refine ⟨Path.append_isPathIn hUA hVs j12 hd2, ?_, fun v => ?_, fun e => ?_⟩
  · rw [Path.append_first hUA_ne, Path.append_first hUr_ne, Path.reverse_first hUs_ne,
      Path.subpath_last haU hbU]
  · rw [Path.mem_append_verts_iff hUA_ne hVs_ne j12, Path.mem_append_verts_iff hUr_ne hA_ne j1,
      hmemU, or_assoc]
  · rw [Path.mem_append_edges_iff, Path.mem_append_edges_iff, or_assoc]
    simp only [Path.reverse, List.mem_reverse]

/-- The edges of a path middle: those of the end of `X`, of the middle, and of the end of
`Y`. -/
theorem letterMid_edges {X Mid Y : Path} {ax bx ay by_ e : ℕ} :
    e ∈ (letterMid X ax bx Mid Y ay by_).edges ↔
      e ∈ (X.subpath ax bx).edges ∨ e ∈ Mid.edges ∨ e ∈ (Y.subpath ay by_).edges := by
  simp only [letterMid, Path.mem_append_edges_iff, Path.reverse, List.mem_reverse, or_assoc]

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The two sources along a path -/

/-- An edge outside `C_g` lies in a cell of the annulus. -/
theorem outer_cell {e : ℕ} (he : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[t].edges := by
  obtain ⟨c, hc, hec⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨t, ht⟩, hec⟩

/-- An edge of the rectangle lies in a cell of the rectangle. -/
theorem rect_cell {e : ℕ} (he : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    ∃ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
      e ∈ (liftRectCells su.ext.rc su.prep.rect)[t].edges := by
  obtain ⟨c, hc, hec⟩ := (letterRect_cells su.ext.rc su.prep.rect su.msR).2.2.2.2 e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨t, ht⟩, hec⟩

/-- **A path changes source on `Ω_g`.** Where an edge outside `C_g` meets an edge of the
rectangle along a path, the common vertex is in a cell of each source, so it is on `Ω_g`. -/
theorem switch_Ω {Q : Path} {V E : Set ℕ} (hQ : Q.IsPathIn S.graph V E) {k : ℕ}
    (hk : k + 1 < Q.edges.length)
    (h : (Q.edges[k] ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∧
        Q.edges[k + 1] ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) ∨
      (Q.edges[k] ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect ∧
        Q.edges[k + 1] ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)) :
    Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g := by
  have hA := (letterAnnulus_cells su.ext.rc su.msA).1
  have hR' := (letterRect_cells su.ext.rc su.prep.rect su.msR).1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ht⟩ := su.outer_cell h1
    obtain ⟨t', ht'⟩ := su.rect_cell h2
    exact su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _)
      (letterPath_ends_mem hQ (hA _ (List.getElem_mem _)) (by wr_omega) ht).2
      (letterPath_ends_mem hQ (hR' _ (List.getElem_mem _)) hk ht').1
  · obtain ⟨t, ht⟩ := su.outer_cell h2
    obtain ⟨t', ht'⟩ := su.rect_cell h1
    exact su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _)
      (letterPath_ends_mem hQ (hA _ (List.getElem_mem _)) hk ht).1
      (letterPath_ends_mem hQ (hR' _ (List.getElem_mem _)) (by wr_omega) ht').2

/-- The faces of the cells of the annulus are not the hole. -/
theorem ann_faces_off (t : Fin su.ext.rc.outerCells.length) :
    ¬ su.msA.M'.toNodeMap.SameFace (su.msA.refs t).faceA su.fa ∧
    ¬ su.msA.M'.toNodeMap.SameFace (su.msA.refs t).faceB su.fa := by
  have hf : su.msA.M'.SameFace (letterHole su.ext.rc su.msA) su.fa :=
    su.msA.M'.sameFace_faceStep_iterate _ _
  have h := su.msA.refs_ne_untouched t su.ext.rc.hole_out (letterAnnulus_hole_unt su.ext.rc)
  exact ⟨fun h' => h.1 (h'.trans hf.symm), fun h' => h.2 (h'.trans hf.symm)⟩

/-- The faces of the cells of the rectangle are not the cap. -/
theorem rect_faces_off (t : Fin (liftRectCells su.ext.rc su.prep.rect).length) :
    ¬ su.msR.M'.toNodeMap.SameFace (su.msR.refs t).faceA su.fr ∧
    ¬ su.msR.M'.toNodeMap.SameFace (su.msR.refs t).faceB su.fr :=
  su.msR.refs_ne_untouched t su.prep.rect.f_rect (letterRect_cap_unt su.ext.rc su.prep.rect)

/-! ## The full paths -/

/-- A vertex of a path middle is on the full path. -/
theorem mid_P (i : Fin (3 * n + 3)) (k : Fin (8 * n)) {v : ℕ}
    (h : v ∈ ((su.radX k).subpath (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))).verts ∨
      v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts ∨
      v ∈ ((su.radY k).subpath (su.cyc.ay i k) (su.ext.bY0 (su.ext.sel k))).verts) :
    v ∈ (P_paths (su.ext.sel k)).verts :=
  (su.prep.hfull_verts k v).mp (letterMid_mem_full (su.cyc.hax i k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _)) (su.cyc.hay i k).le ((su.cyc.hmid_verts i k v).mpr h))

/-- Full paths of different paths are disjoint. -/
theorem P_disj {k k' : Fin (8 * n)} (h : k ≠ k') {v : ℕ}
    (hv : v ∈ (P_paths (su.ext.sel k)).verts) : v ∉ (P_paths (su.ext.sel k')).verts :=
  Set.disjoint_left.mp (su.hP_disj _ _ fun e => h (su.ext.hsel_mono.injective e)) hv

/-- A level cycle misses the full paths strictly between its two paths. -/
theorem D_P_off (i : Fin (3 * n + 3)) {k : Fin (8 * n)} (hA : (letterRailA hn i).1 < k.1)
    (hB : k.1 < (letterRailB hn i).1) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts) :
    v ∉ (P_paths (su.ext.sel k)).verts := fun h =>
  Set.disjoint_left.mp (su.cyc.hfull_miss i k hA hB) ((su.prep.hfull_verts k v).mpr h) hv

/-- A level cycle below the extra level misses the cycle of the extra level. -/
theorem D_ring_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) : v ∉ (C (su.ring (letterEx n))).verts := fun h =>
  Set.disjoint_left.mp (su.cyc.hD_out i (su.ring (letterEx n))
    (by simp only [ring, letterEx]; wr_omega)).1 hv h

/-- The boundaries of `Λ`. -/
theorem Xb_Λ {v : ℕ} (hv : v ∈ su.Xb) : v ∈ su.Λ := by
  rw [Λ]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))

theorem Yb_Λ {v : ℕ} (hv : v ∈ su.Yb) : v ∈ su.Λ := by
  rw [Λ]; simp only [List.mem_append, List.mem_reverse]; exact Or.inl (Or.inr hv)

/-- The paths `a*` and `b*` lie strictly between the two paths of a level below the extra
level. -/
theorem stars_between (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    (letterRailA hn i).1 < su.aS.1 ∧ su.aS.1 < (letterRailB hn i).1 ∧
      (letterRailA hn i).1 < su.bS.1 ∧ su.bS.1 < (letterRailB hn i).1 := by
  have ha := su.aS_val
  have hb := su.bS_val
  have h1 : (letterRailA hn i).1 = 2 + i.1 := rfl
  have h2 : (letterRailB hn i).1 = 8 * n - 3 - i.1 := rfl
  wr_omega

/-- A vertex of a level cycle below the extra level is off the paths of `W1` and `W2`: their
radial paths are the paths `a*` and `b*`, which the cycle misses, and their arcs are on the cycle of
the extra level. -/
theorem D_pathW_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) : v ∉ su.pathW1.verts ∧ v ∉ su.pathW2.verts := by
  obtain ⟨h1, h2, h3, h4⟩ := su.stars_between i hi
  have hoffA := su.D_P_off i h1 h2 hv
  have hoffB := su.D_P_off i h3 h4 hv
  have hring := su.D_ring_off i hi hv
  have hX : ∀ k, v ∈ ((su.radX k).subpath (su.cyc.ax (letterEx n) k) (su.fX k)).verts →
      v ∈ (P_paths (su.ext.sel k)).verts := fun k h =>
    su.mid_P (letterEx n) k (Or.inl (letterSub_mono (su.ax_lt_fX _ _).le (su.fX_le k)
      (Nat.lt_of_succ_lt (su.ext.hbX0 _)) h))
  have hY : ∀ k, v ∈ ((su.radY k).subpath (su.cyc.ay (letterEx n) k) (su.fY k)).verts →
      v ∈ (P_paths (su.ext.sel k)).verts := fun k h =>
    su.mid_P (letterEx n) k (Or.inr (Or.inr (letterSub_mono (su.ay_lt_fY _ _).le (su.fY_le k)
      (Nat.lt_of_succ_lt (su.ext.hbY0 _)) h)))
  constructor
  · intro hw
    rcases (su.pathW1_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact hoffA (hY _ h)
    · exact hring ((su.cyc.harcG (letterEx n)).2.2.2.2.1 v h)
    · exact hoffB (hX _ h)
  · intro hw
    rcases (su.pathW2_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact hoffA (hX _ h)
    · exact hring ((su.cyc.harcW (letterEx n)).2.2.2.2.1 v h)
    · exact hoffB (hY _ h)

/-- A vertex of a level cycle below the extra level, off `Ω_g`, is off the cuts of `W1` and
`W2`. -/
theorem D_W_ν (ch : su.Chords) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hΩ : v ∉ su.ext.rc.Ω_g) :
    v ∉ ch.W1.ν ∧ v ∉ ch.W2.ν := by
  obtain ⟨h1, h2⟩ := su.D_pathW_off i hi hv
  have hΩc : v ∉ su.Ωc := fun h => hΩ (su.mem_Ωc.mp h)
  exact ⟨ch.W1.not_mem_ν (fun h => h1 ((ch.W1_nds v).mp h).1) hΩc,
    ch.W2.not_mem_ν (fun h => h2 ((ch.W2_nds v).mp h).1) hΩc⟩

/-- A pushed path lies on its full path. -/
theorem rail_P (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts) :
    v ∈ (P_paths (su.ext.sel k)).verts :=
  su.mid_P ⟨0, by wr_omega⟩ k (Or.inr (Or.inl hv))

/-- A vertex of a pushed path on `Ω_g` is one of its two restriction points: the inner vertices of a
path are not society vertices. -/
theorem rail_Ω (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v = su.cX k ∨ v = su.cY k := by
  have hP := su.ext.hst_paths k
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hu_lt : u < su.ext.rc.S_g.graph.n := hP.2.2.2.1 u hu
  by_cases hf : u = (su.ext.st.rails k).first
  · left; rw [cX_rail, hf]
  by_cases hl : u = (su.ext.st.rails k).last
  · right; rw [cY_rail, hl]
  exact (su.ext.hst_proper k u ((Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, hf, hl⟩)
    (su.site_of_Ω hu_lt hΩ)).elim

/-- A vertex of the middle of one of the two paths of a level is on the level cycle. -/
theorem mid_vert_D (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k = letterRailA hn i ∨ k = letterRailB hn i) {v : ℕ}
    (h : v ∈ ((su.radX k).subpath (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))).verts ∨
      v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts ∨
      v ∈ ((su.radY k).subpath (su.cyc.ay i k) (su.ext.bY0 (su.ext.sel k))).verts) :
    v ∈ (su.cyc.D i).verts := by
  have hm := (su.cyc.hmid_verts i k v).mpr h
  rcases hk with rfl | rfl
  · exact (su.cyc.hD_verts i v).mpr (Or.inl hm)
  · exact (su.cyc.hD_verts i v).mpr (Or.inr (Or.inr (Or.inl hm)))

/-- An edge of the middle of one of the two paths of a level is on the level cycle. -/
theorem mid_edge_D (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k = letterRailA hn i ∨ k = letterRailB hn i) {e : ℕ}
    (h : e ∈ ((su.radX k).subpath (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).edges ∨
      e ∈ ((su.radY k).subpath (su.cyc.ay i k) (su.ext.bY0 (su.ext.sel k))).edges) :
    e ∈ (su.cyc.D i).edges := by
  have hm := letterMid_edges.mpr h
  rcases hk with rfl | rfl
  · exact (su.cyc.hD_edges i e).mpr (Or.inl hm)
  · exact (su.cyc.hD_edges i e).mpr (Or.inr (Or.inr (Or.inl hm)))

/-- A vertex of the full path of an inner path other than `a*` and `b*`, off `Ω_g`, is off the
cuts of `S1` and `S2`. The nodes of these chords are on the paths `a*` and `b*`, and the labels
of the cap off `Ω_g` are on the paths `1` and `8n - 2`. -/
theorem P_S_ν (ch : su.Chords) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3)
    (hka : k ≠ su.aS) (hkb : k ≠ su.bS) {v : ℕ} (hv : v ∈ (P_paths (su.ext.sel k)).verts)
    (hΩ : v ∉ su.ext.rc.Ω_g) : v ∉ ch.S1.ν ∧ v ∉ ch.S2.ν := by
  have hΛ : v ∉ su.Λ := by
    rw [Λ]
    simp only [List.mem_append, List.mem_reverse, not_or]
    refine ⟨⟨⟨fun h => hΩ (su.Xb_Ω h), fun h => ?_⟩, fun h => hΩ (su.Yb_Ω h)⟩, fun h => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      have hu' := List.mem_of_mem_tail (List.mem_of_mem_dropLast (su.prep.rect.hR_sub u hu))
      refine su.P_disj (k := ⟨8 * n - 2, by wr_omega⟩) (fun e => ?_) (su.rail_P _ ?_) hv
      · have := congrArg Fin.val e; simp only at this; wr_omega
      · exact List.mem_map_of_mem hu'
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      have hu' := List.mem_of_mem_tail (List.mem_of_mem_dropLast (su.prep.rect.hL_sub u hu))
      refine su.P_disj (k := ⟨1, by wr_omega⟩) (fun e => ?_) (su.rail_P _ ?_) hv
      · have := congrArg Fin.val e; simp only at this; wr_omega
      · exact List.mem_map_of_mem hu'
  refine ⟨ch.S1.not_mem_ν (fun h => ?_) hΛ, ch.S2.not_mem_ν (fun h => ?_) hΛ⟩
  · exact su.P_disj (Ne.symm hka) (su.rail_P _ ((ch.S1_nds v).mp h).1) hv
  · exact su.P_disj (Ne.symm hkb)
      (su.rail_P _ (List.mem_reverse.mp ((ch.S2_nds v).mp h).1)) hv

/-! ## Walks in the two sources -/

/-- A vertex of a path at an index below the number of edges is a vertex of the path. -/
theorem letter_getD_mem {G : Graph} {V E : Set ℕ} {Q : Path} (hQ : Q.IsPathIn G V E) {k : ℕ}
    (hk : k ≤ Q.edges.length) : Q.verts.getD k 0 ∈ Q.verts := by
  have := hQ.2.2.1
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

/-- **A walk outside `C_g` stays in the kept cells of an annulus chord.** Let `Q` be a path whose
edges are outside `C_g` or in the rectangle, starting on `Ω_g`. Suppose its points on `Ω_g` are
inner corners of the chord, and its other vertices are off the cut. Then every cell of the
annulus that holds an edge of `Q` outside `C_g` is kept. A run of edges outside `C_g` starts at
the first vertex or after an edge of the rectangle, so on `Ω_g` (`switch_Ω`). -/
theorem W_walk (Wc : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {Q : Path} {V E : Set ℕ}
    (hQ : Q.IsPathIn S.graph V E)
    (hE : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∨
      e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    (hfirst : Q.first ∈ su.ext.rc.Ω_g)
    (hcorner : ∀ v ∈ Q.verts, v ∈ su.ext.rc.Ω_g → Wc.IsCorner v)
    (hν : ∀ v ∈ Q.verts, v ∉ su.ext.rc.Ω_g → v ∉ Wc.ν) :
    ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges →
      ∀ t : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[t].edges →
        Wc.KeptCell su.msA.refs t := by
  have hA := letterAnnulus_cells su.ext.rc su.msA
  have hlen := hQ.2.2.1
  have key := Wc.keptCell_walk su.msA.refs hA.1 hA.2.2.1 hA.2.2.2.1 su.ann_faces_off hQ
    (fun k => Q.edges.getD k 0 ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)
    (fun k hk hin => by
      rw [List.getD_eq_getElem _ _ hk] at hin
      obtain ⟨t, ht⟩ := su.outer_cell hin
      exact ⟨_, List.getElem_mem t.2, ht⟩)
    (fun k hk hin h0 => by
      have hv := letter_getD_mem hQ hk.le
      have hΩ : Q.verts.getD k 0 ∈ su.ext.rc.Ω_g := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [letterGetD_zero]; exact hfirst
        · have hprev : ¬ Q.edges.getD (k - 1) 0 ∈
              (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := h0.resolve_left (by wr_omega)
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
          simp only [Nat.add_sub_cancel] at hprev
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hprev hin
          exact su.switch_Ω hQ hk (Or.inr ⟨(hE _ (List.getElem_mem _)).resolve_left hprev, hin⟩)
      exact Or.inl ⟨su.annNode_of_Ω hΩ, hcorner _ hv hΩ⟩)
    (fun k hk _ _ _ => by
      have hv := letter_getD_mem hQ (k := k + 1) hk.le
      by_cases hΩ : Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g
      · exact Or.inr (hcorner _ hv hΩ)
      · exact Or.inl (hν _ hv hΩ))
  intro e he heo t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  exact key k hk (by rw [List.getD_eq_getElem _ _ hk]; exact heo) t ht

/-- **A walk in the rectangle stays in the kept cells of a rectangle chord.** As `W_walk`, for
the edges of `Q` in the rectangle. -/
theorem S_walk (Sc : LetterChord su.msR.M'.toNodeMap su.fr su.Λ) {Q : Path} {V E : Set ℕ}
    (hQ : Q.IsPathIn S.graph V E)
    (hE : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∨
      e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    (hfirst : Q.first ∈ su.ext.rc.Ω_g)
    (hcorner : ∀ v ∈ Q.verts, v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hν : ∀ v ∈ Q.verts, v ∉ su.ext.rc.Ω_g → v ∉ Sc.ν) :
    ∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect →
      ∀ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
        e ∈ (liftRectCells su.ext.rc su.prep.rect)[t].edges → Sc.KeptCell su.msR.refs t := by
  have hA := letterRect_cells su.ext.rc su.prep.rect su.msR
  have hlen := hQ.2.2.1
  have key := Sc.keptCell_walk su.msR.refs hA.1 hA.2.2.1 hA.2.2.2.1 su.rect_faces_off hQ
    (fun k => Q.edges.getD k 0 ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    (fun k hk hin => by
      rw [List.getD_eq_getElem _ _ hk] at hin
      obtain ⟨t, ht⟩ := su.rect_cell hin
      exact ⟨_, List.getElem_mem t.2, ht⟩)
    (fun k hk hin h0 => by
      have hv := letter_getD_mem hQ hk.le
      have hΩ : Q.verts.getD k 0 ∈ su.ext.rc.Ω_g := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [letterGetD_zero]; exact hfirst
        · have hprev : ¬ Q.edges.getD (k - 1) 0 ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect :=
            h0.resolve_left (by wr_omega)
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
          simp only [Nat.add_sub_cancel] at hprev
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hprev hin
          exact su.switch_Ω hQ hk (Or.inl ⟨(hE _ (List.getElem_mem _)).resolve_right hprev, hin⟩)
      rw [List.getD_eq_getElem _ _ hk] at hin
      obtain ⟨t, ht⟩ := su.rect_cell hin
      have hvc := (letterPath_ends_mem hQ (hA.1 _ (List.getElem_mem t.2)) hk ht).1
      exact Or.inl ⟨su.rectNode_of_Ω (List.getElem_mem t.2) hvc hΩ, hcorner _ hv hΩ⟩)
    (fun k hk _ _ _ => by
      have hv := letter_getD_mem hQ (k := k + 1) hk.le
      by_cases hΩ : Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g
      · exact Or.inr (hcorner _ hv hΩ)
      · exact Or.inl (hν _ hv hΩ))
  intro e he heo t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  exact key k hk (by rw [List.getD_eq_getElem _ _ hk]; exact heo) t ht

/-- **The parts of a level cycle outside `C_g` are kept by an annulus chord.** Take a level
`i` below the extra level, a path `kU` and a path `kV` of the level, and a path `Arc` of the
level cycle on the cycle of the level, from the contact of `radY kU` to the contact of `radX kV`.
Down `radY kU` from its restriction point, along `Arc`, and up `radX kV` is a path (`letterPart`).
Its points on `Ω_g` are on the two radial paths, not on the cycle. If those are inner corners of the
chord, and the other vertices of the level cycle are off its cut, then every cell of the annulus
that holds an edge of this path outside `C_g` is kept (`W_walk`). -/
theorem W_keeps (Wc : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) (i : Fin (3 * n + 3))
    {kU kV : Fin (8 * n)} (hkU : kU = letterRailA hn i ∨ kU = letterRailB hn i)
    (hkV : kV = letterRailA hn i ∨ kV = letterRailB hn i) {Arc : Path}
    (hArc : Arc.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hArc_C : ∀ v ∈ Arc.verts, v ∈ (C (su.ring i)).verts)
    (hArc_Dv : ∀ v ∈ Arc.verts, v ∈ (su.cyc.D i).verts)
    (hArc_De : ∀ e ∈ Arc.edges, e ∈ (su.cyc.D i).edges)
    (hAf : Arc.first = (su.radY kU).verts[su.cyc.ay i kU]'(by
      have := su.cyc.hay i kU; have := su.ext.hbY0 (su.ext.sel kU); simp only [radY]; wr_omega))
    (hAl : Arc.last = (su.radX kV).verts[su.cyc.ax i kV]'(by
      have := su.cyc.hax i kV; have := su.ext.hbX0 (su.ext.sel kV); simp only [radX]; wr_omega))
    (hcY : ∀ v ∈ ((su.radY kU).subpath 0 (su.ext.bY0 (su.ext.sel kU))).verts,
      v ∈ su.ext.rc.Ω_g → Wc.IsCorner v)
    (hcX : ∀ v ∈ ((su.radX kV).subpath 0 (su.ext.bX0 (su.ext.sel kV))).verts,
      v ∈ su.ext.rc.Ω_g → Wc.IsCorner v)
    (hν : ∀ v ∈ (su.cyc.D i).verts, v ∉ su.ext.rc.Ω_g → v ∉ Wc.ν) {e : ℕ}
    (he : e ∈ ((su.radY kU).subpath (su.cyc.ay i kU) (su.ext.bY0 (su.ext.sel kU))).edges ∨
      e ∈ Arc.edges ∨
      e ∈ ((su.radX kV).subpath (su.cyc.ax i kV) (su.ext.bX0 (su.ext.sel kV))).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)
    (t : Fin su.ext.rc.outerCells.length) (ht : e ∈ su.ext.rc.outerCells[t].edges) :
    Wc.KeptCell su.msA.refs t := by
  have hbU := Nat.lt_of_succ_lt (su.ext.hbY0 (su.ext.sel kU))
  have hbV := Nat.lt_of_succ_lt (su.ext.hbX0 (su.ext.sel kV))
  obtain ⟨hQ, hfirst, hverts, hedges⟩ := letterPart (su.hY_orth (su.ext.sel kU)).1.1
    (su.hX_orth (su.ext.sel kV)).1.1 hArc
    (fun v h1 h2 => Set.disjoint_left.mp (su.disj_XY (su.ext.sel kV) (su.ext.sel kU)) h2 h1)
    (su.cyc.hay i kU).le hbU (su.cyc.hax i kV).le hbV
    (fun t ht h1 h2 hv => su.Y_off i kU ht h1 h2 (hArc_C _ hv))
    (fun t ht h1 h2 hv => su.X_off i kV ht h1 h2 (hArc_C _ hv)) hAf hAl
  refine su.W_walk Wc hQ ?_ ?_ ?_ ?_ e ((hedges e).mpr he) heo t ht
  · intro e' he'
    apply su.cyc.hD_E i
    rcases (hedges e').mp he' with h | h | h
    · exact su.mid_edge_D i hkU (Or.inr (Or.inr h))
    · exact hArc_De _ h
    · exact su.mid_edge_D i hkV (Or.inl h)
  · rw [hfirst]; exact su.cY_Ω kU
  · intro v hv hΩ
    rcases (hverts v).mp hv with h | h | h
    · exact hcY v (letterSub_mono₂ (Nat.zero_le _) (su.cyc.hay i kU).le le_rfl hbU h) hΩ
    · exact (letterΩ_not_C su.ext.rc hΩ (ne_of_lt (su.gR_lt_ring i)) (hArc_C v h)).elim
    · exact hcX v (letterSub_mono₂ (Nat.zero_le _) (su.cyc.hax i kV).le le_rfl hbV h) hΩ
  · intro v hv hΩ
    refine hν v ?_ hΩ
    rcases (hverts v).mp hv with h | h | h
    · exact su.mid_vert_D i hkU (Or.inr (Or.inr h))
    · exact hArc_Dv v h
    · exact su.mid_vert_D i hkV (Or.inl h)

/-- **The path middles of a level are kept by a rectangle chord.** Take a level `i`, one of its
paths `k`, and a chord of the rectangle. Suppose the points of the radial paths of `k` on `Ω_g` are
inner corners of the chord, and the full path of `k` is off its cut away from `Ω_g`. Then every
cell of the rectangle that holds an edge of the rectangle on the middle of path `k` is kept. We
walk down each radial path from its restriction point, and along the pushed path (`S_walk`). The
pushed path meets `Ω_g` only at its restriction points (`rail_Ω`). -/
theorem S_keeps (Sc : LetterChord su.msR.M'.toNodeMap su.fr su.Λ) (i : Fin (3 * n + 3))
    {k : Fin (8 * n)} (hk : k = letterRailA hn i ∨ k = letterRailB hn i) (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3)
    (hcY : ∀ v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts,
      v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hcX : ∀ v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts,
      v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hν : ∀ v ∈ (P_paths (su.ext.sel k)).verts, v ∉ su.ext.rc.Ω_g → v ∉ Sc.ν) {e : ℕ}
    (he : e ∈ ((su.radX k).subpath (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).edges ∨
      e ∈ ((su.radY k).subpath (su.cyc.ay i k) (su.ext.bY0 (su.ext.sel k))).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    (t : Fin (liftRectCells su.ext.rc su.prep.rect).length)
    (ht : e ∈ (liftRectCells su.ext.rc su.prep.rect)[t].edges) :
    Sc.KeptCell su.msR.refs t := by
  have hbY := Nat.lt_of_succ_lt (su.ext.hbY0 (su.ext.sel k))
  have hbX := Nat.lt_of_succ_lt (su.ext.hbX0 (su.ext.sel k))
  have hay := (su.cyc.hay i k).le
  have hax := (su.cyc.hax i k).le
  rcases he with h | h | h
  · -- Down `radX k` from its restriction point.
    have hs := Path.subpath_isPathIn (su.hX_orth (su.ext.sel k)).1.1 hax hbX
    refine su.S_walk Sc (Path.reverse_isPathIn hs) ?_ ?_ ?_ ?_ e (List.mem_reverse.mpr h) her t ht
    · intro e' he'
      exact su.cyc.hD_E i e' (su.mid_edge_D i hk (Or.inl (List.mem_reverse.mp he')))
    · rw [Path.reverse_first hs.1, Path.subpath_last hax hbX]; exact su.cX_Ω k
    · intro v hv hΩ
      exact hcX v (letterSub_mono₂ (Nat.zero_le _) hax le_rfl hbX (List.mem_reverse.mp hv)) hΩ
    · intro v hv hΩ
      exact hν v (su.mid_P i k (Or.inl (List.mem_reverse.mp hv))) hΩ
  · -- Along the pushed path.
    obtain ⟨hQ, -, hf, -, hE, -⟩ := su.rail_props k hk1 hk2
    refine su.S_walk Sc hQ (fun e' he' => Or.inr (hE e' he')) ?_ ?_ ?_ e h her t ht
    · rw [hf]; exact su.cX_Ω k
    · intro v hv hΩ
      rcases su.rail_Ω k hv hΩ with rfl | rfl
      · exact hcX _ (su.cX_mem_pre k) hΩ
      · exact hcY _ (su.cY_mem_pre k) hΩ
    · intro v hv hΩ
      exact hν v (su.rail_P k hv) hΩ
  · -- Down `radY k` from its restriction point.
    have hs := Path.subpath_isPathIn (su.hY_orth (su.ext.sel k)).1.1 hay hbY
    refine su.S_walk Sc (Path.reverse_isPathIn hs) ?_ ?_ ?_ ?_ e (List.mem_reverse.mpr h) her t ht
    · intro e' he'
      exact su.cyc.hD_E i e' (su.mid_edge_D i hk (Or.inr (Or.inr (List.mem_reverse.mp he'))))
    · rw [Path.reverse_first hs.1, Path.subpath_last hay hbY]; exact su.cY_Ω k
    · intro v hv hΩ
      exact hcY v (letterSub_mono₂ (Nat.zero_le _) hay le_rfl hbY (List.mem_reverse.mp hv)) hΩ
    · intro v hv hΩ
      exact hν v (su.mid_P i k (Or.inr (Or.inr (List.mem_reverse.mp hv)))) hΩ

/-- The two paths of a level below the extra level are inner paths, outside `a*` and `b*`. -/
theorem level_rails (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    2 ≤ (letterRailA hn i).1 ∧ (letterRailA hn i).1 ≤ 8 * n - 3 ∧ letterRailA hn i < su.aS ∧
    letterRailA hn i ≠ su.aS ∧ letterRailA hn i ≠ su.bS ∧
    2 ≤ (letterRailB hn i).1 ∧ (letterRailB hn i).1 ≤ 8 * n - 3 ∧ su.bS < letterRailB hn i ∧
    letterRailB hn i ≠ su.aS ∧ letterRailB hn i ≠ su.bS := by
  obtain ⟨h1, h2, h3, h4⟩ := su.stars_between i hi
  have hA : (letterRailA hn i).1 = 2 + i.1 := rfl
  have hB : (letterRailB hn i).1 = 8 * n - 3 - i.1 := rfl
  refine ⟨by wr_omega, by wr_omega, h1, fun h => ?_, fun h => ?_, by wr_omega, by wr_omega, h4, fun h => ?_,
    fun h => ?_⟩ <;> have := congrArg Fin.val h <;> wr_omega

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The ends of the chords -/

theorem W1_end₁ : su.Ωc[ch.W1.i₁]'ch.W1.hi₁ = su.wY su.aS := by
  simp only [ch.W1_i₁]; exact List.getElem_idxOf _

theorem W1_end₂ : su.Ωc[ch.W1.i₂]'ch.W1.hi₂ = su.wX su.bS := by
  simp only [ch.W1_i₂]; exact List.getElem_idxOf _

theorem W2_end₁ : su.Ωc[ch.W2.i₁]'ch.W2.hi₁ = su.wX su.aS := by
  simp only [ch.W2_i₁]; exact List.getElem_idxOf _

theorem W2_end₂ : su.Ωc[ch.W2.i₂]'ch.W2.hi₂ = su.wY su.bS := by
  simp only [ch.W2_i₂]; exact List.getElem_idxOf _

theorem S1_end₁ : su.Λ[ch.S1.i₁]'ch.S1.hi₁ = su.cX su.aS := by
  simp only [ch.S1_i₁]; exact List.getElem_idxOf _

theorem S1_end₂ : su.Λ[ch.S1.i₂]'ch.S1.hi₂ = su.cY su.aS := by
  simp only [ch.S1_i₂]; exact List.getElem_idxOf _

theorem S2_end₁ : su.Λ[ch.S2.i₁]'ch.S2.hi₁ = su.cY su.bS := by
  simp only [ch.S2_i₁]; exact List.getElem_idxOf _

theorem S2_end₂ : su.Λ[ch.S2.i₂]'ch.S2.hi₂ = su.cX su.bS := by
  simp only [ch.S2_i₂]; exact List.getElem_idxOf _

/-! ## Boundary points of the level paths are inner corners -/

/-- The paths below `a*` are inner paths. -/
theorem lo_inner {k : Fin (8 * n)} (hk : k < su.aS) : k.1 ≤ 8 * n - 3 := by
  have := su.aS_inner.2; have : k.1 < su.aS.1 := hk; wr_omega

/-- The paths above `b*` are inner paths. -/
theorem hi_inner {k : Fin (8 * n)} (hk : su.bS < k) : 2 ≤ k.1 := by
  have := su.bS_inner.1; have : su.bS.1 < k.1 := hk; wr_omega

/-- A point of `Ω_g` on `radX k`, `k < a*`, is an inner corner of `W2`: it comes before `a*` on
the `X` boundary. -/
theorem W2_corner_X {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk : k < su.aS) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.W2.IsCorner v := by
  have hX := su.mem_Xb_of_inX (su.mem_inX hk1 (lo_inner hk) hv hΩ)
  have hlt : su.Xb.idxOf v < su.pwA :=
    su.X_order hk1 hk su.aS_inner.2 hv hΩ (su.wX_mem_pre _) (su.wX_Ω _)
  refine ch.W2.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hX hlt))
  · rw [ch.W2_end₁]; rintro rfl; exact lt_irrefl _ hlt
  · rw [ch.W2_end₂]; rintro rfl
    exact su.XY_disj hX (su.mem_Yb_of_inY (su.wY_inY su.bS_inner))

/-- A point of `Ω_g` on `radY k`, `k > b*`, is an inner corner of `W2`: it comes after `b*` on
the `Y` boundary. -/
theorem W2_corner_Y {k : Fin (8 * n)} (hk : su.bS < k) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.W2.IsCorner v := by
  have hY := su.mem_Yb_of_inY (su.mem_inY (hi_inner hk) hk2 hv hΩ)
  have hlt : su.qwB < su.Yb.idxOf v :=
    su.Y_order su.bS_inner.1 hk hk2 (su.wY_mem_pre _) (su.wY_Ω _) hv hΩ
  refine ch.W2.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hY hlt.le)))
  · rw [ch.W2_end₁]; rintro rfl
    exact su.XY_disj (su.mem_Xb_of_inX (su.wX_inX su.aS_inner)) hY
  · rw [ch.W2_end₂]; rintro rfl; exact lt_irrefl _ hlt

/-- A point of `Ω_g` on `radY k`, `k < a*`, is an inner corner of `W1`. -/
theorem W1_corner_Y {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk : k < su.aS) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.W1.IsCorner v := by
  have hY := su.mem_Yb_of_inY (su.mem_inY hk1 (lo_inner hk) hv hΩ)
  have hlt : su.Yb.idxOf v < su.qwA :=
    su.Y_order hk1 hk su.aS_inner.2 hv hΩ (su.wY_mem_pre _) (su.wY_Ω _)
  refine ch.W1.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hY hlt))
  · rw [ch.W1_end₁]; rintro rfl; exact lt_irrefl _ hlt
  · rw [ch.W1_end₂]; rintro rfl
    exact su.XY_disj (su.mem_Xb_of_inX (su.wX_inX su.bS_inner)) hY

/-- A point of `Ω_g` on `radX k`, `k > b*`, is an inner corner of `W1`. -/
theorem W1_corner_X {k : Fin (8 * n)} (hk : su.bS < k) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.W1.IsCorner v := by
  have hX := su.mem_Xb_of_inX (su.mem_inX (hi_inner hk) hk2 hv hΩ)
  have hlt : su.pwB < su.Xb.idxOf v :=
    su.X_order su.bS_inner.1 hk hk2 (su.wX_mem_pre _) (su.wX_Ω _) hv hΩ
  refine ch.W1.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hX hlt.le)))
  · rw [ch.W1_end₁]; rintro rfl
    exact su.XY_disj hX (su.mem_Yb_of_inY (su.wY_inY su.aS_inner))
  · rw [ch.W1_end₂]; rintro rfl; exact lt_irrefl _ hlt

/-- A point of `Ω_g` on `radX k`, `k < a*`, is an inner corner of `S1`. -/
theorem S1_corner_X {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk : k < su.aS) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.S1.IsCorner v := by
  have hX := su.mem_Xb_of_inX (su.mem_inX hk1 (lo_inner hk) hv hΩ)
  have hlt : su.Xb.idxOf v < su.pcA :=
    su.X_order hk1 hk su.aS_inner.2 hv hΩ (su.cX_mem_pre _) (su.cX_Ω _)
  refine ch.S1.isCorner_of_mem_ν ?_ (su.Xb_Λ hX) ?_ ?_
  · rw [ch.S1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hX hlt))
  · rw [ch.S1_end₁]; rintro rfl; exact lt_irrefl _ hlt
  · rw [ch.S1_end₂]; rintro rfl
    exact su.XY_disj hX (su.mem_Yb_of_inY (su.cY_inY su.aS_inner))

/-- A point of `Ω_g` on `radY k`, `k < a*`, is an inner corner of `S1`. -/
theorem S1_corner_Y {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk : k < su.aS) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.S1.IsCorner v := by
  have hY := su.mem_Yb_of_inY (su.mem_inY hk1 (lo_inner hk) hv hΩ)
  have hlt : su.Yb.idxOf v < su.qcA :=
    su.Y_order hk1 hk su.aS_inner.2 hv hΩ (su.cY_mem_pre _) (su.cY_Ω _)
  refine ch.S1.isCorner_of_mem_ν ?_ (su.Yb_Λ hY) ?_ ?_
  · rw [ch.S1_ν]; simp only [List.mem_append, List.mem_reverse]
    exact Or.inr (Or.inl (Or.inl (letterMem_take_of_idx hY (by wr_omega))))
  · rw [ch.S1_end₁]; rintro rfl
    exact su.XY_disj (su.mem_Xb_of_inX (su.cX_inX su.aS_inner)) hY
  · rw [ch.S1_end₂]; rintro rfl; exact lt_irrefl _ hlt

/-- A point of `Ω_g` on `radX k`, `k > b*`, is an inner corner of `S2`. -/
theorem S2_corner_X {k : Fin (8 * n)} (hk : su.bS < k) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.S2.IsCorner v := by
  have hX := su.mem_Xb_of_inX (su.mem_inX (hi_inner hk) hk2 hv hΩ)
  have hlt : su.pcB < su.Xb.idxOf v :=
    su.X_order su.bS_inner.1 hk hk2 (su.cX_mem_pre _) (su.cX_Ω _) hv hΩ
  refine ch.S2.isCorner_of_mem_ν ?_ (su.Xb_Λ hX) ?_ ?_
  · rw [ch.S2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hX hlt.le)))
  · rw [ch.S2_end₁]; rintro rfl
    exact su.XY_disj hX (su.mem_Yb_of_inY (su.cY_inY su.bS_inner))
  · rw [ch.S2_end₂]; rintro rfl; exact lt_irrefl _ hlt

/-- A point of `Ω_g` on `radY k`, `k > b*`, is an inner corner of `S2`. -/
theorem S2_corner_Y {k : Fin (8 * n)} (hk : su.bS < k) (hk2 : k.1 ≤ 8 * n - 3) {v : ℕ}
    (hv : v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ch.S2.IsCorner v := by
  have hY := su.mem_Yb_of_inY (su.mem_inY (hi_inner hk) hk2 hv hΩ)
  have hlt : su.qcB < su.Yb.idxOf v :=
    su.Y_order su.bS_inner.1 hk hk2 (su.cY_mem_pre _) (su.cY_Ω _) hv hΩ
  refine ch.S2.isCorner_of_mem_ν ?_ (su.Yb_Λ hY) ?_ ?_
  · rw [ch.S2_ν]; simp only [List.mem_append, List.mem_reverse]
    exact Or.inr (Or.inr (letterMem_drop_of_idx hY hlt))
  · rw [ch.S2_end₁]; rintro rfl; exact lt_irrefl _ hlt
  · rw [ch.S2_end₂]; rintro rfl
    exact su.XY_disj (su.mem_Xb_of_inX (su.cX_inX su.bS_inner)) hY

/-! ## Every edge of a level cycle is in a kept cell -/

/-- A kept cell of one of the four sources gives a cell of the child sphere. -/
theorem cell_of_kept (X : ch.PieceRing) (j : Fin 4) (t : Fin (X.toChordRing.cs j).length)
    (ht : (X.toChordRing.ch j).KeptCell (X.toChordRing.refs j) t) {e : ℕ}
    (he : e ∈ (X.toChordRing.cs j)[t].edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨m, hm, heq⟩ := List.mem_iff_getElem.mp (X.toChordRing.kept_mem_cells ht)
  exact ⟨⟨m, hm⟩, by rw [Fin.getElem_fin, heq]; exact he⟩

/-- The edges outside `C_g` of the part of `D_l` down `radY A`, back along `arcG`, and up
`radX B` lie in cells kept by `W1`. -/
theorem W1_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radY (letterRailA hn i)).subpath (su.cyc.ay i (letterRailA hn i))
        (su.ext.bY0 (su.ext.sel (letterRailA hn i)))).edges ∨ e ∈ (su.cyc.arcG i).edges ∨
      e ∈ ((su.radX (letterRailB hn i)).subpath (su.cyc.ax i (letterRailB hn i))
        (su.ext.bX0 (su.ext.sel (letterRailB hn i)))).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨hA1, -, hAa, -, -, -, hB2, hBb, -, -⟩ := su.level_rails i hi
  have hG := su.cyc.harcG i
  obtain ⟨t, ht⟩ := su.outer_cell heo
  refine ch.cell_of_kept X ⟨0, by wr_omega⟩ t (su.W_keeps ch.W1 i (Or.inl rfl) (Or.inr rfl)
    (Path.reverse_isPathIn hG.1) (fun v h => hG.2.2.2.2.1 v (List.mem_reverse.mp h))
    (fun v h => (su.cyc.hD_verts i v).mpr (Or.inr (Or.inl (List.mem_reverse.mp h))))
    (fun e h => (su.cyc.hD_edges i e).mpr (Or.inr (Or.inl (List.mem_reverse.mp h))))
    (by rw [Path.reverse_first hG.1.1]; exact hG.2.2.2.1)
    (by rw [Path.reverse_last hG.1.1]; exact hG.2.2.1)
    (fun v hv hΩ => ch.W1_corner_Y hA1 hAa hv hΩ) (fun v hv hΩ => ch.W1_corner_X hBb hB2 hv hΩ)
    (fun v hv hΩ => (su.D_W_ν ch i hi hv hΩ).1) ?_ heo t ht) ht
  rcases he with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_reverse.mpr h))
  · exact Or.inr (Or.inr h)

/-- The edges outside `C_g` of the part of `D_l` down `radY B`, along `arcW`, and up `radX A`
lie in cells kept by `W2`. -/
theorem W2_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radY (letterRailB hn i)).subpath (su.cyc.ay i (letterRailB hn i))
        (su.ext.bY0 (su.ext.sel (letterRailB hn i)))).edges ∨ e ∈ (su.cyc.arcW i).edges ∨
      e ∈ ((su.radX (letterRailA hn i)).subpath (su.cyc.ax i (letterRailA hn i))
        (su.ext.bX0 (su.ext.sel (letterRailA hn i)))).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨hA1, -, hAa, -, -, -, hB2, hBb, -, -⟩ := su.level_rails i hi
  have hW := su.cyc.harcW i
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ch.cell_of_kept X ⟨2, by wr_omega⟩ t (su.W_keeps ch.W2 i (Or.inr rfl) (Or.inl rfl)
    hW.1 (fun v h => hW.2.2.2.2.1 v h)
    (fun v h => (su.cyc.hD_verts i v).mpr (Or.inr (Or.inr (Or.inr h))))
    (fun e h => (su.cyc.hD_edges i e).mpr (Or.inr (Or.inr (Or.inr h)))) hW.2.2.1 hW.2.2.2.1
    (fun v hv hΩ => ch.W2_corner_Y hBb hB2 hv hΩ) (fun v hv hΩ => ch.W2_corner_X hA1 hAa hv hΩ)
    (fun v hv hΩ => (su.D_W_ν ch i hi hv hΩ).2) he heo t ht) ht

/-- The edges of the rectangle on the middle of path `A` of `D_l` lie in cells kept by `S1`. -/
theorem S1_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radX (letterRailA hn i)).subpath (su.cyc.ax i (letterRailA hn i))
        (su.ext.bX0 (su.ext.sel (letterRailA hn i)))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailA hn i))).edges ∨
      e ∈ ((su.radY (letterRailA hn i)).subpath (su.cyc.ay i (letterRailA hn i))
        (su.ext.bY0 (su.ext.sel (letterRailA hn i)))).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨hA1, hA2, hAa, hAa', hAb', -⟩ := su.level_rails i hi
  obtain ⟨t, ht⟩ := su.rect_cell her
  exact ch.cell_of_kept X ⟨1, by wr_omega⟩ t (su.S_keeps ch.S1 i (Or.inl rfl) hA1 hA2
    (fun v hv hΩ => ch.S1_corner_Y hA1 hAa hv hΩ) (fun v hv hΩ => ch.S1_corner_X hA1 hAa hv hΩ)
    (fun v hv hΩ => (su.P_S_ν ch hA1 hA2 hAa' hAb' hv hΩ).1) he her t ht) ht

/-- The edges of the rectangle on the middle of path `B` of `D_l` lie in cells kept by `S2`. -/
theorem S2_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radX (letterRailB hn i)).subpath (su.cyc.ax i (letterRailB hn i))
        (su.ext.bX0 (su.ext.sel (letterRailB hn i)))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailB hn i))).edges ∨
      e ∈ ((su.radY (letterRailB hn i)).subpath (su.cyc.ay i (letterRailB hn i))
        (su.ext.bY0 (su.ext.sel (letterRailB hn i)))).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨-, -, -, -, -, hB1, hB2, hBb, hBa', hBb'⟩ := su.level_rails i hi
  obtain ⟨t, ht⟩ := su.rect_cell her
  exact ch.cell_of_kept X ⟨3, by wr_omega⟩ t (su.S_keeps ch.S2 i (Or.inr rfl) hB1 hB2
    (fun v hv hΩ => ch.S2_corner_Y hBb hB2 hv hΩ) (fun v hv hΩ => ch.S2_corner_X hBb hB2 hv hΩ)
    (fun v hv hΩ => (su.P_S_ν ch hB1 hB2 hBa' hBb' hv hΩ).2) he her t ht) ht

/-- **`D_cov` for a crosscap** (Lemma 10.7). Every edge of a level cycle below
the extra level lies in a cell of the child sphere. The edges of the two arcs are outside `C_g`
and kept by `W1` or `W2`. An edge of a path middle is outside `C_g` or in the rectangle
(`hD_E`). In the first case it is on a radial path and kept by `W1` or `W2`, and in the second it is
kept by `S1` (path `A`) or `S2` (path `B`). The edges of the pushed paths are in the
rectangle. -/
theorem D_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    ∀ e ∈ (su.cyc.D i).edges, ∃ t : Fin X.toChordRing.cells.length,
      e ∈ X.toChordRing.cells[t].edges := by
  intro e he
  obtain ⟨hA1, hA2, -, -, -, hB1, hB2, -, -, -⟩ := su.level_rails i hi
  rcases (su.cyc.hD_edges i e).mp he with h | h | h | h
  · rcases letterMid_edges.mp h with hx | hr | hy
    · rcases su.cyc.hD_E i e he with ho | hre
      · exact ch.W2_cov X i hi (Or.inr (Or.inr hx)) ho
      · exact ch.S1_cov X i hi (Or.inl hx) hre
    · exact ch.S1_cov X i hi (Or.inr (Or.inl hr)) ((su.rail_props _ hA1 hA2).2.2.2.2.1 e hr)
    · rcases su.cyc.hD_E i e he with ho | hre
      · exact ch.W1_cov X i hi (Or.inl hy) ho
      · exact ch.S1_cov X i hi (Or.inr (Or.inr hy)) hre
  · exact ch.W1_cov X i hi (Or.inr (Or.inl h)) ((su.cyc.harc_out i).1 e h)
  · rcases letterMid_edges.mp h with hx | hr | hy
    · rcases su.cyc.hD_E i e he with ho | hre
      · exact ch.W1_cov X i hi (Or.inr (Or.inr hx)) ho
      · exact ch.S2_cov X i hi (Or.inl hx) hre
    · exact ch.S2_cov X i hi (Or.inr (Or.inl hr)) ((su.rail_props _ hB1 hB2).2.2.2.2.1 e hr)
    · rcases su.cyc.hD_E i e he with ho | hre
      · exact ch.W2_cov X i hi (Or.inl hy) ho
      · exact ch.S2_cov X i hi (Or.inr (Or.inr hy)) hre
  · exact ch.W2_cov X i hi (Or.inr (Or.inl h)) ((su.cyc.harc_out i).2 e h)

end Chords

end LetterCrossSetup

end

end MinorDecomp
