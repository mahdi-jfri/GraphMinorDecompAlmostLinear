module

public import MinorDecomp.Nest.Lemma107LetterHandleRuns
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.Lemma107LetterRingCells
import MinorDecomp.Wram.FastArithHook

/-!
# The sides of the traces of a handle

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) says that the trace `Γ_l` of
each level cycle separates the opening face from the outside face, and that the traces are nested:
for `l < l'` the side of `Γ_l` with the opening face lies on the side of `Γ_{l'}` with the opening
face.

We prove this for a handle as for a crosscap (`Nest/Lemma107LetterCrossSides.lean`), with eight
seams instead of four, by `LetterRingData.ring_levels` (`handle_sides`). The level cycle of a
handle crosses the seams in the order of the pieces, so we do not reverse the traces.

* The run of `D_l` in seam `j` (`level_run`) holds exactly the vertices of `D_l` inside that seam
  (`D_inR_seg`, `seg_inR`).
* The edge just before the run is in a kept cell of the piece before the seam, and the edge just
  after it in a kept cell of the piece after it (`W1_kept`, …, `SB2_kept`). So the trace reads the
  run between two flags of these pieces (`seam_harc`, from `LetterChordRing.harc_of_run`).
* The trace of `l'` meets seam `3` on the boundary `X` of family `A` beyond every node of the trace
  of `l`, since its path `A` is further out (`level_wit`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## The next place around an octagon -/

/-- No place of an octagon is its own next place. -/
theorem letterNext8_ne (i : Fin 8) : letterNext8 i ≠ i := by
  fin_cases i <;> decide

/-- Distinct places of an octagon have distinct next places. -/
theorem letterNext8_injective : Function.Injective letterNext8 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Every place of an octagon is the next place of one. -/
theorem letterNext8_surj (j : Fin 8) : ∃ p, letterNext8 p = j := by
  fin_cases j
  exacts [⟨7, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The edges just before and just after the runs -/

/-- The edge of `radX φ k` into its first contact with `Ω_g` lies outside `C_g`: the radial path
reaches its first contact from outside. -/
theorem inX_out (φ : Fin 2) (k : Fin (8 * n)) :
    su.inEdgeX φ k ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, -, -, hpath, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth φ (su.ext.sel φ k))
  have hpath' : ((su.radX φ k).subpath 0 (su.fX φ k)).IsPathIn S.graph
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := hpath
  have h1 := su.ax_lt_fX ⟨0, by wr_omega⟩ φ k
  have h2 := su.fX_lt φ k
  have hl := (su.hX_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radX φ k).edges.length + 1 = (su.radX φ k).verts.length at hl
  show (su.radX φ k).edges.getD (su.fX φ k - 1) 0 ∈ _
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact letterPath_edge_mem hpath' _
    ((Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) _).mpr
      ⟨su.fX φ k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩)

/-- The edge of `radY φ k` into its first contact with `Ω_g` lies outside `C_g`. -/
theorem inY_out (φ : Fin 2) (k : Fin (8 * n)) :
    su.inEdgeY φ k ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, -, -, hpath, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hY_orth φ (su.ext.sel φ k))
  have hpath' : ((su.radY φ k).subpath 0 (su.fY φ k)).IsPathIn S.graph
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := hpath
  have h1 := su.ay_lt_fY ⟨0, by wr_omega⟩ φ k
  have h2 := su.fY_lt φ k
  have hl := (su.hY_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radY φ k).edges.length + 1 = (su.radY φ k).verts.length at hl
  show (su.radY φ k).edges.getD (su.fY φ k - 1) 0 ∈ _
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact letterPath_edge_mem hpath' _
    ((Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) _).mpr
      ⟨su.fY φ k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩)

/-- The edge of `radX φ k` into its first contact is on the part of `radX φ k` in level `i`. -/
theorem inX_mem (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    su.inEdgeX φ k ∈ (su.partX i φ k).edges := by
  have h1 := su.ax_lt_fX i φ k
  have h2 := su.fX_le φ k
  have hb : su.ext.bX0 φ (su.ext.sel φ k) + 1 < (su.radX φ k).verts.length := su.ext.hbX0 _ _
  have hl := (su.hX_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radX φ k).edges.length + 1 = (su.radX φ k).verts.length at hl
  show (su.radX φ k).edges.getD (su.fX φ k - 1) 0 ∈
    ((su.radX φ k).subpath (su.cyc.ax i φ k) (su.ext.bX0 φ (su.ext.sel φ k))).edges
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Path.mem_subpath_edges_iff (su.cyc.hax i φ k).le (by wr_omega) _).mpr
    ⟨su.fX φ k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩

/-- The edge of `radY φ k` into its first contact is on the part of `radY φ k` in level `i`. -/
theorem inY_mem (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    su.inEdgeY φ k ∈ (su.partY i φ k).edges := by
  have h1 := su.ay_lt_fY i φ k
  have h2 := su.fY_le φ k
  have hb : su.ext.bY0 φ (su.ext.sel φ k) + 1 < (su.radY φ k).verts.length := su.ext.hbY0 _ _
  have hl := (su.hY_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radY φ k).edges.length + 1 = (su.radY φ k).verts.length at hl
  show (su.radY φ k).edges.getD (su.fY φ k - 1) 0 ∈
    ((su.radY φ k).subpath (su.cyc.ay i φ k) (su.ext.bY0 φ (su.ext.sel φ k))).edges
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Path.mem_subpath_edges_iff (su.cyc.hay i φ k).le (by wr_omega) _).mpr
    ⟨su.fY φ k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩

/-- The first edge of an inner path is on its path middle and in the rectangle of its family. -/
theorem railFirst_mem (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) :
    su.railFirst φ k ∈ (su.railMid i φ k).edges ∧
      su.railFirst φ k ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect := by
  obtain ⟨hQ, h2, -, -, hE, -⟩ := su.rail_props φ k hk1 hk2
  have h : su.railFirst φ k ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).edges :=
    LetterCrossSetup.letter_getD_mem_edges (by have := hQ.2.2.1; wr_omega)
  exact ⟨letterMid_edges.mpr (Or.inr (Or.inl h)), hE _ h⟩

/-- The last edge of an inner path is on its path middle and in the rectangle of its family. -/
theorem railLast_mem (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) :
    su.railLast φ k ∈ (su.railMid i φ k).edges ∧
      su.railLast φ k ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect := by
  obtain ⟨hQ, h2, -, -, hE, -⟩ := su.rail_props φ k hk1 hk2
  have h : su.railLast φ k ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).edges :=
    LetterCrossSetup.letter_getD_mem_edges (by have := hQ.2.2.1; wr_omega)
  exact ⟨letterMid_edges.mpr (Or.inr (Or.inl h)), hE _ h⟩

/-! ## The runs and the seams -/

/-- **A vertex of a path middle on `Ω_g` is on one of its two runs.** On a radial path, it comes at
or after the first contact (`letterFirst_le`). The pushed path meets `Ω_g` only at its restriction
points (`rail_inner`), which end the runs. -/
theorem mid_seg (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.railMid i φ k).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    v ∈ (su.segX φ k).verts ∨ v ∈ (su.segY φ k).verts := by
  have hbX : su.ext.bX0 φ (su.ext.sel φ k) + 1 < (su.radX φ k).verts.length := su.ext.hbX0 _ _
  have hbY : su.ext.bY0 φ (su.ext.sel φ k) + 1 < (su.radY φ k).verts.length := su.ext.hbY0 _ _
  rcases (su.cyc.hmid_verts i φ k v).mp hv with h | h | h
  · obtain ⟨q, -, hq2, hq, rfl⟩ := (Path.mem_subpath_verts_iff (su.cyc.hax i φ k).le
      (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mp h
    left
    exact (Path.mem_subpath_verts_iff (su.fX_le φ k) (by wr_omega) _).mpr
      ⟨q, letterFirst_le su.ext.rc hq hΩ, hq2, hq, rfl⟩
  · by_cases h1 : v = su.cX φ k
    · left
      rw [h1]
      exact (Path.mem_subpath_verts_iff (su.fX_le φ k) (by wr_omega) _).mpr
        ⟨_, su.fX_le φ k, le_refl _, _, rfl⟩
    by_cases h2 : v = su.cY φ k
    · right
      rw [h2]
      exact (Path.mem_subpath_verts_iff (su.fY_le φ k) (by wr_omega) _).mpr
        ⟨_, su.fY_le φ k, le_refl _, _, rfl⟩
    exact ((su.rail_inner h h1 h2).2 hΩ).elim
  · obtain ⟨q, -, hq2, hq, rfl⟩ := (Path.mem_subpath_verts_iff (su.cyc.hay i φ k).le
      (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mp h
    right
    exact (Path.mem_subpath_verts_iff (su.fY_le φ k) (by wr_omega) _).mpr
      ⟨q, letterFirst_le su.ext.rc hq hΩ, hq2, hq, rfl⟩

/-- **A vertex of a level cycle on `Ω_g` is on one of its eight runs**: it is on a path middle
(`D_Ω_mid`), and there on a run (`mid_seg`). -/
theorem D_Ω_seg (i : Fin (3 * n + 3)) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ∃ j, v ∈ (su.seg i j).verts := by
  obtain ⟨φ, k, hk, hvk⟩ := su.D_Ω_mid i hv hΩ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  fin_cases φ <;> rcases hk with rfl | rfl <;> rcases su.mid_seg i _ _ hvk hΩ with h | h
  exacts [⟨3, h⟩, ⟨4, h⟩, ⟨0, h⟩, ⟨7, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨6, h⟩, ⟨5, h⟩]

/-- The runs of a level cycle lie on it: each is on the part of a radial path in its path middle. -/
theorem seg_D (i : Fin (3 * n + 3)) (j : Fin 8) {v : ℕ} (hv : v ∈ (su.seg i j).verts) :
    v ∈ (su.cyc.D i).verts := by
  have hX : ∀ φ {k : Fin (8 * n)}, k ∈ [letterRailA hn i, letterRailB hn i] →
      v ∈ (su.segX φ k).verts → v ∈ (su.cyc.D i).verts := fun φ k hk h =>
    su.partX_D i φ hk (letterSub_mono₂ (su.ax_lt_fX i φ k).le (su.fX_le φ k) le_rfl
      (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) h)
  have hY : ∀ φ {k : Fin (8 * n)}, k ∈ [letterRailA hn i, letterRailB hn i] →
      v ∈ (su.segY φ k).verts → v ∈ (su.cyc.D i).verts := fun φ k hk h =>
    su.partY_D i φ hk (letterSub_mono₂ (su.ay_lt_fY i φ k).le (su.fY_le φ k) le_rfl
      (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) h)
  fin_cases j
  exacts [hX 0 (k := letterRailB hn i) (by simp) hv, hX 1 (k := letterRailA hn i) (by simp) hv,
    hY 1 (k := letterRailA hn i) (by simp) hv, hX 0 (k := letterRailA hn i) (by simp) hv,
    hY 0 (k := letterRailA hn i) (by simp) hv, hY 1 (k := letterRailB hn i) (by simp) hv,
    hX 1 (k := letterRailB hn i) (by simp) hv, hY 0 (k := letterRailB hn i) (by simp) hv]

/-- Each run holds a vertex of `Ω_g`: its restriction point. -/
theorem seg_crop (i : Fin (3 * n + 3)) (j : Fin 8) :
    ∃ v ∈ (su.seg i j).verts, v ∈ su.ext.rc.Ω_g := by
  have hX : ∀ φ k, su.cX φ k ∈ (su.segX φ k).verts ∧ su.cX φ k ∈ su.ext.rc.Ω_g := fun φ k =>
    ⟨(Path.mem_subpath_verts_iff (su.fX_le φ k) (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
      ⟨_, su.fX_le φ k, le_refl _, _, rfl⟩, su.cX_Ω φ k⟩
  have hY : ∀ φ k, su.cY φ k ∈ (su.segY φ k).verts ∧ su.cY φ k ∈ su.ext.rc.Ω_g := fun φ k =>
    ⟨(Path.mem_subpath_verts_iff (su.fY_le φ k) (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mpr
      ⟨_, su.fY_le φ k, le_refl _, _, rfl⟩, su.cY_Ω φ k⟩
  fin_cases j
  exacts [⟨_, hX 0 _⟩, ⟨_, hX 1 _⟩, ⟨_, hY 1 _⟩, ⟨_, hX 0 _⟩, ⟨_, hY 0 _⟩, ⟨_, hY 1 _⟩,
    ⟨_, hX 1 _⟩, ⟨_, hY 0 _⟩]

/-- A level cycle below the extra level misses the pushed paths `a*` and `b*`: they lie strictly
between the two paths of the level (`hfull_miss`). -/
theorem D_rail_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k = su.aS ∨ k = su.bS) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts)
    (h : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts) : False := by
  obtain ⟨-, hAa, hBb, -⟩ := su.level_rails i hi
  have hab := su.aS_lt_bS
  rw [Fin.lt_def] at hAa hBb hab
  have h1 : (letterRailA hn i).1 < k.1 := by rcases hk with rfl | rfl <;> wr_omega
  have h2 : k.1 < (letterRailB hn i).1 := by rcases hk with rfl | rfl <;> wr_omega
  refine Set.disjoint_left.mp (su.cyc.hfull_miss i φ k h1 h2) ?_ hv
  exact letterMid_mem_full (su.cyc.hax (letterEx n) φ k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) (su.cyc.hay (letterEx n) φ k).le
    ((su.cyc.hmid_verts (letterEx n) φ k v).mpr (Or.inr (Or.inl h)))

namespace Chords

variable {su} (ch : su.Chords)

/-- **A run of level `i` on `Ω_g` lies inside its seam.** A run is on the radial path of a path of
the level, up to its restriction point, and there inside the seam at the end of that boundary
(`XA_idx`, `XB_idx`, `YA_idx`, `YB_idx`). -/
theorem seg_inR (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (j : Fin 8) {v : ℕ}
    (hv : v ∈ (su.seg i j).verts) (hΩ : v ∈ su.ext.rc.Ω_g) : v ∈ ch.labels.inR j := by
  have hpX : ∀ φ k, v ∈ (su.segX φ k).verts → v ∈ (su.preX φ k).verts := fun φ k h =>
    letterSub_mono₂ (Nat.zero_le _) (su.fX_le φ k) le_rfl (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) h
  have hpY : ∀ φ k, v ∈ (su.segY φ k).verts → v ∈ (su.preY φ k).verts := fun φ k h =>
    letterSub_mono₂ (Nat.zero_le _) (su.fY_le φ k) le_rfl (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) h
  have hmem : ∀ {l : List ℕ} {a b : ℕ}, v ∈ l → a ≤ l.idxOf v → l.idxOf v < b →
      v ∈ (letterSlice l a b).reverse := fun h1 h2 h3 =>
    List.mem_reverse.mpr (letterSlice_mem h1 h2 h3)
  fin_cases j
  · obtain ⟨h1, h2, h3, h4⟩ := su.XB_idx i hi 0 (hpX 0 _ hv) hΩ
    exact hmem h1 (by simp only [b0p]; wr_omega) (by wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.XA_idx i hi 1 (hpX 1 _ hv) hΩ
    exact letterSlice_mem h1 h2 (by simp only [b1p]; wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.YA_idx i hi 1 (hpY 1 _ hv) hΩ
    exact hmem h1 (by simp only [b2p]; wr_omega) (by wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.XA_idx i hi 0 (hpX 0 _ hv) hΩ
    exact letterSlice_mem h1 h2 (by simp only [b3p]; wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.YA_idx i hi 0 (hpY 0 _ hv) hΩ
    exact hmem h1 (by simp only [b4p]; wr_omega) (by wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.YB_idx i hi 1 (hpY 1 _ hv) hΩ
    exact letterSlice_mem h1 h2 (by simp only [b5p]; wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.XB_idx i hi 1 (hpX 1 _ hv) hΩ
    exact hmem h1 (by simp only [b6p]; wr_omega) (by wr_omega)
  · obtain ⟨h1, h2, h3, h4⟩ := su.YB_idx i hi 0 (hpY 0 _ hv) hΩ
    exact letterSlice_mem h1 h2 (by simp only [b7p]; wr_omega)

/-- The labels inside the seams are on `Ω_g`: they are on the boundaries. -/
theorem inR_Ω (j : Fin 8) {v : ℕ} (hv : v ∈ ch.labels.inR j) : v ∈ su.ext.rc.Ω_g := by
  fin_cases j
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset (List.mem_reverse.mp hv))
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset (List.mem_reverse.mp hv))
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset (List.mem_reverse.mp hv))
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset (List.mem_reverse.mp hv))
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset hv)

/-- **A vertex of a level cycle inside seam `j` is on run `j`.** It is on `Ω_g`, so on some run
(`D_Ω_seg`), and that run lies inside its own seam (`seg_inR`). The seams have no common inner
label. -/
theorem D_inR_seg (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {j : Fin 8} {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hj : v ∈ ch.labels.inR j) : v ∈ (su.seg i j).verts := by
  obtain ⟨j₀, h₀⟩ := su.D_Ω_seg i hv (ch.inR_Ω j hj)
  obtain ⟨_, _, _, _, _, _, _, _, _, hRR, _⟩ := LetterRingLabels.blocks ch.labels_nodup
  obtain rfl := hRR j₀ j v (ch.seg_inR i hi j₀ h₀ (ch.inR_Ω j hj)) hj
  exact h₀

/-- The corners of the seams are on `Ω_g`: the corners `a j` are the ends of the boundaries, and the
corners `b j` are on the boundaries. -/
theorem corner_Ω (j : Fin 8) :
    ch.labels.a j ∈ su.ext.rc.Ω_g ∧ ch.labels.b j ∈ su.ext.rc.Ω_g := by
  have hX : ∀ φ q, q < (su.Xb φ).length → (su.Xb φ).getD q 0 ∈ su.ext.rc.Ω_g := fun φ q hq =>
    su.Xb_Ω (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hY : ∀ φ q, q < (su.Yb φ).length → (su.Yb φ).getD q 0 ∈ su.ext.rc.Ω_g := fun φ q hq =>
    su.Yb_Ω (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hx1 : ∀ φ, su.x1' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Xb_Ω ((letterSlice_sublist _ 0 1).subset (by rw [su.Xb_first φ]; simp))
  have hxR : ∀ φ, su.xR' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Xb_Ω ((letterSlice_sublist _ _ _).subset (by rw [su.Xb_last φ]; simp))
  have hyR : ∀ φ, su.yR' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Yb_Ω ((letterSlice_sublist _ 0 1).subset (by rw [su.Yb_first φ]; simp))
  have hy1 : ∀ φ, su.y1' φ ∈ su.ext.rc.Ω_g := fun φ =>
    su.Yb_Ω ((letterSlice_sublist _ _ _).subset (by rw [su.Yb_last φ]; simp))
  obtain ⟨⟨-, a0⟩, ⟨-, b0⟩, ⟨-, c0⟩, ⟨-, d0⟩, ⟨-, e0⟩, ⟨-, f0⟩, ⟨-, g0⟩, ⟨-, h0⟩⟩ := su.ends_pos 0
  obtain ⟨⟨-, a1⟩, ⟨-, b1⟩, ⟨-, c1⟩, ⟨-, d1⟩, ⟨-, e1⟩, ⟨-, f1⟩, ⟨-, g1⟩, ⟨-, h1⟩⟩ := su.ends_pos 1
  fin_cases j
  · exact ⟨hxR 0, hX 0 _ (by simp only [b0p]; wr_omega)⟩
  · exact ⟨hx1 1, hX 1 _ (by simp only [b1p]; wr_omega)⟩
  · exact ⟨hy1 1, hY 1 _ (by simp only [b2p]; wr_omega)⟩
  · exact ⟨hx1 0, hX 0 _ (by simp only [b3p]; wr_omega)⟩
  · exact ⟨hy1 0, hY 0 _ (by simp only [b4p]; wr_omega)⟩
  · exact ⟨hyR 1, hY 1 _ (by simp only [b5p]; wr_omega)⟩
  · exact ⟨hxR 1, hX 1 _ (by simp only [b6p]; wr_omega)⟩
  · exact ⟨hyR 0, hY 0 _ (by simp only [b7p]; wr_omega)⟩

namespace PieceRing

variable {ch} (X : ch.PieceRing)

/-- **A level cycle below the extra level misses the nodes of the eight cuts.** The cuts of the
annulus chords run on their paths (`D_pathW_off`), and those of the rectangle chords on the paths
`a*` and `b*` (`D_rail_off`). -/
theorem D_off_nds (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (j : Fin 8) : v ∉ (X.toChordRing.ch j).nds := by
  obtain ⟨hW1, hW2, hW3, hW4⟩ := su.D_pathW_off i hi hv
  fin_cases j
  · exact fun h => hW1 ((ch.W1_nds v).mp h).1
  · exact fun h => su.D_rail_off i hi 1 (Or.inl rfl) hv ((ch.S1_nds 1 v).mp h).1
  · exact fun h => hW4 ((ch.W4_nds v).mp h).1
  · exact fun h => su.D_rail_off i hi 0 (Or.inl rfl) hv ((ch.S1_nds 0 v).mp h).1
  · exact fun h => hW3 ((ch.W3_nds v).mp h).1
  · exact fun h => su.D_rail_off i hi 1 (Or.inr rfl) hv
      (List.mem_reverse.mp ((ch.S2_nds 1 v).mp h).1)
  · exact fun h => hW2 ((ch.W2_nds v).mp h).1
  · exact fun h => su.D_rail_off i hi 0 (Or.inr rfl) hv
      (List.mem_reverse.mp ((ch.S2_nds 0 v).mp h).1)

/-- A flag of the trace of a level cycle is a good flag of a piece. It is the chord of a cell of
the child sphere between two vertices of the level cycle. That cell is a kept cell of a source,
and the two vertices are off the cut (`D_off_nds`), so they are not consecutive nodes of it
(`LetterChordRing.kept_flag`). -/
theorem trace_good (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ) :
    ∀ c ∈ Γ, ∃ q, X.toChordRing.GoodFlag q c := by
  intro c hc
  obtain ⟨t, a, ha, b, hb, hab, haD, -, -, rfl⟩ := hΓ.2.2.2.2.2.2.1 c hc
  obtain ⟨q, j, -, hkj, hcq, -, -, hC⟩ := X.toChordRing.cellRefs_spec t
  rw [hcq] at ha hb
  refine ⟨q, ?_⟩
  rw [hC]
  exact X.toChordRing.kept_flag X.cr_hon X.cr_hsrc X.cr_hoff hkj ha hb hab
    (fun h => X.D_off_nds i hi haD q (LetterChord.IsStep.mem _ h).1)

end PieceRing

/-! ## The traces cross the seams in order -/

set_option maxHeartbeats 1000000 in
/-- **A trace crosses seam `j` once**. Take the run of the level cycle in seam
`j`, entered from a kept cell of the piece `jb` before the seam and left into a kept cell of the
piece `j` after it. Its nodes are the nodes of the level cycle inside seam `j` (`D_inR_seg`,
`seg_inR`). So the trace has two flags, of piece `jb` and of piece `j`, whose labels in between
are the nodes of the run (`harc_of_run`, with the seams shifted by one place). -/
theorem seam_harc (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ)
    {j jb : Fin 8} (hj : letterNext8 jb = j) {W : List ℕ} {s m : ℕ}
    (hrun : LetterRun (su.cyc.D i).verts (su.cyc.D i).edges W (su.runIn i j) (su.runOut i j) s m)
    (hW : ∀ v, v ∈ W ↔ v ∈ (su.seg i j).verts)
    (hkb : ∃ τ : Fin (X.toChordRing.cs jb).length,
      (X.toChordRing.ch jb).KeptCell (X.toChordRing.refs jb) τ ∧
      su.runIn i j ∈ (X.toChordRing.cs jb)[τ].edges)
    (hka : ∃ τ : Fin (X.toChordRing.cs j).length,
      (X.toChordRing.ch j).KeptCell (X.toChordRing.refs j) τ ∧
      su.runOut i j ∈ (X.toChordRing.cs j)[τ].edges) :
    ∃ (b a : ℕ) (hb : b < Γ.length) (ha : a < Γ.length),
      ch.labels.sc (X.toChordRing.pieceOf 0 Γ[b]) = j ∧ X.toChordRing.pieceOf 0 Γ[a] = j ∧
      ∀ d {v : ℕ},
        X.toChordRing.toRing.fin.A.lab (Γ[(b + d + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) =
          some v →
        (d < (a + Γ.length - b) % Γ.length → ∀ j', v ∈ ch.labels.inR j' → j' = j) ∧
        ((a + Γ.length - b) % Γ.length ≤ d → d < Γ.length → v ∉ ch.labels.inR j) := by
  obtain ⟨τ, hτ, heτ⟩ := hkb
  obtain ⟨τ', hτ', heτ'⟩ := hka
  have hgood := X.trace_good i hi hΓ
  have hnd := (su.cyc.hD_cyc i).2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, hRR, _⟩ := LetterRingLabels.blocks ch.labels_nodup
  -- A vertex of the level cycle inside seam `j₂` is on the run exactly when `j₂ = j`.
  have hR : ∀ x < (su.cyc.D i).verts.length, ∀ j₂,
      (su.cyc.D i).verts.getD x 0 ∈ ch.labels.inR j₂ → (j₂ = j ↔ s ≤ x ∧ x < s + m) := by
    intro x hx j₂ hv
    have hvD : (su.cyc.D i).verts.getD x 0 ∈ (su.cyc.D i).verts := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    constructor
    · rintro rfl
      exact (hrun.mem_iff hnd hx).mp ((hW _).mpr (ch.D_inR_seg i hi hvD hv))
    · intro hxr
      have hseg := (hW _).mp ((hrun.mem_iff hnd hx).mpr hxr)
      exact hRR j₂ j _ hv (ch.seg_inR i hi j hseg (ch.inR_Ω j₂ hv))
  have hR' : ∀ x < (su.cyc.D i).verts.length, ∀ j'',
      (su.cyc.D i).verts.getD x 0 ∈ ch.labels.inR (letterNext8 j'') →
        (j'' = jb ↔ s ≤ x ∧ x < s + m) := by
    intro x hx j'' hv
    rw [← hR x hx _ hv, ← hj]
    exact ⟨fun h => h ▸ rfl, fun h => letterNext8_injective h⟩
  -- A node inside the run: the restriction point of its radial path.
  obtain ⟨v₀, hv₀, hΩ₀⟩ := su.seg_crop i j
  obtain ⟨x₀, hx₁, hx₂, hx₀⟩ := hrun.mem_of ((hW _).mpr hv₀)
  have hin : ∃ x, s ≤ x ∧ x < s + m ∧
      X.toChordRing.toRing.fin.A.IsNode ((su.cyc.D i).verts.getD x 0) :=
    ⟨x₀, hx₁, hx₂, by rw [hx₀]; exact X.D_Ω_node letterHandleCov i hi (su.seg_D i j hv₀) hΩ₀⟩
  -- A node outside the run: the restriction point of the next run.
  obtain ⟨v₁, hv₁, hΩ₁⟩ := su.seg_crop i (letterNext8 j)
  obtain ⟨y, hy, hyv⟩ := List.mem_iff_getElem.mp (su.seg_D i _ hv₁)
  have hyv' : (su.cyc.D i).verts.getD y 0 = v₁ := by rw [List.getD_eq_getElem _ _ hy, hyv]
  have hout : ∃ y < (su.cyc.D i).verts.length, (y < s ∨ s + m ≤ y) ∧
      X.toChordRing.toRing.fin.A.IsNode ((su.cyc.D i).verts.getD y 0) := by
    have hnode := X.D_Ω_node letterHandleCov i hi (su.seg_D i _ hv₁) hΩ₁
    refine ⟨y, hy, ?_, by rw [hyv']; exact hnode⟩
    by_contra hc
    have h1 := ch.seg_inR i hi _ hv₁ hΩ₁
    rw [← hyv'] at h1
    exact letterNext8_ne j ((hR y hy _ h1).mpr (by wr_omega))
  obtain ⟨b, a, hb, ha, h1, h2, h3⟩ := X.toChordRing.harc_of_run 0 hΓ hgood
    (fun p => ch.labels.inR (letterNext8 p)) (j := jb) (j' := j) (s := s) (m := m)
    hrun.one_le hrun.le hin hout hτ (by rw [hrun.edge_in]; exact heτ) hτ'
    (by rw [hrun.edge_out]; exact heτ') hR'
  refine ⟨b, a, hb, ha, by rw [h1]; exact hj, h2, fun d v hv =>
    ⟨fun hd j' hj' => ?_, fun hd hdl hjv => (h3 d hv).2 hd hdl (by rw [hj]; exact hjv)⟩⟩
  obtain ⟨p, rfl⟩ := letterNext8_surj j'
  rw [(h3 d hv).1 hd p hj', hj]

set_option maxHeartbeats 2000000 in
/-- **A trace crosses each seam once, in the order of the pieces**. The run of
the level cycle in seam `j` (`level_run`) is entered from the piece before the seam and left into
the piece after it (`seam_harc`). The edges of the radial paths into their first contacts are
outside `C_g` (`inX_out`, `inY_out`) and kept by the annulus chord of that radial path, and the end
edges of the paths are kept by the rectangle chord of that path. -/
theorem level_harc (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ) (j : Fin 8) :
    ∃ (b a : ℕ) (hb : b < Γ.length) (ha : a < Γ.length),
      ch.labels.sc (X.toChordRing.pieceOf 0 Γ[b]) = j ∧ X.toChordRing.pieceOf 0 Γ[a] = j ∧
      ∀ d {v : ℕ},
        X.toChordRing.toRing.fin.A.lab (Γ[(b + d + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) =
          some v →
        (d < (a + Γ.length - b) % Γ.length → ∀ j', v ∈ ch.labels.inR j' → j' = j) ∧
        ((a + Γ.length - b) % Γ.length ≤ d → d < Γ.length → v ∉ ch.labels.inR j) := by
  have hA := level_inner (hn := hn) i (k := letterRailA hn i) (by simp)
  have hB := level_inner (hn := hn) i (k := letterRailB hn i) (by simp)
  obtain ⟨W, s', m, hrun, hW⟩ := su.level_run i j
  fin_cases j
  · obtain ⟨he, her⟩ := su.railFirst_mem i 0 hB.1 hB.2
    exact ch.seam_harc X i hi hΓ (jb := 7) rfl hrun hW (ch.SA2_kept X i hi he her)
      (ch.W1_kept X i hi (Or.inl (su.inX_mem i 0 _)) (su.inX_out 0 _))
  · obtain ⟨he, her⟩ := su.railFirst_mem i 1 hA.1 hA.2
    exact ch.seam_harc X i hi hΓ (jb := 0) rfl hrun hW
      (ch.W1_kept X i hi (Or.inr (Or.inr (su.inX_mem i 1 _))) (su.inX_out 1 _))
      (ch.SB1_kept X i hi he her)
  · obtain ⟨he, her⟩ := su.railLast_mem i 1 hA.1 hA.2
    exact ch.seam_harc X i hi hΓ (jb := 1) rfl hrun hW (ch.SB1_kept X i hi he her)
      (ch.W4_kept X i hi (Or.inl (su.inY_mem i 1 _)) (su.inY_out 1 _))
  · obtain ⟨he, her⟩ := su.railFirst_mem i 0 hA.1 hA.2
    exact ch.seam_harc X i hi hΓ (jb := 2) rfl hrun hW
      (ch.W4_kept X i hi (Or.inr (Or.inr (su.inX_mem i 0 _))) (su.inX_out 0 _))
      (ch.SA1_kept X i hi he her)
  · obtain ⟨he, her⟩ := su.railLast_mem i 0 hA.1 hA.2
    exact ch.seam_harc X i hi hΓ (jb := 3) rfl hrun hW (ch.SA1_kept X i hi he her)
      (ch.W3_kept X i hi (Or.inl (su.inY_mem i 0 _)) (su.inY_out 0 _))
  · obtain ⟨he, her⟩ := su.railLast_mem i 1 hB.1 hB.2
    exact ch.seam_harc X i hi hΓ (jb := 4) rfl hrun hW
      (ch.W3_kept X i hi (Or.inr (Or.inr (su.inY_mem i 1 _))) (su.inY_out 1 _))
      (ch.SB2_kept X i hi he her)
  · obtain ⟨he, her⟩ := su.railFirst_mem i 1 hB.1 hB.2
    exact ch.seam_harc X i hi hΓ (jb := 5) rfl hrun hW (ch.SB2_kept X i hi he her)
      (ch.W2_kept X i hi (Or.inl (su.inX_mem i 1 _)) (su.inX_out 1 _))
  · obtain ⟨he, her⟩ := su.railLast_mem i 0 hB.1 hB.2
    exact ch.seam_harc X i hi hΓ (jb := 6) rfl hrun hW
      (ch.W2_kept X i hi (Or.inr (Or.inr (su.inY_mem i 0 _))) (su.inY_out 0 _))
      (ch.SA2_kept X i hi he her)

/-- **No trace reads a corner.** A label of a trace is a node of the level cycle. A corner is on
`Ω_g` (`corner_Ω`), so it would be on a run of the level cycle (`D_Ω_seg`), hence inside a seam
(`seg_inR`). But the corners are not inside any seam. -/
theorem level_corner (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ) :
    ∀ c ∈ Γ, ∀ j, X.toChordRing.toRing.fin.A.lab c ≠ some (ch.labels.a j) ∧
      X.toChordRing.toRing.fin.A.lab c ≠ some (ch.labels.b j) := by
  obtain ⟨_, _, _, _, _, hRc, _⟩ := LetterRingLabels.blocks ch.labels_nodup
  intro c hc j
  obtain ⟨v, hvD, hv⟩ := (hΓ.2.2.1 c hc).1
  rw [hv]
  have key : v ∈ su.ext.rc.Ω_g → ∃ j', v ∈ ch.labels.inR j' := fun hΩ => by
    obtain ⟨j₀, h₀⟩ := su.D_Ω_seg i hvD hΩ
    exact ⟨j₀, ch.seg_inR i hi j₀ h₀ hΩ⟩
  constructor
  · intro h
    obtain rfl := Option.some_inj.mp h
    obtain ⟨j', hj'⟩ := key (ch.corner_Ω j).1
    exact (hRc j j' _ hj').1 rfl
  · intro h
    obtain rfl := Option.some_inj.mp h
    obtain ⟨j', hj'⟩ := key (ch.corner_Ω j).2
    exact (hRc j j' _ hj').2 rfl

/-- **The witness of the nesting**. For levels `l < l'`, the first contact of
`radX` of path `A` of family `A` of level `l'` with `Ω_g` is a node of the trace of `l'` inside
seam `3`. Every node of the trace of `l` inside seam `3` is on `radX` of path `A` of family `A` of
level `l`, which comes earlier on the boundary since its path is smaller (`X_order`). -/
theorem level_wit (X : ch.PieceRing) {l l' : Fin (3 * n + 3)} (hl' : l'.1 < 3 * n + 2)
    (hll : l < l') {Γ Γ' : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D l) Γ)
    (hΓ' : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D l') Γ') :
    ∃ j, ∃ v ∈ ch.labels.inR j, (∃ c ∈ Γ', X.toChordRing.toRing.fin.A.lab c = some v) ∧
      ∀ c ∈ Γ, ∀ w, X.toChordRing.toRing.fin.A.lab c = some w → w ∈ ch.labels.inR j →
        (ch.labels.seam j).idxOf w ≤ (ch.labels.seam j).idxOf v := by
  have hl : l.1 < 3 * n + 2 := by have : l.1 < l'.1 := hll; wr_omega
  obtain ⟨hA1, -, -, -⟩ := su.level_rails l hl
  have hA2' := (level_inner (hn := hn) l' (k := letterRailA hn l') (by simp)).2
  have hAA : letterRailA hn l < letterRailA hn l' := by
    show (letterRailA hn l).1 < (letterRailA hn l').1
    simp only [letterRailA]; have : l.1 < l'.1 := hll; wr_omega
  have hvseg : su.wX 0 (letterRailA hn l') ∈ (su.segX 0 (letterRailA hn l')).verts :=
    (Path.mem_subpath_verts_iff (su.fX_le 0 _) (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
      ⟨_, le_rfl, su.fX_le 0 _, su.fX_lt 0 _, rfl⟩
  have hvD := su.seg_D l' 3 hvseg
  have hvΩ := su.wX_Ω 0 (letterRailA hn l')
  have hvR := ch.seg_inR l' hl' 3 hvseg hvΩ
  refine ⟨3, su.wX 0 (letterRailA hn l'), hvR,
    (hΓ'.2.2.2.1 _).mpr ⟨hvD, X.D_Ω_node letterHandleCov l' hl' hvD hvΩ⟩, ?_⟩
  intro c hc w hw hwR
  have hwD := ((hΓ.2.2.2.1 w).mp ⟨c, hc, hw⟩).1
  have hwΩ := ch.inR_Ω 3 hwR
  have hwseg : w ∈ (su.segX 0 (letterRailA hn l)).verts := ch.D_inR_seg l hl hwD hwR
  have hwpre := letterSub_mono₂ (Nat.zero_le _) (su.fX_le _ _) le_rfl
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) hwseg
  have hord := su.X_order hA1 hAA hA2' hwpre hwΩ (su.wX_mem_pre 0 _) hvΩ
  have hsn := LetterRingLabels.seam_nodup ch.labels_nodup 3
  have hw1 := (letterIdxOf_mid hsn hwR).1
  have hv1 := (letterIdxOf_mid hsn hvR).1
  simp only [LetterRingLabels.seam] at hw1 hv1 ⊢
  rw [hw1, hv1]
  change w ∈ letterSlice (su.Xb 0) 1 su.b3p at hwR
  change su.wX 0 (letterRailA hn l') ∈ letterSlice (su.Xb 0) 1 su.b3p at hvR
  show (letterSlice (su.Xb 0) 1 su.b3p).idxOf w + 1 ≤
    (letterSlice (su.Xb 0) 1 su.b3p).idxOf (su.wX 0 (letterRailA hn l')) + 1
  rw [letterSlice_idxOf (su.Xb_nodup 0) hwR, letterSlice_idxOf (su.Xb_nodup 0) hvR]
  wr_omega

/-! ## The sides of the traces -/

/-- **The sides of the traces of a handle**. Take a trace of each level cycle
below the extra level. No trace has the opening face and the outside face on one side. For
`l < l'`, the side of the trace of `l` with the opening face lies on the side of the trace of `l'`
with the opening face. This is `ring_levels`. Each trace crosses each seam once, in the order of
the pieces (`level_harc`). No trace reads a corner (`level_corner`). The traces have no common
label, since the level cycles are disjoint. The trace of `l'` meets seam `3` beyond the trace of
`l` (`level_wit`). -/
theorem handle_sides (X : ch.PieceRing)
    (Γ : Fin (3 * n + 2) → List (Fin X.toChordRing.toRing.fin.A.F))
    (hΓ : ∀ l : Fin (3 * n + 2), LetterTraceProps S.graph X.toChordRing.toRing.fin.A
      X.toChordRing.cells X.toChordRing.cellRefs (su.cyc.D ⟨l.1, by wr_omega⟩) (Γ l)) :
    (∀ l, ¬ X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) X.toChordRing.toRing.fo
      X.toChordRing.toRing.ft) ∧
    ∀ l l', l < l' → ∀ z,
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) z X.toChordRing.toRing.fo →
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l') z X.toChordRing.toRing.fo := by
  have hlen : ∀ (u : Fin 8 → ℕ) (I : Fin 8 → List ℕ),
      2 ≤ ([u 0] ++ I 0 ++ [u 1] ++ I 1 ++ [u 2] ++ I 2 ++ [u 3] ++ I 3 ++ [u 4] ++ I 4 ++
        [u 5] ++ I 5 ++ [u 6] ++ I 6 ++ [u 7] ++ I 7).length := by
    intro u I; simp only [List.length_append, List.length_singleton]; wr_omega
  refine X.toChordRing.toRing.ring_levels ch.labels ch.labels_nodup letterNext8_ne
    letterNext8_injective (fun i => X.hquad i) X.hfs0 (hlen _ _) ?_ X.hfs1 (hlen _ _) ?_ Γ
    (fun l => (hΓ l).1) ?_ ?_ (fun _ => X.toChordRing.pieceOf 0) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
      ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩,
      ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩,
      ⟨7, Or.inr h⟩]
  · intro u hu
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
      ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩,
      ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩,
      ⟨7, Or.inr h⟩]
  · intro l c hc
    obtain ⟨v, -, hv⟩ := ((hΓ l).2.2.1 c hc).1
    exact ⟨v, hv⟩
  · intro l
    exact ch.level_corner X ⟨l.1, by wr_omega⟩ l.2 (hΓ l)
  · intro l c hc
    exact X.toChordRing.goodFlag_pieceOf 0 (X.trace_good ⟨l.1, by wr_omega⟩ l.2 (hΓ l) c hc)
  · intro l j
    exact ch.level_harc X ⟨l.1, by wr_omega⟩ l.2 (hΓ l) j
  · intro l l' hne c₁ hc₁ c₂ hc₂ heq
    obtain ⟨v, hv, hv'⟩ := ((hΓ l).2.2.1 c₁ hc₁).1
    obtain ⟨w, hw, hw'⟩ := ((hΓ l').2.2.1 c₂ hc₂).1
    rw [hv', hw'] at heq
    obtain rfl := Option.some_inj.mp heq
    exact Set.disjoint_left.mp
      (su.cyc.hD_disj _ _ (Fin.ne_of_val_ne (fun h => hne (Fin.ext h)))) hv hw
  · intro l l' hll
    exact ch.level_wit X (l := ⟨l.1, by wr_omega⟩) (l' := ⟨l'.1, by wr_omega⟩) l'.2 hll (hΓ l) (hΓ l')

end Chords

end LetterHandleSetup

/-- **The sides of the traces of a handle** (`LetterHandleSidesStatement`, by
`Chords.handle_sides`). -/
theorem letterHandleSides : LetterHandleSidesStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch X Γ hΓ
  exact ch.handle_sides X Γ hΓ

/-- **The traced sphere of a handle** (`LetterHandleSphereStatement`), from its three parts
(`letterHandleSphere_of`). -/
theorem letterHandleSphere : LetterHandleSphereStatement :=
  letterHandleSphere_of letterHandleCov letterHandleSeg letterHandleSides

end

end MinorDecomp
