module

public import MinorDecomp.Nest.Lemma107LetterHandleSeg
public import MinorDecomp.Nest.Lemma107LetterCrossCov
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a handle band run in the kept cells

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws each level cycle `D_l`,
`l < 3n + 2`, in the child sphere of a handle band. So every edge of `D_l` must lie in a cell
kept by one of the eight cuts. Here we prove `LetterHandleCovStatement` (`letterHandleCov`), as
for a crosscap (`Nest/Lemma107LetterCrossCov.lean`).

The cycle `D_l` uses the paths `A = 2 + l` and `B = 8n - 3 - l` of both families, which lie
outside the paths `a* < b*` of the cuts. We split its edges into eight groups:

- the edges in the rectangle of `φ` on the middle of path `A` of `φ`, kept by `S1 φ`;
- the edges in the rectangle of `φ` on the middle of path `B` of `φ`, kept by `S2 φ`;
- the edges outside `C_g` down `radX B` of family `A`, along `arc1`, and up `radX A` of family
  `B`, kept by `W1`, and likewise for `arc2`, `arc3`, `arc4` with `W2`, `W3`, `W4`.

On the radial paths, before the restriction point, the cycle may go in and out of a rectangle. So we
walk along each path from a restriction point (`LetterChord.keptCell_walk`). The walk changes source
only at points of `Ω_g` on the boundaries (`switch_Ω`). These are inner corners of the arcs of the
cuts, by the order of the radial paths on the boundaries (`XA_idx`, `XB_idx`, `YA_idx`, `YB_idx`).
Inside a run, a node off `Ω_g` is off the cut, since the cycle misses the paths of the cuts.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The parts of the radial paths -/

/-- The radial path `radX φ k` up to its restriction point. -/
abbrev preX (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))

/-- The radial path `radY φ k` up to its restriction point. -/
abbrev preY (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))

/-- The part of `radX φ k` on the level cycle of level `i`: from the cycle of the level to the
restriction point. -/
abbrev partX (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radX φ k).subpath (su.cyc.ax i φ k) (su.ext.bX0 φ (su.ext.sel φ k))

/-- The part of `radY φ k` on the level cycle of level `i`. -/
abbrev partY (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radY φ k).subpath (su.cyc.ay i φ k) (su.ext.bY0 φ (su.ext.sel φ k))

theorem partX_pre {i : Fin (3 * n + 3)} {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (h : v ∈ (su.partX i φ k).verts) : v ∈ (su.preX φ k).verts :=
  letterSub_mono₂ (Nat.zero_le _) (su.cyc.hax i φ k).le le_rfl
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) h

theorem partY_pre {i : Fin (3 * n + 3)} {φ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (h : v ∈ (su.partY i φ k).verts) : v ∈ (su.preY φ k).verts :=
  letterSub_mono₂ (Nat.zero_le _) (su.cyc.hay i φ k).le le_rfl
    (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) h

theorem partX_D (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {v : ℕ} (h : v ∈ (su.partX i φ k).verts) :
    v ∈ (su.cyc.D i).verts :=
  su.mid_D i φ hk ((su.cyc.hmid_verts i φ k v).mpr (Or.inl h))

theorem partY_D (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {v : ℕ} (h : v ∈ (su.partY i φ k).verts) :
    v ∈ (su.cyc.D i).verts :=
  su.mid_D i φ hk ((su.cyc.hmid_verts i φ k v).mpr (Or.inr (Or.inr h)))

theorem partX_De (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {e : ℕ} (h : e ∈ (su.partX i φ k).edges) :
    e ∈ (su.cyc.D i).edges :=
  (su.cyc.hD_edges i e).mpr (Or.inl ⟨φ, k, hk, letterMid_edges.mpr (Or.inl h)⟩)

theorem partY_De (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {e : ℕ} (h : e ∈ (su.partY i φ k).edges) :
    e ∈ (su.cyc.D i).edges :=
  (su.cyc.hD_edges i e).mpr (Or.inl ⟨φ, k, hk, letterMid_edges.mpr (Or.inr (Or.inr h))⟩)

theorem arc_D (i : Fin (3 * n + 3)) {P : Path}
    (hP : P ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i]) {v : ℕ}
    (h : v ∈ P.verts) : v ∈ (su.cyc.D i).verts :=
  (su.cyc.hD_verts i v).mpr (Or.inr ⟨P, hP, h⟩)

theorem arc_De (i : Fin (3 * n + 3)) {P : Path}
    (hP : P ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i]) {e : ℕ}
    (h : e ∈ P.edges) : e ∈ (su.cyc.D i).edges :=
  (su.cyc.hD_edges i e).mpr (Or.inr ⟨P, hP, h⟩)

/-- A point of `Ω_g` on the `X` radial path of a path of a level, up to its restriction point, is
pushed from the strip of its family. -/
theorem preX_inR (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {v : ℕ} (hv : v ∈ (su.preX φ k).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : su.IsInR φ v :=
  su.inX_inR (su.mem_inX (level_inner i hk).1 (level_inner i hk).2 hv hΩ)

/-- A point of `Ω_g` on the `Y` radial path of a path of a level, up to its restriction point, is
pushed from the strip of its family. -/
theorem preY_inR (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {v : ℕ} (hv : v ∈ (su.preY φ k).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : su.IsInR φ v :=
  su.inY_inR (su.mem_inY (level_inner i hk).1 (level_inner i hk).2 hv hΩ)

/-- A pushed path lies on its full path. -/
theorem rail_full (φ : Fin 2) (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts) :
    v ∈ (P_paths φ (su.ext.sel φ k)).verts :=
  su.mid_full ⟨0, by wr_omega⟩ φ k ((su.cyc.hmid_verts ⟨0, by wr_omega⟩ φ k v).mpr (Or.inr (Or.inl hv)))

/-- **The edges of a path middle are outside `C_g` or in the rectangle of its family**: on the
radial paths by `hbx_E` and `hby_E`, and on the pushed path by `rail_props`. -/
theorem mid_E (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) {e : ℕ} (h : e ∈ (su.railMid i φ k).edges) :
    e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∨
      e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect := by
  have hbX : su.ext.bX0 φ (su.ext.sel φ k) + 1 < (su.radX φ k).verts.length := su.ext.hbX0 _ _
  have hbY : su.ext.bY0 φ (su.ext.sel φ k) + 1 < (su.radY φ k).verts.length := su.ext.hbY0 _ _
  have hlX := (su.hX_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radX φ k).edges.length + 1 = (su.radX φ k).verts.length at hlX
  have hlY := (su.hY_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radY φ k).edges.length + 1 = (su.radY φ k).verts.length at hlY
  rcases letterMid_edges.mp h with hx | hr | hy
  · exact su.prep.hbx_E φ k hk1 hk2 e (letterSubpath_edges_mono (P := su.radX φ k)
      (Nat.zero_le _) (su.cyc.hax i φ k).le (by wr_omega) e hx)
  · exact Or.inr ((su.rail_props φ k hk1 hk2).2.2.2.2.1 e hr)
  · exact su.prep.hby_E φ k hk1 hk2 e (letterSubpath_edges_mono (P := su.radY φ k)
      (Nat.zero_le _) (su.cyc.hay i φ k).le (by wr_omega) e hy)

/-! ## The two kinds of source along a path -/

/-- An edge outside `C_g` lies in a cell of the annulus. -/
theorem outer_cell {e : ℕ} (he : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t : Fin su.ext.rc.outerCells.length, e ∈ su.ext.rc.outerCells[t].edges := by
  obtain ⟨c, hc, hec⟩ := (letterAnnulus_cells su.ext.rc su.msA).2.2.2.2 e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨t, ht⟩, hec⟩

/-- An edge of the rectangle of `φ` lies in a cell of the rectangle. -/
theorem rect_cell (φ : Fin 2) {e : ℕ} (he : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect) :
    ∃ t : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
      e ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[t].edges := by
  obtain ⟨c, hc, hec⟩ := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).2.2.2.2 e he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨t, ht⟩, hec⟩

/-- **A path changes source on `Ω_g`.** Where an edge outside `C_g` meets an edge of a rectangle
along a path, the common vertex is in a cell of each source, so it is on `Ω_g`. -/
theorem switch_Ω {Q : Path} {V E : Set ℕ} (hQ : Q.IsPathIn S.graph V E) {k : ℕ}
    (hk : k + 1 < Q.edges.length) {φ : Fin 2}
    (h : (Q.edges[k] ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∧
        Q.edges[k + 1] ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect) ∨
      (Q.edges[k] ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect ∧
        Q.edges[k + 1] ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)) :
    Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g := by
  have hA := (letterAnnulus_cells su.ext.rc su.msA).1
  have hR' := (letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)).1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ht⟩ := su.outer_cell h1
    obtain ⟨t', ht'⟩ := su.rect_cell φ h2
    exact su.annRect_Ω (List.getElem_mem _) (List.getElem_mem _)
      (letterPath_ends_mem hQ (hA _ (List.getElem_mem _)) (by wr_omega) ht).2
      (letterPath_ends_mem hQ (hR' _ (List.getElem_mem _)) hk ht').1
  · obtain ⟨t, ht⟩ := su.outer_cell h2
    obtain ⟨t', ht'⟩ := su.rect_cell φ h1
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

/-- The faces of the cells of a rectangle are not its cap. -/
theorem rect_faces_off (φ : Fin 2) (t : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length) :
    ¬ (su.msR φ).M'.toNodeMap.SameFace ((su.msR φ).refs t).faceA (su.fr φ) ∧
    ¬ (su.msR φ).M'.toNodeMap.SameFace ((su.msR φ).refs t).faceB (su.fr φ) :=
  (su.msR φ).refs_ne_untouched t (su.prep.rect φ).f_rect
    (letterRect_cap_unt su.ext.rc (su.prep.rect φ))

/-! ## Walks in the sources -/

/-- **A walk outside `C_g` stays in the kept cells of an annulus chord.** Let `Q` be a path whose
edges are outside `C_g` or in a rectangle, starting on `Ω_g`. Suppose its points on `Ω_g` are
inner corners of the chord, and its other vertices are off the cut. Then every cell of the
annulus that holds an edge of `Q` outside `C_g` is kept. A run of edges outside `C_g` starts at
the first vertex or after an edge of a rectangle, so on `Ω_g` (`switch_Ω`). -/
theorem W_walk (Wc : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) {Q : Path} {V E : Set ℕ}
    (hQ : Q.IsPathIn S.graph V E)
    (hE : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∨
      ∃ φ, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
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
      have hv := LetterCrossSetup.letter_getD_mem hQ hk.le
      have hΩ : Q.verts.getD k 0 ∈ su.ext.rc.Ω_g := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [letterGetD_zero]; exact hfirst
        · have hprev : ¬ Q.edges.getD (k - 1) 0 ∈
              (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := h0.resolve_left (by wr_omega)
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
          simp only [Nat.add_sub_cancel] at hprev
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hprev hin
          obtain ⟨ψ, hψ⟩ := (hE _ (List.getElem_mem _)).resolve_left hprev
          exact su.switch_Ω hQ hk (Or.inr ⟨hψ, hin⟩)
      exact Or.inl ⟨su.annNode_of_Ω hΩ, hcorner _ hv hΩ⟩)
    (fun k hk _ _ _ => by
      have hv := LetterCrossSetup.letter_getD_mem hQ (k := k + 1) hk.le
      by_cases hΩ : Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g
      · exact Or.inr (hcorner _ hv hΩ)
      · exact Or.inl (hν _ hv hΩ))
  intro e he heo t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  exact key k hk (by rw [List.getD_eq_getElem _ _ hk]; exact heo) t ht

/-- **A walk in a rectangle stays in the kept cells of a chord of that rectangle.** As
`W_walk`, for the edges of `Q` in the rectangle of `φ`. -/
theorem S_walk {φ : Fin 2} (Sc : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ))
    {Q : Path} {V E : Set ℕ} (hQ : Q.IsPathIn S.graph V E)
    (hE : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges ∨
      e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
    (hfirst : Q.first ∈ su.ext.rc.Ω_g)
    (hcorner : ∀ v ∈ Q.verts, v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hν : ∀ v ∈ Q.verts, v ∉ su.ext.rc.Ω_g → v ∉ Sc.ν) :
    ∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect →
      ∀ t : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
        e ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[t].edges →
          Sc.KeptCell (su.msR φ).refs t := by
  have hA := letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)
  have hlen := hQ.2.2.1
  have key := Sc.keptCell_walk (su.msR φ).refs hA.1 hA.2.2.1 hA.2.2.2.1 (su.rect_faces_off φ) hQ
    (fun k => Q.edges.getD k 0 ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
    (fun k hk hin => by
      rw [List.getD_eq_getElem _ _ hk] at hin
      obtain ⟨t, ht⟩ := su.rect_cell φ hin
      exact ⟨_, List.getElem_mem t.2, ht⟩)
    (fun k hk hin h0 => by
      have hv := LetterCrossSetup.letter_getD_mem hQ hk.le
      have hΩ : Q.verts.getD k 0 ∈ su.ext.rc.Ω_g := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [letterGetD_zero]; exact hfirst
        · have hprev : ¬ Q.edges.getD (k - 1) 0 ∈
              su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect := h0.resolve_left (by wr_omega)
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
          simp only [Nat.add_sub_cancel] at hprev
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hprev hin
          exact su.switch_Ω hQ hk (Or.inl ⟨(hE _ (List.getElem_mem _)).resolve_right hprev, hin⟩)
      rw [List.getD_eq_getElem _ _ hk] at hin
      obtain ⟨t, ht⟩ := su.rect_cell φ hin
      have hvc := (letterPath_ends_mem hQ (hA.1 _ (List.getElem_mem t.2)) hk ht).1
      exact Or.inl ⟨su.rectNode_of_Ω (List.getElem_mem t.2) hvc hΩ, hcorner _ hv hΩ⟩)
    (fun k hk _ _ _ => by
      have hv := LetterCrossSetup.letter_getD_mem hQ (k := k + 1) hk.le
      by_cases hΩ : Q.verts.getD (k + 1) 0 ∈ su.ext.rc.Ω_g
      · exact Or.inr (hcorner _ hv hΩ)
      · exact Or.inl (hν _ hv hΩ))
  intro e he heo t ht
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  exact key k hk (by rw [List.getD_eq_getElem _ _ hk]; exact heo) t ht

/-- **The parts of a level cycle outside `C_g` are kept by an annulus chord.** Take a level `i`,
two radial paths `U` and `V` of paths of the level, and a path `Arc` of the level cycle on the cycle
of the level, from the contact of `U` to the contact of `V`. Down `U` from its restriction point,
along `Arc`, and up `V` is a path (`letterPart`). Its points on `Ω_g` are on the two radial paths,
not on the cycle. If those are inner corners of the chord, and the other vertices of the level cycle
are off its cut, then every cell of the annulus that holds an edge of this path outside `C_g` is
kept (`W_walk`). -/
theorem W_keeps (Wc : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc) (i : Fin (3 * n + 3))
    {U V Arc : Path} {aU bU aV bV : ℕ}
    (hUp : U.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hVp : V.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hArc : Arc.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hUV : ∀ v ∈ U.verts, v ∉ V.verts) (haU : aU ≤ bU) (hbU : bU < U.verts.length)
    (haV : aV ≤ bV) (hbV : bV < V.verts.length)
    (hU_off : ∀ t (ht : t < U.verts.length), aU < t → t ≤ bU →
      U.verts[t] ∉ (C (su.ring i)).verts)
    (hV_off : ∀ t (ht : t < V.verts.length), aV < t → t ≤ bV →
      V.verts[t] ∉ (C (su.ring i)).verts)
    (hArc_C : ∀ v ∈ Arc.verts, v ∈ (C (su.ring i)).verts)
    (hAf : Arc.first = U.verts[aU]) (hAl : Arc.last = V.verts[aV])
    (hUΩ : U.verts[bU] ∈ su.ext.rc.Ω_g)
    (hUD : ∀ v ∈ (U.subpath aU bU).verts, v ∈ (su.cyc.D i).verts)
    (hAD : ∀ v ∈ Arc.verts, v ∈ (su.cyc.D i).verts)
    (hVD : ∀ v ∈ (V.subpath aV bV).verts, v ∈ (su.cyc.D i).verts)
    (hUE : ∀ e ∈ (U.subpath aU bU).edges, e ∈ (su.cyc.D i).edges)
    (hAE : ∀ e ∈ Arc.edges, e ∈ (su.cyc.D i).edges)
    (hVE : ∀ e ∈ (V.subpath aV bV).edges, e ∈ (su.cyc.D i).edges)
    (hcU : ∀ v ∈ (U.subpath aU bU).verts, v ∈ su.ext.rc.Ω_g → Wc.IsCorner v)
    (hcV : ∀ v ∈ (V.subpath aV bV).verts, v ∈ su.ext.rc.Ω_g → Wc.IsCorner v)
    (hν : ∀ v ∈ (su.cyc.D i).verts, v ∉ su.ext.rc.Ω_g → v ∉ Wc.ν) {e : ℕ}
    (he : e ∈ (U.subpath aU bU).edges ∨ e ∈ Arc.edges ∨ e ∈ (V.subpath aV bV).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)
    (t : Fin su.ext.rc.outerCells.length) (ht : e ∈ su.ext.rc.outerCells[t].edges) :
    Wc.KeptCell su.msA.refs t := by
  obtain ⟨hQ, hfirst, hverts, hedges⟩ := letterPart hUp hVp hArc hUV haU hbU haV hbV
    (fun t ht h1 h2 hv => hU_off t ht h1 h2 (hArc_C _ hv))
    (fun t ht h1 h2 hv => hV_off t ht h1 h2 (hArc_C _ hv)) hAf hAl
  refine su.W_walk Wc hQ ?_ ?_ ?_ ?_ e ((hedges e).mpr he) heo t ht
  · intro e' he'
    apply su.cyc.hD_E i
    rcases (hedges e').mp he' with h | h | h
    exacts [hUE _ h, hAE _ h, hVE _ h]
  · rw [hfirst]; exact hUΩ
  · intro v hv hΩ
    rcases (hverts v).mp hv with h | h | h
    · exact hcU v h hΩ
    · exact (letterΩ_not_C su.ext.rc hΩ (ne_of_lt (su.gR_lt_ring i)) (hArc_C v h)).elim
    · exact hcV v h hΩ
  · intro v hv hΩ
    refine hν v ?_ hΩ
    rcases (hverts v).mp hv with h | h | h
    exacts [hUD v h, hAD v h, hVD v h]

/-- **The path middles of a level are kept by a chord of the rectangle of their family.** Take a
level `i`, one of its paths `k`, and a chord of the rectangle of `φ`. Suppose the points of the
radial paths of `k` on `Ω_g` are inner corners of the chord, and the full path of `k` is off its cut
away from `Ω_g`. Then every cell of the rectangle that holds an edge of the rectangle on the
middle of path `k` is kept. We walk down each radial path from its restriction point, and along the
pushed path (`S_walk`). The pushed path meets `Ω_g` only at its restriction points (`rail_inner`).
-/
theorem S_keeps {φ : Fin 2} (Sc : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ))
    (i : Fin (3 * n + 3)) {k : Fin (8 * n)} (hk : k ∈ [letterRailA hn i, letterRailB hn i])
    (hcY : ∀ v ∈ (su.preY φ k).verts, v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hcX : ∀ v ∈ (su.preX φ k).verts, v ∈ su.ext.rc.Ω_g → Sc.IsCorner v)
    (hν : ∀ v ∈ (P_paths φ (su.ext.sel φ k)).verts, v ∉ su.ext.rc.Ω_g → v ∉ Sc.ν) {e : ℕ}
    (he : e ∈ (su.railMid i φ k).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
    (t : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length)
    (ht : e ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[t].edges) :
    Sc.KeptCell (su.msR φ).refs t := by
  obtain ⟨hk1, hk2⟩ := level_inner i hk
  have hbX : su.ext.bX0 φ (su.ext.sel φ k) < (su.radX φ k).verts.length :=
    Nat.lt_of_succ_lt (su.ext.hbX0 _ _)
  have hbY : su.ext.bY0 φ (su.ext.sel φ k) < (su.radY φ k).verts.length :=
    Nat.lt_of_succ_lt (su.ext.hbY0 _ _)
  have hlX := (su.hX_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radX φ k).edges.length + 1 = (su.radX φ k).verts.length at hlX
  have hlY := (su.hY_orth φ (su.ext.sel φ k)).1.1.2.2.1
  change (su.radY φ k).edges.length + 1 = (su.radY φ k).verts.length at hlY
  have hax := (su.cyc.hax i φ k).le
  have hay := (su.cyc.hay i φ k).le
  rcases letterMid_edges.mp he with h | h | h
  · -- Down `radX` from its restriction point.
    have h' : e ∈ (su.partX i φ k).edges := h
    have hs := Path.subpath_isPathIn (su.hX_orth φ (su.ext.sel φ k)).1.1 hax hbX
    refine su.S_walk Sc (Path.reverse_isPathIn hs) ?_ ?_ ?_ ?_ e (List.mem_reverse.mpr h') her t ht
    · intro e' he'
      exact su.prep.hbx_E φ k hk1 hk2 e' (letterSubpath_edges_mono (P := su.radX φ k)
        (Nat.zero_le _) hax (by wr_omega) e' (List.mem_reverse.mp he'))
    · rw [Path.reverse_first hs.1, Path.subpath_last (P := radX₀ φ (su.ext.sel φ k)) hax hbX]
      exact su.cX_Ω φ k
    · intro v hv hΩ
      exact hcX v (su.partX_pre (List.mem_reverse.mp hv)) hΩ
    · intro v hv hΩ
      exact hν v (su.mid_full i φ k ((su.cyc.hmid_verts i φ k v).mpr
        (Or.inl (List.mem_reverse.mp hv)))) hΩ
  · -- Along the pushed path.
    obtain ⟨hQ, -, hf, -, hE, -⟩ := su.rail_props φ k hk1 hk2
    refine su.S_walk Sc hQ (fun e' he' => Or.inr (hE e' he')) ?_ ?_ ?_ e h her t ht
    · rw [hf]; exact su.cX_Ω φ k
    · intro v hv hΩ
      by_cases h1 : v = su.cX φ k
      · rw [h1]; exact hcX _ (su.cX_mem_pre φ k) (su.cX_Ω φ k)
      by_cases h2 : v = su.cY φ k
      · rw [h2]; exact hcY _ (su.cY_mem_pre φ k) (su.cY_Ω φ k)
      exact ((su.rail_inner hv h1 h2).2 hΩ).elim
    · intro v hv hΩ
      exact hν v (su.rail_full φ k hv) hΩ
  · -- Down `radY` from its restriction point.
    have h' : e ∈ (su.partY i φ k).edges := h
    have hs := Path.subpath_isPathIn (su.hY_orth φ (su.ext.sel φ k)).1.1 hay hbY
    refine su.S_walk Sc (Path.reverse_isPathIn hs) ?_ ?_ ?_ ?_ e (List.mem_reverse.mpr h') her t ht
    · intro e' he'
      exact su.prep.hby_E φ k hk1 hk2 e' (letterSubpath_edges_mono (P := su.radY φ k)
        (Nat.zero_le _) hay (by wr_omega) e' (List.mem_reverse.mp he'))
    · rw [Path.reverse_first hs.1, Path.subpath_last (P := radY₀ φ (su.ext.sel φ k)) hay hbY]
      exact su.cY_Ω φ k
    · intro v hv hΩ
      exact hcY v (su.partY_pre (List.mem_reverse.mp hv)) hΩ
    · intro v hv hΩ
      exact hν v (su.mid_full i φ k ((su.cyc.hmid_verts i φ k v).mpr
        (Or.inr (Or.inr (List.mem_reverse.mp hv))))) hΩ

/-- The end of an annulus chord on path `k` of boundary `X` of `ψ` is pushed from the strip of
`ψ`. -/
theorem wX_inR (ψ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.IsInR ψ (su.wX ψ k) :=
  su.inX_inR (su.wX_inX ψ hk)

/-- The end of an annulus chord on path `k` of boundary `Y` of `ψ` is pushed from the strip of
`ψ`. -/
theorem wY_inR (ψ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.IsInR ψ (su.wY ψ k) :=
  su.inY_inR (su.wY_inY ψ hk)

/-- The two paths of a level below the extra level are not the paths `a*` and `b*`. -/
theorem level_ne (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) : k ≠ su.aS ∧ k ≠ su.bS := by
  obtain ⟨-, hAa, hBb, -⟩ := su.level_rails i hi
  have hab := su.aS_lt_bS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨ne_of_lt hAa, ne_of_lt (hAa.trans hab)⟩
  · exact ⟨(ne_of_lt (hab.trans hBb)).symm, (ne_of_lt hBb).symm⟩

/-! ## The level cycles miss the paths of the cuts -/

/-- A vertex of a leg of an annulus chord is on the full path of the leg: the leg is a part of
the path middle of the extra level. -/
theorem leg_full {ψ : Fin 2} {k : Fin (8 * n)} {v : ℕ}
    (h : v ∈ (su.legX ψ k).verts ∨ v ∈ (su.legY ψ k).verts) :
    v ∈ (letterMid (radX₀ ψ (su.ext.sel ψ k)) 0 (su.ext.bX0 ψ (su.ext.sel ψ k))
      (su.ext.rc.emb.pushPath ((su.ext.st ψ).rails k)) (radY₀ ψ (su.ext.sel ψ k)) 0
      (su.ext.bY0 ψ (su.ext.sel ψ k))).verts := by
  refine letterMid_mem_full (su.cyc.hax (letterEx n) ψ k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) (su.cyc.hay (letterEx n) ψ k).le
    ((su.cyc.hmid_verts (letterEx n) ψ k v).mpr ?_)
  rcases h with h | h
  · exact Or.inl (letterSub_mono (su.ax_lt_fX _ _ _).le (su.fX_le ψ k)
      (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) h)
  · exact Or.inr (Or.inr (letterSub_mono (su.ay_lt_fY _ _ _).le (su.fY_le ψ k)
      (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) h))

/-- A level cycle below the extra level misses the legs of the annulus chords: they are on the
paths `a*` and `b*`, which lie strictly between the two paths of the level (`hfull_miss`). -/
theorem D_leg_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {ψ : Fin 2} {k : Fin (8 * n)}
    (hk : k = su.aS ∨ k = su.bS) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts)
    (h : v ∈ (su.legX ψ k).verts ∨ v ∈ (su.legY ψ k).verts) : False := by
  obtain ⟨-, hAa, hBb, -⟩ := su.level_rails i hi
  have hab := su.aS_lt_bS
  rw [Fin.lt_def] at hAa hBb hab
  have h1 : (letterRailA hn i).1 < k.1 := by rcases hk with rfl | rfl <;> wr_omega
  have h2 : k.1 < (letterRailB hn i).1 := by rcases hk with rfl | rfl <;> wr_omega
  exact Set.disjoint_left.mp (su.cyc.hfull_miss i ψ k h1 h2) (su.leg_full h) hv

/-- A level cycle below the extra level misses the cycle of the extra level. -/
theorem D_ring_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) : v ∉ (C (su.ring (letterEx n))).verts := fun h =>
  Set.disjoint_left.mp (su.cyc.hD_out i (su.ring (letterEx n))
    (by simp only [ring, letterEx]; wr_omega)).1 hv h

/-- A level cycle below the extra level misses the paths of the four annulus chords: their legs
are on the paths `a*` and `b*`, and their arcs are on the cycle of the extra level. -/
theorem D_pathW_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) :
    v ∉ su.pathW1.verts ∧ v ∉ su.pathW2.verts ∧ v ∉ su.pathW3.verts ∧ v ∉ su.pathW4.verts := by
  have hring := su.D_ring_off i hi hv
  have hA : ∀ P ∈ [su.cyc.arc1 (letterEx n), su.cyc.arc2 (letterEx n), su.cyc.arc3 (letterEx n),
      su.cyc.arc4 (letterEx n)], v ∉ P.verts := fun P hP h =>
    hring ((su.cyc.harc (letterEx n) P hP).2.2.1 v h)
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · rcases (su.pathW1_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact su.D_leg_off i hi (Or.inl rfl) hv (Or.inl h)
    · exact hA _ (by simp) h
    · exact su.D_leg_off i hi (Or.inr rfl) hv (Or.inl h)
  · rcases (su.pathW2_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact su.D_leg_off i hi (Or.inr rfl) hv (Or.inr h)
    · exact hA _ (by simp) h
    · exact su.D_leg_off i hi (Or.inr rfl) hv (Or.inl h)
  · rcases (su.pathW3_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact su.D_leg_off i hi (Or.inr rfl) hv (Or.inr h)
    · exact hA _ (by simp) h
    · exact su.D_leg_off i hi (Or.inl rfl) hv (Or.inr h)
  · rcases (su.pathW4_props.2.2.2.2.1 v).mp hw with h | h | h
    · exact su.D_leg_off i hi (Or.inl rfl) hv (Or.inl h)
    · exact hA _ (by simp) h
    · exact su.D_leg_off i hi (Or.inl rfl) hv (Or.inr h)

namespace Chords

variable {su} (ch : su.Chords)

/-- A vertex of a level cycle below the extra level, off `Ω_g`, is off the cuts of the four
annulus chords: it is off their paths (`D_pathW_off`) and off `Ω_g`. -/
theorem D_W_ν (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hΩ : v ∉ su.ext.rc.Ω_g) :
    v ∉ ch.W1.ν ∧ v ∉ ch.W2.ν ∧ v ∉ ch.W3.ν ∧ v ∉ ch.W4.ν := by
  obtain ⟨h1, h2, h3, h4⟩ := su.D_pathW_off i hi hv
  have hΩc : v ∉ su.Ωc := fun h => hΩ (su.mem_Ωc.mp h)
  exact ⟨ch.W1.not_mem_ν (fun h => h1 ((ch.W1_nds v).mp h).1) hΩc,
    ch.W2.not_mem_ν (fun h => h2 ((ch.W2_nds v).mp h).1) hΩc,
    ch.W3.not_mem_ν (fun h => h3 ((ch.W3_nds v).mp h).1) hΩc,
    ch.W4.not_mem_ν (fun h => h4 ((ch.W4_nds v).mp h).1) hΩc⟩

/-- A vertex of the full path of an inner path of `φ` other than `a*` and `b*`, off `Ω_g`, is off
the cuts of `S1 φ` and `S2 φ`. The nodes of these chords are on the paths `a*` and `b*` of `φ`,
and the labels of the cap off `Ω_g` are on the paths `1` and `8n - 2` of `φ`. -/
theorem P_S_ν (φ : Fin 2) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3)
    (hka : k ≠ su.aS) (hkb : k ≠ su.bS) {v : ℕ} (hv : v ∈ (P_paths φ (su.ext.sel φ k)).verts)
    (hΩ : v ∉ su.ext.rc.Ω_g) : v ∉ (ch.S1 φ).ν ∧ v ∉ (ch.S2 φ).ν := by
  have hΛ : v ∉ su.Λ φ := by
    simp only [Λ, List.mem_append, not_or]
    refine ⟨⟨⟨fun h => hΩ (su.Xb_Ω h), fun h => ?_⟩, fun h => hΩ (su.Yb_Ω h)⟩, fun h => ?_⟩
    · exact su.full_disj (Or.inr fun e => by
        have := congrArg Fin.val e; simp only at this; wr_omega) hv ((su.side_full φ).1 h)
    · exact su.full_disj (Or.inr fun e => by
        have := congrArg Fin.val e; simp only at this; wr_omega) hv ((su.side_full φ).2 h)
  refine ⟨(ch.S1 φ).not_mem_ν (fun h => ?_) hΛ, (ch.S2 φ).not_mem_ν (fun h => ?_) hΛ⟩
  · exact su.full_disj (Or.inr hka) hv (su.rail_full φ su.aS ((ch.S1_nds φ v).mp h).1)
  · exact su.full_disj (Or.inr hkb) hv
      (su.rail_full φ su.bS (List.mem_reverse.mp ((ch.S2_nds φ v).mp h).1))

/-! ## The ends of the chords -/

theorem W1_end₁ : su.Ωc[ch.W1.i₁]'ch.W1.hi₁ = su.wX 1 su.aS := by
  simp only [ch.W1_i₁]; exact List.getElem_idxOf _

theorem W1_end₂ : su.Ωc[ch.W1.i₂]'ch.W1.hi₂ = su.wX 0 su.bS := by
  simp only [ch.W1_i₂]; exact List.getElem_idxOf _

theorem W2_end₁ : su.Ωc[ch.W2.i₁]'ch.W2.hi₁ = su.wY 0 su.bS := by
  simp only [ch.W2_i₁]; exact List.getElem_idxOf _

theorem W2_end₂ : su.Ωc[ch.W2.i₂]'ch.W2.hi₂ = su.wX 1 su.bS := by
  simp only [ch.W2_i₂]; exact List.getElem_idxOf _

theorem W3_end₁ : su.Ωc[ch.W3.i₁]'ch.W3.hi₁ = su.wY 1 su.bS := by
  simp only [ch.W3_i₁]; exact List.getElem_idxOf _

theorem W3_end₂ : su.Ωc[ch.W3.i₂]'ch.W3.hi₂ = su.wY 0 su.aS := by
  simp only [ch.W3_i₂]; exact List.getElem_idxOf _

theorem W4_end₁ : su.Ωc[ch.W4.i₁]'ch.W4.hi₁ = su.wX 0 su.aS := by
  simp only [ch.W4_i₁]; exact List.getElem_idxOf _

theorem W4_end₂ : su.Ωc[ch.W4.i₂]'ch.W4.hi₂ = su.wY 1 su.aS := by
  simp only [ch.W4_i₂]; exact List.getElem_idxOf _

theorem S1_end₁ (φ : Fin 2) : (su.Λ φ)[(ch.S1 φ).i₁]'(ch.S1 φ).hi₁ = su.cX φ su.aS := by
  simp only [ch.S1_i₁]; exact List.getElem_idxOf _

theorem S1_end₂ (φ : Fin 2) : (su.Λ φ)[(ch.S1 φ).i₂]'(ch.S1 φ).hi₂ = su.cY φ su.aS := by
  simp only [ch.S1_i₂]; exact List.getElem_idxOf _

theorem S2_end₁ (φ : Fin 2) : (su.Λ φ)[(ch.S2 φ).i₁]'(ch.S2 φ).hi₁ = su.cY φ su.bS := by
  simp only [ch.S2_i₁]; exact List.getElem_idxOf _

theorem S2_end₂ (φ : Fin 2) : (su.Λ φ)[(ch.S2 φ).i₂]'(ch.S2 φ).hi₂ = su.cX φ su.bS := by
  simp only [ch.S2_i₂]; exact List.getElem_idxOf _

/-! ## Boundary points of the level paths are inner corners -/

theorem Xb_Λ {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Xb φ) : v ∈ su.Λ φ := by
  simp only [Λ, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))

theorem Yb_Λ {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Yb φ) : v ∈ su.Λ φ := by
  simp only [Λ, List.mem_append]; exact Or.inl (Or.inr hv)

/-- A point of `Ω_g` on `radX B` of family `A` is an inner corner of `W1`. -/
theorem W1_X0 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX 0 (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W1.IsCorner v := by
  obtain ⟨hX, h1, -, -⟩ := su.XB_idx i hi 0 hv hΩ
  have hR := su.preX_inR i 0 (by simp) hv hΩ
  refine ch.W1.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hX h1.le)))
  · rw [ch.W1_end₁]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wX_inR 1 su.aS_inner)
  · rw [ch.W1_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radX A` of family `B` is an inner corner of `W1`. -/
theorem W1_X1 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX 1 (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W1.IsCorner v := by
  obtain ⟨hX, -, h1, -⟩ := su.XA_idx i hi 1 hv hΩ
  have hR := su.preX_inR i 1 (by simp) hv hΩ
  refine ch.W1.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hX h1))
  · rw [ch.W1_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.W1_end₂]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wX_inR 0 su.bS_inner)

/-- A point of `Ω_g` on `radX B` of family `B` is an inner corner of `W2`. -/
theorem W2_X1 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX 1 (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W2.IsCorner v := by
  obtain ⟨hX, h1, -, -⟩ := su.XB_idx i hi 1 hv hΩ
  have hR := su.preX_inR i 1 (by simp) hv hΩ
  refine ch.W2.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hX h1.le)))
  · rw [ch.W2_end₁]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wY_inR 0 su.bS_inner)
  · rw [ch.W2_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radY B` of family `A` is an inner corner of `W2`. -/
theorem W2_Y0 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY 0 (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W2.IsCorner v := by
  obtain ⟨hY, -, h1, -⟩ := su.YB_idx i hi 0 hv hΩ
  have hR := su.preY_inR i 0 (by simp) hv hΩ
  refine ch.W2.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hY h1))
  · rw [ch.W2_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.W2_end₂]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wX_inR 1 su.bS_inner)

/-- A point of `Ω_g` on `radY A` of family `A` is an inner corner of `W3`. -/
theorem W3_Y0 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY 0 (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W3.IsCorner v := by
  obtain ⟨hY, h1, -, -⟩ := su.YA_idx i hi 0 hv hΩ
  have hR := su.preY_inR i 0 (by simp) hv hΩ
  refine ch.W3.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W3_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hY h1.le)))
  · rw [ch.W3_end₁]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wY_inR 1 su.bS_inner)
  · rw [ch.W3_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radY B` of family `B` is an inner corner of `W3`. -/
theorem W3_Y1 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY 1 (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W3.IsCorner v := by
  obtain ⟨hY, -, h1, -⟩ := su.YB_idx i hi 1 hv hΩ
  have hR := su.preY_inR i 1 (by simp) hv hΩ
  refine ch.W3.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W3_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hY h1))
  · rw [ch.W3_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.W3_end₂]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wY_inR 0 su.aS_inner)

/-- A point of `Ω_g` on `radY A` of family `B` is an inner corner of `W4`. -/
theorem W4_Y1 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY 1 (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W4.IsCorner v := by
  obtain ⟨hY, h1, -, -⟩ := su.YA_idx i hi 1 hv hΩ
  have hR := su.preY_inR i 1 (by simp) hv hΩ
  refine ch.W4.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W4_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hY h1.le)))
  · rw [ch.W4_end₁]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wX_inR 0 su.aS_inner)
  · rw [ch.W4_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radX A` of family `A` is an inner corner of `W4`. -/
theorem W4_X0 (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX 0 (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    ch.W4.IsCorner v := by
  obtain ⟨hX, -, h1, -⟩ := su.XA_idx i hi 0 hv hΩ
  have hR := su.preX_inR i 0 (by simp) hv hΩ
  refine ch.W4.isCorner_of_mem_ν ?_ (su.mem_Ωc.mpr hΩ) ?_ ?_
  · rw [ch.W4_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hX h1))
  · rw [ch.W4_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.W4_end₂]; rintro rfl
    exact su.IsInR_ne (by decide) hR (su.wY_inR 1 su.aS_inner)

/-- A point of `Ω_g` on `radX A` of family `φ` is an inner corner of `S1 φ`. -/
theorem S1_X (φ : Fin 2) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX φ (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    (ch.S1 φ).IsCorner v := by
  obtain ⟨hX, -, -, h1⟩ := su.XA_idx i hi φ hv hΩ
  refine (ch.S1 φ).isCorner_of_mem_ν ?_ (Xb_Λ hX) ?_ ?_
  · rw [ch.S1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hX h1))
  · rw [ch.S1_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.S1_end₂]; rintro rfl
    exact su.XY_disj φ hX (su.mem_Yb_of_inY (su.cY_inY φ su.aS_inner))

/-- A point of `Ω_g` on `radY A` of family `φ` is an inner corner of `S1 φ`. -/
theorem S1_Y (φ : Fin 2) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY φ (letterRailA hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    (ch.S1 φ).IsCorner v := by
  obtain ⟨hY, -, h1, -⟩ := su.YA_idx i hi φ hv hΩ
  refine (ch.S1 φ).isCorner_of_mem_ν ?_ (Yb_Λ hY) ?_ ?_
  · rw [ch.S1_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hY h1.le)))
  · rw [ch.S1_end₁]; rintro rfl
    exact su.XY_disj φ (su.mem_Xb_of_inX (su.cX_inX φ su.aS_inner)) hY
  · rw [ch.S1_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radX B` of family `φ` is an inner corner of `S2 φ`. -/
theorem S2_X (φ : Fin 2) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preX φ (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    (ch.S2 φ).IsCorner v := by
  obtain ⟨hX, -, h1, -⟩ := su.XB_idx i hi φ hv hΩ
  refine (ch.S2 φ).isCorner_of_mem_ν ?_ (Xb_Λ hX) ?_ ?_
  · rw [ch.S2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inl (Or.inl (letterMem_drop_of_idx hX h1.le)))
  · rw [ch.S2_end₁]; rintro rfl
    exact su.XY_disj φ hX (su.mem_Yb_of_inY (su.cY_inY φ su.bS_inner))
  · rw [ch.S2_end₂]; rintro rfl; exact lt_irrefl _ h1

/-- A point of `Ω_g` on `radY B` of family `φ` is an inner corner of `S2 φ`. -/
theorem S2_Y (φ : Fin 2) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ (su.preY φ (letterRailB hn i)).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    (ch.S2 φ).IsCorner v := by
  obtain ⟨hY, -, -, h1⟩ := su.YB_idx i hi φ hv hΩ
  refine (ch.S2 φ).isCorner_of_mem_ν ?_ (Yb_Λ hY) ?_ ?_
  · rw [ch.S2_ν]; simp only [List.mem_append]
    exact Or.inr (Or.inr (letterMem_take_of_idx hY h1))
  · rw [ch.S2_end₁]; rintro rfl; exact lt_irrefl _ h1
  · rw [ch.S2_end₂]; rintro rfl
    exact su.XY_disj φ (su.mem_Xb_of_inX (su.cX_inX φ su.bS_inner)) hY

/-! ## Every edge of a level cycle is in a kept cell -/

/-- A kept cell of one of the eight sources gives a cell of the child sphere. -/
theorem cell_of_kept (X : ch.PieceRing) (j : Fin 8) (t : Fin (X.toChordRing.cs j).length)
    (ht : (X.toChordRing.ch j).KeptCell (X.toChordRing.refs j) t) {e : ℕ}
    (he : e ∈ (X.toChordRing.cs j)[t].edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨m, hm, heq⟩ := List.mem_iff_getElem.mp (X.toChordRing.kept_mem_cells ht)
  exact ⟨⟨m, hm⟩, by rw [Fin.getElem_fin, heq]; exact he⟩

/-- The edges outside `C_g` down `radX B` of family `A`, along `arc1`, and up `radX A` of family
`B` lie in cells kept by `W1`. -/
theorem W1_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partX i 0 (letterRailB hn i)).edges ∨ e ∈ (su.cyc.arc1 i).edges ∨
      e ∈ (su.partX i 1 (letterRailA hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 0).length,
      (X.toChordRing.ch 0).KeptCell (X.toChordRing.refs 0) τ ∧
      e ∈ (X.toChordRing.cs 0)[τ].edges := by
  have hP : su.cyc.arc1 i ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i] := by
    simp
  have hA := su.cyc.harc i _ hP
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ⟨t, su.W_keeps ch.W1 i (su.hX_orth _ _).1.1
    (su.hX_orth _ _).1.1 hA.1
    (fun v h1 h2 => Set.disjoint_left.mp (su.disj_XX (Or.inl (by decide))) h1 h2)
    (su.cyc.hax _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _))
    (su.cyc.hax _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _))
    (fun _ ht h1 h2 => su.X_off i 0 _ ht h1 h2) (fun _ ht h1 h2 => su.X_off i 1 _ ht h1 h2)
    hA.2.2.1 (su.cyc.harc1 i).1 (su.cyc.harc1 i).2 (su.cX_Ω _ _)
    (fun _ h => su.partX_D i 0 (by simp) h) (fun _ h => su.arc_D i hP h)
    (fun _ h => su.partX_D i 1 (by simp) h)
    (fun _ h => su.partX_De i 0 (by simp) h) (fun _ h => su.arc_De i hP h)
    (fun _ h => su.partX_De i 1 (by simp) h)
    (fun v hv hΩ => ch.W1_X0 i hi (su.partX_pre hv) hΩ)
    (fun v hv hΩ => ch.W1_X1 i hi (su.partX_pre hv) hΩ)
    (fun v hv hΩ => (ch.D_W_ν i hi hv hΩ).1) he heo t ht, ht⟩

/-- The edges of `W1_kept` lie in cells of the child sphere. -/
theorem W1_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partX i 0 (letterRailB hn i)).edges ∨ e ∈ (su.cyc.arc1 i).edges ∨
      e ∈ (su.partX i 1 (letterRailA hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨τ, hτ, heτ⟩ := ch.W1_kept X i hi he heo
  exact ch.cell_of_kept X 0 τ hτ heτ

/-- The edges outside `C_g` down `radX B` of family `B`, along `arc2`, and up `radY B` of family
`A` lie in cells kept by `W2`. -/
theorem W2_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partX i 1 (letterRailB hn i)).edges ∨ e ∈ (su.cyc.arc2 i).edges ∨
      e ∈ (su.partY i 0 (letterRailB hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 6).length,
      (X.toChordRing.ch 6).KeptCell (X.toChordRing.refs 6) τ ∧
      e ∈ (X.toChordRing.cs 6)[τ].edges := by
  have hP : su.cyc.arc2 i ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i] := by
    simp
  have hA := su.cyc.harc i _ hP
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ⟨t, su.W_keeps ch.W2 i (su.hX_orth _ _).1.1
    (su.hY_orth _ _).1.1 hA.1
    (fun v h1 h2 => Set.disjoint_left.mp (su.disj_XY _ _ _ _) h1 h2)
    (su.cyc.hax _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _))
    (su.cyc.hay _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbY0 _ _))
    (fun _ ht h1 h2 => su.X_off i 1 _ ht h1 h2) (fun _ ht h1 h2 => su.Y_off i 0 _ ht h1 h2)
    hA.2.2.1 (su.cyc.harc2 i).1 (su.cyc.harc2 i).2 (su.cX_Ω _ _)
    (fun _ h => su.partX_D i 1 (by simp) h) (fun _ h => su.arc_D i hP h)
    (fun _ h => su.partY_D i 0 (by simp) h)
    (fun _ h => su.partX_De i 1 (by simp) h) (fun _ h => su.arc_De i hP h)
    (fun _ h => su.partY_De i 0 (by simp) h)
    (fun v hv hΩ => ch.W2_X1 i hi (su.partX_pre hv) hΩ)
    (fun v hv hΩ => ch.W2_Y0 i hi (su.partY_pre hv) hΩ)
    (fun v hv hΩ => (ch.D_W_ν i hi hv hΩ).2.1) he heo t ht, ht⟩

/-- The edges of `W2_kept` lie in cells of the child sphere. -/
theorem W2_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partX i 1 (letterRailB hn i)).edges ∨ e ∈ (su.cyc.arc2 i).edges ∨
      e ∈ (su.partY i 0 (letterRailB hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨τ, hτ, heτ⟩ := ch.W2_kept X i hi he heo
  exact ch.cell_of_kept X 6 τ hτ heτ

/-- The edges outside `C_g` down `radY A` of family `A`, along `arc3`, and up `radY B` of family
`B` lie in cells kept by `W3`. -/
theorem W3_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partY i 0 (letterRailA hn i)).edges ∨ e ∈ (su.cyc.arc3 i).edges ∨
      e ∈ (su.partY i 1 (letterRailB hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 4).length,
      (X.toChordRing.ch 4).KeptCell (X.toChordRing.refs 4) τ ∧
      e ∈ (X.toChordRing.cs 4)[τ].edges := by
  have hP : su.cyc.arc3 i ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i] := by
    simp
  have hA := su.cyc.harc i _ hP
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ⟨t, su.W_keeps ch.W3 i (su.hY_orth _ _).1.1
    (su.hY_orth _ _).1.1 hA.1
    (fun v h1 h2 => Set.disjoint_left.mp (su.disj_YY (Or.inl (by decide))) h1 h2)
    (su.cyc.hay _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbY0 _ _))
    (su.cyc.hay _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbY0 _ _))
    (fun _ ht h1 h2 => su.Y_off i 0 _ ht h1 h2) (fun _ ht h1 h2 => su.Y_off i 1 _ ht h1 h2)
    hA.2.2.1 (su.cyc.harc3 i).1 (su.cyc.harc3 i).2 (su.cY_Ω _ _)
    (fun _ h => su.partY_D i 0 (by simp) h) (fun _ h => su.arc_D i hP h)
    (fun _ h => su.partY_D i 1 (by simp) h)
    (fun _ h => su.partY_De i 0 (by simp) h) (fun _ h => su.arc_De i hP h)
    (fun _ h => su.partY_De i 1 (by simp) h)
    (fun v hv hΩ => ch.W3_Y0 i hi (su.partY_pre hv) hΩ)
    (fun v hv hΩ => ch.W3_Y1 i hi (su.partY_pre hv) hΩ)
    (fun v hv hΩ => (ch.D_W_ν i hi hv hΩ).2.2.1) he heo t ht, ht⟩

/-- The edges of `W3_kept` lie in cells of the child sphere. -/
theorem W3_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partY i 0 (letterRailA hn i)).edges ∨ e ∈ (su.cyc.arc3 i).edges ∨
      e ∈ (su.partY i 1 (letterRailB hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨τ, hτ, heτ⟩ := ch.W3_kept X i hi he heo
  exact ch.cell_of_kept X 4 τ hτ heτ

/-- The edges outside `C_g` down `radY A` of family `B`, along `arc4`, and up `radX A` of family
`A` lie in cells kept by `W4`. -/
theorem W4_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partY i 1 (letterRailA hn i)).edges ∨ e ∈ (su.cyc.arc4 i).edges ∨
      e ∈ (su.partX i 0 (letterRailA hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 2).length,
      (X.toChordRing.ch 2).KeptCell (X.toChordRing.refs 2) τ ∧
      e ∈ (X.toChordRing.cs 2)[τ].edges := by
  have hP : su.cyc.arc4 i ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i] := by
    simp
  have hA := su.cyc.harc i _ hP
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ⟨t, su.W_keeps ch.W4 i (su.hY_orth _ _).1.1
    (su.hX_orth _ _).1.1 hA.1
    (fun v h1 h2 => Set.disjoint_left.mp (su.disj_XY _ _ _ _) h2 h1)
    (su.cyc.hay _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbY0 _ _))
    (su.cyc.hax _ _ _).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _))
    (fun _ ht h1 h2 => su.Y_off i 1 _ ht h1 h2) (fun _ ht h1 h2 => su.X_off i 0 _ ht h1 h2)
    hA.2.2.1 (su.cyc.harc4 i).1 (su.cyc.harc4 i).2 (su.cY_Ω _ _)
    (fun _ h => su.partY_D i 1 (by simp) h) (fun _ h => su.arc_D i hP h)
    (fun _ h => su.partX_D i 0 (by simp) h)
    (fun _ h => su.partY_De i 1 (by simp) h) (fun _ h => su.arc_De i hP h)
    (fun _ h => su.partX_De i 0 (by simp) h)
    (fun v hv hΩ => ch.W4_Y1 i hi (su.partY_pre hv) hΩ)
    (fun v hv hΩ => ch.W4_X0 i hi (su.partX_pre hv) hΩ)
    (fun v hv hΩ => (ch.D_W_ν i hi hv hΩ).2.2.2) he heo t ht, ht⟩

/-- The edges of `W4_kept` lie in cells of the child sphere. -/
theorem W4_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.partY i 1 (letterRailA hn i)).edges ∨ e ∈ (su.cyc.arc4 i).edges ∨
      e ∈ (su.partX i 0 (letterRailA hn i)).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  obtain ⟨τ, hτ, heτ⟩ := ch.W4_kept X i hi he heo
  exact ch.cell_of_kept X 2 τ hτ heτ

/-- An edge of the rectangle on the middle of path `A` of family `A` lies in a cell kept by
`SA1 = S1 0` (`S_keeps`). -/
theorem SA1_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.railMid i 0 (letterRailA hn i)).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect 0).E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 3).length,
      (X.toChordRing.ch 3).KeptCell (X.toChordRing.refs 3) τ ∧
      e ∈ (X.toChordRing.cs 3)[τ].edges := by
  have hk : letterRailA hn i ∈ [letterRailA hn i, letterRailB hn i] := by simp
  obtain ⟨hk1, hk2⟩ := level_inner i hk
  obtain ⟨hka, hkb⟩ := su.level_ne i hi hk
  obtain ⟨t, ht⟩ := su.rect_cell 0 her
  exact ⟨t, su.S_keeps (ch.S1 0) i hk (fun v hv hΩ => ch.S1_Y 0 i hi hv hΩ)
    (fun v hv hΩ => ch.S1_X 0 i hi hv hΩ)
    (fun v hv hΩ => (ch.P_S_ν 0 hk1 hk2 hka hkb hv hΩ).1) he her t ht, ht⟩

/-- An edge of the rectangle on the middle of path `A` of family `B` lies in a cell kept by
`SB1 = S1 1` (`S_keeps`). -/
theorem SB1_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.railMid i 1 (letterRailA hn i)).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect 1).E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 1).length,
      (X.toChordRing.ch 1).KeptCell (X.toChordRing.refs 1) τ ∧
      e ∈ (X.toChordRing.cs 1)[τ].edges := by
  have hk : letterRailA hn i ∈ [letterRailA hn i, letterRailB hn i] := by simp
  obtain ⟨hk1, hk2⟩ := level_inner i hk
  obtain ⟨hka, hkb⟩ := su.level_ne i hi hk
  obtain ⟨t, ht⟩ := su.rect_cell 1 her
  exact ⟨t, su.S_keeps (ch.S1 1) i hk (fun v hv hΩ => ch.S1_Y 1 i hi hv hΩ)
    (fun v hv hΩ => ch.S1_X 1 i hi hv hΩ)
    (fun v hv hΩ => (ch.P_S_ν 1 hk1 hk2 hka hkb hv hΩ).1) he her t ht, ht⟩

/-- An edge of the rectangle on the middle of path `B` of family `A` lies in a cell kept by
`SA2 = S2 0` (`S_keeps`). -/
theorem SA2_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.railMid i 0 (letterRailB hn i)).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect 0).E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 7).length,
      (X.toChordRing.ch 7).KeptCell (X.toChordRing.refs 7) τ ∧
      e ∈ (X.toChordRing.cs 7)[τ].edges := by
  have hk : letterRailB hn i ∈ [letterRailA hn i, letterRailB hn i] := by simp
  obtain ⟨hk1, hk2⟩ := level_inner i hk
  obtain ⟨hka, hkb⟩ := su.level_ne i hi hk
  obtain ⟨t, ht⟩ := su.rect_cell 0 her
  exact ⟨t, su.S_keeps (ch.S2 0) i hk (fun v hv hΩ => ch.S2_Y 0 i hi hv hΩ)
    (fun v hv hΩ => ch.S2_X 0 i hi hv hΩ)
    (fun v hv hΩ => (ch.P_S_ν 0 hk1 hk2 hka hkb hv hΩ).2) he her t ht, ht⟩

/-- An edge of the rectangle on the middle of path `B` of family `B` lies in a cell kept by
`SB2 = S2 1` (`S_keeps`). -/
theorem SB2_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ (su.railMid i 1 (letterRailB hn i)).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect 1).E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 5).length,
      (X.toChordRing.ch 5).KeptCell (X.toChordRing.refs 5) τ ∧
      e ∈ (X.toChordRing.cs 5)[τ].edges := by
  have hk : letterRailB hn i ∈ [letterRailA hn i, letterRailB hn i] := by simp
  obtain ⟨hk1, hk2⟩ := level_inner i hk
  obtain ⟨hka, hkb⟩ := su.level_ne i hi hk
  obtain ⟨t, ht⟩ := su.rect_cell 1 her
  exact ⟨t, su.S_keeps (ch.S2 1) i hk (fun v hv hΩ => ch.S2_Y 1 i hi hv hΩ)
    (fun v hv hΩ => ch.S2_X 1 i hi hv hΩ)
    (fun v hv hΩ => (ch.P_S_ν 1 hk1 hk2 hka hkb hv hΩ).2) he her t ht, ht⟩

/-- The edges of the rectangle of `φ` on the middle of path `A` of `φ` lie in cells kept by
`S1 φ`, and those on the middle of path `B` in cells kept by `S2 φ`. -/
theorem S_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (φ : Fin 2)
    {k : Fin (8 * n)} (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {e : ℕ}
    (he : e ∈ (su.railMid i φ k).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect) :
    ∃ t' : Fin X.toChordRing.cells.length, e ∈ X.toChordRing.cells[t'].edges := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  fin_cases φ <;> rcases hk with rfl | rfl
  · obtain ⟨τ, hτ, heτ⟩ := ch.SA1_kept X i hi he her
    exact ch.cell_of_kept X 3 τ hτ heτ
  · obtain ⟨τ, hτ, heτ⟩ := ch.SA2_kept X i hi he her
    exact ch.cell_of_kept X 7 τ hτ heτ
  · obtain ⟨τ, hτ, heτ⟩ := ch.SB1_kept X i hi he her
    exact ch.cell_of_kept X 1 τ hτ heτ
  · obtain ⟨τ, hτ, heτ⟩ := ch.SB2_kept X i hi he her
    exact ch.cell_of_kept X 5 τ hτ heτ

/-- **`D_cov` for a handle** (Lemma 10.7). Every edge of a level cycle below the
extra level lies in a cell of the child sphere. The edges of the four arcs are outside `C_g` and
kept by `W1`, …, `W4`. An edge of a path middle of `φ` is outside `C_g` or in the rectangle of
`φ` (`mid_E`). In the first case it is on a radial path and kept by the annulus chord of that radial
path, and in the second it is kept by `S1 φ` (path `A`) or `S2 φ` (path `B`). -/
theorem D_cov (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    ∀ e ∈ (su.cyc.D i).edges, ∃ t : Fin X.toChordRing.cells.length,
      e ∈ X.toChordRing.cells[t].edges := by
  intro e he
  rcases (su.cyc.hD_edges i e).mp he with ⟨φ, k, hk, h⟩ | ⟨P, hP, h⟩
  · obtain ⟨hk1, hk2⟩ := level_inner i hk
    have h' : e ∈ (su.railMid i φ k).edges := h
    rcases su.mid_E i φ hk1 hk2 h' with ho | hre
    · have hk' := hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases letterMid_edges.mp h with hx | hr | hy
      · have hx' : e ∈ (su.partX i φ k).edges := hx
        fin_cases φ <;> rcases hk' with rfl | rfl
        · exact ch.W4_cov X i hi (Or.inr (Or.inr hx')) ho
        · exact ch.W1_cov X i hi (Or.inl hx') ho
        · exact ch.W1_cov X i hi (Or.inr (Or.inr hx')) ho
        · exact ch.W2_cov X i hi (Or.inl hx') ho
      · exact (Set.disjoint_left.mp su.partition.2
          ((su.ext.rc.emb.he_img _).mpr (by
            obtain ⟨j, hj, rfl⟩ := (su.rail_props φ k hk1 hk2).2.2.2.2.1 e hr
            exact ⟨j, ((su.ext.st φ).hE_sub ((su.prep.rect φ).hE_sub_st hj)).1, rfl⟩)) ho).elim
      · have hy' : e ∈ (su.partY i φ k).edges := hy
        fin_cases φ <;> rcases hk' with rfl | rfl
        · exact ch.W3_cov X i hi (Or.inl hy') ho
        · exact ch.W2_cov X i hi (Or.inr (Or.inr hy')) ho
        · exact ch.W4_cov X i hi (Or.inl hy') ho
        · exact ch.W3_cov X i hi (Or.inr (Or.inr hy')) ho
    · exact ch.S_cov X i hi φ hk h' hre
  · have ho := (su.cyc.harc i P hP).2.2.2.2 e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact ch.W1_cov X i hi (Or.inr (Or.inl h)) ho
    · exact ch.W2_cov X i hi (Or.inr (Or.inl h)) ho
    · exact ch.W3_cov X i hi (Or.inr (Or.inl h)) ho
    · exact ch.W4_cov X i hi (Or.inr (Or.inl h)) ho

end Chords

end LetterHandleSetup

/-- **The level cycles of a handle run in the kept cells** (`LetterHandleCovStatement`, by
`Chords.D_cov`). -/
theorem letterHandleCov : LetterHandleCovStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch X i hi
  exact ch.D_cov X i hi

end

end MinorDecomp
