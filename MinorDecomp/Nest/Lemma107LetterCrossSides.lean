module

public import MinorDecomp.Nest.Lemma107LetterCrossRuns
import MinorDecomp.Wram.FastArithHook

/-!
# The sides of the traces of a crosscap

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) says that the trace `Γ_l` of
each level cycle separates the opening face from the outside face, and that the traces are nested:
for `l < l'` the side of `Γ_l` with the opening face lies on the side of `Γ_{l'}` with the opening
face.

We get both from `ring_levels_rev` (`cross_sides`). It asks how each trace crosses the four seams
of the cycle of pieces. The run of `D_l` on a seam (`level_runs`) holds exactly the nodes of `D_l`
inside that seam (`D_inR_seg`). The edges just before and just after the run lie in kept cells of
the two pieces next to the seam. So the trace reads the run between two flags of these pieces
(`harc_of_run`, `level_harc`). The trace of `l'` meets seam `2` on the `X` boundary beyond every
node of the trace of `l`, since its path `A` is further out (`level_wit`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Places in a slice -/

/-- A member of a list at a place from `a` up to `b - 1` is in the slice from `a` to `b`. -/
theorem letterSlice_mem {l : List ℕ} {a b v : ℕ} (hv : v ∈ l) (ha : a ≤ l.idxOf v)
    (hb : l.idxOf v < b) : v ∈ letterSlice l a b := by
  have hlt := List.idxOf_lt_length_of_mem hv
  unfold letterSlice
  refine List.mem_iff_getElem.mpr ⟨l.idxOf v - a, by simp; wr_omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]
  simp only [show a + (l.idxOf v - a) = l.idxOf v by wr_omega]
  exact List.getElem_idxOf hlt

/-- The place of a member of a slice of a list with distinct entries. -/
theorem letterSlice_idxOf {l : List ℕ} (hnd : l.Nodup) {a b u : ℕ}
    (hu : u ∈ letterSlice l a b) : (letterSlice l a b).idxOf u = l.idxOf u - a := by
  have hsnd : (letterSlice l a b).Nodup := (letterSlice_sublist l a b).nodup hnd
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hu
  have hlen : (letterSlice l a b).length = min (b - a) (l.length - a) := by
    simp [letterSlice]
  have hq' : a + q < l.length := by wr_omega
  have heq : (letterSlice l a b)[q] = l[a + q] := by
    simp only [letterSlice, List.getElem_take, List.getElem_drop]
  rw [hsnd.idxOf_getElem, heq, hnd.idxOf_getElem]
  wr_omega

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-- **The arc of a trace across a seam, from a run of the cycle.** Let `Γ` be the trace of a
cycle `D` through the cells of the child sphere, with good flags only. Let the places from `s` to
`s + m - 1` of `D` be a run, with a node inside it and one outside it. Suppose the edge of `D` just
before the run is in a kept cell of source `j`, and the edge just after it in a kept cell of source
`j'`. Suppose a vertex of `D` in `inR j''` lies in the run exactly when `j'' = j`. Then the trace
has two flags, of pieces `j` and `j'`, such that the labels read after the first, up to the second,
are the nodes of the run: they are in no `inR` other than `inR j`, and the other labels miss
`inR j`. -/
theorem harc_of_run (p₀ : Fin k) {G : Graph} {D : Cycle}
    {Γ : List (Fin X.toRing.fin.A.F)}
    (hΓ : LetterTraceProps G X.toRing.fin.A X.cells X.cellRefs D Γ)
    (hgood : ∀ c ∈ Γ, ∃ q, X.GoodFlag q c) (inR : Fin k → List ℕ) {j j' : Fin k} {s m : ℕ}
    (hs : 1 ≤ s) (hsm : s + m ≤ D.verts.length)
    (hin : ∃ x, s ≤ x ∧ x < s + m ∧ X.toRing.fin.A.IsNode (D.verts.getD x 0))
    (hout : ∃ y < D.verts.length, (y < s ∨ s + m ≤ y) ∧ X.toRing.fin.A.IsNode (D.verts.getD y 0))
    {τ : Fin (X.cs j).length} (hτ : (X.ch j).KeptCell (X.refs j) τ)
    (heτ : D.edges.getD (s - 1) 0 ∈ (X.cs j)[τ].edges)
    {τ' : Fin (X.cs j').length} (hτ' : (X.ch j').KeptCell (X.refs j') τ')
    (heτ' : D.edges.getD (s + m - 1) 0 ∈ (X.cs j')[τ'].edges)
    (hR : ∀ x < D.verts.length, ∀ j'', D.verts.getD x 0 ∈ inR j'' →
      (j'' = j ↔ s ≤ x ∧ x < s + m)) :
    ∃ (b a : ℕ) (hb : b < Γ.length) (ha : a < Γ.length),
      X.pieceOf p₀ Γ[b] = j ∧ X.pieceOf p₀ Γ[a] = j' ∧
      ∀ d {v : ℕ}, X.toRing.fin.A.lab (Γ[(b + d + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) =
          some v →
        (d < (a + Γ.length - b) % Γ.length → ∀ j'', v ∈ inR j'' → j'' = j) ∧
        ((a + Γ.length - b) % Γ.length ≤ d → d < Γ.length → v ∉ inR j) := by
  obtain ⟨b, a, hb, ha, hB, hA, hlab⟩ := hΓ.2.2.2.2.2.2.2 s m hs hsm hin hout
  -- The piece of a flag on the chord of a cell that holds an edge of a kept cell.
  have key : ∀ (i : Fin k) (σ : Fin (X.cs i).length), (X.ch i).KeptCell (X.refs i) σ →
      ∀ (e : ℕ) (c : Fin X.toRing.fin.A.F), c ∈ Γ → e ∈ (X.cs i)[σ].edges →
      (∀ t : Fin X.cells.length, e ∈ X.cells[t].edges →
        ∃ u ∈ X.cells[t].ports, ∃ w ∈ X.cells[t].ports, u ≠ w ∧ c = (X.cellRefs t).chord u w) →
      X.pieceOf p₀ c = i := by
    intro i σ hσ e c hc he hcell
    obtain ⟨t, hct, hch⟩ := X.kept_index hσ
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := hcell t (by rw [hct]; exact he)
    rw [hct] at hu hw
    have hg := hgood _ hc
    rw [hch] at hg ⊢
    exact X.pieceOf_kept p₀ hσ hu hw huw hg
  refine ⟨b, a, hb, ha, key j τ hτ _ _ (List.getElem_mem hb) heτ hB,
    key j' τ' hτ' _ _ (List.getElem_mem ha) heτ' hA, fun d v hv => ⟨fun hd j'' hj'' => ?_,
      fun hd hdl hj => ?_⟩⟩
  · have hdl : d < Γ.length := lt_of_lt_of_le hd (Nat.mod_lt _ (by wr_omega)).le
    obtain ⟨x, hx, hxl, hiff⟩ := hlab d hdl
    rw [hv] at hxl
    cases hxl
    exact (hR x hx j'' hj'').mpr (hiff.mp hd)
  · obtain ⟨x, hx, hxl, hiff⟩ := hlab d hdl
    rw [hv] at hxl
    cases hxl
    exact absurd ((hR x hx j hj).mp rfl) (fun h => absurd (hiff.mpr h) (by wr_omega))

end LetterChordRing

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The edges into the first contacts -/

/-- The edge of `radX k` into its first contact with `Ω_g` lies outside `C_g`. -/
theorem X_in_edge_out (k : Fin (8 * n)) :
    (su.radX k).edges.getD (su.fX k - 1) 0 ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, -, -, hpath, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k))
  have hpath' : ((su.radX k).subpath 0 (su.fX k)).IsPathIn S.graph
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := hpath
  have h1 := su.ax_lt_fX ⟨0, by wr_omega⟩ k
  have h2 := su.fX_lt k
  have hl := (su.hX_orth (su.ext.sel k)).1.1.2.2.1
  change (su.radX k).edges.length + 1 = (su.radX k).verts.length at hl
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact letterPath_edge_mem hpath' _ ((Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) _).mpr
    ⟨su.fX k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩)

/-- The edge of `radY k` into its first contact with `Ω_g` lies outside `C_g`. -/
theorem Y_in_edge_out (k : Fin (8 * n)) :
    (su.radY k).edges.getD (su.fY k - 1) 0 ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := by
  obtain ⟨-, -, -, hpath, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k))
  have hpath' : ((su.radY k).subpath 0 (su.fY k)).IsPathIn S.graph
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts
      (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges := hpath
  have h1 := su.ay_lt_fY ⟨0, by wr_omega⟩ k
  have h2 := su.fY_lt k
  have hl := (su.hY_orth (su.ext.sel k)).1.1.2.2.1
  change (su.radY k).edges.length + 1 = (su.radY k).verts.length at hl
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact letterPath_edge_mem hpath' _ ((Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) _).mpr
    ⟨su.fY k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩)

/-- The edge of `radX k` into its first contact is an edge of its part from the cycle of level
`i` to the restriction point. -/
theorem X_in_edge_mem (i : Fin (3 * n + 3)) (k : Fin (8 * n)) :
    (su.radX k).edges.getD (su.fX k - 1) 0 ∈
      ((su.radX k).subpath (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))).edges := by
  have h1 := su.ax_lt_fX i k
  have h2 := su.fX_le k
  have hb : su.ext.bX0 (su.ext.sel k) + 1 < (su.radX k).verts.length := su.ext.hbX0 _
  have hl := (su.hX_orth (su.ext.sel k)).1.1.2.2.1
  change (su.radX k).edges.length + 1 = (su.radX k).verts.length at hl
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Path.mem_subpath_edges_iff (su.cyc.hax i k).le (by wr_omega) _).mpr
    ⟨su.fX k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩

/-- The edge of `radY k` into its first contact is an edge of its part from the cycle of level
`i` to the restriction point. -/
theorem Y_in_edge_mem (i : Fin (3 * n + 3)) (k : Fin (8 * n)) :
    (su.radY k).edges.getD (su.fY k - 1) 0 ∈
      ((su.radY k).subpath (su.cyc.ay i k) (su.ext.bY0 (su.ext.sel k))).edges := by
  have h1 := su.ay_lt_fY i k
  have h2 := su.fY_le k
  have hb : su.ext.bY0 (su.ext.sel k) + 1 < (su.radY k).verts.length := su.ext.hbY0 _
  have hl := (su.hY_orth (su.ext.sel k)).1.1.2.2.1
  change (su.radY k).edges.length + 1 = (su.radY k).verts.length at hl
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Path.mem_subpath_edges_iff (su.cyc.hay i k).le (by wr_omega) _).mpr
    ⟨su.fY k - 1, by wr_omega, by wr_omega, by wr_omega, rfl⟩

/-! ## The level cycles on `Ω_g` -/

/-- **A vertex of a level cycle on `Ω_g` is on one of its four runs.** The arcs of the level are
on its cycle, which misses `Ω_g`. The pushed paths meet `Ω_g` only at their restriction points
(`rail_Ω`). A vertex of a radial path on `Ω_g` comes at or after its first contact
(`letterFirst_le`). -/
theorem D_Ω_seg (i : Fin (3 * n + 3)) {v : ℕ} (hv : v ∈ (su.cyc.D i).verts)
    (hΩ : v ∈ su.ext.rc.Ω_g) : ∃ j, v ∈ (su.seg i j).verts := by
  -- On the middle of path `k`, a vertex on `Ω_g` is on `segX k` or `segY k`.
  have hmid : ∀ k : Fin (8 * n), v ∈ (su.railMid i k).verts →
      v ∈ (su.segX k).verts ∨ v ∈ (su.segY k).verts := by
    intro k hk
    have hbX : su.ext.bX0 (su.ext.sel k) + 1 < (su.radX k).verts.length := su.ext.hbX0 _
    have hbY : su.ext.bY0 (su.ext.sel k) + 1 < (su.radY k).verts.length := su.ext.hbY0 _
    have hcX : su.cX k ∈ (su.segX k).verts :=
      (Path.mem_subpath_verts_iff (su.fX_le k) (by wr_omega) _).mpr
        ⟨_, su.fX_le k, le_refl _, by wr_omega, rfl⟩
    have hcY : su.cY k ∈ (su.segY k).verts :=
      (Path.mem_subpath_verts_iff (su.fY_le k) (by wr_omega) _).mpr
        ⟨_, su.fY_le k, le_refl _, by wr_omega, rfl⟩
    rcases (su.cyc.hmid_verts i k v).mp hk with h | h | h
    · obtain ⟨q, -, hq2, hq, rfl⟩ :=
        (Path.mem_subpath_verts_iff (su.cyc.hax i k).le (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mp h
      left
      exact (Path.mem_subpath_verts_iff (su.fX_le k) (by wr_omega) _).mpr
        ⟨q, letterFirst_le su.ext.rc hq hΩ, hq2, hq, rfl⟩
    · rcases su.rail_Ω k h hΩ with rfl | rfl
      exacts [Or.inl hcX, Or.inr hcY]
    · obtain ⟨q, -, hq2, hq, rfl⟩ :=
        (Path.mem_subpath_verts_iff (su.cyc.hay i k).le (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mp h
      right
      exact (Path.mem_subpath_verts_iff (su.fY_le k) (by wr_omega) _).mpr
        ⟨q, letterFirst_le su.ext.rc hq hΩ, hq2, hq, rfl⟩
  rcases (su.cyc.hD_verts i v).mp hv with h | h | h | h
  · rcases hmid _ h with h' | h'
    exacts [⟨2, h'⟩, ⟨1, h'⟩]
  · exact (letterΩ_not_C su.ext.rc hΩ (ne_of_lt (su.gR_lt_ring i))
      ((su.cyc.harcG i).2.2.2.2.1 v h)).elim
  · rcases hmid _ h with h' | h'
    exacts [⟨0, h'⟩, ⟨3, h'⟩]
  · exact (letterΩ_not_C su.ext.rc hΩ (ne_of_lt (su.gR_lt_ring i))
      ((su.cyc.harcW i).2.2.2.2.1 v h)).elim

namespace Chords

variable {su} (ch : su.Chords)

/-- The labels inside the seams are on `Ω_g`: they are on the boundaries. -/
theorem inR_Ω (j : Fin 4) {v : ℕ} (hv : v ∈ ch.labels.inR j) : v ∈ su.ext.rc.Ω_g := by
  fin_cases j <;> simp only [labels, letterFin4, List.mem_reverse] at hv
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Xb_Ω ((letterSlice_sublist _ _ _).subset hv)
  · exact su.Yb_Ω ((letterSlice_sublist _ _ _).subset hv)

/-- **The runs of a level cycle on `Ω_g` lie inside the seams.** Run `j` of level `i` on `Ω_g` is
on the boundary of its radial path, strictly between the corners of seam `j`: the paths of the level
lie strictly outside the paths `a*` and `b*` (`level_rails`), and the boundaries are in the order of
the paths (`X_order`, `Y_order`). -/
theorem seg_inR (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) (j : Fin 4) {v : ℕ}
    (hv : v ∈ (su.seg i j).verts) (hΩ : v ∈ su.ext.rc.Ω_g) : v ∈ ch.labels.inR j := by
  obtain ⟨hA1, hA2, hAa, -, -, hB1, hB2, hBb, -, -⟩ := su.level_rails i hi
  obtain ⟨-, -, -, -, -, -, -, -⟩ := su.ends_pos
  have hsa := su.aS_inner
  have hsb := su.bS_inner
  fin_cases j <;> simp only [seg, letterFin4, labels, List.mem_reverse] at hv ⊢
  · -- On `radX B`, beyond the ends of path `b*` on the `X` boundary.
    have hbX : su.ext.bX0 (su.ext.sel (letterRailB hn i)) + 1 <
        (su.radX (letterRailB hn i)).verts.length := su.ext.hbX0 _
    have hpre := letterSub_mono₂ (Nat.zero_le _) (su.fX_le _) le_rfl (by wr_omega) hv
    have hin := su.mem_inX hB1 hB2 hpre hΩ
    have hpos := su.Xb_pos hin
    have h1 := su.X_order hsb.1 hBb hB2 (su.wX_mem_pre _) (su.wX_Ω _) hpre hΩ
    have h2 := su.X_order hsb.1 hBb hB2 (su.cX_mem_pre _) (su.cX_Ω _) hpre hΩ
    exact letterSlice_mem (su.mem_Xb_of_inX hin)
      (by simp only [b0p, pwB, pcB]; wr_omega) (by wr_omega)
  · -- On `radY A`, before the ends of path `a*` on the `Y` boundary.
    have hbY : su.ext.bY0 (su.ext.sel (letterRailA hn i)) + 1 <
        (su.radY (letterRailA hn i)).verts.length := su.ext.hbY0 _
    have hpre := letterSub_mono₂ (Nat.zero_le _) (su.fY_le _) le_rfl (by wr_omega) hv
    have hin := su.mem_inY hA1 hA2 hpre hΩ
    have hpos := su.Yb_pos hin
    have h1 := su.Y_order hA1 hAa hsa.2 hpre hΩ (su.wY_mem_pre _) (su.wY_Ω _)
    have h2 := su.Y_order hA1 hAa hsa.2 hpre hΩ (su.cY_mem_pre _) (su.cY_Ω _)
    exact letterSlice_mem (su.mem_Yb_of_inY hin) (by wr_omega)
      (by simp only [b1p, qwA, qcA]; wr_omega)
  · -- On `radX A`, before the ends of path `a*` on the `X` boundary.
    have hbX : su.ext.bX0 (su.ext.sel (letterRailA hn i)) + 1 <
        (su.radX (letterRailA hn i)).verts.length := su.ext.hbX0 _
    have hpre := letterSub_mono₂ (Nat.zero_le _) (su.fX_le _) le_rfl (by wr_omega) hv
    have hin := su.mem_inX hA1 hA2 hpre hΩ
    have hpos := su.Xb_pos hin
    have h1 := su.X_order hA1 hAa hsa.2 hpre hΩ (su.wX_mem_pre _) (su.wX_Ω _)
    have h2 := su.X_order hA1 hAa hsa.2 hpre hΩ (su.cX_mem_pre _) (su.cX_Ω _)
    exact letterSlice_mem (su.mem_Xb_of_inX hin) (by wr_omega)
      (by simp only [b2p, pwA, pcA]; wr_omega)
  · -- On `radY B`, beyond the ends of path `b*` on the `Y` boundary.
    have hbY : su.ext.bY0 (su.ext.sel (letterRailB hn i)) + 1 <
        (su.radY (letterRailB hn i)).verts.length := su.ext.hbY0 _
    have hpre := letterSub_mono₂ (Nat.zero_le _) (su.fY_le _) le_rfl (by wr_omega) hv
    have hin := su.mem_inY hB1 hB2 hpre hΩ
    have hpos := su.Yb_pos hin
    have h1 := su.Y_order hsb.1 hBb hB2 (su.wY_mem_pre _) (su.wY_Ω _) hpre hΩ
    have h2 := su.Y_order hsb.1 hBb hB2 (su.cY_mem_pre _) (su.cY_Ω _) hpre hΩ
    exact letterSlice_mem (su.mem_Yb_of_inY hin)
      (by simp only [b3p, qwB, qcB]; wr_omega) (by wr_omega)

/-- **A vertex of a level cycle inside seam `j` is on run `j`.** It is on `Ω_g`, so on some run
(`D_Ω_seg`), and that run lies inside its own seam (`seg_inR`). The seams have no common inner
label. -/
theorem D_inR_seg (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {j : Fin 4} {v : ℕ}
    (hv : v ∈ (su.cyc.D i).verts) (hj : v ∈ ch.labels.inR j) : v ∈ (su.seg i j).verts := by
  obtain ⟨j₀, h₀⟩ := su.D_Ω_seg i hv (ch.inR_Ω j hj)
  obtain ⟨_, _, _, _, _, _, _, _, _, hRR, _⟩ := LetterRingLabels.blocks ch.labels_nodup
  obtain rfl := hRR j₀ j v (ch.seg_inR i hi j₀ h₀ (ch.inR_Ω j hj)) hj
  exact h₀

/-- The corners of the seams are on `Ω_g`: the corners `a j` are restriction points of the paths `1`
and `8n - 2`, and the corners `b j` are on the boundaries. -/
theorem corner_Ω (j : Fin 4) : ch.labels.a j ∈ su.ext.rc.Ω_g ∧ ch.labels.b j ∈ su.ext.rc.Ω_g := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := su.ends_pos
  have hX : ∀ q, q < su.Xb.length → su.Xb.getD q 0 ∈ su.ext.rc.Ω_g := fun q hq =>
    su.Xb_Ω (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hY : ∀ q, q < su.Yb.length → su.Yb.getD q 0 ∈ su.ext.rc.Ω_g := fun q hq =>
    su.Yb_Ω (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  fin_cases j <;> simp only [labels, letterFin4]
  · exact ⟨by rw [xR', xR_eq]; exact su.cX_Ω _, hX _ (by simp only [b0p]; wr_omega)⟩
  · exact ⟨by rw [y1', y1_eq]; exact su.cY_Ω _, hY _ (by simp only [b1p]; wr_omega)⟩
  · exact ⟨by rw [x1', x1_eq]; exact su.cX_Ω _, hX _ (by simp only [b2p]; wr_omega)⟩
  · exact ⟨by rw [yR', yR_eq]; exact su.cY_Ω _, hY _ (by simp only [b3p]; wr_omega)⟩

/-! ## The edges next to the runs are in kept cells -/

/-- An edge of `D_l` outside `C_g` on `radY A`, `arcG` or `radX B` is in a cell kept by `W1`
(`W_keeps`). -/
theorem W1_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radY (letterRailA hn i)).subpath (su.cyc.ay i (letterRailA hn i))
        (su.ext.bY0 (su.ext.sel (letterRailA hn i)))).edges ∨ e ∈ (su.cyc.arcG i).edges ∨
      e ∈ ((su.radX (letterRailB hn i)).subpath (su.cyc.ax i (letterRailB hn i))
        (su.ext.bX0 (su.ext.sel (letterRailB hn i)))).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 0).length,
      (X.toChordRing.ch 0).KeptCell (X.toChordRing.refs 0) τ ∧
      e ∈ (X.toChordRing.cs 0)[τ].edges := by
  obtain ⟨hA1, -, hAa, -, -, -, hB2, hBb, -, -⟩ := su.level_rails i hi
  have hG := su.cyc.harcG i
  obtain ⟨t, ht⟩ := su.outer_cell heo
  refine ⟨t, su.W_keeps ch.W1 i (Or.inl rfl) (Or.inr rfl)
    (Path.reverse_isPathIn hG.1) (fun v h => hG.2.2.2.2.1 v (List.mem_reverse.mp h))
    (fun v h => (su.cyc.hD_verts i v).mpr (Or.inr (Or.inl (List.mem_reverse.mp h))))
    (fun e h => (su.cyc.hD_edges i e).mpr (Or.inr (Or.inl (List.mem_reverse.mp h))))
    (by rw [Path.reverse_first hG.1.1]; exact hG.2.2.2.1)
    (by rw [Path.reverse_last hG.1.1]; exact hG.2.2.1)
    (fun v hv hΩ => ch.W1_corner_Y hA1 hAa hv hΩ) (fun v hv hΩ => ch.W1_corner_X hBb hB2 hv hΩ)
    (fun v hv hΩ => (su.D_W_ν ch i hi hv hΩ).1) ?_ heo t ht, ht⟩
  rcases he with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_reverse.mpr h))
  · exact Or.inr (Or.inr h)

/-- An edge of `D_l` outside `C_g` on `radY B`, `arcW` or `radX A` is in a cell kept by `W2`
(`W_keeps`). -/
theorem W2_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radY (letterRailB hn i)).subpath (su.cyc.ay i (letterRailB hn i))
        (su.ext.bY0 (su.ext.sel (letterRailB hn i)))).edges ∨ e ∈ (su.cyc.arcW i).edges ∨
      e ∈ ((su.radX (letterRailA hn i)).subpath (su.cyc.ax i (letterRailA hn i))
        (su.ext.bX0 (su.ext.sel (letterRailA hn i)))).edges)
    (heo : e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) :
    ∃ τ : Fin (X.toChordRing.cs 2).length,
      (X.toChordRing.ch 2).KeptCell (X.toChordRing.refs 2) τ ∧
      e ∈ (X.toChordRing.cs 2)[τ].edges := by
  obtain ⟨hA1, -, hAa, -, -, -, hB2, hBb, -, -⟩ := su.level_rails i hi
  have hW := su.cyc.harcW i
  obtain ⟨t, ht⟩ := su.outer_cell heo
  exact ⟨t, su.W_keeps ch.W2 i (Or.inr rfl) (Or.inl rfl)
    hW.1 (fun v h => hW.2.2.2.2.1 v h)
    (fun v h => (su.cyc.hD_verts i v).mpr (Or.inr (Or.inr (Or.inr h))))
    (fun e h => (su.cyc.hD_edges i e).mpr (Or.inr (Or.inr (Or.inr h)))) hW.2.2.1 hW.2.2.2.1
    (fun v hv hΩ => ch.W2_corner_Y hBb hB2 hv hΩ) (fun v hv hΩ => ch.W2_corner_X hA1 hAa hv hΩ)
    (fun v hv hΩ => (su.D_W_ν ch i hi hv hΩ).2) he heo t ht, ht⟩

/-- An edge of the rectangle on the middle of path `A` of `D_l` is in a cell kept by `S1`
(`S_keeps`). -/
theorem S1_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radX (letterRailA hn i)).subpath (su.cyc.ax i (letterRailA hn i))
        (su.ext.bX0 (su.ext.sel (letterRailA hn i)))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailA hn i))).edges ∨
      e ∈ ((su.radY (letterRailA hn i)).subpath (su.cyc.ay i (letterRailA hn i))
        (su.ext.bY0 (su.ext.sel (letterRailA hn i)))).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 1).length,
      (X.toChordRing.ch 1).KeptCell (X.toChordRing.refs 1) τ ∧
      e ∈ (X.toChordRing.cs 1)[τ].edges := by
  obtain ⟨hA1, hA2, hAa, hAa', hAb', -⟩ := su.level_rails i hi
  obtain ⟨t, ht⟩ := su.rect_cell her
  exact ⟨t, su.S_keeps ch.S1 i (Or.inl rfl) hA1 hA2
    (fun v hv hΩ => ch.S1_corner_Y hA1 hAa hv hΩ) (fun v hv hΩ => ch.S1_corner_X hA1 hAa hv hΩ)
    (fun v hv hΩ => (su.P_S_ν ch hA1 hA2 hAa' hAb' hv hΩ).1) he her t ht, ht⟩

/-- An edge of the rectangle on the middle of path `B` of `D_l` is in a cell kept by `S2`
(`S_keeps`). -/
theorem S2_kept (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {e : ℕ}
    (he : e ∈ ((su.radX (letterRailB hn i)).subpath (su.cyc.ax i (letterRailB hn i))
        (su.ext.bX0 (su.ext.sel (letterRailB hn i)))).edges ∨
      e ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailB hn i))).edges ∨
      e ∈ ((su.radY (letterRailB hn i)).subpath (su.cyc.ay i (letterRailB hn i))
        (su.ext.bY0 (su.ext.sel (letterRailB hn i)))).edges)
    (her : e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect) :
    ∃ τ : Fin (X.toChordRing.cs 3).length,
      (X.toChordRing.ch 3).KeptCell (X.toChordRing.refs 3) τ ∧
      e ∈ (X.toChordRing.cs 3)[τ].edges := by
  obtain ⟨-, -, -, -, -, hB1, hB2, hBb, hBa', hBb'⟩ := su.level_rails i hi
  obtain ⟨t, ht⟩ := su.rect_cell her
  exact ⟨t, su.S_keeps ch.S2 i (Or.inr rfl) hB1 hB2
    (fun v hv hΩ => ch.S2_corner_Y hBb hB2 hv hΩ) (fun v hv hΩ => ch.S2_corner_X hBb hB2 hv hΩ)
    (fun v hv hΩ => (su.P_S_ν ch hB1 hB2 hBa' hBb' hv hΩ).2) he her t ht, ht⟩

/-! ## The traces cross the seams in order -/

set_option maxHeartbeats 2000000 in
/-- **A trace crosses seam `j` once**. The run `j` of a level cycle on `Ω_g`
(`level_runs`) is entered from a cell of piece `j` and left into a cell of the piece before `j`.
Its nodes are the nodes of the level cycle inside seam `j` (`D_inR_seg`). So the trace has two
flags, of piece `j` and of the piece before it, whose labels in between are the nodes of the run
(`harc_of_run`). -/
theorem level_harc (X : ch.PieceRing) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {Γ : List (Fin X.toChordRing.toRing.fin.A.F)}
    (hΓ : LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
      X.toChordRing.cellRefs (su.cyc.D i) Γ) (j : Fin 4) :
    ∃ (b a : ℕ) (hb : b < Γ.length) (ha : a < Γ.length),
      X.toChordRing.pieceOf 0 Γ[b] = j ∧ ch.labels.sc (X.toChordRing.pieceOf 0 Γ[a]) = j ∧
      ∀ d {v : ℕ},
        X.toChordRing.toRing.fin.A.lab (Γ[(b + d + 1) % Γ.length]'(Nat.mod_lt _ (by wr_omega))) =
          some v →
        (d < (a + Γ.length - b) % Γ.length → ∀ j', v ∈ ch.labels.inR j' → j' = j) ∧
        ((a + Γ.length - b) % Γ.length ≤ d → d < Γ.length → v ∉ ch.labels.inR j) := by
  obtain ⟨ws, we, hbd, hdisj, -, hseg, hΩw, e0s, e0e, e1s, e1e, e2s, e2e, e3s, e3e⟩ :=
    su.level_runs i
  obtain ⟨hA1, hA2, -, -, -, hB1, hB2, -, -, -⟩ := su.level_rails i hi
  have hgood := X.trace_good i hi hΓ
  have hnd := (su.cyc.hD_cyc i).2.2.1
  -- A vertex of the level cycle inside seam `j''` is on run `j''`.
  have hR : ∀ j : Fin 4, ∀ x < (su.cyc.D i).verts.length, ∀ j'',
      (su.cyc.D i).verts.getD x 0 ∈ ch.labels.inR j'' →
        (j'' = j ↔ ws j ≤ x ∧ x < ws j + (we j - ws j)) := by
    intro j x hx j'' hv
    have hvD : (su.cyc.D i).verts.getD x 0 ∈ (su.cyc.D i).verts := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    obtain ⟨x', hx1, hx2, hx'⟩ := hseg j'' _ (ch.D_inR_seg i hi hvD hv)
    have hx'len : x' < (su.cyc.D i).verts.length := lt_of_lt_of_le hx2 (hbd j'').2.2
    have hxx : x' = x := by
      rw [List.getD_eq_getElem _ _ hx'len, List.getD_eq_getElem _ _ hx] at hx'
      exact hnd.getElem_inj_iff.mp hx'
    subst hxx
    have := hbd j
    have := hbd j''
    constructor
    · rintro rfl; wr_omega
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases hdisj j'' j hne with h | h <;> wr_omega
  have hnode : ∀ j, X.toChordRing.toRing.fin.A.IsNode ((su.cyc.D i).verts.getD (ws j) 0) :=
    fun j => X.D_Ω_node i hi (by
      have := hbd j
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _) (hΩw j)
  have hin : ∀ j, ∃ x, ws j ≤ x ∧ x < ws j + (we j - ws j) ∧
      X.toChordRing.toRing.fin.A.IsNode ((su.cyc.D i).verts.getD x 0) := fun j =>
    ⟨ws j, le_rfl, by have := hbd j; wr_omega, hnode j⟩
  have hout : ∀ j j'', j'' ≠ j → ∃ y < (su.cyc.D i).verts.length,
      (y < ws j ∨ ws j + (we j - ws j) ≤ y) ∧
      X.toChordRing.toRing.fin.A.IsNode ((su.cyc.D i).verts.getD y 0) := by
    intro j j'' hne
    have := hbd j
    have := hbd j''
    refine ⟨ws j'', by wr_omega, ?_, hnode j''⟩
    rcases hdisj j'' j hne with h | h
    · left; wr_omega
    · right; wr_omega
  have hsm : ∀ j, ws j + (we j - ws j) - 1 = we j - 1 := fun j => by have := hbd j; wr_omega
  have hle : ∀ j, ws j + (we j - ws j) ≤ (su.cyc.D i).verts.length := fun j => by
    have := hbd j; wr_omega
  fin_cases j
  · -- Seam `0`: entered down `radX B` (piece `W1`), left along path `B` (piece `S2`).
    obtain ⟨τ, hτ, heτ⟩ := ch.W1_kept X i hi (Or.inr (Or.inr (su.X_in_edge_mem i _)))
      (su.X_in_edge_out _)
    obtain ⟨τ', hτ', heτ'⟩ := ch.S2_kept X i hi (Or.inr (Or.inl e0e))
      ((su.rail_props _ hB1 hB2).2.2.2.2.1 _ e0e)
    obtain ⟨b, a, hb, ha, h1, h2, h3⟩ := X.toChordRing.harc_of_run 0 hΓ hgood ch.labels.inR
      (s := ws 0) (m := we 0 - ws 0) (hbd 0).1 (hle 0) (hin 0) (hout 0 1 (by decide)) hτ
      (by rw [e0s]; exact heτ) hτ' (by rw [hsm]; exact heτ') (hR 0)
    exact ⟨b, a, hb, ha, h1, by rw [h2]; rfl, h3⟩
  · -- Seam `1`: entered along path `A` (piece `S1`), left up `radY A` (piece `W1`).
    obtain ⟨τ, hτ, heτ⟩ := ch.S1_kept X i hi (Or.inr (Or.inl e1s))
      ((su.rail_props _ hA1 hA2).2.2.2.2.1 _ e1s)
    obtain ⟨τ', hτ', heτ'⟩ := ch.W1_kept X i hi (Or.inl (su.Y_in_edge_mem i _))
      (su.Y_in_edge_out _)
    obtain ⟨b, a, hb, ha, h1, h2, h3⟩ := X.toChordRing.harc_of_run 0 hΓ hgood ch.labels.inR
      (s := ws 1) (m := we 1 - ws 1) (hbd 1).1 (hle 1) (hin 1) (hout 1 0 (by decide)) hτ
      heτ hτ' (by rw [hsm, e1e]; exact heτ') (hR 1)
    exact ⟨b, a, hb, ha, h1, by rw [h2]; rfl, h3⟩
  · -- Seam `2`: entered down `radX A` (piece `W2`), left along path `A` (piece `S1`).
    obtain ⟨τ, hτ, heτ⟩ := ch.W2_kept X i hi (Or.inr (Or.inr (su.X_in_edge_mem i _)))
      (su.X_in_edge_out _)
    obtain ⟨τ', hτ', heτ'⟩ := ch.S1_kept X i hi (Or.inr (Or.inl e2e))
      ((su.rail_props _ hA1 hA2).2.2.2.2.1 _ e2e)
    obtain ⟨b, a, hb, ha, h1, h2, h3⟩ := X.toChordRing.harc_of_run 0 hΓ hgood ch.labels.inR
      (s := ws 2) (m := we 2 - ws 2) (hbd 2).1 (hle 2) (hin 2) (hout 2 0 (by decide)) hτ
      (by rw [e2s]; exact heτ) hτ' (by rw [hsm]; exact heτ') (hR 2)
    exact ⟨b, a, hb, ha, h1, by rw [h2]; rfl, h3⟩
  · -- Seam `3`: entered along path `B` (piece `S2`), left up `radY B` (piece `W2`).
    obtain ⟨τ, hτ, heτ⟩ := ch.S2_kept X i hi (Or.inr (Or.inl e3s))
      ((su.rail_props _ hB1 hB2).2.2.2.2.1 _ e3s)
    obtain ⟨τ', hτ', heτ'⟩ := ch.W2_kept X i hi (Or.inl (su.Y_in_edge_mem i _))
      (su.Y_in_edge_out _)
    obtain ⟨b, a, hb, ha, h1, h2, h3⟩ := X.toChordRing.harc_of_run 0 hΓ hgood ch.labels.inR
      (s := ws 3) (m := we 3 - ws 3) (hbd 3).1 (hle 3) (hin 3) (hout 3 0 (by decide)) hτ
      heτ hτ' (by rw [hsm, e3e]; exact heτ') (hR 3)
    exact ⟨b, a, hb, ha, h1, by rw [h2]; rfl, h3⟩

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
`radX` of path `A` of level `l'` with `Ω_g` is a node of the trace of `l'` inside seam `2`. Every
node of the trace of `l` inside seam `2` is on `radX` of path `A` of level `l`, which comes
earlier on the `X` boundary since its path index is smaller (`X_order`). -/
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
  obtain ⟨hA1, -, -, -, -, -, -, -, -, -⟩ := su.level_rails l hl
  obtain ⟨-, hA2', -, -, -, -, -, -, -, -⟩ := su.level_rails l' hl'
  have hAA : letterRailA hn l < letterRailA hn l' := by
    show (letterRailA hn l).1 < (letterRailA hn l').1
    simp only [letterRailA]; have : l.1 < l'.1 := hll; wr_omega
  wr_set A' := letterRailA hn l' with eA'
  have hbX : su.ext.bX0 (su.ext.sel A') + 1 < (su.radX A').verts.length := su.ext.hbX0 _
  have hvD : su.wX A' ∈ (su.cyc.D l').verts := PieceRing.wX_D l' (Or.inl rfl)
  have hvΩ := su.wX_Ω A'
  have hvseg : su.wX A' ∈ (su.seg l' 2).verts :=
    (Path.mem_subpath_verts_iff (su.fX_le A') (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
      ⟨_, le_rfl, su.fX_le A', su.fX_lt A', rfl⟩
  have hvR := ch.seg_inR l' hl' 2 hvseg hvΩ
  refine ⟨2, su.wX A', hvR, (hΓ'.2.2.2.1 _).mpr ⟨hvD, X.D_Ω_node l' hl' hvD hvΩ⟩, ?_⟩
  intro c hc w hw hwR
  have hwD := (((hΓ.2.2.2.1 w).mp ⟨c, hc, hw⟩)).1
  have hwΩ := ch.inR_Ω 2 hwR
  have hwseg := ch.D_inR_seg l hl hwD hwR
  have hbX' : su.ext.bX0 (su.ext.sel (letterRailA hn l)) + 1 <
      (su.radX (letterRailA hn l)).verts.length := su.ext.hbX0 _
  have hwpre := letterSub_mono₂ (Nat.zero_le _) (su.fX_le _) le_rfl (by wr_omega) hwseg
  have hord := su.X_order hA1 hAA hA2' hwpre hwΩ (su.wX_mem_pre A') hvΩ
  have hsn := LetterRingLabels.seam_nodup ch.labels_nodup 2
  have hw1 := (letterIdxOf_mid hsn hwR).1
  have hv1 := (letterIdxOf_mid hsn hvR).1
  simp only [LetterRingLabels.seam] at hw1 hv1 ⊢
  rw [hw1, hv1]
  simp only [labels, letterFin4] at hwR hvR ⊢
  rw [letterSlice_idxOf su.Xb_nodup hwR, letterSlice_idxOf su.Xb_nodup hvR]
  wr_omega

/-! ## The sides of the traces -/

/-- **The sides of the traces of a crosscap**. Take a trace of each level cycle
below the extra level. No trace has the opening face and the outside face on one side. For
`l < l'`, the side of the trace of `l` with the opening face lies on the side of the trace of `l'`
with the opening face. This is `ring_levels_rev`. Each trace crosses each seam once, in the order
of the pieces (`level_harc`). No trace reads a corner (`level_corner`). The traces have no common
label, since the level cycles are disjoint. The trace of `l'` meets seam `2` beyond the trace of
`l` (`level_wit`). -/
theorem cross_sides (X : ch.PieceRing)
    (Γ : Fin (3 * n + 2) → List (Fin X.toChordRing.toRing.fin.A.F))
    (hΓ : ∀ l : Fin (3 * n + 2), LetterTraceProps S.graph X.toChordRing.toRing.fin.A
      X.toChordRing.cells X.toChordRing.cellRefs (su.cyc.D ⟨l.1, by wr_omega⟩) (Γ l)) :
    (∀ l, ¬ X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) X.toChordRing.toRing.fo
      X.toChordRing.toRing.ft) ∧
    ∀ l l', l < l' → ∀ z,
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l) z X.toChordRing.toRing.fo →
      X.toChordRing.toRing.fin.A.SameFaceSide (Γ l') z X.toChordRing.toRing.fo := by
  have hsc : ∀ i, ch.labels.sc i ≠ i := by
    intro i; show letterNext4 i ≠ i; fin_cases i <;> decide
  have hsc_inj : Function.Injective ch.labels.sc := by
    show Function.Injective letterNext4
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hlen : ∀ (u : Fin 4 → ℕ) (I : Fin 4 → List ℕ),
      2 ≤ ([u 0] ++ I 0 ++ [u 1] ++ I 1 ++ [u 2] ++ I 2 ++ [u 3] ++ I 3).length := by
    intro u I; simp only [List.length_append, List.length_singleton]; wr_omega
  refine X.toChordRing.toRing.ring_levels_rev ch.labels ch.labels_nodup hsc hsc_inj
    (fun i => X.hquad i) X.hfs0 (hlen _ _) ?_ X.hfs1 (hlen _ _) ?_ Γ (fun l => (hΓ l).1) ?_ ?_
    (fun _ => X.toChordRing.pieceOf 0) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
      ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]
  · intro u hu
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hu
    rcases hu with h | h | h | h | h | h | h | h
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
      ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]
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

end LetterCrossSetup

end

end MinorDecomp
