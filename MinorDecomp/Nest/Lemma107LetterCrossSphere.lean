module

public import MinorDecomp.Nest.Lemma107LetterCrossSides
public import MinorDecomp.Nest.Lemma107LetterSphere
import MinorDecomp.Wram.FastArithHook

/-!
# The traced sphere of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the level
cycles of a crosscap band in the child sphere glued from its four pieces. Here we prove
`LetterCrossSphereStatement` (`letterCrossSphere`).

The cells and their conditions come from `Nest/Lemma107LetterCrossCells.lean`, `D_cov` from
`Nest/Lemma107LetterCrossCov.lean`, the traces from `level_trace`, and their sides from
`cross_sides`. What is left are the opening nodes (`openPorts_nodup`, `openPorts_off`) and the
order of the gap radial paths on the top trace (`gap_sublist`).
-/

namespace MinorDecomp

@[expose] public section

/-- A sublist of a list that misses its last entry is a sublist of the list without it. -/
theorem letterSublist_dropLast {l a : List ℕ} (hane : a ≠ []) (hsub : l.Sublist a)
    (hnl : a.getLast hane ∉ l) : l.Sublist a.dropLast := by
  have hsp : a.dropLast ++ [a.getLast hane] = a := List.dropLast_append_getLast hane
  rw [← hsp] at hsub
  obtain ⟨l₁, l₂, hl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hsub
  have hl₂ : l₂ = [] := by
    rcases List.sublist_singleton.mp hs₂ with h | h
    · exact h
    · exact (hnl (by rw [hl, h]; simp)).elim
  rw [hl, hl₂, List.append_nil]
  exact hs₁

/-- A vertex of a path with at least one edge, all of whose edges are in a subgraph `H` of `G`,
is a vertex of `H`: it is an end of an edge of the path. -/
theorem letterPath_vert_sub {G : Graph} {V E : Set ℕ} {H : Subgraph} (hH : H.IsSubgraphOf G)
    {Q : Path} (hQ : Q.IsPathIn G V E) (hlen : 2 ≤ Q.verts.length)
    (hE : ∀ e ∈ Q.edges, e ∈ H.edges) {v : ℕ} (hv : v ∈ Q.verts) : v ∈ H.verts := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hlen_e : Q.edges.length + 1 = Q.verts.length := hQ.2.2.1
  by_cases hj0 : j < Q.edges.length
  · obtain ⟨h, -, hjoin⟩ := hQ.2.2.2.2 ⟨j, hj0⟩
    obtain ⟨h', he1, he2⟩ := hH.2 _ (hE _ (List.getElem_mem hj0))
    rw [List.getD_eq_getElem _ _ hj] at hjoin
    rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ he1
    · exact h2 ▸ he2
  · have hpred : j - 1 < Q.edges.length := by wr_omega
    obtain ⟨h, -, hjoin⟩ := hQ.2.2.2.2 ⟨j - 1, hpred⟩
    obtain ⟨h', he1, he2⟩ := hH.2 _ (hE _ (List.getElem_mem hpred))
    have hjeq : j - 1 + 1 = j := by wr_omega
    rw [hjeq, List.getD_eq_getElem _ _ hj] at hjoin
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ he2
    · exact h1 ▸ he1

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path} {radG1 : Fin g1 → Path}
  {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The sides on their full paths -/

/-- A vertex of a path other than its first is in the tail of its vertices. -/
theorem letterTail_of_ne_first {P : Path} {v : ℕ} (hv : v ∈ P.verts) (hne : v ≠ P.first) :
    v ∈ P.verts.tail := by
  cases hvs : P.verts with
  | nil => rw [hvs] at hv; simp at hv
  | cons a tl =>
    rw [hvs] at hv
    rcases List.mem_cons.mp hv with rfl | htl
    · exact (hne (by simp [Path.first, hvs])).elim
    · simpa using htl

/-- An inner vertex of path `k`, pushed to `S`, is on the full path `P_paths (sel k)`: the full
path is the part of `radX k` up to the restriction point, then the pushed path without its first
vertex, and so on (`hfull_verts`). -/
theorem rail_inner_full (k : Fin (8 * n)) {u : ℕ} (hu : u ∈ (su.ext.st.rails k).inner) :
    su.ext.rc.emb.vEmb u ∈ (P_paths (su.ext.sel k)).verts := by
  have hP := su.ext.hst_paths k
  have huM := (Path.mem_inner_iff hP.2.1 hP.1 u).mp hu
  have hpush_tail : su.ext.rc.emb.vEmb u ∈
      (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.tail := by
    change su.ext.rc.emb.vEmb u ∈ ((su.ext.st.rails k).verts.map su.ext.rc.emb.vEmb).tail
    rw [← List.map_tail]
    exact List.mem_map_of_mem (letterTail_of_ne_first huM.1 huM.2.1)
  exact (su.prep.hfull_verts k _).mp (by
    unfold Path.append; simp only [List.mem_append]; exact Or.inl (Or.inr hpush_tail))

/-- The side `R` is on the full path `8n - 2`, and the side `L` on the full path `1`. -/
theorem side_full {v : ℕ} :
    (v ∈ su.Rs → v ∈ (P_paths (su.ext.sel ⟨8 * n - 2, by wr_omega⟩)).verts) ∧
    (v ∈ su.Ls → v ∈ (P_paths (su.ext.sel ⟨1, by wr_omega⟩)).verts) := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact su.rail_inner_full ⟨8 * n - 2, by wr_omega⟩ (su.prep.rect.hR_sub u hu)
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact su.rail_inner_full ⟨1, by wr_omega⟩ (su.prep.rect.hL_sub u hu)

/-! ## The gap radial paths on a level cycle -/

/-- **The contacts of the second gap are in gap order along a level cycle.** They lie on the arc
`arcW` in gap order (`hG2_order`). The last vertex of `arcW` is on `radX A`, which misses the gap
radial paths, so they lie on `arcW` without its last vertex. That is the last part of the level
cycle (`hD_eq`). -/
theorem gap_sublist (i : Fin (3 * n + 3)) (w : Fin g2 → ℕ)
    (hw : ∀ k, w k ∈ ((radG2 k).subpath 0 (su.cyc.fg2 k)).verts ∧ w k ∈ (su.cyc.D i).verts) :
    (List.ofFn w).Sublist (su.cyc.D i).verts := by
  have hsub_arcW : (List.ofFn w).Sublist (su.cyc.arcW i).verts := su.cyc.hG2_order i w hw
  have harcW := su.cyc.harcW i
  have hne_arcW : (su.cyc.arcW i).verts ≠ [] := harcW.1.1
  have hlast_not : (su.cyc.arcW i).verts.getLast hne_arcW ∉ List.ofFn w := by
    intro hmem
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hmem
    have hlast_eq : (su.cyc.arcW i).verts.getLast hne_arcW = (su.cyc.arcW i).last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne_arcW]
      rfl
    have hradX : w k ∈ (su.radX (letterRailA hn i)).verts := by
      rw [hk, hlast_eq, harcW.2.2.2.1]
      exact List.getElem_mem _
    have hradG : w k ∈ (radG2 k).verts := by
      obtain ⟨q, -, -, hq_lt, hq_eq⟩ :=
        (Path.mem_subpath_verts_iff (Nat.zero_le _) (su.cyc.hfg2 k) _).mp (hw k).1
      exact hq_eq ▸ List.getElem_mem hq_lt
    have hdisj := su.allRad_disj (su.ext.sel (letterRailA hn i)).1 (mP + g1 + mP + k.1)
      (by wr_omega) (by wr_omega) (by wr_omega)
    rw [letterAllRad_X, letterAllRad_G2] at hdisj
    exact Set.disjoint_left.mp hdisj hradX hradG
  have hsub_dl := letterSublist_dropLast hne_arcW hsub_arcW hlast_not
  rw [su.cyc.hD_eq i]
  unfold gluePathsToCycle
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ((hsub_dl.trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- The arcs of a level cycle are outside `C_g`: their edges are (`harc_out`), and so are their
ends. -/
theorem arc_out (i : Fin (3 * n + 3)) {v : ℕ}
    (hv : v ∈ (su.cyc.arcG i).verts ∨ v ∈ (su.cyc.arcW i).verts) :
    v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  have hΓg_cyc : T.map.IsCycle su.ext.rc.Γ_g := su.ext.rc.hΓ_eq ▸
    T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR))
  have hΓg_sep : T.SeparatesCenter su.ext.rc.Γ_g := fun h =>
    hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp (su.ext.rc.hΓ_eq ▸ h))
  have hO := (T.inner_outer_partition hR su.hCyl arcChoice hΓg_cyc hΓg_sep).2.1
  rcases hv with h | h
  · exact letterPath_vert_sub hO (su.cyc.harcG i).1 (su.cyc.harcG i).2.1 (su.cyc.harc_out i).1 h
  · exact letterPath_vert_sub hO (su.cyc.harcW i).1 (su.cyc.harcW i).2.1 (su.cyc.harc_out i).2 h

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The opening nodes -/

include ch in
/-- The opening nodes are distinct: they are labels of the skeleton (`labels_nodup`). -/
theorem openPorts_nodup : su.openPorts.Nodup := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hL := ch.labels_nodup
  rw [List.nodup_iff_count_le_one] at hL ⊢
  intro x
  have h := hL x
  simp only [LetterRingLabels.all, h4, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil,
    labels, letterFin4] at h
  simp only [openPorts, List.count_append, List.count_singleton]
  wr_omega

include ch in
/-- **The opening nodes miss the level cycles.** An opening node on `Ω_g` on a level cycle would
be on a run of the cycle (`D_Ω_seg`), hence inside a seam (`seg_inR`). But the opening nodes are
corners `a j` or nodes of `inI j`, and these are not inside a seam. The other opening nodes are
on the sides `L` and `R`, which are on the full paths `1` and `8n - 2` and inside `C_g`. The path
middles of the level cycle are on other full paths, and its arcs are outside `C_g`. -/
theorem openPorts_off (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) {v : ℕ}
    (hv : v ∈ su.openPorts) : v ∉ (su.cyc.D i).verts := by
  intro hvD
  obtain ⟨-, -, -, -, -, hRa, -, hIR, -, -, -⟩ := LetterRingLabels.blocks ch.labels_nodup
  have hv' := hv
  simp only [openPorts, List.mem_append, List.mem_singleton, or_assoc] at hv'
  by_cases hΩ : v ∈ su.ext.rc.Ω_g
  · obtain ⟨j₀, h₀⟩ := su.D_Ω_seg i hvD hΩ
    have hR := ch.seg_inR i hi j₀ h₀ hΩ
    have hport : ∃ j, v = ch.labels.a j ∨ v ∈ ch.labels.inI j := by
      rcases hv' with h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
        ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩]
    obtain ⟨j, rfl | h⟩ := hport
    · exact (hRa j j₀ _ hR).1 rfl
    · exact hIR j j₀ v h hR
  · have hΩc : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
    rw [su.Ωc_eq] at hΩc
    have hside : v ∈ su.Rs ∨ v ∈ su.Ls := by
      rcases hv' with rfl | h | rfl | h | rfl | h | rfl | h
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact (hΩ (hΩc _ (by simp [h]))).elim
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact Or.inr h
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact (hΩ (hΩc _ (by simp [List.mem_reverse.mp h]))).elim
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact Or.inl (List.mem_reverse.mp h)
    have hvI := (su.side_in hside).inner
    obtain ⟨hA1, hA2, -, -, -, hB1, hB2, -, -, -⟩ := su.level_rails i hi
    -- The side is on the full path `8n - 2` or `1`.
    have hfull : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
        v ∉ (P_paths (su.ext.sel k)).verts := by
      intro k hk1 hk2 hk
      rcases hside with h | h
      · exact su.P_disj (k' := ⟨8 * n - 2, by wr_omega⟩) (fun e => by
          have := congrArg Fin.val e; simp only at this; wr_omega) hk (su.side_full.1 h)
      · exact su.P_disj (k' := ⟨1, by wr_omega⟩) (fun e => by
          have := congrArg Fin.val e; simp only at this; wr_omega) hk (su.side_full.2 h)
    rcases (su.cyc.hD_verts i v).mp hvD with h | h | h | h
    · exact hfull _ hA1 hA2 (su.mid_P i _ ((su.cyc.hmid_verts i _ v).mp h))
    · exact hΩ (su.inOut hvI (su.arc_out i (Or.inl h)))
    · exact hfull _ hB1 hB2 (su.mid_P i _ ((su.cyc.hmid_verts i _ v).mp h))
    · exact hΩ (su.inOut hvI (su.arc_out i (Or.inr h)))

/-- The opening face of the child sphere reads the opening nodes (`hfs0`). -/
theorem fo_labs (X : ch.PieceRing) :
    X.toChordRing.toRing.fin.A.faceLabs X.toChordRing.toRing.fo = su.openPorts.map some :=
  X.toChordRing.toRing.fo_faceLabs.trans X.hfs0

end Chords

end LetterCrossSetup

/-! ## The traced sphere -/

/-- **The traced sphere of a crosscap** (Lemma 10.7). The map is
the child sphere of the cycle of pieces, with its cells (`Nest/Lemma107LetterCrossCells.lean`). The
level cycles are those of the restricted graph, and their edges are in the cells (`Chords.D_cov`).
Their traces come from `level_trace`, and their sides from `cross_sides`. The opening nodes are read
around the opening face (`hfs0`), are distinct (`openPorts_nodup`) and miss the first level cycle
(`openPorts_off`). The contacts of the second gap with the top level cycle are in gap order along it
(`gap_sublist`), so they are in this order on its trace too. -/
theorem letterCrossSphere : LetterCrossSphereStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g1 g2 P_paths radX₀ radY₀ radG1 radG2
    su ch X
  choose Γ hΓ hlen _ using fun l : Fin (3 * n + 2) => X.level_trace ⟨l.1, by wr_omega⟩ l.2
  obtain ⟨hsep, hnest⟩ := ch.cross_sides X Γ hΓ
  refine ⟨{
    M := X.toChordRing.toRing.fin.A
    valid := X.toChordRing.toRing.fin.valid
    sphere := X.toChordRing.toRing.fin.euler
    fOpen := X.toChordRing.toRing.fo
    fOut := X.toChordRing.toRing.ft
    nodes_lt := X.nodes_lt
    cells := X.toChordRing.cells
    refs := X.toChordRing.cellRefs
    cell_ord := X.cell_ord
    cell_nd := X.cell_nd
    cell_faces := X.cell_faces
    cell_open := X.toChordRing.cells_open
    cell_chords := X.cell_chords
    cell_edges := X.cell_edges
    cell_edisj := X.cell_edisj
    cell_np := X.cell_np
    cell_sh := X.cell_sh
    ports := su.openPorts
    ports_nodup := ch.openPorts_nodup
    ports_app := NodeMap.appearsAround_of_faceLabs (ch.fo_labs X)
    D := fun i => su.cyc.D ⟨i.1, by wr_omega⟩
    Γ := Γ
    D_cyc := fun i => su.cyc.hD_cyc _
    D_disj := fun i j h => su.cyc.hD_disj _ _ (Fin.ne_of_val_ne fun e => h (Fin.ext e))
    D_cov := fun i => ch.D_cov X _ i.2
    ports_off := fun v hv => ch.openPorts_off ⟨0, by wr_omega⟩ (by simp only; wr_omega) hv
    Γ_cyc := fun i => (hΓ i).1
    Γ_len := hlen
    Γ_lab := fun i => (hΓ i).2.2.1
    Γ_nodes := fun i => (hΓ i).2.2.2.1
    Γ_match := fun i => (hΓ i).2.2.2.2.1
    Γ_sep := hsep
    Γ_nested := hnest }, rfl, HEq.rfl, HEq.rfl, rfl, ?_, fun _ => rfl, rfl, ?_⟩
  · -- Reduce the projection first, so that the map of the sphere is not unfolded.
    dsimp only
    try exact HEq.rfl
  intro w hw
  have hsub := su.gap_sublist ⟨3 * n + 1, by wr_omega⟩ w fun k => ⟨(hw k).1, (hw k).2.1⟩
  refine (hΓ (BandSphere.top n)).2.2.2.2.2.1 _ hsub fun v hv => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  exact (hw k).2.2

end

end MinorDecomp
