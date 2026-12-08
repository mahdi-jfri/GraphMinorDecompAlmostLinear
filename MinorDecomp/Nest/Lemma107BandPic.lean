module

public import MinorDecomp.Nest.Lemma107BandSides
import MinorDecomp.Wram.FastArithHook

/-!
# The band picture from the traced spheres

This file builds the `BandPicture` of Lemma 10.7 from a `BandSphereData`
(`BandSphereData.toPicture`). The closed inside of level `i` of opening `o` is read from the
sphere of `o` (`BandSphere.insideV`, `BandSphere.insideE`), and its vortex is `BandSphere.coreV`,
`BandSphere.coreE`. Most fields are copied. The fields about the insides follow from the sides of
the traces (`Lemma107BandSides`). Two need an argument.

* `separate_of`: only the cycle `D_{i+1}` joins its strict inside to the rest. An edge at a vertex
  of the strict inside is outstanding, or a host edge, or an edge of a cell of a vortex. A host
  cell holds no vertex of the strict inside, since the host holds only the nodes of the top
  traces from the vortices. The vortices of different openings are disjoint. A cell of the
  vortex of `o` at a vertex of the strict inside has its face `faceA` inside the trace
  (`BandSphere.face_side`).
* `levels_of`: a gap radial path meets the cycle `D_{i+1}` in the segment where it meets the cycle
  `C (g + i + 1)` (it is orthogonal to the cycle). Before that segment it misses the closed
  insides, since it starts at a society vertex and can enter a strict inside only through the
  cycle (`separate_of`). After the segment it stays inside, since it ends at an opening node and
  cannot leave a strict inside but through the cycle. Before its first opening node it misses the
  outstanding graph, since a vertex of the outstanding graph that is not an opening node has
  only outstanding edges.
-/

namespace MinorDecomp

public section

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

theorem insideV_lt {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ B.insideV i) : v < G.n := by
  rcases hv with ⟨z, _, hl⟩ | ⟨k, _, hvk⟩ | hD
  · exact B.nodes_lt v ⟨z, hl⟩
  · exact (B.cell_nd _ (List.getElem_mem k.2)).2.2 v hvk
  · exact B.D_lt hD

theorem insideE_ends {i : Fin (3 * n + 2)} {e : ℕ} (he : e ∈ B.insideE i) :
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ B.insideV i ∧ (G.edge ⟨e, h⟩).2 ∈ B.insideV i := by
  rcases he with ⟨k, hk, hek⟩ | hD
  · obtain ⟨h, h1, h2⟩ := B.cell_edges _ (List.getElem_mem k.2) e hek
    exact ⟨h, Or.inr (Or.inl ⟨k, hk, h1⟩), Or.inr (Or.inl ⟨k, hk, h2⟩)⟩
  · obtain ⟨h, h1, h2⟩ := (B.D_cyc i).edge_ends hD
    exact ⟨h, Or.inr (Or.inr h1), Or.inr (Or.inr h2)⟩

end BandSphere

theorem getD_zero_eq_first (Q : Path) : Q.verts.getD 0 0 = Q.first := by
  unfold Path.first
  cases Q.verts <;> rfl

/-- The edge of a path between two consecutive vertices. -/
theorem Path.IsPathIn.step {G : Graph} {V E : Set ℕ} {Q : Path} (hQ : Q.IsPathIn G V E) {j : ℕ}
    (hj : j + 1 < Q.verts.length) :
    ∃ e, ∃ h : e < G.m, Joins (G.edge ⟨e, h⟩) (Q.verts.getD j 0) (Q.verts.getD (j + 1) 0) := by
  have hlen := hQ.2.2.1
  obtain ⟨h, _, hJ⟩ := hQ.2.2.2.2 ⟨j, by wr_omega⟩
  exact ⟨_, h, hJ⟩

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-! ## The closed insides in `S` -/

theorem D_not_Z {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ ((d.sph o).D i).verts) : v ∉ d.Z := by
  obtain ⟨k, hvk, _⟩ := (d.sph o).cell_of_D hv
  exact (d.sph_Z o).2 _ (List.getElem_mem k.2) v hvk

theorem inside_not_Z {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ (d.sph o).insideV i) : v ∉ d.Z := by
  rcases hv with ⟨z, _, hl⟩ | ⟨k, _, hvk⟩ | hD
  · exact (d.sph_Z o).1 v ⟨z, hl⟩
  · exact (d.sph_Z o).2 _ (List.getElem_mem k.2) v hvk
  · exact d.D_not_Z hD

theorem insideE_not_Eout {o : Fin κ.openings} {i : Fin (3 * n + 2)} {e : ℕ}
    (he : e ∈ (d.sph o).insideE i) : e ∉ d.Eout := by
  rcases he with ⟨k, _, hek⟩ | hD
  · exact d.cells_Eout o _ (List.getElem_mem k.2) e hek
  · obtain ⟨k, hek⟩ := (d.sph o).D_cov i e hD
    exact d.cells_Eout o _ (List.getElem_mem k.2) e hek

/-- An outstanding vertex in a closed inside of `o` is an opening node of `o`. -/
theorem Vout_inside {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ} (hvV : v ∈ d.Vout)
    (hv : v ∈ (d.sph o).insideV i) : v ∈ (d.sph o).ports := by
  rcases hv with ⟨z, _, hl⟩ | ⟨k, _, hvk⟩ | hD
  · exact d.Vout_meet o v hvV (Or.inl ⟨z, hl⟩)
  · exact d.Vout_meet o v hvV (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
  · obtain ⟨k, hvk, _⟩ := (d.sph o).cell_of_D hD
    exact d.Vout_meet o v hvV (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)

/-- The closed insides of different openings at one level are disjoint. -/
theorem inside_disj {o o' : Fin κ.openings} (hoo : o ≠ o') (i j : Fin (3 * n + 2)) {v : ℕ}
    (h₁ : v ∈ (d.sph o).insideV i) (h₂ : v ∈ (d.sph o').insideV j) : False :=
  Set.disjoint_left.mp (d.top_disj o o' hoo) ((d.sph o).insideV_mono (BandSphere.le_top i) h₁)
    ((d.sph o').insideV_mono (BandSphere.le_top j) h₂)

/-! ## Separation -/

/-- **Only the cycle `D_{i+1}` joins its strict inside to the rest of `S - Z`.** -/
theorem separate_of (i : Fin (3 * n + 2)) (e : ℕ) (h : e < S.graph.m)
    (hz1 : (S.graph.edge ⟨e, h⟩).1 ∉ d.Z) (hz2 : (S.graph.edge ⟨e, h⟩).2 ∉ d.Z)
    (a b : ℕ) (hab : a = (S.graph.edge ⟨e, h⟩).1 ∧ b = (S.graph.edge ⟨e, h⟩).2 ∨
      a = (S.graph.edge ⟨e, h⟩).2 ∧ b = (S.graph.edge ⟨e, h⟩).1)
    (o : Fin κ.openings) (ha : a ∈ (d.sph o).insideV i) (haD : a ∉ ((d.sph o).D i).verts) :
    (b ∈ (d.sph o).insideV i ∨ b ∈ d.Vout) ∧ (e ∈ (d.sph o).insideE i ∨ e ∈ d.Eout) := by
  classical
  by_cases hE : e ∈ d.Eout
  · obtain ⟨_, h1, h2⟩ := d.Eout_sub e hE
    refine ⟨Or.inr ?_, Or.inr hE⟩
    rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h2
    · exact h1
  obtain ⟨hcoreA, htopA⟩ := (d.sph o).coreV_of_inside ha haD
  by_cases hhost : ∀ o', e ∉ (d.sph o').coreE
  · exfalso
    obtain ⟨_, _, _, hcellV, _, _, hcellE, hcovE, _, _, _⟩ := d.host_rend
    obtain ⟨ic, hic, _⟩ := hcovE e ⟨h, hz1, hz2, hE, hhost⟩
    obtain ⟨_, _, he1, he2⟩ := hcellE _ (List.getElem_mem ic.2) e hic
    have haC : a ∈ d.host.cells[ic].verts := by
      rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact he1
      · exact he2
    exact htopA (((hcellV _ (List.getElem_mem ic.2)).2.2.1 a haC).2.2.2 o hcoreA)
  push Not at hhost
  obtain ⟨o', k, hk, hek⟩ := hhost
  obtain ⟨_, he1, he2⟩ := (d.sph o').cell_edges _ (List.getElem_mem k.2) e hek
  have haK : a ∈ (d.sph o').cells[k].verts := by
    rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact he1
    · exact he2
  have hbK : b ∈ (d.sph o').cells[k].verts := by
    rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact he2
    · exact he1
  by_cases hoo : o' = o
  · subst hoo
    have hface := (d.sph o').face_side ha haD haK
    exact ⟨Or.inl (Or.inr (Or.inl ⟨k, hface, hbK⟩)), Or.inl (Or.inl ⟨k, hface, hek⟩)⟩
  · exact (d.inside_disj (Ne.symm hoo) (BandSphere.top n) (BandSphere.top n)
      ((d.sph o).coreV_sub_insideV hcoreA)
      ((d.sph o').coreV_sub_insideV (Or.inr ⟨k, hk, haK⟩))).elim

/-- One step out of a strict inside along an edge stays in the closed inside or reaches the
outstanding graph. -/
theorem sep_step {e : ℕ} {h : e < S.graph.m} {u w : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) u w)
    (hu : u ∉ d.Z) (hw : w ∉ d.Z) {o : Fin κ.openings} {i : Fin (3 * n + 2)}
    (hwi : w ∈ (d.sph o).insideV i) (hwD : w ∉ ((d.sph o).D i).verts) :
    u ∈ (d.sph o).insideV i ∨ u ∈ d.Vout := by
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (d.separate_of i e h (h1 ▸ hu) (h2 ▸ hw) w u (Or.inr ⟨h2.symm, h1.symm⟩) o hwi hwD).1
  · exact (d.separate_of i e h (h1 ▸ hw) (h2 ▸ hu) w u (Or.inl ⟨h1.symm, h2.symm⟩) o hwi hwD).1

/-- An outstanding vertex that is not an opening node has only outstanding neighbours. -/
theorem Vout_step {e : ℕ} {h : e < S.graph.m} {u w : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) u w)
    (hu : u ∉ d.Z) (hw : w ∉ d.Z) (hwV : w ∈ d.Vout) (hwo : ∀ o, w ∉ (d.sph o).ports) :
    u ∈ d.Vout := by
  by_cases hE : e ∈ d.Eout
  · obtain ⟨_, h1, h2⟩ := d.Eout_sub e hE
    rcases hJ with ⟨h1', _⟩ | ⟨_, h2'⟩
    · exact h1' ▸ h1
    · exact h2' ▸ h2
  · rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨o, ho⟩ := (d.contact e h (h1 ▸ hu) (h2 ▸ hw) hE).2 (h2 ▸ hwV)
      exact absurd (h2 ▸ ho) (hwo o)
    · obtain ⟨o, ho⟩ := (d.contact e h (h1 ▸ hw) (h2 ▸ hu) hE).1 (h1 ▸ hwV)
      exact absurd (h1 ▸ ho) (hwo o)

/-! ## The levels of the gap radial paths -/

section Rays

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
include hP

/-- Before its first opening node, a gap radial path misses the outstanding graph. -/
theorem ray_not_Vout (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j < d.cut o k, (P (gap o k)).verts.getD j 0 ∉ d.Vout := by
  have hQ := (hP.1 (gap o k)).1.1
  have hcut := (d.join_lt_cut o k).2
  intro j
  induction j with
  | zero =>
    intro _
    rw [getD_zero_eq_first]
    exact (d.sites_out _ (hP.1 (gap o k)).1.2.1).1
  | succ j ih =>
    intro hj hV
    obtain ⟨e, h, hJ⟩ := hQ.step (j := j) (by wr_omega)
    exact ih (by wr_omega) (d.Vout_step hJ ((d.ray_off o k j (by wr_omega)).1)
      ((d.ray_off o k (j + 1) (by wr_omega)).1) hV
      (fun o' => (d.cut_opening o k).2.2 (j + 1) hj o'))

/-- **The levels of a gap radial path** (`BandPicture.levels`). -/
theorem levels_of (o : Fin κ.openings) (k : Fin (nG o)) (i : Fin (3 * n + 2)) :
    ∃ a ≤ d.cut o k,
      (P (gap o k)).verts.getD a 0 ∈ ((d.sph o).D i).verts ∧
      (∀ j < a, (P (gap o k)).verts.getD j 0 ∉ d.Vout ∧
        ∀ o', (P (gap o k)).verts.getD j 0 ∉ (d.sph o').insideV i) ∧
      ∀ j, a ≤ j → j ≤ d.cut o k → (P (gap o k)).verts.getD j 0 ∈ (d.sph o).insideV i := by
  have hQ := (hP.1 (gap o k)).1.1
  have hcut := (d.join_lt_cut o k).2
  have hgi : d.g + i.1 + 1 < s := by have := i.2; have := d.g_lt; wr_omega
  obtain ⟨a₀, a₁, ha01, ha1, hiff, _⟩ := (hP.1 (gap o k)).2 ⟨d.g + i.1 + 1, hgi⟩
  have hring : ∀ j (hj : j < (P (gap o k)).verts.length),
      (P (gap o k)).verts.getD j 0 ∈ (C ⟨d.g + i.1 + 1, hgi⟩).verts ↔ a₀ ≤ j ∧ j ≤ a₁ := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact hiff ⟨j, hj⟩
  have ha1_cut : a₁ < d.cut o k :=
    (d.contacts o k i).2 a₁ ha1 ((hring a₁ ha1).mpr ⟨ha01, le_rfl⟩)
  have hD : ∀ j ≤ d.cut o k,
      ((P (gap o k)).verts.getD j 0 ∈ ((d.sph o).D i).verts ↔ a₀ ≤ j ∧ j ≤ a₁) := by
    intro j hj
    rw [(d.contacts o k i).1 j hj]
    exact hring j (by wr_omega)
  have hnV := d.ray_not_Vout hP o k
  have hZ : ∀ j ≤ d.cut o k, (P (gap o k)).verts.getD j 0 ∉ d.Z :=
    fun j hj => (d.ray_off o k j hj).1
  refine ⟨a₀, by wr_omega, (hD a₀ (by wr_omega)).mpr ⟨le_rfl, ha01⟩, ?_, ?_⟩
  · -- before the segment
    have hown : ∀ j < a₀, (P (gap o k)).verts.getD j 0 ∉ (d.sph o).insideV i := by
      intro j
      induction j with
      | zero =>
        intro _ hin
        rw [getD_zero_eq_first] at hin
        exact (d.sites_out _ (hP.1 (gap o k)).1.2.1).2 o
          ((d.sph o).insideV_mono (BandSphere.le_top i) hin)
      | succ j ih =>
        intro hj hin
        have hnotD : (P (gap o k)).verts.getD (j + 1) 0 ∉ ((d.sph o).D i).verts := fun h =>
          absurd ((hD (j + 1) (by wr_omega)).mp h).1 (by wr_omega)
        obtain ⟨e, h, hJ⟩ := hQ.step (j := j) (by wr_omega)
        rcases d.sep_step hJ (hZ j (by wr_omega)) (hZ (j + 1) (by wr_omega)) hin hnotD with h' | h'
        · exact ih (by wr_omega) h'
        · exact hnV j (by wr_omega) h'
    intro j hj
    refine ⟨hnV j (by wr_omega), fun o' => ?_⟩
    by_cases hoo : o' = o
    · exact hoo ▸ hown j hj
    · exact fun hin => (d.ray_off o k j (by wr_omega)).2 o' hoo
        ((d.sph o').insideV_mono (BandSphere.le_top i) hin)
  · -- from the segment to the opening node
    have hafter : ∀ t, t + a₁ + 1 ≤ d.cut o k →
        (P (gap o k)).verts.getD (d.cut o k - t) 0 ∈ (d.sph o).insideV i := by
      intro t
      induction t with
      | zero =>
        intro _
        exact (d.sph o).insideV_mono (Fin.zero_le _) ((d.sph o).ports_insideV (d.cut_opening o k).1)
      | succ t ih =>
        intro ht
        have hprev := ih (by wr_omega)
        have hnotD : (P (gap o k)).verts.getD (d.cut o k - t) 0 ∉ ((d.sph o).D i).verts :=
          fun h => absurd ((hD _ (by wr_omega)).mp h).2 (by wr_omega)
        obtain ⟨e, h, hJ⟩ := hQ.step (j := d.cut o k - (t + 1)) (by wr_omega)
        have heq : d.cut o k - (t + 1) + 1 = d.cut o k - t := by wr_omega
        rw [heq] at hJ
        rcases d.sep_step hJ (hZ _ (by wr_omega)) (hZ _ (by wr_omega)) hprev hnotD with h' | h'
        · exact h'
        · exact absurd h' (hnV _ (by wr_omega))
    intro j hj1 hj2
    by_cases hja : j ≤ a₁
    · exact (d.sph o).mem_insideV_of_D ((hD j hj2).mpr ⟨hj1, hja⟩)
    · have := hafter (d.cut o k - j) (by wr_omega)
      rwa [show d.cut o k - (d.cut o k - j) = j by wr_omega] at this

end Rays

/-! ## The picture -/

/-- **The band picture** of Lemma 10.7 from the traced spheres. -/
@[expose] def toPicture {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) :
    BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap where
  Z := d.Z
  Z_card := d.Z_card
  Z_nonsociety := d.Z_nonsociety
  g := d.g
  g_lt := d.g_lt
  crop_lt := d.crop_lt
  g_le := d.g_le
  Vout := d.Vout
  Eout := d.Eout
  opening o := (d.sph o).ports
  Vout_sub := d.Vout_sub
  Eout_sub := d.Eout_sub
  opening_sub := d.ports_Vout
  contact := d.contact
  Dcyc o i := (d.sph o).D i
  inside o i := ⟨(d.sph o).insideV i, (d.sph o).insideE i⟩
  Dcyc_cycle o i := ⟨(d.sph o).D_cyc i, fun _ hv => d.D_not_Z hv⟩
  Dcyc_parts := d.Dcyc_parts
  inside_sub o i := ⟨⟨fun _ hv => (d.sph o).insideV_lt hv, fun _ he => (d.sph o).insideE_ends he⟩,
    fun _ hv => d.inside_not_Z hv, fun _ he => d.insideE_not_Eout he⟩
  Dcyc_in_inside o i := ⟨fun _ hv => Or.inr (Or.inr hv), fun _ he => Or.inr he⟩
  nested o i hi :=
    ⟨fun _ hv => ⟨(d.sph o).insideV_mono (Fin.le_def.mpr (Nat.le_succ i.1)) hv,
      (d.sph o).insideV_off (Fin.lt_def.mpr (Nat.lt_succ_self i.1)) hv⟩,
      fun _ he => (d.sph o).insideE_mono (Fin.le_def.mpr (Nat.le_succ i.1)) he⟩
  disjoint o o' i hoo := Set.disjoint_left.mpr fun _ h₁ h₂ => d.inside_disj hoo i i h₁ h₂
  opening_inside o v hv := ⟨(d.sph o).ports_insideV hv, (d.sph o).ports_off v hv⟩
  Vout_inside o i v hvV hv := d.Vout_inside hvV hv
  separate i e h hz1 hz2 a b hab o ha haD := d.separate_of i e h hz1 hz2 a b hab o ha haD
  enclose := d.enclose
  enclose_out := d.enclose_out
  core o := ⟨(d.sph o).coreV, (d.sph o).coreE⟩
  core_sub o :=
    ⟨fun _ hv => (d.sph o).insideV_sub_coreV (Fin.lt_def.mpr (by simp [BandSphere.top])) hv,
      fun _ he => (d.sph o).insideE_sub_coreE (Fin.lt_def.mpr (by simp [BandSphere.top])) he,
      fun _ hv => (d.sph o).coreV_sub_insideV hv, fun _ he => (d.sph o).coreE_sub_insideE he⟩
  cut := d.cut
  join := d.join
  join_lt_cut := d.join_lt_cut
  cut_opening := d.cut_opening
  contacts := d.contacts
  levels := d.levels_of hP
  join_last o k := ⟨(d.join_last o k).1, (d.join_last o k).2.1,
    fun j h₁ h₂ h₃ => ((d.join_last o k).2.2.2 j h₁ h₂ h₃).1⟩
  gap_order := d.gap_order
  leg_outside := d.leg_outside
  sel := d.sel
  sel_mono := d.sel_mono
  rail_avoid := d.rail_avoid
  guard_meets := d.guard_meets

end BandSphereData

end

end MinorDecomp
