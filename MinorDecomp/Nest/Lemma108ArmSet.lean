module

public import MinorDecomp.Nest.Lemma108Arm
public import MinorDecomp.Nest.Lemma108LiftFan
import MinorDecomp.Wram.FastArithHook

/-!
# The blue arm of a fan in Lemma 10.8

The arm of side `v`: the first blue leg of the opposite gap up to its first
vertex on the cycle `D_{x+1}` of that gap, the cycle itself, and the guard from its first vertex on
that cycle to `z` ("switch its leg to a blue leg by an arc of the opposite `D_{x+1}`"). The proof
keeps the whole cycle in the connected set, which is allowed since the set need not be a path.

* `armF`, `armE`: the vertices and edges of the arm. Every vertex of the arm is joined to `z` in
  the arm (`walkIn_z`).
* The arm meets the society only at its blue end (`arm_site`), misses the middle paths
  (`arm_off_rail`), and agrees with its blue radial path outside the last cycle (`arm_outer`,
  `blue_outer`, `armE_outer`, `blueE_outer`).
-/

namespace MinorDecomp

@[expose] public section

/-- A vertex of a path strictly between its ends is an inner vertex. -/
theorem Path.getD_mem_inner {P : Path} (hnd : P.verts.Nodup) {j : ℕ} (h0 : 0 < j)
    (h1 : j + 1 < P.verts.length) : P.verts.getD j 0 ∈ P.inner := by
  have hne : P.verts ≠ [] := fun h => by rw [h] at h1; simp at h1
  rw [Path.mem_inner_iff hnd hne]
  have hj : j < P.verts.length := by wr_omega
  rw [List.getD_eq_getElem _ _ hj]
  refine ⟨List.getElem_mem _, fun h => ?_, fun h => ?_⟩
  · have e : P.first = P.verts[0]'(by wr_omega) := by
      unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]
      rfl
    rw [e] at h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    wr_omega
  · have e : P.last = P.verts[P.verts.length - 1]'(by wr_omega) := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by wr_omega)]
      rfl
    rw [e] at h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    wr_omega

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-! ## Radial paths and the outer graph of the last cycle -/

/-- The outer graph `O_{t-1}` (index `t - 2`). -/
noncomputable abbrev outerLast (I : SplitInput p B x M) : Subgraph :=
  I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN
    ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩

/-- A vertex of a radial path other than its first and before its last vertex is not a society
vertex. -/
theorem ray_not_site (k : Fin I.t) {q : ℕ} (h0 : 0 < q)
    (h1 : q + 1 < (I.rotRay dr.pc.shift k).verts.length) :
    (I.rotRay dr.pc.shift k).verts.getD q 0 ∉ I.S.sites :=
  ((I.rotRay_isRays dr.pc.shift).1 k).1.2.2.2 _
    (Path.getD_mem_inner ((I.rotRay_isRays dr.pc.shift).1 k).1.1.2.1 h0 h1)

/-- The getD form of `lt_entry_of_outer`. -/
theorem lt_entry_of_outer' (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    (i : Fin (3 * x + 2)) {j : Fin I.t} (hj : dr.pic.g + i.1 + 1 < j.1) {q : ℕ}
    (hq : q < (dr.gray o k).verts.length)
    (hO : (dr.gray o k).verts.getD q 0 ∈
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).verts) :
    q < dr.pic.entry o k i := by
  rw [List.getD_eq_getElem _ _ hq] at hO
  exact lt_entry_of_outer o k i hj hq hO

/-- An edge of a path with an end off an outer graph is off it. -/
theorem path_edge_off {V E : Set ℕ} {P : Path} (hP : P.IsPathIn I.S.graph V E) {j : ℕ}
    (hj : j < P.edges.length) {W : Fin I.t}
    (hoff : P.verts.getD j 0 ∉ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN W).verts ∨
      P.verts.getD (j + 1) 0 ∉ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN W).verts) :
    P.edges[j] ∉ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN W).edges := by
  intro he
  obtain ⟨h, h1, h2⟩ := outer_edge_ends he
  obtain ⟨h', -, hJ⟩ := hP.2.2.2.2 ⟨j, hj⟩
  simp only [Fin.getElem_fin] at hJ
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hoff with hoff | hoff
  · exact hoff (e1 ▸ h1)
  · exact hoff (e2 ▸ h2)
  · exact hoff (e2 ▸ h2)
  · exact hoff (e1 ▸ h1)

/-- The ends of an edge of a path in an outer graph are in it. -/
theorem path_edge_outer {V E : Set ℕ} {P : Path} (hP : P.IsPathIn I.S.graph V E) {j : ℕ}
    (hj : j < P.edges.length) {W : Fin I.t}
    (he : P.edges[j] ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN W).edges) :
    P.verts.getD (j + 1) 0 ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN W).verts := by
  by_contra hoff
  exact path_edge_off hP hj (Or.inr hoff) he

/-- A gap radial path meets the outer graph of a cycle beyond `C_{g+i+1}` only before its entry at
level `i`, also in edges. -/
theorem edge_lt_entry_of_outer (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    (i : Fin (3 * x + 2)) {j : Fin I.t} (hj : dr.pic.g + i.1 + 1 < j.1) {q : ℕ}
    (hq : q < (dr.gray o k).edges.length)
    (hO : (dr.gray o k).edges[q] ∈
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).edges) :
    q + 1 < dr.pic.entry o k i := by
  have hp := gray_path (dr := dr) o k
  have hl := hp.2.2.1
  exact lt_entry_of_outer' o k i hj (by wr_omega) (path_edge_outer hp hq hO)

/-! ## The arm -/

namespace ArmData

variable {sp : dr.Sep} {v : Fin BandKind.planar.openings} (ad : ArmData sp v)

/-- The first blue leg of the opposite gap. -/
noncomputable def kb0 : Fin (dr.pc.nG ad.V.oa) := dr.blueK ad.V.oa ⟨0, I.x_pos⟩

/-- The entry of that blue leg at level `x`, on `D_{x+1}`. -/
noncomputable def eb : ℕ := dr.pic.entry ad.V.oa ad.kb0 I.lx1

/-- The entry of the first radial path of the guard at level `x`. -/
noncomputable def s0 : ℕ := dr.pic.entry ad.V.oa ad.V.ka I.lx1

/-- The blue leg up to `D_{x+1}`. -/
noncomputable def P1 : Path := (dr.gray ad.V.oa ad.kb0).subpath 0 ad.eb

/-- The guard from `D_{x+1}` to `z`. -/
noncomputable def P3 : Path := ad.V.gp.subpath ad.s0 ad.zpos

/-- The cycle `D_{x+1}` of the opposite gap. -/
noncomputable def Dc : Cycle := dr.pic.Dcyc ad.V.oa I.lx1

/-- The vertices of the arm. -/
noncomputable def armF : Finset ℕ := (ad.P1.verts ++ ad.Dc.verts ++ ad.P3.verts).toFinset

/-- The edges of the arm. -/
def armE : Set ℕ := {e | e ∈ ad.P1.edges ∨ e ∈ ad.Dc.edges ∨ e ∈ ad.P3.edges}

theorem eb_lt_cut : ad.eb < dr.pic.cut ad.V.oa ad.kb0 :=
  lt_of_lt_of_le (dr.pic.entry_lt (lvx_lt_lx1 (I := I))) (dr.pic.entry_spec _ _ I.lvx).1

theorem eb_lt_len : ad.eb < (dr.gray ad.V.oa ad.kb0).verts.length :=
  lt_trans ad.eb_lt_cut (dr.cut_lt _ _)

theorem s0_le_cut : ad.s0 ≤ dr.pic.cut ad.V.oa ad.V.ka := (dr.pic.entry_spec _ _ I.lx1).1

theorem zpos_lt : ad.zpos < ad.V.gp.verts.length := ad.zpos_spec.1

theorem s0_lt_zpos : ad.s0 < ad.zpos := ad.s_lt_zpos

theorem mem_P1 {w : ℕ} :
    w ∈ ad.P1.verts ↔ ∃ q ≤ ad.eb, (dr.gray ad.V.oa ad.kb0).verts.getD q 0 = w := by
  unfold P1
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) ad.eb_lt_len]
  constructor
  · rintro ⟨q, -, hq, hql, rfl⟩
    exact ⟨q, hq, List.getD_eq_getElem _ _ hql⟩
  · rintro ⟨q, hq, rfl⟩
    have := ad.eb_lt_len
    exact ⟨q, Nat.zero_le _, hq, by wr_omega, (List.getD_eq_getElem _ _ _).symm⟩

theorem mem_P3 {w : ℕ} :
    w ∈ ad.P3.verts ↔ ∃ j, ad.s0 ≤ j ∧ j ≤ ad.zpos ∧ ad.V.gp.verts.getD j 0 = w := by
  unfold P3
  rw [Path.mem_subpath_verts_iff (le_of_lt ad.s0_lt_zpos) ad.zpos_lt]
  constructor
  · rintro ⟨q, h1, h2, hql, rfl⟩
    exact ⟨q, h1, h2, List.getD_eq_getElem _ _ hql⟩
  · rintro ⟨q, h1, h2, rfl⟩
    have := ad.zpos_lt
    exact ⟨q, h1, h2, by wr_omega, (List.getD_eq_getElem _ _ _).symm⟩

theorem mem_armF {w : ℕ} : w ∈ ad.armF ↔ w ∈ ad.P1.verts ∨ w ∈ ad.Dc.verts ∨ w ∈ ad.P3.verts := by
  unfold armF
  simp only [List.mem_toFinset, List.mem_append, or_assoc]

theorem P1_path : ad.P1.IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  Path.subpath_isPathIn (gray_path _ _) (Nat.zero_le _) ad.eb_lt_len

theorem P3_path : ad.P3.IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  Path.subpath_isPathIn ad.V.path (le_of_lt ad.s0_lt_zpos) ad.zpos_lt

theorem Dc_cycle : ad.Dc.IsCycleIn I.S.graph := (dr.pic.Dcyc_cycle _ _).1

theorem P1_first : ad.P1.first = (I.cyl.blue (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩)).first := by
  unfold P1
  rw [Path.subpath_first (Nat.zero_le _) ad.eb_lt_len]
  unfold kb0
  have hp := gray_path (dr := dr) ad.V.oa (dr.blueK ad.V.oa ⟨0, I.x_pos⟩)
  have e : (dr.gray ad.V.oa (dr.blueK ad.V.oa ⟨0, I.x_pos⟩)) =
      I.cyl.blue (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩) := dr.blueK_ray _ _
  simp only [e]
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem]
  rfl

theorem P1_last_mem : ad.P1.last ∈ ad.Dc.verts := by
  unfold P1 Dc
  rw [Path.subpath_last (Nat.zero_le _) ad.eb_lt_len, ← List.getD_eq_getElem _ 0 ad.eb_lt_len]
  exact (dr.pic.entry_spec _ _ I.lx1).2.1

theorem P3_first_eq : ad.P3.first = (dr.gray ad.V.oa ad.V.ka).verts.getD ad.s0 0 := by
  unfold P3
  rw [Path.subpath_first (le_of_lt ad.s0_lt_zpos) ad.zpos_lt,
    ← List.getD_eq_getElem _ 0 (by have := ad.zpos_lt; have := ad.s0_lt_zpos; wr_omega)]
  have hcf := cut_lt_fc (dr := dr) ad.V.oa ad.V.ka
  exact (ad.V.pre_getD (by have := ad.s0_le_cut; wr_omega)).2

theorem P3_first_mem : ad.P3.first ∈ ad.Dc.verts := by
  rw [P3_first_eq]
  exact (dr.pic.entry_spec _ _ I.lx1).2.1

theorem P3_last : ad.P3.last = ad.z := by
  unfold P3 z
  rw [Path.subpath_last (le_of_lt ad.s0_lt_zpos) ad.zpos_lt,
    List.getD_eq_getElem _ 0 ad.zpos_lt]

theorem blue_mem_armF : (I.cyl.blue (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩)).first ∈ ad.armF := by
  rw [mem_armF, ← P1_first]
  exact Or.inl (Path.first_mem_verts ad.P1_path.1)

/-! ### The arm is connected -/

theorem walkIn_z {w : ℕ} (hw : w ∈ ad.armF) :
    WalkIn (I.S.graph.keepEdges ad.armE).adj {u | u ∈ ad.armF} w ad.z := by
  have hsub1 : {u | u ∈ ad.P1.verts} ⊆ {u | u ∈ ad.armF} := fun u hu =>
    (mem_armF ad).mpr (Or.inl hu)
  have hsubD : {u | u ∈ ad.Dc.verts} ⊆ {u | u ∈ ad.armF} := fun u hu =>
    (mem_armF ad).mpr (Or.inr (Or.inl hu))
  have hsub3 : {u | u ∈ ad.P3.verts} ⊆ {u | u ∈ ad.armF} := fun u hu =>
    (mem_armF ad).mpr (Or.inr (Or.inr hu))
  have h3 : ∀ {u}, u ∈ ad.P3.verts →
      WalkIn (I.S.graph.keepEdges ad.armE).adj {u | u ∈ ad.armF} u ad.z := fun hu => by
    rw [← P3_last]
    exact (Path.walkIn_ends ad.P3_path (fun e he => Or.inr (Or.inr he)) hu).mono le_rfl hsub3
  have hD : ∀ {u}, u ∈ ad.Dc.verts →
      WalkIn (I.S.graph.keepEdges ad.armE).adj {u | u ∈ ad.armF} u ad.z := fun hu =>
    ((Cycle.walkIn_keepEdges ad.Dc_cycle (fun e he => Or.inr (Or.inl he)) hu
      ad.P3_first_mem).mono le_rfl hsubD).trans
      (h3 (Path.first_mem_verts ad.P3_path.1))
  rcases (mem_armF ad).mp hw with h | h | h
  · exact ((Path.walkIn_ends ad.P1_path (fun e he => Or.inl he) h).mono le_rfl hsub1).trans
      (hD ad.P1_last_mem)
  · exact hD h
  · exact h3 h

/-- The ends of an edge of the arm are in the arm. -/
theorem armE_ends {e : ℕ} (he : e ∈ ad.armE) :
    ∃ h : e < I.S.graph.m, (I.S.graph.edge ⟨e, h⟩).1 ∈ ad.armF ∧
      (I.S.graph.edge ⟨e, h⟩).2 ∈ ad.armF := by
  rcases he with he | he | he
  · obtain ⟨h, h1, h2⟩ := Path.edge_ends_in ad.P1_path he
    exact ⟨h, (mem_armF ad).mpr (Or.inl h1), (mem_armF ad).mpr (Or.inl h2)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨h, hJ⟩ := ad.Dc_cycle.2.2.2.2.2 ⟨i, hi⟩
    have hl := ad.Dc_cycle.2.1
    have hpos := ad.Dc_cycle.1
    simp only [Fin.getElem_fin] at h hJ
    have m1 : ad.Dc.verts.getD i 0 ∈ ad.Dc.verts := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have m2 : ad.Dc.verts.getD ((i + 1) % ad.Dc.verts.length) 0 ∈ ad.Dc.verts := by
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
    refine ⟨h, ?_, ?_⟩ <;> rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1]; exact (mem_armF ad).mpr (Or.inr (Or.inl m1))
    · rw [e1]; exact (mem_armF ad).mpr (Or.inr (Or.inl m2))
    · rw [e2]; exact (mem_armF ad).mpr (Or.inr (Or.inl m2))
    · rw [e2]; exact (mem_armF ad).mpr (Or.inr (Or.inl m1))
  · obtain ⟨h, h1, h2⟩ := Path.edge_ends_in ad.P3_path he
    exact ⟨h, (mem_armF ad).mpr (Or.inr (Or.inr h1)), (mem_armF ad).mpr (Or.inr (Or.inr h2))⟩

theorem armF_lt {w : ℕ} (hw : w ∈ ad.armF) : w < I.S.graph.n := by
  rcases (mem_armF ad).mp hw with h | h | h
  · exact ad.P1_path.2.2.2.1 w h
  · exact ad.Dc_cycle.2.2.2.2.1 w h
  · exact ad.P3_path.2.2.2.1 w h

/-! ### The pieces of the arm -/

theorem P1_cases {q : ℕ} (hq : q ≤ ad.eb) :
    (dr.gray ad.V.oa ad.kb0).verts.getD q 0 ∉ dr.pic.regionV x ∧
    ((dr.gray ad.V.oa ad.kb0).verts.getD q 0 ∈ dr.pic.regionV (2 * x) →
      dr.Annulus ad.V.oa ((dr.gray ad.V.oa ad.kb0).verts.getD q 0)) := by
  have hlt : q < dr.pic.entry ad.V.oa ad.kb0 I.lvx :=
    lt_of_le_of_lt hq (dr.pic.entry_lt (lvx_lt_lx1 (I := I)))
  obtain ⟨hV, hI⟩ := (dr.pic.entry_spec ad.V.oa ad.kb0 I.lvx).2.2.1 q hlt
  have hnx : (dr.gray ad.V.oa ad.kb0).verts.getD q 0 ∉ dr.pic.regionV x := by
    intro h
    rcases (dr.mem_regionV_x).mp h with h | ⟨o, h⟩
    · exact hV h
    · exact hI o h
  refine ⟨hnx, fun h2 => ⟨?_, hnx⟩⟩
  have hc : q ≤ dr.pic.cut ad.V.oa ad.kb0 := le_trans hq (le_of_lt ad.eb_lt_cut)
  have := dr.pic.ray_regionV (k := ad.kb0) (i := I.lv2) hc (by rw [lv2_succ]; exact h2)
  exact this.2

theorem Dc_annulus {w : ℕ} (hw : w ∈ ad.Dc.verts) : dr.Annulus ad.V.oa w :=
  annulus_of_Dcyc (lvx_lt_lx1 (I := I)) (lx1_le_lv2 (I := I)) hw

theorem Dc_inside {w : ℕ} (hw : w ∈ ad.Dc.verts) :
    w ∈ (dr.pic.inside ad.V.oa I.lx1).verts := dr.pic.Dcyc_sub_inside hw

theorem Dc_regionV {w : ℕ} (hw : w ∈ ad.Dc.verts) : w ∈ dr.pic.regionV (x + 1) :=
  (dr.pic.mem_regionV (m := x + 1) (by wr_omega) (by simp only [Nat.add_sub_cancel]; wr_omega)).mpr
    (Or.inr ⟨ad.V.oa, by have h := ad.Dc_inside hw; exact h⟩)

/-! ### The arm meets the society only at its blue end -/

theorem arm_site {w : ℕ} (hw : w ∈ ad.armF) (hs : w ∈ I.S.sites) :
    w = (I.cyl.blue (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩)).first := by
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q, hq, rfl⟩ := (mem_P1 ad).mp h
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [← P1_first]
      unfold P1
      rw [Path.subpath_first (Nat.zero_le _) ad.eb_lt_len,
        List.getD_eq_getElem _ _ (by have := ad.eb_lt_len; wr_omega)]
    · have h1 := ad.eb_lt_cut
      have h2 := dr.cut_lt ad.V.oa ad.kb0
      exact absurd hs (ray_not_site _ hq0 (by wr_omega))
  · exact absurd hs fun hs' => dr.pic.site_not_regionV I.cyl.hCyl (m := x + 1) (by wr_omega)
      (by have := I.x_pos; wr_omega) (ad.Dc_regionV h) hs'
  · obtain ⟨j, hj1, hj2, rfl⟩ := (mem_P3 ad).mp h
    rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
    · exact absurd hs fun hs' => dr.pic.site_not_regionV I.cyl.hCyl (m := x) I.x_pos
        (by wr_omega) ad.z_regionV hs'
    · have hs0 : 0 < ad.s0 := by
        rcases Nat.eq_zero_or_pos ad.s0 with h0 | h0
        · exfalso
          have hm := P3_first_mem ad
          rw [P3_first_eq, h0] at hm
          have hf : (dr.gray ad.V.oa ad.V.ka).verts.getD 0 0 ∈ I.S.sites := by
            have := ((I.rotRay_isRays dr.pc.shift).1 (dr.pc.gap ad.V.oa ad.V.ka)).1.2.1
            unfold gray
            unfold Path.first at this
            rw [List.headD_eq_head?, List.head?_eq_getElem?,
              List.getElem?_eq_getElem (dr.fc_lt _ |> lt_of_le_of_lt (Nat.zero_le _))] at this
            rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt (Nat.zero_le _) (dr.fc_lt _))]
            exact this
          exact dr.pic.site_not_regionV I.cyl.hCyl (m := x + 1) (by wr_omega)
            (by have := I.x_pos; wr_omega) (ad.Dc_regionV hm) hf
        · exact h0
      exact absurd hs (ad.V.proper _ (Path.getD_mem_inner ad.V.path.2.1 (by wr_omega)
        (by have := ad.zpos_lt; wr_omega)))

/-! ### The arm misses the middle paths -/

theorem arm_off_rail {w : ℕ} (hw : w ∈ ad.armF) (i : Fin x) :
    w ∉ (I.qPath (dr.railPos i)).verts := by
  intro hr
  rw [← dr.rail_eq] at hr
  obtain ⟨-, -, hrest⟩ := (dr.pic.rail_avoid fam0 i).1 w hr
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q, hq, rfl⟩ := (mem_P1 ad).mp h
    have hc := ad.eb_lt_cut
    have hlt := dr.cut_lt ad.V.oa ad.kb0
    have hlt' : dr.pic.cut ad.V.oa ad.kb0 < (dr.gray ad.V.oa ad.kb0).verts.length := hlt
    refine (hrest ad.V.oa).2 ad.kb0 ((Path.mem_subpath_verts_iff (Nat.zero_le _) hlt _).mpr
      ⟨q, Nat.zero_le _, by wr_omega, by wr_omega, ?_⟩)
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    rfl
  · exact (hrest ad.V.oa).1 (dr.pic.inside_le (show I.lx1.1 ≤ 3 * x + 1 by
      simp only [lx1]; wr_omega) (ad.Dc_inside h))
  · obtain ⟨j, -, hj, rfl⟩ := (mem_P3 ad).mp h
    have hg := ad.V.q_mem
    have hne : ad.V.q ≠ dr.railPos i := by
      intro e
      have h1 := dr.pc.guards_out _ hg
      rw [e] at h1
      unfold railPos at h1
      have := dr.pc.sel0_le (dr.pic.sel fam0 i)
      have := dr.pc.sel_le_last (dr.pic.sel fam0 i)
      unfold PlanarChoice.sel0 at *
      wr_omega
    rw [dr.rail_eq] at hr
    exact I.qPath_disj hne ((ad.V.verts_iff _).mp (ad.V.getD_mem (by have := ad.zpos_lt; wr_omega)))
      hr

/-! ### The arm agrees with its blue radial path outside the last cycle -/

theorem lastRing_gt : dr.pic.g + 3 * x + 3 < I.t := by
  have := dr.pic.g_lt; have := I.t_def; wr_omega

theorem blue_ray : dr.gray ad.V.oa ad.kb0 = I.cyl.blue (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩) :=
  dr.blueK_ray _ _

theorem arm_outer {w : ℕ} (hw : w ∈ ad.armF) (hO : w ∈ (outerLast I).verts) :
    w ∈ (dr.gray ad.V.oa ad.kb0).verts := by
  have hgt := lastRing_gt (dr := dr)
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q, hq, rfl⟩ := (mem_P1 ad).mp h
    rw [List.getD_eq_getElem _ _ (by have := ad.eb_lt_len; wr_omega)]
    exact List.getElem_mem _
  · have := I.x_pos
    exact absurd hO ((dr.pic.region_off I.cyl.hCyl (m := x + 1) (by wr_omega)
      (by wr_omega) _ (by show dr.pic.g + (x + 1) + 1 < I.t - 2; wr_omega)).1 w
      (ad.Dc_regionV h))
  · obtain ⟨j, hj1, hj2, rfl⟩ := (mem_P3 ad).mp h
    exact absurd hO (ad.off_outer hj1 hj2)

theorem blue_outer {w : ℕ} (hw : w ∈ (dr.gray ad.V.oa ad.kb0).verts)
    (hO : w ∈ (outerLast I).verts) : w ∈ ad.armF := by
  have hgt := lastRing_gt (dr := dr)
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
  rw [← List.getD_eq_getElem _ 0 hq] at hO ⊢
  have := lt_entry_of_outer' ad.V.oa ad.kb0 I.lx1
    (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
    (by show dr.pic.g + x + 1 < I.t - 2; wr_omega) hq hO
  exact (mem_armF ad).mpr (Or.inl ((mem_P1 ad).mpr ⟨q, by unfold eb; wr_omega, rfl⟩))

theorem armE_outer {e : ℕ} (he : e ∈ ad.armE) (hO : e ∈ (outerLast I).edges) :
    e ∈ (dr.gray ad.V.oa ad.kb0).edges := by
  have hgt := lastRing_gt (dr := dr)
  rcases he with he | he | he
  · unfold P1 at he
    have hl := (gray_path (dr := dr) ad.V.oa ad.kb0).2.2.1
    rw [Path.mem_subpath_edges_iff (Nat.zero_le _) (by have := ad.eb_lt_len; wr_omega)] at he
    obtain ⟨q, -, -, hq, rfl⟩ := he
    exact List.getElem_mem _
  · have := I.x_pos
    have hin : e ∈ (dr.pic.inside ad.V.oa ⟨x + 1 - 1, by wr_omega⟩).edges := by
      have h := (dr.pic.Dcyc_in_inside ad.V.oa I.lx1).2 e he
      exact h
    exact absurd hO ((dr.pic.region_off I.cyl.hCyl (m := x + 1) (by wr_omega)
      (by wr_omega) _ (by show dr.pic.g + (x + 1) + 1 < I.t - 2; wr_omega)).2 e
      ((dr.pic.mem_regionE (m := x + 1) (by wr_omega) (by wr_omega)).mpr (Or.inr ⟨ad.V.oa, hin⟩)))
  · have hl := ad.V.path.2.2.1
    have hz := ad.zpos_lt
    rw [show ad.P3 = ad.V.gp.subpath ad.s0 ad.zpos from rfl,
      Path.mem_subpath_edges_iff (le_of_lt ad.s0_lt_zpos) (by wr_omega)] at he
    obtain ⟨q, hq1, hq2, hq, rfl⟩ := he
    exact absurd hO (path_edge_off ad.V.path hq (Or.inl (ad.off_outer hq1 (le_of_lt hq2))))

theorem blueE_outer {e : ℕ} (he : e ∈ (dr.gray ad.V.oa ad.kb0).edges)
    (hO : e ∈ (outerLast I).edges) : e ∈ ad.armE := by
  have hgt := lastRing_gt (dr := dr)
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp he
  have := edge_lt_entry_of_outer ad.V.oa ad.kb0 I.lx1
    (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
    (by show dr.pic.g + x + 1 < I.t - 2; wr_omega) hq hO
  left
  unfold P1
  have hl := (gray_path (dr := dr) ad.V.oa ad.kb0).2.2.1
  rw [Path.mem_subpath_edges_iff (Nat.zero_le _) (by have := ad.eb_lt_len; wr_omega)]
  exact ⟨q, Nat.zero_le _, by unfold eb; wr_omega, hq, rfl⟩

end ArmData

end Drawn

end SplitInput

end

end MinorDecomp
