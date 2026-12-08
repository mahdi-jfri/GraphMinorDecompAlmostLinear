module

public import MinorDecomp.Nest.Lemma108FanTail
import MinorDecomp.Wram.FastArithHook

/-!
# The paths and the middle break of a fan in Lemma 10.8

The fan of side `v` has its blue end in the opposite gap `o`. Its paths are the `x`
middle paths of the planar family, read from their blue ends, and numbered from the path nearest
to the gap of `o` (`fanRail o`). The first half of the paths lies on the discarded side of the
middle break, with the gap of `o`. The continuing side holds the gap of `v`.

* `disc o`: the discarded side. A red radial path is discarded when its end is at or beyond the red
  end of path `x/2 - 1`, going toward the gap of `o`. A blue radial path is discarded when its end
  is at or beyond the blue end of the last path, going toward the gap of `o`. The blue radial paths
  strictly between the paths of the second half are not used by the fan, so either choice for them
  would do.
* `disc_rail`: the red end of path `i` is discarded exactly when `i < x/2`.
* `cross_disc`, `cross_cont`: the crossings of the middle break (`FanWitness.hcross_disc_blue`,
  `FanWitness.hcross_cont_blue`).
* The boundaries and the red legs of the gap of `v` are on the continuing side, and they are not
  path ends (`not_disc_redLeg`, `not_disc_blueLeg`, `redLeg_ne_rail`, `blueLeg_ne_rail`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

/-! ## Crossings of radial path ends -/

theorem rayEnds_lt {a : ℕ} (ha : a < I.t) : a < I.rayEnds.length := by
  rw [I.rayEnds_length]; exact ha

/-- Four radial path ends cross when their positions do. -/
theorem crosses_pos {a b c d : ℕ} (ha : a < I.t) (hb : b < I.t) (hc : c < I.t) (hd : d < I.t)
    (h : (CyclicBetween a b c ∧ CyclicBetween b a d) ∨
      (CyclicBetween a b d ∧ CyclicBetween b a c)) :
    Crosses I.S.sites (I.rayEnds[a]'(rayEnds_lt ha)) (I.rayEnds[b]'(rayEnds_lt hb))
      (I.rayEnds[c]'(rayEnds_lt hc)) (I.rayEnds[d]'(rayEnds_lt hd)) := by
  rw [← Crosses.cyclicSublist_iff I.sites_nodup I.rayEnds_order (List.getElem_mem _)
    (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)]
  unfold Crosses
  rw [List.Nodup.idxOf_getElem I.rayEnds_nodup, List.Nodup.idxOf_getElem I.rayEnds_nodup,
    List.Nodup.idxOf_getElem I.rayEnds_nodup, List.Nodup.idxOf_getElem I.rayEnds_nodup]
  exact h

/-- Four radial path ends do not cross when their positions do not. -/
theorem not_crosses_pos {a b c d : ℕ} (ha : a < I.t) (hb : b < I.t) (hc : c < I.t)
    (hd : d < I.t)
    (h : ¬ ((CyclicBetween a b c ∧ CyclicBetween b a d) ∨
      (CyclicBetween a b d ∧ CyclicBetween b a c))) :
    ¬ Crosses I.S.sites (I.rayEnds[a]'(rayEnds_lt ha)) (I.rayEnds[b]'(rayEnds_lt hb))
      (I.rayEnds[c]'(rayEnds_lt hc)) (I.rayEnds[d]'(rayEnds_lt hd)) := by
  rw [← Crosses.cyclicSublist_iff I.sites_nodup I.rayEnds_order (List.getElem_mem _)
    (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)]
  unfold Crosses
  rw [List.Nodup.idxOf_getElem I.rayEnds_nodup, List.Nodup.idxOf_getElem I.rayEnds_nodup,
    List.Nodup.idxOf_getElem I.rayEnds_nodup, List.Nodup.idxOf_getElem I.rayEnds_nodup]
  exact h

theorem rayEnds_inj {a b : ℕ} (ha : a < I.t) (hb : b < I.t)
    (h : I.rayEnds[a]'(rayEnds_lt ha) = I.rayEnds[b]'(rayEnds_lt hb)) : a = b :=
  (List.Nodup.getElem_inj_iff I.rayEnds_nodup).mp h

theorem red_first_eq_iff {i i' : Fin (I.t / 2)} :
    (I.cyl.red i).first = (I.cyl.red i').first ↔ i = i' := by
  constructor
  · intro h
    rw [I.red_first, I.red_first] at h
    exact Fin.ext (rayEnds_inj (by wr_omega) (by wr_omega) h)
  · rintro rfl; rfl

theorem blue_first_eq_iff {j j' : Fin (I.t / 2)} :
    (I.cyl.blue j).first = (I.cyl.blue j').first ↔ j = j' := by
  constructor
  · intro h
    rw [I.blue_first, I.blue_first] at h
    have := rayEnds_inj (I := I) (by wr_omega) (by wr_omega) h
    exact Fin.ext (by wr_omega)
  · rintro rfl; rfl

theorem red_ne_blue_first (i j : Fin (I.t / 2)) : (I.cyl.red i).first ≠ (I.cyl.blue j).first := by
  intro h
  rw [I.red_first, I.blue_first] at h
  have := rayEnds_inj (I := I) (by wr_omega) (by wr_omega) h
  wr_omega

namespace Drawn

variable {dr : I.Drawn D}

/-! ## The middle paths -/

theorem railPos_strictMono : StrictMono dr.railPos :=
  dr.pc.sel_mono.comp (dr.pic.sel_mono fam0)

theorem railPos_pi_anti : StrictAnti fun i => I.π (dr.railPos i) :=
  dr.pc.sel_anti.comp_strictMono (dr.pic.sel_mono fam0)

theorem s_le_iff {a b : Fin x} : (dr.railPos a).1 ≤ (dr.railPos b).1 ↔ a.1 ≤ b.1 :=
  StrictMono.le_iff_le (railPos_strictMono (dr := dr))

theorem pi_le_iff {a b : Fin x} :
    (I.π (dr.railPos a)).1 ≤ (I.π (dr.railPos b)).1 ↔ b.1 ≤ a.1 :=
  StrictAnti.le_iff_ge (railPos_pi_anti (dr := dr))

/-- The path numbering of the fan with blue end in the gap of `o`: from the path nearest to that
gap. For gap `1` this is the order of the red ends, and for gap `0` the reverse. -/
def rIdx (o : Fin BandKind.planar.openings) (i : Fin x) : Fin x :=
  if o.1 = 1 then i else ⟨x - 1 - i.1, by have := i.2; wr_omega⟩

theorem rIdx_one {o : Fin BandKind.planar.openings} (ho : o.1 = 1) (i : Fin x) :
    rIdx o i = i := by
  unfold rIdx; simp [ho]

theorem rIdx_zero {o : Fin BandKind.planar.openings} (ho : ¬ o.1 = 1) (i : Fin x) :
    rIdx o i = ⟨x - 1 - i.1, by have := i.2; wr_omega⟩ := by
  unfold rIdx; simp [ho]

theorem rIdx_injective (o : Fin BandKind.planar.openings) :
    Function.Injective (rIdx (x := x) o) := by
  intro i i' h
  by_cases ho : o.1 = 1
  · rwa [rIdx_one ho, rIdx_one ho] at h
  · rw [rIdx_zero ho, rIdx_zero ho] at h
    have h' := congrArg Fin.val h
    simp only at h'
    exact Fin.ext (by have := i.2; have := i'.2; wr_omega)

variable (dr) in
/-- Path `i` of the fan with blue end in the gap of `o`, from its blue end to its red end. -/
noncomputable def fanRail (o : Fin BandKind.planar.openings) (i : Fin x) : Path :=
  (I.qPath (dr.railPos (rIdx o i))).reverse

variable (dr) in
/-- The red radial path of path `i`. -/
noncomputable def fanRailRed (o : Fin BandKind.planar.openings) (i : Fin x) : Fin (I.t / 2) :=
  ⟨x + (dr.railPos (rIdx o i)).1, I.bank_lt _ (dr.railPos _).2⟩

variable (dr) in
/-- The blue radial path of path `i`. -/
noncomputable def fanRailBlue (o : Fin BandKind.planar.openings) (i : Fin x) : Fin (I.t / 2) :=
  ⟨x + (I.π (dr.railPos (rIdx o i))).1, I.bank_lt _ (I.π _).2⟩

theorem mem_fanRail {o : Fin BandKind.planar.openings} {i : Fin x} {w : ℕ} :
    w ∈ (dr.fanRail o i).verts ↔ w ∈ (I.qPath (dr.railPos (rIdx o i))).verts := by
  unfold fanRail Path.reverse
  exact List.mem_reverse

theorem mem_fanRail_edges {o : Fin BandKind.planar.openings} {i : Fin x} {e : ℕ} :
    e ∈ (dr.fanRail o i).edges ↔ e ∈ (I.qPath (dr.railPos (rIdx o i))).edges := by
  unfold fanRail Path.reverse
  exact List.mem_reverse

theorem fanRail_path (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.fanRail o i).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  Path.reverse_isPathIn (I.qPath_path _)

theorem fanRail_ends (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.fanRail o i).first = (I.cyl.blue (dr.fanRailBlue o i)).first ∧
    (dr.fanRail o i).last = (I.cyl.red (dr.fanRailRed o i)).first := by
  have hne := (I.qPath_path (dr.railPos (rIdx o i))).1
  unfold fanRail
  rw [Path.reverse_first hne, Path.reverse_last hne, (I.qPath_ends _).1, (I.qPath_ends _).2]
  exact ⟨rfl, rfl⟩

theorem fanRail_proper (o : Fin BandKind.planar.openings) (i : Fin x) :
    ∀ w ∈ (dr.fanRail o i).inner, w ∉ I.S.sites := fun w hw =>
  I.qPath_proper _ w (Path.mem_inner_of_mem_reverse_inner hw)

theorem fanRail_disj (o : Fin BandKind.planar.openings) (i₁ i₂ : Fin x) (h : i₁ ≠ i₂) :
    Disjoint {w | w ∈ (dr.fanRail o i₁).verts} {w | w ∈ (dr.fanRail o i₂).verts} := by
  rw [Set.disjoint_left]
  intro w h1 h2
  have hne : dr.railPos (rIdx o i₁) ≠ dr.railPos (rIdx o i₂) := fun e =>
    h (rIdx_injective o (dr.railPos_injective e))
  exact I.qPath_disj hne ((mem_fanRail).mp h1) ((mem_fanRail).mp h2)

/-- A middle path misses the region at level `2x`. -/
theorem rail_off_region {i : Fin x} {w : ℕ} (hw : w ∈ (I.qPath (dr.railPos i)).verts) :
    w ∉ dr.pic.regionV (2 * x) := by
  rw [← dr.rail_eq] at hw
  obtain ⟨-, hV, hrest⟩ := (dr.pic.rail_avoid fam0 i).1 w hw
  intro h
  rcases (mem_regionV_2x).mp h with h | ⟨o, h⟩
  · exact hV h
  · exact (hrest o).1 (dr.pic.inside_le (show I.lv2.1 ≤ 3 * x + 1 by simp only [lv2]; wr_omega) h)

/-- A middle path misses the closed level-`(3x+2)` insides. -/
theorem rail_off_inside {i : Fin x} {w : ℕ} (hw : w ∈ (I.qPath (dr.railPos i)).verts)
    (o : Fin BandKind.planar.openings) :
    w ∉ (dr.pic.inside o ⟨3 * x + 1, by wr_omega⟩).verts := by
  rw [← dr.rail_eq] at hw
  exact ((dr.pic.rail_avoid fam0 i).1 w hw).2.2 o |>.1

/-- A middle path misses the gap radial paths up to their cut. -/
theorem rail_off_gap {i : Fin x} {w : ℕ} (hw : w ∈ (I.qPath (dr.railPos i)).verts)
    (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) {q : ℕ}
    (hq : q ≤ dr.pic.cut o k) : w ≠ (dr.gray o k).verts.getD q 0 := by
  rintro rfl
  rw [← dr.rail_eq] at hw
  have hl := dr.cut_lt o k
  refine ((dr.pic.rail_avoid fam0 i).1 _ hw).2.2 o |>.2 k ?_
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) hl]
  exact ⟨q, Nat.zero_le _, hq, by wr_omega, (List.getD_eq_getElem _ _ _).symm⟩

/-! ## The middle break -/

variable (dr) in
/-- The discarded red radial paths of the fan with blue end in the gap of `o`. -/
def discR (o : Fin BandKind.planar.openings) (r : ℕ) : Prop :=
  if o.1 = 1 then r ≤ x + (dr.railPos ⟨x / 2 - 1, by have := I.x_ge; wr_omega⟩).1
  else x + (dr.railPos ⟨x / 2, by have := I.x_ge; wr_omega⟩).1 ≤ r

variable (dr) in
/-- The discarded blue radial paths of the fan with blue end in the gap of `o`. -/
def discB (o : Fin BandKind.planar.openings) (j : ℕ) : Prop :=
  if o.1 = 1 then x + (I.π (dr.railPos ⟨x - 1, by have := I.x_ge; wr_omega⟩)).1 ≤ j
  else j ≤ x + (I.π (dr.railPos ⟨0, by have := I.x_ge; wr_omega⟩)).1

variable (dr) in
/-- The discarded side of the middle break, on the society. -/
def disc (o : Fin BandKind.planar.openings) (w : ℕ) : Prop :=
  (∃ r : Fin (I.t / 2), (I.cyl.red r).first = w ∧ dr.discR o r.1) ∨
  (∃ j : Fin (I.t / 2), (I.cyl.blue j).first = w ∧ dr.discB o j.1)

theorem disc_red {o : Fin BandKind.planar.openings} (r : Fin (I.t / 2)) :
    dr.disc o (I.cyl.red r).first ↔ dr.discR o r.1 := by
  constructor
  · rintro (⟨r', h, hd⟩ | ⟨j, h, -⟩)
    · rwa [← red_first_eq_iff.mp h]
    · exact absurd h.symm (red_ne_blue_first r j)
  · exact fun h => Or.inl ⟨r, rfl, h⟩

theorem disc_blue {o : Fin BandKind.planar.openings} (j : Fin (I.t / 2)) :
    dr.disc o (I.cyl.blue j).first ↔ dr.discB o j.1 := by
  constructor
  · rintro (⟨r, h, -⟩ | ⟨j', h, hd⟩)
    · exact absurd h (red_ne_blue_first r j)
    · rwa [← blue_first_eq_iff.mp h]
  · exact fun h => Or.inr ⟨j, rfl, h⟩

/-- The facts on the radial path indices that the crossing arguments use. -/
theorem idx_facts : x + I.u + x ≤ I.t / 2 ∧ 128 ≤ x ∧ 2 ∣ x := by
  have := I.u_ge; have := I.half_eq; have := I.x_ge
  exact ⟨by wr_omega, this, I.hx_even⟩

theorem disc_rail (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.disc o (I.cyl.red (dr.fanRailRed o i)).first ↔ i.1 < x / 2 := by
  rw [disc_red]
  obtain ⟨-, hx, ⟨c, hc⟩⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have hi := i.2
  unfold discR fanRailRed
  simp only
  by_cases ho : o.1 = 1
  · rw [ite_eq_left ho, rIdx_one ho, Nat.add_le_add_iff_left, s_le_iff]
    simp only
    wr_omega
  · rw [ite_eq_right ho, rIdx_zero ho, Nat.add_le_add_iff_left, s_le_iff]
    simp only
    wr_omega

/-- The blue leg of a gap at the first position: the blue end of the fan. -/
theorem blueLeg_zero_val (o : Fin BandKind.planar.openings) :
    (I.blueLeg o.1 ⟨0, I.x_pos⟩).1 = if o.1 = 1 then I.t / 2 - x else 0 := by
  unfold blueLeg
  rcases op_cases o with rfl | rfl
  · simp [opL]
  · simp [opR]

theorem disc_blue_end (o : Fin BandKind.planar.openings) :
    dr.disc o (I.cyl.blue (I.blueLeg o.1 ⟨0, I.x_pos⟩)).first := by
  rw [disc_blue, blueLeg_zero_val]
  obtain ⟨h1, -, -⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have := (I.π (dr.railPos ⟨x - 1, by have := I.x_ge; wr_omega⟩)).2
  unfold discB
  split_ifs <;> wr_omega

/-- **The first half of the paths separates the blue end from the continuing red radial paths.** -/
theorem cross_disc (o : Fin BandKind.planar.openings) (r : Fin (I.t / 2))
    (hr : ¬ dr.disc o (I.cyl.red r).first) (i : Fin x) (hi : i.1 < x / 2) :
    Crosses I.S.sites (I.cyl.blue (I.blueLeg o.1 ⟨0, I.x_pos⟩)).first (I.cyl.red r).first
      (dr.fanRail o i).first (dr.fanRail o i).last := by
  rw [disc_red] at hr
  rw [(fanRail_ends o i).1, (fanRail_ends o i).2, I.blue_first, I.red_first, I.blue_first,
    I.red_first]
  obtain ⟨h1, hx, ⟨c, hc⟩⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have hr2 := r.2
  have hb := blueLeg_zero_val (I := I) o
  have hπ := (I.π (dr.railPos (rIdx o i))).2
  have hs := (dr.railPos (rIdx o i)).2
  refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
    (by simp only [fanRailRed]; wr_omega) ?_
  simp only [fanRailBlue, fanRailRed]
  unfold discR at hr
  by_cases ho : o.1 = 1
  · rw [ite_eq_left ho] at hr hb
    rw [rIdx_one ho] at hπ hs ⊢
    have := (s_le_iff (dr := dr) (a := i) (b := ⟨x / 2 - 1, by wr_omega⟩)).mpr
      (by simp only; wr_omega)
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · rw [ite_eq_right ho] at hr hb
    rw [rIdx_zero ho] at hπ hs ⊢
    have := (s_le_iff (dr := dr) (a := ⟨x / 2, by wr_omega⟩) (b := ⟨x - 1 - i.1, by wr_omega⟩)).mpr
      (by simp only; wr_omega)
    unfold CyclicBetween
    split_ifs <;> wr_omega

/-- **The second half of the paths separates the continuing blue radial paths from the discarded red
radial paths.** -/
theorem cross_cont (o : Fin BandKind.planar.openings) (b r : Fin (I.t / 2))
    (hb : ¬ dr.disc o (I.cyl.blue b).first) (hr : dr.disc o (I.cyl.red r).first) (i : Fin x)
    (hi : x / 2 ≤ i.1) :
    Crosses I.S.sites (I.cyl.blue b).first (I.cyl.red r).first
      (dr.fanRail o i).first (dr.fanRail o i).last := by
  rw [disc_red] at hr
  rw [disc_blue] at hb
  rw [(fanRail_ends o i).1, (fanRail_ends o i).2, I.blue_first, I.red_first, I.blue_first,
    I.red_first]
  obtain ⟨h1, hx, ⟨c, hc⟩⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have hr2 := r.2
  have hb2 := b.2
  have hπ := (I.π (dr.railPos (rIdx o i))).2
  have hs := (dr.railPos (rIdx o i)).2
  refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
    (by simp only [fanRailRed]; wr_omega) ?_
  simp only [fanRailBlue, fanRailRed]
  unfold discR at hr
  unfold discB at hb
  by_cases ho : o.1 = 1
  · rw [ite_eq_left ho] at hr hb
    rw [rIdx_one ho] at hπ hs ⊢
    have e1 := (s_le_iff (dr := dr) (a := i) (b := ⟨x / 2 - 1, by wr_omega⟩)).not.mpr
      (by simp only; wr_omega)
    have e2 := (pi_le_iff (dr := dr) (a := ⟨x - 1, by wr_omega⟩) (b := i)).mpr (by simp only; wr_omega)
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · rw [ite_eq_right ho] at hr hb
    rw [rIdx_zero ho] at hπ hs ⊢
    have e1 := (s_le_iff (dr := dr) (a := ⟨x / 2, by wr_omega⟩)
      (b := ⟨x - 1 - i.1, by wr_omega⟩)).not.mpr (by simp only; wr_omega)
    have e2 := (pi_le_iff (dr := dr) (a := ⟨x - 1 - i.1, by wr_omega⟩) (b := ⟨0, by wr_omega⟩)).mpr
      (by simp only; wr_omega)
    unfold CyclicBetween
    split_ifs <;> wr_omega

/-- **The paths of a fan are planar**: no two of them cross on the society. Their red ends and
their blue ends are in opposite orders. -/
theorem fanRail_planar (o : Fin BandKind.planar.openings) (i₁ i₂ : Fin x) :
    ¬ Crosses I.S.sites (dr.fanRail o i₁).first (dr.fanRail o i₁).last
      (dr.fanRail o i₂).first (dr.fanRail o i₂).last := by
  rw [(fanRail_ends o i₁).1, (fanRail_ends o i₁).2, (fanRail_ends o i₂).1, (fanRail_ends o i₂).2,
    I.blue_first, I.red_first, I.blue_first, I.red_first]
  obtain ⟨h1, hx, ⟨c, hc⟩⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have hπ1 := (I.π (dr.railPos (rIdx o i₁))).2
  have hs1 := (dr.railPos (rIdx o i₁)).2
  have hπ2 := (I.π (dr.railPos (rIdx o i₂))).2
  have hs2 := (dr.railPos (rIdx o i₂)).2
  refine not_crosses_pos (by simp only [fanRailBlue]; wr_omega) (by simp only [fanRailRed]; wr_omega)
    (by simp only [fanRailBlue]; wr_omega) (by simp only [fanRailRed]; wr_omega) ?_
  simp only [fanRailBlue, fanRailRed]
  rcases lt_trichotomy (rIdx o i₁) (rIdx o i₂) with h | h | h
  · have e1 : (dr.railPos (rIdx o i₁)).1 < (dr.railPos (rIdx o i₂)).1 :=
      railPos_strictMono (dr := dr) h
    have e2 : (I.π (dr.railPos (rIdx o i₂))).1 < (I.π (dr.railPos (rIdx o i₁))).1 :=
      railPos_pi_anti (dr := dr) h
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · rw [h]
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · have e1 : (dr.railPos (rIdx o i₂)).1 < (dr.railPos (rIdx o i₁)).1 :=
      railPos_strictMono (dr := dr) h
    have e2 : (I.π (dr.railPos (rIdx o i₁))).1 < (I.π (dr.railPos (rIdx o i₂))).1 :=
      railPos_pi_anti (dr := dr) h
    unfold CyclicBetween
    split_ifs <;> wr_omega

/-! ## The gap of `v` is on the continuing side -/

theorem redLeg_val (o : Fin BandKind.planar.openings) (i : Fin x) :
    (I.redLeg o.1 i).1 = if o.1 = 1 then i.1 else I.t / 2 - x + i.1 := by
  unfold redLeg
  rcases op_cases o with rfl | rfl
  · simp [opL]
  · simp [opR]

theorem blueLeg_val (o : Fin BandKind.planar.openings) (j : Fin x) :
    (I.blueLeg o.1 j).1 = if o.1 = 1 then I.t / 2 - x + j.1 else j.1 := by
  unfold blueLeg
  rcases op_cases o with rfl | rfl
  · simp [opL]
  · simp [opR]

theorem op_ne_cases {v o : Fin BandKind.planar.openings} (h : v ≠ o) :
    (v.1 = 0 ∧ o.1 = 1) ∨ (v.1 = 1 ∧ o.1 = 0) := by
  rcases op_cases v with rfl | rfl <;> rcases op_cases o with rfl | rfl
  · exact absurd rfl h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h

theorem not_disc_redLeg {v o : Fin BandKind.planar.openings} (h : v ≠ o) (i : Fin x) :
    ¬ dr.disc o (I.cyl.red (I.redLeg v.1 i)).first := by
  rw [disc_red, redLeg_val]
  obtain ⟨h1, -, -⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have := i.2
  have := (dr.railPos ⟨x / 2 - 1, by have := I.x_ge; wr_omega⟩).2
  unfold discR
  rcases op_ne_cases h with ⟨hv, ho⟩ | ⟨hv, ho⟩ <;> simp only [hv, ho] <;> simp <;> wr_omega

theorem not_disc_blueLeg {v o : Fin BandKind.planar.openings} (h : v ≠ o) (j : Fin x) :
    ¬ dr.disc o (I.cyl.blue (I.blueLeg v.1 j)).first := by
  rw [disc_blue, blueLeg_val]
  obtain ⟨h1, -, -⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have := j.2
  have := (I.π (dr.railPos ⟨0, by have := I.x_ge; wr_omega⟩)).2
  unfold discB
  rcases op_ne_cases h with ⟨hv, ho⟩ | ⟨hv, ho⟩ <;> simp only [hv, ho] <;> simp <;> wr_omega

theorem redLeg_ne_rail (v o : Fin BandKind.planar.openings) (i j : Fin x) :
    I.redLeg v.1 i ≠ dr.fanRailRed o j := by
  intro h
  have h' := congrArg Fin.val h
  rw [redLeg_val] at h'
  obtain ⟨h1, -, -⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have := i.2
  have := (dr.railPos (rIdx o j)).2
  unfold fanRailRed at h'
  simp only at h'
  split_ifs at h' <;> wr_omega

theorem blueLeg_ne_rail (v o : Fin BandKind.planar.openings) (i j : Fin x) :
    I.blueLeg v.1 i ≠ dr.fanRailBlue o j := by
  intro h
  have h' := congrArg Fin.val h
  rw [blueLeg_val] at h'
  obtain ⟨h1, -, -⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have := i.2
  have := (I.π (dr.railPos (rIdx o j))).2
  unfold fanRailBlue at h'
  simp only at h'
  split_ifs at h' <;> wr_omega

end Drawn

end SplitInput

end

end MinorDecomp
