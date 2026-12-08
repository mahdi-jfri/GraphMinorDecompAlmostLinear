module

public import MinorDecomp.Nest.Lemma108FanRail
public import MinorDecomp.Nest.Lemma108Build
import MinorDecomp.Wram.FastArithHook

/-!
# The fan witness of Lemma 10.8

Take a side `v`, and a specified additional path from the other gap `o` that reaches the boundary
cycle `D_x` of `v` in `J - Z₂` (an `ArmData`). Let `z` be its first vertex reached from that
boundary cycle, and take the cut of the fan of `v` at `z` (a `FanCut`), with its connected set `A`
and its `k = 2B - 1` tails. This file builds the fan witness of the paper from these two pieces.

* The set is the arm together with `A`. The arm is the blue leg of `o` up to `D_{x+1}`, the cycle
  `D_{x+1}` of `o`, and the specified additional path from `D_{x+1}` to `z`.
* The tails are the tails of the cut, each followed by the red leg of `v` of its target.
* The paths are the `x` middle paths of the planar family, numbered from the gap of `o`.
* The middle break is `disc o`.

The witness is `fanW`. Its union agrees with its radial paths on `O_{t-1}` (`fan_agree`). The arm
agrees with its blue radial path there. The set `A` and the tails of the cut lie in the region at
level `2x`, which misses `O_{t-1}`. The red legs are radial paths up to their targets, and every
vertex of their radial paths on `O_{t-1}` comes before the target. The paths agree with their radial
paths as paths of `Q`.

`fan_clause` gives the fan clause of `Lemma108Witness` for a child whose side gives `A` no side and
gives the other vertices their side before the fans (as `Cuts.side` does).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

/-- A vertex of the union of some radial paths of the cylinder is on one of them. -/
theorem mem_rayUnion_verts {us : Finset (Fin I.t)} {w : ℕ} :
    w ∈ (unionPaths (us.toList.map I.cyl.allRadials)).verts ↔
      ∃ r ∈ us, w ∈ (I.cyl.allRadials r).verts := by
  show (∃ P ∈ us.toList.map I.cyl.allRadials, w ∈ P.verts) ↔ _
  constructor
  · rintro ⟨P, hP, hw⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP
    exact ⟨r, Finset.mem_toList.mp hr, hw⟩
  · rintro ⟨r, hr, hw⟩
    exact ⟨_, List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, hw⟩

/-- An edge of the union of some radial paths of the cylinder is on one of them. -/
theorem mem_rayUnion_edges {us : Finset (Fin I.t)} {e : ℕ} :
    e ∈ (unionPaths (us.toList.map I.cyl.allRadials)).edges ↔
      ∃ r ∈ us, e ∈ (I.cyl.allRadials r).edges := by
  show (∃ P ∈ us.toList.map I.cyl.allRadials, e ∈ P.edges) ↔ _
  constructor
  · rintro ⟨P, hP, he⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP
    exact ⟨r, Finset.mem_toList.mp hr, he⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨_, List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, he⟩

theorem mem_pair_verts {P Q : Path} {w : ℕ} :
    w ∈ (unionPaths [P, Q]).verts ↔ w ∈ P.verts ∨ w ∈ Q.verts := by
  show (∃ R ∈ [P, Q], w ∈ R.verts) ↔ _
  simp

theorem mem_pair_edges {P Q : Path} {e : ℕ} :
    e ∈ (unionPaths [P, Q]).edges ↔ e ∈ P.edges ∨ e ∈ Q.edges := by
  show (∃ R ∈ [P, Q], e ∈ R.edges) ↔ _
  simp

namespace Drawn

variable {dr : I.Drawn D}

/-! ## The outer graph of the last cycle -/

/-- The region at level `2x` misses `O_{t-1}`. -/
theorem region2_off_last {w : ℕ} (hw : w ∈ dr.pic.regionV (2 * x)) :
    w ∉ (outerLast I).verts := by
  have hgt := ArmData.lastRing_gt (dr := dr)
  have := I.x_pos
  exact (dr.pic.region_off I.cyl.hCyl (m := 2 * x) (by wr_omega) (by wr_omega) _
    (by show dr.pic.g + 2 * x + 1 < I.t - 2; wr_omega)).1 w hw

/-- An edge with an end in the region at level `2x` misses `O_{t-1}`. -/
theorem edge_off_last {e : ℕ} (h : e < I.S.graph.m)
    (hw : (I.S.graph.edge ⟨e, h⟩).1 ∈ dr.pic.regionV (2 * x) ∨
      (I.S.graph.edge ⟨e, h⟩).2 ∈ dr.pic.regionV (2 * x)) :
    e ∉ (outerLast I).edges := by
  intro hO
  obtain ⟨_, h1, h2⟩ := outer_edge_ends hO
  rcases hw with hw | hw
  · exact region2_off_last hw h1
  · exact region2_off_last hw h2

/-- Path `i` of the fan agrees with its two radial paths on `O_{t-1}`. -/
theorem rail_agree (o : Fin BandKind.planar.openings) (i : Fin x) :
    (I.qPath (dr.railPos (rIdx o i))).toSubgraph.AgreesOn
      (unionPaths [I.cyl.allRadials (I.redRay (dr.fanRailRed o i)),
        I.cyl.allRadials (I.blueRay (dr.fanRailBlue o i))]) (outerLast I) := by
  have e1 : I.qRayIdx (Fin.castAdd I.u (dr.railPos (rIdx o i))) =
      I.redRay (dr.fanRailRed o i) :=
    Fin.ext (by rw [I.qRayIdx_castAdd]; rfl)
  have e2 : I.qRayIdx (Fin.natAdd I.u (I.π (dr.railPos (rIdx o i)))) =
      I.blueRay (dr.fanRailBlue o i) :=
    Fin.ext (by
      rw [I.qRayIdx_natAdd]
      show I.t / 2 + x + _ = I.t / 2 + (x + _)
      wr_omega)
  rw [← e1, ← e2]
  exact I.qPath_agrees _ (by
    rw [Fin.lt_def]
    show 6 * I.u + 12 < I.t - 2
    have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega) _

/-- A gap radial path of `o` up to its cut misses the closed insides of the other opening. -/
theorem gray_off_inside {o o' : Fin BandKind.planar.openings} (h : o ≠ o')
    {k : Fin (dr.pc.nG o)} {j : ℕ} (hj : j ≤ dr.pic.cut o k) (i : Fin (3 * x + 2)) :
    (dr.gray o k).verts.getD j 0 ∉ (dr.pic.inside o' i).verts := by
  obtain ⟨-, -, hbefore, hafter⟩ := dr.pic.entry_spec o k i
  intro hin
  rcases Nat.lt_or_ge j (dr.pic.entry o k i) with hlt | hge
  · exact (hbefore j hlt).2 o' hin
  · exact Set.disjoint_left.mp (dr.pic.disjoint o o' i h) (hafter j hge hj) hin

/-! ## The tails -/

namespace FanCut

variable {sp : dr.Sep} {v : Fin BandKind.planar.openings} {z : ℕ} (fc : FanCut sp v z)

theorem A_region {a : ℕ} (ha : a ∈ fc.A) : a ∈ dr.pic.regionV (2 * x) := (fc.A_HV a ha).1

/-- A vertex of a tail is on the tail of the cut, or on the red leg strictly before its
target. -/
theorem tail_split {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts) :
    w ∈ (fc.tl j).verts ∨
      ∃ q < dr.e2 v (fc.tlIdx j), (dr.rray v (fc.tlIdx j)).verts.getD q 0 = w := by
  rcases fc.tail_cases hw with h | ⟨q, hq, rfl⟩
  · exact Or.inl h
  · rcases Nat.lt_or_ge q (dr.e2 v (fc.tlIdx j)) with h | h
    · exact Or.inr ⟨q, h, rfl⟩
    · left
      have hl : (fc.tl j).last ∈ (fc.tl j).verts := Path.last_mem_verts (fc.tl_path j).1
      rw [fc.tl_last] at hl
      unfold tgt at hl
      rwa [show q = dr.e2 v (fc.tlIdx j) by wr_omega]

theorem mem_tail_edges {j : Fin (2 * B - 1)} {e : ℕ} :
    e ∈ (fc.tail j).edges ↔ e ∈ (fc.tl j).edges ∨ e ∈ (dr.tpre v (fc.tlIdx j)).edges :=
  Path.mem_append_edges_iff (fc.tl j) (dr.tpre v (fc.tlIdx j)) e

/-- A tail misses `A`. -/
theorem tail_off_A {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts) : w ∉ fc.A := by
  rcases fc.tail_split hw with h | ⟨q, hq, rfl⟩
  · exact (fc.tl_mem h).2
  · exact fun ha => pre_not_region hq (fc.A_region ha)

/-- A tail misses the middle paths. -/
theorem tail_off_rail {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts) (i : Fin x) :
    w ∉ (I.qPath (dr.railPos i)).verts := by
  intro hr
  rcases fc.tail_split hw with h | ⟨q, hq, rfl⟩
  · exact rail_off_region hr (fc.tl_region h)
  · exact rail_off_gap hr v (dr.redK v (fc.tlIdx j))
      (le_of_lt (lt_of_lt_of_le hq (e2_le_cut v _))) rfl

end FanCut

/-! ## The arm against the fan of `v` -/

namespace ArmData

variable {sp : dr.Sep} {v : Fin BandKind.planar.openings} (ad : ArmData sp v)

/-- **The arm meets the vertices of side `v` in the region at level `2x` only at `z`.** The blue
leg and the cycle `D_{x+1}` of `o` lie there in the annulus of `o`. The specified additional path
has no side `v` before `z`. -/
theorem arm_side {w : ℕ} (hw : w ∈ ad.armF) (hr : w ∈ dr.pic.regionV (2 * x))
    (hs : preSide sp w = some v) : w = ad.z := by
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q, hq, rfl⟩ := (mem_P1 ad).mp h
    rw [preSide_annulus sp ((ad.P1_cases hq).2 hr)] at hs
    exact absurd (Option.some_injective _ hs) ad.hoa
  · rw [preSide_annulus sp (ad.Dc_annulus h)] at hs
    exact absurd (Option.some_injective _ hs) ad.hoa
  · obtain ⟨j, -, hj2, rfl⟩ := (mem_P3 ad).mp h
    rcases Nat.lt_or_ge j ad.zpos with hj | hj
    · exact absurd hs (ad.preSide_ne hj)
    · rw [show j = ad.zpos by wr_omega]
      rfl

/-- The arm misses the red legs of `v` before their targets. -/
theorem arm_ne_leg {w : ℕ} (hw : w ∈ ad.armF) (i : Fin x) {q : ℕ} (hq : q < dr.e2 v i) :
    w ≠ (dr.rray v i).verts.getD q 0 := by
  rintro rfl
  have hqc : q ≤ dr.pic.cut v (dr.redK v i) := le_of_lt (lt_of_lt_of_le hq (e2_le_cut v i))
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q', hq', e⟩ := (mem_P1 ad).mp h
    have hm : (dr.rray v i).verts.getD q 0 ∈ (dr.gray ad.V.oa ad.kb0).verts := by
      rw [← e, List.getD_eq_getElem _ _ (by have := ad.eb_lt_len; wr_omega)]
      exact List.getElem_mem _
    exact gray_disj (fun e => ad.hoa (dr.pic.gap_eq_opening e)) hm (rray_getD_mem v i hqc)
  · exact pre_not_region hq ((mem_regionV_2x).mpr (Or.inr ⟨ad.V.oa, (ad.Dc_annulus h).1⟩))
  · obtain ⟨j, -, hj2, e⟩ := (mem_P3 ad).mp h
    exact ad.ne_gap_v hj2 (k := dr.redK v i) (m := q) (lt_trans hq (e2_lt_ex v i)) e

/-- The arm misses the legs of `v`. -/
theorem arm_off_leg {w : ℕ} (hw : w ∈ ad.armF) (k : Fin (dr.pc.nG v)) :
    w ∉ (dr.pic.leg v k).verts := by
  intro hl
  have hnr := leg_not_regionV hl
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q', hq', rfl⟩ := (mem_P1 ad).mp h
    have hm : (dr.gray ad.V.oa ad.kb0).verts.getD q' 0 ∈ (dr.gray ad.V.oa ad.kb0).verts := by
      rw [List.getD_eq_getElem _ _ (by have := ad.eb_lt_len; wr_omega)]
      exact List.getElem_mem _
    exact gray_disj (fun e => ad.hoa (dr.pic.gap_eq_opening e)) hm (leg_sub_gray hl)
  · exact hnr ((mem_regionV_2x).mpr (Or.inr ⟨ad.V.oa, (ad.Dc_annulus h).1⟩))
  · obtain ⟨j, -, hj2, rfl⟩ := (mem_P3 ad).mp h
    obtain ⟨m, hm, e⟩ := (leg_verts (dr := dr)).mp hl
    have hlt := join_lt_entry v k (i := I.lvx) (by simp only [lvx]; wr_omega)
    exact ad.ne_gap_v hj2 (k := k) (m := m) (by wr_omega) e.symm

/-- The arm misses the closed inside of `v` at level `3x + 1` outside the region at level
`2x`. -/
theorem arm_off_core {w : ℕ} (hw : w ∈ ad.armF)
    (hin : w ∈ (dr.pic.inside v ⟨3 * x + 1, by wr_omega⟩).verts)
    (hr : w ∉ dr.pic.regionV (2 * x)) : False := by
  rcases (mem_armF ad).mp hw with h | h | h
  · obtain ⟨q', hq', rfl⟩ := (mem_P1 ad).mp h
    exact gray_off_inside ad.hoa (le_of_lt (lt_of_le_of_lt hq' ad.eb_lt_cut)) _ hin
  · exact hr ((mem_regionV_2x).mpr (Or.inr ⟨ad.V.oa, (ad.Dc_annulus h).1⟩))
  · obtain ⟨j, -, hj2, rfl⟩ := (mem_P3 ad).mp h
    exact hr (regionV_x_sub_2x (ad.inside_reg hj2 hin))

variable (fc : FanCut sp v ad.z)

/-- A tail misses the source set. -/
theorem tail_off_src {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts) :
    w ∉ ad.armF ∪ fc.A := by
  intro hs
  rcases Finset.mem_union.mp hs with h | h
  · rcases fc.tail_split hw with ht | ⟨q, hq, rfl⟩
    · obtain ⟨hH, hA⟩ := fc.tl_mem ht
      apply hA
      rw [ad.arm_side h hH.1 hH.2.2]
      exact fc.z_mem
    · exact ad.arm_ne_leg h _ hq rfl
  · exact fc.tail_off_A hw h

/-! ## The source set -/

/-- The edges of the source set: the arm edges, and the edges of the fan network inside `A`. -/
def srcE : Set ℕ := ad.armE ∪ {e | ∃ h : e < I.S.graph.m, e ∈ dr.EH v ∧
  (I.S.graph.edge ⟨e, h⟩).1 ∈ fc.A ∧ (I.S.graph.edge ⟨e, h⟩).2 ∈ fc.A}

theorem srcE_ends {e : ℕ} (he : e ∈ ad.srcE fc) : ∃ h : e < I.S.graph.m,
    (I.S.graph.edge ⟨e, h⟩).1 ∈ ad.armF ∪ fc.A ∧ (I.S.graph.edge ⟨e, h⟩).2 ∈ ad.armF ∪ fc.A := by
  rcases he with he | ⟨h, -, h1, h2⟩
  · obtain ⟨h, h1, h2⟩ := ad.armE_ends he
    exact ⟨h, Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
  · exact ⟨h, Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩

/-- Every vertex of the source set is joined to `z` inside it. The arm is joined to `z` by its own
edges, and `A` is connected in the fan network. -/
theorem walkIn_src {w : ℕ} (hw : w ∈ ad.armF ∪ fc.A) :
    WalkIn (I.S.graph.keepEdges (ad.srcE fc)).adj {u | u ∈ ad.armF ∪ fc.A} w ad.z := by
  rcases Finset.mem_union.mp hw with h | h
  · exact WalkIn.mono (Graph.keepEdges_mono fun e he => Or.inl he)
      (fun u hu => Finset.mem_union_left _ hu) (ad.walkIn_z h)
  · have hr := fc.A_conn.preconnected ⟨w, h⟩ ⟨ad.z, fc.z_mem⟩
    have hW : WalkIn (dr.GH v).adj (fc.A : Set ℕ) w ad.z := WalkIn.of_reachable hr
    refine WalkIn.mono le_rfl (fun u hu => Finset.mem_union_right _ hu) (WalkIn.mono_on ?_ hW)
    intro a b ha hb hab
    have hab' : (I.S.graph.keepEdges (dr.EH v)).adj.Adj a b := hab
    obtain ⟨hne, j, hj, hJ⟩ := Graph.keepEdges_adj.mp hab'
    refine Graph.keepEdges_adj.mpr ⟨hne, j, Or.inr ⟨j.2, hj, ?_⟩, hJ⟩
    show (I.S.graph.edge j).1 ∈ fc.A ∧ (I.S.graph.edge j).2 ∈ fc.A
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨ha, hb⟩
    · rw [h1, h2]; exact ⟨hb, ha⟩

theorem src_conn (u : ℕ) (hu : u ∈ ad.armF ∪ fc.A) (w : ℕ) (hw : w ∈ ad.armF ∪ fc.A) :
    ∃ P : Path, P.IsPathIn I.S.graph {y | y ∈ ad.armF ∪ fc.A} (ad.srcE fc) ∧
      P.first = u ∧ P.last = w :=
  WalkIn.exists_path ((ad.walkIn_src fc hu).trans (ad.walkIn_src fc hw).symm)

/-! ## The radial paths of the fan -/

/-- The radial paths of the fan: the blue radial path of the arm, the red radial paths of the tails,
and the radial paths of the paths. -/
noncomputable def used : Finset (Fin I.t) := by
  classical
  exact insert (I.blueRay (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩))
    ((Finset.univ.image fun j : Fin (2 * B - 1) => I.redRay (I.redLeg v.1 (fc.tlIdx j))) ∪
      ((Finset.univ.image fun i : Fin x => I.redRay (dr.fanRailRed ad.V.oa i)) ∪
        (Finset.univ.image fun i : Fin x => I.blueRay (dr.fanRailBlue ad.V.oa i))))

theorem mem_used {r : Fin I.t} : r ∈ ad.used fc ↔
    r = I.blueRay (I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩) ∨
    (∃ j, I.redRay (I.redLeg v.1 (fc.tlIdx j)) = r) ∨
    (∃ i, I.redRay (dr.fanRailRed ad.V.oa i) = r) ∨
    ∃ i, I.blueRay (dr.fanRailBlue ad.V.oa i) = r := by
  classical
  unfold used
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

/-- **The union of the fan agrees with its radial paths on `O_{t-1}`**. -/
theorem fan_agree : Subgraph.AgreesOn
    { verts := {w | w ∈ ad.armF ∪ fc.A ∨ (∃ i : Fin x, w ∈ (dr.fanRail ad.V.oa i).verts) ∨
        (∃ j : Fin (2 * B - 1), w ∈ (fc.tail j).verts)}
      edges := {e | ∃ _h : e < I.S.graph.m, e ∈ ad.srcE fc ∨
        (∃ i : Fin x, e ∈ (dr.fanRail ad.V.oa i).edges) ∨
        (∃ j : Fin (2 * B - 1), e ∈ (fc.tail j).edges) ∨
        (∃ j : Fin (2 * B - 1), e = fc.att j)} }
    (unionPaths ((ad.used fc).toList.map I.cyl.allRadials)) (outerLast I) := by
  have hgt := lastRing_gt (dr := dr)
  have hj2 : dr.pic.g + I.lv2.1 + 1 < I.t - 2 := by simp only [lv2]; wr_omega
  constructor
  · ext w
    constructor
    · rintro ⟨hH, hO⟩
      refine ⟨(mem_rayUnion_verts).mpr ?_, hO⟩
      rcases hH with hs | ⟨i, hi⟩ | ⟨j, hj⟩
      · rcases Finset.mem_union.mp hs with ha | ha
        · refine ⟨_, (ad.mem_used fc).mpr (Or.inl rfl), ?_⟩
          rw [allRadials_blueRay, ← ad.blue_ray]
          exact ad.arm_outer ha hO
        · exact absurd hO (region2_off_last (fc.A_region ha))
      · have h := (rail_agree (dr := dr) ad.V.oa i).1
        have hw : w ∈ (unionPaths [I.cyl.allRadials (I.redRay (dr.fanRailRed ad.V.oa i)),
            I.cyl.allRadials (I.blueRay (dr.fanRailBlue ad.V.oa i))]).verts ∩
            (outerLast I).verts := by
          rw [← h]; exact ⟨(mem_fanRail).mp hi, hO⟩
        rcases (mem_pair_verts).mp hw.1 with h' | h'
        · exact ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), h'⟩
        · exact ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))), h'⟩
      · rcases fc.tail_split hj with h | ⟨q, hq, rfl⟩
        · exact absurd hO (region2_off_last (fc.tl_region h))
        · refine ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), ?_⟩
          have e : dr.rray v (fc.tlIdx j) = I.cyl.red (I.redLeg v.1 (fc.tlIdx j)) :=
            redK_ray _ _
          rw [allRadials_redRay, ← e]
          exact rray_getD_mem v _ (le_of_lt (lt_of_lt_of_le hq (e2_le_cut v _)))
    · rintro ⟨hU, hO⟩
      refine ⟨?_, hO⟩
      obtain ⟨r, hr, hw⟩ := (mem_rayUnion_verts).mp hU
      rcases (ad.mem_used fc).mp hr with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [allRadials_blueRay, ← ad.blue_ray] at hw
        exact Or.inl (Finset.mem_union_left _ (ad.blue_outer hw hO))
      · have e : dr.rray v (fc.tlIdx j) = I.cyl.red (I.redLeg v.1 (fc.tlIdx j)) :=
          redK_ray _ _
        rw [allRadials_redRay, ← e] at hw
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hw
        rw [← List.getD_eq_getElem _ 0 hq] at hO ⊢
        have hlt := lt_entry_of_outer' v (dr.redK v (fc.tlIdx j)) I.lv2
          (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
          hj2 hq hO
        exact Or.inr (Or.inr ⟨j, (fc.mem_tail).mpr
          (Or.inr ((mem_tpre).mpr ⟨q, le_of_lt hlt, rfl⟩))⟩)
      · have h := (rail_agree (dr := dr) ad.V.oa i).1
        have hw' : w ∈ (I.qPath (dr.railPos (rIdx ad.V.oa i))).toSubgraph.verts ∩
            (outerLast I).verts := by
          rw [h]; exact ⟨(mem_pair_verts).mpr (Or.inl hw), hO⟩
        exact Or.inr (Or.inl ⟨i, (mem_fanRail).mpr hw'.1⟩)
      · have h := (rail_agree (dr := dr) ad.V.oa i).1
        have hw' : w ∈ (I.qPath (dr.railPos (rIdx ad.V.oa i))).toSubgraph.verts ∩
            (outerLast I).verts := by
          rw [h]; exact ⟨(mem_pair_verts).mpr (Or.inr hw), hO⟩
        exact Or.inr (Or.inl ⟨i, (mem_fanRail).mpr hw'.1⟩)
  · ext e
    constructor
    · rintro ⟨⟨hm, hH⟩, hO⟩
      refine ⟨(mem_rayUnion_edges).mpr ?_, hO⟩
      rcases hH with hs | ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, rfl⟩
      · rcases hs with ha | ⟨h, -, h1, -⟩
        · refine ⟨_, (ad.mem_used fc).mpr (Or.inl rfl), ?_⟩
          rw [allRadials_blueRay, ← ad.blue_ray]
          exact ad.armE_outer ha hO
        · exact absurd hO (edge_off_last h (Or.inl (fc.A_region h1)))
      · have h := (rail_agree (dr := dr) ad.V.oa i).2
        have he : e ∈ (unionPaths [I.cyl.allRadials (I.redRay (dr.fanRailRed ad.V.oa i)),
            I.cyl.allRadials (I.blueRay (dr.fanRailBlue ad.V.oa i))]).edges ∩
            (outerLast I).edges := by
          rw [← h]; exact ⟨(mem_fanRail_edges).mp hi, hO⟩
        rcases (mem_pair_edges).mp he.1 with h' | h'
        · exact ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), h'⟩
        · exact ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))), h'⟩
      · rcases (fc.mem_tail_edges).mp hj with h | h
        · obtain ⟨h', h1, -⟩ := Path.edge_ends_in (fc.tl_path j) h
          exact absurd hO (edge_off_last h' (Or.inl (fc.tl_region h1)))
        · obtain ⟨q, -, hql, rfl⟩ := (mem_tpre_edges).mp h
          refine ⟨_, (ad.mem_used fc).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), ?_⟩
          have e : dr.rray v (fc.tlIdx j) = I.cyl.red (I.redLeg v.1 (fc.tlIdx j)) :=
            redK_ray _ _
          rw [allRadials_redRay, ← e]
          exact List.getElem_mem _
      · obtain ⟨h, -, a, ha, hJ⟩ := fc.att_spec j
        have har := fc.A_region (fc.S_sub ha)
        refine absurd hO (edge_off_last (dr := dr) h ?_)
        rcases hJ with ⟨h1, -⟩ | ⟨-, h2⟩
        · left; rw [h1]; exact har
        · right; rw [h2]; exact har
    · rintro ⟨hU, hO⟩
      obtain ⟨hm, -⟩ := outer_edge_ends hO
      refine ⟨⟨hm, ?_⟩, hO⟩
      obtain ⟨r, hr, he⟩ := (mem_rayUnion_edges).mp hU
      rcases (ad.mem_used fc).mp hr with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [allRadials_blueRay, ← ad.blue_ray] at he
        exact Or.inl (Or.inl (ad.blueE_outer he hO))
      · have e' : dr.rray v (fc.tlIdx j) = I.cyl.red (I.redLeg v.1 (fc.tlIdx j)) :=
          redK_ray _ _
        rw [allRadials_redRay, ← e'] at he
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp he
        have hlt := edge_lt_entry_of_outer v (dr.redK v (fc.tlIdx j)) I.lv2
          (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
          hj2 hq hO
        exact Or.inr (Or.inr (Or.inl ⟨j, (fc.mem_tail_edges).mpr
          (Or.inr ((mem_tpre_edges).mpr ⟨q, by unfold e2; wr_omega, hq, rfl⟩))⟩))
      · have h := (rail_agree (dr := dr) ad.V.oa i).2
        have he' : e ∈ (I.qPath (dr.railPos (rIdx ad.V.oa i))).toSubgraph.edges ∩
            (outerLast I).edges := by
          rw [h]; exact ⟨(mem_pair_edges).mpr (Or.inl he), hO⟩
        exact Or.inr (Or.inl ⟨i, (mem_fanRail_edges).mpr he'.1⟩)
      · have h := (rail_agree (dr := dr) ad.V.oa i).2
        have he' : e ∈ (I.qPath (dr.railPos (rIdx ad.V.oa i))).toSubgraph.edges ∩
            (outerLast I).edges := by
          rw [h]; exact ⟨(mem_pair_edges).mpr (Or.inr he), hO⟩
        exact Or.inr (Or.inl ⟨i, (mem_fanRail_edges).mpr he'.1⟩)

/-! ## The witness -/

/-- **The fan witness of side `v`**, from an arm of the other gap `o` and the
cut of the fan of `v` at `z`. -/
noncomputable def fanW : FanWitness I.S I.cyl B x where
  hx_even := I.hx_even
  rails := dr.fanRail ad.V.oa
  railRed := dr.fanRailRed ad.V.oa
  railBlue := dr.fanRailBlue ad.V.oa
  hrail_path := fanRail_path ad.V.oa
  hrail_ends := fanRail_ends ad.V.oa
  hrail_proper := fanRail_proper ad.V.oa
  hrail_disj := fanRail_disj ad.V.oa
  srcSet := ad.armF ∪ fc.A
  srcEdges := ad.srcE fc
  blueIdx := I.blueLeg ad.V.oa.1 ⟨0, I.x_pos⟩
  hsrc_sub w hw := by
    rcases Finset.mem_union.mp hw with h | h
    · exact ad.armF_lt h
    · exact dr.pic.regionV_lt (fc.A_region h)
  hsrcE e he := ad.srcE_ends fc he
  hsrc_conn := ad.src_conn fc
  hblue_mem := Finset.mem_union_left _ ad.blue_mem_armF
  hsrc_sites w hw hs := by
    rcases Finset.mem_union.mp hw with h | h
    · exact ad.arm_site h hs
    · exact absurd hs fun hs => dr.pic.site_not_regionV I.cyl.hCyl (m := 2 * x)
        (by have := I.x_pos; wr_omega) (by wr_omega) (fc.A_region h) hs
  hsrc_off_rails i w hw hs := by
    have hr := (mem_fanRail).mp hw
    rcases Finset.mem_union.mp hs with h | h
    · exact ad.arm_off_rail h _ hr
    · exact rail_off_region hr (fc.A_region h)
  tails := fc.tail
  tailRed j := I.redLeg v.1 (fc.tlIdx j)
  attach := fc.att
  htail_path := fc.tail_path
  htail_end := fc.tail_last
  htail_sites _ _ hw hs := fc.tail_site hw hs
  htail_disj := fc.tail_disj
  htail_off_src _ _ hw := ad.tail_off_src fc hw
  htail_off_rails _ _ := Set.disjoint_left.mpr fun _ hr ht =>
    fc.tail_off_rail ht _ ((mem_fanRail).mp hr)
  hattach j := by
    obtain ⟨h, -, a, ha, hJ⟩ := fc.att_spec j
    exact ⟨h, a, Finset.mem_union_right _ (fc.S_sub ha), by rw [fc.tail_first]; exact hJ⟩
  onDiscarded := dr.disc ad.V.oa
  hblue_disc := disc_blue_end ad.V.oa
  htail_cont _ := not_disc_redLeg ad.hoa.symm _
  hrail_red_disc := disc_rail ad.V.oa
  hcross_disc_blue r hr i hi := cross_disc ad.V.oa r hr i hi
  hcross_cont_blue b r hb _ hr i hi := cross_cont ad.V.oa b r hb hr i hi
  usedRays := ad.used fc
  hused_blue := (ad.mem_used fc).mpr (Or.inl rfl)
  hused_tail j := (ad.mem_used fc).mpr (Or.inr (Or.inl ⟨j, rfl⟩))
  hused_rail_r i := (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  hused_rail_b i := (ad.mem_used fc).mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  hunion_agree _ := ad.fan_agree fc

end ArmData

/-! ## The fan clause of the witness -/

/-- The opening other than `toOp c` is `toOp c.rev`. -/
theorem eq_toOp_rev {c : Fin 2} {o : Fin BandKind.planar.openings} (h : o ≠ toOp c) :
    o = toOp c.rev := by
  have h1 : o.1 ≠ c.1 := fun e => h (Fin.ext e)
  have h2 : o.1 < 2 := o.2
  have h3 := c.2
  apply Fin.ext
  show o.1 = c.rev.1
  rw [Fin.val_rev]
  wr_omega

/-- A middle path misses the vortex cells. -/
theorem rail_off_hole {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side) {i : Fin x} {w : ℕ}
    (hr : w ∈ (I.qPath (dr.railPos i)).verts) (o : Fin BandKind.planar.openings) :
    w ∉ (bc.hole o).verts := by
  intro h
  rcases (bc.hole_verts o w).mp h with ⟨hi, -⟩ | ⟨hreg, -⟩
  · exact rail_off_inside hr o ((dr.pic.core_sub o).2.2.1 w hi)
  · exact rail_off_region hr hreg

/-- A middle path misses the legs. -/
theorem rail_off_outLeg {i : Fin x} {w : ℕ} (hr : w ∈ (I.qPath (dr.railPos i)).verts)
    (c : Fin 2) (idx : Fin x) : w ∉ (dr.outLeg c idx).verts := by
  intro h
  obtain ⟨j, hj, e⟩ := (leg_verts (dr := dr)).mp h
  exact rail_off_gap hr (toOp c) _
    (le_of_lt (lt_of_le_of_lt hj (dr.pic.join_lt_cut _ _).1)) e.symm

/-- **The paths of a fan separate the gaps**: each path crosses every pair of society vertices
with one society vertex in each gap of the planar family, since its ends are the ends of a path of
the family. -/
theorem fanRail_sep (o : Fin BandKind.planar.openings) (i : Fin x) {a b : ℕ}
    (ha : SiteInGap I.cyl x I.π dr.famF 0 a) (hb : SiteInGap I.cyl x I.π dr.famF 1 b) :
    Crosses I.S.sites a b (dr.fanRail o i).first (dr.fanRail o i).last := by
  have hF : dr.railPos (rIdx o i) ∈ dr.famF := mem_famF.mpr ⟨_, rfl⟩
  have r0 : ∀ r, RedInGap x dr.famF 0 r → x + (dr.railPos (rIdx o i)).1 < r := fun r h => by
    unfold RedInGap at h; rw [ite_eq_left rfl] at h; exact h _ hF
  have r1 : ∀ r, RedInGap x dr.famF 1 r → r < x + (dr.railPos (rIdx o i)).1 := fun r h => by
    unfold RedInGap at h; rw [ite_eq_right (by decide)] at h; exact h _ hF
  have b0 : ∀ j, BlueInGap x I.π dr.famF 0 j → j < x + (I.π (dr.railPos (rIdx o i))).1 :=
    fun j h => by unfold BlueInGap at h; rw [ite_eq_left rfl] at h; exact h _ hF
  have b1 : ∀ j, BlueInGap x I.π dr.famF 1 j → x + (I.π (dr.railPos (rIdx o i))).1 < j :=
    fun j h => by unfold BlueInGap at h; rw [ite_eq_right (by decide)] at h; exact h _ hF
  rw [(fanRail_ends o i).1, (fanRail_ends o i).2]
  obtain ⟨h1, hx, ⟨c, hc⟩⟩ := idx_facts (I := I)
  have hud := I.u_def; have htd := I.t_def
  have hπ := (I.π (dr.railPos (rIdx o i))).2
  have hs := (dr.railPos (rIdx o i)).2
  rcases ha with ⟨r, rfl, hr⟩ | ⟨j, rfl, hj⟩ <;> rcases hb with ⟨r', rfl, hr'⟩ | ⟨j', rfl, hj'⟩
  · have := r0 _ hr; have := r1 _ hr'; have := r.2; have := r'.2
    simp only [I.red_first, I.blue_first]
    refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
      (by simp only [fanRailRed]; wr_omega) ?_
    simp only [fanRailBlue, fanRailRed]
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · have := r0 _ hr; have := b1 _ hj'; have := r.2; have := j'.2
    simp only [I.red_first, I.blue_first]
    refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
      (by simp only [fanRailRed]; wr_omega) ?_
    simp only [fanRailBlue, fanRailRed]
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · have := b0 _ hj; have := r1 _ hr'; have := j.2; have := r'.2
    simp only [I.red_first, I.blue_first]
    refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
      (by simp only [fanRailRed]; wr_omega) ?_
    simp only [fanRailBlue, fanRailRed]
    unfold CyclicBetween
    split_ifs <;> wr_omega
  · have := b0 _ hj; have := b1 _ hj'; have := j.2; have := j'.2
    simp only [I.red_first, I.blue_first]
    refine crosses_pos (by wr_omega) (by wr_omega) (by simp only [fanRailBlue]; wr_omega)
      (by simp only [fanRailRed]; wr_omega) ?_
    simp only [fanRailBlue, fanRailRed]
    unfold CyclicBetween
    split_ifs <;> wr_omega

/-- **The fan clause of the witness of side `c`**, for an arm of the other gap
and the cut of the fan of side `c` at `z`. The side of the assignment gives `A` no side, and gives
the other vertices of side `c` their side before the fans. -/
theorem fan_clause {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side) {sp : dr.Sep} {c : Fin 2}
    (ad : ArmData sp (toOp c)) (fc : FanCut sp (toOp c) ad.z)
    (hside : ∀ w, side w = some (toOp c) → w ∉ fc.A ∧ preSide sp w = some (toOp c)) :
    Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c))
      (contC bc c) (contC bc 0 ∪ contC bc 1) := by
  refine Or.inr ⟨ad.fanW fc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := blue_gap (dr := dr) c.rev ⟨0, by have := I.x_ge; wr_omega⟩
    rw [← eq_toOp_rev ad.hoa] at h
    exact h
  · intro i
    rw [Set.disjoint_left]
    intro w hw hc
    have hr : w ∈ (I.qPath (dr.railPos (rIdx ad.V.oa i))).verts := (mem_fanRail).mp hw
    rcases hc with hc | hc <;> rcases hc with hc | ⟨idx, hc⟩
    · exact rail_off_hole bc hr _ hc
    · exact rail_off_outLeg hr _ idx hc
    · exact rail_off_hole bc hr _ hc
    · exact rail_off_outLeg hr _ idx hc
  · rw [Set.disjoint_left]
    intro w hs hc
    change w ∈ ad.armF ∪ fc.A at hs
    rcases hc with hc | ⟨idx, hc⟩
    · rcases (bc.hole_verts _ w).mp hc with ⟨hi, hr⟩ | ⟨hreg, -, hsd⟩
      · rcases Finset.mem_union.mp hs with h | h
        · exact ad.arm_off_core h ((dr.pic.core_sub _).2.2.1 w hi) hr
        · exact hr (fc.A_region h)
      · obtain ⟨hA, hp⟩ := hside w hsd
        apply hA
        rcases Finset.mem_union.mp hs with h | h
        · rw [ad.arm_side h hreg hp]
          exact fc.z_mem
        · exact h
    · rcases Finset.mem_union.mp hs with h | h
      · exact ad.arm_off_leg h _ hc
      · exact leg_not_regionV hc (fc.A_region h)
  · intro idx
    exact not_disc_redLeg ad.hoa.symm _
  · intro idx
    exact not_disc_blueLeg ad.hoa.symm _
  · intro idx i
    exact blueLeg_ne_rail (toOp c) ad.V.oa _ i
  · intro idx i
    exact redLeg_ne_rail (toOp c) ad.V.oa _ i
  · exact fun i₁ i₂ => fanRail_planar ad.V.oa i₁ i₂
  · exact fun i a b ha hb => fanRail_sep ad.V.oa i ha hb

end Drawn

end SplitInput

end

end MinorDecomp
