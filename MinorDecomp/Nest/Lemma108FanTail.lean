module

public import MinorDecomp.Nest.Lemma108ArmSet
import MinorDecomp.Wram.FastArithHook

/-!
# The tails of a fan in Lemma 10.8

The tails of the fan of side `v`: each tail of the cut `FanCut` runs from a
neighbour of the cut to a red target on `D_{2x}`, and goes on along the red leg of that target
back to the society. The leg before the target lies outside the region at level `2x`, so it meets
the tail only at the target.

* `tpre v i`: the red leg `i` of gap `v` from its target back to its society end.
* `FanCut.tail j`: the tail `j` with its red leg. It is a path (`tail_path`) that meets the
  society only at its red end (`tail_site`), and different tails are disjoint (`tail_disj`).
-/

namespace MinorDecomp

@[expose] public section

/-- A walk inside `s` stays a walk of `G'` when `G'` has every edge of `G` inside `s`. -/
theorem WalkIn.mono_on {G G' : SimpleGraph ℕ} {s : Set ℕ} {a b : ℕ}
    (hG : ∀ u w, u ∈ s → w ∈ s → G.Adj u w → G'.Adj u w) (h : WalkIn G s a b) :
    WalkIn G' s a b := by
  obtain ⟨w, hw⟩ := h
  induction w with
  | nil => exact WalkIn.refl (hw _ (by simp))
  | @cons u u' b' hadj p ih =>
    have hu := hw u (by simp)
    have hu' := hw u' (by simp [p.start_mem_support])
    exact (WalkIn.of_adj (hG _ _ hu hu' hadj) hu hu').trans
      (ih fun y hy => hw y (by simp [hy]))

/-- A path in a subgraph is a path of the graph on any larger vertex set. -/
theorem Path.isPathIn_all {G : Graph} {V V' E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E)
    (hV : V ⊆ V') : P.IsPathIn G V' {e | e < G.m} :=
  ⟨hP.1, hP.2.1, hP.2.2.1, fun v hv => hV (hP.2.2.2.1 v hv), fun i => by
    obtain ⟨h, -, hj⟩ := hP.2.2.2.2 i
    exact ⟨h, h, hj⟩⟩

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-! ## The red legs from the targets -/

theorem e2_lt_len (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.e2 o i < (dr.rray o i).verts.length :=
  lt_of_le_of_lt (e2_le_cut o i) (cut_lt_rray o i)

theorem e2_lt_cut (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.e2 o i < dr.pic.cut o (dr.redK o i) :=
  lt_of_lt_of_le (e2_lt_ex o i) (ex_le_cut o i)

variable (dr) in
/-- The red leg `i` of gap `o` from its red target on `D_{2x}` back to the society. -/
noncomputable def tpre (o : Fin BandKind.planar.openings) (i : Fin x) : Path :=
  ((dr.rray o i).subpath 0 (dr.e2 o i)).reverse

theorem mem_tpre {o : Fin BandKind.planar.openings} {i : Fin x} {w : ℕ} :
    w ∈ (dr.tpre o i).verts ↔ ∃ q ≤ dr.e2 o i, (dr.rray o i).verts.getD q 0 = w := by
  unfold tpre Path.reverse
  simp only [List.mem_reverse]
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (e2_lt_len o i)]
  constructor
  · rintro ⟨q, -, hq, hql, rfl⟩
    exact ⟨q, hq, List.getD_eq_getElem _ _ hql⟩
  · rintro ⟨q, hq, rfl⟩
    have := e2_lt_len (dr := dr) o i
    exact ⟨q, Nat.zero_le _, hq, by wr_omega, (List.getD_eq_getElem _ _ _).symm⟩

theorem mem_tpre_edges {o : Fin BandKind.planar.openings} {i : Fin x} {e : ℕ} :
    e ∈ (dr.tpre o i).edges ↔ ∃ q < dr.e2 o i, ∃ h : q < (dr.rray o i).edges.length,
      (dr.rray o i).edges[q] = e := by
  have hl := (rray_path (dr := dr) o i).2.2.1
  have := e2_lt_len (dr := dr) o i
  unfold tpre Path.reverse
  simp only [List.mem_reverse]
  rw [Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega)]
  constructor
  · rintro ⟨q, -, hq, hql, rfl⟩
    exact ⟨q, hq, hql, rfl⟩
  · rintro ⟨q, hq, hql, rfl⟩
    exact ⟨q, Nat.zero_le _, hq, hql, rfl⟩

theorem tpre_path (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.tpre o i).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  Path.reverse_isPathIn (Path.subpath_isPathIn (rray_path o i) (Nat.zero_le _) (e2_lt_len o i))

theorem tpre_ne (o : Fin BandKind.planar.openings) (i : Fin x) : (dr.tpre o i).verts ≠ [] :=
  (tpre_path o i).1

theorem tpre_first (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.tpre o i).first = dr.tgt o i := by
  unfold tpre
  rw [Path.reverse_first (Path.subpath_isPathIn (rray_path o i) (Nat.zero_le _)
    (e2_lt_len o i)).1, Path.subpath_last (Nat.zero_le _) (e2_lt_len o i)]
  unfold tgt
  rw [List.getD_eq_getElem _ _ (e2_lt_len o i)]

theorem tpre_last (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.tpre o i).last = (I.cyl.red (I.redLeg o.1 i)).first := by
  unfold tpre
  rw [Path.reverse_last (Path.subpath_isPathIn (rray_path o i) (Nat.zero_le _)
    (e2_lt_len o i)).1, Path.subpath_first (Nat.zero_le _) (e2_lt_len o i)]
  have e : dr.rray o i = I.cyl.red (I.redLeg o.1 i) := redK_ray o i
  rw [Path.first_eq_getElem_zero (by rw [← e]; have := e2_lt_len (dr := dr) o i; wr_omega)]
  simp only [e]

/-- The red leg before its target lies outside the region at level `2x`. -/
theorem pre_not_region {o : Fin BandKind.planar.openings} {i : Fin x} {q : ℕ}
    (hq : q < dr.e2 o i) : (dr.rray o i).verts.getD q 0 ∉ dr.pic.regionV (2 * x) := by
  obtain ⟨hV, hI⟩ := (dr.pic.entry_spec o (dr.redK o i) I.lv2).2.2.1 q hq
  intro h
  rcases (mem_regionV_2x).mp h with h | ⟨o', h⟩
  · exact hV h
  · exact hI o' h

/-- The red leg meets the society only at its society end. -/
theorem pre_not_site {o : Fin BandKind.planar.openings} {i : Fin x} {q : ℕ} (h0 : 0 < q)
    (hq : q ≤ dr.e2 o i) : (dr.rray o i).verts.getD q 0 ∉ I.S.sites := by
  have h1 := e2_lt_cut (dr := dr) o i
  have h2 := cut_lt_rray (dr := dr) o i
  exact ray_not_site (dr := dr) _ h0 (show q + 1 < (dr.rray o i).verts.length by wr_omega)

/-- The red leg up to its target misses the other openings and the radial paths of other gaps. -/
theorem pre_mem_ray {o : Fin BandKind.planar.openings} {i : Fin x} {w : ℕ}
    (hw : w ∈ (dr.tpre o i).verts) : w ∈ (dr.rray o i).verts := by
  obtain ⟨q, hq, rfl⟩ := (mem_tpre).mp hw
  exact rray_getD_mem o i (le_trans hq (e2_le_cut o i))

/-! ## The tails -/

namespace FanCut

variable {sp : dr.Sep} {v : Fin BandKind.planar.openings} {z : ℕ} (fc : FanCut sp v z)

/-- The tail `j`: the tail of the cut followed by the red leg of its target. -/
noncomputable def tail (j : Fin (2 * B - 1)) : Path :=
  (fc.tl j).append (dr.tpre v (fc.tlIdx j))

theorem tl_mem {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tl j).verts) :
    w ∈ HV sp v ∧ w ∉ fc.A :=
  (fc.tl_path j).2.2.2.1 w hw

theorem tl_region {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tl j).verts) :
    w ∈ dr.pic.regionV (2 * x) :=
  (fc.tl_mem hw).1.1

theorem tl_join (j : Fin (2 * B - 1)) : (fc.tl j).last = (dr.tpre v (fc.tlIdx j)).first := by
  rw [fc.tl_last, tpre_first]

theorem tl_tpre {j : Fin (2 * B - 1)} {i : Fin x} {w : ℕ} (hw : w ∈ (fc.tl j).verts)
    (hp : w ∈ (dr.tpre v i).verts) : w = dr.tgt v i := by
  obtain ⟨q, hq, rfl⟩ := (mem_tpre).mp hp
  rcases Nat.lt_or_ge q (dr.e2 v i) with h | h
  · exact absurd (fc.tl_region hw) (pre_not_region h)
  · unfold tgt
    rw [show q = dr.e2 v i by wr_omega]

theorem tlIdx_injective : Function.Injective fc.tlIdx := by
  intro j₁ j₂ h
  by_contra hne
  have h1 : (fc.tl j₁).last ∈ (fc.tl j₁).verts :=
    Path.last_mem_verts (fc.tl_path j₁).1
  have h2 : (fc.tl j₂).last ∈ (fc.tl j₂).verts :=
    Path.last_mem_verts (fc.tl_path j₂).1
  rw [fc.tl_last, h, ← fc.tl_last] at h1
  exact Set.disjoint_left.mp (fc.tl_disj j₁ j₂ hne) h1 h2

theorem tail_path (j : Fin (2 * B - 1)) :
    (fc.tail j).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} := by
  refine Path.append_isPathIn (Path.isPathIn_all (fc.tl_path j) (fun w hw => ?_))
    (tpre_path v _) (fc.tl_join j) (fun w hw hp => ?_)
  · exact dr.pic.regionV_lt hw.1.1
  · rw [fc.tl_last]
    exact fc.tl_tpre hw hp

theorem tail_ne (j : Fin (2 * B - 1)) : (fc.tl j).verts ≠ [] := (fc.tl_path j).1

theorem mem_tail {j : Fin (2 * B - 1)} {w : ℕ} :
    w ∈ (fc.tail j).verts ↔ w ∈ (fc.tl j).verts ∨ w ∈ (dr.tpre v (fc.tlIdx j)).verts :=
  Path.mem_append_verts_iff (fc.tail_ne j) (tpre_ne _ _) (fc.tl_join j) w

theorem tail_first (j : Fin (2 * B - 1)) : (fc.tail j).first = (fc.tl j).first :=
  Path.append_first (fc.tail_ne j)

theorem tail_last (j : Fin (2 * B - 1)) :
    (fc.tail j).last = (I.cyl.red (I.redLeg v.1 (fc.tlIdx j))).first := by
  unfold tail
  rw [Path.append_last (fc.tail_ne j) (tpre_ne _ _) (fc.tl_join j), tpre_last]

theorem tail_site {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts)
    (hs : w ∈ I.S.sites) : w = (fc.tail j).last := by
  rw [fc.tail_last]
  rcases (fc.mem_tail).mp hw with h | h
  · exact absurd hs fun hs => dr.pic.site_not_regionV I.cyl.hCyl (m := 2 * x)
      (by have := I.x_pos; wr_omega) (by wr_omega) (fc.tl_region h) hs
  · obtain ⟨q, hq, rfl⟩ := (mem_tpre).mp h
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · have e : dr.rray v (fc.tlIdx j) = I.cyl.red (I.redLeg v.1 (fc.tlIdx j)) := redK_ray _ _
      have hl := e2_lt_len (dr := dr) v (fc.tlIdx j)
      rw [List.getD_eq_getElem _ _ (by wr_omega), ← Path.first_eq_getElem_zero (by wr_omega), e]
    · exact absurd hs (pre_not_site h0 hq)

theorem tail_disj (j₁ j₂ : Fin (2 * B - 1)) (hne : j₁ ≠ j₂) :
    Disjoint {w | w ∈ (fc.tail j₁).verts} {w | w ∈ (fc.tail j₂).verts} := by
  have hi : fc.tlIdx j₁ ≠ fc.tlIdx j₂ := fun h => hne (fc.tlIdx_injective h)
  rw [Set.disjoint_left]
  intro w h1 h2
  rcases (fc.mem_tail).mp h1 with h1 | h1 <;> rcases (fc.mem_tail).mp h2 with h2 | h2
  · exact Set.disjoint_left.mp (fc.tl_disj j₁ j₂ hne) h1 h2
  · have e := fc.tl_tpre h1 h2
    have hT : w ∈ dr.Tg v := (mem_Tg).mpr ⟨_, e.symm⟩
    have hl := fc.tl_tgt j₁ w h1 hT
    rw [fc.tl_last] at hl
    exact hi (tgt_injective v (hl.symm.trans e))
  · have e := fc.tl_tpre h2 h1
    have hT : w ∈ dr.Tg v := (mem_Tg).mpr ⟨_, e.symm⟩
    have hl := fc.tl_tgt j₂ w h2 hT
    rw [fc.tl_last] at hl
    exact hi (tgt_injective v (e.symm.trans hl))
  · exact rray_disj hi (pre_mem_ray h1) (pre_mem_ray h2)

/-- A vertex of a tail outside the region at level `2x` is on the red leg before its target. -/
theorem tail_cases {j : Fin (2 * B - 1)} {w : ℕ} (hw : w ∈ (fc.tail j).verts) :
    w ∈ (fc.tl j).verts ∨ ∃ q ≤ dr.e2 v (fc.tlIdx j), (dr.rray v (fc.tlIdx j)).verts.getD q 0 = w :=
  ((fc.mem_tail).mp hw).imp id (mem_tpre).mp

end FanCut

end Drawn

end SplitInput

end

end MinorDecomp
