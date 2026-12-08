module

public import MinorDecomp.Nest.Lemma108Child
import MinorDecomp.Wram.FastArithHook

/-!
# The legs of the gap radial paths

Lemma 10.8 extends disjoint child subgraphs, supported on the closed inner graph
of the last child cycle and on the prefixes of the selected child radial paths, by the original
legs. This file collects what the proof uses about the legs, for the children of an assignment at
level `2x`:

* `gray o k`: the radial path of the gap radial path `k` of opening `o`.
* `leg_verts`: the vertices of a leg are those of its radial path up to the last vertex of the leg
  on `D_{3x+2}`, so a leg lies on its radial path (`leg_sub_gray`).
* A leg stays outside the outstanding graph and the closed level-`3x` insides (`leg_off`), and
  outside the region at level `2x` (`leg_not_regionV`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-- The levels of the children: `2x + x = 3x`. -/
theorem two_x_add (x : ℕ) : 2 * x + x = 3 * x := by wr_omega

variable (dr) in
/-- The radial path of the gap radial path `k` of opening `o`. -/
noncomputable def gray (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) : Path :=
  I.rotRay dr.pc.shift (dr.pc.gap o k)

theorem gray_path (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    (dr.gray o k).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} :=
  dr.ray_path _

theorem gray_disj {o o' : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)}
    {k' : Fin (dr.pc.nG o')} (h : dr.pc.gap o k ≠ dr.pc.gap o' k') {v : ℕ}
    (hv : v ∈ (dr.gray o k).verts) : v ∉ (dr.gray o' k').verts :=
  dr.rays_disj h hv

theorem cut_lt_gray (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    dr.pic.cut o k < (dr.gray o k).verts.length :=
  dr.cut_lt o k

/-- The last vertex of a leg on `D_{3x+2}` comes before the first vertex on any cycle `D_{i+1}`
with `i ≤ 3x - 1`. -/
theorem join_lt_entry (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    {i : Fin (3 * x + 2)} (hi : i.1 ≤ 3 * x - 1) : dr.pic.join o k < dr.pic.entry o k i := by
  by_contra hle
  push Not at hle
  have hjc := (dr.pic.join_lt_cut o k).1
  have hin := (dr.pic.entry_spec o k i).2.2.2 (dr.pic.join o k) hle (le_of_lt hjc)
  have hD := (dr.pic.join_last o k).1
  exact dr.pic.not_Dcyc_of_lt (i := i) (j := ⟨3 * x + 1, by wr_omega⟩)
    (show i.1 < 3 * x + 1 by wr_omega) hin hD

theorem leg_verts {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)} {v : ℕ} :
    v ∈ (dr.pic.leg o k).verts ↔
      ∃ j ≤ dr.pic.join o k, (dr.gray o k).verts.getD j 0 = v := by
  have hjc := (dr.pic.join_lt_cut o k).1
  have hlt : dr.pic.cut o k < (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.length :=
    dr.cut_lt o k
  unfold BandPicture.leg
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)]
  constructor
  · rintro ⟨q, -, hq, hql, rfl⟩
    exact ⟨q, hq, List.getD_eq_getElem _ _ hql⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Nat.zero_le _, hj, by wr_omega, (List.getD_eq_getElem _ _ _).symm⟩

/-- A leg vertex is outside the outstanding graph and the closed level-`3x` insides. -/
theorem leg_off {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)} {v : ℕ}
    (hv : v ∈ (dr.pic.leg o k).verts) {i : Fin (3 * x + 2)} (hi : i.1 ≤ 3 * x - 1) :
    v ∉ dr.pic.Vout ∧ ∀ o', v ∉ (dr.pic.inside o' i).verts := by
  obtain ⟨j, hj, rfl⟩ := (leg_verts (dr := dr)).mp hv
  exact (dr.pic.entry_spec o k i).2.2.1 j (lt_of_le_of_lt hj (join_lt_entry o k hi))

/-- A leg misses the region at level `2x`. -/
theorem leg_not_regionV {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)} {v : ℕ}
    (hv : v ∈ (dr.pic.leg o k).verts) : v ∉ dr.pic.regionV (2 * x) := by
  intro h
  have hl : I.lv2.1 ≤ 3 * x - 1 := by simp only [lv2]; wr_omega
  rcases (mem_regionV_2x).mp h with hV | ⟨o', h'⟩
  · exact (leg_off hv hl).1 hV
  · exact (leg_off hv hl).2 o' h'

theorem leg_sub_gray {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)} {v : ℕ}
    (hv : v ∈ (dr.pic.leg o k).verts) : v ∈ (dr.gray o k).verts := by
  obtain ⟨j, hj, rfl⟩ := (leg_verts (dr := dr)).mp hv
  have hjc := (dr.pic.join_lt_cut o k).1
  have hlt := cut_lt_gray (dr := dr) o k
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

variable {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
  (bc : BandChildren dr.pic (2 * x) x (two_x_add x) I.x_pos Z₂ side)

end Drawn

end SplitInput

end

end MinorDecomp
