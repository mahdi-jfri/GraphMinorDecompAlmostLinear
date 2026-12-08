module

public import MinorDecomp.Nest.Lemma108Guard
import MinorDecomp.Wram.FastArithHook

/-!
# The arm of a fan in Lemma 10.8

When a guard touches the side network `J_v` of side `v`, the proof traces the
guard from its end in the opposite gap and stops at its first vertex `z` in `J_v`. Here `J_v` is
the set of vertices reached from the boundary cycle `D_x` of `v` (`ReachX`). This file proves what
the proof uses about the segment before `z`.

* `GView.add_entry_le`, `GView.entry_le`: a vertex of the path in the region at level `i + 1` lies
  between the two radial path prefixes up to their entries at level `i`.
* `ArmData`: a specified additional path from the opposite gap that touches `J_v`, with its first
  hit `zpos`.
* Up to `z`, the path meets the closed insides of `v` only in the region at level `x`
  (`inside_reg`), has no side `v` before the fans (`preSide_ne`), misses the prefixes of the gap
  radial paths of `v` before their entry at level `x - 1` (`ne_gap_v`), and from its entry at level
  `x` on it misses the outer graph `O_{t-1}` (`off_outer`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

/-- The level `x` of the cycle `D_{x+1}`. -/
def lx1 (I : SplitInput p B x M) : Fin (3 * x + 2) := ⟨x, by have := I.x_pos; wr_omega⟩

theorem lvx_lt_lx1 : I.lvx < I.lx1 := by
  show x - 1 < x
  have := I.x_pos
  wr_omega

theorem lx1_le_lv2 : I.lx1 ≤ I.lv2 := by
  show x ≤ 2 * x - 1
  have := I.x_pos
  wr_omega

namespace Drawn

variable {dr : I.Drawn D}

/-! ## Gap radial paths and cycles -/

/-- A gap radial path meets the cycle `C_{g+i+1}` at its entry index at level `i`. -/
theorem entry_ring (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    (i : Fin (3 * x + 2)) :
    (dr.gray o k).verts.getD (dr.pic.entry o k i) 0 ∈
      (I.cyl.C ⟨dr.pic.g + i.1 + 1, by
        have := dr.pic.g_lt; have := i.2; have := I.t_def; wr_omega⟩).verts := by
  obtain ⟨hc, hD, -⟩ := dr.pic.entry_spec o k i
  exact ((dr.pic.contacts o k i).1 _ hc).mp hD

theorem entry_lt_len (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    (i : Fin (3 * x + 2)) : dr.pic.entry o k i < (dr.gray o k).verts.length :=
  lt_of_le_of_lt (dr.pic.entry_spec o k i).1 (dr.cut_lt o k)

/-- A gap radial path in the outer graph of a cycle beyond `C_{g+i+1}` is before its entry at level
`i`. -/
theorem lt_entry_of_outer (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o))
    (i : Fin (3 * x + 2)) {j : Fin I.t} (hj : dr.pic.g + i.1 + 1 < j.1) {q : ℕ}
    (hq : q < (dr.gray o k).verts.length)
    (hO : (dr.gray o k).verts[q] ∈
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).verts) :
    q < dr.pic.entry o k i := by
  by_contra hle
  push Not at hle
  have hlt := entry_lt_len o k i
  have hc := entry_ring o k i
  rw [List.getD_eq_getElem _ _ hlt] at hc
  exact (TracedMap.ray_off_outer I.cyl.hCyl (I.rotRay_isRays dr.pc.shift) (dr.pc.gap o k)
    (k := ⟨dr.pic.g + i.1 + 1, by have := dr.pic.g_lt; have := i.2; have := I.t_def; wr_omega⟩)
    (j := j) hj hlt hc).1 q hq hle hO

/-- An edge of an outer graph joins two vertices of it. -/
theorem outer_edge_ends {j : Fin I.t} {e : ℕ}
    (he : e ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).edges) :
    ∃ h : e < I.S.graph.m,
      (I.S.graph.edge ⟨e, h⟩).1 ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).verts ∧
      (I.S.graph.edge ⟨e, h⟩).2 ∈
        (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j).verts := by
  obtain ⟨-, hsub, -⟩ := I.cyl.T.inner_outer_partition I.cyl.hR I.cyl.hCyl I.cyl.arcChoice
    (I.cyl.T.fullTrace_isCycle I.cyl.hR (I.cyl.hN.grounded j) (I.cyl.hN.avoids_center j))
    (I.cyl.hN.separates j)
  exact hsub.2 e he

/-- A vertex of `preSide` `o` is in the annulus of `o` or reached from its boundary cycle `D_x`. -/
theorem preSide_some (sp : dr.Sep) {o : Fin BandKind.planar.openings} {w : ℕ}
    (h : preSide sp w = some o) : dr.Annulus o w ∨ ReachX sp o w := by
  classical
  by_cases ha : ∃ o', dr.Annulus o' w
  · obtain ⟨o', ho'⟩ := ha
    rw [preSide_annulus sp ho'] at h
    cases h
    exact Or.inl ho'
  · have e : preSide sp w = levelSide sp w := by
      unfold preSide
      simp only [ha, ↓reduceDIte]
    rw [e] at h
    exact Or.inr (levelSide_some sp h)

namespace GView

variable (V : dr.GView)

theorem getD_inj {j j' : ℕ} (hj : j < V.gp.verts.length) (hj' : j' < V.gp.verts.length)
    (h : V.gp.verts.getD j 0 = V.gp.verts.getD j' 0) : j = j' := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact (List.Nodup.getElem_inj_iff V.path.2.1).mp h

theorem getD_mem {j : ℕ} (hj : j < V.gp.verts.length) : V.gp.verts.getD j 0 ∈ V.gp.verts := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem pre_getD {m : ℕ} (hm : m ≤ dr.fc (dr.pc.gap V.oa V.ka)) :
    m < V.gp.verts.length ∧
      V.gp.verts.getD m 0 = (dr.gray V.oa V.ka).verts.getD m 0 := by
  obtain ⟨h, e⟩ := V.pre m hm
  refine ⟨h, ?_⟩
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _
    (show m < (dr.gray V.oa V.ka).verts.length from lt_of_le_of_lt hm (dr.fc_lt _))]
  exact e

theorem suf_getD {m : ℕ} (hm : m ≤ dr.fc (dr.pc.gap V.ob V.kb)) :
    m < V.gp.verts.length ∧
      V.gp.verts.getD (V.gp.verts.length - 1 - m) 0 = (dr.gray V.ob V.kb).verts.getD m 0 := by
  obtain ⟨h, e⟩ := V.suf m hm
  refine ⟨h, ?_⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _
    (show m < (dr.gray V.ob V.kb).verts.length from lt_of_le_of_lt hm (dr.fc_lt _))]
  exact e

theorem gray_eq {o o' : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)}
    {k' : Fin (dr.pc.nG o')} (h : dr.pc.gap o k = dr.pc.gap o' k') :
    dr.gray o k = dr.gray o' k' := by
  unfold gray
  rw [h]

/-- **A vertex of the path in the region at level `i + 1` comes before the reversed prefix of the
second radial path up to its entry at level `i`**: that prefix misses the region. -/
theorem add_entry_le {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)}
    (hk : dr.pc.gap o k = dr.pc.gap V.ob V.kb) {i : Fin (3 * x + 2)} {j : ℕ}
    (hj : j < V.gp.verts.length) (hreg : V.gp.verts.getD j 0 ∈ dr.pic.regionV (i.1 + 1)) :
    j + dr.pic.entry o k i ≤ V.gp.verts.length - 1 := by
  by_contra hlt
  push Not at hlt
  have hec := (dr.pic.entry_spec o k i).1
  have hcf := cut_lt_fc (dr := dr) o k
  rw [hk] at hcf
  obtain ⟨-, e⟩ := V.suf_getD (m := V.gp.verts.length - 1 - j) (by wr_omega)
  have hjm : V.gp.verts.length - 1 - (V.gp.verts.length - 1 - j) = j := by wr_omega
  rw [hjm, ← gray_eq hk] at e
  rw [e] at hreg
  have := (dr.pic.ray_regionV (k := k) (show V.gp.verts.length - 1 - j ≤ dr.pic.cut o k by wr_omega)
    hreg).1
  wr_omega

/-- **A vertex of the path in the region at level `i + 1` comes after the prefix of the first radial
path up to its entry at level `i`.** -/
theorem entry_le {o : Fin BandKind.planar.openings} {k : Fin (dr.pc.nG o)}
    (hk : dr.pc.gap o k = dr.pc.gap V.oa V.ka) {i : Fin (3 * x + 2)} {j : ℕ}
    (hreg : V.gp.verts.getD j 0 ∈ dr.pic.regionV (i.1 + 1)) : dr.pic.entry o k i ≤ j := by
  by_contra hlt
  push Not at hlt
  have hec := (dr.pic.entry_spec o k i).1
  have hcf := cut_lt_fc (dr := dr) o k
  rw [hk] at hcf
  obtain ⟨-, e⟩ := V.pre_getD (m := j) (by wr_omega)
  rw [← gray_eq hk] at e
  rw [e] at hreg
  have := (dr.pic.ray_regionV (k := k) (show j ≤ dr.pic.cut o k by wr_omega) hreg).1
  wr_omega

/-- The path agrees with its two radial paths outside the restriction cycle, in the form of
`off_pair`. -/
theorem agree' : ∀ w ∈ V.gp.toSubgraph.verts,
    w ∈ (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cropC).verts →
    w ∈ (I.rotRay dr.pc.shift (dr.pc.gap V.oa V.ka)).verts ∨
      w ∈ (I.rotRay dr.pc.shift (dr.pc.gap V.ob V.kb)).verts :=
  fun w hw hO => V.agree w hw hO

end GView

/-! ## A guard that touches the side network -/

variable (sp : dr.Sep)

/-- **A specified additional path from the opposite gap of side `v` that touches `J_v`**: it
starts on a chosen gap radial path of the other opening, and some vertex of it is reached from the
boundary cycle `D_x` of `v`. -/
structure ArmData (v : Fin BandKind.planar.openings) where
  V : dr.GView
  hoa : V.oa ≠ v
  hit : ∃ j, j < V.gp.verts.length ∧ ReachX sp v (V.gp.verts.getD j 0)

namespace ArmData

variable {sp} {v : Fin BandKind.planar.openings} (ad : ArmData sp v)

open Classical in
/-- The position of the first vertex `z` of the path in `J_v`. -/
noncomputable def zpos : ℕ := Nat.find ad.hit

open Classical in
theorem zpos_spec : ad.zpos < ad.V.gp.verts.length ∧
    ReachX sp v (ad.V.gp.verts.getD ad.zpos 0) :=
  Nat.find_spec ad.hit

open Classical in
theorem not_reach {j : ℕ} (hj : j < ad.zpos) : ¬ ReachX sp v (ad.V.gp.verts.getD j 0) :=
  fun h => Nat.find_min ad.hit hj ⟨by have := ad.zpos_spec.1; wr_omega, h⟩

/-- The first vertex of the path in `J_v`. -/
noncomputable def z : ℕ := ad.V.gp.verts.getD ad.zpos 0

theorem hz : ReachX sp v ad.z := ad.zpos_spec.2

theorem z_regionV : ad.V.gp.verts.getD ad.zpos 0 ∈ dr.pic.regionV x := (reachX_mem sp ad.hz).1

theorem z_regionV' : ad.V.gp.verts.getD ad.zpos 0 ∈ dr.pic.regionV (I.lvx.1 + 1) := by
  rw [lvx_succ]; exact ad.z_regionV

/-- **Up to `z`, the path misses the prefixes of the gap radial paths of `v` before their entry at
level `x - 1`.** A gap radial path of `v` other than the two radial paths of the path misses it up
to the restriction cycle. The first radial path is in the other gap. On the second radial path, that
prefix comes after `z`.
-/
theorem ne_gap_v {j : ℕ} (hj : j ≤ ad.zpos) {k : Fin (dr.pc.nG v)} {m : ℕ}
    (hm : m < dr.pic.entry v k I.lvx) :
    ad.V.gp.verts.getD j 0 ≠ (dr.gray v k).verts.getD m 0 := by
  intro heq
  have hzl := ad.zpos_spec.1
  have hec := (dr.pic.entry_spec v k I.lvx).1
  have hcf := cut_lt_fc (dr := dr) v k
  have hml : m < (dr.gray v k).verts.length := by have := dr.cut_lt v k; unfold gray; wr_omega
  by_cases ha : dr.pc.gap v k = dr.pc.gap ad.V.oa ad.V.ka
  · exact ad.hoa (dr.pic.gap_eq_opening ha).symm
  by_cases hb : dr.pc.gap v k = dr.pc.gap ad.V.ob ad.V.kb
  · have hcf' := hcf
    rw [hb] at hcf'
    obtain ⟨-, e⟩ := ad.V.suf_getD (m := m) (by wr_omega)
    rw [← GView.gray_eq hb, ← heq] at e
    have hjm := ad.V.getD_inj (by wr_omega) (by wr_omega) e
    have h1 := ad.V.add_entry_le hb (i := I.lvx) hzl ad.z_regionV'
    wr_omega
  · have hoff := off_pair (dr := dr) (H := ad.V.gp.toSubgraph) ad.V.agree' ha hb
      (j := m) (by wr_omega)
    apply hoff
    show (dr.gray v k).verts[m]'hml ∈ ad.V.gp.verts
    rw [← List.getD_eq_getElem _ _ hml, ← heq]
    exact ad.V.getD_mem (by wr_omega)

/-- **Up to `z`, a vertex of the path in a closed inside of `v` is in the region at level `x`**: the
guards miss the rectangles, so such a vertex is outstanding, or on the second radial path of the
path inside `D_x`, or in the closed level-`1` inside. -/
theorem inside_reg {j : ℕ} (hj : j ≤ ad.zpos) {i : Fin (3 * x + 2)}
    (hin : ad.V.gp.verts.getD j 0 ∈ (dr.pic.inside v i).verts) :
    ad.V.gp.verts.getD j 0 ∈ dr.pic.regionV x := by
  have hzl := ad.zpos_spec.1
  rcases ad.V.meets v i _ (ad.V.getD_mem (by wr_omega)) hin with hV | ⟨k, hk, ⟨m, hmc, hm⟩ | h0⟩
  · exact (dr.mem_regionV_x).mpr (Or.inl hV)
  swap
  · exact (dr.mem_regionV_x).mpr (Or.inr ⟨v, dr.pic.inside_le (Nat.zero_le I.lvx.1) h0⟩)
  rcases hk with ha | hb
  · exact absurd (dr.pic.gap_eq_opening ha).symm ad.hoa
  · by_cases hme : dr.pic.entry v k I.lvx ≤ m
    · rw [← hm]
      exact (dr.mem_regionV_x).mpr
        (Or.inr ⟨v, (dr.pic.entry_spec v k I.lvx).2.2.2 m hme hmc⟩)
    · exact absurd hm.symm (ad.ne_gap_v hj (by wr_omega))

/-- **Before `z`, the path has no side `v` before the fans.** -/
theorem preSide_ne {j : ℕ} (hj : j < ad.zpos) :
    preSide sp (ad.V.gp.verts.getD j 0) ≠ some v := by
  intro h
  rcases preSide_some sp h with ha | hr
  · exact ha.2 (ad.inside_reg (le_of_lt hj) ha.1)
  · exact ad.not_reach hj hr

/-- The entry of the first radial path at level `x` comes before `z`. -/
theorem s_lt_zpos : dr.pic.entry ad.V.oa ad.V.ka I.lx1 < ad.zpos := by
  have h1 := ad.V.entry_le (o := ad.V.oa) (k := ad.V.ka) rfl (i := I.lvx) ad.z_regionV'
  have h2 := dr.pic.entry_lt (o := ad.V.oa) (k := ad.V.ka) (lvx_lt_lx1 (I := I))
  wr_omega

/-- **From the entry of its first radial path at level `x` up to `z`, the path misses `O_{t-1}`**.
Outside the restriction cycle it is on its two radial paths. The first radial path is off `O_{t-1}`
from its entry at level `x` on. On the second radial path, its part in `O_{t-1}` comes after `z`. -/
theorem off_outer {j : ℕ} (h1 : dr.pic.entry ad.V.oa ad.V.ka I.lx1 ≤ j) (h2 : j ≤ ad.zpos) :
    ad.V.gp.verts.getD j 0 ∉
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN ⟨I.t - 2, by
        have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩).verts := by
  intro hO
  have hzl := ad.zpos_spec.1
  have hgt := dr.pic.g_lt
  have hx := I.x_pos
  have ht := I.t_def
  have hO' := (TracedMap.ringOuter_anti I.cyl.arcChoice I.cyl.hN (i := I.cropC)
    (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
    (by show 6 * I.u + 13 ≤ I.t - 2; have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega)).1 hO
  rcases ad.V.agree _ (ad.V.getD_mem (by wr_omega)) hO' with ha | hb
  · obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp ha
    rw [← hqe] at hO
    have hqs := lt_entry_of_outer ad.V.oa ad.V.ka I.lx1 (j := ⟨I.t - 2, by
      have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
      (by show dr.pic.g + x + 1 < I.t - 2; wr_omega) hq hO
    have hec := (dr.pic.entry_spec ad.V.oa ad.V.ka I.lx1).1
    have hcf := cut_lt_fc (dr := dr) ad.V.oa ad.V.ka
    obtain ⟨-, e⟩ := ad.V.pre_getD (m := q) (by wr_omega)
    rw [List.getD_eq_getElem _ _ hq, hqe] at e
    have := ad.V.getD_inj (by wr_omega) (by wr_omega) e
    wr_omega
  · obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hb
    rw [← hqe] at hO
    have hqs := lt_entry_of_outer ad.V.ob ad.V.kb I.lvx (j := ⟨I.t - 2, by
      have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
      (by show dr.pic.g + (x - 1) + 1 < I.t - 2; wr_omega) hq hO
    have hec := (dr.pic.entry_spec ad.V.ob ad.V.kb I.lvx).1
    have hcf := cut_lt_fc (dr := dr) ad.V.ob ad.V.kb
    obtain ⟨-, e⟩ := ad.V.suf_getD (m := q) (by wr_omega)
    rw [List.getD_eq_getElem _ _ hq, hqe] at e
    have := ad.V.getD_inj (by wr_omega) (by wr_omega) e
    have h3 := ad.V.add_entry_le (o := ad.V.ob) (k := ad.V.kb) rfl (i := I.lvx) hzl
      ad.z_regionV'
    wr_omega

end ArmData

end Drawn

end SplitInput

end

end MinorDecomp
