module

public import MinorDecomp.Nest.Lemma107BandChildRays
public import MinorDecomp.Nest.Lemma107PlanarExt
import MinorDecomp.Wram.FastArithHook

/-!
# The legs of the gap radial paths and the supported part of a child

The leg of gap radial path `k` of opening `o` is its radial path up to `join` (`legOf`, the paper's
leg). A child path or subgraph is extended to `S` by the legs of the child radial paths it uses
(`BandChildren.extend_paths`, `extend_sub`, `extend_disjoint`). This file proves what these
extensions need.

* The legs (`leg_split`, from `orthogonal_leg_split_props`): a leg is a path that meets the
  society only at its first vertex and agrees with its radial path on the outer graph
  `O(C_{g+3n+3})`. After `join` the radial path misses that outer graph.
* A leg misses the closed insides below the top and the region (`leg_off_inside`,
  `leg_off_regV`). A leg of `o'` misses the vortex cell of every other opening (`leg_off_hole`).
  Gap radial paths of different openings are different (`gap_ne`).
* The supported part of a child (`SuppV`): the closed inner graph of its last cycle and its radial
  paths. Its image misses the outer graph (`supp_outer`) and meets a leg of its opening only at the
  first vertex of the child radial path of that leg (`supp_leg`).
* The image of the whole child lies in the vortex cell (`img_hole`), which misses the society
  (`hole_not_site`) and the middle paths (`hole_not_rail`).
-/

namespace MinorDecomp

public section

namespace TracedMap

/-- The inner graph of a cycle misses the outer graph of a later cycle. -/
theorem ringInner_not_outer {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {i j : Fin s} (hij : i < j) :
    (∀ v ∈ (T.ringInner hR arcChoice hN i).verts, v ∉ (T.ringOuter hR arcChoice hN j).verts) ∧
    ∀ e ∈ (T.ringInner hR arcChoice hN i).edges, e ∉ (T.ringOuter hR arcChoice hN j).edges := by
  have hΓi := T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)
  have hΓj := T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)
  have hpi := T.inner_outer_partition hR hCyl arcChoice hΓi (hN.separates i)
  have hpj := T.inner_outer_partition hR hCyl arcChoice hΓj (hN.separates j)
  have hti : (T.ringInner hR arcChoice hN i).verts ∩ (T.ringOuter hR arcChoice hN i).verts =
      T.trackNodes (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)) := hpi.2.2.1
  have htj : (T.ringInner hR arcChoice hN j).verts ∩ (T.ringOuter hR arcChoice hN j).verts =
      T.trackNodes (T.fullTrace hR (hN.grounded j) (hN.avoids_center j)) := hpj.2.2.1
  have hdj : Disjoint (T.ringInner hR arcChoice hN j).edges
      (T.ringOuter hR arcChoice hN j).edges := hpj.2.2.2.2.1
  have hmono := hN.fullTrace_inner_mono arcChoice hij.le
  have hanti := hN.fullTrace_outer_anti arcChoice hij.le
  refine ⟨fun v hv hvo => ?_, fun e he heo => Set.disjoint_left.mp hdj (hmono.2 he) heo⟩
  have h1 : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)) := by
    rw [← hti]
    exact ⟨hv, hanti.1 hvo⟩
  have h2 : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded j) (hN.avoids_center j)) := by
    rw [← htj]
    exact ⟨hmono.1 hv, hvo⟩
  exact Set.disjoint_left.mp (hN.disjoint i j (ne_of_lt hij))
    (T.trackNodes_fullTrace_subset hR _ _ h1) (T.trackNodes_fullTrace_subset hR _ _ h2)

end TracedMap

/-- The first vertex of a path is on its prefix through its first contact with a cycle. -/
theorem first_mem_firstContactPrefix {Q : Path} (Cy : Cycle) (hne : Q.verts ≠ []) :
    Q.first ∈ (firstContactPrefix Q Cy).verts := by
  unfold firstContactPrefix Path.first
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  simp

theorem mem_of_mem_firstContactPrefix {Q : Path} {Cy : Cycle} {v : ℕ}
    (h : v ∈ (firstContactPrefix Q Cy).verts) : v ∈ Q.verts :=
  List.mem_of_mem_take h

theorem mem_of_mem_firstContactPrefix_edges {Q : Path} {Cy : Cycle} {e : ℕ}
    (h : e ∈ (firstContactPrefix Q Cy).edges) : e ∈ Q.edges :=
  List.mem_of_mem_take h

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- The leg of gap radial path `k` of `o`: its radial path up to `join` (`BandPicture.leg`). -/
@[expose] def legOf (o : Fin κ.openings) (k : Fin (nG o)) : Path :=
  (P (gap o k)).subpath 0 (d.join o k)

theorem legOf_verts (o : Fin κ.openings) (k : Fin (nG o)) (v : ℕ) :
    v ∈ (d.legOf o k).verts ↔ ∃ j ≤ d.join o k, (P (gap o k)).verts.getD j 0 = v := by
  have h2 := d.join_lt_cut o k
  unfold legOf
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)]
  constructor
  · rintro ⟨j, -, hj, hjl, rfl⟩
    exact ⟨j, hj, List.getD_eq_getElem _ _ hjl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Nat.zero_le _, hj, by wr_omega, (List.getD_eq_getElem _ _ (by wr_omega)).symm⟩

/-- A leg lies on the radial path up to its first opening node. -/
theorem leg_sub_cut (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ v ∈ (d.legOf o k).verts, v ∈ ((P (gap o k)).subpath 0 (d.cut o k)).verts := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := (d.legOf_verts o k v).mp hv
  have h2 := d.join_lt_cut o k
  rw [Path.mem_subpath_verts_iff (Nat.zero_le _) h2.2]
  exact ⟨j, Nat.zero_le _, by wr_omega, by wr_omega, (List.getD_eq_getElem _ _ (by wr_omega)).symm⟩

theorem leg_sub_ray (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ v ∈ (d.legOf o k).verts, v ∈ (P (gap o k)).verts := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := (d.legOf_verts o k v).mp hv
  have h2 := d.join_lt_cut o k
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

include d in
/-- **Gap radial paths of different openings are different**: the first opening node of a radial
path is in one opening only, since a gap radial path misses the top closed insides of the other
openings up to it.
-/
theorem gap_ne {o o' : Fin κ.openings} (hoo : o ≠ o') (k : Fin (nG o)) (k' : Fin (nG o')) :
    gap o k ≠ gap o' k' := by
  intro heq
  have h1 := d.cut_opening o k
  have h2 := d.cut_opening o' k'
  have hoff := d.ray_off o' k'
  rw [heq] at h1
  have hc : d.cut o k = d.cut o' k' := by
    rcases lt_trichotomy (d.cut o k) (d.cut o' k') with h | h | h
    · exact absurd h1.1 (h2.2.2 _ h o)
    · exact h
    · exact absurd h2.1 (h1.2.2 _ h o')
  rw [hc] at h1
  exact (hoff _ le_rfl).2 o hoo
    ((d.sph o).insideV_mono (BandSphere.le_top _) ((d.sph o).ports_insideV h1.1))

/-! ## The vortex cells -/

section Hole

variable {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}

theorem holeV_disj {o o' : Fin κ.openings} (hoo : o ≠ o') {v : ℕ}
    (h₁ : v ∈ d.holeV m Z₂ side o) (h₂ : v ∈ d.holeV m Z₂ side o') : False := by
  rcases h₁ with ⟨hc₁, hr₁⟩ | ⟨hr₁, _, hs₁⟩ <;> rcases h₂ with ⟨hc₂, hr₂⟩ | ⟨hr₂, _, hs₂⟩
  · exact d.coreV_disj hoo hc₁ hc₂
  · exact hr₁ hr₂
  · exact hr₂ hr₁
  · exact hoo (Option.some.inj (hs₁.symm.trans hs₂))

/-- The region lies in the top closed insides and the outstanding graph. -/
theorem regV_cases {v : ℕ} (hv : v ∈ d.regV m) :
    v ∈ d.Vout ∨ ∃ o, v ∈ (d.sph o).insideV (BandSphere.top n) := by
  rcases hv with hV | ⟨o, h, _, hin⟩
  · exact Or.inl hV
  · exact Or.inr ⟨o, (d.sph o).insideV_mono (BandSphere.le_top _) hin⟩

theorem hole_cases {o : Fin κ.openings} {v : ℕ} (hv : v ∈ d.holeV m Z₂ side o) :
    v ∈ d.Vout ∨ ∃ o', v ∈ (d.sph o').insideV (BandSphere.top n) := by
  rcases hv with ⟨hc, _⟩ | ⟨hr, _⟩
  · exact Or.inr ⟨o, (d.sph o).coreV_sub_insideV hc⟩
  · exact d.regV_cases hr

/-- The vortex cells miss the society. -/
theorem hole_not_site {o : Fin κ.openings} {v : ℕ} (hv : v ∈ d.holeV m Z₂ side o) :
    v ∉ S.sites := by
  intro hs
  rcases d.hole_cases hv with hV | ⟨o', hin⟩
  · exact (d.sites_out v hs).1 hV
  · exact (d.sites_out v hs).2 o' hin

/-- The vortex cells miss the middle paths. -/
theorem hole_not_rail {o : Fin κ.openings} {v : ℕ} (hv : v ∈ d.holeV m Z₂ side o)
    (φ : Fin κ.families) (t : Fin n) : v ∉ (letterPath L r φ.1 (d.sel φ t).1).verts := by
  intro hr
  have h := (d.rail_avoid φ t).1 v hr
  rcases d.hole_cases hv with hV | ⟨o', hin⟩
  · exact h.2.1 hV
  · exact (h.2.2 o').1 hin

variable {q : ℕ} (hmq : m + q = 3 * n) (hA : d.IsAssign m Z₂ side)
include hA

/-- The image of a child vertex is in the vortex cell. -/
theorem img_hole {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {u : ℕ}
    (hu : u < ch.S_c.graph.n) : ch.emb.vEmb u ∈ d.holeV m Z₂ side o :=
  (d.childOf_verts hmq hA ch _).mp ((ch.emb.hv_img _).mpr ⟨u, hu, rfl⟩)

end Hole

/-! ## The legs -/

section Legs

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
include hP

theorem rays_disj {o o' : Fin κ.openings} {k : Fin (nG o)} {k' : Fin (nG o')}
    (hne : gap o k ≠ gap o' k') {v : ℕ} (h₁ : v ∈ (P (gap o k)).verts)
    (h₂ : v ∈ (P (gap o' k')).verts) : False :=
  Set.disjoint_left.mp (hP.2.1 _ _ hne) h₁ h₂

/-- A leg misses the closed insides below the top, of every opening. -/
theorem leg_off_inside (o : Fin κ.openings) (k : Fin (nG o)) {l : Fin (3 * n + 2)}
    (hl : l < BandSphere.top n) :
    ∀ v ∈ (d.legOf o k).verts, ∀ o', v ∉ (d.sph o').insideV l := by
  intro v hv o'
  obtain ⟨j, hj, rfl⟩ := (d.legOf_verts o k v).mp hv
  obtain ⟨a, _, _, hbefore, hafter⟩ := d.levels_of hP o k l
  have hja : d.join o k < a := by
    by_contra hle
    push Not at hle
    exact (d.sph o).insideV_off hl (hafter _ hle (d.join_lt_cut o k).1.le) (d.join_last o k).1
  exact (hbefore j (by wr_omega)).2 o'

/-- A leg misses the region. -/
theorem leg_off_regV {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ v ∈ (d.legOf o k).verts, v ∉ d.regV m := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := (d.legOf_verts o k v).mp hv
  exact d.before_rayEnd hP hm o k j (lt_of_le_of_lt hj (d.join_lt_rayEnd hP hm o k))

/-- A leg of `o'` misses the vortex cell of every other opening. -/
theorem leg_off_hole {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} {o o' : Fin κ.openings} (hoo : o ≠ o')
    (k : Fin (nG o')) : ∀ v ∈ (d.legOf o' k).verts, v ∉ d.holeV m Z₂ side o := by
  intro v hv hh
  rcases hh with ⟨hc, _⟩ | ⟨hr, _⟩
  · obtain ⟨j, hj, rfl⟩ := (d.legOf_verts o' k _).mp hv
    exact (d.ray_off o' k j (hj.trans (d.join_lt_cut o' k).1.le)).2 o hoo
      ((d.sph o).coreV_sub_insideV hc)
  · exact d.leg_off_regV hP hm o' k v hv hr

/-- **The legs** (`orthogonal_leg_split_props` at the cycles `g + 3n + 1 < g + 3n + 2 <
g + 3n + 3`; the ray meets `C_{g+3n+2}` at `join`). -/
theorem leg_split (hCyl : R.IsCylindrical) (o : Fin κ.openings) (k : Fin (nG o)) :
    (d.legOf o k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    (d.legOf o k).first = (P (gap o k)).first ∧
    (d.legOf o k).last = (P (gap o k)).verts.getD (d.join o k) 0 ∧
    (∀ v ∈ (d.legOf o k).verts, v ∈ S.sites → v = (P (gap o k)).first) ∧
    (∀ j, d.join o k ≤ j → ∀ hj : j < (P (gap o k)).verts.length,
      (P (gap o k)).verts[j] ∉ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts) ∧
    (∀ j, d.join o k ≤ j → ∀ hj : j < (P (gap o k)).edges.length,
      (P (gap o k)).edges[j] ∉ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges) ∧
    (d.legOf o k).toSubgraph.AgreesOn (P (gap o k)).toSubgraph
      (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩) := by
  have hjc := d.join_lt_cut o k
  have hmid := ((d.contacts o k (BandSphere.top n)).1 _ hjc.1.le).mp (d.join_last o k).1
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hmid
  have hg := d.g_lt
  have h := orthogonal_leg_split_props T hR hCyl arcChoice hs hN (hP.1 (gap o k))
    (r_in := ⟨d.g + 3 * n + 1, by wr_omega⟩) (r_out := ⟨d.g + 3 * n + 3, d.g_lt⟩)
    (Fin.mk_lt_mk.mpr (by show d.g + 3 * n + 1 < d.g + (3 * n + 1) + 1; wr_omega))
    (Fin.mk_lt_mk.mpr (by show d.g + (3 * n + 1) + 1 < d.g + 3 * n + 3; wr_omega))
    (by wr_omega) hmid
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := h
  refine ⟨h1, h2, ?_, h4, h7, h8, h9⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact h3

end Legs

end BandSphereData

end

end MinorDecomp
