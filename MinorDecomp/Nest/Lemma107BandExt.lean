module

public import MinorDecomp.Nest.Lemma107BandLegs
import MinorDecomp.Wram.FastArithHook

/-!
# Extending child subgraphs by legs

A child subgraph supported at the last child cycle is extended to `S` by the legs of its selected
child radial paths (`BandChildren.extend_sub`, `extend_disjoint`).

The supported part of the child of `o` (`SuppV`, `SuppE`) is the closed inner graph of its last
cycle and its radial paths. Its image lies in the closed inside of level `3n - 1`, in the region, or
on the segments of the gap radial paths after `join` (`supp_image`). So it misses the outer graph
`O(C_{g+3n+3})` (`supp_outer`) and meets a leg of `o` only at the first vertex of the child radial
path of that leg (`supp_leg`).
-/

namespace MinorDecomp

public section

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

section Supp

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {m q : ℕ} (hmq : m + q = 3 * n)
  {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
include hP

/-- The supported vertices of the child of `o`: the closed inner graph of its last cycle and the
vertices of its radial paths. -/
@[expose] def SuppV (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    (u : ℕ) : Prop :=
  u ∈ (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩).verts ∨
    ∃ k, u ∈ (d.childRay (hP := hP) (hmq := hmq) ch k).verts

/-- The supported edges of the child of `o`. -/
@[expose] def SuppE (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    (e : ℕ) : Prop :=
  e ∈ (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩).edges ∨
    ∃ k, e ∈ (d.childRay (hP := hP) (hmq := hmq) ch k).edges

variable (hA : d.IsAssign m Z₂ side)
include hA

theorem childRay_img {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o))
    {u : ℕ} (hu : u ∈ (d.childRay (hP := hP) (hmq := hmq) ch k).verts) :
    ch.emb.vEmb u ∈ (d.seg (m := m) hP (by wr_omega) o k).verts := by
  rw [← d.childRay_embed hP hmq hA ch k]
  exact List.mem_map_of_mem hu

theorem childRay_imgE {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o))
    {e : ℕ} (he : e ∈ (d.childRay (hP := hP) (hmq := hmq) ch k).edges) :
    ch.emb.eEmb e ∈ (d.seg (m := m) hP (by wr_omega) o k).edges := by
  rw [← d.childRay_embed hP hmq hA ch k]
  exact List.mem_map_of_mem he

theorem supp_lt (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {u : ℕ}
    (hu : d.SuppV hP hmq hq ch u) : u < ch.S_c.graph.n := by
  have hΓ := ch.T_c.fullTrace_isCycle ch.hR_c (ch.hN_c.grounded ⟨q - 1, by wr_omega⟩)
    (ch.hN_c.avoids_center ⟨q - 1, by wr_omega⟩)
  have hpart := ch.T_c.inner_outer_partition ch.hR_c ch.hCyl_c ch.arcChoice_c hΓ
    (ch.hN_c.separates ⟨q - 1, by wr_omega⟩)
  rcases hu with (hu | hu) | ⟨k, hk⟩
  · exact hpart.1.1 u hu
  · exact (ch.hN_c.grounded ⟨q - 1, by wr_omega⟩).1.2.2.2.2.1 u hu
  · have hk' : u ∈ (d.seg (m := m) hP (by wr_omega) o k).verts.map ch.vInv := hk
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk'
    exact (ch.hv_right y ((d.seg_hole hP hmq hA ch k).1 y hy)).2

/-- **The image of the supported part**: in the closed inside of level `3n - 1`, in the region,
or on a segment of a gap radial path. -/
theorem supp_image (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {u : ℕ}
    (hu : d.SuppV hP hmq hq ch u) :
    ch.emb.vEmb u ∈ (d.sph o).insideV ⟨3 * n - 1, by wr_omega⟩ ∪ d.regV m ∨
      ∃ k, ch.emb.vEmb u ∈ (d.seg (m := m) hP (by wr_omega) o k).verts := by
  rcases hu with hu | ⟨k, hk⟩
  · exact Or.inl ((d.child_enclose hmq hA hq ch).1 u hu)
  · exact Or.inr ⟨k, d.childRay_img hP hmq hA ch k hk⟩

theorem suppE_image (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {e : ℕ}
    (he : d.SuppE hP hmq hq ch e) :
    ch.emb.eEmb e ∈ (d.sph o).insideE ⟨3 * n - 1, by wr_omega⟩ ∪ d.regE m ∨
      ∃ k, ch.emb.eEmb e ∈ (d.seg (m := m) hP (by wr_omega) o k).edges := by
  rcases he with he | ⟨k, hk⟩
  · exact Or.inl ((d.child_enclose hmq hA hq ch).2 e he)
  · exact Or.inr ⟨k, d.childRay_imgE hP hmq hA ch k hk⟩

/-- **A supported vertex meets a leg of its opening only at the first vertex of the child radial
path of that leg**: the closed inside of level `3n - 1` and the region miss the legs, and a segment
meets the leg of its own radial path only at `join`. -/
theorem supp_leg (hgap : ∀ o, StrictMono (gap o)) (hq : 0 < q) {o : Fin κ.openings}
    (ch : d.ChildOf hmq Z₂ side o) {u : ℕ} (hu : d.SuppV hP hmq hq ch u) (k' : Fin (nG o))
    (hv : ch.emb.vEmb u ∈ (d.legOf o k').verts) :
    u = (d.childRay (hP := hP) (hmq := hmq) ch k').first := by
  have hm : m ≤ 3 * n := by wr_omega
  have hlt := d.supp_lt hP hmq hA hq ch hu
  rcases d.supp_image hP hmq hA hq ch hu with (hin | hreg) | ⟨k, hk⟩
  · exact absurd hin (d.leg_off_inside hP o k' (l := ⟨3 * n - 1, by wr_omega⟩)
      (by show 3 * n - 1 < 3 * n + 1; wr_omega) _ hv o)
  · exact absurd hreg (d.leg_off_regV hP hm o k' _ hv)
  · have hkk : k = k' := by
      by_contra hne
      exact rays_disj hP ((hgap o).injective.ne hne) (d.seg_sub hP hm o k hk)
        (d.leg_sub_ray o k' _ hv)
    subst hkk
    obtain ⟨j, hj1, hj2, hj⟩ := (d.seg_verts hP hm o k _).mp hk
    obtain ⟨j', hj', hj'eq⟩ := (d.legOf_verts o k _).mp hv
    have hQ := (hP.1 (gap o k)).1.1
    have hb := d.seg_bounds hP hm o k
    have hjc := d.join_lt_cut o k
    have hjj : j = j' := by
      rw [← hj'eq, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
        at hj
      exact (List.Nodup.getElem_inj_iff hQ.2.1).mp hj
    have hjoin : j = d.join o k := by wr_omega
    have hx : (P (gap o k)).verts.getD (d.join o k) 0 ∈ ch.H_c.verts :=
      (d.seg_hole hP hmq hA ch k).1 _
        ((d.seg_verts hP hm o k _).mpr ⟨_, le_rfl, hb.1, rfl⟩)
    rw [d.childRay_first]
    apply ch.emb.hv_inj hlt (ch.hv_right _ hx).2
    rw [(ch.hv_right _ hx).1, ← hj, hjoin]

/-- **The image of the supported part misses the outer graph `O(C_{g+3n+3})`.** -/
theorem supp_outer (hCyl : R.IsCylindrical) (hq : 0 < q) {o : Fin κ.openings}
    (ch : d.ChildOf hmq Z₂ side o) {u : ℕ} (hu : d.SuppV hP hmq hq ch u) :
    ch.emb.vEmb u ∉ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := by
  have hm : m ≤ 3 * n := by wr_omega
  have hg := d.g_lt
  rcases d.supp_image hP hmq hA hq ch hu with (hin | hreg) | ⟨k, hk⟩
  · have h := (d.enclose o ⟨3 * n - 1, by wr_omega⟩ (by show 3 * n - 1 < 3 * n; wr_omega)).1 _ hin
    exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
      (Fin.mk_lt_mk.mpr (by show d.g + (3 * n - 1) + 2 < d.g + 3 * n + 3; wr_omega))).1 _ h
  · rcases hreg with hV | ⟨o', h, _, hin⟩
    · exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
        (Fin.mk_lt_mk.mpr (by show d.g + 2 < d.g + 3 * n + 3; wr_omega))).1 _
        (d.enclose_out.1 _ hV)
    · have h' := (d.enclose o' ⟨m - 1, h⟩ (by show m - 1 < 3 * n; wr_omega)).1 _ hin
      exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
        (Fin.mk_lt_mk.mpr (by show d.g + (m - 1) + 2 < d.g + 3 * n + 3; wr_omega))).1 _ h'
  · obtain ⟨j, hj1, hj2, hj⟩ := (d.seg_verts hP hm o k _).mp hk
    have hb := d.seg_bounds hP hm o k
    rw [← hj, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (d.leg_split hP hCyl o k).2.2.2.2.1 j hj1 _

theorem suppE_outer (hCyl : R.IsCylindrical) (hq : 0 < q) {o : Fin κ.openings}
    (ch : d.ChildOf hmq Z₂ side o) {e : ℕ} (he : d.SuppE hP hmq hq ch e) :
    ch.emb.eEmb e ∉ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := by
  have hm : m ≤ 3 * n := by wr_omega
  have hg := d.g_lt
  rcases d.suppE_image hP hmq hA hq ch he with (hin | hreg) | ⟨k, hk⟩
  · have h := (d.enclose o ⟨3 * n - 1, by wr_omega⟩ (by show 3 * n - 1 < 3 * n; wr_omega)).2 _ hin
    exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
      (Fin.mk_lt_mk.mpr (by show d.g + (3 * n - 1) + 2 < d.g + 3 * n + 3; wr_omega))).2 _ h
  · rcases hreg with hE | ⟨o', h, _, hin⟩
    · exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
        (Fin.mk_lt_mk.mpr (by show d.g + 2 < d.g + 3 * n + 3; wr_omega))).2 _
        (d.enclose_out.2 _ hE)
    · have h' := (d.enclose o' ⟨m - 1, h⟩ (by show m - 1 < 3 * n; wr_omega)).2 _ hin
      exact (T.ringInner_not_outer hR hCyl arcChoice hN (j := ⟨d.g + 3 * n + 3, d.g_lt⟩)
        (Fin.mk_lt_mk.mpr (by show d.g + (m - 1) + 2 < d.g + 3 * n + 3; wr_omega))).2 _ h'
  · obtain ⟨j, hj1, hj2, hj⟩ := d.seg_edges hP hm o k _ hk
    have hb := d.seg_bounds hP hm o k
    have hQ := (hP.1 (gap o k)).1.1
    have hlen := hQ.2.2.1
    rw [← hj, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (d.leg_split hP hCyl o k).2.2.2.2.2.1 j hj1 _

end Supp

/-! ## The extensions -/

section Ext

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {m q : ℕ} (hmq : m + q = 3 * n)
  {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side)
include hP hA

omit hA in
theorem supp_of_supported (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    {H : Subgraph} {Sel : Finset (Fin (nG o))}
    (hsupp : SubgraphSupportedAt H (d.childRay (hP := hP) (hmq := hmq) ch) Sel
      (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩)
      (ch.C_c ⟨q - 1, by wr_omega⟩)) :
    (∀ u ∈ H.verts, d.SuppV hP hmq hq ch u) ∧ ∀ e ∈ H.edges, d.SuppE hP hmq hq ch e := by
  refine ⟨fun u hu => ?_, fun e he => ?_⟩
  · rcases hsupp.1 u hu with h | ⟨k, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, mem_of_mem_firstContactPrefix h⟩
  · rcases hsupp.2.1 e he with h | ⟨k, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, mem_of_mem_firstContactPrefix_edges h⟩

omit hA in
theorem first_mem_supported (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    {H : Subgraph} {Sel : Finset (Fin (nG o))}
    (hsupp : SubgraphSupportedAt H (d.childRay (hP := hP) (hmq := hmq) ch) Sel
      (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩)
      (ch.C_c ⟨q - 1, by wr_omega⟩)) {k : Fin (nG o)} (hk : k ∈ Sel) :
    (d.childRay (hP := hP) (hmq := hmq) ch k).first ∈ H.verts := by
  have hne : (d.childRay (hP := hP) (hmq := hmq) ch k).verts ≠ [] := by
    have h := (d.seg_isPathIn (m := m) hP (by wr_omega) o k).1
    intro h'
    exact h (List.map_eq_nil_iff.mp h')
  exact (hsupp.2.2 k hk).1 _ (first_mem_firstContactPrefix _ hne)

/-- **A supported child subgraph extended by its legs** (`BandChildren.extend_sub`). -/
theorem ext_sub (hCyl : R.IsCylindrical) (hq : 0 < q) {o : Fin κ.openings}
    (ch : d.ChildOf hmq Z₂ side o) (H : Subgraph) (Sel : Finset (Fin (nG o)))
    (hH : H.IsSubgraphOf ch.S_c.graph)
    (hsupp : SubgraphSupportedAt H (d.childRay (hP := hP) (hmq := hmq) ch) Sel
      (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩)
      (ch.C_c ⟨q - 1, by wr_omega⟩)) :
    (H.extendByLegs ch.emb.vEmb ch.emb.eEmb (d.legOf o) Sel).IsSubgraphOf S.graph ∧
    (∀ v ∈ (H.extendByLegs ch.emb.vEmb ch.emb.eEmb (d.legOf o) Sel).verts, v ∈ S.sites →
      ∃ k ∈ Sel, v = (P (gap o k)).first) ∧
    (∀ φ t, ∀ v ∈ (H.extendByLegs ch.emb.vEmb ch.emb.eEmb (d.legOf o) Sel).verts,
      v ∉ (letterPath L r φ.1 (d.sel φ t).1).verts) ∧
    (H.extendByLegs ch.emb.vEmb ch.emb.eEmb (d.legOf o) Sel).AgreesOn
      (raysOn (fun k => P (gap o k)) Sel)
      (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩) := by
  obtain ⟨hsV, hsE⟩ := d.supp_of_supported hP hmq hq ch hsupp
  have hleg := fun k => d.leg_split hP hCyl o k
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro v (⟨u, hu, rfl⟩ | ⟨k, _, hv⟩)
    · exact ch.emb.hv_lt u (hH.1 u hu)
    · exact (hleg k).1.2.2.2.1 v hv
  · rintro e (⟨i, hi, rfl⟩ | ⟨k, hk, he⟩)
    · obtain ⟨hi_lt, h1, h2⟩ := hH.2 i hi
      refine ⟨ch.emb.he_lt i hi_lt, ?_, ?_⟩
      · rw [ch.emb.he_ends i hi_lt]
        exact Or.inl ⟨_, h1, rfl⟩
      · rw [ch.emb.he_ends i hi_lt]
        exact Or.inl ⟨_, h2, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
      have hpath := (hleg k).1
      have hEL := hpath.2.2.1
      obtain ⟨he_lt, _, hJ⟩ := hpath.2.2.2.2 ⟨t, ht⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
      refine ⟨he_lt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr ⟨k, hk, h1 ▸ List.getElem_mem _⟩
        · exact Or.inr ⟨k, hk, h1 ▸ List.getElem_mem _⟩
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr ⟨k, hk, h2 ▸ List.getElem_mem _⟩
        · exact Or.inr ⟨k, hk, h2 ▸ List.getElem_mem _⟩
  · rintro v (⟨u, hu, rfl⟩ | ⟨k, hk, hv⟩) hvs
    · exact absurd hvs (d.hole_not_site (d.img_hole hmq hA ch (hH.1 u hu)))
    · exact ⟨k, hk, (hleg k).2.2.2.1 v hv hvs⟩
  · intro φ t
    rintro v (⟨u, hu, rfl⟩ | ⟨k, _, hv⟩) hr
    · exact d.hole_not_rail (d.img_hole hmq hA ch (hH.1 u hu)) φ t hr
    · exact (((d.rail_avoid φ t).1 v hr).2.2 o).2 k (d.leg_sub_cut o k v hv)
  · ext v
    constructor
    · rintro ⟨(⟨u, hu, rfl⟩ | ⟨k, hk, hv⟩), hvO⟩
      · exact absurd hvO (d.supp_outer hP hmq hA hCyl hq ch (hsV u hu))
      · have hmem : v ∈ (d.legOf o k).toSubgraph.verts ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨hv, hvO⟩
        rw [(hleg k).2.2.2.2.2.2.1] at hmem
        exact ⟨⟨k, hk, hmem.1⟩, hvO⟩
    · rintro ⟨⟨k, hk, hv⟩, hvO⟩
      have hmem : v ∈ (P (gap o k)).toSubgraph.verts ∩
          (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨hv, hvO⟩
      rw [← (hleg k).2.2.2.2.2.2.1] at hmem
      exact ⟨Or.inr ⟨k, hk, hmem.1⟩, hvO⟩
  · ext e
    constructor
    · rintro ⟨(⟨i, hi, rfl⟩ | ⟨k, hk, he⟩), heO⟩
      · exact absurd heO (d.suppE_outer hP hmq hA hCyl hq ch (hsE i hi))
      · have hmem : e ∈ (d.legOf o k).toSubgraph.edges ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨he, heO⟩
        rw [(hleg k).2.2.2.2.2.2.2] at hmem
        exact ⟨⟨k, hk, hmem.1⟩, heO⟩
    · rintro ⟨⟨k, hk, he⟩, heO⟩
      have hmem : e ∈ (P (gap o k)).toSubgraph.edges ∩
          (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨he, heO⟩
      rw [← (hleg k).2.2.2.2.2.2.2] at hmem
      exact ⟨Or.inr ⟨k, hk, hmem.1⟩, heO⟩

/-- **Extensions of disjoint supported child subgraphs are disjoint** (`BandChildren.
extend_disjoint`). Within one opening, a leg meets the image of a supported subgraph only at the
first vertex of its child radial path, which the subgraph of the leg contains. Across openings, the
vortex cells are disjoint and the legs of one opening miss the vortex cell of the other. -/
theorem ext_disj (hgap : ∀ o, StrictMono (gap o)) (hq : 0 < q)
    (ch : (o : Fin κ.openings) → d.ChildOf hmq Z₂ side o) (o₁ o₂ : Fin κ.openings)
    (H₁ H₂ : Subgraph) (Sel₁ : Finset (Fin (nG o₁))) (Sel₂ : Finset (Fin (nG o₂)))
    (hH₁ : H₁.IsSubgraphOf (ch o₁).S_c.graph) (hH₂ : H₂.IsSubgraphOf (ch o₂).S_c.graph)
    (hs₁ : SubgraphSupportedAt H₁ (d.childRay (hP := hP) (hmq := hmq) (ch o₁)) Sel₁
      ((ch o₁).T_c.ringClosedInner (ch o₁).hR_c (ch o₁).arcChoice_c (ch o₁).hN_c
        ⟨q - 1, by wr_omega⟩) ((ch o₁).C_c ⟨q - 1, by wr_omega⟩))
    (hs₂ : SubgraphSupportedAt H₂ (d.childRay (hP := hP) (hmq := hmq) (ch o₂)) Sel₂
      ((ch o₂).T_c.ringClosedInner (ch o₂).hR_c (ch o₂).arcChoice_c (ch o₂).hN_c
        ⟨q - 1, by wr_omega⟩) ((ch o₂).C_c ⟨q - 1, by wr_omega⟩))
    (hd : o₁ = o₂ → Disjoint H₁.verts H₂.verts) :
    Disjoint (H₁.extendByLegs (ch o₁).emb.vEmb (ch o₁).emb.eEmb (d.legOf o₁) Sel₁).verts
      (H₂.extendByLegs (ch o₂).emb.vEmb (ch o₂).emb.eEmb (d.legOf o₂) Sel₂).verts := by
  have hm : m ≤ 3 * n := by wr_omega
  rw [Set.disjoint_left]
  rcases eq_or_ne o₁ o₂ with rfl | hoo
  · have hd' := hd rfl
    have hsV₁ := (d.supp_of_supported hP hmq hq (ch o₁) hs₁).1
    have hsV₂ := (d.supp_of_supported hP hmq hq (ch o₁) hs₂).1
    rintro v (⟨u₁, hu₁, rfl⟩ | ⟨k₁, hk₁, hv₁⟩) (⟨u₂, hu₂, heq⟩ | ⟨k₂, hk₂, hv₂⟩)
    · have h := (ch o₁).emb.hv_inj (hH₂.1 u₂ hu₂) (hH₁.1 u₁ hu₁) heq
      subst h
      exact Set.disjoint_left.mp hd' hu₁ hu₂
    · have h := d.supp_leg hP hmq hA hgap hq (ch o₁) (hsV₁ u₁ hu₁) k₂ hv₂
      exact Set.disjoint_left.mp hd' hu₁
        (h ▸ d.first_mem_supported hP hmq hq (ch o₁) hs₂ hk₂)
    · rw [← heq] at hv₁
      have h := d.supp_leg hP hmq hA hgap hq (ch o₁) (hsV₂ u₂ hu₂) k₁ hv₁
      exact Set.disjoint_left.mp hd'
        (h ▸ d.first_mem_supported hP hmq hq (ch o₁) hs₁ hk₁) hu₂
    · by_cases hkk : k₁ = k₂
      · subst hkk
        exact Set.disjoint_left.mp hd' (d.first_mem_supported hP hmq hq (ch o₁) hs₁ hk₁)
          (d.first_mem_supported hP hmq hq (ch o₁) hs₂ hk₂)
      · exact rays_disj hP ((hgap o₁).injective.ne hkk) (d.leg_sub_ray o₁ k₁ v hv₁)
          (d.leg_sub_ray o₁ k₂ v hv₂)
  · rintro v (⟨u₁, hu₁, rfl⟩ | ⟨k₁, hk₁, hv₁⟩) (⟨u₂, hu₂, heq⟩ | ⟨k₂, hk₂, hv₂⟩)
    · exact d.holeV_disj hoo (d.img_hole hmq hA (ch o₁) (hH₁.1 u₁ hu₁))
        (heq ▸ d.img_hole hmq hA (ch o₂) (hH₂.1 u₂ hu₂))
    · exact d.leg_off_hole hP hm hoo k₂ _ hv₂ (d.img_hole hmq hA (ch o₁) (hH₁.1 u₁ hu₁))
    · exact d.leg_off_hole hP hm (Ne.symm hoo) k₁ _ hv₁
        (heq ▸ d.img_hole hmq hA (ch o₂) (hH₂.1 u₂ hu₂))
    · exact rays_disj hP (d.gap_ne hoo k₁ k₂) (d.leg_sub_ray o₁ k₁ v hv₁)
        (d.leg_sub_ray o₂ k₂ v hv₂)

end Ext

end BandSphereData

end

end MinorDecomp
