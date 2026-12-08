module

public import MinorDecomp.Nest.Lemma107BandRays
import MinorDecomp.Wram.FastArithHook

/-!
# The child radial paths are radial paths of the child cylinder

The child radial path `k` of opening `o` is the segment of gap radial path `k` from `join` to
`rayEnd`, pulled back to the child (`childRay`). This file shows that the child radial paths are
radial paths of the child nest (`childRays_isRays`) and that they push forward to the segments
(`childRay_embed`).

* Each segment meets the cycle `D_{m+i+1}` where the gap radial path does (`contact_window`): the
  radial path meets that cycle after it has left the top cycle and before it reaches the boundary
  cycle.
* A segment starts at a node of the top trace, a society vertex of the child, and has no other
  society vertex, since after `join` the radial path has no node of the sphere on the top cycle.
* A segment ends on the boundary cycle, which is in the inner graph of the first child cycle
  (`rim_inner0`).
* The starts are in the order of the society vertices of the child (`BandSphereData.top_order`).
-/

namespace MinorDecomp

public section

/-- A path in `(V, E)` whose vertices and edges lie in smaller sets is a path in those sets. -/
theorem Path.IsPathIn.restrict {G : Graph} {V E V' E' : Set ℕ} {Q : Path}
    (hQ : Q.IsPathIn G V E) (hV : ∀ v ∈ Q.verts, v ∈ V') (hE : ∀ e ∈ Q.edges, e ∈ E') :
    Q.IsPathIn G V' E' :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, hV, fun i =>
    let ⟨h, _, hJ⟩ := hQ.2.2.2.2 i
    ⟨h, hE _ (List.getElem_mem _), hJ⟩⟩

/-- The nodes of the top trace are nodes of the sphere. -/
theorem BandSphere.node_of_mem_topList {G : Graph} {n : ℕ} (B : BandSphere G n) {v : ℕ}
    (hv : v ∈ B.topList) : B.M.IsNode v := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  obtain ⟨w, _, hl⟩ := B.lab_of_trace hc
  rw [hl]
  exact ⟨c, hl⟩

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- The child cylinder of opening `o` for an assignment (`BandSphereData.childOf`). -/
abbrev ChildOf {m q : ℕ} (hmq : m + q = 3 * n) (Z₂ : Finset ℕ)
    (side : ℕ → Option (Fin κ.openings)) (o : Fin κ.openings) :=
  (d.sph o).SphereChild m q (by wr_omega) (setList S.graph.n (d.ctrV m Z₂ side o))
    (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)

/-- The nodes where the gap radial paths of `o` leave the top cycle are terminals of the vortex
cell, in order (`BandSphereData.top_order`). -/
theorem join_ports (o : Fin κ.openings) :
    (List.ofFn fun k : Fin (nG o) => (P (gap o k)).verts.getD (d.join o k) 0).Sublist
      d.host.cells[d.hole o].ports := by
  apply d.top_order o
  intro k
  obtain ⟨h1, h2⟩ := d.join_lt_cut o k
  have he := d.enter_le o k
  refine ⟨?_, (d.join_last o k).1, (d.join_last o k).2.2.1⟩
  rw [Path.mem_subpath_verts_iff (by wr_omega) h2]
  exact ⟨d.join o k, he, h1.le, by wr_omega, (List.getD_eq_getElem _ _ (by wr_omega)).symm⟩

section Child

variable {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
  (hA : d.IsAssign m Z₂ side)

/-- A terminal of the vortex cell of `o` is the image of a society vertex of the child. -/
theorem port_site {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {x : ℕ}
    (hx : x ∈ d.host.cells[d.hole o].ports) :
    ch.vInv x ∈ ch.S_c.sites ∧ ch.emb.vEmb (ch.vInv x) = x := by
  rw [d.hole_ports o, ← ch.hΩ_eq, ← ch.emb.hsites] at hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  rw [ch.hv_left u (ch.hS_c.2.2 u hu)]
  exact ⟨hu, rfl⟩

/-- A society vertex of the child maps to a node of the top trace. -/
theorem site_topList {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {u : ℕ}
    (hu : u ∈ ch.S_c.sites) : ch.emb.vEmb u ∈ (d.sph o).topList := by
  have key : ∀ x, x ∈ ch.Ω_c → x ∈ (d.sph o).topList := by
    intro x hx
    rw [ch.hΩ_eq] at hx
    split_ifs at hx
    · exact List.mem_reverse.mp hx
    · exact hx
  have h := List.mem_map_of_mem (f := ch.emb.vEmb) hu
  rw [ch.emb.hsites] at h
  exact key _ h

include hA in
/-- **The child cycles are the level cycles `D_{m+1}, …, D_{3n}`** (`BandChildren.rings`). -/
theorem child_rings {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin q) :
    (∀ w, w ∈ ((d.sph o).D ⟨m + k.1, by have := k.2; wr_omega⟩).verts ↔
      ∃ v ∈ (ch.C_c k).verts, ch.emb.vEmb v = w) ∧
    ∀ e, e ∈ ((d.sph o).D ⟨m + k.1, by have := k.2; wr_omega⟩).edges ↔
      ∃ j ∈ (ch.C_c k).edges, ch.emb.eEmb j = e := by
  have hl : (⟨m + k.1, by have := k.2; wr_omega⟩ : Fin (3 * n + 2)) < BandSphere.top n := by
    show m + k.1 < 3 * n + 1
    have := k.2
    wr_omega
  have hml : m ≤ (⟨m + k.1, by have := k.2; wr_omega⟩ : Fin (3 * n + 2)).1 := Nat.le_add_right _ _
  rw [ch.hCc_eq k]
  refine ⟨fun w => ⟨fun hw => ?_, ?_⟩, fun e => ⟨fun he => ?_, ?_⟩⟩
  · have hH := (d.childOf_verts hmq hA ch w).mpr (d.D_holeV hml hl hw)
    exact ⟨ch.vInv w, List.mem_map_of_mem hw, (ch.hv_right w hH).1⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    have hH := (d.childOf_verts hmq hA ch y).mpr (d.D_holeV hml hl hy)
    rw [(ch.hv_right y hH).1]
    exact hy
  · have hH := (d.childOf_edges hmq hA ch e).mpr (d.D_holeE hml hl he)
    exact ⟨ch.eInv e, List.mem_map_of_mem he, (ch.he_right e hH).1⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    have hH := (d.childOf_edges hmq hA ch y).mpr (d.D_holeE hml hl hy)
    rw [(ch.he_right y hH).1]
    exact hy

include hA in
/-- **The closed inner graph of the last child cycle lies in the closed inside of level `3n - 1`
or in the region** (`BandChildren.inner_enclose`). -/
theorem child_enclose (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) :
    (∀ v ∈ (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩).verts,
      ch.emb.vEmb v ∈ (d.sph o).insideV ⟨3 * n - 1, by wr_omega⟩ ∪ d.regV m) ∧
    ∀ e ∈ (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩).edges,
      ch.emb.eEmb e ∈ (d.sph o).insideE ⟨3 * n - 1, by wr_omega⟩ ∪ d.regE m := by
  have hidx : (⟨m + (⟨q - 1, by wr_omega⟩ : Fin q).1, by wr_omega⟩ : Fin (3 * n + 2)) =
      ⟨3 * n - 1, by wr_omega⟩ := Fin.ext (by simp only; wr_omega)
  have hl : (⟨3 * n - 1, by wr_omega⟩ : Fin (3 * n + 2)) < BandSphere.top n := by
    show 3 * n - 1 < 3 * n + 1
    wr_omega
  have hml : m ≤ (⟨3 * n - 1, by wr_omega⟩ : Fin (3 * n + 2)).1 := by
    show m ≤ 3 * n - 1
    wr_omega
  have hΓ := ch.T_c.fullTrace_isCycle ch.hR_c (ch.hN_c.grounded ⟨q - 1, by wr_omega⟩)
    (ch.hN_c.avoids_center ⟨q - 1, by wr_omega⟩)
  have hpart := ch.T_c.inner_outer_partition ch.hR_c ch.hCyl_c ch.arcChoice_c hΓ
    (ch.hN_c.separates ⟨q - 1, by wr_omega⟩)
  have hCc := ch.hCc_eq ⟨q - 1, by wr_omega⟩
  rw [hidx] at hCc
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases hv with hv | hv
    · have hlt : v < ch.S_c.graph.n := hpart.1.1 v hv
      rcases (ch.hIV_M ⟨q - 1, by wr_omega⟩ v hlt).mp hv with ⟨hD, _⟩ | hc | ⟨k, _, _, hk, hvk⟩ |
          ⟨z, _, _, hz, hzs⟩
      · rw [hidx] at hD
        exact Or.inl ((d.sph o).mem_insideV_of_D hD)
      · exact Or.inr ((mem_setList d.ctrV_lt).mp hc).1
      · rw [hidx] at hk
        exact Or.inl (Or.inr (Or.inl ⟨k, hk, hvk⟩))
      · rw [hidx] at hzs
        exact Or.inl (Or.inl ⟨z, hzs, hz⟩)
    · have hv' : v ∈ (ch.C_c ⟨q - 1, by wr_omega⟩).verts := hv
      rw [hCc] at hv'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv'
      have hH := (d.childOf_verts hmq hA ch y).mpr (d.D_holeV hml hl hy)
      rw [(ch.hv_right y hH).1]
      exact Or.inl ((d.sph o).mem_insideV_of_D hy)
  · rcases he with he | he
    · obtain ⟨hlt, -⟩ := hpart.1.2 e he
      rcases (ch.hIE_M ⟨q - 1, by wr_omega⟩ e hlt).mp he with hc | ⟨k, _, _, hk, hek⟩
      · exact Or.inr ((mem_setList d.ctrE_lt).mp hc).1
      · rw [hidx] at hk
        exact Or.inl (Or.inl ⟨k, hk, hek⟩)
    · have he' : e ∈ (ch.C_c ⟨q - 1, by wr_omega⟩).edges := he
      rw [hCc] at he'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he'
      have hH := (d.childOf_edges hmq hA ch y).mpr (d.D_holeE hml hl hy)
      rw [(ch.he_right y hH).1]
      exact Or.inl (Or.inr hy)

end Child

section Rays

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
include hP

/-- The segment of gap radial path `k` between `join` and `rayEnd`. -/
@[expose] noncomputable def seg {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings)
    (k : Fin (nG o)) : Path :=
  (P (gap o k)).subpath (d.join o k) (d.rayEnd hP hm o k)

theorem seg_bounds {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    d.join o k ≤ d.rayEnd hP hm o k ∧ d.rayEnd hP hm o k < (P (gap o k)).verts.length := by
  have h1 := d.join_lt_rayEnd hP hm o k
  have h2 := (d.rayEnd_spec hP hm o k).1
  have h3 := (d.join_lt_cut o k).2
  wr_omega

/-- **A gap radial path meets the cycle of a child cycle only between `join` and `rayEnd`.** -/
theorem contact_window {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o))
    {l : Fin (3 * n + 2)} (hml : m ≤ l.1) (hl : l < BandSphere.top n) :
    ∀ j ≤ d.cut o k, (P (gap o k)).verts.getD j 0 ∈ ((d.sph o).D l).verts →
      d.join o k < j ∧ j < d.rayEnd hP hm o k := by
  intro j hj hD
  obtain ⟨a, _, _, hbefore, hafter⟩ := d.levels_of hP o k l
  have hjoin := d.join_last o k
  have hjc := (d.join_lt_cut o k).1
  have haj : a ≤ j := by
    by_contra hlt
    push Not at hlt
    exact (hbefore j hlt).2 o ((d.sph o).mem_insideV_of_D hD)
  have hja : d.join o k < a := by
    by_contra hle
    push Not at hle
    exact (d.sph o).insideV_off hl (hafter _ hle (le_of_lt hjc)) hjoin.1
  refine ⟨by wr_omega, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨hle, hrim, _⟩ := d.rayEnd_spec hP hm o k
  by_cases hm0 : m = 0
  · unfold rimS at hrim
    rw [if_pos hm0] at hrim
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hrim
      exact (d.sph o).ports_off_D hrim l hD
    · exact (d.cut_opening o k).2.2 _ (by wr_omega) o hrim
  · have hin := (d.rayEnd_level hP hm (by wr_omega) o k).1 j hge hj
    exact (d.sph o).insideV_off (i := ⟨m - 1, by wr_omega⟩) (Fin.mk_lt_mk.mpr (by wr_omega)) hin hD

/-- **The segment is orthogonal to the cycle of each child cycle.** -/
theorem seg_orth {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o))
    {l : Fin (3 * n + 2)} (hml : m ≤ l.1) (hl : l < BandSphere.top n) :
    IsOrthogonalToCycle (d.seg hP hm o k) ((d.sph o).D l) := by
  have hQ := (hP.1 (gap o k)).1.1
  have hent := d.enter_le o k
  have hjc := d.join_lt_cut o k
  have hre := d.join_lt_rayEnd hP hm o k
  have hrc := (d.rayEnd_spec hP hm o k).1
  have hW := d.ray_orth o k l
  have hWlen : ((P (gap o k)).subpath (d.enter o k) (d.cut o k)).edges.length + 1 =
      ((P (gap o k)).subpath (d.enter o k) (d.cut o k)).verts.length := by
    rw [Path.subpath_verts_length, Path.subpath_edges_length]
  have hsub := isOrthogonalToCycle_subpath hWlen hW
    (a := d.join o k - d.enter o k) (b := d.rayEnd hP hm o k - d.enter o k) (by wr_omega)
    (by rw [Path.subpath_verts_length]; wr_omega) (fun t ht => by
      have htl : t.1 < d.cut o k - d.enter o k + 1 :=
        lt_of_lt_of_eq t.2 (Path.subpath_verts_length _ _ _)
      have hget := Path.subpath_verts_getElem (P := P (gap o k)) (lo := d.enter o k)
        (hi := d.cut o k) (d := t.1) htl (by wr_omega)
      have hD : (P (gap o k)).verts.getD (d.enter o k + t.1) 0 ∈ ((d.sph o).D l).verts := by
        rw [List.getD_eq_getElem _ _ (by wr_omega), ← hget]
        exact ht
      have := d.contact_window hP hm o k hml hl (d.enter o k + t.1) (by wr_omega) hD
      wr_omega)
  rw [Path.subpath_subpath _ (by wr_omega) (by wr_omega)] at hsub
  have e1 : d.enter o k + (d.join o k - d.enter o k) = d.join o k := by wr_omega
  have e2 : d.enter o k + (d.rayEnd hP hm o k - d.enter o k) = d.rayEnd hP hm o k := by wr_omega
  rw [e1, e2] at hsub
  exact hsub

theorem seg_verts {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) (v : ℕ) :
    v ∈ (d.seg hP hm o k).verts ↔ ∃ j, d.join o k ≤ j ∧ j ≤ d.rayEnd hP hm o k ∧
      (P (gap o k)).verts.getD j 0 = v := by
  obtain ⟨h1, h2⟩ := d.seg_bounds hP hm o k
  unfold seg
  rw [Path.mem_subpath_verts_iff h1 h2]
  constructor
  · rintro ⟨j, hj1, hj2, hj, rfl⟩
    exact ⟨j, hj1, hj2, List.getD_eq_getElem _ _ hj⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    exact ⟨j, hj1, hj2, by wr_omega, (List.getD_eq_getElem _ _ (by wr_omega)).symm⟩

theorem seg_edges {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) (e : ℕ) :
    e ∈ (d.seg hP hm o k).edges → ∃ j, d.join o k ≤ j ∧ j < d.rayEnd hP hm o k ∧
      (P (gap o k)).edges.getD j 0 = e := by
  obtain ⟨h1, h2⟩ := d.seg_bounds hP hm o k
  have hQ := (hP.1 (gap o k)).1.1
  have hlen := hQ.2.2.1
  unfold seg
  rw [Path.mem_subpath_edges_iff h1 (by wr_omega)]
  rintro ⟨j, hj1, hj2, hj, rfl⟩
  exact ⟨j, hj1, hj2, List.getD_eq_getElem _ _ hj⟩

theorem seg_first {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    (d.seg hP hm o k).first = (P (gap o k)).verts.getD (d.join o k) 0 := by
  obtain ⟨h1, h2⟩ := d.seg_bounds hP hm o k
  unfold seg
  rw [Path.subpath_first h1 h2, List.getD_eq_getElem _ _ (by wr_omega)]

theorem seg_last {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    (d.seg hP hm o k).last = (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 := by
  obtain ⟨h1, h2⟩ := d.seg_bounds hP hm o k
  unfold seg
  rw [Path.subpath_last h1 h2, List.getD_eq_getElem _ _ h2]

theorem seg_isPathIn {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    (d.seg hP hm o k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
  obtain ⟨h1, h2⟩ := d.seg_bounds hP hm o k
  exact Path.subpath_isPathIn (hP.1 (gap o k)).1.1 h1 h2

/-! ## The child radial paths -/

variable {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
  (hA : d.IsAssign m Z₂ side)

/-- Child radial path `k` of opening `o`: the segment pulled back to the child. -/
@[expose] noncomputable def childRay {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    (k : Fin (nG o)) : Path :=
  pullPath ch.vInv ch.eInv (d.seg (m := m) hP (by wr_omega) o k)

include hA in
theorem seg_hole {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o)) :
    (∀ v ∈ (d.seg (m := m) hP (by wr_omega) o k).verts, v ∈ ch.H_c.verts) ∧
    ∀ e ∈ (d.seg (m := m) hP (by wr_omega) o k).edges, e ∈ ch.H_c.edges := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · obtain ⟨j, hj1, hj2, rfl⟩ := (d.seg_verts hP (by wr_omega) o k v).mp hv
    exact (d.childOf_verts hmq hA ch _).mpr (d.ray_holeV hP (by wr_omega) hA o k j hj1 hj2)
  · obtain ⟨j, hj1, hj2, rfl⟩ := d.seg_edges hP (by wr_omega) o k e he
    exact (d.childOf_edges hmq hA ch _).mpr (d.ray_holeE hP (by wr_omega) o k j hj1 hj2)

include hA in
/-- The child radial path pushes forward to the segment (`BandChildren.rays`). -/
theorem childRay_embed {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o)) :
    (d.childRay (hP := hP) (hmq := hmq) ch k).embed ch.emb.vEmb ch.emb.eEmb =
      d.seg (m := m) hP (by wr_omega) o k := by
  obtain ⟨hV, hE⟩ := d.seg_hole hP hmq hA ch k
  unfold childRay Path.embed pullPath
  have hv : ((d.seg (m := m) hP (by wr_omega) o k).verts.map ch.vInv).map ch.emb.vEmb =
      (d.seg (m := m) hP (by wr_omega) o k).verts := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (d.seg (m := m) hP (by wr_omega) o k).verts]
    exact List.map_congr_left fun v hv' => (ch.hv_right v (hV v hv')).1
  have he : ((d.seg (m := m) hP (by wr_omega) o k).edges.map ch.eInv).map ch.emb.eEmb =
      (d.seg (m := m) hP (by wr_omega) o k).edges := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (d.seg (m := m) hP (by wr_omega) o k).edges]
    exact List.map_congr_left fun e he' => (ch.he_right e (hE e he')).1
  simp only [hv, he]

theorem seg_sub {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) {v : ℕ}
    (hv : v ∈ (d.seg hP hm o k).verts) : v ∈ (P (gap o k)).verts := by
  obtain ⟨j, _, hj, rfl⟩ := (d.seg_verts hP hm o k v).mp hv
  have h2 := (d.seg_bounds hP hm o k).2
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

theorem childRay_first {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o)) :
    (d.childRay (hP := hP) (hmq := hmq) ch k).first =
      ch.vInv ((P (gap o k)).verts.getD (d.join o k) 0) := by
  unfold childRay
  rw [pullPath_first _ _ (d.seg_isPathIn hP (m := m) (by wr_omega) o k).1, d.seg_first]

include hA in
/-- A child radial path ends in the inner graph of the first child cycle: its last vertex is on the
boundary cycle. -/
theorem childRay_last {o : Fin κ.openings} (hq : 0 < q) (ch : d.ChildOf hmq Z₂ side o)
    (k : Fin (nG o)) :
    (d.childRay (hP := hP) (hmq := hmq) ch k).last ∈ (ch.T_c.innerSubgraph ch.arcChoice_c
      (ch.T_c.fullTrace ch.hR_c (ch.hN_c.grounded ⟨0, hq⟩)
        (ch.hN_c.avoids_center ⟨0, hq⟩))).verts := by
  have hm : m ≤ 3 * n := by wr_omega
  obtain ⟨hV, _⟩ := d.seg_hole hP hmq hA ch k
  have hne := (d.seg_isPathIn hP hm o k).1
  have hxS : (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈ (d.seg hP hm o k).verts :=
    (d.seg_verts hP hm o k _).mpr ⟨_, (d.seg_bounds hP hm o k).1, le_rfl, rfl⟩
  have hlast : (d.childRay (hP := hP) (hmq := hmq) ch k).last =
      ch.vInv ((P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0) := by
    unfold childRay
    rw [pullPath_last _ _ hne, d.seg_last]
  rw [hlast]
  obtain ⟨hvx, hlt⟩ := ch.hv_right _ (hV _ hxS)
  rw [ch.hIV_M ⟨0, hq⟩ _ hlt, hvx]
  obtain ⟨_, hrim, _⟩ := d.rayEnd_spec hP hm o k
  by_cases hc : ∀ k' : Fin (d.sph o).cells.length, (d.sph o).outM m ((d.sph o).refs k').faceA →
      (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈ (d.sph o).cells[k'].verts →
      (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈ (d.sph o).rimN m
  · refine Or.inr (Or.inl ?_)
    rw [mem_setList d.ctrV_lt]
    exact ⟨d.rimS_regV hrim, fun hz => (hA.1 _ hz).2 o hrim, hA.2.1 o _ hrim, hc⟩
  · push Not at hc
    obtain ⟨k', hout, hxk, hnot⟩ := hc
    have hm0 : m ≠ 0 := by
      intro h0
      apply hnot
      unfold BandSphere.rimN
      unfold rimS at hrim
      rw [if_pos h0] at hrim ⊢
      exact hrim
    unfold rimS at hrim
    rw [if_neg hm0] at hrim
    obtain ⟨h, hD⟩ := hrim
    have hnode : ¬ (d.sph o).M.IsNode ((P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0) :=
      fun hn => hnot (by
        unfold BandSphere.rimN
        rw [if_neg hm0]
        exact ⟨h, hD, hn⟩)
    obtain ⟨k₀, hk₀, e, he, hek⟩ := (d.sph o).cell_of_D hD
    have hkk := d.D_cell_unique hnode hxk hk₀
    subst hkk
    refine Or.inr (Or.inr (Or.inl ⟨k', hout, ?_, ?_, hxk⟩))
    · exact (d.sph o).cells_in_face (lt_top_of_le hm h) he hek
    · exact (d.sph o).cells_in_face (j := ⟨m, by wr_omega⟩) (Fin.mk_lt_mk.mpr (by wr_omega)) he hek

include hA in
/-- The inner vertices of a child radial path are not society vertices of the child: after `join`
the gap radial path has no node of the sphere on the top cycle (`BandSphereData.join_last`). -/
theorem childRay_inner {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (k : Fin (nG o)) :
    ∀ u ∈ (d.childRay (hP := hP) (hmq := hmq) ch k).inner, u ∉ ch.S_c.sites := by
  have hm : m ≤ 3 * n := by wr_omega
  obtain ⟨hV, _⟩ := d.seg_hole hP hmq hA ch k
  have hQ := d.seg_isPathIn hP hm o k
  intro u hu hus
  have hu' : u ∈ (d.seg hP hm o k).inner.map ch.vInv := by
    have : (d.childRay (hP := hP) (hmq := hmq) ch k).inner =
        (d.seg hP hm o k).inner.map ch.vInv := by
      unfold childRay pullPath Path.inner
      simp only [List.map_dropLast, List.map_tail]
    rw [← this]
    exact hu
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu'
  obtain ⟨hyv, hyf, hyl⟩ := (Path.mem_inner_iff hQ.2.1 hQ.1 y).mp hy
  obtain ⟨j, hj1, hj2, rfl⟩ := (d.seg_verts hP hm o k _).mp hyv
  have hjj : j ≠ d.join o k := fun h => hyf (by rw [d.seg_first, h])
  have hjr : j ≠ d.rayEnd hP hm o k := fun h => hyl (by rw [d.seg_last, h])
  have htop := d.site_topList hmq ch hus
  rw [(ch.hv_right _ (hV _ hyv)).1] at htop
  have hrc := (d.rayEnd_spec hP hm o k).1
  exact ((d.join_last o k).2.2.2 j (by wr_omega) (by wr_omega)
    ((d.sph o).mem_D_of_mem_topList htop)).2 ((d.sph o).node_of_mem_topList htop)

include hA in
/-- **The child radial paths are radial paths of the child nest.** -/
theorem childRay_isRays (hgap : ∀ o, StrictMono (gap o)) (hq : 0 < q) {o : Fin κ.openings}
    (ch : d.ChildOf hmq Z₂ side o) :
    ch.T_c.IsRays ch.hR_c ch.arcChoice_c ch.hN_c hq (d.childRay (hP := hP) (hmq := hmq) ch) := by
  have hm : m ≤ 3 * n := by wr_omega
  have hinjV : ∀ a ∈ ch.H_c.verts, ∀ b ∈ ch.H_c.verts, ch.vInv a = ch.vInv b → a = b := by
    intro a ha b hb h
    rw [← (ch.hv_right a ha).1, ← (ch.hv_right b hb).1, h]
  have hinjE : ∀ a ∈ ch.H_c.edges, ∀ b ∈ ch.H_c.edges, ch.eInv a = ch.eInv b → a = b := by
    intro a ha b hb h
    rw [← (ch.he_right a ha).1, ← (ch.he_right b hb).1, h]
  refine ⟨fun k => ⟨⟨?_, ?_, d.childRay_last hP hmq hA hq ch k, d.childRay_inner hP hmq hA ch k⟩,
    fun i => ?_⟩, ?_, ?_⟩
  · obtain ⟨hV, hE⟩ := d.seg_hole hP hmq hA ch k
    exact pullPath_isPathIn ch.emb ch.hS_c ch.hv_right ch.he_right
      ((d.seg_isPathIn hP hm o k).restrict hV hE)
  · rw [d.childRay_first]
    exact (d.port_site hmq ch ((d.join_ports o).subset (List.mem_ofFn.mpr ⟨k, rfl⟩))).1
  · obtain ⟨hV, hE⟩ := d.seg_hole hP hmq hA ch k
    have hl : (⟨m + i.1, by have := i.2; wr_omega⟩ : Fin (3 * n + 2)) < BandSphere.top n := by
      show m + i.1 < 3 * n + 1
      have := i.2
      wr_omega
    have hml : m ≤ (⟨m + i.1, by have := i.2; wr_omega⟩ : Fin (3 * n + 2)).1 :=
      Nat.le_add_right _ _
    rw [ch.hCc_eq i]
    exact orth_pull hinjV hinjE hV hE
      (fun v hv => (d.childOf_verts hmq hA ch v).mpr (d.D_holeV hml hl hv))
      (fun e he => (d.childOf_edges hmq hA ch e).mpr (d.D_holeE hml hl he))
      (d.seg_orth hP hm o k hml hl)
  · intro a b hab
    rw [Set.disjoint_left]
    intro u hua hub
    have hua' : u ∈ (d.seg hP hm o a).verts.map ch.vInv := hua
    have hub' : u ∈ (d.seg hP hm o b).verts.map ch.vInv := hub
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hua'
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hub'
    have hyx : y = x := hinjV y ((d.seg_hole hP hmq hA ch b).1 y hy) x
      ((d.seg_hole hP hmq hA ch a).1 x hx) hxy
    subst hyx
    have hne : gap o a ≠ gap o b := (hgap o).injective.ne hab
    exact Set.disjoint_left.mp (hP.2.1 _ _ hne) (d.seg_sub hP hm o a hx) (d.seg_sub hP hm o b hy)
  · have hsub := d.join_ports o
    have h2 := hsub.map ch.vInv
    have heq : (List.ofFn fun k => (d.childRay (hP := hP) (hmq := hmq) ch k).first) =
        (List.ofFn fun k : Fin (nG o) => (P (gap o k)).verts.getD (d.join o k) 0).map ch.vInv := by
      rw [List.map_ofFn]
      congr 1
      funext k
      exact d.childRay_first hP hmq ch k
    rw [heq]
    have hports : (d.host.cells[d.hole o].ports).map ch.vInv = ch.S_c.sites := by
      have hsites := ch.emb.hsites
      have hΩ : d.host.cells[d.hole o].ports = ch.Ω_c := by rw [d.hole_ports o, ch.hΩ_eq]
      rw [hΩ, ← hsites, List.map_map]
      conv_rhs => rw [← List.map_id ch.S_c.sites]
      exact List.map_congr_left fun u hu => ch.hv_left u (ch.hS_c.2.2 u hu)
    rw [hports] at h2
    exact CyclicSublist.of_sublist h2

end Rays

end BandSphereData

end

end MinorDecomp
