module

public import MinorDecomp.Nest.Lemma107BandCtr
import MinorDecomp.Wram.FastArithHook

/-!
# The child radial paths of an assignment

Child radial path `k` of opening `o` is the segment of the radial path of gap radial path `k` from
its last node on the top cycle (`join`) to its first vertex on the boundary cycle at level `m`
(`rayEnd`), pulled back to the child.

* The segment lies in the vortex cell of `o` (`ray_holeV`, `ray_holeE`). Before `rayEnd` it
  misses the inner region, and after `join` it runs in the cells inside the top trace: a vertex of
  the top cycle after `join` is not a node, so it lies in one cell, and the radial path leaves that
  cell at a vertex of the closed top inside off the top cycle (`top_after_join`).
* The segment meets each cycle `D_{m+1}, …, D_{m+q}` of the child where the radial path does, since
  the radial path meets these cycles after `join` and before `rayEnd` (`ray_orth_child`).
* The segments start at the nodes of the top trace, in the order of the terminals of the vortex cell
  (`BandSphereData.top_order`), and end on the boundary cycle, which is in the inner graph of the
  first child cycle.
-/

namespace MinorDecomp

public section

theorem joins_ends_mem {p : ℕ × ℕ} {u w : ℕ} {l : List ℕ} (hJ : Joins p u w) (h1 : p.1 ∈ l)
    (h2 : p.2 ∈ l) : u ∈ l ∧ w ∈ l := by
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  · exact ⟨e2 ▸ h2, e1 ▸ h1⟩

/-- A subpath of a subpath is a subpath. -/
theorem Path.subpath_subpath (Q : Path) {lo hi a b : ℕ} (hab : a ≤ b) (hb : b ≤ hi - lo) :
    (Q.subpath lo hi).subpath a b = Q.subpath (lo + a) (lo + b) := by
  have hv : ((Q.subpath lo hi).subpath a b).verts = (Q.subpath (lo + a) (lo + b)).verts := by
    apply List.ext_getElem
    · simp [Path.subpath]
      wr_omega
    · intro t h1 h2
      simp only [Path.subpath, List.getElem_map, List.getElem_range]
      have ht : a + t <
          (List.map (fun d => Q.verts.getD (lo + d) 0) (List.range (hi - lo + 1))).length := by
        simp only [List.length_map, List.length_range]
        simp only [Path.subpath, List.length_map, List.length_range] at h1
        wr_omega
      rw [List.getD_eq_getElem _ _ ht, List.getElem_map, List.getElem_range]
      congr 1
      wr_omega
  have he : ((Q.subpath lo hi).subpath a b).edges = (Q.subpath (lo + a) (lo + b)).edges := by
    apply List.ext_getElem
    · simp [Path.subpath]
      wr_omega
    · intro t h1 h2
      simp only [Path.subpath, List.getElem_map, List.getElem_range]
      have ht : a + t <
          (List.map (fun d => Q.edges.getD (lo + d) 0) (List.range (hi - lo))).length := by
        simp only [List.length_map, List.length_range]
        simp only [Path.subpath, List.length_map, List.length_range] at h1
        wr_omega
      rw [List.getD_eq_getElem _ _ ht, List.getElem_map, List.getElem_range]
      congr 1
      wr_omega
  cases hQ : (Q.subpath lo hi).subpath a b
  cases hQ' : Q.subpath (lo + a) (lo + b)
  rw [hQ, hQ'] at hv he
  simp only at hv he
  rw [hv, he]

/-- Orthogonality pulls back along maps that are injective on the path and the cycle. -/
theorem orth_pull {Q : Path} {Dc : Cycle} {V E : Set ℕ} {vInv eInv : ℕ → ℕ}
    (hinjV : ∀ a ∈ V, ∀ b ∈ V, vInv a = vInv b → a = b)
    (hinjE : ∀ a ∈ E, ∀ b ∈ E, eInv a = eInv b → a = b)
    (hQV : ∀ v ∈ Q.verts, v ∈ V) (hQE : ∀ e ∈ Q.edges, e ∈ E)
    (hDV : ∀ v ∈ Dc.verts, v ∈ V) (hDE : ∀ e ∈ Dc.edges, e ∈ E)
    (h : IsOrthogonalToCycle Q Dc) :
    IsOrthogonalToCycle (pullPath vInv eInv Q) (pullCycle vInv eInv Dc) := by
  obtain ⟨a0, a1, hle, hlt, hv, he⟩ := h
  refine ⟨a0, a1, hle, by simpa [pullPath] using hlt, ?_, ?_⟩
  · intro t
    have ht : t.1 < Q.verts.length := by simpa [pullPath] using t.2
    have hget : (pullPath vInv eInv Q).verts[t] = vInv (Q.verts[t.1]'ht) := List.getElem_map _
    rw [hget, ← hv ⟨t.1, ht⟩]
    have hx := hQV _ (List.getElem_mem ht)
    constructor
    · intro hm
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      have heq := hinjV y (hDV y hy) _ hx hyx
      show Q.verts[t.1] ∈ Dc.verts
      rw [← heq]
      exact hy
    · intro hm
      exact List.mem_map_of_mem hm
  · intro t
    have ht : t.1 < Q.edges.length := by simpa [pullPath] using t.2
    have hget : (pullPath vInv eInv Q).edges[t] = eInv (Q.edges[t.1]'ht) := List.getElem_map _
    rw [hget, ← he ⟨t.1, ht⟩]
    have hx := hQE _ (List.getElem_mem ht)
    constructor
    · intro hm
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      have heq := hinjE y (hDE y hy) _ hx hyx
      show Q.edges[t.1] ∈ Dc.edges
      rw [← heq]
      exact hy
    · intro hm
      exact List.mem_map_of_mem hm

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- A level cycle at or above level `m` and below the top misses the inner region. -/
theorem D_not_regV {m : ℕ} {o : Fin κ.openings} {l : Fin (3 * n + 2)} (hml : m ≤ l.1)
    {v : ℕ} (hv : v ∈ ((d.sph o).D l).verts) : v ∉ d.regV m := by
  rintro (hV | ⟨o', h, hpos, hvi⟩)
  · exact (d.sph o).ports_off_D (d.Vout_inside hV ((d.sph o).mem_insideV_of_D hv)) _ hv
  · by_cases hoo : o' = o
    · subst hoo
      exact (d.sph o').insideV_off (i := ⟨m - 1, h⟩) (Fin.mk_lt_mk.mpr (by wr_omega)) hvi hv
    · exact d.inside_disj hoo _ _ hvi ((d.sph o).mem_insideV_of_D hv)

/-- The cycles of the child cycles lie in the vortex cell. -/
theorem D_holeV {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    {o : Fin κ.openings} {l : Fin (3 * n + 2)} (hml : m ≤ l.1) (hl : l < BandSphere.top n)
    {v : ℕ} (hv : v ∈ ((d.sph o).D l).verts) : v ∈ d.holeV m Z₂ side o :=
  Or.inl ⟨(d.sph o).insideV_sub_coreV hl ((d.sph o).mem_insideV_of_D hv), d.D_not_regV hml hv⟩

theorem D_holeE {m : ℕ} {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    {o : Fin κ.openings} {l : Fin (3 * n + 2)} (hml : m ≤ l.1) (hl : l < BandSphere.top n)
    {e : ℕ} (he : e ∈ ((d.sph o).D l).edges) : e ∈ d.holeE m Z₂ side o := by
  refine Or.inl ⟨(d.sph o).insideE_sub_coreE hl ((d.sph o).mem_insideE_of_D he), fun hR' => ?_⟩
  obtain ⟨_, hr1, _⟩ := d.regE_ends hR'
  obtain ⟨_, h1, _⟩ := ((d.sph o).D_cyc l).edge_ends he
  exact d.D_not_regV hml h1 hr1

section Rays

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
include hP

/-- The edge of a gap radial path at index `j` between `enter` and `cut`, its cell, and its two ends
in that cell. -/
theorem step_cell (o : Fin κ.openings) (k : Fin (nG o)) {j : ℕ} (hj1 : d.enter o k ≤ j)
    (hj2 : j < d.cut o k) :
    ∃ k' : Fin (d.sph o).cells.length,
      (P (gap o k)).edges.getD j 0 ∈ (d.sph o).cells[k'].edges ∧
      (P (gap o k)).verts.getD j 0 ∈ (d.sph o).cells[k'].verts ∧
      (P (gap o k)).verts.getD (j + 1) 0 ∈ (d.sph o).cells[k'].verts := by
  have hQ := (hP.1 (gap o k)).1.1
  have hlen := hQ.2.2.1
  have hcut := (d.join_lt_cut o k).2
  have hjE : j < (P (gap o k)).edges.length := by wr_omega
  obtain ⟨h, _, hJ⟩ := hQ.2.2.2.2 ⟨j, hjE⟩
  have hmem : (P (gap o k)).edges[j] ∈
      ((P (gap o k)).subpath (d.enter o k) (d.cut o k)).edges :=
    (Path.mem_subpath_edges_iff (by wr_omega) (by wr_omega) _).mpr ⟨j, hj1, hj2, hjE, rfl⟩
  obtain ⟨k', hk'⟩ := d.ray_cells o k _ hmem
  obtain ⟨_, h1, h2⟩ := (d.sph o).cell_edges _ (List.getElem_mem k'.2) _ hk'
  have hget : (P (gap o k)).edges.getD j 0 = (P (gap o k)).edges[j] :=
    List.getD_eq_getElem _ _ hjE
  obtain ⟨hu, hw⟩ := joins_ends_mem hJ h1 h2
  exact ⟨k', hget ▸ hk', hu, hw⟩

/-- The top level of a gap radial path: from its first vertex on the top cycle, at or before `join`,
it stays in the closed top inside. -/
theorem top_level (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j, d.join o k ≤ j → j ≤ d.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (d.sph o).insideV (BandSphere.top n) := by
  obtain ⟨a, _, _, hbefore, hafter⟩ := d.levels_of hP o k (BandSphere.top n)
  have ha_join : a ≤ d.join o k := by
    by_contra hlt
    push Not at hlt
    exact (hbefore _ hlt).2 o ((d.sph o).mem_insideV_of_D (d.join_last o k).1)
  intro j hj1 hj2
  exact hafter j (le_trans ha_join hj1) hj2

/-- **After `join`, a vertex of the top cycle on a gap radial path lies in a cell inside the top
trace.** -/
theorem top_after_join (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j, d.join o k < j → j ≤ d.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ ((d.sph o).D (BandSphere.top n)).verts →
      ∃ k' : Fin (d.sph o).cells.length,
        (P (gap o k)).verts.getD j 0 ∈ (d.sph o).cells[k'].verts ∧
        (d.sph o).inTop ((d.sph o).refs k').faceA := by
  have hjoin := d.join_last o k
  have henter := d.enter_le o k
  have hcutD : (P (gap o k)).verts.getD (d.cut o k) 0 ∉
      ((d.sph o).D (BandSphere.top n)).verts :=
    (d.sph o).ports_off_D (d.cut_opening o k).1 _
  suffices H : ∀ t j, d.cut o k - j = t → d.join o k < j → j ≤ d.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ ((d.sph o).D (BandSphere.top n)).verts →
      ∃ k' : Fin (d.sph o).cells.length,
        (P (gap o k)).verts.getD j 0 ∈ (d.sph o).cells[k'].verts ∧
        (d.sph o).inTop ((d.sph o).refs k').faceA from
    fun j => H _ j rfl
  intro t
  induction t with
  | zero =>
    intro j ht hj1 hj2 hD
    have : j = d.cut o k := by wr_omega
    subst this
    exact (hcutD hD).elim
  | succ t ih =>
    intro j ht hj1 hj2 hD
    obtain ⟨k', _, hk1, hk2⟩ := d.step_cell hP o k (j := j) (by wr_omega) (by wr_omega)
    refine ⟨k', hk1, ?_⟩
    by_cases hD1 : (P (gap o k)).verts.getD (j + 1) 0 ∈ ((d.sph o).D (BandSphere.top n)).verts
    · obtain ⟨k'', hk'', hin⟩ := ih (j + 1) (by wr_omega) (by wr_omega) (by wr_omega) hD1
      have hnode := (hjoin.2.2.2 (j + 1) (by wr_omega) (by wr_omega) hD1).2
      have : k'' = k' := d.D_cell_unique hnode hk'' hk2
      subst this
      exact hin
    · exact (d.sph o).face_side (d.top_level hP o k (j + 1) (by wr_omega) (by wr_omega)) hD1 hk2

/-- After `join`, the edges of a gap radial path are in cells inside the top trace. -/
theorem edge_inTop (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j, d.join o k ≤ j → j < d.cut o k →
      ∃ k' : Fin (d.sph o).cells.length,
        (P (gap o k)).edges.getD j 0 ∈ (d.sph o).cells[k'].edges ∧
        (d.sph o).inTop ((d.sph o).refs k').faceA := by
  intro j hj1 hj2
  obtain ⟨k', hk', _, hk2⟩ := d.step_cell hP o k (j := j) (le_trans (d.enter_le o k) hj1) hj2
  refine ⟨k', hk', ?_⟩
  by_cases hD1 : (P (gap o k)).verts.getD (j + 1) 0 ∈ ((d.sph o).D (BandSphere.top n)).verts
  · obtain ⟨k'', hk'', hin⟩ := d.top_after_join hP o k (j + 1) (by wr_omega) (by wr_omega) hD1
    have hnode := ((d.join_last o k).2.2.2 (j + 1) (by wr_omega) (by wr_omega) hD1).2
    have : k'' = k' := d.D_cell_unique hnode hk'' hk2
    subst this
    exact hin
  · exact (d.sph o).face_side (d.top_level hP o k (j + 1) (by wr_omega) (by wr_omega)) hD1 hk2

/-- From `join` to `cut`, a gap radial path is in the vortex of its opening. -/
theorem vert_coreV (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j, d.join o k ≤ j → j ≤ d.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (d.sph o).coreV := by
  intro j hj1 hj2
  rcases eq_or_lt_of_le hj1 with heq | hlt
  · subst heq
    have hjoin := d.join_last o k
    obtain ⟨c', hc', hl⟩ := ((d.sph o).Γ_nodes _ _).mpr ⟨hjoin.1, hjoin.2.2.1⟩
    exact Or.inl ⟨c', Or.inr ⟨c', hc', Map.sameEdge_refl _ _⟩, hl⟩
  · by_cases hD : (P (gap o k)).verts.getD j 0 ∈ ((d.sph o).D (BandSphere.top n)).verts
    · obtain ⟨k', hk', hin⟩ := d.top_after_join hP o k j hlt hj2 hD
      exact Or.inr ⟨k', hin, hk'⟩
    · exact (d.sph o).coreV_of_insideV_top (d.top_level hP o k j hj1 hj2) hD

/-! ## The end of a child radial path -/

/-- A gap radial path reaches the boundary cycle of level `m` by `cut`. -/
theorem rim_hit {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    ∃ j, j ≤ d.cut o k ∧ (P (gap o k)).verts.getD j 0 ∈ d.rimS m o := by
  by_cases hm0 : m = 0
  · refine ⟨d.cut o k, le_refl _, ?_⟩
    unfold rimS
    rw [if_pos hm0]
    exact (d.cut_opening o k).1
  · obtain ⟨a, ha, hD, _⟩ := d.levels_of hP o k ⟨m - 1, by wr_omega⟩
    refine ⟨a, ha, ?_⟩
    unfold rimS
    rw [if_neg hm0]
    exact ⟨_, hD⟩

theorem rim_first {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    ∃ j, j ≤ d.cut o k ∧ (P (gap o k)).verts.getD j 0 ∈ d.rimS m o ∧
      ∀ j' < j, (P (gap o k)).verts.getD j' 0 ∉ d.rimS m o := by
  classical
  have h := d.rim_hit hP hm o k
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j' hj' hr => ?_⟩
  exact Nat.find_min h hj' ⟨le_trans (le_of_lt hj') (Nat.find_spec h).1, hr⟩

end Rays

/-- The index on gap radial path `k` of its first vertex on the boundary cycle of level `m`
(`BandChildren.rayEnd`). -/
noncomputable def rayEnd {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {m : ℕ}
    (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) : ℕ :=
  Classical.choose (d.rim_first hP hm o k)

section Rays2

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
include hP

theorem rayEnd_spec {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    d.rayEnd hP hm o k ≤ d.cut o k ∧
    (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈ d.rimS m o ∧
    ∀ j' < d.rayEnd hP hm o k, (P (gap o k)).verts.getD j' 0 ∉ d.rimS m o :=
  Classical.choose_spec (d.rim_first hP hm o k)

/-- For `m > 0`, from `rayEnd` on a gap radial path is in the closed inside of level `m - 1`, and
before `rayEnd` it misses the closed insides of that level. -/
theorem rayEnd_level {m : ℕ} (hm : m ≤ 3 * n) (hm0 : 0 < m) (o : Fin κ.openings)
    (k : Fin (nG o)) :
    (∀ j, d.rayEnd hP hm o k ≤ j → j ≤ d.cut o k →
      (P (gap o k)).verts.getD j 0 ∈ (d.sph o).insideV ⟨m - 1, by wr_omega⟩) ∧
    ∀ j < d.rayEnd hP hm o k, ∀ o',
      (P (gap o k)).verts.getD j 0 ∉ (d.sph o').insideV ⟨m - 1, by wr_omega⟩ := by
  obtain ⟨hle, hrim, hfirst⟩ := d.rayEnd_spec hP hm o k
  obtain ⟨a, ha, haD, hbefore, hafter⟩ := d.levels_of hP o k ⟨m - 1, by wr_omega⟩
  have hm0' : m ≠ 0 := by wr_omega
  have hrimD : (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈
      ((d.sph o).D ⟨m - 1, by wr_omega⟩).verts := by
    unfold rimS at hrim
    rw [if_neg hm0'] at hrim
    exact hrim.2
  have h1 : a ≤ d.rayEnd hP hm o k := by
    by_contra hlt
    push Not at hlt
    exact (hbefore _ hlt).2 o ((d.sph o).mem_insideV_of_D hrimD)
  have h2 : d.rayEnd hP hm o k ≤ a := by
    by_contra hlt
    push Not at hlt
    apply hfirst a hlt
    unfold rimS
    rw [if_neg hm0']
    exact ⟨_, haD⟩
  exact ⟨fun j hj1 hj2 => hafter j (by wr_omega) hj2,
    fun j hj o' => (hbefore j (by wr_omega)).2 o'⟩

/-- Before `rayEnd`, a gap radial path misses the inner region. -/
theorem before_rayEnd {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j < d.rayEnd hP hm o k, (P (gap o k)).verts.getD j 0 ∉ d.regV m := by
  intro j hj
  have hle := (d.rayEnd_spec hP hm o k).1
  rintro (hV | ⟨o', h, hpos, hvi⟩)
  · exact d.ray_not_Vout hP o k j (by wr_omega) hV
  · exact (d.rayEnd_level hP hm hpos o k).2 j hj o' hvi

/-- `join` comes before `rayEnd`. -/
theorem join_lt_rayEnd {m : ℕ} (hm : m ≤ 3 * n) (o : Fin κ.openings) (k : Fin (nG o)) :
    d.join o k < d.rayEnd hP hm o k := by
  obtain ⟨hle, hrim, _⟩ := d.rayEnd_spec hP hm o k
  by_contra hlt
  push Not at hlt
  have hjc := (d.join_lt_cut o k).1
  by_cases hm0 : m = 0
  · unfold rimS at hrim
    rw [if_pos hm0] at hrim
    exact (d.cut_opening o k).2.2 _ (by wr_omega) o hrim
  · have hin := (d.rayEnd_level hP hm (by wr_omega) o k).1 (d.join o k) hlt (le_of_lt hjc)
    exact (d.sph o).insideV_off (i := ⟨m - 1, by wr_omega⟩) (lt_top_of_le hm _) hin
      (d.join_last o k).1

/-! ## The child radial path lies in the vortex cell -/

theorem ray_holeV {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (k : Fin (nG o)) :
    ∀ j, d.join o k ≤ j → j ≤ d.rayEnd hP hm o k →
      (P (gap o k)).verts.getD j 0 ∈ d.holeV m Z₂ side o := by
  obtain ⟨hle, hrim, _⟩ := d.rayEnd_spec hP hm o k
  intro j hj1 hj2
  rcases eq_or_lt_of_le hj2 with heq | hlt
  · subst heq
    exact Or.inr ⟨d.rimS_regV hrim, fun hz => (hA.1 _ hz).2 o hrim, hA.2.1 o _ hrim⟩
  · exact Or.inl ⟨d.vert_coreV hP o k j hj1 (by wr_omega), d.before_rayEnd hP hm o k j hlt⟩

theorem ray_holeE {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (o : Fin κ.openings) (k : Fin (nG o)) :
    ∀ j, d.join o k ≤ j → j < d.rayEnd hP hm o k →
      (P (gap o k)).edges.getD j 0 ∈ d.holeE m Z₂ side o := by
  have hle := (d.rayEnd_spec hP hm o k).1
  intro j hj1 hj2
  obtain ⟨k', hk', hin⟩ := d.edge_inTop hP o k j hj1 (by wr_omega)
  refine Or.inl ⟨⟨k', hin, hk'⟩, fun hR' => ?_⟩
  -- an edge of the region has its ends in the region, but the radial path is off the region here
  obtain ⟨_, _, hk1, _⟩ := d.step_cell hP o k (j := j) (le_trans (d.enter_le o k) hj1) (by wr_omega)
  have hQ := (hP.1 (gap o k)).1.1
  have hlen := hQ.2.2.1
  have hcut := (d.join_lt_cut o k).2
  have hjE : j < (P (gap o k)).edges.length := by wr_omega
  obtain ⟨h, _, hJ⟩ := hQ.2.2.2.2 ⟨j, hjE⟩
  obtain ⟨h', hr1, hr2⟩ := d.regE_ends hR'
  have hget : (P (gap o k)).edges.getD j 0 = (P (gap o k)).edges[j] :=
    List.getD_eq_getElem _ _ hjE
  have hr : ((S.graph.edge ⟨(P (gap o k)).edges[j], h⟩).1 ∈ d.regV m) ∧
      ((S.graph.edge ⟨(P (gap o k)).edges[j], h⟩).2 ∈ d.regV m) := by
    have e1 : (⟨(P (gap o k)).edges.getD j 0, h'⟩ : Fin S.graph.m) =
        ⟨(P (gap o k)).edges[j], h⟩ := Fin.ext hget
    rw [e1] at hr1 hr2
    exact ⟨hr1, hr2⟩
  have hu : (P (gap o k)).verts.getD j 0 ∈ d.regV m := by
    rcases hJ with ⟨e1, _⟩ | ⟨_, e2⟩
    · exact e1 ▸ hr.1
    · exact e2 ▸ hr.2
  exact d.before_rayEnd hP hm o k j hj2 hu

end Rays2

end BandSphereData

end

end MinorDecomp
