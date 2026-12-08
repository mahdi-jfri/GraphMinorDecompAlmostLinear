module

public import MinorDecomp.Nest.Lemma108Fan
import MinorDecomp.Wram.FastArithHook

/-!
# The cut of a fan

The witness step of Lemma 10.8 finds, in the fan network of a side `o`, a
connected set `A` around a vertex `z` of `J_o` and `k = 2B - 1` disjoint tails from `A` to red
targets. This file applies `largestMinSourceSide` to the component of `z` in the fan network, with
the first vertices of the red legs on the boundary cycle `D_{2x}` as targets, and proves the cycle
argument of Lemma 10.8: a cycle `D_ℓ` of `o` strictly between `D_x` and `D_{2x}` misses `S`, an
intact red leg joins it to a target, so it misses `A`, and `A` lies in the inner region at level
`ℓ`.

* `BandPicture.region_step`: an edge from the inner region at a level, off the cycles of the level,
  stays in the region.
* `VH`: the component of `z`. `Tg`: the red targets.
* `FanCut`: the set `A`, the cut `S ⊆ A` of size `k`, and the tails; `exists_fanCut`.
-/

namespace MinorDecomp

@[expose] public section

namespace BandPicture

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- **An edge from the inner region at level `i + 1`, off the cycles `D_{i+1}`, stays in the
region.** From a closed inside, off its cycle, this is the separation of the level. From an
outstanding vertex that is not an opening node, the edge is outstanding. -/
theorem region_step {e : ℕ} {h : e < S.graph.m} {a b : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) a b)
    (ha : a ∉ pic.Z) (hb : b ∉ pic.Z) {i : Fin (3 * n + 2)}
    (hai : a ∈ pic.Vout ∨ ∃ o, a ∈ (pic.inside o i).verts)
    (hrim : ∀ o, a ∉ (pic.Dcyc o i).verts) :
    b ∈ pic.Vout ∨ ∃ o, b ∈ (pic.inside o i).verts := by
  have hin : ∀ o, a ∈ (pic.inside o i).verts →
      b ∈ pic.Vout ∨ ∃ o, b ∈ (pic.inside o i).verts := by
    intro o hao
    rcases (pic.sep hJ ha hb o i hao (hrim o)).1 with h' | h'
    · exact Or.inr ⟨o, h'⟩
    · exact Or.inl h'
  rcases hai with haV | ⟨o, hao⟩
  · by_cases hop : ∃ o, a ∈ pic.opening o
    · obtain ⟨o, hao⟩ := hop
      exact hin o (pic.opening_mem hao i).1
    obtain ⟨h1, h2⟩ := pic.ends_not_Z hJ ha hb
    by_cases hE : e ∈ pic.Eout
    · obtain ⟨_, e1, e2⟩ := pic.Eout_sub e hE
      rcases hJ with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · exact Or.inl (j2 ▸ e2)
      · exact Or.inl (j1 ▸ e1)
    · have hc := pic.contact e h h1 h2 hE
      rcases hJ with ⟨j1, _⟩ | ⟨_, j2⟩
      · rw [j1] at hc; exact absurd (hc.1 haV) hop
      · rw [j2] at hc; exact absurd (hc.2 haV) hop
  · exact hin o hao

/-- A society vertex is not in the inner region at a level `m ≤ 3n`: the region lies in the closed
inner graph of cycle `g + m + 1`, and a society vertex lies in the outer graph of every cycle. -/
theorem site_not_regionV (hCyl : R.IsCylindrical) {m : ℕ} (hm : 0 < m) (hm' : m ≤ 3 * n)
    {v : ℕ} (hv : v ∈ pic.regionV m) (hsite : v ∈ S.sites) : False := by
  have hj : pic.g + 3 * n + 2 < s := by have := pic.g_lt; wr_omega
  have hoff := (pic.region_off hCyl hm (by wr_omega) ⟨pic.g + 3 * n + 2, hj⟩
    (show pic.g + m + 1 < pic.g + 3 * n + 2 by wr_omega)).1 v hv
  have hΓ := T.fullTrace_isCycle hR (hN.grounded ⟨pic.g + 3 * n + 2, hj⟩)
    (hN.avoids_center ⟨pic.g + 3 * n + 2, hj⟩)
  obtain ⟨-, -, -, -, -, -, hsitesO, -, -⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates ⟨pic.g + 3 * n + 2, hj⟩)
  exact hoff (hsitesO v hsite)

end BandPicture

/-! ## Paths -/

/-- A path of the graph with only the edges in `E` is a path of the whole graph with its edges in
`E`, through the same vertices. -/
theorem Path.of_keepEdges {G : Graph} {E V E' : Set ℕ} {P : Path}
    (hP : P.IsPathIn (G.keepEdges E) V E') :
    ∃ P' : Path, P'.verts = P.verts ∧ P'.IsPathIn G V E := by
  classical
  have hstep : ∀ i : Fin P.edges.length, ∃ j : Fin G.m, j.1 ∈ E ∧
      Joins (G.edge j) (P.verts.getD i 0) (P.verts.getD (i + 1) 0) := by
    intro i
    obtain ⟨h, _, hJ⟩ := hP.2.2.2.2 i
    obtain ⟨j, hjE, hj⟩ := Graph.mem_keepEdges.mp
      (List.getElem_mem h : (G.keepEdges E).edges[P.edges[i]] ∈ (G.keepEdges E).edges)
    refine ⟨j, hjE, ?_⟩
    rw [hj]
    exact hJ
  choose f hfE hfJ using hstep
  refine ⟨⟨P.verts, List.ofFn fun i => (f i).1⟩, rfl, hP.1, hP.2.1, by simp [hP.2.2.1],
    hP.2.2.2.1, fun i => ?_⟩
  have hi : i.1 < P.edges.length := by simpa using i.2
  have he : (⟨P.verts, List.ofFn fun i => (f i).1⟩ : Path).edges[i] = (f ⟨i.1, hi⟩).1 := by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
  rw [he]
  exact ⟨(f ⟨i.1, hi⟩).2, hfE _, hfJ _⟩

/-- **A path cut at its first vertex in a set** `X` that holds its last vertex. -/
theorem Path.truncate {G : Graph} {V E : Set ℕ} {Q : Path} (hQ : Q.IsPathIn G V E) (X : Set ℕ)
    (hl : Q.last ∈ X) :
    ∃ Q' : Path, Q'.IsPathIn G V E ∧ Q'.first = Q.first ∧ Q'.last ∈ X ∧
      (∀ v ∈ Q'.verts, v ∈ Q.verts) ∧ ∀ v ∈ Q'.verts, v ∈ X → v = Q'.last := by
  classical
  have hpos : 0 < Q.verts.length := List.length_pos_iff.mpr hQ.1
  have hlast : Q.last = Q.verts[Q.verts.length - 1]'(by wr_omega) := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega)]
    rfl
  have hfirst : Q.first = Q.verts[0]'hpos := by
    unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    rfl
  have hex : ∃ i : ℕ, ∃ hi : i < Q.verts.length, Q.verts[i]'hi ∈ X :=
    ⟨Q.verts.length - 1, by wr_omega, hlast ▸ hl⟩
  let m : ℕ := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : m < Q.verts.length := hm_spec.1
  have hm_mem : Q.verts[m]'hm_lt ∈ X := hm_spec.2
  have hm_min : ∀ i < m, ∀ hi : i < Q.verts.length, Q.verts[i]'hi ∉ X := fun i hi hi' hmem =>
    Nat.find_min hex hi ⟨hi', hmem⟩
  have hQ'_l : (Q.subpath 0 m).last = Q.verts[m]'hm_lt :=
    Path.subpath_last (P := Q) (lo := 0) (hi := m) (Nat.zero_le m) hm_lt
  refine ⟨Q.subpath 0 m, Path.subpath_isPathIn hQ (Nat.zero_le m) hm_lt, ?_, hQ'_l ▸ hm_mem,
    fun v hv => ?_, fun v hv hvX => ?_⟩
  · rw [Path.subpath_first (Nat.zero_le m) hm_lt, hfirst]
  · obtain ⟨q, _, _, hq_lt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (P := Q) (Nat.zero_le m) hm_lt v).mp hv
    exact List.getElem_mem hq_lt
  · obtain ⟨q, _, hq, hq_lt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (P := Q) (Nat.zero_le m) hm_lt v).mp hv
    rw [hQ'_l]
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · rfl
    · exact absurd hvX (hm_min q hlt hq_lt)

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-- A cycle `D_{ℓ+1}` of `o` with `x ≤ ℓ ≤ 2x - 1` lies in the annulus of `o`. -/
theorem annulus_of_Dcyc {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)}
    (h1 : I.lvx < ℓ) (h2 : ℓ ≤ I.lv2) {v : ℕ} (hv : v ∈ (dr.pic.Dcyc o ℓ).verts) :
    dr.Annulus o v := by
  refine ⟨dr.pic.inside_le h2 (dr.pic.Dcyc_sub_inside hv), fun hx => ?_⟩
  rcases (dr.mem_regionV_x).mp hx with hV | ⟨o', h'⟩
  · exact dr.pic.Dcyc_not_Vout hv hV
  · by_cases hoo : o = o'
    · subst hoo; exact dr.pic.not_Dcyc_of_lt h1 h' hv
    · exact dr.pic.inside_disj hoo (dr.pic.Dcyc_sub_inside hv)
        (dr.pic.inside_le (le_of_lt h1) h')

theorem rray_getD_mem (o : Fin BandKind.planar.openings) (i : Fin x) {j : ℕ}
    (hj : j ≤ dr.pic.cut o (dr.redK o i)) : (dr.rray o i).verts.getD j 0 ∈ (dr.rray o i).verts := by
  have := cut_lt_rray (dr := dr) o i
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

theorem e2_le_cut (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.e2 o i ≤ dr.pic.cut o (dr.redK o i) :=
  le_trans (le_of_lt (e2_lt_ex o i)) (ex_le_cut o i)

variable (sp : dr.Sep)

theorem HV_not_Z {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v ∈ HV sp o) :
    v ∉ dr.pic.Z :=
  dr.pic.regionV_not_Z hv.1

theorem HV_lt {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v ∈ HV sp o) :
    v < I.S.graph.n :=
  dr.pic.regionV_lt hv.1

/-! ## The component of `z` -/

/-- The component of `z` in the fan network of `o`. -/
noncomputable def VH (o : Fin BandKind.planar.openings) (z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range I.S.graph.n).filter fun v => WalkIn (dr.GH o).adj (HV sp o) z v

theorem mem_VH {o : Fin BandKind.planar.openings} {z v : ℕ} :
    v ∈ VH sp o z ↔ WalkIn (dr.GH o).adj (HV sp o) z v := by
  classical
  unfold VH
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨w, hw⟩ := h
    exact ⟨HV_lt sp (o := o) (hw v w.end_mem_support), w, hw⟩

theorem VH_sub_HV {o : Fin BandKind.planar.openings} {z v : ℕ} (hv : v ∈ VH sp o z) :
    v ∈ HV sp o := by
  obtain ⟨w, hw⟩ := (mem_VH sp).mp hv
  exact hw v w.end_mem_support

theorem z_mem_VH {o : Fin BandKind.planar.openings} {z : ℕ} (hz : z ∈ HV sp o) :
    z ∈ VH sp o z :=
  (mem_VH sp).mpr (WalkIn.refl hz)

/-- A walk of the fan network from `z` stays in the component of `z`. -/
theorem walkIn_VH {o : Fin BandKind.planar.openings} {z v : ℕ}
    (h : WalkIn (dr.GH o).adj (HV sp o) z v) :
    WalkIn (dr.GH o).adj (VH sp o z : Set ℕ) z v := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun y hy => (mem_VH sp).mpr (WalkIn.of_mem_support w hw hy)⟩

/-- **The component of `z` is connected.** -/
theorem VH_conn {o : Fin BandKind.planar.openings} {z : ℕ} (hz : z ∈ HV sp o) :
    ((dr.GH o).adj.induce (VH sp o z : Set ℕ)).Connected := by
  have hz' : z ∈ (VH sp o z : Set ℕ) := z_mem_VH sp hz
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨z, hz'⟩, fun ⟨v, hv⟩ => ?_⟩
  exact WalkIn.to_reachable (walkIn_VH sp ((mem_VH sp).mp hv)) hz' hv

/-! ## The targets -/

variable (dr) in
/-- The red target of the red leg `i` of gap `o`: its first vertex on the boundary cycle `D_{2x}`.
-/
noncomputable def tgt (o : Fin BandKind.planar.openings) (i : Fin x) : ℕ :=
  (dr.rray o i).verts.getD (dr.e2 o i) 0

variable (dr) in
/-- The red targets of the fan of `o`. -/
noncomputable def Tg (o : Fin BandKind.planar.openings) : Finset ℕ := by
  classical
  exact Finset.univ.image fun i : Fin x => dr.tgt o i

theorem mem_Tg {o : Fin BandKind.planar.openings} {v : ℕ} :
    v ∈ dr.Tg o ↔ ∃ i, dr.tgt o i = v := by
  classical
  unfold Tg
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem tgt_mem (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.tgt o i ∈ (dr.rray o i).verts :=
  rray_getD_mem o i (e2_le_cut o i)

theorem tgt_injective (o : Fin BandKind.planar.openings) : Function.Injective (dr.tgt o) := by
  intro i i' h
  by_contra hne
  have h1 := tgt_mem (dr := dr) o i
  rw [h] at h1
  exact rray_disj hne h1 (tgt_mem o i')

/-- The fan of `o` has `x` red targets. -/
theorem card_Tg (o : Fin BandKind.planar.openings) : (dr.Tg o).card = x := by
  classical
  unfold Tg
  rw [Finset.card_image_of_injective _ (tgt_injective o), Finset.card_univ, Fintype.card_fin]

/-- Every red target lies in the component of `z`. -/
theorem Tg_sub_VH {o : Fin BandKind.planar.openings} {z : ℕ} (hz : ReachX sp o z) :
    dr.Tg o ⊆ VH sp o z := by
  intro v hv
  obtain ⟨i, rfl⟩ := (mem_Tg (dr := dr)).mp hv
  exact (mem_VH sp).mpr (walkIn_target sp hz i)

/-! ## The cycle argument -/

/-- A cycle `D_{ℓ+1}` of `o` with `x ≤ ℓ ≤ 2x - 1` lies in the fan network of `o`. -/
theorem Dcyc_HV {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} (h1 : I.lvx < ℓ)
    (h2 : ℓ ≤ I.lv2) {v : ℕ} (hv : v ∈ (dr.pic.Dcyc o ℓ).verts) : v ∈ HV sp o := by
  have ha := annulus_of_Dcyc h1 h2 hv
  exact ⟨(mem_regionV_2x).mpr (Or.inr ⟨o, ha.1⟩), annulus_not_sep sp ha, preSide_annulus sp ha⟩

/-- The fan network of `o` misses the annulus of the other opening. -/
theorem HV_not_annulus {o o' : Fin BandKind.planar.openings} (hne : o ≠ o') {v : ℕ}
    (hv : v ∈ HV sp o) (ha : dr.Annulus o' v) : False := by
  have h := hv.2.2
  rw [preSide_annulus sp ha] at h
  exact hne (Option.some_injective _ h).symm

variable (dr) in
/-- The cycle of level `ℓ` with the red leg `i`: the cycle `D_{ℓ+1}` of `o` and the part of the leg
from the boundary cycle `D_{2x}` to this cycle. -/
def ringSet (o : Fin BandKind.planar.openings) (ℓ : Fin (3 * x + 2)) (i : Fin x) : Set ℕ :=
  {v | v ∈ (dr.pic.Dcyc o ℓ).verts ∨ ∃ j, dr.e2 o i ≤ j ∧ j ≤ dr.pic.entry o (dr.redK o i) ℓ ∧
    (dr.rray o i).verts.getD j 0 = v}

theorem entry_le_ex {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} (h1 : I.lvx < ℓ)
    (i : Fin x) : dr.pic.entry o (dr.redK o i) ℓ ≤ dr.ex o i :=
  le_of_lt (dr.pic.entry_lt h1)

theorem e2_le_entry {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} (h2 : ℓ ≤ I.lv2)
    (i : Fin x) : dr.e2 o i ≤ dr.pic.entry o (dr.redK o i) ℓ := by
  rcases Fin.lt_or_eq_of_le h2 with h | h
  · exact le_of_lt (dr.pic.entry_lt h)
  · unfold e2; rw [h]

theorem ringSet_HV {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} (h1 : I.lvx < ℓ)
    (h2 : ℓ ≤ I.lv2) (i : Fin x) {v : ℕ} (hv : v ∈ dr.ringSet o ℓ i) : v ∈ HV sp o := by
  rcases hv with hv | ⟨j, hj1, hj2, rfl⟩
  · exact Dcyc_HV sp h1 h2 hv
  · exact rray_HV sp hj1 (le_trans hj2 (entry_le_ex h1 i))

/-- Every vertex of the cycle is joined inside it to the red target of the leg. -/
theorem ringSet_walk {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} (h1 : I.lvx < ℓ)
    (h2 : ℓ ≤ I.lv2) (i : Fin x) {v : ℕ} (hv : v ∈ dr.ringSet o ℓ i) :
    WalkIn (dr.GH o).adj (dr.ringSet o ℓ i) v (dr.tgt o i) := by
  have hlt := cut_lt_rray (dr := dr) o i
  have hen := entry_le_ex (dr := dr) (o := o) h1 i
  have hex := ex_le_cut (dr := dr) o i
  have he2 := e2_le_entry (dr := dr) (o := o) h2 i
  have hpath := rray_path (dr := dr) o i
  have hEL := hpath.2.2.1
  wr_set a := dr.pic.entry o (dr.redK o i) ℓ with ha
  -- along the leg between its entries into `D_{2x}` and into the cycle
  have hleg : ∀ j, dr.e2 o i ≤ j → j ≤ a →
      WalkIn (dr.GH o).adj (dr.ringSet o ℓ i) ((dr.rray o i).verts.getD j 0) (dr.tgt o i) := by
    intro j hj1 hj2
    have hsub := Path.subpath_isPathIn hpath he2 (by wr_omega)
    have hsubE : ∀ e ∈ ((dr.rray o i).subpath (dr.e2 o i) a).edges, e ∈ dr.EH o := by
      intro e he
      obtain ⟨q, _, hq, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff he2 (by wr_omega) e).mp he
      exact Or.inr ⟨i, q, by wr_omega, List.getD_eq_getElem _ _ hqlt⟩
    have hlen := Path.subpath_verts_length (dr.rray o i) (dr.e2 o i) a
    have h3 := Path.walkIn_keepEdges hsub hsubE (j - dr.e2 o i) 0 (by wr_omega) (by wr_omega)
    rw [Path.subpath_verts_getElem (by wr_omega) (by wr_omega),
      Path.subpath_verts_getElem (by wr_omega) (by wr_omega)] at h3
    have e1 : dr.e2 o i + (j - dr.e2 o i) = j := by wr_omega
    have e2 : dr.e2 o i + 0 = dr.e2 o i := by wr_omega
    simp only [e1, e2] at h3
    unfold tgt
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    refine h3.mono le_rfl fun y hy => ?_
    obtain ⟨q, hq1, hq, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff he2 (by wr_omega) y).mp hy
    exact Or.inr ⟨q, hq1, hq, List.getD_eq_getElem _ _ hqlt⟩
  rcases hv with hv | ⟨j, hj1, hj2, rfl⟩
  · have hD : (dr.rray o i).verts.getD a 0 ∈ (dr.pic.Dcyc o ℓ).verts :=
      (dr.pic.entry_spec o (dr.redK o i) ℓ).2.1
    have hc := Cycle.walkIn_keepEdges (dr.pic.Dcyc_cycle o ℓ).1 (E := dr.EH o)
      (fun e he => Or.inl ((mem_regionE_2x).mpr
        (Or.inr ⟨o, dr.pic.inside_le_edges h2 ((dr.pic.Dcyc_in_inside o ℓ).2 e he)⟩))) hv hD
    exact (hc.mono le_rfl fun y hy => Or.inl hy).trans (hleg a he2 le_rfl)
  · exact hleg j hj1 hj2

/-- Fewer than `x - 1` vertices miss some cycle `D_{ℓ+1}` of `o` with `x ≤ ℓ < 2x - 1`: the cycles
are disjoint. -/
theorem exists_level_free (o : Fin BandKind.planar.openings) (S : Finset ℕ)
    (hS : S.card + 1 < x) :
    ∃ ℓ : Fin (3 * x + 2), I.lvx < ℓ ∧ ℓ < I.lv2 ∧ ∀ v ∈ (dr.pic.Dcyc o ℓ).verts, v ∉ S := by
  classical
  by_contra hno
  push Not at hno
  have hall : ∀ j : Fin (x - 1), ∃ v ∈ (dr.pic.Dcyc o ⟨x + j.1, by wr_omega⟩).verts, v ∈ S :=
    fun j => hno ⟨x + j.1, by wr_omega⟩ (by show x - 1 < x + j.1; wr_omega)
      (by show x + j.1 < 2 * x - 1; have := j.2; wr_omega)
  choose f hfD hfS using hall
  have hcard : (Finset.univ : Finset (Fin (x - 1))).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f (fun j _ => hfS j) ?_
    intro j _ j' _ h
    by_contra hne
    have hne' : j.1 ≠ j'.1 := fun e => hne (Fin.ext e)
    have hD := hfD j
    have hD' := hfD j'
    rw [h] at hD
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact dr.pic.not_Dcyc_of_lt (i := ⟨x + j.1, by wr_omega⟩) (j := ⟨x + j'.1, by wr_omega⟩)
        (by show x + j.1 < x + j'.1; wr_omega) (dr.pic.Dcyc_sub_inside hD) hD'
    · exact dr.pic.not_Dcyc_of_lt (i := ⟨x + j'.1, by wr_omega⟩) (j := ⟨x + j.1, by wr_omega⟩)
        (by show x + j'.1 < x + j.1; wr_omega) (dr.pic.Dcyc_sub_inside hD') hD
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  wr_omega

/-- Fewer than `x` vertices miss some red leg of gap `o`: the legs are disjoint. -/
theorem exists_leg_free (o : Fin BandKind.planar.openings) (S : Finset ℕ) (hS : S.card < x) :
    ∃ i : Fin x, ∀ v ∈ (dr.rray o i).verts, v ∉ S := by
  classical
  by_contra hno
  push Not at hno
  choose f hfR hfS using hno
  have hcard : (Finset.univ : Finset (Fin x)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f (fun j _ => hfS j) ?_
    intro j _ j' _ h
    by_contra hne
    have hR := hfR j
    rw [h] at hR
    exact rray_disj hne hR (hfR j')
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  wr_omega

/-- A walk inside a set that misses `S` and lies in `V` stays in `A` once it starts there, when no
edge joins `A \ S` to `V \ A`. -/
theorem walk_stays {G : SimpleGraph ℕ} {Rs : Set ℕ} {A S V : Finset ℕ}
    (hno : ∀ u ∈ A \ S, ∀ v ∈ V \ A, ¬ G.Adj u v) (hRV : ∀ r ∈ Rs, r ∈ V)
    (hRS : ∀ r ∈ Rs, r ∉ S) :
    ∀ {a b : ℕ} (w : G.Walk a b), (∀ y ∈ w.support, y ∈ Rs) → a ∈ A → b ∈ A := by
  intro a b w
  induction w with
  | nil => exact fun _ ha => ha
  | @cons u v' _ hadj rest ih =>
    intro hw ha
    refine ih (fun y hy => hw y (by simp [hy])) ?_
    by_contra hv
    have hu := hw u (by simp)
    have hv' := hw v' (by simp)
    exact hno u (Finset.mem_sdiff.mpr ⟨ha, hRS u hu⟩) v'
      (Finset.mem_sdiff.mpr ⟨hRV v' hv', hv⟩) hadj

/-- A walk of the fan network inside a set off the cycles `D_{ℓ+1}` stays in the inner region at
level `ℓ + 1`. -/
theorem walk_region {o : Fin BandKind.planar.openings} {ℓ : Fin (3 * x + 2)} {Rs : Set ℕ}
    (hRs : ∀ r ∈ Rs, r ∈ HV sp o ∧ ∀ o', r ∉ (dr.pic.Dcyc o' ℓ).verts) :
    ∀ {a b : ℕ} (w : (dr.GH o).adj.Walk a b), (∀ y ∈ w.support, y ∈ Rs) →
      (a ∈ dr.pic.Vout ∨ ∃ o', a ∈ (dr.pic.inside o' ℓ).verts) →
      (b ∈ dr.pic.Vout ∨ ∃ o', b ∈ (dr.pic.inside o' ℓ).verts) := by
  intro a b w
  induction w with
  | nil => exact fun _ ha => ha
  | @cons u v' _ hadj rest ih =>
    intro hw ha
    refine ih (fun y hy => hw y (by simp [hy])) ?_
    have hu := hRs u (hw u (by simp))
    have hv := hRs v' (hw v' (by simp))
    obtain ⟨_, j, _, hJ⟩ := Graph.keepEdges_adj.mp hadj
    exact dr.pic.region_step (e := j.1) (h := j.2) hJ (HV_not_Z sp hu.1) (HV_not_Z sp hv.1) ha hu.2

/-- The red target of a leg lies on the boundary cycle `D_{2x}`. -/
theorem tgt_rim (o : Fin BandKind.planar.openings) (i : Fin x) :
    dr.tgt o i ∈ (dr.pic.Dcyc o I.lv2).verts :=
  (dr.pic.entry_spec o (dr.redK o i) I.lv2).2.1

/-- A neighbour in the fan network of a vertex of the component of `z` is in the component. -/
theorem VH_of_adj {o : Fin BandKind.planar.openings} {z u v : ℕ} (hu : u ∈ VH sp o z)
    (hv : v ∈ HV sp o) (h : (dr.GH o).adj.Adj u v) : v ∈ VH sp o z :=
  (mem_VH sp).mpr (((mem_VH sp).mp hu).trans (WalkIn.of_adj h (VH_sub_HV sp hu) hv))

/-! ## The cut -/

/-- **The cut of the fan of `o` at `z`**: a connected set `A` of the fan network
around `z`, with no edge from `A - S` to the rest of the network, a cut `S ⊆ A` of size
`k = 2B - 1`, and `k` disjoint tails outside `A` from neighbours of distinct vertices of `S` to
distinct red targets. The set `A` misses the boundary cycles `D_{2x}`. -/
structure FanCut (o : Fin BandKind.planar.openings) (z : ℕ) where
  A : Finset ℕ
  S : Finset ℕ
  z_mem : z ∈ A
  S_sub : S ⊆ A
  S_card : S.card = 2 * B - 1
  A_conn : ((dr.GH o).adj.induce (A : Set ℕ)).Connected
  A_HV : ∀ a ∈ A, a ∈ HV sp o
  A_off_rim : ∀ a ∈ A, ∀ o', a ∉ (dr.pic.Dcyc o' I.lv2).verts
  closed : ∀ u ∈ A, u ∉ S → ∀ v ∈ HV sp o, (dr.GH o).adj.Adj u v → v ∈ A
  tl : Fin (2 * B - 1) → Path
  tlIdx : Fin (2 * B - 1) → Fin x
  tl_path : ∀ j, (tl j).IsPathIn I.S.graph {v | v ∈ HV sp o ∧ v ∉ A} (dr.EH o)
  tl_last : ∀ j, (tl j).last = dr.tgt o (tlIdx j)
  tl_tgt : ∀ j, ∀ v ∈ (tl j).verts, v ∈ dr.Tg o → v = (tl j).last
  tl_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint {v | v ∈ (tl j₁).verts} {v | v ∈ (tl j₂).verts}
  att : Fin (2 * B - 1) → ℕ
  att_spec : ∀ j, ∃ h : att j < I.S.graph.m, att j ∈ dr.EH o ∧
    ∃ a ∈ S, Joins (I.S.graph.edge ⟨att j, h⟩) a (tl j).first

/-- **A cut from a largest minimum source side**. Let `A` be a largest minimum
source side of the component of `z` against the red targets, with its cut `S` of size `k`
(the conclusion of `largestMinSourceSide`). The flow gives the tails. A cycle `D_{ℓ+1}`
of `o` strictly between the boundary cycles misses `S`, and so does some red leg. Their cycle is
joined to a red target outside `A`, so it misses `A`. Then the connected set `A`, which contains
`z`, stays in the inner region at level `ℓ + 1`, off the boundary cycles `D_{2x}`. -/
theorem fanCut_of {o : Fin BandKind.planar.openings} {z : ℕ} (hz : ReachX sp o z)
    (hx : 2 * B + 2 ≤ x) {A S : Finset ℕ}
    (hout : z ∈ A ∧ S ⊆ A ∧ A ⊆ VH sp o z ∧ S.card = 2 * B - 1 ∧
      ((dr.GH o).adj.induce (A : Set ℕ)).Connected ∧ (∀ t ∈ dr.Tg o, t ∈ A → t ∈ S) ∧
      (∀ u ∈ A \ S, ∀ v ∈ VH sp o z \ A, ¬ (dr.GH o).adj.Adj u v) ∧
      (dr.GH o).HasDisjointPathsIn ((VH sp o z \ A) ∪ S) S (dr.Tg o) (2 * B - 1)) :
    ∃ fc : FanCut sp o z, fc.A = A ∧ fc.S = S := by
  classical
  have hB := I.hB
  have hzHV : z ∈ HV sp o := HV_of_reachX sp hz
  obtain ⟨hzA, hSA, hAV, hS_card, hA_conn, hTS, hno, hflow⟩ := hout
  have hA_HV : ∀ a ∈ A, a ∈ HV sp o := fun a ha => VH_sub_HV sp (hAV ha)
  -- the cycle argument
  obtain ⟨ℓ, h1, h2, hℓS⟩ := exists_level_free (dr := dr) o S (by wr_omega)
  obtain ⟨i, hiS⟩ := exists_leg_free (dr := dr) o S (by wr_omega)
  have h2' : ℓ ≤ I.lv2 := le_of_lt h2
  have htA : dr.tgt o i ∉ A := fun h => hiS _ (tgt_mem o i) (hTS _ ((mem_Tg (dr := dr)).mpr
    ⟨i, rfl⟩) h)
  have hring_S : ∀ r ∈ dr.ringSet o ℓ i, r ∉ S := by
    rintro r (hr | ⟨j, hj1, hj2, rfl⟩)
    · exact hℓS r hr
    · exact hiS _ (rray_getD_mem o i (le_trans hj2 (dr.pic.entry_spec o _ ℓ).1))
  have htV : dr.tgt o i ∈ VH sp o z := Tg_sub_VH sp hz ((mem_Tg (dr := dr)).mpr ⟨i, rfl⟩)
  have hring_V : ∀ r ∈ dr.ringSet o ℓ i, r ∈ VH sp o z := fun r hr =>
    (mem_VH sp).mpr (((mem_VH sp).mp htV).trans
      ((ringSet_walk h1 h2' i hr).mono le_rfl fun y hy => ringSet_HV sp h1 h2' i hy).symm)
  have hring_A : ∀ r ∈ dr.ringSet o ℓ i, r ∉ A := by
    intro r hr hrA
    obtain ⟨w, hw⟩ := ringSet_walk h1 h2' i hr
    exact htA (walk_stays hno (fun y hy => hring_V y hy) (fun y hy => hring_S y hy) w hw hrA)
  -- `A` stays inside the cycle
  have hA_Dcyc : ∀ a ∈ A, ∀ o', a ∉ (dr.pic.Dcyc o' ℓ).verts := by
    intro a ha o' hD
    by_cases hoo : o = o'
    · subst hoo; exact hring_A a (Or.inl hD) ha
    · exact HV_not_annulus sp hoo (hA_HV a ha) (annulus_of_Dcyc h1 h2' hD)
  have hz_reg : z ∈ dr.pic.Vout ∨ ∃ o', z ∈ (dr.pic.inside o' ℓ).verts := by
    rcases (dr.mem_regionV_x).mp (reachX_mem sp hz).1 with h | ⟨o', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨o', dr.pic.inside_le (le_of_lt h1) h⟩
  have hA_reg : ∀ a ∈ A, a ∈ dr.pic.Vout ∨ ∃ o', a ∈ (dr.pic.inside o' ℓ).verts := by
    intro a ha
    obtain ⟨w⟩ := hA_conn.preconnected ⟨z, hzA⟩ ⟨a, ha⟩
    have hw := WalkIn.of_induce_walk w
    obtain ⟨w', hw'⟩ := hw
    exact walk_region sp (Rs := (A : Set ℕ)) (fun r hr => ⟨hA_HV r hr, hA_Dcyc r hr⟩) w' hw' hz_reg
  have hA_rim : ∀ a ∈ A, ∀ o', a ∉ (dr.pic.Dcyc o' I.lv2).verts := by
    intro a ha o' hD
    rcases hA_reg a ha with hV | ⟨o'', h⟩
    · exact dr.pic.Dcyc_not_Vout hD hV
    · by_cases hoo : o'' = o'
      · subst hoo; exact dr.pic.not_Dcyc_of_lt h2 h hD
      · exact dr.pic.inside_disj hoo h (dr.pic.inside_le le_rfl (dr.pic.Dcyc_sub_inside hD))
  have hST : Disjoint S (dr.Tg o) := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    obtain ⟨i', rfl⟩ := (mem_Tg (dr := dr)).mp hvT
    exact hA_rim _ (hSA hvS) o (tgt_rim o i')
  -- the tails
  obtain ⟨tails, attach, attSrc, htP, htL, htD, hsrcS, -, hatt⟩ :=
    largestMinSourceSide_tails hS_card hST hflow
  have hcut : ∀ j, ∃ Q : Path, Q.IsPathIn I.S.graph {v | v ∈ HV sp o ∧ v ∉ A} (dr.EH o) ∧
      Q.first = (tails j).first ∧ Q.last ∈ (dr.Tg o : Set ℕ) ∧
      (∀ v ∈ Q.verts, v ∈ (tails j).verts) ∧ ∀ v ∈ Q.verts, v ∈ (dr.Tg o : Set ℕ) → v = Q.last := by
    intro j
    obtain ⟨P', hP'v, hP'⟩ := Path.of_keepEdges (htP j)
    have hP'' : P'.IsPathIn I.S.graph {v | v ∈ HV sp o ∧ v ∉ A} (dr.EH o) := by
      refine ⟨hP'.1, hP'.2.1, hP'.2.2.1, fun v hv => ?_, hP'.2.2.2.2⟩
      obtain ⟨hv1, hv2⟩ := hP'.2.2.2.1 v hv
      exact ⟨VH_sub_HV sp hv1, hv2⟩
    have hl : P'.last = (tails j).last := by unfold Path.last; rw [hP'v]
    have hf : P'.first = (tails j).first := by unfold Path.first; rw [hP'v]
    obtain ⟨Q, hQ, hQf, hQl, hQv, hQt⟩ := Path.truncate hP'' (dr.Tg o : Set ℕ)
      (by rw [hl]; exact htL j)
    exact ⟨Q, hQ, hQf.trans hf, hQl, fun v hv => hP'v ▸ hQv v hv, hQt⟩
  choose tl htl_path htl_first htl_last htl_sub htl_tgt using hcut
  have hidx : ∀ j, ∃ i, dr.tgt o i = (tl j).last := fun j => (mem_Tg (dr := dr)).mp (htl_last j)
  choose tlIdx htlIdx using hidx
  have hattE : ∀ j, ∃ e : Fin I.S.graph.m, e.1 ∈ dr.EH o ∧
      Joins (I.S.graph.edge e) (attSrc j) (tl j).first := by
    intro j
    obtain ⟨h, hJ⟩ := hatt j
    obtain ⟨e, heE, he⟩ := Graph.mem_keepEdges.mp
      (List.getElem_mem h : (dr.GH o).edges[attach j] ∈ (dr.GH o).edges)
    refine ⟨e, heE, ?_⟩
    rw [he, htl_first]
    exact hJ
  choose att hattE' hattJ using hattE
  refine ⟨⟨A, S, hzA, hSA, hS_card, hA_conn, hA_HV, hA_rim, ?_, tl, tlIdx, htl_path,
    fun j => (htlIdx j).symm, htl_tgt, ?_, fun j => (att j).1, fun j => ?_⟩, rfl, rfl⟩
  · intro u hu huS v hv hadj
    by_contra hvA
    exact hno u (Finset.mem_sdiff.mpr ⟨hu, huS⟩) v
      (Finset.mem_sdiff.mpr ⟨VH_of_adj sp (hAV hu) hv hadj, hvA⟩) hadj
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp (htD j₁ j₂ hne) (htl_sub j₁ v h1) (htl_sub j₂ v h2)
  · exact ⟨(att j).2, hattE' j, attSrc j, hsrcS j, hattJ j⟩

/-- **The cut exists**: the largest minimum source side (`largestMinSourceSide`) of the component
of `z` against the red targets gives the set and the cut of `fanCut_of`. -/
theorem exists_fanCut {o : Fin BandKind.planar.openings} {z : ℕ} (hz : ReachX sp o z)
    (hx : 2 * B + 2 ≤ x) : Nonempty (FanCut sp o z) := by
  classical
  have hB := I.hB
  have hzHV : z ∈ HV sp o := HV_of_reachX sp hz
  obtain ⟨A, S, hout⟩ :=
    largestMinSourceSide (G := dr.GH o) (k := 2 * B - 1) (z_mem_VH sp hzHV) (Tg_sub_VH sp hz)
      (by wr_omega) (by rw [card_Tg]; wr_omega) (VH_conn sp hzHV)
  obtain ⟨fc, -, -⟩ := fanCut_of sp hz hx hout
  exact ⟨fc⟩

end Drawn

end SplitInput

end

end MinorDecomp
