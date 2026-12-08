module

public import MinorDecomp.Nest.Lemma108Sep
import MinorDecomp.Wram.FastArithHook

/-!
# The sides after the separation

After the separation of the two openings (Lemma 10.8) each component of `J - Z₂`
that meets a boundary cycle `D_x` goes to the side of that boundary cycle. This file defines these
sides and checks that they agree along the edges of the inner region.

* `levelSide`: the side of a vertex of the inner region at level `x`. A vertex gets opening `o`
  when a path of the region from the boundary cycle `D_x` of `o` reaches it in `J - Z₂`. It cannot
  get both openings, since `Z₂` separates the two boundary cycles (`exists_sep`).
* `preSide`: the side at level `2x`, before the fans. The annulus of `o` between `D_x` and
  `D_{2x}` goes to `o`, and the rest of the region keeps its level-`x` side.
* `preSide_edge`: the two ends of an edge of the region at level `2x` that miss `Z₂` have the same
  side.
-/

namespace MinorDecomp

@[expose] public section

namespace Graph

theorem keepEdges_mono {G : Graph} {E E' : Set ℕ} (h : E ⊆ E') :
    (G.keepEdges E).adj ≤ (G.keepEdges E').adj := by
  intro u v huv
  obtain ⟨hne, j, hj, hJ⟩ := keepEdges_adj.mp huv
  exact keepEdges_adj.mpr ⟨hne, j, h hj, hJ⟩

end Graph

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

theorem lv2_lt (_I : SplitInput p B x M) : 2 * x - 1 < 3 * x + 2 := by wr_omega

/-- The level of the boundary cycle `D_{2x}`. -/
def lv2 (I : SplitInput p B x M) : Fin (3 * x + 2) := ⟨2 * x - 1, I.lv2_lt⟩

namespace Drawn

variable (dr : I.Drawn D)

/-- A separation of the two boundary cycles `D_x`, as given by `exists_sep`. -/
structure Sep where
  /-- The deleted vertices `Z₂`. -/
  Z : Finset ℕ
  card_lt : Z.card < 2 * B - 1
  sub : Z ⊆ dr.VJF \ (dr.rimF opL ∪ dr.rimF opR)
  sep : dr.net.IsSeparatorIn dr.VJF (dr.rimF opL) (dr.rimF opR) Z

theorem exists_Sep (hBx : 2 * B + 2 ≤ x) : Nonempty dr.Sep := by
  obtain ⟨Z, h1, h2, h3⟩ := dr.exists_sep hBx
  exact ⟨⟨Z, h1, h2, h3⟩⟩

variable {dr}

/-- The graph of the region edges at level `x`. -/
noncomputable def Gx (dr : I.Drawn D) : SimpleGraph ℕ :=
  (I.S.graph.keepEdges (dr.pic.regionE x)).adj

theorem Gx_le_net : dr.Gx ≤ dr.net.adj := Graph.keepEdges_mono fun _ h => Or.inl h

variable (sp : dr.Sep)

theorem sep_mem {z : ℕ} (hz : z ∈ sp.Z) :
    z ∈ dr.pic.regionV x ∧ z ∉ (dr.pic.Dcyc opL I.lvx).verts ∧
      z ∉ (dr.pic.Dcyc opR I.lvx).verts := by
  have h := Finset.mem_sdiff.mp (sp.sub hz)
  refine ⟨dr.mem_VJF.mp h.1, fun h' => h.2 ?_, fun h' => h.2 ?_⟩
  · exact Finset.mem_union_left _ (dr.mem_rimF.mpr h')
  · exact Finset.mem_union_right _ (dr.mem_rimF.mpr h')

/-- A vertex of the boundary cycle `D_x` of `o` is not deleted. -/
theorem rim_not_sep {o : Fin BandKind.planar.openings} {v : ℕ}
    (hv : v ∈ (dr.pic.Dcyc o I.lvx).verts) : v ∉ sp.Z := fun hz => by
  have h := sep_mem sp hz
  rcases op_cases o with rfl | rfl
  · exact h.2.1 hv
  · exact h.2.2 hv

/-- **No walk of `J - Z₂` joins the two boundary cycles `D_x`.** -/
theorem no_walk_LR {u v : ℕ} (w : dr.Gx.Walk u v) (hu : u ∈ (dr.pic.Dcyc opL I.lvx).verts)
    (hv : v ∈ (dr.pic.Dcyc opR I.lvx).verts)
    (hw : ∀ y ∈ w.support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z) : False := by
  let w' := w.mapLe Gx_le_net
  have hw' : ∀ y ∈ w'.support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z := by
    intro y hy
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hy
    exact hw y hy
  let q := w'.toPath
  have hq : ∀ y ∈ q.1.support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z := fun y hy =>
    hw' y (w'.support_toPath_subset_support hy)
  obtain ⟨y, hy, hyZ⟩ := sp.sep.2 u (dr.mem_rimF.mpr hu) v (dr.mem_rimF.mpr hv) q.1 q.2
    (fun y hy => dr.mem_VJF.mpr (hq y hy).1)
  exact (hq y hy).2 hyZ

/-! ## The sides at level `x` -/

/-- Vertex `v` is reached from the boundary cycle `D_x` of `o` in `J - Z₂`. -/
def ReachX (o : Fin BandKind.planar.openings) (v : ℕ) : Prop :=
  ∃ u ∈ (dr.pic.Dcyc o I.lvx).verts, ∃ w : dr.Gx.Walk u v,
    ∀ y ∈ w.support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z

theorem reachX_mem {o : Fin BandKind.planar.openings} {v : ℕ} (h : ReachX sp o v) :
    v ∈ dr.pic.regionV x ∧ v ∉ sp.Z := by
  obtain ⟨_, _, w, hw⟩ := h
  exact hw v w.end_mem_support

theorem reachX_unique {o o' : Fin BandKind.planar.openings} {v : ℕ} (h : ReachX sp o v)
    (h' : ReachX sp o' v) : o = o' := by
  by_contra hne
  obtain ⟨u, hu, w, hw⟩ := h
  obtain ⟨u', hu', w', hw'⟩ := h'
  have hall : ∀ y ∈ (w.append w'.reverse).support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z := by
    intro y hy
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hy
    rcases hy with hy | hy
    · exact hw y hy
    · exact hw' y hy
  rcases op_cases o with rfl | rfl <;> rcases op_cases o' with rfl | rfl
  · exact hne rfl
  · exact no_walk_LR sp _ hu hu' hall
  · have hall' : ∀ y ∈ (w.append w'.reverse).reverse.support,
        y ∈ dr.pic.regionV x ∧ y ∉ sp.Z := by
      intro y hy
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
      exact hall y hy
    exact no_walk_LR sp _ hu' hu hall'
  · exact hne rfl

theorem reachX_rim {o : Fin BandKind.planar.openings} {v : ℕ}
    (hv : v ∈ (dr.pic.Dcyc o I.lvx).verts) : ReachX sp o v := by
  refine ⟨v, hv, SimpleGraph.Walk.nil, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
  subst hy
  exact ⟨(dr.mem_regionV_x).mpr (Or.inr ⟨o, dr.pic.Dcyc_sub_inside hv⟩), rim_not_sep sp hv⟩

/-- One step of `J - Z₂` keeps the reach. -/
theorem reachX_step {o : Fin BandKind.planar.openings} {a b : ℕ} (h : ReachX sp o a)
    (hab : dr.Gx.Adj a b) (hb : b ∈ dr.pic.regionV x) (hbZ : b ∉ sp.Z) : ReachX sp o b := by
  obtain ⟨u, hu, w, hw⟩ := h
  refine ⟨u, hu, w.concat hab, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hw y hy
  · exact ⟨hb, hbZ⟩

/-- The side of a vertex at level `x`: the opening whose boundary cycle `D_x` reaches it in
`J - Z₂`, if any. -/
noncomputable def levelSide (v : ℕ) : Option (Fin BandKind.planar.openings) := by
  classical
  exact if h : ∃ o, ReachX sp o v then some (Classical.choose h) else none

theorem levelSide_eq {o : Fin BandKind.planar.openings} {v : ℕ} (h : ReachX sp o v) :
    levelSide sp v = some o := by
  classical
  have hex : ∃ o, ReachX sp o v := ⟨o, h⟩
  unfold levelSide
  simp only [hex, ↓reduceDIte]
  exact congrArg some (reachX_unique sp (Classical.choose_spec hex) h)

theorem levelSide_some {o : Fin BandKind.planar.openings} {v : ℕ}
    (h : levelSide sp v = some o) : ReachX sp o v := by
  classical
  unfold levelSide at h
  split_ifs at h with hex
  · cases h
    exact Classical.choose_spec hex

/-- The ends of an edge of the region at level `x` that miss `Z₂` have the same side. -/
theorem levelSide_edge {e : ℕ} (he : e ∈ dr.pic.regionE x) (h : e < I.S.graph.m)
    (h1 : (I.S.graph.edge ⟨e, h⟩).1 ∉ sp.Z) (h2 : (I.S.graph.edge ⟨e, h⟩).2 ∉ sp.Z) :
    levelSide sp (I.S.graph.edge ⟨e, h⟩).1 = levelSide sp (I.S.graph.edge ⟨e, h⟩).2 := by
  obtain ⟨h', r1, r2⟩ := dr.pic.regionE_ends he
  wr_set a := (I.S.graph.edge ⟨e, h⟩).1 with ha
  wr_set b := (I.S.graph.edge ⟨e, h⟩).2 with hb
  by_cases hab : a = b
  · rw [hab]
  have hadj : dr.Gx.Adj a b :=
    Graph.keepEdges_adj.mpr ⟨hab, ⟨e, h⟩, he, Or.inl ⟨rfl, rfl⟩⟩
  have r1' : a ∈ dr.pic.regionV x := r1
  have r2' : b ∈ dr.pic.regionV x := r2
  have key : ∀ o, levelSide sp a = some o ↔ levelSide sp b = some o := fun o =>
    ⟨fun hs => levelSide_eq sp (reachX_step sp (levelSide_some sp hs) hadj r2' h2),
      fun hs => levelSide_eq sp (reachX_step sp (levelSide_some sp hs) hadj.symm r1' h1)⟩
  cases hA : levelSide sp a with
  | none =>
    cases hB : levelSide sp b with
    | none => rfl
    | some o => exact absurd ((key o).mpr hB) (by rw [hA]; simp)
  | some o => exact ((key o).mp hA).symm

/-! ## The sides at level `2x`, before the fans -/

theorem lvx_lt_lv2 : I.lvx < I.lv2 := by
  show x - 1 < 2 * x - 1
  have := I.x_pos
  wr_omega

theorem lv2_succ : I.lv2.1 + 1 = 2 * x := by
  have := I.x_pos
  simp only [lv2]
  wr_omega

theorem mem_regionV_2x {v : ℕ} :
    v ∈ dr.pic.regionV (2 * x) ↔ v ∈ dr.pic.Vout ∨ ∃ o, v ∈ (dr.pic.inside o I.lv2).verts :=
  dr.pic.mem_regionV (m := 2 * x) (by have := I.x_pos; wr_omega) I.lv2_lt

theorem mem_regionE_2x {e : ℕ} :
    e ∈ dr.pic.regionE (2 * x) ↔ e ∈ dr.pic.Eout ∨ ∃ o, e ∈ (dr.pic.inside o I.lv2).edges :=
  dr.pic.mem_regionE (m := 2 * x) (by have := I.x_pos; wr_omega) I.lv2_lt

variable (dr) in
/-- The annulus of `o` between `D_x` and `D_{2x}`: its closed level-`2x` inside outside the inner
region at level `x`. -/
def Annulus (o : Fin BandKind.planar.openings) (v : ℕ) : Prop :=
  v ∈ (dr.pic.inside o I.lv2).verts ∧ v ∉ dr.pic.regionV x

theorem annulus_unique {o o' : Fin BandKind.planar.openings} {v : ℕ} (h : dr.Annulus o v)
    (h' : dr.Annulus o' v) : o = o' := by
  by_contra hne
  exact dr.pic.inside_disj hne h.1 h'.1

/-- A vertex of the region at level `x` that lies in the closed level-`2x` inside of `o` lies in
its closed level-`x` inside. -/
theorem inside_x_of {o : Fin BandKind.planar.openings} {v : ℕ}
    (h2 : v ∈ (dr.pic.inside o I.lv2).verts) (hx : v ∈ dr.pic.regionV x) :
    v ∈ (dr.pic.inside o I.lvx).verts := by
  rcases (dr.mem_regionV_x).mp hx with hV | ⟨o', h'⟩
  · exact (dr.pic.opening_mem (dr.pic.Vout_inside o I.lv2 v hV h2) I.lvx).1
  · by_cases hoo : o = o'
    · subst hoo; exact h'
    · exact (dr.pic.inside_disj hoo h2 (dr.pic.inside_le (le_of_lt lvx_lt_lv2) h')).elim

theorem annulus_not_sep {o : Fin BandKind.planar.openings} {v : ℕ} (h : dr.Annulus o v) :
    v ∉ sp.Z := fun hz => h.2 (sep_mem sp hz).1

/-- The side of a vertex at level `2x` before the fans: `o` on the annulus of `o`, and the level-`x`
side elsewhere. -/
noncomputable def preSide (v : ℕ) : Option (Fin BandKind.planar.openings) := by
  classical
  exact if h : ∃ o, dr.Annulus o v then some (Classical.choose h) else levelSide sp v

theorem preSide_annulus {o : Fin BandKind.planar.openings} {v : ℕ} (h : dr.Annulus o v) :
    preSide sp v = some o := by
  classical
  have hex : ∃ o, dr.Annulus o v := ⟨o, h⟩
  unfold preSide
  simp only [hex, ↓reduceDIte]
  exact congrArg some (annulus_unique (Classical.choose_spec hex) h)

theorem preSide_of_regionV {v : ℕ} (hv : v ∈ dr.pic.regionV x) :
    preSide sp v = levelSide sp v := by
  classical
  have hex : ¬ ∃ o, dr.Annulus o v := fun ⟨_, h⟩ => h.2 hv
  unfold preSide
  simp only [hex, ↓reduceDIte]

/-- The boundary cycle `D_{2x}` of `o` lies in the annulus of `o`. -/
theorem annulus_rim {o : Fin BandKind.planar.openings} {v : ℕ}
    (hv : v ∈ (dr.pic.Dcyc o I.lv2).verts) : dr.Annulus o v := by
  refine ⟨dr.pic.Dcyc_sub_inside hv, fun hx => ?_⟩
  rcases (dr.mem_regionV_x).mp hx with hV | ⟨o', h'⟩
  · exact dr.pic.Dcyc_not_Vout hv hV
  · by_cases hoo : o = o'
    · subst hoo; exact dr.pic.not_Dcyc_of_lt lvx_lt_lv2 h' hv
    · exact dr.pic.inside_disj hoo (dr.pic.Dcyc_sub_inside hv)
        (dr.pic.inside_le (le_of_lt lvx_lt_lv2) h')

/-- **The ends of an edge of the region at level `2x` that miss `Z₂` have the same side.** An
outstanding edge is an edge of the region at level `x`. An edge of the closed level-`2x` inside of
`o` with both ends in the region at level `x` is an edge of that region unless both ends lie on
the boundary cycle `D_x` of `o`, by the separation at level `x`. An edge from the region at level
`x` into the annulus starts on the boundary cycle `D_x`, for the same reason. -/
theorem preSide_edge {e : ℕ} (he : e ∈ dr.pic.regionE (2 * x)) (h : e < I.S.graph.m)
    (h1 : (I.S.graph.edge ⟨e, h⟩).1 ∉ sp.Z) (h2 : (I.S.graph.edge ⟨e, h⟩).2 ∉ sp.Z) :
    preSide sp (I.S.graph.edge ⟨e, h⟩).1 = preSide sp (I.S.graph.edge ⟨e, h⟩).2 := by
  rcases (mem_regionE_2x).mp he with hE | ⟨o, hE⟩
  · have hx : e ∈ dr.pic.regionE x := (dr.mem_regionE_x).mpr (Or.inl hE)
    obtain ⟨h', r1, r2⟩ := dr.pic.regionE_ends hx
    rw [preSide_of_regionV sp r1, preSide_of_regionV sp r2]
    exact levelSide_edge sp hx h h1 h2
  obtain ⟨h', i1, i2⟩ := (dr.pic.inside_sub o I.lv2).1.2 e hE
  wr_set a := (I.S.graph.edge ⟨e, h⟩).1 with ha
  wr_set b := (I.S.graph.edge ⟨e, h⟩).2 with hb
  have i1' : a ∈ (dr.pic.inside o I.lv2).verts := i1
  have i2' : b ∈ (dr.pic.inside o I.lv2).verts := i2
  have hJ : Joins (I.S.graph.edge ⟨e, h⟩) a b := Or.inl ⟨rfl, rfl⟩
  have hJ' : Joins (I.S.graph.edge ⟨e, h⟩) b a := Or.inr ⟨rfl, rfl⟩
  have aZ : a ∉ dr.pic.Z := dr.pic.inside_not_Z i1'
  have bZ : b ∉ dr.pic.Z := dr.pic.inside_not_Z i2'
  -- an end in the region at level `x` and off the boundary cycle `D_x` keeps the edge in that
  -- region
  have off_rim : ∀ {y y' : ℕ}, Joins (I.S.graph.edge ⟨e, h⟩) y y' → y ∉ dr.pic.Z →
      y' ∉ dr.pic.Z → y ∈ (dr.pic.inside o I.lvx).verts → y ∉ (dr.pic.Dcyc o I.lvx).verts →
      y' ∈ dr.pic.regionV x ∧ e ∈ dr.pic.regionE x := by
    intro y y' hJy hy hy' hyi hyd
    obtain ⟨hb', he'⟩ := dr.pic.sep hJy hy hy' o I.lvx hyi hyd
    refine ⟨?_, ?_⟩
    · rcases hb' with hb' | hb'
      · exact (dr.mem_regionV_x).mpr (Or.inr ⟨o, hb'⟩)
      · exact (dr.mem_regionV_x).mpr (Or.inl hb')
    · rcases he' with he' | he'
      · exact (dr.mem_regionE_x).mpr (Or.inr ⟨o, he'⟩)
      · exact (dr.mem_regionE_x).mpr (Or.inl he')
  by_cases ra : a ∈ dr.pic.regionV x <;> by_cases rb : b ∈ dr.pic.regionV x
  · rw [preSide_of_regionV sp ra, preSide_of_regionV sp rb]
    have ia := inside_x_of i1' ra
    have ib := inside_x_of i2' rb
    by_cases da : a ∈ (dr.pic.Dcyc o I.lvx).verts
    · by_cases db : b ∈ (dr.pic.Dcyc o I.lvx).verts
      · rw [levelSide_eq sp (reachX_rim sp da), levelSide_eq sp (reachX_rim sp db)]
      · exact levelSide_edge sp (off_rim hJ' bZ aZ ib db).2 h h1 h2
    · exact levelSide_edge sp (off_rim hJ aZ bZ ia da).2 h h1 h2
  · have ia := inside_x_of i1' ra
    have da : a ∈ (dr.pic.Dcyc o I.lvx).verts := by
      by_contra da
      exact rb (off_rim hJ aZ bZ ia da).1
    rw [preSide_of_regionV sp ra, levelSide_eq sp (reachX_rim sp da),
      preSide_annulus sp ⟨i2', rb⟩]
  · have ib := inside_x_of i2' rb
    have db : b ∈ (dr.pic.Dcyc o I.lvx).verts := by
      by_contra db
      exact ra (off_rim hJ' bZ aZ ib db).1
    rw [preSide_of_regionV sp rb, levelSide_eq sp (reachX_rim sp db),
      preSide_annulus sp ⟨i1', ra⟩]
  · rw [preSide_annulus sp ⟨i1', ra⟩, preSide_annulus sp ⟨i2', rb⟩]

end Drawn

end SplitInput

end

end MinorDecomp
