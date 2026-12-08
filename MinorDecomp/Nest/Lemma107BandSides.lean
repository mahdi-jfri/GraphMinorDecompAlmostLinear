module

public import MinorDecomp.Nest.Lemma107BandData
public import MinorDecomp.Nest.PlanarSplitHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Sides of the traces of a band sphere

The closed insides and the vortex of an opening are read from the sides of the traces. This file
proves what the last step of Lemma 10.7 uses about them, for one `BandSphere`.

* Two sides: every flag is on the side of `fOpen` or of `fOut` of each trace (`two_sides`). A
  trace lies on the outside of every lower trace (`trace_out`) and on the inside of every higher
  trace (`trace_in`). All flags at a vertex off `D i` are on one side of `Γ i`
  (`side_of_sameVertex`).
* The closed insides grow with the level (`insideV_mono`, `insideE_mono`) and miss the higher
  cycles (`insideV_off`). They lie in the vortex below the top level (`insideV_sub_coreV`,
  `insideE_sub_coreE`), and the vortex lies in the top closed inside (`coreV_sub_insideV`,
  `coreE_sub_insideE`). The opening nodes are in every closed inside and on no cycle.
* `face_side`: a cell with a vertex in the closed inside of level `i`, off `D i`, has its face
  `faceA` on the inside of `Γ i`.
-/

namespace MinorDecomp

public section

/-! ## Small facts on maps and cycles -/

theorem bs_trans {M : Map} {C : List (Fin M.F)} {a b c : Fin M.F} (h₁ : M.SameFaceSide C a b)
    (h₂ : M.SameFaceSide C b c) : M.SameFaceSide C a c :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem bs_symm {M : Map} {C : List (Fin M.F)} {a b : Fin M.F} (h : M.SameFaceSide C a b) :
    M.SameFaceSide C b a :=
  Relation.EqvGen.symm _ _ h

/-- Flags of one face are on one side of every cycle. -/
theorem bs_of_sameFace {M : Map} {C : List (Fin M.F)} {a b : Fin M.F} (h : M.SameFace a b) :
    M.SameFaceSide C a b := by
  have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.fStep x y → M.SameFaceSide C x y := by
    intro x y hxy
    induction hxy with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (Or.inl hstep)
  exact hgen a b (Map.sameFace_iff_eqvGen.mp h)

/-- A terminal of a cell labels a flag of its face `faceA`. -/
theorem bs_port_flag {M : NodeMap} {c : Cell} (ref : CellRefinement M c) {v : ℕ}
    (hv : v ∈ c.ports) : ∃ z, M.SameFace ref.faceA z ∧ M.lab z = some v := by
  obtain ⟨z, hz, hl⟩ := ref.port_in_faceA v hv
  exact ⟨z, Map.sameFace_symm hz, hl⟩

/-- A vertex in the list `ω` around a face labels a flag of that face. -/
theorem bs_flag_of_appearsAround {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (happ : M.AppearsAround f ω) {v : ℕ} (hv : v ∈ ω) :
    ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  obtain ⟨r, hfr, pos, _, _, hlab⟩ := happ
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨M.faceStep^[pos ⟨idx, hidx⟩] r, hfr.trans (M.toMap.sameFace_faceStep_iterate r _),
    hlab ⟨idx, hidx⟩⟩

/-- The ends of an edge of a cycle are vertices of the cycle. -/
theorem Cycle.IsCycleIn.edge_ends {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) {e : ℕ}
    (he : e ∈ C.edges) :
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ C.verts ∧ (G.edge ⟨e, h⟩).2 ∈ C.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hJ := hC.edge_joins ⟨i, hi⟩
  refine ⟨hC.edge_lt ⟨i, hi⟩, ?_⟩
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ List.getElem_mem _, h2 ▸ List.getElem_mem _⟩
  · exact ⟨h1 ▸ List.getElem_mem _, h2 ▸ List.getElem_mem _⟩

/-- Every vertex of a cycle is an end of an edge of the cycle. -/
theorem Cycle.IsCycleIn.vertex_edge {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) {v : ℕ}
    (hv : v ∈ C.verts) :
    ∃ e ∈ C.edges, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 = v ∨ (G.edge ⟨e, h⟩).2 = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i < C.edges.length := hC.2.1 ▸ hi
  have hJ := hC.edge_joins ⟨i, hi'⟩
  refine ⟨C.edges[i], List.getElem_mem _, hC.edge_lt ⟨i, hi'⟩, ?_⟩
  rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-! ## Labels and cells -/

/-- A flag on the trace `Γ i` is labeled by a vertex of `D i`. -/
theorem lab_of_onCycle {i : Fin (3 * n + 2)} {z : Fin B.M.F} (h : B.M.OnCycle (B.Γ i) z) :
    ∃ v ∈ (B.D i).verts, B.M.lab z = some v := by
  obtain ⟨c, hc, hse⟩ := h
  obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := B.Γ_lab i c hc
  rcases (B.M.toMap.sameEdge_iff B.valid.1).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨v1, hv1, hl1⟩
  · exact ⟨v2, hv2, hl2⟩
  · exact ⟨v1, hv1, (B.valid.2.1 c).2.trans hl1⟩
  · refine ⟨v2, hv2, ?_⟩
    rw [B.valid.1.t0_t2, (B.valid.2.1 _).2]
    exact hl2

/-- A flag labeled off `D i` is off the trace `Γ i`. -/
theorem not_onCycle_of_lab {i : Fin (3 * n + 2)} {z : Fin B.M.F} {v : ℕ}
    (hz : B.M.lab z = some v) (hv : v ∉ (B.D i).verts) : ¬ B.M.OnCycle (B.Γ i) z := by
  intro h
  obtain ⟨w, hw, hlw⟩ := B.lab_of_onCycle h
  rw [hz] at hlw
  exact hv (Option.some.inj hlw ▸ hw)

/-- The labels of the trace `Γ i` are vertices of `D i`. -/
theorem lab_of_trace {i : Fin (3 * n + 2)} {c : Fin B.M.F} (hc : c ∈ B.Γ i) :
    ∃ v ∈ (B.D i).verts, B.M.lab c = some v :=
  (B.Γ_lab i c hc).1

/-- The nodes of the top trace are vertices of the top cycle. -/
theorem mem_D_of_mem_topList {v : ℕ} (hv : v ∈ B.topList) : v ∈ (B.D (top n)).verts := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  obtain ⟨w, hw, hl⟩ := B.lab_of_trace hc
  rw [hl]
  exact hw

/-- A vertex of a cycle `D i` lies in a cell that holds an edge of `D i` at it. -/
theorem cell_of_D {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ (B.D i).verts) :
    ∃ k : Fin B.cells.length, v ∈ B.cells[k].verts ∧ ∃ e ∈ (B.D i).edges, e ∈ B.cells[k].edges := by
  obtain ⟨e, he, h, hend⟩ := (B.D_cyc i).vertex_edge hv
  obtain ⟨k, hk⟩ := B.D_cov i e he
  obtain ⟨h', h1, h2⟩ := B.cell_edges _ (List.getElem_mem k.2) e hk
  refine ⟨k, ?_, e, he, hk⟩
  rcases hend with hv1 | hv2
  · exact hv1 ▸ h1
  · exact hv2 ▸ h2

theorem D_lt {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ (B.D i).verts) : v < G.n :=
  (B.D_cyc i).2.2.2.2.1 v hv

theorem le_top {n : ℕ} (i : Fin (3 * n + 2)) : i ≤ top n := by
  rw [Fin.le_def]
  show i.1 ≤ 3 * n + 1
  have := i.2
  wr_omega

/-! ## Two sides -/

/-- Every flag is on the side of `fOpen` or on the side of `fOut` of each trace. -/
theorem two_sides (i : Fin (3 * n + 2)) (z : Fin B.M.F) :
    onChosenSide B.M.toMap (B.Γ i) B.fOpen z ∨ onChosenSide B.M.toMap (B.Γ i) B.fOut z := by
  have hlen : 0 < (B.Γ i).length := (B.Γ_cyc i).1
  have h2 := Map.cycle_two_sides B.valid.1 B.sphere (B.Γ_cyc i)
  have hc : (B.Γ i)[0] ∈ B.Γ i := List.getElem_mem hlen
  have hsep := B.Γ_sep i
  unfold onChosenSide
  rcases h2.2.2 _ hc z with hz | hz <;> rcases h2.2.2 _ hc B.fOpen with ho | ho <;>
    rcases h2.2.2 _ hc B.fOut with hu | hu
  all_goals first
    | exact Or.inl (bs_trans hz (bs_symm ho))
    | exact Or.inr (bs_trans hz (bs_symm hu))
    | exact absurd (bs_trans ho (bs_symm hu)) hsep

/-- No flag is on both sides of a trace. -/
theorem not_both (i : Fin (3 * n + 2)) {z : Fin B.M.F}
    (h₁ : onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (h₂ : onChosenSide B.M.toMap (B.Γ i) B.fOut z) : False :=
  B.Γ_sep i (bs_trans (bs_symm h₁) h₂)

/-- A flag of `Γ j` is off `Γ i` for `i ≠ j`. -/
theorem trace_off {i j : Fin (3 * n + 2)} (hij : i ≠ j) {c : Fin B.M.F} (hc : c ∈ B.Γ j) :
    ¬ B.M.OnCycle (B.Γ i) c := by
  obtain ⟨v, hv, hl⟩ := B.lab_of_trace hc
  exact B.not_onCycle_of_lab hl (fun hvi => Set.disjoint_left.mp (B.D_disj i j hij) hvi hv)

/-- The two flags across an edge off a cycle are on one side of it. -/
theorem side_t2 {i : Fin (3 * n + 2)} {c : Fin B.M.F} (hc : ¬ B.M.OnCycle (B.Γ i) c) :
    B.M.SameFaceSide (B.Γ i) c (B.M.t2 c) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hc⟩)

/-- A higher trace lies on the outside of a lower trace. -/
theorem trace_out {i j : Fin (3 * n + 2)} (hij : i < j) {c : Fin B.M.F} (hc : c ∈ B.Γ j) :
    ¬ onChosenSide B.M.toMap (B.Γ i) B.fOpen c := by
  intro h
  have ht2 := B.side_t2 (B.trace_off (ne_of_lt hij) hc)
  have h1 := B.Γ_nested i j hij c h
  have h2 := B.Γ_nested i j hij _ (bs_trans (bs_symm ht2) h)
  exact (Map.cycle_two_sides B.valid.1 B.sphere (B.Γ_cyc j)).2.1 c hc (bs_trans h1 (bs_symm h2))

/-- A higher trace lies on the side of `fOut` of a lower trace. -/
theorem trace_out' {i j : Fin (3 * n + 2)} (hij : i < j) {c : Fin B.M.F} (hc : c ∈ B.Γ j) :
    onChosenSide B.M.toMap (B.Γ i) B.fOut c :=
  (B.two_sides i c).resolve_left (B.trace_out hij hc)

/-- A lower trace lies on the inside of a higher trace, with both flags of each edge. -/
theorem trace_in {i j : Fin (3 * n + 2)} (hij : i < j) {c : Fin B.M.F} (hc : c ∈ B.Γ i) :
    onChosenSide B.M.toMap (B.Γ j) B.fOpen c ∧
      onChosenSide B.M.toMap (B.Γ j) B.fOpen (B.M.t2 c) := by
  have ht2 := B.side_t2 (B.trace_off (ne_of_gt hij) hc)
  rcases (Map.cycle_two_sides B.valid.1 B.sphere (B.Γ_cyc i)).2.2 c hc B.fOpen with h | h
  · have h' := B.Γ_nested i j hij c (bs_symm h)
    exact ⟨h', bs_trans (bs_symm ht2) h'⟩
  · have h' := B.Γ_nested i j hij _ (bs_symm h)
    exact ⟨bs_trans ht2 h', h'⟩

/-- All flags at a vertex off `D i` are on one side of `Γ i`. -/
theorem side_of_sameVertex {i : Fin (3 * n + 2)} {a b : Fin B.M.F} {v : ℕ}
    (hla : B.M.lab a = some v) (hv : v ∉ (B.D i).verts) (hab : B.M.SameVertex a b) :
    B.M.SameFaceSide (B.Γ i) a b :=
  Map.sameFaceSide_of_sameVertex_not_on_cycle B.valid.1 (B.Γ_cyc i)
    (fun c hc hca => by
      have hl := B.valid.lab_eq_of_sameVertex hca
      obtain ⟨w, hw, hlw⟩ := B.lab_of_trace hc
      rw [hla, hlw] at hl
      exact hv (Option.some.inj hl ▸ hw)) hab

/-- Two flags with the same label off `D i` are on one side of `Γ i`. -/
theorem side_of_lab {i : Fin (3 * n + 2)} {a b : Fin B.M.F} {v : ℕ}
    (hla : B.M.lab a = some v) (hlb : B.M.lab b = some v) (hv : v ∉ (B.D i).verts) :
    B.M.SameFaceSide (B.Γ i) a b :=
  B.side_of_sameVertex hla hv (B.valid.2.2 a b v hla hlb)

/-! ## The cells of a cycle -/

theorem D_miss {i j : Fin (3 * n + 2)} (hij : i ≠ j) :
    ∀ v ∈ (B.D i).verts, ∀ c ∈ B.Γ j, B.M.lab c ≠ some v := by
  intro v hv c hc hl
  obtain ⟨w, hw, hlw⟩ := B.lab_of_trace hc
  rw [hl] at hlw
  exact Set.disjoint_left.mp (B.D_disj i j hij) hv (Option.some.inj hlw ▸ hw)

/-- The cells of the edges of `D i` and the vertices of `D i` lie on the side `side` of `Γ j`
when the trace `Γ i` does (`planar_cycle_cells_on_side`). -/
theorem cells_on_side {i j : Fin (3 * n + 2)} (hij : i ≠ j) {side : Fin B.M.F}
    (hside : ∀ c ∈ B.Γ i, onChosenSide B.M.toMap (B.Γ j) side c) :
    (∀ e ∈ (B.D i).edges, ∀ k : Fin B.cells.length, e ∈ B.cells[k].edges →
      onChosenSide B.M.toMap (B.Γ j) side (B.refs k).faceA) ∧
    (∃ k₁ k₂ : Fin B.cells.length, k₁ ≠ k₂ ∧
      onChosenSide B.M.toMap (B.Γ j) side (B.refs k₁).faceA ∧
      onChosenSide B.M.toMap (B.Γ j) side (B.refs k₂).faceA ∧
      (∃ e ∈ (B.D i).edges, e ∈ B.cells[k₁].edges) ∧
      (∃ e ∈ (B.D i).edges, e ∈ B.cells[k₂].edges)) ∧
    (∀ v ∈ (B.D i).verts,
      (∃ z, onChosenSide B.M.toMap (B.Γ j) side z ∧ B.M.lab z = some v) ∨
      ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ j) side (B.refs k).faceA ∧
        v ∈ B.cells[k].verts) :=
  planar_cycle_cells_on_side B.valid B.refs B.cell_ord B.cell_edges B.cell_edisj B.cell_np
    B.cell_sh (B.D_cyc i) (B.D_cov i) (B.Γ_cyc i) (B.Γ_len i)
    (fun _ hc => let ⟨v, _, hl⟩ := B.lab_of_trace hc; ⟨v, hl⟩) (B.Γ_nodes i) (B.Γ_cyc j)
    (B.D_miss hij) hside

/-- The cells of the edges of `D i` have `faceA` inside `Γ j` for `i < j`. -/
theorem cells_in_face {i j : Fin (3 * n + 2)} (hij : i < j) {e : ℕ} (he : e ∈ (B.D i).edges)
    {k : Fin B.cells.length} (hk : e ∈ B.cells[k].edges) :
    onChosenSide B.M.toMap (B.Γ j) B.fOpen (B.refs k).faceA :=
  (B.cells_on_side (ne_of_lt hij) (side := B.fOpen) (fun _ hc => (B.trace_in hij hc).1)).1
    e he k hk

/-- The vertices of `D i` are inside `Γ j` for `i < j`, as labels or in cells. -/
theorem cells_in_vert {i j : Fin (3 * n + 2)} (hij : i < j) {v : ℕ} (hv : v ∈ (B.D i).verts) :
    (∃ z, onChosenSide B.M.toMap (B.Γ j) B.fOpen z ∧ B.M.lab z = some v) ∨
      ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ j) B.fOpen (B.refs k).faceA ∧
        v ∈ B.cells[k].verts :=
  (B.cells_on_side (ne_of_lt hij) (side := B.fOpen) (fun _ hc => (B.trace_in hij hc).1)).2.2
    v hv

/-- The cells of the edges of `D j` have `faceA` outside `Γ i` for `i < j`. -/
theorem cells_out_face {i j : Fin (3 * n + 2)} (hij : i < j) {e : ℕ} (he : e ∈ (B.D j).edges)
    {k : Fin B.cells.length} (hk : e ∈ B.cells[k].edges) :
    onChosenSide B.M.toMap (B.Γ i) B.fOut (B.refs k).faceA :=
  (B.cells_on_side (ne_of_gt hij) (side := B.fOut) (fun _ hc => B.trace_out' hij hc)).1
    e he k hk

/-! ## The closed insides -/

theorem mem_insideV_of_D {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ (B.D i).verts) :
    v ∈ B.insideV i :=
  Or.inr (Or.inr hv)

theorem mem_insideE_of_D {i : Fin (3 * n + 2)} {e : ℕ} (he : e ∈ (B.D i).edges) :
    e ∈ B.insideE i :=
  Or.inr he

/-- The closed insides grow with the level. -/
theorem insideV_mono {i j : Fin (3 * n + 2)} (hij : i ≤ j) {v : ℕ} (hv : v ∈ B.insideV i) :
    v ∈ B.insideV j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hv
  rcases hv with ⟨z, hz, hl⟩ | ⟨k, hk, hvk⟩ | hD
  · exact Or.inl ⟨z, B.Γ_nested i j hlt z hz, hl⟩
  · exact Or.inr (Or.inl ⟨k, B.Γ_nested i j hlt _ hk, hvk⟩)
  · rcases B.cells_in_vert hlt hD with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem insideE_mono {i j : Fin (3 * n + 2)} (hij : i ≤ j) {e : ℕ} (he : e ∈ B.insideE i) :
    e ∈ B.insideE j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact he
  rcases he with ⟨k, hk, hek⟩ | hD
  · exact Or.inl ⟨k, B.Γ_nested i j hlt _ hk, hek⟩
  · obtain ⟨k, hk⟩ := B.D_cov i e hD
    exact Or.inl ⟨k, B.cells_in_face hlt hD hk, hk⟩

/-- A node with a flag inside `Γ i` and off `D i` is off every higher cycle. -/
theorem node_off {i j : Fin (3 * n + 2)} (hij : i < j) {z : Fin B.M.F} {v : ℕ}
    (hz : onChosenSide B.M.toMap (B.Γ i) B.fOpen z) (hl : B.M.lab z = some v)
    (hvi : v ∉ (B.D i).verts) : v ∉ (B.D j).verts := by
  intro hvj
  obtain ⟨c, hc, hlc⟩ := (B.Γ_nodes j v).mpr ⟨hvj, z, hl⟩
  exact B.trace_out hij hc (bs_trans (bs_symm (B.side_of_lab hl hlc hvi)) hz)

/-- The closed inside of level `i` misses every higher cycle. -/
theorem insideV_off {i j : Fin (3 * n + 2)} (hij : i < j) {v : ℕ} (hv : v ∈ B.insideV i) :
    v ∉ (B.D j).verts := by
  rcases hv with ⟨z, hz, hl⟩ | ⟨k, hk, hvk⟩ | hD
  · by_cases hvi : v ∈ (B.D i).verts
    · exact fun hvj => Set.disjoint_left.mp (B.D_disj i j (ne_of_lt hij)) hvi hvj
    · exact B.node_off hij hz hl hvi
  · by_cases hvi : v ∈ (B.D i).verts
    · exact fun hvj => Set.disjoint_left.mp (B.D_disj i j (ne_of_lt hij)) hvi hvj
    intro hvj
    by_cases hnode : B.M.IsNode v
    · obtain ⟨w, hw, hlw⟩ := bs_port_flag (B.refs k)
        (B.cell_np _ (List.getElem_mem k.2) v hvk hnode)
      exact B.node_off hij (bs_trans (bs_symm (bs_of_sameFace hw)) hk) hlw hvi hvj
    · obtain ⟨k', hvk', e, he, hek'⟩ := B.cell_of_D hvj
      have hkk : k' = k := by
        by_contra hne
        exact hnode (B.cell_sh k' k hne v hvk' hvk)
      subst hkk
      have hout := B.cells_out_face hij he hek'
      exact B.not_both i hk hout
  · exact fun hvj => Set.disjoint_left.mp (B.D_disj i j (ne_of_lt hij)) hD hvj

/-- The closed insides below the top level lie in the vortex. -/
theorem insideV_sub_coreV {i : Fin (3 * n + 2)} (hi : i < top n) {v : ℕ}
    (hv : v ∈ B.insideV i) : v ∈ B.coreV := by
  rcases B.insideV_mono (le_of_lt hi) hv with ⟨z, hz, hl⟩ | ⟨k, hk, hvk⟩ | hD
  · exact Or.inl ⟨z, Or.inl hz, hl⟩
  · exact Or.inr ⟨k, hk, hvk⟩
  · exact absurd hD (B.insideV_off hi hv)

theorem insideE_sub_coreE {i : Fin (3 * n + 2)} (hi : i < top n) {e : ℕ}
    (he : e ∈ B.insideE i) : e ∈ B.coreE := by
  rcases he with ⟨k, hk, hek⟩ | hD
  · exact ⟨k, B.Γ_nested i _ hi _ hk, hek⟩
  · obtain ⟨k, hk⟩ := B.D_cov i e hD
    exact ⟨k, B.cells_in_face hi hD hk, hk⟩

/-- The vortex lies in the top closed inside. -/
theorem coreV_sub_insideV {v : ℕ} (hv : v ∈ B.coreV) : v ∈ B.insideV (top n) := by
  rcases hv with ⟨z, hz | hz, hl⟩ | ⟨k, hk, hvk⟩
  · exact Or.inl ⟨z, hz, hl⟩
  · obtain ⟨w, hw, hlw⟩ := B.lab_of_onCycle hz
    rw [hl] at hlw
    exact Or.inr (Or.inr (Option.some.inj hlw ▸ hw))
  · exact Or.inr (Or.inl ⟨k, hk, hvk⟩)

theorem coreE_sub_insideE {e : ℕ} (he : e ∈ B.coreE) : e ∈ B.insideE (top n) := by
  obtain ⟨k, hk, hek⟩ := he
  exact Or.inl ⟨k, hk, hek⟩

/-- A vertex of the top closed inside off the top cycle is in the vortex. -/
theorem coreV_of_insideV_top {v : ℕ} (hv : v ∈ B.insideV (top n))
    (hvD : v ∉ (B.D (top n)).verts) : v ∈ B.coreV := by
  rcases hv with ⟨z, hz, hl⟩ | ⟨k, hk, hvk⟩ | hD
  · exact Or.inl ⟨z, Or.inl hz, hl⟩
  · exact Or.inr ⟨k, hk, hvk⟩
  · exact absurd hD hvD

/-- A vertex of a closed inside off its cycle is in the vortex and not a node of the top
trace. -/
theorem coreV_of_inside {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ B.insideV i)
    (hvD : v ∉ (B.D i).verts) : v ∈ B.coreV ∧ v ∉ B.topList := by
  have hnot : v ∉ (B.D (top n)).verts := by
    rcases lt_or_eq_of_le (le_top i) with hlt | heq
    · exact B.insideV_off hlt hv
    · exact heq ▸ hvD
  refine ⟨?_, fun ht => hnot (B.mem_D_of_mem_topList ht)⟩
  exact B.coreV_of_insideV_top (B.insideV_mono (le_top i) hv) hnot

/-- A vertex labeled by a flag inside `Γ i` that is also in a cell makes the face `faceA` of the
cell lie inside `Γ i`, when the vertex is off `D i`. -/
theorem face_side_of_flag {i : Fin (3 * n + 2)} {z : Fin B.M.F} {v : ℕ}
    (hz : onChosenSide B.M.toMap (B.Γ i) B.fOpen z) (hl : B.M.lab z = some v)
    (hvD : v ∉ (B.D i).verts) {k : Fin B.cells.length} (hvk : v ∈ B.cells[k].verts) :
    onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA := by
  obtain ⟨w, hw, hlw⟩ := bs_port_flag (B.refs k)
    (B.cell_np _ (List.getElem_mem k.2) v hvk ⟨z, hl⟩)
  exact bs_trans (bs_of_sameFace hw) (bs_trans (B.side_of_lab hlw hl hvD) hz)

/-- **A cell at a vertex of a closed inside**: a cell with a vertex in the closed inside of level
`i`, off `D i`, has its face `faceA` inside `Γ i`. -/
theorem face_side {i : Fin (3 * n + 2)} {v : ℕ} (hv : v ∈ B.insideV i)
    (hvD : v ∉ (B.D i).verts) {k : Fin B.cells.length} (hvk : v ∈ B.cells[k].verts) :
    onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA := by
  rcases hv with ⟨z, hz, hl⟩ | ⟨k', hk', hvk'⟩ | hD
  · exact B.face_side_of_flag hz hl hvD hvk
  · by_cases hkk : k' = k
    · exact hkk ▸ hk'
    · have hnode := B.cell_sh k' k hkk v hvk' hvk
      obtain ⟨w, hw, hlw⟩ := bs_port_flag (B.refs k')
        (B.cell_np _ (List.getElem_mem k'.2) v hvk' hnode)
      exact B.face_side_of_flag (bs_trans (bs_symm (bs_of_sameFace hw)) hk') hlw hvD hvk
  · exact absurd hD hvD

/-! ## The opening nodes -/

theorem port_flag {v : ℕ} (hv : v ∈ B.ports) : ∃ z, B.M.SameFace B.fOpen z ∧ B.M.lab z = some v :=
  bs_flag_of_appearsAround B.ports_app hv

/-- The opening nodes are in the first closed inside. -/
theorem ports_insideV {v : ℕ} (hv : v ∈ B.ports) : v ∈ B.insideV ⟨0, by wr_omega⟩ := by
  obtain ⟨z, hz, hl⟩ := B.port_flag hv
  exact Or.inl ⟨z, bs_symm (bs_of_sameFace hz), hl⟩

/-- The opening nodes are on no level cycle. -/
theorem ports_off_D {v : ℕ} (hv : v ∈ B.ports) (i : Fin (3 * n + 2)) : v ∉ (B.D i).verts := by
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · have : i = ⟨0, by wr_omega⟩ := Fin.ext h0
    exact this ▸ B.ports_off v hv
  · exact B.insideV_off (i := ⟨0, by wr_omega⟩) (Fin.mk_lt_mk.mpr hpos) (B.ports_insideV hv)

/-- The opening nodes are nodes of the map. -/
theorem ports_node {v : ℕ} (hv : v ∈ B.ports) : B.M.IsNode v :=
  let ⟨z, _, hl⟩ := B.port_flag hv
  ⟨z, hl⟩

end BandSphere

end

end MinorDecomp
