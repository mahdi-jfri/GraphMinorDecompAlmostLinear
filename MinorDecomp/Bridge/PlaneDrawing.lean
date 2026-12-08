module

public import MinorDecomp.Bridge.WordSphere
public import MinorDecomp.Flpsz.Section9Basic
public import GraphMinor.GM16.FiniteLineGraphDrawing
public import GraphMinor.GM22.Defs
import GraphMinor.GM11.GlueDiscs
import GraphMinor.GM14.DiscSlope
import GraphMinor.Surface.SphereDisc
import GraphMinor.Surface.DiscArcs
import MinorDecomp.Maps.BaseOps
import MinorDecomp.Wram.FastArithHook

/-!
# Topological sphere drawing and insulation transfer for `PlaneGraph`

Given a `PlaneGraph` `Γ` (a valid sphere `BaseMap` with distinguished `outerFace`), this file
realizes its simple real graph `Γ.toFinSimpleGraph` as a `GraphMinor.Surface.Drawing` inside the
polygonal sphere `WordSpace D.W` (`MinorDecomp/Bridge/MapWord.lean`, `WordSphere.lean`), and
proves that combinatorial `m`-insulation (`PlaneGraph.IsInsulated`) implies topological
`m`-insulation (`GraphMinor.GM22.IsInsulated`) with zero cycles lost:

1. **Vertex and edge realization (`PlaneDrawingData.ofPlaneGraph`).**
   Each labeled vertex `u ∈ Γ.verts` maps to `D.vPt (Quot.mk M.vStep x)` (`vertPt u`), and each
   real edge `e = s(u, v) ∈ Γ.adj.edgeSet` maps to its closed side arc `D.edgePt x '' Icc 0 1`
   (`edgeLine e`). Since `BaseMap.IsValid` excludes real loops and parallel real edges,
   `GM16.exists_graphDrawing_of_finite_lines` yields a `GraphDrawing` of `Γ.toFinSimpleGraph`
   in `WordSpace D.W`.
2. **Real cycles as `O`-arcs (`isOArc_cycleCurve`).**
   For any `Γ.IsRealCycle C`, concatenating the `C.length` edge parameterizations produces a
   continuous simple closed loop, whose image `cycleCurve C ⊆ drawing.U` is an `O`-arc via
   `GM11.isOArc_of_loop`.
3. **Inner disc and exact side matching (`mem_innerDisc_iff`).**
   By `sphere_disc`, `cycleCurve C` bounds two closed discs in the sphere `WordSpace D.W`;
   `innerDisc C` is the unique one not containing `outerCenter = D.fCenter Γ.outerFace`. Using
   radial segments inside face discs and `Map.cycle_two_sides`, we show
   `vertPt u ∈ innerDisc C \ cycleCurve C ↔ Γ.InStrictInner C u` and
   `vertPt u ∈ innerDisc C ↔ Γ.InClosedInner C u`.
4. **Disc nesting and insulation (`PlaneDrawingData.isInsulated_of_planeGraph`).**
   For nested real cycles (`InClosedInner C₁ ⊆ InStrictInner C₂`), `disc_oArc` and `sphere_disc`
   uniqueness yield `innerDisc C₁ ⊆ innerDisc C₂ \ subBd (innerDisc C₂)`. Reversing the cycle
   indexing transfers `PlaneGraph.IsInsulated Γ m Y v` to
   `GM22.IsInsulated PD.drawing (PD.vertPt '' Y) m (PD.vertPt v)`.
-/

namespace MinorDecomp

open Set Topology Metric GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM16
open scoped _root_.Graph

@[expose] public section

/-- View a `FinSimpleGraph` as a Mathlib `_root_.Graph ℕ (Sym2 ℕ)`. -/
def finSimpleToRawGraph (H : FinSimpleGraph) : _root_.Graph ℕ (Sym2 ℕ) where
  vertexSet := (H.verts : Set ℕ)
  edgeSet := H.adj.edgeSet
  IsLink e u v := H.adj.Adj u v ∧ e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ ⟨hadj, he⟩ => ⟨hadj.symm, he.trans (Sym2.eq_swap)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e a b c d ⟨_, rfl⟩ ⟨_, he⟩
    rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro h
        exact ⟨u, v, h, rfl⟩
      · rintro ⟨a, b, hadj, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
  left_mem_of_isLink _ _ _ h := (H.adj_verts _ _ h.1).1

/-- Bundled topological drawing of a `PlaneGraph` `Γ` inside the polygonal sphere `WordSpace D.W`. -/
structure PlaneDrawingData (Γ : PlaneGraph) where
  /-- Orientable word data of the underlying sphere map `Γ.map.toMap`. -/
  mapData : MapWordData Γ.map.toMap
  /-- Vertex embedding `ℕ → mapData.Space` (on `Γ.verts`). -/
  vertPt : ℕ → mapData.Space
  /-- Closed edge arc `Sym2 ℕ → Set mapData.Space` (on `Γ.adj.edgeSet`). -/
  edgeLine : Sym2 ℕ → Set mapData.Space
  /-- Agreement of `vertPt` with `mapData.vPt` at labeled flags. -/
  vertPt_eq : ∀ {u : ℕ} {x : Fin Γ.map.F}, Γ.map.lab x = some u →
    vertPt u = mapData.vPt (Quot.mk Γ.map.toMap.vStep x)
  /-- Vertices outside `Γ.verts` map to the center of `Γ.outerFace`. -/
  vertPt_of_not_mem : ∀ {u : ℕ}, u ∉ Γ.verts →
    vertPt u = mapData.fCenter (Quot.mk Γ.map.toMap.fStep Γ.outerFace)
  /-- Agreement of `edgeLine` with `mapData.edgePt` at real flags. -/
  edgeLine_eq : ∀ {x : Fin Γ.map.F} {u v : ℕ}, Γ.map.real x = true →
    Γ.map.lab x = some u → Γ.map.lab (Γ.map.t0 x) = some v →
    edgeLine s(u, v) = mapData.edgePt x '' Icc 0 1
  /-- The `GraphDrawing` of `Γ.toFinSimpleGraph` in `mapData.Space`. -/
  graphDrawing : GraphDrawing (finSimpleToRawGraph Γ.toFinSimpleGraph) mapData.Space
  /-- The vertex set of the drawing is `vertPt '' Γ.verts`. -/
  drawing_V : graphDrawing.drawing.V = vertPt '' (Γ.verts : Set ℕ)
  /-- The isomorphism vertex map agrees with `vertPt`. -/
  iso_vert : ∀ u : (Γ.verts : Set ℕ), (graphDrawing.iso.vertexEquiv u).1 = vertPt u.1
  /-- The isomorphism edge closures agree with `edgeLine`. -/
  iso_edge : ∀ e : Γ.adj.edgeSet, closure (graphDrawing.iso.edgeEquiv e).1 = edgeLine e.1

namespace PlaneDrawingData

/-- The underlying `Drawing` of `PD`. -/
abbrev drawing {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) : Drawing PD.mapData.Space :=
  PD.graphDrawing.drawing

/-- The underlying sphere `WordSpace PD.mapData.W`. -/
abbrev Space {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) : Type :=
  PD.mapData.Space

end PlaneDrawingData

end

/-! ## Helper lemmas on `PlaneGraph` and `PlaneDrawingData` -/

private lemma mem_verts_iff_exists_lab (Γ : PlaneGraph) (u : ℕ) :
    u ∈ Γ.verts ↔ ∃ x : Fin Γ.map.F, Γ.map.lab x = some u := by
  simp only [PlaneGraph.verts, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    cases hlab : Γ.map.lab x with
    | none => simp [hlab] at hx
    | some w =>
      simp only [hlab, Finset.mem_singleton] at hx
      exact ⟨x, hx ▸ hlab⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩

private lemma real_endpoints_of_real (Γ : PlaneGraph) {x : Fin Γ.map.F} (hr : Γ.map.real x = true) :
    ∃ u v : ℕ, Γ.map.lab x = some u ∧ Γ.map.lab (Γ.map.t0 x) = some v ∧ u ≠ v := by
  have h := Γ.map_valid.2.2.1 x hr
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h.2.1
  refine ⟨u, v, hu, hv, fun heq => h.2.2 (by rw [hu, hv, heq])⟩

public section

namespace PlaneDrawingData

/-- Construct `PlaneDrawingData Γ` for any `PlaneGraph` `Γ`. -/
noncomputable def ofPlaneGraph (Γ : PlaneGraph) : PlaneDrawingData Γ := by
  classical
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  let D : MapWordData M := MapWordData.ofSphere hM Γ.map_sphere
  let _ : T2Space D.Space := D.t2Space
  let vertPt : ℕ → D.Space := fun u =>
    if hu : ∃ x : Fin Γ.map.F, Γ.map.lab x = some u then
      D.vPt (Quot.mk M.vStep hu.choose)
    else
      D.fCenter (Quot.mk M.fStep Γ.outerFace)
  have hvertPt_eq : ∀ {u : ℕ} {x : Fin Γ.map.F}, Γ.map.lab x = some u →
      vertPt u = D.vPt (Quot.mk M.vStep x) := by
    intro u x hx
    have hex : ∃ z : Fin Γ.map.F, Γ.map.lab z = some u := ⟨x, hx⟩
    simp only [vertPt, hex, ↓reduceDIte]
    have hsv : M.SameVertex hex.choose x := Γ.map_valid.1.2.2 hex.choose x u hex.choose_spec hx
    exact congrArg D.vPt hsv
  have hvertPt_injOn : InjOn vertPt (Γ.verts : Set ℕ) := by
    intro u hu v hv heq
    obtain ⟨x, hx⟩ := (mem_verts_iff_exists_lab Γ u).mp hu
    obtain ⟨y, hy⟩ := (mem_verts_iff_exists_lab Γ v).mp hv
    rw [hvertPt_eq hx, hvertPt_eq hy] at heq
    have hsv : M.SameVertex x y := D.vPt_injective heq
    have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid hsv
    rw [hx, hy] at hlab
    exact Option.some.inj hlab
  let edgeLine : Sym2 ℕ → Set D.Space := fun e =>
    if he : ∃ x : Fin Γ.map.F, Γ.map.real x = true ∧
        s(Γ.map.lab x, Γ.map.lab (M.t0 x)) = e.map some then
      D.edgePt he.choose '' Icc 0 1
    else ∅
  have hedgeLine_eq : ∀ {x : Fin Γ.map.F} {u v : ℕ}, Γ.map.real x = true →
      Γ.map.lab x = some u → Γ.map.lab (M.t0 x) = some v →
      edgeLine s(u, v) = D.edgePt x '' Icc 0 1 := by
    intro x u v hr hu hv
    have hex : ∃ z : Fin Γ.map.F, Γ.map.real z = true ∧
        s(Γ.map.lab z, Γ.map.lab (M.t0 z)) = (s(u, v) : Sym2 ℕ).map some :=
      ⟨x, hr, by simp [hu, hv]⟩
    simp only [edgeLine, hex, ↓reduceDIte]
    have hse : M.SameEdge hex.choose x :=
      Γ.map_valid.2.2.2 hex.choose x hex.choose_spec.1 hr
        (hex.choose_spec.2.trans (by simp [M, hu, hv]))
    exact D.edgePt_image_eq_of_sameEdge hse
  let Graw := finSimpleToRawGraph Γ.toFinSimpleGraph
  have hVG : V(Graw).Finite := Γ.verts.finite_toSet
  have hEG : E(Graw).Finite := by
    have hsub : E(Graw) ⊆
        (fun p : ℕ × ℕ => s(p.1, p.2)) '' ((Γ.verts : Set ℕ) ×ˢ (Γ.verts : Set ℕ)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : Γ.adj.Adj u v := he
        exact ⟨(u, v), Γ.toFinSimpleGraph.adj_verts u v hadj, rfl⟩
    exact ((hVG.prod hVG).image _).subset hsub
  have hNoLoop : ∀ e v, ¬ Graw.IsLoopAt e v := by
    rintro e v ⟨hadj, -⟩
    exact Γ.adj.loopless.irrefl v hadj
  have hLine : ∀ e ∈ E(Graw), ∀ a b, Graw.IsLink e a b →
      IsLineWithEnds (edgeLine e) (vertPt a) (vertPt b) := by
    rintro e _ a b ⟨⟨x, hr, ha, hb⟩, rfl⟩
    rw [hedgeLine_eq hr ha hb, hvertPt_eq ha, hvertPt_eq hb]
    have hnl : ¬ M.SameVertex x (M.t0 x) := by
      intro hsv
      exact (Γ.map_valid.2.2.1 x hr).2.2 (BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid hsv)
    exact D.isLineWithEnds_edgeArc hnl
  have hVertex : ∀ e ∈ E(Graw), ∀ w ∈ V(Graw), vertPt w ∈ edgeLine e → Graw.Inc e w := by
    intro e he w hw hmem
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨x, hr, hu, hv⟩ : Γ.adj.Adj u v := he
      rw [hedgeLine_eq hr hu hv] at hmem
      obtain ⟨z, hz⟩ := (mem_verts_iff_exists_lab Γ w).mp hw
      have hvp : vertPt w ∈ (D.edgePt x '' Icc 0 1) ∩ range D.vPt :=
        ⟨hmem, Quot.mk M.vStep z, (hvertPt_eq hz).symm⟩
      rw [D.edgeArc_inter_vPt_eq] at hvp
      rcases hvp with h1 | h2
      · rw [hvertPt_eq hz] at h1
        have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid (D.vPt_injective h1)
        rw [hz, hu] at hlab
        have hwu : w = u := Option.some.inj hlab
        subst hwu
        exact ⟨v, ⟨x, hr, hu, hv⟩, rfl⟩
      · rw [hvertPt_eq hz] at h2
        have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid (D.vPt_injective h2)
        rw [hz, hv] at hlab
        have hwv : w = v := Option.some.inj hlab
        subst hwv
        have hadj_uw : Γ.adj.Adj u w := ⟨x, hr, hu, hv⟩
        exact ⟨u, hadj_uw.symm, Sym2.eq_swap⟩
  have hMeet : ∀ e₁ ∈ E(Graw), ∀ e₂ ∈ E(Graw), e₁ ≠ e₂ →
      edgeLine e₁ ∩ edgeLine e₂ ⊆ vertPt '' V(Graw) := by
    intro e₁ he₁ e₂ he₂ hne
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        obtain ⟨x₁, hr₁, hu₁, hv₁⟩ : Γ.adj.Adj u₁ v₁ := he₁
        obtain ⟨x₂, hr₂, hu₂, hv₂⟩ : Γ.adj.Adj u₂ v₂ := he₂
        rw [hedgeLine_eq hr₁ hu₁ hv₁, hedgeLine_eq hr₂ hu₂ hv₂]
        have hnse : ¬ M.SameEdge x₁ x₂ := by
          intro hse
          have hpair : s(Γ.map.lab x₁, Γ.map.lab (M.t0 x₁)) =
              s(Γ.map.lab x₂, Γ.map.lab (M.t0 x₂)) := by
            rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
            · rw [h]
            · rw [h, hM.t0_t0, Sym2.eq_swap]
            · rw [h, (Γ.map_valid.1.2.1 x₁).2, hM.t0_t2, (Γ.map_valid.1.2.1 (M.t0 x₁)).2]
            · rw [h, hM.t0_t0, (Γ.map_valid.1.2.1 x₁).2, hM.t0_t2,
                  (Γ.map_valid.1.2.1 (M.t0 x₁)).2, Sym2.eq_swap]
          rw [hu₁, hv₁, hu₂, hv₂] at hpair
          have heq : s(u₁, v₁) = s(u₂, v₂) := by
            rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Option.some.inj h1, Option.some.inj h2]
            · rw [Option.some.inj h1, Option.some.inj h2, Sym2.eq_swap]
          exact hne heq
        intro p hp
        have hvpt : p ∈ range D.vPt := D.edgeArc_inter_subset_vPt hnse hp
        have hpair : p ∈ (D.edgePt x₁ '' Icc 0 1) ∩ range D.vPt := ⟨hp.1, hvpt⟩
        rw [D.edgeArc_inter_vPt_eq] at hpair
        rcases hpair with rfl | rfl
        · exact ⟨u₁, (mem_verts_iff_exists_lab Γ u₁).mpr ⟨x₁, hu₁⟩, hvertPt_eq hu₁⟩
        · exact ⟨v₁, (mem_verts_iff_exists_lab Γ v₁).mpr ⟨M.t0 x₁, hv₁⟩, hvertPt_eq hv₁⟩
  have hex := exists_graphDrawing_of_finite_lines Graw hVG hEG vertPt hvertPt_injOn edgeLine
    hNoLoop hLine hVertex hMeet
  exact
    { mapData := D
      vertPt := vertPt
      edgeLine := edgeLine
      vertPt_eq := hvertPt_eq
      vertPt_of_not_mem := fun {u} hu => by
        have hnot : ¬ ∃ x : Fin Γ.map.F, Γ.map.lab x = some u := fun h =>
          hu ((mem_verts_iff_exists_lab Γ u).mpr h)
        simp only [vertPt, hnot, ↓reduceDIte]; rfl
      edgeLine_eq := hedgeLine_eq
      graphDrawing := hex.choose
      drawing_V := hex.choose_spec.1
      iso_vert := hex.choose_spec.2.1
      iso_edge := hex.choose_spec.2.2 }

theorem isSphere {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) :
    IsSphere (WordSpace PD.mapData.W) :=
  PD.mapData.isSphere Γ.map_sphere

theorem vertPt_injOn {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) :
    InjOn PD.vertPt (Γ.verts : Set ℕ) := by
  intro u hu v hv heq
  obtain ⟨x, hx⟩ := (mem_verts_iff_exists_lab Γ u).mp hu
  obtain ⟨y, hy⟩ := (mem_verts_iff_exists_lab Γ v).mp hv
  rw [PD.vertPt_eq hx, PD.vertPt_eq hy] at heq
  have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid (PD.mapData.vPt_injective heq)
  rw [hx, hy] at hlab
  exact Option.some.inj hlab

theorem edgeArc_subset_U {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) {x : Fin Γ.map.F}
    (hr : Γ.map.real x = true) :
    PD.mapData.edgePt x '' Icc 0 1 ⊆ PD.drawing.U := by
  obtain ⟨u, v, hu, hv, -⟩ := real_endpoints_of_real Γ hr
  have hadj : Γ.adj.Adj u v := ⟨x, hr, hu, hv⟩
  have he : s(u, v) ∈ Γ.adj.edgeSet := hadj
  have hcl := PD.iso_edge ⟨s(u, v), he⟩
  rw [PD.edgeLine_eq hr hu hv] at hcl
  rw [← hcl]
  have heE : (PD.graphDrawing.iso.edgeEquiv ⟨s(u, v), he⟩).1 ∈ PD.drawing.E :=
    (PD.graphDrawing.iso.edgeEquiv ⟨s(u, v), he⟩).2
  have hsub : (PD.graphDrawing.iso.edgeEquiv ⟨s(u, v), he⟩).1 ⊆ PD.drawing.U :=
    heE.2.1.trans sdiff_subset
  exact (closure_mono hsub).trans PD.drawing.isClosed_U.closure_eq.subset

/-! ## Real cycles as `O`-arcs -/

/-- The curve of a cycle `C` in `PD.Space`: union of the closed edge arcs of `C`. -/
noncomputable def cycleCurve {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) (C : List (Fin Γ.map.F)) :
    Set PD.Space :=
  ⋃ i : Fin C.length, PD.mapData.edgePt C[i] '' Icc 0 1

theorem cycleCurve_subset_U {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) : PD.cycleCurve C ⊆ PD.drawing.U := by
  refine iUnion_subset fun i => ?_
  exact PD.edgeArc_subset_U (hC.2 C[i] (List.getElem_mem i.2))

/-- Piecewise parameterization of a cycle `C` on `[0, 1]`. -/
private noncomputable def cycleParam {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    (C : List (Fin Γ.map.F)) (hpos : 0 < C.length) (t : ℝ) : PD.Space :=
  let k := min ⌊t * C.length⌋₊ (C.length - 1)
  PD.mapData.edgePt (C[k]'(by omega)) (t * C.length - k)

private theorem cycleParam_eq_piece {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.map.toMap.IsCycle C)
    {k : ℕ} (hk : k < C.length) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / C.length) (((k + 1 : ℕ) : ℝ) / C.length)) :
    cycleParam PD C hC.1 t = PD.mapData.edgePt (C[k]'hk) (t * C.length - k) := by
  have hn : (0 : ℝ) < C.length := by exact_mod_cast hC.1
  have h1 : (k : ℝ) ≤ t * C.length := by
    have := (div_le_iff₀ hn).mp ht.1; linarith
  have h2 : t * C.length ≤ (k + 1 : ℕ) := by
    have := (le_div_iff₀ hn).mp ht.2; linarith
  rcases lt_or_eq_of_le h2 with hlt | heq
  · have hfl : ⌊t * C.length⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      exact ⟨h1, by exact_mod_cast hlt⟩
    unfold cycleParam
    have hmin : min ⌊t * C.length⌋₊ (C.length - 1) = k := by rw [hfl]; omega
    simp only [hmin]
  · have hfl : ⌊t * C.length⌋₊ = k + 1 := by
      rw [heq, Nat.floor_natCast]
    by_cases hk1 : k + 1 < C.length
    · unfold cycleParam
      have hmin : min ⌊t * C.length⌋₊ (C.length - 1) = k + 1 := by rw [hfl]; omega
      simp only [hmin]
      have hsub0 : t * (C.length : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := by linarith
      have hsub1 : t * (C.length : ℝ) - (k : ℝ) = 1 := by push_cast at heq; linarith
      rw [hsub0, hsub1, PD.mapData.edgePt_zero, PD.mapData.edgePt_one]
      have hnext := hC.2.2.2 ⟨k, hk⟩
      have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk1
      have hsv : Γ.map.toMap.SameVertex (Γ.map.t0 (C[k]'hk)) (C[k + 1]'hk1) := by
        simpa only [Fin.getElem_fin, hmod] using hnext
      exact congrArg PD.mapData.vPt hsv.symm
    · have hk_last : k = C.length - 1 := by omega
      unfold cycleParam
      have hmin : min ⌊t * C.length⌋₊ (C.length - 1) = k := by rw [hfl]; omega
      simp only [hmin]

theorem isOArc_cycleCurve {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) : IsOArc (PD.cycleCurve C) := by
  let _ : T2Space PD.Space := PD.mapData.t2Space
  have hpos : 0 < C.length := hC.1.1
  have hn : (0 : ℝ) < C.length := by exact_mod_cast hpos
  let γ : unitInterval → PD.Space := fun t => cycleParam PD C hpos t.1
  -- Continuity on `[0, m / n]` by induction on `m ≤ n`.
  have hcont_prefix : ∀ m ≤ C.length,
      ContinuousOn (cycleParam PD C hpos) (Icc 0 ((m : ℝ) / C.length)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      intro hm
      have hm_lt : m < C.length := by omega
      have hpiece : ContinuousOn (cycleParam PD C hpos)
          (Icc ((m : ℝ) / C.length) (((m + 1 : ℕ) : ℝ) / C.length)) := by
        have hc : ContinuousOn (fun t : ℝ => PD.mapData.edgePt (C[m]'hm_lt) (t * C.length - m))
            (Icc ((m : ℝ) / C.length) (((m + 1 : ℕ) : ℝ) / C.length)) :=
          ((PD.mapData.continuous_edgePt _).comp
            ((continuous_id.mul continuous_const).sub continuous_const)).continuousOn
        exact hc.congr fun t ht => cycleParam_eq_piece PD hC.1 hm_lt ht
      have hunion : Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / C.length) =
          Icc 0 ((m : ℝ) / C.length) ∪ Icc ((m : ℝ) / C.length) (((m + 1 : ℕ) : ℝ) / C.length) := by
        exact (Icc_union_Icc_eq_Icc (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn.le)).symm
      rw [hunion]
      exact (ih (by omega)).union_of_isClosed hpiece isClosed_Icc isClosed_Icc
  have hcont_Icc : ContinuousOn (cycleParam PD C hpos) (Icc 0 1) := by
    have h := hcont_prefix C.length le_rfl
    rwa [div_self hn.ne'] at h
  have hcont : Continuous γ :=
    hcont_Icc.comp_continuous continuous_subtype_val fun t => t.2
  -- Endpoints agree: `γ 0 = γ 1`.
  have hγ0 : γ 0 = PD.mapData.vPt (Quot.mk Γ.map.toMap.vStep (C[0]'hpos)) := by
    have h0 : (0 : ℝ) ∈ Icc ((0 : ℕ) / (C.length : ℝ)) (((0 + 1 : ℕ) : ℝ) / C.length) := by
      simp
    show cycleParam PD C hpos 0 = _
    rw [cycleParam_eq_piece PD hC.1 hpos h0]
    simp [PD.mapData.edgePt_zero]
  have hγ1 : γ 1 = γ 0 := by
    have h1 : (1 : ℝ) ∈ Icc (((C.length - 1 : ℕ) : ℝ) / C.length)
        ((((C.length - 1) + 1 : ℕ) : ℝ) / C.length) := by
      have hsub : (C.length - 1) + 1 = C.length := Nat.sub_add_cancel hpos
      rw [hsub, div_self hn.ne']
      exact ⟨(div_le_one hn).mpr (by exact_mod_cast Nat.sub_le C.length 1), le_rfl⟩
    show cycleParam PD C hpos 1 = _
    rw [cycleParam_eq_piece PD hC.1 (by omega : C.length - 1 < C.length) h1, hγ0]
    have hdiff : (1 : ℝ) * C.length - ((C.length - 1 : ℕ) : ℝ) = 1 := by
      rw [one_mul, Nat.cast_sub hpos, Nat.cast_one]; ring
    rw [hdiff, PD.mapData.edgePt_one]
    have hnext := hC.1.2.2.2 ⟨C.length - 1, by omega⟩
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    have hsv : Γ.map.toMap.SameVertex (Γ.map.t0 (C[C.length - 1]'(by omega))) (C[0]'hpos) := by
      simpa only [Fin.getElem_fin, hmod] using hnext
    exact congrArg PD.mapData.vPt hsv
  -- Range equals `PD.cycleCurve C`.
  have hrange : range γ = PD.cycleCurve C := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      have hex : ∃ k < C.length, t.1 ∈ Icc ((k : ℝ) / C.length) (((k + 1 : ℕ) : ℝ) / C.length) := by
        let k := min ⌊t.1 * C.length⌋₊ (C.length - 1)
        refine ⟨k, by omega, ?_, ?_⟩
        · rw [div_le_iff₀ hn]
          dsimp only [k]
          by_cases hlt : ⌊t.1 * C.length⌋₊ ≤ C.length - 1
          · rw [min_eq_left hlt]; exact Nat.floor_le (mul_nonneg t.2.1 hn.le)
          · have hge : C.length - 1 ≤ ⌊t.1 * C.length⌋₊ := by omega
            rw [min_eq_right hge]
            exact le_trans (by exact_mod_cast hge) (Nat.floor_le (mul_nonneg t.2.1 hn.le))
        · rw [le_div_iff₀ hn]
          dsimp only [k]
          by_cases hlt : ⌊t.1 * C.length⌋₊ ≤ C.length - 1
          · rw [min_eq_left hlt]
            exact_mod_cast (Nat.lt_floor_add_one (t.1 * C.length)).le
          · have hge : C.length - 1 ≤ ⌊t.1 * C.length⌋₊ := by omega
            rw [min_eq_right hge, Nat.sub_add_cancel hpos]
            nlinarith [t.2.2]
      obtain ⟨k, hk, htk⟩ := hex
      refine mem_iUnion.mpr ⟨⟨k, hk⟩, t.1 * C.length - k, ?_,
        (cycleParam_eq_piece PD hC.1 hk htk).symm⟩
      have h1 := (div_le_iff₀ hn).mp htk.1
      have h2 := (le_div_iff₀ hn).mp htk.2
      push_cast at h2
      exact ⟨by linarith, by linarith⟩
    · intro hp
      obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.mp hp
      let t_val : ℝ := (k.1 + s) / C.length
      have ht_mem : t_val ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k.1, hs.1]) hn.le, ?_⟩
        rw [div_le_one hn]
        have hk1 : (k.1 : ℝ) + 1 ≤ C.length := by exact_mod_cast k.2
        linarith [hs.2]
      refine ⟨⟨t_val, ht_mem⟩, ?_⟩
      have htk : t_val ∈ Icc ((k.1 : ℝ) / C.length) (((k.1 + 1 : ℕ) : ℝ) / C.length) := by
        refine ⟨div_le_div_of_nonneg_right (by linarith [hs.1]) hn.le,
                div_le_div_of_nonneg_right (by push_cast; linarith [hs.2]) hn.le⟩
      show cycleParam PD C hpos t_val = _
      rw [cycleParam_eq_piece PD hC.1 k.2 htk]
      have hsub : t_val * C.length - k.1 = s := by
        dsimp only [t_val]; field_simp; ring
      rw [hsub]
      rfl
  -- Helper: evaluate `γ t` for `t ∈ Ioo (0 : unitInterval) 1`.
  have hval_oo : ∀ t : unitInterval, t ∈ Ioo (0 : unitInterval) 1 →
      ∃ (k : Fin C.length), ∃ s ∈ Ico (0 : ℝ) 1,
        t.1 = (k.1 + s) / C.length ∧ γ t = PD.mapData.edgePt C[k] s := by
    intro t ht
    have ht0 : (0 : ℝ) < t.1 := ht.1
    have ht1 : t.1 < 1 := ht.2
    have hprod_lt : t.1 * C.length < C.length := by nlinarith
    have hk_lt : ⌊t.1 * C.length⌋₊ < C.length :=
      (Nat.floor_lt (mul_nonneg ht0.le hn.le)).mpr hprod_lt
    let k : Fin C.length := ⟨⌊t.1 * C.length⌋₊, hk_lt⟩
    let s : ℝ := t.1 * C.length - k.1
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht0.le hn.le))
    have hs1 : s < 1 := by
      have := Nat.lt_floor_add_one (t.1 * C.length)
      dsimp only [s, k]; linarith
    refine ⟨k, s, ⟨hs0, hs1⟩, ?_, ?_⟩
    · dsimp only [s]; field_simp; ring
    · unfold γ cycleParam
      have hmin : min ⌊t.1 * C.length⌋₊ (C.length - 1) = k.1 := by dsimp only [k]; omega
      simp only [hmin]
      rfl
  -- `γ t ≠ γ 0` on `Ioo 0 1`.
  have hne : ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ≠ γ 0 := by
    intro t ht heq
    obtain ⟨k, s, hs, ht_eq, hγt⟩ := hval_oo t ht
    rw [hγt, hγ0] at heq
    by_cases hs0 : s = 0
    · subst hs0
      rw [PD.mapData.edgePt_zero] at heq
      have hsv := PD.mapData.vPt_injective heq
      have hk0 : k = ⟨0, hpos⟩ := by
        by_contra hne0
        exact hC.1.2.1 k ⟨0, hpos⟩ hne0 hsv
      have ht_zero : t.1 = 0 := by rw [ht_eq, hk0]; simp
      have ht_pos : (0 : ℝ) < t.1 := ht.1
      exact (lt_irrefl (0 : ℝ)) (ht_zero ▸ ht_pos)
    · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      exact PD.mapData.edgePt_ne_vPt C[k] hs_oo _ heq
  -- `InjOn γ (Ioo 0 1)`.
  have hinj : InjOn γ (Ioo (0 : unitInterval) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨k₁, s₁, hs₁, ht₁_eq, hγ₁⟩ := hval_oo t₁ ht₁
    obtain ⟨k₂, s₂, hs₂, ht₂_eq, hγ₂⟩ := hval_oo t₂ ht₂
    rw [hγ₁, hγ₂] at heq
    by_cases hs10 : s₁ = 0
    · subst hs10
      rw [PD.mapData.edgePt_zero] at heq
      by_cases hs20 : s₂ = 0
      · subst hs20
        rw [PD.mapData.edgePt_zero] at heq
        have hsv := PD.mapData.vPt_injective heq
        have hk : k₁ = k₂ := by
          by_contra hnek
          exact hC.1.2.1 k₁ k₂ hnek hsv
        exact Subtype.ext (by rw [ht₁_eq, ht₂_eq, hk])
      · have hs2_oo : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs₂.1 (Ne.symm hs20), hs₂.2⟩
        exact absurd heq.symm (PD.mapData.edgePt_ne_vPt C[k₂] hs2_oo _)
    · have hs1_oo : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs₁.1 (Ne.symm hs10), hs₁.2⟩
      by_cases hs20 : s₂ = 0
      · subst hs20
        rw [PD.mapData.edgePt_zero] at heq
        exact absurd heq (PD.mapData.edgePt_ne_vPt C[k₁] hs1_oo _)
      · have hs2_oo : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs₂.1 (Ne.symm hs20), hs₂.2⟩
        obtain ⟨hse, hcase⟩ := (PD.mapData.edgePt_eq_iff_of_Ioo C[k₁] C[k₂] hs1_oo hs2_oo).mp heq
        have hk : k₁ = k₂ := by
          by_contra hnek
          exact hC.1.2.2.1 k₁ k₂ hnek hse
        subst hk
        rcases hcase with ⟨_, hss⟩ | ⟨hrev, _⟩
        · exact Subtype.ext (by rw [ht₁_eq, ht₂_eq, hss])
        · exact absurd hrev.symm (PD.mapData.rev_ne _)
  rw [← hrange]
  exact isOArc_of_loop hcont hγ1.symm hinj hne

/-! ## Inner disc of a real cycle and exact side matching -/

/-- The center of `Γ.outerFace` in `PD.Space`. -/
noncomputable def outerCenter {Γ : PlaneGraph} (PD : PlaneDrawingData Γ) : PD.Space :=
  PD.mapData.fCenter (Quot.mk Γ.map.toMap.fStep Γ.outerFace)

theorem fCenter_not_mem_cycleCurve {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    (C : List (Fin Γ.map.F)) (f : Quot Γ.map.toMap.fStep) :
    PD.mapData.fCenter f ∉ PD.cycleCurve C := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact PD.mapData.toSpace_lt_not_mem_edgeArc (PD.mapData.fEquiv.symm f).2 (by simp) C[i] hi

/-- Specification of the two closed discs `(innerDisc, outerDisc)` bounded by a real cycle `C`. -/
private theorem exists_inner_outer_discs {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) :
    ∃ Δ_in Δ_out : Set PD.Space,
      Δ_in ≠ Δ_out ∧
      IsClosedDisc Δ_in ∧ IsClosedDisc Δ_out ∧
      discBd Δ_in = PD.cycleCurve C ∧ discBd Δ_out = PD.cycleCurve C ∧
      Δ_in ∪ Δ_out = univ ∧ Δ_in ∩ Δ_out = PD.cycleCurve C ∧
      componentsIn (univ \ PD.cycleCurve C) = {Δ_in \ PD.cycleCurve C, Δ_out \ PD.cycleCurve C} ∧
      (∀ Δ : Set PD.Space, IsClosedDisc Δ → discBd Δ = PD.cycleCurve C → Δ = Δ_in ∨ Δ = Δ_out) ∧
      PD.outerCenter ∈ Δ_out \ PD.cycleCurve C ∧
      PD.outerCenter ∉ Δ_in := by
  obtain ⟨Δ₁, Δ₂, hne, hD₁, hD₂, hbd₁, hbd₂, hunion, hinter, hcomps, huniq⟩ :=
    sphere_disc.{0} PD.Space PD.isSphere (PD.cycleCurve C) (PD.isOArc_cycleCurve hC)
  have hout_notF : PD.outerCenter ∉ PD.cycleCurve C :=
    PD.fCenter_not_mem_cycleCurve C _
  have hout_in : PD.outerCenter ∈ Δ₁ ∨ PD.outerCenter ∈ Δ₂ := by
    have : PD.outerCenter ∈ Δ₁ ∪ Δ₂ := hunion ▸ mem_univ _
    exact this
  by_cases h1 : PD.outerCenter ∈ Δ₁
  · have h2 : PD.outerCenter ∉ Δ₂ := fun h => hout_notF (hinter ▸ ⟨h1, h⟩)
    refine ⟨Δ₂, Δ₁, hne.symm, hD₂, hD₁, hbd₂, hbd₁,
      by rw [union_comm, hunion], by rw [inter_comm, hinter],
      by rw [Set.pair_comm, hcomps], fun Δ hD hbd => (huniq Δ hD hbd).symm,
      ⟨h1, hout_notF⟩, h2⟩
  · have h2 : PD.outerCenter ∈ Δ₂ := hout_in.resolve_left h1
    exact ⟨Δ₁, Δ₂, hne, hD₁, hD₂, hbd₁, hbd₂, hunion, hinter, hcomps, huniq,
      ⟨h2, hout_notF⟩, h1⟩

/-- The closed inner disc of a real cycle `C` in `PD.Space` (the unique closed disc bounded by
`cycleCurve C` that does not contain `outerCenter`). -/
noncomputable def innerDisc {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) : Set PD.Space :=
  (exists_inner_outer_discs PD hC).choose

/-- The closed outer disc of a real cycle `C` in `PD.Space`. -/
noncomputable def outerDisc {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) : Set PD.Space :=
  (exists_inner_outer_discs PD hC).choose_spec.choose

private theorem innerDisc_spec {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) :
    let Δ_in := PD.innerDisc hC
    let Δ_out := PD.outerDisc hC
    Δ_in ≠ Δ_out ∧
    IsClosedDisc Δ_in ∧ IsClosedDisc Δ_out ∧
    discBd Δ_in = PD.cycleCurve C ∧ discBd Δ_out = PD.cycleCurve C ∧
    Δ_in ∪ Δ_out = univ ∧ Δ_in ∩ Δ_out = PD.cycleCurve C ∧
    componentsIn (univ \ PD.cycleCurve C) = {Δ_in \ PD.cycleCurve C, Δ_out \ PD.cycleCurve C} ∧
    (∀ Δ : Set PD.Space, IsClosedDisc Δ → discBd Δ = PD.cycleCurve C → Δ = Δ_in ∨ Δ = Δ_out) ∧
    PD.outerCenter ∈ Δ_out \ PD.cycleCurve C ∧
    PD.outerCenter ∉ Δ_in :=
  (exists_inner_outer_discs PD hC).choose_spec.choose_spec

theorem isClosedDisc_innerDisc {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) : IsClosedDisc (PD.innerDisc hC) :=
  (innerDisc_spec PD hC).2.1

theorem discBd_innerDisc {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) :
    discBd (PD.innerDisc hC) = PD.cycleCurve C :=
  (innerDisc_spec PD hC).2.2.2.1

theorem subBd_innerDisc {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) :
    subBd (PD.innerDisc hC) = PD.cycleCurve C := by
  let _ : T2Space PD.Space := PD.mapData.t2Space
  rw [IsClosedDisc.subBd_eq_discBd PD.mapData.isClosedSurface (PD.isClosedDisc_innerDisc hC),
      PD.discBd_innerDisc hC]

private theorem radial_connectedComponentIn {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} {i : Fin PD.mapData.numF} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hnot : PD.mapData.toSpace (i.1, z) ∉ PD.cycleCurve C) :
    connectedComponentIn (univ \ PD.cycleCurve C) (PD.mapData.toSpace (i.1, z)) =
      connectedComponentIn (univ \ PD.cycleCurve C) (PD.mapData.toSpace (i.1, 0)) := by
  let γ : ℝ → PD.Space := fun r => PD.mapData.toSpace (i.1, (r : ℂ) * z)
  have hmem_dsk : ∀ r ∈ Icc (0 : ℝ) 1, (i.1, (r : ℂ) * z) ∈ Dsk PD.mapData.W := by
    intro r hr
    refine (PD.mapData.mem_dsk_iff _ _).mpr ⟨i.2, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    nlinarith [hr.2, norm_nonneg z]
  have hcont : ContinuousOn γ (Icc 0 1) :=
    PD.mapData.presents.1.comp
      (continuous_const.prodMk ((Complex.continuous_ofReal.mul continuous_const))).continuousOn
      hmem_dsk
  have hsub : γ '' Icc 0 1 ⊆ univ \ PD.cycleCurve C := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · simpa [γ] using hnot
    · intro hmem
      obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      have hnorm : ‖((r : ℂ) * z)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1
          _ = r := mul_one r
          _ < 1 := hlt
      exact PD.mapData.toSpace_lt_not_mem_edgeArc i.2 hnorm C[k] hk
  have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hcont
  have h0 : PD.mapData.toSpace (i.1, 0) ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have h1 : PD.mapData.toSpace (i.1, z) ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
  exact (connectedComponentIn_eq (hconn.subset_connectedComponentIn h0 hsub h1)).symm

private theorem sideMap_eq_iff {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) (z : Fin Γ.map.F) :
    connectedComponentIn (univ \ PD.cycleCurve C)
        (PD.mapData.fCenter (Quot.mk Γ.map.toMap.fStep z)) =
      PD.outerDisc hC \ PD.cycleCurve C ↔
      Γ.map.toMap.SameFaceSide C Γ.outerFace z := by
  let _ : T2Space PD.Space := PD.mapData.t2Space
  have hspec := innerDisc_spec PD hC
  let F_C := PD.cycleCurve C
  let Din := PD.innerDisc hC
  let Dout := PD.outerDisc hC
  let sideMap : Fin Γ.map.F → Set PD.Space := fun w =>
    connectedComponentIn (univ \ F_C) (PD.mapData.fCenter (Quot.mk Γ.map.toMap.fStep w))
  have hcomp_out : Dout \ F_C ∈ componentsIn (univ \ F_C) := by
    rw [hspec.2.2.2.2.2.2.2.1]; exact Or.inr rfl
  have hcomp_in : Din \ F_C ∈ componentsIn (univ \ F_C) := by
    rw [hspec.2.2.2.2.2.2.2.1]; exact Or.inl rfl
  have hcomp_ne : Din \ F_C ≠ Dout \ F_C := by
    intro heq
    have hmem : PD.outerCenter ∈ Din \ F_C := heq ▸ hspec.2.2.2.2.2.2.2.2.2.1
    exact hspec.2.2.2.2.2.2.2.2.2.2 hmem.1
  have hside_outer : sideMap Γ.outerFace = Dout \ F_C := by
    obtain ⟨y, _, hEq⟩ := hcomp_out
    have hmem : PD.outerCenter ∈ connectedComponentIn (univ \ F_C) y := by
      rw [hEq]; exact hspec.2.2.2.2.2.2.2.2.2.1
    exact (connectedComponentIn_eq hmem).symm.trans hEq
  -- Invariance of `sideMap` under `SameFaceSide C`.
  have hstep : ∀ a b : Fin Γ.map.F, Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C) a b →
      sideMap a = sideMap b := by
    intro a b hab
    rcases hab with hf | ⟨rfl, hnotOn⟩
    · have hsf : Γ.map.toMap.SameFace a b := Quot.sound hf
      dsimp only [sideMap]
      rw [hsf]
    · -- `b = M.t2 a` and `¬ OnCycle C a`: bridge across midpoint of edge `a`.
      let D := PD.mapData
      let e : Fin Γ.map.F := if D.col a then a else Γ.map.t0 a
      have hcol_e : D.col e = true := by
        dsimp only [e]; cases h : D.col a <;> simp [D.col_t0, h]
      have hfe : D.fIdx e = D.fIdx a := (D.fIdx_eq_iff _ _).mpr (by
        dsimp only [e]; split_ifs
        · exact Γ.map.toMap.sameFace_refl a
        · exact (Γ.map.toMap.sameFace_t0 a).symm)
      have hfrev : D.fIdx (D.rev e) = D.fIdx (Γ.map.t2 a) := (D.fIdx_eq_iff _ _).mpr (by
        dsimp only [e, MapWordData.rev]; split_ifs
        · exact (Γ.map.toMap.sameFace_t0 (Γ.map.t2 a)).symm
        · rw [D.hM.t0_t2, D.hM.t0_t0]; exact Γ.map.toMap.sameFace_refl _)
      have hse_ea : Γ.map.toMap.SameEdge a e := by
        dsimp only [e]; split_ifs
        · exact Γ.map.toMap.sameEdge_refl a
        · exact Γ.map.toMap.sameEdge_t0 a
      let m : PD.Space := D.edgePt e (1 / 2)
      have hm_notF : m ∉ F_C := by
        intro hm
        obtain ⟨k, s, hs, hEq⟩ := mem_iUnion.mp hm
        have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
        by_cases hs0 : s = 0
        · subst hs0; rw [D.edgePt_zero] at hEq
          exact D.edgePt_ne_vPt e hhalf _ hEq.symm
        · by_cases hs1 : s = 1
          · subst hs1; rw [D.edgePt_one] at hEq
            exact D.edgePt_ne_vPt e hhalf _ hEq.symm
          · have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
            have hse_ek := ((D.edgePt_eq_iff_of_Ioo e C[k] hhalf hs_oo).mp hEq.symm).1
            exact hnotOn ⟨C[k], List.getElem_mem k.2, hse_ek.symm.trans hse_ea.symm⟩
      have hm_eq1 : m = D.toSpace ((D.fIdx e).1, per (D.W (D.fIdx e).1).length (D.fPos e + 1 / 2)) := by
        simp [m, MapWordData.edgePt, D.edgeDart_of_col hcol_e, spt]
      have hm_eq2 : m = D.toSpace ((D.fIdx (D.rev e)).1,
          per (D.W (D.fIdx (D.rev e)).1).length (D.fPos (D.rev e) + 1 / 2)) := by
        have h0 := D.edgePt_t0 e (t := 1 / 2) (by norm_num)
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
        rw [h12] at h0
        rw [show m = D.edgePt (Γ.map.t0 e) (1 / 2) from h0.symm]
        simp [MapWordData.edgePt, D.edgeDart_t0, D.edgeDart_of_col hcol_e, spt]
      have hrad1 := radial_connectedComponentIn PD (C := C) (i := D.fIdx e)
        (z := per (D.W (D.fIdx e).1).length (D.fPos e + 1 / 2)) (norm_per _ _).le (hm_eq1 ▸ hm_notF)
      have hrad2 := radial_connectedComponentIn PD (C := C) (i := D.fIdx (D.rev e))
        (z := per (D.W (D.fIdx (D.rev e)).1).length (D.fPos (D.rev e) + 1 / 2))
        (norm_per _ _).le (hm_eq2 ▸ hm_notF)
      rw [← hm_eq1] at hrad1
      rw [← hm_eq2] at hrad2
      dsimp only [sideMap]
      rw [D.fCenter_mk a, D.fCenter_mk (Γ.map.t2 a), ← hfe, ← hfrev]
      exact hrad1.symm.trans hrad2
  have hside_inv : ∀ a b : Fin Γ.map.F, Γ.map.toMap.SameFaceSide C a b → sideMap a = sideMap b :=
    fun a b h => eqvGen_cls_eq sideMap hstep h
  -- Show `Din \ F_C` is nonempty and hit by some `sideMap z_in`.
  have hDin_ne : (Din \ F_C).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hfr : frontier Din = F_C := by
      rw [GraphMinor.GM14.IsClosedDisc.frontier_eq_discBd PD.mapData.isClosedSurface hspec.2.1,
          hspec.2.2.2.1]
    have hsub := GraphMinor.GM14.IsClosedDisc.subset_closure_diff_frontier
      PD.mapData.isClosedSurface hspec.2.1
    rw [hfr, hempty, closure_empty] at hsub
    have hmem : PD.mapData.vPt (Quot.mk Γ.map.toMap.vStep (C[0]'hC.1.1)) ∈ Din := by
      have : PD.mapData.vPt (Quot.mk Γ.map.toMap.vStep (C[0]'hC.1.1)) ∈ F_C :=
        mem_iUnion.mpr ⟨⟨0, hC.1.1⟩, 0, ⟨le_rfl, zero_le_one⟩, PD.mapData.edgePt_zero _⟩
      exact (hspec.2.2.2.2.2.2.1 ▸ this : _ ∈ Din ∩ Dout).1
    exact hsub hmem
  obtain ⟨q, hq⟩ := hDin_ne
  obtain ⟨⟨i, w⟩, ha, rfl⟩ := PD.mapData.presents.2.1.ge (mem_univ q)
  obtain ⟨hi, hw⟩ := (PD.mapData.mem_dsk_iff i w).mp ha
  have hrad_q := radial_connectedComponentIn PD (C := C) (i := ⟨i, hi⟩) (z := w) hw hq.2
  have hq_comp : connectedComponentIn (univ \ F_C) (PD.mapData.toSpace (i, w)) = Din \ F_C := by
    obtain ⟨y, _, hEq⟩ := hcomp_in
    have hmem : PD.mapData.toSpace (i, w) ∈ connectedComponentIn (univ \ F_C) y := by
      rw [hEq]; exact hq
    exact (connectedComponentIn_eq hmem).symm.trans hEq
  let z_in : Fin Γ.map.F := PD.mapData.fBase ⟨i, hi⟩
  have hside_in : sideMap z_in = Din \ F_C := by
    have hfi : PD.mapData.fIdx z_in = ⟨i, hi⟩ := by
      simp [z_in, MapWordData.fIdx, PD.mapData.hfBase_quot]
    dsimp only [sideMap]
    rw [PD.mapData.fCenter_mk z_in, hfi]
    exact hrad_q.symm.trans hq_comp
  have hnot_same : ¬ Γ.map.toMap.SameFaceSide C Γ.outerFace z_in := by
    intro hs
    exact hcomp_ne (hside_in.symm.trans ((hside_inv _ _ hs).symm.trans hside_outer))
  -- Use `cycle_two_sides` to conclude the exact iff!
  have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC.1
  let c₀ := C[0]'hC.1.1
  have hc₀_mem : c₀ ∈ C := List.getElem_mem hC.1.1
  constructor
  · intro hside
    -- Every flag lies in the class of `Γ.outerFace` or of `z_in`.
    have hcov_all : ∀ w : Fin Γ.map.F,
        Γ.map.toMap.SameFaceSide C Γ.outerFace w ∨ Γ.map.toMap.SameFaceSide C z_in w := by
      intro w
      rcases htwo.2.2 c₀ hc₀_mem Γ.outerFace with ho1 | ho2
      · rcases htwo.2.2 c₀ hc₀_mem z_in with hi1 | hi2
        · exact absurd (Relation.EqvGen.trans _ c₀ _ ho1 hi1.symm) hnot_same
        · rcases htwo.2.2 c₀ hc₀_mem w with hw1 | hw2
          · exact Or.inl (Relation.EqvGen.trans _ c₀ _ ho1 hw1.symm)
          · exact Or.inr (Relation.EqvGen.trans _ (Γ.map.t2 c₀) _ hi2 hw2.symm)
      · rcases htwo.2.2 c₀ hc₀_mem z_in with hi1 | hi2
        · rcases htwo.2.2 c₀ hc₀_mem w with hw1 | hw2
          · exact Or.inr (Relation.EqvGen.trans _ c₀ _ hi1 hw1.symm)
          · exact Or.inl (Relation.EqvGen.trans _ (Γ.map.t2 c₀) _ ho2 hw2.symm)
        · exact absurd (Relation.EqvGen.trans _ (Γ.map.t2 c₀) _ ho2 hi2.symm) hnot_same
    rcases hcov_all z with hz_out | hz_in
    · exact hz_out
    · exfalso
      exact hcomp_ne (hside_in.symm.trans ((hside_inv _ _ hz_in).trans hside))
  · intro hs
    exact (hside_inv _ _ hs).symm.trans hside_outer

theorem vertPt_mem_cycleCurve_iff {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) {u : ℕ} (hu : u ∈ Γ.verts) :
    PD.vertPt u ∈ PD.cycleCurve C ↔ Γ.OnCycleVert C u := by
  obtain ⟨x, hx⟩ := (mem_verts_iff_exists_lab Γ u).mp hu
  constructor
  · intro hmem
    obtain ⟨k, s, hs, hEq⟩ := mem_iUnion.mp hmem
    rw [PD.vertPt_eq hx] at hEq
    by_cases hs0 : s = 0
    · subst hs0
      rw [PD.mapData.edgePt_zero] at hEq
      have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid (PD.mapData.vPt_injective hEq)
      exact ⟨C[k], List.getElem_mem k.2, hlab.trans hx⟩
    · by_cases hs1 : s = 1
      · subst hs1
        rw [PD.mapData.edgePt_one] at hEq
        have hsv1 := PD.mapData.vPt_injective hEq
        have hsv2 := hC.1.2.2.2 k
        have hsv : Γ.map.toMap.SameVertex (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC.1.1)) x :=
          hsv2.symm.trans hsv1
        have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid hsv
        exact ⟨C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC.1.1), List.getElem_mem _, hlab.trans hx⟩
      · exact absurd hEq (PD.mapData.edgePt_ne_vPt C[k]
          ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ _)
  · rintro ⟨c, hc, hlab_c⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    refine mem_iUnion.mpr ⟨⟨k, hk⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [PD.mapData.edgePt_zero, PD.vertPt_eq hlab_c]
    rfl

theorem vertPt_mem_innerDisc_diff_iff {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) {u : ℕ} (hu : u ∈ Γ.verts) :
    PD.vertPt u ∈ PD.innerDisc hC \ PD.cycleCurve C ↔ Γ.InStrictInner C u := by
  have hspec := innerDisc_spec PD hC
  obtain ⟨x, hx⟩ := (mem_verts_iff_exists_lab Γ u).mp hu
  by_cases hon : Γ.OnCycleVert C u
  · have hmemF : PD.vertPt u ∈ PD.cycleCurve C := (PD.vertPt_mem_cycleCurve_iff hC hu).mpr hon
    constructor
    · intro h; exact absurd hmemF h.2
    · intro h; exact absurd hon h.2.1
  · have hnotF : PD.vertPt u ∉ PD.cycleCurve C := fun h =>
      hon ((PD.vertPt_mem_cycleCurve_iff hC hu).mp h)
    -- Radial segment from `fCenter x` to `corner x` stays in `univ \ cycleCurve C`.
    have hcorner_eq : PD.mapData.toSpace ((PD.mapData.fIdx x).1, (PD.mapData.corner x).2) =
        PD.vertPt u := by
      rw [PD.vertPt_eq hx, PD.mapData.vPt_mk]; rfl
    have hrad := radial_connectedComponentIn PD (C := C) (i := PD.mapData.fIdx x)
      (z := (PD.mapData.corner x).2) (norm_per _ _).le (hcorner_eq ▸ hnotF)
    rw [hcorner_eq, ← PD.mapData.fCenter_mk x] at hrad
    have hcomp_in : PD.innerDisc hC \ PD.cycleCurve C ∈ componentsIn (univ \ PD.cycleCurve C) := by
      rw [hspec.2.2.2.2.2.2.2.1]; exact Or.inl rfl
    have hcomp_out : PD.outerDisc hC \ PD.cycleCurve C ∈ componentsIn (univ \ PD.cycleCurve C) := by
      rw [hspec.2.2.2.2.2.2.2.1]; exact Or.inr rfl
    have hcomp_ne : PD.innerDisc hC \ PD.cycleCurve C ≠ PD.outerDisc hC \ PD.cycleCurve C := by
      intro heq
      exact hspec.2.2.2.2.2.2.2.2.2.2 (heq ▸ hspec.2.2.2.2.2.2.2.2.2.1).1
    have hmem_in_iff : PD.vertPt u ∈ PD.innerDisc hC \ PD.cycleCurve C ↔
        connectedComponentIn (univ \ PD.cycleCurve C) (PD.vertPt u) =
          PD.innerDisc hC \ PD.cycleCurve C := by
      constructor
      · intro hm
        obtain ⟨y, _, hEq⟩ := hcomp_in
        have hmem : PD.vertPt u ∈ connectedComponentIn (univ \ PD.cycleCurve C) y := by
          rw [hEq]; exact hm
        exact (connectedComponentIn_eq hmem).symm.trans hEq
      · intro heq
        rw [← heq]
        exact mem_connectedComponentIn ⟨mem_univ _, hnotF⟩
    have hcomp_dich : connectedComponentIn (univ \ PD.cycleCurve C) (PD.vertPt u) =
        PD.innerDisc hC \ PD.cycleCurve C ∨
        connectedComponentIn (univ \ PD.cycleCurve C) (PD.vertPt u) =
          PD.outerDisc hC \ PD.cycleCurve C := by
      have hmem : connectedComponentIn (univ \ PD.cycleCurve C) (PD.vertPt u) ∈
          componentsIn (univ \ PD.cycleCurve C) :=
        ⟨PD.vertPt u, ⟨mem_univ _, hnotF⟩, rfl⟩
      rw [hspec.2.2.2.2.2.2.2.1] at hmem
      exact hmem
    have hiff_not_out : connectedComponentIn (univ \ PD.cycleCurve C) (PD.vertPt u) =
        PD.innerDisc hC \ PD.cycleCurve C ↔
        connectedComponentIn (univ \ PD.cycleCurve C)
          (PD.mapData.fCenter (Quot.mk Γ.map.toMap.fStep x)) ≠
          PD.outerDisc hC \ PD.cycleCurve C := by
      rw [← hrad]
      constructor
      · intro h; rw [h]; exact hcomp_ne
      · intro h; exact hcomp_dich.resolve_right h
    rw [hmem_in_iff, hiff_not_out, ne_eq, sideMap_eq_iff PD hC x]
    constructor
    · intro hns
      exact ⟨⟨x, hx⟩, hon, x, hx, hns⟩
    · intro hstr
      exact fun hs => Γ.inStrictInner_forall hC.1 hstr hx hs

theorem vertPt_mem_innerDisc_iff {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C) {u : ℕ} (hu : u ∈ Γ.verts) :
    PD.vertPt u ∈ PD.innerDisc hC ↔ Γ.InClosedInner C u := by
  have hspec := innerDisc_spec PD hC
  have hF_sub : PD.cycleCurve C ⊆ PD.innerDisc hC := by
    rw [← hspec.2.2.2.2.2.2.1]; exact inter_subset_left
  constructor
  · intro hm
    by_cases hF : PD.vertPt u ∈ PD.cycleCurve C
    · exact Or.inl ((PD.vertPt_mem_cycleCurve_iff hC hu).mp hF)
    · exact Or.inr ((PD.vertPt_mem_innerDisc_diff_iff hC hu).mp ⟨hm, hF⟩)
  · rintro (hon | hstr)
    · exact hF_sub ((PD.vertPt_mem_cycleCurve_iff hC hu).mpr hon)
    · exact ((PD.vertPt_mem_innerDisc_diff_iff hC hu).mpr hstr).1

/-! ## Strict disc nesting and insulation transfer -/

theorem innerDisc_subset_diff_subBd {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {C₁ C₂ : List (Fin Γ.map.F)} (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hsub : ∀ u, Γ.InClosedInner C₁ u → Γ.InStrictInner C₂ u) :
    PD.innerDisc hC₁ ⊆ PD.innerDisc hC₂ \ subBd (PD.innerDisc hC₂) := by
  let _ : T2Space PD.Space := PD.mapData.t2Space
  have hspec₁ := innerDisc_spec PD hC₁
  have hspec₂ := innerDisc_spec PD hC₂
  rw [PD.subBd_innerDisc hC₂]
  -- Every vertex of `C₁` lies in `InStrictInner C₂`, so `cycleCurve C₁` and `cycleCurve C₂` are disjoint.
  have hdisj : Disjoint (PD.cycleCurve C₁) (PD.cycleCurve C₂) := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hp₁
    obtain ⟨j, s, hs, hEq⟩ := mem_iUnion.mp hp₂
    obtain ⟨u, v, hu, hv, -⟩ := real_endpoints_of_real Γ (hC₁.2 C₁[i] (List.getElem_mem i.2))
    have hu_in : Γ.InStrictInner C₂ u := hsub u (Or.inl ⟨C₁[i], List.getElem_mem i.2, hu⟩)
    have hv_in : Γ.InStrictInner C₂ v := by
      have hsv := hC₁.1.2.2.2 i
      have hlab := BaseMap.IsValid.lab_eq_of_sameVertex Γ.map_valid hsv
      exact hsub v (Or.inl ⟨C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ hC₁.1.1),
        List.getElem_mem _, hlab.symm.trans hv⟩)
    by_cases ht0 : t = 0
    · subst ht0
      rw [PD.mapData.edgePt_zero, ← PD.vertPt_eq hu] at hp₂
      exact hu_in.2.1 ((PD.vertPt_mem_cycleCurve_iff hC₂ ((mem_verts_iff_exists_lab Γ u).mpr ⟨C₁[i], hu⟩)).mp hp₂)
    · by_cases ht1 : t = 1
      · subst ht1
        rw [PD.mapData.edgePt_one, ← PD.vertPt_eq hv] at hp₂
        exact hv_in.2.1 ((PD.vertPt_mem_cycleCurve_iff hC₂
          ((mem_verts_iff_exists_lab Γ v).mpr ⟨Γ.map.t0 C₁[i], hv⟩)).mp hp₂)
      · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        by_cases hs0 : s = 0
        · subst hs0; rw [PD.mapData.edgePt_zero] at hEq
          exact PD.mapData.edgePt_ne_vPt C₁[i] ht_oo _ hEq.symm
        · by_cases hs1 : s = 1
          · subst hs1; rw [PD.mapData.edgePt_one] at hEq
            exact PD.mapData.edgePt_ne_vPt C₁[i] ht_oo _ hEq.symm
          · have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
            have hse := ((PD.mapData.edgePt_eq_iff_of_Ioo C₁[i] C₂[j] ht_oo hs_oo).mp hEq.symm).1
            have hon2 : Γ.OnCycleVert C₂ u :=
              Γ.onCycleVert_of_onCycle hC₂.1 ⟨C₂[j], List.getElem_mem j.2, hse.symm⟩ hu
            exact hu_in.2.1 hon2
  -- `cycleCurve C₁` is connected and meets `innerDisc hC₂ \ cycleCurve C₂`, hence lies inside it.
  have hC1_sub : PD.cycleCurve C₁ ⊆ PD.innerDisc hC₂ \ PD.cycleCurve C₂ := by
    obtain ⟨u₀, _, hu₀, -, -⟩ := real_endpoints_of_real Γ (hC₁.2 (C₁[0]'hC₁.1.1) (List.getElem_mem hC₁.1.1))
    have hu₀_v : u₀ ∈ Γ.verts := (mem_verts_iff_exists_lab Γ u₀).mpr ⟨C₁[0]'hC₁.1.1, hu₀⟩
    have hu₀_in : PD.vertPt u₀ ∈ PD.innerDisc hC₂ \ PD.cycleCurve C₂ :=
      (PD.vertPt_mem_innerDisc_diff_iff hC₂ hu₀_v).mpr
        (hsub u₀ (Or.inl ⟨C₁[0]'hC₁.1.1, List.getElem_mem hC₁.1.1, hu₀⟩))
    have hu₀_C1 : PD.vertPt u₀ ∈ PD.cycleCurve C₁ :=
      (PD.vertPt_mem_cycleCurve_iff hC₁ hu₀_v).mpr ⟨C₁[0]'hC₁.1.1, List.getElem_mem hC₁.1.1, hu₀⟩
    have hcomp_in : PD.innerDisc hC₂ \ PD.cycleCurve C₂ ∈ componentsIn (univ \ PD.cycleCurve C₂) := by
      rw [hspec₂.2.2.2.2.2.2.2.1]; exact Or.inl rfl
    obtain ⟨y, _, hEq⟩ := hcomp_in
    have hconn_eq : connectedComponentIn (univ \ PD.cycleCurve C₂) (PD.vertPt u₀) =
        PD.innerDisc hC₂ \ PD.cycleCurve C₂ := by
      have hmem : PD.vertPt u₀ ∈ connectedComponentIn (univ \ PD.cycleCurve C₂) y := by
        rw [hEq]; exact hu₀_in
      exact (connectedComponentIn_eq hmem).symm.trans hEq
    rw [← hconn_eq]
    refine (PD.isOArc_cycleCurve hC₁).isPreconnected.subset_connectedComponentIn hu₀_C1 ?_
    intro x hx
    exact ⟨mem_univ x, Set.disjoint_left.mp hdisj hx⟩
  -- Apply `disc_oArc` to `cycleCurve C₁ ⊆ innerDisc hC₂`.
  obtain ⟨Δ_star, hInside, -⟩ :=
    disc_oArc.{0} (PD.innerDisc hC₂) (PD.cycleCurve C₁) hspec₂.2.1 (hC1_sub.trans sdiff_subset)
      (PD.isOArc_cycleCurve hC₁)
  -- Identify `Δ_star = PD.innerDisc hC₁` via `sphere_disc` uniqueness (since `outerCenter ∉ innerDisc hC₂`).
  have hstar_eq : Δ_star = PD.innerDisc hC₁ := by
    rcases hspec₁.2.2.2.2.2.2.2.2.1 Δ_star hInside.2.1 hInside.2.2.1 with h1 | h2
    · exact h1
    · exfalso
      have hout_in_star : PD.outerCenter ∈ Δ_star := h2 ▸ hspec₁.2.2.2.2.2.2.2.2.2.1.1
      exact hspec₂.2.2.2.2.2.2.2.2.2.2 (hInside.1 hout_in_star)
  rw [← hstar_eq]
  intro p hp
  refine ⟨hInside.1 hp, fun hpF2 => ?_⟩
  by_cases hpF1 : p ∈ PD.cycleCurve C₁
  · exact Set.disjoint_left.mp hdisj hpF1 hpF2
  · have hdisj_int := hInside.2.2.2.2.1
    rw [hspec₂.2.2.2.1] at hdisj_int
    exact Set.disjoint_left.mp hdisj_int ⟨hp, hpF1⟩ hpF2

/-- Combinatorial `m`-insulation in a `PlaneGraph` `Γ` transfers with zero cycle loss to
topological `m`-insulation (`GraphMinor.GM22.IsInsulated`) in `PD.drawing`. -/
theorem isInsulated_of_planeGraph {Γ : PlaneGraph} (PD : PlaneDrawingData Γ)
    {m : ℕ} {Y : Finset ℕ} {v : ℕ} (hIns : Γ.IsInsulated m Y v) :
    GraphMinor.GM22.IsInsulated PD.drawing (PD.vertPt '' (Y : Set ℕ)) m (PD.vertPt v) := by
  obtain ⟨hm, hv, D_cyc, hreal, hstart, hnest, havoid⟩ := hIns
  let revIdx : Fin m → Fin m := fun i => ⟨m - 1 - i.1, by omega⟩
  refine ⟨fun i => PD.innerDisc (hreal (revIdx i)), ?_, ?_, ?_⟩
  · intro i
    refine ⟨PD.isClosedDisc_innerDisc _, ?_, ?_⟩
    · rw [PD.subBd_innerDisc, PD.discBd_innerDisc]
    · rw [PD.subBd_innerDisc]
      exact PD.cycleCurve_subset_U (hreal (revIdx i))
  · intro i hi
    have hidx : (⟨(revIdx ⟨i.1 + 1, hi⟩).1 + 1, by dsimp [revIdx]; omega⟩ : Fin m) = revIdx i := by
      apply Fin.ext; dsimp [revIdx]; omega
    have hsub : ∀ u, Γ.InClosedInner (D_cyc (revIdx ⟨i.1 + 1, hi⟩)) u →
        Γ.InStrictInner (D_cyc (revIdx i)) u := by
      intro u hu
      have h := hnest (revIdx ⟨i.1 + 1, hi⟩).1 (by dsimp [revIdx]; omega) u hu
      simpa only [hidx] using h
    exact PD.innerDisc_subset_diff_subBd (hreal (revIdx ⟨i.1 + 1, hi⟩)) (hreal (revIdx i)) hsub
  · intro hpos
    have innerDisc_congr : ∀ {i j : Fin m}, i = j →
        PD.innerDisc (hreal i) = PD.innerDisc (hreal j) := by
      rintro i _ rfl; rfl
    constructor
    · have hlast : revIdx ⟨m - 1, Nat.sub_lt hpos zero_lt_one⟩ = ⟨0, hpos⟩ := by
        apply Fin.ext; dsimp [revIdx]; omega
      dsimp only
      rw [PD.subBd_innerDisc, innerDisc_congr hlast, hlast]
      exact (PD.vertPt_mem_innerDisc_diff_iff (hreal ⟨0, hpos⟩) hv).mpr (hstart hpos)
    · have hfirst : revIdx ⟨0, hpos⟩ = ⟨m - 1, by omega⟩ := by
        apply Fin.ext; simp [revIdx]
      dsimp only
      rw [innerDisc_congr hfirst, Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hin
      by_cases hyv : y ∈ Γ.verts
      · exact havoid hpos y hy ((PD.vertPt_mem_innerDisc_iff (hreal ⟨m - 1, by omega⟩) hyv).mp hin)
      · rw [PD.vertPt_of_not_mem hyv] at hin
        exact (innerDisc_spec PD (hreal ⟨m - 1, by omega⟩)).2.2.2.2.2.2.2.2.2.2 hin

end PlaneDrawingData

end

end MinorDecomp
