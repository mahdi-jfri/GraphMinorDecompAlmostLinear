module

public import MinorDecomp.Bridge.BoundaryCycle
public import MinorDecomp.Bridge.SphereRotation
public import MinorDecomp.Bridge.RotationRendition
import MinorDecomp.Crooked.CyclicOrder
public import GraphMinor.GM09.DiscPlacement
public import GraphMinor.GM09.EarCompare
public import GraphMinor.GM19.Section6Tri
public import GraphMinor.Surface.SphereDisc
public import GraphMinor.Surface.SurfaceGraph

/-!
# Rural presentation to cylindrical rendition and `RS9ImproperStatement` (Step C1 + assembly)

This file completes the proof of `RS9ImproperStatement` (`rs9Improper`), turning the `GM09`
sophistication decomposition from `hasSophisticationLE_of_fourNeighbour_no_improper_crooked`
into a combinatorial cylindrical rendition (`Rendition`) of depth at most `3 * u + 7`:

1. From `N.IsRural`, extract a clean presentation (`Neighborhood.IsRural.exists_clean`) and, if
   `P.Δ₀ = ∅`, inscribe a small closed disc `Δ₀ ⊆ interior P.Δ \ P.Γ.drawing.U`.
2. Subdivide `subBd P.Δ` and `subBd Δ₀` into simple cycles `C_out` and `C_in` of lengths `≥ 3`
   carrying `S.sites` and an orbit list `Ω₁` of `S₁.Ω` (`BoundaryCycle.lean`).
3. Assemble `Γ₁ = P.Γ ∪ C_out ∪ C_in` as a `Surface.IsGraph` in `EuclideanPlane`, lift to
   `OnePoint EuclideanPlane` via `toSph`, and call `IsGraph.toDrawing`.
4. By `S.FourNeighbour`, `Γ₁` has no isolated vertices and at most two connected components
   (containing `C_out` and `C_in`). Extract sphere rotation data (`SphereRotation.lean`) on the
   single component or on both components glued via `SignedRotation.bridge` (`RotationBridge.lean`),
   then apply `exists_cylindrical_rendition_of_rotation` (`RotationRendition.lean`).
-/

@[expose] public section

namespace MinorDecomp

open Set Topology GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09
open GraphMinor.GM19 (isPathConnected_edge arcComp_eq_of_mem)
open scoped _root_.Graph

private theorem isSubgraph_edge {H G : _root_.Graph ℕ ℕ} (h : H ≤ G) {e : ℕ} (he : e ∈ E(H)) :
    e ∈ E(G) := by
  obtain ⟨u, v, hl⟩ := (H.edge_mem_iff_exists_isLink e).mp he
  exact (h.2 hl).edge_mem

/-! ## Embedding the plane in the sphere and disc complements -/

/-- Canonical open embedding of `EuclideanPlane` into its one-point compactification. -/
def toSph (x : EuclideanPlane) : OnePoint EuclideanPlane := (x : OnePoint EuclideanPlane)

theorem isOpenEmbedding_toSph : IsOpenEmbedding toSph := OnePoint.isOpenEmbedding_coe

theorem toSph_injective : Function.Injective toSph := OnePoint.coe_injective

theorem toSph_ne_infty (x : EuclideanPlane) : toSph x ≠ (OnePoint.infty : OnePoint EuclideanPlane) :=
  OnePoint.coe_ne_infty x

theorem isClosedDisc_toSph {Δ : Set EuclideanPlane} (hΔ : IsClosedDisc Δ) :
    IsClosedDisc (toSph '' Δ) ∧ discBd (toSph '' Δ) = toSph '' subBd Δ := by
  obtain ⟨inv, hinv_cont, hinv_left⟩ := exists_inv_of_isEmbedding isOpenEmbedding_toSph.isEmbedding
  have hcont_on : ContinuousOn inv (toSph '' Δ) :=
    hinv_cont.mono (image_subset_range toSph Δ)
  have himg := hΔ.image isOpenEmbedding_toSph.continuous.continuousOn hcont_on
    (fun x _ => hinv_left x)
  rw [subBd_eq_discBd_plane hΔ]
  exact himg

theorem sphere_outer_region_props {Δ : Set EuclideanPlane} (hΔ : IsClosedDisc Δ) :
    let r_out : Set (OnePoint EuclideanPlane) := (toSph '' Δ)ᶜ
    IsOpen r_out ∧ r_out.Nonempty ∧ IsPreconnected r_out ∧
      frontier r_out = toSph '' subBd Δ ∧
      toSph '' subBd Δ ⊆ closure r_out ∧
      Disjoint (toSph '' interior Δ) (closure r_out) := by
  intro r_out
  obtain ⟨hΔ_sph, hbd_sph⟩ := isClosedDisc_toSph hΔ
  have hO : IsOArc (toSph '' subBd Δ) := hbd_sph ▸ hΔ_sph.isOArc_discBd
  obtain ⟨D₁, D₂, hne12, hD₁, hD₂, hb₁, hb₂, hcov, hinter, -, huniq⟩ :=
    sphere_disc (OnePoint EuclideanPlane) ⟨Homeomorph.refl _⟩ (toSph '' subBd Δ) hO
  -- One of `D₁, D₂` equals `toSph '' Δ`, and the other is `D_ext` with `r_out = discInt D_ext`!
  have hD_ext : ∃ D_ext : Set (OnePoint EuclideanPlane),
      IsClosedDisc D_ext ∧ discBd D_ext = toSph '' subBd Δ ∧
      r_out = discInt D_ext := by
    rcases huniq (toSph '' Δ) hΔ_sph hbd_sph with h1 | h2
    · refine ⟨D₂, hD₂, hb₂, ?_⟩
      ext x
      simp only [r_out, mem_compl_iff, discInt, mem_sdiff, hb₂]
      constructor
      · intro hx
        have hmem : x ∈ D₁ ∪ D₂ := hcov.symm ▸ mem_univ x
        rcases hmem with h | h
        · exact (hx (h1 ▸ h)).elim
        · exact ⟨h, fun hbd => hx (h1 ▸ (hinter ▸ hbd).1)⟩
      · rintro ⟨hx2, hxbd⟩ hxΔ
        exact hxbd (hinter ▸ ⟨h1 ▸ hxΔ, hx2⟩)
    · refine ⟨D₁, hD₁, hb₁, ?_⟩
      ext x
      simp only [r_out, mem_compl_iff, discInt, mem_sdiff, hb₁]
      constructor
      · intro hx
        have hmem : x ∈ D₁ ∪ D₂ := hcov.symm ▸ mem_univ x
        rcases hmem with h | h
        · exact ⟨h, fun hbd => hx (h2 ▸ (hinter ▸ hbd).2)⟩
        · exact (hx (h2 ▸ h)).elim
      · rintro ⟨hx1, hxbd⟩ hxΔ
        exact hxbd (hinter ▸ ⟨hx1, h2 ▸ hxΔ⟩)
  obtain ⟨D_ext, hD_ext_disc, hD_ext_bd, hr_eq⟩ := hD_ext
  have hr_open : IsOpen r_out := hΔ_sph.isClosed.isOpen_compl
  have hr_ne : r_out.Nonempty := ⟨OnePoint.infty, fun ⟨x, _, hx⟩ => toSph_ne_infty x hx⟩
  have hr_pre : IsPreconnected r_out := hr_eq ▸ hD_ext_disc.isPreconnected_discInt
  have hcl_eq : closure r_out = D_ext := by
    rw [hr_eq]
    exact Subset.antisymm (closure_minimal (discInt_subset _) hD_ext_disc.isClosed)
      hD_ext_disc.subset_closure_discInt
  have hfr_eq : frontier r_out = toSph '' subBd Δ := by
    rw [frontier, hr_open.interior_eq, hcl_eq, hr_eq, discInt, hD_ext_bd]
    ext x
    simp only [mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨hxD, h⟩; exact h hxD
    · intro h; exact ⟨discBd_subset D_ext (hD_ext_bd.symm ▸ h), fun _ => h⟩
  have hsub_cl : toSph '' subBd Δ ⊆ closure r_out := by
    rw [hcl_eq, ← hD_ext_bd]
    exact discBd_subset D_ext
  have hdisj : Disjoint (toSph '' interior Δ) (closure r_out) := by
    have hopen_int : IsOpen (toSph '' interior Δ) :=
      isOpenEmbedding_toSph.isOpenMap _ isOpen_interior
    rw [Set.disjoint_left]
    intro y hy_int hy_cl
    have hmem := mem_closure_iff.mp hy_cl (toSph '' interior Δ) hopen_int hy_int
    obtain ⟨z, ⟨x, hx_int, rfl⟩, hz_out⟩ := hmem
    exact hz_out ⟨x, interior_subset hx_int, rfl⟩
  exact ⟨hr_open, hr_ne, hr_pre, hfr_eq, hsub_cl, hdisj⟩

private theorem sphere_inner_region_props {Δ₀ : Set EuclideanPlane} (hΔ₀ : IsClosedDisc Δ₀) :
    let r_in : Set (OnePoint EuclideanPlane) := toSph '' interior Δ₀
    IsOpen r_in ∧ r_in.Nonempty ∧ IsPreconnected r_in ∧
      closure r_in = toSph '' Δ₀ ∧
      frontier r_in = toSph '' subBd Δ₀ := by
  intro r_in
  obtain ⟨hΔ₀_sph, _⟩ := isClosedDisc_toSph hΔ₀
  have hr_open : IsOpen r_in := isOpenEmbedding_toSph.isOpenMap _ isOpen_interior
  have hint_eq : interior Δ₀ = discInt Δ₀ := interior_eq_discInt_plane hΔ₀
  have hr_ne : r_in.Nonempty := (hint_eq ▸ hΔ₀.nonempty_discInt).image toSph
  have hr_pre : IsPreconnected r_in :=
    (hint_eq ▸ hΔ₀.isPreconnected_discInt).image toSph isOpenEmbedding_toSph.continuous.continuousOn
  have hcl_eq : closure r_in = toSph '' Δ₀ := by
    refine Subset.antisymm
      (closure_minimal (image_mono interior_subset) hΔ₀_sph.isClosed) ?_
    rw [← closure_interior_of_isClosedDisc hΔ₀]
    exact image_closure_subset_closure_image isOpenEmbedding_toSph.continuous
  have hfr_eq : frontier r_in = toSph '' subBd Δ₀ := by
    rw [frontier, hr_open.interior_eq, hcl_eq, ← image_sdiff toSph_injective]
    congr 1
    rw [subBd_eq_discBd_plane hΔ₀, hint_eq, discInt]
    ext x
    simp only [mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ => h hx, fun h => ⟨discBd_subset Δ₀ h, fun _ => h⟩⟩
  exact ⟨hr_open, hr_ne, hr_pre, hcl_eq, hfr_eq⟩

theorem mem_R_of_open_preconnected_frontier {S : Type*} [TopologicalSpace S]
    {Γ : Drawing S} {r : Set S} (hopen : IsOpen r) (hne : r.Nonempty) (hpre : IsPreconnected r)
    (hdisj : Disjoint r Γ.U) (hfr : frontier r ⊆ Γ.U) : r ∈ Γ.R := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_off : x₀ ∈ univ \ Γ.U := ⟨mem_univ x₀, Set.disjoint_left.mp hdisj hx₀⟩
  refine ⟨x₀, hx₀_off, ?_⟩
  have hsub_cc : r ⊆ connectedComponentIn (univ \ Γ.U) x₀ :=
    hpre.subset_connectedComponentIn hx₀ fun x hx => ⟨mem_univ x, Set.disjoint_left.mp hdisj hx⟩
  refine Subset.antisymm (fun x hxD => ?_) hsub_cc
  have hD : connectedComponentIn (univ \ Γ.U) x₀ ⊆ univ \ Γ.U := connectedComponentIn_subset _ _
  have hDpre : IsPreconnected (connectedComponentIn (univ \ Γ.U) x₀) :=
    isPreconnected_connectedComponentIn
  have hcov : connectedComponentIn (univ \ Γ.U) x₀ ⊆ r ∪ (closure r)ᶜ := by
    intro y hyD
    by_cases hyr : y ∈ r
    · exact Or.inl hyr
    · right
      intro hycl
      have hyfr : y ∈ frontier r := ⟨hycl, by rwa [hopen.interior_eq]⟩
      exact (hD hyD).2 (hfr hyfr)
  have hsub := isPreconnected_iff_subset_of_disjoint.mp hDpre r (closure r)ᶜ
    hopen isClosed_closure.isOpen_compl hcov
    (by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact hy.2.2 (subset_closure hy.2.1))
  rcases hsub with h1 | h2
  · exact h1 hxD
  · exact (h2 (hsub_cc hx₀) (subset_closure hx₀)).elim

/-! ## Ensuring two closed discs in a clean rural presentation -/

private theorem exists_two_discs_clean_presentation {N : Neighborhood ℕ ℕ} (hN : N.IsRural) :
    ∃ (P : Presentation N) (Δ₀ : Set EuclideanPlane), IsClosedDisc Δ₀ ∧
      ∃ (φ₀ : Circle ≃ₜ subBd Δ₀),
      Δ₀ ⊆ P.Δ ∧
      P.Γ.drawing.U ⊆ P.Δ \ interior Δ₀ ∧
      P.Γ.drawing.U ∩ subBd P.Δ = (⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v) ∧
      Δ₀ ∩ subBd P.Δ ⊆ (⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v) ∧
      P.Γ.drawing.U ∩ subBd Δ₀ ⊆ (⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet P.Γ v) ∧
      (∀ v ∈ V(N.G), graphDrawingVertexSet P.Γ v ⊆ subBd Δ₀ ↔ v ∈ N.Ω₀.bar) ∧
      DrawingAgreesWithOArcHomeo P.Γ N.Ω₀ (subBd Δ₀) φ₀ := by
  obtain ⟨P, hU_out, hΔ₀_out, hU_in⟩ := hN.exists_clean
  rcases P.agrees_Δ₀ with ⟨hΔ₀_emp, hΩ₀_emp⟩ | ⟨hΔ₀, φ₀, -, hag₀⟩
  · -- Inscribe a small closed disc `Δ₀ ⊆ interior P.Δ \ P.Γ.drawing.U`
    have hfin : (P.Γ.drawing.U ∩ discBd P.Δ).Finite := by
      rw [← subBd_eq_discBd_plane P.isClosedDisc_Δ, hU_out]
      exact N.Ω.finite_bar.biUnion fun v hv => by
        rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)]
        exact finite_singleton _
    obtain ⟨a, ha_int, ha_U⟩ := exists_interior_point_off P.isClosedDisc_Δ P.Γ.drawing.isClosed_U hfin
    let W : Set EuclideanPlane := interior P.Δ \ P.Γ.drawing.U
    have hW_open : IsOpen W := isOpen_interior.sdiff P.Γ.drawing.isClosed_U
    have haW : a ∈ W := ⟨ha_int, ha_U⟩
    let c : ℂ := complexPlane.symm a
    have hc_pre : c ∈ complexPlane ⁻¹' W := by simpa [c] using haW
    have hpre_open : IsOpen (complexPlane ⁻¹' W) := hW_open.preimage complexPlane.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open c hc_pre
    have hε2 : 0 < ε / 2 := by wr_linarith
    have hcb_sub : Metric.closedBall c (ε / 2) ⊆ complexPlane ⁻¹' W :=
      (Metric.closedBall_subset_ball (by wr_linarith)).trans hball
    obtain ⟨hcb_disc, _⟩ := isClosedDisc_closedBall_complex c hε2
    let Δ₀ : Set EuclideanPlane := complexPlane '' Metric.closedBall c (ε / 2)
    have hΔ₀_disc : IsClosedDisc Δ₀ :=
      (hcb_disc.image complexPlane.continuous.continuousOn
        complexPlane.symm.continuous.continuousOn (fun _ _ => complexPlane.symm_apply_apply _)).1
    have hΔ₀_W : Δ₀ ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩; exact hcb_sub hz
    have hΔ₀_sub : Δ₀ ⊆ P.Δ := hΔ₀_W.trans (sdiff_subset.trans interior_subset)
    have hU_disj : Disjoint P.Γ.drawing.U Δ₀ := by
      rw [Set.disjoint_left]; intro x hxU hxΔ; exact (hΔ₀_W hxΔ).2 hxU
    have hsubBd_sub : subBd Δ₀ ⊆ Δ₀ := (subBd_eq_discBd_plane hΔ₀_disc) ▸ discBd_subset Δ₀
    obtain ⟨φ₀'⟩ := hΔ₀_disc.isOArc_discBd
    let φ₀ : Circle ≃ₜ subBd Δ₀ :=
      φ₀'.trans (Homeomorph.setCongr (subBd_eq_discBd_plane hΔ₀_disc).symm)
    refine ⟨P, Δ₀, hΔ₀_disc, φ₀, hΔ₀_sub, ?_, hU_out, ?_, ?_, ?_, ?_⟩
    · intro x hxU
      exact ⟨(P.U_subset hxU).1, fun hxi => Set.disjoint_left.mp hU_disj hxU (interior_subset hxi)⟩
    · rintro x ⟨hxΔ₀, hxbd⟩
      have hx_int : x ∈ interior P.Δ := (hΔ₀_W hxΔ₀).1
      rw [subBd_eq_discBd_plane P.isClosedDisc_Δ] at hxbd
      have : x ∈ discInt P.Δ := interior_eq_discInt_plane P.isClosedDisc_Δ ▸ hx_int
      exact (this.2 hxbd).elim
    · rintro x ⟨hxU, hxbd⟩
      exact (Set.disjoint_left.mp hU_disj hxU (hsubBd_sub hxbd)).elim
    · intro v hv
      constructor
      · intro hsub
        rw [vertexSet_eq_vertexPt P.Γ hv, singleton_subset_iff] at hsub
        exact (Set.disjoint_left.mp hU_disj (vertexPt_mem_U P.Γ hv) (hsubBd_sub hsub)).elim
      · intro hvΩ; rw [hΩ₀_emp] at hvΩ; exact hvΩ.elim
    · refine ⟨fun v hv => by rw [hΩ₀_emp] at hv; exact hv.elim,
        fun v₁ _ _ hcw => by rw [CyclicPerm.isClockwise3_iff, hΩ₀_emp] at hcw; exact hcw.2.2.2.1.elim⟩
  · refine ⟨P, P.Δ₀, hΔ₀, φ₀, P.Δ₀_subset_Δ, P.U_subset, hU_out, hΔ₀_out, hU_in, P.mem_bd_Δ₀_iff, hag₀⟩

/-! ## Lifting `IsGraph` to the sphere and restricting to a connected component -/

private theorem isLineWithEnds_toSph {L : Set EuclideanPlane} {u v : EuclideanPlane}
    (h : IsLineWithEnds L u v) : IsLineWithEnds (toSph '' L) (toSph u) (toSph v) := by
  obtain ⟨a, ha, rfl, rfl, rfl⟩ := h.exists_arc
  have ha' : IsArcMap (toSph ∘ a) :=
    ⟨isOpenEmbedding_toSph.continuous.comp ha.1, toSph_injective.comp ha.2⟩
  have hL := ha'.isLineWithEnds
  rwa [Set.range_comp] at hL

theorem isGraph_toSph {V : Set EuclideanPlane} {E : Set (Set EuclideanPlane)}
    (h : IsGraph V E) : IsGraph (toSph '' V) ((fun e => toSph '' e) '' E) := by
  refine ⟨h.fin.image toSph, h.fine.image _, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨u, v, huv, hl, hi⟩ := h.edge e he
    refine ⟨toSph u, toSph v, fun h' => huv (toSph_injective h'), isLineWithEnds_toSph hl, ?_⟩
    rw [← image_inter toSph_injective, hi, image_pair]
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne
    have hef : e ≠ f := fun h' => hne (by rw [h'])
    rw [← image_inter toSph_injective]
    exact image_mono (h.disj e he f hf hef)

private theorem isGraph_component {S : Type*} [TopologicalSpace S] [T2Space S]
    {V : Set S} {E : Set (Set S)} (h : IsGraph V E) (v₀ : S) (hv₀ : v₀ ∈ V) :
    let Γ := h.toDrawing
    let V_K : Set S := {v ∈ V | Nonempty (GraphWalk Γ.toGraph v₀ v)}
    let E_K : Set (Set S) := {e ∈ E | ∃ u ∈ V_K, u ∈ e}
    ∃ hK : IsGraph V_K E_K,
      (∀ e ∈ E, ∀ u v, e ∩ V = {u, v} → (u ∈ V_K ↔ v ∈ V_K)) ∧
      (∀ e ∈ E, e ∈ E_K ↔ ∃ u ∈ V_K, u ∈ e) ∧
      hK.toDrawing.U ⊆ Γ.U ∧
      IsGraphConnected hK.toDrawing.toGraph ∧
      (∀ v ∈ V_K, (∃ e ∈ E, v ∈ e) → ∃ c ∈ hK.toDrawing.E, v ∈ closure c) := by
  intro Γ V_K E_K
  have hlink_edge : ∀ e ∈ E, ∀ u v, e ∩ V = {u, v} → Γ.toGraph.IsLink (e \ V) u v := by
    intro e he u v hi
    have hc : e \ V ∈ Γ.E := by
      change e \ V ∈ arcComponentsIn (gr V E \ V)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq h]
      exact ⟨e, he, rfl⟩
    have hu : u ∈ V := (hi ▸ mem_insert u {v} : u ∈ e ∩ V).2
    have hv : v ∈ V := (hi ▸ mem_insert_of_mem u rfl : v ∈ e ∩ V).2
    refine ⟨hc, hu, hv, ?_⟩
    change closure (e \ V) ∩ V = {u, v}
    rw [GraphMinor.GM19.IsGraphD.closure_diff h he, hi]
  have hiff_ends : ∀ e ∈ E, ∀ u v, e ∩ V = {u, v} → (u ∈ V_K ↔ v ∈ V_K) := by
    intro e he u v hi
    have hl := hlink_edge e he u v hi
    have hu : u ∈ V := hl.2.1
    have hv : v ∈ V := hl.2.2.1
    constructor
    · rintro ⟨_, ⟨W⟩⟩
      exact ⟨hv, ⟨W.append (GraphWalk.cons hl (GraphWalk.nil hv))⟩⟩
    · rintro ⟨_, ⟨W⟩⟩
      exact ⟨hu, ⟨W.append (GraphWalk.cons hl.symm (GraphWalk.nil hu))⟩⟩
  have hK : IsGraph V_K E_K := by
    refine ⟨h.fin.subset (sep_subset _ _), h.fine.subset (sep_subset _ _), ?_, ?_⟩
    · rintro e ⟨he, x, hxK, hxe⟩
      obtain ⟨u, v, huv, hl, hi⟩ := h.edge e he
      have hx_uv : x ∈ ({u, v} : Set S) := hi ▸ ⟨hxe, hxK.1⟩
      have huK : u ∈ V_K := by
        rcases hx_uv with hxu | hxv
        · rw [← hxu]; exact hxK
        · rw [hxv] at hxK; exact (hiff_ends e he u v hi).mpr hxK
      have hvK : v ∈ V_K := (hiff_ends e he u v hi).mp huK
      refine ⟨u, v, huv, hl, ?_⟩
      ext y
      constructor
      · rintro ⟨hye, hyK⟩; exact hi ▸ ⟨hye, hyK.1⟩
      · rintro (rfl | rfl)
        · exact ⟨hl.left_mem, huK⟩
        · exact ⟨hl.right_mem, hvK⟩
    · rintro e ⟨he, x, hxK, hxe⟩ f ⟨hf, -, -⟩ hne y ⟨hye, hyf⟩
      have hyV : y ∈ V := h.disj e he f hf hne ⟨hye, hyf⟩
      obtain ⟨u, v, -, -, hi⟩ := h.edge e he
      have hx_uv : x ∈ ({u, v} : Set S) := hi ▸ ⟨hxe, hxK.1⟩
      have hy_uv : y ∈ ({u, v} : Set S) := hi ▸ ⟨hye, hyV⟩
      have huK : u ∈ V_K := by
        rcases hx_uv with hxu | hxv
        · rw [← hxu]; exact hxK
        · rw [hxv] at hxK; exact (hiff_ends e he u v hi).mpr hxK
      have hvK : v ∈ V_K := (hiff_ends e he u v hi).mp huK
      rcases hy_uv with rfl | rfl
      · exact huK
      · exact hvK
  refine ⟨hK, hiff_ends, fun _ he => ⟨fun h' => h'.2, fun h' => ⟨he, h'⟩⟩, ?_, ?_, ?_⟩
  · -- `hK.toDrawing.U ⊆ Γ.U`
    rintro x (hxV | ⟨e, heK, hxe⟩)
    · exact Or.inl hxV.1
    · exact Or.inr ⟨e, heK.1, hxe⟩
  · -- `IsGraphConnected hK.toDrawing.toGraph`
    have hv₀K : v₀ ∈ V_K := ⟨hv₀, ⟨GraphWalk.nil hv₀⟩⟩
    have hreach_v₀ : ∀ u ∈ V_K, Nonempty (GraphWalk hK.toDrawing.toGraph v₀ u) := by
      intro u hu
      obtain ⟨W⟩ := hu.2
      have hlift : ∀ {a b : S} (W : GraphWalk Γ.toGraph a b), a ∈ V_K →
          Nonempty (GraphWalk hK.toDrawing.toGraph a b) := by
        intro a b W
        induction W with
        | nil ha => intro haK; exact ⟨GraphWalk.nil haK⟩
        | @cons a b c e_c hl rest ih =>
          intro haK
          have he_c : e_c ∈ Γ.E := hl.1
          change e_c ∈ arcComponentsIn (gr V E \ V) at he_c
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq h] at he_c
          obtain ⟨e, he, rfl⟩ := he_c
          have hi : e ∩ V = {a, b} := by
            have := hl.2.2.2
            change closure (e \ V) ∩ V = {a, b} at this
            rwa [GraphMinor.GM19.IsGraphD.closure_diff h he] at this
          have hae : a ∈ e := (hi ▸ mem_insert a {b} : a ∈ e ∩ V).1
          have hbK : b ∈ V_K := (hiff_ends e he a b hi).mp haK
          have heK : e ∈ E_K := ⟨he, a, haK, hae⟩
          have hlK : hK.toDrawing.toGraph.IsLink (e \ V_K) a b := by
            have hcK : e \ V_K ∈ hK.toDrawing.E := by
              change e \ V_K ∈ arcComponentsIn (gr V_K E_K \ V_K)
              rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hK]
              exact ⟨e, heK, rfl⟩
            refine ⟨hcK, haK, hbK, ?_⟩
            change closure (e \ V_K) ∩ V_K = {a, b}
            rw [GraphMinor.GM19.IsGraphD.closure_diff hK heK]
            ext y
            constructor
            · rintro ⟨hye, hyK⟩; exact hi ▸ ⟨hye, hyK.1⟩
            · rintro (rfl | rfl)
              · exact ⟨hae, haK⟩
              · exact ⟨(hi ▸ mem_insert_of_mem a (mem_singleton y) : y ∈ e ∩ V).1, hbK⟩
          obtain ⟨W'⟩ := ih hbK
          exact ⟨GraphWalk.cons hlK W'⟩
      exact hlift W hv₀K
    refine ⟨⟨v₀, hv₀K⟩, fun u hu w hw => ?_⟩
    obtain ⟨Wu⟩ := hreach_v₀ u hu
    obtain ⟨Ww⟩ := hreach_v₀ w hw
    exact ⟨Wu.reverse.append Ww⟩
  · -- No isolated vertices in `hK.toDrawing`
    intro v hvK ⟨e, he, hve⟩
    have heK : e ∈ E_K := ⟨he, v, hvK, hve⟩
    refine ⟨e \ V_K, ?_, ?_⟩
    · change e \ V_K ∈ arcComponentsIn (gr V_K E_K \ V_K)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hK]
      exact ⟨e, heK, rfl⟩
    · rwa [GraphMinor.GM19.IsGraphD.closure_diff hK heK]

/-! ## Transferring the vortex depth bound from `S₁` -/

private theorem cyclicPerm_isFence_congr {α : Type*} {Ω₁ Ω₂ : CyclicPerm α}
    (hbar : Ω₁.bar = Ω₂.bar) (hfun : ∀ x ∈ Ω₁.bar, Ω₁.toFun x = Ω₂.toFun x)
    {A B : Set α} : Ω₁.IsFence A B ↔ Ω₂.IsFence A B := by
  have hiter : ∀ (k : ℕ) {x : α}, x ∈ Ω₁.bar → (Ω₁.toFun^[k]) x = (Ω₂.toFun^[k]) x := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hx,
        hfun _ (by rw [← ih hx]; exact Ω₁.iterate_mem k hx)]
  have hfh : ∀ {X : Set α} {x y : α}, x ∈ Ω₁.bar →
      (Ω₁.FirstHitIn X x y ↔ Ω₂.FirstHitIn X x y) := by
    intro X x y hx
    constructor <;> rintro ⟨k, hk1, hky, hyX, hmin⟩ <;> refine ⟨k, hk1, ?_, hyX, ?_⟩
    · rw [← hiter k hx]; exact hky
    · intro j hj1 hjk; rw [← hiter j hx]; exact hmin j hj1 hjk
    · rw [hiter k hx]; exact hky
    · intro j hj1 hjk; rw [hiter j hx]; exact hmin j hj1 hjk
  have hseq : ∀ L : List α, Ω₁.IsClockwiseSeq L ↔ Ω₂.IsClockwiseSeq L := by
    intro L
    unfold CyclicPerm.IsClockwiseSeq
    constructor <;> rintro ⟨hnd, hmem, hhit⟩ <;> refine ⟨hnd, ?_, ?_⟩
    · intro v hv; exact hbar ▸ hmem v hv
    · intro i hi; exact (hfh (hmem _ (List.getElem_mem hi))).mp (hhit i hi)
    · intro v hv; exact hbar.symm ▸ hmem v hv
    · intro i hi; exact (hfh (hbar.symm ▸ hmem _ (List.getElem_mem hi))).mpr (hhit i hi)
  have hcr : ∀ {a₁ a₂ b₁ b₂ : α}, Ω₁.Crosses a₁ a₂ b₁ b₂ ↔ Ω₂.Crosses a₁ a₂ b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    unfold CyclicPerm.Crosses
    simp only [hseq]
  unfold CyclicPerm.IsFence
  simp only [hbar, hcr]

private theorem transactionIn_le_of_gm_bound {S : Society} (hS : S.IsValid)
    {S₁ : GraphMinor.GM09.Society ℕ ℕ} (hS₁_le : S₁.G ≤ S.graph.toGMGraph hS.1)
    {Ω₁ : List ℕ} (hΩ₁_nd : Ω₁.Nodup) (hΩ₁_bar : {w | w ∈ Ω₁} = S₁.Ω.bar)
    (hΩ₁_next : ∀ x ∈ S₁.Ω.bar, (sitesToCyclicPerm Ω₁ hΩ₁_nd).toFun x = S₁.Ω.toFun x)
    {d : ℕ} (hbound : ∀ P_set : Set (_root_.Graph ℕ ℕ), S₁.IsTransaction P_set → P_set.ncard ≤ d) :
    ∀ T : Transaction,
      T.IsTransactionIn S.graph V(S₁.G) E(S₁.G) Ω₁ → T.paths.length ≤ d := by
  intro T hT
  obtain ⟨hpaths_prop, hdisj, A, B, hA, hB, hAB_disj, hAB⟩ := hT
  have hpaths_sub : ∀ P ∈ T.paths, P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} := by
    intro P hP
    have hPi := (hpaths_prop P hP).1
    refine ⟨hPi.1, hPi.2.1, hPi.2.2.1, fun v hv => hS₁_le.vertexSet_mono (hPi.2.2.2.1 v hv),
      fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hPi.2.2.2.2 i
    exact ⟨h1, isSubgraph_edge hS₁_le h2, h3⟩
  let f : Fin T.paths.length → _root_.Graph ℕ ℕ := fun i =>
    (T.paths[i]).toGMSubgraph S.graph hS.1 (hpaths_sub _ (List.getElem_mem i.2))
  let P_set : Set (_root_.Graph ℕ ℕ) := range f
  have hfirst_mem : ∀ (P : Path), P.verts ≠ [] → P.first ∈ P.verts := by
    intro P hne
    cases hv : P.verts with
    | nil => exact (hne hv).elim
    | cons a l => simp [Path.first, hv]
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hPi := (hpaths_prop _ (List.getElem_mem i.2)).1
    have hfmem : (T.paths[i]).first ∈ V(f i) := by
      rw [Path.vertexSet_toGMSubgraph]; exact hfirst_mem _ hPi.1
    rw [hij, Path.vertexSet_toGMSubgraph] at hfmem
    exact hdisj i j hne _ (hfirst_mem _ hPi.1) hfmem
  have hcard : P_set.ncard = T.paths.length := by
    rw [Set.ncard_range_of_injective hfi, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfi_le : ∀ i : Fin T.paths.length, f i ≤ S₁.G := by
    intro i
    have hPi := (hpaths_prop _ (List.getElem_mem i.2)).1
    have hpe := Path.toGMSubgraph_isGraphPathWithEnds hS.1 (hpaths_sub _ (List.getElem_mem i.2))
    refine ⟨fun v hv => ?_, fun e u v hl => ?_⟩
    · rw [Path.vertexSet_toGMSubgraph] at hv
      exact hPi.2.2.2.1 v hv
    · have hlG : (S.graph.toGMGraph hS.1).IsLink e u v := hpe.1.isLink_mono hl
      have heS₁ : e ∈ E(S₁.G) := by
        have hefi : e ∈ E(f i) := _root_.Graph.IsLink.edge_mem hl
        rw [Path.edgeSet_toGMSubgraph] at hefi
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hefi
        exact (hPi.2.2.2.2 ⟨k, hk⟩).2.1
      exact (_root_.Graph.IsSubgraph.isLink_iff hS₁_le heS₁).mpr hlG
  have hends_each : ∀ i : Fin T.paths.length,
      S₁.IsOmegaPathWithEnds (f i) (T.paths[i]).first (T.paths[i]).last := by
    intro i
    have hpe := Path.toGMSubgraph_isGraphPathWithEnds hS.1 (hpaths_sub _ (List.getElem_mem i.2))
    have hpe₁ : IsGraphPathWithEnds S₁.G (f i) (T.paths[i]).first (T.paths[i]).last :=
      ⟨hfi_le i, hpe.2⟩
    rcases hAB _ (List.getElem_mem i.2) with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · refine ⟨hpe₁, fun h => Set.disjoint_left.mp hAB_disj ha (h ▸ hb),
        hΩ₁_bar ▸ hA.mem_sites ha, hΩ₁_bar ▸ hB.mem_sites hb⟩
    · refine ⟨hpe₁, fun h => Set.disjoint_left.mp hAB_disj ha (h.symm ▸ hb),
        hΩ₁_bar ▸ hB.mem_sites hb, hΩ₁_bar ▸ hA.mem_sites ha⟩
  have hdisj_gm : S₁.IsDisjointOmegaPathSet P_set := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨_, _, hends_each i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h => hne (congrArg f h)
      rw [Set.disjoint_left]
      intro v hvi hvj
      rw [Path.vertexSet_toGMSubgraph] at hvi hvj
      exact hdisj i j hij v hvi hvj
  obtain ⟨A', B', hAA', hBB', hfence₀⟩ := exists_isFence_of_disjoint_segments hΩ₁_nd hA hB hAB_disj
  have hfence : S₁.Ω.IsFence A' B' :=
    (cyclicPerm_isFence_congr (sitesToCyclicPerm_bar Ω₁ hΩ₁_nd ▸ hΩ₁_bar)
      (fun x hx => hΩ₁_next x (hΩ₁_bar ▸ hx))).mp hfence₀
  have htr : S₁.IsTransaction P_set := by
    refine ⟨A', B', hdisj_gm, hfence, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases hAB _ (List.getElem_mem i.2) with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨_, hAA' ha, _, hBB' hb, hends_each i⟩
    · exact ⟨_, hAA' ha, _, hBB' hb, (hends_each i).symm⟩
  exact hcard ▸ hbound P_set htr

/-! ## Helper: picking a dart outside a given face of a sphere drawing -/

private theorem exists_dart_outside_face {Γ : Drawing (OnePoint EuclideanPlane)}
    (D : SphereRotationData Γ) {r₀ r₁ : Set (OnePoint EuclideanPlane)}
    (hr₀ : r₀ ∈ Γ.R) (hr₁ : r₁ ∈ Γ.R) (hne : r₀ ≠ r₁) :
    ∃ d : Fin D.SR.m × Bool,
      ¬ D.SR.toMap.SameFace (D.SR.toMapEquiv.symm (d, false))
        (Quot.exists_rep (D.fEquiv.symm ⟨r₀, hr₀⟩)).choose := by
  let f₀ := (Quot.exists_rep (D.fEquiv.symm ⟨r₀, hr₀⟩)).choose
  have hf₀ : Quot.mk D.SR.toMap.fStep f₀ = D.fEquiv.symm ⟨r₀, hr₀⟩ :=
    (Quot.exists_rep (D.fEquiv.symm ⟨r₀, hr₀⟩)).choose_spec
  obtain ⟨z, hz⟩ := Quot.exists_rep (D.fEquiv.symm ⟨r₁, hr₁⟩)
  let p := D.SR.toMapEquiv z
  let d : Fin D.SR.m × Bool := if p.2 then SignedRotation.flipDart p.1 else p.1
  have hzd : D.SR.toMap.SameFace (D.SR.toMapEquiv.symm (d, false)) z := by
    rw [SignedRotation.sameFace_allPos_iff D.allPos]
    simp only [SignedRotation.faceOrbCls, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte,
      d, p]
  refine ⟨d, fun hsf => hne ?_⟩
  have heq_f : D.fEquiv.symm ⟨r₁, hr₁⟩ = D.fEquiv.symm ⟨r₀, hr₀⟩ := by
    rw [← hz, ← hf₀]
    exact hzd.symm.trans hsf
  exact congrArg Subtype.val (D.fEquiv.symm.injective heq_f).symm

/-! ## Main Theorem: `rs9Improper : RS9ImproperStatement` -/

/-- **Graph Minors IX (6.1) in our types (`RS9ImproperStatement`):**
every valid simple society satisfying the four-neighbour condition, with `u ≥ 4` and no improper
crooked transaction of order `u`, admits a cylindrical rendition of depth at most `3 * u + 7`. -/
public theorem rs9Improper : RS9ImproperStatement := by
  classical
  intro S u hS hsimp h4 hu hno
  -- Step 1: Invoke `GM09.theorem_6_1` via `hasSophisticationLE_of_fourNeighbour_no_improper_crooked`
  obtain ⟨S₁, N, hcomp, hrural, hbound⟩ :=
    hasSophisticationLE_of_fourNeighbour_no_improper_crooked hS h4 hu hno
  obtain ⟨⟨hsep, hΩ_sub_N⟩, hNΩ, hNΩ₀, hS₁Ω_bar⟩ := hcomp
  obtain ⟨hS₁_le, hN_le, hV_union, hE_union, hE_disj⟩ := hsep
  -- Step 2: Clean presentation with two closed discs `Δ₀ ⊆ Δ`
  obtain ⟨P, Δ₀, hΔ₀, φ₀, hΔ₀_sub, hU_sub, hU_out, hΔ₀_out, hU_in, hbd₀, hag₀⟩ :=
    exists_two_discs_clean_presentation hrural
  obtain ⟨φ, -, hag⟩ := P.agrees_Δ
  -- Step 3: Build orbit list `Ω₁` for `S₁.Ω` (= `N.Ω₀`)
  have hΩ₁_ex : ∃ (Ω₁ : List ℕ) (hnd : Ω₁.Nodup), {w | w ∈ Ω₁} = S₁.Ω.bar ∧
      (∀ (i j l : ℕ) (hi : i < Ω₁.length) (hj : j < Ω₁.length) (hl : l < Ω₁.length),
        i < j → j < l → S₁.Ω.IsClockwise3 (Ω₁[i]'hi) (Ω₁[j]'hj) (Ω₁[l]'hl)) ∧
      (∀ x ∈ S₁.Ω.bar, (sitesToCyclicPerm Ω₁ hnd).toFun x = S₁.Ω.toFun x) := by
    by_cases hne : S₁.Ω.bar.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      obtain ⟨L, hL⟩ := S₁.Ω.exists_isOrbitList_of_mem hw₀
      refine ⟨L, hL.1, hL.2.2.1, fun _ _ _ _ _ hl hij hjl => isClockwise3_of_isOrbitList hL hij hjl hl,
        fun x hx => ?_⟩
      have hxL : x ∈ L := by
        change x ∈ {v | v ∈ L}
        rw [hL.2.2.1]; exact hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
      have h1 := sitesToCyclicPerm_iterate L hL.1 1 hxL
      rw [Function.iterate_one, List.Nodup.idxOf_getElem hL.1 i hi] at h1
      exact h1.trans (hL.2.2.2 i hi).symm
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨[], List.nodup_nil, by simp [hne], fun _ _ _ _ _ hl => by simp at hl,
        fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨Ω₁, hΩ₁_nd, hΩ₁_bar, hΩ₁_cw, hΩ₁_next⟩ := hΩ₁_ex
  -- Step 4: Subdivide `subBd P.Δ` and `subBd Δ₀` into simple boundary cycles `B_out` and `B_in`
  have hag_pt_out : ∀ v₁ v₂ v₃ : ℕ, N.Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = vertexPt P.Γ v₁ ∧
        (φ (Circle.exp t₂)).1 = vertexPt P.Γ v₂ ∧
        (φ (Circle.exp t₃)).1 = vertexPt P.Γ v₃ := by
    intro v₁ v₂ v₃ hcw
    obtain ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩ := hag.2 v₁ v₂ v₃ hcw
    have hc := (CyclicPerm.isClockwise3_iff.mp hcw)
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.1)] at hp₁
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.2.1)] at hp₂
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hc.2.2.2.2.2.1)] at hp₃
    exact ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩
  have hag_pt_in : ∀ v₁ v₂ v₃ : ℕ, N.Ω₀.IsClockwise3 v₁ v₂ v₃ →
      ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ₀ (Circle.exp t₁)).1 = vertexPt P.Γ v₁ ∧
        (φ₀ (Circle.exp t₂)).1 = vertexPt P.Γ v₂ ∧
        (φ₀ (Circle.exp t₃)).1 = vertexPt P.Γ v₃ := by
    intro v₁ v₂ v₃ hcw
    obtain ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩ := hag₀.2 v₁ v₂ v₃ hcw
    have hc := (CyclicPerm.isClockwise3_iff.mp hcw)
    rw [vertexSet_eq_vertexPt P.Γ (N.bar₀_subset hc.2.2.2.1)] at hp₁
    rw [vertexSet_eq_vertexPt P.Γ (N.bar₀_subset hc.2.2.2.2.1)] at hp₂
    rw [vertexSet_eq_vertexPt P.Γ (N.bar₀_subset hc.2.2.2.2.2.1)] at hp₃
    exact ⟨t₁, t₂, t₃, h12, h23, h31, hp₁, hp₂, hp₃⟩
  have hNΩ_bar : {w | w ∈ S.sites} = N.Ω.bar := by rw [hNΩ]; rfl
  have hNΩ₀_bar : {w | w ∈ Ω₁} = N.Ω₀.bar := by rw [hNΩ₀]; exact hΩ₁_bar
  obtain ⟨B_out⟩ := exists_boundaryCycleData φ hS.2.1 hNΩ_bar
    (fun i j l hi hj hl hij hjl => hNΩ ▸ sitesToCyclicPerm_isClockwise3_of_lt hS.2.1 hi hj hl hij hjl)
    ((vertexPt_injOn P.Γ).mono N.bar_subset)
    (fun w hw => by
      have h1 := hag.1 w hw
      rwa [vertexSet_eq_vertexPt P.Γ (N.bar_subset hw), singleton_subset_iff] at h1)
    hag_pt_out
  obtain ⟨B_in⟩ := exists_boundaryCycleData φ₀ hΩ₁_nd hNΩ₀_bar
    (fun i j l hi hj hl hij hjl => hNΩ₀ ▸ hΩ₁_cw i j l hi hj hl hij hjl)
    ((vertexPt_injOn P.Γ).mono N.bar₀_subset)
    (fun w hw => by
      have h1 := hag₀.1 w hw
      rwa [vertexSet_eq_vertexPt P.Γ (N.bar₀_subset hw), singleton_subset_iff] at h1)
    hag_pt_in
  -- Useful clean-presentation inclusion facts
  have hU_out_pts : ∀ x ∈ P.Γ.drawing.U ∩ subBd P.Δ,
      ∃ v ∈ N.Ω.bar, x = vertexPt P.Γ v := by
    intro x hx
    rw [hU_out, mem_iUnion₂] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)] at hxv
    exact ⟨v, hv, hxv⟩
  have hΔ₀_out_pts : ∀ x ∈ Δ₀ ∩ subBd P.Δ,
      ∃ v ∈ N.Ω.bar, x = vertexPt P.Γ v := by
    intro x hx
    have hx' := hΔ₀_out hx
    rw [mem_iUnion₂] at hx'
    obtain ⟨v, hv, hxv⟩ := hx'
    rw [vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)] at hxv
    exact ⟨v, hv, hxv⟩
  have hU_in_pts : ∀ x ∈ P.Γ.drawing.U ∩ subBd Δ₀,
      ∃ v ∈ N.Ω₀.bar, x = vertexPt P.Γ v := by
    intro x hx
    have hx' := hU_in hx
    rw [mem_iUnion₂] at hx'
    obtain ⟨v, hv, hxv⟩ := hx'
    rw [vertexSet_eq_vertexPt P.Γ (N.bar₀_subset hv)] at hxv
    exact ⟨v, hv, hxv⟩
  have hΩ_in_Bout : ∀ v ∈ N.Ω.bar, vertexPt P.Γ v ∈ range B_out.v := by
    intro v hv
    have hvS : v ∈ S.sites := by change v ∈ {w | w ∈ S.sites}; rw [hNΩ_bar]; exact hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvS
    exact ⟨B_out.idx ⟨j, hj⟩, B_out.hpt ⟨j, hj⟩⟩
  have hΩ₀_in_Bin : ∀ v ∈ N.Ω₀.bar, vertexPt P.Γ v ∈ range B_in.v := by
    intro v hv
    have hvΩ₁ : v ∈ Ω₁ := by change v ∈ {w | w ∈ Ω₁}; rw [hNΩ₀_bar]; exact hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvΩ₁
    exact ⟨B_in.idx ⟨j, hj⟩, B_in.hpt ⟨j, hj⟩⟩
  have hPt_mem_V : ∀ v ∈ V(N.G), vertexPt P.Γ v ∈ P.Γ.drawing.V := by
    intro v hv
    rw [← vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩]
    exact (P.Γ.iso.vertexEquiv ⟨v, hv⟩).2
  -- Step 5: Assemble `IsGraph V_pl E_pl` in `EuclideanPlane` directly (no edge subdivision!)
  let V_pl : Set EuclideanPlane := P.Γ.drawing.V ∪ range B_out.v ∪ range B_in.v
  let E_P : Set (Set EuclideanPlane) := closure '' P.Γ.drawing.E
  let E_pl : Set (Set EuclideanPlane) := E_P ∪ range B_out.e ∪ range B_in.e
  -- Every edge of `P.Γ.drawing.E` is non-loop (since `S.graph.IsSimple`) and `closure c \ V = c`
  have hEP_edge : ∀ c ∈ P.Γ.drawing.E, ∃ u v : EuclideanPlane, u ≠ v ∧
      closure c ∩ P.Γ.drawing.V = {u, v} ∧ IsLineWithEnds (closure c) u v ∧
      closure c \ P.Γ.drawing.V = c := by
    intro c hc
    have hcond := P.Γ.drawing.edge_cond c hc
    have hnot_loop : ∀ x ∈ P.Γ.drawing.V, closure c ∩ P.Γ.drawing.V ≠ {x} := by
      intro x hx hcap
      -- Look up the graph edge `j ∈ E(N.G)` corresponding to `c`
      let j_sub := P.Γ.iso.edgeEquiv.symm ⟨c, hc⟩
      let j : ℕ := j_sub.1
      have hjN : j ∈ E(N.G) := j_sub.2
      have hjS : j ∈ E(S.graph.toGMGraph hS.1) := isSubgraph_edge hN_le hjN
      have hjm : j < S.graph.m := hjS
      let e_pair := S.graph.edge ⟨j, hjm⟩
      have hne_pair : e_pair.1 ≠ e_pair.2 := hsimp.2.1 e_pair (List.getElem_mem hjm)
      have hlinkS : (S.graph.toGMGraph hS.1).IsLink j e_pair.1 e_pair.2 :=
        ⟨hjm, Or.inl ⟨rfl, rfl⟩⟩
      have hlinkN : N.G.IsLink j e_pair.1 e_pair.2 := (_root_.Graph.IsSubgraph.isLink_iff hN_le hjN).mpr hlinkS
      have hlinkD : P.Γ.drawing.toGraph.IsLink c
          (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1
          (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 := by
        have h1 := (P.Γ.iso.isLink_iff ⟨j, hjN⟩ ⟨e_pair.1, hlinkN.left_mem⟩
          ⟨e_pair.2, hlinkN.right_mem⟩).mp hlinkN
        simpa [j_sub, j] using h1
      have hcap2 : closure c ∩ P.Γ.drawing.V =
          {(P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1,
           (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1} := hlinkD.2.2.2
      have h1x : (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1 = x := by
        have : (P.Γ.iso.vertexEquiv ⟨e_pair.1, hlinkN.left_mem⟩).1 ∈ ({x} : Set _) := by
          rw [← hcap, hcap2]; exact mem_insert _ _
        exact this
      have h2x : (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 = x := by
        have : (P.Γ.iso.vertexEquiv ⟨e_pair.2, hlinkN.right_mem⟩).1 ∈ ({x} : Set _) := by
          rw [← hcap, hcap2]; exact mem_insert_of_mem _ rfl
        exact this
      have hv_eq := P.Γ.iso.vertexEquiv.injective (Subtype.ext (h1x.trans h2x.symm))
      exact hne_pair (congrArg Subtype.val hv_eq)
    rcases hcond with ⟨u, v, huv, hcap, hline⟩ | ⟨x, hcap, _⟩
    · refine ⟨u, v, huv, hcap, hline, ?_⟩
      -- Show `closure c \ P.Γ.drawing.V = c` by arc-component maximality of `c`
      have hsub_c : c ⊆ closure c \ P.Γ.drawing.V := fun y hy => ⟨subset_closure hy, (hc.2.1 hy).2⟩
      have hdiff_eq : closure c \ P.Γ.drawing.V = closure c \ {u, v} := by
        ext y; constructor
        · rintro ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (hcap ▸ h : y ∈ closure c ∩ P.Γ.drawing.V).2⟩
        · rintro ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (hcap ▸ ⟨hy1, h⟩)⟩
      have hsub_UV : closure c \ P.Γ.drawing.V ⊆ P.Γ.drawing.U \ P.Γ.drawing.V :=
        fun y hy => ⟨closure_minimal (hc.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hy.1, hy.2⟩
      have hpc : IsPathConnected (closure c \ P.Γ.drawing.V) := by
        rw [hdiff_eq]
        exact isPathConnected_edge hline huv (hdiff_eq ▸ hc.1.mono hsub_c)
      exact hc.2.2.2 (closure c \ P.Γ.drawing.V) hsub_UV hpc hsub_c
    · exact (hnot_loop x (hcap ▸ mem_singleton x : x ∈ closure c ∩ P.Γ.drawing.V).2 hcap).elim
  have hG_pl : IsGraph V_pl E_pl := by
    have hBout_ne : ∀ i : Fin B_out.k,
        B_out.v i ≠ B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩ := by
      intro i h
      have hval := congrArg Fin.val (B_out.hv_inj h)
      dsimp only at hval
      have hk := B_out.hk; have hi := i.2
      by_cases h1 : i.1 + 1 < B_out.k
      · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
      · rw [show i.1 + 1 = B_out.k by wr_omega, Nat.mod_self] at hval; wr_omega
    have hBin_ne : ∀ i : Fin B_in.k,
        B_in.v i ≠ B_in.v ⟨(i.1 + 1) % B_in.k, Nat.mod_lt _ (by have := B_in.hk; wr_omega)⟩ := by
      intro i h
      have hval := congrArg Fin.val (B_in.hv_inj h)
      dsimp only at hval
      have hk := B_in.hk; have hi := i.2
      by_cases h1 : i.1 + 1 < B_in.k
      · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
      · rw [show i.1 + 1 = B_in.k by wr_omega, Nat.mod_self] at hval; wr_omega
    have hcl_sub_U : ∀ c ∈ P.Γ.drawing.E, closure c ⊆ P.Γ.drawing.U := fun c hc =>
      closure_minimal (hc.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U
    have hsubBd₀_sub : subBd Δ₀ ⊆ Δ₀ := (subBd_eq_discBd_plane hΔ₀) ▸ discBd_subset Δ₀
    refine ⟨(P.Γ.drawing.finite_V.union (finite_range B_out.v)).union (finite_range B_in.v),
      ((P.Γ.drawing.finite_edges.image closure).union (finite_range B_out.e)).union
        (finite_range B_in.e), ?_, ?_⟩
    · rintro e ((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · obtain ⟨u, v, huv, hcap, hline, _⟩ := hEP_edge c hc
        refine ⟨u, v, huv, hline, ?_⟩
        ext x
        constructor
        · rintro ⟨hxcl, (hxV | ⟨i, rfl⟩) | ⟨j, rfl⟩⟩
          · exact hcap ▸ ⟨hxcl, hxV⟩
          · obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hcl_sub_U c hc hxcl, B_out.hv_mem i⟩
            exact hcap ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
          · obtain ⟨w, hw, hEq⟩ := hU_in_pts _ ⟨hcl_sub_U c hc hxcl, B_in.hv_mem j⟩
            exact hcap ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar₀_subset hw)⟩
        · intro hx; have h' : x ∈ closure c ∩ P.Γ.drawing.V := hcap.symm ▸ hx
          exact ⟨h'.1, Or.inl (Or.inl h'.2)⟩
      · refine ⟨B_out.v i, B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩,
          hBout_ne i, B_out.he_line i, ?_⟩
        ext x
        constructor
        · rintro ⟨hxe, (hxV | hxBout) | ⟨j, rfl⟩⟩
          · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_out.he_sub i hxe⟩
            exact B_out.he_inter_V i ▸ ⟨hxe, hΩ_in_Bout w hw⟩
          · exact B_out.he_inter_V i ▸ ⟨hxe, hxBout⟩
          · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.hv_mem j), B_out.he_sub i hxe⟩
            exact B_out.he_inter_V i ▸ ⟨hxe, hEq ▸ hΩ_in_Bout w hw⟩
        · intro hx; have h' : x ∈ B_out.e i ∩ range B_out.v := (B_out.he_inter_V i).symm ▸ hx
          exact ⟨h'.1, Or.inl (Or.inr h'.2)⟩
      · refine ⟨B_in.v j, B_in.v ⟨(j.1 + 1) % B_in.k, Nat.mod_lt _ (by have := B_in.hk; wr_omega)⟩,
          hBin_ne j, B_in.he_line j, ?_⟩
        ext x
        constructor
        · rintro ⟨hxe, (hxV | ⟨i, rfl⟩) | hxBin⟩
          · obtain ⟨w, hw, rfl⟩ := hU_in_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_in.he_sub j hxe⟩
            exact B_in.he_inter_V j ▸ ⟨hxe, hΩ₀_in_Bin w hw⟩
          · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.he_sub j hxe), B_out.hv_mem i⟩
            have hwU : B_out.v i ∈ P.Γ.drawing.U := hEq ▸ vertexPt_mem_U P.Γ (N.bar_subset hw)
            obtain ⟨w', hw', hEq'⟩ := hU_in_pts _ ⟨hwU, B_in.he_sub j hxe⟩
            exact B_in.he_inter_V j ▸ ⟨hxe, hEq' ▸ hΩ₀_in_Bin w' hw'⟩
          · exact B_in.he_inter_V j ▸ ⟨hxe, hxBin⟩
        · intro hx; have h' : x ∈ B_in.e j ∩ range B_in.v := (B_in.he_inter_V j).symm ▸ hx
          exact ⟨h'.1, Or.inr h'.2⟩
    · -- `disj`
      rintro e₁ ((⟨c₁, hc₁, rfl⟩ | ⟨i₁, rfl⟩) | ⟨j₁, rfl⟩)
        e₂ ((⟨c₂, hc₂, rfl⟩ | ⟨i₂, rfl⟩) | ⟨j₂, rfl⟩) hne x ⟨hx1, hx2⟩
      · by_contra hxV
        have hxV' : x ∉ P.Γ.drawing.V := fun h => hxV (Or.inl (Or.inl h))
        obtain ⟨-, -, -, -, -, hdiff1⟩ := hEP_edge c₁ hc₁
        obtain ⟨-, -, -, -, -, hdiff2⟩ := hEP_edge c₂ hc₂
        have h1 : x ∈ c₁ := hdiff1 ▸ ⟨hx1, hxV'⟩
        have h2 : x ∈ c₂ := hdiff2 ▸ ⟨hx2, hxV'⟩
        exact hne (congrArg closure (arcComp_eq_of_mem hc₁ hc₂ h1 h2))
      · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨hcl_sub_U c₁ hc₁ hx1, B_out.he_sub i₂ hx2⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw)))
      · obtain ⟨w, hw, rfl⟩ := hU_in_pts x ⟨hcl_sub_U c₁ hc₁ hx1, B_in.he_sub j₂ hx2⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar₀_subset hw)))
      · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨hcl_sub_U c₂ hc₂ hx2, B_out.he_sub i₁ hx1⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw)))
      · have hij : i₁ ≠ i₂ := fun h => hne (by rw [h])
        exact Or.inl (Or.inr (B_out.he_disj i₁ i₂ hij ⟨hx1, hx2⟩))
      · obtain ⟨w, hw, rfl⟩ := hΔ₀_out_pts x ⟨hsubBd₀_sub (B_in.he_sub j₂ hx2), B_out.he_sub i₁ hx1⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw)))
      · obtain ⟨w, hw, rfl⟩ := hU_in_pts x ⟨hcl_sub_U c₂ hc₂ hx2, B_in.he_sub j₁ hx1⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar₀_subset hw)))
      · obtain ⟨w, hw, rfl⟩ := hΔ₀_out_pts x ⟨hsubBd₀_sub (B_in.he_sub j₁ hx1), B_out.he_sub i₂ hx2⟩
        exact Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw)))
      · have hij : j₁ ≠ j₂ := fun h => hne (by rw [h])
        exact Or.inr (B_in.he_disj j₁ j₂ hij ⟨hx1, hx2⟩)
  -- Step 6: Lift to `OnePoint EuclideanPlane` and build `Γ₁ := hG_sph.toDrawing`
  let V_sph : Set (OnePoint EuclideanPlane) := toSph '' V_pl
  let E_sph : Set (Set (OnePoint EuclideanPlane)) := (fun e => toSph '' e) '' E_pl
  have hG_sph : IsGraph V_sph E_sph := isGraph_toSph hG_pl
  let Γ₁ : Drawing (OnePoint EuclideanPlane) := hG_sph.toDrawing
  have hinf_Γ₁ : (OnePoint.infty : OnePoint EuclideanPlane) ∉ Γ₁.U := by
    rintro (⟨x, -, hx⟩ | ⟨_, ⟨e, -, rfl⟩, ⟨x, -, hx⟩⟩)
    · exact toSph_ne_infty x hx
    · exact toSph_ne_infty x hx
  -- Carrier of `Γ₁` is `toSph '' (P.Γ.drawing.U ∪ subBd P.Δ ∪ subBd Δ₀)`
  have hΓ₁_U_sub : Γ₁.U ⊆ toSph '' (P.Γ.drawing.U ∪ subBd P.Δ ∪ subBd Δ₀) := by
    rintro y (⟨x, (hxV | ⟨i, rfl⟩) | ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨e, ((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩), rfl⟩, ⟨x, hxe, rfl⟩⟩)
    · exact ⟨x, Or.inl (Or.inl (P.Γ.drawing.V_subset_U hxV)), rfl⟩
    · exact ⟨_, Or.inl (Or.inr (B_out.hv_mem i)), rfl⟩
    · exact ⟨_, Or.inr (B_in.hv_mem j), rfl⟩
    · exact ⟨x, Or.inl (Or.inl (closure_minimal (hc.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxe)), rfl⟩
    · exact ⟨x, Or.inl (Or.inr (B_out.he_sub i hxe)), rfl⟩
    · exact ⟨x, Or.inr (B_in.he_sub j hxe), rfl⟩
  -- Region properties for `r_out` and `r_in`
  let r_out : Set (OnePoint EuclideanPlane) := (toSph '' P.Δ)ᶜ
  let r_in : Set (OnePoint EuclideanPlane) := toSph '' interior Δ₀
  obtain ⟨hro_open, hro_ne, hro_pre, hro_fr, hro_sub_cl, hro_disj_int⟩ :=
    sphere_outer_region_props P.isClosedDisc_Δ
  obtain ⟨hri_open, hri_ne, hri_pre, hri_cl, hri_fr⟩ :=
    sphere_inner_region_props hΔ₀
  have hsubBd_sub : subBd P.Δ ⊆ P.Δ := (subBd_eq_discBd_plane P.isClosedDisc_Δ) ▸ discBd_subset P.Δ
  have hsubBd₀_sub : subBd Δ₀ ⊆ Δ₀ := (subBd_eq_discBd_plane hΔ₀) ▸ discBd_subset Δ₀
  have hro_disj_U : Disjoint r_out Γ₁.U := by
    rw [Set.disjoint_left]
    intro y hyo hyU
    obtain ⟨x, hx, rfl⟩ := hΓ₁_U_sub hyU
    apply hyo
    refine ⟨x, ?_, rfl⟩
    rcases hx with (hxU | hxout) | hxin
    · exact (hU_sub hxU).1
    · exact hsubBd_sub hxout
    · exact hΔ₀_sub (hsubBd₀_sub hxin)
  have hri_disj_U : Disjoint r_in Γ₁.U := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx_int, rfl⟩ hyU
    obtain ⟨x', hx', hxx'⟩ := hΓ₁_U_sub hyU
    have hx_eq : x' = x := toSph_injective hxx'
    rw [hx_eq] at hx'
    rcases hx' with (hxU | hxout) | hxin
    · exact (hU_sub hxU).2 hx_int
    · -- `x ∈ interior Δ₀ ⊆ interior P.Δ`, disjoint from `subBd P.Δ`
      have hx_intP : x ∈ interior P.Δ := interior_mono hΔ₀_sub hx_int
      have hx_dI : x ∈ discInt P.Δ := interior_eq_discInt_plane P.isClosedDisc_Δ ▸ hx_intP
      exact hx_dI.2 (subBd_eq_discBd_plane P.isClosedDisc_Δ ▸ hxout)
    · have hx_dI : x ∈ discInt Δ₀ := interior_eq_discInt_plane hΔ₀ ▸ hx_int
      exact hx_dI.2 (subBd_eq_discBd_plane hΔ₀ ▸ hxin)
  have hro_fr_sub : frontier r_out ⊆ ⋃ i : Fin B_out.k, toSph '' B_out.e i := by
    rw [hro_fr, ← image_iUnion]
    exact image_mono B_out.hcover.symm.subset
  have hri_fr_sub : frontier r_in ⊆ ⋃ j : Fin B_in.k, toSph '' B_in.e j := by
    rw [hri_fr, ← image_iUnion]
    exact image_mono B_in.hcover.symm.subset
  -- Step 7: Reachability and non-isolation in `Γ₁` from `S.FourNeighbour`
  have hBout_walk : ∀ i : Fin B_out.k,
      Nonempty (GraphWalk Γ₁.toGraph (toSph (B_out.v ⟨0, by have := B_out.hk; wr_omega⟩))
        (toSph (B_out.v i))) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      exact ⟨GraphWalk.nil ⟨B_out.v ⟨0, hi⟩, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩⟩
    | succ i ih =>
      obtain ⟨W⟩ := ih (by wr_omega)
      have he_mem : toSph '' B_out.e ⟨i, by wr_omega⟩ ∈ E_sph :=
        ⟨B_out.e ⟨i, by wr_omega⟩, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩
      have hi_next : (⟨(i + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩ : Fin B_out.k) =
          ⟨i + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      have hl : Γ₁.toGraph.IsLink ((toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph)
          (toSph (B_out.v ⟨i, by wr_omega⟩)) (toSph (B_out.v ⟨i + 1, hi⟩)) := by
        have hc : (toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph ∈ Γ₁.E := by
          change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
          exact ⟨_, he_mem, rfl⟩
        have hcap : (toSph '' B_out.e ⟨i, by wr_omega⟩) ∩ V_sph =
            {toSph (B_out.v ⟨i, by wr_omega⟩), toSph (B_out.v ⟨i + 1, hi⟩)} := by
          rw [← image_inter toSph_injective]
          obtain ⟨u, v, -, hl', hi'⟩ := hG_pl.edge (B_out.e ⟨i, by wr_omega⟩) (Or.inl (Or.inr ⟨_, rfl⟩))
          have h1 : B_out.e ⟨i, by wr_omega⟩ ∩ V_pl =
              {B_out.v ⟨i, by wr_omega⟩, B_out.v ⟨i + 1, hi⟩} := by
            rw [← hi_next]
            ext x
            constructor
            · rintro ⟨hxe, (hxV | hxBout) | ⟨j, rfl⟩⟩
              · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_out.he_sub _ hxe⟩
                exact B_out.he_inter_V _ ▸ ⟨hxe, hΩ_in_Bout w hw⟩
              · exact B_out.he_inter_V _ ▸ ⟨hxe, hxBout⟩
              · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.hv_mem j), B_out.he_sub _ hxe⟩
                exact B_out.he_inter_V _ ▸ ⟨hxe, hEq ▸ hΩ_in_Bout w hw⟩
            · intro hx; have h' := (B_out.he_inter_V _).symm ▸ hx
              exact ⟨h'.1, Or.inl (Or.inr h'.2)⟩
          rw [h1, image_pair]
        refine ⟨hc, ⟨_, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩, ⟨_, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩, ?_⟩
        change closure ((toSph '' B_out.e ⟨i, by wr_omega⟩) \ V_sph) ∩ V_sph = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_mem, hcap]
      exact ⟨W.append (GraphWalk.cons hl (GraphWalk.nil ⟨_, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩))⟩
  have hBin_walk : ∀ j : Fin B_in.k,
      Nonempty (GraphWalk Γ₁.toGraph (toSph (B_in.v ⟨0, by have := B_in.hk; wr_omega⟩))
        (toSph (B_in.v j))) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      exact ⟨GraphWalk.nil ⟨B_in.v ⟨0, hj⟩, Or.inr ⟨_, rfl⟩, rfl⟩⟩
    | succ j ih =>
      obtain ⟨W⟩ := ih (by wr_omega)
      have he_mem : toSph '' B_in.e ⟨j, by wr_omega⟩ ∈ E_sph :=
        ⟨B_in.e ⟨j, by wr_omega⟩, Or.inr ⟨_, rfl⟩, rfl⟩
      have hj_next : (⟨(j + 1) % B_in.k, Nat.mod_lt _ (by have := B_in.hk; wr_omega)⟩ : Fin B_in.k) =
          ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      have hl : Γ₁.toGraph.IsLink ((toSph '' B_in.e ⟨j, by wr_omega⟩) \ V_sph)
          (toSph (B_in.v ⟨j, by wr_omega⟩)) (toSph (B_in.v ⟨j + 1, hj⟩)) := by
        have hc : (toSph '' B_in.e ⟨j, by wr_omega⟩) \ V_sph ∈ Γ₁.E := by
          change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
          exact ⟨_, he_mem, rfl⟩
        have hcap : (toSph '' B_in.e ⟨j, by wr_omega⟩) ∩ V_sph =
            {toSph (B_in.v ⟨j, by wr_omega⟩), toSph (B_in.v ⟨j + 1, hj⟩)} := by
          rw [← image_inter toSph_injective]
          have h1 : B_in.e ⟨j, by wr_omega⟩ ∩ V_pl =
              {B_in.v ⟨j, by wr_omega⟩, B_in.v ⟨j + 1, hj⟩} := by
            rw [← hj_next]
            ext x
            constructor
            · rintro ⟨hxe, (hxV | ⟨i, rfl⟩) | hxBin⟩
              · obtain ⟨w, hw, rfl⟩ := hU_in_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_in.he_sub _ hxe⟩
                exact B_in.he_inter_V _ ▸ ⟨hxe, hΩ₀_in_Bin w hw⟩
              · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.he_sub _ hxe), B_out.hv_mem i⟩
                have hwU : B_out.v i ∈ P.Γ.drawing.U := hEq ▸ vertexPt_mem_U P.Γ (N.bar_subset hw)
                obtain ⟨w', hw', hEq'⟩ := hU_in_pts _ ⟨hwU, B_in.he_sub _ hxe⟩
                exact B_in.he_inter_V _ ▸ ⟨hxe, hEq' ▸ hΩ₀_in_Bin w' hw'⟩
              · exact B_in.he_inter_V _ ▸ ⟨hxe, hxBin⟩
            · intro hx; have h' := (B_in.he_inter_V _).symm ▸ hx
              exact ⟨h'.1, Or.inr h'.2⟩
          rw [h1, image_pair]
        refine ⟨hc, ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩, ?_⟩
        change closure ((toSph '' B_in.e ⟨j, by wr_omega⟩) \ V_sph) ∩ V_sph = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_mem, hcap]
      exact ⟨W.append (GraphWalk.cons hl (GraphWalk.nil ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩))⟩
  let v_out0 : OnePoint EuclideanPlane := toSph (B_out.v ⟨0, by have := B_out.hk; wr_omega⟩)
  let v_in0 : OnePoint EuclideanPlane := toSph (B_in.v ⟨0, by have := B_in.hk; wr_omega⟩)
  have hv_out0_V : v_out0 ∈ V_sph := ⟨_, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩
  have hv_in0_V : v_in0 ∈ V_sph := ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩
  -- Every edge of `N.G` gives a link in `Γ₁.toGraph`!
  have hN_link_Γ₁ : ∀ {j u v : ℕ}, N.G.IsLink j u v →
      ∃ c ∈ E_sph, Γ₁.toGraph.IsLink (c \ V_sph) (toSph (vertexPt P.Γ u)) (toSph (vertexPt P.Γ v)) := by
    intro j u v hlink
    have hjN : j ∈ E(N.G) := hlink.edge_mem
    let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
    have he_c : e_c ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
    have hlinkD := (P.Γ.iso.isLink_iff ⟨j, hjN⟩ ⟨u, hlink.left_mem⟩ ⟨v, hlink.right_mem⟩).mp hlink
    have hcapD : closure e_c ∩ P.Γ.drawing.V = {vertexPt P.Γ u, vertexPt P.Γ v} := by
      simpa [e_c, vertexEquiv_eq_vertexPt] using hlinkD.2.2.2
    have he_pl : closure e_c ∈ E_pl := Or.inl (Or.inl ⟨e_c, he_c, rfl⟩)
    have he_sph : toSph '' closure e_c ∈ E_sph := ⟨closure e_c, he_pl, rfl⟩
    have hc_E : (toSph '' closure e_c) \ V_sph ∈ Γ₁.E := by
      change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨_, he_sph, rfl⟩
    have hcap_pl : closure e_c ∩ V_pl = {vertexPt P.Γ u, vertexPt P.Γ v} := by
      ext x
      constructor
      · rintro ⟨hxcl, (hxV | ⟨i, rfl⟩) | ⟨k, rfl⟩⟩
        · exact hcapD ▸ ⟨hxcl, hxV⟩
        · have hxU : B_out.v i ∈ P.Γ.drawing.U :=
            closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
          obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hxU, B_out.hv_mem i⟩
          exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
        · have hxU : B_in.v k ∈ P.Γ.drawing.U :=
            closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
          obtain ⟨w, hw, hEq⟩ := hU_in_pts _ ⟨hxU, B_in.hv_mem k⟩
          exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar₀_subset hw)⟩
      · intro hx; have h' := hcapD.symm ▸ hx
        exact ⟨h'.1, Or.inl (Or.inl h'.2)⟩
    refine ⟨toSph '' closure e_c, he_sph, hc_E,
      ⟨_, Or.inl (Or.inl (hPt_mem_V u hlink.left_mem)), rfl⟩,
      ⟨_, Or.inl (Or.inl (hPt_mem_V v hlink.right_mem)), rfl⟩, ?_⟩
    change closure ((toSph '' closure e_c) \ V_sph) ∩ V_sph = _
    rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_sph, ← image_inter toSph_injective, hcap_pl, image_pair]
  -- By `S.FourNeighbour`, EVERY vertex of `V_sph` reaches `v_out0` or `v_in0` AND has an incident edge!
  have hV_reach : ∀ x ∈ V_sph,
      (Nonempty (GraphWalk Γ₁.toGraph v_out0 x) ∨ Nonempty (GraphWalk Γ₁.toGraph v_in0 x)) ∧
      (∃ e ∈ E_sph, x ∈ e) := by
    have hN_reach : ∀ v ∈ V(N.G),
        (Nonempty (GraphWalk Γ₁.toGraph v_out0 (toSph (vertexPt P.Γ v))) ∨
         Nonempty (GraphWalk Γ₁.toGraph v_in0 (toSph (vertexPt P.Γ v)))) ∧
        (∃ e ∈ E_sph, toSph (vertexPt P.Γ v) ∈ e) := by
      -- Prove via contradiction on the unreachable set `U_unreach ⊆ V(N.G) \ (N.Ω.bar ∪ N.Ω₀.bar)`!
      let U_bad : Set ℕ := {v ∈ V(N.G) |
        ¬ ((Nonempty (GraphWalk Γ₁.toGraph v_out0 (toSph (vertexPt P.Γ v))) ∨
            Nonempty (GraphWalk Γ₁.toGraph v_in0 (toSph (vertexPt P.Γ v)))) ∧
           (∃ e ∈ E_sph, toSph (vertexPt P.Γ v) ∈ e))}
      have hU_bad_sub : ∀ u ∈ U_bad, u < S.graph.n ∧ u ∉ S.sites ∧ u ∉ N.Ω₀.bar := by
        intro u ⟨huV, huBad⟩
        have hult : u < S.graph.n := hN_le.vertexSet_mono huV
        have huNotΩ : u ∉ N.Ω.bar := by
          intro huΩ
          obtain ⟨i, hi⟩ := hΩ_in_Bout u huΩ
          apply huBad
          refine ⟨Or.inl ?_, ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩,
            ⟨B_out.v i, (B_out.he_line i).left_mem, by rw [hi]⟩⟩⟩
          rw [← hi]; exact hBout_walk i
        have huNotΩ₀ : u ∉ N.Ω₀.bar := by
          intro huΩ₀
          obtain ⟨j, hj⟩ := hΩ₀_in_Bin u huΩ₀
          apply huBad
          refine ⟨Or.inr ?_, ⟨toSph '' B_in.e j, ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩,
            ⟨B_in.v j, (B_in.he_line j).left_mem, by rw [hj]⟩⟩⟩
          rw [← hj]; exact hBin_walk j
        exact ⟨hult, fun h => huNotΩ (hNΩ_bar ▸ h), huNotΩ₀⟩
      have hU_empty : U_bad = ∅ := by
        by_contra hne
        obtain ⟨u₀, hu₀⟩ := nonempty_iff_ne_empty.mpr hne
        have h4n := h4 U_bad ⟨u₀, hu₀⟩ (fun u hu => ⟨(hU_bad_sub u hu).1, (hU_bad_sub u hu).2.1⟩)
        have hnbr_ne : (S.nbrs U_bad).Nonempty := by
          by_contra h'
          rw [not_nonempty_iff_eq_empty] at h'
          rw [h', ncard_empty] at h4n
          wr_omega
        obtain ⟨w, hw_lt, hw_notU, u, hu_bad, hadj⟩ := hnbr_ne
        obtain ⟨j, hlinkS⟩ := S.graph.toGMGraph_adj_of_adj hS.1 hadj
        have hjE : j ∈ E(S₁.G) ∨ j ∈ E(N.G) := by
          have : j ∈ E(S₁.G) ∪ E(N.G) := hE_union.symm ▸ hlinkS.edge_mem
          exact this
        have hjN : j ∈ E(N.G) := by
          rcases hjE with hj1 | hj2
          · exfalso
            have huS₁ : u ∈ V(S₁.G) := ((_root_.Graph.IsSubgraph.isLink_iff hS₁_le hj1).mpr hlinkS).left_mem
            have huΩ₀ : u ∈ N.Ω₀.bar := by
              rw [hNΩ₀, hS₁Ω_bar]; exact ⟨huS₁, hu_bad.1⟩
            exact (hU_bad_sub u hu_bad).2.2 huΩ₀
          · exact hj2
        have hlinkN : N.G.IsLink j u w := (_root_.Graph.IsSubgraph.isLink_iff hN_le hjN).mpr hlinkS
        have hwV : w ∈ V(N.G) := hlinkN.right_mem
        have hw_good : (Nonempty (GraphWalk Γ₁.toGraph v_out0 (toSph (vertexPt P.Γ w))) ∨
            Nonempty (GraphWalk Γ₁.toGraph v_in0 (toSph (vertexPt P.Γ w)))) ∧
            (∃ e ∈ E_sph, toSph (vertexPt P.Γ w) ∈ e) := by
          by_contra hbad
          exact hw_notU ⟨hwV, hbad⟩
        obtain ⟨c, hcE, hlinkΓ⟩ := hN_link_Γ₁ hlinkN
        have hu_inc : toSph (vertexPt P.Γ u) ∈ c := by
          have h1 := hlinkΓ.2.2.2
          change closure (c \ V_sph) ∩ V_sph = _ at h1
          rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph hcE] at h1
          exact (h1 ▸ mem_insert _ _ : toSph (vertexPt P.Γ u) ∈ c ∩ V_sph).1
        apply hu_bad.2
        refine ⟨?_, ⟨c, hcE, hu_inc⟩⟩
        rcases hw_good.1 with hW | hW
        · obtain ⟨W⟩ := hW
          exact Or.inl ⟨W.append (GraphWalk.cons hlinkΓ.symm (GraphWalk.nil hlinkΓ.2.1))⟩
        · obtain ⟨W⟩ := hW
          exact Or.inr ⟨W.append (GraphWalk.cons hlinkΓ.symm (GraphWalk.nil hlinkΓ.2.1))⟩
      intro v hv
      by_contra hbad
      have : v ∈ U_bad := ⟨hv, hbad⟩
      rw [hU_empty] at this
      exact this
    rintro _ ⟨x, (hxV | ⟨i, rfl⟩) | ⟨j, rfl⟩, rfl⟩
    · let v_sub := P.Γ.iso.vertexEquiv.symm ⟨x, hxV⟩
      have hx_eq : x = vertexPt P.Γ v_sub.1 := by
        rw [← vertexEquiv_eq_vertexPt P.Γ v_sub]
        exact (congrArg Subtype.val (P.Γ.iso.vertexEquiv.apply_symm_apply ⟨x, hxV⟩)).symm
      rw [hx_eq]
      exact hN_reach v_sub.1 v_sub.2
    · exact ⟨Or.inl (hBout_walk i), ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩,
        ⟨B_out.v i, (B_out.he_line i).left_mem, rfl⟩⟩⟩
    · exact ⟨Or.inr (hBin_walk j), ⟨toSph '' B_in.e j, ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩,
        ⟨B_in.v j, (B_in.he_line j).left_mem, rfl⟩⟩⟩
  -- Helper: check `e' ⊆ closure r_out ↔ e' ∈ C_out` and `e' ⊆ closure r_in ↔ e' ∈ C_in` for ANY subgraph `K`!
  have hcl_out_edge : ∀ {V' : Set (OnePoint EuclideanPlane)} {E' : Set (Set (OnePoint EuclideanPlane))}
      (hK : IsGraph V' E'), V' ⊆ V_sph → E' ⊆ E_sph →
      (∀ i : Fin B_out.k, toSph '' B_out.e i ∈ E') →
      ∀ c : hK.toDrawing.E,
        c.1 ⊆ closure r_out ↔ ∃ i : Fin B_out.k, (toSph '' B_out.e i) \ V' = c.1 := by
    intro V' E' hK hV' hE' hBout_E' ⟨c, hc⟩
    have hc' : c ∈ arcComponentsIn (gr V' E' \ V') := hc
    rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hK] at hc'
    obtain ⟨e_s, he_s, rfl⟩ := hc'
    obtain ⟨e_p, he_p, rfl⟩ := hE' he_s
    constructor
    · intro hsub
      rcases he_p with (⟨c_p, hc_p, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exfalso
        obtain ⟨x, hx_c, hx_notV'⟩ := GraphMinor.GM19.IsGraphD.inner_nonempty hK he_s
        obtain ⟨y, hy_cl, rfl⟩ := hx_c
        have hy_notV : y ∉ P.Γ.drawing.V := by
          intro hyV
          obtain ⟨u, v, huv, -, hi'⟩ := hK.edge _ he_s
          obtain ⟨u₀, v₀, -, -, hi₀⟩ := hG_sph.edge _ (hE' he_s)
          have hsub_cap : ({u, v} : Set _) ⊆ {u₀, v₀} := by
            rw [← hi', ← hi₀]; exact inter_subset_inter_right _ hV'
          have heq_cap : ({u, v} : Set _) = {u₀, v₀} := by
            have ha := hsub_cap (mem_insert u {v})
            have hb := hsub_cap (mem_insert_of_mem u rfl)
            rcases ha with rfl | rfl <;> rcases hb with h1 | h2
            · exact (huv h1.symm).elim
            · rw [h2]
            · rw [h1]; ext z; simp [or_comm]
            · exact (huv h2.symm).elim
          have hcap_y : toSph y ∈ (toSph '' closure c_p) ∩ V' := by
            rw [hi', heq_cap, ← hi₀]
            exact ⟨⟨y, hy_cl, rfl⟩, ⟨y, Or.inl (Or.inl hyV), rfl⟩⟩
          exact hx_notV' hcap_y.2
        have hy_int : y ∈ interior P.Δ := by
          have hyU : y ∈ P.Γ.drawing.U :=
            closure_minimal (hc_p.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hy_cl
          have hyΔ : y ∈ P.Δ := (hU_sub hyU).1
          rw [interior_eq_discInt_plane P.isClosedDisc_Δ]
          refine ⟨hyΔ, fun hybd => ?_⟩
          rw [← subBd_eq_discBd_plane P.isClosedDisc_Δ] at hybd
          obtain ⟨w, hw, rfl⟩ := hU_out_pts y ⟨hyU, hybd⟩
          exact hy_notV (hPt_mem_V w (N.bar_subset hw))
        exact Set.disjoint_left.mp hro_disj_int ⟨y, hy_int, rfl⟩ (hsub ⟨⟨y, hy_cl, rfl⟩, hx_notV'⟩)
      · exact ⟨i, rfl⟩
      · exfalso
        obtain ⟨x, hx_c, hx_notV'⟩ := GraphMinor.GM19.IsGraphD.inner_nonempty hK he_s
        obtain ⟨y, hy_e, rfl⟩ := hx_c
        -- `y ∈ B_in.e j ⊆ subBd Δ₀ ⊆ Δ₀ ⊆ P.Δ`; if `y ∈ subBd P.Δ`, then `y ∈ V(N.Ω) ⊆ range B_in.v`, contradicting `toSph y ∉ V'`!
        have hy_int : y ∈ interior P.Δ := by
          have hyΔ₀ : y ∈ Δ₀ := hsubBd₀_sub (B_in.he_sub j hy_e)
          rw [interior_eq_discInt_plane P.isClosedDisc_Δ]
          refine ⟨hΔ₀_sub hyΔ₀, fun hybd => ?_⟩
          rw [← subBd_eq_discBd_plane P.isClosedDisc_Δ] at hybd
          obtain ⟨w, hw, rfl⟩ := hΔ₀_out_pts y ⟨hyΔ₀, hybd⟩
          obtain ⟨u, v, huv, -, hi'⟩ := hK.edge _ he_s
          obtain ⟨u₀, v₀, -, -, hi₀⟩ := hG_sph.edge _ (hE' he_s)
          have hsub_cap : ({u, v} : Set _) ⊆ {u₀, v₀} := by
            rw [← hi', ← hi₀]; exact inter_subset_inter_right _ hV'
          have heq_cap : ({u, v} : Set _) = {u₀, v₀} := by
            have ha := hsub_cap (mem_insert u {v})
            have hb := hsub_cap (mem_insert_of_mem u rfl)
            rcases ha with rfl | rfl <;> rcases hb with h1 | h2
            · exact (huv h1.symm).elim
            · rw [h2]
            · rw [h1]; ext z; simp [or_comm]
            · exact (huv h2.symm).elim
          have hcap_w : toSph (vertexPt P.Γ w) ∈ (toSph '' B_in.e j) ∩ V' := by
            rw [hi', heq_cap, ← hi₀]
            exact ⟨⟨_, hy_e, rfl⟩, ⟨_, Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw))), rfl⟩⟩
          exact hx_notV' hcap_w.2
        exact Set.disjoint_left.mp hro_disj_int ⟨y, hy_int, rfl⟩ (hsub ⟨⟨y, hy_e, rfl⟩, hx_notV'⟩)
    · rintro ⟨i, hi⟩
      rw [← hi]
      refine sdiff_subset.trans ((image_mono (B_out.he_sub i)).trans hro_sub_cl)
  have hcl_in_edge : ∀ {V' : Set (OnePoint EuclideanPlane)} {E' : Set (Set (OnePoint EuclideanPlane))}
      (hK : IsGraph V' E'), V' ⊆ V_sph → E' ⊆ E_sph →
      (∀ j : Fin B_in.k, toSph '' B_in.e j ∈ E') →
      ∀ c : hK.toDrawing.E,
        c.1 ⊆ closure r_in ↔ ∃ j : Fin B_in.k, (toSph '' B_in.e j) \ V' = c.1 := by
    intro V' E' hK hV' hE' hBin_E' ⟨c, hc⟩
    have hc' : c ∈ arcComponentsIn (gr V' E' \ V') := hc
    rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hK] at hc'
    obtain ⟨e_s, he_s, rfl⟩ := hc'
    obtain ⟨e_p, he_p, rfl⟩ := hE' he_s
    -- Helper: `e_s ∩ V' = e_s ∩ V_sph`
    have he_cap_eq : (toSph '' e_p) ∩ V' = (toSph '' e_p) ∩ V_sph := by
      obtain ⟨u, v, huv, -, hi'⟩ := hK.edge _ he_s
      obtain ⟨u₀, v₀, -, -, hi₀⟩ := hG_sph.edge _ (hE' he_s)
      have hsub_cap : ({u, v} : Set _) ⊆ {u₀, v₀} := by
        rw [← hi', ← hi₀]; exact inter_subset_inter_right _ hV'
      rw [hi', hi₀]
      have ha := hsub_cap (mem_insert u {v})
      have hb := hsub_cap (mem_insert_of_mem u rfl)
      rcases ha with rfl | rfl <;> rcases hb with h1 | h2
      · exact (huv h1.symm).elim
      · rw [h2]
      · rw [h1]; ext z; simp [or_comm]
      · exact (huv h2.symm).elim
    constructor
    · intro hsub
      rcases he_p with (⟨c_p, hc_p, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exfalso
        obtain ⟨_, ⟨y, hy_cl, rfl⟩, hy_notV'⟩ := GraphMinor.GM19.IsGraphD.inner_nonempty hK he_s
        have hy_in_cl := hsub ⟨⟨y, hy_cl, rfl⟩, hy_notV'⟩
        rw [hri_cl] at hy_in_cl
        obtain ⟨y', hy'Δ₀, hy_eq⟩ := hy_in_cl
        have hyΔ₀ : y ∈ Δ₀ := toSph_injective hy_eq ▸ hy'Δ₀
        have hyU : y ∈ P.Γ.drawing.U :=
          closure_minimal (hc_p.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hy_cl
        have hy_notInt : y ∉ interior Δ₀ := (hU_sub hyU).2
        have hy_bd : y ∈ subBd Δ₀ := by
          rw [subBd_eq_discBd_plane hΔ₀]
          by_contra hnbd
          exact hy_notInt (interior_eq_discInt_plane hΔ₀ ▸ ⟨hyΔ₀, hnbd⟩)
        obtain ⟨w, hw, rfl⟩ := hU_in_pts y ⟨hyU, hy_bd⟩
        have hcap_w : toSph (vertexPt P.Γ w) ∈ (toSph '' closure c_p) ∩ V' := by
          rw [he_cap_eq]
          exact ⟨⟨_, hy_cl, rfl⟩, ⟨_, Or.inl (Or.inl (hPt_mem_V w (N.bar₀_subset hw))), rfl⟩⟩
        exact hy_notV' hcap_w.2
      · exfalso
        obtain ⟨_, ⟨y, hy_e, rfl⟩, hy_notV'⟩ := GraphMinor.GM19.IsGraphD.inner_nonempty hK he_s
        have hy_in_cl := hsub ⟨⟨y, hy_e, rfl⟩, hy_notV'⟩
        rw [hri_cl] at hy_in_cl
        obtain ⟨y', hy'Δ₀, hy_eq⟩ := hy_in_cl
        have hyΔ₀ : y ∈ Δ₀ := toSph_injective hy_eq ▸ hy'Δ₀
        obtain ⟨w, hw, rfl⟩ := hΔ₀_out_pts y ⟨hyΔ₀, B_out.he_sub i hy_e⟩
        have hcap_w : toSph (vertexPt P.Γ w) ∈ (toSph '' B_out.e i) ∩ V' := by
          rw [he_cap_eq]
          exact ⟨⟨_, hy_e, rfl⟩, ⟨_, Or.inl (Or.inl (hPt_mem_V w (N.bar_subset hw))), rfl⟩⟩
        exact hy_notV' hcap_w.2
      · exact ⟨j, rfl⟩
    · rintro ⟨j, hj⟩
      rw [← hj, hri_cl]
      exact sdiff_subset.trans (image_mono ((B_in.he_sub j).trans hsubBd₀_sub))
  -- Common vortex / planar edge lists for `exists_cylindrical_rendition_of_rotation`
  let V₁_list : List ℕ := S₁.finite_V.toFinset.toList
  let E₁_list : List ℕ := S₁.finite_E.toFinset.toList
  let E₂_list : List ℕ := N.finite_E.toFinset.toList
  have hV₁_mem : ∀ v, v ∈ V₁_list ↔ v ∈ V(S₁.G) := fun v => by simp [V₁_list]
  have hE₁_mem : ∀ j, j ∈ E₁_list ↔ j ∈ E(S₁.G) := fun j => by simp [E₁_list]
  have hE₂_mem : ∀ j, j ∈ E₂_list ↔ j ∈ E(N.G) := fun j => by simp [E₂_list]
  have hE₂_nd : E₂_list.Nodup := Finset.nodup_toList _
  have hΩ₁_sub_V₁ : ∀ v ∈ Ω₁, v ∈ V₁_list := fun v hv =>
    (hV₁_mem v).mpr (S₁.bar_subset (hΩ₁_bar ▸ hv))
  have hV₁_lt : ∀ v ∈ V₁_list, v < S.graph.n := fun v hv =>
    hS₁_le.vertexSet_mono ((hV₁_mem v).mp hv)
  have hE₁_ends : ∀ j ∈ E₁_list, ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∈ V₁_list ∧ (S.graph.edge ⟨j, h⟩).2 ∈ V₁_list := by
    intro j hj
    have hjS₁ : j ∈ E(S₁.G) := (hE₁_mem j).mp hj
    have hjm : j < S.graph.m := isSubgraph_edge hS₁_le hjS₁
    have hl : S₁.G.IsLink j (S.graph.edge ⟨j, hjm⟩).1 (S.graph.edge ⟨j, hjm⟩).2 :=
      (_root_.Graph.IsSubgraph.isLink_iff hS₁_le hjS₁).mpr ⟨hjm, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨hjm, (hV₁_mem _).mpr hl.left_mem, (hV₁_mem _).mpr hl.right_mem⟩
  have hE_part : ∀ j < S.graph.m, (j ∈ E₁_list ∧ j ∉ E₂_list) ∨ (j ∉ E₁_list ∧ j ∈ E₂_list) := by
    intro j hjm
    have hjU : j ∈ E(S₁.G) ∪ E(N.G) := hE_union.symm ▸ hjm
    rcases hjU with h1 | h2
    · exact Or.inl ⟨(hE₁_mem j).mpr h1, fun h => Set.disjoint_left.mp hE_disj h1 ((hE₂_mem j).mp h)⟩
    · exact Or.inr ⟨fun h => Set.disjoint_left.mp hE_disj ((hE₁_mem j).mp h) h2, (hE₂_mem j).mpr h2⟩
  have hdepth_vortex : ∀ T : Transaction,
      T.IsTransactionIn S.graph {v | v ∈ V₁_list} {j | j ∈ E₁_list} Ω₁ →
      T.paths.length ≤ 3 * u + 7 := by
    intro T hT
    have hVeq : {v | v ∈ V₁_list} = V(S₁.G) := by ext v; exact hV₁_mem v
    have hEeq : {j | j ∈ E₁_list} = E(S₁.G) := by ext j; exact hE₁_mem j
    rw [hVeq, hEeq] at hT
    exact transactionIn_le_of_gm_bound hS hS₁_le hΩ₁_nd hΩ₁_bar hΩ₁_next hbound T hT
  -- Step 8: Dispatch on whether `v_out0` and `v_in0` are connected in `Γ₁.toGraph`!
  by_cases hconn_oi : Nonempty (GraphWalk Γ₁.toGraph v_out0 v_in0)
  · -- **Case 1 (1 component):** `Γ₁.toGraph` is connected!
    have hΓ₁_conn : IsGraphConnected Γ₁.toGraph := by
      refine ⟨⟨v_out0, hv_out0_V⟩, fun a ha b hb => ?_⟩
      obtain ⟨Woi⟩ := hconn_oi
      have hreach : ∀ x ∈ V_sph, Nonempty (GraphWalk Γ₁.toGraph v_out0 x) := by
        intro x hx
        rcases (hV_reach x hx).1 with hW | hW
        · exact hW
        · obtain ⟨W⟩ := hW
          exact ⟨Woi.append W⟩
      obtain ⟨Wa⟩ := hreach a ha
      obtain ⟨Wb⟩ := hreach b hb
      exact ⟨Wa.reverse.append Wb⟩
    have hΓ₁_ne : Γ₁.E.Nonempty := by
      refine ⟨(toSph '' B_out.e ⟨0, by have := B_out.hk; wr_omega⟩) \ V_sph, ?_⟩
      change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
      exact ⟨_, ⟨B_out.e ⟨0, by have := B_out.hk; wr_omega⟩, Or.inl (Or.inr ⟨_, rfl⟩), rfl⟩, rfl⟩
    have hΓ₁_deg : ∀ v ∈ Γ₁.V, ∃ e ∈ Γ₁.E, v ∈ closure e := by
      intro v hv
      obtain ⟨e, he, hve⟩ := (hV_reach v hv).2
      refine ⟨e \ V_sph, ?_, ?_⟩
      · change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
        exact ⟨e, he, rfl⟩
      · rwa [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he]
    obtain ⟨D⟩ := exists_sphereRotationData Γ₁ hinf_Γ₁ hΓ₁_ne hΓ₁_conn hΓ₁_deg
    have hro_R : r_out ∈ Γ₁.R := mem_R_of_open_preconnected_frontier hro_open hro_ne hro_pre
      hro_disj_U (hro_fr_sub.trans (iUnion_subset fun i => fun x hx =>
        Or.inr ⟨toSph '' B_out.e i, ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, hx⟩))
    have hri_R : r_in ∈ Γ₁.R := mem_R_of_open_preconnected_frontier hri_open hri_ne hri_pre
      hri_disj_U (hri_fr_sub.trans (iUnion_subset fun j => fun x hx =>
        Or.inr ⟨toSph '' B_in.e j, ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩, hx⟩))
    have hro_ne_ri : r_out ≠ r_in := by
      intro h
      have hinf_in : (OnePoint.infty : OnePoint EuclideanPlane) ∈ r_in := by
        rw [← h]; exact fun ⟨x, _, hx⟩ => toSph_ne_infty x hx
      obtain ⟨x, _, hx⟩ := hinf_in
      exact toSph_ne_infty x hx
    -- Vertex labelling `lab : Fin D.SR.n → Option ℕ`
    let lab : Fin D.SR.n → Option ℕ := fun u =>
      if h : ∃ v ∈ V(N.G), (D.vEquiv u).1 = toSph (vertexPt P.Γ v) then some h.choose else none
    have hlab_eq : ∀ (u : Fin D.SR.n) (v : ℕ), v ∈ V(N.G) →
        (D.vEquiv u).1 = toSph (vertexPt P.Γ v) → lab u = some v := by
      intro u v hv hu
      have hex : ∃ w ∈ V(N.G), (D.vEquiv u).1 = toSph (vertexPt P.Γ w) := ⟨v, hv, hu⟩
      simp only [lab, hex, ↓reduceDIte]
      congr 1
      exact vertexPt_injOn P.Γ hex.choose_spec.1 hv (toSph_injective (hex.choose_spec.2.symm.trans hu))
    have hlab_some : ∀ u v, lab u = some v → v ∈ V(N.G) ∧ (D.vEquiv u).1 = toSph (vertexPt P.Γ v) := by
      intro u v h
      dsimp only [lab] at h
      split_ifs at h with hex
      cases h; exact hex.choose_spec
    have hlab_inj : ∀ u₁ u₂ v, lab u₁ = some v → lab u₂ = some v → u₁ = u₂ := by
      intro u₁ u₂ v h1 h2
      exact D.vEquiv.injective (Subtype.ext ((hlab_some u₁ v h1).2.trans (hlab_some u₂ v h2).2.symm))
    -- Outer and inner face flags
    obtain ⟨f_out, hf_out⟩ := Quot.exists_rep (D.fEquiv.symm ⟨r_out, hro_R⟩)
    obtain ⟨f_in, hf_in⟩ := Quot.exists_rep (D.fEquiv.symm ⟨r_in, hri_R⟩)
    have hne_face : ¬ D.SR.toMap.SameFace f_out f_in := by
      intro hsf
      have heq : D.fEquiv.symm ⟨r_out, hro_R⟩ = D.fEquiv.symm ⟨r_in, hri_R⟩ :=
        hf_out.symm.trans (hsf.trans hf_in)
      exact hro_ne_ri (congrArg Subtype.val (D.fEquiv.symm.injective heq))
    -- Outer cycle `AppearsAround f_out S.sites`
    let v_out : Fin B_out.k → Γ₁.V := fun i => ⟨toSph (B_out.v i), ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩⟩
    let e_out : Fin B_out.k → Γ₁.E := fun i =>
      ⟨(toSph '' B_out.e i) \ V_sph, by
        change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
        exact ⟨_, ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, rfl⟩⟩
    have hout : (D.SR.toNodeMap lab).AppearsAround f_out S.sites := by
      refine D.appearsAround_of_cycle_region hro_R B_out.hk v_out
        (fun i j h => B_out.hv_inj (toSph_injective (congrArg Subtype.val h))) e_out ?_ ?_
        lab hlab_inj S.sites B_out.idx B_out.hmono ?_ hf_out
      · intro i
        have he_s : toSph '' B_out.e i ∈ E_sph := ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
        change closure ((toSph '' B_out.e i) \ V_sph) ∩ V_sph = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_s, ← image_inter toSph_injective]
        have h1 : B_out.e i ∩ V_pl =
            {B_out.v i, B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩} := by
          ext x; constructor
          · rintro ⟨hxe, (hxV | hxBout) | ⟨j, rfl⟩⟩
            · obtain ⟨w, hw, rfl⟩ := hU_out_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_out.he_sub i hxe⟩
              exact B_out.he_inter_V i ▸ ⟨hxe, hΩ_in_Bout w hw⟩
            · exact B_out.he_inter_V i ▸ ⟨hxe, hxBout⟩
            · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.hv_mem j), B_out.he_sub i hxe⟩
              exact B_out.he_inter_V i ▸ ⟨hxe, hEq ▸ hΩ_in_Bout w hw⟩
          · intro hx; have h' := (B_out.he_inter_V i).symm ▸ hx
            exact ⟨h'.1, Or.inl (Or.inr h'.2)⟩
        rw [h1, image_pair]
      · intro e'
        have h1 := hcl_out_edge hG_sph Subset.rfl Subset.rfl
          (fun i => ⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩) e'
        rw [h1]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩⟩
      · intro j
        apply hlab_eq _ _ (N.bar_subset (hNΩ_bar ▸ List.getElem_mem j.2))
        rw [Equiv.apply_symm_apply]
        change toSph (B_out.v (B_out.idx j)) = toSph (vertexPt P.Γ S.sites[j])
        rw [B_out.hpt j]
    -- Inner cycle `AppearsAround f_in Ω₁`
    let v_in : Fin B_in.k → Γ₁.V := fun j => ⟨toSph (B_in.v j), ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩⟩
    let e_in : Fin B_in.k → Γ₁.E := fun j =>
      ⟨(toSph '' B_in.e j) \ V_sph, by
        change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
        exact ⟨_, ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩, rfl⟩⟩
    have hin : (D.SR.toNodeMap lab).AppearsAround f_in Ω₁ := by
      refine D.appearsAround_of_cycle_region hri_R B_in.hk v_in
        (fun i j h => B_in.hv_inj (toSph_injective (congrArg Subtype.val h))) e_in ?_ ?_
        lab hlab_inj Ω₁ B_in.idx B_in.hmono ?_ hf_in
      · intro j
        have he_s : toSph '' B_in.e j ∈ E_sph := ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩
        change closure ((toSph '' B_in.e j) \ V_sph) ∩ V_sph = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph he_s, ← image_inter toSph_injective]
        have h1 : B_in.e j ∩ V_pl =
            {B_in.v j, B_in.v ⟨(j.1 + 1) % B_in.k, Nat.mod_lt _ (by have := B_in.hk; wr_omega)⟩} := by
          ext x; constructor
          · rintro ⟨hxe, (hxV | ⟨i, rfl⟩) | hxBin⟩
            · obtain ⟨w, hw, rfl⟩ := hU_in_pts x ⟨P.Γ.drawing.V_subset_U hxV, B_in.he_sub j hxe⟩
              exact B_in.he_inter_V j ▸ ⟨hxe, hΩ₀_in_Bin w hw⟩
            · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.he_sub j hxe), B_out.hv_mem i⟩
              have hwU : B_out.v i ∈ P.Γ.drawing.U := hEq ▸ vertexPt_mem_U P.Γ (N.bar_subset hw)
              obtain ⟨w', hw', hEq'⟩ := hU_in_pts _ ⟨hwU, B_in.he_sub j hxe⟩
              exact B_in.he_inter_V j ▸ ⟨hxe, hEq' ▸ hΩ₀_in_Bin w' hw'⟩
            · exact B_in.he_inter_V j ▸ ⟨hxe, hxBin⟩
          · intro hx; have h' := (B_in.he_inter_V j).symm ▸ hx
            exact ⟨h'.1, Or.inr h'.2⟩
        rw [h1, image_pair]
      · intro e'
        have h1 := hcl_in_edge hG_sph Subset.rfl Subset.rfl
          (fun j => ⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩) e'
        rw [h1]
        exact ⟨fun ⟨j, hj⟩ => ⟨j, Subtype.ext hj⟩, fun ⟨j, hj⟩ => ⟨j, congrArg Subtype.val hj⟩⟩
      · intro j
        apply hlab_eq _ _ (N.bar₀_subset (hNΩ₀_bar ▸ List.getElem_mem j.2))
        rw [Equiv.apply_symm_apply]
        change toSph (B_in.v (B_in.idx j)) = toSph (vertexPt P.Γ Ω₁[j])
        rw [B_in.hpt j]
    -- Edge injection `edgeMap` for `E₂_list`
    let edgeMap : ∀ j ∈ E₂_list, Fin D.SR.m := fun j hj =>
      let hjN : j ∈ E(N.G) := (hE₂_mem j).mp hj
      let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
      let he_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
      D.eEquiv.symm ⟨(toSph '' closure e_c) \ V_sph, by
        change _ ∈ arcComponentsIn (gr V_sph E_sph \ V_sph)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_sph]
        exact ⟨_, ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩, rfl⟩⟩
    exact exists_cylindrical_rendition_of_rotation hS hsimp D.SR D.isValid D.isConnected D.allPos
      D.eulerChar lab hlab_inj V₁_list E₁_list Ω₁ E₂_list hΩ₁_nd hΩ₁_sub_V₁ hV₁_lt
      (fun u v hu => hN_le.vertexSet_mono (hlab_some u v hu).1)
      (fun v hv => by
        have hvU : v ∈ V(S₁.G) ∪ V(N.G) := hV_union.symm ▸ hv
        rcases hvU with hv1 | hv2
        · exact Or.inr ((hV₁_mem v).mpr hv1)
        · left
          let u := D.vEquiv.symm ⟨toSph (vertexPt P.Γ v), ⟨_, Or.inl (Or.inl (hPt_mem_V v hv2)), rfl⟩⟩
          exact ⟨u, hlab_eq u v hv2 (by simp [u])⟩)
      (fun v hv1 ⟨u, hu⟩ => by
        have hvN : v ∈ V(N.G) := (hlab_some u v hu).1
        have hvS₁ : v ∈ V(S₁.G) := (hV₁_mem v).mp hv1
        have hvbar : v ∈ S₁.Ω.bar := hS₁Ω_bar ▸ ⟨hvS₁, hvN⟩
        change v ∈ {w | w ∈ Ω₁}
        rw [hΩ₁_bar]; exact hvbar)
      hE₁_ends hE₂_nd hE_part edgeMap
      (fun j₁ h1 j₂ h2 heq => by
        have h1' := congrArg (fun x => (D.eEquiv x).1) heq
        simp only [edgeMap, Equiv.apply_symm_apply] at h1'
        have hj₁N : j₁ ∈ E(N.G) := (hE₂_mem j₁).mp h1
        have hj₂N : j₂ ∈ E(N.G) := (hE₂_mem j₂).mp h2
        let e₁ := (P.Γ.iso.edgeEquiv ⟨j₁, hj₁N⟩).1
        let e₂ := (P.Γ.iso.edgeEquiv ⟨j₂, hj₂N⟩).1
        have he₁ : e₁ ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j₁, hj₁N⟩).2
        have he₂ : e₂ ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j₂, hj₂N⟩).2
        have hcl_eq : toSph '' closure e₁ = toSph '' closure e₂ := by
          have hcl1 := GraphMinor.GM19.IsGraphD.closure_diff hG_sph ⟨closure e₁, Or.inl (Or.inl ⟨e₁, he₁, rfl⟩), rfl⟩
          have hcl2 := GraphMinor.GM19.IsGraphD.closure_diff hG_sph ⟨closure e₂, Or.inl (Or.inl ⟨e₂, he₂, rfl⟩), rfl⟩
          dsimp only at hcl1 hcl2
          rw [← hcl1, ← hcl2]
          exact congrArg closure h1'
        have hcl_pl : closure e₁ = closure e₂ := toSph_injective.image_injective hcl_eq
        obtain ⟨-, -, -, -, -, hdiff1⟩ := hEP_edge e₁ he₁
        obtain ⟨-, -, -, -, -, hdiff2⟩ := hEP_edge e₂ he₂
        have he_eq : e₁ = e₂ := by rw [← hdiff1, ← hdiff2, hcl_pl]
        exact congrArg Subtype.val (P.Γ.iso.edgeEquiv.injective (Subtype.ext he_eq)))
      (fun j hj => by
        have hjN : j ∈ E(N.G) := (hE₂_mem j).mp hj
        have hjm : j < S.graph.m := isSubgraph_edge hN_le hjN
        let e_pair := S.graph.edge ⟨j, hjm⟩
        have hlinkN : N.G.IsLink j e_pair.1 e_pair.2 :=
          (_root_.Graph.IsSubgraph.isLink_iff hN_le hjN).mpr ⟨hjm, Or.inl ⟨rfl, rfl⟩⟩
        have hne_pair : e_pair.1 ≠ e_pair.2 := hsimp.2.1 e_pair (List.getElem_mem hjm)
        have hends := D.edge_ends (edgeMap j hj)
        simp only [edgeMap, Equiv.apply_symm_apply] at hends
        let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
        have he_c : e_c ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
        have hlinkD := (P.Γ.iso.isLink_iff ⟨j, hjN⟩ ⟨e_pair.1, hlinkN.left_mem⟩
          ⟨e_pair.2, hlinkN.right_mem⟩).mp hlinkN
        have hcapD : closure e_c ∩ P.Γ.drawing.V = {vertexPt P.Γ e_pair.1, vertexPt P.Γ e_pair.2} := by
          simpa [e_c, vertexEquiv_eq_vertexPt] using hlinkD.2.2.2
        have hcap_pl : closure e_c ∩ V_pl = {vertexPt P.Γ e_pair.1, vertexPt P.Γ e_pair.2} := by
          ext x; constructor
          · rintro ⟨hxcl, (hxV | ⟨i, rfl⟩) | ⟨k, rfl⟩⟩
            · exact hcapD ▸ ⟨hxcl, hxV⟩
            · have hxU : B_out.v i ∈ P.Γ.drawing.U :=
                closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
              obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hxU, B_out.hv_mem i⟩
              exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
            · have hxU : B_in.v k ∈ P.Γ.drawing.U :=
                closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
              obtain ⟨w, hw, hEq⟩ := hU_in_pts _ ⟨hxU, B_in.hv_mem k⟩
              exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar₀_subset hw)⟩
          · intro hx; have h' := hcapD.symm ▸ hx
            exact ⟨h'.1, Or.inl (Or.inl h'.2)⟩
        have hcap_sph : closure ((toSph '' closure e_c) \ V_sph) ∩ Γ₁.V =
            {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} := by
          change closure ((toSph '' closure e_c) \ V_sph) ∩ V_sph = _
          rw [GraphMinor.GM19.IsGraphD.closure_diff hG_sph ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩,
            ← image_inter toSph_injective, hcap_pl, image_pair]
        have hset : ({(D.vEquiv (D.SR.vert (edgeMap j hj, false))).1,
            (D.vEquiv (D.SR.vert (edgeMap j hj, true))).1} : Set _) =
            {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} :=
          hends.symm.trans hcap_sph
        have h0m : (D.vEquiv (D.SR.vert (edgeMap j hj, false))).1 ∈
            ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
          hset ▸ mem_insert _ _
        have h1m : (D.vEquiv (D.SR.vert (edgeMap j hj, true))).1 ∈
            ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
          hset ▸ mem_insert_of_mem _ rfl
        have hp1m : toSph (vertexPt P.Γ e_pair.1) ∈
            ({(D.vEquiv (D.SR.vert (edgeMap j hj, false))).1,
              (D.vEquiv (D.SR.vert (edgeMap j hj, true))).1} : Set _) :=
          hset.symm ▸ mem_insert _ _
        have hp2m : toSph (vertexPt P.Γ e_pair.2) ∈
            ({(D.vEquiv (D.SR.vert (edgeMap j hj, false))).1,
              (D.vEquiv (D.SR.vert (edgeMap j hj, true))).1} : Set _) :=
          hset.symm ▸ mem_insert_of_mem _ rfl
        have hpt_ne : toSph (vertexPt P.Γ e_pair.1) ≠ toSph (vertexPt P.Γ e_pair.2) := fun h =>
          hne_pair (vertexPt_injOn P.Γ hlinkN.left_mem hlinkN.right_mem (toSph_injective h))
        refine ⟨hjm, ?_⟩
        rcases h0m with h0a | h0b <;> rcases h1m with h1a | h1b
        · exfalso; rcases hp2m with h | h
          · exact hpt_ne (h.trans h0a).symm
          · exact hpt_ne (h.trans h1a).symm
        · exact Or.inl ⟨hlab_eq _ _ hlinkN.left_mem h0a, hlab_eq _ _ hlinkN.right_mem h1b⟩
        · exact Or.inr ⟨hlab_eq _ _ hlinkN.right_mem h0b, hlab_eq _ _ hlinkN.left_mem h1a⟩
        · exfalso; rcases hp1m with h | h
          · exact hpt_ne (h.trans h0b)
          · exact hpt_ne (h.trans h1b))
      f_out f_in hne_face hout hin hdepth_vortex
  · -- **Case 2 (2 components):** `K_out` and `K_in` are disjoint! Glue via `SignedRotation.bridge`!
    obtain ⟨hG_out, hiff_out, -, hU_out_sub, hconn_out, hdeg_out⟩ :=
      isGraph_component hG_sph v_out0 hv_out0_V
    obtain ⟨hG_in, hiff_in, -, hU_in_sub, hconn_in, hdeg_in⟩ :=
      isGraph_component hG_sph v_in0 hv_in0_V
    let V_out : Set (OnePoint EuclideanPlane) :=
      {v ∈ V_sph | Nonempty (GraphWalk Γ₁.toGraph v_out0 v)}
    let E_out : Set (Set (OnePoint EuclideanPlane)) := {e ∈ E_sph | ∃ u ∈ V_out, u ∈ e}
    let V_in : Set (OnePoint EuclideanPlane) :=
      {v ∈ V_sph | Nonempty (GraphWalk Γ₁.toGraph v_in0 v)}
    let E_in : Set (Set (OnePoint EuclideanPlane)) := {e ∈ E_sph | ∃ u ∈ V_in, u ∈ e}
    let Γ_out := hG_out.toDrawing
    let Γ_in := hG_in.toDrawing
    have hV_disj : Disjoint V_out V_in := by
      rw [Set.disjoint_left]
      rintro x ⟨_, ⟨W1⟩⟩ ⟨_, ⟨W2⟩⟩
      exact hconn_oi ⟨W1.append W2.reverse⟩
    have hV_cov : ∀ x ∈ V_sph, x ∈ V_out ∨ x ∈ V_in := fun x hx => by
      rcases (hV_reach x hx).1 with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    have hE_cov : ∀ e ∈ E_sph, e ∈ E_out ∨ e ∈ E_in := by
      intro e he
      obtain ⟨u, v, -, hl, hi⟩ := hG_sph.edge e he
      have huV : u ∈ V_sph := (hi ▸ mem_insert u {v} : u ∈ e ∩ V_sph).2
      rcases hV_cov u huV with h1 | h2
      · exact Or.inl ⟨he, u, h1, hl.left_mem⟩
      · exact Or.inr ⟨he, u, h2, hl.left_mem⟩
    have hBout_V_out : ∀ i : Fin B_out.k, toSph (B_out.v i) ∈ V_out := fun i =>
      ⟨⟨_, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, hBout_walk i⟩
    have hBin_V_in : ∀ j : Fin B_in.k, toSph (B_in.v j) ∈ V_in := fun j =>
      ⟨⟨_, Or.inr ⟨j, rfl⟩, rfl⟩, hBin_walk j⟩
    have hBout_E_out : ∀ i : Fin B_out.k, toSph '' B_out.e i ∈ E_out := fun i =>
      ⟨⟨B_out.e i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩, toSph (B_out.v i), hBout_V_out i,
        ⟨B_out.v i, (B_out.he_line i).left_mem, rfl⟩⟩
    have hBin_E_in : ∀ j : Fin B_in.k, toSph '' B_in.e j ∈ E_in := fun j =>
      ⟨⟨B_in.e j, Or.inr ⟨j, rfl⟩, rfl⟩, toSph (B_in.v j), hBin_V_in j,
        ⟨B_in.v j, (B_in.he_line j).left_mem, rfl⟩⟩
    -- Extract `SphereRotationData` on `Γ_out` and `Γ_in`
    have hne_out : Γ_out.E.Nonempty := by
      refine ⟨(toSph '' B_out.e ⟨0, by have := B_out.hk; wr_omega⟩) \ V_out, ?_⟩
      change _ ∈ arcComponentsIn (gr V_out E_out \ V_out)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_out]
      exact ⟨_, hBout_E_out ⟨0, by have := B_out.hk; wr_omega⟩, rfl⟩
    have hne_in : Γ_in.E.Nonempty := by
      refine ⟨(toSph '' B_in.e ⟨0, by have := B_in.hk; wr_omega⟩) \ V_in, ?_⟩
      change _ ∈ arcComponentsIn (gr V_in E_in \ V_in)
      rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_in]
      exact ⟨_, hBin_E_in ⟨0, by have := B_in.hk; wr_omega⟩, rfl⟩
    obtain ⟨D₁⟩ := exists_sphereRotationData Γ_out (fun h => hinf_Γ₁ (hU_out_sub h))
      hne_out hconn_out (fun v hv => hdeg_out v hv (hV_reach v hv.1).2)
    obtain ⟨D₂⟩ := exists_sphereRotationData Γ_in (fun h => hinf_Γ₁ (hU_in_sub h))
      hne_in hconn_in (fun v hv => hdeg_in v hv (hV_reach v hv.1).2)
    -- `r_out ∈ Γ_out.R` and `r_in ∈ Γ_in.R`, plus a second region in each!
    have hro_R1 : r_out ∈ Γ_out.R := mem_R_of_open_preconnected_frontier hro_open hro_ne hro_pre
      (hro_disj_U.mono_right hU_out_sub)
      (hro_fr_sub.trans (iUnion_subset fun i => fun x hx => Or.inr ⟨toSph '' B_out.e i, hBout_E_out i, hx⟩))
    have hri_R2 : r_in ∈ Γ_in.R := mem_R_of_open_preconnected_frontier hri_open hri_ne hri_pre
      (hri_disj_U.mono_right hU_in_sub)
      (hri_fr_sub.trans (iUnion_subset fun j => fun x hx => Or.inr ⟨toSph '' B_in.e j, hBin_E_in j, hx⟩))
    -- Pick a region `r₁' ∈ Γ_out.R` distinct from `r_out` (the component of a point of `r_in`)
    obtain ⟨p_in, hp_in⟩ := hri_ne
    have hp_in_off1 : p_in ∈ univ \ Γ_out.U :=
      ⟨mem_univ _, fun h => Set.disjoint_left.mp hri_disj_U hp_in (hU_out_sub h)⟩
    let r₁' := connectedComponentIn (univ \ Γ_out.U) p_in
    have hr₁'_R : r₁' ∈ Γ_out.R := ⟨p_in, hp_in_off1, rfl⟩
    have hr₁'_ne : r_out ≠ r₁' := by
      intro h
      have hp_out : p_in ∈ r_out := h ▸ mem_connectedComponentIn hp_in_off1
      obtain ⟨x, hx, rfl⟩ := hp_in
      exact hp_out ⟨x, hΔ₀_sub (interior_subset hx), rfl⟩
    -- Pick a region `r₂' ∈ Γ_in.R` distinct from `r_in` (the component of `∞`)
    have hinf_off2 : (OnePoint.infty : OnePoint EuclideanPlane) ∈ univ \ Γ_in.U :=
      ⟨mem_univ _, fun h => hinf_Γ₁ (hU_in_sub h)⟩
    let r₂' := connectedComponentIn (univ \ Γ_in.U) OnePoint.infty
    have hr₂'_R : r₂' ∈ Γ_in.R := ⟨OnePoint.infty, hinf_off2, rfl⟩
    have hr₂'_ne : r_in ≠ r₂' := by
      intro h
      have hinf_in : (OnePoint.infty : OnePoint EuclideanPlane) ∈ r_in :=
        h ▸ mem_connectedComponentIn hinf_off2
      obtain ⟨x, _, hx⟩ := hinf_in
      exact toSph_ne_infty x hx
    -- Extract bridge darts `d₁` outside `f_out` and `d₂` outside `f_in`
    obtain ⟨d₁, hd₁_ne⟩ := exists_dart_outside_face D₁ hro_R1 hr₁'_R hr₁'_ne
    obtain ⟨d₂, hd₂_ne⟩ := exists_dart_outside_face D₂ hri_R2 hr₂'_R hr₂'_ne
    let f_out1 := (Quot.exists_rep (D₁.fEquiv.symm ⟨r_out, hro_R1⟩)).choose
    have hf_out1 : Quot.mk D₁.SR.toMap.fStep f_out1 = D₁.fEquiv.symm ⟨r_out, hro_R1⟩ :=
      (Quot.exists_rep (D₁.fEquiv.symm ⟨r_out, hro_R1⟩)).choose_spec
    let f_in2 := (Quot.exists_rep (D₂.fEquiv.symm ⟨r_in, hri_R2⟩)).choose
    have hf_in2 : Quot.mk D₂.SR.toMap.fStep f_in2 = D₂.fEquiv.symm ⟨r_in, hri_R2⟩ :=
      (Quot.exists_rep (D₂.fEquiv.symm ⟨r_in, hri_R2⟩)).choose_spec
    have hf_out1_ne_d1 : ¬ D₁.SR.toMap.SameFace f_out1 (D₁.SR.toMapEquiv.symm (d₁, false)) :=
      fun h => hd₁_ne h.symm
    have hf_in2_ne_d2 : ¬ D₂.SR.toMap.SameFace f_in2 (D₂.SR.toMapEquiv.symm (d₂, false)) :=
      fun h => hd₂_ne h.symm
    -- Vertex labellings on `D₁` and `D₂`
    let lab₁ : Fin D₁.SR.n → Option ℕ := fun u =>
      if h : ∃ v ∈ V(N.G), (D₁.vEquiv u).1 = toSph (vertexPt P.Γ v) then some h.choose else none
    let lab₂ : Fin D₂.SR.n → Option ℕ := fun u =>
      if h : ∃ v ∈ V(N.G), (D₂.vEquiv u).1 = toSph (vertexPt P.Γ v) then some h.choose else none
    have hlab₁_eq : ∀ u v, v ∈ V(N.G) → (D₁.vEquiv u).1 = toSph (vertexPt P.Γ v) → lab₁ u = some v := by
      intro u v hv hu
      have hex : ∃ w ∈ V(N.G), (D₁.vEquiv u).1 = toSph (vertexPt P.Γ w) := ⟨v, hv, hu⟩
      simp only [lab₁, hex, ↓reduceDIte]; congr 1
      exact vertexPt_injOn P.Γ hex.choose_spec.1 hv (toSph_injective (hex.choose_spec.2.symm.trans hu))
    have hlab₂_eq : ∀ u v, v ∈ V(N.G) → (D₂.vEquiv u).1 = toSph (vertexPt P.Γ v) → lab₂ u = some v := by
      intro u v hv hu
      have hex : ∃ w ∈ V(N.G), (D₂.vEquiv u).1 = toSph (vertexPt P.Γ w) := ⟨v, hv, hu⟩
      simp only [lab₂, hex, ↓reduceDIte]; congr 1
      exact vertexPt_injOn P.Γ hex.choose_spec.1 hv (toSph_injective (hex.choose_spec.2.symm.trans hu))
    have hlab₁_some : ∀ u v, lab₁ u = some v → v ∈ V(N.G) ∧ (D₁.vEquiv u).1 = toSph (vertexPt P.Γ v) := by
      intro u v h; dsimp only [lab₁] at h; split_ifs at h with hex
      cases h; exact hex.choose_spec
    have hlab₂_some : ∀ u v, lab₂ u = some v → v ∈ V(N.G) ∧ (D₂.vEquiv u).1 = toSph (vertexPt P.Γ v) := by
      intro u v h; dsimp only [lab₂] at h; split_ifs at h with hex
      cases h; exact hex.choose_spec
    have hlab₁_inj : ∀ u₁ u₂ v, lab₁ u₁ = some v → lab₁ u₂ = some v → u₁ = u₂ := fun u₁ u₂ v h1 h2 =>
      D₁.vEquiv.injective (Subtype.ext ((hlab₁_some u₁ v h1).2.trans (hlab₁_some u₂ v h2).2.symm))
    have hlab₂_inj : ∀ u₁ u₂ v, lab₂ u₁ = some v → lab₂ u₂ = some v → u₁ = u₂ := fun u₁ u₂ v h1 h2 =>
      D₂.vEquiv.injective (Subtype.ext ((hlab₂_some u₁ v h1).2.trans (hlab₂_some u₂ v h2).2.symm))
    -- `AppearsAround` in `D₁` and `D₂`
    let v_out1 : Fin B_out.k → Γ_out.V := fun i => ⟨toSph (B_out.v i), hBout_V_out i⟩
    let e_out1 : Fin B_out.k → Γ_out.E := fun i =>
      ⟨(toSph '' B_out.e i) \ V_out, by
        change _ ∈ arcComponentsIn (gr V_out E_out \ V_out)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_out]
        exact ⟨_, hBout_E_out i, rfl⟩⟩
    have hout1 : (D₁.SR.toNodeMap lab₁).AppearsAround f_out1 S.sites := by
      refine D₁.appearsAround_of_cycle_region hro_R1 B_out.hk v_out1
        (fun i j h => B_out.hv_inj (toSph_injective (congrArg Subtype.val h))) e_out1 ?_ ?_
        lab₁ hlab₁_inj S.sites B_out.idx B_out.hmono ?_ hf_out1
      · intro i
        change closure ((toSph '' B_out.e i) \ V_out) ∩ V_out = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_out (hBout_E_out i)]
        ext x; constructor
        · rintro ⟨hx, hxV⟩
          have hx1 : x ∈ (toSph '' B_out.e i) ∩ V_sph := ⟨hx, hxV.1⟩
          rw [← image_inter toSph_injective] at hx1
          obtain ⟨y, ⟨hye, hyVpl⟩, rfl⟩ := hx1
          have hy_ends : y ∈ ({B_out.v i, B_out.v ⟨(i.1 + 1) % B_out.k, Nat.mod_lt _ (by have := B_out.hk; wr_omega)⟩} : Set _) := by
            rcases hyVpl with (hyV | hyBout) | ⟨j, rfl⟩
            · obtain ⟨w, hw, rfl⟩ := hU_out_pts y ⟨P.Γ.drawing.V_subset_U hyV, B_out.he_sub i hye⟩
              exact B_out.he_inter_V i ▸ ⟨hye, hΩ_in_Bout w hw⟩
            · exact B_out.he_inter_V i ▸ ⟨hye, hyBout⟩
            · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.hv_mem j), B_out.he_sub i hye⟩
              exact B_out.he_inter_V i ▸ ⟨hye, hEq ▸ hΩ_in_Bout w hw⟩
          rcases hy_ends with rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨B_out.v i, (B_out.he_line i).left_mem, rfl⟩, hBout_V_out i⟩
          · exact ⟨⟨_, (B_out.he_line i).right_mem, rfl⟩, hBout_V_out _⟩
      · intro e'
        have h1 := hcl_out_edge hG_out (sep_subset _ _) (sep_subset _ _) hBout_E_out e'
        rw [h1]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩⟩
      · intro j
        apply hlab₁_eq _ _ (N.bar_subset (hNΩ_bar ▸ List.getElem_mem j.2))
        rw [Equiv.apply_symm_apply]
        change toSph (B_out.v (B_out.idx j)) = toSph (vertexPt P.Γ S.sites[j])
        rw [B_out.hpt j]
    let v_in2 : Fin B_in.k → Γ_in.V := fun j => ⟨toSph (B_in.v j), hBin_V_in j⟩
    let e_in2 : Fin B_in.k → Γ_in.E := fun j =>
      ⟨(toSph '' B_in.e j) \ V_in, by
        change _ ∈ arcComponentsIn (gr V_in E_in \ V_in)
        rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_in]
        exact ⟨_, hBin_E_in j, rfl⟩⟩
    have hin2 : (D₂.SR.toNodeMap lab₂).AppearsAround f_in2 Ω₁ := by
      refine D₂.appearsAround_of_cycle_region hri_R2 B_in.hk v_in2
        (fun i j h => B_in.hv_inj (toSph_injective (congrArg Subtype.val h))) e_in2 ?_ ?_
        lab₂ hlab₂_inj Ω₁ B_in.idx B_in.hmono ?_ hf_in2
      · intro j
        change closure ((toSph '' B_in.e j) \ V_in) ∩ V_in = _
        rw [GraphMinor.GM19.IsGraphD.closure_diff hG_in (hBin_E_in j)]
        ext x; constructor
        · rintro ⟨hx, hxV⟩
          have hx1 : x ∈ (toSph '' B_in.e j) ∩ V_sph := ⟨hx, hxV.1⟩
          rw [← image_inter toSph_injective] at hx1
          obtain ⟨y, ⟨hye, hyVpl⟩, rfl⟩ := hx1
          have hy_ends : y ∈ ({B_in.v j, B_in.v ⟨(j.1 + 1) % B_in.k, Nat.mod_lt _ (by have := B_in.hk; wr_omega)⟩} : Set _) := by
            rcases hyVpl with (hyV | ⟨i, rfl⟩) | hyBin
            · obtain ⟨w, hw, rfl⟩ := hU_in_pts y ⟨P.Γ.drawing.V_subset_U hyV, B_in.he_sub j hye⟩
              exact B_in.he_inter_V j ▸ ⟨hye, hΩ₀_in_Bin w hw⟩
            · obtain ⟨w, hw, hEq⟩ := hΔ₀_out_pts _ ⟨hsubBd₀_sub (B_in.he_sub j hye), B_out.hv_mem i⟩
              have hwU : B_out.v i ∈ P.Γ.drawing.U := hEq ▸ vertexPt_mem_U P.Γ (N.bar_subset hw)
              obtain ⟨w', hw', hEq'⟩ := hU_in_pts _ ⟨hwU, B_in.he_sub j hye⟩
              exact B_in.he_inter_V j ▸ ⟨hye, hEq' ▸ hΩ₀_in_Bin w' hw'⟩
            · exact B_in.he_inter_V j ▸ ⟨hye, hyBin⟩
          rcases hy_ends with rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨B_in.v j, (B_in.he_line j).left_mem, rfl⟩, hBin_V_in j⟩
          · exact ⟨⟨_, (B_in.he_line j).right_mem, rfl⟩, hBin_V_in _⟩
      · intro e'
        have h1 := hcl_in_edge hG_in (sep_subset _ _) (sep_subset _ _) hBin_E_in e'
        rw [h1]
        exact ⟨fun ⟨j, hj⟩ => ⟨j, Subtype.ext hj⟩, fun ⟨j, hj⟩ => ⟨j, congrArg Subtype.val hj⟩⟩
      · intro j
        apply hlab₂_eq _ _ (N.bar₀_subset (hNΩ₀_bar ▸ List.getElem_mem j.2))
        rw [Equiv.apply_symm_apply]
        change toSph (B_in.v (B_in.idx j)) = toSph (vertexPt P.Γ Ω₁[j])
        rw [B_in.hpt j]
    -- Glue `D₁.SR` and `D₂.SR` via `SignedRotation.bridge`!
    let B := D₁.SR.bridge D₂.SR d₁ d₂
    let labB := SignedRotation.bridgeVertLabel d₁ d₂ lab₁ lab₂
    have hB_valid : B.IsValid := SignedRotation.bridge_isValid D₁.isValid D₂.isValid d₁ d₂
    have hB_conn : B.IsConnected := SignedRotation.bridge_isConnected D₁.isConnected D₂.isConnected d₁ d₂
    have hB_pos : ∀ e, B.sign e = true := SignedRotation.bridge_sign D₁.SR D₂.SR d₁ d₂
    have hB_euler : B.toMap.eulerChar = 2 := by
      rw [SignedRotation.bridge_eulerChar D₁.isValid D₂.isValid D₁.allPos D₂.allPos d₁ d₂,
        D₁.eulerChar, D₂.eulerChar]
      norm_num
    have hlabB_inj : ∀ u₁ u₂ v, labB u₁ = some v → labB u₂ = some v → u₁ = u₂ := by
      intro u₁ u₂ v h1 h2
      dsimp only [labB, SignedRotation.bridgeVertLabel] at h1 h2
      rcases hu1 : SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n u₁ with a₁ | b₁ <;>
        rcases hu2 : SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n u₂ with a₂ | b₂ <;>
        simp only [hu1, hu2] at h1 h2
      · exact (SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n).injective
          ((hu1.trans (congrArg Sum.inl (hlab₁_inj a₁ a₂ v h1 h2))).trans hu2.symm)
      · exfalso
        have h1' := (hlab₁_some a₁ v h1).2
        have h2' := (hlab₂_some b₂ v h2).2
        exact Set.disjoint_left.mp hV_disj (D₁.vEquiv a₁).2 (h1'.trans h2'.symm ▸ (D₂.vEquiv b₂).2)
      · exfalso
        have h1' := (hlab₂_some b₁ v h1).2
        have h2' := (hlab₁_some a₂ v h2).2
        exact Set.disjoint_left.mp hV_disj (D₁.vEquiv a₂).2 (h2'.trans h1'.symm ▸ (D₂.vEquiv b₁).2)
      · exact (SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n).injective
          ((hu1.trans (congrArg Sum.inr (hlab₂_inj b₁ b₂ v h1 h2))).trans hu2.symm)
    have hlabB_some : ∀ u v, labB u = some v → v ∈ V(N.G) := by
      intro u v h
      dsimp only [labB, SignedRotation.bridgeVertLabel] at h
      rcases hu : SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n u with a | b <;> simp only [hu] at h
      · exact (hlab₁_some a v h).1
      · exact (hlab₂_some b v h).1
    have houtB : (B.toNodeMap labB).AppearsAround (D₁.SR.bridgeFlagL D₂.SR d₁ d₂ f_out1) S.sites :=
      SignedRotation.bridge_appearsAround_left D₁.allPos hf_out1_ne_d1 hout1
    have hinB : (B.toNodeMap labB).AppearsAround (D₁.SR.bridgeFlagR D₂.SR d₁ d₂ f_in2) Ω₁ :=
      SignedRotation.bridge_appearsAround_right D₂.allPos hf_in2_ne_d2 hin2
    have hne_faceB : ¬ B.toMap.SameFace
        (D₁.SR.bridgeFlagL D₂.SR d₁ d₂ f_out1) (D₁.SR.bridgeFlagR D₂.SR d₁ d₂ f_in2) :=
      SignedRotation.bridge_not_sameFace_left_right D₁.allPos D₂.allPos hf_out1_ne_d1 hf_in2_ne_d2
    -- Edge injection `edgeMapB` for `E₂_list` (dispatched by `E_out` vs `E_in`)
    let edgeMapB : ∀ j ∈ E₂_list, Fin B.m := fun j hj =>
      let hjN : j ∈ E(N.G) := (hE₂_mem j).mp hj
      let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
      let he_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
      let e_s : Set (OnePoint EuclideanPlane) := toSph '' closure e_c
      if h1 : e_s ∈ E_out then
        D₁.SR.bridgeEdgeL D₂.SR d₁ d₂ (D₁.eEquiv.symm ⟨e_s \ V_out, by
          change _ ∈ arcComponentsIn (gr V_out E_out \ V_out)
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_out]
          exact ⟨e_s, h1, rfl⟩⟩)
      else
        D₁.SR.bridgeEdgeR D₂.SR d₁ d₂ (D₂.eEquiv.symm ⟨e_s \ V_in, by
          change _ ∈ arcComponentsIn (gr V_in E_in \ V_in)
          rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_in]
          have he_sph : e_s ∈ E_sph := ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩
          exact ⟨e_s, (hE_cov e_s he_sph).resolve_left h1, rfl⟩⟩)
    -- Helper: recover `j` from `toSph '' closure e_c`
    have he_inj_N : ∀ (j₁ : ℕ) (h1 : j₁ ∈ E(N.G)) (j₂ : ℕ) (h2 : j₂ ∈ E(N.G)),
        toSph '' closure (P.Γ.iso.edgeEquiv ⟨j₁, h1⟩).1 =
        toSph '' closure (P.Γ.iso.edgeEquiv ⟨j₂, h2⟩).1 → j₁ = j₂ := by
      intro j₁ h1 j₂ h2 hEq
      have hcl_pl := toSph_injective.image_injective hEq
      obtain ⟨-, -, -, -, -, hd1⟩ := hEP_edge _ (P.Γ.iso.edgeEquiv ⟨j₁, h1⟩).2
      obtain ⟨-, -, -, -, -, hd2⟩ := hEP_edge _ (P.Γ.iso.edgeEquiv ⟨j₂, h2⟩).2
      have he_eq : (P.Γ.iso.edgeEquiv ⟨j₁, h1⟩).1 = (P.Γ.iso.edgeEquiv ⟨j₂, h2⟩).1 := by
        rw [← hd1, ← hd2, hcl_pl]
      exact congrArg Subtype.val (P.Γ.iso.edgeEquiv.injective (Subtype.ext he_eq))
    exact exists_cylindrical_rendition_of_rotation hS hsimp B hB_valid hB_conn hB_pos
      hB_euler labB hlabB_inj V₁_list E₁_list Ω₁ E₂_list hΩ₁_nd hΩ₁_sub_V₁ hV₁_lt
      (fun u v hu => hN_le.vertexSet_mono (hlabB_some u v hu))
      (fun v hv => by
        have hvU : v ∈ V(S₁.G) ∪ V(N.G) := hV_union.symm ▸ hv
        rcases hvU with hv1 | hv2
        · exact Or.inr ((hV₁_mem v).mpr hv1)
        · left
          have hv_sph : toSph (vertexPt P.Γ v) ∈ V_sph := ⟨_, Or.inl (Or.inl (hPt_mem_V v hv2)), rfl⟩
          rcases hV_cov _ hv_sph with h1 | h2
          · let a := D₁.vEquiv.symm ⟨toSph (vertexPt P.Γ v), h1⟩
            refine ⟨(SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n).symm (Sum.inl a), ?_⟩
            dsimp only [labB, SignedRotation.bridgeVertLabel]
            rw [Equiv.apply_symm_apply]
            exact hlab₁_eq a v hv2 (by simp [a])
          · let b := D₂.vEquiv.symm ⟨toSph (vertexPt P.Γ v), h2⟩
            refine ⟨(SignedRotation.sumFinEquiv D₁.SR.n D₂.SR.n).symm (Sum.inr b), ?_⟩
            dsimp only [labB, SignedRotation.bridgeVertLabel]
            rw [Equiv.apply_symm_apply]
            exact hlab₂_eq b v hv2 (by simp [b]))
      (fun v hv1 ⟨u, hu⟩ => by
        have hvN : v ∈ V(N.G) := hlabB_some u v hu
        have hvS₁ : v ∈ V(S₁.G) := (hV₁_mem v).mp hv1
        change v ∈ {w | w ∈ Ω₁}
        rw [hΩ₁_bar]; exact hS₁Ω_bar ▸ ⟨hvS₁, hvN⟩)
      hE₁_ends hE₂_nd hE_part edgeMapB
      (fun j₁ h1 j₂ h2 heq => by
        dsimp only [edgeMapB] at heq
        split_ifs at heq with ha hb hb
        · have heq' := (SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm.injective heq
          have h1' := congrArg (fun x => (D₁.eEquiv x).1) (Sum.inl.inj (Sum.inl.inj heq'))
          simp only [Equiv.apply_symm_apply] at h1'
          have hcl1 := GraphMinor.GM19.IsGraphD.closure_diff hG_out ha
          have hcl2 := GraphMinor.GM19.IsGraphD.closure_diff hG_out hb
          exact he_inj_N j₁ ((hE₂_mem j₁).mp h1) j₂ ((hE₂_mem j₂).mp h2)
            (by rw [← hcl1, ← hcl2]; exact congrArg closure h1')
        · exfalso
          have heq' := (SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm.injective heq
          simp at heq'
        · exfalso
          have heq' := (SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm.injective heq
          simp at heq'
        · have heq' := (SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm.injective heq
          have h1' := congrArg (fun x => (D₂.eEquiv x).1) (Sum.inr.inj (Sum.inl.inj heq'))
          simp only [Equiv.apply_symm_apply] at h1'
          have he₁_s : toSph '' closure (P.Γ.iso.edgeEquiv ⟨j₁, (hE₂_mem j₁).mp h1⟩).1 ∈ E_in :=
            (hE_cov _ ⟨_, Or.inl (Or.inl ⟨_, (P.Γ.iso.edgeEquiv ⟨j₁, _⟩).2, rfl⟩), rfl⟩).resolve_left ha
          have he₂_s : toSph '' closure (P.Γ.iso.edgeEquiv ⟨j₂, (hE₂_mem j₂).mp h2⟩).1 ∈ E_in :=
            (hE_cov _ ⟨_, Or.inl (Or.inl ⟨_, (P.Γ.iso.edgeEquiv ⟨j₂, _⟩).2, rfl⟩), rfl⟩).resolve_left hb
          have hcl1 := GraphMinor.GM19.IsGraphD.closure_diff hG_in he₁_s
          have hcl2 := GraphMinor.GM19.IsGraphD.closure_diff hG_in he₂_s
          exact he_inj_N j₁ ((hE₂_mem j₁).mp h1) j₂ ((hE₂_mem j₂).mp h2)
            (by rw [← hcl1, ← hcl2]; exact congrArg closure h1'))
      (fun j hj => by
        have hjN : j ∈ E(N.G) := (hE₂_mem j).mp hj
        have hjm : j < S.graph.m := isSubgraph_edge hN_le hjN
        let e_pair := S.graph.edge ⟨j, hjm⟩
        have hlinkN : N.G.IsLink j e_pair.1 e_pair.2 :=
          (_root_.Graph.IsSubgraph.isLink_iff hN_le hjN).mpr ⟨hjm, Or.inl ⟨rfl, rfl⟩⟩
        have hne_pair : e_pair.1 ≠ e_pair.2 := hsimp.2.1 e_pair (List.getElem_mem hjm)
        let e_c := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).1
        have he_c : e_c ∈ P.Γ.drawing.E := (P.Γ.iso.edgeEquiv ⟨j, hjN⟩).2
        have hlinkD := (P.Γ.iso.isLink_iff ⟨j, hjN⟩ ⟨e_pair.1, hlinkN.left_mem⟩
          ⟨e_pair.2, hlinkN.right_mem⟩).mp hlinkN
        have hcapD : closure e_c ∩ P.Γ.drawing.V = {vertexPt P.Γ e_pair.1, vertexPt P.Γ e_pair.2} := by
          simpa [e_c, vertexEquiv_eq_vertexPt] using hlinkD.2.2.2
        have hcap_pl : closure e_c ∩ V_pl = {vertexPt P.Γ e_pair.1, vertexPt P.Γ e_pair.2} := by
          ext x; constructor
          · rintro ⟨hxcl, (hxV | ⟨i, rfl⟩) | ⟨k, rfl⟩⟩
            · exact hcapD ▸ ⟨hxcl, hxV⟩
            · have hxU : B_out.v i ∈ P.Γ.drawing.U :=
                closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
              obtain ⟨w, hw, hEq⟩ := hU_out_pts _ ⟨hxU, B_out.hv_mem i⟩
              exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar_subset hw)⟩
            · have hxU : B_in.v k ∈ P.Γ.drawing.U :=
                closure_minimal (he_c.2.1.trans sdiff_subset) P.Γ.drawing.isClosed_U hxcl
              obtain ⟨w, hw, hEq⟩ := hU_in_pts _ ⟨hxU, B_in.hv_mem k⟩
              exact hcapD ▸ ⟨hxcl, hEq ▸ hPt_mem_V w (N.bar₀_subset hw)⟩
          · intro hx; have h' := hcapD.symm ▸ hx
            exact ⟨h'.1, Or.inl (Or.inl h'.2)⟩
        have hpt_ne : toSph (vertexPt P.Γ e_pair.1) ≠ toSph (vertexPt P.Γ e_pair.2) := fun h =>
          hne_pair (vertexPt_injOn P.Γ hlinkN.left_mem hlinkN.right_mem (toSph_injective h))
        refine ⟨hjm, ?_⟩
        dsimp only [edgeMapB]
        split_ifs with h1
        · -- Edge lies in `E_out`
          let e₁ := D₁.eEquiv.symm ⟨(toSph '' closure e_c) \ V_out, by
            change _ ∈ arcComponentsIn (gr V_out E_out \ V_out)
            rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_out]; exact ⟨_, h1, rfl⟩⟩
          have hlab_b : ∀ b : Bool,
              labB (B.vert (D₁.SR.bridgeEdgeL D₂.SR d₁ d₂ e₁, b)) = lab₁ (D₁.SR.vert (e₁, b)) := by
            intro b
            dsimp only [B, labB, SignedRotation.bridge, SignedRotation.bridgeEdgeL,
              SignedRotation.bridgeVertLabel]
            have hbd : SignedRotation.bridgeDartEquiv D₁.SR.m D₂.SR.m
                ((SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm (Sum.inl (Sum.inl e₁)), b) =
                Sum.inl (Sum.inl (e₁, b)) := by
              simp [SignedRotation.bridgeDartEquiv]
            rw [hbd, Equiv.apply_symm_apply]
          rw [hlab_b false, hlab_b true]
          have hends := D₁.edge_ends e₁
          simp only [e₁, Equiv.apply_symm_apply] at hends
          have hcap_out : closure ((toSph '' closure e_c) \ V_out) ∩ Γ_out.V =
              {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} := by
            change closure ((toSph '' closure e_c) \ V_out) ∩ V_out = _
            rw [GraphMinor.GM19.IsGraphD.closure_diff hG_out h1]
            have hcap_s : (toSph '' closure e_c) ∩ V_sph =
                {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} := by
              rw [← image_inter toSph_injective, hcap_pl, image_pair]
            obtain ⟨-, x, hxOut, hxe⟩ := h1
            have hx_in : x ∈ ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
              hcap_s ▸ ⟨hxe, hxOut.1⟩
            have hp1_out : toSph (vertexPt P.Γ e_pair.1) ∈ V_out := by
              rcases hx_in with rfl | rfl
              · exact hxOut
              · exact (hiff_out _ ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩ _ _ hcap_s).mpr hxOut
            have hp2_out : toSph (vertexPt P.Γ e_pair.2) ∈ V_out :=
              (hiff_out _ ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩ _ _ hcap_s).mp hp1_out
            ext z; constructor
            · rintro ⟨hz1, hz2⟩; exact hcap_s ▸ ⟨hz1, hz2.1⟩
            · rintro (rfl | rfl)
              · exact ⟨(hcap_s.symm ▸ mem_insert (toSph (vertexPt P.Γ e_pair.1)) {toSph (vertexPt P.Γ e_pair.2)} :
                  toSph (vertexPt P.Γ e_pair.1) ∈ (toSph '' closure e_c) ∩ V_sph).1, hp1_out⟩
              · exact ⟨(hcap_s.symm ▸ mem_insert_of_mem (toSph (vertexPt P.Γ e_pair.1))
                  (mem_singleton (toSph (vertexPt P.Γ e_pair.2))) :
                  toSph (vertexPt P.Γ e_pair.2) ∈ (toSph '' closure e_c) ∩ V_sph).1, hp2_out⟩
          have hset : ({(D₁.vEquiv (D₁.SR.vert (e₁, false))).1,
              (D₁.vEquiv (D₁.SR.vert (e₁, true))).1} : Set _) =
              {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} :=
            hends.symm.trans hcap_out
          have h0m : (D₁.vEquiv (D₁.SR.vert (e₁, false))).1 ∈
              ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
            hset ▸ mem_insert _ _
          have h1m : (D₁.vEquiv (D₁.SR.vert (e₁, true))).1 ∈
              ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
            hset ▸ mem_insert_of_mem _ rfl
          have hp1m : toSph (vertexPt P.Γ e_pair.1) ∈
              ({(D₁.vEquiv (D₁.SR.vert (e₁, false))).1, (D₁.vEquiv (D₁.SR.vert (e₁, true))).1} : Set _) :=
            hset.symm ▸ mem_insert _ _
          have hp2m : toSph (vertexPt P.Γ e_pair.2) ∈
              ({(D₁.vEquiv (D₁.SR.vert (e₁, false))).1, (D₁.vEquiv (D₁.SR.vert (e₁, true))).1} : Set _) :=
            hset.symm ▸ mem_insert_of_mem _ rfl
          rcases h0m with h0a | h0b <;> rcases h1m with h1a | h1b
          · exfalso; rcases hp2m with h | h
            · exact hpt_ne (h.trans h0a).symm
            · exact hpt_ne (h.trans h1a).symm
          · exact Or.inl ⟨hlab₁_eq _ _ hlinkN.left_mem h0a, hlab₁_eq _ _ hlinkN.right_mem h1b⟩
          · exact Or.inr ⟨hlab₁_eq _ _ hlinkN.right_mem h0b, hlab₁_eq _ _ hlinkN.left_mem h1a⟩
          · exfalso; rcases hp1m with h | h
            · exact hpt_ne (h.trans h0b)
            · exact hpt_ne (h.trans h1b)
        · -- Edge lies in `E_in`
          have h2 : toSph '' closure e_c ∈ E_in :=
            (hE_cov _ ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩).resolve_left h1
          let e₂ := D₂.eEquiv.symm ⟨(toSph '' closure e_c) \ V_in, by
            change _ ∈ arcComponentsIn (gr V_in E_in \ V_in)
            rw [GraphMinor.GM19.IsGraphD.arcComponents_eq hG_in]; exact ⟨_, h2, rfl⟩⟩
          have hlab_b : ∀ b : Bool,
              labB (B.vert (D₁.SR.bridgeEdgeR D₂.SR d₁ d₂ e₂, b)) = lab₂ (D₂.SR.vert (e₂, b)) := by
            intro b
            dsimp only [B, labB, SignedRotation.bridge, SignedRotation.bridgeEdgeR,
              SignedRotation.bridgeVertLabel]
            have hbd : SignedRotation.bridgeDartEquiv D₁.SR.m D₂.SR.m
                ((SignedRotation.bridgeEdgeEquiv D₁.SR.m D₂.SR.m).symm (Sum.inl (Sum.inr e₂)), b) =
                Sum.inl (Sum.inr (e₂, b)) := by
              simp [SignedRotation.bridgeDartEquiv]
            rw [hbd, Equiv.apply_symm_apply]
          rw [hlab_b false, hlab_b true]
          have hends := D₂.edge_ends e₂
          simp only [e₂, Equiv.apply_symm_apply] at hends
          have hcap_in : closure ((toSph '' closure e_c) \ V_in) ∩ Γ_in.V =
              {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} := by
            change closure ((toSph '' closure e_c) \ V_in) ∩ V_in = _
            rw [GraphMinor.GM19.IsGraphD.closure_diff hG_in h2]
            have hcap_s : (toSph '' closure e_c) ∩ V_sph =
                {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} := by
              rw [← image_inter toSph_injective, hcap_pl, image_pair]
            obtain ⟨-, x, hxIn, hxe⟩ := h2
            have hx_in : x ∈ ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
              hcap_s ▸ ⟨hxe, hxIn.1⟩
            have hp1_in : toSph (vertexPt P.Γ e_pair.1) ∈ V_in := by
              rcases hx_in with rfl | rfl
              · exact hxIn
              · exact (hiff_in _ ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩ _ _ hcap_s).mpr hxIn
            have hp2_in : toSph (vertexPt P.Γ e_pair.2) ∈ V_in :=
              (hiff_in _ ⟨closure e_c, Or.inl (Or.inl ⟨e_c, he_c, rfl⟩), rfl⟩ _ _ hcap_s).mp hp1_in
            ext z; constructor
            · rintro ⟨hz1, hz2⟩; exact hcap_s ▸ ⟨hz1, hz2.1⟩
            · rintro (rfl | rfl)
              · exact ⟨(hcap_s.symm ▸ mem_insert (toSph (vertexPt P.Γ e_pair.1)) {toSph (vertexPt P.Γ e_pair.2)} :
                  toSph (vertexPt P.Γ e_pair.1) ∈ (toSph '' closure e_c) ∩ V_sph).1, hp1_in⟩
              · exact ⟨(hcap_s.symm ▸ mem_insert_of_mem (toSph (vertexPt P.Γ e_pair.1))
                  (mem_singleton (toSph (vertexPt P.Γ e_pair.2))) :
                  toSph (vertexPt P.Γ e_pair.2) ∈ (toSph '' closure e_c) ∩ V_sph).1, hp2_in⟩
          have hset : ({(D₂.vEquiv (D₂.SR.vert (e₂, false))).1,
              (D₂.vEquiv (D₂.SR.vert (e₂, true))).1} : Set _) =
              {toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} :=
            hends.symm.trans hcap_in
          have h0m : (D₂.vEquiv (D₂.SR.vert (e₂, false))).1 ∈
              ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
            hset ▸ mem_insert _ _
          have h1m : (D₂.vEquiv (D₂.SR.vert (e₂, true))).1 ∈
              ({toSph (vertexPt P.Γ e_pair.1), toSph (vertexPt P.Γ e_pair.2)} : Set _) :=
            hset ▸ mem_insert_of_mem _ rfl
          have hp1m : toSph (vertexPt P.Γ e_pair.1) ∈
              ({(D₂.vEquiv (D₂.SR.vert (e₂, false))).1, (D₂.vEquiv (D₂.SR.vert (e₂, true))).1} : Set _) :=
            hset.symm ▸ mem_insert _ _
          have hp2m : toSph (vertexPt P.Γ e_pair.2) ∈
              ({(D₂.vEquiv (D₂.SR.vert (e₂, false))).1, (D₂.vEquiv (D₂.SR.vert (e₂, true))).1} : Set _) :=
            hset.symm ▸ mem_insert_of_mem _ rfl
          rcases h0m with h0a | h0b <;> rcases h1m with h1a | h1b
          · exfalso; rcases hp2m with h | h
            · exact hpt_ne (h.trans h0a).symm
            · exact hpt_ne (h.trans h1a).symm
          · exact Or.inl ⟨hlab₂_eq _ _ hlinkN.left_mem h0a, hlab₂_eq _ _ hlinkN.right_mem h1b⟩
          · exact Or.inr ⟨hlab₂_eq _ _ hlinkN.right_mem h0b, hlab₂_eq _ _ hlinkN.left_mem h1a⟩
          · exfalso; rcases hp1m with h | h
            · exact hpt_ne (h.trans h0b)
            · exact hpt_ne (h.trans h1b))
      (D₁.SR.bridgeFlagL D₂.SR d₁ d₂ f_out1) (D₁.SR.bridgeFlagR D₂.SR d₁ d₂ f_in2)
      hne_faceB houtB hinB hdepth_vortex

end MinorDecomp
