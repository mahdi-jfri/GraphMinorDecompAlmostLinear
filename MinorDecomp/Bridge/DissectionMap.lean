module

public import GraphMinor.Surface.Dissection
public import GraphMinor.Surface.NormalWord
public import GraphMinor.GM14.Defs
public import MinorDecomp.Maps.Faces
import GraphMinor.GM09.Section7
import GraphMinor.Surface.TriLocal
import GraphMinor.Surface.Triangulate
import GraphMinor.Surface.TriGraph
import GraphMinor.Surface.CapCoh
import GraphMinor.Surface.EdgeLoop
import MinorDecomp.Bridge.BoundaryCycle
import MinorDecomp.Wram.FastArithHook

/-!
# Flag map of a simple dissection of a closed connected surface

Given a simple dissection `hd : IsDissection V E 𝓕` (`V ⊆ ⋃₀ E`, no parallel edges) of a closed
connected surface `X` homeomorphic to `SurfaceModel a b 0`, this file constructs a closed
combinatorial map `M : MinorDecomp.Map` (`dissectionMap`) whose flags are triples `(v, e, Φ)` with
`v ∈ V`, `e ∈ E`, `Φ ∈ 𝓕`, `v ∈ e`, and `e ⊆ discBd Φ`.

Main results:
- `DissectionMapData`: bundles the closed map `M`, flag bijection `Fin M.F ≃ DFlag V E 𝓕`,
  `M.IsClosed`, `M.eulerChar = 2 - (2 * a + b)`, minimum degree `≥ 2` (`∀ x, M.t1 x ≠ M.t2 x`),
  exact vertex/edge/face orbit characterizations (`SameVertex`, `SameEdge`, `SameFace`), and
- `DissectionMapData.appearsAround_of_oArc`: for any face `Φ ∈ 𝓕` with a circle parameterization
  `φ : Circle ≃ₜ discBd Φ`, any vertex labeling `lab : X → Option ℕ` lifted to `M`, and any
  clockwise list `ω` of vertices whose images lie in `Φ ∩ V` agreeing with `φ`, `ω` appears around
  the face of `Φ` in the sense of `NodeMap.AppearsAround`.
-/

namespace MinorDecomp

open Set Topology Metric GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM14

/-! ## 1. Local combinatorics of a simple dissection on a closed connected surface -/

section DissectionLocal

variable {X : Type} [TopologicalSpace X] [T2Space X]
variable {V : Set X} {E 𝓕 : Set (Set X)}

omit [T2Space X] in
private theorem dis_mem_bd (hd : IsDissection V E 𝓕) {Φ : Set X} (hΦ : Φ ∈ 𝓕) {y : X}
    (hy : y ∈ Φ) (hyE : y ∈ ⋃₀ E) : y ∈ discBd Φ := by
  by_contra hn
  exact Set.disjoint_left.mp (hd.int Φ hΦ) ⟨hy, hn⟩ hyE

omit [T2Space X] in
private theorem dis_mem_bd_of_ne (hd : IsDissection V E 𝓕) {Φ Φ' : Set X} (hΦ : Φ ∈ 𝓕)
    (hΦ' : Φ' ∈ 𝓕) (hne : Φ ≠ Φ') {y : X} (hy : y ∈ Φ) (hy' : y ∈ Φ') : y ∈ discBd Φ := by
  by_contra hn
  exact Set.disjoint_left.mp (hd.disj Φ hΦ Φ' hΦ' hne) ⟨hy, hn⟩ hy'

private theorem dis_edge_sub (hd : IsDissection V E 𝓕) {e Φ : Set X} (he : e ∈ E) (hΦ : Φ ∈ 𝓕)
    {x : X} (hxe : x ∈ e) (hxV : x ∉ V) (hxΦ : x ∈ Φ) : e ⊆ discBd Φ := by
  have hb := dis_mem_bd hd hΦ hxΦ ⟨e, he, hxe⟩
  have hO := (hd.disc Φ hΦ).isOArc_discBd
  rcases hd.graph.edge_or hO ((hd.bd Φ hΦ).trans subset_union_right) he with h1 | h1
  · exact h1
  · exact absurd hb (Set.disjoint_left.mp h1 ⟨hxe, hxV⟩)

private theorem dis_exists_inner (hd : IsDissection V E 𝓕) {e : Set X} (he : e ∈ E) :
    ∃ x ∈ e, x ∉ V := by
  obtain ⟨u, v, _, hl, hi⟩ := hd.graph.edge e he
  have h2 := hl.subset_closure_diff
  have hne : (e \ {u, v}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [hc, closure_empty] at h2
    exact h2 hl.left_mem
  obtain ⟨x, hx, hn⟩ := hne
  exact ⟨x, hx, fun hV => hn (hi ▸ ⟨hx, hV⟩)⟩

private theorem dis_two_faces (hd : IsDissection V E 𝓕) (hT : IsClosedSurface X)
    {e : Set X} (he : e ∈ E) : {Φ ∈ 𝓕 | e ⊆ discBd Φ}.ncard = 2 := by
  classical
  obtain ⟨x, hxe, hxV⟩ := dis_exists_inner hd he
  have hcov : ∀ y : X, ∃ Φ ∈ 𝓕, y ∈ Φ := fun y => by
    have : y ∈ ⋃₀ 𝓕 := hd.cover ▸ mem_univ y
    exact this
  have hle : {Φ ∈ 𝓕 | e ⊆ discBd Φ}.encard ≤ 2 := by
    have hs : {Φ ∈ 𝓕 | e ⊆ discBd Φ} ⊆ {Φ ∈ 𝓕 | x ∈ Φ} :=
      fun Φ hΦ => ⟨hΦ.1, discBd_subset Φ (hΦ.2 hxe)⟩
    exact (encard_le_encard hs).trans (hd.count x hxV)
  obtain ⟨Φ₁, h1, hx1⟩ := hcov x
  have hb := dis_mem_bd hd h1 hx1 ⟨e, he, hxe⟩
  have hs1 := dis_edge_sub hd he h1 hxe hxV hx1
  obtain ⟨Φ₂, h2, hx2, hne⟩ : ∃ Φ₂ ∈ 𝓕, x ∈ Φ₂ ∧ Φ₂ ≠ Φ₁ := by
    by_contra hc
    push Not at hc
    let W : Set X := (⋃₀ (𝓕 \ {Φ₁}))ᶜ
    have hWo : IsOpen W := by
      have h5 : IsClosed (⋃₀ (𝓕 \ {Φ₁})) :=
        (hd.fin.subset sdiff_subset).isClosed_sUnion fun Φ hΦ => (hd.disc Φ hΦ.1).isClosed
      exact h5.isOpen_compl
    have hxW : x ∈ W := by
      rintro ⟨Φ, hΦ, h3⟩
      exact hΦ.2 (hc Φ hΦ.1 h3)
    have hWs : W ⊆ Φ₁ := fun y hy => by
      obtain ⟨Φ, hΦ, h3⟩ := hcov y
      by_cases h4 : Φ = Φ₁
      · exact h4 ▸ h3
      · exact absurd ⟨Φ, ⟨hΦ, h4⟩, h3⟩ hy
    exact not_nhds_of_mem_discBd (hT.2.2 x) hb hWo hxW hWs
  have hs2 := dis_edge_sub hd he h2 hxe hxV hx2
  have hsub : ({Φ₁, Φ₂} : Set (Set X)) ⊆ {Φ ∈ 𝓕 | e ⊆ discBd Φ} := by
    rintro Φ (rfl | rfl)
    · exact ⟨h1, hs1⟩
    · exact ⟨h2, hs2⟩
  have hf : {Φ ∈ 𝓕 | e ⊆ discBd Φ}.Finite := hd.fin.subset fun Φ hΦ => hΦ.1
  have h3 : (2 : ℕ∞) ≤ {Φ ∈ 𝓕 | e ⊆ discBd Φ}.encard := by
    have := encard_le_encard hsub
    rwa [encard_pair (Ne.symm hne)] at this
  have h4 : {Φ ∈ 𝓕 | e ⊆ discBd Φ}.encard = 2 := le_antisymm hle h3
  rw [← hf.cast_ncard_eq] at h4
  exact_mod_cast h4

private theorem dis_dual_conn (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E) (hT : IsClosedSurface X)
    [ConnectedSpace X] {𝓐 : Set (Set X)} (hs : 𝓐 ⊆ 𝓕)
    (hcl : ∀ e ∈ E, ∀ Φ ∈ 𝓐, ∀ Φ' ∈ 𝓕, e ⊆ discBd Φ → e ⊆ discBd Φ' → Φ' ∈ 𝓐)
    (hne : 𝓐.Nonempty) : 𝓐 = 𝓕 := by
  classical
  refine Subset.antisymm hs fun Φ' hΦ' => ?_
  by_contra hn
  obtain ⟨Φ, hΦ⟩ := hne
  obtain ⟨y, hy⟩ := (hd.disc Φ (hs hΦ)).discInt_nonempty
  obtain ⟨y', hy'⟩ := (hd.disc Φ' hΦ').discInt_nonempty
  have hA : IsClosed (⋃₀ 𝓐) :=
    (hd.fin.subset hs).isClosed_sUnion fun Ψ hΨ => (hd.disc Ψ (hs hΨ)).isClosed
  have hB : IsClosed (⋃₀ (𝓕 \ 𝓐)) :=
    (hd.fin.subset sdiff_subset).isClosed_sUnion fun Ψ hΨ => (hd.disc Ψ hΨ.1).isClosed
  have hnotV : ∀ Ψ ∈ 𝓕, ∀ z ∈ discInt Ψ, z ∉ V := fun Ψ hΨ z hz hzV =>
    Set.disjoint_left.mp (hd.int Ψ hΨ) hz (hV hzV)
  obtain ⟨z, hz, ⟨Ψ, hΨ, hzΨ⟩, ⟨Ψ', hΨ', hzΨ'⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_compl_finite hT hd.graph.fin)
      _ _ hA hB (fun x _ => by
        have : x ∈ ⋃₀ 𝓕 := hd.cover ▸ mem_univ x
        obtain ⟨Ψ, hΨ, hx⟩ := this
        by_cases h1 : Ψ ∈ 𝓐
        · exact .inl ⟨Ψ, h1, hx⟩
        · exact .inr ⟨Ψ, ⟨hΨ, h1⟩, hx⟩)
      ⟨y, hnotV Φ (hs hΦ) y hy, Φ, hΦ, hy.1⟩
      ⟨y', hnotV Φ' hΦ' y' hy', Φ', ⟨hΦ', hn⟩, hy'.1⟩
  have hne' : Ψ ≠ Ψ' := fun h1 => hΨ'.2 (h1 ▸ hΨ)
  have hb := dis_mem_bd_of_ne hd (hs hΨ) hΨ'.1 hne' hzΨ hzΨ'
  obtain ⟨e, he, hze⟩ := hd.bd Ψ (hs hΨ) hb
  have h1 := dis_edge_sub hd he (hs hΨ) hze hz hzΨ
  have h2 := dis_edge_sub hd he hΨ'.1 hze hz hzΨ'
  exact hΨ'.2 (hcl e he Ψ hΨ Ψ' hΨ'.1 h1 h2)

private theorem dis_link_conn (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E) (hT : IsClosedSurface X)
    {w : X} (hw : w ∈ V) {𝓐 : Set (Set X)} (hs : 𝓐 ⊆ 𝓕)
    (hsw : ∀ Φ ∈ 𝓐, w ∈ Φ)
    (hcl : ∀ e ∈ E, w ∈ e → ∀ Φ ∈ 𝓐, ∀ Φ' ∈ 𝓕, e ⊆ discBd Φ → e ⊆ discBd Φ' → Φ' ∈ 𝓐)
    (hne : 𝓐.Nonempty) {Φ' : Set X} (hΦ' : Φ' ∈ 𝓕) (hwΦ' : w ∈ Φ') : Φ' ∈ 𝓐 := by
  classical
  by_contra hn
  obtain ⟨Φ, hΦ⟩ := hne
  let C : Set X := ⋃₀ {Ψ ∈ 𝓕 | w ∉ Ψ} ∪ (V \ {w}) ∪ ⋃₀ {e ∈ E | w ∉ e}
  have hC : IsClosed C := by
    refine (IsClosed.union ?_ ?_).union ?_
    · exact (hd.fin.subset (Set.sep_subset 𝓕 _)).isClosed_sUnion fun Ψ hΨ => (hd.disc Ψ hΨ.1).isClosed
    · exact (hd.graph.fin.subset sdiff_subset).isClosed
    · refine (hd.graph.fine.subset (Set.sep_subset E _)).isClosed_sUnion fun e he => ?_
      obtain ⟨_, _, _, hl, _⟩ := hd.graph.edge e he.1
      exact hl.isCompact.isClosed
  have hwC : w ∉ C := by
    rintro ((⟨Ψ, hΨ, h1⟩ | h1) | ⟨e, he, h1⟩)
    · exact hΨ.2 h1
    · exact h1.2 rfl
    · exact he.2 h1
  obtain ⟨B, _, g, c, hBC, hg0⟩ := (hT.2.2 w).exists_ballChart hC.isOpen_compl hwC (R := 1) one_pos
  have hpc := c.isPreconnected_punctured
  rw [hg0] at hpc
  have hwB : w ∈ B := hg0 ▸ c.gm (by simp)
  let 𝓑 : Set (Set X) := {Ψ ∈ 𝓕 | w ∈ Ψ} \ 𝓐
  have hA : IsClosed (⋃₀ 𝓐) :=
    (hd.fin.subset hs).isClosed_sUnion fun Ψ hΨ => (hd.disc Ψ (hs hΨ)).isClosed
  have hB : IsClosed (⋃₀ 𝓑) :=
    (hd.fin.subset (sdiff_subset.trans (Set.sep_subset 𝓕 _))).isClosed_sUnion fun Ψ hΨ => (hd.disc Ψ hΨ.1.1).isClosed
  have hmeet : ∀ Ψ ∈ 𝓕, w ∈ Ψ → ∃ y ∈ B \ {w}, y ∈ Ψ := fun Ψ hΨ hwΨ => by
    have h1 : w ∈ closure (discInt Ψ) := (hd.disc Ψ hΨ).subset_closure_discInt hwΨ
    obtain ⟨y, hy, hyi⟩ := mem_closure_iff.mp h1 B c.isOpen hwB
    refine ⟨y, ⟨hy, fun h2 => ?_⟩, hyi.1⟩
    have h3 : y = w := h2
    exact hyi.2 (h3 ▸ dis_mem_bd hd hΨ hwΨ (hV hw))
  obtain ⟨y₁, hy₁, hy₁Φ⟩ := hmeet Φ (hs hΦ) (hsw Φ hΦ)
  obtain ⟨y₂, hy₂, hy₂Φ⟩ := hmeet Φ' hΦ' hwΦ'
  obtain ⟨z, hz, ⟨Ψ, hΨ, hzΨ⟩, ⟨Ψ', hΨ', hzΨ'⟩⟩ :=
    isPreconnected_closed_iff.mp hpc _ _ hA hB (fun x hx => by
      have : x ∈ ⋃₀ 𝓕 := hd.cover ▸ mem_univ x
      obtain ⟨Ψ, hΨ, hxΨ⟩ := this
      have hwΨ : w ∈ Ψ := by
        by_contra h1
        exact hBC hx.1 (.inl (.inl ⟨Ψ, ⟨hΨ, h1⟩, hxΨ⟩))
      by_cases h1 : Ψ ∈ 𝓐
      · exact .inl ⟨Ψ, h1, hxΨ⟩
      · exact .inr ⟨Ψ, ⟨⟨hΨ, hwΨ⟩, h1⟩, hxΨ⟩)
      ⟨y₁, hy₁, Φ, hΦ, hy₁Φ⟩ ⟨y₂, hy₂, Φ', ⟨⟨hΦ', hwΦ'⟩, hn⟩, hy₂Φ⟩
  have hne' : Ψ ≠ Ψ' := fun h1 => hΨ'.2 (h1 ▸ hΨ)
  have hb := dis_mem_bd_of_ne hd (hs hΨ) hΨ'.1.1 hne' hzΨ hzΨ'
  obtain ⟨e, he, hze⟩ := hd.bd Ψ (hs hΨ) hb
  have hzV : z ∉ V := fun h1 => hBC hz.1 (.inl (.inr ⟨h1, hz.2⟩))
  have hwe : w ∈ e := by
    by_contra h1
    exact hBC hz.1 (.inr ⟨e, ⟨he, h1⟩, hze⟩)
  have h1 := dis_edge_sub hd he (hs hΨ) hze hzV hzΨ
  have h2 := dis_edge_sub hd he hΨ'.1.1 hze hzV hzΨ'
  exact hΨ'.2 (hcl e he hwe Ψ hΨ Ψ' hΨ'.1.1 h1 h2)

private theorem dis_euler_model (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E)
    (hsimple : ∀ e ∈ E, ∀ f ∈ E, e ∩ V = f ∩ V → e = f)
    (hT : IsClosedSurface X) [ConnectedSpace X] {a b : ℕ} (e_surf : X ≃ₜ SurfaceModel a b 0) :
    (V.ncard : ℤ) - E.ncard + 𝓕.ncard = 2 - (2 * (a : ℤ) + b) := by
  obtain ⟨V₂, E₂, 𝓕₂, htri, _, _, heuler⟩ := hd.exists_coned hV hsimple
  obtain ⟨κ, hκ, htri_e⟩ := htri.euler_ncard hT
  have hkcl := card_kCl_of_model e_surf
  rw [hkcl] at hκ
  have hκ_eq : κ = 2 * a + b := by
    have hinj : Function.Injective (fun n : ℕ => (2 : ℕ) ^ n) :=
      Nat.pow_right_injective (by wr_omega)
    exact (hinj hκ).symm
  wr_omega

/-! ## 2. Boundary cycle of a face along a circle parameterization `φ : Circle ≃ₜ discBd Φ` -/

/-- A cyclic ordering of the `m ≥ 3` vertices and edges on `discBd Φ` induced by `φ : Circle ≃ₜ discBd Φ`. -/
private structure FaceCycle (V : Set X) (E : Set (Set X)) (Φ : Set X) (φ : Circle ≃ₜ discBd Φ) where
  m : ℕ
  hm : 3 ≤ m
  α : Fin m → ℝ
  hmono : StrictMono α
  hspan : ∀ p : Fin m, α p < α ⟨0, by wr_omega⟩ + 2 * Real.pi
  v : Fin m → X
  hv_eq : ∀ p, v p = (φ (Circle.exp (α p))).1
  hv_mem : ∀ p, v p ∈ Φ ∩ V
  hv_surj : ∀ w ∈ Φ ∩ V, ∃ p : Fin m, v p = w
  hv_inj : Function.Injective v
  e : Fin m → Set X
  he_mem : ∀ p, e p ∈ E
  he_sub : ∀ p, e p ⊆ discBd Φ
  he_ends : ∀ p : Fin m, e p ∩ V = {v p, v ⟨(p.1 + 1) % m, Nat.mod_lt _ (by wr_omega)⟩}
  he_surj : ∀ f ∈ E, f ⊆ discBd Φ → ∃ p : Fin m, e p = f
  he_inj : Function.Injective e

private theorem exists_faceCycle (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E)
    (hsimple : ∀ e ∈ E, ∀ f ∈ E, e ∩ V = f ∩ V → e = f)
    {Φ : Set X} (hΦ : Φ ∈ 𝓕) (φ : Circle ≃ₜ discBd Φ)
    (v₀ : X) (hv₀ : v₀ ∈ Φ ∩ V) :
    ∃ C : FaceCycle V E Φ φ, C.v ⟨0, by have := C.hm; wr_omega⟩ = v₀ := by
  classical
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hVb : ∀ y ∈ Φ ∩ V, y ∈ discBd Φ := fun y hy => dis_mem_bd hd hΦ hy.1 (hV hy.2)
  -- Pick base angle `θ₀` for `v₀`.
  let z₀ : Circle := φ.symm ⟨v₀, hVb v₀ hv₀⟩
  let θ₀ : ℝ := Complex.arg (z₀ : ℂ)
  have hθ₀_pt : (φ (Circle.exp θ₀)).1 = v₀ := by
    simp [θ₀, z₀, Circle.exp_arg]
  -- Map each `w ∈ Φ ∩ V` to its unique angle in `[θ₀, θ₀ + 2π)`.
  let angOf : (Φ ∩ V : Set X) → ℝ := fun w =>
    toIcoMod h2pi θ₀ (Complex.arg ((φ.symm ⟨w.1, hVb w.1 w.2⟩ : Circle) : ℂ))
  have hang_mem : ∀ w : (Φ ∩ V : Set X), angOf w ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := fun w =>
    toIcoMod_mem_Ico h2pi θ₀ _
  have hang_pt : ∀ w : (Φ ∩ V : Set X), (φ (Circle.exp (angOf w))).1 = w.1 := fun w => by
    have hexp : Circle.exp (angOf w) = φ.symm ⟨w.1, hVb w.1 w.2⟩ := by
      rw [← Circle.exp_arg (φ.symm ⟨w.1, hVb w.1 w.2⟩)]
      refine Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi θ₀ (Complex.arg ((φ.symm ⟨w.1, hVb w.1 w.2⟩ : Circle) : ℂ)), ?_⟩
      have hdiv := toIcoMod_add_toIcoDiv_mul h2pi θ₀
        (Complex.arg ((φ.symm ⟨w.1, hVb w.1 w.2⟩ : Circle) : ℂ))
      dsimp only [angOf]; push_cast; wr_linarith
    rw [hexp]; simp
  have hfinV : (Φ ∩ V).Finite := hd.graph.fin.subset inter_subset_right
  have : Fintype (Φ ∩ V : Set X) := hfinV.fintype
  let S_ang : Finset ℝ := Finset.univ.image angOf
  have hθ₀_in : θ₀ ∈ S_ang := by
    refine Finset.mem_image.mpr ⟨⟨v₀, hv₀⟩, Finset.mem_univ _, ?_⟩
    have h1 : Circle.exp (angOf ⟨v₀, hv₀⟩) = Circle.exp θ₀ :=
      φ.injective (Subtype.ext ((hang_pt ⟨v₀, hv₀⟩).trans hθ₀_pt.symm))
    exact circle_exp_injOn_Ico (a := θ₀) (hang_mem ⟨v₀, hv₀⟩) ⟨le_rfl, by wr_linarith⟩ h1
  let m := S_ang.card
  let α : Fin m → ℝ := fun p => S_ang.orderEmbOfFin rfl p
  have hα_mono : StrictMono α := (S_ang.orderEmbOfFin rfl).strictMono
  have hα_mem : ∀ p, α p ∈ S_ang := fun p => Finset.orderEmbOfFin_mem S_ang rfl p
  have hα_Ico : ∀ p, α p ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := fun p => by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (hα_mem p)
    exact hw ▸ hang_mem w
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨a, b, ha, hb, hab⟩ := hd.two_vertices hΦ
    have hne : angOf ⟨a, ha⟩ ≠ angOf ⟨b, hb⟩ := fun h =>
      hab ((hang_pt ⟨a, ha⟩).symm.trans (by rw [h, hang_pt ⟨b, hb⟩]))
    have hsub : ({angOf ⟨a, ha⟩, angOf ⟨b, hb⟩} : Finset ℝ) ⊆ S_ang := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have hm_pos : 0 < m := by wr_omega
  have hα0 : α ⟨0, hm_pos⟩ = θ₀ := by
    apply le_antisymm
    · obtain ⟨p, hp⟩ : θ₀ ∈ range (S_ang.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hθ₀_in
      rw [← hp]
      exact hα_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le p.1))
    · exact (hα_Ico ⟨0, hm_pos⟩).1
  let αNext : Fin m → ℝ := fun p =>
    if h : p.1 + 1 < m then α ⟨p.1 + 1, h⟩ else θ₀ + 2 * Real.pi
  have hα_lt_next : ∀ p : Fin m, α p < αNext p := fun p => by
    dsimp only [αNext]
    split_ifs with h
    · exact hα_mono (Fin.mk_lt_mk.mpr (by wr_omega))
    · exact (hα_Ico p).2
  have hα_diff_lt : ∀ p : Fin m, αNext p - α p < 2 * Real.pi := fun p => by
    have h1 := (hα_Ico p).1
    have h2 : αNext p ≤ θ₀ + 2 * Real.pi := by
      dsimp only [αNext]; split_ifs with h
      · exact (hα_Ico _).2.le
      · exact le_rfl
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = ⟨0, hm_pos⟩ := Fin.ext hp0
      have h0 : α p = θ₀ := by rw [hp_eq, hα0]
      have h1_lt : p.1 + 1 < m := by wr_omega
      simp only [αNext, h1_lt, ↓reduceDIte, h0]
      wr_linarith [(hα_Ico ⟨p.1 + 1, h1_lt⟩).2]
    · have hgt : θ₀ < α p := by
        rw [← hα0]; exact hα_mono (Fin.mk_lt_mk.mpr (by wr_omega))
      wr_linarith
  let v : Fin m → X := fun p => (φ (Circle.exp (α p))).1
  have hv_mem : ∀ p, v p ∈ Φ ∩ V := fun p => by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (hα_mem p)
    have : v p = w.1 := by dsimp only [v]; rw [← hw, hang_pt]
    exact this ▸ w.2
  have hv_surj : ∀ w ∈ Φ ∩ V, ∃ p : Fin m, v p = w := fun w hw => by
    have hmem : angOf ⟨w, hw⟩ ∈ S_ang := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨p, hp⟩ : angOf ⟨w, hw⟩ ∈ range (S_ang.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact ⟨p, by dsimp only [v, α]; rw [hp, hang_pt]⟩
  have hv_inj : Function.Injective v := fun p q hpq => by
    have hφ := φ.injective (Subtype.ext hpq)
    have heq := circle_exp_injOn_Ico (a := θ₀) (hα_Ico p) (hα_Ico q) hφ
    exact hα_mono.injective heq
  have hv_next_eq : ∀ p : Fin m,
      (φ (Circle.exp (αNext p))).1 = v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ := fun p => by
    dsimp only [αNext, v]
    split_ifs with h
    · simp [Nat.mod_eq_of_lt h]
    · have hmod : (p.1 + 1) % m = 0 := by
        have : p.1 + 1 = m := by wr_omega
        rw [this, Nat.mod_self]
      have hfin : (⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext hmod
      rw [hfin, hα0, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- Every open arc `Ioo (α p) (αNext p)` misses `V`.
  have hopen_disj : ∀ p : Fin m, Disjoint ((fun t : ℝ => (φ (Circle.exp t)).1) '' Ioo (α p) (αNext p)) V := by
    intro p
    rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ htV
    have ht_mem : (φ (Circle.exp t)).1 ∈ Φ ∩ V := ⟨discBd_subset Φ (φ _).2, htV⟩
    have ht_Ico : t ∈ Ico θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨(hα_Ico p).1.trans ht1.le, by
        dsimp only [αNext] at ht2; split_ifs at ht2 with h
        · exact ht2.trans (hα_Ico _).2
        · exact ht2⟩
    obtain ⟨q, hq⟩ := hv_surj _ ht_mem
    have hteq : α q = t :=
      circle_exp_injOn_Ico (a := θ₀) (hα_Ico q) ht_Ico (φ.injective (Subtype.ext hq))
    rw [← hteq] at ht1 ht2
    have hpq : p.1 < q.1 := by
      have : p < q := hα_mono.lt_iff_lt.mp ht1
      exact this
    dsimp only [αNext] at ht2
    split_ifs at ht2 with h
    · have hqp : q < ⟨p.1 + 1, h⟩ := hα_mono.lt_iff_lt.mp ht2
      have : q.1 < p.1 + 1 := hqp
      wr_omega
    · wr_omega
  -- Each closed circle arc `circleArc φ (α p) (αNext p)` equals a unique edge `e p ∈ E`.
  have hedge_ex : ∀ p : Fin m, ∃ f ∈ E, f = circleArc φ (α p) (αNext p) := by
    intro p
    let J := (fun t : ℝ => (φ (Circle.exp t)).1) '' Ioo (α p) (αNext p)
    have hJ_ne : J.Nonempty := (nonempty_Ioo.mpr (hα_lt_next p)).image _
    have hJ_conn : IsPreconnected J :=
      isPreconnected_Ioo.image _ (continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous)).continuousOn
    have hJ_sub : J ⊆ ⋃₀ E := by
      rintro _ ⟨t, _, rfl⟩
      exact hd.bd Φ hΦ (φ _).2
    obtain ⟨x, hxJ⟩ := hJ_ne
    obtain ⟨f, hfE, hxf⟩ := hJ_sub hxJ
    have hJf : J ⊆ f := hd.graph.subset_edge hJ_conn hJ_sub (hopen_disj p) hfE ⟨x, hxJ, hxf⟩
    obtain ⟨u, w, huw, hl, hi⟩ := hd.graph.edge f hfE
    have hcl_sub : circleArc φ (α p) (αNext p) ⊆ f := by
      rw [circleArc_eq_image_Icc φ (hα_lt_next p)]
      have hcl_Ioo : Icc (α p) (αNext p) = closure (Ioo (α p) (αNext p)) :=
        (closure_Ioo (hα_lt_next p).ne).symm
      rw [hcl_Ioo]
      exact (image_closure_subset_closure_image
        (continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous))).trans
        (closure_minimal hJf hl.isCompact.isClosed)
    have hp_ne_next : v p ≠ v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      intro heq
      have hidx := hv_inj heq
      have hval : p.1 = (p.1 + 1) % m := congrArg Fin.val hidx
      by_cases h1 : p.1 + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
      · have : p.1 + 1 = m := by wr_omega
        rw [this, Nat.mod_self] at hval; wr_omega
    have hvp_in : v p ∈ f ∩ V :=
      ⟨hcl_sub (by rw [circleArc_eq_image_Icc φ (hα_lt_next p)]; exact ⟨α p, left_mem_Icc.mpr (hα_lt_next p).le, rfl⟩),
       (hv_mem p).2⟩
    have hvnext_in : v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ ∈ f ∩ V :=
      ⟨hcl_sub (by
        rw [circleArc_eq_image_Icc φ (hα_lt_next p), ← hv_next_eq p]
        exact ⟨αNext p, right_mem_Icc.mpr (hα_lt_next p).le, rfl⟩),
       (hv_mem _).2⟩
    have hArc_conn : IsPreconnected (circleArc φ (α p) (αNext p)) :=
      (isLineWithEnds_circleArc φ (hα_lt_next p) (hα_diff_lt p)).isPreconnected_self
    have hpair_eq : ({v p, v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩} : Set X) = {u, w} := by
      rw [← hi]
      refine eq_of_subset_of_ncard_le (insert_subset hvp_in (singleton_subset_iff.mpr hvnext_in)) ?_ (hd.graph.fin.subset inter_subset_right)
      rw [hi, ncard_pair huw, ncard_pair hp_ne_next]
    have hu_in : u ∈ circleArc φ (α p) (αNext p) := by
      have hu' : u ∈ ({v p, v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩} : Set X) := hpair_eq ▸ Or.inl rfl
      rw [circleArc_eq_image_Icc φ (hα_lt_next p)]
      rcases hu' with rfl | rfl
      · exact ⟨α p, left_mem_Icc.mpr (hα_lt_next p).le, rfl⟩
      · rw [← hv_next_eq p]; exact ⟨αNext p, right_mem_Icc.mpr (hα_lt_next p).le, rfl⟩
    have hw_in : w ∈ circleArc φ (α p) (αNext p) := by
      have hw' : w ∈ ({v p, v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩} : Set X) := hpair_eq ▸ Or.inr rfl
      rw [circleArc_eq_image_Icc φ (hα_lt_next p)]
      rcases hw' with rfl | rfl
      · exact ⟨α p, left_mem_Icc.mpr (hα_lt_next p).le, rfl⟩
      · rw [← hv_next_eq p]; exact ⟨αNext p, right_mem_Icc.mpr (hα_lt_next p).le, rfl⟩
    exact ⟨f, hfE, (hl.eq_of_subset hArc_conn hcl_sub hu_in hw_in).symm⟩
  let e : Fin m → Set X := fun p => circleArc φ (α p) (αNext p)
  have he_mem : ∀ p, e p ∈ E := fun p => by
    obtain ⟨f, hf, hfe⟩ := hedge_ex p
    change circleArc φ (α p) (αNext p) ∈ E
    rwa [← hfe]
  have he_sub : ∀ p, e p ⊆ discBd Φ := fun p => circleArc_subset φ (α p) (αNext p)
  have he_ends : ∀ p : Fin m, e p ∩ V = {v p, v ⟨(p.1 + 1) % m, Nat.mod_lt _ hm_pos⟩} := by
    intro p
    ext x
    constructor
    · rintro ⟨hx, hxV⟩
      rw [show e p = (fun t : ℝ => (φ (Circle.exp t)).1) '' Icc (α p) (αNext p) from
        circleArc_eq_image_Icc φ (hα_lt_next p)] at hx
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hx
      rcases eq_or_lt_of_le ht1 with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht2 with rfl | hlt2
        · exact Or.inr (hv_next_eq p)
        · exact absurd hxV (Set.disjoint_left.mp (hopen_disj p) ⟨t, ⟨hlt1, hlt2⟩, rfl⟩)
    · rintro (rfl | rfl)
      · exact ⟨by rw [show e p = _ from circleArc_eq_image_Icc φ (hα_lt_next p)]; exact ⟨α p, left_mem_Icc.mpr (hα_lt_next p).le, rfl⟩, (hv_mem p).2⟩
      · exact ⟨by rw [show e p = _ from circleArc_eq_image_Icc φ (hα_lt_next p), ← hv_next_eq p]; exact ⟨αNext p, right_mem_Icc.mpr (hα_lt_next p).le, rfl⟩, (hv_mem _).2⟩
  have he_inj : Function.Injective e := by
    intro p q heq
    by_contra hne
    obtain ⟨t, ht1, ht2⟩ := nonempty_Ioo.mpr (hα_lt_next p)
    have hx_in_ep : (φ (Circle.exp t)).1 ∈ e p := by
      rw [show e p = _ from circleArc_eq_image_Icc φ (hα_lt_next p)]
      exact ⟨t, ⟨ht1.le, ht2.le⟩, rfl⟩
    have hx_in_eq : (φ (Circle.exp t)).1 ∈ e q := heq ▸ hx_in_ep
    rw [show e q = _ from circleArc_eq_image_Icc φ (hα_lt_next q)] at hx_in_eq
    obtain ⟨s, ⟨hs1, hs2⟩, hst⟩ := hx_in_eq
    have ht_Ico : t ∈ Ico θ₀ (θ₀ + 2 * Real.pi) :=
      ⟨(hα_Ico p).1.trans ht1.le, by
        dsimp only [αNext] at ht2; split_ifs at ht2 with h
        · exact ht2.trans (hα_Ico _).2
        · exact ht2⟩
    have hs_lt : s < θ₀ + 2 * Real.pi := by
      by_contra hge
      have htop : s = θ₀ + 2 * Real.pi := by
        have hle : αNext q ≤ θ₀ + 2 * Real.pi := by
          dsimp only [αNext]; split_ifs with h
          · exact (hα_Ico _).2.le
          · exact le_rfl
        wr_linarith
      subst htop
      have hpt : (φ (Circle.exp t)).1 = v ⟨0, hm_pos⟩ := by
        rw [← hst]; dsimp only [v]; rw [hα0, Circle.exp_add, Circle.exp_two_pi, mul_one]
      have hVmem : (φ (Circle.exp t)).1 ∈ V := by rw [hpt]; exact (hv_mem ⟨0, hm_pos⟩).2
      exact Set.disjoint_left.mp (hopen_disj p) ⟨t, ⟨ht1, ht2⟩, rfl⟩ hVmem
    have hs_Ico : s ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := ⟨(hα_Ico q).1.trans hs1, hs_lt⟩
    have hteq : s = t := circle_exp_injOn_Ico (a := θ₀) hs_Ico ht_Ico (φ.injective (Subtype.ext hst))
    subst hteq
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hp1 : p.1 + 1 < m := by wr_omega
      have hle : αNext p ≤ α q := by
        simp only [αNext, hp1, ↓reduceDIte]
        exact hα_mono.monotone (Fin.mk_le_mk.mpr (by wr_omega))
      wr_linarith
    · have hq1 : q.1 + 1 < m := by wr_omega
      have hle : αNext q ≤ α p := by
        simp only [αNext, hq1, ↓reduceDIte]
        exact hα_mono.monotone (Fin.mk_le_mk.mpr (by wr_omega))
      wr_linarith
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by wr_omega
    let p0 : Fin m := ⟨0, hm_pos⟩
    let p1 : Fin m := ⟨1, by wr_omega⟩
    have he_same : e p0 ∩ V = e p1 ∩ V := by
      rw [he_ends p0, he_ends p1]
      have h0 : (⟨(0 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = p1 := Fin.ext (by simp [p1, hm2])
      have h1 : (⟨(1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = p0 := Fin.ext (by simp [p0, hm2])
      change ({v p0, v ⟨(0 + 1) % m, Nat.mod_lt _ hm_pos⟩} : Set X) =
        {v p1, v ⟨(1 + 1) % m, Nat.mod_lt _ hm_pos⟩}
      rw [h0, h1, pair_comm]
    have heq := hsimple _ (he_mem p0) _ (he_mem p1) he_same
    have := he_inj heq
    have : p0.1 = p1.1 := congrArg Fin.val this
    simp [p0, p1] at this
  have he_surj : ∀ f ∈ E, f ⊆ discBd Φ → ∃ p : Fin m, e p = f := by
    intro f hf hfbd
    obtain ⟨x, hxf, hxV⟩ := dis_exists_inner hd hf
    have hxb : x ∈ discBd Φ := hfbd hxf
    let z : Circle := φ.symm ⟨x, hxb⟩
    let t : ℝ := toIcoMod h2pi θ₀ (Complex.arg (z : ℂ))
    have ht_Ico : t ∈ Ico θ₀ (θ₀ + 2 * Real.pi) := toIcoMod_mem_Ico h2pi θ₀ _
    have ht_pt : (φ (Circle.exp t)).1 = x := by
      have hexp : Circle.exp t = z := by
        rw [← Circle.exp_arg z]
        refine Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi θ₀ (Complex.arg (z : ℂ)), ?_⟩
        have hdiv := toIcoMod_add_toIcoDiv_mul h2pi θ₀ (Complex.arg (z : ℂ))
        dsimp only [t]; push_cast; wr_linarith
      rw [hexp]; simp [z]
    -- Find largest `p` with `α p ≤ t`.
    have hex_le : ∃ p : Fin m, α p ≤ t := ⟨⟨0, hm_pos⟩, hα0.symm ▸ ht_Ico.1⟩
    let S_le : Finset (Fin m) := Finset.univ.filter (fun p => α p ≤ t)
    have hS_ne : S_le.Nonempty := by
      obtain ⟨p, hp⟩ := hex_le
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    let p := S_le.max' hS_ne
    have hp_le : α p ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_le hS_ne)).2
    have ht_le_next : t ≤ αNext p := by
      dsimp only [αNext]
      split_ifs with h
      · by_contra hgt
        push Not at hgt
        have hmem : (⟨p.1 + 1, h⟩ : Fin m) ∈ S_le :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle := Finset.le_max' S_le ⟨p.1 + 1, h⟩ hmem
        have : p.1 + 1 ≤ p.1 := hle
        wr_omega
      · exact ht_Ico.2.le
    have hxe : x ∈ e p := by
      rw [show e p = _ from circleArc_eq_image_Icc φ (hα_lt_next p)]
      exact ⟨t, ⟨hp_le, ht_le_next⟩, ht_pt⟩
    refine ⟨p, ?_⟩
    by_contra hne
    exact hxV (hd.graph.disj _ (he_mem p) _ hf hne ⟨hxe, hxf⟩)
  exact ⟨{
    m := m
    hm := hm_ge3
    α := α
    hmono := hα_mono
    hspan := fun p => by rw [hα0]; exact (hα_Ico p).2
    v := v
    hv_eq := fun _ => rfl
    hv_mem := hv_mem
    hv_surj := hv_surj
    hv_inj := hv_inj
    e := e
    he_mem := he_mem
    he_sub := he_sub
    he_ends := he_ends
    he_surj := he_surj
    he_inj := he_inj
  }, by dsimp only [v]; rw [hα0, hθ₀_pt]⟩

/-! ## 3. Constructing the closed flag map of a simple dissection -/

public section

/-- A flag of the dissection `(V, E, 𝓕)`: a triple `(v, e, Φ)` with `v ∈ e` and `e ⊆ discBd Φ`. -/
abbrev DFlag (V : Set X) (E 𝓕 : Set (Set X)) : Type :=
  {t : V × E × 𝓕 // t.1.1 ∈ t.2.1.1 ∧ t.2.1.1 ⊆ discBd t.2.2.1}

/-- The closed combinatorial map of a simple dissection `(V, E, 𝓕)` of a closed connected surface
`X ≃ₜ SurfaceModel a b 0`, together with the bijection between its flags and `DFlag V E 𝓕` and its
vertex/edge/face orbit characterizations. -/
structure DissectionMapData (X : Type) [TopologicalSpace X] [T2Space X]
    (V : Set X) (E 𝓕 : Set (Set X)) (a b : ℕ) where
  map : Map
  equiv : Fin map.F ≃ DFlag V E 𝓕
  isClosed : map.IsClosed
  eulerChar_eq : map.eulerChar = 2 - (2 * (a : ℤ) + b)
  deg_ge_two : ∀ x : Fin map.F, map.t1 x ≠ map.t2 x
  t0_edge : ∀ x, (equiv (map.t0 x)).1.2.1 = (equiv x).1.2.1
  t0_face : ∀ x, (equiv (map.t0 x)).1.2.2 = (equiv x).1.2.2
  t1_vert : ∀ x, (equiv (map.t1 x)).1.1 = (equiv x).1.1
  t1_face : ∀ x, (equiv (map.t1 x)).1.2.2 = (equiv x).1.2.2
  t2_vert : ∀ x, (equiv (map.t2 x)).1.1 = (equiv x).1.1
  t2_edge : ∀ x, (equiv (map.t2 x)).1.2.1 = (equiv x).1.2.1
  sameVertex_iff : ∀ x y : Fin map.F, map.SameVertex x y ↔ (equiv x).1.1 = (equiv y).1.1
  sameEdge_iff : ∀ x y : Fin map.F, map.SameEdge x y ↔ (equiv x).1.2.1 = (equiv y).1.2.1
  sameFace_iff : ∀ x y : Fin map.F, map.SameFace x y ↔ (equiv x).1.2.2 = (equiv y).1.2.2

/-- **Main dissection-to-map theorem:** Every simple dissection `(V, E, 𝓕)` (`V ⊆ ⋃₀ E`, no parallel
edges) of a closed connected surface `X ≃ₜ SurfaceModel a b 0` induces a `DissectionMapData`. -/
theorem exists_dissectionMapData (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E)
    (hsimple : ∀ e ∈ E, ∀ f ∈ E, e ∩ V = f ∩ V → e = f)
    (hT : IsClosedSurface X) [ConnectedSpace X] {a b : ℕ} (e_surf : X ≃ₜ SurfaceModel a b 0) :
    Nonempty (DissectionMapData X V E 𝓕 a b) := by
  classical
  have : Fintype V := hd.graph.fin.fintype
  have : Fintype E := hd.graph.fine.fintype
  have : Fintype 𝓕 := hd.fin.fintype
  have : Fintype (DFlag V E 𝓕) := Subtype.fintype _
  -- Helper: unique other element of a 2-element set.
  have hswap2 : ∀ {α : Type} {S : Set α} {x : α}, S.ncard = 2 → x ∈ S →
      ∃! y : α, y ∈ S ∧ y ≠ x := by
    intro α S x h2 hx
    obtain ⟨u, w, huw, hS⟩ := ncard_eq_two.mp h2
    rw [hS] at hx ⊢
    rcases hx with rfl | rfl
    · refine ⟨w, ⟨Or.inr rfl, huw.symm⟩, ?_⟩
      rintro y ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · rfl
    · refine ⟨u, ⟨Or.inl rfl, huw⟩, ?_⟩
      rintro y ⟨rfl | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
  -- Choose a `FaceCycle` for every face `Φ ∈ 𝓕`.
  have hcyc_ex : ∀ Φ : 𝓕, ∃ (φ : Circle ≃ₜ discBd Φ.1), Nonempty (FaceCycle V E Φ.1 φ) := by
    intro Φ
    obtain ⟨φ⟩ := (hd.disc Φ.1 Φ.2).isOArc_discBd
    obtain ⟨v₀, _, hv₀, _, _⟩ := hd.two_vertices Φ.2
    obtain ⟨C, _⟩ := exists_faceCycle hd hV hsimple Φ.2 φ v₀ hv₀
    exact ⟨φ, ⟨C⟩⟩
  choose φF hCF using hcyc_ex
  let CF : ∀ Φ : 𝓕, FaceCycle V E Φ.1 (φF Φ) := fun Φ => Classical.choice (hCF Φ)
  -- For any flag `(v, e, Φ)`, there are exactly 2 edges of `discBd Φ` at `v`.
  have htwo_edges : ∀ (Φ : 𝓕) (v : V), v.1 ∈ Φ.1 →
      {e : Set X | e ∈ E ∧ v.1 ∈ e ∧ e ⊆ discBd Φ.1}.ncard = 2 := by
    intro Φ v hvΦ
    let C := CF Φ
    have hCm : 3 ≤ C.m := C.hm
    obtain ⟨p, hp⟩ := C.hv_surj v.1 ⟨hvΦ, v.2⟩
    let prev : Fin C.m := ⟨(p.1 + C.m - 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩
    have hprev_next : (⟨(prev.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩ : Fin C.m) = p := by
      apply Fin.ext
      dsimp only [prev]
      by_cases hp0 : p.1 = 0
      · have h1 : (0 + C.m - 1) % C.m = C.m - 1 := by
          simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by wr_omega)
        rw [hp0, h1, show C.m - 1 + 1 = C.m by wr_omega, Nat.mod_self]
      · have h1 : (p.1 + C.m - 1) % C.m = p.1 - 1 := by
          have : p.1 + C.m - 1 = (p.1 - 1) + C.m := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1, show p.1 - 1 + 1 = p.1 by wr_omega, Nat.mod_eq_of_lt p.2]
    have hne : C.e p ≠ C.e prev := by
      intro h
      have hidx := C.he_inj h
      have hval : p.1 = (p.1 + C.m - 1) % C.m := congrArg Fin.val hidx
      by_cases hp0 : p.1 = 0
      · rw [hp0, Nat.mod_eq_of_lt (by wr_omega)] at hval; wr_omega
      · have h1 : (p.1 + C.m - 1) % C.m = p.1 - 1 := by
          have : p.1 + C.m - 1 = (p.1 - 1) + C.m := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1] at hval; wr_omega
    have hset : {e : Set X | e ∈ E ∧ v.1 ∈ e ∧ e ⊆ discBd Φ.1} = {C.e p, C.e prev} := by
      ext f
      constructor
      · rintro ⟨hfE, hvf, hfbd⟩
        obtain ⟨q, rfl⟩ := C.he_surj f hfE hfbd
        have hq : v.1 ∈ C.e q ∩ V := ⟨hvf, v.2⟩
        rw [C.he_ends q, ← hp] at hq
        rcases hq with h1 | h1
        · left; exact congrArg C.e (C.hv_inj h1).symm
        · right
          have h2 : p = ⟨(q.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩ := C.hv_inj h1
          have hqp : q = prev := by
            apply Fin.ext
            have hval : p.1 = (q.1 + 1) % C.m := congrArg Fin.val h2
            dsimp only [prev]
            by_cases hq1 : q.1 + 1 < C.m
            · rw [Nat.mod_eq_of_lt hq1] at hval
              have : p.1 + C.m - 1 = q.1 + C.m := by wr_omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
            · have hqm : q.1 + 1 = C.m := by wr_omega
              rw [hqm, Nat.mod_self] at hval
              rw [hval, show 0 + C.m - 1 = q.1 by wr_omega, Nat.mod_eq_of_lt q.2]
          rw [hqp]; rfl
      · rintro (rfl | rfl)
        · refine ⟨C.he_mem p, ?_, C.he_sub p⟩
          have : v.1 ∈ C.e p ∩ V := by rw [C.he_ends p, ← hp]; exact Or.inl rfl
          exact this.1
        · refine ⟨C.he_mem prev, ?_, C.he_sub prev⟩
          have : v.1 ∈ C.e prev ∩ V := by rw [C.he_ends prev, hprev_next, ← hp]; exact Or.inr rfl
          exact this.1
    rw [hset, ncard_pair hne]
  -- Define `t0, t1, t2` on `DFlag V E 𝓕`.
  have htwo_ends : ∀ e : E, (e.1 ∩ V).ncard = 2 := fun e => by
    obtain ⟨u, w, huw, _, hi⟩ := hd.graph.edge e.1 e.2
    rw [hi, ncard_pair huw]
  let swap0 : DFlag V E 𝓕 → DFlag V E 𝓕 := fun f =>
    let h := hswap2 (α := X) (htwo_ends f.1.2.1) (show f.1.1.1 ∈ f.1.2.1.1 ∩ V from ⟨f.2.1, f.1.1.2⟩)
    ⟨(⟨h.choose, h.choose_spec.1.1.2⟩, f.1.2.1, f.1.2.2), h.choose_spec.1.1.1, f.2.2⟩
  let swap1 : DFlag V E 𝓕 → DFlag V E 𝓕 := fun f =>
    let hvΦ : f.1.1.1 ∈ f.1.2.2.1 := discBd_subset _ (f.2.2 f.2.1)
    let h := hswap2 (α := Set X) (htwo_edges f.1.2.2 f.1.1 hvΦ) (show f.1.2.1.1 ∈ {e : Set X | e ∈ E ∧ f.1.1.1 ∈ e ∧ e ⊆ discBd f.1.2.2.1} from ⟨f.1.2.1.2, f.2.1, f.2.2⟩)
    ⟨(f.1.1, ⟨h.choose, h.choose_spec.1.1.1⟩, f.1.2.2), h.choose_spec.1.1.2.1, h.choose_spec.1.1.2.2⟩
  let swap2 : DFlag V E 𝓕 → DFlag V E 𝓕 := fun f =>
    let h := hswap2 (α := Set X) (dis_two_faces hd hT f.1.2.1.2) (show f.1.2.2.1 ∈ {Φ : Set X | Φ ∈ 𝓕 ∧ f.1.2.1.1 ⊆ discBd Φ} from ⟨f.1.2.2.2, f.2.2⟩)
    ⟨(f.1.1, f.1.2.1, ⟨h.choose, h.choose_spec.1.1.1⟩), f.2.1, h.choose_spec.1.1.2⟩
  -- Uniqueness characterizations of `swap0, swap1, swap2`.
  have hswap0_eq : ∀ f g : DFlag V E 𝓕,
      g.1.2.1 = f.1.2.1 → g.1.2.2 = f.1.2.2 → g.1.1 ≠ f.1.1 → swap0 f = g := by
    intro f g he hf hv
    let h := hswap2 (htwo_ends f.1.2.1) ⟨f.2.1, f.1.1.2⟩
    have hg_mem : g.1.1.1 ∈ f.1.2.1.1 ∩ V ∧ g.1.1.1 ≠ f.1.1.1 :=
      ⟨⟨he ▸ g.2.1, g.1.1.2⟩, fun h1 => hv (Subtype.ext h1)⟩
    have hch : g.1.1.1 = h.choose := h.choose_spec.2 g.1.1.1 hg_mem
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hch.symm) (Prod.ext he.symm hf.symm)
  have hswap1_eq : ∀ f g : DFlag V E 𝓕,
      g.1.1 = f.1.1 → g.1.2.2 = f.1.2.2 → g.1.2.1 ≠ f.1.2.1 → swap1 f = g := by
    intro f g hv hf he
    let hvΦ : f.1.1.1 ∈ f.1.2.2.1 := discBd_subset _ (f.2.2 f.2.1)
    let h := hswap2 (htwo_edges f.1.2.2 f.1.1 hvΦ) ⟨f.1.2.1.2, f.2.1, f.2.2⟩
    have hg_mem : (g.1.2.1.1 ∈ E ∧ f.1.1.1 ∈ g.1.2.1.1 ∧ g.1.2.1.1 ⊆ discBd f.1.2.2.1) ∧
        g.1.2.1.1 ≠ f.1.2.1.1 :=
      ⟨⟨g.1.2.1.2, hv ▸ g.2.1, hf ▸ g.2.2⟩, fun h1 => he (Subtype.ext h1)⟩
    have hch : g.1.2.1.1 = h.choose := h.choose_spec.2 g.1.2.1.1 hg_mem
    apply Subtype.ext
    refine Prod.ext hv.symm (Prod.ext (Subtype.ext hch.symm) hf.symm)
  have hswap2_eq : ∀ f g : DFlag V E 𝓕,
      g.1.1 = f.1.1 → g.1.2.1 = f.1.2.1 → g.1.2.2 ≠ f.1.2.2 → swap2 f = g := by
    intro f g hv he hf
    let h := hswap2 (dis_two_faces hd hT f.1.2.1.2) ⟨f.1.2.2.2, f.2.2⟩
    have hg_mem : (g.1.2.2.1 ∈ 𝓕 ∧ f.1.2.1.1 ⊆ discBd g.1.2.2.1) ∧ g.1.2.2.1 ≠ f.1.2.2.1 :=
      ⟨⟨g.1.2.2.2, he ▸ g.2.2⟩, fun h1 => hf (Subtype.ext h1)⟩
    have hch : g.1.2.2.1 = h.choose := h.choose_spec.2 g.1.2.2.1 hg_mem
    apply Subtype.ext
    refine Prod.ext hv.symm (Prod.ext he.symm (Subtype.ext hch.symm))
  have hswap0_ne : ∀ f, (swap0 f).1.1 ≠ f.1.1 := fun f h =>
    (hswap2 (htwo_ends f.1.2.1) ⟨f.2.1, f.1.1.2⟩).choose_spec.1.2 (congrArg Subtype.val h)
  have hswap1_ne : ∀ f, (swap1 f).1.2.1 ≠ f.1.2.1 := fun f h =>
    (hswap2 (htwo_edges f.1.2.2 f.1.1 (discBd_subset _ (f.2.2 f.2.1)))
      ⟨f.1.2.1.2, f.2.1, f.2.2⟩).choose_spec.1.2 (congrArg Subtype.val h)
  have hswap2_ne : ∀ f, (swap2 f).1.2.2 ≠ f.1.2.2 := fun f h =>
    (hswap2 (dis_two_faces hd hT f.1.2.1.2) ⟨f.1.2.2.2, f.2.2⟩).choose_spec.1.2
      (congrArg Subtype.val h)
  have hswap0_invol : ∀ f, swap0 (swap0 f) = f := fun f =>
    hswap0_eq (swap0 f) f rfl rfl (hswap0_ne f).symm
  have hswap1_invol : ∀ f, swap1 (swap1 f) = f := fun f =>
    hswap1_eq (swap1 f) f rfl rfl (hswap1_ne f).symm
  have hswap2_invol : ∀ f, swap2 (swap2 f) = f := fun f =>
    hswap2_eq (swap2 f) f rfl rfl (hswap2_ne f).symm
  have hswap02 : ∀ f, swap0 (swap2 f) = swap2 (swap0 f) := fun f =>
    hswap0_eq (swap2 f) (swap2 (swap0 f)) rfl rfl (hswap0_ne f)
  -- Build `M : Map` via `eqv := Fintype.equivFin (DFlag V E 𝓕)`.
  let eqv : Fin (Fintype.card (DFlag V E 𝓕)) ≃ DFlag V E 𝓕 := (Fintype.equivFin (DFlag V E 𝓕)).symm
  let M : Map :=
    { F := Fintype.card (DFlag V E 𝓕)
      t0 := fun i => eqv.symm (swap0 (eqv i))
      t1 := fun i => eqv.symm (swap1 (eqv i))
      t2 := fun i => eqv.symm (swap2 (eqv i)) }
  -- Helper: every face `Φ` has all its flags connected by `M.fStep`.
  have hface_conn : ∀ x y : Fin M.F, (eqv x).1.2.2 = (eqv y).1.2.2 →
      Relation.EqvGen M.fStep x y := by
    intro x y hΦeq
    let Φ := (eqv x).1.2.2
    let C := CF Φ
    have hCm : 3 ≤ C.m := C.hm
    have hCvV : ∀ p : Fin C.m, C.v p ∈ V := fun p => (C.hv_mem p).2
    have hCve : ∀ p : Fin C.m, C.v p ∈ C.e p := fun p => by
      have : C.v p ∈ C.e p ∩ V := by rw [C.he_ends p]; exact Or.inl rfl
      exact this.1
    let mkFlag : ∀ p : Fin C.m, Fin M.F := fun p =>
      eqv.symm ⟨(⟨C.v p, hCvV p⟩, ⟨C.e p, C.he_mem p⟩, Φ), hCve p, C.he_sub p⟩
    have hstep_mk : ∀ p : Fin C.m,
        M.faceStep (mkFlag p) = mkFlag ⟨(p.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩ := by
      intro p
      let q : Fin C.m := ⟨(p.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩
      have hpq : p ≠ q := by
        intro h
        have hval : p.1 = (p.1 + 1) % C.m := congrArg Fin.val h
        by_cases h1 : p.1 + 1 < C.m
        · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
        · have : p.1 + 1 = C.m := by wr_omega
          rw [this, Nat.mod_self] at hval; wr_omega
      have hCqep : C.v q ∈ C.e p := by
        have : C.v q ∈ C.e p ∩ V := by rw [C.he_ends p]; exact Or.inr rfl
        exact this.1
      let mid : DFlag V E 𝓕 :=
        ⟨(⟨C.v q, hCvV q⟩, ⟨C.e p, C.he_mem p⟩, Φ), hCqep, C.he_sub p⟩
      have heqv_mk : ∀ r : Fin C.m, eqv (mkFlag r) =
          ⟨(⟨C.v r, hCvV r⟩, ⟨C.e r, C.he_mem r⟩, Φ), hCve r, C.he_sub r⟩ := fun r =>
        eqv.apply_symm_apply _
      have h0 : swap0 (eqv (mkFlag p)) = mid := by
        rw [heqv_mk p]
        exact hswap0_eq _ mid rfl rfl (fun h => hpq (C.hv_inj (congrArg Subtype.val h)).symm)
      have h1 : swap1 mid = eqv (mkFlag q) := by
        rw [heqv_mk q]
        exact hswap1_eq mid _ rfl rfl (fun h => hpq (C.he_inj (congrArg Subtype.val h)).symm)
      show eqv.symm (swap1 (eqv (eqv.symm (swap0 (eqv (mkFlag p)))))) = mkFlag q
      rw [Equiv.apply_symm_apply, h0, h1, Equiv.symm_apply_apply]
    have hmk_conn : ∀ p : Fin C.m, Relation.EqvGen M.fStep (mkFlag ⟨0, by wr_omega⟩) (mkFlag p) := by
      intro p
      have hiter : ∀ k (hk : k < C.m),
          M.faceStep^[k] (mkFlag ⟨0, by wr_omega⟩) = mkFlag ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          rw [Function.iterate_succ_apply', ih (by wr_omega), hstep_mk]
          congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hk]
      rw [← hiter p.1 p.2]
      exact Map.sameFace_iff_eqvGen.mp (M.sameFace_faceStep_iterate _ p.1)
    have hto_mk : ∀ z : Fin M.F, (eqv z).1.2.2 = Φ →
        ∃ p : Fin C.m, Relation.EqvGen M.fStep (mkFlag p) z := by
      intro z hzΦ
      obtain ⟨p, hp⟩ := C.he_surj (eqv z).1.2.1.1 (eqv z).1.2.1.2 (hzΦ ▸ (eqv z).2.2)
      have hv_in : (eqv z).1.1.1 ∈ C.e p ∩ V := ⟨hp ▸ (eqv z).2.1, (eqv z).1.1.2⟩
      rw [C.he_ends p] at hv_in
      rcases hv_in with hv1 | hv2
      · refine ⟨p, ?_⟩
        have hz_eq : z = mkFlag p := by
          apply eqv.injective
          rw [eqv.apply_symm_apply]
          exact Subtype.ext (Prod.ext (Subtype.ext hv1) (Prod.ext (Subtype.ext hp.symm) hzΦ))
        rw [hz_eq]; exact Relation.EqvGen.refl _
      · refine ⟨p, ?_⟩
        have ht0 : M.t0 (mkFlag p) = z := by
          apply eqv.injective
          dsimp only [M]; rw [eqv.apply_symm_apply]
          have hpq : (⟨(p.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩ : Fin C.m) ≠ p := by
            intro h
            have hval : (p.1 + 1) % C.m = p.1 := congrArg Fin.val h
            by_cases h1 : p.1 + 1 < C.m
            · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
            · have : p.1 + 1 = C.m := by wr_omega
              rw [this, Nat.mod_self] at hval; wr_omega
          exact hswap0_eq _ _ (by rw [eqv.apply_symm_apply]; exact Subtype.ext hp.symm)
            (by rw [eqv.apply_symm_apply]; exact hzΦ)
            (fun h => by
              rw [eqv.apply_symm_apply] at h
              exact hpq (C.hv_inj (hv2.symm.trans (congrArg Subtype.val h))))
        exact Relation.EqvGen.rel _ _ (Or.inl ht0.symm)
    obtain ⟨px, hpx⟩ := hto_mk x rfl
    obtain ⟨py, hpy⟩ := hto_mk y hΦeq.symm
    exact Relation.EqvGen.trans _ (mkFlag ⟨0, by wr_omega⟩) _
      (Relation.EqvGen.trans _ (mkFlag px) _ hpx.symm (hmk_conn px).symm)
      (Relation.EqvGen.trans _ (mkFlag py) _ (hmk_conn py) hpy)
  -- `SameFace` iff equal face.
  have hsameFace : ∀ x y : Fin M.F, M.SameFace x y ↔ (eqv x).1.2.2 = (eqv y).1.2.2 := by
    intro x y
    rw [Map.sameFace_iff_eqvGen]
    refine ⟨fun h => eqvGen_cls_eq (fun z => (eqv z).1.2.2) (fun a b hab => ?_) h, hface_conn x y⟩
    rcases hab with rfl | rfl <;> simp [M, swap0, swap1]
  -- `SameEdge` iff equal edge.
  have hsameEdge : ∀ x y : Fin M.F, M.SameEdge x y ↔ (eqv x).1.2.1 = (eqv y).1.2.1 := by
    intro x y
    rw [Map.sameEdge_iff_eqvGen]
    constructor
    · exact eqvGen_cls_eq (fun z => (eqv z).1.2.1) fun a b hab => by
        rcases hab with rfl | rfl <;> simp [M, swap0, swap2]
    · intro heEq
      have h1 : ∃ z : Fin M.F, Relation.EqvGen M.eStep x z ∧
          (eqv z).1.2.1 = (eqv y).1.2.1 ∧ (eqv z).1.2.2 = (eqv y).1.2.2 := by
        by_cases hf : (eqv x).1.2.2 = (eqv y).1.2.2
        · exact ⟨x, Relation.EqvGen.refl _, heEq, hf⟩
        · refine ⟨M.t2 x, Relation.EqvGen.rel _ _ (Or.inr rfl), by simp [M, swap2, heEq], ?_⟩
          have h2 := hswap2_eq (eqv x) ⟨((eqv x).1.1, (eqv x).1.2.1, (eqv y).1.2.2),
            (eqv x).2.1, heEq ▸ (eqv y).2.2⟩ rfl rfl (Ne.symm hf)
          dsimp only [M]; rw [eqv.apply_symm_apply, h2]
      obtain ⟨z, hxz, hze, hzf⟩ := h1
      by_cases hv : (eqv z).1.1 = (eqv y).1.1
      · have hzy : z = y := eqv.injective (Subtype.ext (Prod.ext hv (Prod.ext hze hzf)))
        exact hzy ▸ hxz
      · have ht0 : M.t0 z = y := by
          apply eqv.injective
          dsimp only [M]; rw [eqv.apply_symm_apply]
          exact hswap0_eq (eqv z) (eqv y) hze.symm hzf.symm (Ne.symm hv)
        exact Relation.EqvGen.trans _ z _ hxz (Relation.EqvGen.rel _ _ (Or.inl ht0.symm))
  -- `SameVertex` iff equal vertex (via `dis_link_conn`).
  have hsameVertex : ∀ x y : Fin M.F, M.SameVertex x y ↔ (eqv x).1.1 = (eqv y).1.1 := by
    intro x y
    rw [Map.sameVertex_iff_eqvGen]
    constructor
    · exact eqvGen_cls_eq (fun z => (eqv z).1.1) fun a b hab => by
        rcases hab with rfl | rfl <;> simp [M, swap1, swap2]
    · intro hvEq
      let w := (eqv x).1.1
      have hsame_face_v : ∀ a b : Fin M.F, (eqv a).1.1 = w → (eqv b).1.1 = w →
          (eqv a).1.2.2 = (eqv b).1.2.2 → Relation.EqvGen M.vStep a b := by
        intro a b ha hb hfab
        by_cases heab : (eqv a).1.2.1 = (eqv b).1.2.1
        · have : a = b := eqv.injective (Subtype.ext (Prod.ext (ha.trans hb.symm) (Prod.ext heab hfab)))
          rw [this]; exact Relation.EqvGen.refl _
        · have ht1 : M.t1 a = b := by
            apply eqv.injective
            dsimp only [M]; rw [eqv.apply_symm_apply]
            exact hswap1_eq (eqv a) (eqv b) (hb.trans ha.symm) hfab.symm (Ne.symm heab)
          exact Relation.EqvGen.rel _ _ (Or.inl ht1.symm)
      let 𝓐 : Set (Set X) :=
        {Φ ∈ 𝓕 | ∃ z : Fin M.F, (eqv z).1.2.2.1 = Φ ∧ Relation.EqvGen M.vStep x z}
      have hmem_y : (eqv y).1.2.2.1 ∈ 𝓐 := by
        refine dis_link_conn hd hV hT w.2 (fun _ (h : _ ∈ 𝓐) => h.1) ?_ ?_ ?_ (eqv y).1.2.2.2
          (by rw [show w.1 = (eqv y).1.1.1 from congrArg Subtype.val hvEq]; exact discBd_subset _ ((eqv y).2.2 (eqv y).2.1))
        · rintro Φ ⟨_, z, rfl, hxz⟩
          have hwz : (eqv z).1.1 = w := (eqvGen_cls_eq (fun u => (eqv u).1.1)
            (fun a b hab => by rcases hab with rfl | rfl <;> simp [M, swap1, swap2]) hxz).symm
          exact hwz ▸ discBd_subset _ ((eqv z).2.2 (eqv z).2.1)
        · intro e he hwe Φ ⟨hΦ, z, hzΦ, hxz⟩ Φ' hΦ' heΦ heΦ'
          have hwz : (eqv z).1.1 = w := (eqvGen_cls_eq (fun u => (eqv u).1.1)
            (fun a b hab => by rcases hab with rfl | rfl <;> simp [M, swap1, swap2]) hxz).symm
          let f₁ : Fin M.F := eqv.symm ⟨(w, ⟨e, he⟩, ⟨Φ, hΦ⟩), hwe, heΦ⟩
          let f₂ : Fin M.F := eqv.symm ⟨(w, ⟨e, he⟩, ⟨Φ', hΦ'⟩), hwe, heΦ'⟩
          have hz_f₁ : Relation.EqvGen M.vStep z f₁ :=
            hsame_face_v z f₁ hwz (by simp [f₁]) (Subtype.ext (by simp [f₁, hzΦ]))
          have hf₁_f₂ : Relation.EqvGen M.vStep f₁ f₂ := by
            by_cases hEq : Φ = Φ'
            · have : f₁ = f₂ := eqv.injective (by simp only [f₁, f₂, hEq])
              rw [this]; exact Relation.EqvGen.refl _
            · have ht2 : M.t2 f₁ = f₂ := by
                apply eqv.injective
                dsimp only [M]; rw [eqv.apply_symm_apply]
                exact hswap2_eq (eqv f₁) (eqv f₂) (by simp [f₁, f₂]) (by simp [f₁, f₂])
                  (fun h => by simp only [f₁, f₂, Equiv.apply_symm_apply] at h; exact hEq (congrArg Subtype.val h).symm)
              exact Relation.EqvGen.rel _ _ (Or.inr ht2.symm)
          exact ⟨hΦ', f₂, by simp [f₂], Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hxz hz_f₁) hf₁_f₂⟩
        · exact ⟨(eqv x).1.2.2.1, (eqv x).1.2.2.2, x, rfl, Relation.EqvGen.refl _⟩
      obtain ⟨_, z, hzΦ, hxz⟩ := hmem_y
      have hwz : (eqv z).1.1 = w := (eqvGen_cls_eq (fun u => (eqv u).1.1)
        (fun a b hab => by rcases hab with rfl | rfl <;> simp [M, swap1, swap2]) hxz).symm
      exact Relation.EqvGen.trans _ z _ hxz (hsame_face_v z y hwz hvEq.symm (Subtype.ext hzΦ))
  -- `M.IsClosed`.
  have hM_closed : M.IsClosed := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x₀⟩ : Nonempty X := inferInstance
      have hx₀ : x₀ ∈ ⋃₀ 𝓕 := hd.cover ▸ mem_univ x₀
      obtain ⟨Φ, hΦ, _⟩ := hx₀
      let C := CF ⟨Φ, hΦ⟩
      have hCm : 3 ≤ C.m := C.hm
      let f₀ : DFlag V E 𝓕 := ⟨(⟨C.v ⟨0, by wr_omega⟩, (C.hv_mem _).2⟩, ⟨C.e ⟨0, by wr_omega⟩, C.he_mem _⟩, ⟨Φ, hΦ⟩),
        by have : C.v ⟨0, by wr_omega⟩ ∈ C.e ⟨0, by wr_omega⟩ ∩ V := by rw [C.he_ends _]; exact Or.inl rfl
           exact this.1, C.he_sub _⟩
      exact Fintype.card_pos_iff.mpr ⟨f₀⟩
    · intro i
      exact ⟨eqv.injective (by simp [M, hswap0_invol]),
             eqv.injective (by simp [M, hswap1_invol]),
             eqv.injective (by simp [M, hswap2_invol])⟩
    · intro i
      refine ⟨fun h => hswap0_ne (eqv i) ?_, fun h => hswap1_ne (eqv i) ?_, fun h => hswap2_ne (eqv i) ?_⟩
      · have h1 := congrArg (fun f => (eqv f).1.1) h; simpa [M] using h1
      · have h1 := congrArg (fun f => (eqv f).1.2.1) h; simpa [M] using h1
      · have h1 := congrArg (fun f => (eqv f).1.2.2) h; simpa [M] using h1
    · intro i
      refine ⟨eqv.injective (by simp [M, hswap02]), fun h => ?_⟩
      have hv := congrArg (fun f => (eqv f).1.1) h
      simp only [M, Equiv.apply_symm_apply] at hv
      exact hswap0_ne (eqv i) hv
    · intro x y
      let 𝓐 : Set (Set X) :=
        {Φ ∈ 𝓕 | ∃ z : Fin M.F, (eqv z).1.2.2.1 = Φ ∧ Relation.EqvGen M.step x z}
      have hmem_y : (eqv y).1.2.2.1 ∈ 𝓐 := by
        have hEq := dis_dual_conn hd hV hT (𝓐 := 𝓐) (fun _ h => h.1) ?_
          ⟨(eqv x).1.2.2.1, (eqv x).1.2.2.2, x, rfl, Relation.EqvGen.refl _⟩
        · rw [hEq]; exact (eqv y).1.2.2.2
        · intro e he Φ ⟨hΦ, z, hzΦ, hxz⟩ Φ' hΦ' heΦ heΦ'
          obtain ⟨u, _, _, hl, hi⟩ := hd.graph.edge e he
          have huV : u ∈ V := (hi ▸ Or.inl rfl : u ∈ e ∩ V).2
          let f₁ : Fin M.F := eqv.symm ⟨(⟨u, huV⟩, ⟨e, he⟩, ⟨Φ, hΦ⟩), hl.left_mem, heΦ⟩
          let f₂ : Fin M.F := eqv.symm ⟨(⟨u, huV⟩, ⟨e, he⟩, ⟨Φ', hΦ'⟩), hl.left_mem, heΦ'⟩
          have hzf₁ : Relation.EqvGen M.step z f₁ :=
            (hface_conn z f₁ (Subtype.ext (by simp [f₁, hzΦ]))).mono
              fun _ _ h => h.elim Or.inl (fun h' => Or.inr (Or.inl h'))
          have hf₁f₂ : Relation.EqvGen M.step f₁ f₂ := by
            by_cases hEq : Φ = Φ'
            · have : f₁ = f₂ := eqv.injective (by simp only [f₁, f₂, hEq])
              rw [this]; exact Relation.EqvGen.refl _
            · have ht2 : M.t2 f₁ = f₂ := by
                apply eqv.injective
                dsimp only [M]; rw [eqv.apply_symm_apply]
                exact hswap2_eq (eqv f₁) (eqv f₂) (by simp [f₁, f₂]) (by simp [f₁, f₂])
                  (fun h => by simp only [f₁, f₂, Equiv.apply_symm_apply] at h; exact hEq (congrArg Subtype.val h).symm)
              exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ht2.symm))
          exact ⟨hΦ', f₂, by simp [f₂], Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hxz hzf₁) hf₁f₂⟩
      obtain ⟨_, z, hzΦ, hxz⟩ := hmem_y
      exact Relation.EqvGen.trans _ z _ hxz
        ((hface_conn z y (Subtype.ext hzΦ)).mono fun _ _ h => h.elim Or.inl (fun h' => Or.inr (Or.inl h')))
  -- Euler characteristic via exact V, E, 𝓕 classifiers.
  have heuler : M.eulerChar = 2 - (2 * (a : ℤ) + b) := by
    have hV_card : Nat.card (Quot M.vStep) = V.ncard := by
      rw [← Nat.card_coe_set_eq V]
      refine card_quot_eq_of_cls (fun i => (eqv i).1.1) ?_ ?_ ?_
      · intro v
        obtain ⟨e, he, hve⟩ := hV v.2
        have h2 := dis_two_faces hd hT he
        obtain ⟨Φ, hΦ, heΦ⟩ : ∃ Φ ∈ 𝓕, e ⊆ discBd Φ := by
          obtain ⟨Φ, _, _, hset⟩ := ncard_eq_two.mp h2
          have : Φ ∈ {Ψ ∈ 𝓕 | e ⊆ discBd Ψ} := hset ▸ Or.inl rfl
          exact ⟨Φ, this.1, this.2⟩
        exact ⟨eqv.symm ⟨(v, ⟨e, he⟩, ⟨Φ, hΦ⟩), hve, heΦ⟩, by simp⟩
      · intro i j hij; exact (hsameVertex i j).mp (Quot.sound hij)
      · intro i j hij; exact Map.sameVertex_iff_eqvGen.mp ((hsameVertex i j).mpr hij)
    have hE_card : Nat.card (Quot M.eStep) = E.ncard := by
      rw [← Nat.card_coe_set_eq E]
      refine card_quot_eq_of_cls (fun i => (eqv i).1.2.1) ?_ ?_ ?_
      · intro e
        obtain ⟨u, _, _, hl, hi⟩ := hd.graph.edge e.1 e.2
        have huV : u ∈ V := (hi ▸ Or.inl rfl : u ∈ e.1 ∩ V).2
        obtain ⟨Φ, _, _, hset⟩ := ncard_eq_two.mp (dis_two_faces hd hT e.2)
        have hΦ : Φ ∈ {Ψ ∈ 𝓕 | e.1 ⊆ discBd Ψ} := hset ▸ Or.inl rfl
        exact ⟨eqv.symm ⟨(⟨u, huV⟩, e, ⟨Φ, hΦ.1⟩), hl.left_mem, hΦ.2⟩, by simp⟩
      · intro i j hij; exact (hsameEdge i j).mp (Quot.sound hij)
      · intro i j hij; exact Map.sameEdge_iff_eqvGen.mp ((hsameEdge i j).mpr hij)
    have hF_card : Nat.card (Quot M.fStep) = 𝓕.ncard := by
      rw [← Nat.card_coe_set_eq 𝓕]
      refine card_quot_eq_of_cls (fun i => (eqv i).1.2.2) ?_ ?_ ?_
      · intro Φ
        let C := CF Φ
        have hCm : 3 ≤ C.m := C.hm
        exact ⟨eqv.symm ⟨(⟨C.v ⟨0, by wr_omega⟩, (C.hv_mem _).2⟩, ⟨C.e ⟨0, by wr_omega⟩, C.he_mem _⟩, Φ),
          by have : C.v ⟨0, by wr_omega⟩ ∈ C.e ⟨0, by wr_omega⟩ ∩ V := by rw [C.he_ends _]; exact Or.inl rfl
             exact this.1, C.he_sub _⟩, by simp⟩
      · intro i j hij; exact (hsameFace i j).mp (Quot.sound hij)
      · intro i j hij; exact Map.sameFace_iff_eqvGen.mp ((hsameFace i j).mpr hij)
    unfold Map.eulerChar
    rw [hV_card, hE_card, hF_card]
    exact dis_euler_model hd hV hsimple hT e_surf
  exact ⟨{
    map := M
    equiv := eqv
    isClosed := hM_closed
    eulerChar_eq := heuler
    deg_ge_two := fun i h => by
      have h1 := congrArg (fun f => (eqv f).1.2.1) h
      simp only [M, Equiv.apply_symm_apply] at h1
      exact hswap1_ne (eqv i) h1
    t0_edge := fun i => by simp [M, swap0]
    t0_face := fun i => by simp [M, swap0]
    t1_vert := fun i => by simp [M, swap1]
    t1_face := fun i => by simp [M, swap1]
    t2_vert := fun i => by simp [M, swap2]
    t2_edge := fun i => by simp [M, swap2]
    sameVertex_iff := hsameVertex
    sameEdge_iff := hsameEdge
    sameFace_iff := hsameFace
  }⟩

/-! ## 4. `NodeMap.AppearsAround` for a face boundary parameterized by `φ : Circle ≃ₜ discBd Φ` -/

/-- For any face `Φ ∈ 𝓕` with a homeomorphism `φ : Circle ≃ₜ discBd Φ`, any clockwise society vertex
list `ω` whose image under `ν` lies in `Φ ∩ V` and agrees with `φ` (`AgreesWithOArcHomeo`) appears
in cyclic order around `Φ` in the node map obtained by labeling vertices of `D.map` via
`lab : X → Option ℕ`. -/
theorem DissectionMapData.appearsAround_of_oArc
    {a b : ℕ} (D : DissectionMapData X V E 𝓕 a b)
    (hd : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E)
    (hsimple : ∀ e ∈ E, ∀ f ∈ E, e ∩ V = f ∩ V → e = f)
    (lab : X → Option ℕ)
    {Φ : 𝓕} (f₀ : Fin D.map.F) (hf₀ : (D.equiv f₀).1.2.2 = Φ)
    (φ : Circle ≃ₜ discBd Φ.1)
    {Ω : CyclicPerm ℕ} {ω : List ℕ}
    (hω_nodup : ω.Nodup) (hω_bar : {w | w ∈ ω} = Ω.bar)
    (hω_cw : Ω.IsClockwiseSeq ω)
    {ν : ℕ → X} (hν_inj : InjOn ν Ω.bar)
    (hν_mem : ∀ w ∈ Ω.bar, ν w ∈ Φ.1 ∩ V)
    (hν_lab : ∀ w ∈ Ω.bar, lab (ν w) = some w)
    (hag : AgreesWithOArcHomeo ν Ω (discBd Φ.1) φ) :
    (NodeMap.mk D.map (fun i => lab (D.equiv i).1.1.1)).AppearsAround f₀ ω := by
  classical
  let NM : NodeMap := ⟨D.map, fun i => lab (D.equiv i).1.1.1⟩
  by_cases hnil : ω.length = 0
  · refine ⟨f₀, D.map.sameFace_refl f₀, fun i => Fin.elim0 (hnil ▸ i),
      fun i => Fin.elim0 (hnil ▸ i), fun i => Fin.elim0 (hnil ▸ i), fun i => Fin.elim0 (hnil ▸ i)⟩
  have hlen_pos : 0 < ω.length := Nat.pos_of_ne_zero hnil
  have hmem_bar : ∀ j : Fin ω.length, ω[j] ∈ Ω.bar := fun j => hω_bar ▸ List.getElem_mem j.2
  -- Build a `FaceCycle` anchored at `v₀ := ν (ω[0])`.
  let v₀ := ν (ω[0]'hlen_pos)
  have hv₀ : v₀ ∈ Φ.1 ∩ V := hν_mem _ (hmem_bar ⟨0, hlen_pos⟩)
  obtain ⟨C, hCv0⟩ := exists_faceCycle hd hV hsimple Φ.2 φ v₀ hv₀
  have hCm : 3 ≤ C.m := C.hm
  -- Map each `p : Fin C.m` to the flag `(C.v p, C.e p, Φ)`.
  have hCvV : ∀ p : Fin C.m, C.v p ∈ V := fun p => (C.hv_mem p).2
  have hCve : ∀ p : Fin C.m, C.v p ∈ C.e p := fun p => by
    have : C.v p ∈ C.e p ∩ V := by rw [C.he_ends p]; exact Or.inl rfl
    exact this.1
  let mkFlag : Fin C.m → Fin D.map.F := fun p =>
    D.equiv.symm ⟨(⟨C.v p, hCvV p⟩, ⟨C.e p, C.he_mem p⟩, Φ), hCve p, C.he_sub p⟩
  have hstep_mk : ∀ p : Fin C.m,
      D.map.faceStep (mkFlag p) = mkFlag ⟨(p.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩ := by
    intro p
    let q : Fin C.m := ⟨(p.1 + 1) % C.m, Nat.mod_lt _ (by wr_omega)⟩
    have hpq : p ≠ q := by
      intro h
      have hval : p.1 = (p.1 + 1) % C.m := congrArg Fin.val h
      by_cases h1 : p.1 + 1 < C.m
      · rw [Nat.mod_eq_of_lt h1] at hval; wr_omega
      · have : p.1 + 1 = C.m := by wr_omega
        rw [this, Nat.mod_self] at hval; wr_omega
    -- `t0 (mkFlag p)` has vertex `C.v q`, edge `C.e p`, face `Φ`.
    have ht0_v : (D.equiv (D.map.t0 (mkFlag p))).1.1.1 = C.v q := by
      have he : (D.equiv (D.map.t0 (mkFlag p))).1.2.1 = ⟨C.e p, C.he_mem p⟩ := by
        rw [D.t0_edge]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]
      have hmem1 : (D.equiv (D.map.t0 (mkFlag p))).1.1.1 ∈ C.e p := by
        have h' := (D.equiv (D.map.t0 (mkFlag p))).2.1
        rw [he] at h'; exact h'
      have hmem : (D.equiv (D.map.t0 (mkFlag p))).1.1.1 ∈ C.e p ∩ V :=
        ⟨hmem1, (D.equiv _).1.1.2⟩
      rw [C.he_ends p] at hmem
      rcases hmem with h1 | h2
      · exfalso
        have hne : D.map.t0 (mkFlag p) ≠ mkFlag p := D.isClosed.t0_ne _
        apply hne
        exact D.equiv.injective (Subtype.ext (Prod.ext (Subtype.ext (by
          dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]; exact h1))
          (Prod.ext (by dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]; exact he) (by rw [D.t0_face]))))
      · exact h2
    -- `t1 (t0 (mkFlag p))` has vertex `C.v q`, edge `C.e q`, face `Φ`.
    have ht1_e : (D.equiv (D.map.faceStep (mkFlag p))).1.2.1.1 = C.e q := by
      have hv : (D.equiv (D.map.faceStep (mkFlag p))).1.1.1 = C.v q := by
        change (D.equiv (D.map.t1 (D.map.t0 (mkFlag p)))).1.1.1 = C.v q
        rw [D.t1_vert]; exact ht0_v
      have hf : (D.equiv (D.map.faceStep (mkFlag p))).1.2.2 = Φ := by
        change (D.equiv (D.map.t1 (D.map.t0 (mkFlag p)))).1.2.2 = Φ
        rw [D.t1_face, D.t0_face]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]
      obtain ⟨r, hr⟩ := C.he_surj _ (D.equiv _).1.2.1.2 (hf ▸ (D.equiv _).2.2)
      have hv_in : C.v q ∈ C.e r ∩ V := ⟨hr ▸ hv ▸ (D.equiv _).2.1, (C.hv_mem q).2⟩
      rw [C.he_ends r] at hv_in
      rcases hv_in with h1 | h2
      · rw [← hr, C.hv_inj h1]
      · exfalso
        have hrp : r = p := by
          have hidx := C.hv_inj h2
          have hval : (p.1 + 1) % C.m = (r.1 + 1) % C.m := congrArg Fin.val hidx
          apply Fin.ext
          by_cases hp1 : p.1 + 1 < C.m <;> by_cases hr1 : r.1 + 1 < C.m
          · rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hr1] at hval; wr_omega
          · have : r.1 + 1 = C.m := by wr_omega
            rw [Nat.mod_eq_of_lt hp1, this, Nat.mod_self] at hval; wr_omega
          · have : p.1 + 1 = C.m := by wr_omega
            rw [Nat.mod_eq_of_lt hr1, this, Nat.mod_self] at hval; wr_omega
          · have h1' : p.1 + 1 = C.m := by wr_omega
            have h2' : r.1 + 1 = C.m := by wr_omega
            wr_omega
        subst r
        have hne : D.map.t1 (D.map.t0 (mkFlag p)) ≠ D.map.t0 (mkFlag p) := D.isClosed.t1_ne _
        apply hne
        apply D.equiv.injective
        apply Subtype.ext
        refine Prod.ext (Subtype.ext (by rw [D.t1_vert])) (Prod.ext (Subtype.ext ?_) (by rw [D.t1_face]))
        rw [D.t0_edge]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]; exact hr.symm
    apply D.equiv.injective
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · change (D.equiv (D.map.t1 (D.map.t0 (mkFlag p)))).1.1.1 = (D.equiv (mkFlag q)).1.1.1
      rw [D.t1_vert, ht0_v]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]
    · change (D.equiv (D.map.faceStep (mkFlag p))).1.2.1.1 = (D.equiv (mkFlag q)).1.2.1.1
      rw [ht1_e]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply]
    · change (D.equiv (D.map.t1 (D.map.t0 (mkFlag p)))).1.2.2 = (D.equiv (mkFlag q)).1.2.2
      rw [D.t1_face, D.t0_face]; dsimp only [mkFlag]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hiter : ∀ k : ℕ, D.map.faceStep^[k] (mkFlag ⟨0, by wr_omega⟩) =
      mkFlag ⟨k % C.m, Nat.mod_lt _ (by wr_omega)⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep_mk]
      congr 1; apply Fin.ext; simp [Nat.add_mod]
  have hfaceLen : D.map.faceLength (mkFlag ⟨0, by wr_omega⟩) = C.m := by
    unfold Map.faceLength
    have hperCm : Function.IsPeriodicPt D.map.faceStep C.m (mkFlag ⟨0, by wr_omega⟩) := by
      change D.map.faceStep^[C.m] (mkFlag ⟨0, by wr_omega⟩) = mkFlag ⟨0, by wr_omega⟩
      rw [hiter C.m]; congr 1; apply Fin.ext; simp
    apply Nat.dvd_antisymm
    · exact hperCm.minimalPeriod_dvd
    · by_contra hndvd
      have hpos := D.isClosed.faceLength_pos (mkFlag ⟨0, by wr_omega⟩)
      unfold Map.faceLength at hpos
      have hle : Function.minimalPeriod D.map.faceStep (mkFlag ⟨0, by wr_omega⟩) ≤ C.m :=
        Nat.le_of_dvd (by wr_omega) hperCm.minimalPeriod_dvd
      have hlt : Function.minimalPeriod D.map.faceStep (mkFlag ⟨0, by wr_omega⟩) < C.m :=
        lt_of_le_of_ne hle (fun h => hndvd (by rw [h]))
      have hper : D.map.faceStep^[Function.minimalPeriod D.map.faceStep (mkFlag ⟨0, by wr_omega⟩)]
          (mkFlag ⟨0, by wr_omega⟩) = mkFlag ⟨0, by wr_omega⟩ := Function.iterate_minimalPeriod
      rw [hiter] at hper
      have hv_eq := congrArg (fun f => (D.equiv f).1.1.1) hper
      simp only [mkFlag, Equiv.apply_symm_apply] at hv_eq
      have hidx := congrArg Fin.val (C.hv_inj hv_eq)
      dsimp only at hidx
      rw [Nat.mod_eq_of_lt hlt] at hidx
      wr_omega
  -- Map each society vertex `ω[j]` to its unique index `pos j : Fin C.m`.
  choose posF hposF using fun j : Fin ω.length => C.hv_surj (ν ω[j]) (hν_mem _ (hmem_bar j))
  have hpos0 : posF ⟨0, hlen_pos⟩ = ⟨0, by wr_omega⟩ :=
    C.hv_inj ((hposF ⟨0, hlen_pos⟩).trans hCv0.symm)
  have hpos_inj : Function.Injective posF := fun i j hij => by
    have h1 : ν ω[i] = ν ω[j] := (hposF i).symm.trans (by rw [hij, hposF j])
    have h2 := hν_inj (hmem_bar i) (hmem_bar j) h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hω_nodup).mp h2)
  have hpos_mono : StrictMono (fun j : Fin ω.length => (posF j).1) := by
    intro i j hij
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, hlen_pos⟩ := Fin.ext hi0
      dsimp only
      rw [hi_eq, hpos0]
      have hne : posF j ≠ ⟨0, by wr_omega⟩ := fun h => by
        have := hpos_inj (h.trans hpos0.symm)
        have : j.1 = 0 := congrArg Fin.val this
        wr_omega
      have : (posF j).1 ≠ 0 := fun h => hne (Fin.ext h)
      wr_omega
    · have hcw3 : Ω.IsClockwise3 (ω[0]'hlen_pos) (ω[i.1]'i.2) (ω[j.1]'j.2) := by
        refine CyclicPerm.IsClockwiseSeq.of_isBoundedSubseq hω_cw (lo := 0) (hi := ω.length)
          ⟨Nat.zero_le _, fun k => match k with | 0 => 0 | 1 => i.1 | _ => j.1, ?_, ?_⟩
        · intro k hk
          have hk' : k < 3 := by simpa using hk
          rcases k with _ | _ | k
          · exact ⟨hlen_pos, Nat.zero_le _, hlen_pos, rfl⟩
          · exact ⟨i.2, Nat.zero_le _, i.2, rfl⟩
          · rcases k with _ | k
            · exact ⟨j.2, Nat.zero_le _, j.2, rfl⟩
            · wr_omega
        · intro a b hab hb
          have hb' : b < 3 := by simpa using hb
          rcases a with _ | _ | a <;> rcases b with _ | _ | b
          · wr_omega
          · exact Nat.pos_of_ne_zero hi0
          · rcases b with _ | b
            · exact lt_trans (Nat.pos_of_ne_zero hi0) hij
            · wr_omega
          · wr_omega
          · wr_omega
          · rcases b with _ | b
            · exact hij
            · wr_omega
          · wr_omega
          · wr_omega
          · wr_omega
      obtain ⟨s₀, s₁, s₂, h01, h12, h20, hs₀, hs₁, hs₂⟩ := hag.2 _ _ _ hcw3
      let t₀ := C.α ⟨0, by wr_omega⟩
      have hφ0 : Circle.exp t₀ = Circle.exp s₀ :=
        φ.injective (Subtype.ext ((C.hv_eq _).symm.trans (hCv0.trans hs₀.symm)))
      let s₁' := s₁ + (t₀ - s₀)
      let s₂' := s₂ + (t₀ - s₀)
      have hδ_exp : ∀ r : ℝ, Circle.exp (r + (t₀ - s₀)) = Circle.exp r := fun r => by
        rw [Circle.exp_add, Circle.exp_sub, hφ0, div_self', mul_one]
      have hs₁_Ico : s₁' ∈ Ico t₀ (t₀ + 2 * Real.pi) := ⟨by wr_linarith, by wr_linarith⟩
      have hs₂_Ico : s₂' ∈ Ico t₀ (t₀ + 2 * Real.pi) := ⟨by wr_linarith, by wr_linarith⟩
      have hαi_Ico : C.α (posF i) ∈ Ico t₀ (t₀ + 2 * Real.pi) :=
        ⟨C.hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), C.hspan _⟩
      have hαj_Ico : C.α (posF j) ∈ Ico t₀ (t₀ + 2 * Real.pi) :=
        ⟨C.hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), C.hspan _⟩
      have heq1 : C.α (posF i) = s₁' :=
        circle_exp_injOn_Ico (a := t₀) hαi_Ico hs₁_Ico
          (φ.injective (Subtype.ext ((C.hv_eq _).symm.trans
            ((hposF i).trans (hs₁.symm.trans (by rw [hδ_exp]))))))
      have heq2 : C.α (posF j) = s₂' :=
        circle_exp_injOn_Ico (a := t₀) hαj_Ico hs₂_Ico
          (φ.injective (Subtype.ext ((C.hv_eq _).symm.trans
            ((hposF j).trans (hs₂.symm.trans (by rw [hδ_exp]))))))
      have hlt_α : C.α (posF i) < C.α (posF j) := by wr_linarith
      exact C.hmono.lt_iff_lt.mp hlt_α
  refine ⟨mkFlag ⟨0, by wr_omega⟩, (D.sameFace_iff _ _).mpr (hf₀.trans (by
      dsimp only [mkFlag]; rw [Equiv.apply_symm_apply])),
    fun j => (posF j).1, hpos_mono, ?_, ?_⟩
  · intro j
    change (posF j).1 < D.map.faceLength (mkFlag ⟨0, by wr_omega⟩)
    rw [hfaceLen]; exact (posF j).2
  · intro j
    change lab (D.equiv (D.map.faceStep^[(posF j).1] (mkFlag ⟨0, by wr_omega⟩))).1.1.1 = some ω[j]
    rw [hiter]
    have hmod : (⟨(posF j).1 % C.m, Nat.mod_lt _ (by wr_omega)⟩ : Fin C.m) = posF j :=
      Fin.ext (Nat.mod_eq_of_lt (posF j).2)
    rw [hmod]
    dsimp only [mkFlag]
    rw [Equiv.apply_symm_apply]
    exact (congrArg lab (hposF j)).trans (hν_lab _ (hmem_bar j))

end

end DissectionLocal

end MinorDecomp
