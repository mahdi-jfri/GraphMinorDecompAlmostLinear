module

public import MinorDecomp.Lean.TangleUnbr
public import MinorDecomp.Lean.DownMultMath
public import MinorDecomp.Lean.SmallAdhesionTwo
import MinorDecomp.Lean.WellLinked
import MinorDecomp.Wram.FastArithHook

/-!
# Pure mathematics for the Section 13 algorithms (Korhonen, Main Lemma 4.7)

This file supplies the mathematical lemmas used by the Word-RAM programs of Korhonen, Section 13:

* **Hypergraph isomorphism** (`HGraphIso`): vertex-and-edge bijection between two `HGraph`s, with
  transfer lemmas for `edgeVerts`, `bd`, `lam`, `size`, `rank`, `IsNormal`, `multiplicity`,
  `IsMultViolator`, `IsWellLinked`, `IsTriWellLinked`, `IsUnbreakable`, `IsTangleUnbreakable`,
  `IsInternallyConnected`, `IsSemiInternallyConnected`, `IsSmallChip`, `IsBigChip`, and `IsChip`.
* **Small-vertex unbreakability** (`HGraph.isUnbreakable_of_card_verts_le`) and
  `HGraph.IsTriWellLinked.isWellLinked`.
* **Lemma 13.10 mathematics**: multiplicity-1-violators with a remaining copy are doubly
  tri-well-linked and keep all vertex sets `< k`; splitting by them leaves multiplicity at most `3`
  and preserves absence of smallchips and bigchips (using Lemma 13.9,
  `HGraph.no_chips_contractSet_of_isMultViolator_with_copy`).
* **Lemma 13.7 mathematics**: prechips (`HGraph.IsPreChip`), same-boundary prechips are equal or
  disjoint (`IsPreChip.eq_or_disjoint_of_bd_eq`), unions of same-boundary disjoint prechips with
  `s(k) ≤ |V| ≤ h(k)` are smallchips (`isSmallChip_of_preChip_union`), and properties of contracting
  a maximal disjoint family of smallchips.
* **Lemma 13.11 mathematics**: chiplets (`HGraph.IsChiplet`), vertex-count drop
  (`card_verts_contractSet`), and Claim 13.12 (`IsChiplet.step`).
* **Main Lemma 4.7 mathematics**: torsos have no multiplicity-1-violators of rank `≥ k` when `G`
  is normal with multiplicity `≤ 1` and internal adhesions `< k`, and each final torso is
  `(6 · h(k), k)`-unbreakable.
-/

@[expose] public section

namespace MinorDecomp

open Finset

namespace HGraph

/-! ## Hypergraph isomorphism and property transfer -/

/-- A vertex-and-edge isomorphism from `G` to `H`: `fV` is injective on `G.verts`, `fE` is
injective on `G.edges`, `H.edges = G.edges.image fE`, and `H.inc (fE e) = (G.inc e).image fV`
for all `e ∈ G.edges`. -/
structure HGraphIso {V₁ E₁ V₂ E₂ : Type*} [DecidableEq V₁] [DecidableEq E₁]
    [DecidableEq V₂] [DecidableEq E₂] (G : HGraph V₁ E₁) (H : HGraph V₂ E₂)
    (fV : V₁ → V₂) (fE : E₁ → E₂) : Prop where
  injV : Set.InjOn fV (G.verts : Set V₁)
  injE : Set.InjOn fE (G.edges : Set E₁)
  edges_eq : H.edges = G.edges.image fE
  inc_eq : ∀ e ∈ G.edges, H.inc (fE e) = (G.inc e).image fV

namespace HGraphIso

variable {V₁ E₁ V₂ E₂ : Type*} [DecidableEq V₁] [DecidableEq E₁]
  [DecidableEq V₂] [DecidableEq E₂]
variable {G : HGraph V₁ E₁} {H : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}

lemma comp {V₃ E₃ : Type*} [DecidableEq V₃] [DecidableEq E₃] {K : HGraph V₃ E₃}
    {gV : V₂ → V₃} {gE : E₂ → E₃}
    (φ : HGraphIso G H fV fE) (ψ : HGraphIso H K gV gE) :
    HGraphIso G K (gV ∘ fV) (gE ∘ fE) where
  injV := fun v₁ hv₁ v₂ hv₂ heq =>
    φ.injV hv₁ hv₂ (ψ.injV (by rw [HGraph.verts, φ.edges_eq]; exact mem_biUnion.mpr (by
      obtain ⟨e, he, hve⟩ := mem_verts.mp hv₁
      exact ⟨fE e, mem_image_of_mem _ he, by rw [φ.inc_eq e he]; exact mem_image_of_mem _ hve⟩))
      (by rw [HGraph.verts, φ.edges_eq]; exact mem_biUnion.mpr (by
      obtain ⟨e, he, hve⟩ := mem_verts.mp hv₂
      exact ⟨fE e, mem_image_of_mem _ he, by rw [φ.inc_eq e he]; exact mem_image_of_mem _ hve⟩)) heq)
  injE := fun e₁ he₁ e₂ he₂ heq =>
    φ.injE he₁ he₂ (ψ.injE (φ.edges_eq ▸ mem_image_of_mem fE he₁)
      (φ.edges_eq ▸ mem_image_of_mem fE he₂) heq)
  edges_eq := by rw [ψ.edges_eq, φ.edges_eq, Finset.image_image]
  inc_eq := fun e he => by
    simp only [Function.comp_apply]
    rw [ψ.inc_eq (fE e) (φ.edges_eq ▸ mem_image_of_mem fE he), φ.inc_eq e he, Finset.image_image]

lemma edgeVerts_eq (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.edgeVerts (A.image fE) = (G.edgeVerts A).image fV := by
  ext w
  simp only [mem_edgeVerts, mem_image]
  constructor
  · rintro ⟨e', ⟨e, he, rfl⟩, hw⟩
    rw [φ.inc_eq e (hA he), mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨fE e, ⟨e, he, rfl⟩, by rw [φ.inc_eq e (hA he)]; exact mem_image_of_mem fV hv⟩

lemma verts_eq (φ : HGraphIso G H fV fE) : H.verts = G.verts.image fV := by
  unfold verts
  rw [φ.edges_eq, φ.edgeVerts_eq Subset.rfl]

lemma card_verts_eq (φ : HGraphIso G H fV fE) : H.verts.card = G.verts.card := by
  rw [φ.verts_eq, card_image_of_injOn φ.injV]

lemma card_inc_eq (φ : HGraphIso G H fV fE) {e : E₁} (he : e ∈ G.edges) :
    (H.inc (fE e)).card = (G.inc e).card := by
  rw [φ.inc_eq e he, card_image_of_injOn (φ.injV.mono (coe_subset.mpr (G.inc_subset_verts he)))]

lemma card_edgeVerts_eq (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    (H.edgeVerts (A.image fE)).card = (G.edgeVerts A).card := by
  rw [φ.edgeVerts_eq hA, card_image_of_injOn (φ.injV.mono (coe_subset.mpr (G.edgeVerts_subset_verts hA)))]

lemma compl_eq (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.compl (A.image fE) = (G.compl A).image fE := by
  ext y
  simp only [mem_compl, φ.edges_eq, mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hnot⟩
    exact ⟨e, ⟨he, fun heA => hnot ⟨e, heA, rfl⟩⟩, rfl⟩
  · rintro ⟨e, ⟨he, heA⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro ⟨e', he', heq⟩
    exact heA (φ.injE (hA he') he heq ▸ he')

lemma bd_eq (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.bd (A.image fE) = (G.bd A).image fV := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  rw [H.bd_eq_inter hA', G.bd_eq_inter hA, φ.compl_eq hA, φ.edgeVerts_eq hA,
    φ.edgeVerts_eq (G.compl_subset A)]
  ext w
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hveq⟩⟩
    have hv12 : v₂ = v₁ := φ.injV (G.edgeVerts_subset_verts (G.compl_subset A) hv₂)
      (G.edgeVerts_subset_verts hA hv₁) hveq
    exact ⟨v₁, ⟨hv₁, hv12 ▸ hv₂⟩, rfl⟩
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    exact ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩

lemma lam_eq (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.lam (A.image fE) = G.lam A := by
  unfold lam
  rw [φ.bd_eq hA, card_image_of_injOn
    (φ.injV.mono (coe_subset.mpr ((G.bd_subset_edgeVerts hA).trans (G.edgeVerts_subset_verts hA))))]

lemma rank_eq (φ : HGraphIso G H fV fE) : H.rank = G.rank := by
  unfold rank
  rw [φ.edges_eq, Finset.sup_image]
  exact Finset.sup_congr rfl fun e he => φ.card_inc_eq he

lemma pull_subset (φ : HGraphIso G H fV fE) {B : Finset E₂} (hB : B ⊆ H.edges) :
    ∃ A ⊆ G.edges, A.image fE = B := by
  classical
  refine ⟨G.edges.filter (fun e => fE e ∈ B), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
  · intro hy
    have hy' := hB hy
    rw [φ.edges_eq, mem_image] at hy'
    obtain ⟨e, he, rfl⟩ := hy'
    exact ⟨e, ⟨he, hy⟩, rfl⟩

lemma image_disjoint_iff (φ : HGraphIso G H fV fE) {A₁ A₂ : Finset E₁}
    (h1 : A₁ ⊆ G.edges) (h2 : A₂ ⊆ G.edges) :
    Disjoint (A₁.image fE) (A₂.image fE) ↔ Disjoint A₁ A₂ := by
  constructor
  · intro hd
    rw [disjoint_left] at hd ⊢
    intro e he1 he2
    exact hd (mem_image_of_mem fE he1) (mem_image_of_mem fE he2)
  · intro hd
    rw [disjoint_left] at hd ⊢
    intro y hy1 hy2
    obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp hy1
    obtain ⟨e₂, he₂, heq⟩ := mem_image.mp hy2
    exact hd he₁ (φ.injE (h2 he₂) (h1 he₁) heq ▸ he₂)

lemma image_subset_image_iff (φ : HGraphIso G H fV fE) {A₁ A₂ : Finset E₁}
    (h1 : A₁ ⊆ G.edges) (h2 : A₂ ⊆ G.edges) :
    A₁.image fE ⊆ A₂.image fE ↔ A₁ ⊆ A₂ := by
  constructor
  · intro hsub e he
    have := hsub (mem_image_of_mem fE he)
    obtain ⟨e', he', heq⟩ := mem_image.mp this
    exact φ.injE (h2 he') (h1 he) heq ▸ he'
  · exact image_subset_image

lemma inc_eq_iff (φ : HGraphIso G H fV fE) {e₁ e₂ : E₁} (h1 : e₁ ∈ G.edges) (h2 : e₂ ∈ G.edges) :
    H.inc (fE e₁) = H.inc (fE e₂) ↔ G.inc e₁ = G.inc e₂ := by
  rw [φ.inc_eq e₁ h1, φ.inc_eq e₂ h2]
  constructor
  · intro heq
    ext v
    constructor
    · intro hv
      have : fV v ∈ (G.inc e₂).image fV := heq ▸ mem_image_of_mem fV hv
      obtain ⟨v', hv', hvv⟩ := mem_image.mp this
      exact φ.injV (G.inc_subset_verts h2 hv') (G.inc_subset_verts h1 hv) hvv ▸ hv'
    · intro hv
      have : fV v ∈ (G.inc e₁).image fV := heq.symm ▸ mem_image_of_mem fV hv
      obtain ⟨v', hv', hvv⟩ := mem_image.mp this
      exact φ.injV (G.inc_subset_verts h1 hv') (G.inc_subset_verts h2 hv) hvv ▸ hv'
  · intro heq; rw [heq]

lemma isNormal_iff (φ : HGraphIso G H fV fE) : H.IsNormal ↔ G.IsNormal := by
  have hcard_inc : ∀ v ∈ G.verts, (H.incEdges (fV v)).card = (G.incEdges v).card := by
    intro v hv
    have heq : H.incEdges (fV v) = (G.incEdges v).image fE := by
      ext y
      simp only [incEdges, mem_filter, mem_image, φ.edges_eq]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hvy⟩
        rw [φ.inc_eq e he, mem_image] at hvy
        obtain ⟨v', hv', hvv⟩ := hvy
        exact ⟨e, ⟨he, (φ.injV (G.inc_subset_verts he hv') hv hvv) ▸ hv'⟩, rfl⟩
      · rintro ⟨e, ⟨he, hve⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, by rw [φ.inc_eq e he]; exact mem_image_of_mem fV hve⟩
    rw [heq, card_image_of_injOn (φ.injE.mono (coe_subset.mpr (by unfold incEdges; exact filter_subset _ _)))]
  constructor
  · intro hH v hv
    rw [← hcard_inc v hv]
    exact hH (fV v) (φ.verts_eq ▸ mem_image_of_mem fV hv)
  · intro hG w hw
    rw [φ.verts_eq] at hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    rw [hcard_inc v hv]
    exact hG v hv

lemma multiplicity_eq (φ : HGraphIso G H fV fE) : H.multiplicity = G.multiplicity := by
  have hedge : ∀ e ∈ G.edges, H.edgeMult (fE e) = G.edgeMult e := by
    intro e he
    have heq : H.edges.filter (fun y => H.inc y = H.inc (fE e)) =
        (G.edges.filter (fun e' => G.inc e' = G.inc e)).image fE := by
      ext y
      simp only [mem_filter, mem_image, φ.edges_eq]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, hinc⟩
        exact ⟨e', ⟨he', (φ.inc_eq_iff he' he).mp hinc⟩, rfl⟩
      · rintro ⟨e', ⟨he', hinc⟩, rfl⟩
        exact ⟨⟨e', he', rfl⟩, (φ.inc_eq_iff he' he).mpr hinc⟩
    unfold edgeMult
    rw [heq, card_image_of_injOn (φ.injE.mono (coe_subset.mpr (filter_subset _ _)))]
  unfold multiplicity
  rw [φ.edges_eq, Finset.sup_image]
  exact Finset.sup_congr rfl fun e he => hedge e he

lemma isMultViolator_iff (φ : HGraphIso G H fV fE) {p : ℕ} {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsMultViolator p (A.image fE) ↔ G.IsMultViolator p A := by
  unfold IsMultViolator
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  rw [card_image_of_injOn (φ.injE.mono (coe_subset.mpr hA))]
  constructor
  · rintro ⟨_, hcard, hall⟩
    refine ⟨hA, hcard, fun e₁ h1 e₂ h2 => ?_⟩
    exact (φ.inc_eq_iff (hA h1) (hA h2)).mp
      (hall (fE e₁) (mem_image_of_mem fE h1) (fE e₂) (mem_image_of_mem fE h2))
  · rintro ⟨_, hcard, hall⟩
    refine ⟨hA', hcard, fun y₁ h1 y₂ h2 => ?_⟩
    obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp h1
    obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp h2
    exact (φ.inc_eq_iff (hA he₁) (hA he₂)).mpr (hall e₁ he₁ e₂ he₂)

lemma isWellLinked_iff (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsWellLinked (A.image fE) ↔ G.IsWellLinked A := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  constructor
  · intro hH B₁ B₂ hu hdisj
    have h1 : B₁ ⊆ G.edges := (hu ▸ subset_union_left).trans hA
    have h2 : B₂ ⊆ G.edges := (hu ▸ subset_union_right).trans hA
    have := hH (B₁.image fE) (B₂.image fE) (by rw [← image_union, hu])
      ((φ.image_disjoint_iff h1 h2).mpr hdisj)
    rwa [φ.lam_eq hA, φ.lam_eq h1, φ.lam_eq h2] at this
  · intro hG B₁' B₂' hu hdisj
    obtain ⟨B₁, hB₁, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_left).trans hA')
    obtain ⟨B₂, hB₂, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_right).trans hA')
    have hu1 : B₁ ∪ B₂ = A := by
      have : (B₁ ∪ B₂).image fE = A.image fE := by rw [image_union, hu]
      exact Subset.antisymm
        ((φ.image_subset_image_iff (union_subset hB₁ hB₂) hA).mp this.le)
        ((φ.image_subset_image_iff hA (union_subset hB₁ hB₂)).mp this.ge)
    have := hG B₁ B₂ hu1 ((φ.image_disjoint_iff hB₁ hB₂).mp hdisj)
    rwa [φ.lam_eq hA, φ.lam_eq hB₁, φ.lam_eq hB₂]

lemma isTriWellLinked_iff (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsTriWellLinked (A.image fE) ↔ G.IsTriWellLinked A := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  constructor
  · intro hH B₁ B₂ B₃ hu hd12 hd13 hd23
    have h1 : B₁ ⊆ G.edges := (hu ▸ subset_union_left.trans subset_union_left).trans hA
    have h2 : B₂ ⊆ G.edges := (hu ▸ subset_union_right.trans subset_union_left).trans hA
    have h3 : B₃ ⊆ G.edges := (hu ▸ subset_union_right).trans hA
    have := hH (B₁.image fE) (B₂.image fE) (B₃.image fE) (by rw [← image_union, ← image_union, hu])
      ((φ.image_disjoint_iff h1 h2).mpr hd12) ((φ.image_disjoint_iff h1 h3).mpr hd13)
      ((φ.image_disjoint_iff h2 h3).mpr hd23)
    rwa [φ.lam_eq hA, φ.lam_eq h1, φ.lam_eq h2, φ.lam_eq h3] at this
  · intro hG B₁' B₂' B₃' hu hd12 hd13 hd23
    obtain ⟨B₁, hB₁, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_left.trans subset_union_left).trans hA')
    obtain ⟨B₂, hB₂, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_right.trans subset_union_left).trans hA')
    obtain ⟨B₃, hB₃, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_right).trans hA')
    have h123 : B₁ ∪ B₂ ∪ B₃ ⊆ G.edges := union_subset (union_subset hB₁ hB₂) hB₃
    have hu1 : B₁ ∪ B₂ ∪ B₃ = A := by
      have : (B₁ ∪ B₂ ∪ B₃).image fE = A.image fE := by rw [image_union, image_union, hu]
      exact Subset.antisymm ((φ.image_subset_image_iff h123 hA).mp this.le)
        ((φ.image_subset_image_iff hA h123).mp this.ge)
    have := hG B₁ B₂ B₃ hu1 ((φ.image_disjoint_iff hB₁ hB₂).mp hd12)
      ((φ.image_disjoint_iff hB₁ hB₃).mp hd13) ((φ.image_disjoint_iff hB₂ hB₃).mp hd23)
    rwa [φ.lam_eq hA, φ.lam_eq hB₁, φ.lam_eq hB₂, φ.lam_eq hB₃]

lemma isDoublyTriWellLinked_iff (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsDoublyTriWellLinked (A.image fE) ↔ G.IsDoublyTriWellLinked A := by
  unfold IsDoublyTriWellLinked
  rw [φ.compl_eq hA, φ.isTriWellLinked_iff hA, φ.isTriWellLinked_iff (G.compl_subset A)]

lemma isTangleUnbreakable_iff (φ : HGraphIso G H fV fE) {k : ℕ} :
    H.IsTangleUnbreakable k ↔ G.IsTangleUnbreakable k := by
  -- Use an intermediate graph on `V₂` with edges `E₁` (`G` relabeled on vertices) and `relabel`.
  let M : HGraph V₂ E₁ := ⟨G.edges, fun e => (G.inc e).image fV⟩
  have hM_lam : ∀ A ⊆ G.edges, M.lam A = G.lam A := by
    intro A hA
    have hV : ∀ B ⊆ G.edges, M.edgeVerts B = (G.edgeVerts B).image fV := by
      intro B _; ext w; simp only [M, mem_edgeVerts, mem_image]
      constructor
      · rintro ⟨e, he, v, hv, rfl⟩; exact ⟨v, ⟨e, he, hv⟩, rfl⟩
      · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩; exact ⟨e, he, v, hv, rfl⟩
    have hbd : M.bd A = (G.bd A).image fV := by
      rw [M.bd_eq_inter hA, G.bd_eq_inter hA, hV A hA]
      have hc : M.compl A = G.compl A := rfl
      rw [hc, hV (G.compl A) (G.compl_subset A)]
      ext w; simp only [mem_inter, mem_image]
      constructor
      · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hveq⟩⟩
        exact ⟨v₁, ⟨hv₁, φ.injV (G.edgeVerts_subset_verts (G.compl_subset A) hv₂)
          (G.edgeVerts_subset_verts hA hv₁) hveq ▸ hv₂⟩, rfl⟩
      · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩; exact ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩
    unfold lam
    rw [hbd, card_image_of_injOn
      (φ.injV.mono (coe_subset.mpr ((G.bd_subset_edgeVerts hA).trans (G.edgeVerts_subset_verts hA))))]
  have hGM : G.IsTangleUnbreakable k ↔ M.IsTangleUnbreakable k := by
    have hT : ∀ {k' : ℕ} {𝒯 : Set (Finset E₁)}, G.IsTangle k' 𝒯 ↔ M.IsTangle k' 𝒯 := by
      intro k' 𝒯
      constructor <;> intro h <;> refine ⟨h.subset_edges, fun A hA => ?_, fun A hA hlam => ?_,
        h.no_cover, h.no_cosingleton⟩
      · rw [hM_lam A (h.subset_edges hA)]; exact h.order_lt hA
      · rw [hM_lam A hA] at hlam; exact h.orient hA hlam
      · rw [← hM_lam A (h.subset_edges hA)]; exact h.order_lt hA
      · rw [← hM_lam A hA] at hlam; exact h.orient hA hlam
    constructor
    · intro hG A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, ht1, ht2, h1, h2⟩
      rw [hM_lam A hA]
      exact hG A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, (hT.mpr ht1), (hT.mpr ht2), h1, h2⟩
    · intro hM A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, ht1, ht2, h1, h2⟩
      rw [← hM_lam A hA]
      exact hM A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, (hT.mp ht1), (hT.mp ht2), h1, h2⟩
  rw [hGM]
  constructor
  · intro hH A k₁ k₂ 𝒯₁ 𝒯₂ ⟨hA, ht1, ht2, h1, h2⟩
    have hM_H : HGraphIso M H id fE := ⟨fun _ _ _ _ h => h, φ.injE, φ.edges_eq,
      fun e he => by simpa [M] using φ.inc_eq e he⟩
    have hpush : ∀ {k' : ℕ} {𝒯 : Set (Finset E₁)}, M.IsTangle k' 𝒯 →
        H.IsTangle k' {B | ∃ A ∈ 𝒯, A.image fE = B} := fun {k'} {𝒯} ht => {
      subset_edges := by rintro B ⟨A, hA', rfl⟩; rw [φ.edges_eq]; exact image_subset_image (ht.subset_edges hA')
      order_lt := by
        rintro B ⟨A, hA', rfl⟩
        rw [hM_H.lam_eq (ht.subset_edges hA')]; exact ht.order_lt hA'
      orient := by
        intro B hB hlam
        obtain ⟨A, hA', rfl⟩ := hM_H.pull_subset hB
        rw [hM_H.lam_eq hA'] at hlam
        rcases ht.orient hA' hlam with h1' | h2'
        · exact Or.inl ⟨A, h1', rfl⟩
        · exact Or.inr ⟨M.compl A, h2', (hM_H.compl_eq hA').symm⟩
      no_cover := by
        rintro B₁ B₂ B₃ ⟨A₁, h1', rfl⟩ ⟨A₂, h2', rfl⟩ ⟨A₃, h3', rfl⟩ hcov
        have h123 : A₁ ∪ A₂ ∪ A₃ ⊆ M.edges :=
          union_subset (union_subset (ht.subset_edges h1') (ht.subset_edges h2')) (ht.subset_edges h3')
        have hcov' : A₁ ∪ A₂ ∪ A₃ = M.edges := by
          have : (A₁ ∪ A₂ ∪ A₃).image fE = M.edges.image fE := by
            rw [image_union, image_union, hcov, φ.edges_eq]
          exact Subset.antisymm h123 ((hM_H.image_subset_image_iff Subset.rfl h123).mp this.ge)
        exact ht.no_cover h1' h2' h3' hcov'
      no_cosingleton := by
        rintro y hy ⟨A, hA', hAe⟩
        rw [φ.edges_eq] at hy; obtain ⟨e, he, rfl⟩ := mem_image.mp hy
        have hAsub := ht.subset_edges hA'
        have heq : A = M.compl {e} := by
          have : A.image fE = (M.compl {e}).image fE := by
            rw [← hM_H.compl_eq (singleton_subset_iff.mpr he), image_singleton, hAe]
          exact Subset.antisymm
            ((hM_H.image_subset_image_iff hAsub (M.compl_subset _)).mp this.le)
            ((hM_H.image_subset_image_iff (M.compl_subset _) hAsub).mp this.ge)
        exact ht.no_cosingleton he (heq ▸ hA') }
    have := hH (A.image fE) k₁ k₂ _ _ ⟨by rw [φ.edges_eq]; exact image_subset_image hA,
      hpush ht1, hpush ht2, ⟨A, h1, rfl⟩, ⟨M.compl A, h2, (hM_H.compl_eq hA).symm⟩⟩
    rwa [hM_H.lam_eq hA] at this
  · exact IsTangleUnbreakable.relabel φ.injE φ.edges_eq (fun e he => φ.inc_eq e he)

lemma isInternallyConnected_iff (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsInternallyConnected (A.image fE) ↔ G.IsInternallyConnected A := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  constructor
  · rintro ⟨hne, hsplit⟩
    refine ⟨by obtain ⟨y, hy⟩ := hne; obtain ⟨e, he, _⟩ := mem_image.mp hy; exact ⟨e, he⟩,
      fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    have hB1 : B₁ ⊆ G.edges := (hu ▸ subset_union_left).trans hA
    have hB2 : B₂ ⊆ G.edges := (hu ▸ subset_union_right).trans hA
    exact hsplit (B₁.image fE) (B₂.image fE) (by rw [← image_union, hu])
      ((φ.image_disjoint_iff hB1 hB2).mpr hdisj) (h1.image fE) (h2.image fE)
      ⟨by rw [φ.bd_eq hB1, φ.bd_eq hA]; exact image_subset_image hb1,
       by rw [φ.bd_eq hB2, φ.bd_eq hA]; exact image_subset_image hb2⟩
  · rintro ⟨hne, hsplit⟩
    refine ⟨hne.image fE, fun B₁' B₂' hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    obtain ⟨B₁, hB1, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_left).trans hA')
    obtain ⟨B₂, hB2, rfl⟩ := φ.pull_subset ((hu ▸ subset_union_right).trans hA')
    have hu1 : B₁ ∪ B₂ = A := by
      have : (B₁ ∪ B₂).image fE = A.image fE := by rw [image_union, hu]
      exact Subset.antisymm ((φ.image_subset_image_iff (union_subset hB1 hB2) hA).mp this.le)
        ((φ.image_subset_image_iff hA (union_subset hB1 hB2)).mp this.ge)
    have hbd_pull : ∀ B ⊆ G.edges, (G.bd B).image fV ⊆ (G.bd A).image fV → G.bd B ⊆ G.bd A := by
      intro B hB hsub v hv
      obtain ⟨v', hv', hvv⟩ := mem_image.mp (hsub (mem_image_of_mem fV hv))
      have hvG := G.edgeVerts_subset_verts hB (G.bd_subset_edgeVerts hB hv)
      have hv'G := G.edgeVerts_subset_verts hA (G.bd_subset_edgeVerts hA hv')
      exact φ.injV hv'G hvG hvv ▸ hv'
    rw [φ.bd_eq hB1, φ.bd_eq hA] at hb1
    rw [φ.bd_eq hB2, φ.bd_eq hA] at hb2
    exact hsplit B₁ B₂ hu1 ((φ.image_disjoint_iff hB1 hB2).mp hdisj)
      (by obtain ⟨_, h⟩ := h1; obtain ⟨e, he, _⟩ := mem_image.mp h; exact ⟨e, he⟩)
      (by obtain ⟨_, h⟩ := h2; obtain ⟨e, he, _⟩ := mem_image.mp h; exact ⟨e, he⟩)
      ⟨hbd_pull B₁ hB1 hb1, hbd_pull B₂ hB2 hb2⟩

lemma isInternalComponent_iff (φ : HGraphIso G H fV fE) {A K : Finset E₁}
    (hA : A ⊆ G.edges) (hK : K ⊆ G.edges) :
    H.IsInternalComponent (A.image fE) (K.image fE) ↔ G.IsInternalComponent A K := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  constructor
  · rintro ⟨hKA', hKic', hmax'⟩
    refine ⟨(φ.image_subset_image_iff hK hA).mp hKA', (φ.isInternallyConnected_iff hK).mp hKic',
      fun D hDA hKD hDic => ?_⟩
    have hDG : D ⊆ G.edges := hDA.trans hA
    have heq := hmax' (D.image fE) (image_subset_image hDA) (image_subset_image hKD)
      ((φ.isInternallyConnected_iff hDG).mpr hDic)
    exact Subset.antisymm ((φ.image_subset_image_iff hDG hK).mp heq.le) hKD
  · rintro ⟨hKA, hKic, hmax⟩
    refine ⟨image_subset_image hKA, (φ.isInternallyConnected_iff hK).mpr hKic,
      fun D' hDA' hKD' hDic' => ?_⟩
    obtain ⟨D, hDG, rfl⟩ := φ.pull_subset (hDA'.trans hA')
    have hDA : D ⊆ A := (φ.image_subset_image_iff hDG hA).mp hDA'
    have hKD : K ⊆ D := (φ.image_subset_image_iff hK hDG).mp hKD'
    have hDic : G.IsInternallyConnected D := (φ.isInternallyConnected_iff hDG).mp hDic'
    rw [hmax D hDA hKD hDic]

lemma isSemiInternallyConnected_iff (φ : HGraphIso G H fV fE) {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsSemiInternallyConnected (A.image fE) ↔ G.IsSemiInternallyConnected A := by
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  constructor
  · intro hH K hK
    have hKG : K ⊆ G.edges := hK.1.trans hA
    have heq := hH (K.image fE) ((φ.isInternalComponent_iff hA hKG).mpr hK)
    rw [φ.bd_eq hKG, φ.bd_eq hA] at heq
    ext v
    constructor
    · intro hv
      obtain ⟨v', hv', hvv⟩ := mem_image.mp (heq ▸ mem_image_of_mem fV hv)
      exact φ.injV (G.edgeVerts_subset_verts hA (G.bd_subset_edgeVerts hA hv'))
        (G.edgeVerts_subset_verts hKG (G.bd_subset_edgeVerts hKG hv)) hvv ▸ hv'
    · intro hv
      obtain ⟨v', hv', hvv⟩ := mem_image.mp (heq.symm ▸ mem_image_of_mem fV hv)
      exact φ.injV (G.edgeVerts_subset_verts hKG (G.bd_subset_edgeVerts hKG hv'))
        (G.edgeVerts_subset_verts hA (G.bd_subset_edgeVerts hA hv)) hvv ▸ hv'
  · intro hG K' hK'
    obtain ⟨K, hKG, rfl⟩ := φ.pull_subset (hK'.1.trans hA')
    have hK := (φ.isInternalComponent_iff hA hKG).mp hK'
    rw [φ.bd_eq hKG, φ.bd_eq hA, hG K hK]

lemma isSmallChip_iff (φ : HGraphIso G H fV fE) {s h k : ℕ} {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsSmallChip s h k (A.image fE) ↔ G.IsSmallChip s h k A := by
  unfold IsSmallChip
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  rw [φ.lam_eq hA, φ.card_edgeVerts_eq hA, φ.isSemiInternallyConnected_iff hA]
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5⟩
    refine ⟨hA, h1, h2, h3, h4, fun e he => ?_⟩
    have := h5 (fE e) (mem_image_of_mem fE he)
    rwa [← image_singleton, φ.lam_eq (singleton_subset_iff.mpr (hA he))] at this
  · rintro ⟨_, h1, h2, h3, h4, h5⟩
    refine ⟨hA', h1, h2, h3, h4, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    rw [← image_singleton, φ.lam_eq (singleton_subset_iff.mpr (hA he))]
    exact h5 e he

lemma isBigChip_iff (φ : HGraphIso G H fV fE) {h k : ℕ} {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsBigChip h k (A.image fE) ↔ G.IsBigChip h k A := by
  unfold IsBigChip
  have hA' : A.image fE ⊆ H.edges := by rw [φ.edges_eq]; exact image_subset_image hA
  rw [φ.lam_eq hA, φ.card_edgeVerts_eq hA, φ.isInternallyConnected_iff hA]
  constructor
  · rintro ⟨_, h1, h2, h3, h4, y, hy, hylam⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    rw [← image_singleton, φ.lam_eq (singleton_subset_iff.mpr (hA he))] at hylam
    exact ⟨hA, h1, h2, h3, h4, e, he, hylam⟩
  · rintro ⟨_, h1, h2, h3, h4, e, he, helam⟩
    refine ⟨hA', h1, h2, h3, h4, fE e, mem_image_of_mem fE he, ?_⟩
    rwa [← image_singleton, φ.lam_eq (singleton_subset_iff.mpr (hA he))]

lemma isChip_iff (φ : HGraphIso G H fV fE) {s h k : ℕ} {A : Finset E₁} (hA : A ⊆ G.edges) :
    H.IsChip s h k (A.image fE) ↔ G.IsChip s h k A := by
  unfold IsChip
  rw [φ.isSmallChip_iff hA, φ.isBigChip_iff hA]

lemma no_smallChip_iff (φ : HGraphIso G H fV fE) {s h k : ℕ} :
    (∀ C, ¬ H.IsSmallChip s h k C) ↔ (∀ C, ¬ G.IsSmallChip s h k C) := by
  constructor
  · intro hH C hC; exact hH (C.image fE) ((φ.isSmallChip_iff hC.1).mpr hC)
  · intro hG C' hC'
    obtain ⟨C, hC, rfl⟩ := φ.pull_subset hC'.1
    exact hG C ((φ.isSmallChip_iff hC).mp hC')

lemma no_bigChip_iff (φ : HGraphIso G H fV fE) {h k : ℕ} :
    (∀ C, ¬ H.IsBigChip h k C) ↔ (∀ C, ¬ G.IsBigChip h k C) := by
  constructor
  · intro hH C hC; exact hH (C.image fE) ((φ.isBigChip_iff hC.1).mpr hC)
  · intro hG C' hC'
    obtain ⟨C, hC, rfl⟩ := φ.pull_subset hC'.1
    exact hG C ((φ.isBigChip_iff hC).mp hC')

lemma no_chip_iff (φ : HGraphIso G H fV fE) {s h k : ℕ} :
    (∀ C, ¬ H.IsChip s h k C) ↔ (∀ C, ¬ G.IsChip s h k C) := by
  constructor
  · intro hH C hC
    exact hH (C.image fE) ((φ.isChip_iff (hC.elim (fun h => h.1) (fun h => h.1))).mpr hC)
  · intro hG C' hC'
    obtain ⟨C, hC, rfl⟩ := φ.pull_subset (hC'.elim (fun h => h.1) (fun h => h.1))
    exact hG C ((φ.isChip_iff hC).mp hC')

end HGraphIso

/-! ## Small-vertex unbreakability and tri-well-linkedness implies well-linkedness -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Any hypergraph with at most `s` vertices is `(s, k)`-unbreakable whenever `k ≤ s`:
if `|V(A)| ≥ s` and `|V(Ā)| ≥ s`, then `V(A) = V(Ā) = V(G)` and hence `λ(A) = |V(G)| ≥ s ≥ k`. -/
theorem isUnbreakable_of_card_verts_le {G : HGraph V E} {s k : ℕ}
    (hV : G.verts.card ≤ s) (hks : k ≤ s) : G.IsUnbreakable s k := by
  intro A hA hlam
  by_contra hnot
  rw [not_or, not_lt, not_lt] at hnot
  rw [inter_eq_left.mpr (G.edgeVerts_subset_verts hA),
    inter_eq_left.mpr (G.edgeVerts_subset_verts (G.compl_subset A))] at hnot
  have hVA : G.edgeVerts A = G.verts :=
    eq_of_subset_of_card_le (G.edgeVerts_subset_verts hA) (by omega)
  have hVAc : G.edgeVerts (G.compl A) = G.verts :=
    eq_of_subset_of_card_le (G.edgeVerts_subset_verts (G.compl_subset A)) (by omega)
  have hbd : G.bd A = G.verts := by
    rw [G.bd_eq_inter hA, hVA, hVAc, inter_self]
  have hcard : (G.edgeVerts A).card = G.verts.card := congrArg Finset.card hVA
  unfold lam at hlam
  rw [hbd] at hlam
  omega

/-- Contracting a set `C` preserves the vertex-count identity
`|V(G ◁ C)| + |V(C)| = |V(G)| + |bd(C)|`, i.e., `|V(G ◁ C)| = |V(G)| - (|V(C)| - |bd(C)|)`. -/
lemma card_verts_contractSet {G : HGraph V E} {C : Finset E} (hC : C ⊆ G.edges) :
    (G.contractSet C).verts.card + (G.edgeVerts C).card = G.verts.card + (G.bd C).card := by
  rw [G.verts_contractSet C, G.bd_eq_inter hC]
  have hunion : G.edgeVerts C ∪ G.edgeVerts (G.compl C) = G.verts := by
    rw [← G.edgeVerts_union, G.union_compl hC]; rfl
  have h := Finset.card_union_add_card_inter (G.edgeVerts C) (G.edgeVerts (G.compl C))
  rw [hunion] at h
  omega

/-- `|V(G ◁ C)| ≤ |V(G)|`. -/
lemma card_verts_contractSet_le {G : HGraph V E} (C : Finset E) :
    (G.contractSet C).verts.card ≤ G.verts.card := by
  rw [G.verts_contractSet C]
  exact card_le_card (G.edgeVerts_subset_verts (G.compl_subset C))

/-! ## Lemma 13.10 mathematics: multiplicity violators with a remaining copy -/

/-- If `C ⊆ E(G)` is nonempty, all hyperedges in `C` have the same vertex set `X`, and there is
a remaining copy `e' ∈ G.compl C` with `V(e') = X`, then `bd(C) = X`, `(C, C̄)` is doubly
tri-well-linked, `V(G ◁ C̄) = X`, and `V(G ◁ C) = V(G)`. -/
theorem multViolator_with_copy_props {G : HGraph V E} {C : Finset E} {X : Finset V}
    (hC : C ⊆ G.edges) (hCne : C.Nonempty) (hX : ∀ e ∈ C, G.inc e = X)
    (hcopy : ∃ e' ∈ G.compl C, G.inc e' = X) :
    G.bd C = X ∧ G.IsDoublyTriWellLinked C ∧
      (G.contractSet (G.compl C)).verts = X ∧ (G.contractSet C).verts = G.verts := by
  obtain ⟨e₀, he₀⟩ := hCne
  obtain ⟨e', he', he'X⟩ := hcopy
  have hbdC : G.bd C = X := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨⟨e, he, _, hve⟩, _⟩ := mem_bd.mp hv
      exact hX e he ▸ hve
    · intro v hv
      exact mem_bd.mpr ⟨⟨e₀, he₀, hC he₀, (hX e₀ he₀).symm ▸ hv⟩,
        ⟨e', (mem_compl.mp he').1, (mem_compl.mp he').2, he'X.symm ▸ hv⟩⟩
  have hVC : G.edgeVerts C = X := by
    apply Subset.antisymm
    · intro v hv; obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv; exact hX e he ▸ hve
    · intro v hv; exact mem_edgeVerts.mpr ⟨e₀, he₀, (hX e₀ he₀).symm ▸ hv⟩
  have htwl1 : G.IsTriWellLinked C := by
    intro B₁ B₂ B₃ hu _ _ _
    have hmem : e₀ ∈ B₁ ∪ B₂ ∪ B₃ := hu.symm ▸ he₀
    have hside : ∀ B ⊆ C, e₀ ∈ B → G.lam C ≤ G.lam B := by
      intro B hBC he₀B
      unfold lam; rw [hbdC]
      refine card_le_card fun v hv => mem_bd.mpr ⟨⟨e₀, he₀B, hC he₀, (hX e₀ he₀).symm ▸ hv⟩,
        ⟨e', (mem_compl.mp he').1, fun h => (mem_compl.mp he').2 (hBC h), he'X.symm ▸ hv⟩⟩
    rcases mem_union.mp hmem with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl (hside B₁ (hu ▸ subset_union_left.trans subset_union_left) h1)
      · exact Or.inr (Or.inl (hside B₂ (hu ▸ subset_union_right.trans subset_union_left) h2))
    · exact Or.inr (Or.inr (hside B₃ (hu ▸ subset_union_right) h3))
  have htwl2 : G.IsTriWellLinked (G.compl C) := by
    intro B₁ B₂ B₃ hu _ _ _
    have hmem : e' ∈ B₁ ∪ B₂ ∪ B₃ := hu.symm ▸ he'
    have hside : ∀ B ⊆ G.compl C, e' ∈ B → G.lam (G.compl C) ≤ G.lam B := by
      intro B hBC he'B
      rw [G.lam_compl]; unfold lam; rw [hbdC]
      refine card_le_card fun v hv => mem_bd.mpr ⟨⟨e', he'B, (mem_compl.mp he').1, he'X.symm ▸ hv⟩,
        ⟨e₀, hC he₀, fun h => (mem_compl.mp (hBC h)).2 he₀, (hX e₀ he₀).symm ▸ hv⟩⟩
    rcases mem_union.mp hmem with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact Or.inl (hside B₁ (hu ▸ subset_union_left.trans subset_union_left) h1)
      · exact Or.inr (Or.inl (hside B₂ (hu ▸ subset_union_right.trans subset_union_left) h2))
    · exact Or.inr (Or.inr (hside B₃ (hu ▸ subset_union_right) h3))
  refine ⟨hbdC, ⟨htwl1, htwl2⟩, ?_, ?_⟩
  · rw [G.verts_contractSet (G.compl C), G.compl_compl hC, hVC]
  · rw [G.verts_contractSet C]
    apply Subset.antisymm (G.edgeVerts_subset_verts (G.compl_subset C))
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.mp hv
    by_cases heC : e ∈ C
    · exact mem_edgeVerts.mpr ⟨e', he', he'X.symm ▸ hX e heC ▸ hve⟩
    · exact mem_edgeVerts.mpr ⟨e, mem_compl.mpr ⟨he, heC⟩, hve⟩

/-- Preserving doubly tri-well-linkedness of a set `D` disjoint from `C` when contracting `C`. -/
lemma isDoublyTriWellLinked_contractSet_of_disjoint {G : HGraph V E} {C D : Finset E}
    (hC : C ⊆ G.edges) (hD : D ⊆ G.edges) (hdisj : Disjoint C D)
    (hDtwl : G.IsDoublyTriWellLinked D) :
    (G.contractSet C).IsDoublyTriWellLinked (D.image some) := by
  have hDs : D.image some ⊆ (G.contractSet C).edges := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact some_mem_contractSet.mpr (mem_compl.mpr ⟨hD he, Finset.disjoint_right.mp hdisj he⟩)
  have hexpD : expandSet C (D.image some) = D := by
    ext e; simp [mem_expandSet]
  have hnoneD : none ∉ D.image some := by simp
  constructor
  · intro B₁ B₂ B₃ hu hd12 hd13 hd23
    have h1 : B₁ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_left.trans subset_union_left).trans hDs
    have h2 : B₂ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_right.trans subset_union_left).trans hDs
    have h3 : B₃ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_right).trans hDs
    rw [lam_contractSet hC hDs, lam_contractSet hC h1, lam_contractSet hC h2, lam_contractSet hC h3,
      hexpD]
    exact hDtwl.1 (expandSet C B₁) (expandSet C B₂) (expandSet C B₃)
      (by rw [← expandSet_union, ← expandSet_union, hu, hexpD])
      (expandSet_disjoint h1 h2 hd12) (expandSet_disjoint h1 h3 hd13) (expandSet_disjoint h2 h3 hd23)
  · intro B₁ B₂ B₃ hu hd12 hd13 hd23
    have hDc := (G.contractSet C).compl_subset (D.image some)
    have h1 : B₁ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_left.trans subset_union_left).trans hDc
    have h2 : B₂ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_right.trans subset_union_left).trans hDc
    have h3 : B₃ ⊆ (G.contractSet C).edges := (hu ▸ subset_union_right).trans hDc
    have hexpDc : expandSet C ((G.contractSet C).compl (D.image some)) = G.compl D := by
      rw [expandSet_compl hC hDs, hexpD]
    rw [lam_contractSet hC hDc, lam_contractSet hC h1, lam_contractSet hC h2, lam_contractSet hC h3,
      hexpDc]
    exact hDtwl.2 (expandSet C B₁) (expandSet C B₂) (expandSet C B₃)
      (by rw [← expandSet_union, ← expandSet_union, hu, hexpDc])
      (expandSet_disjoint h1 h2 hd12) (expandSet_disjoint h1 h3 hd13) (expandSet_disjoint h2 h3 hd23)

/-! ## Lemma 13.7 mathematics: prechips and smallchip packing -/

/-- A *`(h, k)`-prechip* of `G` (Korhonen, proof of Lemma 13.7):
`C ⊆ E(G)` with `|V(C)| ≤ h`, `λ(C) < k`, `C` internally connected, and `∀ e ∈ C, λ({e}) < k - 1`. -/
def IsPreChip (G : HGraph V E) (h k : ℕ) (C : Finset E) : Prop :=
  C ⊆ G.edges ∧ (G.edgeVerts C).card ≤ h ∧ G.lam C < k ∧
  G.IsInternallyConnected C ∧ ∀ e ∈ C, G.lam {e} < k - 1

/-- Every internal component of an `(s, h, k)`-smallchip is an `(h, k)`-prechip. -/
lemma IsSmallChip.internalComponent_isPreChip {G : HGraph V E} {s h k : ℕ} {C K : Finset E}
    (hsmall : G.IsSmallChip s h k C) (hK : G.IsInternalComponent C K) :
    G.IsPreChip h k K := by
  obtain ⟨hC, hClam, _, hChi, hsic, hedges⟩ := hsmall
  have hbd : G.bd K = G.bd C := hsic K hK
  refine ⟨hK.1.trans hC, (card_le_card (G.edgeVerts_mono hK.1)).trans hChi, ?_, hK.2.1,
    fun e he => hedges e (hK.1 he)⟩
  unfold lam at hClam ⊢; rwa [hbd]

/-- Two internally connected sets with the same boundary are either equal or disjoint
(Korhonen). -/
theorem isInternallyConnected_eq_or_disjoint_of_bd_eq {G : HGraph V E} {C₁ C₂ : Finset E}
    (h1 : C₁ ⊆ G.edges) (h2 : C₂ ⊆ G.edges)
    (hic1 : G.IsInternallyConnected C₁) (hic2 : G.IsInternallyConnected C₂)
    (hbd : G.bd C₁ = G.bd C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  by_cases hd : Disjoint C₁ C₂
  · exact Or.inr hd
  · left
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨e₀, he₀1, he₀2⟩ := hd
    have hsub : ∀ X Y : Finset E, X ⊆ G.edges → Y ⊆ G.edges →
        G.IsInternallyConnected X → G.bd X = G.bd Y → (X ∩ Y).Nonempty → X ⊆ Y := by
      intro X Y hX _ hXic hbdXY hne
      by_contra hnot
      have hdiff_ne : (X \ Y).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp; apply hnot
        exact sdiff_eq_empty_iff_subset.mp hemp
      have hbd_inter : G.bd (X ∩ Y) ⊆ G.bd X := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [mem_inter] at he₁
        by_cases he₂X : e₂ ∈ X
        · have he₂notY : e₂ ∉ Y := fun h => he₂not (mem_inter.mpr ⟨he₂X, h⟩)
          have hvY : v ∈ G.bd Y := mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notY, hv₂⟩⟩
          exact hbdXY.symm ▸ hvY
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂X, hv₂⟩⟩
      have hbd_diff : G.bd (X \ Y) ⊆ G.bd X := by
        intro v hv
        obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
        rw [mem_sdiff] at he₁
        by_cases he₂X : e₂ ∈ X
        · have he₂Y : e₂ ∈ Y := by by_contra h; exact he₂not (mem_sdiff.mpr ⟨he₂X, h⟩)
          have hvY : v ∈ G.bd Y := mem_bd.mpr ⟨⟨e₂, he₂Y, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩
          exact hbdXY.symm ▸ hvY
        · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂X, hv₂⟩⟩
      exact hXic.2 (X ∩ Y) (X \ Y) (by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto)
        (disjoint_sdiff.mono_left inter_subset_right) hne hdiff_ne ⟨hbd_inter, hbd_diff⟩
    exact Subset.antisymm (hsub C₁ C₂ h1 h2 hic1 hbd ⟨e₀, mem_inter.mpr ⟨he₀1, he₀2⟩⟩)
      (hsub C₂ C₁ h2 h1 hic2 hbd.symm ⟨e₀, mem_inter.mpr ⟨he₀2, he₀1⟩⟩)

/-- A nonempty union of `(h, k)`-prechips sharing the same boundary `X` whose total vertex set
satisfies `s ≤ |V(U)| ≤ h` is an `(s, h, k)`-smallchip (Korhonen). -/
theorem isSmallChip_of_preChip_union {G : HGraph V E} {s h k : ℕ} {X : Finset V}
    {𝒞 : Finset (Finset E)} (h𝒞ne : 𝒞.Nonempty)
    (hpre : ∀ C ∈ 𝒞, G.IsPreChip h k C ∧ G.bd C = X)
    (hlo : s ≤ (G.edgeVerts (𝒞.biUnion id)).card)
    (hhi : (G.edgeVerts (𝒞.biUnion id)).card ≤ h) :
    G.IsSmallChip s h k (𝒞.biUnion id) := by
  set U := 𝒞.biUnion id
  have hUG : U ⊆ G.edges := biUnion_subset.mpr fun C hC => (hpre C hC).1.1
  have hbdU : G.bd U ⊆ X := by
    intro v hv
    obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
    obtain ⟨C, hC, he₁C⟩ := mem_biUnion.mp he₁
    have he₂notC : e₂ ∉ C := fun h => he₂not (mem_biUnion.mpr ⟨C, hC, h⟩)
    rw [← (hpre C hC).2]
    exact mem_bd.mpr ⟨⟨e₁, he₁C, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂notC, hv₂⟩⟩
  obtain ⟨C₀, hC₀⟩ := h𝒞ne
  have hlamX : X.card < k := by
    have := (hpre C₀ hC₀).1.2.2.1
    unfold lam at this; rwa [(hpre C₀ hC₀).2] at this
  have hlamU : G.lam U < k := lt_of_le_of_lt (card_le_card hbdU) hlamX
  have hedges : ∀ e ∈ U, G.lam {e} < k - 1 := by
    intro e he
    obtain ⟨C, hC, heC⟩ := mem_biUnion.mp he
    exact (hpre C hC).1.2.2.2.2 e heC
  refine ⟨hUG, hlamU, hlo, hhi, ?_, hedges⟩
  by_cases hbdEq : G.bd U = X
  · exact isSemiInternallyConnected_of_cover hUG fun e he => by
      obtain ⟨C, hC, heC⟩ := mem_biUnion.mp he
      have hCU : C ⊆ U := fun x hx => mem_biUnion.mpr ⟨C, hC, hx⟩
      have hCsic : G.IsSemiInternallyConnected C := fun K hK => by
        have hKe : C = K := hK.2.2 C Subset.rfl hK.1 (hpre C hC).1.2.2.2.1
        rw [← hKe]
      exact ⟨C, hCU, heC, hCsic, (hpre C hC).2⟩
  · -- `bd U ⊊ X`, so some `v₀ ∈ X \ bd U` lies in every `C ∈ 𝒞` as an internal vertex of `U`,
    -- making `U` internally connected (hence semi-internally connected).
    have hex_v : ∃ v₀ ∈ X, v₀ ∉ G.bd U := by
      by_contra hall; push Not at hall
      exact hbdEq (Subset.antisymm hbdU hall)
    obtain ⟨v₀, hv₀X, hv₀not⟩ := hex_v
    have hUic : G.IsInternallyConnected U := by
      obtain ⟨e₀, he₀⟩ := (hpre C₀ hC₀).1.2.2.2.1.1
      refine ⟨⟨e₀, mem_biUnion.mpr ⟨C₀, hC₀, he₀⟩⟩, fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
      -- Every `C ∈ 𝒞` is internally connected with `bd(C) = X ⊇ bd(U)`, so `C ⊆ B₁` or `C ⊆ B₂`.
      have hC_side : ∀ C ∈ 𝒞, C ⊆ B₁ ∨ C ⊆ B₂ := by
        intro C hC
        by_contra hsp
        rw [not_or, not_subset, not_subset] at hsp
        obtain ⟨⟨a, haC, han1⟩, ⟨b, hbC, hbn2⟩⟩ := hsp
        have hCU : C ⊆ U := fun x hx => mem_biUnion.mpr ⟨C, hC, hx⟩
        have ha2 : a ∈ B₂ := (mem_union.mp (hu.symm ▸ hCU haC)).resolve_left han1
        have hb1_mem : b ∈ B₁ := (mem_union.mp (hu.symm ▸ hCU hbC)).resolve_right hbn2
        have hbd1 : G.bd (C ∩ B₁) ⊆ G.bd C := by
          intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
          rw [mem_inter] at he₁
          by_cases he₂C : e₂ ∈ C
          · have he₂not1 : e₂ ∉ B₁ := fun h => he₂not (mem_inter.mpr ⟨he₂C, h⟩)
            have hvB1 : v ∈ G.bd B₁ := mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not1, hv₂⟩⟩
            rw [(hpre C hC).2]; exact hbdU (hb1 hvB1)
          · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
        have hbd2 : G.bd (C ∩ B₂) ⊆ G.bd C := by
          intro v hv
          obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := mem_bd.mp hv
          rw [mem_inter] at he₁
          by_cases he₂C : e₂ ∈ C
          · have he₂not2 : e₂ ∉ B₂ := fun h => he₂not (mem_inter.mpr ⟨he₂C, h⟩)
            have hvB2 : v ∈ G.bd B₂ := mem_bd.mpr ⟨⟨e₁, he₁.2, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not2, hv₂⟩⟩
            rw [(hpre C hC).2]; exact hbdU (hb2 hvB2)
          · exact mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
        exact (hpre C hC).1.2.2.2.1.2 (C ∩ B₁) (C ∩ B₂)
          (by rw [← inter_union_distrib_left, hu, inter_eq_left.mpr hCU])
          (hdisj.mono inter_subset_right inter_subset_right)
          ⟨b, mem_inter.mpr ⟨hbC, hb1_mem⟩⟩ ⟨a, mem_inter.mpr ⟨haC, ha2⟩⟩ ⟨hbd1, hbd2⟩
      obtain ⟨e₁, he₁⟩ := h1
      obtain ⟨e₂, he₂⟩ := h2
      obtain ⟨C₁, hC₁, he₁C₁⟩ := mem_biUnion.mp (hu ▸ mem_union_left B₂ he₁)
      obtain ⟨C₂, hC₂, he₂C₂⟩ := mem_biUnion.mp (hu ▸ mem_union_right B₁ he₂)
      have hC1_B1 : C₁ ⊆ B₁ := (hC_side C₁ hC₁).resolve_right fun h =>
        Finset.disjoint_left.mp hdisj he₁ (h he₁C₁)
      have hC2_B2 : C₂ ⊆ B₂ := (hC_side C₂ hC₂).resolve_left fun h =>
        Finset.disjoint_left.mp hdisj (h he₂C₂) he₂
      have hv₀1 : v₀ ∈ G.edgeVerts C₁ :=
        G.bd_subset_edgeVerts (hpre C₁ hC₁).1.1 ((hpre C₁ hC₁).2.symm ▸ hv₀X)
      have hv₀2 : v₀ ∈ G.edgeVerts C₂ :=
        G.bd_subset_edgeVerts (hpre C₂ hC₂).1.1 ((hpre C₂ hC₂).2.symm ▸ hv₀X)
      obtain ⟨x₁, hx₁C₁, hvx₁⟩ := mem_edgeVerts.mp hv₀1
      obtain ⟨x₂, hx₂C₂, hvx₂⟩ := mem_edgeVerts.mp hv₀2
      have hv₀B1 : v₀ ∈ G.bd B₁ := mem_bd.mpr
        ⟨⟨x₁, hC1_B1 hx₁C₁, (hpre C₁ hC₁).1.1 hx₁C₁, hvx₁⟩,
         ⟨x₂, (hpre C₂ hC₂).1.1 hx₂C₂, Finset.disjoint_right.mp hdisj (hC2_B2 hx₂C₂), hvx₂⟩⟩
      exact hv₀not (hb1 hv₀B1)
    intro K hK
    have hKU : U = K := hK.2.2 U Subset.rfl hK.1 hUic
    rw [← hKU]

/-- Contracting a set `C` preserves smallchips `D` that are disjoint from `C`. -/
lemma isSmallChip_contractSet_of_disjoint {G : HGraph V E} {s h k : ℕ} {C D : Finset E}
    (hC : C ⊆ G.edges) (hdisj : Disjoint C D) (hDsmall : G.IsSmallChip s h k D) :
    (G.contractSet C).IsSmallChip s h k (D.image some) := by
  obtain ⟨hD, hDlam, hDlo, hDhi, hDsic, hDedges⟩ := hDsmall
  have hDs : D.image some ⊆ (G.contractSet C).edges := by
    intro y hy; obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact some_mem_contractSet.mpr (mem_compl.mpr ⟨hD he, Finset.disjoint_right.mp hdisj he⟩)
  have hexp : expandSet C (D.image some) = D := by ext e; simp [mem_expandSet]
  have hV : (G.contractSet C).edgeVerts (D.image some) = G.edgeVerts D := by
    ext v; simp only [mem_edgeVerts, mem_image]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩; exact ⟨e, he, hv⟩
    · rintro ⟨e, he, hv⟩; exact ⟨some e, ⟨e, he, rfl⟩, hv⟩
  have hlam : (G.contractSet C).lam (D.image some) = G.lam D := by
    rw [lam_contractSet hC hDs, hexp]
  have hbd_sub : ∀ X ⊆ D, X.image some ⊆ D.image some ∧ expandSet C (X.image some) = X ∧
      (G.contractSet C).bd (X.image some) = G.bd X := by
    intro X hX
    have him : X.image some ⊆ D.image some := image_subset_image hX
    have hex : expandSet C (X.image some) = X := by ext e; simp [mem_expandSet]
    exact ⟨him, hex, by rw [bd_contractSet hC (him.trans hDs), hex]⟩
  have hpull : ∀ K ⊆ D.image some, ∃ X ⊆ D, X.image some = K := by
    intro K hK
    refine ⟨D.filter (fun e => some e ∈ K), filter_subset _ _, ?_⟩
    ext y; simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hy; obtain ⟨e, he, rfl⟩ := mem_image.mp (hK hy); exact ⟨e, ⟨he, hy⟩, rfl⟩
  have hic_iff : ∀ X ⊆ D, (G.contractSet C).IsInternallyConnected (X.image some) ↔
      G.IsInternallyConnected X := by
    intro X hX
    obtain ⟨him, hex, hbdX⟩ := hbd_sub X hX
    constructor
    · rintro ⟨hne, hsp⟩
      refine ⟨by obtain ⟨y, hy⟩ := hne; obtain ⟨e, he, _⟩ := mem_image.mp hy; exact ⟨e, he⟩,
        fun B₁ B₂ hu hdj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
      have h1X : B₁ ⊆ D := (hu ▸ subset_union_left).trans hX
      have h2X : B₂ ⊆ D := (hu ▸ subset_union_right).trans hX
      exact hsp (B₁.image some) (B₂.image some) (by rw [← image_union, hu])
        (by rw [disjoint_left]; intro y hy1 hy2
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hy1
            obtain ⟨b, hb, h'⟩ := mem_image.mp hy2; cases h'; exact Finset.disjoint_left.mp hdj ha hb)
        (h1.image some) (h2.image some)
        ⟨by rw [(hbd_sub B₁ h1X).2.2, hbdX]; exact hb1,
         by rw [(hbd_sub B₂ h2X).2.2, hbdX]; exact hb2⟩
    · rintro ⟨hne, hsp⟩
      refine ⟨hne.image some, fun B₁' B₂' hu hdj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
      obtain ⟨B₁, hB1, rfl⟩ := hpull B₁' ((hu ▸ subset_union_left).trans him)
      obtain ⟨B₂, hB2, rfl⟩ := hpull B₂' ((hu ▸ subset_union_right).trans him)
      have huX : B₁ ∪ B₂ = X := by
        ext e
        have := Finset.ext_iff.mp hu (some e)
        simp only [mem_union, mem_image, Option.some.injEq, exists_eq_right] at this ⊢
        exact this
      have hdjX : Disjoint B₁ B₂ := by
        rw [disjoint_left]; intro e he1 he2
        exact Finset.disjoint_left.mp hdj (mem_image_of_mem some he1) (mem_image_of_mem some he2)
      rw [(hbd_sub B₁ hB1).2.2, hbdX] at hb1
      rw [(hbd_sub B₂ hB2).2.2, hbdX] at hb2
      exact hsp B₁ B₂ huX hdjX
        (by obtain ⟨_, h'⟩ := h1; obtain ⟨e, he, _⟩ := mem_image.mp h'; exact ⟨e, he⟩)
        (by obtain ⟨_, h'⟩ := h2; obtain ⟨e, he, _⟩ := mem_image.mp h'; exact ⟨e, he⟩)
        ⟨hb1, hb2⟩
  refine ⟨hDs, hlam ▸ hDlam, hV ▸ hDlo, hV ▸ hDhi, ?_, ?_⟩
  · intro K' hK'
    obtain ⟨K, hKD, rfl⟩ := hpull K' hK'.1
    have hKic : G.IsInternalComponent D K := by
      refine ⟨hKD, (hic_iff K hKD).mp hK'.2.1, fun M hMD hKM hMic => ?_⟩
      have heq := hK'.2.2 (M.image some) (image_subset_image hMD) (image_subset_image hKM)
        ((hic_iff M hMD).mpr hMic)
      ext e
      have := Finset.ext_iff.mp heq (some e)
      simp only [mem_image, Option.some.injEq, exists_eq_right] at this
      exact this
    rw [(hbd_sub K hKD).2.2, (hbd_sub D Subset.rfl).2.2]
    exact hDsic K hKic
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    rw [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hDs hy))]
    exact hDedges e he

/-- Lifting a smallchip (or bigchip) of `G ◁ C` that does not contain `none` back to `G`. -/
lemma isSmallChip_expand_of_not_none {G : HGraph V E} {s h k : ℕ} {C : Finset E}
    {D : Finset (Option E)} (hC : C ⊆ G.edges) (hnone : none ∉ D)
    (hD : (G.contractSet C).IsSmallChip s h k D) :
    G.IsSmallChip s h k (expandSet C D) ∧ Disjoint C (expandSet C D) := by
  have hDsub := hD.1
  let D' := expandSet C D
  have hD'G : D' ⊆ G.edges := expandSet_subset_edges hC hDsub
  have hdisj : Disjoint C D' := by
    rw [disjoint_left]; intro e heC heD'
    rcases mem_expandSet.mp heD' with ⟨hn, _⟩ | hs
    · exact hnone hn
    · exact (mem_compl.mp (some_mem_contractSet.mp (hDsub hs))).2 heC
  have him : D'.image some = D := by
    ext y; simp only [mem_image, D', mem_expandSet]
    constructor
    · rintro ⟨e, ⟨hn, _⟩ | hs, rfl⟩
      · exact (hnone hn).elim
      · exact hs
    · intro hy; cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, Or.inr hy, rfl⟩
  have hV : G.edgeVerts D' = (G.contractSet C).edgeVerts D := by
    ext v; simp only [mem_edgeVerts, D', mem_expandSet]
    constructor
    · rintro ⟨e, ⟨hn, _⟩ | hs, hv⟩
      · exact (hnone hn).elim
      · exact ⟨some e, hs, hv⟩
    · rintro ⟨y, hy, hv⟩; cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, Or.inr hy, hv⟩
  have hlam : G.lam D' = (G.contractSet C).lam D := (lam_contractSet hC hDsub).symm
  have hbd_sub : ∀ X ⊆ D', X.image some ⊆ D ∧ expandSet C (X.image some) = X ∧
      G.bd X = (G.contractSet C).bd (X.image some) := by
    intro X hX
    have himX : X.image some ⊆ D := by
      rw [← him]; exact image_subset_image hX
    have hexX : expandSet C (X.image some) = X := by ext e; simp [mem_expandSet]
    exact ⟨himX, hexX, by rw [bd_contractSet hC (himX.trans hDsub), hexX]⟩
  have hic_iff : ∀ X ⊆ D', G.IsInternallyConnected X ↔
      (G.contractSet C).IsInternallyConnected (X.image some) := by
    intro X hX
    obtain ⟨himX, hexX, hbdX⟩ := hbd_sub X hX
    constructor
    · rintro ⟨hne, hsp⟩
      refine ⟨hne.image some, fun B₁ B₂ hu hdj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
      have h1D : B₁ ⊆ D := (hu ▸ subset_union_left).trans himX
      have h2D : B₂ ⊆ D := (hu ▸ subset_union_right).trans himX
      exact hsp (expandSet C B₁) (expandSet C B₂) (by rw [← expandSet_union, hu, hexX])
        (expandSet_disjoint (h1D.trans hDsub) (h2D.trans hDsub) hdj)
        (by obtain ⟨y, hy⟩ := h1; cases y with
          | none => exact (hnone (h1D hy)).elim | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩)
        (by obtain ⟨y, hy⟩ := h2; cases y with
          | none => exact (hnone (h2D hy)).elim | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩)
        ⟨by rw [hbdX, ← bd_contractSet hC (h1D.trans hDsub)]; exact hb1,
         by rw [hbdX, ← bd_contractSet hC (h2D.trans hDsub)]; exact hb2⟩
    · rintro ⟨hne, hsp⟩
      refine ⟨by obtain ⟨y, hy⟩ := hne; obtain ⟨e, he, _⟩ := mem_image.mp hy; exact ⟨e, he⟩,
        fun B₁ B₂ hu hdj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
      obtain ⟨_, _, hbd1⟩ := hbd_sub B₁ ((hu ▸ subset_union_left).trans hX)
      obtain ⟨_, _, hbd2⟩ := hbd_sub B₂ ((hu ▸ subset_union_right).trans hX)
      exact hsp (B₁.image some) (B₂.image some) (by rw [← image_union, hu])
        (by rw [disjoint_left]; intro y hy1 hy2
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hy1
            obtain ⟨b, hb, h'⟩ := mem_image.mp hy2; cases h'; exact Finset.disjoint_left.mp hdj ha hb)
        (h1.image some) (h2.image some) ⟨by rwa [← hbd1, ← hbdX], by rwa [← hbd2, ← hbdX]⟩
  refine ⟨⟨hD'G, hlam ▸ hD.2.1, hV ▸ hD.2.2.1, hV ▸ hD.2.2.2.1, ?_, ?_⟩, hdisj⟩
  · intro K hK
    obtain ⟨hKim, hKexp, hKbd⟩ := hbd_sub K hK.1
    have hKic : (G.contractSet C).IsInternalComponent D (K.image some) := by
      refine ⟨hKim, (hic_iff K hK.1).mp hK.2.1, fun M hMD hKM hMic => ?_⟩
      have hMexp : expandSet C M ⊆ D' := expandSet_mono C hMD
      have hMim : (expandSet C M).image some = M := by
        ext y; simp only [mem_image, mem_expandSet]
        constructor
        · rintro ⟨e, ⟨hn, _⟩ | hs, rfl⟩
          · exact (hnone (hMD hn)).elim
          · exact hs
        · intro hy; cases y with
          | none => exact (hnone (hMD hy)).elim
          | some e => exact ⟨e, Or.inr hy, rfl⟩
      have hKsub : K ⊆ expandSet C M := hKexp ▸ expandSet_mono C hKM
      have hKeq := hK.2.2 _ hMexp hKsub ((hic_iff _ hMexp).mpr (hMim.symm ▸ hMic))
      rw [← hMim, hKeq]
    rw [hKbd, hD.2.2.2.2.1 _ hKic, bd_contractSet hC hDsub]
  · intro e he
    have hse : some e ∈ D := by
      rcases mem_expandSet.mp he with ⟨hn, _⟩ | hs
      · exact (hnone hn).elim
      · exact hs
    have := hD.2.2.2.2.2 (some e) hse
    rwa [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hDsub hse))] at this

/-- Lifting a bigchip of `G ◁ C` that does not contain `none` back to `G`. -/
lemma isBigChip_expand_of_not_none {G : HGraph V E} {h k : ℕ} {C : Finset E}
    {D : Finset (Option E)} (hC : C ⊆ G.edges) (hnone : none ∉ D)
    (hD : (G.contractSet C).IsBigChip h k D) :
    G.IsBigChip h k (expandSet C D) ∧ Disjoint C (expandSet C D) := by
  have hDsub := hD.1
  let D' := expandSet C D
  have hD'G : D' ⊆ G.edges := expandSet_subset_edges hC hDsub
  have hdisj : Disjoint C D' := by
    rw [disjoint_left]; intro e heC heD'
    rcases mem_expandSet.mp heD' with ⟨hn, _⟩ | hs
    · exact hnone hn
    · exact (mem_compl.mp (some_mem_contractSet.mp (hDsub hs))).2 heC
  have him : D'.image some = D := by
    ext y; simp only [mem_image, D', mem_expandSet]
    constructor
    · rintro ⟨e, ⟨hn, _⟩ | hs, rfl⟩
      · exact (hnone hn).elim
      · exact hs
    · intro hy; cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, Or.inr hy, rfl⟩
  have hV : G.edgeVerts D' = (G.contractSet C).edgeVerts D := by
    ext v; simp only [mem_edgeVerts, D', mem_expandSet]
    constructor
    · rintro ⟨e, ⟨hn, _⟩ | hs, hv⟩
      · exact (hnone hn).elim
      · exact ⟨some e, hs, hv⟩
    · rintro ⟨y, hy, hv⟩; cases y with
      | none => exact (hnone hy).elim
      | some e => exact ⟨e, Or.inr hy, hv⟩
  have hlam : G.lam D' = (G.contractSet C).lam D := (lam_contractSet hC hDsub).symm
  have hbd_sub : ∀ X ⊆ D', X.image some ⊆ D ∧ expandSet C (X.image some) = X ∧
      G.bd X = (G.contractSet C).bd (X.image some) := by
    intro X hX
    have himX : X.image some ⊆ D := by rw [← him]; exact image_subset_image hX
    have hexX : expandSet C (X.image some) = X := by ext e; simp [mem_expandSet]
    exact ⟨himX, hexX, by rw [bd_contractSet hC (himX.trans hDsub), hexX]⟩
  have hic : G.IsInternallyConnected D' := by
    obtain ⟨hne, hsp⟩ := hD.2.2.2.2.1
    refine ⟨by obtain ⟨y, hy⟩ := hne; cases y with
        | none => exact (hnone hy).elim | some e => exact ⟨e, mem_expandSet.mpr (Or.inr hy)⟩,
      fun B₁ B₂ hu hdj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
    obtain ⟨_, _, hbd1⟩ := hbd_sub B₁ (hu ▸ subset_union_left)
    obtain ⟨_, _, hbd2⟩ := hbd_sub B₂ (hu ▸ subset_union_right)
    obtain ⟨_, _, hbdD'⟩ := hbd_sub D' Subset.rfl
    exact hsp (B₁.image some) (B₂.image some) (by rw [← image_union, hu, him])
      (by rw [disjoint_left]; intro y hy1 hy2
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hy1
          obtain ⟨b, hb, h'⟩ := mem_image.mp hy2; cases h'; exact Finset.disjoint_left.mp hdj ha hb)
      (h1.image some) (h2.image some)
      ⟨by rw [← hbd1, ← him, ← hbdD']; exact hb1,
       by rw [← hbd2, ← him, ← hbdD']; exact hb2⟩
  obtain ⟨y, hyD, hylam⟩ := hD.2.2.2.2.2
  cases y with
  | none => exact (hnone hyD).elim
  | some e =>
    refine ⟨⟨hD'G, hlam ▸ hD.2.1, hlam ▸ hV ▸ hD.2.2.1, hV ▸ hD.2.2.2.1, hic, e,
      mem_expandSet.mpr (Or.inr hyD), ?_⟩, hdisj⟩
    rwa [lam_contractSet_singleton_some hC (some_mem_contractSet.mp (hDsub hyD))] at hylam

/-! ## Lemma 13.11 mathematics: chiplets and Claim 13.12 -/

/-- A *`k`-chiplet* of `G` (Korhonen, proof of Lemma 13.11):
either an `(h(k), k)`-bigchip, or a 2-edge multiplicity-1-violator of rank `k - 1` contained in
some multiplicity-3-violator of `G`. -/
def IsChiplet (G : HGraph V E) (k : ℕ) (C : Finset E) : Prop :=
  G.IsBigChip (chipH k) k C ∨
  (G.IsMultViolator 1 C ∧ (∀ e ∈ C, (G.inc e).card = k - 1) ∧
    ∃ C', G.IsMultViolator 3 C' ∧ C ⊆ C')

/-- **Korhonen, Claim 13.12 (`lem:algotunbtotunb:claim0`, single-step invariants):**
If `G` satisfies the invariants of Lemma 13.11 with `|V(G)| > 6 · h(k)` and `C` is a `k`-chiplet
of `G`, then:
1. `(C, C̄)` is doubly tri-well-linked, `|C|, |C̄| ≥ 2`, `λ(C) = k - 1`;
2. `|V(G ◁ C̄)| = |V(C)| ≤ h(k)`;
3. `rank(G ◁ C) ≤ rank(G)`;
4. `G ◁ C` is `k`-tangle-unbreakable;
5. `G ◁ C` has no `(s(p), h(p), p)`-chips for any `1 ≤ p < k`;
6. `G ◁ C` has no `(s(k), h(k), k)`-smallchips;
7. `G ◁ C` has no multiplicity-`3`-violators of rank `≠ k - 1`. -/
theorem IsChiplet.step {G : HGraph V E} {k : ℕ} {C : Finset E}
    (hnorm : G.IsNormal) (hk : 1 ≤ k) (htunb : G.IsTangleUnbreakable k)
    (hV : 6 * chipH k < G.verts.card)
    (hno_lt : ∀ p, 1 ≤ p → p < k → ∀ D, ¬ G.IsChip (chipS p) (chipH p) p D)
    (hno_sm : ∀ D, ¬ G.IsSmallChip (chipS k) (chipH k) k D)
    (hno_m3 : ∀ A, G.IsMultViolator 3 A → ∀ e ∈ A, (G.inc e).card = k - 1)
    (hchip : G.IsChiplet k C) :
    C ⊆ G.edges ∧ G.IsDoublyTriWellLinked C ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
      G.lam C = k - 1 ∧ (G.contractSet (G.compl C)).verts.card ≤ chipH k ∧
      (G.contractSet C).rank ≤ G.rank ∧
      (G.contractSet C).IsTangleUnbreakable k ∧
      (∀ p, 1 ≤ p → p < k → ∀ D, ¬ (G.contractSet C).IsChip (chipS p) (chipH p) p D) ∧
      (∀ D, ¬ (G.contractSet C).IsSmallChip (chipS k) (chipH k) k D) ∧
      (∀ A, (G.contractSet C).IsMultViolator 3 A → ∀ e ∈ A, ((G.contractSet C).inc e).card = k - 1) := by
  have hbase : C ⊆ G.edges ∧ G.IsDoublyTriWellLinked C ∧ 2 ≤ C.card ∧ 2 ≤ (G.compl C).card ∧
      G.lam C = k - 1 ∧ (G.edgeVerts C).card ≤ chipH k ∧
      (∃ e ∈ C, k - 1 ≤ (G.inc e).card) ∧
      (∀ p, 1 ≤ p → p < k → ∀ D, ¬ (G.contractSet C).IsChip (chipS p) (chipH p) p D) := by
    rcases hchip with hbig | ⟨hviol, hcard_k, C', hviol3, hCC'⟩
    · obtain ⟨hdtwl, hC2, hCc2, hlam, hno_p⟩ :=
        G.chip_props hnorm hk htunb (by omega) hno_lt (Or.inr hbig)
      obtain ⟨e, heC, helam⟩ := hbig.2.2.2.2.2
      rw [hnorm.lam_singleton (hbig.1 heC)] at helam
      exact ⟨hbig.1, hdtwl, hC2, hCc2, hlam, hbig.2.2.2.1, ⟨e, heC, helam⟩, hno_p⟩
    · obtain ⟨hC, hC2, hCeq⟩ := hviol
      have hCne : C.Nonempty := card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hCne
      have hdiff : 2 ≤ (C' \ C).card := by
        have := Finset.card_sdiff_add_card_eq_card hCC'
        have := hviol3.2.1; omega
      obtain ⟨e', he'⟩ := card_pos.mp (by omega : 0 < (C' \ C).card)
      have he'C' : e' ∈ C' := (mem_sdiff.mp he').1
      have he'not : e' ∉ C := (mem_sdiff.mp he').2
      have he'compl : e' ∈ G.compl C := mem_compl.mpr ⟨hviol3.1 he'C', he'not⟩
      have hcopy : ∃ e' ∈ G.compl C, ∀ e ∈ C, G.inc e' = G.inc e :=
        ⟨e', he'compl, fun e he => hviol3.2.2 e' he'C' e (hCC' he)⟩
      obtain ⟨hbdC, hdtwl, hVCc, _⟩ := multViolator_with_copy_props hC ⟨e₀, he₀⟩
        (fun e he => hCeq e he e₀ he₀) ⟨e', he'compl, hviol3.2.2 e' he'C' e₀ (hCC' he₀)⟩
      have hCc2 : 2 ≤ (G.compl C).card := by
        have hsub : C' \ C ⊆ G.compl C := fun x hx =>
          mem_compl.mpr ⟨hviol3.1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
        exact le_trans hdiff (card_le_card hsub)
      have hlamC : G.lam C = k - 1 := by unfold lam; rw [hbdC, hcard_k e₀ he₀]
      have hVC_eq : (G.edgeVerts C).card = k - 1 := by
        rw [← G.compl_compl hC, ← G.verts_contractSet (G.compl C), hVCc, hcard_k e₀ he₀]
      have hk_le_h : k - 1 ≤ chipH k := by
        have := le_chipU hk; unfold chipH; omega
      refine ⟨hC, hdtwl, by omega, hCc2, hlamC, by omega, ⟨e₀, he₀, by rw [hcard_k e₀ he₀]⟩, ?_⟩
      intro p hp1 hpk D hD
      have hno := no_chips_contractSet_of_isMultViolator_with_copy hnorm hp1 (by omega)
        ⟨hC, hC2, hCeq⟩ hcopy
      rcases hD with hsm | hbg
      · exact hno.1 (fun X hX => hno_lt p hp1 hpk X (Or.inl hX)) D hsm
      · exact hno.2 (fun X hX => hno_lt p hp1 hpk X (Or.inr hX)) D hbg
  obtain ⟨hC, hdtwl, hC2, hCc2, hlamC, hVC_hi, ⟨e₀, he₀C, he₀rk⟩, hno_p⟩ := hbase
  have hVCc : (G.contractSet (G.compl C)).verts.card ≤ chipH k := by
    rw [G.verts_contractSet (G.compl C), G.compl_compl hC]; exact hVC_hi
  have hrk : (G.contractSet C).rank ≤ G.rank := by
    unfold rank
    refine Finset.sup_le fun y hy => ?_
    rcases mem_contractSet_edges.mp hy with rfl | ⟨e, heG, _, rfl⟩
    · change (G.bd C).card ≤ G.edges.sup (fun e => (G.inc e).card)
      have : (G.bd C).card = k - 1 := hlamC
      rw [this]
      exact he₀rk.trans (Finset.le_sup (f := fun e => (G.inc e).card) (hC he₀C))
    · exact Finset.le_sup (f := fun e => (G.inc e).card) heG
  have htunb' : (G.contractSet C).IsTangleUnbreakable k := (htunb.contractSet hC hdtwl).1
  have hno_sm' : ∀ D, ¬ (G.contractSet C).IsSmallChip (chipS k) (chipH k) k D := by
    intro D hD
    have hnone : none ∉ D := fun hn => by
      have := hD.2.2.2.2.2 none hn
      rw [lam_contractSet_singleton_none hC, hlamC] at this; omega
    exact hno_sm (expandSet C D) (isSmallChip_expand_of_not_none hC hnone hD).1
  have hno_m3' : ∀ A, (G.contractSet C).IsMultViolator 3 A →
      ∀ y ∈ A, ((G.contractSet C).inc y).card = k - 1 := by
    intro A hA y hy
    by_cases hnone : none ∈ A
    · rw [hA.2.2 y hy none hnone]; exact hlamC
    · let A' : Finset E := expandSet C A
      have hA'sub : A' ⊆ G.edges := expandSet_subset_edges hC hA.1
      have hA'im : A'.image some = A := by
        ext x; simp only [mem_image, A', mem_expandSet]
        constructor
        · rintro ⟨e, ⟨hn, _⟩ | hs, rfl⟩
          · exact (hnone hn).elim
          · exact hs
        · intro hx; cases x with
          | none => exact (hnone hx).elim
          | some e => exact ⟨e, Or.inr hx, rfl⟩
      have hA'card : A'.card = 4 := by
        have := card_image_of_injective A' (Option.some_injective E)
        rw [hA'im] at this; have := hA.2.1; omega
      have hA'viol : G.IsMultViolator 3 A' := by
        refine ⟨hA'sub, hA'card, fun e₁ h1 e₂ h2 => ?_⟩
        have hs1 : some e₁ ∈ A := hA'im ▸ mem_image_of_mem some h1
        have hs2 : some e₂ ∈ A := hA'im ▸ mem_image_of_mem some h2
        exact hA.2.2 (some e₁) hs1 (some e₂) hs2
      cases y with
      | none => exact (hnone hy).elim
      | some e => exact hno_m3 A' hA'viol e (mem_expandSet.mpr (Or.inr hy))
  exact ⟨hC, hdtwl, hC2, hCc2, hlamC, hVCc, hrk, htunb', hno_p, hno_sm', hno_m3'⟩

/-! ## Main Lemma 4.7 mathematics: torso multiplicity, rank, and final unbreakability -/

/-- In a superbranch decomposition `𝒯` of a normal hypergraph `G` with multiplicity `≤ 1` and all
internal adhesions `< k`, no torso `torso(t)` has a multiplicity-`1`-violator of rank `≥ k`
(Korhonen). -/
theorem torso_no_multViolator_ge_k {G : HGraph V E} (𝒯 : SuperbranchDecomp G) {k : ℕ}
    (hnorm : G.IsNormal) (hmult : G.multiplicity ≤ 1)
    (hadh : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      (𝒯.adh x y).card < k)
    {t : 𝒯.ι} (ht : 2 ≤ 𝒯.tree.degree t) :
    ∀ A : Finset 𝒯.ι, (𝒯.torso t).IsMultViolator 1 A → ∀ s ∈ A, ((𝒯.torso t).inc s).card < k := by
  intro A hA s hs
  by_contra hge; push Not at hge
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (by have := hA.2.1; omega : 1 < A.card)
  have hts₁ : 𝒯.tree.Adj t s₁ := 𝒯.mem_nbr.mp (hA.1 hs₁)
  have hts₂ : 𝒯.tree.Adj t s₂ := 𝒯.mem_nbr.mp (hA.1 hs₂)
  have hinc1 : (𝒯.torso t).inc s₁ = (𝒯.torso t).inc s := hA.2.2 s₁ hs₁ s hs
  have hinc2 : (𝒯.torso t).inc s₂ = (𝒯.torso t).inc s := hA.2.2 s₂ hs₂ s hs
  have hlf1 : 𝒯.tree.degree s₁ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := hadh s₁ t hts₁.symm (by omega) ht
    have hcard : (𝒯.adh s₁ t).card = ((𝒯.torso t).inc s).card := congrArg Finset.card hinc1
    omega
  have hlf2 : 𝒯.tree.degree s₂ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := hadh s₂ t hts₂.symm (by omega) ht
    have hcard : (𝒯.adh s₂ t).card = ((𝒯.torso t).inc s).card := congrArg Finset.card hinc2
    omega
  have he1 : 𝒯.leafVal s₁ hlf1 ∈ G.edges := 𝒯.leafVal_mem s₁ hlf1
  have he2 : 𝒯.leafVal s₂ hlf2 ∈ G.edges := 𝒯.leafVal_mem s₂ hlf2
  have he12_ne : 𝒯.leafVal s₁ hlf1 ≠ 𝒯.leafVal s₂ hlf2 := fun heq => by
    have := 𝒯.lmap.injective (Subtype.ext heq : (𝒯.lmap ⟨s₁, hlf1⟩) = 𝒯.lmap ⟨s₂, hlf2⟩)
    exact hne (congrArg Subtype.val this)
  have hbd1 : G.inc (𝒯.leafVal s₁ hlf1) = (𝒯.torso t).inc s₁ := by
    change G.inc (𝒯.leafVal s₁ hlf1) = 𝒯.adh s₁ t
    rw [SuperbranchDecomp.adh, 𝒯.edgeSide_leaf hlf1 hts₁.symm, hnorm.bd_singleton he1]
  have hbd2 : G.inc (𝒯.leafVal s₂ hlf2) = (𝒯.torso t).inc s₂ := by
    change G.inc (𝒯.leafVal s₂ hlf2) = 𝒯.adh s₂ t
    rw [SuperbranchDecomp.adh, 𝒯.edgeSide_leaf hlf2 hts₂.symm, hnorm.bd_singleton he2]
  have hinc_eq : G.inc (𝒯.leafVal s₂ hlf2) = G.inc (𝒯.leafVal s₁ hlf1) := by
    rw [hbd1, hbd2, hinc1, hinc2]
  have h2le : 2 ≤ G.edgeMult (𝒯.leafVal s₁ hlf1) := Finset.one_lt_card.mpr
    ⟨𝒯.leafVal s₁ hlf1, mem_filter.mpr ⟨he1, rfl⟩,
     𝒯.leafVal s₂ hlf2, mem_filter.mpr ⟨he2, hinc_eq⟩, he12_ne⟩
  have hle_m : G.edgeMult (𝒯.leafVal s₁ hlf1) ≤ G.multiplicity :=
    Finset.le_sup (f := G.edgeMult) he1
  omega

/-- If `rank(G) ≤ r` and every internal adhesion of `𝒯` has size `< k`, then `adhSize 𝒯 ≤ max (k - 1) r`
and every torso has rank `≤ max (k - 1) r`. -/
theorem adhSize_le_of_internal_lt {G : HGraph V E} (𝒯 : SuperbranchDecomp G) {k r : ℕ}
    (hr : G.rank ≤ r)
    (hadh : ∀ x y : 𝒯.ι, 𝒯.tree.Adj x y → 2 ≤ 𝒯.tree.degree x → 2 ≤ 𝒯.tree.degree y →
      (𝒯.adh x y).card < k) :
    𝒯.adhSize ≤ max (k - 1) r := by
  refine Finset.sup_le fun p _ => ?_
  split_ifs with hxy
  · by_cases hx : 𝒯.tree.degree p.1 ≤ 1
    · rw [SuperbranchDecomp.adh, 𝒯.edgeSide_leaf hx hxy]
      exact (G.lam_singleton_le_rank (𝒯.leafVal_mem p.1 hx)).trans (hr.trans (le_max_right _ _))
    · by_cases hy : 𝒯.tree.degree p.2 ≤ 1
      · rw [← 𝒯.adh_symm hxy, SuperbranchDecomp.adh, 𝒯.edgeSide_leaf hy hxy.symm]
        exact (G.lam_singleton_le_rank (𝒯.leafVal_mem p.2 hy)).trans (hr.trans (le_max_right _ _))
      · exact (Nat.le_sub_one_of_lt (hadh p.1 p.2 hxy (by omega) (by omega))).trans (le_max_left _ _)
  · exact Nat.zero_le _

/-- Final unbreakability of Main Lemma 4.7: a normal `k`-tangle-unbreakable
hypergraph that either has `≤ 6 · h(k)` vertices or has no `(s(p), h(p), p)`-chips for `1 ≤ p ≤ k`
is `(6 · h(k), k)`-unbreakable. -/
theorem isUnbreakable_six_chipH {G : HGraph V E} {k : ℕ} (hk : 1 ≤ k)
    (hnorm : G.IsNormal) (htunb : G.IsTangleUnbreakable k)
    (hor : G.verts.card ≤ 6 * chipH k ∨
      ∀ p, 1 ≤ p → p ≤ k → ∀ C, ¬ G.IsChip (chipS p) (chipH p) p C) :
    G.IsUnbreakable (6 * chipH k) k := by
  have hk_le : k ≤ 6 * chipH k := by
    have := le_chipU hk; unfold chipH; omega
  rcases hor with hV | hno
  · exact isUnbreakable_of_card_verts_le hV hk_le
  · have hu := G.isUnbreakable_of_no_chips hnorm htunb hno
    have hule : chipU k ≤ 6 * chipH k := by unfold chipH; omega
    exact hu.mono hule le_rfl Subset.rfl

end HGraph

end MinorDecomp
