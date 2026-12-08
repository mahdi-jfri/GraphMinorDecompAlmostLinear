module

public import MinorDecomp.Lean.TangleUnbr
public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Semi-internal connectivity through torsos (for Lemma 9.2)

Lemma 9.2 (`lem:algdownwlsemicon`) splits a node `t` by the internal components of
`E(torso(t)) ∖ {e_p}`, grouped by their boundaries. Each group is semi-internally connected in
`torso(t)` (`HGraph.semiIntComp_props`). To see that the side of the new node is
semi-internally connected in `G`, we prove the needed form directly, for all the sides that the
torso contracts at once:

* `SuperbranchDecomp.expandTorso_isSemiInternallyConnected`: if `C ⊆ E(torso(t))` is
  semi-internally connected in `torso(t)` and the side `ℒ(s→t)` of each `s ∈ C` is
  semi-internally connected in `G`, then `C ▷ 𝒯` is semi-internally connected in `G`.

The proof: let `K` be an internal component of `X = C ▷ 𝒯`. It suffices that `bd(X) ⊆ V(K)`.
An internal component of a side `ℒ(s→t)` that meets `K` lies in `K`, and it has all of `adh(st)`
in its vertex set, so `adh(st) ⊆ V(K)`. Along a walk inside an internal component `D` of `C` in
`torso(t)`, two consecutive hyperedges share a vertex outside `bd(C) = bd(X)`. This vertex joins
the two sides inside `K`. So `V(D) ⊆ V(K)`, and `bd(X) = bd(C) = bd(D) ⊆ V(D)`.

The program of Lemma 9.2 finds the internal components in the arena of the store, not in
`torso(t)`. Two more facts serve it:

* `HGraph.bd_intComp_eq`: the boundary of an internal component `K` of `A` is `V(K) ∩ bd(A)`;
* `HGraph.isSemiInternallyConnected_image`: semi-internal connectivity moves along a renaming
  of hyperedges that keeps the boundaries, up to a renaming of vertices that is one-to-one on
  them.
-/

@[expose] public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The internal adjacency of a set `B ⊆ A ∩ E(G)` is part of the internal adjacency of `A`. -/
lemma intAdj_le_of_subset {G : HGraph V E} {A B : Finset E} (hBA : B ⊆ A) (hBG : B ⊆ G.edges) :
    G.intAdj B ≤ G.intAdj A := by
  intro e₁ e₂ ⟨hne, h1, h2, v, hv, hv1, hv2⟩
  obtain ⟨hvB, hvbd⟩ := Finset.mem_sdiff.mp hv
  refine ⟨hne, hBA h1, hBA h2, v, Finset.mem_sdiff.mpr ⟨G.edgeVerts_mono hBA hvB, fun hvA =>
    hvbd ?_⟩, hv1, hv2⟩
  obtain ⟨_, ⟨g, hgG, hgA, hvg⟩⟩ := mem_bd.mp hvA
  exact mem_bd.mpr ⟨⟨e₁, h1, hBG h1, hv1⟩, ⟨g, hgG, fun hgB => hgA (hBA hgB), hvg⟩⟩

/-- An internal component of a set `B ⊆ A ∩ E(G)` lies in an internal component of `A`. -/
lemma intComp_mono {G : HGraph V E} {A B : Finset E} (hBA : B ⊆ A) (hBG : B ⊆ G.edges) (e : E) :
    G.intComp B e ⊆ G.intComp A e := by
  classical
  intro x hx
  obtain ⟨hxB, hr⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hBA hxB, hr.mono (intAdj_le_of_subset hBA hBG)⟩

/-- The boundary of an internal component `K` of `A ⊆ E(G)` is `V(K) ∩ bd(A)`. -/
lemma bd_intComp_eq {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) (e : E) :
    G.bd (G.intComp A e) = G.edgeVerts (G.intComp A e) ∩ G.bd A := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_inter (G.bd_subset_edgeVerts ((G.intComp_subset A e).trans hA))
      G.intComp_bd_subset
  · intro v hv
    obtain ⟨hvK, hvA⟩ := Finset.mem_inter.mp hv
    obtain ⟨g, hgK, hvg⟩ := mem_edgeVerts.mp hvK
    obtain ⟨_, ⟨f, hfG, hfA, hvf⟩⟩ := mem_bd.mp hvA
    exact mem_bd.mpr ⟨⟨g, hgK, hA (G.intComp_subset A e hgK), hvg⟩,
      ⟨f, hfG, fun h => hfA (G.intComp_subset A e h), hvf⟩⟩

section Image

variable {V' E' : Type*} [DecidableEq V'] [DecidableEq E']
  {G : HGraph V E} {G' : HGraph V' E'} {X : Finset E} {φ : E → E'} {ψ : V → V'} {W : Set V}

/-- Under a renaming of hyperedges that keeps the boundaries, the inclusions between the
boundaries of subsets of `X` are the same on both sides. -/
private lemma bd_image_subset_iff (hψ : Set.InjOn ψ W) (hW : ∀ D ⊆ X, ∀ v ∈ G.bd D, v ∈ W)
    (hbd : ∀ D ⊆ X, G'.bd (D.image φ) = (G.bd D).image ψ) {D₁ D₂ : Finset E} (h₁ : D₁ ⊆ X)
    (h₂ : D₂ ⊆ X) : G'.bd (D₁.image φ) ⊆ G'.bd (D₂.image φ) ↔ G.bd D₁ ⊆ G.bd D₂ := by
  rw [hbd D₁ h₁, hbd D₂ h₂]
  constructor
  · intro h v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem ψ hv))
    rw [hψ (hW D₂ h₂ u hu) (hW D₁ h₁ v hv) huv] at hu
    exact hu
  · exact Finset.image_subset_image

omit [DecidableEq E] in
/-- Pulling back a subset of `D.image φ` to `D`. -/
private lemma image_filter_eq {D : Finset E} {B' : Finset E'} (hB' : B' ⊆ D.image φ) :
    (D.filter fun d => φ d ∈ B').image φ = B' := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨_, hd⟩, rfl⟩; exact hd
  · intro hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hB' hy)
    exact ⟨d, ⟨hd, hy⟩, rfl⟩

/-- Internal connectivity moves forward along the renaming. -/
private lemma isInternallyConnected_image (hψ : Set.InjOn ψ W)
    (hW : ∀ D ⊆ X, ∀ v ∈ G.bd D, v ∈ W) (hbd : ∀ D ⊆ X, G'.bd (D.image φ) = (G.bd D).image ψ)
    {D : Finset E} (hDX : D ⊆ X) (hD : G.IsInternallyConnected D) :
    G'.IsInternallyConnected (D.image φ) := by
  classical
  refine ⟨hD.1.image φ, fun B₁' B₂' hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
  have hs1 : B₁' ⊆ D.image φ := hu ▸ Finset.subset_union_left
  have hs2 : B₂' ⊆ D.image φ := hu ▸ Finset.subset_union_right
  set B₁ := D.filter fun d => φ d ∈ B₁'
  set B₂ := D.filter fun d => φ d ∈ B₂'
  have hB₁X : B₁ ⊆ X := (Finset.filter_subset _ _).trans hDX
  have hB₂X : B₂ ⊆ X := (Finset.filter_subset _ _).trans hDX
  have hi1 : B₁.image φ = B₁' := image_filter_eq hs1
  have hi2 : B₂.image φ = B₂' := image_filter_eq hs2
  refine hD.2 B₁ B₂ ?_ ?_ ?_ ?_ ⟨?_, ?_⟩
  · ext d
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have : φ d ∈ B₁' ∪ B₂' := hu ▸ Finset.mem_image_of_mem φ hd
      rcases Finset.mem_union.mp this with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨hd, h⟩
  · exact Finset.disjoint_left.mpr fun d hd1 hd2 => Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2
  · obtain ⟨y, hy⟩ := h1
    rw [← hi1] at hy
    obtain ⟨d, hd, _⟩ := Finset.mem_image.mp hy
    exact ⟨d, hd⟩
  · obtain ⟨y, hy⟩ := h2
    rw [← hi2] at hy
    obtain ⟨d, hd, _⟩ := Finset.mem_image.mp hy
    exact ⟨d, hd⟩
  · rw [← bd_image_subset_iff hψ hW hbd hB₁X hDX, hi1]; exact hb1
  · rw [← bd_image_subset_iff hψ hW hbd hB₂X hDX, hi2]; exact hb2

/-- Internal connectivity moves back along the renaming. -/
private lemma isInternallyConnected_of_image (hφ : Set.InjOn φ X) (hψ : Set.InjOn ψ W)
    (hW : ∀ D ⊆ X, ∀ v ∈ G.bd D, v ∈ W) (hbd : ∀ D ⊆ X, G'.bd (D.image φ) = (G.bd D).image ψ)
    {D : Finset E} (hDX : D ⊆ X) (hD : G'.IsInternallyConnected (D.image φ)) :
    G.IsInternallyConnected D := by
  classical
  refine ⟨?_, fun B₁ B₂ hu hdisj h1 h2 ⟨hb1, hb2⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := hD.1
    obtain ⟨d, hd, _⟩ := Finset.mem_image.mp hy
    exact ⟨d, hd⟩
  have hB₁X : B₁ ⊆ X := (hu ▸ Finset.subset_union_left : B₁ ⊆ D).trans hDX
  have hB₂X : B₂ ⊆ X := (hu ▸ Finset.subset_union_right : B₂ ⊆ D).trans hDX
  refine hD.2 (B₁.image φ) (B₂.image φ) (by rw [← Finset.image_union, hu]) ?_ (h1.image φ)
    (h2.image φ) ⟨?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨d₂, hd₂, he⟩ := Finset.mem_image.mp hy2
    rw [hφ (hB₂X hd₂) (hB₁X hd₁) he] at hd₂
    exact Finset.disjoint_left.mp hdisj hd₁ hd₂
  · rw [bd_image_subset_iff hψ hW hbd hB₁X hDX]; exact hb1
  · rw [bd_image_subset_iff hψ hW hbd hB₂X hDX]; exact hb2

/-- **Semi-internal connectivity along a renaming.** Let `φ` rename the hyperedges of `X ⊆ E(G)`
one-to-one into `G'`, so that the boundary of the image of each `D ⊆ X` is the image under `ψ`
of the boundary of `D`, with `ψ` one-to-one on these boundaries. Then the image of a
semi-internally connected `C ⊆ X` is semi-internally connected in `G'`. -/
theorem isSemiInternallyConnected_image (hφ : Set.InjOn φ X) (hψ : Set.InjOn ψ W)
    (hW : ∀ D ⊆ X, ∀ v ∈ G.bd D, v ∈ W) (hbd : ∀ D ⊆ X, G'.bd (D.image φ) = (G.bd D).image ψ)
    {C : Finset E} (hCX : C ⊆ X) (hC : G.IsSemiInternallyConnected C) :
    G'.IsSemiInternallyConnected (C.image φ) := by
  classical
  intro K' hK'
  set K := C.filter fun d => φ d ∈ K'
  have hKC : K ⊆ C := Finset.filter_subset _ _
  have hKX : K ⊆ X := hKC.trans hCX
  have hiK : K.image φ = K' := image_filter_eq hK'.1
  have hKic : G.IsInternallyConnected K :=
    isInternallyConnected_of_image hφ hψ hW hbd hKX (hiK ▸ hK'.2.1)
  have hK : G.IsInternalComponent C K := by
    refine ⟨hKC, hKic, fun D hDC hKD hDic => ?_⟩
    have hDX : D ⊆ X := hDC.trans hCX
    have hDi := hK'.2.2 (D.image φ) (Finset.image_subset_image hDC)
      (hiK ▸ Finset.image_subset_image hKD) (isInternallyConnected_image hψ hW hbd hDX hDic)
    rw [← hiK] at hDi
    apply Finset.Subset.antisymm _ hKD
    intro d hd
    obtain ⟨d', hd', he⟩ := Finset.mem_image.mp (hDi ▸ Finset.mem_image_of_mem φ hd)
    rw [hφ (hKX hd') (hDX hd) he] at hd'
    exact hd'
  rw [← hiK, hbd K hKX, hbd C hCX, hC K hK]

end Image

end HGraph

namespace SuperbranchDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : HGraph V E}

/-- **Semi-internal connectivity through a torso** (Lemma 9.1 for all the sides of a torso at
once). If `C ⊆ E(torso(t))` is semi-internally connected in `torso(t)` and the side `ℒ(s→t)` of
each `s ∈ C` is semi-internally connected in `G`, then `C ▷ 𝒯` is semi-internally connected
in `G`. -/
theorem expandTorso_isSemiInternallyConnected (𝒯 : SuperbranchDecomp G) {t : 𝒯.ι}
    (ht : 2 ≤ 𝒯.tree.degree t) {C : Finset 𝒯.ι} (hC : C ⊆ (𝒯.torso t).edges)
    (hsic : (𝒯.torso t).IsSemiInternallyConnected C)
    (hside : ∀ s ∈ C, G.IsSemiInternallyConnected (𝒯.edgeSide s t)) :
    G.IsSemiInternallyConnected (𝒯.expandTorso t C) := by
  classical
  set X := 𝒯.expandTorso t C with hXdef
  have hXG : X ⊆ G.edges := 𝒯.expandTorso_subset t C
  have hbdX : G.bd X = (𝒯.torso t).bd C := (𝒯.bd_torso ht hC).symm
  have hsideX : ∀ s ∈ C, 𝒯.edgeSide s t ⊆ X := fun s hs f hf =>
    Finset.mem_biUnion.mpr ⟨s, Finset.mem_inter.mpr ⟨hs, hC hs⟩, hf⟩
  intro K hK
  obtain ⟨e, heX, rfl⟩ := (G.isInternalComponent_iff_exists_intComp hXG).mp hK
  -- A side that meets the component has its adhesion in the vertices of the component.
  have hA : ∀ s ∈ C, ∀ f ∈ 𝒯.edgeSide s t, f ∈ G.intComp X e →
      𝒯.adh s t ⊆ G.edgeVerts (G.intComp X e) := by
    intro s hs f hfs hfK
    have hsG : 𝒯.edgeSide s t ⊆ G.edges := 𝒯.edgeSide_subset s t
    have hKs := G.intComp_isInternalComponent hsG hfs
    have hbd : G.bd (G.intComp (𝒯.edgeSide s t) f) = 𝒯.adh s t := hside s hs _ hKs
    have hsub : G.intComp (𝒯.edgeSide s t) f ⊆ G.intComp X e := by
      have h1 := G.intComp_mono (hsideX s hs) hsG f
      rwa [G.intComp_eq_of_mem hfK] at h1
    rw [← hbd]
    exact (G.bd_subset_edgeVerts (hKs.1.trans hsG)).trans (G.edgeVerts_mono hsub)
  -- One step inside `C`: the side of the next hyperedge also meets the component.
  have hstep : ∀ s₁ s₂, ((𝒯.torso t).intAdj C).Adj s₁ s₂ →
      (∃ f ∈ 𝒯.edgeSide s₁ t, f ∈ G.intComp X e) → ∃ f ∈ 𝒯.edgeSide s₂ t, f ∈ G.intComp X e := by
    rintro s₁ s₂ ⟨_, h1, h2, v, hv, hv1, hv2⟩ ⟨f₁, hf₁, hf₁K⟩
    obtain ⟨g, hgK, hvg⟩ := HGraph.mem_edgeVerts.mp (hA s₁ h1 f₁ hf₁ hf₁K hv1)
    obtain ⟨⟨f₂, hf₂, -, hvf₂⟩, -⟩ := HGraph.mem_bd.mp (show v ∈ G.bd (𝒯.edgeSide s₂ t) from hv2)
    refine ⟨f₂, hf₂, ?_⟩
    have hgX : g ∈ X := G.intComp_subset X e hgK
    have hf₂X : f₂ ∈ X := hsideX s₂ h2 hf₂
    by_cases hgf : g = f₂
    · rw [← hgf]; exact hgK
    · have hadj : (G.intAdj X).Adj g f₂ := by
        refine ⟨hgf, hgX, hf₂X, v, Finset.mem_sdiff.mpr ⟨HGraph.mem_edgeVerts.mpr
          ⟨f₂, hf₂X, hvf₂⟩, ?_⟩, hvg, hvf₂⟩
        rw [hbdX]; exact (Finset.mem_sdiff.mp hv).2
      have hr : (G.intAdj X).Reachable e g := (Finset.mem_filter.mp hgK).2
      exact Finset.mem_filter.mpr ⟨hf₂X, hr.trans hadj.reachable⟩
  have hwalk : ∀ {a b : 𝒯.ι} (p : ((𝒯.torso t).intAdj C).Walk a b),
      (∃ f ∈ 𝒯.edgeSide a t, f ∈ G.intComp X e) → ∃ f ∈ 𝒯.edgeSide b t, f ∈ G.intComp X e := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun h => ih (hstep _ _ hab h)
  -- The internal component `D` of `C` in the torso that holds the side of `e`.
  obtain ⟨s₀, hs₀, hes₀⟩ := Finset.mem_biUnion.mp heX
  have hs₀C : s₀ ∈ C := (Finset.mem_inter.mp hs₀).1
  have hDic := (𝒯.torso t).intComp_isInternalComponent hC hs₀C
  have hbdD : (𝒯.torso t).bd ((𝒯.torso t).intComp C s₀) = (𝒯.torso t).bd C := hsic _ hDic
  have hVD : (𝒯.torso t).edgeVerts ((𝒯.torso t).intComp C s₀) ⊆ G.edgeVerts (G.intComp X e) := by
    intro v hv
    obtain ⟨s, hsD, hvs⟩ := HGraph.mem_edgeVerts.mp hv
    have hsC : s ∈ C := (𝒯.torso t).intComp_subset C s₀ hsD
    obtain ⟨w⟩ := (Finset.mem_filter.mp hsD).2
    obtain ⟨f, hf, hfK⟩ := hwalk w ⟨e, hes₀, G.mem_intComp_self heX⟩
    exact hA s hsC f hf hfK hvs
  have hbdK : G.bd X ⊆ G.edgeVerts (G.intComp X e) := by
    rw [hbdX, ← hbdD]
    exact ((𝒯.torso t).bd_subset_edgeVerts (hDic.1.trans hC)).trans hVD
  apply Finset.Subset.antisymm G.intComp_bd_subset
  intro v hv
  obtain ⟨_, ⟨f, hfG, hfX, hvf⟩⟩ := HGraph.mem_bd.mp hv
  obtain ⟨g, hgK, hvg⟩ := HGraph.mem_edgeVerts.mp (hbdK hv)
  exact HGraph.mem_bd.mpr ⟨⟨g, hgK, hXG (G.intComp_subset X e hgK), hvg⟩,
    ⟨f, hfG, fun hfK => hfX (G.intComp_subset X e hfK), hvf⟩⟩

end SuperbranchDecomp

end MinorDecomp
