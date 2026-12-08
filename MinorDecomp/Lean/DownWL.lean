module

public import MinorDecomp.Lean.TangleUnbr
public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Downwards well-linked decomposition (Korhonen, Section 9, mathematics)

This file formalizes the mathematical lemmas of Section 9 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* **Lemma 9.7** (`lem:expdownwardsunbrk`, `SuperbranchDecomp.isUnbreakableSet_union_children`):
  collapsing a set `Q` of semi-internally connected children of size `≤ h` into an internal node
  `t` whose torso has multiplicity `≤ 3` and whose bag is `(2k, k)`-unbreakable yields a
  `(h · 3 · 2^{3k}, k)`-unbreakable vertex set in `G`.
-/

@[expose] public section

namespace MinorDecomp

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

namespace HGraph

end HGraph

/-! ## Korhonen, Lemma 9.7 (`lem:expdownwardsunbrk`) -/

namespace SuperbranchDecomp

/-- **Korhonen, Lemma 9.7 (`lem:expdownwardsunbrk`):**
> Let `𝒯 = (T, ℒ)` be a superbranch decomposition of a hypergraph `G`, `t ∈ V_int(T)`, `k ≥ 1`,
> and `h ≥ 1`. Let `Q ⊆ N_T(t)` be a set of internal neighbours of `t` such that:
> * for each `c ∈ Q`, `ℒ(ct⃗)` is semi-internally connected and `|V(c)| ≤ h`,
> * the multiplicity of `torso(t)` is at most `3`,
> * `V(t)` is `(2k, k)`-unbreakable in `G`, and
> * `adhsize(𝒯) ≤ 2k`.
> Then `V(t) ∪ ⋃_{c ∈ Q} V(c)` is `(h · 3 · 2^{3k}, k)`-unbreakable in `G`. -/
theorem isUnbreakableSet_union_children {G : HGraph V E} (𝒯 : SuperbranchDecomp G)
    {t : 𝒯.ι} (_ht : 2 ≤ 𝒯.tree.degree t) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    {Q : Finset 𝒯.ι} (hQ_nbr : Q ⊆ 𝒯.tree.neighborFinset t)
    (hQ_props : ∀ c ∈ Q, G.IsSemiInternallyConnected (𝒯.edgeSide c t) ∧ (𝒯.bag c).card ≤ h)
    (hmult : (𝒯.torso t).multiplicity ≤ 3)
    (hunbr : G.IsUnbreakableSet (2 * k) k (𝒯.bag t))
    (_hadh : 𝒯.adhSize ≤ 2 * k) :
    G.IsUnbreakableSet (h * 3 * 2 ^ (3 * k)) k (𝒯.bag t ∪ Q.biUnion fun c => 𝒯.bag c) := by
  classical
  let X := 𝒯.bag t ∪ Q.biUnion fun c => 𝒯.bag c
  intro A hA hlamA
  -- By `(2k, k)`-unbreakability of `V(t)`, assume WLOG `|V(A) ∩ V(t)| < 2k` (via a symmetric helper).
  have hside : ∀ (S : Finset E), S ⊆ G.edges → G.lam S < k →
      (G.edgeVerts S ∩ 𝒯.bag t).card < 2 * k →
      (G.edgeVerts S ∩ X).card < h * 3 * 2 ^ (3 * k) := by
    intro S hS hlamS hSVt
    -- Partition `P = {c ∈ Q : ((bag c \ adh c t) ∩ V(S)).Nonempty}` into:
    -- * `P₁`: those with `∃ v ∈ adh c t, v ∉ V(S)` (Claim 9.8: `|P₁| ≤ k - 1`), and
    -- * `P₂`: those with `adh c t ⊆ V(S) ∩ V(t)` (`|P₂| ≤ 3 * 2^(2k)` by multiplicity `≤ 3`).
    let P := Q.filter fun c => ((𝒯.bag c \ 𝒯.adh c t) ∩ G.edgeVerts S).Nonempty
    let P₁ := P.filter fun c => ¬ 𝒯.adh c t ⊆ G.edgeVerts S
    let P₂ := P.filter fun c => 𝒯.adh c t ⊆ G.edgeVerts S
    -- Claim 9.8 (`lem:expdownwardsunbrk:claim2`): `|P₁| < k`.
    have hP1_card : P₁.card < k := by
      -- For each `c ∈ P₁`, find a witness vertex `w c ∈ G.bd S ∩ (G.edgeVerts (edgeSide c t) \ adh c t)`.
      have hex_w : ∀ c ∈ P₁, ∃ w ∈ G.bd S, w ∈ G.edgeVerts (𝒯.edgeSide c t) \ 𝒯.adh c t := by
        intro c hc
        have hcP := (Finset.mem_filter.mp hc).1
        have hcNotSub := (Finset.mem_filter.mp hc).2
        have hcQ := (Finset.mem_filter.mp hcP).1
        have hne_int := (Finset.mem_filter.mp hcP).2
        have htc : 𝒯.tree.Adj t c := 𝒯.mem_nbr.mp (hQ_nbr hcQ)
        obtain ⟨u, hu⟩ := hne_int
        have huBag := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
        have huNotAdh := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2
        have huS := (Finset.mem_inter.mp hu).2
        have huSide : u ∈ G.edgeVerts (𝒯.edgeSide c t) :=
          𝒯.bag_subset_edgeVerts_edgeSide htc.symm huBag
        -- Every edge incident to `u` lies in `𝒯.edgeSide c t` (since `u ∉ adh c t = bd (edgeSide c t)`).
        obtain ⟨e₁, he₁S, hue₁⟩ := HGraph.mem_edgeVerts.mp huS
        have he₁_side : e₁ ∈ 𝒯.edgeSide c t := by
          by_contra hnot
          obtain ⟨e', he'side, hue'⟩ := HGraph.mem_edgeVerts.mp huSide
          exact huNotAdh (HGraph.mem_bd.mpr ⟨⟨e', he'side, 𝒯.edgeSide_subset c t he'side, hue'⟩,
            ⟨e₁, hS he₁S, hnot, hue₁⟩⟩)
        let K := G.intComp (𝒯.edgeSide c t) e₁
        have hK_ic := G.intComp_isInternalComponent (𝒯.edgeSide_subset c t) he₁_side
        have hK_bd : G.bd K = 𝒯.adh c t := (hQ_props c hcQ).1 K hK_ic
        obtain ⟨v, hvAdh, hvNotS⟩ := Finset.not_subset.mp hcNotSub
        have hvK : v ∈ G.bd K := hK_bd.symm ▸ hvAdh
        obtain ⟨⟨e₂, he₂K, _, hve₂⟩, _⟩ := HGraph.mem_bd.mp hvK
        have he₂NotS : e₂ ∉ S := fun h => hvNotS (HGraph.mem_edgeVerts.mpr ⟨e₂, h, hve₂⟩)
        -- Split `K` into `K ∩ S` (contains `e₁`) and `K \ S` (contains `e₂`).
        have h1ne : (K ∩ S).Nonempty :=
          ⟨e₁, Finset.mem_inter.mpr ⟨G.mem_intComp_self he₁_side, he₁S⟩⟩
        have h2ne : (K \ S).Nonempty := ⟨e₂, Finset.mem_sdiff.mpr ⟨he₂K, he₂NotS⟩⟩
        have hnot_both : ¬ (G.bd (K ∩ S) ⊆ G.bd K ∧ G.bd (K \ S) ⊆ G.bd K) :=
          hK_ic.2.1.2 (K ∩ S) (K \ S)
            (by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)
            (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right) h1ne h2ne
        have hex_w' : ∃ w, (w ∈ G.bd (K ∩ S) ∨ w ∈ G.bd (K \ S)) ∧ w ∉ G.bd K := by
          by_contra hall; push Not at hall
          exact hnot_both ⟨fun w hw => hall w (Or.inl hw), fun w hw => hall w (Or.inr hw)⟩
        obtain ⟨w, hw_or, hwNotK⟩ := hex_w'
        have hw_in_K : w ∈ G.edgeVerts K := by
          rcases hw_or with h | h
          · exact G.edgeVerts_mono Finset.inter_subset_left
              (G.bd_subset_edgeVerts (Finset.inter_subset_left.trans (hK_ic.1.trans (𝒯.edgeSide_subset c t))) h)
          · exact G.edgeVerts_mono Finset.sdiff_subset
              (G.bd_subset_edgeVerts (Finset.sdiff_subset.trans (hK_ic.1.trans (𝒯.edgeSide_subset c t))) h)
        have hw_bdS : w ∈ G.bd S := by
          rcases hw_or with h | h
          · obtain ⟨⟨x₁, hx₁, hx₁G, hwx₁⟩, ⟨x₂, hx₂G, hx₂not, hwx₂⟩⟩ := HGraph.mem_bd.mp h
            have hx₂K : x₂ ∈ K := by
              by_contra hnotK
              exact hwNotK (HGraph.mem_bd.mpr ⟨⟨x₁, (Finset.mem_inter.mp hx₁).1, hx₁G, hwx₁⟩,
                ⟨x₂, hx₂G, hnotK, hwx₂⟩⟩)
            have hx₂notS : x₂ ∉ S := fun hS2 => hx₂not (Finset.mem_inter.mpr ⟨hx₂K, hS2⟩)
            exact HGraph.mem_bd.mpr ⟨⟨x₁, (Finset.mem_inter.mp hx₁).2, hx₁G, hwx₁⟩,
              ⟨x₂, hx₂G, hx₂notS, hwx₂⟩⟩
          · obtain ⟨⟨x₁, hx₁, hx₁G, hwx₁⟩, ⟨x₂, hx₂G, hx₂not, hwx₂⟩⟩ := HGraph.mem_bd.mp h
            have hx₂K : x₂ ∈ K := by
              by_contra hnotK
              exact hwNotK (HGraph.mem_bd.mpr ⟨⟨x₁, (Finset.mem_sdiff.mp hx₁).1, hx₁G, hwx₁⟩,
                ⟨x₂, hx₂G, hnotK, hwx₂⟩⟩)
            have hx₂S : x₂ ∈ S := by
              by_contra hnotS; exact hx₂not (Finset.mem_sdiff.mpr ⟨hx₂K, hnotS⟩)
            exact HGraph.mem_bd.mpr ⟨⟨x₂, hx₂S, hx₂G, hwx₂⟩,
              ⟨x₁, hx₁G, (Finset.mem_sdiff.mp hx₁).2, hwx₁⟩⟩
        exact ⟨w, hw_bdS, Finset.mem_sdiff.mpr
          ⟨G.edgeVerts_mono hK_ic.1 hw_in_K, hK_bd ▸ hwNotK⟩⟩
      choose w hw_bd hw_int using hex_w
      -- The map `c ↦ w c` is injective on `P₁` into `G.bd S`!
      have hinj : ∀ c₁ (h1 : c₁ ∈ P₁) c₂ (h2 : c₂ ∈ P₁), w c₁ h1 = w c₂ h2 → c₁ = c₂ := by
        intro c₁ h1 c₂ h2 heq
        by_contra hne
        have htc1 := 𝒯.mem_nbr.mp (hQ_nbr (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
        have htc2 := 𝒯.mem_nbr.mp (hQ_nbr (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
        obtain ⟨e₁, he₁, hwe₁⟩ := HGraph.mem_edgeVerts.mp (Finset.mem_sdiff.mp (hw_int c₁ h1)).1
        obtain ⟨e₂, he₂, hwe₂⟩ := HGraph.mem_edgeVerts.mp (heq ▸ (Finset.mem_sdiff.mp (hw_int c₂ h2)).1)
        have he₂_not : e₂ ∉ 𝒯.edgeSide c₁ t :=
          Finset.disjoint_right.mp (𝒯.edgeSide_disjoint_of_ne htc1 htc2 hne) he₂
        exact (Finset.mem_sdiff.mp (hw_int c₁ h1)).2
          (HGraph.mem_bd.mpr ⟨⟨e₁, he₁, 𝒯.edgeSide_subset c₁ t he₁, hwe₁⟩,
            ⟨e₂, 𝒯.edgeSide_subset c₂ t he₂, he₂_not, hwe₂⟩⟩)
      have hcard_le : P₁.card ≤ (G.bd S).card := by
        let f : P₁ → G.bd S := fun c => ⟨w c.1 c.2, hw_bd c.1 c.2⟩
        have hf : Function.Injective f := fun a b hab =>
          Subtype.ext (hinj a.1 a.2 b.1 b.2 (congrArg Subtype.val hab))
        simpa using Fintype.card_le_of_injective f hf
      exact lt_of_le_of_lt hcard_le hlamS
    -- Bound `|P₂| ≤ 3 * 2 ^ (2 * k)` using `multiplicity (torso t) ≤ 3` and `|V(S) ∩ V(t)| < 2k`.
    have hP2_card : P₂.card ≤ 3 * 2 ^ (2 * k) := by
      let SVt := G.edgeVerts S ∩ 𝒯.bag t
      have hSVt_pow : SVt.powerset.card ≤ 2 ^ (2 * k) := by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by omega) (le_of_lt hSVt)
      have hP2_cover : P₂ ⊆ SVt.powerset.biUnion (fun B => P₂.filter fun c => 𝒯.adh c t = B) := by
        intro c hc
        have hcP := (Finset.mem_filter.mp hc).1
        have hcSubS := (Finset.mem_filter.mp hc).2
        have hcQ := (Finset.mem_filter.mp hcP).1
        have hsub_Vt : 𝒯.adh c t ⊆ 𝒯.bag t := by
          have htc : 𝒯.tree.Adj t c := 𝒯.mem_nbr.mp (hQ_nbr hcQ)
          rw [𝒯.adh_symm htc]
          exact 𝒯.adh_subset_bag_left htc
        exact Finset.mem_biUnion.mpr ⟨𝒯.adh c t,
          Finset.mem_powerset.mpr (Finset.subset_inter hcSubS hsub_Vt),
          Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
      have hfiber_le : ∀ B : Finset V, (P₂.filter fun c => 𝒯.adh c t = B).card ≤ 3 := by
        intro B
        by_cases hne : (P₂.filter fun c => 𝒯.adh c t = B).Nonempty
        · obtain ⟨c₀, hc₀⟩ := hne
          have hc₀N : c₀ ∈ (𝒯.torso t).edges :=
            hQ_nbr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc₀).1).1).1
          have hB_eq : (𝒯.torso t).inc c₀ = B := (Finset.mem_filter.mp hc₀).2
          have hsub_mult : P₂.filter (fun c => 𝒯.adh c t = B) ⊆
              (𝒯.torso t).edges.filter (fun c => (𝒯.torso t).inc c = (𝒯.torso t).inc c₀) := by
            intro c hc
            exact Finset.mem_filter.mpr
              ⟨hQ_nbr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1,
               (Finset.mem_filter.mp hc).2.trans hB_eq.symm⟩
          have h1 : (P₂.filter fun c => 𝒯.adh c t = B).card ≤ (𝒯.torso t).edgeMult c₀ :=
            Finset.card_le_card hsub_mult
          have h2 : (𝒯.torso t).edgeMult c₀ ≤ (𝒯.torso t).multiplicity :=
            Finset.le_sup (f := (𝒯.torso t).edgeMult) hc₀N
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega
      calc P₂.card ≤ (SVt.powerset.biUnion fun B => P₂.filter fun c => 𝒯.adh c t = B).card :=
            Finset.card_le_card hP2_cover
        _ ≤ ∑ B ∈ SVt.powerset, (P₂.filter fun c => 𝒯.adh c t = B).card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ SVt.powerset, 3 := Finset.sum_le_sum fun B _ => hfiber_le B
        _ = SVt.powerset.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (2 * k) * 3 := Nat.mul_le_mul_right 3 hSVt_pow
        _ = 3 * 2 ^ (2 * k) := mul_comm _ _
    have hP_card : P.card ≤ (k - 1) + 3 * 2 ^ (2 * k) := by
      have hsplit : P₁.card + P₂.card = P.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      omega
    -- Every vertex of `V(S) ∩ X` lies in `(V(S) ∩ V(t)) ∪ ⋃_{c ∈ P} V(c)`.
    have hcover : G.edgeVerts S ∩ X ⊆ (G.edgeVerts S ∩ 𝒯.bag t) ∪ P.biUnion (fun c => 𝒯.bag c) := by
      intro v hv
      have hvS := (Finset.mem_inter.mp hv).1
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).2 with hvt | hvc
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvS, hvt⟩)
      · obtain ⟨c, hcQ, hvBag⟩ := Finset.mem_biUnion.mp hvc
        by_cases hvAdh : v ∈ 𝒯.adh c t
        · have htc : 𝒯.tree.Adj t c := 𝒯.mem_nbr.mp (hQ_nbr hcQ)
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨hvS, 𝒯.adh_subset_bag_left htc (𝒯.adh_symm htc ▸ hvAdh)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_filter.mpr ⟨hcQ, ⟨v, Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hvBag, hvAdh⟩, hvS⟩⟩⟩, hvBag⟩)
    have hbound : (G.edgeVerts S ∩ X).card ≤ (G.edgeVerts S ∩ 𝒯.bag t).card + h * P.card := by
      calc (G.edgeVerts S ∩ X).card
          ≤ ((G.edgeVerts S ∩ 𝒯.bag t) ∪ P.biUnion fun c => 𝒯.bag c).card := Finset.card_le_card hcover
        _ ≤ (G.edgeVerts S ∩ 𝒯.bag t).card + (P.biUnion fun c => 𝒯.bag c).card := Finset.card_union_le _ _
        _ ≤ (G.edgeVerts S ∩ 𝒯.bag t).card + ∑ c ∈ P, (𝒯.bag c).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (G.edgeVerts S ∩ 𝒯.bag t).card + ∑ _c ∈ P, h :=
            Nat.add_le_add_left (Finset.sum_le_sum fun c hc => (hQ_props c (Finset.mem_filter.mp hc).1).2) _
        _ = (G.edgeVerts S ∩ 𝒯.bag t).card + h * P.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Final arithmetic: `2k + h * ((k - 1) + 3 * 2^(2k)) < h * 3 * 2^(3k)` for `k ≥ 1`, `h ≥ 1`.
    have hpow2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hpow_gt : k < 2 ^ (2 * k) := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : 2 ^ (3 * k) = 2 ^ k * 2 ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 2 * k + h * ((k - 1) + 3 * 2 ^ (2 * k)) < h * 3 * 2 ^ (3 * k) := by
      have h2k : 2 * k ≤ h * (2 * k) := Nat.le_mul_of_pos_left _ hh
      have hsum : h * (2 * k) + h * ((k - 1) + 3 * 2 ^ (2 * k)) =
          h * (2 * k + (k - 1) + 3 * 2 ^ (2 * k)) := by
        rw [← Nat.mul_add, Nat.add_assoc]
      have hlt_inner : 2 * k + (k - 1) + 3 * 2 ^ (2 * k) < 3 * (2 * 2 ^ (2 * k)) := by omega
      have hmul1 : h * (2 * k + (k - 1) + 3 * 2 ^ (2 * k)) < h * (3 * (2 * 2 ^ (2 * k))) :=
        Nat.mul_lt_mul_of_pos_left hlt_inner hh
      have hmul2 : h * (3 * (2 * 2 ^ (2 * k))) ≤ h * 3 * 2 ^ (3 * k) := by
        rw [hpow3, Nat.mul_assoc]
        exact Nat.mul_le_mul_left h (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hpow2))
      omega
    have h2 : h * P.card ≤ h * ((k - 1) + 3 * 2 ^ (2 * k)) := Nat.mul_le_mul_left h hP_card
    omega
  rcases hunbr A hA hlamA with h1 | h2
  · exact Or.inl (hside A hA hlamA h1)
  · exact Or.inr (hside (G.compl A) (G.compl_subset A) (by rwa [G.lam_compl]) h2)

end SuperbranchDecomp

end MinorDecomp
