module

public import MinorDecomp.Lean.Bodlaender
public import MinorDecomp.Lean.UnbrLeanMergeEquiv
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.5 for the decomposition the program writes

Korhonen's Lemma 5.5 (`lem:bodlputbacksimplhighdeg`): let `I` be an
independent set of `I_k`-simplicial vertices of degree `≥ k`, and let `𝒯` be a `k`-lean tree
decomposition of `G * I`. Insert each `v ∈ I` into a bag that contains `N(v)`. The result is a
`(k, k)`-unbreakable tree decomposition of `G` with adhesion size `< k`.

The program builds one particular decomposition, `bigLiftTD`: node `t` gets the bag of `𝒯` mapped to
`G` by `φ`, followed by the list `ex t` of the vertices `v ∈ I` sent to `t` (`par v = t`).
`bigLiftTD_spec` proves the lemma for it, by the steps of the paper: the tree is the tree of `𝒯`,
each `v ∈ I` is in one bag only, and a cut of least order that breaks a bag gives a cut of `G * I`
that breaks the old bag. -/

@[expose] public section

namespace MinorDecomp

/-- The decomposition of Lemma 5.5 as the program writes it: node `t` gets the bag of `D` mapped
by `φ = phl[·]`, followed by the list `ex t`; the tree is the tree of `D`. -/
def bigLiftTD (phl : List ℕ) (ex : ℕ → List ℕ) (D : TreeDecomp) : TreeDecomp where
  bags := (List.range D.k).map fun t => (D.bags.getD t []).map (fun x => phl.getD x 0) ++ ex t
  treeEdges := D.treeEdges

end MinorDecomp

end

public section

namespace MinorDecomp

section

variable {phl : List ℕ} {ex : ℕ → List ℕ} {D : TreeDecomp}

lemma bigLiftTD_k : (bigLiftTD phl ex D).k = D.k := by
  simp [bigLiftTD, TreeDecomp.k]

lemma bigLiftTD_bag {t : ℕ} (ht : t < D.k) :
    (bigLiftTD phl ex D).bag t = (D.bag t).image (fun x => phl.getD x 0) ∪ (ex t).toFinset := by
  classical
  simp only [TreeDecomp.bag, bigLiftTD]
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range]
  ext v; simp

/-- The tree of `bigLiftTD` is the tree of `D`. -/
lemma bigLiftTD_adj (i j : Fin D.k) :
    (bigLiftTD phl ex D).tree.Adj (Fin.cast bigLiftTD_k.symm i) (Fin.cast bigLiftTD_k.symm j) ↔
      D.tree.Adj i j := by
  simp only [TreeDecomp.tree, bigLiftTD, ne_eq, Fin.ext_iff]
  rfl

end

section Spec

variable {G G' : Graph} {k : ℕ} {phl : List ℕ} {ex : ℕ → List ℕ} {Il : List ℕ} {par : ℕ → ℕ}
  {D : TreeDecomp}

/-- **The decomposition of Lemma 5.5 is a tree decomposition of `G` with adhesion size `< k`, and
it is `(k, k)`-unbreakable.** -/
theorem bigLiftTD_spec (hG : G.IsValid) (hInd : G.IsIndepSet Il.toFinset)
    (hSimp : ∀ w ∈ Il, G.IsIkSimplicial k w ∧ k ≤ (G.nbrFinset w).card)
    (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0)) (hlean : D.IsLean G' k)
    (hpar : ∀ v ∈ Il, par v < D.k ∧ G.nbrFinset v ⊆ (D.bag (par v)).image fun x => phl.getD x 0)
    (hex : ∀ t < D.k, ∀ v, v ∈ ex t ↔ v ∈ Il ∧ par v = t) :
    (bigLiftTD phl ex D).IsTreeDecomposition G ∧
      (bigLiftTD phl ex D).IsUnbreakable G k k ∧
      ∀ s t : Fin (bigLiftTD phl ex D).k, (bigLiftTD phl ex D).tree.Adj s t →
        ((bigLiftTD phl ex D).bag s ∩ (bigLiftTD phl ex D).bag t).card < k := by
  classical
  set φ : ℕ → ℕ := fun x => phl.getD x 0 with hφ
  set I : Finset ℕ := Il.toFinset with hI
  set Dstar := bigLiftTD phl ex D with hDstar_def
  have hD' : D.IsTreeDecomposition G' := hlean.1
  have hkk : Dstar.k = D.k := bigLiftTD_k
  let σ : Fin D.k ≃ Fin Dstar.k := (Fin.castOrderIso hkk.symm).toEquiv
  have hσ : ∀ i, (σ i).1 = i.1 := fun _ => rfl
  let B' : Fin D.k → Finset ℕ := fun t => (D.bag t.1).image φ ∪ I.filter (fun v => par v = t.1)
  have hbag : ∀ i, Dstar.bag (σ i) = B' i := by
    intro i
    rw [hσ, bigLiftTD_bag i.2]
    congr 1
    ext v
    simp only [List.mem_toFinset, Finset.mem_filter, hI]
    exact hex i.1 i.2 v
  have hadj : ∀ i j, Dstar.tree.Adj (σ i) (σ j) ↔ D.tree.Adj i j := fun i j => bigLiftTD_adj i j
  have hbag' : ∀ j : Fin Dstar.k, Dstar.bag j = B' (σ.symm j) := fun j => by
    rw [← hbag, Equiv.apply_symm_apply]
  have hparI : ∀ v (hv : v ∈ I), par v < D.k := fun v hv => (hpar v (List.mem_toFinset.mp hv)).1
  have hparN : ∀ v ∈ I, G.nbrFinset v ⊆ (D.bag (par v)).image φ :=
    fun v hv => (hpar v (List.mem_toFinset.mp hv)).2
  have hInd' : G.IsIndepSet I := hInd
  have hmem_par : ∀ v (hv : v ∈ I), v ∈ B' ⟨par v, hparI v hv⟩ :=
    fun v hv => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, rfl⟩)
  -- the four conditions on the bags, over the tree of `D`
  have hB'_sub : ∀ t : Fin D.k, B' t ⊆ Finset.range G.n := by
    intro t u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_sdiff.mp (he.2.1 x (hD'.2.2.2.2.1 t x hx))).1
    · exact hInd.1 (Finset.mem_filter.mp h2).1
  have hB'_cov : ∀ v < G.n, ∃ t : Fin D.k, v ∈ B' t := by
    intro v hv
    by_cases hvI : v ∈ I
    · exact ⟨⟨par v, hparI v hvI⟩, hmem_par v hvI⟩
    · obtain ⟨x, hx_lt, hfx⟩ := he.2.2.2.1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, hvI⟩)
      obtain ⟨t, ht⟩ := hD'.2.2.2.2.2.1 x hx_lt
      exact ⟨t, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, ht, hfx⟩)⟩
  have hB'_edge : ∀ e ∈ G.edges, ∃ t : Fin D.k, e.1 ∈ B' t ∧ e.2 ∈ B' t := by
    intro e he_mem
    by_cases hloop : e.1 = e.2
    · obtain ⟨t, ht⟩ := hB'_cov e.1 (hG e he_mem).1; exact ⟨t, ht, hloop ▸ ht⟩
    · have hadjG : G.adj.Adj e.1 e.2 := ⟨hloop, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
      by_cases h1 : e.1 ∈ I
      · exact ⟨⟨par e.1, hparI _ h1⟩, hmem_par _ h1,
          Finset.mem_union_left _ (hparN e.1 h1 ((Graph.mem_nbrFinset hG).mpr hadjG))⟩
      · by_cases h2 : e.2 ∈ I
        · exact ⟨⟨par e.2, hparI _ h2⟩,
            Finset.mem_union_left _ (hparN e.2 h2 ((Graph.mem_nbrFinset hG).mpr hadjG.symm)),
            hmem_par _ h2⟩
        · obtain ⟨x, hx_lt, hfx⟩ := he.2.2.2.1 e.1
            (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hG e he_mem).1, h1⟩)
          obtain ⟨y, hy_lt, hfy⟩ := he.2.2.2.1 e.2
            (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hG e he_mem).2, h2⟩)
          have hxy : x ≠ y := fun h => hloop (by rw [← hfx, ← hfy, h])
          obtain ⟨_, e', he', hj'⟩ := (he.2.2.2.2 x y).mpr
            ⟨hx_lt, hy_lt, hxy, Or.inl (by rw [hfx, hfy]; exact hadjG)⟩
          obtain ⟨t, ht1, ht2⟩ := hD'.2.2.2.2.2.2.1 e' he'
          refine ⟨t, Finset.mem_union_left _ ?_, Finset.mem_union_left _ ?_⟩
          · rcases hj' with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact Finset.mem_image.mpr ⟨x, h1' ▸ ht1, hfx⟩
            · exact Finset.mem_image.mpr ⟨x, h2' ▸ ht2, hfx⟩
          · rcases hj' with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact Finset.mem_image.mpr ⟨y, h2' ▸ ht2, hfy⟩
            · exact Finset.mem_image.mpr ⟨y, h1' ▸ ht1, hfy⟩
  have hB'_conn : ∀ v < G.n, (D.tree.induce {t : Fin D.k | v ∈ B' t}).Connected := by
    intro v hv
    by_cases hvI : v ∈ I
    · have honly : ∀ t : Fin D.k, v ∈ B' t → t = ⟨par v, hparI v hvI⟩ := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp h1
          exact ((Finset.mem_sdiff.mp (he.2.1 x (hD'.2.2.2.2.1 t x hx))).2 (hfx ▸ hvI)).elim
        · exact Fin.ext (Finset.mem_filter.mp h2).2.symm
      have : Nonempty {t : Fin D.k | v ∈ B' t} := ⟨⟨_, hmem_par v hvI⟩⟩
      refine ⟨fun a b => ?_⟩
      have hab : a = b := Subtype.ext ((honly a.1 a.2).trans (honly b.1 b.2).symm)
      rw [hab]
    · obtain ⟨x, hx_lt, hfx⟩ := he.2.2.2.1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, hvI⟩)
      have hiff : ∀ t : Fin D.k, v ∈ B' t ↔ x ∈ D.bag t.1 := fun t => by
        simp only [B', Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨y, hy, hfy⟩ | ⟨hvI', _⟩)
          · have : y = x := he.2.2.1 y (hD'.2.2.2.2.1 t y hy) x hx_lt (hfy.trans hfx.symm)
            rwa [← this]
          · exact (hvI hvI').elim
        · intro hx; exact Or.inl ⟨x, hx, hfx⟩
      have heq_set : ({t : Fin D.k | v ∈ B' t} : Set (Fin D.k)) =
          {t : Fin D.k | x ∈ D.bag t.1} := by
        ext t; exact hiff t
      rw [heq_set]; exact hD'.2.2.2.2.2.2.2 x hx_lt
  -- the tree decomposition, through `σ`
  have hDstar : Dstar.IsTreeDecomposition G := by
    refine ⟨fun e he' => by rw [hkk]; exact hD'.1 e he', hD'.2.1,
      (TreeDecomp.treeIsoOfEquiv σ hadj).isTree_iff.mp hD'.2.2.1, fun h0 => ?_,
      fun t v hv => Finset.mem_range.mp (hB'_sub _ (hbag' t ▸ hv)), fun v hv => ?_,
      fun e he' => ?_, fun v hv => ?_⟩
    · rw [hkk]
      refine hD'.2.2.2.1 ?_
      by_contra hne
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp (he.2.1 0 (Nat.pos_of_ne_zero hne))).1
      omega
    · obtain ⟨t, ht⟩ := hB'_cov v hv
      exact ⟨σ t, by rw [hbag]; exact ht⟩
    · obtain ⟨t, h1, h2⟩ := hB'_edge e he'
      exact ⟨σ t, by rw [hbag]; exact h1, by rw [hbag]; exact h2⟩
    · let isoV : D.tree.induce {t : Fin D.k | v ∈ B' t} ≃g
          Dstar.tree.induce {t : Fin Dstar.k | v ∈ Dstar.bag t} :=
        { toFun := fun t => ⟨σ t.1, by
            change v ∈ Dstar.bag (σ t.1); rw [hbag]; exact t.2⟩
          invFun := fun t => ⟨σ.symm t.1, by
            change v ∈ B' (σ.symm t.1); rw [← hbag']; exact t.2⟩
          left_inv := fun t => Subtype.ext (σ.symm_apply_apply t.1)
          right_inv := fun t => Subtype.ext (σ.apply_symm_apply t.1)
          map_rel_iff' := fun {a b} => hadj a.1 b.1 }
      exact isoV.connected_iff.mp (hB'_conn v hv)
  -- adhesions
  have hadh_star : ∀ s t : Fin Dstar.k, Dstar.tree.Adj s t →
      (Dstar.bag s ∩ Dstar.bag t).card < k := by
    intro s0 t0 hst
    set s' := σ.symm s0
    set t' := σ.symm t0
    have hs0 : s0 = σ s' := (σ.apply_symm_apply s0).symm
    have ht0 : t0 = σ t' := (σ.apply_symm_apply t0).symm
    rw [hs0, ht0] at hst ⊢
    have hadjD := (hadj s' t').mp hst
    have hne : s' ≠ t' := hadjD.ne
    rw [hbag, hbag]
    have hsub : B' s' ∩ B' t' ⊆ (D.bag s'.1 ∩ D.bag t'.1).image φ := by
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h1
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).2 with h2 | h2
        · obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp h2
          have hxy : y = x := he.2.2.1 y (hD'.2.2.2.2.1 t' y hy) x (hD'.2.2.2.2.1 s' x hx) hfy
          exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩, rfl⟩
        · exact ((Finset.mem_sdiff.mp (he.2.1 x (hD'.2.2.2.2.1 s' x hx))).2
            (Finset.mem_filter.mp h2).1).elim
      · obtain ⟨hvI, hp1⟩ := Finset.mem_filter.mp h1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).2 with h2 | h2
        · obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp h2
          exact ((Finset.mem_sdiff.mp (he.2.1 y (hD'.2.2.2.2.1 t' y hy))).2 (hfy ▸ hvI)).elim
        · obtain ⟨_, hp2⟩ := Finset.mem_filter.mp h2
          exact (hne (Fin.ext (hp1.symm.trans hp2))).elim
    exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le)
      (hlean.2.1 s' t' hadjD)
  -- unbreakability: a cut of least order that breaks a bag
  have hunbr_star : Dstar.IsUnbreakable G k k := by
    intro t0
    by_contra hnot
    unfold Graph.IsUnbreakableSet at hnot
    push Not at hnot
    let t : Fin D.k := σ.symm t0
    let W := B' t
    have hW_eq : Dstar.bag t0 = W := hbag' t0
    rw [hW_eq] at hnot
    have hex_bad : ∃ A B : Finset ℕ, G.IsSeparation A B ∧ (A ∩ B).card < k ∧
        (A ∩ B).card < (A ∩ W).card ∧ (A ∩ B).card < (B ∩ W).card := by
      obtain ⟨A, B, hAB, hord, hA, hB⟩ := hnot
      exact ⟨A, B, hAB, hord, by omega, by omega⟩
    let P : ℕ → Prop := fun m => ∃ A B : Finset ℕ, G.IsSeparation A B ∧ (A ∩ B).card = m ∧
      m < k ∧ m < (A ∩ W).card ∧ m < (B ∩ W).card
    have hexP : ∃ m, P m := by
      obtain ⟨A, B, hAB, hord, h1, h2⟩ := hex_bad
      exact ⟨(A ∩ B).card, A, B, hAB, rfl, hord, h1, h2⟩
    let m := Nat.find hexP
    obtain ⟨A, B, hAB, hord_eq, hord_lt, hAW, hBW⟩ := Nat.find_spec hexP
    have hmin : ∀ A' B' : Finset ℕ, G.IsSeparation A' B' → (A' ∩ B').card < m →
        (A' ∩ B').card < k →
          ¬ ((A' ∩ B').card < (A' ∩ W).card ∧ (A' ∩ B').card < (B' ∩ W).card) := by
      intro A' B' hAB' hlt hk' ⟨h1, h2⟩
      exact Nat.find_min hexP hlt ⟨A', B', hAB', rfl, hk', h1, h2⟩
    have hside : ∀ w ∈ I, G.closedNbrFinset w ⊆ A ∨ G.closedNbrFinset w ⊆ B := fun w hw =>
      Graph.improved_clique_subset_separation hG
        (Finset.insert_subset (hInd.1 hw) (G.nbrFinset_subset_range w))
        ((hSimp w (List.mem_toFinset.mp hw)).1.closedNbr_clique hG) hAB (hord_eq.symm ▸ hord_lt)
    -- Claim: `I` is disjoint from `A ∩ B`.
    have hdisj : Disjoint I (A ∩ B) := by
      rw [Finset.disjoint_left]
      intro v hvI hvAB
      have hvA := (Finset.mem_inter.mp hvAB).1
      have hvB := (Finset.mem_inter.mp hvAB).2
      rcases hside v hvI with hv_subA | hv_subB
      · let B₁ := B.erase v
        have hAB₁ : G.IsSeparation A B₁ := by
          refine ⟨?_, ?_⟩
          · ext u; simp only [B₁, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (h | ⟨_, h⟩)
              · exact hAB.subset_range_left h
              · exact hAB.subset_range_right h
            · intro hu
              by_cases huv : u = v
              · subst huv; exact Or.inl hvA
              · rcases Finset.mem_union.mp (hAB.1.symm ▸ hu) with h | h
                · exact Or.inl h
                · exact Or.inr ⟨huv, h⟩
          · intro x hx y hy hadjxy
            have hxA := (Finset.mem_sdiff.mp hx).1
            have hyB : y ∈ B := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1
            have hyNotA := (Finset.mem_sdiff.mp hy).2
            by_cases hxv : x = v
            · subst hxv
              exact hyNotA (hv_subA (Finset.mem_insert_of_mem ((Graph.mem_nbrFinset hG).mpr hadjxy)))
            · have hxNotB : x ∉ B := fun h =>
                (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mpr ⟨hxv, h⟩)
              exact hAB.2 x (Finset.mem_sdiff.mpr ⟨hxA, hxNotB⟩)
                y (Finset.mem_sdiff.mpr ⟨hyB, hyNotA⟩) hadjxy
        have hinter₁ : A ∩ B₁ = (A ∩ B).erase v := by
          ext u; simp only [B₁, Finset.mem_inter, Finset.mem_erase]; tauto
        have hcard₁ : (A ∩ B₁).card = m - 1 := by
          rw [hinter₁, Finset.card_erase_of_mem hvAB, hord_eq]
        have hmpos : 1 ≤ m := by
          have := Finset.card_pos.mpr ⟨v, hvAB⟩; omega
        have hBW₁ : (A ∩ B₁).card < (B₁ ∩ W).card := by
          have hle : (B ∩ W).card - 1 ≤ (B₁ ∩ W).card := by
            have : (B ∩ W).erase v ⊆ B₁ ∩ W := fun u hu => by
              have h := Finset.mem_erase.mp hu
              exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h.1, (Finset.mem_inter.mp h.2).1⟩,
                (Finset.mem_inter.mp h.2).2⟩
            have h1 := Finset.card_le_card this
            by_cases hvW : v ∈ B ∩ W
            · rw [Finset.card_erase_of_mem hvW] at h1; exact h1
            · rw [Finset.erase_eq_of_notMem hvW] at h1; omega
          omega
        exact hmin A B₁ hAB₁ (by omega) (by omega) ⟨by omega, hBW₁⟩
      · let A₁ := A.erase v
        have hAB₁ : G.IsSeparation A₁ B := by
          refine ⟨?_, ?_⟩
          · ext u; simp only [A₁, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro (⟨_, h⟩ | h)
              · exact hAB.subset_range_left h
              · exact hAB.subset_range_right h
            · intro hu
              by_cases huv : u = v
              · subst huv; exact Or.inr hvB
              · rcases Finset.mem_union.mp (hAB.1.symm ▸ hu) with h | h
                · exact Or.inl ⟨huv, h⟩
                · exact Or.inr h
          · intro x hx y hy hadjxy
            have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
            have hxNotB := (Finset.mem_sdiff.mp hx).2
            have hyB := (Finset.mem_sdiff.mp hy).1
            by_cases hyv : y = v
            · subst hyv
              exact hxNotB (hv_subB (Finset.mem_insert_of_mem
                ((Graph.mem_nbrFinset hG).mpr hadjxy.symm)))
            · have hyNotA : y ∉ A := fun h =>
                (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr ⟨hyv, h⟩)
              exact hAB.2 x (Finset.mem_sdiff.mpr ⟨hxA, hxNotB⟩)
                y (Finset.mem_sdiff.mpr ⟨hyB, hyNotA⟩) hadjxy
        have hinter₁ : A₁ ∩ B = (A ∩ B).erase v := by
          ext u; simp only [A₁, Finset.mem_inter, Finset.mem_erase]; tauto
        have hcard₁ : (A₁ ∩ B).card = m - 1 := by
          rw [hinter₁, Finset.card_erase_of_mem hvAB, hord_eq]
        have hmpos : 1 ≤ m := by
          have := Finset.card_pos.mpr ⟨v, hvAB⟩; omega
        have hAW₁ : (A₁ ∩ B).card < (A₁ ∩ W).card := by
          have hle : (A ∩ W).card - 1 ≤ (A₁ ∩ W).card := by
            have : (A ∩ W).erase v ⊆ A₁ ∩ W := fun u hu => by
              have h := Finset.mem_erase.mp hu
              exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h.1, (Finset.mem_inter.mp h.2).1⟩,
                (Finset.mem_inter.mp h.2).2⟩
            have h1 := Finset.card_le_card this
            by_cases hvW : v ∈ A ∩ W
            · rw [Finset.card_erase_of_mem hvW] at h1; exact h1
            · rw [Finset.erase_eq_of_notMem hvW] at h1; omega
          omega
        exact hmin A₁ B hAB₁ (by omega) (by omega) ⟨hAW₁, by omega⟩
    -- pull `(A, B)` back to `G * I`: its order is `m`, and it breaks the old bag
    obtain ⟨hAB', _, hcard'⟩ := he.pullback_separation hG hAB hside
    let A' := (Finset.range G'.n).filter fun x => φ x ∈ A
    let B's := (Finset.range G'.n).filter fun x => φ x ∈ B
    have hord' : (A' ∩ B's).card = m := by
      rw [hcard', Finset.sdiff_eq_self_of_disjoint hdisj.symm, hord_eq]
    have hside_big : ∀ (X Y : Finset ℕ) (X' : Finset ℕ),
        X' = (Finset.range G'.n).filter (fun x => φ x ∈ X) →
        G.IsSeparation X Y → X ∩ Y = A ∩ B → m < (X ∩ W).card →
        m + 1 ≤ (X' ∩ D.bag t.1).card := by
      intro X Y X' hX' hXY hXYeq hXW
      have hcard_eq : (X' ∩ D.bag t.1).card = ((X \ I) ∩ W).card := by
        refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
        · intro x hx
          have hxX := (Finset.mem_filter.mp (hX' ▸ (Finset.mem_inter.mp hx).1)).2
          have hxb := (Finset.mem_inter.mp hx).2
          have hx_lt := hD'.2.2.2.2.1 t x hxb
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX,
            (Finset.mem_sdiff.mp (he.2.1 x hx_lt)).2⟩,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxb, rfl⟩)⟩
        · intro x₁ hx₁ x₂ hx₂ hEq
          exact he.2.2.1 x₁ (hD'.2.2.2.2.1 t x₁ (Finset.mem_inter.mp hx₁).2)
            x₂ (hD'.2.2.2.2.1 t x₂ (Finset.mem_inter.mp hx₂).2) hEq
        · intro u hu
          have huX := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).1
          have huNotI := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).1).2
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hu).2 with h1 | h2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
            exact ⟨x, Finset.mem_inter.mpr ⟨hX'.symm ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hD'.2.2.2.2.1 t x hx), huX⟩, hx⟩, rfl⟩
          · exact (huNotI (Finset.mem_filter.mp h2).1).elim
      rw [hcard_eq]
      by_cases hhit : ∃ v ∈ I, v ∈ X ∧ v ∈ W
      · obtain ⟨v, hvI, hvX, hvW⟩ := hhit
        have hvNotY : v ∉ Y := fun hvY =>
          Finset.disjoint_left.mp hdisj hvI (hXYeq ▸ Finset.mem_inter.mpr ⟨hvX, hvY⟩)
        have hpar_eq : par v = t.1 := by
          rcases Finset.mem_union.mp hvW with h1 | h2
          · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp h1
            exact ((Finset.mem_sdiff.mp (he.2.1 x (hD'.2.2.2.2.1 t x hx))).2 (hfx ▸ hvI)).elim
          · exact (Finset.mem_filter.mp h2).2
        have hNsub : G.nbrFinset v ⊆ (X \ I) ∩ W := by
          intro u hu
          have hadju := (Graph.mem_nbrFinset hG).mp hu
          have huNotI : u ∉ I := fun huI => hInd.2 v hvI u huI hadju
          have huX : u ∈ X := by
            have hmem : u ∈ X ∪ Y := by rw [hXY.1]; exact G.nbrFinset_subset_range v hu
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · by_contra huNotX
              exact hXY.2 v (Finset.mem_sdiff.mpr ⟨hvX, hvNotY⟩)
                u (Finset.mem_sdiff.mpr ⟨h, huNotX⟩) hadju
          have huW : u ∈ W := Finset.mem_union_left _ (hpar_eq ▸ hparN v hvI hu)
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huX, huNotI⟩, huW⟩
        have hle1 : k ≤ (G.nbrFinset v).card := (hSimp v (List.mem_toFinset.mp hvI)).2
        have hle2 := Finset.card_le_card hNsub
        omega
      · push Not at hhit
        have heq : (X \ I) ∩ W = X ∩ W := by
          ext u; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ => ⟨⟨h1, fun huI => hhit u huI h1 h2⟩, h2⟩⟩
        rw [heq]; omega
    have hA'big := hside_big A B A' rfl hAB rfl hAW
    have hB'big := hside_big B A B's rfl hAB.symm (Finset.inter_comm B A) hBW
    rcases (hlean.isUnbreakable (by omega : m + 1 ≤ k)) t A' B's hAB' (by omega) with h1 | h2
    · omega
    · omega
  exact ⟨hDstar, hunbr_star, hadh_star⟩

end Spec

end MinorDecomp
