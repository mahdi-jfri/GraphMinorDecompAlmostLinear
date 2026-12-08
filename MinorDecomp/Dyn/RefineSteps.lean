module

public import MinorDecomp.Dyn.ShallowTD
public import MinorDecomp.Dyn.Exploration
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Steps 1–3 (`[Dyn2023, §5.2]`): Collected Components and Component Decompositions `T^C`

This file formalizes parts of Steps 1–3 of the Refinement Data Structure from Korhonen, Majewski,
Nadara, Pilipczuk, and Sokołowski, *Dynamic Treewidth* (`arXiv:2304.01744v1`, Section 5.2):

* **Section 1 (Compact TD & Clique-in-a-Bag):**
  `exists_compact_rootedTD_of_treewidthAtMost` (`TreewidthAtMost H X w → ∃ m ≤ |X| + 1, ...`)
  and `exists_bag_superset_of_clique` (every clique of `(G, VG)` lies in some bag of `D`).
* **Section 2 (Definition 14, `lem:refine-step1`):**
  `collectedComps`, `homeBag`, `collInterface`, `collWeight`, `collHeight`, and their basic
  facts, such as `collInterface_clique_in_torso` and `card_le_of_isCSmall`.
* **Section 3 (Step 3 `T^C`, `pullNei`, and Lemmas 5.10–5.11, `lem:exchange-argument`):**
  `assocBlockages`, `compNodes`, `compTree`, `pullNei`, `compTD`, **`lemma_5_10`** (validity,
  binary structure, root contains `collInterface C`, height `≤ collHeight C`), and **`lemma_5_11`**
  (strict bag decrease `|bag^C(t)| < |bag(t)|` on explored nodes via `lemma_4_7`, multiplicity
  `≤ ℓ + 1` on `F \ Tpref` and `≤ 1` on unexplored nodes, and `height_{T^C}(t) ≤ height_T(t)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open RootedTD

section Lemma5_2

variable {V : Type*} [Fintype V] [DecidableEq V]

end Lemma5_2

section Lemma5_5

variable {V : Type*} [Fintype V] [DecidableEq V]

end Lemma5_5

/-! ## Section 1: Compact Tree Decompositions and Clique-in-a-Bag -/

section CompactTDAndClique

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Clique-in-a-bag (`[Dyn2023, Fact 3.x]`):** Every clique `K ⊆ VG` of `G` is contained in some
bag of any valid rooted tree decomposition `D` of `(G, VG)`. -/
theorem exists_bag_superset_of_clique {G : SimpleGraph ℕ} {VG K : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (hKVG : K ⊆ VG)
    (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    ∃ t : V, K ⊆ D.bag t := by
  by_cases hKne : K.Nonempty
  · let dep : ℕ → ℕ := fun v => if hv : v ∈ VG then D.tree.depth (D.topNode hD hv) else 0
    obtain ⟨u, huK, hu_max⟩ := Finset.exists_max_image K dep hKne
    refine ⟨D.topNode hD (hKVG huK), fun v hvK => ?_⟩
    by_cases hvu : v = u
    · exact hvu ▸ D.topNode_mem_bag hD (hKVG huK)
    · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hKVG huK) v (hKVG hvK) (hclq u huK v hvK (Ne.symm hvu))
      have htu := D.topNode_ancestor_of_mem_bag hD (hKVG huK) hut
      have htv := D.topNode_ancestor_of_mem_bag hD (hKVG hvK) hvt
      have hdu : D.tree.depth (D.topNode hD (hKVG hvK)) ≤ D.tree.depth (D.topNode hD (hKVG huK)) := by
        have hm := hu_max v hvK; simpa only [dep, hKVG hvK, hKVG huK, ↓reduceDIte] using hm
      have hv_anc_u : D.tree.Ancestor (D.topNode hD (hKVG hvK)) (D.topNode hD (hKVG huK)) := by
        rcases D.tree.ancestor_total htu htv with h1 | h2
        · exact (D.tree.eq_of_ancestor_of_depth_eq h1
            (le_antisymm (D.tree.depth_le_of_ancestor h1) hdu)) ▸ D.tree.ancestor_refl _
        · exact h2
      by_cases htop_eq : D.topNode hD (hKVG huK) = D.topNode hD (hKVG hvK)
      · exact htop_eq ▸ D.topNode_mem_bag hD (hKVG hvK)
      · have hnot_anc : ¬ D.tree.Ancestor (D.topNode hD (hKVG huK)) (D.topNode hD (hKVG hvK)) := fun h =>
          htop_eq (D.tree.ancestor_antisymm h hv_anc_u)
        exact D.mem_bag_of_ancestor_between hD hvt (D.topNode_mem_bag hD (hKVG hvK)) htu hnot_anc
  · rw [Finset.not_nonempty_iff_eq_empty] at hKne
    exact ⟨D.tree.root, by rw [hKne]; exact Finset.empty_subset _⟩

/-- Helper: contracting a non-root node `u` with `D.bag u ⊆ D.bag p` (where `parent u = some p`)
produces a valid width-`w` `RootedTD` on `{x : V // x ≠ u}`. -/
private lemma contract_redundant_node {G : SimpleGraph ℕ} {VG : Finset ℕ} {w : ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (hW : D.WidthAtMost w)
    {u p : V} (hpu : D.tree.parent u = some p) (hsub : D.bag u ⊆ D.bag p) :
    ∃ D' : RootedTD {x : V // x ≠ u}, D'.IsRootedTD G VG ∧ D'.WidthAtMost w := by
  have hru : D.tree.root ≠ u := fun h => by
    have := D.tree.parent_root; rw [h, hpu] at this; cases this
  have hpu_ne : p ≠ u := fun h => D.tree.parent_ne_self u (h ▸ hpu)
  let par' : {x : V // x ≠ u} → Option {x : V // x ≠ u} := fun x =>
    match D.tree.parent x.1 with
    | none => none
    | some q => if hq : q = u then some ⟨p, hpu_ne⟩ else some ⟨q, hq⟩
  have hpar'_lt : ∀ (x y : {z : V // z ≠ u}), par' x = some y → D.tree.depth y.1 < D.tree.depth x.1 := by
    intro x y hxy
    dsimp only [par'] at hxy
    cases hpx : D.tree.parent x.1 with
    | none => rw [hpx] at hxy; cases hxy
    | some q =>
      rw [hpx] at hxy
      by_cases hq : q = u
      · simp only [hq, ↓reduceDIte] at hxy
        have hy : y = ⟨p, hpu_ne⟩ := Option.some.inj hxy.symm
        rw [hy]; dsimp only
        have h1 := D.tree.depth_eq_succ_of_parent (hq ▸ hpx)
        have h2 := D.tree.depth_eq_succ_of_parent hpu; omega
      · simp only [hq, ↓reduceDIte] at hxy
        have hy : y = ⟨q, hq⟩ := Option.some.inj hxy.symm
        rw [hy]; dsimp only
        have h1 := D.tree.depth_eq_succ_of_parent hpx; omega
  have hpar'_none : ∀ x : {z : V // z ≠ u}, par' x = none ↔ x = ⟨D.tree.root, hru⟩ := by
    intro x; dsimp only [par']
    cases hpx : D.tree.parent x.1 with
    | none =>
      simp only [true_iff]; exact Subtype.ext (D.tree.parent_eq_none_iff.mp hpx)
    | some q =>
      by_cases hq : q = u
      · simp only [hq, ↓reduceDIte, reduceCtorEq, false_iff]
        intro h; have hx : x.1 = D.tree.root := congrArg Subtype.val h
        rw [hx, D.tree.parent_root] at hpx; cases hpx
      · simp only [hq, ↓reduceDIte, reduceCtorEq, false_iff]
        intro h; have hx : x.1 = D.tree.root := congrArg Subtype.val h
        rw [hx, D.tree.parent_root] at hpx; cases hpx
  let T' : RootedTree {x : V // x ≠ u} := {
    root := ⟨D.tree.root, hru⟩
    parent := par'
    parent_root := (hpar'_none ⟨D.tree.root, hru⟩).mpr rfl
    reaches_root := by
      intro x
      suffices h : ∀ d : ℕ, ∀ y : {z : V // z ≠ u}, D.tree.depth y.1 ≤ d →
          ∃ k, (parentStep par')^[k] (some y) = some ⟨D.tree.root, hru⟩ from
        h (D.tree.depth x.1) x le_rfl
      intro d
      induction d with
      | zero =>
        intro y hy
        have hyr : y = ⟨D.tree.root, hru⟩ := Subtype.ext ((D.tree.depth_eq_zero_iff).mp (Nat.le_zero.mp hy))
        exact ⟨0, congrArg some hyr⟩
      | succ d ih =>
        intro y hy
        cases hpy : par' y with
        | none => exact ⟨0, congrArg some ((hpar'_none y).mp hpy)⟩
        | some q =>
          have hlt := hpar'_lt y q hpy
          obtain ⟨k, hk⟩ := ih q (by omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          change (parentStep par')^[k] (par' y) = _
          rw [hpy]; exact hk
  }
  let D' : RootedTD {x : V // x ≠ u} := { tree := T', bag := fun x => D.bag x.1 }
  refine ⟨D', ⟨fun x => hD.1 x.1, ?_, ?_, ?_⟩, fun x => hW x.1⟩
  · intro v hv
    obtain ⟨x, hvx⟩ := hD.2.1 v hv
    by_cases hxu : x = u
    · exact ⟨⟨p, hpu_ne⟩, hsub (hxu ▸ hvx)⟩
    · exact ⟨⟨x, hxu⟩, hvx⟩
  · intro a ha b hb hadj
    obtain ⟨x, hax, hbx⟩ := hD.2.2.1 a ha b hb hadj
    by_cases hxu : x = u
    · exact ⟨⟨p, hpu_ne⟩, hsub (hxu ▸ hax), hsub (hxu ▸ hbx)⟩
    · exact ⟨⟨x, hxu⟩, hax, hbx⟩
  · intro v hv
    -- Map any walk in `D.tree.toSimpleGraph` on `{x | v ∈ D.bag x}` into `T'.toSimpleGraph` on `{x | v ∈ D'.bag x}`
    -- by mapping `u ↦ ⟨p, hpu_ne⟩` and `x ≠ u ↦ ⟨x, hx⟩`!
    let proj : ∀ x : V, v ∈ D.bag x → {y : {z : V // z ≠ u} // v ∈ D'.bag y} := fun x hvx =>
      if h : x = u then ⟨⟨p, hpu_ne⟩, hsub (h ▸ hvx)⟩ else ⟨⟨x, h⟩, hvx⟩
    have hstep_reach : ∀ (x y : V) (hvx : v ∈ D.bag x) (hvy : v ∈ D.bag y),
        D.tree.toSimpleGraph.Adj x y →
        (T'.toSimpleGraph.induce {z | v ∈ D'.bag z}).Reachable (proj x hvx) (proj y hvy) := by
      intro x y hvx hvy hadj
      have haux : ∀ (a b : V) (hva : v ∈ D.bag a) (hvb : v ∈ D.bag b),
          D.tree.parent a = some b →
          (T'.toSimpleGraph.induce {z | v ∈ D'.bag z}).Reachable (proj a hva) (proj b hvb) := by
        intro a b hva hvb hpa
        by_cases hau : a = u
        · subst hau
          have hbp : b = p := Option.some.inj (hpa.symm.trans hpu)
          subst hbp
          have h1 : proj a hva = ⟨⟨b, hpu_ne⟩, hsub hva⟩ := by simp [proj]
          have h2 : proj b hvb = ⟨⟨b, hpu_ne⟩, hvb⟩ := by simp [proj, hpu_ne]
          rw [h1, h2]
        · by_cases hbu : b = u
          · subst hbu
            have h1 : proj a hva = ⟨⟨a, hau⟩, hva⟩ := by simp [proj, hau]
            have h2 : proj b hvb = ⟨⟨p, hpu_ne⟩, hsub hvb⟩ := by simp [proj]
            rw [h1, h2]
            have hadj' : T'.toSimpleGraph.Adj ⟨a, hau⟩ ⟨p, hpu_ne⟩ := by
              left; dsimp only [T', par']; rw [hpa]; simp
            exact SimpleGraph.Adj.reachable hadj'
          · have h1 : proj a hva = ⟨⟨a, hau⟩, hva⟩ := by simp [proj, hau]
            have h2 : proj b hvb = ⟨⟨b, hbu⟩, hvb⟩ := by simp [proj, hbu]
            rw [h1, h2]
            have hadj' : T'.toSimpleGraph.Adj ⟨a, hau⟩ ⟨b, hbu⟩ := by
              left; dsimp only [T', par']; rw [hpa]; simp [hbu]
            exact SimpleGraph.Adj.reachable hadj'
      rcases hadj with h1 | h2
      · exact haux x y hvx hvy h1
      · exact (haux y x hvy hvx h2).symm
    obtain ⟨x₀, hvx₀⟩ := hD.2.1 v hv
    refine { preconnected := fun a b => ?_, nonempty := ⟨proj x₀ hvx₀⟩ }
    obtain ⟨w⟩ := (hD.2.2.2 v hv).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
    have hmap : ∀ {s t : {z : V // v ∈ D.bag z}} (q : (D.tree.toSimpleGraph.induce {z | v ∈ D.bag z}).Walk s t),
        (T'.toSimpleGraph.induce {z | v ∈ D'.bag z}).Reachable (proj s.1 s.2) (proj t.1 t.2) := by
      intro s t q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy rest ih => exact (hstep_reach x.1 y.1 x.2 y.2 hxy).trans ih
    have ha_eq : proj a.1.1 a.2 = a := by simp [proj, a.1.2]
    have hb_eq : proj b.1.1 b.2 = b := by simp [proj, b.1.2]
    rw [← ha_eq, ← hb_eq]; exact hmap w

/-- **Compact tree decomposition (`|V(T)| ≤ |X| + 1`):**
Every graph `(H, X)` with `TreewidthAtMost H X w` admits a rooted tree decomposition on
`Fin m` with `1 ≤ m ≤ X.card + 1` and width at most `w`. -/
theorem exists_compact_rootedTD_of_treewidthAtMost {H : SimpleGraph ℕ} {X : Finset ℕ} {w : ℕ}
    (htw : TreewidthAtMost H X w) :
    ∃ (m : ℕ) (D : RootedTD (Fin m)),
      1 ≤ m ∧ m ≤ X.card + 1 ∧ D.IsRootedTD H X ∧ D.WidthAtMost w := by
  obtain ⟨m0, D0, hD0, hW0⟩ := htw
  suffices h : ∀ m : ℕ, ∀ D : RootedTD (Fin m), D.IsRootedTD H X → D.WidthAtMost w →
      ∃ (m' : ℕ) (D' : RootedTD (Fin m')),
        1 ≤ m' ∧ m' ≤ X.card + 1 ∧ D'.IsRootedTD H X ∧ D'.WidthAtMost w from
    h m0 D0 hD0 hW0
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro D hD hW
    have hm_pos : 1 ≤ m := by
      have : Nonempty (Fin m) := ⟨D.tree.root⟩
      exact Fin.pos D.tree.root
    by_cases hred : ∃ (u p : Fin m), D.tree.parent u = some p ∧ D.bag u ⊆ D.bag p
    · obtain ⟨u, p, hpu, hsub⟩ := hred
      obtain ⟨D', hD', hW'⟩ := contract_redundant_node hD hW hpu hsub
      have hcard : Fintype.card {x : Fin m // x ≠ u} = m - 1 := by
        have h1 : Fintype.card {x : Fin m // x = u} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
      let e : {x : Fin m // x ≠ u} ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcard
      exact ih (m - 1) (by omega) (D'.reindex e) (D'.reindex_isRootedTD hD' e) (D'.reindex_widthAtMost hW' e)
    · -- No redundant non-root node: every non-root `u` has a private vertex `v_u ∈ D.bag u \ D.bag (parent u)`
      -- whose `topNode` is `u`! Thus `m - 1 ≤ X.card`.
      push Not at hred
      have hex_top : ∀ u : Fin m, u ≠ D.tree.root → ∃ v, ∃ hv : v ∈ X, D.topNode hD hv = u := by
        intro u hne
        cases hpu : D.tree.parent u with
        | none => exact absurd (D.tree.parent_eq_none_iff.mp hpu) hne
        | some p =>
          have hnsub : ¬ D.bag u ⊆ D.bag p := hred u p hpu
          rw [Finset.not_subset] at hnsub
          obtain ⟨v, hvu, hvnp⟩ := hnsub
          have hvX : v ∈ X := hD.1 u hvu
          refine ⟨v, hvX, ?_⟩
          have hanc := D.topNode_ancestor_of_mem_bag hD hvX hvu
          by_contra hne_top
          have hanc_p : D.tree.Ancestor (D.topNode hD hvX) p := D.tree.ancestor_parent_of_ne hanc hne_top hpu
          by_cases htop_p : p = D.topNode hD hvX
          · exact hvnp (htop_p ▸ D.topNode_mem_bag hD hvX)
          · have hnot_anc : ¬ D.tree.Ancestor p (D.topNode hD hvX) := fun h =>
              htop_p (D.tree.ancestor_antisymm h hanc_p)
            exact hvnp (D.mem_bag_of_ancestor_between hD hvu (D.topNode_mem_bag hD hvX)
              (D.tree.ancestor_of_parent hpu) hnot_anc)
      -- Inject `(Finset.univ.erase D.tree.root)` into `X`!
      let f : Fin m → ℕ := fun u =>
        if h : u ≠ D.tree.root then (hex_top u h).choose else 0
      have hf_mem : ∀ u ∈ Finset.univ.erase D.tree.root, f u ∈ X := fun u hu => by
        have hne : u ≠ D.tree.root := (Finset.mem_erase.mp hu).1
        dsimp only [f]; split_ifs
        exact (hex_top u hne).choose_spec.choose
      have hf_inj : Set.InjOn f (Finset.univ.erase D.tree.root : Set (Fin m)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 : u₁ ≠ D.tree.root := (Finset.mem_erase.mp hu₁).1
        have h2 : u₂ ≠ D.tree.root := (Finset.mem_erase.mp hu₂).1
        have ht1 := (hex_top u₁ h1).choose_spec.choose_spec
        have ht2 := (hex_top u₂ h2).choose_spec.choose_spec
        have hveq : (hex_top u₁ h1).choose = (hex_top u₂ h2).choose := by
          dsimp only [f] at heq; split_ifs at heq <;> first | exact heq | contradiction
        rw [← ht1, ← ht2]; congr 1
      have hcard_le : (Finset.univ.erase D.tree.root).card ≤ X.card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard_le
      exact ⟨m, D, hm_pos, by omega, hD, hW⟩

end CompactTDAndClique

/-! ## Section 2: Definition 14 (`lem:refine-step1`) -/

section Def14AndLemma5_6

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite set `CollectedComps(Tpref, X)` of all collected components (`[Dyn2023, §4.3]`). -/
noncomputable def collectedComps (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : Finset (Finset ℕ) :=
  VG.powerset.filter fun C => IsCollectedComp G VG D Tpref X C

lemma mem_collectedComps_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {C : Finset ℕ} :
    C ∈ collectedComps G VG D Tpref X ↔ IsCollectedComp G VG D Tpref X C := by
  simp only [collectedComps, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨(h.subset_vg_sdiff_X hD hpref hne hmin).trans Finset.sdiff_subset, h⟩⟩

/-- Unique home bag of a collected component `C` (defaulting to `D.tree.root` outside `IsCollectedComp`). -/
noncomputable def homeBag (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : V :=
  if h : ∃ t : V, IsHomeBag G VG D Tpref X C t then h.choose else D.tree.root

lemma homeBag_spec {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    IsHomeBag G VG D Tpref X C (homeBag G VG D Tpref X C) := by
  have hex : ∃ t : V, IsHomeBag G VG D Tpref X C t :=
    let ⟨t, ht, _⟩ := exists_unique_homeBag hD hpref hne hmin hcol; ⟨t, ht⟩
  simp only [homeBag, hex, ↓reduceDIte]; exact hex.choose_spec

lemma homeBag_eq_of_isHomeBag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) {t : V} (ht : IsHomeBag G VG D Tpref X C t) :
    homeBag G VG D Tpref X C = t := by
  obtain ⟨t₀, _, huniq⟩ := exists_unique_homeBag hD hpref hne hmin hcol
  exact (huniq _ (homeBag_spec hD hpref hne hmin hcol)).trans (huniq t ht).symm

/-- **Definition 14 (`[Dyn2023, §5.2]`):** interface `B_C` of a collected component `C`. -/
noncomputable def collInterface (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : Finset ℕ :=
  if IsUnblocked G VG D Tpref X C then openNeigh G VG C
  else D.bag (homeBag G VG D Tpref X C) ∩ X

/-- **Definition 14:** weight `w(C) = |B_C|`. -/
noncomputable def collWeight (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : ℕ :=
  (collInterface G VG D Tpref X C).card

/-- **Definition 14:** height `height(C) = height_T(homeBag(C))`. -/
noncomputable def collHeight (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : ℕ :=
  D.tree.height (homeBag G VG D Tpref X C)

lemma collInterface_subset_X {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    collInterface G VG D Tpref X C ⊆ X := by
  unfold collInterface
  split_ifs with hunb
  · obtain ⟨C₀, hC₀, _, _, hNeq⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
    rw [hNeq]; exact hC₀.openNeigh_subset_X
  · exact Finset.inter_subset_right

lemma openNeigh_subset_collInterface {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    openNeigh G VG C ⊆ collInterface G VG D Tpref X C := by
  unfold collInterface
  split_ifs with hunb
  · exact Finset.Subset.refl _
  · have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨t, ⟨htB, hall_ξ, _, hNsub⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    have hhb : homeBag G VG D Tpref X C = t :=
      homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, htB, hall_ξ⟩)
    rw [hhb]
    exact hNsub.trans (Finset.inter_subset_inter_right (D.adhesion_subset_bag t))

lemma collInterface_clique_in_torso {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    ∀ u ∈ collInterface G VG D Tpref X C, ∀ v ∈ collInterface G VG D Tpref X C,
      u ≠ v → (torso G VG X).Adj u v := by
  unfold collInterface
  split_ifs with hunb
  · intro u hu v hv hne_uv; exact lemma_4_20 hD hpref hne hmin hcol hu hv hne_uv
  · have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨t, ⟨htB, hall_ξ, _, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    have hhb : homeBag G VG D Tpref X C = t :=
      homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, htB, hall_ξ⟩)
    rw [hhb]
    intro u hu v hv hne_uv
    obtain ⟨hut, huX⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvt, hvX⟩ := Finset.mem_inter.mp hv
    obtain ⟨p, hp⟩ := lemma_4_12 hD (mem_blockages_iff.mp htB) hut hvt
    exact ⟨hne_uv, huX, hvX, p, hp⟩

/-- Bound on `|X|` for a `c`-small subset `X ⊆ VG` relative to a nonempty prefix `Tpref` in a
binary width-`w` tree decomposition: `|X| ≤ (w + 1 + c) * |Tpref| + c`. -/
lemma card_le_of_isCSmall {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary) {w : ℕ} (hW : D.WidthAtMost w)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {c : ℕ} {X : Finset ℕ} (hXVG : X ⊆ VG) (hsmall : IsCSmall D Tpref c X) :
    X.card ≤ (w + 1 + c) * Tpref.card + c := by
  have hsub : X ⊆ D.bags Tpref ∪ (D.tree.appendices Tpref).biUnion (fun a => X ∩ D.component a) := by
    intro v hv
    by_cases hvB : v ∈ D.bags Tpref
    · exact Finset.mem_union_left _ hvB
    · apply Finset.mem_union_right
      have hvVG : v ∈ VG := hXVG hv
      have htop_not : D.topNode hD hvVG ∉ Tpref := fun h => hvB ((D.mem_bags_iff).mpr ⟨_, h, D.topNode_mem_bag hD hvVG⟩)
      -- Climb from `topNode v` to its unique appendix ancestor `a`!
      have hex_app : ∃ a ∈ D.tree.appendices Tpref, D.tree.Ancestor a (D.topNode hD hvVG) := by
        suffices h : ∀ d : ℕ, ∀ x : V, D.tree.depth x = d → x ∉ Tpref →
            ∃ a ∈ D.tree.appendices Tpref, D.tree.Ancestor a x from
          h (D.tree.depth (D.topNode hD hvVG)) (D.topNode hD hvVG) rfl htop_not
        intro d
        induction d with
        | zero =>
          intro x hx hnot
          have hxr := (D.tree.depth_eq_zero_iff).mp hx
          exact absurd (hxr ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
        | succ d ih =>
          intro x hx hnot
          cases hpx : D.tree.parent x with
          | none =>
            exact absurd (D.tree.parent_eq_none_iff.mp hpx ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
          | some p =>
            by_cases hp : p ∈ Tpref
            · exact ⟨x, (D.tree.mem_appendices_iff).mpr ⟨hnot, p, hp, hpx⟩, D.tree.ancestor_refl x⟩
            · have hdp := D.tree.depth_eq_succ_of_parent hpx
              obtain ⟨a, ha, hap⟩ := ih p (by omega) hp
              exact ⟨a, ha, D.tree.ancestor_trans hap (D.tree.ancestor_of_parent hpx)⟩
      obtain ⟨a, ha_app, ha_top⟩ := hex_app
      refine Finset.mem_biUnion.mpr ⟨a, ha_app, Finset.mem_inter.mpr ⟨hv, ?_⟩⟩
      have hv_nadh : v ∉ D.adhesion a := fun h => by
        obtain ⟨_, p, hp_pref, hpa⟩ := (D.tree.mem_appendices_iff).mp ha_app
        exact hvB ((D.mem_bags_iff).mpr ⟨p, hp_pref, D.adhesion_subset_parent_bag hpa h⟩)
      exact (D.mem_component_iff).mpr ⟨⟨D.topNode hD hvVG, ha_top, D.topNode_mem_bag hD hvVG⟩, hv_nadh⟩
  have h1 : (D.bags Tpref).card ≤ (w + 1) * Tpref.card := by
    calc (D.bags Tpref).card ≤ ∑ t ∈ Tpref, (D.bag t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Tpref, (w + 1) := Finset.sum_le_sum fun t _ => hW t
      _ = Tpref.card * (w + 1) := by simp
      _ = (w + 1) * Tpref.card := Nat.mul_comm _ _
  have h2 : ((D.tree.appendices Tpref).biUnion (fun a => X ∩ D.component a)).card ≤ c * (Tpref.card + 1) := by
    have happ_card : (D.tree.appendices Tpref).card ≤ Tpref.card + 1 :=
      D.tree.card_appendices_le hbin hpref
    calc ((D.tree.appendices Tpref).biUnion (fun a => X ∩ D.component a)).card
        ≤ ∑ a ∈ D.tree.appendices Tpref, (X ∩ D.component a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ D.tree.appendices Tpref, c := Finset.sum_le_sum fun a ha => hsmall.2 a ha
      _ = (D.tree.appendices Tpref).card * c := by simp
      _ ≤ (Tpref.card + 1) * c := Nat.mul_le_mul_right c happ_card
      _ = c * (Tpref.card + 1) := Nat.mul_comm _ _
  have h3 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hmul : (w + 1 + c) * Tpref.card + c = (w + 1) * Tpref.card + c * (Tpref.card + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  omega

end Def14AndLemma5_6

/-! ## Section 3: Step 3 (`T^C`, `pullNei`) and Lemmas 5.10–5.11 (`lem:exchange-argument`) -/

section Step3AndLemmas5_10_5_11

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Blockages associated with a collected component `C` (`[Dyn2023, §5.2]`):
if `C` is blocked, `{homeBag C}`; if `C` is unblocked, `{b ∈ blockages | (C ∩ D.bag b).Nonempty}`. -/
noncomputable def assocBlockages (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : Finset V :=
  if IsUnblocked G VG D Tpref X C then
    (blockages G VG D Tpref X).filter fun b => (C ∩ D.bag b).Nonempty
  else
    {homeBag G VG D Tpref X C}

/-- Node set `V(T^C) ⊆ V(T)` of the component decomposition `T^C`:
* if `C` is blocked: `D.tree.subtree (homeBag C)`;
* if `C` is unblocked: `{t ∈ F | (C ∩ D.bag t).Nonempty} ∪ ⋃_{b ∈ assocBlockages C} D.tree.subtree b`. -/
noncomputable def compNodes (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) : Finset V :=
  if IsUnblocked G VG D Tpref X C then
    ((exploration G VG D Tpref X).filter fun t => (C ∩ D.bag t).Nonempty) ∪
      (assocBlockages G VG D Tpref X C).biUnion D.tree.subtree
  else
    D.tree.subtree (homeBag G VG D Tpref X C)

/-- Pulled-up neighbourhood `pullNei(t, C) = N_G(C) ∩ (D.component t \ D.bag t)`. -/
noncomputable def pullNei (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (C : Finset ℕ) (t : V) : Finset ℕ :=
  openNeigh G VG C ∩ (D.component t \ D.bag t)

/-- Bag function `bag^C(t)` for `t ∈ compNodes C`. -/
noncomputable def compBag (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X C : Finset ℕ) (t : V) : Finset ℕ :=
  if IsUnblocked G VG D Tpref X C ∧ t ∈ exploration G VG D Tpref X then
    (D.bag t ∩ closedNeigh G VG C) ∪ pullNei G VG D C t
  else
    D.bag t

/-- Helper: every vertex `v ∈ VG \ X` belongs to a UNIQUE collected component! -/
lemma collectedComps_disjoint {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C₁ C₂ : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hC₁ : IsCollectedComp G VG D Tpref X C₁) (hC₂ : IsCollectedComp G VG D Tpref X C₂)
    (hneC : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  apply hneC
  rcases hC₁ with ⟨_, K₁, hK₁sub, _, hK₁conn, hK₁max, hK₁pre⟩
  rcases hC₂ with ⟨_, K₂, hK₂sub, _, hK₂conn, hK₂max, hK₂pre⟩
  have hvξ1 : compression G VG D Tpref X v ∈ K₁ := ((hK₁pre v).mp hv₁).2
  have hvξ2 : compression G VG D Tpref X v ∈ K₂ := ((hK₂pre v).mp hv₂).2
  have hKeq : K₁ = K₂ := by
    have hreach : ∀ a ∈ K₁, a ∈ K₂ := fun a ha => by
      obtain ⟨p⟩ := hK₁conn.preconnected ⟨_, hvξ1⟩ ⟨a, ha⟩
      -- Walk in `H[K₁] ⊆ H - X` from `ξ(v) ∈ K₂` to `a` stays in `K₂` by maximality `hK₂max`!
      suffices h : ∀ {s t : ℕ ⊕ V} (q : (explorationGraph G VG D Tpref X).Walk s t),
          s ∈ K₂ → (∀ z ∈ q.support, z ∈ explorationMinusX G VG D Tpref X) → t ∈ K₂ from
        h (p.map (SimpleGraph.Embedding.induce _).toHom) hvξ2
          (fun z hz => hK₁sub (RootedTD.mem_pred_of_mem_support_induce p hz))
      intro s t q hs hq
      induction q with
      | nil => exact hs
      | @cons x y _ hxy rest ih =>
        exact ih (hK₂max x hs y (hq y (List.mem_cons_of_mem _ rest.start_mem_support)) hxy)
          (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    have hreach2 : ∀ a ∈ K₂, a ∈ K₁ := fun a ha => by
      obtain ⟨p⟩ := hK₂conn.preconnected ⟨_, hvξ2⟩ ⟨a, ha⟩
      suffices h : ∀ {s t : ℕ ⊕ V} (q : (explorationGraph G VG D Tpref X).Walk s t),
          s ∈ K₁ → (∀ z ∈ q.support, z ∈ explorationMinusX G VG D Tpref X) → t ∈ K₁ from
        h (p.map (SimpleGraph.Embedding.induce _).toHom) hvξ1
          (fun z hz => hK₂sub (RootedTD.mem_pred_of_mem_support_induce p hz))
      intro s t q hs hq
      induction q with
      | nil => exact hs
      | @cons x y _ hxy rest ih =>
        exact ih (hK₁max x hs y (hq y (List.mem_cons_of_mem _ rest.start_mem_support)) hxy)
          (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    ext z; exact ⟨hreach z, hreach2 z⟩
  ext w; rw [hK₁pre, hK₂pre, hKeq]

/-- Helper: every vertex `v ∈ VG \ X` belongs to some collected component! -/
lemma exists_collectedComp_of_mem_sdiff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {v : ℕ} (hv : v ∈ VG \ X) :
    ∃ C ∈ collectedComps G VG D Tpref X, v ∈ C := by
  obtain ⟨hvVG, hvX⟩ := Finset.mem_sdiff.mp hv
  let H := explorationGraph G VG D Tpref X
  let Hminus := explorationMinusX G VG D Tpref X
  have hv_mem : compression G VG D Tpref X v ∈ Hminus := by
    refine Finset.mem_sdiff.mpr ⟨compression_mem_verts hD hpref hne X hvVG, fun hmem => ?_⟩
    obtain ⟨x, hxX, hxEq⟩ := Finset.mem_image.mp hmem
    have hvx := (compression_eq_inl_iff hD hpref hne X hvVG).mp hxEq.symm
    exact hvX (hvx.2 ▸ hxX)
  let K : Finset (ℕ ⊕ V) := Hminus.filter fun z => ∃ p : H.Walk (compression G VG D Tpref X v) z,
    ∀ y ∈ p.support, y ∈ Hminus
  have hvK : compression G VG D Tpref X v ∈ K := Finset.mem_filter.mpr ⟨hv_mem, SimpleGraph.Walk.nil,
    fun y hy => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ hv_mem⟩
  let C : Finset ℕ := VG.filter fun w => compression G VG D Tpref X w ∈ K
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvVG, hvK⟩
  have hcol : IsCollectedComp G VG D Tpref X C := by
    refine ⟨⟨v, hvC⟩, K, Finset.filter_subset _ _, ⟨_, hvK⟩, ?_, ?_, fun w => Finset.mem_filter⟩
    · have hreach : ∀ a : K, (H.induce (K : Set (ℕ ⊕ V))).Reachable ⟨_, hvK⟩ a := by
        intro ⟨a, haK⟩
        obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp haK
        have hpK : ∀ y ∈ p.support, y ∈ K := fun y hy =>
          Finset.mem_filter.mpr ⟨hp y hy, p.takeUntil y hy, fun z hz =>
            hp z (SimpleGraph.Walk.support_takeUntil_subset_support p hy hz)⟩
        exact ⟨p.induce (K : Set (ℕ ⊕ V)) hpK⟩
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨_, hvK⟩⟩ }
    · intro x hxK y hyH hxy
      obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hxK
      refine Finset.mem_filter.mpr ⟨hyH, p.concat hxy, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl; exact hp z h1; exact hyH
  exact ⟨C, (mem_collectedComps_iff hD hpref hne hmin).mpr hcol, hvC⟩

/-- Key structural property of `assocBlockages` for an unblocked collected component `C`:
every blockage `b` associated with `C` has `D.component b ⊆ C` and `D.bag b ⊆ closedNeigh G VG C`,
and `b` is associated with at most one collected component! -/
lemma assocBlockages_spec {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) (hunb : IsUnblocked G VG D Tpref X C)
    {b : V} (hb : b ∈ assocBlockages G VG D Tpref X C) :
    b ∈ blockages G VG D Tpref X ∧
    D.component b ⊆ C ∧
    D.bag b ⊆ closedNeigh G VG C ∧
    (∀ p : V, D.tree.parent b = some p → p ∈ exploration G VG D Tpref X ∧ (C ∩ D.bag p).Nonempty) := by
  simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter] at hb
  obtain ⟨hbB, ⟨u, hu⟩⟩ := hb
  obtain ⟨huC, hub⟩ := Finset.mem_inter.mp hu
  have hb_blk : IsBlockage G VG D Tpref X b := mem_blockages_iff.mp hbB
  have hdisj_X : Disjoint (D.component b) X := lemma_4_13 hD hpref hmin hb_blk
  -- Since `u ∈ C ∩ D.bag b` and `u ∉ X`, `b` cannot be a clique blockage, so `b` is a component blockage!
  have hu_nX : u ∉ X := (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hD hpref hne hmin huC)).2
  have hcomp_blk : ∃ C₀ : Finset ℕ, C₀ ⊆ VG \ X ∧ (G.induce (C₀ : Set ℕ)).Connected ∧
      (D.bag b ∩ C₀).Nonempty ∧ D.bag b ⊆ closedNeigh G VG C₀ := by
    rcases hb_blk.1.2 with h | ⟨hbagX, _⟩
    · exact h
    · exact absurd (hbagX hub) hu_nX
  obtain ⟨C₀, hC₀_sub, hC₀_conn, ⟨w₀, hw₀⟩, hbag_sub_N⟩ := hcomp_blk
  obtain ⟨hw₀_bag, hw₀_C0⟩ := Finset.mem_inter.mp hw₀
  -- Let `C_big` be the connected component of `w₀` in `G[VG \ X]`; then `C₀ ⊆ C_big`, `u ∈ C_big`, so `C_big ⊆ C`!
  have hw₀_VS : w₀ ∈ VG \ X := hC₀_sub hw₀_C0
  let C_big := connCompOf G VG X w₀
  have hCbig : IsConnComp G VG X C_big := connCompOf_isConnComp hw₀_VS
  have hC0_sub_big : C₀ ⊆ C_big := fun z hz => by
    obtain ⟨p⟩ := hC₀_conn.preconnected ⟨w₀, hw₀_C0⟩ ⟨z, hz⟩
    let hom : G.induce (C₀ : Set ℕ) →g G.induce ((VG \ X : Finset ℕ) : Set ℕ) :=
      { toFun := fun x => ⟨x.1, hC₀_sub x.2⟩, map_rel' := @fun _ _ h => h }
    exact mem_connCompOf_iff.mpr ⟨hw₀_VS, hC₀_sub hz, ⟨p.map hom⟩⟩
  have hbag_sub_Nbig : D.bag b ⊆ closedNeigh G VG C_big := by
    intro z hz
    rcases Finset.mem_union.mp (hbag_sub_N hz) with hz0 | hzN
    · exact Finset.mem_union_left _ (hC0_sub_big hz0)
    · obtain ⟨hzVG, _, a, ha0, haz⟩ := mem_openNeigh_iff.mp hzN
      by_cases hzB : z ∈ C_big
      · exact Finset.mem_union_left _ hzB
      · exact Finset.mem_union_right _ (mem_openNeigh_iff.mpr ⟨hzVG, hzB, a, hC0_sub_big ha0, haz⟩)
  -- Since `u ∈ D.bag b` and `u ∉ X`, `u ∈ C_big` (because `N_G(C_big) ⊆ X`), hence `C_big ⊆ C`!
  have hu_big : u ∈ C_big := by
    rcases Finset.mem_union.mp (hbag_sub_Nbig hub) with h | h
    · exact h
    · exact absurd (hCbig.openNeigh_subset_X h) hu_nX
  have hCbig_sub_C : C_big ⊆ C := (lemma_4_15 hD hpref hne hmin hcol).2 C_big hCbig
    ⟨u, Finset.mem_inter.mpr ⟨hu_big, huC⟩⟩
  -- Hence `D.bag b ⊆ closedNeigh G VG C`!
  have hbag_sub_NC : D.bag b ⊆ closedNeigh G VG C := by
    intro z hz
    rcases Finset.mem_union.mp (hbag_sub_Nbig hz) with hzB | hzN
    · exact Finset.mem_union_left _ (hCbig_sub_C hzB)
    · obtain ⟨hzVG, _, a, haB, haz⟩ := mem_openNeigh_iff.mp hzN
      by_cases hzC : z ∈ C
      · exact Finset.mem_union_left _ hzC
      · exact Finset.mem_union_right _ (mem_openNeigh_iff.mpr ⟨hzVG, hzC, a, hCbig_sub_C haB, haz⟩)
  -- Next, show `D.component b ⊆ C`!
  have hcmp_sub_C : D.component b ⊆ C := by
    intro v hv_cmp
    have hvVG : v ∈ VG := (D.component_subset_of_isRootedTD hD b) hv_cmp
    have hv_nX : v ∉ X := Finset.disjoint_left.mp hdisj_X hv_cmp
    have hξv : compression G VG D Tpref X v = Sum.inr b :=
      compression_of_mem_component hD hpref hne hbB hv_cmp
    rcases hcol with ⟨_, K, hKsub, _, _, hKmax, hKpre⟩
    have hbK : Sum.inr b ∈ K := by
      by_cases huE : u ∈ exploredVertices G VG D Tpref X
      · have hu_adh : u ∈ D.adhesion b := by
          by_contra hnot
          have hu_cmp : u ∈ D.component b := (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hub⟩, hnot⟩
          exact (not_mem_exploredVertices_iff hD hpref hne X (hD.1 b hub)).mpr ⟨b, hbB, hu_cmp⟩ huE
        have huK : Sum.inl u ∈ K := by
          have := ((hKpre u).mp huC).2; rwa [compression_of_explored huE] at this
        have hadj : (explorationGraph G VG D Tpref X).Adj (Sum.inl u) (Sum.inr b) :=
          ⟨hbB, hu_adh⟩
        have hbH : Sum.inr b ∈ explorationMinusX G VG D Tpref X := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbB), fun hmem => ?_⟩
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hmem; cases hEq
        exact hKmax _ huK _ hbH hadj
      · obtain ⟨b', hb'B, hu_cmp'⟩ := (not_mem_exploredVertices_iff hD hpref hne X (hD.1 b hub)).mp huE
        have hbb' : b = b' := by
          have hanc : D.tree.Ancestor b' b := D.ancestor_of_mem_component hD hu_cmp' hub
          by_contra hne'
          exact (mem_blockages_iff.mp hbB).2 b' (Ne.symm hne') hanc (mem_blockages_iff.mp hb'B).1
        subst hbb'
        have := ((hKpre u).mp huC).2
        rwa [compression_of_mem_component hD hpref hne hbB hu_cmp'] at this
    exact (hKpre v).mpr ⟨hvVG, hξv.symm ▸ hbK⟩
  refine ⟨hbB, hcmp_sub_C, hbag_sub_NC, fun p hpb => ?_⟩
  have hpE : p ∈ exploration G VG D Tpref X := by
    have hbApp : b ∈ D.tree.appendices (exploration G VG D Tpref X) :=
      (appendices_exploration_eq_blockages G VG hpref hne X).symm ▸ hbB
    obtain ⟨_, p', hp'E, hpb'⟩ := (D.tree.mem_appendices_iff).mp hbApp
    exact (Option.some.inj (hpb.symm.trans hpb')) ▸ hp'E
  refine ⟨hpE, ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  -- Then `D.adhesion b ∩ C = ∅` (since `D.adhesion b ⊆ D.bag p`), hence `D.adhesion b ⊆ X`!
  have hadh_sub_X : D.adhesion b ⊆ X := by
    intro z hz
    have hz_bag : z ∈ D.bag b := D.adhesion_subset_bag b hz
    have hz_p : z ∈ D.bag p := D.adhesion_subset_parent_bag hpb hz
    rcases Finset.mem_union.mp (hbag_sub_NC hz_bag) with hzC | hzN
    · exfalso
      have : z ∈ C ∩ D.bag p := Finset.mem_inter.mpr ⟨hzC, hz_p⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    · obtain ⟨C₁, hC₁, _, _, hNeq⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
      exact hC₁.openNeigh_subset_X (hNeq ▸ hzN)
  -- Therefore `Sum.inr b` has NO neighbour in `explorationMinusX`!
  -- Yet `C` is unblocked, so `K` has an explored vertex `Sum.inl v₀`, and `Sum.inr b ∈ K` (from `u ∈ D.bag b ∩ C`),
  -- impossible because `K` is connected in `H[K]`!
  obtain ⟨v₀, hv₀C, hv₀E⟩ := hunb
  rcases hcol with ⟨_, K, hKsub, _, hKconn, _, hKpre⟩
  have hv₀K : Sum.inl v₀ ∈ K := by
    have := ((hKpre v₀).mp hv₀C).2; rwa [compression_of_explored hv₀E] at this
  have hu_cmp : u ∈ D.component b := by
    refine (D.mem_component_iff).mpr ⟨⟨b, D.tree.ancestor_refl b, hub⟩, fun hu_adh => hu_nX (hadh_sub_X hu_adh)⟩
  have hbK : Sum.inr b ∈ K := by
    have := ((hKpre u).mp huC).2; rwa [compression_of_mem_component hD hpref hne hbB hu_cmp] at this
  obtain ⟨q⟩ := hKconn.preconnected ⟨Sum.inr b, hbK⟩ ⟨Sum.inl v₀, hv₀K⟩
  cases q with
  | @cons _ w _ hbw _ =>
    cases hw : w.1 with
    | inr b' =>
      have : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inr b') := by rw [← hw]; exact hbw
      exact this
    | inl z =>
      have hz_adh : z ∈ D.adhesion b := by
        have : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inl z) := by rw [← hw]; exact hbw
        exact this.2
      have hzH : Sum.inl z ∈ explorationMinusX G VG D Tpref X := hKsub (hw ▸ w.2)
      exact (Finset.mem_sdiff.mp hzH).2 (Finset.mem_image_of_mem Sum.inl (hadh_sub_X hz_adh))

/-- `compNodes C` is nonempty, contains `homeBag C`, is contained in `D.tree.subtree (homeBag C)`,
and is closed under parents above `homeBag C` (i.e. forms a rooted subtree of `D.tree` rooted at `homeBag C`)! -/
lemma compNodes_subtree_props {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    let r := homeBag G VG D Tpref X C
    let S := compNodes G VG D Tpref X C
    r ∈ S ∧
    (∀ t ∈ S, D.tree.Ancestor r t) ∧
    (∀ t ∈ S, t ≠ r → ∀ p, D.tree.parent t = some p → p ∈ S) ∧
    (∀ t ∈ S, t ∉ Tpref) := by
  intro r S
  by_cases hunb : IsUnblocked G VG D Tpref X C
  · have hhb := homeBag_spec hD hpref hne hmin hcol
    have hr_expl : r ∈ exploration G VG D Tpref X \ Tpref :=
      (lemma_4_21 hD hpref hne hmin hcol hunb hhb).1
    have hr_F : r ∈ exploration G VG D Tpref X := (Finset.mem_sdiff.mp hr_expl).1
    have hex_r : ∃ u ∈ C, u ∈ exploredVertices G VG D Tpref X ∧ u ∈ D.bag r := by
      rcases hhb with ⟨_, hex, _⟩ | ⟨hblk, _, _⟩
      · exact hex
      · obtain ⟨u, huC, huE⟩ := hunb; exact absurd huE (hblk u huC)
    obtain ⟨u_r, hu_rC, hu_rE, hu_rbag⟩ := hex_r
    have hr_anc_expl : ∀ s : V, (∃ v ∈ C, v ∈ exploredVertices G VG D Tpref X ∧ v ∈ D.bag s) → D.tree.Ancestor r s := by
      rcases hhb with ⟨_, _, hall⟩ | ⟨hblk, _, _⟩
      · exact hall
      · obtain ⟨u, huC, huE⟩ := hunb; exact absurd huE (hblk u huC)
    have hrS : r ∈ S := by
      dsimp only [S, compNodes]; simp only [hunb, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr_F, u_r, Finset.mem_inter.mpr ⟨hu_rC, hu_rbag⟩⟩)
    have hanc : ∀ t ∈ S, D.tree.Ancestor r t := by
      intro t ht
      dsimp only [S, compNodes] at ht; simp only [hunb, ↓reduceIte, Finset.mem_union] at ht
      rcases ht with h1 | h2
      · obtain ⟨htF, v, hv⟩ := Finset.mem_filter.mp h1
        obtain ⟨hvC, hvt⟩ := Finset.mem_inter.mp hv
        exact hr_anc_expl t ⟨v, hvC, (D.mem_bags_iff).mpr ⟨t, htF, hvt⟩, hvt⟩
      · obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
        have hspec := assocBlockages_spec hD hpref hne hmin hcol hunb hb
        cases hpb : D.tree.parent b with
        | none =>
          exfalso
          have hb_root := D.tree.parent_eq_none_iff.mp hpb
          exact (mem_blockages_iff.mp hspec.1).1.1 (hb_root ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne)
        | some p =>
          obtain ⟨hpF, v, hv⟩ := hspec.2.2.2 p hpb
          obtain ⟨hvC, hvp⟩ := Finset.mem_inter.mp hv
          have hrp := hr_anc_expl p ⟨v, hvC, (D.mem_bags_iff).mpr ⟨p, hpF, hvp⟩, hvp⟩
          exact D.tree.ancestor_trans (D.tree.ancestor_trans hrp (D.tree.ancestor_of_parent hpb))
            ((D.tree.mem_subtree_iff).mp htb)
    have hclosed : ∀ t ∈ S, t ≠ r → ∀ p, D.tree.parent t = some p → p ∈ S := by
      intro t ht htr p hpt
      dsimp only [S, compNodes] at ht ⊢; simp only [hunb, ↓reduceIte, Finset.mem_union] at ht ⊢
      rcases ht with h1 | h2
      · obtain ⟨htF, v, hv⟩ := Finset.mem_filter.mp h1
        obtain ⟨hvC, hvt⟩ := Finset.mem_inter.mp hv
        have hpF : p ∈ exploration G VG D Tpref X :=
          D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) htF (D.tree.ancestor_of_parent hpt)
        left
        refine Finset.mem_filter.mpr ⟨hpF, ?_⟩
        -- Since `C_0 ⊆ C` is connected containing all explored vertices of `C` (Lemma 4.16),
        -- a walk in `C_0` from `u_r ∈ D.bag r` to `v ∈ D.bag t` meets `D.bag p` (since `r ⪯ p ≺ t`)!
        obtain ⟨C₀, hC₀, hC₀sub, hC₀_expl, _⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
        have hu_r0 : u_r ∈ C₀ := hC₀_expl u_r hu_rC hu_rE
        have hv0 : v ∈ C₀ := hC₀_expl v hvC ((D.mem_bags_iff).mpr ⟨t, htF, hvt⟩)
        obtain ⟨q⟩ := hC₀.2.2.1.preconnected ⟨u_r, hu_r0⟩ ⟨v, hv0⟩
        let w : G.Walk u_r v := q.map (SimpleGraph.Embedding.induce _).toHom
        have hrp : D.tree.Ancestor r p := D.tree.ancestor_parent_of_ne (hanc t (by dsimp only [S, compNodes]; simp [hunb, h1])) (Ne.symm htr) hpt
        have hnot_tr : ¬ D.tree.Ancestor t r := fun h => htr (D.tree.ancestor_antisymm (hanc t (by dsimp only [S, compNodes]; simp [hunb, h1])) h).symm
        have hw_hits : ∃ z ∈ w.support, z ∈ D.adhesion t := by
          -- Every walk from `u_r ∈ D.bag r` (outside `D.component t`) to `v ∈ D.bag t` meets `D.adhesion t`!
          by_cases hv_adh : v ∈ D.adhesion t
          · exact ⟨v, w.end_mem_support, hv_adh⟩
          · have hv_cmp : v ∈ D.component t := (D.mem_component_iff).mpr ⟨⟨t, D.tree.ancestor_refl t, hvt⟩, hv_adh⟩
            have hu_ncmp : u_r ∉ D.component t := fun hc => hnot_tr (D.ancestor_of_mem_component hD hc hu_rbag)
            obtain ⟨z, hz, hza⟩ := walk_meets_adhesion_of_mem_component_and_out hD t w.reverse
              (fun y hy => hC₀.subset_vg (RootedTD.mem_pred_of_mem_support_induce q (by simpa using hy))) hv_cmp hu_ncmp
            exact ⟨z, by simpa using hz, hza⟩
        obtain ⟨z, hzw, hza⟩ := hw_hits
        exact ⟨z, Finset.mem_inter.mpr ⟨hC₀sub (RootedTD.mem_pred_of_mem_support_induce q hzw),
          D.adhesion_subset_parent_bag hpt hza⟩⟩
      · obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
        by_cases htb_eq : t = b
        · subst htb_eq
          have hspec := assocBlockages_spec hD hpref hne hmin hcol hunb hb
          obtain ⟨hpF, hpne⟩ := hspec.2.2.2 p hpt
          exact Or.inl (Finset.mem_filter.mpr ⟨hpF, hpne⟩)
        · right
          refine Finset.mem_biUnion.mpr ⟨b, hb, (D.tree.mem_subtree_iff).mpr
            (D.tree.ancestor_parent_of_ne ((D.tree.mem_subtree_iff).mp htb) (Ne.symm htb_eq) hpt)⟩
    have hnotPref : ∀ t ∈ S, t ∉ Tpref := fun t ht htP =>
      (Finset.mem_sdiff.mp hr_expl).2 (D.tree.ancestor_mem_of_isPrefix hpref htP (hanc t ht))
    exact ⟨hrS, hanc, hclosed, hnotPref⟩
  · -- Blocked component: `S = D.tree.subtree r` where `r ∈ blockages`!
    have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨t₀, ⟨ht₀B, hall_ξ, _, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    have hr_eq : r = t₀ := homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, ht₀B, hall_ξ⟩)
    have hS_eq : S = D.tree.subtree r := by
      change (if IsUnblocked G VG D Tpref X C then _ else D.tree.subtree r) = D.tree.subtree r
      simp only [hunb, ↓reduceIte]
    rw [hS_eq]
    refine ⟨D.tree.self_mem_subtree r, fun t ht => (D.tree.mem_subtree_iff).mp ht,
      fun t ht htr p hpt => (D.tree.mem_subtree_iff).mpr (D.tree.ancestor_parent_of_ne ((D.tree.mem_subtree_iff).mp ht) (Ne.symm htr) hpt),
      fun t ht htP => (mem_blockages_iff.mp (hr_eq ▸ ht₀B)).1.1 (D.tree.ancestor_mem_of_isPrefix hpref htP ((D.tree.mem_subtree_iff).mp ht))⟩

/-- Induced rooted tree `T^C` on `{t : V // t ∈ compNodes ... C}` rooted at `homeBag C`. -/
noncomputable def compTree {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    RootedTree {t : V // t ∈ compNodes G VG D Tpref X C} :=
  let hp := compNodes_subtree_props hD hpref hne hmin hcol
  { root := ⟨homeBag G VG D Tpref X C, hp.1⟩
    parent := fun t =>
      if h : t.1 = homeBag G VG D Tpref X C then none
      else match hpt : D.tree.parent t.1 with
        | none => none
        | some p => some ⟨p, hp.2.2.1 t.1 t.2 h p hpt⟩
    parent_root := by simp
    reaches_root := by
      intro t
      let par : {x : V // x ∈ compNodes G VG D Tpref X C} → Option {x : V // x ∈ compNodes G VG D Tpref X C} :=
        fun x =>
          if hx : x.1 = homeBag G VG D Tpref X C then none
          else match hpx : D.tree.parent x.1 with
            | none => none
            | some p => some ⟨p, hp.2.2.1 x.1 x.2 hx p hpx⟩
      suffices h : ∀ d : ℕ, ∀ u : {x : V // x ∈ compNodes G VG D Tpref X C},
          D.tree.depth u.1 - D.tree.depth (homeBag G VG D Tpref X C) ≤ d →
          ∃ k, (parentStep par)^[k] (some u) =
            some ⟨homeBag G VG D Tpref X C, hp.1⟩ from
        h (D.tree.depth t.1 - D.tree.depth (homeBag G VG D Tpref X C)) t le_rfl
      intro d
      induction d with
      | zero =>
        intro u hu
        have hanc := hp.2.1 u.1 u.2
        have hdle := D.tree.depth_le_of_ancestor hanc
        have heq : u = ⟨homeBag G VG D Tpref X C, hp.1⟩ :=
          Subtype.ext (D.tree.eq_of_ancestor_of_depth_eq hanc (by omega)).symm
        exact ⟨0, congrArg some heq⟩
      | succ d ih =>
        intro u hu
        by_cases hur : u.1 = homeBag G VG D Tpref X C
        · exact ⟨0, congrArg some (Subtype.ext hur)⟩
        · cases hpu : D.tree.parent u.1 with
          | none =>
            have hur_root := D.tree.parent_eq_none_iff.mp hpu
            have := D.tree.ancestor_antisymm (hp.2.1 u.1 u.2) (hur_root ▸ D.tree.root_ancestor _)
            exact absurd this.symm hur
          | some p =>
            have hdp := D.tree.depth_eq_succ_of_parent hpu
            have hanc_p := D.tree.ancestor_parent_of_ne (hp.2.1 u.1 u.2) (Ne.symm hur) hpu
            have hdle_p := D.tree.depth_le_of_ancestor hanc_p
            have hsub_le : D.tree.depth p - D.tree.depth (homeBag G VG D Tpref X C) ≤ d := by omega
            obtain ⟨k, hk⟩ := ih ⟨p, hp.2.2.1 u.1 u.2 hur p hpu⟩ hsub_le
            refine ⟨k + 1, ?_⟩
            rw [Function.iterate_succ_apply]
            have hstep : parentStep par (some u) = some ⟨p, hp.2.2.1 u.1 u.2 hur p hpu⟩ := by
              change par u = _
              dsimp only [par]
              simp only [hur, ↓reduceDIte]
              split
              · rename_i hnone; rw [hnone] at hpu; cases hpu
              · rename_i q hq; rw [hq] at hpu; exact congrArg some (Subtype.ext (Option.some.inj hpu))
            rw [hstep]
            exact hk }

/-- Component tree decomposition `T^C = (compTree, compBag)` (`[Dyn2023, §5.2]`). -/
noncomputable def compTD {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    RootedTD {t : V // t ∈ compNodes G VG D Tpref X C} where
  tree := compTree hD hpref hne hmin hcol
  bag t := compBag G VG D Tpref X C t.1

lemma compTree_isBinary {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    (compTree hD hpref hne hmin hcol).IsBinary := by
  intro u
  let T' := compTree hD hpref hne hmin hcol
  have hinj : (T'.children u).image Subtype.val ⊆ D.tree.children u.1 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hpw := (T'.mem_children_iff).mp hw
    dsimp only [T', compTree] at hpw
    by_cases hwr : w.1 = homeBag G VG D Tpref X C
    · simp only [hwr, ↓reduceDIte] at hpw; cases hpw
    · simp only [hwr, ↓reduceDIte] at hpw
      split at hpw
      · cases hpw
      · rename_i p hpar
        have hpu : p = u.1 := congrArg Subtype.val (Option.some.inj hpw)
        exact (D.tree.mem_children_iff).mpr (hpu ▸ hpar)
  calc (T'.children u).card = ((T'.children u).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (D.tree.children u.1).card := Finset.card_le_card hinj
    _ ≤ 2 := hbin u.1

lemma compTree_height_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C)
    (u : {t : V // t ∈ compNodes G VG D Tpref X C}) :
    (compTree hD hpref hne hmin hcol).height u ≤ D.tree.height u.1 := by
  let T' := compTree hD hpref hne hmin hcol
  suffices h : ∀ n : ℕ, ∀ x : {t : V // t ∈ compNodes G VG D Tpref X C},
      T'.height x ≤ n → T'.height x ≤ D.tree.height x.1 from
    h (T'.height u) u le_rfl
  intro n
  induction n with
  | zero => intro x hx; have := T'.one_le_height x; omega
  | succ n ih =>
    intro x hx
    by_cases hch : (T'.children x).Nonempty
    · rw [T'.height_eq_succ_sup_children hch] at hx ⊢
      obtain ⟨c', hc', hmax⟩ := Finset.exists_mem_eq_sup (T'.children x) hch T'.height
      rw [hmax]
      have hpc' : D.tree.parent c'.1 = some x.1 := by
        have hpw := (T'.mem_children_iff).mp hc'
        dsimp only [T', compTree] at hpw
        by_cases hwr : c'.1 = homeBag G VG D Tpref X C
        · simp only [hwr, ↓reduceDIte] at hpw; cases hpw
        · simp only [hwr, ↓reduceDIte] at hpw
          split at hpw
          · cases hpw
          · rename_i p hpar
            have hpx : p = x.1 := congrArg Subtype.val (Option.some.inj hpw)
            exact hpx ▸ hpar
      have hc'_mem : c'.1 ∈ D.tree.children x.1 := (D.tree.mem_children_iff).mpr hpc'
      have hle_n : T'.height c' ≤ n := by
        have : T'.height c' ≤ (T'.children x).sup T'.height := Finset.le_sup (f := T'.height) hc'
        omega
      have ihc := ih c' hle_n
      rw [D.tree.height_eq_succ_sup_children ⟨c'.1, hc'_mem⟩]
      have := Finset.le_sup (f := D.tree.height) hc'_mem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      rw [T'.height_leaf hch]
      exact D.tree.one_le_height x.1

/-- **Lemma 5.10 (`[Dyn2023, §5.2]`):**
For every collected component `C`, `compTD` is a valid binary rooted tree decomposition of
`G[C ∪ collInterface C]` whose root bag contains `collInterface C` and whose height is at most
`collHeight C`. -/
theorem lemma_5_10 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hcol : IsCollectedComp G VG D Tpref X C) :
    let DC := compTD hD hpref hne hmin hcol
    let B := collInterface G VG D Tpref X C
    DC.IsRootedTD G (C ∪ B) ∧
    DC.tree.IsBinary ∧
    B ⊆ DC.bag DC.tree.root ∧
    DC.tree.height DC.tree.root ≤ collHeight G VG D Tpref X C := by
  intro DC B
  have hbinC := compTree_isBinary hD hbin hpref hne hmin hcol
  have hhC : DC.tree.height DC.tree.root ≤ collHeight G VG D Tpref X C :=
    compTree_height_le hD hpref hne hmin hcol DC.tree.root
  have hB_sub_X := collInterface_subset_X hD hpref hne hmin hcol
  have hN_sub_B := openNeigh_subset_collInterface hD hpref hne hmin hcol
  have hC_sdiff := hcol.subset_vg_sdiff_X hD hpref hne hmin
  have hC_VG : C ⊆ VG := hC_sdiff.trans Finset.sdiff_subset
  have hB_VG : B ⊆ VG := hB_sub_X.trans hmin.1.2.1
  have hCB_VG : C ∪ B ⊆ VG := Finset.union_subset hC_VG hB_VG
  -- Helper: any walk in `D.tree` staying inside `compNodes C` lifts to `DC.tree`!
  have hwalk_lift : ∀ {s t : {x : V // x ∈ compNodes G VG D Tpref X C}}
      (q : D.tree.toSimpleGraph.Walk s.1 t.1),
      (∀ z ∈ q.support, z ∈ compNodes G VG D Tpref X C) →
      ∃ q' : DC.tree.toSimpleGraph.Walk s t, ∀ z ∈ q'.support, z.1 ∈ q.support := by
    intro s t q hq
    have hadj_lift : ∀ (a b : {x : V // x ∈ compNodes G VG D Tpref X C}),
        D.tree.toSimpleGraph.Adj a.1 b.1 → DC.tree.toSimpleGraph.Adj a b := by
      intro a b hab
      have hsub_props := compNodes_subtree_props hD hpref hne hmin hcol
      rcases hab with hpa | hpb
      · left
        have hne_a : a.1 ≠ homeBag G VG D Tpref X C := by
          intro h
          have hanc := hsub_props.2.1 b.1 b.2
          have hd1 := D.tree.depth_le_of_ancestor hanc
          have hd2 := D.tree.depth_eq_succ_of_parent (h ▸ hpa)
          omega
        dsimp only [DC, compTD, compTree]
        simp only [hne_a, ↓reduceDIte]
        split
        · rename_i hnone; rw [hnone] at hpa; cases hpa
        · rename_i p hp; rw [hp] at hpa; exact congrArg some (Subtype.ext (Option.some.inj hpa))
      · right
        have hne_b : b.1 ≠ homeBag G VG D Tpref X C := by
          intro h
          have hanc := hsub_props.2.1 a.1 a.2
          have hd1 := D.tree.depth_le_of_ancestor hanc
          have hd2 := D.tree.depth_eq_succ_of_parent (h ▸ hpb)
          omega
        dsimp only [DC, compTD, compTree]
        simp only [hne_b, ↓reduceDIte]
        split
        · rename_i hnone; rw [hnone] at hpb; cases hpb
        · rename_i p hp; rw [hp] at hpb; exact congrArg some (Subtype.ext (Option.some.inj hpb))
    let p_ind : (D.tree.toSimpleGraph.induce (compNodes G VG D Tpref X C : Set V)).Walk s t :=
      q.induce (compNodes G VG D Tpref X C : Set V) hq
    let hom : (D.tree.toSimpleGraph.induce (compNodes G VG D Tpref X C : Set V)) →g DC.tree.toSimpleGraph :=
      { toFun := id, map_rel' := @fun a b h => hadj_lift a b h }
    have hind_mem : ∀ {a b : V} (r : D.tree.toSimpleGraph.Walk a b)
        (hr : ∀ z ∈ r.support, z ∈ compNodes G VG D Tpref X C)
        (w : {x : V // x ∈ compNodes G VG D Tpref X C}),
        w ∈ (r.induce (compNodes G VG D Tpref X C : Set V) hr).support → w.1 ∈ r.support := by
      intro a b r hr w hw
      induction r with
      | nil => simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw ⊢; exact congrArg Subtype.val hw
      | cons _ rest ih =>
        simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr (ih _ hw')
    refine ⟨p_ind.map hom, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hind_mem q hq w hw
  by_cases hunb : IsUnblocked G VG D Tpref X C
  · -- **Unblocked case:** `B = openNeigh G VG C`, so `C ∪ B = closedNeigh G VG C`!
    have hB_eq : B = openNeigh G VG C := by simp [B, collInterface, hunb]
    have hCB_eq : C ∪ B = closedNeigh G VG C := by rw [hB_eq]; rfl
    -- Every node `t` with `(C ∩ D.bag t).Nonempty` belongs to `compNodes C`!
    have hmem_compNodes_of_inter : ∀ t : V, (C ∩ D.bag t).Nonempty → t ∈ compNodes G VG D Tpref X C := by
      intro t hne_t
      dsimp only [compNodes]; simp only [hunb, ↓reduceIte]
      by_cases htF : t ∈ exploration G VG D Tpref X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htF, hne_t⟩)
      · apply Finset.mem_union_right
        have ht_blk : ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b t := by
          rw [mem_exploration_iff] at htF; push Not at htF
          obtain ⟨b, hbt, hblk⟩ := htF
          exact ⟨b, mem_blockages_iff.mpr hblk, hbt⟩
        obtain ⟨b, hbB, hbt⟩ := ht_blk
        -- Show `b ∈ assocBlockages C` (`(C ∩ D.bag b).Nonempty`)!
        obtain ⟨v, hv⟩ := hne_t
        obtain ⟨hvC, hvt⟩ := Finset.mem_inter.mp hv
        have hb_assoc : b ∈ assocBlockages G VG D Tpref X C := by
          dsimp only [assocBlockages]; simp only [hunb, ↓reduceIte]
          refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
          by_cases hvb : v ∈ D.bag b
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvC, hvb⟩⟩
          · -- `v ∈ D.component b`, so `compression v = Sum.inr b`, and since `C` is unblocked, `Sum.inr b`
            -- has a neighbour `Sum.inl w ∈ K` (hence `w ∈ C ∩ D.adhesion b ⊆ C ∩ D.bag b`)!
            have hv_cmp : v ∈ D.component b :=
              (D.mem_component_iff).mpr ⟨⟨t, hbt, hvt⟩, fun h => hvb (D.adhesion_subset_bag b h)⟩
            obtain ⟨u₀, hu₀C, hu₀E⟩ := hunb
            rcases hcol with ⟨_, K, hKsub, _, hKconn, _, hKpre⟩
            have hbK : Sum.inr b ∈ K := by
              have := ((hKpre v).mp hvC).2; rwa [compression_of_mem_component hD hpref hne hbB hv_cmp] at this
            have hu₀K : Sum.inl u₀ ∈ K := by
              have := ((hKpre u₀).mp hu₀C).2; rwa [compression_of_explored hu₀E] at this
            obtain ⟨q⟩ := hKconn.preconnected ⟨Sum.inr b, hbK⟩ ⟨Sum.inl u₀, hu₀K⟩
            cases q with
            | @cons _ w _ hbw _ =>
              cases hw : w.1 with
              | inr b' =>
                have : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inr b') := by rw [← hw]; exact hbw
                exact False.elim this
              | inl z =>
                have hz_adh : z ∈ D.adhesion b := by
                  have : (explorationGraph G VG D Tpref X).Adj (Sum.inr b) (Sum.inl z) := by rw [← hw]; exact hbw
                  exact this.2
                have hzE : z ∈ exploredVertices G VG D Tpref X :=
                  adhesion_subset_exploredVertices hpref hne X hbB hz_adh
                have hzVG : z ∈ VG := hD.1 b (D.adhesion_subset_bag b hz_adh)
                have hzC : z ∈ C := (hKpre z).mpr ⟨hzVG, by rw [compression_of_explored hzE]; exact hw ▸ w.2⟩
                exact ⟨z, Finset.mem_inter.mpr ⟨hzC, D.adhesion_subset_bag b hz_adh⟩⟩
        exact Finset.mem_biUnion.mpr ⟨b, hb_assoc, (D.tree.mem_subtree_iff).mpr hbt⟩
    -- Helper: for any `t ∈ compNodes C` with `t ∉ F`, `D.bag t ⊆ closedNeigh G VG C`.
    have hunexpl_bag_sub : ∀ t ∈ compNodes G VG D Tpref X C, t ∉ exploration G VG D Tpref X →
        D.bag t ⊆ closedNeigh G VG C := by
      intro t ht htF
      dsimp only [compNodes] at ht; simp only [hunb, ↓reduceIte, Finset.mem_union] at ht
      rcases ht with h1 | h2
      · exact absurd (Finset.mem_filter.mp h1).1 htF
      · obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
        have hspec := assocBlockages_spec hD hpref hne hmin hcol hunb hb
        intro v hvt
        by_cases hvb : v ∈ D.bag b
        · exact hspec.2.2.1 hvb
        · have hv_cmp : v ∈ D.component b :=
            (D.mem_component_iff).mpr ⟨⟨t, (D.tree.mem_subtree_iff).mp htb, hvt⟩, fun h => hvb (D.adhesion_subset_bag b h)⟩
          exact Finset.mem_union_left _ (hspec.2.1 hv_cmp)
    -- Every vertex of `C` in `D.bag t` stays in `compBag t`, and `compBag t ⊆ C ∪ B`!
    have hbag_sub_CB : ∀ t : {x : V // x ∈ compNodes G VG D Tpref X C}, DC.bag t ⊆ C ∪ B := by
      intro t v hv
      rw [hCB_eq]
      dsimp only [DC, compTD, compBag] at hv
      split_ifs at hv with hcond
      · rcases Finset.mem_union.mp hv with h1 | h2
        · exact (Finset.mem_inter.mp h1).2
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).1
      · have htF : t.1 ∉ exploration G VG D Tpref X := fun h => hcond ⟨hunb, h⟩
        exact hunexpl_bag_sub t.1 t.2 htF hv
    have hC_bag_iff : ∀ (t : {x : V // x ∈ compNodes G VG D Tpref X C}) {v : ℕ},
        v ∈ C → (v ∈ DC.bag t ↔ v ∈ D.bag t.1) := by
      intro t v hvC
      dsimp only [DC, compTD, compBag]
      split_ifs with hcond
      · simp only [Finset.mem_union, Finset.mem_inter, pullNei, Finset.mem_sdiff]
        constructor
        · rintro (⟨hvt, _⟩ | ⟨hvN, _⟩)
          · exact hvt
          · exact absurd hvC (mem_openNeigh_iff.mp hvN).2.1
        · intro hvt; exact Or.inl ⟨hvt, Finset.mem_union_left _ hvC⟩
      · rfl
    -- Root bag contains `B = openNeigh G VG C`!
    have hB_root : B ⊆ DC.bag DC.tree.root := by
      rw [hB_eq]; intro v hvN
      have hr := homeBag_spec hD hpref hne hmin hcol
      have hrF : (homeBag G VG D Tpref X C) ∈ exploration G VG D Tpref X :=
        (Finset.mem_sdiff.mp (lemma_4_21 hD hpref hne hmin hcol hunb hr).1).1
      change v ∈ compBag G VG D Tpref X C (homeBag G VG D Tpref X C)
      dsimp only [compBag]; simp only [hunb, hrF, and_self, ↓reduceIte]
      by_cases hvr : v ∈ D.bag (homeBag G VG D Tpref X C)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvr, Finset.mem_union_right _ hvN⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_inter.mpr ⟨hvN, Finset.mem_sdiff.mpr ⟨?_, hvr⟩⟩
        -- Show `v ∈ D.component (homeBag C)`: `v` is adjacent to some `a ∈ C`, and all bags meeting `C` lie below `homeBag C`!
        obtain ⟨_, _, a, haC, hav⟩ := mem_openNeigh_iff.mp hvN
        obtain ⟨t, hat, hvt⟩ := hD.2.2.1 a (hC_VG haC) v (hB_VG (hB_eq ▸ hvN)) hav
        have ht_in : t ∈ compNodes G VG D Tpref X C := hmem_compNodes_of_inter t ⟨a, Finset.mem_inter.mpr ⟨haC, hat⟩⟩
        have hanc := (compNodes_subtree_props hD hpref hne hmin hcol).2.1 t ht_in
        exact (D.mem_component_iff).mpr ⟨⟨t, hanc, hvt⟩, fun h => hvr (D.adhesion_subset_bag _ h)⟩
    -- Helper: for `v ∈ B = openNeigh G VG C`, characterize `v ∈ DC.bag t`!
    have hB_bag_char : ∀ (t : {x : V // x ∈ compNodes G VG D Tpref X C}) {v : ℕ},
        v ∈ B → (v ∈ DC.bag t ↔ v ∈ D.bag t.1 ∨ (t.1 ∈ exploration G VG D Tpref X ∧ v ∈ D.component t.1)) := by
      intro t v hvB
      rw [hB_eq] at hvB
      dsimp only [DC, compTD, compBag]
      split_ifs with hcond
      · simp only [Finset.mem_union, Finset.mem_inter, pullNei, Finset.mem_sdiff, hcond.2, true_and]
        constructor
        · rintro (⟨hvt, _⟩ | ⟨_, hv_cmp, _⟩)
          · exact Or.inl hvt
          · exact Or.inr hv_cmp
        · rintro (hvt | hv_cmp)
          · exact Or.inl ⟨hvt, Finset.mem_union_right _ hvB⟩
          · by_cases hvt : v ∈ D.bag t.1
            · exact Or.inl ⟨hvt, Finset.mem_union_right _ hvB⟩
            · exact Or.inr ⟨hvB, hv_cmp, hvt⟩
      · have htF : t.1 ∉ exploration G VG D Tpref X := fun h => hcond ⟨hunb, h⟩
        simp [htF]
    refine ⟨⟨hbag_sub_CB, ?_, ?_, ?_⟩, hbinC, hB_root, hhC⟩
    · -- Vertex coverage
      intro v hv
      rcases Finset.mem_union.mp hv with hvC | hvB
      · obtain ⟨t, hvt⟩ := hD.2.1 v (hC_VG hvC)
        have ht_in := hmem_compNodes_of_inter t ⟨v, Finset.mem_inter.mpr ⟨hvC, hvt⟩⟩
        exact ⟨⟨t, ht_in⟩, (hC_bag_iff ⟨t, ht_in⟩ hvC).mpr hvt⟩
      · exact ⟨DC.tree.root, hB_root hvB⟩
    · -- Edge coverage
      intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huC | huB
      · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hC_VG huC) v (hCB_VG hv) huv
        have ht_in := hmem_compNodes_of_inter t ⟨u, Finset.mem_inter.mpr ⟨huC, hut⟩⟩
        refine ⟨⟨t, ht_in⟩, (hC_bag_iff ⟨t, ht_in⟩ huC).mpr hut, ?_⟩
        rcases Finset.mem_union.mp hv with hvC | hvB
        · exact (hC_bag_iff ⟨t, ht_in⟩ hvC).mpr hvt
        · exact (hB_bag_char ⟨t, ht_in⟩ hvB).mpr (Or.inl hvt)
      · rcases Finset.mem_union.mp hv with hvC | hvB
        · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hB_VG huB) v (hC_VG hvC) huv
          have ht_in := hmem_compNodes_of_inter t ⟨v, Finset.mem_inter.mpr ⟨hvC, hvt⟩⟩
          exact ⟨⟨t, ht_in⟩, (hB_bag_char ⟨t, ht_in⟩ huB).mpr (Or.inl hut), (hC_bag_iff ⟨t, ht_in⟩ hvC).mpr hvt⟩
        · exact ⟨DC.tree.root, hB_root huB, hB_root hvB⟩
    · -- Connectedness of bags containing `v ∈ C ∪ B`
      intro v hv
      rcases Finset.mem_union.mp hv with hvC | hvB
      · -- `v ∈ C`: every bag of `D` containing `v` lies in `compNodes C` and has `v ∈ DC.bag t ↔ v ∈ D.bag t`!
        obtain ⟨t₀, hvt₀⟩ := hD.2.1 v (hC_VG hvC)
        have ht₀_in := hmem_compNodes_of_inter t₀ ⟨v, Finset.mem_inter.mpr ⟨hvC, hvt₀⟩⟩
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨⟨t₀, ht₀_in⟩, (hC_bag_iff ⟨t₀, ht₀_in⟩ hvC).mpr hvt₀⟩⟩ }
        have haD : v ∈ D.bag a.1.1 := (hC_bag_iff a.1 hvC).mp a.2
        have hbD : v ∈ D.bag b.1.1 := (hC_bag_iff b.1 hvC).mp b.2
        obtain ⟨w⟩ := (hD.2.2.2 v (hC_VG hvC)).preconnected ⟨a.1.1, haD⟩ ⟨b.1.1, hbD⟩
        let p : D.tree.toSimpleGraph.Walk a.1.1 b.1.1 := w.map (SimpleGraph.Embedding.induce _).toHom
        have hp_v : ∀ z ∈ p.support, v ∈ D.bag z := fun z hz => RootedTD.mem_pred_of_mem_support_induce w hz
        have hp_in : ∀ z ∈ p.support, z ∈ compNodes G VG D Tpref X C := fun z hz =>
          hmem_compNodes_of_inter z ⟨v, Finset.mem_inter.mpr ⟨hvC, hp_v z hz⟩⟩
        obtain ⟨q', hq'⟩ := hwalk_lift p hp_in
        exact ⟨q'.induce {z | v ∈ DC.bag z} (fun z hz => (hC_bag_iff z hvC).mpr (hp_v z.1 (hq' z hz)))⟩
      · -- `v ∈ B`: `v ∈ DC.bag DC.tree.root`, and for every `t` with `v ∈ DC.bag t`, the parent path
        -- from `t` up to `DC.tree.root` stays inside `{z | v ∈ DC.bag z}`!
        have hclimb : ∀ d : ℕ, ∀ (t : {x : V // x ∈ compNodes G VG D Tpref X C}),
            DC.tree.depth t = d → ∀ (hvt : v ∈ DC.bag t),
            (DC.tree.toSimpleGraph.induce {z | v ∈ DC.bag z}).Reachable ⟨t, hvt⟩ ⟨DC.tree.root, hB_root hvB⟩ := by
          intro d
          induction d with
          | zero =>
            intro t ht hvt
            have htr : t = DC.tree.root := (DC.tree.depth_eq_zero_iff).mp ht
            subst htr; exact SimpleGraph.Reachable.refl _
          | succ d ih =>
            intro t ht hvt
            cases hpt : DC.tree.parent t with
            | none =>
              have htr := DC.tree.parent_eq_none_iff.mp hpt
              subst htr; exact SimpleGraph.Reachable.refl _
            | some p =>
              have hdt_p : D.tree.parent t.1 = some p.1 := by
                dsimp only [DC, compTD, compTree] at hpt
                by_cases htr : t.1 = homeBag G VG D Tpref X C
                · simp only [htr, ↓reduceDIte] at hpt; cases hpt
                · simp only [htr, ↓reduceDIte] at hpt
                  split at hpt
                  · cases hpt
                  · rename_i q hpar; exact (congrArg Subtype.val (Option.some.inj hpt)) ▸ hpar
              -- Show `v ∈ DC.bag p`!
              have hcmp_mono : ∀ {a b : V}, D.tree.Ancestor a b → D.component b ⊆ D.component a := by
                intro a b hab w hwb
                obtain ⟨⟨s, hbs, hws⟩, hw_nadh_b⟩ := (D.mem_component_iff).mp hwb
                refine (D.mem_component_iff).mpr ⟨⟨s, D.tree.ancestor_trans hab hbs, hws⟩, fun hw_adh_a => ?_⟩
                cases hpa : D.tree.parent a with
                | none =>
                  have ha_r := D.tree.parent_eq_none_iff.mp hpa
                  simp [RootedTD.adhesion, hpa] at hw_adh_a
                | some pa =>
                  have hw_pa : w ∈ D.bag pa := D.adhesion_subset_parent_bag hpa hw_adh_a
                  have hb_pa : D.tree.Ancestor b pa := D.ancestor_of_mem_component hD hwb hw_pa
                  have h1 := D.tree.depth_le_of_ancestor (D.tree.ancestor_trans hab hb_pa)
                  have h2 := D.tree.depth_eq_succ_of_parent hpa
                  omega
              have hvp : v ∈ DC.bag p := by
                have hvp_or : v ∈ D.bag p.1 ∨ (p.1 ∈ exploration G VG D Tpref X ∧ v ∈ D.component p.1) := by
                  by_cases hvpD : v ∈ D.bag p.1
                  · exact Or.inl hvpD
                  · right
                    -- Since `v ∈ DC.bag t` and `v ∉ D.bag p.1`, `v` is NOT in `D.adhesion t.1`, so `v ∈ D.component t.1 ⊆ D.component p.1`!
                    have hv_sub_t : v ∈ D.bags (D.tree.subtree t.1) := by
                      rcases (hB_bag_char t hvB).mp hvt with h1 | ⟨_, h2⟩
                      · exact (D.mem_bags_iff).mpr ⟨t.1, D.tree.self_mem_subtree t.1, h1⟩
                      · exact (Finset.mem_sdiff.mp h2).1
                    have hv_nadh_t : v ∉ D.adhesion t.1 := fun h => hvpD (D.adhesion_subset_parent_bag hdt_p h)
                    have hv_cmp_t : v ∈ D.component t.1 := Finset.mem_sdiff.mpr ⟨hv_sub_t, hv_nadh_t⟩
                    have hv_cmp_p : v ∈ D.component p.1 :=
                      hcmp_mono (D.tree.ancestor_of_parent hdt_p) hv_cmp_t
                    -- And `p.1 ∈ exploration`: if `p.1 ∉ exploration`, then `p.1` has a blockage ancestor `b`,
                    -- so `v ∈ D.component p.1 ⊆ D.component b`, contradicting `v ∈ X` and `lemma_4_13`!
                    have hpF : p.1 ∈ exploration G VG D Tpref X := by
                      by_contra hnotF
                      rw [mem_exploration_iff] at hnotF; push Not at hnotF
                      obtain ⟨b, hbp, hblk⟩ := hnotF
                      have hv_cmp_b := hcmp_mono hbp hv_cmp_p
                      exact Finset.disjoint_left.mp (lemma_4_13 hD hpref hmin hblk) hv_cmp_b (hB_sub_X hvB)
                    exact ⟨hpF, hv_cmp_p⟩
                exact (hB_bag_char p hvB).mpr hvp_or
              have hstep : (DC.tree.toSimpleGraph.induce {z | v ∈ DC.bag z}).Adj ⟨t, hvt⟩ ⟨p, hvp⟩ := Or.inl hpt
              have hdp := DC.tree.depth_eq_succ_of_parent hpt
              exact hstep.reachable.trans (ih p (by omega) hvp)
        exact { preconnected := fun a b =>
                  (hclimb (DC.tree.depth a.1) a.1 rfl a.2).trans (hclimb (DC.tree.depth b.1) b.1 rfl b.2).symm,
                nonempty := ⟨⟨DC.tree.root, hB_root hvB⟩⟩ }
  · -- **Blocked case:** `compNodes C = D.tree.subtree r`, `compBag = D.bag`, `r` is the unique blockage of `C`!
    have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨r, ⟨hrB, hall_ξ, hC_sub_cmp, hN_sub⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    have hr_eq : homeBag G VG D Tpref X C = r :=
      homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hrB, hall_ξ⟩)
    have hB_eq : B = D.bag r ∩ X := by simp [B, collInterface, hunb, hr_eq]
    have hdisj_X : Disjoint (D.component r) X := lemma_4_13 hD hpref hmin (mem_blockages_iff.mp hrB)
    -- Every `v ∈ D.component r` belongs to `C`!
    have hC_eq_cmp : C = D.component r := by
      apply Finset.Subset.antisymm hC_sub_cmp
      intro v hv_cmp
      obtain ⟨u₀, hu₀C⟩ := hcol.1
      rcases hcol with ⟨_, K, _, _, _, _, hKpre⟩
      have hrK : Sum.inr r ∈ K := by
        have := ((hKpre u₀).mp hu₀C).2; rwa [hall_ξ u₀ hu₀C] at this
      exact (hKpre v).mpr ⟨(D.component_subset_of_isRootedTD hD r) hv_cmp,
        (compression_of_mem_component hD hpref hne hrB hv_cmp).symm ▸ hrK⟩
    have hcompNodes_eq : compNodes G VG D Tpref X C = D.tree.subtree r := by
      dsimp only [compNodes]; simp [hunb, hr_eq]
    have hbag_eq : ∀ t : {x : V // x ∈ compNodes G VG D Tpref X C}, DC.bag t = D.bag t.1 := fun t => by
      dsimp only [DC, compTD, compBag]; simp [hunb]
    have hbag_sub : ∀ t : {x : V // x ∈ compNodes G VG D Tpref X C}, DC.bag t ⊆ C ∪ B := by
      intro t v hvt
      rw [hbag_eq] at hvt
      have hrt : D.tree.Ancestor r t.1 := (D.tree.mem_subtree_iff).mp (hcompNodes_eq ▸ t.2)
      by_cases hv_adh : v ∈ D.adhesion r
      · -- `v ∈ D.adhesion r`: since `r` is a blockage for a blocked component `C = cmp(r)` (so `C` is nonempty
        -- and `v ∈ D.adhesion r` is explored), can `v ∉ X`? NO! If `v ∉ X`, `Sum.inl v` would be adjacent to `Sum.inr r`
        -- in `H - X`, contradicting that `C` is blocked!
        have hvX : v ∈ X := by
          by_contra hv_nX
          have hvE : v ∈ exploredVertices G VG D Tpref X := adhesion_subset_exploredVertices hpref hne X hrB hv_adh
          obtain ⟨u₀, hu₀C⟩ := hcol.1
          rcases hcol with ⟨_, K, _, _, _, hKmax, hKpre⟩
          have hrK : Sum.inr r ∈ K := by
            have := ((hKpre u₀).mp hu₀C).2; rwa [hall_ξ u₀ hu₀C] at this
          have hvH : Sum.inl v ∈ explorationMinusX G VG D Tpref X := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvE), fun hmem => ?_⟩
            obtain ⟨x, hxX, hEq⟩ := Finset.mem_image.mp hmem
            exact hv_nX (Sum.inl.inj hEq ▸ hxX)
          have hadj : (explorationGraph G VG D Tpref X).Adj (Sum.inr r) (Sum.inl v) := ⟨hrB, hv_adh⟩
          have hvK : Sum.inl v ∈ K := hKmax _ hrK _ hvH hadj
          have hvC : v ∈ C := (hKpre v).mpr ⟨hD.1 r (D.adhesion_subset_bag r hv_adh),
            by rw [compression_of_explored hvE]; exact hvK⟩
          exact hblk_col v hvC hvE
        exact Finset.mem_union_right _ (hB_eq ▸ Finset.mem_inter.mpr ⟨D.adhesion_subset_bag r hv_adh, hvX⟩)
      · exact Finset.mem_union_left _ (hC_eq_cmp ▸ (D.mem_component_iff).mpr ⟨⟨t.1, hrt, hvt⟩, hv_adh⟩)
    have hB_root : B ⊆ DC.bag DC.tree.root := by
      rw [hbag_eq, hB_eq]; change D.bag r ∩ X ⊆ D.bag (homeBag G VG D Tpref X C)
      rw [hr_eq]; exact Finset.inter_subset_left
    refine ⟨⟨hbag_sub, ?_, ?_, ?_⟩, hbinC, hB_root, hhC⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hvC | hvB
      · obtain ⟨t, hvt⟩ := hD.2.1 v (hC_VG hvC)
        have hrt : D.tree.Ancestor r t := D.ancestor_of_mem_component hD (hC_eq_cmp ▸ hvC) hvt
        have ht_in : t ∈ compNodes G VG D Tpref X C := hcompNodes_eq ▸ (D.tree.mem_subtree_iff).mpr hrt
        exact ⟨⟨t, ht_in⟩, (hbag_eq ⟨t, ht_in⟩).symm ▸ hvt⟩
      · exact ⟨DC.tree.root, hB_root hvB⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huC | huB
      · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hC_VG huC) v (hCB_VG hv) huv
        have hrt : D.tree.Ancestor r t := D.ancestor_of_mem_component hD (hC_eq_cmp ▸ huC) hut
        have ht_in : t ∈ compNodes G VG D Tpref X C := hcompNodes_eq ▸ (D.tree.mem_subtree_iff).mpr hrt
        exact ⟨⟨t, ht_in⟩, (hbag_eq ⟨t, ht_in⟩).symm ▸ hut, (hbag_eq ⟨t, ht_in⟩).symm ▸ hvt⟩
      · rcases Finset.mem_union.mp hv with hvC | hvB
        · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hB_VG huB) v (hC_VG hvC) huv
          have hrt : D.tree.Ancestor r t := D.ancestor_of_mem_component hD (hC_eq_cmp ▸ hvC) hvt
          have ht_in : t ∈ compNodes G VG D Tpref X C := hcompNodes_eq ▸ (D.tree.mem_subtree_iff).mpr hrt
          exact ⟨⟨t, ht_in⟩, (hbag_eq ⟨t, ht_in⟩).symm ▸ hut, (hbag_eq ⟨t, ht_in⟩).symm ▸ hvt⟩
        · exact ⟨DC.tree.root, hB_root huB, hB_root hvB⟩
    · intro v hv
      -- Every node `t` in `D.tree.subtree r` containing `v` connects to `lca` (inside `subtree r`)!
      have hne_v : ∃ t : {x : V // x ∈ compNodes G VG D Tpref X C}, v ∈ DC.bag t := by
        rcases Finset.mem_union.mp hv with hvC | hvB
        · obtain ⟨t, hvt⟩ := hD.2.1 v (hC_VG hvC)
          have hrt : D.tree.Ancestor r t := D.ancestor_of_mem_component hD (hC_eq_cmp ▸ hvC) hvt
          have ht_in : t ∈ compNodes G VG D Tpref X C := hcompNodes_eq ▸ (D.tree.mem_subtree_iff).mpr hrt
          exact ⟨⟨t, ht_in⟩, (hbag_eq ⟨t, ht_in⟩).symm ▸ hvt⟩
        · exact ⟨DC.tree.root, hB_root hvB⟩
      obtain ⟨t₀, hvt₀⟩ := hne_v
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨t₀, hvt₀⟩⟩ }
      have haD : v ∈ D.bag a.1.1 := hbag_eq a.1 ▸ a.2
      have hbD : v ∈ D.bag b.1.1 := hbag_eq b.1 ▸ b.2
      obtain ⟨w⟩ := (hD.2.2.2 v (hCB_VG hv)).preconnected ⟨a.1.1, haD⟩ ⟨b.1.1, hbD⟩
      -- Walk `w` stays in `D.tree.subtree r` (replace `w` by `w.toPath` so it never leaves `subtree r`!)
      let wp := w.toPath
      have hwp_in : ∀ z : {x : V // v ∈ D.bag x}, z ∈ wp.1.support → z.1 ∈ compNodes G VG D Tpref X C := by
        intro z hz
        rw [hcompNodes_eq, D.tree.mem_subtree_iff]
        by_contra hnot
        let p1 := (wp.1.takeUntil z hz).map (SimpleGraph.Embedding.induce _).toHom
        let p2 := (wp.1.dropUntil z hz).map (SimpleGraph.Embedding.induce _).toHom
        have ha_r : D.tree.Ancestor r a.1.1 := (D.tree.mem_subtree_iff).mp (hcompNodes_eq ▸ a.1.2)
        have hb_r : D.tree.Ancestor r b.1.1 := (D.tree.mem_subtree_iff).mp (hcompNodes_eq ▸ b.1.2)
        have hr1 : r ∈ p1.support := walk_meets_of_ancestor_not_ancestor D.tree ha_r hnot p1
        have hr2 : r ∈ p2.support := by
          have h := walk_meets_of_ancestor_not_ancestor D.tree hb_r hnot p2.reverse
          exact List.mem_reverse.mp (SimpleGraph.Walk.support_reverse p2 ▸ h)
        have hr_v : v ∈ D.bag r := RootedTD.mem_pred_of_mem_support_induce (wp.1.takeUntil z hz) hr1
        have hr_in1 : (⟨r, hr_v⟩ : {x : V // v ∈ D.bag x}) ∈ (wp.1.takeUntil z hz).support := by
          dsimp only [p1] at hr1
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hr1
          obtain ⟨x, hx, hxr⟩ := hr1; exact (Subtype.ext hxr : x = ⟨r, hr_v⟩) ▸ hx
        have hr_in2 : (⟨r, hr_v⟩ : {x : V // v ∈ D.bag x}) ∈ (wp.1.dropUntil z hz).support := by
          dsimp only [p2] at hr2
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hr2
          obtain ⟨x, hx, hxr⟩ := hr2; exact (Subtype.ext hxr : x = ⟨r, hr_v⟩) ▸ hx
        have hne_rz : (⟨r, hr_v⟩ : {x : V // v ∈ D.bag x}) ≠ z := fun h => hnot (h ▸ D.tree.ancestor_refl r)
        have hspec := SimpleGraph.Walk.take_spec wp.1 hz
        have hnd : wp.1.support.Nodup := wp.2.support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append] at hnd
        have hr_tail : (⟨r, hr_v⟩ : {x : V // v ∈ D.bag x}) ∈ (wp.1.dropUntil z hz).support.tail := by
          cases hdrop : wp.1.dropUntil z hz with
          | nil =>
            rw [hdrop, SimpleGraph.Walk.support_nil, List.mem_singleton] at hr_in2
            exact absurd hr_in2 hne_rz
          | cons _ rest =>
            rw [hdrop, SimpleGraph.Walk.support_cons] at hr_in2
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            rcases List.mem_cons.mp hr_in2 with h | h
            · exact absurd h hne_rz
            · exact h
        exact List.disjoint_of_nodup_append hnd hr_in1 hr_tail
      let p := wp.1.map (SimpleGraph.Embedding.induce {t | v ∈ D.bag t}).toHom
      have hp_v : ∀ z ∈ p.support, v ∈ D.bag z := fun z hz => RootedTD.mem_pred_of_mem_support_induce wp.1 hz
      have hp_in : ∀ z ∈ p.support, z ∈ compNodes G VG D Tpref X C := fun z hz => by
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz; exact hwp_in x hx
      obtain ⟨q', hq'⟩ := hwalk_lift p hp_in
      exact ⟨q'.induce {z | v ∈ DC.bag z} (fun z hz => by show v ∈ DC.bag z; rw [hbag_eq z]; exact hp_v z.1 (hq' z hz))⟩

/-- **Lemma 5.11 (`[Dyn2023, §5.2]`, `lem:exchange-argument`):**
For a `d_T`-minimal `c`-small `k`-closure `X` (where `ω(v) = depthFun(v)`):
1. For every collected component `C` and every `t ∈ compNodes C`:
   - if `t ∈ F` (`exploration`), then `|(compTD C).bag t| < |D.bag t|` (strict bag decrease!);
   - if `t ∉ F`, then `|(compTD C).bag t| = |D.bag t|`;
   - `(compTD C).tree.height t ≤ D.tree.height t.1`.
2. **Multiplicity (`origin⁻¹`):**
   - every `t ∈ F` belongs to `compNodes C` for at most `|D.bag t|` collected components `C`
     (hence at most `ℓ + 1` when `|D.bag t| ≤ ℓ + 1`);
   - every `t ∉ F` belongs to `compNodes C` for at most **one** collected component `C`. -/
theorem lemma_5_11 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X) :
    (∀ C (hC : C ∈ collectedComps G VG D Tpref X),
      let hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC
      let DC := compTD hD hpref hne hmin hcol
      ∀ t : {x : V // x ∈ compNodes G VG D Tpref X C},
        (t.1 ∈ exploration G VG D Tpref X → (DC.bag t).card < (D.bag t.1).card) ∧
        (t.1 ∉ exploration G VG D Tpref X → (DC.bag t).card = (D.bag t.1).card) ∧
        DC.tree.height t ≤ D.tree.height t.1) ∧
    (∀ t ∈ exploration G VG D Tpref X,
      ((collectedComps G VG D Tpref X).filter fun C => t ∈ compNodes G VG D Tpref X C).card ≤ (D.bag t).card) ∧
    (∀ t : V, t ∉ exploration G VG D Tpref X →
      ∀ C₁ ∈ collectedComps G VG D Tpref X, ∀ C₂ ∈ collectedComps G VG D Tpref X,
        t ∈ compNodes G VG D Tpref X C₁ → t ∈ compNodes G VG D Tpref X C₂ → C₁ = C₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hcol DC t
    refine ⟨?_, ?_, compTree_height_le hD hpref hne hmin hcol t⟩
    · -- **Explored node `t.1 ∈ F`: strict bag decrease `|compBag t| < |D.bag t|`!**
      intro htF
      have hunb : IsUnblocked G VG D Tpref X C := by
        by_contra hnot
        have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hnot ⟨w, hw, hwE⟩
        obtain ⟨r, ⟨hrB, hall_ξ, _, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
        have hr_eq : homeBag G VG D Tpref X C = r :=
          homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hrB, hall_ξ⟩)
        have hrt : D.tree.Ancestor r t.1 := (D.tree.mem_subtree_iff).mp (by
          have := t.2; dsimp only [compNodes] at this; simp only [hnot, ↓reduceIte, hr_eq] at this; exact this)
        exact (mem_exploration_iff.mp htF) r hrt (mem_blockages_iff.mp hrB)
      have hbag_def : DC.bag t = (D.bag t.1 ∩ closedNeigh G VG C) ∪ pullNei G VG D C t.1 := by
        dsimp only [DC, compTD, compBag]; simp [hunb, htF]
      rw [hbag_def]
      have hdisj : Disjoint (D.bag t.1 ∩ closedNeigh G VG C) (pullNei G VG D C t.1) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).2).2 (Finset.mem_inter.mp hv1).1
      rw [Finset.card_union_of_disjoint hdisj]
      have hsplit : (D.bag t.1 ∩ closedNeigh G VG C).card + (D.bag t.1 \ closedNeigh G VG C).card = (D.bag t.1).card :=
        Finset.card_inter_add_card_sdiff _ _
      suffices hlt : (pullNei G VG D C t.1).card < (D.bag t.1 \ closedNeigh G VG C).card by omega
      have htNotPref : t.1 ∉ Tpref := (compNodes_subtree_props hD hpref hne hmin hcol).2.2.2 t.1 t.2
      obtain ⟨C₀, hC₀, hC₀sub, hC₀_expl, hNeq⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
      by_cases hpull_emp : pullNei G VG D C t.1 = ∅
      · rw [hpull_emp, Finset.card_empty]
        -- Must show `(D.bag t.1 \ closedNeigh G VG C).Nonempty`: otherwise `D.bag t.1 ⊆ closedNeigh G VG C`!
        by_contra h0
        have hsub_N : D.bag t.1 ⊆ closedNeigh G VG C := by
          have hemp : D.bag t.1 \ closedNeigh G VG C = ∅ := Finset.card_eq_zero.mp (by omega)
          exact Finset.sdiff_eq_empty_iff_subset.mp hemp
        have ht_meets_C : (C ∩ D.bag t.1).Nonempty := by
          have ht2 := t.2; dsimp only [compNodes] at ht2; simp only [hunb, ↓reduceIte, Finset.mem_union] at ht2
          rcases ht2 with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exfalso
            obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
            have hbB := (assocBlockages_spec hD hpref hne hmin hcol hunb hb).1
            exact (mem_exploration_iff.mp htF) b ((D.tree.mem_subtree_iff).mp htb) (mem_blockages_iff.mp hbB)
        obtain ⟨u₀, hu₀⟩ := ht_meets_C
        obtain ⟨hu₀C, hu₀bag⟩ := Finset.mem_inter.mp hu₀
        have hu₀C0 : u₀ ∈ C₀ := hC₀_expl u₀ hu₀C ((D.mem_bags_iff).mpr ⟨t.1, htF, hu₀bag⟩)
        have hbag_sub_NC0 : D.bag t.1 ⊆ closedNeigh G VG C₀ := by
          intro v hvt
          rcases Finset.mem_union.mp (hsub_N hvt) with hvC | hvN
          · exact Finset.mem_union_left _ (hC₀_expl v hvC ((D.mem_bags_iff).mpr ⟨t.1, htF, hvt⟩))
          · exact Finset.mem_union_right _ (hNeq ▸ hvN)
        have ht_cand : IsBlockageCandidate G VG D Tpref X t.1 :=
          ⟨htNotPref, Or.inl ⟨C₀, hC₀.1, hC₀.2.2.1, ⟨u₀, Finset.mem_inter.mpr ⟨hu₀bag, hu₀C0⟩⟩, hbag_sub_NC0⟩⟩
        -- Minimal-depth ancestor of `t.1` satisfying `IsBlockageCandidate` is a blockage, contradicting `htF`!
        let ancCands : Finset V := Finset.univ.filter fun a => D.tree.Ancestor a t.1 ∧ IsBlockageCandidate G VG D Tpref X a
        have ht_in_anc : t.1 ∈ ancCands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.tree.ancestor_refl _, ht_cand⟩
        obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image ancCands D.tree.depth ⟨t.1, ht_in_anc⟩
        obtain ⟨_, hat, ha_cand⟩ := Finset.mem_filter.mp ha_mem
        have ha_blk : IsBlockage G VG D Tpref X a := by
          refine ⟨ha_cand, fun b hba hba_anc hb_cand => ?_⟩
          have hb_mem : b ∈ ancCands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.tree.ancestor_trans hba_anc hat, hb_cand⟩
          have hd1 := ha_min b hb_mem
          have hd2 := D.tree.depth_le_of_ancestor hba_anc
          exact hba (D.tree.eq_of_ancestor_of_depth_eq hba_anc (le_antisymm hd2 hd1))
        exact (mem_exploration_iff.mp htF) a hat ha_blk
      · -- `pullNei` is nonempty: assume for contradiction `|pullNei| ≥ |bag(t) \ N[C]|` and contradict Lemma 4.7!
        by_contra hge; push Not at hge
        let P := pullNei G VG D C t.1
        let Q := D.bag t.1 \ closedNeigh G VG C
        let S := (openNeigh G VG C₀ \ P) ∪ Q
        have hP_sub_NC0 : P ⊆ openNeigh G VG C₀ := hNeq ▸ Finset.inter_subset_left
        have hS_VG : S ⊆ VG := Finset.union_subset (Finset.sdiff_subset.trans hC₀.openNeigh_subset_vg)
          (Finset.sdiff_subset.trans (hD.1 t.1))
        have hC_sdiff := hcol.subset_vg_sdiff_X hD hpref hne hmin
        have hS_card : S.card ≤ (openNeigh G VG C₀).card := by
          have h1 : S.card ≤ (openNeigh G VG C₀ \ P).card + Q.card := Finset.card_union_le _ _
          have h2 : (openNeigh G VG C₀ \ P).card = (openNeigh G VG C₀).card - P.card :=
            Finset.card_sdiff_of_subset hP_sub_NC0
          have h3 : P.card ≤ (openNeigh G VG C₀).card := Finset.card_le_card hP_sub_NC0
          have hge' : Q.card ≤ P.card := hge
          omega
        -- Strict weight drop: every `v ∈ P` has `depthFun(v) > depth(t.1)` while every `u ∈ Q ⊆ D.bag t.1` has `depthFun(u) ≤ depth(t.1)`!
        have hP_deep : ∀ v ∈ P, D.tree.depth t.1 < D.depthFun hD v := by
          intro v hv
          have hv_cmp : v ∈ D.component t.1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
          have hv_nbag : v ∉ D.bag t.1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          have hvVG : v ∈ VG := (D.component_subset_of_isRootedTD hD t.1) hv_cmp
          have hanc := D.ancestor_of_mem_component hD hv_cmp (D.topNode_mem_bag hD hvVG)
          have hne_top : t.1 ≠ D.topNode hD hvVG := fun h => hv_nbag (h ▸ D.topNode_mem_bag hD hvVG)
          have hle := D.tree.depth_le_of_ancestor hanc
          have hne_d : D.tree.depth t.1 ≠ D.tree.depth (D.topNode hD hvVG) := fun h =>
            hne_top (D.tree.eq_of_ancestor_of_depth_eq hanc h)
          simp only [RootedTD.depthFun, hvVG, ↓reduceDIte]; omega
        have hQ_shallow : ∀ u ∈ Q, D.depthFun hD u ≤ D.tree.depth t.1 := by
          intro u hu
          have hut : u ∈ D.bag t.1 := (Finset.mem_sdiff.mp hu).1
          have huVG : u ∈ VG := hD.1 t.1 hut
          simp only [RootedTD.depthFun, huVG, ↓reduceDIte]
          exact D.tree.depth_le_of_ancestor (D.topNode_ancestor_of_mem_bag hD huVG hut)
        -- `S` separates `openNeigh G VG C₀` from `D.bags Tpref`!
        have hS_sep : ∀ a ∈ openNeigh G VG C₀, ∀ b ∈ D.bags Tpref, ∀ p : G.Walk a b,
            (∀ z ∈ p.support, z ∈ VG) → ∃ z ∈ p.support, z ∈ S := by
          intro a ha b hb p hpVG
          by_cases haS : a ∈ S
          · exact ⟨a, p.start_mem_support, haS⟩
          · -- Since `a ∈ openNeigh C₀ \ S`, `a ∈ P ⊆ D.component t.1`!
            have haP : a ∈ P := by
              by_contra ha_nP
              exact haS (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ha_nP⟩))
            have ha_cmp : a ∈ D.component t.1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp haP).2).1
            have hb_ncmp : b ∉ D.component t.1 := fun hbc => by
              obtain ⟨s, hsP, hbs⟩ := (D.mem_bags_iff).mp hb
              exact htNotPref (D.tree.ancestor_mem_of_isPrefix hpref hsP (D.ancestor_of_mem_component hD hbc hbs))
            have hlast : ∀ n : ℕ, ∀ {s : ℕ} (r : G.Walk s b), r.length ≤ n →
                s ∈ closedNeigh G VG C → (∀ z ∈ r.support, z ∈ VG) → ∃ z ∈ r.support, z ∈ S := by
              intro n
              induction n with
              | zero =>
                intro s r hlen hsN _
                cases r with
                | nil =>
                  have hb_nC : b ∉ C := fun hbC => (Finset.mem_sdiff.mp (hC_sdiff hbC)).2 (hmin.1.1 hb)
                  have hb_NC : b ∈ openNeigh G VG C := (Finset.mem_union.mp hsN).resolve_left hb_nC
                  have hb_nP : b ∉ P := fun h => hb_ncmp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
                  exact ⟨b, List.mem_cons_self, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hNeq ▸ hb_NC, hb_nP⟩)⟩
                | cons _ _ => simp at hlen
              | succ n ih =>
                intro s r hlen hsN hrVG
                cases r with
                | nil =>
                  have hb_nC : b ∉ C := fun hbC => (Finset.mem_sdiff.mp (hC_sdiff hbC)).2 (hmin.1.1 hb)
                  have hb_NC : b ∈ openNeigh G VG C := (Finset.mem_union.mp hsN).resolve_left hb_nC
                  have hb_nP : b ∉ P := fun h => hb_ncmp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
                  exact ⟨b, List.mem_cons_self, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hNeq ▸ hb_NC, hb_nP⟩)⟩
                | @cons _ s₁ _ h01 rest =>
                  simp only [SimpleGraph.Walk.length_cons] at hlen
                  by_cases hhit_rest : ∃ z ∈ rest.support, z ∈ closedNeigh G VG C
                  · obtain ⟨z, hz_rest, hzN⟩ := hhit_rest
                    let r' := rest.dropUntil z hz_rest
                    have hr'_len : r'.length ≤ n := le_trans (SimpleGraph.Walk.length_dropUntil_le_length rest hz_rest) (by omega)
                    obtain ⟨w, hw, hwS⟩ := ih r' hr'_len hzN
                      (fun y hy => hrVG y (List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support rest hz_rest hy)))
                    exact ⟨w, List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support rest hz_rest hw), hwS⟩
                  · push Not at hhit_rest
                    have hs₁_notN : s₁ ∉ closedNeigh G VG C := hhit_rest s₁ rest.start_mem_support
                    have hs_notC : s ∉ C := fun hsC => by
                      have hs₁VG : s₁ ∈ VG := hrVG s₁ (List.mem_cons_of_mem _ rest.start_mem_support)
                      by_cases hs₁C : s₁ ∈ C
                      · exact hs₁_notN (Finset.mem_union_left _ hs₁C)
                      · exact hs₁_notN (Finset.mem_union_right _ (mem_openNeigh_iff.mpr ⟨hs₁VG, hs₁C, s, hsC, h01⟩))
                    have hs_NC : s ∈ openNeigh G VG C := (Finset.mem_union.mp hsN).resolve_left hs_notC
                    by_cases hsP : s ∈ P
                    · have hs_cmp : s ∈ D.component t.1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsP).2).1
                      have hs_nbag : s ∉ D.bag t.1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsP).2).2
                      obtain ⟨y, hy_supp, hy_adh⟩ := walk_meets_adhesion_of_mem_component_and_out hD t.1
                        (SimpleGraph.Walk.cons h01 rest) hrVG hs_cmp hb_ncmp
                      have hy_bag : y ∈ D.bag t.1 := D.adhesion_subset_bag t.1 hy_adh
                      have hy_rest : y ∈ rest.support := by
                        rcases List.mem_cons.mp hy_supp with rfl | h'
                        · exact absurd hy_bag hs_nbag
                        · exact h'
                      exact ⟨y, hy_supp, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy_bag, hhit_rest y hy_rest⟩)⟩
                    · exact ⟨s, List.mem_cons_self, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hNeq ▸ hs_NC, hsP⟩)⟩
            exact hlast p.length p le_rfl (Finset.mem_union_right _ (hNeq.symm ▸ ha)) hpVG
        have hlinked := lemma_4_7 hD hpref hmin hC₀ S hS_VG hS_sep
        -- Now show `∑ v ∈ S, depthFun v < ∑ v ∈ openNeigh C₀, depthFun v`!
        have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpull_emp
        have hwt_lt : (∑ u ∈ S, (D.depthFun hD u : ℤ)) < ∑ v ∈ openNeigh G VG C₀, (D.depthFun hD v : ℤ) := by
          have hdisj_SQ : Disjoint (openNeigh G VG C₀ \ P) Q := by
            rw [Finset.disjoint_left]; intro u hu1 hu2
            exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_union_right _ (hNeq.symm ▸ (Finset.mem_sdiff.mp hu1).1))
          rw [Finset.sum_union hdisj_SQ]
          have hsplit_N : ∑ v ∈ openNeigh G VG C₀, (D.depthFun hD v : ℤ) =
              ∑ v ∈ openNeigh G VG C₀ \ P, (D.depthFun hD v : ℤ) + ∑ v ∈ P, (D.depthFun hD v : ℤ) := by
            rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hP_sub_NC0]
          rw [hsplit_N]
          have hQ_sum : ∑ u ∈ Q, (D.depthFun hD u : ℤ) ≤ (Q.card : ℤ) * (D.tree.depth t.1 : ℤ) := by
            calc ∑ u ∈ Q, (D.depthFun hD u : ℤ) ≤ ∑ _u ∈ Q, (D.tree.depth t.1 : ℤ) :=
                  Finset.sum_le_sum fun u hu => Int.ofNat_le.mpr (hQ_shallow u hu)
              _ = (Q.card : ℤ) * (D.tree.depth t.1 : ℤ) := by simp
          have hP_sum : (P.card : ℤ) * (D.tree.depth t.1 + 1 : ℤ) ≤ ∑ v ∈ P, (D.depthFun hD v : ℤ) := by
            calc (P.card : ℤ) * (D.tree.depth t.1 + 1 : ℤ) = ∑ _v ∈ P, ((D.tree.depth t.1 : ℤ) + 1) := by simp
              _ ≤ ∑ v ∈ P, (D.depthFun hD v : ℤ) :=
                  Finset.sum_le_sum fun v hv => by have := hP_deep v hv; omega
          have hPpos : (1 : ℤ) ≤ (P.card : ℤ) := Int.ofNat_le.mpr hP_ne.card_pos
          have hQP : (Q.card : ℤ) ≤ (P.card : ℤ) := Int.ofNat_le.mpr hge
          have hdt : (0 : ℤ) ≤ (D.tree.depth t.1 : ℤ) := Int.natCast_nonneg _
          have hmul : (Q.card : ℤ) * (D.tree.depth t.1 : ℤ) ≤ (P.card : ℤ) * (D.tree.depth t.1 : ℤ) :=
            mul_le_mul_of_nonneg_right hQP hdt
          have hexp : (P.card : ℤ) * (D.tree.depth t.1 + 1 : ℤ) = (P.card : ℤ) * (D.tree.depth t.1 : ℤ) + (P.card : ℤ) := by
            rw [mul_add, mul_one]
          omega
        dsimp only at hlinked
        rcases hlinked with hlt | ⟨_, hge_wt⟩ <;> omega
    · -- Unexplored node `t.1 ∉ F`: `compBag t = D.bag t.1`!
      intro htF; dsimp only [DC, compTD, compBag]; simp [htF]
  · -- **Multiplicity on `t ∈ F`:** each `C` with `t ∈ compNodes C` intersects `D.bag t`, and collected components are pairwise disjoint!
    intro t htF
    let 𝒞_t := (collectedComps G VG D Tpref X).filter fun C => t ∈ compNodes G VG D Tpref X C
    have hmeets : ∀ C ∈ 𝒞_t, (C ∩ D.bag t).Nonempty := by
      intro C hC
      obtain ⟨hC_col, htC⟩ := Finset.mem_filter.mp hC
      have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC_col
      by_cases hunb : IsUnblocked G VG D Tpref X C
      · dsimp only [compNodes] at htC; simp only [hunb, ↓reduceIte, Finset.mem_union] at htC
        rcases htC with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exfalso
          obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
          have hbB := (assocBlockages_spec hD hpref hne hmin hcol hunb hb).1
          exact (mem_exploration_iff.mp htF) b ((D.tree.mem_subtree_iff).mp htb) (mem_blockages_iff.mp hbB)
      · exfalso
        have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
        obtain ⟨r, ⟨hrB, hall_ξ, _, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
        have hr_eq := homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hrB, hall_ξ⟩)
        dsimp only [compNodes] at htC; simp only [hunb, ↓reduceIte, hr_eq] at htC
        exact (mem_exploration_iff.mp htF) r ((D.tree.mem_subtree_iff).mp htC) (mem_blockages_iff.mp hrB)
    let pick : Finset ℕ → ℕ := fun C => if h : (C ∩ D.bag t).Nonempty then h.choose else 0
    have hpick_mem : ∀ C ∈ 𝒞_t, pick C ∈ D.bag t := fun C hC => by
      have hne' := hmeets C hC
      simp only [pick, hne', ↓reduceDIte]
      exact (Finset.mem_inter.mp hne'.choose_spec).2
    have hpick_inj : Set.InjOn pick (𝒞_t : Set (Finset ℕ)) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hneC
      have h1 := hmeets C₁ hC₁
      have h2 := hmeets C₂ hC₂
      have hv1 : pick C₁ ∈ C₁ := by simp only [pick, h1, ↓reduceDIte]; exact (Finset.mem_inter.mp h1.choose_spec).1
      have hv2 : pick C₂ ∈ C₂ := by simp only [pick, h2, ↓reduceDIte]; exact (Finset.mem_inter.mp h2.choose_spec).1
      have hdisj := collectedComps_disjoint hD hpref hne hmin
        ((mem_collectedComps_iff hD hpref hne hmin).mp (Finset.mem_filter.mp hC₁).1)
        ((mem_collectedComps_iff hD hpref hne hmin).mp (Finset.mem_filter.mp hC₂).1) hneC
      exact Finset.disjoint_left.mp hdisj hv1 (heq ▸ hv2)
    exact Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
  · -- **Multiplicity on `t ∉ F`:** `t` lies in `D.tree.subtree b` for a UNIQUE blockage `b`, which is associated with at most one `C`!
    intro t htF C₁ hC₁ C₂ hC₂ ht₁ ht₂
    have hcol1 := (mem_collectedComps_iff hD hpref hne hmin).mp hC₁
    have hcol2 := (mem_collectedComps_iff hD hpref hne hmin).mp hC₂
    -- Find the blockage `bᵢ` above `t` in `Cᵢ`: both `b₁` and `b₂` are blockage ancestors of `t`, so `b₁ = b₂`!
    have hex_blk : ∀ (C : Finset ℕ) (hcol : IsCollectedComp G VG D Tpref X C),
        t ∈ compNodes G VG D Tpref X C →
        ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b t ∧
          (IsUnblocked G VG D Tpref X C → (C ∩ D.bag b).Nonempty) ∧
          (¬ IsUnblocked G VG D Tpref X C → D.component b = C) := by
      intro C hcol htC
      by_cases hunb : IsUnblocked G VG D Tpref X C
      · dsimp only [compNodes] at htC; simp only [hunb, ↓reduceIte, Finset.mem_union] at htC
        rcases htC with h1 | h2
        · exact absurd (Finset.mem_filter.mp h1).1 htF
        · obtain ⟨b, hb, htb⟩ := Finset.mem_biUnion.mp h2
          simp only [assocBlockages, hunb, ↓reduceIte, Finset.mem_filter] at hb
          exact ⟨b, hb.1, (D.tree.mem_subtree_iff).mp htb, fun _ => hb.2, fun h => absurd hunb h⟩
      · have hblk_col : IsBlocked G VG D Tpref X C := fun w hw hwE => hunb ⟨w, hw, hwE⟩
        obtain ⟨b, ⟨hbB, hall_ξ, hsub_cmp, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
        have hb_eq := homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hbB, hall_ξ⟩)
        dsimp only [compNodes] at htC; simp only [hunb, ↓reduceIte, hb_eq] at htC
        have hcmp_eq : D.component b = C := by
          apply Finset.Subset.antisymm _ hsub_cmp
          intro v hv_cmp
          obtain ⟨u₀, hu₀C⟩ := hcol.1
          rcases hcol with ⟨_, K, _, _, _, _, hKpre⟩
          have hbK : Sum.inr b ∈ K := by have := ((hKpre u₀).mp hu₀C).2; rwa [hall_ξ u₀ hu₀C] at this
          exact (hKpre v).mpr ⟨(D.component_subset_of_isRootedTD hD b) hv_cmp,
            (compression_of_mem_component hD hpref hne hbB hv_cmp).symm ▸ hbK⟩
        exact ⟨b, hbB, (D.tree.mem_subtree_iff).mp htC, fun h => absurd h hunb, fun _ => hcmp_eq⟩
    obtain ⟨b₁, hb₁B, hb₁t, hb₁u, hb₁b⟩ := hex_blk C₁ hcol1 ht₁
    obtain ⟨b₂, hb₂B, hb₂t, hb₂u, hb₂b⟩ := hex_blk C₂ hcol2 ht₂
    have hb_eq : b₁ = b₂ := by
      rcases D.tree.ancestor_total hb₁t hb₂t with h | h
      · by_contra hne'
        exact (mem_blockages_iff.mp hb₂B).2 b₁ hne' h (mem_blockages_iff.mp hb₁B).1
      · by_contra hne'
        exact (mem_blockages_iff.mp hb₁B).2 b₂ (Ne.symm hne') h (mem_blockages_iff.mp hb₂B).1
    subst hb_eq
    -- Now `b₁` is associated with both `C₁` and `C₂`; show `C₁ = C₂`!
    by_contra hneC
    have hdisj := collectedComps_disjoint hD hpref hne hmin hcol1 hcol2 hneC
    by_cases hu1 : IsUnblocked G VG D Tpref X C₁
    · have hspec1 := assocBlockages_spec hD hpref hne hmin hcol1 hu1
        (by dsimp only [assocBlockages]; simp only [hu1, ↓reduceIte, Finset.mem_filter]; exact ⟨hb₁B, hb₁u hu1⟩)
      by_cases hu2 : IsUnblocked G VG D Tpref X C₂
      · -- Both unblocked: `D.bag b₁` meets `C₁` and `C₂`, contradicting that `b₁` is a component blockage
        -- (all of `D.bag b₁ \ X` lies in ONE connected component `C_big` of `G - X`, which lies in one `Cᵢ`)!
        obtain ⟨v₁, hv₁⟩ := hb₁u hu1; obtain ⟨hv₁C1, hv₁b⟩ := Finset.mem_inter.mp hv₁
        obtain ⟨v₂, hv₂⟩ := hb₂u hu2; obtain ⟨hv₂C2, hv₂b⟩ := Finset.mem_inter.mp hv₂
        have hv₁_nX := (Finset.mem_sdiff.mp (hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1)).2
        have hv₂_nX := (Finset.mem_sdiff.mp (hcol2.subset_vg_sdiff_X hD hpref hne hmin hv₂C2)).2
        obtain ⟨p, hpVG, hpX⟩ := lemma_4_12 hD (mem_blockages_iff.mp hb₁B) hv₁b hv₂b
        have hconn : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable
            ⟨v₁, hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1⟩
            ⟨v₂, hcol2.subset_vg_sdiff_X hD hpref hne hmin hv₂C2⟩ :=
          ⟨p.induce ((VG \ X : Finset ℕ) : Set ℕ) fun z hz => Finset.mem_sdiff.mpr ⟨hpVG z hz, fun hzX => by
            rcases hpX z hz hzX with rfl | rfl; exact hv₁_nX hzX; exact hv₂_nX hzX⟩⟩
        have hv₂_in_cc : v₂ ∈ connCompOf G VG X v₁ :=
          mem_connCompOf_iff.mpr ⟨hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1,
            hcol2.subset_vg_sdiff_X hD hpref hne hmin hv₂C2, hconn⟩
        have hcc_sub := (lemma_4_15 hD hpref hne hmin hcol1).2 (connCompOf G VG X v₁)
          (connCompOf_isConnComp (hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1))
          ⟨v₁, Finset.mem_inter.mpr ⟨mem_connCompOf_iff.mpr
            ⟨hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1,
             hcol1.subset_vg_sdiff_X hD hpref hne hmin hv₁C1, SimpleGraph.Reachable.refl _⟩, hv₁C1⟩⟩
        exact Finset.disjoint_left.mp hdisj (hcc_sub hv₂_in_cc) hv₂C2
      · -- `C₁` unblocked (`D.component b₁ ⊆ C₁`), `C₂` blocked (`D.component b₁ = C₂` nonempty)!
        obtain ⟨u, hu⟩ := hcol2.1
        exact Finset.disjoint_left.mp hdisj (hspec1.2.1 (hb₂b hu2 ▸ hu)) hu
    · by_cases hu2 : IsUnblocked G VG D Tpref X C₂
      · have hspec2 := assocBlockages_spec hD hpref hne hmin hcol2 hu2
          (by dsimp only [assocBlockages]; simp only [hu2, ↓reduceIte, Finset.mem_filter]; exact ⟨hb₁B, hb₂u hu2⟩)
        obtain ⟨u, hu⟩ := hcol1.1
        exact Finset.disjoint_left.mp hdisj hu (hspec2.2.1 (hb₁b hu1 ▸ hu))
      · obtain ⟨u, hu⟩ := hcol1.1
        exact Finset.disjoint_left.mp hdisj hu (hb₂b hu2 ▸ hb₁b hu1 ▸ hu)

end Step3AndLemmas5_10_5_11

end MinorDecomp.Dyn
