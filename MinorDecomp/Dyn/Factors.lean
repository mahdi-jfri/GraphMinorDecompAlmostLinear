module

public import MinorDecomp.Dyn.Dealternation
import MinorDecomp.Wram.FastArithHook

/-!
# Forest factors, context factors, and maximal factorizations (`[BP22, §3 & §7.2]`)

This file formalizes the factor combinatorics of Bojańczyk and Pilipczuk, *Optimizing tree
decompositions in MSO* (LMCS 18(1:26), 2022, Section 3 and Section 7.2):

* Basic `RootedForest` helpers: `children`, `subtree_eq_insert_biUnion_children`,
  `disjoint_subtree_of_parent_eq_ne`, `isFactor_singleton`, `isFactor_nonempty`.
* **Lemma 3.1** (`lemma_3_1`, `lem:union-factor`): the union of two intersecting factors in a
  rooted forest is a factor.
* **Lemma 3.2** (`lemma_3_2`, `lem:coarsest`): `maxFactorization F U` (all maximal `U`-factors)
  partitions `U`, every `U`-factor is contained in a unique maximal `U`-factor, and
  `(maxFactorization F U).card ≤ r` for any cover of `U` by `r` `U`-factors.
* **Lemma 7.3** (`lemma_7_3`, `lem:complement-bound`): for a partition `(X, U)` of `V(F)`,
  `maxFactorization F U` has at most `|X| + 1` forest factors and at most `2 * |X| - 1` context
  factors.
-/

@[expose] public section

namespace MinorDecomp.Dyn

namespace RootedForest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Basic children and subtree helpers -/

/-- The set of children of `u` in `F`. -/
def children (F : RootedForest V) (u : V) : Finset V :=
  Finset.univ.filter fun v => F.parent v = some u

lemma mem_children_iff (F : RootedForest V) {u v : V} :
    v ∈ F.children u ↔ F.parent v = some u := by
  simp [children]

lemma ancestor_of_mem_children (F : RootedForest V) {u v : V} (hv : v ∈ F.children u) :
    F.Ancestor u v :=
  F.ancestor_of_parent ((F.mem_children_iff).mp hv)

lemma strictAncestor_iff_exists_child (F : RootedForest V) {u v : V} :
    (F.Ancestor u v ∧ u ≠ v) ↔ ∃ c ∈ F.children u, F.Ancestor c v := by
  constructor
  · rintro ⟨⟨k, hk⟩, hne⟩
    induction k generalizing v with
    | zero => exact absurd (Option.some.inj hk).symm hne
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hk
      change F.step^[m] (F.parent v) = some u at hk
      cases hp : F.parent v with
      | none => rw [hp, F.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hp] at hk
        by_cases hup : u = p
        · subst hup
          exact ⟨v, (F.mem_children_iff).mpr hp, F.ancestor_refl v⟩
        · obtain ⟨c, hc, hcp⟩ := ih hup hk
          exact ⟨c, hc, F.ancestor_trans hcp (F.ancestor_of_parent hp)⟩
  · rintro ⟨c, hc, hcv⟩
    have hpc : F.parent c = some u := (F.mem_children_iff).mp hc
    have huv : F.Ancestor u v := F.ancestor_trans (F.ancestor_of_parent hpc) hcv
    refine ⟨huv, fun hEq => ?_⟩
    subst hEq
    have h1 := F.depth_eq_succ_of_parent hpc
    have h2 := F.depth_le_of_ancestor hcv
    omega

lemma subtree_eq_insert_biUnion_children (F : RootedForest V) (u : V) :
    F.subtree u = insert u ((F.children u).biUnion F.subtree) := by
  ext v
  simp only [mem_subtree_iff, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro huv
    by_cases h : v = u
    · exact Or.inl h
    · right
      exact (F.strictAncestor_iff_exists_child).mp ⟨huv, Ne.symm h⟩
  · rintro (h | ⟨c, hc, hcv⟩)
    · rw [h]; exact F.ancestor_refl u
    · exact F.ancestor_trans (F.ancestor_of_mem_children hc) hcv

omit [DecidableEq V] in
lemma disjoint_subtree_of_parent_eq_ne (F : RootedForest V) {a b : V}
    (hp : F.parent a = F.parent b) (hne : a ≠ b) :
    Disjoint (F.subtree a) (F.subtree b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hax : F.Ancestor a x := (F.mem_subtree_iff).mp hxa
  have hbx : F.Ancestor b x := (F.mem_subtree_iff).mp hxb
  have hd : F.depth a = F.depth b := by
    cases hpa : F.parent a with
    | none =>
      rw [hpa] at hp
      rw [(F.depth_eq_zero_iff).mpr hpa, (F.depth_eq_zero_iff).mpr hp.symm]
    | some p =>
      rw [hpa] at hp
      rw [F.depth_eq_succ_of_parent hpa, F.depth_eq_succ_of_parent hp.symm]
  rcases F.ancestor_total hax hbx with hab | hba
  · exact hne (F.eq_of_ancestor_of_depth_eq hab hd)
  · exact hne (F.eq_of_ancestor_of_depth_eq hba hd.symm).symm

/-- Every tree factor `F.subtree r` is a forest factor. -/
lemma isForestFactor_subtree (F : RootedForest V) (r : V) :
    F.IsForestFactor (F.subtree r) :=
  ⟨{r}, Finset.singleton_nonempty r,
    fun r₁ h₁ r₂ h₂ => by rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂],
    by simp⟩

/-- Every singleton `{v}` is a factor (forest if `v` is a leaf, context otherwise). -/
lemma isFactor_singleton (F : RootedForest V) (v : V) : F.IsFactor {v} := by
  by_cases hch : (F.children v).Nonempty
  · right
    refine ⟨v, F.children v, hch, ?_, ?_, ?_⟩
    · intro a ha b hb
      rw [(F.mem_children_iff).mp ha, (F.mem_children_iff).mp hb]
    · intro a ha
      exact (F.strictAncestor_iff_exists_child).mpr ⟨a, ha, F.ancestor_refl a⟩
    · ext x
      simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_biUnion, mem_subtree_iff]
      constructor
      · rintro h
        rw [h]
        refine ⟨F.ancestor_refl v, ?_⟩
        rintro ⟨c, hc, hcv⟩
        have h1 := F.depth_eq_succ_of_parent ((F.mem_children_iff).mp hc)
        have h2 := F.depth_le_of_ancestor hcv
        omega
      · rintro ⟨hvx, hnot⟩
        by_contra hne
        exact hnot ((F.strictAncestor_iff_exists_child).mp ⟨hvx, Ne.symm hne⟩)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hch
    have hsub : F.subtree v = {v} := by
      rw [F.subtree_eq_insert_biUnion_children, hch, Finset.biUnion_empty]
      simp
    rw [← hsub]
    exact F.isForestFactor_subtree v

/-- Every factor is nonempty. -/
lemma isFactor_nonempty (F : RootedForest V) {Φ : Finset V} (hΦ : F.IsFactor Φ) :
    Φ.Nonempty := by
  rcases hΦ with ⟨R, ⟨r, hrR⟩, _, rfl⟩ | ⟨r, R, _, _, hanc, rfl⟩
  · exact ⟨r, Finset.mem_biUnion.mpr ⟨r, hrR, F.self_mem_subtree r⟩⟩
  · refine ⟨r, Finset.mem_sdiff.mpr ⟨F.self_mem_subtree r, ?_⟩⟩
    intro hr
    obtain ⟨a, haR, har⟩ := Finset.mem_biUnion.mp hr
    exact (hanc a haR).2 (F.ancestor_antisymm (hanc a haR).1 ((F.mem_subtree_iff).mp har))

/-! ## Lemma 3.1: Union of two intersecting factors (`[BP22, §3]`) -/

/-- The nonempty intersection of two forest factors is a forest factor. -/
private lemma isForestFactor_inter (F : RootedForest V) {A B : Finset V}
    (hA : F.IsForestFactor A) (hB : F.IsForestFactor B) (hne : (A ∩ B).Nonempty) :
    F.IsForestFactor (A ∩ B) := by
  rcases hA with ⟨RA, hRAne, hsibA, rfl⟩
  rcases hB with ⟨RB, hRBne, hsibB, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨a₀, ha₀, ha₀x⟩ := Finset.mem_biUnion.mp hxA
  obtain ⟨b₀, hb₀, hb₀x⟩ := Finset.mem_biUnion.mp hxB
  have ha₀x' : F.Ancestor a₀ x := (F.mem_subtree_iff).mp ha₀x
  have hb₀x' : F.Ancestor b₀ x := (F.mem_subtree_iff).mp hb₀x
  rcases F.ancestor_total ha₀x' hb₀x' with hab | hba
  · by_cases heq : a₀ = b₀
    · -- `RA` and `RB` are all siblings (`parent a = parent b`).
      have hpar : ∀ a ∈ RA, ∀ b ∈ RB, F.parent a = F.parent b := fun a ha b hb =>
        (hsibA a ha a₀ ha₀).trans (heq ▸ (hsibB b₀ hb₀ b hb))
      refine ⟨RA ∩ RB, ⟨a₀, Finset.mem_inter.mpr ⟨ha₀, heq ▸ hb₀⟩⟩,
        fun u hu v hv => hsibA u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_biUnion, mem_subtree_iff]
      constructor
      · rintro ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩
        have hab_eq : a = b := by
          by_contra hne'
          exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne (hpar a ha b hb) hne')
            ((F.mem_subtree_iff).mpr haz) ((F.mem_subtree_iff).mpr hbz)
        exact ⟨a, ⟨ha, hab_eq ▸ hb⟩, haz⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, haz⟩
        exact ⟨⟨a, ha1, haz⟩, ⟨a, ha2, haz⟩⟩
    · -- `a₀` is a strict ancestor of `b₀`, so `parent b₀ = some p` with `Anc a₀ p`, hence `B ⊆ A`.
      cases hp : F.parent b₀ with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hab
        exact heq (F.eq_of_ancestor_of_depth_eq hab (by omega))
      | some p =>
        have ha₀p : F.Ancestor a₀ p := F.ancestor_parent_of_ne hab heq hp
        have hBsubA : RB.biUnion F.subtree ⊆ RA.biUnion F.subtree := by
          intro z hz
          obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hz
          have hpb : F.parent b = some p := (hsibB b hb b₀ hb₀).trans hp
          exact Finset.mem_biUnion.mpr ⟨a₀, ha₀, (F.mem_subtree_iff).mpr
            (F.ancestor_trans ha₀p (F.ancestor_trans (F.ancestor_of_parent hpb)
              ((F.mem_subtree_iff).mp hbz)))⟩
        rw [Finset.inter_eq_right.mpr hBsubA]
        exact ⟨RB, hRBne, hsibB, rfl⟩
  · by_cases heq : b₀ = a₀
    · have hpar : ∀ a ∈ RA, ∀ b ∈ RB, F.parent a = F.parent b := fun a ha b hb =>
        (hsibA a ha a₀ ha₀).trans (heq ▸ (hsibB b₀ hb₀ b hb))
      refine ⟨RA ∩ RB, ⟨a₀, Finset.mem_inter.mpr ⟨ha₀, heq ▸ hb₀⟩⟩,
        fun u hu v hv => hsibA u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1, ?_⟩
      ext z
      simp only [Finset.mem_inter, Finset.mem_biUnion, mem_subtree_iff]
      constructor
      · rintro ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩
        have hab_eq : a = b := by
          by_contra hne'
          exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne (hpar a ha b hb) hne')
            ((F.mem_subtree_iff).mpr haz) ((F.mem_subtree_iff).mpr hbz)
        exact ⟨a, ⟨ha, hab_eq ▸ hb⟩, haz⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, haz⟩
        exact ⟨⟨a, ha1, haz⟩, ⟨a, ha2, haz⟩⟩
    · cases hp : F.parent a₀ with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hba
        exact heq (F.eq_of_ancestor_of_depth_eq hba (by omega))
      | some p =>
        have hb₀p : F.Ancestor b₀ p := F.ancestor_parent_of_ne hba heq hp
        have hAsubB : RA.biUnion F.subtree ⊆ RB.biUnion F.subtree := by
          intro z hz
          obtain ⟨a, ha, haz⟩ := Finset.mem_biUnion.mp hz
          have hpa : F.parent a = some p := (hsibA a ha a₀ ha₀).trans hp
          exact Finset.mem_biUnion.mpr ⟨b₀, hb₀, (F.mem_subtree_iff).mpr
            (F.ancestor_trans hb₀p (F.ancestor_trans (F.ancestor_of_parent hpa)
              ((F.mem_subtree_iff).mp haz)))⟩
        rw [Finset.inter_eq_left.mpr hAsubB]
        exact ⟨RA, hRAne, hsibA, rfl⟩

/-- Union of two intersecting forest factors is a forest factor. -/
private lemma isForestFactor_union_forest (F : RootedForest V) {A B : Finset V}
    (hA : F.IsForestFactor A) (hB : F.IsForestFactor B) (hne : (A ∩ B).Nonempty) :
    F.IsForestFactor (A ∪ B) := by
  rcases hA with ⟨RA, hRAne, hsibA, rfl⟩
  rcases hB with ⟨RB, hRBne, hsibB, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨a₀, ha₀, ha₀x⟩ := Finset.mem_biUnion.mp hxA
  obtain ⟨b₀, hb₀, hb₀x⟩ := Finset.mem_biUnion.mp hxB
  have ha₀x' : F.Ancestor a₀ x := (F.mem_subtree_iff).mp ha₀x
  have hb₀x' : F.Ancestor b₀ x := (F.mem_subtree_iff).mp hb₀x
  rcases F.ancestor_total ha₀x' hb₀x' with hab | hba
  · by_cases heq : a₀ = b₀
    · refine ⟨RA ∪ RB, hRAne.mono Finset.subset_union_left, ?_, Finset.union_biUnion.symm⟩
      intro u hu v hv
      rcases Finset.mem_union.mp hu with huA | huB <;> rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hsibA u huA v hvA
      · exact (hsibA u huA a₀ ha₀).trans (heq ▸ hsibB b₀ hb₀ v hvB)
      · exact (hsibB u huB b₀ hb₀).trans (heq.symm ▸ hsibA a₀ ha₀ v hvA)
      · exact hsibB u huB v hvB
    · cases hp : F.parent b₀ with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hab
        exact heq (F.eq_of_ancestor_of_depth_eq hab (by omega))
      | some p =>
        have ha₀p : F.Ancestor a₀ p := F.ancestor_parent_of_ne hab heq hp
        have hBsubA : RB.biUnion F.subtree ⊆ RA.biUnion F.subtree := by
          intro z hz
          obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hz
          have hpb : F.parent b = some p := (hsibB b hb b₀ hb₀).trans hp
          exact Finset.mem_biUnion.mpr ⟨a₀, ha₀, (F.mem_subtree_iff).mpr
            (F.ancestor_trans ha₀p (F.ancestor_trans (F.ancestor_of_parent hpb)
              ((F.mem_subtree_iff).mp hbz)))⟩
        rw [Finset.union_eq_left.mpr hBsubA]
        exact ⟨RA, hRAne, hsibA, rfl⟩
  · by_cases heq : b₀ = a₀
    · refine ⟨RA ∪ RB, hRAne.mono Finset.subset_union_left, ?_, Finset.union_biUnion.symm⟩
      intro u hu v hv
      rcases Finset.mem_union.mp hu with huA | huB <;> rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hsibA u huA v hvA
      · exact (hsibA u huA a₀ ha₀).trans (heq ▸ hsibB b₀ hb₀ v hvB)
      · exact (hsibB u huB b₀ hb₀).trans (heq.symm ▸ hsibA a₀ ha₀ v hvA)
      · exact hsibB u huB v hvB
    · cases hp : F.parent a₀ with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hba
        exact heq (F.eq_of_ancestor_of_depth_eq hba (by omega))
      | some p =>
        have hb₀p : F.Ancestor b₀ p := F.ancestor_parent_of_ne hba heq hp
        have hAsubB : RA.biUnion F.subtree ⊆ RB.biUnion F.subtree := by
          intro z hz
          obtain ⟨a, ha, haz⟩ := Finset.mem_biUnion.mp hz
          have hpa : F.parent a = some p := (hsibA a ha a₀ ha₀).trans hp
          exact Finset.mem_biUnion.mpr ⟨b₀, hb₀, (F.mem_subtree_iff).mpr
            (F.ancestor_trans hb₀p (F.ancestor_trans (F.ancestor_of_parent hpa)
              ((F.mem_subtree_iff).mp haz)))⟩
        rw [Finset.union_eq_right.mpr hAsubB]
        exact ⟨RB, hRBne, hsibB, rfl⟩

/-- Union of a context factor and an intersecting forest factor is a factor. -/
private lemma isFactor_union_context_forest (F : RootedForest V) {A B : Finset V}
    (hA : F.IsContextFactor A) (hB : F.IsForestFactor B) (hne : (A ∩ B).Nonempty) :
    F.IsFactor (A ∪ B) := by
  rcases hA with ⟨rA, RA, hRAne, hsibA, hancA, rfl⟩
  rcases hB with ⟨RB, hRBne, hsibB, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨hxrA, hxnotYA⟩ := Finset.mem_sdiff.mp hxA
  obtain ⟨b₀, hb₀, hb₀x⟩ := Finset.mem_biUnion.mp hxB
  have hrAx : F.Ancestor rA x := (F.mem_subtree_iff).mp hxrA
  have hb₀x' : F.Ancestor b₀ x := (F.mem_subtree_iff).mp hb₀x
  rcases F.ancestor_total hb₀x' hrAx with hbr | hrb
  · -- `b₀` is an ancestor of `rA`, so `A ⊆ subtree rA ⊆ subtree b₀ ⊆ B`.
    have hAsubB : F.subtree rA \ RA.biUnion F.subtree ⊆ RB.biUnion F.subtree := fun z hz =>
      Finset.mem_biUnion.mpr ⟨b₀, hb₀,
        F.subtree_subset_of_ancestor hbr (Finset.mem_sdiff.mp hz).1⟩
    rw [Finset.union_eq_right.mpr hAsubB]
    exact Or.inl ⟨RB, hRBne, hsibB, rfl⟩
  · by_cases heq : rA = b₀
    · have hAsubB : F.subtree rA \ RA.biUnion F.subtree ⊆ RB.biUnion F.subtree := fun z hz =>
        Finset.mem_biUnion.mpr ⟨b₀, hb₀, heq ▸ (Finset.mem_sdiff.mp hz).1⟩
      rw [Finset.union_eq_right.mpr hAsubB]
      exact Or.inl ⟨RB, hRBne, hsibB, rfl⟩
    · -- `rA` is a strict ancestor of `b₀`, so `B ⊆ F.subtree rA`.
      cases hp : F.parent b₀ with
      | none =>
        exfalso
        have h1 := (F.depth_eq_zero_iff).mpr hp
        have h2 := F.depth_le_of_ancestor hrb
        exact heq (F.eq_of_ancestor_of_depth_eq hrb (by omega))
      | some q =>
        have hrAq : F.Ancestor rA q := F.ancestor_parent_of_ne hrb heq hp
        have hBsub : RB.biUnion F.subtree ⊆ F.subtree rA := by
          intro z hz
          obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hz
          have hqb : F.parent b = some q := (hsibB b hb b₀ hb₀).trans hp
          exact (F.mem_subtree_iff).mpr
            (F.ancestor_trans hrAq (F.ancestor_trans (F.ancestor_of_parent hqb)
              ((F.mem_subtree_iff).mp hbz)))
        let RA' := RA.filter fun a => a ∉ RB.biUnion F.subtree
        -- For every `a ∈ RA'`, `F.subtree a` is disjoint from `RB.biUnion F.subtree`.
        have hdisj_RA' : ∀ a ∈ RA', Disjoint (F.subtree a) (RB.biUnion F.subtree) := by
          intro a ha
          obtain ⟨haRA, hanotB⟩ := Finset.mem_filter.mp ha
          rw [Finset.disjoint_left]
          intro z hza hzB
          obtain ⟨b, hbRB, hbz⟩ := Finset.mem_biUnion.mp hzB
          have haz : F.Ancestor a z := (F.mem_subtree_iff).mp hza
          have hbz' : F.Ancestor b z := (F.mem_subtree_iff).mp hbz
          rcases F.ancestor_total haz hbz' with hab | hba
          · by_cases hab_eq : a = b
            · exact hanotB (Finset.mem_biUnion.mpr ⟨b, hbRB, hab_eq ▸ F.self_mem_subtree b⟩)
            · have hqb : F.parent b = some q := (hsibB b hbRB b₀ hb₀).trans hp
              have haq : F.Ancestor a q := F.ancestor_parent_of_ne hab hab_eq hqb
              have hax : F.Ancestor a x :=
                F.ancestor_trans haq (F.ancestor_trans (F.ancestor_of_parent hp) hb₀x')
              exact hxnotYA (Finset.mem_biUnion.mpr ⟨a, haRA, (F.mem_subtree_iff).mpr hax⟩)
          · exact hanotB (Finset.mem_biUnion.mpr ⟨b, hbRB, (F.mem_subtree_iff).mpr hba⟩)
        have hunion_eq : (F.subtree rA \ RA.biUnion F.subtree) ∪ RB.biUnion F.subtree =
            F.subtree rA \ RA'.biUnion F.subtree := by
          ext z
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
          constructor
          · rintro (⟨hzr, hnotYA⟩ | hzB)
            · exact ⟨hzr, fun ⟨a, ha, haz⟩ => hnotYA ⟨a, (Finset.mem_filter.mp ha).1, haz⟩⟩
            · refine ⟨hBsub (Finset.mem_biUnion.mpr hzB), ?_⟩
              rintro ⟨a, ha, haz⟩
              exact Finset.disjoint_left.mp (hdisj_RA' a ha) haz (Finset.mem_biUnion.mpr hzB)
          · rintro ⟨hzr, hnotYA'⟩
            by_cases hzB : z ∈ RB.biUnion F.subtree
            · exact Or.inr (Finset.mem_biUnion.mp hzB)
            · left
              refine ⟨hzr, ?_⟩
              rintro ⟨a, haRA, haz⟩
              by_cases haB : a ∈ RB.biUnion F.subtree
              · exact hzB (F.isForestFactor_downwards_closed ⟨RB, hRBne, hsibB, rfl⟩ haB
                  ((F.mem_subtree_iff).mp haz))
              · exact hnotYA' ⟨a, Finset.mem_filter.mpr ⟨haRA, haB⟩, haz⟩
        rw [hunion_eq]
        by_cases hRA'ne : RA'.Nonempty
        · right
          exact ⟨rA, RA', hRA'ne,
            fun u hu v hv => hsibA u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1,
            fun u hu => hancA u (Finset.mem_filter.mp hu).1, rfl⟩
        · left
          rw [Finset.not_nonempty_iff_eq_empty] at hRA'ne
          rw [hRA'ne, Finset.biUnion_empty, Finset.sdiff_empty]
          exact F.isForestFactor_subtree rA

/-- Union of two intersecting context factors is a factor. -/
private lemma isFactor_union_context_context (F : RootedForest V) {A B : Finset V}
    (hA : F.IsContextFactor A) (hB : F.IsContextFactor B) (hne : (A ∩ B).Nonempty) :
    F.IsFactor (A ∪ B) := by
  -- Helper assuming `F.Ancestor rA rB`.
  have haux : ∀ (rA : V) (RA : Finset V) (rB : V) (RB : Finset V),
      RA.Nonempty → (∀ a ∈ RA, ∀ b ∈ RA, F.parent a = F.parent b) →
      (∀ a ∈ RA, F.Ancestor rA a ∧ rA ≠ a) →
      RB.Nonempty → (∀ a ∈ RB, ∀ b ∈ RB, F.parent a = F.parent b) →
      (∀ a ∈ RB, F.Ancestor rB a ∧ rB ≠ a) →
      F.Ancestor rA rB →
      ((F.subtree rA \ RA.biUnion F.subtree) ∩ (F.subtree rB \ RB.biUnion F.subtree)).Nonempty →
      F.IsFactor ((F.subtree rA \ RA.biUnion F.subtree) ∪ (F.subtree rB \ RB.biUnion F.subtree)) := by
    intro rA RA rB RB hRAne hsibA hancA hRBne hsibB hancB hrAB ⟨x, hx⟩
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, hxnotYA⟩ := Finset.mem_sdiff.mp hxA
    obtain ⟨hxrB, _⟩ := Finset.mem_sdiff.mp hxB
    have hrB_notYA : rB ∉ RA.biUnion F.subtree := by
      intro hrB_in
      exact hxnotYA (F.isForestFactor_downwards_closed ⟨RA, hRAne, hsibA, rfl⟩ hrB_in
        ((F.mem_subtree_iff).mp hxrB))
    by_cases hdisj : Disjoint (RA.biUnion F.subtree) (F.subtree rB)
    · -- `B ⊆ F.subtree rB ⊆ F.subtree rA \ YA = A`, so `A ∪ B = A`.
      have hBsubA : F.subtree rB \ RB.biUnion F.subtree ⊆ F.subtree rA \ RA.biUnion F.subtree := by
        intro z hz
        have hzrB := (Finset.mem_sdiff.mp hz).1
        exact Finset.mem_sdiff.mpr ⟨F.subtree_subset_of_ancestor hrAB hzrB,
          fun hzYA => Finset.disjoint_left.mp hdisj hzYA hzrB⟩
      rw [Finset.union_eq_left.mpr hBsubA]
      exact Or.inr ⟨rA, RA, hRAne, hsibA, hancA, rfl⟩
    · -- `YA ∩ F.subtree rB ≠ ∅` and `rB ∉ YA`, so `YA ⊆ F.subtree rB`.
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨y, hyYA, hyrB⟩ := hdisj
      obtain ⟨a₀, ha₀, ha₀y⟩ := Finset.mem_biUnion.mp hyYA
      have ha₀y' : F.Ancestor a₀ y := (F.mem_subtree_iff).mp ha₀y
      have hrBy : F.Ancestor rB y := (F.mem_subtree_iff).mp hyrB
      have hrBa₀ : F.Ancestor rB a₀ ∧ rB ≠ a₀ := by
        rcases F.ancestor_total hrBy ha₀y' with h | h
        · refine ⟨h, fun hEq => hrB_notYA (Finset.mem_biUnion.mpr ⟨a₀, ha₀, hEq ▸ F.self_mem_subtree a₀⟩)⟩
        · exact absurd (Finset.mem_biUnion.mpr ⟨a₀, ha₀, (F.mem_subtree_iff).mpr h⟩) hrB_notYA
      obtain ⟨sA, _, _, hparA⟩ := F.isContextFactor_common_parent hRAne hsibA hancA
      have hrBsA : F.Ancestor rB sA := F.ancestor_parent_of_ne hrBa₀.1 hrBa₀.2 (hparA a₀ ha₀)
      have hYA_sub_rB : RA.biUnion F.subtree ⊆ F.subtree rB := by
        intro z hz
        obtain ⟨a, ha, haz⟩ := Finset.mem_biUnion.mp hz
        exact (F.mem_subtree_iff).mpr
          (F.ancestor_trans hrBsA (F.ancestor_trans (F.ancestor_of_parent (hparA a ha))
            ((F.mem_subtree_iff).mp haz)))
      have hunion_eq :
          (F.subtree rA \ RA.biUnion F.subtree) ∪ (F.subtree rB \ RB.biUnion F.subtree) =
            F.subtree rA \ (RA.biUnion F.subtree ∩ RB.biUnion F.subtree) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨hzrA, hznotYA⟩ | ⟨hzrB, hznotYB⟩)
          · exact ⟨hzrA, fun ⟨h1, _⟩ => hznotYA h1⟩
          · exact ⟨F.subtree_subset_of_ancestor hrAB hzrB, fun ⟨_, h2⟩ => hznotYB h2⟩
        · rintro ⟨hzrA, hnotInter⟩
          by_cases hzYA : z ∈ RA.biUnion F.subtree
          · exact Or.inr ⟨hYA_sub_rB hzYA, fun hzYB => hnotInter ⟨hzYA, hzYB⟩⟩
          · exact Or.inl ⟨hzrA, hzYA⟩
      rw [hunion_eq]
      by_cases hinter_ne : (RA.biUnion F.subtree ∩ RB.biUnion F.subtree).Nonempty
      · obtain ⟨RI, hRIne, hsibI, hIeq⟩ := F.isForestFactor_inter
          ⟨RA, hRAne, hsibA, rfl⟩ ⟨RB, hRBne, hsibB, rfl⟩ hinter_ne
        right
        refine ⟨rA, RI, hRIne, hsibI, ?_, by rw [hIeq]⟩
        intro a haRI
        have haYA : a ∈ RA.biUnion F.subtree := by
          have ha_in : a ∈ RA.biUnion F.subtree ∩ RB.biUnion F.subtree := by
            rw [hIeq]; exact Finset.mem_biUnion.mpr ⟨a, haRI, F.self_mem_subtree a⟩
          exact (Finset.mem_inter.mp ha_in).1
        obtain ⟨a', ha'RA, ha'a⟩ := Finset.mem_biUnion.mp haYA
        have hrAa : F.Ancestor rA a :=
          F.ancestor_trans (hancA a' ha'RA).1 ((F.mem_subtree_iff).mp ha'a)
        refine ⟨hrAa, fun hEq => ?_⟩
        subst hEq
        exact (hancA a' ha'RA).2 (F.ancestor_antisymm (hancA a' ha'RA).1 ((F.mem_subtree_iff).mp ha'a))
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hinter_ne
        rw [hinter_ne, Finset.sdiff_empty]
        exact F.isForestFactor_subtree rA
  rcases hA with ⟨rA, RA, hRAne, hsibA, hancA, rfl⟩
  rcases hB with ⟨rB, RB, hRBne, hsibB, hancB, rfl⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  have hrAx : F.Ancestor rA x := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxA).1
  have hrBx : F.Ancestor rB x := (F.mem_subtree_iff).mp (Finset.mem_sdiff.mp hxB).1
  rcases F.ancestor_total hrAx hrBx with hrAB | hrBA
  · exact haux rA RA rB RB hRAne hsibA hancA hRBne hsibB hancB hrAB ⟨x, hx⟩
  · rw [Finset.union_comm]
    exact haux rB RB rA RA hRBne hsibB hancB hRAne hsibA hancA hrBA
      ⟨x, Finset.mem_inter.mpr ⟨hxB, hxA⟩⟩

/-- **Lemma 3.1** (`[BP22, §3]`, `lem:union-factor`):
the union of two intersecting factors in the same rooted forest is a factor. -/
theorem lemma_3_1 (F : RootedForest V) {A B : Finset V}
    (hA : F.IsFactor A) (hB : F.IsFactor B) (hne : (A ∩ B).Nonempty) :
    F.IsFactor (A ∪ B) := by
  rcases hA with hAf | hAc <;> rcases hB with hBf | hBc
  · exact Or.inl (F.isForestFactor_union_forest hAf hBf hne)
  · rw [Finset.union_comm]
    exact F.isFactor_union_context_forest hBc hAf (by rwa [Finset.inter_comm])
  · exact F.isFactor_union_context_forest hAc hBf hne
  · exact F.isFactor_union_context_context hAc hBc hne

/-! ## Lemma 3.2: Maximal factorizations (`[BP22, §3]`, `lem:coarsest`) -/

/-- `Φ` is a maximal `U`-factor in `F` (`[BP22, §3]`). -/
def IsMaxFactor (F : RootedForest V) (U Φ : Finset V) : Prop :=
  F.IsFactor Φ ∧ Φ ⊆ U ∧ ∀ Ψ : Finset V, F.IsFactor Ψ → Ψ ⊆ U → Φ ⊆ Ψ → Ψ = Φ

/-- The maximal factorization `fact_F(U)` of `U` in `F` (`[BP22, §3]`). -/
noncomputable def maxFactorization (F : RootedForest V) (U : Finset V) : Finset (Finset V) :=
  letI := Classical.decPred (fun Φ : Finset V => F.IsMaxFactor U Φ)
  U.powerset.filter fun Φ => F.IsMaxFactor U Φ

lemma mem_maxFactorization_iff (F : RootedForest V) {U Φ : Finset V} :
    Φ ∈ F.maxFactorization U ↔ F.IsMaxFactor U Φ := by
  classical
  simp only [maxFactorization, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

/-- Every `U`-factor is contained in some maximal `U`-factor. -/
lemma exists_maxFactor_of_factor (F : RootedForest V) {U Φ : Finset V}
    (hΦ : F.IsFactor Φ) (hsub : Φ ⊆ U) :
    ∃ Ψ ∈ F.maxFactorization U, Φ ⊆ Ψ := by
  classical
  let S : Finset (Finset V) := U.powerset.filter fun Ψ => F.IsFactor Ψ ∧ Φ ⊆ Ψ
  have hSne : S.Nonempty := ⟨Φ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hΦ, Finset.Subset.refl _⟩⟩
  obtain ⟨Ψ, hΨS, hΨmax⟩ := Finset.exists_max_image S Finset.card hSne
  obtain ⟨hΨpow, hΨfac, hΦΨ⟩ := Finset.mem_filter.mp hΨS
  have hΨU : Ψ ⊆ U := Finset.mem_powerset.mp hΨpow
  refine ⟨Ψ, (F.mem_maxFactorization_iff).mpr ⟨hΨfac, hΨU, ?_⟩, hΦΨ⟩
  intro Ω hΩfac hΩU hΨΩ
  have hΩS : Ω ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hΩU, hΩfac, Finset.Subset.trans hΦΨ hΨΩ⟩
  exact (Finset.eq_of_subset_of_card_le hΨΩ (hΨmax Ω hΩS)).symm

/-- **Lemma 3.2** (`[BP22, §3]`, `lem:coarsest`): distinct maximal `U`-factors are disjoint. -/
lemma maxFactorization_disjoint (F : RootedForest V) {U Φ₁ Φ₂ : Finset V}
    (h₁ : Φ₁ ∈ F.maxFactorization U) (h₂ : Φ₂ ∈ F.maxFactorization U) (hne : Φ₁ ≠ Φ₂) :
    Disjoint Φ₁ Φ₂ := by
  by_contra hnot
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨x, hx₁, hx₂⟩ := hnot
  have hm₁ := (F.mem_maxFactorization_iff).mp h₁
  have hm₂ := (F.mem_maxFactorization_iff).mp h₂
  have hunion : F.IsFactor (Φ₁ ∪ Φ₂) := F.lemma_3_1 hm₁.1 hm₂.1 ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hsub : Φ₁ ∪ Φ₂ ⊆ U := Finset.union_subset hm₁.2.1 hm₂.2.1
  have heq₁ : Φ₁ ∪ Φ₂ = Φ₁ := hm₁.2.2 (Φ₁ ∪ Φ₂) hunion hsub Finset.subset_union_left
  have heq₂ : Φ₁ ∪ Φ₂ = Φ₂ := hm₂.2.2 (Φ₁ ∪ Φ₂) hunion hsub Finset.subset_union_right
  exact hne (heq₁.symm.trans heq₂)

/-- **Lemma 3.2** (`[BP22, §3]`, `lem:coarsest`): the maximal `U`-factors cover `U`. -/
lemma maxFactorization_biUnion (F : RootedForest V) (U : Finset V) :
    (F.maxFactorization U).biUnion id = U := by
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨Φ, hΦ, hxΦ⟩
    exact ((F.mem_maxFactorization_iff).mp hΦ).2.1 hxΦ
  · intro hxU
    obtain ⟨Φ, hΦ, hsub⟩ := F.exists_maxFactor_of_factor (F.isFactor_singleton x)
      (Finset.singleton_subset_iff.mpr hxU)
    exact ⟨Φ, hΦ, hsub (Finset.mem_singleton_self x)⟩

/-- If `U` is covered by `r` `U`-factors, then `(F.maxFactorization U).card ≤ r`. -/
lemma card_maxFactorization_le_of_cover (F : RootedForest V) {U : Finset V} {r : ℕ}
    {Φ : Fin r → Finset V} (hΦ : ∀ i, F.IsFactor (Φ i)) (hsub : ∀ i, Φ i ⊆ U)
    (hcov : U ⊆ Finset.univ.biUnion Φ) :
    (F.maxFactorization U).card ≤ r := by
  classical
  -- Map each `i : Fin r` to the unique maximal `U`-factor containing `Φ i`.
  have hex : ∀ i : Fin r, ∃ Ψ ∈ F.maxFactorization U, Φ i ⊆ Ψ := fun i =>
    F.exists_maxFactor_of_factor (hΦ i) (hsub i)
  let g : Fin r → Finset V := fun i => Classical.choose (hex i)
  have hg_mem : ∀ i : Fin r, g i ∈ F.maxFactorization U := fun i =>
    (Classical.choose_spec (hex i)).1
  have hg_sub : ∀ i : Fin r, Φ i ⊆ g i := fun i =>
    (Classical.choose_spec (hex i)).2
  have hsurj : F.maxFactorization U ⊆ Finset.univ.image g := by
    intro Ψ hΨ
    have hm := (F.mem_maxFactorization_iff).mp hΨ
    obtain ⟨x, hxΨ⟩ := F.isFactor_nonempty hm.1
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hcov (hm.2.1 hxΨ))
    have hxgi : x ∈ g i := hg_sub i hxi
    have heq : g i = Ψ := by
      by_contra hne
      exact Finset.disjoint_left.mp (F.maxFactorization_disjoint (hg_mem i) hΨ hne) hxgi hxΨ
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  calc (F.maxFactorization U).card
      ≤ (Finset.univ.image g).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
    _ = r := by simp

/-! ## LCA-closure bound on `RootedForest` and Lemma 7.3 (`[BP22, §7.2]`) -/

omit [DecidableEq V] in
/-- Lifting `F.lcaOption` to `F.toRootedTree.lca`. -/
private lemma toRootedTree_lca_eq_some (F : RootedForest V) {a b c : V}
    (h : F.lcaOption a b = some c) :
    F.toRootedTree.lca (some a) (some b) = some c := by
  obtain ⟨hca, hcb, hcmax⟩ := (F.lcaOption_eq_some_iff).mp h
  have h1 : F.toRootedTree.Ancestor (some c) (some a) :=
    (F.toRootedTree_ancestor_some_iff).mpr hca
  have h2 : F.toRootedTree.Ancestor (some c) (some b) :=
    (F.toRootedTree_ancestor_some_iff).mpr hcb
  have hle1 : F.toRootedTree.Ancestor (some c) (F.toRootedTree.lca (some a) (some b)) :=
    (F.toRootedTree.ancestor_lca_iff).mpr ⟨h1, h2⟩
  have hle2 : F.toRootedTree.Ancestor (F.toRootedTree.lca (some a) (some b)) (some c) := by
    cases hlca : F.toRootedTree.lca (some a) (some b) with
    | none => exact F.toRootedTree.root_ancestor (some c)
    | some d =>
      have hda : F.Ancestor d a :=
        (F.toRootedTree_ancestor_some_iff).mp (hlca ▸ F.toRootedTree.lca_ancestor_left _ _)
      have hdb : F.Ancestor d b :=
        (F.toRootedTree_ancestor_some_iff).mp (hlca ▸ F.toRootedTree.lca_ancestor_right _ _)
      exact (F.toRootedTree_ancestor_some_iff).mpr (hcmax d hda hdb)
  exact (F.toRootedTree.ancestor_antisymm hle1 hle2).symm

/-- For any nonempty `X ⊆ V`, the strict LCAs `F.lcaClosure X \ X` have cardinality at most
`X.card - 1`. -/
lemma card_lcaClosure_sdiff_le (F : RootedForest V) {X : Finset V} (hX : X.Nonempty) :
    (F.lcaClosure X \ X).card + 1 ≤ X.card := by
  let A : Finset (Option V) := X.image some
  have hAne : A.Nonempty := hX.image some
  have hcardA : A.card = X.card := Finset.card_image_of_injective X (Option.some_injective V)
  have hlca_le : (F.toRootedTree.lcaClosure A).card ≤ 2 * A.card - 1 :=
    F.toRootedTree.card_lcaClosure_le hAne
  have hsub_tot : (F.lcaClosure X).image some ⊆ F.toRootedTree.lcaClosure A := by
    intro o ho
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨u, huX, v, hvX, hopt⟩ := (F.mem_lcaClosure_iff).mp hc
    exact (F.toRootedTree.mem_lcaClosure_iff).mpr
      ⟨some u, Finset.mem_image_of_mem some huX, some v, Finset.mem_image_of_mem some hvX,
        F.toRootedTree_lca_eq_some hopt⟩
  have hcard_lca : (F.lcaClosure X).card ≤ 2 * X.card - 1 := by
    have h1 := Finset.card_le_card hsub_tot
    rw [Finset.card_image_of_injective _ (Option.some_injective V)] at h1
    omega
  have hsubX : X ⊆ F.lcaClosure X := F.subset_lcaClosure X
  have hsdiff : (F.lcaClosure X \ X).card = (F.lcaClosure X).card - X.card :=
    Finset.card_sdiff_of_subset hsubX
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hX
  omega

/-- **Lemma 7.3** (`[BP22, §7.2]`, `lem:complement-bound`):
for a partition `(X, U)` of `V(F)`, the maximal factorization `maxFactorization F U` has at most
`|X| + 1` forest factors and at most `2 * |X| - 1` context factors. -/
theorem lemma_7_3 (F : RootedForest V) {X U : Finset V}
    (hdisj : Disjoint X U) (hcov : X ∪ U = Finset.univ) :
    letI := Classical.decPred F.IsForestFactor
    letI := Classical.decPred F.IsContextFactor
    ((F.maxFactorization U).filter F.IsForestFactor).card ≤ X.card + 1 ∧
    ((F.maxFactorization U).filter F.IsContextFactor).card ≤ 2 * X.card - 1 := by
  classical
  have hnotU_memX : ∀ v : V, v ∉ U → v ∈ X := fun v hv => by
    have : v ∈ X ∪ U := by rw [hcov]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp this).resolve_right hv
  have hnotX_memU : ∀ v : V, v ∉ X → v ∈ U := fun v hv => by
    have : v ∈ X ∪ U := by rw [hcov]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp this).resolve_left hv
  constructor
  · -- Part 1: Forest factors `≤ |X| + 1` via injection `A ↦ parent of roots of A ∈ insert none (X.image some)`.
    let Ffor := (F.maxFactorization U).filter F.IsForestFactor
    -- Pick a representative root's parent for each `A ∈ Ffor`.
    let p : Finset V → Option V := fun A =>
      if h : F.IsForestFactor A then
        let R := Classical.choose h
        let hRne := (Classical.choose_spec h).1
        F.parent (Classical.choose hRne)
      else none
    have hp_spec : ∀ A ∈ Ffor, ∃ R : Finset V, R.Nonempty ∧
        (∀ r ∈ R, F.parent r = p A) ∧ A = R.biUnion F.subtree := by
      intro A hA
      have hfor : F.IsForestFactor A := (Finset.mem_filter.mp hA).2
      let R := Classical.choose hfor
      have hspec := Classical.choose_spec hfor
      refine ⟨R, hspec.1, fun r hr => ?_, hspec.2.2⟩
      simp only [p, hfor, ↓reduceDIte]
      exact hspec.2.1 r hr (Classical.choose hspec.1) (Classical.choose_spec hspec.1)
    have hp_img : ∀ A ∈ Ffor, p A ∈ insert none (X.image some) := by
      intro A hA
      obtain ⟨R, hRne, hparR, hAeq⟩ := hp_spec A hA
      have hAmax := (F.mem_maxFactorization_iff).mp (Finset.mem_filter.mp hA).1
      cases hpA : p A with
      | none => exact Finset.mem_insert_self _ _
      | some v =>
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image_of_mem some (hnotU_memX v ?_)
        intro hvU
        -- If `v ∈ U`, then `insert v A` is a strictly larger `U`-factor!
        have hRsub_ch : R ⊆ F.children v := fun r hr =>
          (F.mem_children_iff).mpr ((hparR r hr).trans hpA)
        have hv_notA : v ∉ A := by
          rw [hAeq]; intro hv_in
          obtain ⟨r, hrR, hrv⟩ := Finset.mem_biUnion.mp hv_in
          have hvr : F.Ancestor v r := F.ancestor_of_parent ((hparR r hrR).trans hpA)
          have heq : v = r := F.ancestor_antisymm hvr ((F.mem_subtree_iff).mp hrv)
          have hpr := (hparR r hrR).trans hpA
          rw [← heq] at hpr
          exact F.parent_ne_self v hpr
        let R' := F.children v \ R
        have hinsert_eq : insert v A = F.subtree v \ R'.biUnion F.subtree := by
          ext z
          simp only [Finset.mem_insert, hAeq, Finset.mem_biUnion, Finset.mem_sdiff,
            F.subtree_eq_insert_biUnion_children v, R']
          constructor
          · rintro (rfl | ⟨r, hrR, hrz⟩)
            · refine ⟨Or.inl rfl, ?_⟩
              rintro ⟨c, ⟨hc_ch, _⟩, hcv⟩
              have h1 := F.depth_eq_succ_of_parent ((F.mem_children_iff).mp hc_ch)
              have h2 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp hcv)
              omega
            · refine ⟨Or.inr ⟨r, hRsub_ch hrR, hrz⟩, ?_⟩
              rintro ⟨c, ⟨hc_ch, hc_notR⟩, hcz⟩
              have hne : c ≠ r := fun hEq => hc_notR (hEq ▸ hrR)
              have hpc : F.parent c = F.parent r :=
                ((F.mem_children_iff).mp hc_ch).trans ((hparR r hrR).trans hpA).symm
              exact Finset.disjoint_left.mp (F.disjoint_subtree_of_parent_eq_ne hpc hne) hcz hrz
          · rintro ⟨rfl | ⟨c, hc_ch, hcz⟩, hnotR'⟩
            · exact Or.inl rfl
            · right
              by_cases hcR : c ∈ R
              · exact ⟨c, hcR, hcz⟩
              · exact absurd ⟨c, ⟨hc_ch, hcR⟩, hcz⟩ hnotR'
        have hfac_ins : F.IsFactor (insert v A) := by
          rw [hinsert_eq]
          by_cases hR'ne : R'.Nonempty
          · right
            refine ⟨v, R', hR'ne, ?_, ?_, rfl⟩
            · intro a ha b hb
              rw [(F.mem_children_iff).mp (Finset.mem_sdiff.mp ha).1,
                (F.mem_children_iff).mp (Finset.mem_sdiff.mp hb).1]
            · intro a ha
              exact (F.strictAncestor_iff_exists_child).mpr
                ⟨a, (Finset.mem_sdiff.mp ha).1, F.ancestor_refl a⟩
          · left
            rw [Finset.not_nonempty_iff_eq_empty] at hR'ne
            rw [hR'ne, Finset.biUnion_empty, Finset.sdiff_empty]
            exact F.isForestFactor_subtree v
        have hsub_ins : insert v A ⊆ U := Finset.insert_subset hvU hAmax.2.1
        have heq_ins : insert v A = A := hAmax.2.2 (insert v A) hfac_ins hsub_ins (Finset.subset_insert v A)
        exact hv_notA (heq_ins ▸ Finset.mem_insert_self v A)
    have hp_inj : Set.InjOn p Ffor := by
      intro A₁ hA₁ A₂ hA₂ heq
      obtain ⟨R₁, hR₁ne, hpar₁, hA₁eq⟩ := hp_spec A₁ hA₁
      obtain ⟨R₂, hR₂ne, hpar₂, hA₂eq⟩ := hp_spec A₂ hA₂
      have hm₁ := (F.mem_maxFactorization_iff).mp (Finset.mem_filter.mp hA₁).1
      have hm₂ := (F.mem_maxFactorization_iff).mp (Finset.mem_filter.mp hA₂).1
      have hunion_for : F.IsFactor (A₁ ∪ A₂) := by
        left
        refine ⟨R₁ ∪ R₂, hR₁ne.mono Finset.subset_union_left, ?_, by rw [hA₁eq, hA₂eq, Finset.union_biUnion]⟩
        intro a ha b hb
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact (hpar₁ a ha1).trans (hpar₁ b hb1).symm
        · exact (hpar₁ a ha1).trans (heq.trans (hpar₂ b hb2).symm)
        · exact (hpar₂ a ha2).trans (heq.symm.trans (hpar₁ b hb1).symm)
        · exact (hpar₂ a ha2).trans (hpar₂ b hb2).symm
      have hsubU : A₁ ∪ A₂ ⊆ U := Finset.union_subset hm₁.2.1 hm₂.2.1
      have h1 : A₁ ∪ A₂ = A₁ := hm₁.2.2 _ hunion_for hsubU Finset.subset_union_left
      have h2 : A₁ ∪ A₂ = A₂ := hm₂.2.2 _ hunion_for hsubU Finset.subset_union_right
      exact h1.symm.trans h2
    calc Ffor.card
        ≤ (insert (none : Option V) (X.image some)).card :=
          Finset.card_le_card_of_injOn p hp_img hp_inj
      _ ≤ (X.image some).card + 1 := Finset.card_insert_le _ _
      _ = X.card + 1 := by rw [Finset.card_image_of_injective X (Option.some_injective V)]
  · -- Part 2: Context factors `≤ 2 * |X| - 1` via injection `B ↦ s = parent of appendices of B`.
    let Fctx := (F.maxFactorization U).filter F.IsContextFactor
    -- Witness `s(B) ∈ B` as the unique parent of the appendices of `B`.
    have hex_s : ∀ B ∈ Fctx, ∃ (r s : V) (R : Finset V), R.Nonempty ∧
        (∀ a ∈ R, F.parent a = some s) ∧ F.Ancestor r s ∧ s ∈ B ∧
        B = F.subtree r \ R.biUnion F.subtree := by
      intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨r, R, hRne, hsib, hanc, hBeq⟩
      obtain ⟨s, hs, hrs, hparR⟩ := F.isContextFactor_common_parent hRne hsib hanc
      exact ⟨r, s, R, hRne, hparR, hrs, hBeq ▸ hs, hBeq⟩
    by_cases hXne : X.Nonempty
    · let parX : Finset V := Finset.univ.filter fun s => ∃ x ∈ X, F.parent x = some s
      have hcard_parX : parX.card ≤ X.card := by
        -- `parX.image some ⊆ X.image F.parent`
        have hsub : parX.image some ⊆ X.image F.parent := by
          intro o ho
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
          obtain ⟨x, hxX, hpx⟩ := (Finset.mem_filter.mp hs).2
          exact Finset.mem_image.mpr ⟨x, hxX, hpx⟩
        calc parX.card = (parX.image some).card :=
              (Finset.card_image_of_injective _ (Option.some_injective V)).symm
          _ ≤ (X.image F.parent).card := Finset.card_le_card hsub
          _ ≤ X.card := Finset.card_image_le
      let target : Finset V := parX ∪ (F.lcaClosure X \ X)
      have hcard_target : target.card ≤ 2 * X.card - 1 := by
        have h1 := Finset.card_union_le parX (F.lcaClosure X \ X)
        have h2 := F.card_lcaClosure_sdiff_le hXne
        have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
        dsimp only [target]
        omega
      let sFun : Finset V → V := fun B =>
        if h : B ∈ Fctx then Classical.choose (Classical.choose_spec (hex_s B h))
        else Classical.choose hXne
      have hsFun_spec : ∀ B ∈ Fctx, ∃ (r : V) (R : Finset V), R.Nonempty ∧
          (∀ a ∈ R, F.parent a = some (sFun B)) ∧ F.Ancestor r (sFun B) ∧ sFun B ∈ B ∧
          B = F.subtree r \ R.biUnion F.subtree := by
        intro B hB
        simp only [sFun, hB, ↓reduceDIte]
        exact ⟨Classical.choose (hex_s B hB),
          Classical.choose_spec (Classical.choose_spec (hex_s B hB))⟩
      have hs_inj : Set.InjOn sFun Fctx := by
        intro B₁ hB₁ B₂ hB₂ heq
        obtain ⟨_, _, _, _, _, hs₁, _⟩ := hsFun_spec B₁ hB₁
        obtain ⟨_, _, _, _, _, hs₂, _⟩ := hsFun_spec B₂ hB₂
        by_contra hne
        exact Finset.disjoint_left.mp
          (F.maxFactorization_disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne)
          hs₁ (heq ▸ hs₂)
      have hs_img : ∀ B ∈ Fctx, sFun B ∈ target := by
        intro B hB
        obtain ⟨r, R, hRne, hparR, hrs, hsB, hBeq⟩ := hsFun_spec B hB
        have hm := (F.mem_maxFactorization_iff).mp (Finset.mem_filter.mp hB).1
        let s := sFun B
        have hsU : s ∈ U := hm.2.1 hsB
        have hsnotX : s ∉ X := Finset.disjoint_right.mp hdisj hsU
        -- Consider children of `s` whose subtree intersects `X`.
        let badCh := (F.children s).filter fun c => (F.subtree c ∩ X).Nonempty
        by_cases hchildX : ∃ c ∈ F.children s, c ∈ X
        · obtain ⟨c, hc, hcX⟩ := hchildX
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hcX, (F.mem_children_iff).mp hc⟩)
        · push Not at hchildX
          -- Claim: `badCh` has at least 2 elements!
          by_cases h2 : ∃ c₁ ∈ badCh, ∃ c₂ ∈ badCh, c₁ ≠ c₂
          · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := h2
            obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp hc₁).2
            obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hc₂).2
            have hc₁s : F.parent c₁ = some s := (F.mem_children_iff).mp (Finset.mem_filter.mp hc₁).1
            have hc₂s : F.parent c₂ = some s := (F.mem_children_iff).mp (Finset.mem_filter.mp hc₂).1
            have hx₁_sub : F.Ancestor c₁ x₁ := (F.mem_subtree_iff).mp (Finset.mem_inter.mp hx₁).1
            have hx₂_sub : F.Ancestor c₂ x₂ := (F.mem_subtree_iff).mp (Finset.mem_inter.mp hx₂).1
            have hx₁X : x₁ ∈ X := (Finset.mem_inter.mp hx₁).2
            have hx₂X : x₂ ∈ X := (Finset.mem_inter.mp hx₂).2
            -- Show `F.lcaOption x₁ x₂ = some s`.
            have hlca : F.lcaOption x₁ x₂ = some s := by
              rw [F.lcaOption_eq_some_iff]
              refine ⟨F.ancestor_trans (F.ancestor_of_parent hc₁s) hx₁_sub,
                F.ancestor_trans (F.ancestor_of_parent hc₂s) hx₂_sub, ?_⟩
              intro b hbx₁ hbx₂
              rcases F.ancestor_total hbx₁ (F.ancestor_of_parent hc₁s |> fun h => F.ancestor_trans h hx₁_sub) with h | h
              · exact h
              · by_cases hbs : b = s
                · exact hbs ▸ F.ancestor_refl s
                · exfalso
                  -- `s` is a strict ancestor of `b`, so `b` is in `subtree c₁` AND in `subtree c₂`!
                  have hc₁b : F.Ancestor c₁ b := by
                    rcases F.ancestor_total hx₁_sub hbx₁ with h1 | h2
                    · exact h1
                    · have h1 := F.depth_eq_succ_of_parent hc₁s
                      have h2' := F.depth_le_of_ancestor h2
                      have h3 := F.depth_le_of_ancestor h
                      have hlt : F.depth s < F.depth b := by
                        by_contra hnot; exact hbs (F.eq_of_ancestor_of_depth_eq h (by omega)).symm
                      exact (F.eq_of_ancestor_of_depth_eq h2 (by omega)) ▸ F.ancestor_refl c₁
                  have hc₂b : F.Ancestor c₂ b := by
                    rcases F.ancestor_total hx₂_sub hbx₂ with h1 | h2
                    · exact h1
                    · have h1 := F.depth_eq_succ_of_parent hc₂s
                      have h2' := F.depth_le_of_ancestor h2
                      have h3 := F.depth_le_of_ancestor h
                      have hlt : F.depth s < F.depth b := by
                        by_contra hnot; exact hbs (F.eq_of_ancestor_of_depth_eq h (by omega)).symm
                      exact (F.eq_of_ancestor_of_depth_eq h2 (by omega)) ▸ F.ancestor_refl c₂
                  exact Finset.disjoint_left.mp
                    (F.disjoint_subtree_of_parent_eq_ne (hc₁s.trans hc₂s.symm) hne)
                    ((F.mem_subtree_iff).mpr hc₁b) ((F.mem_subtree_iff).mpr hc₂b)
            exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨(F.mem_lcaClosure_iff).mpr ⟨x₁, hx₁X, x₂, hx₂X, hlca⟩, hsnotX⟩)
          · -- Contradiction with maximality of `B`: `badCh` has 0 or 1 element!
            exfalso
            by_cases hbad_ne : badCh.Nonempty
            · obtain ⟨u, hu_bad⟩ := hbad_ne
              have hu_ch : u ∈ F.children s := (Finset.mem_filter.mp hu_bad).1
              have hu_notX : u ∉ X := hchildX u hu_ch
              have hu_U : u ∈ U := hnotX_memU u hu_notX
              obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu_bad).2
              have hx₀_sub : F.Ancestor u x₀ := (F.mem_subtree_iff).mp (Finset.mem_inter.mp hx₀).1
              have hx₀X : x₀ ∈ X := (Finset.mem_inter.mp hx₀).2
              have hx₀_ne_u : u ≠ x₀ := fun hEq => hu_notX (hEq ▸ hx₀X)
              obtain ⟨c₀, hc₀_ch, _⟩ := (F.strictAncestor_iff_exists_child).mp ⟨hx₀_sub, hx₀_ne_u⟩
              have hch_u_ne : (F.children u).Nonempty := ⟨c₀, hc₀_ch⟩
              -- Construct larger context factor `B' = F.subtree r \ (F.children u).biUnion F.subtree`.
              let B' := F.subtree r \ (F.children u).biUnion F.subtree
              have hru : F.Ancestor r u := F.ancestor_trans hrs (F.ancestor_of_mem_children hu_ch)
              have hB'_fac : F.IsFactor B' := by
                right
                refine ⟨r, F.children u, hch_u_ne, ?_, ?_, rfl⟩
                · intro a ha b hb
                  rw [(F.mem_children_iff).mp ha, (F.mem_children_iff).mp hb]
                · intro a ha
                  have hua := (F.strictAncestor_iff_exists_child).mpr ⟨a, ha, F.ancestor_refl a⟩
                  refine ⟨F.ancestor_trans hru hua.1, fun hEq => ?_⟩
                  subst hEq
                  have h1 := F.depth_le_of_ancestor hru
                  have h2 := F.depth_eq_succ_of_parent ((F.mem_children_iff).mp ha)
                  omega
              have hB_sub_B' : B ⊆ B' := by
                intro z hzB
                have hzr : z ∈ F.subtree r := (Finset.mem_sdiff.mp (hBeq ▸ hzB)).1
                refine Finset.mem_sdiff.mpr ⟨hzr, ?_⟩
                intro hz_cu
                obtain ⟨c, hc_ch, hcz⟩ := Finset.mem_biUnion.mp hz_cu
                have huz : F.Ancestor u z :=
                  F.ancestor_trans (F.ancestor_of_mem_children hc_ch) ((F.mem_subtree_iff).mp hcz)
                -- Note `u ∈ R` (since `x₀ ∈ F.subtree u ∩ X` and `x₀ ∈ F.subtree r`, so `x₀ ∉ B`,
                -- hence `x₀ ∈ R.biUnion subtree`; since `u` is a child of `s`, `u ∈ R`).
                have huR : u ∈ R := by
                  have hx₀_r : x₀ ∈ F.subtree r :=
                    (F.mem_subtree_iff).mpr (F.ancestor_trans hru hx₀_sub)
                  have hx₀_notB : x₀ ∉ B := fun h =>
                    Finset.disjoint_left.mp hdisj hx₀X (hm.2.1 h)
                  rw [hBeq] at hx₀_notB
                  have hx₀_R : x₀ ∈ R.biUnion F.subtree := by
                    by_contra hnot; exact hx₀_notB (Finset.mem_sdiff.mpr ⟨hx₀_r, hnot⟩)
                  obtain ⟨a, haR, hax₀⟩ := Finset.mem_biUnion.mp hx₀_R
                  have heq : a = u := by
                    by_contra hne'
                    exact Finset.disjoint_left.mp
                      (F.disjoint_subtree_of_parent_eq_ne
                        ((hparR a haR).trans ((F.mem_children_iff).mp hu_ch).symm) hne')
                      hax₀ (Finset.mem_inter.mp hx₀).1
                  exact heq ▸ haR
                have hzR : z ∈ R.biUnion F.subtree :=
                  Finset.mem_biUnion.mpr ⟨u, huR, (F.mem_subtree_iff).mpr huz⟩
                exact (Finset.mem_sdiff.mp (hBeq ▸ hzB)).2 hzR
              have hB'_sub_U : B' ⊆ U := by
                intro z hzB'
                by_cases hzB : z ∈ B
                · exact hm.2.1 hzB
                · -- `z ∈ F.subtree r \ B = R.biUnion F.subtree`, so `z ∈ F.subtree c` for some `c ∈ R ⊆ children s`.
                  have hzr := (Finset.mem_sdiff.mp hzB').1
                  have hz_notcu := (Finset.mem_sdiff.mp hzB').2
                  have hzR : z ∈ R.biUnion F.subtree := by
                    by_contra hnot; exact hzB (hBeq.symm ▸ Finset.mem_sdiff.mpr ⟨hzr, hnot⟩)
                  obtain ⟨c, hcR, hcz⟩ := Finset.mem_biUnion.mp hzR
                  have hc_ch : c ∈ F.children s := (F.mem_children_iff).mpr (hparR c hcR)
                  by_cases hcu : c = u
                  · subst hcu
                    have huz : F.Ancestor c z := (F.mem_subtree_iff).mp hcz
                    by_cases hzc : z = c
                    · exact hzc ▸ hu_U
                    · obtain ⟨d, hd, hdz⟩ := (F.strictAncestor_iff_exists_child).mp ⟨huz, Ne.symm hzc⟩
                      exact absurd (Finset.mem_biUnion.mpr ⟨d, hd, (F.mem_subtree_iff).mpr hdz⟩) hz_notcu
                  · -- `c ≠ u`, so `c ∉ badCh`, hence `F.subtree c ∩ X = ∅`, so `z ∈ U`!
                    have hc_notbad : c ∉ badCh := fun hc_bad => h2 ⟨u, hu_bad, c, hc_bad, Ne.symm hcu⟩
                    apply hnotX_memU z
                    intro hzX
                    exact hc_notbad (Finset.mem_filter.mpr ⟨hc_ch, z, Finset.mem_inter.mpr ⟨hcz, hzX⟩⟩)
              have hu_in_B' : u ∈ B' := by
                refine Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hru, ?_⟩
                rintro hu_cu
                obtain ⟨c, hc, hcu⟩ := Finset.mem_biUnion.mp hu_cu
                have h1 := F.depth_eq_succ_of_parent ((F.mem_children_iff).mp hc)
                have h2 := F.depth_le_of_ancestor ((F.mem_subtree_iff).mp hcu)
                omega
              have hu_notB : u ∉ B := by
                have hx₀_r : x₀ ∈ F.subtree r :=
                  (F.mem_subtree_iff).mpr (F.ancestor_trans hru hx₀_sub)
                have hx₀_notB : x₀ ∉ B := fun h =>
                  Finset.disjoint_left.mp hdisj hx₀X (hm.2.1 h)
                rw [hBeq] at hx₀_notB ⊢
                have hx₀_R : x₀ ∈ R.biUnion F.subtree := by
                  by_contra hnot; exact hx₀_notB (Finset.mem_sdiff.mpr ⟨hx₀_r, hnot⟩)
                obtain ⟨a, haR, hax₀⟩ := Finset.mem_biUnion.mp hx₀_R
                have heq : a = u := by
                  by_contra hne'
                  exact Finset.disjoint_left.mp
                    (F.disjoint_subtree_of_parent_eq_ne
                      ((hparR a haR).trans ((F.mem_children_iff).mp hu_ch).symm) hne')
                    hax₀ (Finset.mem_inter.mp hx₀).1
                intro hu_in
                exact (Finset.mem_sdiff.mp hu_in).2
                  (Finset.mem_biUnion.mpr ⟨u, heq ▸ haR, F.self_mem_subtree u⟩)
              have heq_B' := hm.2.2 B' hB'_fac hB'_sub_U hB_sub_B'
              exact hu_notB (heq_B' ▸ hu_in_B')
            · -- `badCh = ∅`: no strict descendant of `s` is in `X`, so `F.subtree r ⊆ U`!
              have hsub_r_U : F.subtree r ⊆ U := by
                intro z hzr
                by_cases hzB : z ∈ B
                · exact hm.2.1 hzB
                · have hzR : z ∈ R.biUnion F.subtree := by
                    by_contra hnot; exact hzB (hBeq.symm ▸ Finset.mem_sdiff.mpr ⟨hzr, hnot⟩)
                  obtain ⟨c, hcR, hcz⟩ := Finset.mem_biUnion.mp hzR
                  have hc_ch : c ∈ F.children s := (F.mem_children_iff).mpr (hparR c hcR)
                  apply hnotX_memU z
                  intro hzX
                  exact hbad_ne ⟨c, Finset.mem_filter.mpr ⟨hc_ch, z, Finset.mem_inter.mpr ⟨hcz, hzX⟩⟩⟩
              have heq_r := hm.2.2 (F.subtree r) (Or.inl (F.isForestFactor_subtree r)) hsub_r_U
                (hBeq ▸ Finset.sdiff_subset)
              obtain ⟨a, haR⟩ := hRne
              have ha_in : a ∈ F.subtree r :=
                (F.mem_subtree_iff).mpr (F.ancestor_trans hrs (F.ancestor_of_parent (hparR a haR)))
              rw [heq_r, hBeq] at ha_in
              exact (Finset.mem_sdiff.mp ha_in).2 (Finset.mem_biUnion.mpr ⟨a, haR, F.self_mem_subtree a⟩)
      exact le_trans (Finset.card_le_card_of_injOn sFun hs_img hs_inj) hcard_target
    · -- `X = ∅`: `U = Finset.univ`, so no context factor can be maximal (`F.subtree r ⊆ U`).
      rw [Finset.not_nonempty_iff_eq_empty] at hXne
      subst hXne
      have hU_univ : U = Finset.univ := by simpa using hcov
      have hFctx_empty : Fctx = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        obtain ⟨r, s, R, ⟨a, haR⟩, hparR, hrs, _, hBeq⟩ := hex_s B hB
        have hm := (F.mem_maxFactorization_iff).mp (Finset.mem_filter.mp hB).1
        have heq := hm.2.2 (F.subtree r) (Or.inl (F.isForestFactor_subtree r))
          (by rw [hU_univ]; exact Finset.subset_univ _) (hBeq ▸ Finset.sdiff_subset)
        have ha_in : a ∈ F.subtree r :=
          (F.mem_subtree_iff).mpr (F.ancestor_trans hrs (F.ancestor_of_parent (hparR a haR)))
        rw [heq, hBeq] at ha_in
        exact (Finset.mem_sdiff.mp ha_in).2 (Finset.mem_biUnion.mpr ⟨a, haR, F.self_mem_subtree a⟩)
      change Fctx.card ≤ 2 * (∅ : Finset V).card - 1
      rw [hFctx_empty]
      simp

end RootedForest

end MinorDecomp.Dyn
