module

public import MinorDecomp.Dyn.Dealternation
import MinorDecomp.Dyn.DealternationProof
import MinorDecomp.Wram.FastArithHook

/-!
# Small Closure Lemma (`[Dyn2023, §4.1, Lemma 4.2]`)

This file proves the **Small Closure Lemma** (`[Dyn2023, Lemma 4.2]`, `arXiv:2304.01744v1`) from the
Dealternation Lemma `bp22_lemma_3_7` (`[Dyn2023, Lemma 4.3]` / `[BP22, Lemma 3.7]`), following the
paper's proof with its three named claims:

* `claim_4_4` (`clm:scl-closure-verification`): `X = ⋃_{v ∈ W'} inducedBag(v)` is a `k`-closure
  of `bags_T(T_pref)`, proved by applying `lemma_4_1` to `inducedRootedTD G VG F` and
  `insert none (W'.image some)`.
* `claim_4_5` (`clm:scl-factor-small-intersection`): for any appendix `t ∈ App(T_pref)` and any
  factor `Φ` of `F` contained in `cmp_T(t)`, `|Φ ∩ X| ≤ ℓ + 1`.
* `claim_4_6` (`clm:scl-closure-intersection`): for any appendix `t ∈ App(T_pref)`,
  `|cmp_T(t) ∩ X| ≤ (ℓ + 1) * f(ℓ)`.
* **Lemma 4.2** (`lemma_4_2_unconditional`, `lem:small-closure-lemma`): existence of a
  `g(ℓ)`-small `k`-closure of `bags_T(T_pref)` with `g(ℓ) = 8 * (ℓ + 1)^4 ∈ O(ℓ^4)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Helper: LCA correspondence between `F` and `F.toRootedTree` -/

private lemma toRootedTree_lca_some {V : Type*} [Fintype V] [DecidableEq V]
    (F : RootedForest V) (a b : V) :
    match F.lcaOption a b with
    | some c => F.toRootedTree.lca (some a) (some b) = some c
    | none => F.toRootedTree.lca (some a) (some b) = none := by
  cases h : F.lcaOption a b with
  | some c =>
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
  | none =>
    cases hlca : F.toRootedTree.lca (some a) (some b) with
    | none => rfl
    | some d =>
      exfalso
      have hda : F.Ancestor d a :=
        (F.toRootedTree_ancestor_some_iff).mp (hlca ▸ F.toRootedTree.lca_ancestor_left _ _)
      have hdb : F.Ancestor d b :=
        (F.toRootedTree_ancestor_some_iff).mp (hlca ▸ F.toRootedTree.lca_ancestor_right _ _)
      have hne := (F.lcaOption_eq_none_iff).mp h
      exact hne ((F.rootOf_eq_iff_exists_common_ancestor).mpr ⟨d, hda, hdb⟩)

private lemma toRootedTree_lca_none_left {V : Type*} [Fintype V] [DecidableEq V]
    (F : RootedForest V) (y : Option V) :
    F.toRootedTree.lca none y = none := by
  have h1 := F.toRootedTree.lca_ancestor_left none y
  have h2 := F.toRootedTree.root_ancestor (F.toRootedTree.lca none y)
  exact F.toRootedTree.ancestor_antisymm h1 h2

private lemma toRootedTree_lca_none_right {V : Type*} [Fintype V] [DecidableEq V]
    (F : RootedForest V) (x : Option V) :
    F.toRootedTree.lca x none = none := by
  have h1 := F.toRootedTree.lca_ancestor_right x none
  have h2 := F.toRootedTree.root_ancestor (F.toRootedTree.lca x none)
  exact F.toRootedTree.ancestor_antisymm h1 h2

/-! ## Claims 4.4, 4.5, 4.6 and Lemma 4.2 (`[Dyn2023, §4.1]`) -/

/-- Lift a vertex subset `W ⊆ VG` to `Finset ↥VG`. -/
def liftSubset (VG W : Finset ℕ) : Finset ↥VG :=
  Finset.univ.filter fun v : ↥VG => v.1 ∈ W

lemma mem_liftSubset_iff {VG W : Finset ℕ} {v : ↥VG} :
    v ∈ liftSubset VG W ↔ v.1 ∈ W := by
  simp [liftSubset]

/-- **Claim 4.4** (`[Dyn2023, §4.1]`, `clm:scl-closure-verification`):
if `F` is an elimination forest of `(G, VG)` of width at most `k`, `W ⊆ VG`, `W'` is the
LCA-closure of `W` in `F`, and `X = ⋃_{v ∈ W'} inducedBag(v)`, then `X` is a `k`-closure of `W`. -/
theorem claim_4_4 {G : SimpleGraph ℕ} {VG W : Finset ℕ} (hWVG : W ⊆ VG)
    {k : ℕ} {F : RootedForest ↥VG}
    (hF : IsEliminationForest G VG F) (hwF : EliminationForestWidthAtMost G VG F k) :
    let W' := F.lcaClosure (liftSubset VG W)
    let X := W'.biUnion (inducedBag G VG F)
    IsKClosure G VG k W X := by
  intro W' X
  refine ⟨?_, ?_, ?_⟩
  · -- `W ⊆ X`: every `v ∈ W` lies in `W_sub ⊆ W'` and `v ∈ inducedBag v`.
    intro v hvW
    have hvVG : v ∈ VG := hWVG hvW
    have hvW' : (⟨v, hvVG⟩ : ↥VG) ∈ W' :=
      F.subset_lcaClosure _ (mem_liftSubset_iff.mpr hvW)
    exact Finset.mem_biUnion.mpr ⟨⟨v, hvVG⟩, hvW', self_mem_inducedBag F ⟨v, hvVG⟩⟩
  · -- `X ⊆ VG`
    intro x hxX
    obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp hxX
    exact inducedBag_subset_vg F v hxv
  · -- `TreewidthAtMost (torso G VG X) X (2 * k + 1)` via `lemma_4_1` on `inducedRootedTD`.
    let D_F := inducedRootedTD G VG F
    have hDF : D_F.IsRootedTD G VG := inducedRootedTD_isRootedTD hF
    have hwDF : D_F.WidthAtMost k := inducedRootedTD_widthAtMost hwF
    let S_opt : Finset (Option ↥VG) := insert none (W'.image some)
    have hSne : S_opt.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
    have hSlca : D_F.tree.IsLcaClosed S_opt := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · change F.toRootedTree.lca none y ∈ S_opt
        rw [toRootedTree_lca_none_left]
        exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · change F.toRootedTree.lca x none ∈ S_opt
          rw [toRootedTree_lca_none_right]
          exact Finset.mem_insert_self _ _
        · rcases Finset.mem_image.mp hx' with ⟨a, haW', rfl⟩
          rcases Finset.mem_image.mp hy' with ⟨b, hbW', rfl⟩
          have hlca := toRootedTree_lca_some F a b
          cases hopt : F.lcaOption a b with
          | none =>
            rw [hopt] at hlca
            dsimp only at hlca
            change F.toRootedTree.lca (some a) (some b) ∈ S_opt
            rw [hlca]
            exact Finset.mem_insert_self _ _
          | some c =>
            rw [hopt] at hlca
            dsimp only at hlca
            change F.toRootedTree.lca (some a) (some b) ∈ S_opt
            rw [hlca]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨c, F.lcaOption_mem_lcaClosure haW' hbW' hopt, rfl⟩)
    have hbags_eq : D_F.bags S_opt = X := by
      ext z
      rw [D_F.mem_bags_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨t, htS, hzt⟩
        rcases Finset.mem_insert.mp htS with rfl | ht'
        · exact absurd hzt (Finset.notMem_empty z)
        · rcases Finset.mem_image.mp ht' with ⟨v, hvW', rfl⟩
          exact ⟨v, hvW', hzt⟩
      · rintro ⟨v, hvW', hzv⟩
        exact ⟨some v, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hvW', rfl⟩), hzv⟩
    have htw := lemma_4_1 hDF hwDF hSne hSlca
    rwa [hbags_eq] at htw

/-- **Claim 4.5** (`[Dyn2023, §4.1]`, `clm:scl-factor-small-intersection`):
for an appendix `t ∈ App(T_pref)` and any factor `Φ` of `F` with `Φ ⊆ cmp_T(t)`,
`|(Φ.image Subtype.val) ∩ X| ≤ ℓ + 1`. -/
theorem claim_4_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    {F : RootedForest ↥VG} (hwF : EliminationForestWidthAtMost G VG F k)
    {t : V} (ht : t ∈ D.tree.appendices W_pref)
    {Φ : Finset ↥VG} (hΦ : F.IsFactor Φ)
    (hΦsub : Φ.image Subtype.val ⊆ D.component t) :
    let W' := F.lcaClosure (liftSubset VG (D.bags W_pref))
    let X := W'.biUnion (inducedBag G VG F)
    (Φ.image Subtype.val ∩ X).card ≤ ℓ + 1 := by
  intro W' X
  let W_sub := liftSubset VG (D.bags W_pref)
  -- `Φ` is disjoint from `W_sub` because `cmp(t)` is disjoint from `bags(W_pref)`.
  have hdisj_comp : Disjoint (D.component t) (D.bags W_pref) :=
    D.disjoint_component_bags_prefix hD hpref ht
  have hdisj_ΦW : Disjoint Φ W_sub := by
    rw [Finset.disjoint_left]
    intro v hvΦ hvW
    have hvComp : v.1 ∈ D.component t := hΦsub (Finset.mem_image.mpr ⟨v, hvΦ, rfl⟩)
    have hvBags : v.1 ∈ D.bags W_pref := mem_liftSubset_iff.mp hvW
    exact Finset.disjoint_left.mp hdisj_comp hvComp hvBags
  rcases hΦ with hfor | hctx
  · -- Case 1: `Φ` is a forest factor; `Φ` is downwards closed, so `Φ ∩ X = ∅`.
    have hdisj_W' : Disjoint Φ W' := by
      rw [Finset.disjoint_left]
      intro a haΦ haW'
      obtain ⟨u, huW, _, _, hopt⟩ := (F.mem_lcaClosure_iff).mp haW'
      obtain ⟨hau, _, _⟩ := (F.lcaOption_eq_some_iff).mp hopt
      have huΦ : u ∈ Φ := F.isForestFactor_downwards_closed hfor haΦ hau
      exact Finset.disjoint_left.mp hdisj_ΦW huΦ huW
    have hempty : Φ.image Subtype.val ∩ X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxΦ, hxX⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hyΦ, rfl⟩ := Finset.mem_image.mp hxΦ
      obtain ⟨v, hvW', hyv⟩ := Finset.mem_biUnion.mp hxX
      obtain ⟨_, hyv_anc⟩ := ancestor_of_mem_inducedBag hyv
      have hvΦ : v ∈ Φ := F.isForestFactor_downwards_closed hfor hyΦ hyv_anc
      exact Finset.disjoint_left.mp hdisj_W' hvΦ hvW'
    rw [hempty, Finset.card_empty]
    omega
  · -- Case 2: `Φ` is a context factor `Φ = F.subtree r \ Φ₂`.
    rcases hctx with ⟨r, R, hRne, hsib, hanc_r, hΦeq⟩
    let Φ₂ : Finset ↥VG := R.biUnion F.subtree
    have hΦ₂_for : F.IsForestFactor Φ₂ := ⟨R, hRne, hsib, rfl⟩
    obtain ⟨s, hsΦ, hrs, hparR⟩ := F.isContextFactor_common_parent hRne hsib hanc_r
    -- Step 2a: `F.subtree r ∩ W' ⊆ Φ₂ ∪ {s}`.
    have hW'_sub : F.subtree r ∩ W' ⊆ Φ₂ ∪ {s} := by
      intro w hw
      obtain ⟨hwr, hwW'⟩ := Finset.mem_inter.mp hw
      have hrw : F.Ancestor r w := (F.mem_subtree_iff).mp hwr
      obtain ⟨u, huW, v, hvW, hopt⟩ := (F.mem_lcaClosure_iff).mp hwW'
      obtain ⟨hwu, hwv, hwmax⟩ := (F.lcaOption_eq_some_iff).mp hopt
      have hu_sub : u ∈ F.subtree r := (F.mem_subtree_iff).mpr (F.ancestor_trans hrw hwu)
      have hv_sub : v ∈ F.subtree r := (F.mem_subtree_iff).mpr (F.ancestor_trans hrw hwv)
      have huΦ₂ : u ∈ Φ₂ := by
        by_contra hnot
        have huΦ : u ∈ Φ := by rw [hΦeq]; exact Finset.mem_sdiff.mpr ⟨hu_sub, hnot⟩
        exact Finset.disjoint_left.mp hdisj_ΦW huΦ huW
      have hvΦ₂ : v ∈ Φ₂ := by
        by_contra hnot
        have hvΦ : v ∈ Φ := by rw [hΦeq]; exact Finset.mem_sdiff.mpr ⟨hv_sub, hnot⟩
        exact Finset.disjoint_left.mp hdisj_ΦW hvΦ hvW
      obtain ⟨a₁, ha₁R, ha₁u⟩ := Finset.mem_biUnion.mp huΦ₂
      obtain ⟨a₂, ha₂R, ha₂v⟩ := Finset.mem_biUnion.mp hvΦ₂
      have ha₁u' : F.Ancestor a₁ u := (F.mem_subtree_iff).mp ha₁u
      have ha₂v' : F.Ancestor a₂ v := (F.mem_subtree_iff).mp ha₂v
      by_cases h12 : a₁ = a₂
      · -- `a₁` is a common ancestor of `u, v`, so `F.Ancestor a₁ w`, hence `w ∈ Φ₂`.
        have ha₁v' : F.Ancestor a₁ v := h12 ▸ ha₂v'
        have ha₁w : F.Ancestor a₁ w := hwmax a₁ ha₁u' ha₁v'
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨a₁, ha₁R, (F.mem_subtree_iff).mpr ha₁w⟩)
      · -- `a₁ ≠ a₂` are children of `s`, so `w = s`.
        have hsa₁ : F.Ancestor s a₁ := F.ancestor_of_parent (hparR a₁ ha₁R)
        have hsa₂ : F.Ancestor s a₂ := F.ancestor_of_parent (hparR a₂ ha₂R)
        have hsw : F.Ancestor s w :=
          hwmax s (F.ancestor_trans hsa₁ ha₁u') (F.ancestor_trans hsa₂ ha₂v')
        have hnot_a₁w : ¬ F.Ancestor a₁ w := by
          intro ha₁w
          have ha₁v : F.Ancestor a₁ v := F.ancestor_trans ha₁w hwv
          have hd1 : F.depth a₁ = F.depth s + 1 := F.depth_eq_succ_of_parent (hparR a₁ ha₁R)
          have hd2 : F.depth a₂ = F.depth s + 1 := F.depth_eq_succ_of_parent (hparR a₂ ha₂R)
          rcases F.ancestor_total ha₁v ha₂v' with h | h
          · exact h12 (F.eq_of_ancestor_of_depth_eq h (by omega))
          · exact h12 (F.eq_of_ancestor_of_depth_eq h (by omega)).symm
        have hwa₁ : F.Ancestor w a₁ := by
          rcases F.ancestor_total hwu ha₁u' with h | h
          · exact h
          · exact absurd h hnot_a₁w
        have hne_wa₁ : w ≠ a₁ := fun h => hnot_a₁w (h ▸ F.ancestor_refl a₁)
        have hws : F.Ancestor w s := F.ancestor_parent_of_ne hwa₁ hne_wa₁ (hparR a₁ ha₁R)
        have hEq : w = s := F.ancestor_antisymm hws hsw
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq)
    -- Step 2b: `Φ.image Subtype.val ∩ X ⊆ inducedBag G VG F s`.
    have hsub_bag : Φ.image Subtype.val ∩ X ⊆ inducedBag G VG F s := by
      intro x hx
      obtain ⟨hxΦ, hxX⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hyΦ, rfl⟩ := Finset.mem_image.mp hxΦ
      obtain ⟨hy_sub, hy_notΦ₂⟩ := Finset.mem_sdiff.mp (hΦeq ▸ hyΦ)
      obtain ⟨v, hvW', hyv⟩ := Finset.mem_biUnion.mp hxX
      obtain ⟨_, hyv_anc⟩ := ancestor_of_mem_inducedBag hyv
      have hv_sub : v ∈ F.subtree r :=
        (F.mem_subtree_iff).mpr (F.ancestor_trans ((F.mem_subtree_iff).mp hy_sub) hyv_anc)
      have hv_in : v ∈ Φ₂ ∪ {s} := hW'_sub (Finset.mem_inter.mpr ⟨hv_sub, hvW'⟩)
      -- First note `F.Ancestor s v`.
      have hsv : F.Ancestor s v := by
        rcases Finset.mem_union.mp hv_in with hvΦ₂ | hvs
        · obtain ⟨a, haR, hav⟩ := Finset.mem_biUnion.mp hvΦ₂
          exact F.ancestor_trans (F.ancestor_of_parent (hparR a haR)) ((F.mem_subtree_iff).mp hav)
        · rw [Finset.mem_singleton.mp hvs]
          exact F.ancestor_refl s
      rcases mem_inducedBag_iff.mp hyv with hy_eq | ⟨hyVG, hy_anc_v, d, hvd, hadj⟩
      · -- `y = v`; since `y ∉ Φ₂` and `v ∈ Φ₂ ∪ {s}`, `y = s`.
        have hyv_eq : y = v := Subtype.ext hy_eq
        rcases Finset.mem_union.mp hv_in with hvΦ₂ | hvs
        · exact absurd (hyv_eq ▸ hvΦ₂) hy_notΦ₂
        · have hys : y = s := hyv_eq.trans (Finset.mem_singleton.mp hvs)
          rw [hys]
          exact self_mem_inducedBag F s
      · -- `y` is an ancestor of `v` adjacent to descendant `d` of `v`.
        have hy_anc_v' : F.Ancestor y v := by
          have : (⟨y.1, hyVG⟩ : ↥VG) = y := Subtype.ext rfl
          rwa [this] at hy_anc_v
        -- Show `F.Ancestor y s` (using `y ∉ Φ₂`).
        have hys : F.Ancestor y s := by
          rcases F.ancestor_total hy_anc_v' hsv with h | h
          · exact h
          · by_cases hEq : s = y
            · exact hEq ▸ F.ancestor_refl s
            · exfalso
              rcases Finset.mem_union.mp hv_in with hvΦ₂ | hvs
              · obtain ⟨a, haR, hav⟩ := Finset.mem_biUnion.mp hvΦ₂
                have hav' : F.Ancestor a v := (F.mem_subtree_iff).mp hav
                have hda : F.depth a = F.depth s + 1 := F.depth_eq_succ_of_parent (hparR a haR)
                have hdy : F.depth s < F.depth y := by
                  have hle := F.depth_le_of_ancestor h
                  by_contra hnot
                  exact hEq (F.eq_of_ancestor_of_depth_eq h (by omega))
                have hay : F.Ancestor a y := by
                  rcases F.ancestor_total hav' hy_anc_v' with h1 | h2
                  · exact h1
                  · have hle := F.depth_le_of_ancestor h2
                    exact F.eq_of_ancestor_of_depth_eq h2 (by omega) ▸ F.ancestor_refl a
                exact hy_notΦ₂ (Finset.mem_biUnion.mpr ⟨a, haR, (F.mem_subtree_iff).mpr hay⟩)
              · rw [Finset.mem_singleton.mp hvs] at hy_anc_v'
                exact hEq (F.ancestor_antisymm h hy_anc_v')
        exact mem_inducedBag_iff.mpr
          (Or.inr ⟨hyVG, by rwa [show (⟨y.1, hyVG⟩ : ↥VG) = y from Subtype.ext rfl],
            d, F.ancestor_trans hsv hvd, hadj⟩)
    -- Step 2c: `|Φ ∩ X| ≤ |inducedBag s| ≤ k + 1 ≤ ℓ + 1`.
    have hcard1 := Finset.card_le_card hsub_bag
    have hcard2 := hwF s
    omega

/-- **Claim 4.6** (`[Dyn2023, §4.1]`, `clm:scl-closure-intersection`):
if `cmp_T(t)` is a disjoint union of `r ≤ f` factors of `F`, then `|X ∩ cmp_T(t)| ≤ (ℓ + 1) * f`. -/
theorem claim_4_6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    {F : RootedForest ↥VG} (hwF : EliminationForestWidthAtMost G VG F k)
    {t : V} (ht : t ∈ D.tree.appendices W_pref)
    {r f : ℕ} (hr : r ≤ f) {Φ : Fin r → Finset ↥VG}
    (hΦ : ∀ i : Fin r, F.IsFactor (Φ i))
    (hunion : (Finset.univ.biUnion Φ).image Subtype.val = D.component t) :
    let W' := F.lcaClosure (liftSubset VG (D.bags W_pref))
    let X := W'.biUnion (inducedBag G VG F)
    (X ∩ D.component t).card ≤ (ℓ + 1) * f := by
  intro W' X
  have hsub : X ∩ D.component t ⊆ Finset.univ.biUnion fun i : Fin r =>
      (Φ i).image Subtype.val ∩ X := by
    intro x hx
    obtain ⟨hxX, hxComp⟩ := Finset.mem_inter.mp hx
    rw [← hunion] at hxComp
    obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hxComp
    obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hyU
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y, hyi, rfl⟩, hxX⟩⟩
  have h1 : (X ∩ D.component t).card ≤ ∑ i : Fin r, ((Φ i).image Subtype.val ∩ X).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∑ i : Fin r, ((Φ i).image Subtype.val ∩ X).card ≤ ∑ _i : Fin r, (ℓ + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hΦsub : (Φ i).image Subtype.val ⊆ D.component t := by
      rw [← hunion]
      intro x hx
      obtain ⟨y, hyi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hyi⟩, rfl⟩
    exact claim_4_5 hD hpref hkℓ hwF ht (hΦ i) hΦsub
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : r * (ℓ + 1) ≤ (ℓ + 1) * f := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (ℓ + 1) hr
  exact le_trans (le_trans h1 h2) h3

/-- **Lemma 4.2 (Small Closure Lemma, explicit constant `8`)**: unconditional version with the
explicit constant `C = 8` from `bp22_lemma_3_7`. -/
theorem lemma_4_2_unconditional {V : Type*} [Fintype V] [DecidableEq V]
    {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (htw : TreewidthAtMost G VG k)
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (hw : D.WidthAtMost ℓ)
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) :
    ∃ X : Finset ℕ,
      IsKClosure G VG k (D.bags W_pref) X ∧
      IsCSmall D W_pref (8 * (ℓ + 1) ^ 4) X := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨F, hF, hopt, hfac⟩ := bp22_lemma_3_7 ℓ G VG (Fintype.card V) (D.reindex e)
    (D.reindex_isRootedTD hD e) (D.reindex_widthAtMost hw e)
  have hwF : EliminationForestWidthAtMost G VG F k := hopt k htw
  let W' := F.lcaClosure (liftSubset VG (D.bags W_pref))
  let X := W'.biUnion (inducedBag G VG F)
  have hWVG : D.bags W_pref ⊆ VG := fun v hv => by
    obtain ⟨t, _, hvt⟩ := (D.mem_bags_iff).mp hv; exact hD.1 t hvt
  have hclos : IsKClosure G VG k (D.bags W_pref) X := claim_4_4 hWVG hF hwF
  have hsmall : IsCSmall D W_pref (8 * (ℓ + 1) ^ 4) X := by
    refine ⟨hclos.1, fun t ht => ?_⟩
    obtain ⟨r, Φ, hr, hΦ, _, hunion⟩ := hfac (e t)
    rw [D.reindex_component e t] at hunion
    have hcard : (X ∩ D.component t).card ≤ (ℓ + 1) * (8 * (ℓ + 1) ^ 3) :=
      claim_4_6 hD hpref hkℓ hwF ht hr hΦ hunion
    have hpow : (ℓ + 1) * (8 * (ℓ + 1) ^ 3) = 8 * (ℓ + 1) ^ 4 := by
      rw [Nat.mul_left_comm, ← pow_succ']
    rwa [hpow] at hcard
  exact ⟨X, hclos, hsmall⟩

end MinorDecomp.Dyn
