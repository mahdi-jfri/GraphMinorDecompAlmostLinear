module

public import MinorDecomp.Dyn.Closure
import MinorDecomp.Wram.FastArithHook

/-!
# Elimination forests, factors, and the Dealternation Lemma (`[Dyn2023, §4.1]` / `[BP22, §3]`)

This file defines rooted forests, elimination forests, induced tree decompositions, and forest
and context factors. These are the objects of the **Dealternation Lemma**, which
`DealternationProof.lean` proves as `bp22_lemma_3_7`.

## Sources and exact numbering

* **`[Dyn2023]`**: T. Korhonen, K. Majewski, W. Nadara, M. Pilipczuk, M. Sokołowski,
  *Dynamic Treewidth*, `arXiv:2304.01744v1` (April 2023), Section 4.1:
  - **Definition 3** (`IsEliminationForest`): elimination forest `F` of `G`.
  - **Definition 4** (`inducedBag`): tree decomposition induced by `F`.
  - **Factors** (`IsForestFactor`, `IsContextFactor`, `IsFactor`).
  - **Lemma 4.3** (`lem:dealternation-lemma`): Dealternation Lemma.
* **`[BP22]`**: M. Bojańczyk, M. Pilipczuk, *Optimizing tree decompositions in MSO*,
  Logical Methods in Computer Science Vol. 18(1), 2022, paper 26 (`arXiv:1701.06937v5`,
  February 2022), Section 2 and Section 3:
  - Siblings: nodes with a common parent, or both roots.
  - Forest and context factors.
  - **Definition 3.4**: elimination forest.
  - **Claim 3.5**: induced tree decomposition (`inducedRootedTD`).
  - **Lemma 3.6** (`lem:sep-forest-opt-main`): optimum-width elimination forest.
  - **Lemma 3.7** (`lem:dealternation`): Dealternation Lemma (proved in Section 7).

## Main exports

* `RootedForest V` with `depth`, `Ancestor`, `rootOf`, `subtree`, `lcaOption`, `lcaClosure`.
* `RootedForest.IsForestFactor`, `RootedForest.IsContextFactor`, `RootedForest.IsFactor`.
* `IsEliminationForest`, `inducedBag`, `EliminationForestWidthAtMost`, `inducedRootedTD` (Claim 3.5).
* `RootedTD.reindex_adhesion` and `RootedTD.reindex_component`: adhesions and components after
  renaming the nodes of a decomposition.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Rooted forests (`[BP22, §2]` and `[Dyn2023, §4.1]`) -/

/-- A rooted forest on vertex type `V`: each node has either `none` (it is a root) or `some p`
(its parent), and iterating the parent map reaches `none` from every node. -/
structure RootedForest (V : Type*) where
  parent : V → Option V
  reaches_none : ∀ v : V, ∃ k : ℕ, (parentStep parent)^[k] (some v) = none

namespace RootedForest

variable {V : Type*}

/-- One step upward in the rooted forest `F`. -/
def step (F : RootedForest V) : Option V → Option V :=
  parentStep F.parent

lemma step_none (F : RootedForest V) : F.step none = none := rfl

lemma step_iterate_none (F : RootedForest V) : ∀ k : ℕ, F.step^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, F.step_none, F.step_iterate_none k]

/-- Steps to reach `none` from `v` (strictly positive since `F.step^[0] (some v) = some v ≠ none`). -/
noncomputable def stepsToNone (F : RootedForest V) (v : V) : ℕ :=
  Nat.find (F.reaches_none v)

lemma stepsToNone_pos (F : RootedForest V) (v : V) : 0 < F.stepsToNone v := by
  by_contra h
  have h0 : F.stepsToNone v = 0 := by omega
  have hspec := Nat.find_spec (F.reaches_none v)
  change F.step^[F.stepsToNone v] (some v) = none at hspec
  rw [h0] at hspec
  cases hspec

lemma step_stepsToNone (F : RootedForest V) (v : V) :
    F.step^[F.stepsToNone v] (some v) = none :=
  Nat.find_spec (F.reaches_none v)

lemma step_lt_stepsToNone_ne_none (F : RootedForest V) (v : V) {k : ℕ}
    (hk : k < F.stepsToNone v) : F.step^[k] (some v) ≠ none :=
  Nat.find_min (F.reaches_none v) hk

/-- The depth of `v` in `F`: `0` for roots, `depth p + 1` when `parent v = some p`. -/
noncomputable def depth (F : RootedForest V) (v : V) : ℕ :=
  F.stepsToNone v - 1

lemma depth_add_one (F : RootedForest V) (v : V) : F.depth v + 1 = F.stepsToNone v := by
  have := F.stepsToNone_pos v
  unfold depth
  omega

lemma stepsToNone_eq_of_parent (F : RootedForest V) {v p : V} (hp : F.parent v = some p) :
    F.stepsToNone v = F.stepsToNone p + 1 := by
  have hle : F.stepsToNone v ≤ F.stepsToNone p + 1 := by
    apply Nat.find_min'
    change F.step^[F.stepsToNone p + 1] (some v) = none
    rw [Function.iterate_succ_apply]
    change F.step^[F.stepsToNone p] (F.parent v) = none
    rw [hp]
    exact F.step_stepsToNone p
  have hge : F.stepsToNone p + 1 ≤ F.stepsToNone v := by
    have hpos := F.stepsToNone_pos v
    have hprev : F.step^[F.stepsToNone v - 1] (some p) = none := by
      have hspec := F.step_stepsToNone v
      rw [show F.stepsToNone v = (F.stepsToNone v - 1) + 1 by omega,
        Function.iterate_succ_apply] at hspec
      change F.step^[F.stepsToNone v - 1] (F.parent v) = none at hspec
      rwa [hp] at hspec
    have hmin : F.stepsToNone p ≤ F.stepsToNone v - 1 := Nat.find_min' (F.reaches_none p) hprev
    omega
  omega

lemma depth_eq_zero_iff (F : RootedForest V) {v : V} : F.depth v = 0 ↔ F.parent v = none := by
  constructor
  · intro hd
    have hs1 : F.stepsToNone v = 1 := by have := F.depth_add_one v; omega
    have hspec := F.step_stepsToNone v
    rw [hs1] at hspec
    exact hspec
  · intro hp
    have hsle : F.stepsToNone v ≤ 1 := Nat.find_min' (F.reaches_none v) hp
    have hpos := F.stepsToNone_pos v
    unfold depth
    omega

lemma depth_eq_succ_of_parent (F : RootedForest V) {v p : V} (hp : F.parent v = some p) :
    F.depth v = F.depth p + 1 := by
  have h1 := F.depth_add_one v
  have h2 := F.depth_add_one p
  have h3 := F.stepsToNone_eq_of_parent hp
  omega

lemma parent_ne_self (F : RootedForest V) (v : V) : F.parent v ≠ some v := by
  intro hp
  have := F.depth_eq_succ_of_parent hp
  omega

/-- Reflexive ancestor relation in `F`: `a` is an ancestor of `v` iff `a` is reached from `v` in
`k ≥ 0` parent steps. -/
def Ancestor (F : RootedForest V) (a v : V) : Prop :=
  ∃ k : ℕ, F.step^[k] (some v) = some a

lemma ancestor_refl (F : RootedForest V) (v : V) : F.Ancestor v v := ⟨0, rfl⟩

lemma ancestor_trans (F : RootedForest V) {a b c : V}
    (hab : F.Ancestor a b) (hbc : F.Ancestor b c) : F.Ancestor a c := by
  rcases hab with ⟨k₁, hk₁⟩
  rcases hbc with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, by rw [Function.iterate_add_apply, hk₂, hk₁]⟩

lemma ancestor_of_parent (F : RootedForest V) {v p : V} (hp : F.parent v = some p) :
    F.Ancestor p v :=
  ⟨1, hp⟩

lemma depth_add_of_step (F : RootedForest V) {v a : V} {k : ℕ}
    (hk : F.step^[k] (some v) = some a) : F.depth a + k = F.depth v := by
  induction k generalizing v with
  | zero => exact congrArg F.depth (Option.some.inj hk).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hk
    change F.step^[m] (F.parent v) = some a at hk
    cases hp : F.parent v with
    | none => rw [hp, F.step_iterate_none] at hk; cases hk
    | some p =>
      rw [hp] at hk
      have := ih hk
      have := F.depth_eq_succ_of_parent hp
      omega

lemma depth_le_of_ancestor (F : RootedForest V) {a v : V} (h : F.Ancestor a v) :
    F.depth a ≤ F.depth v := by
  rcases h with ⟨k, hk⟩
  have := F.depth_add_of_step hk
  omega

lemma ancestor_antisymm (F : RootedForest V) {a b : V}
    (hab : F.Ancestor a b) (hba : F.Ancestor b a) : a = b := by
  have hd1 := F.depth_le_of_ancestor hab
  have hd2 := F.depth_le_of_ancestor hba
  rcases hab with ⟨k, hk⟩
  have hadd := F.depth_add_of_step hk
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  exact (Option.some.inj hk).symm

lemma eq_of_ancestor_of_depth_eq (F : RootedForest V) {a v : V}
    (h : F.Ancestor a v) (hd : F.depth a = F.depth v) : a = v := by
  rcases h with ⟨k, hk⟩
  have hadd := F.depth_add_of_step hk
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  exact (Option.some.inj hk).symm

lemma ancestor_total (F : RootedForest V) {a b v : V}
    (ha : F.Ancestor a v) (hb : F.Ancestor b v) : F.Ancestor a b ∨ F.Ancestor b a := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  by_cases hle : ka ≤ kb
  · right
    refine ⟨kb - ka, ?_⟩
    rw [← hka, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hkb]
  · left
    refine ⟨ka - kb, ?_⟩
    rw [← hkb, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hka]

lemma ancestor_parent_of_ne (F : RootedForest V) {a v p : V}
    (ha : F.Ancestor a v) (hne : a ≠ v) (hp : F.parent v = some p) : F.Ancestor a p := by
  rcases ha with ⟨k, hk⟩
  cases k with
  | zero => exact absurd (Option.some.inj hk).symm hne
  | succ m =>
    rw [Function.iterate_succ_apply] at hk
    change F.step^[m] (F.parent v) = some a at hk
    rw [hp] at hk
    exact ⟨m, hk⟩

lemma ancestor_iff_eq_or_parent (F : RootedForest V) {a v : V} :
    F.Ancestor a v ↔ a = v ∨ ∃ p, F.parent v = some p ∧ F.Ancestor a p := by
  constructor
  · intro h
    by_cases hav : a = v
    · exact Or.inl hav
    · rcases h with ⟨k, hk⟩
      cases k with
      | zero => exact absurd (Option.some.inj hk).symm hav
      | succ m =>
        rw [Function.iterate_succ_apply] at hk
        change F.step^[m] (F.parent v) = some a at hk
        cases hp : F.parent v with
        | none => rw [hp, F.step_iterate_none] at hk; cases hk
        | some p => rw [hp] at hk; exact Or.inr ⟨p, rfl, m, hk⟩
  · rintro (rfl | ⟨p, hp, hap⟩)
    · exact F.ancestor_refl _
    · exact F.ancestor_trans hap (F.ancestor_of_parent hp)

/-- The unique root of the component tree of `F` containing `v`. -/
noncomputable def rootOf (F : RootedForest V) (v : V) : V :=
  Option.get (F.step^[F.depth v] (some v)) (by
    rw [Option.isSome_iff_ne_none]
    exact F.step_lt_stepsToNone_ne_none v (by have := F.depth_add_one v; omega))

lemma step_depth_eq_some_rootOf (F : RootedForest V) (v : V) :
    F.step^[F.depth v] (some v) = some (F.rootOf v) := by
  unfold rootOf
  exact (Option.some_get _).symm

lemma rootOf_ancestor (F : RootedForest V) (v : V) : F.Ancestor (F.rootOf v) v :=
  ⟨F.depth v, F.step_depth_eq_some_rootOf v⟩

lemma parent_rootOf (F : RootedForest V) (v : V) : F.parent (F.rootOf v) = none := by
  have h1 : F.step (some (F.rootOf v)) = none := by
    rw [← F.step_depth_eq_some_rootOf v, ← Function.iterate_succ_apply' F.step (F.depth v)]
    change F.step^[F.depth v + 1] (some v) = none
    rw [F.depth_add_one]
    exact F.step_stepsToNone v
  exact h1

lemma rootOf_eq_of_ancestor (F : RootedForest V) {a v : V} (h : F.Ancestor a v) :
    F.rootOf a = F.rootOf v := by
  have h1 : F.Ancestor (F.rootOf a) v := F.ancestor_trans (F.rootOf_ancestor a) h
  have h2 : F.Ancestor (F.rootOf v) v := F.rootOf_ancestor v
  rcases F.ancestor_total h1 h2 with h12 | h21
  · exact F.eq_of_ancestor_of_depth_eq h12
      (by rw [(F.depth_eq_zero_iff).mpr (F.parent_rootOf a),
        (F.depth_eq_zero_iff).mpr (F.parent_rootOf v)])
  · exact (F.eq_of_ancestor_of_depth_eq h21
      (by rw [(F.depth_eq_zero_iff).mpr (F.parent_rootOf v),
        (F.depth_eq_zero_iff).mpr (F.parent_rootOf a)])).symm

lemma rootOf_eq_iff_exists_common_ancestor (F : RootedForest V) {u v : V} :
    F.rootOf u = F.rootOf v ↔ ∃ a : V, F.Ancestor a u ∧ F.Ancestor a v := by
  constructor
  · intro h
    exact ⟨F.rootOf u, F.rootOf_ancestor u, h ▸ F.rootOf_ancestor v⟩
  · rintro ⟨a, hau, hav⟩
    rw [← F.rootOf_eq_of_ancestor hau, F.rootOf_eq_of_ancestor hav]

/-! ### Finite forest operations: subtrees, LCAs, and factors -/

section Finite

variable [Fintype V] [DecidableEq V]

/-- The tree factor (rooted subtree) of `F` rooted at `v`: all descendants of `v` in `F`. -/
noncomputable def subtree (F : RootedForest V) (v : V) : Finset V :=
  letI := Classical.decPred (fun u => F.Ancestor v u)
  Finset.univ.filter fun u => F.Ancestor v u

omit [DecidableEq V] in
lemma mem_subtree_iff (F : RootedForest V) {v u : V} :
    u ∈ F.subtree v ↔ F.Ancestor v u := by
  classical
  simp [subtree]

omit [DecidableEq V] in
lemma self_mem_subtree (F : RootedForest V) (v : V) : v ∈ F.subtree v :=
  (F.mem_subtree_iff).mpr (F.ancestor_refl v)

omit [DecidableEq V] in
lemma subtree_subset_of_ancestor (F : RootedForest V) {a b : V} (hab : F.Ancestor a b) :
    F.subtree b ⊆ F.subtree a := fun _ hu =>
  (F.mem_subtree_iff).mpr (F.ancestor_trans hab ((F.mem_subtree_iff).mp hu))

/-- Common ancestors of `u` and `v` in `F`. -/
noncomputable def commonAncestors (F : RootedForest V) (u v : V) : Finset V :=
  letI := Classical.decPred (fun a => F.Ancestor a u ∧ F.Ancestor a v)
  Finset.univ.filter fun a => F.Ancestor a u ∧ F.Ancestor a v

omit [DecidableEq V] in
lemma mem_commonAncestors_iff (F : RootedForest V) {u v a : V} :
    a ∈ F.commonAncestors u v ↔ F.Ancestor a u ∧ F.Ancestor a v := by
  classical
  simp [commonAncestors]

/-- Optional lowest common ancestor in `F`: `some a` (deepest common ancestor) when `u, v` lie in
the same tree of `F`, and `none` otherwise. -/
noncomputable def lcaOption (F : RootedForest V) (u v : V) : Option V :=
  if h : (F.commonAncestors u v).Nonempty then
    some (Classical.choose (Finset.exists_max_image (F.commonAncestors u v) F.depth h))
  else
    none

omit [DecidableEq V] in
lemma lcaOption_eq_some_iff (F : RootedForest V) {u v a : V} :
    F.lcaOption u v = some a ↔
      F.Ancestor a u ∧ F.Ancestor a v ∧
      ∀ b : V, F.Ancestor b u → F.Ancestor b v → F.Ancestor b a := by
  unfold lcaOption
  split_ifs with h
  · let m := Classical.choose (Finset.exists_max_image (F.commonAncestors u v) F.depth h)
    have hm_spec := Classical.choose_spec (Finset.exists_max_image (F.commonAncestors u v) F.depth h)
    have hm_anc : F.Ancestor m u ∧ F.Ancestor m v := (F.mem_commonAncestors_iff).mp hm_spec.1
    have hm_deep : ∀ b : V, F.Ancestor b u → F.Ancestor b v → F.Ancestor b m := by
      intro b hbu hbv
      have hle : F.depth b ≤ F.depth m := hm_spec.2 b ((F.mem_commonAncestors_iff).mpr ⟨hbu, hbv⟩)
      rcases F.ancestor_total hbu hm_anc.1 with hbm | hmb
      · exact hbm
      · have hle' := F.depth_le_of_ancestor hmb
        rw [F.eq_of_ancestor_of_depth_eq hmb (by omega)]
        exact F.ancestor_refl _
    constructor
    · intro hma
      have : m = a := Option.some.inj hma
      subst this
      exact ⟨hm_anc.1, hm_anc.2, hm_deep⟩
    · rintro ⟨hau, hav, hadeep⟩
      have h1 : F.Ancestor m a := hadeep m hm_anc.1 hm_anc.2
      have h2 : F.Ancestor a m := hm_deep a hau hav
      exact congrArg some (F.ancestor_antisymm h1 h2)
  · constructor
    · intro hnone; cases hnone
    · rintro ⟨hau, hav, _⟩
      exact absurd ⟨a, (F.mem_commonAncestors_iff).mpr ⟨hau, hav⟩⟩ h

omit [DecidableEq V] in
lemma lcaOption_eq_none_iff (F : RootedForest V) {u v : V} :
    F.lcaOption u v = none ↔ F.rootOf u ≠ F.rootOf v := by
  unfold lcaOption
  split_ifs with h
  · simp only [false_iff, not_not]
    obtain ⟨a, ha⟩ := h
    exact (F.rootOf_eq_iff_exists_common_ancestor).mpr ⟨a, (F.mem_commonAncestors_iff).mp ha⟩
  · simp only [true_iff]
    intro heq
    obtain ⟨a, hau, hav⟩ := (F.rootOf_eq_iff_exists_common_ancestor).mp heq
    exact h ⟨a, (F.mem_commonAncestors_iff).mpr ⟨hau, hav⟩⟩

/-- The LCA-closure of `W ⊆ V` in the forest `F`: all `lca(u, v)` for `u, v ∈ W` in the same
tree of `F`. -/
noncomputable def lcaClosure (F : RootedForest V) (W : Finset V) : Finset V :=
  letI := Classical.decPred (fun a : V => ∃ u ∈ W, ∃ v ∈ W, F.lcaOption u v = some a)
  Finset.univ.filter fun a => ∃ u ∈ W, ∃ v ∈ W, F.lcaOption u v = some a

omit [DecidableEq V] in
lemma mem_lcaClosure_iff (F : RootedForest V) {W : Finset V} {a : V} :
    a ∈ F.lcaClosure W ↔ ∃ u ∈ W, ∃ v ∈ W, F.lcaOption u v = some a := by
  classical
  simp [lcaClosure]

omit [DecidableEq V] in
lemma lcaOption_self (F : RootedForest V) (v : V) : F.lcaOption v v = some v :=
  (F.lcaOption_eq_some_iff).mpr ⟨F.ancestor_refl v, F.ancestor_refl v, fun _ h _ => h⟩

omit [DecidableEq V] in
lemma subset_lcaClosure (F : RootedForest V) (W : Finset V) : W ⊆ F.lcaClosure W := fun v hv =>
  (F.mem_lcaClosure_iff).mpr ⟨v, hv, v, hv, F.lcaOption_self v⟩

omit [DecidableEq V] in
lemma lcaOption_mem_lcaClosure (F : RootedForest V) {W : Finset V} {a b c : V}
    (ha : a ∈ F.lcaClosure W) (hb : b ∈ F.lcaClosure W) (hc : F.lcaOption a b = some c) :
    c ∈ F.lcaClosure W := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := (F.mem_lcaClosure_iff).mp ha
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := (F.mem_lcaClosure_iff).mp hb
  obtain ⟨hau₁, _, _⟩ := (F.lcaOption_eq_some_iff).mp hu
  obtain ⟨hbv₁, _, _⟩ := (F.lcaOption_eq_some_iff).mp hv
  obtain ⟨hca, hcb, hcmax⟩ := (F.lcaOption_eq_some_iff).mp hc
  have hcu₁ : F.Ancestor c u₁ := F.ancestor_trans hca hau₁
  have hcv₁ : F.Ancestor c v₁ := F.ancestor_trans hcb hbv₁
  -- Any common ancestor `d` of `u₁, v₁` is comparable with `a` (both anc `u₁`) and `b` (both anc `v₁`).
  -- Show `F.lcaOption u₁ v₁ = some c` unless `c = a` or `c = b`!
  by_cases hca_eq : c = a
  · exact hca_eq ▸ ha
  · by_cases hcb_eq : c = b
    · exact hcb_eq ▸ hb
    · refine (F.mem_lcaClosure_iff).mpr ⟨u₁, hu₁, v₁, hv₁, (F.lcaOption_eq_some_iff).mpr ⟨hcu₁, hcv₁, ?_⟩⟩
      intro d hdu₁ hdv₁
      have hda : F.Ancestor d a := by
        rcases F.ancestor_total hdu₁ hau₁ with h | h
        · exact h
        · exfalso
          have hab : F.Ancestor a b ∨ F.Ancestor b a := F.ancestor_total (F.ancestor_trans h hdv₁) hbv₁
          rcases hab with h1 | h2
          · exact hca_eq (F.ancestor_antisymm hca (hcmax a (F.ancestor_refl a) h1))
          · exact hcb_eq (F.ancestor_antisymm hcb (hcmax b h2 (F.ancestor_refl b)))
      have hdb : F.Ancestor d b := by
        rcases F.ancestor_total hdv₁ hbv₁ with h | h
        · exact h
        · exfalso
          have hab : F.Ancestor a b ∨ F.Ancestor b a := F.ancestor_total hau₁ (F.ancestor_trans h hdu₁)
          rcases hab with h1 | h2
          · exact hca_eq (F.ancestor_antisymm hca (hcmax a (F.ancestor_refl a) h1))
          · exact hcb_eq (F.ancestor_antisymm hcb (hcmax b h2 (F.ancestor_refl b)))
      exact hcmax d hda hdb

/-! ### Forest factors and context factors (`[BP22, §3]` and `[Dyn2023, §4.1]`) -/

/-- **Forest factor** (`[BP22, §3]`; `[Dyn2023, §4.1]`): a union of a nonempty set of rooted
subtrees of `F` whose roots are pairwise siblings (same `parent`, including all roots having
`parent = none`). -/
def IsForestFactor (F : RootedForest V) (Φ : Finset V) : Prop :=
  ∃ R : Finset V, R.Nonempty ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, F.parent r₁ = F.parent r₂) ∧
    Φ = R.biUnion F.subtree

/-- **Context factor** (`[BP22, §3]`; `[Dyn2023, §4.1]`): a set `F.subtree r \ Φ₂` where `Φ₂` is a
forest factor whose sibling roots `R` all have `r` as a strict ancestor. -/
def IsContextFactor (F : RootedForest V) (Φ : Finset V) : Prop :=
  ∃ (r : V) (R : Finset V), R.Nonempty ∧
    (∀ a ∈ R, ∀ b ∈ R, F.parent a = F.parent b) ∧
    (∀ a ∈ R, F.Ancestor r a ∧ r ≠ a) ∧
    Φ = F.subtree r \ R.biUnion F.subtree

/-- A **factor** of `F` is either a forest factor or a context factor (`[BP22, §3]`). -/
def IsFactor (F : RootedForest V) (Φ : Finset V) : Prop :=
  F.IsForestFactor Φ ∨ F.IsContextFactor Φ

/-- Every forest factor is downwards closed. -/
lemma isForestFactor_downwards_closed (F : RootedForest V) {Φ : Finset V}
    (hΦ : F.IsForestFactor Φ) {x y : V} (hx : x ∈ Φ) (hxy : F.Ancestor x y) : y ∈ Φ := by
  rcases hΦ with ⟨R, _, _, rfl⟩
  obtain ⟨r, hrR, hrx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨r, hrR,
    (F.mem_subtree_iff).mpr (F.ancestor_trans ((F.mem_subtree_iff).mp hrx) hxy)⟩

/-- Every context factor `Φ = subtree r \ R.biUnion subtree` has a unique common parent `s ∈ Φ`
of all its appendices `a ∈ R`, with `F.Ancestor r s` (`[BP22, §3]`; `[Dyn2023, §4.1]`). -/
lemma isContextFactor_common_parent (F : RootedForest V) {r : V} {R : Finset V}
    (hRne : R.Nonempty) (hsib : ∀ a ∈ R, ∀ b ∈ R, F.parent a = F.parent b)
    (hanc : ∀ a ∈ R, F.Ancestor r a ∧ r ≠ a) :
    ∃ s : V, s ∈ F.subtree r \ R.biUnion F.subtree ∧
      F.Ancestor r s ∧ ∀ a ∈ R, F.parent a = some s := by
  obtain ⟨a₀, ha₀⟩ := hRne
  obtain ⟨hra₀, hne₀⟩ := hanc a₀ ha₀
  cases hp : F.parent a₀ with
  | none =>
    exfalso
    have hd0 : F.depth a₀ = 0 := (F.depth_eq_zero_iff).mpr hp
    have hdr := F.depth_le_of_ancestor hra₀
    exact hne₀ (F.eq_of_ancestor_of_depth_eq hra₀ (by omega))
  | some s =>
    have hrs : F.Ancestor r s := F.ancestor_parent_of_ne hra₀ hne₀ hp
    have hall : ∀ a ∈ R, F.parent a = some s := fun a ha => (hsib a ha a₀ ha₀).trans hp
    refine ⟨s, Finset.mem_sdiff.mpr ⟨(F.mem_subtree_iff).mpr hrs, ?_⟩, hrs, hall⟩
    intro hsU
    obtain ⟨b, hbR, hbs⟩ := Finset.mem_biUnion.mp hsU
    have hsb : F.Ancestor s b := F.ancestor_of_parent (hall b hbR)
    have hsb_eq : s = b := F.ancestor_antisymm hsb ((F.mem_subtree_iff).mp hbs)
    have hpb := hall b hbR
    rw [← hsb_eq] at hpb
    exact F.parent_ne_self s hpb

end Finite

end RootedForest

/-! ## Elimination forests and induced tree decompositions (`[Dyn2023, Defs 3–4]`, `[BP22, §3]`) -/

/-- **Definition 3** (`[Dyn2023, §4.1]`) / **Definition 3.4** (`[BP22, §3]`):
an *elimination forest* of `(G, VG)` is a rooted forest `F` on vertex set `↥VG` such that every
edge of `G[VG]` connects an ancestor and a descendant in `F`. -/
def IsEliminationForest (G : SimpleGraph ℕ) (VG : Finset ℕ) (F : RootedForest ↥VG) : Prop :=
  ∀ u v : ↥VG, G.Adj u.1 v.1 → F.Ancestor u v ∨ F.Ancestor v u

/-- **Definition 4** (`[Dyn2023, §4.1]`) / **Claim 3.5** (`[BP22, §3]`):
the bag `bag_F(v)` of the tree decomposition induced by an elimination forest `F`, consisting of
`v` and every ancestor `a` of `v` in `F` adjacent in `G` to some descendant `d` of `v` in `F`. -/
noncomputable def inducedBag (G : SimpleGraph ℕ) (VG : Finset ℕ)
    (F : RootedForest ↥VG) (v : ↥VG) : Finset ℕ :=
  letI := Classical.decPred (fun a : ℕ => a = v.1 ∨
    ∃ (ha : a ∈ VG), F.Ancestor ⟨a, ha⟩ v ∧
      ∃ d : ↥VG, F.Ancestor v d ∧ G.Adj a d.1)
  VG.filter fun a => a = v.1 ∨
    ∃ (ha : a ∈ VG), F.Ancestor ⟨a, ha⟩ v ∧
      ∃ d : ↥VG, F.Ancestor v d ∧ G.Adj a d.1

lemma mem_inducedBag_iff {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} {v : ↥VG} {a : ℕ} :
    a ∈ inducedBag G VG F v ↔
      a = v.1 ∨ ∃ (ha : a ∈ VG), F.Ancestor ⟨a, ha⟩ v ∧
        ∃ d : ↥VG, F.Ancestor v d ∧ G.Adj a d.1 := by
  classical
  simp only [inducedBag, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | ⟨ha, _⟩
    · exact v.2
    · exact ha

lemma self_mem_inducedBag {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (F : RootedForest ↥VG) (v : ↥VG) : v.1 ∈ inducedBag G VG F v :=
  mem_inducedBag_iff.mpr (Or.inl rfl)

lemma inducedBag_subset_vg {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (F : RootedForest ↥VG) (v : ↥VG) : inducedBag G VG F v ⊆ VG := by
  intro a ha
  rcases mem_inducedBag_iff.mp ha with rfl | ⟨hVG, _⟩
  · exact v.2
  · exact hVG

lemma ancestor_of_mem_inducedBag {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} {v : ↥VG} {a : ℕ} (ha : a ∈ inducedBag G VG F v) :
    ∃ (haVG : a ∈ VG), F.Ancestor ⟨a, haVG⟩ v := by
  rcases mem_inducedBag_iff.mp ha with rfl | ⟨haVG, hanc, _⟩
  · exact ⟨v.2, F.ancestor_refl v⟩
  · exact ⟨haVG, hanc⟩

/-- The elimination forest `F` has width at most `k`: every induced bag has size at most `k + 1`
(`[Dyn2023, §4.1]`, `[BP22, §3]`). -/
def EliminationForestWidthAtMost (G : SimpleGraph ℕ) (VG : Finset ℕ)
    (F : RootedForest ↥VG) (k : ℕ) : Prop :=
  ∀ v : ↥VG, (inducedBag G VG F v).card ≤ k + 1

/-! ### Turning an elimination forest into a `RootedTD` (`[BP22, Claim 3.5]`) -/

/-- Turn a rooted forest `F` on `V` into a `RootedTree (Option V)` by attaching a fresh root
`none` above all roots of `F` (so roots of `F` have parent `some none` = the fresh root `none`). -/
def RootedForest.toRootedTree {V : Type*} (F : RootedForest V) : RootedTree (Option V) where
  root := none
  parent
    | none => none
    | some v => some (F.parent v)
  parent_root := rfl
  reaches_root := by
    intro o
    cases o with
    | none => exact ⟨0, rfl⟩
    | some v =>
      let par : Option V → Option (Option V) := fun y =>
        match y with | none => none | some u => some (F.parent u)
      have hiter : ∀ n (x : V), n ≤ F.stepsToNone x →
          (parentStep par)^[n] (some (some x)) = some (F.step^[n] (some x)) := by
        intro n
        induction n with
        | zero => intro x _; rfl
        | succ n ih =>
          intro x hle
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          change (parentStep par)^[n] (some (F.parent x)) = some (F.step^[n] (F.parent x))
          cases hp : F.parent x with
          | none =>
            have hs : F.stepsToNone x = 1 := by
              have h1 := F.depth_add_one x
              have h2 := (F.depth_eq_zero_iff).mpr hp
              omega
            have hn0 : n = 0 := by omega
            subst hn0
            rfl
          | some p =>
            have hsp : F.stepsToNone x = F.stepsToNone p + 1 := F.stepsToNone_eq_of_parent hp
            exact ih p (by omega)
      refine ⟨F.stepsToNone v, ?_⟩
      rw [hiter (F.stepsToNone v) v le_rfl, F.step_stepsToNone v]

lemma RootedForest.toRootedTree_ancestor_some_iff {V : Type*} (F : RootedForest V)
    {a b : V} : F.toRootedTree.Ancestor (some a) (some b) ↔ F.Ancestor a b := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero =>
      have : b = a := Option.some.inj (Option.some.inj hk)
      exact this ▸ F.ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change F.toRootedTree.step^[k] (some (F.parent b)) = some (some a) at hk
      cases hp : F.parent b with
      | none =>
        rw [hp] at hk
        cases k with
        | zero => cases hk
        | succ m =>
          rw [Function.iterate_succ_apply] at hk
          change F.toRootedTree.step^[m] none = some (some a) at hk
          rw [F.toRootedTree.step_iterate_none] at hk
          cases hk
      | some p =>
        rw [hp] at hk
        exact F.ancestor_trans (ih hk) (F.ancestor_of_parent hp)
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero =>
      have : b = a := Option.some.inj hk
      exact this ▸ F.toRootedTree.ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change F.step^[k] (F.parent b) = some a at hk
      cases hp : F.parent b with
      | none => rw [hp, F.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hp] at hk
        have hpar : F.toRootedTree.parent (some b) = some (some p) := by
          change some (F.parent b) = some (some p); rw [hp]
        exact F.toRootedTree.ancestor_trans (ih hk)
          (F.toRootedTree.ancestor_of_parent hpar)

/-- **Claim 3.5** (`[BP22, §3]`) / **Definition 4** (`[Dyn2023, §4.1]`):
the `RootedTD (Option ↥VG)` induced by an elimination forest `F`, placing `∅` at the dummy root
`none` and `inducedBag G VG F v` at `some v`. -/
noncomputable def inducedRootedTD (G : SimpleGraph ℕ) (VG : Finset ℕ)
    (F : RootedForest ↥VG) : RootedTD (Option ↥VG) where
  tree := F.toRootedTree
  bag
    | none => ∅
    | some v => inducedBag G VG F v

/-- `inducedRootedTD` is a valid `RootedTD` of `(G, VG)` whenever `F` is an elimination forest
of `(G, VG)` (`[BP22, Claim 3.5]`). -/
theorem inducedRootedTD_isRootedTD {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} (hF : IsEliminationForest G VG F) :
    (inducedRootedTD G VG F).IsRootedTD G VG := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | none => exact Finset.empty_subset _
    | some v => exact inducedBag_subset_vg F v
  · intro v hv
    exact ⟨some ⟨v, hv⟩, self_mem_inducedBag F ⟨v, hv⟩⟩
  · intro u hu v hv hadj
    rcases hF ⟨u, hu⟩ ⟨v, hv⟩ hadj with huv | hvu
    · refine ⟨some ⟨v, hv⟩, ?_, self_mem_inducedBag F ⟨v, hv⟩⟩
      exact mem_inducedBag_iff.mpr (Or.inr ⟨hu, huv, ⟨v, hv⟩, F.ancestor_refl _, hadj⟩)
    · refine ⟨some ⟨u, hu⟩, self_mem_inducedBag F ⟨u, hu⟩, ?_⟩
      exact mem_inducedBag_iff.mpr (Or.inr ⟨hv, hvu, ⟨u, hu⟩, F.ancestor_refl _, hadj.symm⟩)
  · intro a ha
    let S : Set (Option ↥VG) := {t | a ∈ (inducedRootedTD G VG F).bag t}
    have ha_mem : some ⟨a, ha⟩ ∈ S := self_mem_inducedBag F ⟨a, ha⟩
    -- Every `t ∈ S` is `some v` with `F.Ancestor ⟨a, ha⟩ v`, and every node on the path from `v`
    -- up to `⟨a, ha⟩` also lies in `S`!
    have hreach : ∀ t : {x : Option ↥VG // x ∈ S},
        ((inducedRootedTD G VG F).tree.toSimpleGraph.induce S).Reachable t ⟨some ⟨a, ha⟩, ha_mem⟩ := by
      rintro ⟨t, ht⟩
      cases t with
      | none => exact absurd ht (Finset.notMem_empty a)
      | some v =>
        rcases mem_inducedBag_iff.mp ht with hEq | ⟨haVG, hanc, d, hvd, hadj⟩
        · have hv_eq : v = ⟨a, ha⟩ := Subtype.ext hEq.symm
          subst hv_eq
          exact SimpleGraph.Reachable.refl _
        · have hanc' : F.Ancestor ⟨a, ha⟩ v := hanc
          rcases hanc' with ⟨k, hk⟩
          induction k generalizing v with
          | zero =>
            have hv_eq : v = ⟨a, ha⟩ := Option.some.inj hk
            subst hv_eq
            exact SimpleGraph.Reachable.refl _
          | succ m ih =>
            rw [Function.iterate_succ_apply] at hk
            change F.step^[m] (F.parent v) = some ⟨a, ha⟩ at hk
            cases hp : F.parent v with
            | none => rw [hp, F.step_iterate_none] at hk; cases hk
            | some p =>
              rw [hp] at hk
              have hpd : F.Ancestor p d := F.ancestor_trans (F.ancestor_of_parent hp) hvd
              have hp_mem : some p ∈ S :=
                mem_inducedBag_iff.mpr (Or.inr ⟨ha, ⟨m, hk⟩, d, hpd, hadj⟩)
              have hadj_vp : ((inducedRootedTD G VG F).tree.toSimpleGraph.induce S).Adj
                  ⟨some v, ht⟩ ⟨some p, hp_mem⟩ := by
                left
                change some (F.parent v) = some (some p)
                rw [hp]
              exact hadj_vp.reachable.trans (ih p hp_mem ⟨m, hk⟩ hpd hk)
    refine { preconnected := fun x y => (hreach x).trans (hreach y).symm,
             nonempty := ⟨⟨some ⟨a, ha⟩, ha_mem⟩⟩ }

/-- `inducedRootedTD` has width at most `k` iff `F` has width at most `k`. -/
lemma inducedRootedTD_widthAtMost {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {F : RootedForest ↥VG} {k : ℕ} (hw : EliminationForestWidthAtMost G VG F k) :
    (inducedRootedTD G VG F).WidthAtMost k := by
  intro t
  cases t with
  | none => simp [inducedRootedTD]
  | some v => exact hw v

/-! ## Renaming the nodes of a `RootedTD` -/

private lemma reindex_ancestor_iff {V V' : Type*} (D : RootedTD V) (e : V ≃ V') {a b : V} :
    (D.reindex e).tree.Ancestor (e a) (e b) ↔ D.tree.Ancestor a b := by
  have hstep : ∀ k (o : Option V),
      (D.reindex e).tree.step^[k] (o.map e) = (D.tree.step^[k] o).map e := by
    intro k
    induction k with
    | zero => intro o; rfl
    | succ k ih =>
      intro o
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : (D.reindex e).tree.step (o.map e) = (D.tree.step o).map e := by
        cases o with
        | none => rfl
        | some x => simp [RootedTree.step, parentStep, RootedTD.reindex]
      rw [h1, ih]
  constructor
  · rintro ⟨k, hk⟩
    have h := hstep k (some b)
    simp only [Option.map_some] at h
    rw [h] at hk
    cases hb : D.tree.step^[k] (some b) with
    | none => rw [hb] at hk; cases hk
    | some c =>
      rw [hb] at hk
      have : c = a := e.injective (Option.some.inj hk)
      exact ⟨k, this ▸ hb⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h := hstep k (some b)
    simp only [Option.map_some] at h
    rw [h, hk]
    rfl

lemma RootedTD.reindex_adhesion {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (D : RootedTD V) (e : V ≃ V') (t : V) :
    (D.reindex e).adhesion (e t) = D.adhesion t := by
  unfold RootedTD.adhesion
  change (match (D.tree.parent (e.symm (e t))).map e with
    | none => ∅
    | some p => D.bag (e.symm (e t)) ∩ D.bag (e.symm p)) = _
  rw [Equiv.symm_apply_apply]
  cases D.tree.parent t with
  | none => rfl
  | some p => simp

lemma RootedTD.reindex_component {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (D : RootedTD V) (e : V ≃ V') (t : V) :
    (D.reindex e).component (e t) = D.component t := by
  ext v
  rw [RootedTD.mem_component_iff, RootedTD.mem_component_iff, D.reindex_adhesion e t]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨s', hs'anc, hvs'⟩
    refine ⟨e.symm s', ?_, hvs'⟩
    have := (reindex_ancestor_iff D e (a := t) (b := e.symm s')).mp
      (by simpa [Equiv.apply_symm_apply] using hs'anc)
    exact this
  · rintro ⟨s, hsanc, hvs⟩
    exact ⟨e s, (reindex_ancestor_iff D e).mpr hsanc, by simpa [RootedTD.reindex] using hvs⟩

end MinorDecomp.Dyn
