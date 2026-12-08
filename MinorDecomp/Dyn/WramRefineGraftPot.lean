module

public import MinorDecomp.Dyn.WramRefineGraftLTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Constructive Grafting Correctness & Exact Lemma 5.23 Potential Bound (`WramRefineGraftPot`)

Proves that the **exact** deterministic binary tree decomposition `D'` produced by
`refGraftComponents` — grafting all connected components of `H - X` (both unblocked collected
components `C` and all isolated blockages `b ∈ B`, including any with `D.component b = ∅`)
onto their `refFindSubsetLeaf` leaves in `D_X` via `refGraftWeightedLTree` + `LTree.attachDirect` —
is a valid binary rooted TD of `(G, VG)` of width `≤ leanDynWidth k` and obeys the exact
potential drop inequality of Lemma 5.23 of `[Dyn2023]` with `leanRefinePotConst M k c`.

* **Section 1 (`RefGraftTDIso`):** Isomorphism between two `RootedTD`s preserves validity,
  binarity, width, heights, depths, and `tdPotential`.
* **Section 2 (`refGraft_rootedTDToBTree_props`):** Strengthens `rootedTDToBTree_props` to allow
  `D.bag v ⊆ g.rootBag` (needed for leaf-direct attachment when only one grafting unit has the
  interface `B`).
* **Section 3 (Grafting Units & Direct Lemma 5.16):** `RefGraftUnit`, `refGraftUnits`,
  `refGraftUnitIface`, `refGraftUnitHeight`, `refGraftUnitBTree`, and `refGraft_lemma_5_16_direct`.
* **Section 4 (`refGraft_lemma_5_23_of_treeOf`, `refGraft_lemma_5_23_attached`):** Full
  constructive validity, width, node-count bound (`kNew ≤ mX + (2 * B + 2) * |F| + 2`), and the
  exact Lemma 5.23 potential drop theorem for our deterministic grafted tree.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Rooted Tree Decomposition Isomorphism -/

section RefGraftTDIso

/-- An isomorphism between two rooted tree decompositions preserving root, parent, and bags. -/
structure RefGraftTDIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (D₁ : RootedTD V₁) (D₂ : RootedTD V₂) where
  equiv : V₁ ≃ V₂
  map_root : equiv D₁.tree.root = D₂.tree.root
  map_parent : ∀ x : V₁, D₂.tree.parent (equiv x) = (D₁.tree.parent x).map equiv
  map_bag : ∀ x : V₁, D₂.bag (equiv x) = D₁.bag x

namespace RefGraftTDIso

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
variable {D₁ : RootedTD V₁} {D₂ : RootedTD V₂}

lemma map_children (e : RefGraftTDIso D₁ D₂) (x : V₁) :
    D₂.tree.children (e.equiv x) = (D₁.tree.children x).image e.equiv := by
  ext y
  rw [D₂.tree.mem_children_iff, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨e.equiv.symm y, ?_, e.equiv.apply_symm_apply y⟩
    rw [D₁.tree.mem_children_iff]
    have h1 := e.map_parent (e.equiv.symm y)
    rw [e.equiv.apply_symm_apply y, hy] at h1
    cases hp : D₁.tree.parent (e.equiv.symm y) with
    | none => rw [hp] at h1; cases h1
    | some p =>
      rw [hp] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      exact congrArg some (e.equiv.injective h1.symm)
  · rintro ⟨c, hc, rfl⟩
    rw [e.map_parent, (D₁.tree.mem_children_iff).mp hc]; rfl

lemma map_height (e : RefGraftTDIso D₁ D₂) (x : V₁) :
    D₂.tree.height (e.equiv x) = D₁.tree.height x := by
  suffices h : ∀ n : ℕ, ∀ u : V₁, D₁.tree.height u ≤ n → D₂.tree.height (e.equiv u) = D₁.tree.height u from
    h (D₁.tree.height x) x le_rfl
  intro n; induction n with
  | zero => intro u hu; have := D₁.tree.one_le_height u; wr_omega
  | succ n ih =>
    intro u hu
    by_cases hch : (D₁.tree.children u).Nonempty
    · have hch2 : (D₂.tree.children (e.equiv u)).Nonempty := by
        rw [e.map_children]; exact hch.image e.equiv
      rw [D₁.tree.height_eq_succ_sup_children hch] at hu ⊢
      rw [D₂.tree.height_eq_succ_sup_children hch2, e.map_children, Finset.sup_image]
      congr 1
      refine Finset.sup_congr rfl fun c hc => ?_
      have hle : D₁.tree.height c ≤ n := by
        have := Finset.le_sup (f := D₁.tree.height) hc; wr_omega
      exact ih c hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      have hch2 : D₂.tree.children (e.equiv u) = ∅ := by rw [e.map_children, hch]; simp
      rw [D₁.tree.height_leaf hch, D₂.tree.height_leaf hch2]

lemma isBinary_iff (e : RefGraftTDIso D₁ D₂) :
    D₁.tree.IsBinary ↔ D₂.tree.IsBinary := by
  constructor
  · intro h y
    have h1 := h (e.equiv.symm y)
    rw [← e.equiv.apply_symm_apply y, e.map_children, Finset.card_image_of_injective _ e.equiv.injective]
    exact h1
  · intro h x
    have h1 := h (e.equiv x)
    rw [e.map_children, Finset.card_image_of_injective _ e.equiv.injective] at h1
    exact h1

lemma widthAtMost_iff (e : RefGraftTDIso D₁ D₂) (ℓ : ℕ) :
    D₁.WidthAtMost ℓ ↔ D₂.WidthAtMost ℓ := by
  constructor
  · intro h y; have := h (e.equiv.symm y); rwa [← e.map_bag, e.equiv.apply_symm_apply] at this
  · intro h x; have := h (e.equiv x); rwa [e.map_bag] at this

lemma map_adj_iff (e : RefGraftTDIso D₁ D₂) {a b : V₁} :
    D₂.tree.toSimpleGraph.Adj (e.equiv a) (e.equiv b) ↔ D₁.tree.toSimpleGraph.Adj a b := by
  simp only [RootedTree.toSimpleGraph, e.map_parent]
  constructor
  · rintro (h | h)
    · left; cases hp : D₁.tree.parent a with
      | none => rw [hp] at h; cases h
      | some p => rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; exact congrArg some (e.equiv.injective h)
    · right; cases hp : D₁.tree.parent b with
      | none => rw [hp] at h; cases h
      | some p => rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; exact congrArg some (e.equiv.injective h)
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; rw [h]; rfl

lemma isRootedTD_iff (e : RefGraftTDIso D₁ D₂) {G : SimpleGraph ℕ} {VG : Finset ℕ} :
    D₁.IsRootedTD G VG ↔ D₂.IsRootedTD G VG := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun y => by rw [← e.equiv.apply_symm_apply y, e.map_bag]; exact h1 _,
      fun v hv => by obtain ⟨x, hx⟩ := h2 v hv; exact ⟨e.equiv x, by rw [e.map_bag]; exact hx⟩,
      fun u hu v hv huv => by
        obtain ⟨x, hux, hvx⟩ := h3 u hu v hv huv
        exact ⟨e.equiv x, by rw [e.map_bag]; exact hux, by rw [e.map_bag]; exact hvx⟩,
      fun v hv => ?_⟩
    have hc := h4 v hv
    let hom : D₁.tree.toSimpleGraph.induce {t | v ∈ D₁.bag t} →g
        D₂.tree.toSimpleGraph.induce {t | v ∈ D₂.bag t} :=
      { toFun := fun x => ⟨e.equiv x.1, by change v ∈ D₂.bag (e.equiv x.1); rw [e.map_bag]; exact x.2⟩
        map_rel' := @fun a b hab => e.map_adj_iff.mpr hab }
    refine { preconnected := fun a b => ?_, nonempty := ⟨hom hc.nonempty.some⟩ }
    have ha' : v ∈ D₁.bag (e.equiv.symm a.1) := by
      have h := a.2; change v ∈ D₂.bag a.1 at h
      rw [← e.equiv.apply_symm_apply a.1, e.map_bag] at h; exact h
    have hb' : v ∈ D₁.bag (e.equiv.symm b.1) := by
      have h := b.2; change v ∈ D₂.bag b.1 at h
      rw [← e.equiv.apply_symm_apply b.1, e.map_bag] at h; exact h
    obtain ⟨p⟩ := hc.preconnected ⟨e.equiv.symm a.1, ha'⟩ ⟨e.equiv.symm b.1, hb'⟩
    have ha_eq : hom ⟨e.equiv.symm a.1, ha'⟩ = a := Subtype.ext (e.equiv.apply_symm_apply a.1)
    have hb_eq : hom ⟨e.equiv.symm b.1, hb'⟩ = b := Subtype.ext (e.equiv.apply_symm_apply b.1)
    exact ha_eq ▸ hb_eq ▸ ⟨p.map hom⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x => by rw [← e.map_bag]; exact h1 _,
      fun v hv => by obtain ⟨y, hy⟩ := h2 v hv; exact ⟨e.equiv.symm y, by rw [← e.map_bag, e.equiv.apply_symm_apply]; exact hy⟩,
      fun u hu v hv huv => by
        obtain ⟨y, huy, hvy⟩ := h3 u hu v hv huv
        exact ⟨e.equiv.symm y, by rw [← e.map_bag, e.equiv.apply_symm_apply]; exact huy,
          by rw [← e.map_bag, e.equiv.apply_symm_apply]; exact hvy⟩,
      fun v hv => ?_⟩
    have hc := h4 v hv
    let hom : D₂.tree.toSimpleGraph.induce {t | v ∈ D₂.bag t} →g
        D₁.tree.toSimpleGraph.induce {t | v ∈ D₁.bag t} :=
      { toFun := fun y => ⟨e.equiv.symm y.1, by
          change v ∈ D₁.bag (e.equiv.symm y.1)
          have hy := y.2; change v ∈ D₂.bag y.1 at hy
          rw [← e.equiv.apply_symm_apply y.1, e.map_bag] at hy; exact hy⟩
        map_rel' := @fun a b hab => by
          change D₁.tree.toSimpleGraph.Adj (e.equiv.symm a.1) (e.equiv.symm b.1)
          rw [← e.map_adj_iff, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply]; exact hab }
    refine { preconnected := fun a b => ?_, nonempty := ⟨hom hc.nonempty.some⟩ }
    have ha' : v ∈ D₂.bag (e.equiv a.1) := by rw [e.map_bag]; exact a.2
    have hb' : v ∈ D₂.bag (e.equiv b.1) := by rw [e.map_bag]; exact b.2
    obtain ⟨p⟩ := hc.preconnected ⟨e.equiv a.1, ha'⟩ ⟨e.equiv b.1, hb'⟩
    have ha_eq : hom ⟨e.equiv a.1, ha'⟩ = a := Subtype.ext (e.equiv.symm_apply_apply a.1)
    have hb_eq : hom ⟨e.equiv b.1, hb'⟩ = b := Subtype.ext (e.equiv.symm_apply_apply b.1)
    exact ha_eq ▸ hb_eq ▸ ⟨p.map hom⟩

lemma tdPotential_eq (e : RefGraftTDIso D₁ D₂) (ℓ : ℕ) :
    tdPotential ℓ D₁ = tdPotential ℓ D₂ := by
  simp only [tdPotential, setPotential, nodePotential]
  conv_rhs => rw [← Equiv.sum_comp e.equiv]
  refine Finset.sum_congr rfl fun x _ => by rw [e.map_bag, e.map_height]

end RefGraftTDIso

end RefGraftTDIso

/-! ## Section 2: `rootedTDToBTree` with `D.bag v ⊆ g.rootBag` -/

section RefGraftRootedTDToBTreeSup

private lemma exists_child_anc_of_strict_rg {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {a b : V} (hab : T.Ancestor a b) (hne : a ≠ b) :
    ∃ c ∈ T.children a, T.Ancestor c b := by
  suffices h : ∀ d : ℕ, ∀ x : V, T.depth x ≤ d → T.Ancestor a x → a ≠ x →
      ∃ c ∈ T.children a, T.Ancestor c x from h (T.depth b) b le_rfl hab hne
  intro d; induction d with
  | zero =>
    intro x hdx hax hne'
    have hxr := (T.depth_eq_zero_iff).mp (Nat.le_zero.mp hdx)
    exact absurd (T.ancestor_antisymm hax (hxr ▸ T.root_ancestor a)) hne'
  | succ d ih =>
    intro x hdx hax hne'
    cases hpx : T.parent x with
    | none =>
      exact absurd (T.ancestor_antisymm hax (T.parent_eq_none_iff.mp hpx ▸ T.root_ancestor a)) hne'
    | some p =>
      by_cases hpa : p = a
      · exact ⟨x, (T.mem_children_iff).mpr (hpa ▸ hpx), T.ancestor_refl x⟩
      · have hdp := T.depth_eq_succ_of_parent hpx
        obtain ⟨c, hc, hcp⟩ := ih p (by wr_omega) (T.ancestor_parent_of_ne hax hne' hpx) (Ne.symm hpa)
        exact ⟨c, hc, T.ancestor_trans hcp (T.ancestor_of_parent hpx)⟩

/-- Generalization of `rootedTDToBTree_props` allowing `D.bag v ⊆ g.rootBag` (instead of equality)
so that single-component interfaces attach directly without an extra unary wrapper. -/
theorem refGraft_rootedTDToBTree_props {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph ℕ} {VH : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD H VH)
    (hbin : D.tree.IsBinary) (graft : V → Option BTree)
    (hg_leaf : ∀ v g, graft v = some g → D.tree.children v = ∅)
    (hg_conn : ∀ v g, graft v = some g → g.ConnectedBags)
    (hg_root : ∀ v g, graft v = some g → D.bag v ⊆ g.rootBag)
    (hg_inter_VH : ∀ v g, graft v = some g → ∀ x, x ∈ VH → x ∈ g.allVerts → x ∈ D.bag v)
    (hg_disj : ∀ v₁ g₁ v₂ g₂, graft v₁ = some g₁ → graft v₂ = some g₂ → v₁ ≠ v₂ →
      ∀ x, x ∈ g₁.allVerts → x ∈ g₂.allVerts → x ∈ VH)
    (u : V) :
    let t := rootedTDToBTree D hbin graft u
    (∀ x, x ∈ t.allVerts ↔ x ∈ D.bags (D.tree.subtree u) ∨
      ∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ x ∈ g.allVerts) ∧
    t.ConnectedBags ∧
    (∀ P : Finset ℕ → Prop, (∀ v ∈ D.tree.subtree u, P (D.bag v)) →
      (∀ v ∈ D.tree.subtree u, ∀ g, graft v = some g → g.AllBags P) → t.AllBags P) ∧
    (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, P (D.bag v)) → t.ExistsBag P) ∧
    (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ g.ExistsBag P) → t.ExistsBag P) ∧
    t.height ≤ D.tree.height u +
      (D.tree.subtree u).sup (fun v => match graft v with | none => 0 | some g => g.height) ∧
    (∀ ℓ : ℕ, t.potential ℓ =
      (∑ v ∈ D.tree.subtree u, gFun ℓ (D.bag v).card * (rootedTDToBTree D hbin graft v).height) +
      ∑ v ∈ D.tree.subtree u, match graft v with | none => 0 | some g => g.potential ℓ) := by
  -- Wrap every `some g` in `BTree.unary (D.bag v) g`? Even simpler: prove `ConnectedBags` directly,
  -- and note all other 6 properties are IDENTICAL to `rootedTDToBTree_props` (via a dummy graft? No,
  -- height/potential depend on `g` directly, so prove the clean 1-pass strong induction on `D.tree.height u`!).
  suffices hsuf : ∀ n : ℕ, ∀ u : V, D.tree.height u ≤ n →
      let t := rootedTDToBTree D hbin graft u
      (∀ x, x ∈ t.allVerts ↔ x ∈ D.bags (D.tree.subtree u) ∨
        ∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ x ∈ g.allVerts) ∧
      t.ConnectedBags ∧
      (∀ P : Finset ℕ → Prop, (∀ v ∈ D.tree.subtree u, P (D.bag v)) →
        (∀ v ∈ D.tree.subtree u, ∀ g, graft v = some g → g.AllBags P) → t.AllBags P) ∧
      (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, P (D.bag v)) → t.ExistsBag P) ∧
      (∀ P : Finset ℕ → Prop, (∃ v ∈ D.tree.subtree u, ∃ g, graft v = some g ∧ g.ExistsBag P) → t.ExistsBag P) ∧
      t.height ≤ D.tree.height u +
        (D.tree.subtree u).sup (fun v => match graft v with | none => 0 | some g => g.height) ∧
      (∀ ℓ : ℕ, t.potential ℓ =
        (∑ v ∈ D.tree.subtree u, gFun ℓ (D.bag v).card * (rootedTDToBTree D hbin graft v).height) +
        ∑ v ∈ D.tree.subtree u, match graft v with | none => 0 | some g => g.potential ℓ) from
    hsuf (D.tree.height u) u le_rfl
  intro n; induction n with
  | zero => intro u hu; have := D.tree.one_le_height u; wr_omega
  | succ n ih =>
    intro u hu
    have hbag_child : ∀ {c : V}, D.tree.parent c = some u →
        ∀ x, x ∈ D.bag u → x ∈ D.bags (D.tree.subtree c) → x ∈ D.bag c := by
      intro c hpc x hxu hxc
      obtain ⟨w, hw, hxw⟩ := (D.mem_bags_iff).mp hxc
      have hnot : ¬ D.tree.Ancestor c u := fun h => by
        have := D.tree.depth_le_of_ancestor h; have := D.tree.depth_eq_succ_of_parent hpc; wr_omega
      exact D.mem_bag_of_ancestor_between hD hxw hxu ((D.tree.mem_subtree_iff).mp hw) hnot
    have hbag_graft : ∀ {c : V}, D.tree.parent c = some u →
        ∀ x, x ∈ D.bag u → ∀ v ∈ D.tree.subtree c, ∀ g, graft v = some g → x ∈ g.allVerts → x ∈ D.bag c := by
      intro c hpc x hxu v hv g hg hxg
      have hxv : x ∈ D.bag v := hg_inter_VH v g hg x (hD.1 u hxu) hxg
      exact hbag_child hpc x hxu ((D.mem_bags_iff).mpr ⟨v, hv, hxv⟩)
    by_cases h0 : D.tree.children u = ∅
    · have hsub_u : D.tree.subtree u = {u} := by
        ext v; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · intro huv; by_contra hne
          obtain ⟨c, hc, _⟩ := exists_child_anc_of_strict_rg D.tree huv (Ne.symm hne)
          rw [h0] at hc; exact Finset.notMem_empty _ hc
        · rintro rfl; exact D.tree.ancestor_refl v
      have hhu : D.tree.height u = 1 := D.tree.height_leaf h0
      have hdef : rootedTDToBTree D hbin graft u =
          match graft u with | none => BTree.leaf (D.bag u) | some g => BTree.unary (D.bag u) g := by
        conv_lhs => rw [rootedTDToBTree.eq_def]
        simp only [h0, ↓reduceDIte]
        rfl
      cases hgu : graft u with
      | none =>
        have hdef' : rootedTDToBTree D hbin graft u = BTree.leaf (D.bag u) := by rw [hdef, hgu]
        refine ⟨fun x => ?_, ?_, fun P h1' _ => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef', hsub_u]; simp [BTree.allVerts, RootedTD.bags, hgu]
        · rw [hdef']; trivial
        · rw [hdef']; exact h1' u (D.tree.self_mem_subtree u)
        · rw [hdef']; obtain ⟨v, hv, hPv⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; exact hv ▸ hPv
        · obtain ⟨v, hv, g, hg, _⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; rw [hv, hgu] at hg; cases hg
        · rw [hdef', hhu]; simp [BTree.height]
        · rw [hdef', hsub_u, Finset.sum_singleton, Finset.sum_singleton, hgu, hdef']
          simp [BTree.potential, BTree.height]
      | some g =>
        have hdef' : rootedTDToBTree D hbin graft u = BTree.unary (D.bag u) g := by rw [hdef, hgu]
        refine ⟨fun x => ?_, ?_, fun P h1' h2' => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef', hsub_u]; simp [BTree.allVerts, RootedTD.bags, hgu]
        · rw [hdef']; exact ⟨hg_conn u g hgu, fun x hxu _ => hg_root u g hgu hxu⟩
        · rw [hdef']; exact ⟨h1' u (D.tree.self_mem_subtree u), h2' u (D.tree.self_mem_subtree u) g hgu⟩
        · rw [hdef']; obtain ⟨v, hv, hPv⟩ := hP; rw [hsub_u, Finset.mem_singleton] at hv; exact Or.inl (hv ▸ hPv)
        · rw [hdef']; obtain ⟨v, hv, g', hg', hP'⟩ := hP
          rw [hsub_u, Finset.mem_singleton] at hv; rw [hv, hgu] at hg'; exact Or.inr ((Option.some.inj hg') ▸ hP')
        · rw [hdef', hhu, hsub_u, Finset.sup_singleton, hgu]; simp [BTree.height]
        · rw [hdef', hsub_u, Finset.sum_singleton, Finset.sum_singleton, hgu, hdef']
          simp [BTree.potential, BTree.height]
    · by_cases h1 : ∃ c, D.tree.children u = {c}
      · wr_set c := h1.choose
        have hc_eq : D.tree.children u = {c} := h1.choose_spec
        have hc_mem : c ∈ D.tree.children u := hc_eq ▸ Finset.mem_singleton_self c
        have hpc : D.tree.parent c = some u := (D.tree.mem_children_iff).mp hc_mem
        have hhu : D.tree.height u = 1 + D.tree.height c := by
          rw [D.tree.height_eq_succ_sup_children ⟨c, hc_mem⟩, hc_eq, Finset.sup_singleton]
        have hgu_none : graft u = none := by
          cases hg : graft u with
          | none => rfl
          | some g => exfalso; exact h0 (hg_leaf u g hg)
        have hsub_u : D.tree.subtree u = insert u (D.tree.subtree c) := by
          ext v; simp only [RootedTree.mem_subtree_iff, Finset.mem_insert]
          constructor
          · intro huv
            by_cases hvu : v = u
            · exact Or.inl hvu
            · right; obtain ⟨c', hc', hc'v⟩ := exists_child_anc_of_strict_rg D.tree huv (Ne.symm hvu)
              rw [hc_eq, Finset.mem_singleton] at hc'; exact hc' ▸ hc'v
          · rintro (rfl | hcv)
            · exact D.tree.ancestor_refl v
            · exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc) hcv
        have hu_not_c : u ∉ D.tree.subtree c := fun hm => by
          have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp hm)
          have := D.tree.depth_eq_succ_of_parent hpc; wr_omega
        have hdef : rootedTDToBTree D hbin graft u =
            BTree.unary (D.bag u) (rootedTDToBTree D hbin graft c) := by
          conv_lhs => rw [rootedTDToBTree.eq_def]
          simp only [h0, h1, ↓reduceDIte]
          rfl
        have ihc := ih c (by wr_omega)
        refine ⟨fun x => ?_, ?_, fun P h1' h2' => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef]; simp only [BTree.allVerts, Finset.mem_union, ihc.1, hsub_u, Finset.mem_insert, RootedTD.mem_bags_iff]
          constructor
          · rintro (hxu | ⟨v, hv, hxv⟩ | ⟨v, hv, g, hg, hxg⟩)
            · exact Or.inl ⟨u, Or.inl rfl, hxu⟩
            · exact Or.inl ⟨v, Or.inr hv, hxv⟩
            · exact Or.inr ⟨v, Or.inr hv, g, hg, hxg⟩
          · rintro (⟨v, rfl | hv, hxv⟩ | ⟨v, rfl | hv, g, hg, hxg⟩)
            · exact Or.inl hxv
            · exact Or.inr (Or.inl ⟨v, hv, hxv⟩)
            · rw [hgu_none] at hg; cases hg
            · exact Or.inr (Or.inr ⟨v, hv, g, hg, hxg⟩)
        · rw [hdef]; refine ⟨ihc.2.1, fun x hxu hxc => ?_⟩
          rw [rootedTDToBTree_rootBag]
          rcases (ihc.1 x).mp hxc with h1' | ⟨v, hv, g, hg, hxg⟩
          · exact hbag_child hpc x hxu h1'
          · exact hbag_graft hpc x hxu v hv g hg hxg
        · rw [hdef]
          refine ⟨h1' u (D.tree.self_mem_subtree u), ihc.2.2.1 P
            (fun v hv => h1' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem hv))
            (fun v hv g hg => h2' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem hv) g hg)⟩
        · rw [hdef]; obtain ⟨v, hv, hPv⟩ := hP
          rw [hsub_u, Finset.mem_insert] at hv
          rcases hv with rfl | hvc
          · exact Or.inl hPv
          · exact Or.inr (ihc.2.2.2.1 P ⟨v, hvc, hPv⟩)
        · rw [hdef]; obtain ⟨v, hv, g, hg, hPv⟩ := hP
          rw [hsub_u, Finset.mem_insert] at hv
          rcases hv with rfl | hvc
          · rw [hgu_none] at hg; cases hg
          · exact Or.inr (ihc.2.2.2.2.1 P ⟨v, hvc, g, hg, hPv⟩)
        · rw [hdef, hhu, hsub_u, Finset.sup_insert, hgu_none]
          simp only [BTree.height, zero_le, sup_of_le_right]; have := ihc.2.2.2.2.2.1; wr_omega
        · rw [hdef, hsub_u, Finset.sum_insert hu_not_c, Finset.sum_insert hu_not_c, hgu_none, zero_add]
          simp only [BTree.potential, ihc.2.2.2.2.2.2 ℓ]
          rw [hdef]; simp only [BTree.height]; wr_omega
      · have h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ D.tree.children u = {c₁, c₂} := by
          have hc := hbin u
          rcases Nat.le_iff_lt_or_eq.mp hc with hlt | heq2
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hz | ho
            · exact absurd (Finset.card_eq_zero.mp (by wr_omega)) h0
            · exact absurd (Finset.card_eq_one.mp ho) h1
          · exact Finset.card_eq_two.mp heq2
        wr_set c₁ := h2.choose
        wr_set c₂ := h2.choose_spec.choose
        have hcne : c₁ ≠ c₂ := h2.choose_spec.choose_spec.1
        have hceq : D.tree.children u = {c₁, c₂} := h2.choose_spec.choose_spec.2
        have hc1_mem : c₁ ∈ D.tree.children u := hceq ▸ Finset.mem_insert_self _ _
        have hc2_mem : c₂ ∈ D.tree.children u := hceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hpc1 : D.tree.parent c₁ = some u := (D.tree.mem_children_iff).mp hc1_mem
        have hpc2 : D.tree.parent c₂ = some u := (D.tree.mem_children_iff).mp hc2_mem
        have hhu : D.tree.height u = 1 + max (D.tree.height c₁) (D.tree.height c₂) := by
          rw [D.tree.height_eq_succ_sup_children ⟨c₁, hc1_mem⟩, hceq, Finset.sup_insert, Finset.sup_singleton]
        have hgu_none : graft u = none := by
          cases hg : graft u with
          | none => rfl
          | some g => exfalso; exact h0 (hg_leaf u g hg)
        have hsub_u : D.tree.subtree u = insert u (D.tree.subtree c₁ ∪ D.tree.subtree c₂) := by
          ext v; simp only [RootedTree.mem_subtree_iff, Finset.mem_insert, Finset.mem_union]
          constructor
          · intro huv
            by_cases hvu : v = u
            · exact Or.inl hvu
            · right; obtain ⟨c', hc', hc'v⟩ := exists_child_anc_of_strict_rg D.tree huv (Ne.symm hvu)
              rw [hceq, Finset.mem_insert, Finset.mem_singleton] at hc'
              rcases hc' with rfl | rfl; exact Or.inl hc'v; exact Or.inr hc'v
          · rintro (rfl | h1' | h2')
            · exact D.tree.ancestor_refl v
            · exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) h1'
            · exact D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) h2'
        have hdisj_c : Disjoint (D.tree.subtree c₁) (D.tree.subtree c₂) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 => by
            have ha1 := (D.tree.mem_subtree_iff).mp hv1
            have ha2 := (D.tree.mem_subtree_iff).mp hv2
            have hd1 := D.tree.depth_eq_succ_of_parent hpc1
            have hd2 := D.tree.depth_eq_succ_of_parent hpc2
            rcases D.tree.ancestor_total ha1 ha2 with h | h
            · exact hcne (D.tree.eq_of_ancestor_of_depth_eq h (by wr_omega))
            · exact hcne (D.tree.eq_of_ancestor_of_depth_eq h (by wr_omega)).symm
        have hu_not_union : u ∉ D.tree.subtree c₁ ∪ D.tree.subtree c₂ := fun hm => by
          rcases Finset.mem_union.mp hm with h1' | h2'
          · have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp h1')
            have := D.tree.depth_eq_succ_of_parent hpc1; wr_omega
          · have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp h2')
            have := D.tree.depth_eq_succ_of_parent hpc2; wr_omega
        have hinter12 : ∀ x, x ∈ D.bags (D.tree.subtree c₁) → x ∈ D.bags (D.tree.subtree c₂) → x ∈ D.bag u := by
          intro x hx1 hx2
          obtain ⟨w₁, hw₁, hxw1⟩ := (D.mem_bags_iff).mp hx1
          obtain ⟨w₂, hw₂, hxw2⟩ := (D.mem_bags_iff).mp hx2
          have hlca : D.tree.lca w₁ w₂ = u := by
            apply D.tree.ancestor_antisymm
            · by_contra hnot
              have hanc_u : D.tree.Ancestor u (D.tree.lca w₁ w₂) := (D.tree.ancestor_lca_iff).mpr
                ⟨D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) ((D.tree.mem_subtree_iff).mp hw₁),
                 D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) ((D.tree.mem_subtree_iff).mp hw₂)⟩
              obtain ⟨c', hc', hc'l⟩ := exists_child_anc_of_strict_rg D.tree hanc_u (fun h => hnot (h ▸ D.tree.ancestor_refl u))
              rw [hceq, Finset.mem_insert, Finset.mem_singleton] at hc'
              rcases hc' with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj_c ((D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans hc'l (D.tree.lca_ancestor_right w₁ w₂))) hw₂
              · exact Finset.disjoint_left.mp hdisj_c hw₁ ((D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans hc'l (D.tree.lca_ancestor_left w₁ w₂)))
            · exact (D.tree.ancestor_lca_iff).mpr
                ⟨D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc1) ((D.tree.mem_subtree_iff).mp hw₁),
                 D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc2) ((D.tree.mem_subtree_iff).mp hw₂)⟩
          exact hlca ▸ D.mem_bag_lca hD hxw1 hxw2
        have hdef : rootedTDToBTree D hbin graft u =
            BTree.binary (D.bag u) (rootedTDToBTree D hbin graft c₁) (rootedTDToBTree D hbin graft c₂) := by
          rw [rootedTDToBTree.eq_def]; simp only [h0, h1, ↓reduceDIte]; rfl
        have ih1 := ih c₁ (by wr_omega)
        have ih2 := ih c₂ (by wr_omega)
        refine ⟨fun x => ?_, ?_, fun P h1' h2' => ?_, fun P hP => ?_, fun P hP => ?_, ?_, fun ℓ => ?_⟩
        · rw [hdef]; simp only [BTree.allVerts, Finset.mem_union, ih1.1, ih2.1, hsub_u, Finset.mem_insert, RootedTD.mem_bags_iff]
          constructor
          · rintro ((hxu | ⟨v, hv, hxv⟩ | ⟨v, hv, g, hg, hxg⟩) | (⟨v, hv, hxv⟩ | ⟨v, hv, g, hg, hxg⟩))
            · exact Or.inl ⟨u, Or.inl rfl, hxu⟩
            · exact Or.inl ⟨v, Or.inr (Or.inl hv), hxv⟩
            · exact Or.inr ⟨v, Or.inr (Or.inl hv), g, hg, hxg⟩
            · exact Or.inl ⟨v, Or.inr (Or.inr hv), hxv⟩
            · exact Or.inr ⟨v, Or.inr (Or.inr hv), g, hg, hxg⟩
          · rintro (⟨v, rfl | hv | hv, hxv⟩ | ⟨v, rfl | hv | hv, g, hg, hxg⟩)
            · exact Or.inl (Or.inl hxv)
            · exact Or.inl (Or.inr (Or.inl ⟨v, hv, hxv⟩))
            · exact Or.inr (Or.inl ⟨v, hv, hxv⟩)
            · rw [hgu_none] at hg; cases hg
            · exact Or.inl (Or.inr (Or.inr ⟨v, hv, g, hg, hxg⟩))
            · exact Or.inr (Or.inr ⟨v, hv, g, hg, hxg⟩)
        · rw [hdef]
          refine ⟨ih1.2.1, ih2.2.1,
            fun x hxu hx1 => by
              rw [rootedTDToBTree_rootBag]
              rcases (ih1.1 x).mp hx1 with h' | ⟨v, hv, g, hg, hxg⟩
              · exact hbag_child hpc1 x hxu h'
              · exact hbag_graft hpc1 x hxu v hv g hg hxg,
            fun x hxu hx2 => by
              rw [rootedTDToBTree_rootBag]
              rcases (ih2.1 x).mp hx2 with h' | ⟨v, hv, g, hg, hxg⟩
              · exact hbag_child hpc2 x hxu h'
              · exact hbag_graft hpc2 x hxu v hv g hg hxg,
            fun x hx1 hx2 => ?_⟩
          have hx_in_c : ∀ {c : V}, D.tree.parent c = some u →
              (x ∈ D.bags (D.tree.subtree c) ∨ ∃ v ∈ D.tree.subtree c, ∃ g, graft v = some g ∧ x ∈ g.allVerts) →
              x ∈ VH → x ∈ D.bags (D.tree.subtree c) := fun _ hor hxVH => by
            rcases hor with h' | ⟨v, hv, g, hg, hxg⟩
            · exact h'
            · exact (D.mem_bags_iff).mpr ⟨v, hv, hg_inter_VH v g hg x hxVH hxg⟩
          have hxVH : x ∈ VH := by
            rcases (ih1.1 x).mp hx1 with h1' | ⟨v₁, hv₁, g₁, hg₁, hxg₁⟩
            · obtain ⟨w, _, hxw⟩ := (D.mem_bags_iff).mp h1'; exact hD.1 w hxw
            · rcases (ih2.1 x).mp hx2 with h2' | ⟨v₂, hv₂, g₂, hg₂, hxg₂⟩
              · obtain ⟨w, _, hxw⟩ := (D.mem_bags_iff).mp h2'; exact hD.1 w hxw
              · exact hg_disj v₁ g₁ v₂ g₂ hg₁ hg₂ (fun heq => Finset.disjoint_left.mp hdisj_c hv₁ (heq ▸ hv₂)) x hxg₁ hxg₂
          exact hinter12 x (hx_in_c hpc1 ((ih1.1 x).mp hx1) hxVH) (hx_in_c hpc2 ((ih2.1 x).mp hx2) hxVH)
        · rw [hdef]
          refine ⟨h1' u (D.tree.self_mem_subtree u),
            ih1.2.2.1 P (fun v hv => h1' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)))
              (fun v hv g hg => h2' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)) g hg),
            ih2.2.2.1 P (fun v hv => h1' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))
              (fun v hv g hg => h2' v (by rw [hsub_u]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)) g hg)⟩
        · rw [hdef]; obtain ⟨v, hv, hPv⟩ := hP
          rw [hsub_u, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | hv1 | hv2
          · exact Or.inl hPv
          · exact Or.inr (Or.inl (ih1.2.2.2.1 P ⟨v, hv1, hPv⟩))
          · exact Or.inr (Or.inr (ih2.2.2.2.1 P ⟨v, hv2, hPv⟩))
        · rw [hdef]; obtain ⟨v, hv, g, hg, hPv⟩ := hP
          rw [hsub_u, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | hv1 | hv2
          · rw [hgu_none] at hg; cases hg
          · exact Or.inr (Or.inl (ih1.2.2.2.2.1 P ⟨v, hv1, g, hg, hPv⟩))
          · exact Or.inr (Or.inr (ih2.2.2.2.2.1 P ⟨v, hv2, g, hg, hPv⟩))
        · rw [hdef, hhu, hsub_u, Finset.sup_insert, Finset.sup_union, hgu_none]
          simp only [BTree.height, zero_le, sup_of_le_right]
          have h1' := ih1.2.2.2.2.2.1; have h2' := ih2.2.2.2.2.2.1
          change 1 + max (rootedTDToBTree D hbin graft c₁).height (rootedTDToBTree D hbin graft c₂).height ≤
            1 + max (D.tree.height c₁) (D.tree.height c₂) + max _ _
          wr_omega
        · rw [hdef, hsub_u, Finset.sum_insert hu_not_union, Finset.sum_insert hu_not_union,
            Finset.sum_union hdisj_c, Finset.sum_union hdisj_c, hgu_none, zero_add]
          simp only [BTree.potential, ih1.2.2.2.2.2.2 ℓ, ih2.2.2.2.2.2.2 ℓ]
          rw [hdef]; simp only [BTree.height]; ring

end RefGraftRootedTDToBTreeSup

/-! ## Section 3: Grafting Units & Direct Lemma 5.16 -/

section RefGraftUnits

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A grafting unit corresponding to a connected component `K` of `H - X`:
* `.unblocked C`: an unblocked collected component `C` (`K` contains an explored vertex);
* `.blocked b`: an isolated blockage `b ∈ blockages` with `D.adhesion b ⊆ X` (`K = {Sum.inr b}`,
  covering both nonempty blocked collected components and empty blockages so every blockage is
  reattached exactly once). -/
inductive RefGraftUnit (V : Type*) where
  | unblocked (C : Finset ℕ) : RefGraftUnit V
  | blocked (b : V) : RefGraftUnit V
  deriving DecidableEq

/-- All grafting units for `(G, VG, D, Tpref, X)`. -/
noncomputable def refGraftUnits (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : Finset (RefGraftUnit V) :=
  ((collectedComps G VG D Tpref X).filter (IsUnblocked G VG D Tpref X)).image RefGraftUnit.unblocked ∪
  ((blockages G VG D Tpref X).filter fun b => D.adhesion b ⊆ X).image RefGraftUnit.blocked

/-- Interface `B_u ⊆ X` of a grafting unit. -/
noncomputable def refGraftUnitIface (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (_Tpref : Finset V) (X : Finset ℕ) : RefGraftUnit V → Finset ℕ
  | .unblocked C => openNeigh G VG C
  | .blocked b => D.bag b ∩ X

/-- Height weight `h(u) = D.tree.height (homeBag u)` of a grafting unit. -/
noncomputable def refGraftUnitHeight (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : RefGraftUnit V → ℕ
  | .unblocked C => collHeight G VG D Tpref X C
  | .blocked b => D.tree.height b

/-- All interfaces occurring among grafting units. -/
noncomputable def refGraftAllIfaces (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : Finset (Finset ℕ) :=
  (refGraftUnits G VG D Tpref X).image (refGraftUnitIface G VG D Tpref X)

/-- All grafting units sharing interface `B`. -/
noncomputable def refGraftInvIface (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X B : Finset ℕ) : Finset (RefGraftUnit V) :=
  (refGraftUnits G VG D Tpref X).filter fun u => refGraftUnitIface G VG D Tpref X u = B

/-- Node set in `V` belonging to a grafting unit: `compNodes C` for unblocked `C`, and
`D.tree.subtree b` for isolated blockage `b`. -/
noncomputable def refGraftUnitNodes (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : RefGraftUnit V → Finset V
  | .unblocked C => compNodes G VG D Tpref X C
  | .blocked b => D.tree.subtree b

/-- Bag function on `refGraftUnitNodes u`. -/
noncomputable def refGraftUnitBag (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : RefGraftUnit V → V → Finset ℕ
  | .unblocked C, t => compBag G VG D Tpref X C t
  | .blocked _, t => D.bag t

/-- Vertices of `VG \ X` covered by a grafting unit: `C` for unblocked `C`, `D.component b` for blocked `b`. -/
noncomputable def refGraftUnitVerts (D : RootedTD V) : RefGraftUnit V → Finset ℕ
  | .unblocked C => C
  | .blocked b => D.component b

/-- Component `BTree` of a grafting unit (`compTD C` for unblocked `C`, original subtree `b` for blocked `b`). -/
noncomputable def refGraftUnitBTree {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X) :
    RefGraftUnit V → BTree
  | .unblocked C =>
    if hC : C ∈ collectedComps G VG D Tpref X then
      let hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC
      let DC := compTD hD hpref hne hmin hcol
      rootedTDToBTree DC (compTree_isBinary hD hbin hpref hne hmin hcol) (fun _ => none) DC.tree.root
    else BTree.leaf ∅
  | .blocked b => rootedTDToBTree D hbin (fun _ => none) b

/-- Mapping `refGraftUnitMap : refGraftUnits → F' ∪ App(Tpref)`: the mapping of Lemma 5.22 of
`[Dyn2023]`, extended to all isolated blockages. -/
noncomputable def refGraftUnitMap (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (Tpref : Finset V) (X : Finset ℕ) : RefGraftUnit V → V
  | .unblocked C => homeBag G VG D Tpref X C
  | .blocked b =>
    if b ∈ D.tree.appendices Tpref then b
    else match D.tree.parent b with | some p => p | none => b

lemma refGraftUnits_disjoint_verts {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    {u₁ u₂ : RefGraftUnit V} (hu₁ : u₁ ∈ refGraftUnits G VG D Tpref X)
    (hu₂ : u₂ ∈ refGraftUnits G VG D Tpref X) (hne_u : u₁ ≠ u₂) :
    Disjoint (refGraftUnitVerts D u₁) (refGraftUnitVerts D u₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  cases u₁ with
  | unblocked C₁ =>
    have h1 : C₁ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₁ := by
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₁
      rcases hu₁ with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩
      · cases hEq; exact hC'
      · cases hEq
    cases u₂ with
    | unblocked C₂ =>
      have h2 : C₂ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₂ := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₂
        rcases hu₂ with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩
        · cases hEq; exact hC'
        · cases hEq
      have hneC : C₁ ≠ C₂ := fun h => hne_u (congrArg RefGraftUnit.unblocked h)
      exact Finset.disjoint_left.mp (collectedComps_disjoint hD hpref hne hmin
        ((mem_collectedComps_iff hD hpref hne hmin).mp h1.1)
        ((mem_collectedComps_iff hD hpref hne hmin).mp h2.1) hneC) hv₁ hv₂
    | blocked b₂ =>
      have h2 : b₂ ∈ blockages G VG D Tpref X ∧ D.adhesion b₂ ⊆ X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₂
        rcases hu₂ with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
        · cases hEq
        · cases hEq; exact hb'
      -- `v ∈ C₁ ∩ D.component b₂` implies `Sum.inr b₂ ∈ K₁`, so `b₂` has an adhesion vertex outside `X`, contradicting `h2.2`!
      have hcol₁ := (mem_collectedComps_iff hD hpref hne hmin).mp h1.1
      rcases hcol₁ with ⟨hC1ne, K₁, hK1sub, _, hK1conn, hK1max, hK1pre⟩
      have hb2K : Sum.inr b₂ ∈ K₁ := by
        have := ((hK1pre v).mp hv₁).2
        rwa [compression_of_mem_component hD hpref hne h2.1 hv₂] at this
      have hb2Assoc : b₂ ∈ assocBlockages G VG D Tpref X C₁ :=
        (refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hK1sub hK1conn hK1max hK1pre hC1ne h1.2 b₂).mpr hb2K
      obtain ⟨w₀, hw₀C, hw₀E⟩ := h1.2
      have hw₀K : Sum.inl w₀ ∈ K₁ := by
        have := ((hK1pre w₀).mp hw₀C).2; rwa [compression_of_explored hw₀E] at this
      obtain ⟨p⟩ := hK1conn.preconnected ⟨Sum.inr b₂, hb2K⟩ ⟨Sum.inl w₀, hw₀K⟩
      cases p with
      | @cons _ w _ hbw _ =>
        have hbw' : (explorationGraph G VG D Tpref X).Adj (Sum.inr b₂) w.1 := hbw
        cases hw : w.1 with
        | inr _ => rw [hw] at hbw'; exact False.elim hbw'
        | inl u =>
          rw [hw] at hbw'
          have huX : u ∈ X := h2.2 hbw'.2
          have huNotX : Sum.inl u ∉ X.image Sum.inl :=
            (Finset.mem_sdiff.mp (hK1sub (hw ▸ w.2))).2
          exact huNotX (Finset.mem_image_of_mem _ huX)
  | blocked b₁ =>
    have h1 : b₁ ∈ blockages G VG D Tpref X ∧ D.adhesion b₁ ⊆ X := by
      simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₁
      rcases hu₁ with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
      · cases hEq
      · cases hEq; exact hb'
    cases u₂ with
    | unblocked C₂ =>
      have h2 : C₂ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₂ := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₂
        rcases hu₂ with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩
        · cases hEq; exact hC'
        · cases hEq
      have hcol₂ := (mem_collectedComps_iff hD hpref hne hmin).mp h2.1
      rcases hcol₂ with ⟨hC2ne, K₂, hK2sub, _, hK2conn, hK2max, hK2pre⟩
      have hb1K : Sum.inr b₁ ∈ K₂ := by
        have := ((hK2pre v).mp hv₂).2
        rwa [compression_of_mem_component hD hpref hne h1.1 hv₁] at this
      obtain ⟨w₀, hw₀C, hw₀E⟩ := h2.2
      have hw₀K : Sum.inl w₀ ∈ K₂ := by
        have := ((hK2pre w₀).mp hw₀C).2; rwa [compression_of_explored hw₀E] at this
      obtain ⟨p⟩ := hK2conn.preconnected ⟨Sum.inr b₁, hb1K⟩ ⟨Sum.inl w₀, hw₀K⟩
      cases p with
      | @cons _ w _ hbw _ =>
        have hbw' : (explorationGraph G VG D Tpref X).Adj (Sum.inr b₁) w.1 := hbw
        cases hw : w.1 with
        | inr _ => rw [hw] at hbw'; exact False.elim hbw'
        | inl u =>
          rw [hw] at hbw'
          have huX : u ∈ X := h1.2 hbw'.2
          exact (Finset.mem_sdiff.mp (hK2sub (hw ▸ w.2))).2 (Finset.mem_image_of_mem _ huX)
    | blocked b₂ =>
      have h2 : b₂ ∈ blockages G VG D Tpref X ∧ D.adhesion b₂ ⊆ X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₂
        rcases hu₂ with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
        · cases hEq
        · cases hEq; exact hb'
      have hneb : b₁ ≠ b₂ := fun h => hne_u (congrArg RefGraftUnit.blocked h)
      exact hneb (unique_blockage_of_mem_component hD hpref hne X h1.1 h2.1 hv₁ hv₂)

/-- Every collected component `C ∈ collectedComps` corresponds to a grafting unit `u ∈ refGraftUnits`
with `refGraftUnitVerts D u = C` and `refGraftUnitIface u = collInterface C`. -/
lemma exists_unit_of_collectedComp {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} {ω : ℕ → ℤ} {X C : Finset ℕ} (hmin : IsWeightMinimal G VG D Tpref k c ω X)
    (hC : C ∈ collectedComps G VG D Tpref X) :
    ∃ u ∈ refGraftUnits G VG D Tpref X,
      refGraftUnitVerts D u = C ∧
      refGraftUnitIface G VG D Tpref X u = collInterface G VG D Tpref X C := by
  have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC
  by_cases hunb : IsUnblocked G VG D Tpref X C
  · refine ⟨.unblocked C, ?_, rfl, by simp [refGraftUnitIface, collInterface, hunb]⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hunb⟩))
  · have hblk_col : IsBlocked G VG D Tpref X C := fun v hv hvE => hunb ⟨v, hv, hvE⟩
    obtain ⟨b, ⟨hbB, hall_ξ, hC_sub_cmp, _⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    have hhb : homeBag G VG D Tpref X C = b :=
      homeBag_eq_of_isHomeBag hD hpref hne hmin hcol (Or.inr ⟨hblk_col, hbB, hall_ξ⟩)
    -- `D.adhesion b ⊆ X`: if `w ∈ D.adhesion b \ X`, then `Sum.inl w` would be adjacent to `Sum.inr b` in `H - X`!
    have hadh_X : D.adhesion b ⊆ X := by
      intro w hw
      by_contra hwX
      have hwE : w ∈ exploredVertices G VG D Tpref X := adhesion_subset_exploredVertices hpref hne X hbB hw
      have hwVG : w ∈ VG := hD.1 b (D.adhesion_subset_bag b hw)
      obtain ⟨u₀, hu₀C⟩ := hcol.1
      rcases hcol with ⟨_, K, _, _, _, hKmax, hKpre⟩
      have hbK : Sum.inr b ∈ K := by
        have := ((hKpre u₀).mp hu₀C).2; rwa [hall_ξ u₀ hu₀C] at this
      have hwH : Sum.inl w ∈ explorationMinusX G VG D Tpref X :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwE), fun hm => by
          obtain ⟨x, hxX, hEq⟩ := Finset.mem_image.mp hm; exact hwX (Sum.inl.inj hEq ▸ hxX)⟩
      have hwK : Sum.inl w ∈ K := hKmax _ hbK _ hwH ⟨hbB, hw⟩
      have hwC : w ∈ C := (hKpre w).mpr ⟨hwVG, by rwa [compression_of_explored hwE]⟩
      exact hblk_col w hwC hwE
    have hcmp_eq : D.component b = C := by
      refine Finset.Subset.antisymm (fun v hv => ?_) hC_sub_cmp
      obtain ⟨u₀, hu₀C⟩ := hcol.1
      rcases hcol with ⟨_, K, _, _, _, _, hKpre⟩
      have hbK : Sum.inr b ∈ K := by
        have := ((hKpre u₀).mp hu₀C).2; rwa [hall_ξ u₀ hu₀C] at this
      exact (hKpre v).mpr ⟨(D.component_subset_of_isRootedTD hD b) hv,
        (compression_of_mem_component hD hpref hne hbB hv).symm ▸ hbK⟩
    refine ⟨.blocked b, ?_, hcmp_eq, by simp [refGraftUnitIface, collInterface, hunb, hhb]⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hbB, hadh_X⟩))

/-- Parameterized direct weighted-tree grafting theorem for a single interface `B`, valid for any
weight function `w` satisfying `refGraftUnitHeight u ≤ w u` (used both for `h + 1` and exact `h`). -/
theorem refGraft_lemma_5_16_gen {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c ℓ : ℕ} {X : Finset ℕ}
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ ℓ + 1)
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {B : Finset ℕ} (hB : B ∈ refGraftAllIfaces G VG D Tpref X) (hBcard : B.card ≤ ℓ + 1)
    (xs : List (RefGraftUnit V)) (hxs_nd : xs.Nodup)
    (hxs_mem : ∀ u, u ∈ xs ↔ u ∈ refGraftInvIface G VG D Tpref X B)
    (w : RefGraftUnit V → ℕ)
    (hw_lo : ∀ u ∈ refGraftInvIface G VG D Tpref X B, refGraftUnitHeight G VG D Tpref X u ≤ w u) :
    let 𝒰B := refGraftInvIface G VG D Tpref X B
    have hxs_ne : xs ≠ [] := by
      intro h0
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      have := (hxs_mem u).mpr (Finset.mem_filter.mpr ⟨hu, rfl⟩)
      rw [h0] at this; cases this
    let T := refGraftWeightedLTree w xs hxs_ne
    let tB := T.attachDirect B (refGraftUnitBTree hD hbin hpref hne hmin)
    B ⊆ VG ∧
    B ⊆ tB.rootBag ∧
    tB.ConnectedBags ∧
    (∀ v, v ∈ tB.allVerts ↔ v ∈ B ∨ ∃ u ∈ 𝒰B, v ∈ refGraftUnitVerts D u) ∧
    tB.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) ∧
    (∀ u ∈ 𝒰B, ∀ x ∈ refGraftUnitVerts D u, ∀ y ∈ VG, G.Adj x y → tB.ExistsBag (fun S => x ∈ S ∧ y ∈ S)) ∧
    tB.height ≤ (2 * Nat.log 2 (∑ u ∈ 𝒰B, w u) + 5) +
      𝒰B.sup (refGraftUnitHeight G VG D Tpref X) ∧
    tB.potential ℓ ≤
      26 * gFun ℓ B.card * (∑ u ∈ 𝒰B, w u) +
      ∑ u ∈ 𝒰B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
  intro 𝒰B hxs_ne T tB
  have hunit_props : ∀ u ∈ 𝒰B,
      let tU := refGraftUnitBTree hD hbin hpref hne hmin u
      tU.ConnectedBags ∧
      B ⊆ tU.rootBag ∧
      (∀ v, v ∈ tU.allVerts ↔ v ∈ refGraftUnitVerts D u ∨ v ∈ B) ∧
      tU.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) ∧
      (∀ x ∈ refGraftUnitVerts D u, ∀ y ∈ VG, G.Adj x y → tU.ExistsBag (fun S => x ∈ S ∧ y ∈ S)) ∧
      tU.height ≤ refGraftUnitHeight G VG D Tpref X u ∧
      tU.potential ℓ ≤ ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
    intro u hu tU
    obtain ⟨huU, huB⟩ := Finset.mem_filter.mp hu
    cases u with
    | unblocked C =>
      have hC_and : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
        rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩
        · cases hEq; exact hC'
        · cases hEq
      have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC_and.1
      have hCB_eq : collInterface G VG D Tpref X C = B := by
        simpa [collInterface, hC_and.2, refGraftUnitIface] using huB
      have h510 := lemma_5_10 hD hbin hpref hne hmin hcol
      have h511 := (lemma_5_11 hD hpref hne hmin).1 C hC_and.1
      wr_set DC := compTD hD hpref hne hmin hcol
      have htU_eq : tU = rootedTDToBTree DC (compTree_isBinary hD hbin hpref hne hmin hcol) (fun _ => none) DC.tree.root := by
        simp [tU, refGraftUnitBTree, hC_and.1, DC]
      have hsub_root : DC.tree.subtree DC.tree.root = Finset.univ := by
        ext t; simp [RootedTree.mem_subtree_iff, DC.tree.root_ancestor]
      have hp := rootedTDToBTree_props h510.1 (compTree_isBinary hD hbin hpref hne hmin hcol) (fun _ => none)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) DC.tree.root
      have hCB_VG : C ∪ B ⊆ VG := Finset.union_subset
        ((hcol.subset_vg_sdiff_X hD hpref hne hmin).trans Finset.sdiff_subset)
        ((hCB_eq ▸ collInterface_subset_X hD hpref hne hmin hcol).trans hmin.1.2.1)
      have hnodes_not_pref := (compNodes_subtree_props hD hpref hne hmin hcol).2.2.2
      refine ⟨htU_eq ▸ hp.2.1, ?_, fun v => ?_, ?_, fun x hx y hy hxy => ?_, ?_, ?_⟩
      · rw [htU_eq]; erw [rootedTDToBTree_rootBag]; exact hCB_eq ▸ h510.2.2.1
      · rw [htU_eq, hp.1, hsub_root]
        simp only [reduceCtorEq, false_and, exists_false, or_false, RootedTD.mem_bags_iff, Finset.mem_univ,
          true_and, refGraftUnitVerts]
        constructor
        · rintro ⟨t, hvt⟩; exact Finset.mem_union.mp (hCB_eq ▸ h510.1.1 t hvt)
        · intro hv; exact h510.1.2.1 v (hCB_eq.symm ▸ Finset.mem_union.mpr hv)
      · rw [htU_eq]
        refine hp.2.2.1 _ (fun t _ => ⟨?_, (h510.1.1 t).trans (hCB_eq.symm ▸ hCB_VG)⟩) (fun _ _ _ h => by cases h)
        have hdt := hWout t.1 (hnodes_not_pref t.1 t.2)
        by_cases htF : t.1 ∈ exploration G VG D Tpref X
        · have hlt := (h511 t).1 htF; change (DC.bag t).card < (D.bag t.1).card at hlt; wr_omega
        · have heq := (h511 t).2.1 htF; change (DC.bag t).card = (D.bag t.1).card at heq; wr_omega
      · rw [htU_eq]
        have hy_in : y ∈ C ∪ collInterface G VG D Tpref X C := by
          by_cases hyC : y ∈ C
          · exact Finset.mem_union_left _ hyC
          · exact Finset.mem_union_right _ (openNeigh_subset_collInterface hD hpref hne hmin hcol
              (mem_openNeigh_iff.mpr ⟨hy, hyC, x, hx, hxy⟩))
        obtain ⟨t, hxt, hyt⟩ := h510.1.2.2.1 x (Finset.mem_union_left _ hx) y hy_in hxy
        exact hp.2.2.2.1 _ ⟨t, hsub_root ▸ Finset.mem_univ t, hxt, hyt⟩
      · rw [htU_eq]; erw [rootedTDToBTree_none_height]; exact h510.2.2.2
      · rw [htU_eq, hp.2.2.2.2.2.2 ℓ, hsub_root]
        simp only [Finset.sum_const_zero, add_zero, refGraftUnitNodes, refGraftUnitBag]
        calc ∑ t : {x : V // x ∈ compNodes G VG D Tpref X C},
                gFun ℓ (DC.bag t).card * (rootedTDToBTree DC (compTree_isBinary hD hbin hpref hne hmin hcol) (fun _ => none) t).height
            ≤ ∑ t : {x : V // x ∈ compNodes G VG D Tpref X C},
                gFun ℓ (compBag G VG D Tpref X C t.1).card * D.tree.height t.1 :=
              Finset.sum_le_sum fun t _ => by
                erw [rootedTDToBTree_none_height]
                exact Nat.mul_le_mul_left _ (h511 t).2.2
          _ = ∑ t ∈ compNodes G VG D Tpref X C, gFun ℓ (compBag G VG D Tpref X C t).card * D.tree.height t := by
              rw [← Finset.sum_attach (compNodes G VG D Tpref X C)]; rfl
    | blocked b =>
      have hb_and : b ∈ blockages G VG D Tpref X ∧ D.adhesion b ⊆ X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
        rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
        · cases hEq
        · cases hEq; exact hb'
      have hbB_eq : D.bag b ∩ X = B := huB
      have hp := rootedTDToBTree_props hD hbin (fun _ => none)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) b
      have hdisj_b : Disjoint (D.component b) X := lemma_4_13 hD hpref hmin (mem_blockages_iff.mp hb_and.1)
      have hsub_not_pref : ∀ t ∈ D.tree.subtree b, t ∉ Tpref := fun t ht htP =>
        (mem_blockages_iff.mp hb_and.1).1.1 (D.tree.ancestor_mem_of_isPrefix hpref htP ((D.tree.mem_subtree_iff).mp ht))
      refine ⟨hp.2.1, ?_, fun v => ?_, ?_, fun x hx y hy hxy => ?_, ?_, ?_⟩
      · dsimp only [tU, refGraftUnitBTree]; rw [rootedTDToBTree_rootBag, ← hbB_eq]
        exact Finset.inter_subset_left
      · dsimp only [tU, refGraftUnitBTree, refGraftUnitVerts]
        rw [hp.1]
        simp only [reduceCtorEq, false_and, exists_false, and_false, or_false]
        constructor
        · intro hvSub
          by_cases hvAdh : v ∈ D.adhesion b
          · right; rw [← hbB_eq]; exact Finset.mem_inter.mpr ⟨D.adhesion_subset_bag b hvAdh, hb_and.2 hvAdh⟩
          · left; obtain ⟨s, hs, hvs⟩ := (D.mem_bags_iff).mp hvSub
            exact (D.mem_component_iff).mpr ⟨⟨s, (D.tree.mem_subtree_iff).mp hs, hvs⟩, hvAdh⟩
        · rintro (hvCmp | hvB)
          · obtain ⟨⟨s, hbs, hvs⟩, _⟩ := (D.mem_component_iff).mp hvCmp
            exact (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr hbs, hvs⟩
          · rw [← hbB_eq] at hvB
            exact (D.mem_bags_iff).mpr ⟨b, D.tree.self_mem_subtree b, (Finset.mem_inter.mp hvB).1⟩
      · dsimp only [tU, refGraftUnitBTree]
        exact hp.2.2.1 _ (fun t ht => ⟨hWout t (hsub_not_pref t ht), hD.1 t⟩) (fun _ _ _ h => by cases h)
      · dsimp only [tU, refGraftUnitBTree, refGraftUnitVerts] at hx ⊢
        obtain ⟨s, hxs, hys⟩ := hD.2.2.1 x ((D.component_subset_of_isRootedTD hD b) hx) y hy hxy
        have hbs : D.tree.Ancestor b s := D.ancestor_of_mem_component hD hx hxs
        exact hp.2.2.2.1 _ ⟨s, (D.tree.mem_subtree_iff).mpr hbs, hxs, hys⟩
      · dsimp only [tU, refGraftUnitBTree, refGraftUnitHeight]
        rw [rootedTDToBTree_none_height]
      · dsimp only [tU, refGraftUnitBTree, refGraftUnitNodes, refGraftUnitBag]
        rw [hp.2.2.2.2.2.2 ℓ]; simp only [Finset.sum_const_zero, add_zero]
        exact Finset.sum_le_sum fun t _ => by rw [rootedTDToBTree_none_height]
  have hT_spec := refGraftWeightedLTree_spec w xs hxs_ne (fun u hu => by
    have hu' := (hxs_mem u).mp hu
    have hlo := hw_lo u hu'
    cases u with
    | unblocked C => have := D.tree.one_le_height (homeBag G VG D Tpref X C); dsimp only [refGraftUnitHeight, collHeight] at hlo; wr_omega
    | blocked b => have := D.tree.one_le_height b; dsimp only [refGraftUnitHeight] at hlo; wr_omega)
  have hT_nd : T.leaves.Nodup := hT_spec.1.nodup_iff.mpr hxs_nd
  have hT_mem : ∀ u, u ∈ T.leaves ↔ u ∈ 𝒰B := fun u => by rw [hT_spec.1.mem_iff]; exact hxs_mem u
  have hxs_perm_toList : xs.Perm 𝒰B.toList :=
    (List.perm_ext_iff_of_nodup hxs_nd (Finset.nodup_toList 𝒰B)).mpr fun u => by
      rw [Finset.mem_toList]; exact hxs_mem u
  have hsum_xs : ∀ f : RefGraftUnit V → ℕ, (xs.map f).sum = ∑ u ∈ 𝒰B, f u := fun f => by
    rw [(hxs_perm_toList.map f).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hBVG : B ⊆ VG := by
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hB
    cases u₀ with
    | unblocked C =>
      have hC_and : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu₀
        rcases hu₀ with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
        · cases hEq
      have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC_and.1
      have := collInterface_subset_X hD hpref hne hmin hcol
      simp only [collInterface, hC_and.2, ↓reduceIte] at this
      exact this.trans hmin.1.2.1
    | blocked b =>
      exact Finset.inter_subset_right.trans hmin.1.2.1
  have hroot_all : ∀ u ∈ T.leaves, B ⊆ (refGraftUnitBTree hD hbin hpref hne hmin u).rootBag :=
    fun u hu => (hunit_props u ((hT_mem u).mp hu)).2.1
  refine ⟨hBVG, LTree.attachDirect_rootBag_superset B _ T hroot_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ConnectedBags`
    refine LTree.attachDirect_connectedBags B _ T hT_nd
      (fun u hu => (hunit_props u ((hT_mem u).mp hu)).1) hroot_all
      (fun u₁ hu₁ u₂ hu₂ hne_u v hv1 hv2 => ?_)
    have h1 := ((hunit_props u₁ ((hT_mem u₁).mp hu₁)).2.2.1 v).mp hv1
    have h2 := ((hunit_props u₂ ((hT_mem u₂).mp hu₂)).2.2.1 v).mp hv2
    rcases h1 with hv1' | hvB
    · rcases h2 with hv2' | hvB
      · exfalso
        exact Finset.disjoint_left.mp (refGraftUnits_disjoint_verts hD hpref hne hmin
          (Finset.mem_filter.mp ((hT_mem u₁).mp hu₁)).1
          (Finset.mem_filter.mp ((hT_mem u₂).mp hu₂)).1 hne_u) hv1' hv2'
      · exact hvB
    · exact hvB
  · -- `allVerts`
    intro v
    rw [LTree.attachDirect_allVerts B _ T hroot_all v]
    constructor
    · rintro (hvB | ⟨u, hu, hvu⟩)
      · exact Or.inl hvB
      · have hu' := (hT_mem u).mp hu
        rcases ((hunit_props u hu').2.2.1 v).mp hvu with h1 | h2
        · exact Or.inr ⟨u, hu', h1⟩
        · exact Or.inl h2
    · rintro (hvB | ⟨u, hu, hvu⟩)
      · exact Or.inl hvB
      · exact Or.inr ⟨u, (hT_mem u).mpr hu, ((hunit_props u hu).2.2.1 v).mpr (Or.inl hvu)⟩
  · -- `AllBags`
    exact LTree.attachDirect_allBags B _ T ⟨hBcard, hBVG⟩
      (fun u hu => (hunit_props u ((hT_mem u).mp hu)).2.2.2.1)
  · -- Edge coverage
    intro u hu x hx y hy hxy
    exact LTree.attachDirect_existsBag B _ T ((hT_mem u).mpr hu)
      ((hunit_props u hu).2.2.2.2.1 x hx y hy hxy)
  · -- Height bound
    dsimp only [tB]
    rw [LTree.attachDirect_height]
    let M := 𝒰B.sup (refGraftUnitHeight G VG D Tpref X)
    have hM_le : ∀ u ∈ T.leaves, (refGraftUnitBTree hD hbin hpref hne hmin u).height ≤ M := fun u hu => by
      have hu' := (hT_mem u).mp hu
      exact le_trans (hunit_props u hu').2.2.2.2.2.1
        (Finset.le_sup (f := refGraftUnitHeight G VG D Tpref X) hu')
    have hlh := LTree.lheight_le_max_add_depthHeight _ T hM_le
    have hdh := hT_spec.2.2.1
    rw [hsum_xs w] at hdh
    dsimp only [M, T] at hlh hdh ⊢; wr_omega
  · -- Potential bound
    dsimp only [tB]
    rw [LTree.attachDirect_potential]
    -- Monotonicity of `intSumLHeight` in weights:
    have hint_mono : ∀ (T' : LTree (RefGraftUnit V)) (w₁ w₂ : RefGraftUnit V → ℕ),
        (∀ a ∈ T'.leaves, w₁ a ≤ w₂ a) → T'.lheight w₁ ≤ T'.lheight w₂ ∧ T'.intSumLHeight w₁ ≤ T'.intSumLHeight w₂ := by
      intro T' w₁ w₂; induction T' with
      | leaf a => intro h; exact ⟨h a (by simp [LTree.leaves]), le_rfl⟩
      | unary c ih =>
        intro h; have hc := ih h; simp only [LTree.lheight, LTree.intSumLHeight]; wr_omega
      | binary l r ihl ihr =>
        intro h
        have hl := ihl (fun a ha => h a (by simp [LTree.leaves, ha]))
        have hr := ihr (fun a ha => h a (by simp [LTree.leaves, ha]))
        simp only [LTree.lheight, LTree.intSumLHeight]; wr_omega
    have hmon := (hint_mono T (fun u => (refGraftUnitBTree hD hbin hpref hne hmin u).height) w
      (fun u hu => le_trans (hunit_props u ((hT_mem u).mp hu)).2.2.2.2.2.1 (hw_lo u ((hT_mem u).mp hu)))).2
    have h1 : gFun ℓ B.card * T.intSumLHeight (fun u => (refGraftUnitBTree hD hbin hpref hne hmin u).height) ≤
        26 * gFun ℓ B.card * ∑ u ∈ 𝒰B, w u := by
      calc gFun ℓ B.card * T.intSumLHeight (fun u => (refGraftUnitBTree hD hbin hpref hne hmin u).height)
          ≤ gFun ℓ B.card * T.intSumLHeight w := Nat.mul_le_mul_left _ hmon
        _ ≤ gFun ℓ B.card * (26 * (xs.map w).sum) := Nat.mul_le_mul_left _ hT_spec.2.2.2
        _ = 26 * gFun ℓ B.card * ∑ u ∈ 𝒰B, w u := by rw [hsum_xs w]; ring
    have h2 : (T.leaves.map (fun u => (refGraftUnitBTree hD hbin hpref hne hmin u).potential ℓ)).sum ≤
        ∑ u ∈ 𝒰B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
      rw [(hT_spec.1.map _).sum_eq, hsum_xs]
      exact Finset.sum_le_sum fun u hu => (hunit_props u hu).2.2.2.2.2.2
    exact Nat.add_le_add h1 h2

private lemma refGraft_height_le_card_V {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (t : V) : D.tree.height t ≤ Fintype.card V := by
  suffices h : ∀ n : ℕ, ∀ u : V, D.tree.height u ≤ n → D.tree.height u ≤ (D.tree.subtree u).card from
    le_trans (h (D.tree.height t) t le_rfl) (Finset.card_le_univ _)
  intro n; induction n with
  | zero => intro u hu; have := D.tree.one_le_height u; wr_omega
  | succ n ih =>
    intro u hu
    by_cases hch : (D.tree.children u).Nonempty
    · rw [D.tree.height_eq_succ_sup_children hch] at hu ⊢
      obtain ⟨c', hc', hmax⟩ := Finset.exists_mem_eq_sup (D.tree.children u) hch D.tree.height
      rw [hmax]
      have ihc := ih c' (by wr_omega)
      have hpc' := (D.tree.mem_children_iff).mp hc'
      have hsub : D.tree.subtree c' ⊆ (D.tree.subtree u).erase u := fun z hz =>
        Finset.mem_erase.mpr ⟨fun hzu => by
          have := D.tree.depth_le_of_ancestor ((D.tree.mem_subtree_iff).mp (hzu ▸ hz))
          have := D.tree.depth_eq_succ_of_parent hpc'; wr_omega,
          (D.tree.mem_subtree_iff).mpr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpc') ((D.tree.mem_subtree_iff).mp hz))⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (D.tree.self_mem_subtree u)] at hc
      have hpos := Finset.card_pos.mpr ⟨u, D.tree.self_mem_subtree u⟩; wr_omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      rw [D.tree.height_leaf hch]; exact Finset.card_pos.mpr ⟨u, D.tree.self_mem_subtree u⟩

/-- Direct weighted-tree grafting theorem for a single interface `B ∈ refGraftAllIfaces`
using `refGraftWeightedLTree` + `LTree.attachDirect` (`[Dyn2023, Lemma 5.16]`). -/
theorem refGraft_lemma_5_16_direct {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c ℓ : ℕ} {X : Finset ℕ}
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ ℓ + 1)
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {B : Finset ℕ} (hB : B ∈ refGraftAllIfaces G VG D Tpref X) (hBcard : B.card ≤ ℓ + 1)
    (xs : List (RefGraftUnit V)) (hxs_nd : xs.Nodup)
    (hxs_mem : ∀ u, u ∈ xs ↔ u ∈ refGraftInvIface G VG D Tpref X B) :
    let 𝒰B := refGraftInvIface G VG D Tpref X B
    have hxs_ne : xs ≠ [] := by
      intro h0
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      have := (hxs_mem u).mpr (Finset.mem_filter.mpr ⟨hu, rfl⟩)
      rw [h0] at this; cases this
    let w : RefGraftUnit V → ℕ := fun u => refGraftUnitHeight G VG D Tpref X u + 1
    let T := refGraftWeightedLTree w xs hxs_ne
    let tB := T.attachDirect B (refGraftUnitBTree hD hbin hpref hne hmin)
    B ⊆ tB.rootBag ∧
    tB.ConnectedBags ∧
    (∀ v, v ∈ tB.allVerts ↔ v ∈ B ∨ ∃ u ∈ 𝒰B, v ∈ refGraftUnitVerts D u) ∧
    tB.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) ∧
    (∀ u ∈ 𝒰B, ∀ x ∈ refGraftUnitVerts D u, ∀ y ∈ VG, G.Adj x y → tB.ExistsBag (fun S => x ∈ S ∧ y ∈ S)) ∧
    tB.height ≤ (2 * Nat.log 2 (2 * 𝒰B.card * Fintype.card V + 1) + 6) +
      𝒰B.sup (refGraftUnitHeight G VG D Tpref X) ∧
    tB.potential ℓ ≤
      52 * gFun ℓ B.card * (∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u) +
      ∑ u ∈ 𝒰B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
  intro 𝒰B hxs_ne w T tB
  have hgen := refGraft_lemma_5_16_gen hD hbin hpref hne hWout hmin hB hBcard xs hxs_nd hxs_mem w
    (fun _ _ => by dsimp only [w]; wr_omega)
  have hQ_bound : ∑ u ∈ 𝒰B, w u ≤ 2 * ∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => by
      cases u with
      | unblocked C => have := D.tree.one_le_height (homeBag G VG D Tpref X C); dsimp only [w, refGraftUnitHeight, collHeight]; wr_omega
      | blocked b => have := D.tree.one_le_height b; dsimp only [w, refGraftUnitHeight]; wr_omega
  have hQ_le : ∑ u ∈ 𝒰B, w u ≤ 2 * 𝒰B.card * Fintype.card V + 1 := by
    calc ∑ u ∈ 𝒰B, w u
        ≤ ∑ _u ∈ 𝒰B, (2 * Fintype.card V) := Finset.sum_le_sum fun u _ => by
          cases u with
          | unblocked C =>
            have h2 := refGraft_height_le_card_V D (homeBag G VG D Tpref X C)
            have h3 := D.tree.one_le_height (homeBag G VG D Tpref X C)
            dsimp only [w, refGraftUnitHeight, collHeight]; wr_omega
          | blocked b =>
            have h2 := refGraft_height_le_card_V D b; have h3 := D.tree.one_le_height b
            dsimp only [w, refGraftUnitHeight]; wr_omega
      _ = 𝒰B.card * (2 * Fintype.card V) := by simp
      _ ≤ 2 * 𝒰B.card * Fintype.card V + 1 := by rw [← Nat.mul_assoc, Nat.mul_comm 2 𝒰B.card]; wr_omega
  have hlog := Nat.log_mono_right (b := 2) hQ_le
  refine ⟨hgen.2.1, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2.1, hgen.2.2.2.2.2.1, ?_, ?_⟩
  · have hht := hgen.2.2.2.2.2.2.1
    dsimp only [tB, T, 𝒰B] at hht hlog ⊢; wr_omega
  · have hpot := hgen.2.2.2.2.2.2.2
    have hmul : 26 * gFun ℓ B.card * ∑ u ∈ 𝒰B, w u ≤
        52 * gFun ℓ B.card * ∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u := by
      calc 26 * gFun ℓ B.card * ∑ u ∈ 𝒰B, w u
          ≤ 26 * gFun ℓ B.card * (2 * ∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u) :=
            Nat.mul_le_mul_left _ hQ_bound
        _ = 52 * gFun ℓ B.card * ∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u := by ring
    dsimp only [tB, T, 𝒰B] at hpot hmul ⊢; wr_omega

/-- Unary-leaf-attached weighted-tree grafting theorem for the trees that Phase 3b builds
(`w := refGraftUnitHeight`, attaching `T.attachDirect B ...` as the left child of leaf `ell` with
bag `B` via `BTree.unary B`). -/
theorem refGraft_lemma_5_16_attached {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c ℓ : ℕ} {X : Finset ℕ}
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ ℓ + 1)
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {B : Finset ℕ} (hB : B ∈ refGraftAllIfaces G VG D Tpref X) (hBcard : B.card ≤ ℓ + 1)
    (xs : List (RefGraftUnit V)) (hxs_nd : xs.Nodup)
    (hxs_mem : ∀ u, u ∈ xs ↔ u ∈ refGraftInvIface G VG D Tpref X B) :
    let 𝒰B := refGraftInvIface G VG D Tpref X B
    have hxs_ne : xs ≠ [] := by
      intro h0
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      have := (hxs_mem u).mpr (Finset.mem_filter.mpr ⟨hu, rfl⟩)
      rw [h0] at this; cases this
    let w : RefGraftUnit V → ℕ := refGraftUnitHeight G VG D Tpref X
    let T := refGraftWeightedLTree w xs hxs_ne
    let tWrap := BTree.unary B (T.attachDirect B (refGraftUnitBTree hD hbin hpref hne hmin))
    B ⊆ tWrap.rootBag ∧
    tWrap.ConnectedBags ∧
    (∀ v, v ∈ tWrap.allVerts ↔ v ∈ B ∨ ∃ u ∈ 𝒰B, v ∈ refGraftUnitVerts D u) ∧
    tWrap.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) ∧
    (∀ u ∈ 𝒰B, ∀ x ∈ refGraftUnitVerts D u, ∀ y ∈ VG, G.Adj x y → tWrap.ExistsBag (fun S => x ∈ S ∧ y ∈ S)) ∧
    tWrap.height ≤ (2 * Nat.log 2 (2 * 𝒰B.card * Fintype.card V + 1) + 6) +
      𝒰B.sup (refGraftUnitHeight G VG D Tpref X) ∧
    tWrap.potential ℓ ≤
      52 * gFun ℓ B.card * (∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u) +
      ∑ u ∈ 𝒰B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
  intro 𝒰B hxs_ne w T tWrap
  wr_set tB := T.attachDirect B (refGraftUnitBTree hD hbin hpref hne hmin)
  have hgen := refGraft_lemma_5_16_gen hD hbin hpref hne hWout hmin hB hBcard xs hxs_nd hxs_mem w
    (fun _ _ => le_rfl)
  obtain ⟨hBVG, hroot, hconn, hallV, hallB, hedge, hht, hpot⟩ := hgen
  wr_set Q := ∑ u ∈ 𝒰B, w u
  have hQ_pos : 1 ≤ Q := by
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hB
    have hu₀_mem : u₀ ∈ 𝒰B := Finset.mem_filter.mpr ⟨hu₀, rfl⟩
    have h1 : 1 ≤ w u₀ := by
      cases u₀ with
      | unblocked C => exact D.tree.one_le_height (homeBag G VG D Tpref X C)
      | blocked b => exact D.tree.one_le_height b
    exact le_trans h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu₀_mem)
  have hsup_le_Q : 𝒰B.sup w ≤ Q :=
    Finset.sup_le fun u hu => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
  have hQ_le : Q ≤ 2 * 𝒰B.card * Fintype.card V + 1 := by
    calc Q ≤ ∑ _u ∈ 𝒰B, Fintype.card V := Finset.sum_le_sum fun u _ => by
            cases u with
            | unblocked C => exact refGraft_height_le_card_V D (homeBag G VG D Tpref X C)
            | blocked b => exact refGraft_height_le_card_V D b
      _ = 𝒰B.card * Fintype.card V := by simp
      _ ≤ 2 * 𝒰B.card * Fintype.card V + 1 := by
          have : 𝒰B.card * Fintype.card V ≤ 2 * (𝒰B.card * Fintype.card V) := by wr_omega
          rw [← Nat.mul_assoc] at this; wr_omega
  have hlog_le_big := Nat.log_mono_right (b := 2) hQ_le
  have hlog_le_Q : Nat.log 2 Q ≤ Q := Nat.log_le_self 2 Q
  refine ⟨by simp [tWrap, BTree.rootBag], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hconn, fun v hvB _ => hroot hvB⟩
  · intro v
    simp only [tWrap, BTree.allVerts, Finset.mem_union]
    have hv := hallV v
    dsimp only [T, 𝒰B] at hv ⊢
    constructor
    · rintro (h1 | h2); · exact Or.inl h1
      · exact hv.mp h2
    · intro h; exact Or.inr (hv.mpr h)
  · exact ⟨⟨hBcard, hBVG⟩, hallB⟩
  · intro u hu x hx y hy hxy
    exact Or.inr (hedge u hu x hx y hy hxy)
  · simp only [tWrap, BTree.height]
    dsimp only [Q, w, T, 𝒰B] at hlog_le_big hht ⊢; wr_omega
  · simp only [tWrap, BTree.potential]
    have hwrap_ht : 1 + tB.height ≤ 9 * Q := by
      dsimp only [tB, Q, w, T, 𝒰B] at hht hsup_le_Q hlog_le_Q hQ_pos ⊢; wr_omega
    have htop : gFun ℓ B.card * (1 + tB.height) ≤ 9 * gFun ℓ B.card * Q := by
      calc gFun ℓ B.card * (1 + tB.height)
          ≤ gFun ℓ B.card * (9 * Q) := Nat.mul_le_mul_left _ hwrap_ht
        _ = 9 * gFun ℓ B.card * Q := by ring
    have hsum_le : gFun ℓ B.card * (1 + tB.height) + 26 * gFun ℓ B.card * Q ≤
        52 * gFun ℓ B.card * Q := by
      have : 9 * gFun ℓ B.card * Q + 26 * gFun ℓ B.card * Q = 35 * (gFun ℓ B.card * Q) := by ring
      have : 52 * gFun ℓ B.card * Q = 52 * (gFun ℓ B.card * Q) := by ring
      wr_omega
    dsimp only [tB, Q, w, T, 𝒰B] at hsum_le hpot ⊢; wr_omega

end RefGraftUnits

/-! ## Section 4: Constructive Lemma 5.23 for Our Deterministic Grafted Tree -/

section RefGraftConstructive523

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extended Lemma 5.22 of `[Dyn2023]` for ALL grafting units `refGraftUnits` (including empty
blockages `b`). -/
theorem refGraft_lemma_5_22_units {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c ℓ : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ ℓ + 1)
    (hmin : IsWeightMinimal G VG D Tpref k c ω X) :
    let F' := exploration G VG D Tpref X \ Tpref
    let App := D.tree.appendices Tpref
    (∀ u ∈ refGraftUnits G VG D Tpref X,
      refGraftUnitMap G VG D Tpref X u ∈ F' ∪ App ∧
      refGraftUnitHeight G VG D Tpref X u ≤ D.tree.height (refGraftUnitMap G VG D Tpref X u) ∧
      (refGraftUnitMap G VG D Tpref X u ∈ F' →
        (refGraftUnitIface G VG D Tpref X u).card < (D.bag (refGraftUnitMap G VG D Tpref X u)).card)) ∧
    (∀ x ∈ F' ∪ App,
      ((refGraftUnits G VG D Tpref X).filter fun u => refGraftUnitMap G VG D Tpref X u = x).card ≤ ℓ + 4) := by
  intro F' App
  have hunit_unb : ∀ C, RefGraftUnit.unblocked C ∈ refGraftUnits G VG D Tpref X →
      C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := fun C hu => by
    simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩
    · cases hEq; exact hC'
    · cases hEq
  have hunit_blk : ∀ b, RefGraftUnit.blocked b ∈ refGraftUnits G VG D Tpref X →
      b ∈ blockages G VG D Tpref X ∧ D.adhesion b ⊆ X := fun b hu => by
    simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
    · cases hEq
    · cases hEq; exact hb'
  refine ⟨fun u hu => ?_, fun x hx => ?_⟩
  · cases u with
    | unblocked C =>
      obtain ⟨hC, hunb⟩ := hunit_unb C hu
      have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC
      have h421 := lemma_4_21 hD hpref hne hmin hcol hunb (homeBag_spec hD hpref hne hmin hcol)
      exact ⟨Finset.mem_union_left _ h421.1, le_rfl, fun _ => h421.2⟩
    | blocked b =>
      obtain ⟨hbB, _⟩ := hunit_blk b hu
      by_cases hbApp : b ∈ App
      · have hmap : refGraftUnitMap G VG D Tpref X (.blocked b) = b := by
          dsimp only [App] at hbApp; simp [refGraftUnitMap, hbApp]
        rw [hmap]
        refine ⟨Finset.mem_union_right _ hbApp, le_rfl, fun hbF' => ?_⟩
        exfalso
        exact (D.tree.mem_appendices_iff.mp
          (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)).1 (Finset.mem_sdiff.mp hbF').1
      · obtain ⟨_, p, hpF, hbp⟩ :=
          (D.tree.mem_appendices_iff).mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)
        have hpNotPref : p ∉ Tpref := fun hpP =>
          hbApp ((D.tree.mem_appendices_iff).mpr ⟨(mem_blockages_iff.mp hbB).1.1, p, hpP, hbp⟩)
        have hmap : refGraftUnitMap G VG D Tpref X (.blocked b) = p := by
          dsimp only [App] at hbApp; simp [refGraftUnitMap, hbApp, hbp]
        rw [hmap]
        have hb_child : b ∈ D.tree.children p := (D.tree.mem_children_iff).mpr hbp
        have hhp : D.tree.height b ≤ D.tree.height p := by
          rw [D.tree.height_eq_succ_sup_children ⟨b, hb_child⟩]
          have := Finset.le_sup (f := D.tree.height) hb_child; wr_omega
        exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpF, hpNotPref⟩), hhp,
          fun _ => refGraft_blocked_card_lt_parent hD hpref hmin hbB hbp hpNotPref⟩
  · -- Fiber size `≤ ℓ + 4`: at most `|D.bag x| ≤ ℓ + 1` unblocked units + at most `2` child blockages + `1` self blockage!
    wr_set S := (refGraftUnits G VG D Tpref X).filter fun u => refGraftUnitMap G VG D Tpref X u = x
    have hxNotPref : x ∉ Tpref := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2
      · exact (D.tree.mem_appendices_iff.mp h2).1
    have hSu_card : (S.filter fun u => match u with | .unblocked _ => true | .blocked _ => false).card ≤ ℓ + 1 := by
      wr_set Su := S.filter fun u => match u with | .unblocked _ => true | .blocked _ => false
      have hex_v : ∀ u ∈ Su, ∃ v ∈ D.bag x, v ∈ refGraftUnitVerts D u := fun u hu => by
        obtain ⟨huS, htag⟩ := Finset.mem_filter.mp hu
        obtain ⟨huU, hmap⟩ := Finset.mem_filter.mp huS
        cases u with
        | blocked _ => simp at htag
        | unblocked C =>
          obtain ⟨hC, hunb⟩ := hunit_unb C huU
          have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC
          have hhb := homeBag_spec hD hpref hne hmin hcol
          rcases hhb with ⟨_, ⟨v, hvC, _, hvx⟩, _⟩ | ⟨hblk, _, _⟩
          · exact ⟨v, (by simpa [refGraftUnitMap] using hmap) ▸ hvx, hvC⟩
          · obtain ⟨w, hwC, hwE⟩ := hunb; exact absurd hwE (hblk w hwC)
      let pick : RefGraftUnit V → ℕ := fun u => if h : u ∈ Su then (hex_v u h).choose else 0
      have hcard : Su.card ≤ (D.bag x).card :=
        Finset.card_le_card_of_injOn pick
          (fun u hu => by
            dsimp only [pick]; split_ifs with h'
            · exact (hex_v u h').choose_spec.1
            · exact absurd hu h')
          (fun u₁ hu₁ u₂ hu₂ heq => by
            by_contra hne_u
            have h1 : pick u₁ ∈ refGraftUnitVerts D u₁ := by
              dsimp only [pick]; split_ifs with h'; exact (hex_v u₁ h').choose_spec.2; exact absurd hu₁ h'
            have h2 : pick u₂ ∈ refGraftUnitVerts D u₂ := by
              dsimp only [pick]; split_ifs with h'; exact (hex_v u₂ h').choose_spec.2; exact absurd hu₂ h'
            exact Finset.disjoint_left.mp (refGraftUnits_disjoint_verts hD hpref hne hmin
              (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1 hne_u) h1 (heq ▸ h2))
      exact le_trans hcard (hWout x hxNotPref)
    have hSb_card : (S.filter fun u => match u with | .unblocked _ => false | .blocked _ => true).card ≤ 3 := by
      wr_set Sb := S.filter fun u => match u with | .unblocked _ => false | .blocked _ => true
      have hsub : Sb ⊆ (insert x (D.tree.children x)).image RefGraftUnit.blocked := by
        intro u hu
        obtain ⟨huS, htag⟩ := Finset.mem_filter.mp hu
        obtain ⟨huU, hmap⟩ := Finset.mem_filter.mp huS
        cases u with
        | unblocked _ => simp at htag
        | blocked b =>
          refine Finset.mem_image_of_mem _ ?_
          dsimp only [refGraftUnitMap] at hmap
          split_ifs at hmap with hbApp
          · subst hmap; exact Finset.mem_insert_self ..
          · cases hpb : D.tree.parent b with
            | none => rw [hpb] at hmap; subst hmap; exact Finset.mem_insert_self ..
            | some p =>
              rw [hpb] at hmap; subst hmap
              exact Finset.mem_insert_of_mem ((D.tree.mem_children_iff).mpr hpb)
      calc Sb.card ≤ ((insert x (D.tree.children x)).image RefGraftUnit.blocked).card := Finset.card_le_card hsub
        _ ≤ (insert x (D.tree.children x)).card := Finset.card_image_le
        _ ≤ (D.tree.children x).card + 1 := Finset.card_insert_le ..
        _ ≤ 3 := by have := hbin x; wr_omega
    have hpart : S.card = (S.filter fun u => match u with | .unblocked _ => true | .blocked _ => false).card +
        (S.filter fun u => match u with | .unblocked _ => false | .blocked _ => true).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun u => (match u with | .unblocked _ => true | .blocked _ => false) = true)
      rw [← h1]; congr 1 <;> (apply congrArg Finset.card; ext u; simp only [Finset.mem_filter]; cases u <;> simp)
    wr_omega

set_option maxHeartbeats 800000 in
/-- Generic constructive Lemma 5.23 for any per-interface grafted subtree builder `treeOf`
satisfying the Lemma 5.16 contract (`htreeOf_spec`). -/
theorem refGraft_lemma_5_23_of_treeOf
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {k c M : ℕ} (hM : 1 ≤ M)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hWall : D.WidthAtMost (leanDynWidth k + 1))
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ leanDynWidth k + 1)
    {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {mX : ℕ} (DX : RootedTD (Fin mX))
    (hDX : DX.IsRootedTD (torso G VG X) X) (hbinX : DX.tree.IsBinary)
    (hWX : DX.WidthAtMost (leanDynWidth k))
    (hhX : DX.tree.height DX.tree.root ≤ 48 * Nat.log 2 (M * (X.card + 1)) + leanDynWidth k + 52)
    (hmX : mX ≤ (2 ^ (leanDynWidth k + 2) + 1) * (14 * M * (X.card + 1)))
    (hXcard : X.card ≤ (leanDynWidth k + 1 + 1 + c) * Tpref.card + c)
    (leafOf : Finset ℕ → Fin mX)
    (hleafOf_spec : ∀ B ∈ refGraftAllIfaces G VG D Tpref X,
      DX.tree.children (leafOf B) = ∅ ∧ DX.bag (leafOf B) = B)
    (treeOf : Finset ℕ → BTree)
    (htreeOf_spec : ∀ B ∈ refGraftAllIfaces G VG D Tpref X,
      let ℓ := leanDynWidth k
      let tB := treeOf B
      let 𝒰B := refGraftInvIface G VG D Tpref X B
      B ⊆ tB.rootBag ∧ tB.ConnectedBags ∧
      (∀ v, v ∈ tB.allVerts ↔ v ∈ B ∨ ∃ u ∈ 𝒰B, v ∈ refGraftUnitVerts D u) ∧
      tB.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) ∧
      (∀ u ∈ 𝒰B, ∀ x ∈ refGraftUnitVerts D u, ∀ y ∈ VG, G.Adj x y → tB.ExistsBag (fun S => x ∈ S ∧ y ∈ S)) ∧
      tB.height ≤ (2 * Nat.log 2 (2 * 𝒰B.card * Fintype.card V + 1) + 6) +
        𝒰B.sup (refGraftUnitHeight G VG D Tpref X) ∧
      tB.potential ℓ ≤
        52 * gFun ℓ B.card * (∑ u ∈ 𝒰B, refGraftUnitHeight G VG D Tpref X u) +
        ∑ u ∈ 𝒰B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t) :
    let ℓ := leanDynWidth k
    let Ifaces := refGraftAllIfaces G VG D Tpref X
    let graft : Fin mX → Option BTree := fun u =>
      if h : ∃ B ∈ Ifaces, leafOf B = u then some (treeOf h.choose) else none
    let tFinal := rootedTDToBTree DX hbinX graft DX.tree.root
    let F' := exploration G VG D Tpref X \ Tpref
    tFinal.toRootedTD.IsRootedTD G VG ∧
    tFinal.toRootedTD.tree.IsBinary ∧
    tFinal.toRootedTD.WidthAtMost ℓ ∧
    (tdPotential ℓ D : ℤ) - (tdPotential ℓ tFinal.toRootedTD : ℤ) ≥
      (F'.card : ℤ) + (∑ t ∈ Tpref, D.tree.height t : ℤ) -
      (leanRefinePotConst M k c * (Tpref.card + ∑ a ∈ D.tree.appendices Tpref, D.tree.height a) *
        (Nat.log 2 (Fintype.card V) + 1) : ℤ) := by
  intro ℓ Ifaces graft tFinal F'
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨D.tree.root⟩
  have hleafOf_inj : Set.InjOn leafOf (Ifaces : Set (Finset ℕ)) := fun B₁ hB₁ B₂ hB₂ heq => by
    have h1 := (hleafOf_spec B₁ hB₁).2; have h2 := (hleafOf_spec B₂ hB₂).2; rw [← h1, ← h2, heq]
  have hB_card_le : ∀ B ∈ Ifaces, B.card ≤ ℓ + 1 := fun B hB => by
    rw [← (hleafOf_spec B hB).2]; exact hWX (leafOf B)
  have hgraft_leafOf : ∀ B (hB : B ∈ Ifaces), graft (leafOf B) = some (treeOf B) := fun B hB => by
    have hex : ∃ B' ∈ Ifaces, leafOf B' = leafOf B := ⟨B, hB, rfl⟩
    simp only [graft, hex, ↓reduceDIte]
    rw [hleafOf_inj hex.choose_spec.1 hB hex.choose_spec.2]
  have hgraft_some_iff : ∀ u g, graft u = some g ↔ ∃ B ∈ Ifaces, leafOf B = u ∧ g = treeOf B := by
    intro u g; constructor
    · intro hg; dsimp only [graft] at hg; split_ifs at hg with hex
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, (Option.some.inj hg).symm⟩
    · rintro ⟨B, hB, rfl, rfl⟩; exact hgraft_leafOf B hB
  have hunit_verts_nX : ∀ u ∈ refGraftUnits G VG D Tpref X, ∀ v ∈ refGraftUnitVerts D u, v ∉ X := by
    intro u hu v hv
    cases u with
    | unblocked C =>
      have hC : C ∈ collectedComps G VG D Tpref X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu
        rcases hu with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
        · cases hEq
      exact (Finset.mem_sdiff.mp (((mem_collectedComps_iff hD hpref hne hmin).mp hC).subset_vg_sdiff_X hD hpref hne hmin hv)).2
    | blocked b =>
      have hb : b ∈ blockages G VG D Tpref X := by
        simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu
        rcases hu with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
        · cases hEq; exact hb'.1
      exact Finset.disjoint_left.mp (lemma_4_13 hD hpref hmin (mem_blockages_iff.mp hb)) hv
  have hiface_sub_X : ∀ B ∈ Ifaces, B ⊆ X := fun B hB => by
    rw [← (hleafOf_spec B hB).2]; exact hDX.1 (leafOf B)
  have hsubX_root : DX.tree.subtree DX.tree.root = Finset.univ := by
    ext u; simp [RootedTree.mem_subtree_iff, DX.tree.root_ancestor]
  have hfp := refGraft_rootedTDToBTree_props hDX hbinX graft
    (fun u g hg => by obtain ⟨B, hB, rfl, _⟩ := (hgraft_some_iff u g).mp hg; exact (hleafOf_spec B hB).1)
    (fun u g hg => by obtain ⟨B, hB, _, rfl⟩ := (hgraft_some_iff u g).mp hg; exact (htreeOf_spec B hB).2.1)
    (fun u g hg => by obtain ⟨B, hB, rfl, rfl⟩ := (hgraft_some_iff u g).mp hg; rw [(hleafOf_spec B hB).2]; exact (htreeOf_spec B hB).1)
    (fun u g hg x hxX hxg => by
      obtain ⟨B, hB, rfl, rfl⟩ := (hgraft_some_iff u g).mp hg
      rw [(hleafOf_spec B hB).2]
      rcases ((htreeOf_spec B hB).2.2.1 x).mp hxg with hxB | ⟨u', hu', hxu'⟩
      · exact hxB
      · exact absurd hxX (hunit_verts_nX u' (Finset.mem_filter.mp hu').1 x hxu'))
    (fun u₁ g₁ u₂ g₂ hg1 hg2 hne_u x hx1 hx2 => by
      obtain ⟨B₁, hB₁, rfl, rfl⟩ := (hgraft_some_iff u₁ g₁).mp hg1
      obtain ⟨B₂, hB₂, rfl, rfl⟩ := (hgraft_some_iff u₂ g₂).mp hg2
      have hneB : B₁ ≠ B₂ := fun h => hne_u (h ▸ rfl)
      rcases ((htreeOf_spec B₁ hB₁).2.2.1 x).mp hx1 with hxB1 | ⟨w₁, hw₁, hxw₁⟩
      · exact hiface_sub_X B₁ hB₁ hxB1
      · rcases ((htreeOf_spec B₂ hB₂).2.2.1 x).mp hx2 with hxB2 | ⟨w₂, hw₂, hxw₂⟩
        · exact hiface_sub_X B₂ hB₂ hxB2
        · exfalso
          have hne_w : w₁ ≠ w₂ := fun h => hneB ((Finset.mem_filter.mp hw₁).2.symm.trans (h ▸ (Finset.mem_filter.mp hw₂).2))
          exact Finset.disjoint_left.mp (refGraftUnits_disjoint_verts hD hpref hne hmin
            (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 hne_w) hxw₁ hxw₂)
    DX.tree.root
  have hD'_allBags : tFinal.AllBags (fun S => S.card ≤ ℓ + 1 ∧ S ⊆ VG) :=
    hfp.2.2.1 _ (fun u _ => ⟨hWX u, (hDX.1 u).trans hmin.1.2.1⟩)
      (fun u _ g hg => by obtain ⟨B, hB, _, rfl⟩ := (hgraft_some_iff u g).mp hg; exact (htreeOf_spec B hB).2.2.2.1)
  have hD'_verts : ∀ v ∈ VG, v ∈ tFinal.allVerts := fun v hvVG => by
    rw [hfp.1, hsubX_root]
    by_cases hvX : v ∈ X
    · left; obtain ⟨u, hvu⟩ := hDX.2.1 v hvX
      exact (DX.mem_bags_iff).mpr ⟨u, Finset.mem_univ u, hvu⟩
    · right
      obtain ⟨C, hC, hvC⟩ := exists_collectedComp_of_mem_sdiff hD hpref hne hmin (Finset.mem_sdiff.mpr ⟨hvVG, hvX⟩)
      obtain ⟨w₀, hw₀U, hw₀V, _⟩ := exists_unit_of_collectedComp hD hpref hne hmin hC
      let B := refGraftUnitIface G VG D Tpref X w₀
      have hB : B ∈ Ifaces := Finset.mem_image_of_mem _ hw₀U
      refine ⟨leafOf B, Finset.mem_univ _, treeOf B, hgraft_leafOf B hB, ?_⟩
      exact ((htreeOf_spec B hB).2.2.1 v).mpr (Or.inr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀U, rfl⟩, hw₀V.symm ▸ hvC⟩)
  have hD'_edges : ∀ x ∈ VG, ∀ y ∈ VG, G.Adj x y → tFinal.ExistsBag (fun S => x ∈ S ∧ y ∈ S) := by
    intro x hxVG y hyVG hxy
    by_cases hxX : x ∈ X
    · by_cases hyX : y ∈ X
      · have htorso : (torso G VG X).Adj x y := by
          refine ⟨G.ne_of_adj hxy, hxX, hyX, SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_, ?_⟩
          · intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exact hxVG; exact hyVG
          · intro z hz _; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz; exact hz
        obtain ⟨t, hxt, hyt⟩ := hDX.2.2.1 x hxX y hyX htorso
        exact hfp.2.2.2.1 _ ⟨t, hsubX_root ▸ Finset.mem_univ t, hxt, hyt⟩
      · obtain ⟨C, hC, hyC⟩ := exists_collectedComp_of_mem_sdiff hD hpref hne hmin (Finset.mem_sdiff.mpr ⟨hyVG, hyX⟩)
        obtain ⟨w₀, hw₀U, hw₀V, _⟩ := exists_unit_of_collectedComp hD hpref hne hmin hC
        let B := refGraftUnitIface G VG D Tpref X w₀
        have hB : B ∈ Ifaces := Finset.mem_image_of_mem _ hw₀U
        have hex := (htreeOf_spec B hB).2.2.2.2.1 w₀ (Finset.mem_filter.mpr ⟨hw₀U, rfl⟩) y (hw₀V.symm ▸ hyC) x hxVG hxy.symm
        have hex' : (treeOf B).ExistsBag (fun S => x ∈ S ∧ y ∈ S) := by
          have hmono : ∀ (t : BTree) {P Q : Finset ℕ → Prop}, (∀ S, P S → Q S) → t.ExistsBag P → t.ExistsBag Q := by
            intro t; induction t with
            | leaf _ => intro _ _ h hP; exact h _ hP
            | unary _ _ ih => intro _ _ h hP; rcases hP with h1 | h2; exact Or.inl (h _ h1); exact Or.inr (ih h h2)
            | binary _ _ _ ihl ihr =>
              intro _ _ h hP; rcases hP with h1 | h2 | h3
              · exact Or.inl (h _ h1)
              · exact Or.inr (Or.inl (ihl h h2))
              · exact Or.inr (Or.inr (ihr h h3))
          exact hmono (treeOf B) (fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩) hex
        exact hfp.2.2.2.2.1 _ ⟨leafOf B, hsubX_root ▸ Finset.mem_univ _, treeOf B, hgraft_leafOf B hB, hex'⟩
    · obtain ⟨C, hC, hxC⟩ := exists_collectedComp_of_mem_sdiff hD hpref hne hmin (Finset.mem_sdiff.mpr ⟨hxVG, hxX⟩)
      obtain ⟨w₀, hw₀U, hw₀V, _⟩ := exists_unit_of_collectedComp hD hpref hne hmin hC
      let B := refGraftUnitIface G VG D Tpref X w₀
      have hB : B ∈ Ifaces := Finset.mem_image_of_mem _ hw₀U
      exact hfp.2.2.2.2.1 _ ⟨leafOf B, hsubX_root ▸ Finset.mem_univ _, treeOf B, hgraft_leafOf B hB,
        (htreeOf_spec B hB).2.2.2.2.1 w₀ (Finset.mem_filter.mpr ⟨hw₀U, rfl⟩) x (hw₀V.symm ▸ hxC) y hyVG hxy⟩
  have hD'_valid : tFinal.toRootedTD.IsRootedTD G VG :=
    tFinal.toRootedTD_isRootedTD
      (by have hmono : ∀ (t : BTree) {P Q : Finset ℕ → Prop}, (∀ S, P S → Q S) → t.AllBags P → t.AllBags Q := by
            intro t; induction t with
            | leaf _ => intro _ _ h hP; exact h _ hP
            | unary _ _ ih => intro _ _ h ⟨h1, h2⟩; exact ⟨h _ h1, ih h h2⟩
            | binary _ _ _ ihl ihr => intro _ _ h ⟨h1, h2, h3⟩; exact ⟨h _ h1, ihl h h2, ihr h h3⟩
          exact hmono tFinal (fun _ h => h.2) hD'_allBags)
      hD'_verts hD'_edges hfp.2.1
  refine ⟨hD'_valid, tFinal.toRootedTree_isBinary, fun i => (BTree.allBags_bagAt tFinal hD'_allBags i).1, ?_⟩
  -- Potential inequality: mirror `LeanRefineDyn.lean` using `refGraft_lemma_5_22_units`!
  rw [(BTree.toRootedTree_height_eq tFinal).2 ℓ]
  have hpot_split : tFinal.potential ℓ =
      (∑ u : Fin mX, gFun ℓ (DX.bag u).card * (rootedTDToBTree DX hbinX graft u).height) +
      ∑ B ∈ Ifaces, (treeOf B).potential ℓ := by
    rw [hfp.2.2.2.2.2.2 ℓ, hsubX_root]
    congr 1
    have hsplit_u : ∑ u : Fin mX, (match graft u with | none => 0 | some g => g.potential ℓ) =
        ∑ u ∈ Ifaces.image leafOf, (match graft u with | none => 0 | some g => g.potential ℓ) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu_not
      cases hg : graft u with
      | none => rfl
      | some g =>
        exfalso; obtain ⟨B, hB, rfl, _⟩ := (hgraft_some_iff u g).mp hg
        exact hu_not (Finset.mem_image_of_mem _ hB)
    refine hsplit_u.trans ?_
    rw [Finset.sum_image hleafOf_inj]
    exact Finset.sum_congr rfl fun B hB => by rw [hgraft_leafOf B hB]
  let App := D.tree.appendices Tpref
  let HX := 48 * Nat.log 2 (M * (X.card + 1)) + ℓ + 52
  let C_HX := 48 * (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 2) + ℓ + 52
  let C_Hlog := 2 * (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 4) + 6
  let Hlog := C_Hlog * (Nat.log 2 (Fintype.card V) + 1)
  have hX_le_T : X.card + 1 ≤ (ℓ + 3 + 2 * c) * Tpref.card := by
    have hTpos : 1 ≤ Tpref.card := hne.card_pos
    have h1 : (ℓ + 3 + 2 * c) * Tpref.card = (ℓ + 2 + c) * Tpref.card + (c + 1) * Tpref.card := by
      rw [← Nat.add_mul]; congr 1; wr_omega
    have h2 : c + 1 ≤ (c + 1) * Tpref.card := Nat.le_mul_of_pos_right _ hTpos
    have hX' : X.card ≤ (ℓ + 2 + c) * Tpref.card + c := hXcard
    wr_omega
  have hHX_le : HX ≤ C_HX * (Nat.log 2 (Fintype.card V) + 1) := by
    have hT_le_V : Tpref.card ≤ Fintype.card V := Finset.card_le_univ Tpref
    have hMX_le : M * (X.card + 1) ≤ (M * (ℓ + 3 + 2 * c)) * Fintype.card V := by
      calc M * (X.card + 1) ≤ M * ((ℓ + 3 + 2 * c) * Tpref.card) := Nat.mul_le_mul_left M hX_le_T
        _ ≤ M * ((ℓ + 3 + 2 * c) * Fintype.card V) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hT_le_V)
        _ = (M * (ℓ + 3 + 2 * c)) * Fintype.card V := (Nat.mul_assoc _ _ _).symm
    have hlog_mul : Nat.log 2 (M * (X.card + 1)) ≤ (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 2) * (Nat.log 2 (Fintype.card V) + 1) := by
      have h1 := Nat.log_mono_right (b := 2) hMX_le
      have hposA : 0 < M * (ℓ + 3 + 2 * c) := Nat.mul_pos hM (by wr_omega)
      have h2 : Nat.log 2 ((M * (ℓ + 3 + 2 * c)) * Fintype.card V) ≤
          Nat.log 2 (M * (ℓ + 3 + 2 * c)) + Nat.log 2 (Fintype.card V) + 1 := by
        have hlt1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M * (ℓ + 3 + 2 * c))
        have hlt2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)
        have hmul : (M * (ℓ + 3 + 2 * c)) * Fintype.card V <
            2 ^ (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + Nat.log 2 (Fintype.card V) + 2) := by
          calc _ < 2 ^ (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 1) * 2 ^ (Nat.log 2 (Fintype.card V) + 1) := Nat.mul_lt_mul'' hlt1 hlt2
            _ = _ := by rw [← Nat.pow_add]; congr 1; wr_omega
        have := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (Nat.mul_pos hposA hV_pos)) hmul; wr_omega
      have h3 : Nat.log 2 (M * (ℓ + 3 + 2 * c)) + Nat.log 2 (Fintype.card V) + 1 ≤
          (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 2) * (Nat.log 2 (Fintype.card V) + 1) := by
        rw [Nat.mul_succ]
        have : Nat.log 2 (Fintype.card V) ≤ (Nat.log 2 (M * (ℓ + 3 + 2 * c)) + 2) * Nat.log 2 (Fintype.card V) :=
          Nat.le_mul_of_pos_left _ (by wr_omega)
        wr_omega
      exact le_trans h1 (le_trans h2 h3)
    have h48 := Nat.mul_le_mul_left 48 hlog_mul
    have h52 : ℓ + 52 ≤ (ℓ + 52) * (Nat.log 2 (Fintype.card V) + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    dsimp only [HX, C_HX]
    rw [Nat.add_assoc (48 * _), Nat.add_assoc (48 * _), Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add h48 h52
  have hVG_le : VG.card ≤ (ℓ + 2) * Fintype.card V := by
    have hsub_VG : VG ⊆ D.bags Finset.univ := fun v hv => by
      obtain ⟨t, hvt⟩ := hD.2.1 v hv; exact (D.mem_bags_iff).mpr ⟨t, Finset.mem_univ t, hvt⟩
    calc VG.card ≤ (D.bags Finset.univ).card := Finset.card_le_card hsub_VG
      _ ≤ ∑ t : V, (D.bag t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : V, (ℓ + 2) := Finset.sum_le_sum fun t _ => by have := hWall t; wr_omega
      _ = Fintype.card V * (ℓ + 2) := by simp
      _ = (ℓ + 2) * Fintype.card V := Nat.mul_comm _ _
  have hinv_le : ∀ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).card ≤ (ℓ + 3) * Fintype.card V := fun B _ => by
    wr_set 𝒰B := refGraftInvIface G VG D Tpref X B
    have hpart : 𝒰B.card = (𝒰B.filter fun u => match u with | .unblocked _ => true | .blocked _ => false).card +
        (𝒰B.filter fun u => match u with | .unblocked _ => false | .blocked _ => true).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := 𝒰B)
        (p := fun u => (match u with | .unblocked _ => true | .blocked _ => false) = true)
      rw [← h1]; congr 1 <;> (apply congrArg Finset.card; ext u; simp only [Finset.mem_filter]; cases u <;> simp)
    have h1 : (𝒰B.filter fun u => match u with | .unblocked _ => true | .blocked _ => false).card ≤ VG.card := by
      wr_set Su := 𝒰B.filter fun u => match u with | .unblocked _ => true | .blocked _ => false
      have hne_v : ∀ u ∈ Su, (refGraftUnitVerts D u).Nonempty := fun u hu => by
        obtain ⟨huB, htag⟩ := Finset.mem_filter.mp hu
        cases u with
        | blocked _ => simp at htag
        | unblocked C =>
          have hC : C ∈ collectedComps G VG D Tpref X := by
            have huU := (Finset.mem_filter.mp huB).1
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
            rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
            · cases hEq
          exact ((mem_collectedComps_iff hD hpref hne hmin).mp hC).1
      let pick : RefGraftUnit V → ℕ := fun u => if h : u ∈ Su then (hne_v u h).choose else 0
      refine Finset.card_le_card_of_injOn pick (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
      · dsimp only [pick]; split_ifs with h'
        · cases u with
          | blocked _ => exact absurd (Finset.mem_filter.mp hu).2 (by simp)
          | unblocked C =>
            have hC : C ∈ collectedComps G VG D Tpref X := by
              have huU := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
              rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
              · cases hEq
            exact (Finset.mem_sdiff.mp (((mem_collectedComps_iff hD hpref hne hmin).mp hC).subset_vg_sdiff_X hD hpref hne hmin (hne_v _ h').choose_spec)).1
        · exact absurd hu h'
      · by_contra hne_u
        have hp1 : pick u₁ ∈ refGraftUnitVerts D u₁ := by
          dsimp only [pick]; split_ifs with h'; exact (hne_v u₁ h').choose_spec; exact absurd hu₁ h'
        have hp2 : pick u₂ ∈ refGraftUnitVerts D u₂ := by
          dsimp only [pick]; split_ifs with h'; exact (hne_v u₂ h').choose_spec; exact absurd hu₂ h'
        exact Finset.disjoint_left.mp (refGraftUnits_disjoint_verts hD hpref hne hmin
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1 hne_u) hp1 (heq ▸ hp2)
    have h2 : (𝒰B.filter fun u => match u with | .unblocked _ => false | .blocked _ => true).card ≤ Fintype.card V := by
      wr_set Sb := 𝒰B.filter fun u => match u with | .unblocked _ => false | .blocked _ => true
      have hsub : Sb ⊆ Finset.univ.image RefGraftUnit.blocked := fun u hu => by
        cases u with
        | unblocked _ => exact absurd (Finset.mem_filter.mp hu).2 (by simp)
        | blocked b => exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hmul : (ℓ + 3) * Fintype.card V = (ℓ + 2) * Fintype.card V + Fintype.card V := by ring
    wr_omega
  have hlog_Q : ∀ B ∈ Ifaces,
      2 * Nat.log 2 (2 * (refGraftInvIface G VG D Tpref X B).card * Fintype.card V + 1) + 6 ≤ Hlog := by
    intro B hB
    have h1 : 2 * (refGraftInvIface G VG D Tpref X B).card * Fintype.card V + 1 ≤
        (2 * (ℓ + 3 + 2 * c) + 2) * (Fintype.card V * Fintype.card V) := by
      have h2 := hinv_le B hB
      have h3 : 2 * (refGraftInvIface G VG D Tpref X B).card * Fintype.card V ≤
          2 * (ℓ + 3) * (Fintype.card V * Fintype.card V) := by
        calc _ ≤ 2 * ((ℓ + 3) * Fintype.card V) * Fintype.card V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
          _ = 2 * (ℓ + 3) * (Fintype.card V * Fintype.card V) := by ring
      have h4 : 1 ≤ Fintype.card V * Fintype.card V := Nat.mul_pos hV_pos hV_pos
      have h5 : (2 * (ℓ + 3 + 2 * c) + 2) * (Fintype.card V * Fintype.card V) =
          2 * (ℓ + 3) * (Fintype.card V * Fintype.card V) + (4 * c + 2) * (Fintype.card V * Fintype.card V) := by ring
      have h6 : 1 ≤ (4 * c + 2) * (Fintype.card V * Fintype.card V) := le_trans h4 (Nat.le_mul_of_pos_left _ (by wr_omega))
      wr_omega
    have hlt_pow : (2 * (ℓ + 3 + 2 * c) + 2) * (Fintype.card V * Fintype.card V) <
        2 ^ (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 2 * Nat.log 2 (Fintype.card V) + 3) := by
      have ha := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * (ℓ + 3 + 2 * c) + 2)
      have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)
      have hbb : Fintype.card V * Fintype.card V < 2 ^ (2 * Nat.log 2 (Fintype.card V) + 2) := by
        calc _ < 2 ^ (Nat.log 2 (Fintype.card V) + 1) * 2 ^ (Nat.log 2 (Fintype.card V) + 1) := Nat.mul_lt_mul'' hb hb
          _ = _ := by rw [← Nat.pow_add]; congr 1; wr_omega
      calc _ < 2 ^ (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 1) * 2 ^ (2 * Nat.log 2 (Fintype.card V) + 2) := Nat.mul_lt_mul'' ha hbb
        _ = _ := by rw [← Nat.pow_add]; congr 1; wr_omega
    have hlog_le := Nat.log_lt_of_lt_pow (by wr_omega) (lt_of_le_of_lt h1 hlt_pow)
    have hmul_dom : Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 2 * Nat.log 2 (Fintype.card V) + 2 ≤
        (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 4) * (Nat.log 2 (Fintype.card V) + 1) := by
      rw [Nat.mul_succ]
      have : 2 * Nat.log 2 (Fintype.card V) ≤ (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 4) * Nat.log 2 (Fintype.card V) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    have h2dom := le_trans (show 2 * Nat.log 2 (2 * (refGraftInvIface G VG D Tpref X B).card * Fintype.card V + 1) ≤
        2 * (Nat.log 2 (2 * (ℓ + 3 + 2 * c) + 2) + 2 * Nat.log 2 (Fintype.card V) + 2) by wr_omega)
      (Nat.mul_le_mul_left 2 hmul_dom)
    have h6 : 6 ≤ 6 * (Nat.log 2 (Fintype.card V) + 1) := Nat.le_mul_of_pos_right 6 (by wr_omega)
    dsimp only [Hlog, C_Hlog]; conv_rhs => rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add h2dom h6
  -- Bound `∑ B ∈ Ifaces, (refGraftInvIface B).sup refGraftUnitHeight`:
  have hsum_sup : ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) ≤
      (c + ℓ + 3) ^ (2 * k + 2) * ∑ a ∈ App, D.tree.height a := by
    have hex_aB : ∀ B ∈ Ifaces, ∃ a ∈ App,
        B ∈ (((X ∩ D.component a) ∪ D.adhesion a).powerset.filter fun S => S.card ≤ 2 * k + 2) ∧
        (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) ≤ D.tree.height a := by
      intro B hB
      have hneB : (refGraftInvIface G VG D Tpref X B).Nonempty := by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB; exact ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      obtain ⟨uB, huB, hsup_eq⟩ := Finset.exists_mem_eq_sup _ hneB (refGraftUnitHeight G VG D Tpref X)
      obtain ⟨huU, hu_eq⟩ := Finset.mem_filter.mp huB
      cases uB with
      | unblocked C =>
        have hC_and : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
          rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
          · cases hEq
        have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC_and.1
        obtain ⟨a, ha_app, ha_anc, hC_sub⟩ := collectedComp_subset_appendix_component hD hpref hne hmin hcol
        refine ⟨a, ha_app, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
        · intro v hv
          rw [← hu_eq] at hv
          have hvX : v ∈ X := collInterface_subset_X hD hpref hne hmin hcol (by simpa [collInterface, hC_and.2, refGraftUnitIface] using hv)
          obtain ⟨hvVG, _, w, hwC, hvw⟩ := mem_openNeigh_iff.mp hv
          by_cases hvAdh : v ∈ D.adhesion a
          · exact Finset.mem_union_right _ hvAdh
          · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX, ?_⟩)
            by_contra hvNotCmp
            exact D.component_separation hD a w (hC_sub hwC) v
              (Finset.mem_sdiff.mpr ⟨hvVG, fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hvNotCmp h1; exact hvAdh h2⟩)
              hvw
        · rw [← hu_eq]
          have := collWeight_le hD hpref hne hmin hcol
          simpa [collWeight, collInterface, hC_and.2, refGraftUnitIface] using this
        · rw [hsup_eq]; exact D.tree.height_le_of_ancestor ha_anc
      | blocked b =>
        have hb_and : b ∈ blockages G VG D Tpref X ∧ D.adhesion b ⊆ X := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
          rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
          · cases hEq; exact hb'
        have hex_a : ∃ a ∈ App, D.tree.Ancestor a b := by
          suffices h : ∀ d : ℕ, ∀ z : V, D.tree.depth z = d → z ∉ Tpref → ∃ a ∈ App, D.tree.Ancestor a z from
            h (D.tree.depth b) b rfl (mem_blockages_iff.mp hb_and.1).1.1
          intro d; induction d with
          | zero =>
            intro z hz hnot
            exact absurd ((D.tree.depth_eq_zero_iff).mp hz ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
          | succ d ih =>
            intro z hz hnot
            cases hpz : D.tree.parent z with
            | none => exact absurd (D.tree.parent_eq_none_iff.mp hpz ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne) hnot
            | some p =>
              by_cases hpP : p ∈ Tpref
              · exact ⟨z, (D.tree.mem_appendices_iff).mpr ⟨hnot, p, hpP, hpz⟩, D.tree.ancestor_refl z⟩
              · obtain ⟨a, ha, hap⟩ := ih p (by have := D.tree.depth_eq_succ_of_parent hpz; wr_omega) hpP
                exact ⟨a, ha, D.tree.ancestor_trans hap (D.tree.ancestor_of_parent hpz)⟩
        obtain ⟨a, ha_app, hab⟩ := hex_a
        refine ⟨a, ha_app, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
        · intro v hv
          rw [← hu_eq] at hv
          obtain ⟨hvb, hvX⟩ := Finset.mem_inter.mp hv
          by_cases hvAdh : v ∈ D.adhesion a
          · exact Finset.mem_union_right _ hvAdh
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX,
              (D.mem_component_iff).mpr ⟨⟨b, hab, hvb⟩, hvAdh⟩⟩)
        · rw [← hu_eq]; exact refGraft_blocked_bag_inter_X_card_le hD hmin hb_and.1
        · rw [hsup_eq]; exact D.tree.height_le_of_ancestor hab
    let appOf : Finset ℕ → V := fun B => if h : B ∈ Ifaces then (hex_aB B h).choose else D.tree.root
    have hfib : ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) ≤
        ∑ a ∈ App, ∑ B ∈ Ifaces.filter (fun B => appOf B = a), D.tree.height a := by
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := Ifaces) (t := App) (g := appOf)
        (fun B hB => by simp only [appOf, hB, ↓reduceDIte]; exact (hex_aB B hB).choose_spec.1)
        (fun B => (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X))).symm
      rw [hpart]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun B hB => ?_
      obtain ⟨hBI, hmap⟩ := Finset.mem_filter.mp hB
      have ha_eq : (hex_aB B hBI).choose = a := by simpa only [appOf, hBI, ↓reduceDIte] using hmap
      exact ha_eq ▸ (hex_aB B hBI).choose_spec.2.2
    calc _ ≤ ∑ a ∈ App, (Ifaces.filter (fun B => appOf B = a)).card * D.tree.height a := by
          refine le_trans hfib (le_of_eq (Finset.sum_congr rfl fun a _ => by simp))
      _ ≤ ∑ a ∈ App, (c + ℓ + 3) ^ (2 * k + 2) * D.tree.height a := by
          refine Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _ ?_
          wr_set Sa := (X ∩ D.component a) ∪ D.adhesion a
          have hSa : Sa.card ≤ c + ℓ + 2 := by
            have h1 := Finset.card_union_le (X ∩ D.component a) (D.adhesion a)
            have h2 := hmin.2.1.2 a ha
            have h3 := le_trans (Finset.card_le_card (D.adhesion_subset_bag a))
              (hWout a ((D.tree.mem_appendices_iff).mp ha).1)
            dsimp only [Sa]; wr_omega
          have hsub_a : Ifaces.filter (fun B => appOf B = a) ⊆
              Sa.powerset.filter (fun S => S.card ≤ 2 * k + 2) := fun B hB => by
            obtain ⟨hBI, hmap⟩ := Finset.mem_filter.mp hB
            have ha_eq : (hex_aB B hBI).choose = a := by simpa only [appOf, hBI, ↓reduceDIte] using hmap
            dsimp only [Sa]; rw [← ha_eq]; exact (hex_aB B hBI).choose_spec.2.1
          calc (Ifaces.filter (fun B => appOf B = a)).card
              ≤ (Sa.powerset.filter (fun S => S.card ≤ 2 * k + 2)).card := Finset.card_le_card hsub_a
            _ ≤ (Sa.card + 1) ^ (2 * k + 2) := card_powerset_filter_le Sa (2 * k + 2)
            _ ≤ (c + ℓ + 3) ^ (2 * k + 2) := Nat.pow_le_pow_left (by wr_omega) _
      _ = (c + ℓ + 3) ^ (2 * k + 2) * ∑ a ∈ App, D.tree.height a := (Finset.mul_sum ..).symm
  -- Claim 5.24 (DX contribution):
  have hclaim_5_24 :
      (∑ u : Fin mX, gFun ℓ (DX.bag u).card * (rootedTDToBTree DX hbinX graft u).height) ≤
      gFun ℓ (ℓ + 1) * (
        14 * M * (2 ^ (ℓ + 2) + 1) * (ℓ + 3 + 2 * c) * (C_HX + C_Hlog) * Tpref.card +
        (c + ℓ + 3) ^ (2 * k + 2) * C_HX * ∑ a ∈ App, D.tree.height a) *
      (Nat.log 2 (Fintype.card V) + 1) := by
    have hstep1 : ∑ u : Fin mX, gFun ℓ (DX.bag u).card * (rootedTDToBTree DX hbinX graft u).height ≤
        gFun ℓ (ℓ + 1) * ∑ u : Fin mX, (rootedTDToBTree DX hbinX graft u).height := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (gFun_mono (hWX u))
    have hu_h : ∀ u : Fin mX, (rootedTDToBTree DX hbinX graft u).height ≤
        (HX + Hlog) + ∑ B ∈ Ifaces.filter (fun B => leafOf B ∈ DX.tree.subtree u),
          (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
      intro u
      have hp_u := (refGraft_rootedTDToBTree_props hDX hbinX graft
        (fun v g hg => by obtain ⟨B, hB, rfl, _⟩ := (hgraft_some_iff v g).mp hg; exact (hleafOf_spec B hB).1)
        (fun v g hg => by obtain ⟨B, hB, _, rfl⟩ := (hgraft_some_iff v g).mp hg; exact (htreeOf_spec B hB).2.1)
        (fun v g hg => by obtain ⟨B, hB, rfl, rfl⟩ := (hgraft_some_iff v g).mp hg; rw [(hleafOf_spec B hB).2]; exact (htreeOf_spec B hB).1)
        (fun v g hg x hxX hxg => by
          obtain ⟨B, hB, rfl, rfl⟩ := (hgraft_some_iff v g).mp hg
          rw [(hleafOf_spec B hB).2]
          rcases ((htreeOf_spec B hB).2.2.1 x).mp hxg with hxB | ⟨u', hu', hxu'⟩
          · exact hxB
          · exact absurd hxX (hunit_verts_nX u' (Finset.mem_filter.mp hu').1 x hxu'))
        (fun u₁ g₁ u₂ g₂ hg1 hg2 hne_u x hx1 hx2 => by
          obtain ⟨B₁, hB₁, rfl, rfl⟩ := (hgraft_some_iff u₁ g₁).mp hg1
          obtain ⟨B₂, hB₂, rfl, rfl⟩ := (hgraft_some_iff u₂ g₂).mp hg2
          have hneB : B₁ ≠ B₂ := fun h => hne_u (h ▸ rfl)
          rcases ((htreeOf_spec B₁ hB₁).2.2.1 x).mp hx1 with hxB1 | ⟨w₁, hw₁, hxw₁⟩
          · exact hiface_sub_X B₁ hB₁ hxB1
          · rcases ((htreeOf_spec B₂ hB₂).2.2.1 x).mp hx2 with hxB2 | ⟨w₂, hw₂, hxw₂⟩
            · exact hiface_sub_X B₂ hB₂ hxB2
            · exfalso
              have hne_w : w₁ ≠ w₂ := fun h => hneB ((Finset.mem_filter.mp hw₁).2.symm.trans (h ▸ (Finset.mem_filter.mp hw₂).2))
              exact Finset.disjoint_left.mp (refGraftUnits_disjoint_verts hD hpref hne hmin
                (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 hne_w) hxw₁ hxw₂)
        u).2.2.2.2.2.1
      have hDX_u : DX.tree.height u ≤ HX := le_trans (DX.tree.height_le_of_ancestor (DX.tree.root_ancestor u)) hhX
      have hsup_le : (DX.tree.subtree u).sup (fun v => match graft v with | none => 0 | some g => g.height) ≤
          Hlog + ∑ B ∈ Ifaces.filter (fun B => leafOf B ∈ DX.tree.subtree u),
            (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
        apply Finset.sup_le; intro v hv
        cases hg : graft v with
        | none => exact Nat.zero_le _
        | some g =>
          obtain ⟨B, hB, rfl, rfl⟩ := (hgraft_some_iff v g).mp hg
          have h1 := (htreeOf_spec B hB).2.2.2.2.2.1
          have h2 := hlog_Q B hB
          have h3 : (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) ≤
              ∑ B' ∈ Ifaces.filter (fun B' => leafOf B' ∈ DX.tree.subtree u),
                (refGraftInvIface G VG D Tpref X B').sup (refGraftUnitHeight G VG D Tpref X) :=
            Finset.single_le_sum (f := fun B' => (refGraftInvIface G VG D Tpref X B').sup (refGraftUnitHeight G VG D Tpref X))
              (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hB, hv⟩)
          dsimp only; wr_omega
      have hcomb := Nat.add_le_add hDX_u hsup_le
      rw [← Nat.add_assoc] at hcomb; exact le_trans hp_u hcomb
    have hanc_card : ∀ v : Fin mX, ((Finset.univ : Finset (Fin mX)).filter (fun u => v ∈ DX.tree.subtree u)).card ≤ HX := by
      intro v
      have hcard_d : ((Finset.univ : Finset (Fin mX)).filter (fun u => v ∈ DX.tree.subtree u)).card ≤
          (Finset.range (DX.tree.depth v + 1)).card :=
        Finset.card_le_card_of_injOn DX.tree.depth
          (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (DX.tree.depth_le_of_ancestor
            ((DX.tree.mem_subtree_iff).mp (Finset.mem_filter.mp hu).2))))
          (fun u₁ hu₁ u₂ hu₂ hdeq => by
            have h1 := (DX.tree.mem_subtree_iff).mp (Finset.mem_filter.mp hu₁).2
            have h2 := (DX.tree.mem_subtree_iff).mp (Finset.mem_filter.mp hu₂).2
            rcases DX.tree.ancestor_total h1 h2 with h | h
            · exact DX.tree.eq_of_ancestor_of_depth_eq h hdeq
            · exact (DX.tree.eq_of_ancestor_of_depth_eq h hdeq.symm).symm)
      rw [Finset.card_range] at hcard_d
      have hinv : ∀ d : ℕ, ∀ w : Fin mX, DX.tree.depth w = d →
          DX.tree.depth w + DX.tree.height w ≤ DX.tree.height DX.tree.root := by
        intro d; induction d with
        | zero => intro w hw; rw [(DX.tree.depth_eq_zero_iff).mp hw, RootedTree.depth_root]; wr_omega
        | succ d ihd =>
          intro w hw
          cases hpw : DX.tree.parent w with
          | none => rw [DX.tree.parent_eq_none_iff.mp hpw, RootedTree.depth_root] at hw; wr_omega
          | some p =>
            have hdp := DX.tree.depth_eq_succ_of_parent hpw
            have ihp := ihd p (by wr_omega)
            have hch : w ∈ DX.tree.children p := (DX.tree.mem_children_iff).mpr hpw
            have hhp : DX.tree.height w + 1 ≤ DX.tree.height p := by
              rw [DX.tree.height_eq_succ_sup_children ⟨w, hch⟩]
              have := Finset.le_sup (f := DX.tree.height) hch; wr_omega
            wr_omega
      have hinv_v := hinv (DX.tree.depth v) v rfl
      have h1v := DX.tree.one_le_height v
      dsimp only [HX] at *; wr_omega
    have hsum_u : ∑ u : Fin mX, (rootedTDToBTree DX hbinX graft u).height ≤
        mX * (HX + Hlog) + HX * ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
      calc _ ≤ ∑ u : Fin mX, ((HX + Hlog) + ∑ B ∈ Ifaces.filter (fun B => leafOf B ∈ DX.tree.subtree u),
              (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X)) := Finset.sum_le_sum fun u _ => hu_h u
        _ = mX * (HX + Hlog) + ∑ u : Fin mX, ∑ B ∈ Ifaces.filter (fun B => leafOf B ∈ DX.tree.subtree u),
              (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ mX * (HX + Hlog) + HX * ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
            apply Nat.add_le_add_left
            have hswap : ∑ u : Fin mX, ∑ B ∈ Ifaces.filter (fun B => leafOf B ∈ DX.tree.subtree u),
                  (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) =
                ∑ B ∈ Ifaces, ((Finset.univ : Finset (Fin mX)).filter (fun u => leafOf B ∈ DX.tree.subtree u)).card *
                  (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) := by
              simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            rw [hswap, Finset.mul_sum]
            exact Finset.sum_le_sum fun B _ => Nat.mul_le_mul_right _ (hanc_card (leafOf B))
    have hmX_bound : mX ≤ 14 * M * (2 ^ (ℓ + 2) + 1) * (ℓ + 3 + 2 * c) * Tpref.card := by
      calc mX ≤ (2 ^ (ℓ + 2) + 1) * (14 * M * (X.card + 1)) := hmX
        _ ≤ (2 ^ (ℓ + 2) + 1) * (14 * M * ((ℓ + 3 + 2 * c) * Tpref.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX_le_T)
        _ = _ := by ring
    have hterm1 : mX * (HX + Hlog) ≤
        14 * M * (2 ^ (ℓ + 2) + 1) * (ℓ + 3 + 2 * c) * (C_HX + C_Hlog) * Tpref.card *
          (Nat.log 2 (Fintype.card V) + 1) := by
      have hsum_H : HX + Hlog ≤ (C_HX + C_Hlog) * (Nat.log 2 (Fintype.card V) + 1) := by
        calc HX + Hlog ≤ C_HX * (Nat.log 2 (Fintype.card V) + 1) + C_Hlog * (Nat.log 2 (Fintype.card V) + 1) := Nat.add_le_add_right hHX_le Hlog
          _ = _ := (Nat.add_mul ..).symm
      calc mX * (HX + Hlog) ≤ _ * _ := Nat.mul_le_mul hmX_bound hsum_H
        _ = _ := by ring
    have hterm2 : HX * ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X) ≤
        (c + ℓ + 3) ^ (2 * k + 2) * C_HX * (∑ a ∈ App, D.tree.height a) *
          (Nat.log 2 (Fintype.card V) + 1) := by
      calc _ ≤ (C_HX * (Nat.log 2 (Fintype.card V) + 1)) * ((c + ℓ + 3) ^ (2 * k + 2) * ∑ a ∈ App, D.tree.height a) :=
            Nat.mul_le_mul hHX_le hsum_sup
        _ = _ := by ring
    calc _ ≤ gFun ℓ (ℓ + 1) * (mX * (HX + Hlog) + HX * ∑ B ∈ Ifaces, (refGraftInvIface G VG D Tpref X B).sup (refGraftUnitHeight G VG D Tpref X)) :=
          le_trans hstep1 (Nat.mul_le_mul_left _ hsum_u)
      _ ≤ gFun ℓ (ℓ + 1) * (_ + _) := Nat.mul_le_mul_left _ (Nat.add_le_add hterm1 hterm2)
      _ = _ := by rw [← Nat.add_mul, ← Nat.mul_assoc]
  -- Claim 5.25 + 5.26 (grafted trees contribution):
  have hsum_tB_pot : ∑ B ∈ Ifaces, (treeOf B).potential ℓ ≤
      52 * (∑ u ∈ refGraftUnits G VG D Tpref X, gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u) +
      ∑ u ∈ refGraftUnits G VG D Tpref X, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
    have h1 := Finset.sum_le_sum fun B hB => (htreeOf_spec B hB).2.2.2.2.2.2
    rw [Finset.sum_add_distrib] at h1
    have hf1 : ∑ B ∈ Ifaces, 52 * gFun ℓ B.card * (∑ u ∈ refGraftInvIface G VG D Tpref X B, refGraftUnitHeight G VG D Tpref X u) =
        52 * ∑ u ∈ refGraftUnits G VG D Tpref X, gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u := by
      have hcong : ∀ B ∈ Ifaces, 52 * gFun ℓ B.card * (∑ u ∈ refGraftInvIface G VG D Tpref X B, refGraftUnitHeight G VG D Tpref X u) =
          52 * ∑ u ∈ refGraftInvIface G VG D Tpref X B, gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u := by
        intro B _; rw [Nat.mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum]; congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem _ hu) _
    have hf2 : ∑ B ∈ Ifaces, ∑ u ∈ refGraftInvIface G VG D Tpref X B, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t =
        ∑ u ∈ refGraftUnits G VG D Tpref X, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t :=
      Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem _ hu) _
    rwa [hf1, hf2] at h1
  have h522 := refGraft_lemma_5_22_units hD hbin hpref hne hWout hmin
  have hclaim_5_25 :
      52 * (∑ u ∈ refGraftUnits G VG D Tpref X, gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u) ≤
      52 * (ℓ + 4) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) +
      52 * (ℓ + 4) * gFun ℓ (ℓ + 1) * (∑ a ∈ App, D.tree.height a) := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := refGraftUnits G VG D Tpref X) (t := F' ∪ App)
      (g := refGraftUnitMap G VG D Tpref X) (fun u hu => (h522.1 u hu).1)
      (fun u => gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u)).symm
    rw [hfib, (Finset.union_sdiff_self_eq_union).symm, Finset.sum_union disjoint_sdiff_self_right, Nat.mul_add]
    apply Nat.add_le_add
    · rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left 52 ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hxF' => ?_
      calc _ ≤ ∑ _u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => refGraftUnitMap G VG D Tpref X u = x),
              gFun ℓ ((D.bag x).card - 1) * D.tree.height x :=
            Finset.sum_le_sum fun u hu => by
              obtain ⟨huU, hmap⟩ := Finset.mem_filter.mp hu
              have hspec := h522.1 u huU
              have hlt := hspec.2.2 (hmap.symm ▸ hxF')
              rw [hmap] at hlt
              exact Nat.mul_le_mul (gFun_mono (by wr_omega)) (hmap ▸ hspec.2.1)
        _ = ((refGraftUnits G VG D Tpref X).filter (fun u => refGraftUnitMap G VG D Tpref X u = x)).card *
              (gFun ℓ ((D.bag x).card - 1) * D.tree.height x) := by simp
        _ ≤ (ℓ + 4) * (gFun ℓ ((D.bag x).card - 1) * D.tree.height x) :=
            Nat.mul_le_mul_right _ (h522.2 x (Finset.mem_union_left _ hxF'))
    · have hsub_App : ∑ x ∈ App \ F',
            ∑ u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => refGraftUnitMap G VG D Tpref X u = x),
              gFun ℓ (refGraftUnitIface G VG D Tpref X u).card * refGraftUnitHeight G VG D Tpref X u ≤
          (ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ a ∈ App, D.tree.height a := by
        calc _ ≤ ∑ x ∈ App \ F', (ℓ + 4) * gFun ℓ (ℓ + 1) * D.tree.height x :=
              Finset.sum_le_sum fun x hx => by
                have hxApp : x ∈ App := (Finset.mem_sdiff.mp hx).1
                calc _ ≤ ∑ _u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => refGraftUnitMap G VG D Tpref X u = x),
                        gFun ℓ (ℓ + 1) * D.tree.height x :=
                      Finset.sum_le_sum fun u hu => by
                        obtain ⟨huU, hmap⟩ := Finset.mem_filter.mp hu
                        have hcard_le : (refGraftUnitIface G VG D Tpref X u).card ≤ ℓ + 1 :=
                          hB_card_le _ (Finset.mem_image_of_mem _ huU)
                        exact Nat.mul_le_mul (gFun_mono hcard_le) (hmap ▸ (h522.1 u huU).2.1)
                  _ = ((refGraftUnits G VG D Tpref X).filter (fun u => refGraftUnitMap G VG D Tpref X u = x)).card *
                        (gFun ℓ (ℓ + 1) * D.tree.height x) := by simp
                  _ ≤ (ℓ + 4) * (gFun ℓ (ℓ + 1) * D.tree.height x) :=
                      Nat.mul_le_mul_right _ (h522.2 x (Finset.mem_union_right _ hxApp))
                  _ = (ℓ + 4) * gFun ℓ (ℓ + 1) * D.tree.height x := (Nat.mul_assoc ..).symm
          _ = (ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ x ∈ App \ F', D.tree.height x := (Finset.mul_sum ..).symm
          _ ≤ (ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ a ∈ App, D.tree.height a :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _))
      calc _ ≤ 52 * ((ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ a ∈ App, D.tree.height a) := Nat.mul_le_mul_left 52 hsub_App
        _ = 52 * (ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ a ∈ App, D.tree.height a := by ring
  -- Claim 5.26:
  have h511 := lemma_5_11 hD hpref hne hmin
  have hclaim_5_26 :
      (∑ u ∈ refGraftUnits G VG D Tpref X, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t) ≤
      (ℓ + 1) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) +
      setPotential ℓ D (Finset.univ \ exploration G VG D Tpref X) := by
    let F := exploration G VG D Tpref X
    have hswap : ∑ u ∈ refGraftUnits G VG D Tpref X, ∑ t ∈ refGraftUnitNodes G VG D Tpref X u,
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t =
        ∑ t : V, ∑ u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u),
          gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t := by
      have h1 : ∀ u ∈ refGraftUnits G VG D Tpref X,
          ∑ t ∈ refGraftUnitNodes G VG D Tpref X u, gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t =
          ∑ t : V, if t ∈ refGraftUnitNodes G VG D Tpref X u then
            gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t else 0 := fun u _ => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_filter]
    rw [hswap]
    have huniv_part : (Finset.univ : Finset V) = (Tpref ∪ F') ∪ (Finset.univ \ F) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff, F']
      by_cases htF : t ∈ F
      · left; by_cases htP : t ∈ Tpref; exact Or.inl htP; exact Or.inr ⟨htF, htP⟩
      · exact Or.inr htF
    have hdisj1 : Disjoint (Tpref ∪ F') (Finset.univ \ F) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      have htF : t ∈ F := by
        rcases Finset.mem_union.mp ht1 with hP | hF'
        · exact pref_subset_exploration hpref X hP
        · exact (Finset.mem_sdiff.mp hF').1
      exact (Finset.mem_sdiff.mp ht2).2 htF
    have hdisj2 : Disjoint Tpref F' := Finset.disjoint_left.mpr fun t htP htF' => (Finset.mem_sdiff.mp htF').2 htP
    conv_lhs => rw [huniv_part, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    -- Zero on `Tpref`:
    have hTpref_zero : ∑ t ∈ Tpref, ∑ u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u),
        gFun ℓ (refGraftUnitBag G VG D Tpref X u t).card * D.tree.height t = 0 := by
      refine Finset.sum_eq_zero fun t htP => Finset.sum_eq_zero fun u hu => ?_
      exfalso
      obtain ⟨huU, htN⟩ := Finset.mem_filter.mp hu
      cases u with
      | unblocked C =>
        have hC : C ∈ collectedComps G VG D Tpref X := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
          rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
          · cases hEq
        exact (compNodes_subtree_props hD hpref hne hmin ((mem_collectedComps_iff hD hpref hne hmin).mp hC)).2.2.2 t htN htP
      | blocked b =>
        have hbB : b ∈ blockages G VG D Tpref X := by
          simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
          rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
          · cases hEq; exact hb'.1
        exact (mem_blockages_iff.mp hbB).1.1 (D.tree.ancestor_mem_of_isPrefix hpref htP ((D.tree.mem_subtree_iff).mp htN))
    rw [hTpref_zero, zero_add]
    apply Nat.add_le_add
    · -- On `F'`: only unblocked units appear, and `h511` bounds multiplicity `≤ ℓ + 1` and bag size `≤ |bag t| - 1`!
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t htF' => ?_
      have htF : t ∈ F := (Finset.mem_sdiff.mp htF').1
      have hsub_u : ((refGraftUnits G VG D Tpref X).filter fun u => t ∈ refGraftUnitNodes G VG D Tpref X u) ⊆
          ((collectedComps G VG D Tpref X).filter fun C => t ∈ compNodes G VG D Tpref X C).image RefGraftUnit.unblocked := by
        intro u hu
        obtain ⟨huU, htN⟩ := Finset.mem_filter.mp hu
        cases u with
        | unblocked C =>
          have hC : C ∈ collectedComps G VG D Tpref X := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
            rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
            · cases hEq
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, htN⟩)
        | blocked b =>
          exfalso
          have hbB : b ∈ blockages G VG D Tpref X := by
            simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
            rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
            · cases hEq; exact hb'.1
          have hbF : b ∈ F := D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) htF
            ((D.tree.mem_subtree_iff).mp htN)
          exact (D.tree.mem_appendices_iff.mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)).1 hbF
      have hcard_le : ((refGraftUnits G VG D Tpref X).filter fun u => t ∈ refGraftUnitNodes G VG D Tpref X u).card ≤ ℓ + 1 := by
        calc _ ≤ (((collectedComps G VG D Tpref X).filter fun C => t ∈ compNodes G VG D Tpref X C).image RefGraftUnit.unblocked).card := Finset.card_le_card hsub_u
          _ ≤ ((collectedComps G VG D Tpref X).filter fun C => t ∈ compNodes G VG D Tpref X C).card := Finset.card_image_le
          _ ≤ (D.bag t).card := h511.2.1 t htF
          _ ≤ ℓ + 1 := hWout t (Finset.mem_sdiff.mp htF').2
      calc _ ≤ ∑ _u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u),
              gFun ℓ ((D.bag t).card - 1) * D.tree.height t :=
            Finset.sum_le_sum fun u hu => by
              obtain ⟨huU, htN⟩ := Finset.mem_filter.mp hu
              cases u with
              | unblocked C =>
                have hC : C ∈ collectedComps G VG D Tpref X := by
                  simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
                  rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'.1
                  · cases hEq
                have hlt := (h511.1 C hC ⟨t, htN⟩).1 htF
                dsimp only [refGraftUnitBag]
                exact Nat.mul_le_mul_right _ (gFun_mono (by change (compBag G VG D Tpref X C t).card < (D.bag t).card at hlt; wr_omega))
              | blocked b =>
                exfalso
                have hbB : b ∈ blockages G VG D Tpref X := by
                  simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
                  rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
                  · cases hEq; exact hb'.1
                have hbF : b ∈ F := D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) htF
                  ((D.tree.mem_subtree_iff).mp htN)
                exact (D.tree.mem_appendices_iff.mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hbB)).1 hbF
        _ = ((refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u)).card *
              (gFun ℓ ((D.bag t).card - 1) * D.tree.height t) := by simp
        _ ≤ (ℓ + 1) * (gFun ℓ ((D.bag t).card - 1) * D.tree.height t) := Nat.mul_le_mul_right _ hcard_le
    · -- On `Finset.univ \ F`: every `t ∉ F` belongs to AT MOST ONE unit's node set!
      unfold setPotential nodePotential
      refine Finset.sum_le_sum fun t htNotF => ?_
      have htNotF' : t ∉ F := (Finset.mem_sdiff.mp htNotF).2
      -- Any two units containing `t ∉ F` must both contain the unique blockage `b` ancestor of `t`!
      have huniq : ((refGraftUnits G VG D Tpref X).filter fun u => t ∈ refGraftUnitNodes G VG D Tpref X u).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
        obtain ⟨hu1U, ht1⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨hu2U, ht2⟩ := Finset.mem_filter.mp hu₂
        -- Find the unique blockage `b ∈ blockages` ancestor of `t`!
        have hex_b : ∀ u ∈ refGraftUnits G VG D Tpref X, t ∈ refGraftUnitNodes G VG D Tpref X u →
            ∃ b ∈ blockages G VG D Tpref X, D.tree.Ancestor b t ∧
              (match u with | .unblocked C => b ∈ assocBlockages G VG D Tpref X C | .blocked b' => b = b') := by
          intro u huU htN
          cases u with
          | unblocked C =>
            have hC_and : C ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
              rcases huU with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
              · cases hEq
            simp only [refGraftUnitNodes, compNodes, hC_and.2, ↓reduceIte, Finset.mem_union,
              Finset.mem_filter, Finset.mem_biUnion] at htN
            rcases htN with ⟨htF, _⟩ | ⟨b, hbA, hbt⟩
            · exact absurd htF htNotF'
            · have hcol := (mem_collectedComps_iff hD hpref hne hmin).mp hC_and.1
              exact ⟨b, (assocBlockages_spec hD hpref hne hmin hcol hC_and.2 hbA).1, (D.tree.mem_subtree_iff).mp hbt, hbA⟩
          | blocked b =>
            have hbB : b ∈ blockages G VG D Tpref X := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at huU
              rcases huU with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
              · cases hEq; exact hb'.1
            exact ⟨b, hbB, (D.tree.mem_subtree_iff).mp htN, rfl⟩
        obtain ⟨b₁, hb₁B, hb₁t, hb₁m⟩ := hex_b u₁ hu1U ht1
        obtain ⟨b₂, hb₂B, hb₂t, hb₂m⟩ := hex_b u₂ hu2U ht2
        have hb_eq : b₁ = b₂ := by
          rcases D.tree.ancestor_total hb₁t hb₂t with h12 | h21
          · by_contra hne'
            obtain ⟨_, p, hpF, hbp⟩ := (D.tree.mem_appendices_iff).mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hb₂B)
            have h1p := D.tree.ancestor_parent_of_ne h12 hne' hbp
            exact (D.tree.mem_appendices_iff.mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hb₁B)).1
              (D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hpF h1p)
          · by_contra hne'
            obtain ⟨_, p, hpF, hbp⟩ := (D.tree.mem_appendices_iff).mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hb₁B)
            have h2p := D.tree.ancestor_parent_of_ne h21 (Ne.symm hne') hbp
            exact (D.tree.mem_appendices_iff.mp (appendices_exploration_eq_blockages G VG hpref hne X ▸ hb₂B)).1
              (D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D Tpref X) hpF h2p)
        subst hb_eq
        -- Now both `u₁` and `u₂` claim `b₁`!
        cases u₁ with
        | unblocked C₁ =>
          cases u₂ with
          | unblocked C₂ =>
            have hC₁ : C₁ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₁ := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu1U
              rcases hu1U with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
              · cases hEq
            have hC₂ : C₂ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₂ := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu2U
              rcases hu2U with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
              · cases hEq
            have hcol₁ := (mem_collectedComps_iff hD hpref hne hmin).mp hC₁.1
            have hcol₂ := (mem_collectedComps_iff hD hpref hne hmin).mp hC₂.1
            -- Both `assocBlockages` imply `C₁` and `C₂` both meet `D.bag b₁` and `Sum.inr b₁` lies in both `K₁` and `K₂`!
            rcases hcol₁ with ⟨hC1ne, K₁, hK1sub, _, hK1conn, hK1max, hK1pre⟩
            rcases hcol₂ with ⟨hC2ne, K₂, hK2sub, _, hK2conn, hK2max, hK2pre⟩
            have hbK1 := (refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hK1sub hK1conn hK1max hK1pre hC1ne hC₁.2 b₁).mp hb₁m
            have hbK2 := (refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hK2sub hK2conn hK2max hK2pre hC2ne hC₂.2 b₁).mp hb₂m
            -- Any two connected components of `H - X` sharing `Sum.inr b₁` are equal!
            congr 1; ext v
            rw [hK1pre, hK2pre]
            constructor
            · rintro ⟨hvVG, hvK1⟩
              refine ⟨hvVG, ?_⟩
              obtain ⟨p⟩ := hK1conn.preconnected ⟨Sum.inr b₁, hbK1⟩ ⟨_, hvK1⟩
              suffices h : ∀ {s w : ℕ ⊕ V} (q : (explorationGraph G VG D Tpref X).Walk s w),
                  s ∈ K₂ → (∀ z ∈ q.support, z ∈ explorationMinusX G VG D Tpref X) → w ∈ K₂ from
                h (p.map (SimpleGraph.Embedding.induce _).toHom) hbK2
                  (fun z hz => hK1sub (RootedTD.mem_pred_of_mem_support_induce p hz))
              intro s w q hs hq; induction q with
              | nil => exact hs
              | @cons a b' _ hab rest ih =>
                exact ih (hK2max a hs b' (hq b' (List.mem_cons_of_mem _ rest.start_mem_support)) hab)
                  (fun z hz => hq z (List.mem_cons_of_mem _ hz))
            · rintro ⟨hvVG, hvK2⟩
              refine ⟨hvVG, ?_⟩
              obtain ⟨p⟩ := hK2conn.preconnected ⟨Sum.inr b₁, hbK2⟩ ⟨_, hvK2⟩
              suffices h : ∀ {s w : ℕ ⊕ V} (q : (explorationGraph G VG D Tpref X).Walk s w),
                  s ∈ K₁ → (∀ z ∈ q.support, z ∈ explorationMinusX G VG D Tpref X) → w ∈ K₁ from
                h (p.map (SimpleGraph.Embedding.induce _).toHom) hbK1
                  (fun z hz => hK2sub (RootedTD.mem_pred_of_mem_support_induce p hz))
              intro s w q hs hq; induction q with
              | nil => exact hs
              | @cons a b' _ hab rest ih =>
                exact ih (hK1max a hs b' (hq b' (List.mem_cons_of_mem _ rest.start_mem_support)) hab)
                  (fun z hz => hq z (List.mem_cons_of_mem _ hz))
          | blocked b₂ =>
            exfalso; subst hb₂m
            have hC₁ : C₁ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₁ := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu1U
              rcases hu1U with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
              · cases hEq
            have hadhX : D.adhesion b₁ ⊆ X := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu2U
              rcases hu2U with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
              · cases hEq; exact hb'.2
            have hcol₁ := (mem_collectedComps_iff hD hpref hne hmin).mp hC₁.1
            rcases hcol₁ with ⟨hC1ne, K₁, hK1sub, _, hK1conn, hK1max, hK1pre⟩
            have hbK1 := (refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hK1sub hK1conn hK1max hK1pre hC1ne hC₁.2 b₁).mp hb₁m
            obtain ⟨w₀, hw₀C, hw₀E⟩ := hC₁.2
            have hw₀K : Sum.inl w₀ ∈ K₁ := by have := ((hK1pre w₀).mp hw₀C).2; rwa [compression_of_explored hw₀E] at this
            obtain ⟨p⟩ := hK1conn.preconnected ⟨Sum.inr b₁, hbK1⟩ ⟨Sum.inl w₀, hw₀K⟩
            cases p with
            | @cons _ w _ hbw _ =>
              have hbw' : (explorationGraph G VG D Tpref X).Adj (Sum.inr b₁) w.1 := hbw
              cases hw : w.1 with
              | inr _ => rw [hw] at hbw'; exact False.elim hbw'
              | inl u =>
                rw [hw] at hbw'
                exact (Finset.mem_sdiff.mp (hK1sub (hw ▸ w.2))).2 (Finset.mem_image_of_mem _ (hadhX hbw'.2))
        | blocked b₁' =>
          cases u₂ with
          | unblocked C₂ =>
            exfalso; subst hb₁m
            have hC₂ : C₂ ∈ collectedComps G VG D Tpref X ∧ IsUnblocked G VG D Tpref X C₂ := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu2U
              rcases hu2U with ⟨C', hC', hEq⟩ | ⟨_, _, hEq⟩; · cases hEq; exact hC'
              · cases hEq
            have hadhX : D.adhesion b₁ ⊆ X := by
              simp only [refGraftUnits, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hu1U
              rcases hu1U with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩; · cases hEq
              · cases hEq; exact hb'.2
            have hcol₂ := (mem_collectedComps_iff hD hpref hne hmin).mp hC₂.1
            rcases hcol₂ with ⟨hC2ne, K₂, hK2sub, _, hK2conn, hK2max, hK2pre⟩
            have hbK2 := (refGraft_assocBlockages_iff_mem_K hD hpref hne hmin hK2sub hK2conn hK2max hK2pre hC2ne hC₂.2 b₁).mp hb₂m
            obtain ⟨w₀, hw₀C, hw₀E⟩ := hC₂.2
            have hw₀K : Sum.inl w₀ ∈ K₂ := by have := ((hK2pre w₀).mp hw₀C).2; rwa [compression_of_explored hw₀E] at this
            obtain ⟨p⟩ := hK2conn.preconnected ⟨Sum.inr b₁, hbK2⟩ ⟨Sum.inl w₀, hw₀K⟩
            cases p with
            | @cons _ w _ hbw _ =>
              have hbw' : (explorationGraph G VG D Tpref X).Adj (Sum.inr b₁) w.1 := hbw
              cases hw : w.1 with
              | inr _ => rw [hw] at hbw'; exact False.elim hbw'
              | inl u =>
                rw [hw] at hbw'
                exact (Finset.mem_sdiff.mp (hK2sub (hw ▸ w.2))).2 (Finset.mem_image_of_mem _ (hadhX hbw'.2))
          | blocked b₂' => congr 1; exact hb₁m.symm.trans hb₂m
      calc _ ≤ ∑ _u ∈ (refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u),
              gFun ℓ (D.bag t).card * D.tree.height t :=
            Finset.sum_le_sum fun u hu => by
              cases u with
              | unblocked C =>
                have htnE : t ∉ exploration G VG D Tpref X := htNotF'
                by_cases hU : IsUnblocked G VG D Tpref X C <;> simp [refGraftUnitBag, compBag, hU, htnE]
              | blocked b => rfl
        _ = ((refGraftUnits G VG D Tpref X).filter (fun u => t ∈ refGraftUnitNodes G VG D Tpref X u)).card *
              (gFun ℓ (D.bag t).card * D.tree.height t) := by simp
        _ ≤ 1 * (gFun ℓ (D.bag t).card * D.tree.height t) := Nat.mul_le_mul_right _ huniq
        _ = gFun ℓ (D.bag t).card * D.tree.height t := one_mul _
  -- Combine Claims 5.24–5.26 identically to `LeanRefineDyn.lean`!
  have hpot_D_split : tdPotential ℓ D =
      setPotential ℓ D Tpref + setPotential ℓ D F' + setPotential ℓ D (Finset.univ \ exploration G VG D Tpref X) := by
    let F := exploration G VG D Tpref X
    have huniv : (Finset.univ : Finset V) = (Tpref ∪ F') ∪ (Finset.univ \ F) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff, F', F]
      by_cases htF : t ∈ exploration G VG D Tpref X
      · left; by_cases htP : t ∈ Tpref; exact Or.inl htP; exact Or.inr ⟨htF, htP⟩
      · exact Or.inr htF
    have hd1 : Disjoint (Tpref ∪ F') (Finset.univ \ F) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      have htF : t ∈ F := by
        rcases Finset.mem_union.mp ht1 with hP | hF'; exact pref_subset_exploration hpref X hP; exact (Finset.mem_sdiff.mp hF').1
      exact (Finset.mem_sdiff.mp ht2).2 htF
    have hd2 : Disjoint Tpref F' := Finset.disjoint_left.mpr fun t htP htF' => (Finset.mem_sdiff.mp htF').2 htP
    unfold tdPotential setPotential
    conv_lhs => rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
  have hTpref_ge : ∑ t ∈ Tpref, D.tree.height t ≤ setPotential ℓ D Tpref := by
    unfold setPotential nodePotential
    refine Finset.sum_le_sum fun t _ => by
      have := gFun_pos ℓ (D.bag t).card
      calc D.tree.height t = 1 * D.tree.height t := (one_mul _).symm
        _ ≤ gFun ℓ (D.bag t).card * D.tree.height t := Nat.mul_le_mul_right _ this
  have hF'_nonempty_bag : ∀ t ∈ F', 1 ≤ (D.bag t).card := by
    intro t htF'; by_contra h0
    have hemp : D.bag t = ∅ := Finset.card_eq_zero.mp (by wr_omega)
    have ht_cand : IsBlockageCandidate G VG D Tpref X t :=
      ⟨(Finset.mem_sdiff.mp htF').2, Or.inr ⟨by rw [hemp]; exact Finset.empty_subset _,
        fun u hu => by rw [hemp] at hu; exact absurd hu (Finset.notMem_empty _)⟩⟩
    let ancCands := Finset.univ.filter fun a => D.tree.Ancestor a t ∧ IsBlockageCandidate G VG D Tpref X a
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image ancCands D.tree.depth
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.tree.ancestor_refl t, ht_cand⟩⟩
    obtain ⟨_, hat, ha_cand⟩ := Finset.mem_filter.mp ha_mem
    have ha_blk : IsBlockage G VG D Tpref X a :=
      ⟨ha_cand, fun b hba hba_anc hb_cand => hba (D.tree.eq_of_ancestor_of_depth_eq hba_anc
        (le_antisymm (D.tree.depth_le_of_ancestor hba_anc)
          (ha_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.tree.ancestor_trans hba_anc hat, hb_cand⟩))))⟩
    exact (mem_exploration_iff.mp (Finset.mem_sdiff.mp htF').1) a hat ha_blk
  have hF'_drop : (52 * (ℓ + 4) + (ℓ + 1)) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) + F'.card ≤
      setPotential ℓ D F' := by
    unfold setPotential nodePotential
    have hcoeff_eq : 52 * (ℓ + 4) + (ℓ + 1) = 53 * ℓ + 209 := by wr_omega
    rw [hcoeff_eq]
    have h1 : (53 * ℓ + 209) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) + F'.card =
        ∑ t ∈ F', ((53 * ℓ + 209) * (gFun ℓ ((D.bag t).card - 1) * D.tree.height t) + 1) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun t htF' => ?_
    have hc := claim_5_27 ℓ (D.bag t).card (hF'_nonempty_bag t htF')
    have hh := D.tree.one_le_height t
    calc (53 * ℓ + 209) * (gFun ℓ ((D.bag t).card - 1) * D.tree.height t) + 1
        ≤ (53 * ℓ + 209) * gFun ℓ ((D.bag t).card - 1) * D.tree.height t + 1 * D.tree.height t := by rw [Nat.mul_assoc]; wr_omega
      _ = ((53 * ℓ + 209) * gFun ℓ ((D.bag t).card - 1) + 1) * D.tree.height t := (Nat.add_mul ..).symm
      _ ≤ gFun ℓ (D.bag t).card * D.tree.height t := Nat.mul_le_mul_right _ hc
  -- Final overhead algebra matching `leanRefinePotConst M k c`:
  have htot_overhead :
      gFun ℓ (ℓ + 1) * (
        14 * M * (2 ^ (ℓ + 2) + 1) * (ℓ + 3 + 2 * c) * (C_HX + C_Hlog) * Tpref.card +
        (c + ℓ + 3) ^ (2 * k + 2) * C_HX * ∑ a ∈ App, D.tree.height a) * (Nat.log 2 (Fintype.card V) + 1) +
      52 * (ℓ + 4) * gFun ℓ (ℓ + 1) * ∑ a ∈ App, D.tree.height a ≤
      leanRefinePotConst M k c * (Tpref.card + ∑ a ∈ App, D.tree.height a) * (Nat.log 2 (Fintype.card V) + 1) := by
    have hconst : leanRefinePotConst M k c =
        gFun ℓ (ℓ + 1) * (14 * M * (2 ^ (ℓ + 2) + 1) * (ℓ + 3 + 2 * c) * (C_HX + C_Hlog) +
          (c + ℓ + 3) ^ (2 * k + 2) * C_HX + 52 * (ℓ + 4)) := by
      unfold leanRefinePotConst; rfl
    rw [hconst]
    have harith : ∀ g A1 A2 A3 T S L : ℕ, 1 ≤ L →
        g * (A1 * T + A2 * S) * L + A3 * g * S ≤ g * (A1 + A2 + A3) * (T + S) * L := fun g A1 A2 A3 T S L hL => by
      have h1 : A3 * g * S ≤ g * A3 * S * L := by
        calc A3 * g * S = g * A3 * S := by ring
          _ ≤ g * A3 * S * L := Nat.le_mul_of_pos_right _ (by wr_omega)
      have h2 : g * (A1 * T + A2 * S) * L + g * A3 * S * L = g * (A1 * T + (A2 + A3) * S) * L := by ring
      have h3 : g * (A1 + A2 + A3) * (T + S) * L = g * ((A1 + A2 + A3) * T + (A1 + A2 + A3) * S) * L := by ring
      have h4 : A1 * T + (A2 + A3) * S ≤ (A1 + A2 + A3) * T + (A1 + A2 + A3) * S :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by wr_omega)) (Nat.mul_le_mul_right _ (by wr_omega))
      calc g * (A1 * T + A2 * S) * L + A3 * g * S
          ≤ g * (A1 * T + A2 * S) * L + g * A3 * S * L := Nat.add_le_add_left h1 _
        _ = g * (A1 * T + (A2 + A3) * S) * L := h2
        _ ≤ g * ((A1 + A2 + A3) * T + (A1 + A2 + A3) * S) * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
        _ = g * (A1 + A2 + A3) * (T + S) * L := h3.symm
    exact harith _ _ _ _ _ _ _ (by wr_omega)
  have hfinal_nat : tFinal.potential ℓ + F'.card + ∑ t ∈ Tpref, D.tree.height t ≤
      tdPotential ℓ D + leanRefinePotConst M k c * (Tpref.card + ∑ a ∈ App, D.tree.height a) * (Nat.log 2 (Fintype.card V) + 1) := by
    have hmul_add : (52 * (ℓ + 4) + (ℓ + 1)) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) =
        52 * (ℓ + 4) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) +
        (ℓ + 1) * (∑ t ∈ F', gFun ℓ ((D.bag t).card - 1) * D.tree.height t) := Nat.add_mul ..
    wr_omega
  have hfinal_int : ((tFinal.potential ℓ + F'.card + ∑ t ∈ Tpref, D.tree.height t : ℕ) : ℤ) ≤
      ((tdPotential ℓ D + leanRefinePotConst M k c * (Tpref.card + ∑ a ∈ App, D.tree.height a) * (Nat.log 2 (Fintype.card V) + 1) : ℕ) : ℤ) :=
    Nat.cast_le.mpr hfinal_nat
  push_cast [App] at hfinal_int ⊢
  wr_linarith

/-- **Constructive Lemma 5.23 for `refGraftComponents` (unary-leaf-attached, exact WRAM tree):**
Matches the trees that Phase 3b builds (`w := refGraftUnitHeight`, attaching the weighted tree
as the left child of `leafOf B` via `refAttachChild`, i.e., `BTree.unary B`). -/
theorem refGraft_lemma_5_23_attached
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (hbin : D.tree.IsBinary)
    {k c M : ℕ} (hM : 1 ≤ M)
    {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hWall : D.WidthAtMost (leanDynWidth k + 1))
    (hWout : ∀ t : V, t ∉ Tpref → (D.bag t).card ≤ leanDynWidth k + 1)
    {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D Tpref k c (fun v => (D.depthFun hD v : ℤ)) X)
    {mX : ℕ} (DX : RootedTD (Fin mX))
    (hDX : DX.IsRootedTD (torso G VG X) X) (hbinX : DX.tree.IsBinary)
    (hWX : DX.WidthAtMost (leanDynWidth k))
    (hhX : DX.tree.height DX.tree.root ≤ 48 * Nat.log 2 (M * (X.card + 1)) + leanDynWidth k + 52)
    (hmX : mX ≤ (2 ^ (leanDynWidth k + 2) + 1) * (14 * M * (X.card + 1)))
    (hXcard : X.card ≤ (leanDynWidth k + 1 + 1 + c) * Tpref.card + c)
    (leafOf : Finset ℕ → Fin mX)
    (hleafOf_spec : ∀ B ∈ refGraftAllIfaces G VG D Tpref X,
      DX.tree.children (leafOf B) = ∅ ∧ DX.bag (leafOf B) = B)
    (xsOf : Finset ℕ → List (RefGraftUnit V))
    (hxsOf_nd : ∀ B ∈ refGraftAllIfaces G VG D Tpref X, (xsOf B).Nodup)
    (hxsOf_mem : ∀ B ∈ refGraftAllIfaces G VG D Tpref X,
      ∀ u, u ∈ xsOf B ↔ u ∈ refGraftInvIface G VG D Tpref X B) :
    let ℓ := leanDynWidth k
    let Ifaces := refGraftAllIfaces G VG D Tpref X
    let w : RefGraftUnit V → ℕ := refGraftUnitHeight G VG D Tpref X
    let treeOf : Finset ℕ → BTree := fun B =>
      if h : xsOf B = [] then BTree.leaf B
      else BTree.unary B ((refGraftWeightedLTree w (xsOf B) h).attachDirect B
        (refGraftUnitBTree hD hbin hpref hne hmin))
    let graft : Fin mX → Option BTree := fun u =>
      if h : ∃ B ∈ Ifaces, leafOf B = u then some (treeOf h.choose) else none
    let tFinal := rootedTDToBTree DX hbinX graft DX.tree.root
    let F' := exploration G VG D Tpref X \ Tpref
    tFinal.toRootedTD.IsRootedTD G VG ∧
    tFinal.toRootedTD.tree.IsBinary ∧
    tFinal.toRootedTD.WidthAtMost ℓ ∧
    (tdPotential ℓ D : ℤ) - (tdPotential ℓ tFinal.toRootedTD : ℤ) ≥
      (F'.card : ℤ) + (∑ t ∈ Tpref, D.tree.height t : ℤ) -
      (leanRefinePotConst M k c * (Tpref.card + ∑ a ∈ D.tree.appendices Tpref, D.tree.height a) *
        (Nat.log 2 (Fintype.card V) + 1) : ℤ) := by
  intro ℓ Ifaces w treeOf graft tFinal F'
  exact refGraft_lemma_5_23_of_treeOf hD hbin hM hpref hne hWall hWout hmin
    DX hDX hbinX hWX hhX hmX hXcard leafOf hleafOf_spec treeOf fun B hB => by
    have hxs_ne : xsOf B ≠ [] := fun h0 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      have := (hxsOf_mem _ hB u).mpr (Finset.mem_filter.mpr ⟨hu, rfl⟩)
      rw [h0] at this; cases this
    have hBcard : B.card ≤ leanDynWidth k + 1 := by
      rw [← (hleafOf_spec B hB).2]; exact hWX (leafOf B)
    dsimp only [treeOf]
    simp only [hxs_ne, ↓reduceDIte]
    exact refGraft_lemma_5_16_attached hD hbin hpref hne hWout hmin hB hBcard
      (xsOf B) (hxsOf_nd B hB) (hxsOf_mem B hB)

end RefGraftConstructive523

end MinorDecomp.Dyn
