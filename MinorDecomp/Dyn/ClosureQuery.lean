module

public import MinorDecomp.Dyn.AnnotatedTD
public import MinorDecomp.Dyn.BKAutomaton
public import MinorDecomp.Dyn.ClosureAutomaton
public import MinorDecomp.Dyn.Exploration
public import Mathlib.Order.Prod.Lex.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Computing Closures: Claim A.7 and Bottom-Up DP `ζ_x` (`[Dyn2023, §4.4 & App. A.3]`)

This file formalizes Step 1 of `[Dyn2023, Lemma 4.23]` (`lem:closure-maintenance`):

1. **Depth shift and torso decomposition over appendices:**
   - `depthFun_eq_depth_add_bDepthFun`: for `u ∈ AT.component a`, `d_T(u) = depth(a) + d_{T_a}(u)`.
   - `torso_adj_iff_prefix_or_appendix`: for `AT.bags Tpref ⊆ X ⊆ VG`, `torso G VG X` decomposes
     into `AT.edges` on `Tpref` plus `torso[G_a]{(X ∩ cmp(a)) ∪ adh(a)}` over `a ∈ App(Tpref)`.
2. **Mapping space `Λ` and Claim A.7 (`claim_A_7`, `cl:lambda`):**
   - `IsLambdaOn`, `H_λ_verts`, `H_λ_graph`, `s_λ`, `d_λ`.
   - `H_λ_graph_eq_torso`, `card_H_λ_verts`, `sum_depthFun_H_λ_verts`.
   - `claim_A_7`: a lexicographically `(s^λ, d^λ)`-minimizing `λ ∈ Λ` with `tw(H^λ) ≤ 2k + 1`
     gives a `d_T`-minimal `c`-small `k`-closure of `AT.bags Tpref`, and if no such `λ` exists
     then no `c`-small `k`-closure exists.
3. **Induced boundaried TD `TD_λ(x)` and bottom-up DP `zetaDP`:**
   - `TD_λ` on `S_x = (Tpref ∪ App(Tpref)) ∩ subtree x`, width `≤ c + ℓ`.
   - `zetaDP` combining `closureAutomaton c ℓ` (`reps`) and `bkAutomaton (2k + 1) (c + ℓ)`.
   - `zetaDP_correct`, `zetaDP_root_eq_min`, and top-down traceback `zetaDP_traceback`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open RootedTD

section AppendixHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The boundaryless `BoundariedGraph` associated with `(G, VG)`. -/
def emptyBG (G : SimpleGraph ℕ) (VG : Finset ℕ) : BoundariedGraph where
  G := G
  verts := VG
  bnd := ∅
  bnd_sub := Finset.empty_subset _
  no_bnd_edges := fun _ h => absurd h (Finset.notMem_empty _)

lemma ofAnnotatedTD_isBoundariedTD {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) :
    (BoundariedTD.ofAnnotatedTD AT).IsBoundariedTD (emptyBG G VG) :=
  ⟨hAT, Finset.empty_subset _, rfl⟩

lemma ofAnnotatedTD_bAdhesion {AT : AnnotatedTD V} (x : V) :
    (BoundariedTD.ofAnnotatedTD AT).bAdhesion x = AT.adhesion x := by
  unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD RootedTD.adhesion
  cases h : AT.tree.parent x <;> simp [h]

lemma ofAnnotatedTD_bComponent {AT : AnnotatedTD V} (x : V) :
    (BoundariedTD.ofAnnotatedTD AT).bComponent x = AT.component x := by
  unfold BoundariedTD.bComponent RootedTD.component
  rw [ofAnnotatedTD_bAdhesion]
  rfl

lemma ofAnnotatedTD_inducedBG_verts {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (x : V) :
    ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) x).verts =
      AT.bags (AT.tree.subtree x) := rfl

/-- All distinct unordered pairs `{u, v} ⊆ U`. -/
noncomputable def pairFinset (U : Finset ℕ) : Finset (Sym2 ℕ) :=
  ((U ×ˢ U).image fun p => s(p.1, p.2)).filter fun e => ¬ e.IsDiag

lemma mem_pairFinset_iff {U : Finset ℕ} {u v : ℕ} :
    s(u, v) ∈ pairFinset U ↔ u ≠ v ∧ u ∈ U ∧ v ∈ U := by
  unfold pairFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩, hne⟩
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, ha, hb⟩
    · exact ⟨hne, hb, ha⟩
  · rintro ⟨hne, hu, hv⟩
    exact ⟨⟨(u, v), ⟨hu, hv⟩, rfl⟩, hne⟩

lemma pairFinset_mono {U₁ U₂ : Finset ℕ} (h : U₁ ⊆ U₂) : pairFinset U₁ ⊆ pairFinset U₂ := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_pairFinset_iff] at he ⊢
    exact ⟨he.1, h he.2.1, h he.2.2⟩

lemma mem_bag_of_anc_between {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {a b c : V} {v : ℕ}
    (hab : D.tree.Ancestor a b) (hbc : D.tree.Ancestor b c)
    (ha : v ∈ D.bag a) (hc : v ∈ D.bag c) : v ∈ D.bag b :=
  D.mem_bag_of_ancestor_of_mem_bag hD (hD.1 a ha)
    (D.tree.ancestor_trans (D.topNode_ancestor_of_mem_bag hD (hD.1 a ha) ha) hab) hbc hc

lemma ofAnnotatedTD_inducedBG_sdiff_bnd {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (a : V) :
    ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).verts \
      ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).bnd =
      AT.component a := by
  change AT.bags (AT.tree.subtree a) \ (BoundariedTD.ofAnnotatedTD AT).bAdhesion a = AT.component a
  rw [ofAnnotatedTD_bAdhesion]; rfl

/-- Lift ancestor relation from `subtreeRootedTree T a` to `T`. -/
lemma ancestor_of_subtreeRootedTree_ancestor {T : RootedTree V} {a : V}
    {x y : {u : V // u ∈ T.subtree a}}
    (h : (BoundariedTD.subtreeRootedTree T a).Ancestor x y) : T.Ancestor x.1 y.1 :=
  (BoundariedTD.subtreeRootedTree_ancestor_iff T a).mp h

/-- For any node `a` and any `u ∈ AT.component a`, `d_T(u) = depth(a) + d_{T_a}(u)`. -/
lemma depthFun_eq_depth_add_bDepthFun {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (a : V) {u : ℕ}
    (hu : u ∈ AT.component a) :
    AT.toRootedTD.depthFun hAT.1 u =
      AT.tree.depth a +
        bDepthFun ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
          ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD
            (ofAnnotatedTD_isBoundariedTD hAT) a) u := by
  set BT := BoundariedTD.ofAnnotatedTD AT
  have hBT := ofAnnotatedTD_isBoundariedTD hAT
  have hu_sub : u ∈ AT.bags (AT.tree.subtree a) := (Finset.mem_sdiff.mp hu).1
  have hu_nadh : u ∉ AT.adhesion a := (Finset.mem_sdiff.mp hu).2
  have hu_VG : u ∈ VG := by
    obtain ⟨w, _, huw⟩ := (AT.mem_bags_iff).mp hu_sub
    exact hAT.1.1 w huw
  have hu_ind : u ∈ (BT.inducedBG hBT a).verts := hu_sub
  simp only [RootedTD.depthFun, bDepthFun, hu_VG, hu_ind, ↓reduceDIte]
  set tG := AT.toRootedTD.topNode hAT.1 hu_VG
  set tSub := (BT.inducedSubTD a).toRootedTD.topNode (BT.inducedSubTD_isBoundariedTD hBT a).1.1 hu_ind
  have htG_sub : tG ∈ AT.tree.subtree a := by
    by_contra hnot
    obtain ⟨w, hw_sub, huw⟩ := (AT.mem_bags_iff).mp hu_sub
    have hanc_tG_w : AT.tree.Ancestor tG w := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hu_VG huw
    have hanc_a_w : AT.tree.Ancestor a w := (AT.tree.mem_subtree_iff).mp hw_sub
    rcases AT.tree.ancestor_total hanc_tG_w hanc_a_w with htG_a | ha_tG
    · have hne : tG ≠ a := fun h => hnot (h ▸ AT.tree.self_mem_subtree a)
      cases hp : AT.tree.parent a with
      | none =>
        have ha_r : a = AT.tree.root := AT.tree.parent_eq_none_iff.mp hp
        exact hne (AT.tree.ancestor_antisymm htG_a (ha_r ▸ AT.tree.root_ancestor tG))
      | some p =>
        have htG_p : AT.tree.Ancestor tG p := AT.tree.ancestor_parent_of_ne htG_a hne hp
        have hp_w : AT.tree.Ancestor p w := AT.tree.ancestor_trans (AT.tree.ancestor_of_parent hp) hanc_a_w
        have hup : u ∈ AT.bag p := AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hu_VG htG_p hp_w huw
        have hua : u ∈ AT.bag a := AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hu_VG htG_a hanc_a_w huw
        apply hu_nadh; unfold RootedTD.adhesion; rw [hp]; exact Finset.mem_inter.mpr ⟨hua, hup⟩
    · exact hnot ((AT.tree.mem_subtree_iff).mpr ha_tG)
  have ht_eq : tSub.1 = tG := by
    have h1 : AT.tree.Ancestor tG tSub.1 :=
      AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hu_VG
        ((BT.inducedSubTD a).toRootedTD.topNode_mem_bag (BT.inducedSubTD_isBoundariedTD hBT a).1.1 hu_ind)
    have h2_sub : (BoundariedTD.subtreeRootedTree AT.tree a).Ancestor tSub ⟨tG, htG_sub⟩ :=
      (BT.inducedSubTD a).toRootedTD.topNode_ancestor_of_mem_bag
        (BT.inducedSubTD_isBoundariedTD hBT a).1.1 hu_ind
        (t := ⟨tG, htG_sub⟩) (AT.toRootedTD.topNode_mem_bag hAT.1 hu_VG)
    exact AT.tree.ancestor_antisymm (ancestor_of_subtreeRootedTree_ancestor h2_sub) h1
  have hdep := subtreeRootedTree_depth AT.tree a tSub
  rw [ht_eq] at hdep
  have hsub_eq : bDepthFun (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) u =
      (BoundariedTD.subtreeRootedTree AT.tree a).depth tSub := by
    simp only [bDepthFun, hu_ind, ↓reduceDIte]
    rfl
  change AT.tree.depth tG = AT.tree.depth a +
    bDepthFun (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) u
  rw [hsub_eq]
  omega

/-- Every node outside a nonempty prefix `Tpref` has an ancestor in `T.appendices Tpref`. -/
lemma exists_appendix_ancestor {T : RootedTree V} {Tpref : Finset V}
    (hpref : T.IsPrefix Tpref) (hne : Tpref.Nonempty) {t : V} (ht : t ∉ Tpref) :
    ∃ a ∈ T.appendices Tpref, T.Ancestor a t := by
  suffices h : ∀ d : ℕ, ∀ u : V, T.depth u ≤ d → u ∉ Tpref → ∃ a ∈ T.appendices Tpref, T.Ancestor a u from
    h (T.depth t) t le_rfl ht
  intro d
  induction d with
  | zero =>
    intro u hd hu
    have hur : u = T.root := (T.depth_eq_zero_iff).mp (Nat.le_zero.mp hd)
    exact absurd (hur ▸ T.root_mem_of_isPrefix_nonempty hpref hne) hu
  | succ d ih =>
    intro u hd hu
    cases hp : T.parent u with
    | none => exact absurd (T.parent_eq_none_iff.mp hp ▸ T.root_mem_of_isPrefix_nonempty hpref hne) hu
    | some p =>
      by_cases hpp : p ∈ Tpref
      · exact ⟨u, (T.mem_appendices_iff).mpr ⟨hu, p, hpp, hp⟩, T.ancestor_refl u⟩
      · have hdp := T.depth_eq_succ_of_parent hp
        obtain ⟨a, ha, hanc⟩ := ih p (by omega) hpp
        exact ⟨a, ha, T.ancestor_trans hanc (T.ancestor_of_parent hp)⟩

/-- Every vertex `w ∈ VG` lies either in `D.bags Tpref` or in `D.component a` for a unique
appendix `a ∈ D.tree.appendices Tpref`. -/
lemma mem_bags_prefix_or_unique_appendix {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {Tpref : Finset V} (hpref : D.tree.IsPrefix Tpref)
    (hne : Tpref.Nonempty) {w : ℕ} (hw : w ∈ VG) :
    w ∈ D.bags Tpref ∨ ∃! a : V, a ∈ D.tree.appendices Tpref ∧ w ∈ D.component a := by
  by_cases hwb : w ∈ D.bags Tpref
  · exact Or.inl hwb
  · right
    set t := D.topNode hD hw
    have ht_not : t ∉ Tpref := fun ht => hwb ((D.mem_bags_iff).mpr ⟨t, ht, D.topNode_mem_bag hD hw⟩)
    obtain ⟨a, ha_app, ha_anc⟩ := exists_appendix_ancestor hpref hne ht_not
    have hw_cmp : w ∈ D.component a := by
      refine Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, (D.tree.mem_subtree_iff).mpr ha_anc,
        D.topNode_mem_bag hD hw⟩, fun hadh => hwb ?_⟩
      obtain ⟨_, p, hp_pref, hp_par⟩ := (D.tree.mem_appendices_iff).mp ha_app
      have hwp : w ∈ D.bag p := by
        unfold RootedTD.adhesion at hadh; rw [hp_par] at hadh; exact (Finset.mem_inter.mp hadh).2
      exact (D.mem_bags_iff).mpr ⟨p, hp_pref, hwp⟩
    refine ⟨a, ⟨ha_app, hw_cmp⟩, fun a' ⟨ha'_app, hw_cmp'⟩ => ?_⟩
    by_contra hne'
    exact Finset.disjoint_left.mp (D.disjoint_component_appendices hD hpref ha'_app ha_app hne') hw_cmp' hw_cmp

lemma adhesion_appendix_subset_bags_prefix {D : RootedTD V} {Tpref : Finset V}
    (_hpref : D.tree.IsPrefix Tpref) {a : V} (ha : a ∈ D.tree.appendices Tpref) :
    D.adhesion a ⊆ D.bags Tpref := by
  obtain ⟨_, p, hp_pref, hp_par⟩ := (D.tree.mem_appendices_iff).mp ha
  intro v hv
  unfold RootedTD.adhesion at hv; rw [hp_par] at hv
  exact (D.mem_bags_iff).mpr ⟨p, hp_pref, (Finset.mem_inter.mp hv).2⟩

omit [DecidableEq V] in
lemma component_subset_vg {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (a : V) : D.component a ⊆ VG := by
  intro v hv
  obtain ⟨w, _, hvw⟩ := (D.mem_bags_iff).mp (Finset.mem_sdiff.mp hv).1
  exact hD.1 w hvw

lemma bags_subtree_subset_vg {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (a : V) : D.bags (D.tree.subtree a) ⊆ VG := by
  intro v hv
  obtain ⟨w, _, hvw⟩ := (D.mem_bags_iff).mp hv
  exact hD.1 w hvw

/-- If `w ∈ D.component a` and `G.Adj w z` (`z ∈ VG`), then `z ∈ D.bags (D.tree.subtree a)`. -/
lemma adj_mem_bags_subtree_of_mem_component {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {a : V} {w z : ℕ}
    (hw : w ∈ D.component a) (hz : z ∈ VG) (hadj : G.Adj w z) :
    z ∈ D.bags (D.tree.subtree a) := by
  obtain ⟨t, htw, htz⟩ := hD.2.2.1 w (component_subset_vg hD a hw) z hz hadj
  have ht_sub : t ∈ D.tree.subtree a := by
    by_contra hnot
    have hsep := D.component_separation hD a
    obtain ⟨t₀, ht₀_sub, hwt₀⟩ := (D.mem_bags_iff).mp (Finset.mem_sdiff.mp hw).1
    have hw_in_a : w ∈ D.adhesion a := by
      have htop := D.topNode_ancestor_of_mem_bag hD (component_subset_vg hD a hw) htw
      have htop0 := D.topNode_ancestor_of_mem_bag hD (component_subset_vg hD a hw) hwt₀
      rcases D.tree.ancestor_total htop0 ((D.tree.mem_subtree_iff).mp ht₀_sub) with ha_top | htop_a
      · have hne : D.topNode hD (component_subset_vg hD a hw) ≠ a := fun hEq =>
          hnot ((D.tree.mem_subtree_iff).mpr (hEq ▸ htop))
        cases hp : D.tree.parent a with
        | none =>
          have ha_r : a = D.tree.root := D.tree.parent_eq_none_iff.mp hp
          exact absurd (ha_r ▸ D.tree.root_ancestor t) (fun h => hnot ((D.tree.mem_subtree_iff).mpr h))
        | some p =>
          have htop_p := D.tree.ancestor_parent_of_ne ha_top hne hp
          have hp_t0 := D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) ((D.tree.mem_subtree_iff).mp ht₀_sub)
          unfold RootedTD.adhesion; rw [hp]
          exact Finset.mem_inter.mpr
            ⟨D.mem_bag_of_ancestor_of_mem_bag hD _ ha_top ((D.tree.mem_subtree_iff).mp ht₀_sub) hwt₀,
             D.mem_bag_of_ancestor_of_mem_bag hD _ htop_p hp_t0 hwt₀⟩
      · exact absurd (D.tree.ancestor_trans htop_a htop) (fun h => hnot ((D.tree.mem_subtree_iff).mpr h))
    exact (Finset.mem_sdiff.mp hw).2 hw_in_a
  exact (D.mem_bags_iff).mpr ⟨t, ht_sub, htz⟩

/-- If `w ∈ AT.component a` and `G.Adj w z` (`z ∈ VG`), then `((ofAnnotatedTD AT).inducedBG hBT a).G.Adj w z`. -/
lemma inducedBG_adj_of_mem_component {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) {a : V} {w z : ℕ}
    (hw : w ∈ AT.component a) (hz : z ∈ VG) (hadj : G.Adj w z) :
    ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).G.Adj w z := by
  have hw_VG := component_subset_vg hAT.1 a hw
  set t := AT.toRootedTD.topEdgeNode hAT.1 hw_VG hz
  have ht_spec := AT.toRootedTD.topEdgeNode_spec hAT.1 hw_VG hz hadj
  have ht_sub : t ∈ AT.tree.subtree a := by
    by_contra hnot
    obtain ⟨t₀, ht₀_sub, hwt₀⟩ := (AT.mem_bags_iff).mp (Finset.mem_sdiff.mp hw).1
    have htop := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hw_VG ht_spec.1.1
    have htop0 := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hw_VG hwt₀
    rcases AT.tree.ancestor_total htop0 ((AT.tree.mem_subtree_iff).mp ht₀_sub) with ha_top | htop_a
    · have hne : AT.toRootedTD.topNode hAT.1 hw_VG ≠ a := fun hEq =>
        hnot ((AT.tree.mem_subtree_iff).mpr (hEq ▸ htop))
      cases hp : AT.tree.parent a with
      | none =>
        have ha_r : a = AT.tree.root := AT.tree.parent_eq_none_iff.mp hp
        exact absurd (ha_r ▸ AT.tree.root_ancestor t) (fun h => hnot ((AT.tree.mem_subtree_iff).mpr h))
      | some p =>
        have htop_p := AT.tree.ancestor_parent_of_ne ha_top hne hp
        have hp_t0 := AT.tree.ancestor_trans (AT.tree.ancestor_of_parent hp) ((AT.tree.mem_subtree_iff).mp ht₀_sub)
        apply (Finset.mem_sdiff.mp hw).2
        unfold RootedTD.adhesion; rw [hp]
        exact Finset.mem_inter.mpr
          ⟨AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 _ ha_top ((AT.tree.mem_subtree_iff).mp ht₀_sub) hwt₀,
           AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 _ htop_p hp_t0 hwt₀⟩
    · exact absurd (AT.tree.ancestor_trans htop_a htop) (fun h => hnot ((AT.tree.mem_subtree_iff).mpr h))
  exact ⟨G.ne_of_adj hadj, t, ht_sub,
    (hAT.2 t s(w, z)).mpr ⟨w, hw_VG, z, hz, hw_VG, hz, hadj, rfl, rfl⟩⟩

lemma adj_in_prefix_or_appendix {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) :
    (∃ x ∈ Tpref, s(u, v) ∈ AT.edges x) ∨
    (∃ a ∈ AT.tree.appendices Tpref,
      ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).G.Adj u v ∧
      u ∈ AT.bags (AT.tree.subtree a) ∧ v ∈ AT.bags (AT.tree.subtree a)) := by
  set t := AT.toRootedTD.topEdgeNode hAT.1 hu hv
  have ht_spec := AT.toRootedTD.topEdgeNode_spec hAT.1 hu hv hadj
  have he_t : s(u, v) ∈ AT.edges t :=
    (hAT.2 t s(u, v)).mpr ⟨u, hu, v, hv, hu, hv, hadj, rfl, rfl⟩
  by_cases ht_pref : t ∈ Tpref
  · exact Or.inl ⟨t, ht_pref, he_t⟩
  · right
    obtain ⟨a, ha_app, ha_anc⟩ := exists_appendix_ancestor hpref hne ht_pref
    have ht_sub : t ∈ AT.tree.subtree a := (AT.tree.mem_subtree_iff).mpr ha_anc
    refine ⟨a, ha_app, ⟨G.ne_of_adj hadj, t, ht_sub, he_t⟩,
      (AT.mem_bags_iff).mpr ⟨t, ht_sub, ht_spec.1.1⟩,
      (AT.mem_bags_iff).mpr ⟨t, ht_sub, ht_spec.1.2⟩⟩

lemma inducedBG_adj_implies_G_adj {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (a : V) {u v : ℕ}
    (h : ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).G.Adj u v) :
    G.Adj u v := by
  obtain ⟨_, t, _, ht⟩ := h
  obtain ⟨x, _, y, _, _, _, hadj, hsym, _⟩ := (hAT.2 t s(u, v)).mp ht
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

/-- **Torso decomposition over appendices (`[Dyn2023, App. A.3]`):**
For any `X` with `AT.bags Tpref ⊆ X ⊆ VG`, an edge `uv` lies in `torso G VG X` iff `u, v ∈ X`,
`u ≠ v`, and either `s(u, v) ∈ AT.edges x` for some `x ∈ Tpref` or `uv` is an edge of
`torso[G_a]{(X ∩ cmp(a)) ∪ adh(a)}` for some appendix `a ∈ App(Tpref)`. -/
theorem torso_adj_iff_prefix_or_appendix {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hpref_ne : Tpref.Nonempty)
    {X : Finset ℕ} (hpref_sub : AT.bags Tpref ⊆ X) (hX_VG : X ⊆ VG)
    {u v : ℕ} :
    (torso G VG X).Adj u v ↔
      u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
      ((∃ x ∈ Tpref, s(u, v) ∈ AT.edges x) ∨
       (∃ a ∈ AT.tree.appendices Tpref,
         (torso ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a).G
           (AT.bags (AT.tree.subtree a)) ((X ∩ AT.component a) ∪ AT.adhesion a)).Adj u v)) := by
  set BT := BoundariedTD.ofAnnotatedTD AT
  have hBT := ofAnnotatedTD_isBoundariedTD hAT
  have hsub_a : ∀ a ∈ AT.tree.appendices Tpref, (X ∩ AT.component a) ∪ AT.adhesion a ⊆ X := by
    intro a ha
    exact Finset.union_subset Finset.inter_subset_left
      (Finset.Subset.trans (adhesion_appendix_subset_bags_prefix hpref ha) hpref_sub)
  constructor
  · rintro ⟨hne, huX, hvX, ⟨p0, hp0⟩⟩
    refine ⟨hne, huX, hvX, ?_⟩
    -- Replace `p0` with simple path `p := p0.toPath.1` so internal vertices are distinct from `u, v`!
    have hp_path : p0.toPath.1.IsPath := p0.toPath.2
    have hp : InternallyDisjointFrom VG X p0.toPath.1 :=
      ⟨fun z hz => hp0.1 z (SimpleGraph.Walk.support_toPath_subset_support p0 hz),
       fun z hz => hp0.2 z (SimpleGraph.Walk.support_toPath_subset_support p0 hz)⟩
    generalize p0.toPath.1 = p at hp_path hp
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ huw rest =>
      cases rest with
      | nil =>
        rcases adj_in_prefix_or_appendix hAT hpref hpref_ne (hX_VG huX) (hX_VG hvX) huw with hpre | ⟨a, ha_app, hGa, hu_a, hv_a⟩
        · exact Or.inl hpre
        · right
          refine ⟨a, ha_app, hne, ?_, ?_, ⟨SimpleGraph.Walk.cons hGa SimpleGraph.Walk.nil, ?_, ?_⟩⟩
          · by_cases h : u ∈ AT.adhesion a
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huX, Finset.mem_sdiff.mpr ⟨hu_a, h⟩⟩)
          · by_cases h : v ∈ AT.adhesion a
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX, Finset.mem_sdiff.mpr ⟨hv_a, h⟩⟩)
          · intro z hz
            have hz' : z = u ∨ z = v := by simpa using hz
            rcases hz' with rfl | rfl <;> assumption
          · intro z hz _
            simpa using hz
      | @cons _ z _ hwz tail =>
        -- `w` is a genuine internal vertex (`w ≠ u`, `w ≠ v`), so `w ∈ VG \ X`, hence `w ∈ component a` for unique `a ∈ App(Tpref)`.
        have hnd : (u :: w :: tail.support).Nodup := by
          have := hp_path.support_nodup
          simpa [SimpleGraph.Walk.support_cons] using this
        have hwu : w ≠ u := fun h => by
          rw [h] at hnd; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
        have hwv : w ≠ v := by
          intro h
          have hv_mem : v ∈ tail.support := SimpleGraph.Walk.end_mem_support tail
          have hnd2 := (List.nodup_cons.mp hnd).2
          exact (List.nodup_cons.mp hnd2).1 (h ▸ hv_mem)
        have hw_mem : w ∈ (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwz tail)).support := by simp
        have hw_VG : w ∈ VG := hp.1 w hw_mem
        have hw_notX : w ∉ X := fun hX => (hp.2 w hw_mem hX).elim hwu hwv
        have hw_not_pref : w ∉ AT.bags Tpref := fun h => hw_notX (hpref_sub h)
        obtain ⟨a, ⟨ha_app, hw_cmp⟩, _⟩ :=
          (mem_bags_prefix_or_unique_appendix hAT.1 hpref hpref_ne hw_VG).resolve_left hw_not_pref
        -- Every internal vertex of `SimpleGraph.Walk.cons hwz tail` stays in `AT.component a`, and lifts to `(BT.inducedBG hBT a).G`!
        have hrest_lift : ∀ {x v' : ℕ} (q : G.Walk x v'),
            x ∈ AT.component a →
            (∀ y ∈ q.support, y ∈ VG ∧ (y ≠ v' → y ∉ X)) →
            ∃ q' : (BT.inducedBG hBT a).G.Walk x v',
              (∀ y ∈ q'.support, y ∈ AT.bags (AT.tree.subtree a) ∧ (y ≠ v' → y ∉ X)) := by
          intro x v' q hx_cmp hq
          induction q with
          | nil =>
            exact ⟨SimpleGraph.Walk.nil, fun y hy => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; subst hy
              exact ⟨(Finset.mem_sdiff.mp hx_cmp).1, fun h => absurd rfl h⟩⟩
          | @cons x₁ x₂ v'' h12 q' ih =>
            have hx2_VG : x₂ ∈ VG := (hq x₂ (by simp)).1
            have h12_a : (BT.inducedBG hBT a).G.Adj x₁ x₂ := inducedBG_adj_of_mem_component hAT hx_cmp hx2_VG h12
            have hx2_sub : x₂ ∈ AT.bags (AT.tree.subtree a) :=
              adj_mem_bags_subtree_of_mem_component hAT.1 hx_cmp hx2_VG h12
            by_cases hx2v : x₂ = v''
            · refine ⟨SimpleGraph.Walk.cons h12_a (hx2v ▸ SimpleGraph.Walk.nil), fun y hy => ?_⟩
              have hy' : y = x₁ ∨ y = v'' := by
                rcases List.mem_cons.mp hy with rfl | hy2
                · exact Or.inl rfl
                · right; cases hx2v; exact List.mem_singleton.mp hy2
              rcases hy' with hy1 | hy2
              · subst hy1; exact ⟨(Finset.mem_sdiff.mp hx_cmp).1, (hq _ (by simp)).2⟩
              · subst hy2; exact ⟨hx2v ▸ hx2_sub, fun h => absurd rfl h⟩
            · have hx2_notX : x₂ ∉ X := (hq x₂ (by simp)).2 hx2v
              have hx2_nadh : x₂ ∉ AT.adhesion a := fun h =>
                hx2_notX (hpref_sub (adhesion_appendix_subset_bags_prefix hpref ha_app h))
              have hx2_cmp : x₂ ∈ AT.component a := Finset.mem_sdiff.mpr ⟨hx2_sub, hx2_nadh⟩
              obtain ⟨q'a, hq'a⟩ := ih hx2_cmp (fun y hy => hq y (List.mem_cons_of_mem _ hy))
              refine ⟨SimpleGraph.Walk.cons h12_a q'a, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with hy1 | hy'
              · subst hy1; exact ⟨(Finset.mem_sdiff.mp hx_cmp).1, (hq _ (by simp)).2⟩
              · exact hq'a y hy'
        have hu_sub : u ∈ AT.bags (AT.tree.subtree a) :=
          adj_mem_bags_subtree_of_mem_component hAT.1 hw_cmp (hX_VG huX) huw.symm
        have huw_a : (BT.inducedBG hBT a).G.Adj u w :=
          (inducedBG_adj_of_mem_component hAT hw_cmp (hX_VG huX) huw.symm).symm
        obtain ⟨q_a, hq_a⟩ := hrest_lift (SimpleGraph.Walk.cons hwz tail) hw_cmp (fun y hy => by
          have hmem : y ∈ (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwz tail)).support :=
            List.mem_cons_of_mem _ hy
          have hyu : y ≠ u := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hy)
          exact ⟨hp.1 y hmem, fun hyv hyX => (hp.2 y hmem hyX).elim hyu hyv⟩)
        have hv_sub : v ∈ AT.bags (AT.tree.subtree a) := (hq_a v (SimpleGraph.Walk.end_mem_support q_a)).1
        right
        refine ⟨a, ha_app, hne, ?_, ?_, ⟨SimpleGraph.Walk.cons huw_a q_a, ?_, ?_⟩⟩
        · by_cases h : u ∈ AT.adhesion a
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huX, Finset.mem_sdiff.mpr ⟨hu_sub, h⟩⟩)
        · by_cases h : v ∈ AT.adhesion a
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX, Finset.mem_sdiff.mpr ⟨hv_sub, h⟩⟩)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hu_sub
          · exact (hq_a y hy').1
        · intro y hy hmem
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl rfl
          · by_contra hne_both
            push Not at hne_both
            exact (hq_a y hy').2 hne_both.2 (hsub_a a ha_app hmem)
  · rintro ⟨hne, huX, hvX, hpre | ⟨a, ha_app, _, _, _, ⟨p_a, hp_a⟩⟩⟩
    · obtain ⟨x, _, he⟩ := hpre
      obtain ⟨a, _, b, _, _, _, hadj, hsym, _⟩ := (hAT.2 x s(u, v)).mp he
      have huv : G.Adj u v := by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
      exact adj_torso_of_adj hX_VG huX hvX huv
    · refine ⟨hne, huX, hvX, ?_⟩
      -- Lift walk `p_a` in `(BT.inducedBG hBT a).G` directly to `G`!
      have hlift : ∀ {x y : ℕ} (q : (BT.inducedBG hBT a).G.Walk x y),
          InternallyDisjointFrom (AT.bags (AT.tree.subtree a)) ((X ∩ AT.component a) ∪ AT.adhesion a) q →
          ∃ qG : G.Walk x y, InternallyDisjointFrom VG X qG := by
        intro x y q hq
        have hmap : ∀ {x₀ y₀ : ℕ} (r : (BT.inducedBG hBT a).G.Walk x₀ y₀),
            ∃ rG : G.Walk x₀ y₀, rG.support = r.support := by
          intro x₀ y₀ r
          induction r with
          | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
          | @cons c d _ hcd r' ih =>
            obtain ⟨r'G, hsup⟩ := ih
            exact ⟨SimpleGraph.Walk.cons (inducedBG_adj_implies_G_adj hAT a hcd) r'G, by simp [hsup]⟩
        obtain ⟨qG, hsup⟩ := hmap q
        refine ⟨qG, fun z hz => bags_subtree_subset_vg hAT.1 a (hq.1 z (hsup ▸ hz)), fun z hz hzX => ?_⟩
        rw [hsup] at hz
        have hz_sub := hq.1 z hz
        apply hq.2 z hz
        by_cases hza : z ∈ AT.adhesion a
        · exact Finset.mem_union_right _ hza
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzX, Finset.mem_sdiff.mpr ⟨hz_sub, hza⟩⟩)
      exact hlift p_a hp_a

/-! ## Section 2: Mapping Space `Λ` and Claim A.7 (`[Dyn2023, App. A.3, cl:lambda]`) -/

/-- A mapping `λ : V → ℕ × FinGraph` is a valid choice on a subset `A_sub ⊆ App(Tpref)` if
`λ a ∈ reps^c(G_a, T_a)` for every `a ∈ A_sub`. -/
def IsLambdaOn (c : ℕ) {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG) (A_sub : Finset V)
    (lam : V → ℕ × FinGraph) : Prop :=
  ∀ a ∈ A_sub,
    lam a ∈ reps c
      ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
      ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
      ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD (ofAnnotatedTD_isBoundariedTD hAT) a)

/-- Vertex set `V(H^λ) = bags(Tpref) ∪ ⋃_{a ∈ App(Tpref)} V(H^λ(a))`. -/
noncomputable def lambdaVerts (AT : AnnotatedTD V) (Tpref : Finset V)
    (lam : V → ℕ × FinGraph) : Finset ℕ :=
  AT.bags Tpref ∪ (AT.tree.appendices Tpref).biUnion fun a => (lam a).2.verts

/-- Graph `H^λ` on `V(H^λ)` whose edges are `edges(Tpref) ∪ ⋃_{a ∈ App(Tpref)} E(H^λ(a))`. -/
def lambdaGraph (AT : AnnotatedTD V) (Tpref : Finset V) (lam : V → ℕ × FinGraph) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧
    ((∃ x ∈ Tpref, s(u, v) ∈ AT.edges x) ∨
     (∃ a ∈ AT.tree.appendices Tpref, (lam a).2.toSimpleGraph.Adj u v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp
    (fun ⟨x, hx, he⟩ => ⟨x, hx, by rwa [Sym2.eq_swap]⟩)
    (fun ⟨a, ha, hadj⟩ => ⟨a, ha, hadj.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Size increment `s^λ(a) = |V(H^λ(a)) \ adh(a)|`. -/
def lambdaSizeAt (AT : AnnotatedTD V) (lam : V → ℕ × FinGraph) (a : V) : ℕ :=
  ((lam a).2.verts \ AT.adhesion a).card

/-- Total size increment `s^λ = ∑_{a ∈ A_sub} s^λ(a)`. -/
def lambdaSize (AT : AnnotatedTD V) (A_sub : Finset V) (lam : V → ℕ × FinGraph) : ℕ :=
  ∑ a ∈ A_sub, lambdaSizeAt AT lam a

/-- Total depth increment `d^λ = ∑_{a ∈ App(Tpref)} (d^λ(a) + depth(a) * s^λ(a))`. -/
noncomputable def lambdaDepth (AT : AnnotatedTD V) (Tpref : Finset V) (lam : V → ℕ × FinGraph) : ℕ :=
  ∑ a ∈ AT.tree.appendices Tpref, ((lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a)

/-- Key properties of any `λ ∈ Λ`:
1. `V(H^λ) ∩ cmp(a) = V(H^λ(a)) \ adh(a)` for each `a ∈ App(Tpref)`;
2. `AT.bags Tpref ⊆ V(H^λ) ⊆ VG` and `IsCSmall AT.toRootedTD Tpref c (V(H^λ))`;
3. `H^λ = torso G VG (V(H^λ))`;
4. `|V(H^λ)| = |bags(Tpref)| + s^λ`;
5. `∑_{v ∈ V(H^λ)} d_T(v) = ∑_{v ∈ bags(Tpref)} d_T(v) + d^λ`. -/
theorem lambda_props {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam) :
    let X := lambdaVerts AT Tpref lam
    let A := AT.tree.appendices Tpref
    (∀ a ∈ A, X ∩ AT.component a = (lam a).2.verts \ AT.adhesion a) ∧
    AT.bags Tpref ⊆ X ∧ X ⊆ VG ∧
    IsCSmall AT.toRootedTD Tpref c X ∧
    (∀ u v, (lambdaGraph AT Tpref lam).Adj u v ↔ (torso G VG X).Adj u v) ∧
    X.card = (AT.bags Tpref).card + lambdaSize AT A lam ∧
    ∑ v ∈ X, AT.toRootedTD.depthFun hAT.1 v =
      (∑ v ∈ AT.bags Tpref, AT.toRootedTD.depthFun hAT.1 v) + lambdaDepth AT Tpref lam := by
  intro X A
  set BT := BoundariedTD.ofAnnotatedTD AT
  have hBT := ofAnnotatedTD_isBoundariedTD hAT
  -- Unpack each `lam a ∈ reps c ...`!
  have hrep : ∀ a ∈ A, ∃ Y_a : Finset ℕ,
      IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) Y_a ∧
      (lam a).1 = bDepthSum (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) Y_a ∧
      (lam a).2 = torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts (Y_a ∪ AT.adhesion a) := by
    intro a ha
    obtain ⟨Y_a, hcan, hd, hH⟩ := mem_reps_iff.mp (hlam a ha)
    refine ⟨Y_a, hcan, hd, ?_⟩
    simpa [BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion] using hH
  have hY_sub : ∀ a (ha : a ∈ A), (lam a).2.verts \ AT.adhesion a ⊆ AT.component a := by
    intro a ha
    obtain ⟨Y_a, hcan, _, hH⟩ := hrep a ha
    have hY_cmp : Y_a ⊆ AT.component a := by
      exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
    rw [hH]; dsimp only [torsoFinGraph]
    rw [Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hY_cmp hv)).2)]
    exact hY_cmp
  have hverts_eq : ∀ a ∈ A, (lam a).2.verts = ((lam a).2.verts \ AT.adhesion a) ∪ AT.adhesion a := by
    intro a ha
    obtain ⟨Y_a, hcan, _, hH⟩ := hrep a ha
    have hY_cmp : Y_a ⊆ AT.component a := by
      exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
    rw [hH]; dsimp only [torsoFinGraph]
    rw [Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hY_cmp hv)).2)]
  -- `X` is the disjoint union of `AT.bags Tpref` and `⋃_{a ∈ A} ((lam a).2.verts \ AT.adhesion a)`!
  have hX_split : X = AT.bags Tpref ∪ A.biUnion (fun a => (lam a).2.verts \ AT.adhesion a) := by
    ext v
    simp only [X, lambdaVerts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨a, ha, hv⟩)
      · exact Or.inl h
      · by_cases hadh : v ∈ AT.adhesion a
        · exact Or.inl (adhesion_appendix_subset_bags_prefix hpref ha hadh)
        · exact Or.inr ⟨a, ha, hv, hadh⟩
    · rintro (h | ⟨a, ha, hv, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, hv⟩
  have hdisj_pref : Disjoint (AT.bags Tpref) (A.biUnion fun a => (lam a).2.verts \ AT.adhesion a) := by
    rw [Finset.disjoint_left]
    intro v hvp hvu
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hvu
    exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref ha) (hY_sub a ha hva) hvp
  have hpair_disj : Set.PairwiseDisjoint (A : Set V) (fun a => (lam a).2.verts \ AT.adhesion a) := by
    intro a ha b hb hne
    exact Disjoint.mono (hY_sub a ha) (hY_sub b hb)
      (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref ha hb hne)
  have hinter : ∀ a ∈ A, X ∩ AT.component a = (lam a).2.verts \ AT.adhesion a := by
    intro a ha
    ext v
    simp only [Finset.mem_inter, hX_split, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv_pref | ⟨b, hb, hvb⟩, hv_cmp⟩
      · exact absurd hv_pref (Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref ha) hv_cmp)
      · by_cases hab : b = a
        · rwa [← hab]
        · exfalso
          exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref hb ha hab)
            (hY_sub b hb hvb) hv_cmp
    · intro hv
      exact ⟨Or.inr ⟨a, ha, hv⟩, hY_sub a ha hv⟩
  have hpref_sub : AT.bags Tpref ⊆ X := Finset.subset_union_left
  have hX_VG : X ⊆ VG := by
    rw [hX_split]
    refine Finset.union_subset (fun v hv => by obtain ⟨t, _, hvt⟩ := (AT.mem_bags_iff).mp hv; exact hAT.1.1 t hvt) ?_
    intro v hv
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
    exact component_subset_vg hAT.1 a (hY_sub a ha hva)
  have hcsmall : IsCSmall AT.toRootedTD Tpref c X := by
    refine ⟨hpref_sub, fun a ha => ?_⟩
    rw [hinter a ha]
    obtain ⟨Y_a, hcan, _, hH⟩ := hrep a ha
    have hY_cmp : Y_a ⊆ AT.component a := by
      exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
    rw [hH]; dsimp only [torsoFinGraph]
    rw [Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hY_cmp hv)).2)]
    exact hcan.2.1
  have hgraph : ∀ u v, (lambdaGraph AT Tpref lam).Adj u v ↔ (torso G VG X).Adj u v := by
    intro u v
    rw [torso_adj_iff_prefix_or_appendix hAT hpref hne hpref_sub hX_VG]
    have hH_adj : ∀ a ∈ A,
        (lam a).2.toSimpleGraph.Adj u v ↔
          (torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) ((X ∩ AT.component a) ∪ AT.adhesion a)).Adj u v := by
      intro a ha
      obtain ⟨Y_a, hcan, _, hH⟩ := hrep a ha
      have hY_eq : Y_a = X ∩ AT.component a := by
        rw [hinter a ha, hH]; dsimp only [torsoFinGraph]
        have hY_cmp : Y_a ⊆ AT.component a := by
          exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
        exact (Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hY_cmp hz)).2)).symm
      rw [hH, hY_eq, torsoFinGraph_toSimpleGraph]
      rfl
    constructor
    · rintro ⟨hne, ⟨x, hx, he⟩ | ⟨a, ha, hadj⟩⟩
      · obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop⟩ := (hAT.2 x s(u, v)).mp he
        have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq
        rw [htop] at hsp
        have huv_bag : u ∈ AT.bag x ∧ v ∈ AT.bag x := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsp.1
          · exact ⟨hsp.1.2, hsp.1.1⟩
        exact ⟨hne, hpref_sub ((AT.mem_bags_iff).mpr ⟨x, hx, huv_bag.1⟩),
          hpref_sub ((AT.mem_bags_iff).mpr ⟨x, hx, huv_bag.2⟩), Or.inl ⟨x, hx, he⟩⟩
      · have hta := (hH_adj a ha).mp hadj
        have hsub_X : (X ∩ AT.component a) ∪ AT.adhesion a ⊆ X :=
          Finset.union_subset Finset.inter_subset_left
            (Finset.Subset.trans (adhesion_appendix_subset_bags_prefix hpref ha) hpref_sub)
        exact ⟨hne, hsub_X hta.2.1, hsub_X hta.2.2.1, Or.inr ⟨a, ha, hta⟩⟩
    · rintro ⟨hne, _, _, hpre | ⟨a, ha, hta⟩⟩
      · exact ⟨hne, Or.inl hpre⟩
      · exact ⟨hne, Or.inr ⟨a, ha, (hH_adj a ha).mpr hta⟩⟩
  have hcard : X.card = (AT.bags Tpref).card + lambdaSize AT A lam := by
    rw [hX_split, Finset.card_union_of_disjoint hdisj_pref, Finset.card_biUnion hpair_disj]
    rfl
  have hdepth : ∑ v ∈ X, AT.toRootedTD.depthFun hAT.1 v =
      (∑ v ∈ AT.bags Tpref, AT.toRootedTD.depthFun hAT.1 v) + lambdaDepth AT Tpref lam := by
    rw [hX_split, Finset.sum_union hdisj_pref, Finset.sum_biUnion hpair_disj]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨Y_a, hcan, hd, hH⟩ := hrep a ha
    have hY_cmp : Y_a ⊆ AT.component a := by
      exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
    have hY_eq : (lam a).2.verts \ AT.adhesion a = Y_a := by
      rw [hH]; dsimp only [torsoFinGraph]
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hY_cmp hz)).2)
    have hsum_a : ∑ v ∈ (lam a).2.verts \ AT.adhesion a, AT.toRootedTD.depthFun hAT.1 v =
        ∑ v ∈ Y_a, (AT.tree.depth a +
          bDepthFun (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) v) := by
      rw [hY_eq]
      exact Finset.sum_congr rfl fun v hv => depthFun_eq_depth_add_bDepthFun hAT a (hY_cmp hv)
    rw [hsum_a, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, hd]
    unfold lambdaSizeAt bDepthSum
    rw [hY_eq]
    omega
  exact ⟨hinter, hpref_sub, hX_VG, hcsmall, hgraph, hcard, hdepth⟩

/-- Helper: treewidth is invariant under graph isomorphism on finite vertex sets. -/
lemma treewidthAtMost_of_iso {H₁ H₂ : SimpleGraph ℕ} {X₁ X₂ : Finset ℕ} {w : ℕ}
    (f : ℕ → ℕ) (g : ℕ → ℕ)
    (hf_mem : ∀ u ∈ X₁, f u ∈ X₂) (hg_mem : ∀ v ∈ X₂, g v ∈ X₁)
    (hfg : ∀ u ∈ X₁, g (f u) = u) (hgf : ∀ v ∈ X₂, f (g v) = v)
    (hadj : ∀ u ∈ X₁, ∀ v ∈ X₁, H₁.Adj u v ↔ H₂.Adj (f u) (f v))
    (htw : TreewidthAtMost H₁ X₁ w) : TreewidthAtMost H₂ X₂ w := by
  obtain ⟨m, D, hD, hw⟩ := htw
  let D' : RootedTD (Fin m) := { tree := D.tree, bag := fun t => (D.bag t).image f }
  refine ⟨m, D', ?_, ?_⟩
  · refine ⟨fun t v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; exact hf_mem u (hD.1 t hu), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨t, ht⟩ := hD.2.1 (g v) (hg_mem v hv)
      exact ⟨t, Finset.mem_image.mpr ⟨g v, ht, hgf v hv⟩⟩
    · intro u hu v hv h2
      have h1 : H₁.Adj (g u) (g v) := (hadj (g u) (hg_mem u hu) (g v) (hg_mem v hv)).mpr (by rwa [hgf u hu, hgf v hv])
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.1 (g u) (hg_mem u hu) (g v) (hg_mem v hv) h1
      exact ⟨t, Finset.mem_image.mpr ⟨g u, ht1, hgf u hu⟩, Finset.mem_image.mpr ⟨g v, ht2, hgf v hv⟩⟩
    · intro v hv
      have hset : {t : Fin m | v ∈ D'.bag t} = {t : Fin m | g v ∈ D.bag t} := by
        ext t
        simp only [Set.mem_ofPred_eq, D', Finset.mem_image]
        constructor
        · rintro ⟨u, hu, hfu⟩
          have : u = g v := by rw [← hfg u (hD.1 t hu), hfu]
          rwa [← this]
        · intro hg; exact ⟨g v, hg, hgf v hv⟩
      change (D.tree.toSimpleGraph.induce {t : Fin m | v ∈ D'.bag t}).Connected
      rw [hset]
      exact hD.2.2.2 (g v) (hg_mem v hv)
  · intro t; exact le_trans Finset.card_image_le (hw t)

/-- **Claim A.7 (`[Dyn2023, App. A.3, cl:lambda]`):**
1. If `λ ∈ Λ` has `tw(H^λ) ≤ 2k + 1` and minimizes `(s^λ, d^λ)` lexicographically among all such
   mappings in `Λ`, then `V(H^λ)` is a `d_T`-minimal `c`-small `k`-closure of `AT.bags Tpref`
   (and `H^λ = torso_G(V(H^λ))`).
2. If no `λ ∈ Λ` satisfies `tw(H^λ) ≤ 2k + 1`, then there is no `c`-small `k`-closure of
   `AT.bags Tpref`. -/
theorem claim_A_7 {c k : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty) :
    let A := AT.tree.appendices Tpref
    (∀ lam : V → ℕ × FinGraph,
      IsLambdaOn c AT hAT A lam →
      TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) →
      (∀ lam' : V → ℕ × FinGraph,
        IsLambdaOn c AT hAT A lam' →
        TreewidthAtMost (lambdaGraph AT Tpref lam') (lambdaVerts AT Tpref lam') (2 * k + 1) →
        lambdaSize AT A lam < lambdaSize AT A lam' ∨
        (lambdaSize AT A lam = lambdaSize AT A lam' ∧ lambdaDepth AT Tpref lam ≤ lambdaDepth AT Tpref lam')) →
      IsWeightMinimal G VG AT.toRootedTD Tpref k c
        (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) (lambdaVerts AT Tpref lam)) ∧
    ((∀ lam : V → ℕ × FinGraph, IsLambdaOn c AT hAT A lam →
        ¬ TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1)) →
      ∀ Y : Finset ℕ, ¬ (IsKClosure G VG k (AT.bags Tpref) Y ∧ IsCSmall AT.toRootedTD Tpref c Y)) := by
  intro A
  set BT := BoundariedTD.ofAnnotatedTD AT
  have hBT := ofAnnotatedTD_isBoundariedTD hAT
  -- Core reduction: any `c`-small `k`-closure `Y` of `AT.bags Tpref` maps to some `lam' ∈ Λ`
  -- with `H^{lam'} ≃ torso_G(Y)`, `|V(H^{lam'})| = |Y|`, and `d_T(V(H^{lam'})) ≤ d_T(Y)`!
  have hreduce : ∀ Y : Finset ℕ,
      IsKClosure G VG k (AT.bags Tpref) Y → IsCSmall AT.toRootedTD Tpref c Y →
      ∃ lam' : V → ℕ × FinGraph,
        IsLambdaOn c AT hAT A lam' ∧
        TreewidthAtMost (lambdaGraph AT Tpref lam') (lambdaVerts AT Tpref lam') (2 * k + 1) ∧
        (lambdaVerts AT Tpref lam').card = Y.card ∧
        ∑ v ∈ lambdaVerts AT Tpref lam', AT.toRootedTD.depthFun hAT.1 v ≤
          ∑ v ∈ Y, AT.toRootedTD.depthFun hAT.1 v := by
    intro Y hY_cl hY_sm
    -- For each `a ∈ A`, pick the canonical rep `Y₀ a` of `Y ∩ AT.component a`!
    have hex_can : ∀ a ∈ A, ∃ Y₀ : Finset ℕ,
        IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) Y₀ ∧
        TorsoEquivC c (BT.inducedBG hBT a) (Y ∩ AT.component a) Y₀ := by
      intro a ha
      have hsub : Y ∩ AT.component a ⊆ (BT.inducedBG hBT a).verts \ (BT.inducedBG hBT a).bnd := by
        rw [ofAnnotatedTD_inducedBG_sdiff_bnd hAT a]; exact Finset.inter_subset_right
      exact exists_canonicalRep (BT.inducedSubTD_isBoundariedTD hBT a) hsub (hY_sm.2 a ha)
    let Y0 (a : V) : Finset ℕ := if ha : a ∈ A then (hex_can a ha).choose else ∅
    let lam' (a : V) : ℕ × FinGraph :=
      (bDepthSum (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y0 a),
       torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts (Y0 a ∪ AT.adhesion a))
    have hlam'_on : IsLambdaOn c AT hAT A lam' := by
      intro a ha
      apply mem_reps_iff.mpr
      refine ⟨Y0 a, ?_, rfl, ?_⟩
      · simp only [Y0, ha, ↓reduceDIte]; exact (hex_can a ha).choose_spec.1
      · simp [lam', BT, BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion]
    obtain ⟨hinter', hpref', hX'_VG, hcsm', hgraph', hcard', hdepth'⟩ := lambda_props hAT hpref hne hlam'_on
    set X' := lambdaVerts AT Tpref lam'
    -- Unpack `FixBndIso` for each `a ∈ A`!
    have hiso_a : ∀ a (ha : a ∈ A),
        ∃ e : ℕ → ℕ, ∃ e_inv : ℕ → ℕ,
          (∀ v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a, e v ∈ Y0 a ∪ AT.adhesion a) ∧
          (∀ v ∈ Y0 a ∪ AT.adhesion a, e_inv v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a) ∧
          (∀ v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a, e_inv (e v) = v) ∧
          (∀ v ∈ Y0 a ∪ AT.adhesion a, e (e_inv v) = v) ∧
          (∀ v ∈ AT.adhesion a, e v = v) ∧
          (∀ v ∈ AT.adhesion a, e_inv v = v) ∧
          (∀ u ∈ (Y ∩ AT.component a) ∪ AT.adhesion a, ∀ v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a,
            (torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) ((Y ∩ AT.component a) ∪ AT.adhesion a)).Adj u v ↔
            (torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) (Y0 a ∪ AT.adhesion a)).Adj (e u) (e v)) := by
      intro a ha
      have hEq : TorsoEquivC c (BT.inducedBG hBT a) (Y ∩ AT.component a) (Y0 a) := by
        simp only [Y0, ha, ↓reduceDIte]; exact (hex_can a ha).choose_spec.2
      obtain ⟨_, _, eqv, heqv_fix, heqv_adj⟩ := hEq.2.2.2.2
      have hbnd : (BT.inducedBG hBT a).bnd = AT.adhesion a := by
        simp [BT, BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion]
      have hv1 : (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
          ((Y ∩ AT.component a) ∪ (BT.inducedBG hBT a).bnd)).verts = (Y ∩ AT.component a) ∪ AT.adhesion a := by
        simp [torsoFinGraph, hbnd]
      have hv2 : (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
          (Y0 a ∪ (BT.inducedBG hBT a).bnd)).verts = Y0 a ∪ AT.adhesion a := by
        simp [torsoFinGraph, hbnd]
      let to1 : ∀ {v}, v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a →
          v ∈ (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
            ((Y ∩ AT.component a) ∪ (BT.inducedBG hBT a).bnd)).verts := fun hv => hv1.symm ▸ hv
      let to2 : ∀ {v}, v ∈ Y0 a ∪ AT.adhesion a →
          v ∈ (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
            (Y0 a ∪ (BT.inducedBG hBT a).bnd)).verts := fun hv => hv2.symm ▸ hv
      let from1 : ∀ {v}, v ∈ (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
            ((Y ∩ AT.component a) ∪ (BT.inducedBG hBT a).bnd)).verts →
          v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a := fun hv => hv1 ▸ hv
      let from2 : ∀ {v}, v ∈ (torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
            (Y0 a ∪ (BT.inducedBG hBT a).bnd)).verts →
          v ∈ Y0 a ∪ AT.adhesion a := fun hv => hv2 ▸ hv
      let e (v : ℕ) : ℕ := if hv : v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a then (eqv ⟨v, to1 hv⟩).1 else v
      let e_inv (v : ℕ) : ℕ := if hv : v ∈ Y0 a ∪ AT.adhesion a then (eqv.symm ⟨v, to2 hv⟩).1 else v
      refine ⟨e, e_inv,
        fun v hv => by simp only [e, hv, ↓reduceDIte]; exact from2 (eqv ⟨v, to1 hv⟩).2,
        fun v hv => by simp only [e_inv, hv, ↓reduceDIte]; exact from1 (eqv.symm ⟨v, to2 hv⟩).2,
        fun v hv => by
          have hmem : (eqv ⟨v, to1 hv⟩).1 ∈ Y0 a ∪ AT.adhesion a := from2 (eqv ⟨v, to1 hv⟩).2
          simp only [e, e_inv, hv, hmem, ↓reduceDIte]
          exact congrArg Subtype.val (eqv.symm_apply_apply ⟨v, to1 hv⟩),
        fun v hv => by
          have hmem : (eqv.symm ⟨v, to2 hv⟩).1 ∈ (Y ∩ AT.component a) ∪ AT.adhesion a := from1 (eqv.symm ⟨v, to2 hv⟩).2
          simp only [e, e_inv, hv, hmem, ↓reduceDIte]
          exact congrArg Subtype.val (eqv.apply_symm_apply ⟨v, to2 hv⟩),
        fun v hv => by
          have hv' : v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a := Finset.mem_union_right _ hv
          simp only [e, hv', ↓reduceDIte]
          exact heqv_fix v (hbnd.symm ▸ hv) (to1 hv'),
        fun v hv => by
          have hv' : v ∈ Y0 a ∪ AT.adhesion a := Finset.mem_union_right _ hv
          have hfix := heqv_fix v (hbnd.symm ▸ hv) (to1 (Finset.mem_union_right _ hv))
          have heqv_v : eqv ⟨v, to1 (Finset.mem_union_right _ hv)⟩ = ⟨v, to2 hv'⟩ := Subtype.ext hfix
          simp only [e_inv, hv', ↓reduceDIte]
          rw [← heqv_v, eqv.symm_apply_apply],
        fun u hu v hv => by
          simp only [e, hu, hv, ↓reduceDIte]
          have h := heqv_adj ⟨u, to1 hu⟩ ⟨v, to1 hv⟩
          rw [torsoFinGraph_toSimpleGraph, torsoFinGraph_toSimpleGraph] at h
          have h1 : (torso (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
              ((Y ∩ AT.component a) ∪ (BT.inducedBG hBT a).bnd)) =
              torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) ((Y ∩ AT.component a) ∪ AT.adhesion a) := by
            rw [hbnd]; rfl
          have h2 : (torso (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts
              (Y0 a ∪ (BT.inducedBG hBT a).bnd)) =
              torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) (Y0 a ∪ AT.adhesion a) := by
            rw [hbnd]; rfl
          exact (Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj h1) u) v)).symm.trans
            (h.trans (Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj h2) _) _)))⟩
    -- Notice `Y0 a = X' ∩ AT.component a` for every `a ∈ A`!
    have hY0_eq : ∀ a (ha : a ∈ A), Y0 a = X' ∩ AT.component a := by
      intro a ha
      rw [hinter' a ha]
      have hY0_sub : Y0 a ⊆ AT.component a := by
        have hcan : IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y0 a) := by
          simp only [Y0, ha, ↓reduceDIte]; exact (hex_can a ha).choose_spec.1
        exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
      dsimp only [lam', torsoFinGraph]
      exact (Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hY0_sub hz)).2)).symm
    -- Glue the `e_a` across all `a ∈ A` with `id` on `AT.bags Tpref`!
    let f (v : ℕ) : ℕ :=
      if h : ∃ a, a ∈ A ∧ v ∈ AT.component a then (hiso_a h.choose h.choose_spec.1).choose v else v
    let g (v : ℕ) : ℕ :=
      if h : ∃ a, a ∈ A ∧ v ∈ AT.component a then (hiso_a h.choose h.choose_spec.1).choose_spec.choose v else v
    have hf_pref : ∀ v ∈ AT.bags Tpref, f v = v := fun v hv => by
      have hnot : ¬ ∃ a, a ∈ A ∧ v ∈ AT.component a := by
        rintro ⟨a, ha, hvc⟩
        exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref ha) hvc hv
      simp [f, hnot]
    have hg_pref : ∀ v ∈ AT.bags Tpref, g v = v := fun v hv => by
      have hnot : ¬ ∃ a, a ∈ A ∧ v ∈ AT.component a := by
        rintro ⟨a, ha, hvc⟩
        exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref ha) hvc hv
      simp [g, hnot]
    have hf_cmp : ∀ {a} (ha : a ∈ A) {v}, v ∈ AT.component a → f v = (hiso_a a ha).choose v := by
      intro a ha v hv
      have hex : ∃ b, b ∈ A ∧ v ∈ AT.component b := ⟨a, ha, hv⟩
      simp only [f, hex, ↓reduceDIte]
      have ha_eq : hex.choose = a := by
        by_contra hne'
        exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref hex.choose_spec.1 ha hne')
          hex.choose_spec.2 hv
      have hrew : ∀ (b : V) (hb : b ∈ A), b = a → (hiso_a b hb).choose v = (hiso_a a ha).choose v := by
        rintro b hb rfl; rfl
      exact hrew hex.choose hex.choose_spec.1 ha_eq
    have hg_cmp : ∀ {a} (ha : a ∈ A) {v}, v ∈ AT.component a → g v = (hiso_a a ha).choose_spec.choose v := by
      intro a ha v hv
      have hex : ∃ b, b ∈ A ∧ v ∈ AT.component b := ⟨a, ha, hv⟩
      simp only [g, hex, ↓reduceDIte]
      have ha_eq : hex.choose = a := by
        by_contra hne'
        exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref hex.choose_spec.1 ha hne')
          hex.choose_spec.2 hv
      have hrew : ∀ (b : V) (hb : b ∈ A), b = a → (hiso_a b hb).choose_spec.choose v = (hiso_a a ha).choose_spec.choose v := by
        rintro b hb rfl; rfl
      exact hrew hex.choose hex.choose_spec.1 ha_eq
    have hf_on_a : ∀ {a} (ha : a ∈ A) {v}, v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a →
        f v = (hiso_a a ha).choose v := by
      intro a ha v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hf_cmp ha (Finset.mem_inter.mp hv1).2
      · rw [hf_pref v (adhesion_appendix_subset_bags_prefix hpref ha hv2),
          ((hiso_a a ha).choose_spec.choose_spec.2.2.2.2.1 v hv2)]
    have hf_mem_Y0 : ∀ {a} (ha : a ∈ A) {v}, v ∈ Y ∩ AT.component a → f v ∈ Y0 a := by
      intro a ha v hv
      rw [hf_cmp ha (Finset.mem_inter.mp hv).2]
      have hmem := (hiso_a a ha).choose_spec.choose_spec.1 v (Finset.mem_union_left _ hv)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact h1
      · exfalso
        have heq := (hiso_a a ha).choose_spec.choose_spec.2.2.1 v (Finset.mem_union_left _ hv)
        rw [(hiso_a a ha).choose_spec.choose_spec.2.2.2.2.2.1 _ h2] at heq
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (heq ▸ h2)
    have hg_mem_Y : ∀ {a} (ha : a ∈ A) {v}, v ∈ Y0 a → g v ∈ Y ∩ AT.component a := by
      intro a ha v hv
      have hvc : v ∈ AT.component a := (Finset.mem_inter.mp (hY0_eq a ha ▸ hv)).2
      rw [hg_cmp ha hvc]
      have hmem := (hiso_a a ha).choose_spec.choose_spec.2.1 v (Finset.mem_union_left _ hv)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact h1
      · exfalso
        have heq := (hiso_a a ha).choose_spec.choose_spec.2.2.2.1 v (Finset.mem_union_left _ hv)
        rw [(hiso_a a ha).choose_spec.choose_spec.2.2.2.2.1 _ h2] at heq
        exact (Finset.mem_sdiff.mp hvc).2 (heq ▸ h2)
    have hf_mem : ∀ v ∈ Y, f v ∈ X' := by
      intro v hv
      rcases mem_bags_prefix_or_unique_appendix hAT.1 hpref hne (hY_cl.2.1 hv) with hvp | ⟨a, ⟨ha, hvc⟩, _⟩
      · rw [hf_pref v hvp]; exact hpref' hvp
      · exact (Finset.mem_inter.mp (hY0_eq a ha ▸ hf_mem_Y0 ha (Finset.mem_inter.mpr ⟨hv, hvc⟩))).1
    have hg_mem : ∀ v ∈ X', g v ∈ Y := by
      intro v hv
      rcases mem_bags_prefix_or_unique_appendix hAT.1 hpref hne (hX'_VG hv) with hvp | ⟨a, ⟨ha, hvc⟩, _⟩
      · rw [hg_pref v hvp]; exact hY_cl.1 hvp
      · exact (Finset.mem_inter.mp (hg_mem_Y ha (hY0_eq a ha ▸ Finset.mem_inter.mpr ⟨hv, hvc⟩))).1
    have hfg : ∀ v ∈ Y, g (f v) = v := by
      intro v hv
      rcases mem_bags_prefix_or_unique_appendix hAT.1 hpref hne (hY_cl.2.1 hv) with hvp | ⟨a, ⟨ha, hvc⟩, _⟩
      · rw [hf_pref v hvp, hg_pref v hvp]
      · have hfv : f v ∈ Y0 a := hf_mem_Y0 ha (Finset.mem_inter.mpr ⟨hv, hvc⟩)
        have hfv_c : f v ∈ AT.component a := (Finset.mem_inter.mp (hY0_eq a ha ▸ hfv)).2
        rw [hg_cmp ha hfv_c, hf_cmp ha hvc]
        exact (hiso_a a ha).choose_spec.choose_spec.2.2.1 v (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvc⟩))
    have hgf : ∀ v ∈ X', f (g v) = v := by
      intro v hv
      rcases mem_bags_prefix_or_unique_appendix hAT.1 hpref hne (hX'_VG hv) with hvp | ⟨a, ⟨ha, hvc⟩, _⟩
      · rw [hg_pref v hvp, hf_pref v hvp]
      · have hgv : g v ∈ Y ∩ AT.component a := hg_mem_Y ha (hY0_eq a ha ▸ Finset.mem_inter.mpr ⟨hv, hvc⟩)
        rw [hf_cmp ha (Finset.mem_inter.mp hgv).2, hg_cmp ha hvc]
        exact (hiso_a a ha).choose_spec.choose_spec.2.2.2.1 v (Finset.mem_union_left _ (hY0_eq a ha ▸ Finset.mem_inter.mpr ⟨hv, hvc⟩))
    have hadj_iso : ∀ u ∈ Y, ∀ v ∈ Y, (torso G VG Y).Adj u v ↔ (lambdaGraph AT Tpref lam').Adj (f u) (f v) := by
      intro u hu v hv
      rw [hgraph', torso_adj_iff_prefix_or_appendix hAT hpref hne hY_cl.1 hY_cl.2.1,
        torso_adj_iff_prefix_or_appendix hAT hpref hne hpref' hX'_VG]
      have hne_iff : u ≠ v ↔ f u ≠ f v := ⟨fun h hEq => h (by rw [← hfg u hu, ← hfg v hv, hEq]), fun h hEq => h (congrArg f hEq)⟩
      constructor
      · rintro ⟨hne, _, _, ⟨x, hx, he⟩ | ⟨a, ha, hta⟩⟩
        · obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop⟩ := (hAT.2 x s(u, v)).mp he
          have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq; rw [htop] at hsp
          have huv_b : u ∈ AT.bag x ∧ v ∈ AT.bag x := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
          rw [hf_pref u ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.1⟩), hf_pref v ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.2⟩)]
          exact ⟨hne, hf_mem u hu |> fun h => by rwa [hf_pref u ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.1⟩)] at h,
            hf_mem v hv |> fun h => by rwa [hf_pref v ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.2⟩)] at h,
            Or.inl ⟨x, hx, he⟩⟩
        · refine ⟨hne_iff.mp hne, hf_mem u hu, hf_mem v hv, Or.inr ⟨a, ha, ?_⟩⟩
          have hta' : (torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) ((Y ∩ AT.component a) ∪ AT.adhesion a)).Adj u v := hta
          rw [← hY0_eq a ha, hf_on_a ha hta'.2.1, hf_on_a ha hta'.2.2.1]
          exact ((hiso_a a ha).choose_spec.choose_spec.2.2.2.2.2.2 u hta'.2.1 v hta'.2.2.1).mp hta'
      · rintro ⟨hne, _, _, ⟨x, hx, he⟩ | ⟨a, ha, hta⟩⟩
        · obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop⟩ := (hAT.2 x s(f u, f v)).mp he
          have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq; rw [htop] at hsp
          have huv_b : f u ∈ AT.bag x ∧ f v ∈ AT.bag x := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
          have hfu_eq : u = f u :=
            (hfg u hu).symm.trans (hg_pref (f u) ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.1⟩))
          have hfv_eq : v = f v :=
            (hfg v hv).symm.trans (hg_pref (f v) ((AT.mem_bags_iff).mpr ⟨x, hx, huv_b.2⟩))
          rw [← hfu_eq, ← hfv_eq] at hne he
          exact ⟨hne, hu, hv, Or.inl ⟨x, hx, he⟩⟩
        · refine ⟨hne_iff.mpr hne, hu, hv, Or.inr ⟨a, ha, ?_⟩⟩
          have hta' : (torso (BT.inducedBG hBT a).G (AT.bags (AT.tree.subtree a)) (Y0 a ∪ AT.adhesion a)).Adj (f u) (f v) :=
            hY0_eq a ha ▸ hta
          have hu_a : u ∈ (Y ∩ AT.component a) ∪ AT.adhesion a := by
            rcases Finset.mem_union.mp hta'.2.1 with h1 | h2
            · exact Finset.mem_union_left _ (hfg u hu ▸ hg_mem_Y ha h1)
            · have : u = f u := (hfg u hu).symm.trans (hg_pref _ (adhesion_appendix_subset_bags_prefix hpref ha h2))
              exact Finset.mem_union_right _ (this.symm ▸ h2)
          have hv_a : v ∈ (Y ∩ AT.component a) ∪ AT.adhesion a := by
            rcases Finset.mem_union.mp hta'.2.2.1 with h1 | h2
            · exact Finset.mem_union_left _ (hfg v hv ▸ hg_mem_Y ha h1)
            · have : v = f v := (hfg v hv).symm.trans (hg_pref _ (adhesion_appendix_subset_bags_prefix hpref ha h2))
              exact Finset.mem_union_right _ (this.symm ▸ h2)
          rw [hf_on_a ha hu_a, hf_on_a ha hv_a] at hta'
          exact ((hiso_a a ha).choose_spec.choose_spec.2.2.2.2.2.2 u hu_a v hv_a).mpr hta'
    have htw' : TreewidthAtMost (lambdaGraph AT Tpref lam') X' (2 * k + 1) :=
      treewidthAtMost_of_iso f g hf_mem hg_mem hfg hgf hadj_iso hY_cl.2.2
    -- Cardinality `X'.card = Y.card` (since `f, g` are mutually inverse between `Y` and `X'`)!
    have hcard_eq : X'.card = Y.card :=
      (Finset.card_bij (fun v _ => f v) (fun v hv => hf_mem v hv)
        (fun u hu v hv hEq => by rw [← hfg u hu, ← hfg v hv, hEq])
        (fun v hv => ⟨g v, hg_mem v hv, hgf v hv⟩)).symm
    -- Depth sum `∑ v ∈ X', d_T(v) ≤ ∑ v ∈ Y, d_T(v)`!
    have hY_split : Y = AT.bags Tpref ∪ A.biUnion (fun a => Y ∩ AT.component a) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hv
        rcases mem_bags_prefix_or_unique_appendix hAT.1 hpref hne (hY_cl.2.1 hv) with h | ⟨a, ⟨ha, hvc⟩, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, ha, hv, hvc⟩
      · rintro (h | ⟨_, _, hv, _⟩)
        · exact hY_cl.1 h
        · exact hv
    have hdisj_Y : Disjoint (AT.bags Tpref) (A.biUnion fun a => Y ∩ AT.component a) := by
      rw [Finset.disjoint_left]
      intro v hvp hvu
      obtain ⟨a, ha, hv_int⟩ := Finset.mem_biUnion.mp hvu
      exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref ha)
        (Finset.mem_inter.mp hv_int).2 hvp
    have hpair_Y : Set.PairwiseDisjoint (A : Set V) (fun a => Y ∩ AT.component a) := fun a ha b hb hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref ha hb hne)
    have hdepth_le : ∑ v ∈ X', AT.toRootedTD.depthFun hAT.1 v ≤ ∑ v ∈ Y, AT.toRootedTD.depthFun hAT.1 v := by
      rw [hdepth', hY_split, Finset.sum_union hdisj_Y, Finset.sum_biUnion hpair_Y]
      apply Nat.add_le_add_left
      unfold lambdaDepth
      apply Finset.sum_le_sum
      intro a ha
      have haA : a ∈ A := ha
      have hcan : IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y0 a) := by
        dsimp only [Y0]; rw [dif_pos haA]; exact (hex_can a haA).choose_spec.1
      have hEq : TorsoEquivC c (BT.inducedBG hBT a) (Y ∩ AT.component a) (Y0 a) := by
        dsimp only [Y0]; rw [dif_pos haA]; exact (hex_can a haA).choose_spec.2
      have hble := hcan.2.2 (Y ∩ AT.component a) (torsoEquivC_symm hEq)
      have hd_le : bDepthSum (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y0 a) ≤
          bDepthSum (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y ∩ AT.component a) := by
        unfold bSubsetLe at hble; omega
      have hsz_eq : lambdaSizeAt AT lam' a = (Y ∩ AT.component a).card := by
        unfold lambdaSizeAt
        rw [← hinter' a ha, ← hY0_eq a ha]
        exact (torsoEquiv_card_eq hEq.2.2).symm
      have hsum_Ya : ∑ v ∈ Y ∩ AT.component a, AT.toRootedTD.depthFun hAT.1 v =
          bDepthSum (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) (Y ∩ AT.component a) +
            AT.tree.depth a * (Y ∩ AT.component a).card := by
        have h1 : ∑ v ∈ Y ∩ AT.component a, AT.toRootedTD.depthFun hAT.1 v =
            ∑ v ∈ Y ∩ AT.component a, (AT.tree.depth a +
              bDepthFun (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) v) :=
          Finset.sum_congr rfl fun v hv => depthFun_eq_depth_add_bDepthFun hAT a (Finset.mem_inter.mp hv).2
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, add_comm]
        rfl
      rw [hsum_Ya, hsz_eq]
      dsimp only [lam']
      omega
    exact ⟨lam', hlam'_on, htw', hcard_eq, hdepth_le⟩
  refine ⟨?_, ?_⟩
  · intro lam hlam htw hmin
    obtain ⟨_, hpref_sub, hX_VG, hcsm, hgraph, hcard, hdepth⟩ := lambda_props hAT hpref hne hlam
    have htw_torso : TreewidthAtMost (torso G VG (lambdaVerts AT Tpref lam)) (lambdaVerts AT Tpref lam) (2 * k + 1) := by
      have hEq : torso G VG (lambdaVerts AT Tpref lam) = lambdaGraph AT Tpref lam := by
        ext u v; exact (hgraph u v).symm
      rw [hEq]; exact htw
    refine ⟨⟨hpref_sub, hX_VG, htw_torso⟩, hcsm, fun Y hY_cl hY_sm => ?_⟩
    obtain ⟨lam', hlam', htw', hcard'_Y, hdepth'_Y⟩ := hreduce Y hY_cl hY_sm
    obtain ⟨_, _, _, _, _, hcard', hdepth'⟩ := lambda_props hAT hpref hne hlam'
    have hcard_lam : (lambdaVerts AT Tpref lam).card = (AT.bags Tpref).card + lambdaSize AT A lam := hcard
    have hcard_lam' : (lambdaVerts AT Tpref lam').card = (AT.bags Tpref).card + lambdaSize AT A lam' := hcard'
    rcases hmin lam' hlam' htw' with hlt | ⟨heq, hdle⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have hnat : ∑ v ∈ lambdaVerts AT Tpref lam, AT.toRootedTD.depthFun hAT.1 v ≤
          ∑ v ∈ Y, AT.toRootedTD.depthFun hAT.1 v := by omega
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      exact_mod_cast hnat
  · intro hnone Y ⟨hY_cl, hY_sm⟩
    obtain ⟨lam', hlam', htw', _, _⟩ := hreduce Y hY_cl hY_sm
    exact hnone lam' hlam' htw'

/-! ## Section 3: Induced Boundaried TD `TD_λ(x)` and Bottom-Up DP `zetaDP` -/

/-- The combined prefix `S = Tpref ∪ App(Tpref)` on which Step 1 runs its bottom-up DP. -/
def dpNodes (T : RootedTree V) (Tpref : Finset V) : Finset V :=
  Tpref ∪ T.appendices Tpref

lemma dpNodes_isPrefix {T : RootedTree V} {Tpref : Finset V} (hpref : T.IsPrefix Tpref) :
    T.IsPrefix (dpNodes T Tpref) := by
  intro x hx p hp
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (hpref x h p hp)
  · obtain ⟨_, p', hp'_pref, hp'⟩ := (T.mem_appendices_iff).mp h
    rw [hp] at hp'; cases Option.some.inj hp'
    exact Finset.mem_union_left _ hp'_pref

/-- Appendices have no strict descendants in `dpNodes T Tpref`. -/
lemma appendix_no_strict_desc_in_dpNodes {T : RootedTree V} {Tpref : Finset V}
    (hpref : T.IsPrefix Tpref) {a y : V} (ha : a ∈ T.appendices Tpref)
    (hy : y ∈ dpNodes T Tpref) (hanc : T.Ancestor a y) : y = a := by
  by_contra hne
  have ha_not : a ∉ Tpref := ((T.mem_appendices_iff).mp ha).1
  rcases Finset.mem_union.mp hy with hyp | hya
  · exact ha_not (T.ancestor_mem_of_isPrefix hpref hyp hanc)
  · obtain ⟨_, p, hp_pref, hp_par⟩ := (T.mem_appendices_iff).mp hya
    have ha_p : T.Ancestor a p := T.ancestor_parent_of_ne hanc (Ne.symm hne) hp_par
    exact ha_not (T.ancestor_mem_of_isPrefix hpref hp_pref ha_p)

/-- Nodes of `S_x = dpNodes T Tpref ∩ T.subtree x`. -/
noncomputable def dpSubNodes (T : RootedTree V) (Tpref : Finset V) (x : V) : Finset V :=
  dpNodes T Tpref ∩ T.subtree x

/-- Appendices below `x`: `A_x = App(Tpref) ∩ T.subtree x`. -/
noncomputable def appSub (T : RootedTree V) (Tpref : Finset V) (x : V) : Finset V :=
  T.appendices Tpref ∩ T.subtree x

/-- Prefix nodes below `x`: `Tpref_x = Tpref ∩ T.subtree x`. -/
noncomputable def prefSub (T : RootedTree V) (Tpref : Finset V) (x : V) : Finset V :=
  Tpref ∩ T.subtree x

lemma appSub_of_mem_appendices {T : RootedTree V} {Tpref : Finset V}
    (hpref : T.IsPrefix Tpref) {a : V} (ha : a ∈ T.appendices Tpref) :
    appSub T Tpref a = {a} := by
  ext y
  simp only [appSub, Finset.mem_inter, T.mem_subtree_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hay⟩
    exact appendix_no_strict_desc_in_dpNodes hpref ha (Finset.mem_union_right _ hy) hay
  · intro h; subst h; exact ⟨ha, T.ancestor_refl y⟩

lemma dpSubNodes_of_mem_appendices {T : RootedTree V} {Tpref : Finset V}
    (hpref : T.IsPrefix Tpref) {a : V} (ha : a ∈ T.appendices Tpref) :
    dpSubNodes T Tpref a = {a} := by
  ext y
  simp only [dpSubNodes, Finset.mem_inter, T.mem_subtree_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hay⟩; exact appendix_no_strict_desc_in_dpNodes hpref ha hy hay
  · intro h; subst h; exact ⟨Finset.mem_union_right _ ha, T.ancestor_refl y⟩

/-- Rooted tree structure on `S_x = dpSubNodes T Tpref x`. -/
noncomputable def dpSubTree (T : RootedTree V) (Tpref : Finset V) (hpref : T.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes T Tpref) : RootedTree {u : V // u ∈ dpSubNodes T Tpref x} where
  root := ⟨x, Finset.mem_inter.mpr ⟨hx, T.self_mem_subtree x⟩⟩
  parent u :=
    if hne : u.1 = x then none
    else
      match hp : T.parent u.1 with
      | none => none
      | some p =>
        some ⟨p, Finset.mem_inter.mpr
          ⟨dpNodes_isPrefix hpref u.1 (Finset.mem_inter.mp u.2).1 p hp,
           (T.mem_subtree_iff).mpr (T.ancestor_parent_of_ne
             ((T.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) (Ne.symm hne) hp)⟩⟩
  parent_root := by simp
  reaches_root := by
    have hS_pref := dpNodes_isPrefix hpref
    intro u
    suffices h : ∀ d : ℕ, ∀ z : {u : V // u ∈ dpSubNodes T Tpref x},
        T.depth z.1 - T.depth x ≤ d →
        ∃ k, (parentStep (fun v : {u : V // u ∈ dpSubNodes T Tpref x} =>
          if hne : v.1 = x then none
          else match hp : T.parent v.1 with
          | none => none
          | some p => some ⟨p, Finset.mem_inter.mpr
              ⟨hS_pref v.1 (Finset.mem_inter.mp v.2).1 p hp,
               (T.mem_subtree_iff).mpr (T.ancestor_parent_of_ne
                 ((T.mem_subtree_iff).mp (Finset.mem_inter.mp v.2).2) (Ne.symm hne) hp)⟩⟩))^[k]
          (some z) = some ⟨x, Finset.mem_inter.mpr ⟨hx, T.self_mem_subtree x⟩⟩ from
      h (T.depth u.1 - T.depth x) u le_rfl
    intro d
    induction d with
    | zero =>
      intro z hz
      have hanc : T.Ancestor x z.1 := (T.mem_subtree_iff).mp (Finset.mem_inter.mp z.2).2
      have hdx : T.depth x ≤ T.depth z.1 := T.depth_le_of_ancestor hanc
      have hEq : x = z.1 := T.eq_of_ancestor_of_depth_eq hanc (by omega)
      refine ⟨0, ?_⟩; exact congrArg some (Subtype.ext hEq.symm)
    | succ d ih =>
      intro z hz
      by_cases hzx : z.1 = x
      · exact ⟨0, congrArg some (Subtype.ext hzx)⟩
      · cases hp : T.parent z.1 with
        | none =>
          have hzr : z.1 = T.root := T.parent_eq_none_iff.mp hp
          have hanc : T.Ancestor x z.1 := (T.mem_subtree_iff).mp (Finset.mem_inter.mp z.2).2
          exact absurd (T.ancestor_antisymm hanc (hzr ▸ T.root_ancestor x)).symm hzx
        | some p =>
          have hp_mem : p ∈ dpSubNodes T Tpref x := Finset.mem_inter.mpr
            ⟨hS_pref z.1 (Finset.mem_inter.mp z.2).1 p hp,
             (T.mem_subtree_iff).mpr (T.ancestor_parent_of_ne
               ((T.mem_subtree_iff).mp (Finset.mem_inter.mp z.2).2) (Ne.symm hzx) hp)⟩
          have hdep := T.depth_eq_succ_of_parent hp
          have hpx := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (Finset.mem_inter.mp hp_mem).2)
          have hzx_dep := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (Finset.mem_inter.mp z.2).2)
          obtain ⟨k, hk⟩ := ih ⟨p, hp_mem⟩ (by dsimp only; omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have hstep : parentStep (fun v : {u : V // u ∈ dpSubNodes T Tpref x} =>
              if hne : v.1 = x then none
              else match hp' : T.parent v.1 with
              | none => none
              | some q => some ⟨q, Finset.mem_inter.mpr
                  ⟨hS_pref v.1 (Finset.mem_inter.mp v.2).1 q hp',
                   (T.mem_subtree_iff).mpr (T.ancestor_parent_of_ne
                     ((T.mem_subtree_iff).mp (Finset.mem_inter.mp v.2).2) (Ne.symm hne) hp')⟩⟩)
              (some z) =
              some ⟨p, hp_mem⟩ := by
            simp only [parentStep, Option.bind_some, hzx, ↓reduceDIte]
            generalize_proofs _; revert ‹_›; rw [hp]; intro _; rfl
          rw [hstep]; exact hk

/-- Binary boundaried graph `H_x^λ` (with boundary `AT.adhesion x`). -/
noncomputable def lambdaSubBG
    (AT : AnnotatedTD V) (Tpref : Finset V) (x : V) (lam : V → ℕ × FinGraph)
    (hx_adh : AT.adhesion x ⊆ AT.bags (prefSub AT.tree Tpref x) ∪
      (appSub AT.tree Tpref x).biUnion fun a => (lam a).2.verts) : BoundariedGraph where
  G :=
    { Adj := fun u v =>
        u ≠ v ∧ ¬ (u ∈ AT.adhesion x ∧ v ∈ AT.adhesion x) ∧
        ((∃ y ∈ prefSub AT.tree Tpref x, s(u, v) ∈ AT.edges y) ∨
         (∃ a ∈ appSub AT.tree Tpref x, (lam a).2.toSimpleGraph.Adj u v))
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨hv, hu⟩ => h.2.1 ⟨hu, hv⟩,
        h.2.2.imp (fun ⟨y, hy, he⟩ => ⟨y, hy, by rwa [Sym2.eq_swap]⟩)
          (fun ⟨a, ha, ha'⟩ => ⟨a, ha, ha'.symm⟩)⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  verts := AT.bags (prefSub AT.tree Tpref x) ∪ (appSub AT.tree Tpref x).biUnion fun a => (lam a).2.verts
  bnd := AT.adhesion x
  bnd_sub := hx_adh
  no_bnd_edges := fun _ hu _ hv h => h.2.1 ⟨hu, hv⟩

/-- Boundary edge set `W_x^λ = (⋃_{a ∈ A_x} E(H^λ(a))) ∩ pairs(AT.adhesion x)`. -/
noncomputable def lambdaBndEdges (AT : AnnotatedTD V) (Tpref : Finset V) (x : V)
    (lam : V → ℕ × FinGraph) : Finset (Sym2 ℕ) :=
  ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.adhesion x)

/-- Natural boundaried tree decomposition `TD_λ(x) = (T_x^λ, bag_x^λ, edges_x^λ)` of `H_x^λ`
on `S_x = dpSubNodes AT.tree Tpref x`. -/
noncomputable def lambdaSubTD (AT : AnnotatedTD V) (Tpref : Finset V) (hpref : AT.tree.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref) (lam : V → ℕ × FinGraph) :
    BoundariedTD {u : V // u ∈ dpSubNodes AT.tree Tpref x} where
  tree := dpSubTree AT.tree Tpref hpref x hx
  bag u := if u.1 ∈ AT.tree.appendices Tpref then (lam u.1).2.verts else AT.bag u.1
  edges u :=
    if u.1 ∈ AT.tree.appendices Tpref then
      (lam u.1).2.edges \ pairFinset (AT.adhesion u.1)
    else
      AT.edges u.1 ∪
        (((appSub AT.tree Tpref u.1).biUnion fun a => (lam a).2.edges) ∩
          (pairFinset (AT.bag u.1) \ pairFinset (AT.adhesion u.1)))
  bnd := AT.adhesion x

lemma dpSubTree_parent_map_val {T : RootedTree V} {Tpref : Finset V} (hpref : T.IsPrefix Tpref)
    {x : V} (hx : x ∈ dpNodes T Tpref) (w : {u : V // u ∈ dpSubNodes T Tpref x}) :
    ((dpSubTree T Tpref hpref x hx).parent w).map Subtype.val =
      if w.1 = x then none else T.parent w.1 := by
  by_cases hne : w.1 = x
  · simp [dpSubTree, hne]
  · simp only [dpSubTree, hne, ↓reduceDIte]
    split <;> simp [*]

lemma dpSubTree_parent_eq_some {T : RootedTree V} {Tpref : Finset V} (hpref : T.IsPrefix Tpref)
    {x : V} (hx : x ∈ dpNodes T Tpref) {w p : {u : V // u ∈ dpSubNodes T Tpref x}}
    (h : (dpSubTree T Tpref hpref x hx).parent w = some p) :
    w.1 ≠ x ∧ T.parent w.1 = some p.1 := by
  have hm := congrArg (Option.map Subtype.val) h
  rw [dpSubTree_parent_map_val] at hm
  split_ifs at hm with hne
  · cases hm
  · exact ⟨hne, hm⟩

lemma dpSubTree_isBinary {T : RootedTree V} {Tpref : Finset V} (hpref : T.IsPrefix Tpref)
    (hbin : T.IsBinary) (x : V) (hx : x ∈ dpNodes T Tpref) :
    (dpSubTree T Tpref hpref x hx).IsBinary := by
  intro u
  have hsub : ((dpSubTree T Tpref hpref x hx).children u).image Subtype.val ⊆ T.children u.1 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hpar := ((dpSubTree T Tpref hpref x hx).mem_children_iff).mp hw
    exact (T.mem_children_iff).mpr (dpSubTree_parent_eq_some hpref hx hpar).2
  have hinj : Set.InjOn Subtype.val (↑((dpSubTree T Tpref hpref x hx).children u) : Set {w // w ∈ dpSubNodes T Tpref x}) :=
    fun _ _ _ _ h => Subtype.ext h
  rw [← Finset.card_image_of_injOn hinj]
  exact le_trans (Finset.card_le_card hsub) (hbin u.1)

lemma lambdaSubTD_widthAtMost {c ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hW : AT.WidthAtMost ℓ)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam) :
    (lambdaSubTD AT Tpref hpref x hx lam).WidthAtMost (c + ℓ) := by
  intro u
  change (if u.1 ∈ AT.tree.appendices Tpref then (lam u.1).2.verts else AT.bag u.1).card ≤ (c + ℓ) + 1
  split_ifs with ha
  · have ha_sub : u.1 ∈ appSub AT.tree Tpref x :=
      Finset.mem_inter.mpr ⟨ha, (Finset.mem_inter.mp u.2).2⟩
    obtain ⟨Y_a, hcan, _, hH⟩ := mem_reps_iff.mp (hlam u.1 ha_sub)
    rw [hH]; dsimp only [torsoFinGraph, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
    have hadh_le : (AT.adhesion u.1).card ≤ ℓ + 1 := by
      have : AT.adhesion u.1 ⊆ AT.bag u.1 := by
        unfold RootedTD.adhesion; cases AT.tree.parent u.1 <;> simp [Finset.inter_subset_left]
      exact le_trans (Finset.card_le_card this) (hW u.1)
    have hY_le : Y_a.card ≤ c := hcan.2.1
    have := Finset.card_union_le Y_a (AT.adhesion u.1)
    omega
  · have := hW u.1; omega

/-- Helper: adhesion of `u` inside `lambdaSubTD AT Tpref hpref x hx lam` equals `AT.adhesion u.1`. -/
lemma lambdaSubTD_bAdhesion {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam)
    (u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}) :
    (lambdaSubTD AT Tpref hpref x hx lam).bAdhesion u = AT.adhesion u.1 := by
  unfold BoundariedTD.bAdhesion
  cases hpar : (lambdaSubTD AT Tpref hpref x hx lam).tree.parent u with
  | none =>
    have hux : u.1 = x := by
      have hm := congrArg (Option.map Subtype.val) hpar
      change ((dpSubTree AT.tree Tpref hpref x hx).parent u).map Subtype.val = none at hm
      rw [dpSubTree_parent_map_val] at hm
      split_ifs at hm with h
      · exact h
      · have hur : u.1 = AT.tree.root := AT.tree.parent_eq_none_iff.mp hm
        have hanc : AT.tree.Ancestor x u.1 := (AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2
        exact (AT.tree.ancestor_antisymm hanc (hur ▸ AT.tree.root_ancestor x)).symm
    change AT.adhesion x = AT.adhesion u.1
    rw [hux]
  | some p =>
    have hp : AT.tree.parent u.1 = some p.1 := (dpSubTree_parent_eq_some hpref hx hpar).2
    have hp_pref : p.1 ∈ Tpref := by
      have hup : u.1 ∈ dpNodes AT.tree Tpref := (Finset.mem_inter.mp u.2).1
      rcases Finset.mem_union.mp hup with h1 | h2
      · exact hpref u.1 h1 p.1 hp
      · obtain ⟨_, p', hp'_pref, hp'⟩ := (AT.tree.mem_appendices_iff).mp h2
        rw [hp] at hp'; cases Option.some.inj hp'; exact hp'_pref
    have hp_not_app : p.1 ∉ AT.tree.appendices Tpref := fun ha =>
      ((AT.tree.mem_appendices_iff).mp ha).1 hp_pref
    dsimp only [lambdaSubTD]
    simp only [hp_not_app, ↓reduceIte]
    by_cases hua : u.1 ∈ AT.tree.appendices Tpref
    · simp only [hua, ↓reduceIte]
      have hu_sub : u.1 ∈ appSub AT.tree Tpref x :=
        Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩
      obtain ⟨Y_a, hcan, _, hH⟩ := mem_reps_iff.mp (hlam u.1 hu_sub)
      rw [hH]; dsimp only [torsoFinGraph, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
      have hY_cmp : Y_a ⊆ AT.component u.1 := ofAnnotatedTD_inducedBG_sdiff_bnd hAT u.1 ▸ hcan.1
      have hadh_sub : AT.adhesion u.1 ⊆ AT.bag p.1 := by
        unfold RootedTD.adhesion; rw [hp]; exact Finset.inter_subset_right
      have hY_disj : Disjoint Y_a (AT.bag p.1) :=
        Disjoint.mono_left hY_cmp (Disjoint.mono_right
          (fun z hz => (AT.mem_bags_iff).mpr ⟨p.1, hp_pref, hz⟩)
          (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua))
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hY_disj,
        Finset.empty_union, Finset.inter_eq_left.mpr hadh_sub]
    · simp only [hua, ↓reduceIte]
      unfold RootedTD.adhesion; rw [hp]

/-- For `x ∈ dpNodes AT.tree Tpref` and valid `lam` on `appSub x`, `AT.adhesion x ⊆ V(H_x^λ)`. -/
lemma adhesion_subset_lambdaSubBG_verts {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    {x : V} (hx : x ∈ dpNodes AT.tree Tpref)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam) :
    AT.adhesion x ⊆ AT.bags (prefSub AT.tree Tpref x) ∪
      (appSub AT.tree Tpref x).biUnion fun a => (lam a).2.verts := by
  rcases Finset.mem_union.mp hx with hxp | hxa
  · intro v hv
    apply Finset.mem_union_left
    have hvb : v ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hv
    exact (AT.mem_bags_iff).mpr ⟨x, Finset.mem_inter.mpr ⟨hxp, AT.tree.self_mem_subtree x⟩, hvb⟩
  · intro v hv
    apply Finset.mem_union_right
    have hx_sub : x ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr ⟨hxa, AT.tree.self_mem_subtree x⟩
    obtain ⟨Y_x, _, _, hH⟩ := mem_reps_iff.mp (hlam x hx_sub)
    refine Finset.mem_biUnion.mpr ⟨x, hx_sub, ?_⟩
    rw [hH]; dsimp only [torsoFinGraph, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
    exact Finset.mem_union_right _ hv

/-- Helper: `lambdaSubTD` is a valid `BoundariedTD` of `lambdaSubBG`. -/
theorem lambdaSubTD_isBoundariedTD {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam) :
    (lambdaSubTD AT Tpref hpref x hx lam).IsBoundariedTD
      (lambdaSubBG AT Tpref x lam (adhesion_subset_lambdaSubBG_verts hAT hpref hx hlam)) := by
  set BT := BoundariedTD.ofAnnotatedTD AT
  have hBT := ofAnnotatedTD_isBoundariedTD hAT
  set TD := lambdaSubTD AT Tpref hpref x hx lam
  set BG := lambdaSubBG AT Tpref x lam (adhesion_subset_lambdaSubBG_verts hAT hpref hx hlam)
  -- Helper: canonical info for each `a ∈ appSub x`.
  have hrep : ∀ a ∈ appSub AT.tree Tpref x, ∃ Y_a : Finset ℕ,
      IsCanonicalRep c (BT.inducedBG hBT a) (BT.inducedSubTD a) (BT.inducedSubTD_isBoundariedTD hBT a) Y_a ∧
      (lam a).2 = torsoFinGraph (BT.inducedBG hBT a).G (BT.inducedBG hBT a).verts (Y_a ∪ AT.adhesion a) := by
    intro a ha; obtain ⟨Y_a, hcan, _, hH⟩ := mem_reps_iff.mp (hlam a ha)
    exact ⟨Y_a, hcan, by simpa [BT, BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion] using hH⟩
  have hY_cmp : ∀ a ∈ appSub AT.tree Tpref x, (lam a).2.verts \ AT.adhesion a ⊆ AT.component a := by
    intro a ha; obtain ⟨Y_a, hcan, hH⟩ := hrep a ha
    have h1 : Y_a ⊆ AT.component a := ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
    rw [hH]; dsimp only [torsoFinGraph]
    rw [Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (h1 hz)).2)]; exact h1
  have hbag_sub_verts : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, TD.bag u ⊆ BG.verts := by
    intro u v hv
    dsimp only [TD, lambdaSubTD] at hv
    split_ifs at hv with ha
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_inter.mpr ⟨ha, (Finset.mem_inter.mp u.2).2⟩, hv⟩)
    · have hup : u.1 ∈ prefSub AT.tree Tpref x :=
        Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (Finset.mem_inter.mp u.2).1).resolve_right ha, (Finset.mem_inter.mp u.2).2⟩
      exact Finset.mem_union_left _ ((AT.mem_bags_iff).mpr ⟨u.1, hup, hv⟩)
  -- Helper: `dpSubTree` ancestor lift to `AT.tree` and converse!
  have hanc_to_T : ∀ u w : {z : V // z ∈ dpSubNodes AT.tree Tpref x},
      TD.tree.Ancestor u w → AT.tree.Ancestor u.1 w.1 := by
    intro u w ⟨k, hk⟩
    induction k generalizing w with
    | zero => have := Option.some.inj hk; subst this; exact AT.tree.ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change TD.tree.step^[k] (TD.tree.parent w) = some u at hk
      cases hp : TD.tree.parent w with
      | none => rw [hp, TD.tree.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hp] at hk
        have hpw : AT.tree.parent w.1 = some p.1 := (dpSubTree_parent_eq_some hpref hx hp).2
        exact AT.tree.ancestor_trans (ih p hk) (AT.tree.ancestor_of_parent hpw)
  have hpar_eq : ∀ {u w : {z : V // z ∈ dpSubNodes AT.tree Tpref x}},
      AT.tree.parent w.1 = some u.1 → w.1 ≠ x → TD.tree.parent w = some u := by
    intro u w hpw hne
    have hmap := dpSubTree_parent_map_val hpref hx w
    simp only [hne, ↓reduceIte, hpw] at hmap
    cases hpar : (dpSubTree AT.tree Tpref hpref x hx).parent w with
    | none => rw [hpar] at hmap; cases hmap
    | some q =>
      rw [hpar] at hmap
      dsimp only [TD, lambdaSubTD]
      rw [hpar]
      exact congrArg some (Subtype.ext (Option.some.inj hmap))
  -- Prove `TD.toRootedTD.IsRootedTD BG.G BG.verts`!
  have hTD_rooted : TD.toRootedTD.IsRootedTD BG.G BG.verts := by
    refine ⟨hbag_sub_verts, ?_, ?_, ?_⟩
    · -- Vertex coverage:
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨y, hy, hvy⟩ := (AT.mem_bags_iff).mp hv1
        have hy_dp : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
        have hy_napp : y ∉ AT.tree.appendices Tpref := fun h => ((AT.tree.mem_appendices_iff).mp h).1 (Finset.mem_inter.mp hy).1
        exact ⟨⟨y, hy_dp⟩, by dsimp only [TD, lambdaSubTD]; simp [hy_napp, hvy]⟩
      · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv2
        have ha_dp : a ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
        exact ⟨⟨a, ha_dp⟩, by dsimp only [TD, lambdaSubTD]; simp [(Finset.mem_inter.mp ha).1, hva]⟩
    · -- Edge coverage:
      intro u _ v _ hEdge
      rcases hEdge with ⟨_, _, ⟨y, hy, he⟩ | ⟨a, ha, hadj⟩⟩
      · obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop⟩ := (hAT.2 y s(u, v)).mp he
        have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq; rw [htop] at hsp
        have huv_b : u ∈ AT.bag y ∧ v ∈ AT.bag y := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
        have hy_dp : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
        have hy_napp : y ∉ AT.tree.appendices Tpref := fun h => ((AT.tree.mem_appendices_iff).mp h).1 (Finset.mem_inter.mp hy).1
        exact ⟨⟨y, hy_dp⟩, by dsimp only [TD, lambdaSubTD]; simp [hy_napp, huv_b.1],
          by dsimp only [TD, lambdaSubTD]; simp [hy_napp, huv_b.2]⟩
      · obtain ⟨Y_a, _, hH⟩ := hrep a ha
        rw [hH, torsoFinGraph_toSimpleGraph] at hadj
        have ha_dp : a ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
        refine ⟨⟨a, ha_dp⟩, ?_, ?_⟩
        · dsimp only [TD, lambdaSubTD]; simp only [(Finset.mem_inter.mp ha).1, ↓reduceIte, hH, torsoFinGraph]; exact hadj.2.1
        · dsimp only [TD, lambdaSubTD]; simp only [(Finset.mem_inter.mp ha).1, ↓reduceIte, hH, torsoFinGraph]; exact hadj.2.2.1
    · -- Connectivity of bags containing `v ∈ BG.verts`!
      intro v hv
      -- Case 1: `v ∈ AT.component a` for some `a ∈ appSub x` ⇒ `v` ONLY appears in the single node `a`!
      by_cases hex_cmp : ∃ a ∈ appSub AT.tree Tpref x, v ∈ AT.component a
      · obtain ⟨a, ha, hv_cmp⟩ := hex_cmp
        have ha_dp : a ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
        have honly : ∀ u : {w // w ∈ dpSubNodes AT.tree Tpref x}, v ∈ TD.bag u → u = ⟨a, ha_dp⟩ := by
          intro u hu
          apply Subtype.ext
          dsimp only [TD, lambdaSubTD] at hu
          split_ifs at hu with hua
          · by_contra hne
            by_cases hv_adh : v ∈ AT.adhesion u.1
            · exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1)
                hv_cmp (adhesion_appendix_subset_bags_prefix hpref hua hv_adh)
            · have hu_sub : u.1 ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩
              exact Finset.disjoint_left.mp
                (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref hua (Finset.mem_inter.mp ha).1 hne)
                (hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨hu, hv_adh⟩)) hv_cmp
          · have hup : u.1 ∈ Tpref := (Finset.mem_union.mp (Finset.mem_inter.mp u.2).1).resolve_right hua
            exact absurd ((AT.mem_bags_iff).mpr ⟨u.1, hup, hu⟩)
              (Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1) hv_cmp)
        have hva : v ∈ TD.bag ⟨a, ha_dp⟩ := by
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · obtain ⟨y, hy, hvy⟩ := (AT.mem_bags_iff).mp hv1
            exact absurd ((AT.mem_bags_iff).mpr ⟨y, (Finset.mem_inter.mp hy).1, hvy⟩)
              (Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1) hv_cmp)
          · obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
            have hba : b = a := by
              by_contra hne
              by_cases hv_adh : v ∈ AT.adhesion b
              · exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1)
                  hv_cmp (adhesion_appendix_subset_bags_prefix hpref (Finset.mem_inter.mp hb).1 hv_adh)
              · exact Finset.disjoint_left.mp
                  (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp ha).1 hne)
                  (hY_cmp b hb (Finset.mem_sdiff.mpr ⟨hvb, hv_adh⟩)) hv_cmp
            subst hba
            dsimp only [TD, lambdaSubTD]; simp [(Finset.mem_inter.mp ha).1, hvb]
        exact { preconnected := fun ⟨u₁, h1⟩ ⟨u₂, h2⟩ => by
                  have hEq : (⟨u₁, h1⟩ : {z // v ∈ TD.bag z}) = ⟨u₂, h2⟩ :=
                    Subtype.ext ((honly u₁ h1).trans (honly u₂ h2).symm)
                  rw [hEq]
                nonempty := ⟨⟨⟨a, ha_dp⟩, hva⟩⟩ }
      · -- Case 2: `v` lies in `AT.bags Tpref`! For EVERY `u ∈ dpSubNodes x`, `v ∈ TD.bag u ↔ v ∈ AT.bag u.1` (for `u ∉ A`)
        -- and `v ∈ TD.bag a ↔ v ∈ AT.adhesion a` (for `a ∈ A`, in which case `v ∈ AT.bag (parent a)` too!).
        have hv_VG : v ∈ VG := by
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · obtain ⟨y, _, hvy⟩ := (AT.mem_bags_iff).mp hv1; exact hAT.1.1 y hvy
          · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv2
            by_cases h : v ∈ AT.adhesion a
            · obtain ⟨y, _, hvy⟩ := (AT.mem_bags_iff).mp (adhesion_appendix_subset_bags_prefix hpref (Finset.mem_inter.mp ha).1 h)
              exact hAT.1.1 y hvy
            · exact absurd ⟨a, ha, hY_cmp a ha (Finset.mem_sdiff.mpr ⟨hva, h⟩)⟩ hex_cmp
        have hv_bag_of_TD : ∀ u : {w // w ∈ dpSubNodes AT.tree Tpref x}, v ∈ TD.bag u → v ∈ AT.bag u.1 := by
          intro u hu
          dsimp only [TD, lambdaSubTD] at hu
          split_ifs at hu with hua
          · have hu_sub : u.1 ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩
            have hv_adh : v ∈ AT.adhesion u.1 := by
              by_contra hnot; exact hex_cmp ⟨u.1, hu_sub, hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨hu, hnot⟩)⟩
            exact AT.toRootedTD.adhesion_subset_bag u.1 hv_adh
          · exact hu
        -- Pick ANY witness `u₀` with `v ∈ TD.bag u₀`; then `r₀ := if AT.topNode v ∈ dpSubNodes x then topNode v else x`!
        have hex_u0 : ∃ u₀ : {w // w ∈ dpSubNodes AT.tree Tpref x}, v ∈ TD.bag u₀ := by
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · obtain ⟨y, hy, hvy⟩ := (AT.mem_bags_iff).mp hv1
            have hy_dp : y ∈ dpSubNodes AT.tree Tpref x :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
            have hy_napp : y ∉ AT.tree.appendices Tpref := fun h => ((AT.tree.mem_appendices_iff).mp h).1 (Finset.mem_inter.mp hy).1
            exact ⟨⟨y, hy_dp⟩, by dsimp only [TD, lambdaSubTD]; simp [hy_napp, hvy]⟩
          · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv2
            have ha_dp : a ∈ dpSubNodes AT.tree Tpref x :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
            exact ⟨⟨a, ha_dp⟩, by dsimp only [TD, lambdaSubTD]; simp [(Finset.mem_inter.mp ha).1, hva]⟩
        obtain ⟨u₀, hu₀⟩ := hex_u0
        set tG := AT.toRootedTD.topNode hAT.1 hv_VG
        -- Notice `r₀ := if h : tG ∈ dpSubNodes AT.tree Tpref x then ⟨tG, h⟩ else ⟨x, ...⟩` satisfies `v ∈ TD.bag r₀` and every `u` with `v ∈ TD.bag u` climbs to `r₀` inside `{u | v ∈ TD.bag u}`!
        have hr0_def : ∃ r₀ : {w // w ∈ dpSubNodes AT.tree Tpref x},
            ∃ hr₀ : v ∈ TD.bag r₀,
            ∀ u : {w // w ∈ dpSubNodes AT.tree Tpref x}, ∀ hu : v ∈ TD.bag u,
              (TD.tree.toSimpleGraph.induce {z | v ∈ TD.bag z}).Reachable ⟨r₀, hr₀⟩ ⟨u, hu⟩ := by
          -- First find `r₀`: if `tG ∈ AT.tree.subtree x`, `tG` is an ancestor of `u₀.1 ∈ dpNodes`, so `tG ∈ dpSubNodes x`!
          have htG_mem_if : AT.tree.Ancestor x tG → tG ∈ dpSubNodes AT.tree Tpref x := fun h =>
            Finset.mem_inter.mpr ⟨AT.tree.ancestor_mem_of_isPrefix (dpNodes_isPrefix hpref) (Finset.mem_inter.mp u₀.2).1
              (AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv_VG (hv_bag_of_TD u₀ hu₀)),
              (AT.tree.mem_subtree_iff).mpr h⟩
          let r₀ : {w // w ∈ dpSubNodes AT.tree Tpref x} :=
            if h : AT.tree.Ancestor x tG then ⟨tG, htG_mem_if h⟩
            else ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
          have hr₀_anc : ∀ u : {w // w ∈ dpSubNodes AT.tree Tpref x}, v ∈ TD.bag u → AT.tree.Ancestor r₀.1 u.1 := by
            intro u hu
            dsimp only [r₀]; split_ifs with h
            · exact AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv_VG (hv_bag_of_TD u hu)
            · exact (AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2
          have hr₀_mem : v ∈ TD.bag r₀ := by
            -- Note `r₀.1` is between `tG` and `u₀.1`, so `v ∈ AT.bag r₀.1`; and if `r₀.1 ∈ A`, `r₀ = u₀`!
            by_cases hr_app : r₀.1 ∈ AT.tree.appendices Tpref
            · have hEq : u₀.1 = r₀.1 :=
                appendix_no_strict_desc_in_dpNodes hpref hr_app (Finset.mem_inter.mp u₀.2).1 (hr₀_anc u₀ hu₀)
              exact (Subtype.ext hEq : u₀ = r₀) ▸ hu₀
            · dsimp only [TD, lambdaSubTD]; simp only [hr_app, ↓reduceIte]
              dsimp only [r₀] at hr_app ⊢
              split_ifs with h
              · exact AT.toRootedTD.topNode_mem_bag hAT.1 hv_VG
              · have h1 := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv_VG (hv_bag_of_TD u₀ hu₀)
                have h2 := (AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u₀.2).2
                rcases AT.tree.ancestor_total h1 h2 with htx | hxt
                · exact AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hv_VG htx h2 (hv_bag_of_TD u₀ hu₀)
                · exact absurd hxt h
          refine ⟨r₀, hr₀_mem, fun u hu => ?_⟩
          -- Climb from `u` to `r₀` by induction on `AT.tree.depth u.1 - AT.tree.depth r₀.1`!
          suffices hclimb : ∀ d : ℕ, ∀ w : {z // z ∈ dpSubNodes AT.tree Tpref x},
              (hw : v ∈ TD.bag w) → AT.tree.depth w.1 - AT.tree.depth r₀.1 ≤ d →
              (TD.tree.toSimpleGraph.induce {z | v ∈ TD.bag z}).Reachable ⟨r₀, hr₀_mem⟩ ⟨w, hw⟩ from
            hclimb (AT.tree.depth u.1 - AT.tree.depth r₀.1) u hu le_rfl
          intro d
          induction d with
          | zero =>
            intro w hw hd
            have hanc := hr₀_anc w hw
            have hle := AT.tree.depth_le_of_ancestor hanc
            have hEq : r₀ = w := Subtype.ext (AT.tree.eq_of_ancestor_of_depth_eq hanc (by omega))
            subst hEq; exact SimpleGraph.Reachable.refl _
          | succ d ih =>
            intro w hw hd
            by_cases hwr : w = r₀
            · subst hwr; exact SimpleGraph.Reachable.refl _
            · have hne : w.1 ≠ r₀.1 := fun h => hwr (Subtype.ext h)
              have hne_x : w.1 ≠ x := by
                intro hwx
                have hanc := hr₀_anc w hw
                have hxr : AT.tree.Ancestor w.1 r₀.1 := by
                  rw [hwx]; exact (AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp r₀.2).2
                exact hne (AT.tree.ancestor_antisymm hxr hanc)
              cases hp : AT.tree.parent w.1 with
              | none =>
                have hwr' := AT.tree.parent_eq_none_iff.mp hp
                exact absurd (AT.tree.ancestor_antisymm (hr₀_anc w hw) (hwr' ▸ AT.tree.root_ancestor r₀.1)).symm hne
              | some p =>
                have hp_dp : p ∈ dpSubNodes AT.tree Tpref x := Finset.mem_inter.mpr
                  ⟨dpNodes_isPrefix hpref w.1 (Finset.mem_inter.mp w.2).1 p hp,
                   (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_parent_of_ne
                     ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp w.2).2) (Ne.symm hne_x) hp)⟩
                have hp_napp : p ∉ AT.tree.appendices Tpref := by
                  intro hpa
                  exact hne_x (by
                    have := appendix_no_strict_desc_in_dpNodes hpref hpa (Finset.mem_inter.mp w.2).1 (AT.tree.ancestor_of_parent hp)
                    have hdep := AT.tree.depth_eq_succ_of_parent hp; rw [this] at hdep; omega)
                have hvp : v ∈ TD.bag ⟨p, hp_dp⟩ := by
                  dsimp only [TD, lambdaSubTD]; simp only [hp_napp, ↓reduceIte]
                  have h1 := AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv_VG (hv_bag_of_TD w hw)
                  have hne_top : tG ≠ w.1 := by
                    intro hEq
                    have hanc_x_tG : AT.tree.Ancestor x tG := hEq ▸ (AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp w.2).2
                    have : r₀.1 = tG := by dsimp only [r₀]; simp [hanc_x_tG]
                    exact hne (hEq.symm.trans this.symm)
                  exact AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hv_VG
                    (AT.tree.ancestor_parent_of_ne h1 hne_top hp) (AT.tree.ancestor_of_parent hp) (hv_bag_of_TD w hw)
                have hdep := AT.tree.depth_eq_succ_of_parent hp
                have hle := AT.tree.depth_le_of_ancestor (hr₀_anc ⟨p, hp_dp⟩ hvp)
                have hle_w := AT.tree.depth_le_of_ancestor (hr₀_anc w hw)
                have hreach_p := ih ⟨p, hp_dp⟩ hvp (by dsimp only; omega)
                have hadj : (TD.tree.toSimpleGraph.induce {z | v ∈ TD.bag z}).Adj ⟨⟨p, hp_dp⟩, hvp⟩ ⟨w, hw⟩ :=
                  Or.inr (hpar_eq hp hne_x)
                exact hreach_p.trans hadj.reachable
        obtain ⟨r₀, hr₀, hreach⟩ := hr0_def
        exact { preconnected := fun a b => (hreach a.1 a.2).symm.trans (hreach b.1 b.2),
                nonempty := ⟨⟨r₀, hr₀⟩⟩ }
  -- Now verify the edge-annotation axiom `hTD_edges` (`AT.IsAnnotatedTD` condition 2)!
  have hTD_edges : ∀ u e, e ∈ TD.edges u ↔
      ∃ a ∈ BG.verts, ∃ b ∈ BG.verts,
        ∃ (ha : a ∈ BG.verts) (hb : b ∈ BG.verts),
          BG.G.Adj a b ∧ e = s(a, b) ∧ TD.toRootedTD.topEdgeNode hTD_rooted ha hb = u := by
    -- Helper: `topEdgeNode a b = u` iff `a, b ∈ TD.bag u` and `¬ (a ∈ TD.bAdhesion u ∧ b ∈ TD.bAdhesion u)`!
    have htopEdge_iff : ∀ {a b : ℕ} (ha : a ∈ BG.verts) (hb : b ∈ BG.verts) (hadj : BG.G.Adj a b)
        (u : {w // w ∈ dpSubNodes AT.tree Tpref x}),
        TD.toRootedTD.topEdgeNode hTD_rooted ha hb = u ↔
          a ∈ TD.bag u ∧ b ∈ TD.bag u ∧ ¬ (a ∈ AT.adhesion u.1 ∧ b ∈ AT.adhesion u.1) := by
      intro a b ha hb hadj u
      have hsp := TD.toRootedTD.topEdgeNode_spec hTD_rooted ha hb hadj
      set tE := TD.toRootedTD.topEdgeNode hTD_rooted ha hb
      constructor
      · rintro rfl
        refine ⟨hsp.1.1, hsp.1.2, ?_⟩
        rintro ⟨ha_adh, hb_adh⟩
        by_cases htx : tE.1 = x
        · rw [htx] at ha_adh hb_adh; exact hadj.2.1 ⟨ha_adh, hb_adh⟩
        · cases hp : TD.tree.parent tE with
          | none =>
            have htr : tE = TD.tree.root := TD.tree.parent_eq_none_iff.mp hp
            exact htx (congrArg Subtype.val htr)
          | some p =>
            have hbadh : TD.bAdhesion tE = AT.adhesion tE.1 := lambdaSubTD_bAdhesion hAT hpref x hx hlam tE
            rw [← hbadh] at ha_adh hb_adh
            unfold BoundariedTD.bAdhesion at ha_adh hb_adh; rw [hp] at ha_adh hb_adh
            have hanc := hsp.2 p (Finset.mem_inter.mp ha_adh).2 (Finset.mem_inter.mp hb_adh).2
            have hdep1 := TD.tree.depth_le_of_ancestor hanc
            have hdep2 := TD.tree.depth_eq_succ_of_parent hp
            omega
      · rintro ⟨hau, hbu, hnot_adh⟩
        have hanc := hsp.2 u hau hbu
        by_contra hne
        have hne_val : u.1 ≠ x := by
          intro hux
          have hxr : u = TD.tree.root := Subtype.ext hux
          exact hne (TD.tree.ancestor_antisymm hanc (hxr ▸ TD.tree.root_ancestor tE))
        cases hp : TD.tree.parent u with
        | none => exact hne_val (congrArg Subtype.val (TD.tree.parent_eq_none_iff.mp hp))
        | some p =>
          have hanc_p : TD.tree.Ancestor tE p := TD.tree.ancestor_parent_of_ne hanc hne hp
          have hap : a ∈ TD.bag p := TD.toRootedTD.mem_bag_of_ancestor_of_mem_bag hTD_rooted ha
            (TD.tree.ancestor_trans (TD.toRootedTD.topNode_ancestor_of_mem_bag hTD_rooted ha hsp.1.1) hanc_p)
            (TD.tree.ancestor_of_parent hp) hau
          have hbp : b ∈ TD.bag p := TD.toRootedTD.mem_bag_of_ancestor_of_mem_bag hTD_rooted hb
            (TD.tree.ancestor_trans (TD.toRootedTD.topNode_ancestor_of_mem_bag hTD_rooted hb hsp.1.2) hanc_p)
            (TD.tree.ancestor_of_parent hp) hbu
          have hbadh : TD.bAdhesion u = AT.adhesion u.1 := lambdaSubTD_bAdhesion hAT hpref x hx hlam u
          apply hnot_adh; rw [← hbadh]
          unfold BoundariedTD.bAdhesion; rw [hp]
          exact ⟨Finset.mem_inter.mpr ⟨hau, hap⟩, Finset.mem_inter.mpr ⟨hbu, hbp⟩⟩
    intro u e
    constructor
    · intro he
      dsimp only [TD, lambdaSubTD] at he
      split_ifs at he with hua
      · -- `u.1 ∈ App(Tpref)`: `e ∈ (lam u.1).2.edges \ pairFinset (AT.adhesion u.1)`.
        obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
        have hu_sub : u.1 ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩
        obtain ⟨Y_u, _, hH⟩ := hrep u.1 hu_sub
        induction e using Sym2.ind with
        | _ a b =>
          rw [hH, mem_edges_torsoFinGraph_iff] at he1
          have hnot_adh_u : ¬ (a ∈ AT.adhesion u.1 ∧ b ∈ AT.adhesion u.1) := fun h =>
            he2 (mem_pairFinset_iff.mpr ⟨he1.1, h.1, h.2⟩)
          have ha_u : a ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp only [hua, ↓reduceIte, hH, torsoFinGraph]; exact he1.2.1
          have hb_u : b ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp only [hua, ↓reduceIte, hH, torsoFinGraph]; exact he1.2.2.1
          have ha_V := hbag_sub_verts u ha_u
          have hb_V := hbag_sub_verts u hb_u
          have hnot_adh_x : ¬ (a ∈ AT.adhesion x ∧ b ∈ AT.adhesion x) := by
            rintro ⟨hax, hbx⟩
            by_cases hux : u.1 = x
            · rw [← hux] at hax hbx; exact hnot_adh_u ⟨hax, hbx⟩
            · have ha_adh : a ∈ AT.adhesion u.1 := by
                by_contra hnot
                have ha_cmp : a ∈ AT.component u.1 :=
                  hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨by simpa [TD, lambdaSubTD, hua] using ha_u, hnot⟩)
                have hax_bag : a ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hax
                have hx_pref : x ∈ Tpref := by
                  rcases Finset.mem_union.mp hx with h | h
                  · exact h
                  · exact absurd (appendix_no_strict_desc_in_dpNodes hpref h (Finset.mem_inter.mp u.2).1 ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2)) hux
                exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua) ha_cmp ((AT.mem_bags_iff).mpr ⟨x, hx_pref, hax_bag⟩)
              have hb_adh : b ∈ AT.adhesion u.1 := by
                by_contra hnot
                have hb_cmp : b ∈ AT.component u.1 :=
                  hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨by simpa [TD, lambdaSubTD, hua] using hb_u, hnot⟩)
                have hbx_bag : b ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hbx
                have hx_pref : x ∈ Tpref := by
                  rcases Finset.mem_union.mp hx with h | h
                  · exact h
                  · exact absurd (appendix_no_strict_desc_in_dpNodes hpref h (Finset.mem_inter.mp u.2).1 ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2)) hux
                exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua) hb_cmp ((AT.mem_bags_iff).mpr ⟨x, hx_pref, hbx_bag⟩)
              exact hnot_adh_u ⟨ha_adh, hb_adh⟩
          have hadj_BG : BG.G.Adj a b := ⟨he1.1, hnot_adh_x, Or.inr ⟨u.1, hu_sub, by rw [hH, torsoFinGraph_toSimpleGraph]; exact he1⟩⟩
          exact ⟨a, ha_V, b, hb_V, ha_V, hb_V, hadj_BG, rfl, (htopEdge_iff ha_V hb_V hadj_BG u).mpr ⟨ha_u, hb_u, hnot_adh_u⟩⟩
      · -- `u.1 ∈ prefSub x`: either `e ∈ AT.edges u.1`, or `e ∈ E(H^λ(a)) ∩ (pairs(bag u.1) \ pairs(adh u.1))`.
        have hup : u.1 ∈ prefSub AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (Finset.mem_inter.mp u.2).1).resolve_right hua, (Finset.mem_inter.mp u.2).2⟩
        rcases Finset.mem_union.mp he with he1 | he2
        · obtain ⟨a, _, b, _, ha_VG, hb_VG, hGab, hsym, htop⟩ := (hAT.2 u.1 e).mp he1
          have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 ha_VG hb_VG hGab; rw [htop] at hsp
          have ha_u : a ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp [hua, hsp.1.1]
          have hb_u : b ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp [hua, hsp.1.2]
          have ha_V := hbag_sub_verts u ha_u; have hb_V := hbag_sub_verts u hb_u
          have hnot_adh_u : ¬ (a ∈ AT.adhesion u.1 ∧ b ∈ AT.adhesion u.1) := by
            rintro ⟨hau, hbu⟩
            cases hp : AT.tree.parent u.1 with
            | none => unfold RootedTD.adhesion at hau; rw [hp] at hau; exact Finset.notMem_empty _ hau
            | some p =>
              unfold RootedTD.adhesion at hau hbu; rw [hp] at hau hbu
              have hanc := hsp.2 p (Finset.mem_inter.mp hau).2 (Finset.mem_inter.mp hbu).2
              have := AT.tree.depth_le_of_ancestor hanc; have := AT.tree.depth_eq_succ_of_parent hp; omega
          have hnot_adh_x : ¬ (a ∈ AT.adhesion x ∧ b ∈ AT.adhesion x) := by
            rintro ⟨hax, hbx⟩
            by_cases hux : u.1 = x
            · rw [← hux] at hax hbx; exact hnot_adh_u ⟨hax, hbx⟩
            · have hax_b : a ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hax
              have hbx_b : b ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hbx
              have hanc := hsp.2 x hax_b hbx_b
              exact hux (AT.tree.ancestor_antisymm hanc ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2))
          have hadj_BG : BG.G.Adj a b := ⟨G.ne_of_adj hGab, hnot_adh_x, Or.inl ⟨u.1, hup, hsym ▸ he1⟩⟩
          exact ⟨a, ha_V, b, hb_V, ha_V, hb_V, hadj_BG, hsym, (htopEdge_iff ha_V hb_V hadj_BG u).mpr ⟨ha_u, hb_u, hnot_adh_u⟩⟩
        · obtain ⟨he_lam, he_pr⟩ := Finset.mem_inter.mp he2
          obtain ⟨a_app, ha_u, hea⟩ := Finset.mem_biUnion.mp he_lam
          obtain ⟨he_bag, he_nadh⟩ := Finset.mem_sdiff.mp he_pr
          induction e using Sym2.ind with
          | _ a b =>
            obtain ⟨hne, ha_bu, hb_bu⟩ := mem_pairFinset_iff.mp he_bag
            have hnot_adh_u : ¬ (a ∈ AT.adhesion u.1 ∧ b ∈ AT.adhesion u.1) := fun h =>
              he_nadh (mem_pairFinset_iff.mpr ⟨hne, h.1, h.2⟩)
            have ha_x : a_app ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp ha_u).1, (AT.tree.mem_subtree_iff).mpr
                (AT.tree.ancestor_trans ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2)
                  ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp ha_u).2))⟩
            obtain ⟨Y_a, _, hH⟩ := hrep a_app ha_x
            have hadj_lam : (lam a_app).2.toSimpleGraph.Adj a b := by
              rw [hH, torsoFinGraph_toSimpleGraph]; exact (mem_edges_torsoFinGraph_iff.mp (hH ▸ hea))
            have ha_u' : a ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp [hua, ha_bu]
            have hb_u' : b ∈ TD.bag u := by dsimp only [TD, lambdaSubTD]; simp [hua, hb_bu]
            have ha_V := hbag_sub_verts u ha_u'; have hb_V := hbag_sub_verts u hb_u'
            have hnot_adh_x : ¬ (a ∈ AT.adhesion x ∧ b ∈ AT.adhesion x) := by
              rintro ⟨hax, hbx⟩
              by_cases hux : u.1 = x
              · rw [← hux] at hax hbx; exact hnot_adh_u ⟨hax, hbx⟩
              · cases hp : AT.tree.parent u.1 with
                | none => exact hux (AT.tree.ancestor_antisymm ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) (AT.tree.parent_eq_none_iff.mp hp ▸ AT.tree.root_ancestor x)).symm
                | some p =>
                  have hax_b : a ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hax
                  have hbx_b : b ∈ AT.bag x := AT.toRootedTD.adhesion_subset_bag x hbx
                  have hxp : AT.tree.Ancestor x p := AT.tree.ancestor_parent_of_ne ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) (Ne.symm hux) hp
                  have hap : a ∈ AT.bag p := mem_bag_of_anc_between hAT.1 hxp (AT.tree.ancestor_of_parent hp) hax_b ha_bu
                  have hbp : b ∈ AT.bag p := mem_bag_of_anc_between hAT.1 hxp (AT.tree.ancestor_of_parent hp) hbx_b hb_bu
                  apply hnot_adh_u; unfold RootedTD.adhesion; rw [hp]
                  exact ⟨Finset.mem_inter.mpr ⟨ha_bu, hap⟩, Finset.mem_inter.mpr ⟨hb_bu, hbp⟩⟩
            have hadj_BG : BG.G.Adj a b := ⟨hne, hnot_adh_x, Or.inr ⟨a_app, ha_x, hadj_lam⟩⟩
            exact ⟨a, ha_V, b, hb_V, ha_V, hb_V, hadj_BG, rfl, (htopEdge_iff ha_V hb_V hadj_BG u).mpr ⟨ha_u', hb_u', hnot_adh_u⟩⟩
    · rintro ⟨a, _, b, _, ha_V, hb_V, hadj_BG, rfl, htop_u⟩
      obtain ⟨ha_u, hb_u, hnot_adh_u⟩ := (htopEdge_iff ha_V hb_V hadj_BG u).mp htop_u
      dsimp only [TD, lambdaSubTD]
      split_ifs with hua
      · -- `u.1 ∈ App(Tpref)`: `s(a, b) ∈ (lam u.1).2.edges \ pairFinset (AT.adhesion u.1)`.
        have hu_sub : u.1 ∈ appSub AT.tree Tpref x := Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩
        obtain ⟨Y_u, _, hH⟩ := hrep u.1 hu_sub
        refine Finset.mem_sdiff.mpr ⟨?_, fun h => hnot_adh_u (mem_pairFinset_iff.mp h).2⟩
        rcases hadj_BG.2.2 with ⟨y, hy, hey⟩ | ⟨a_app, ha_x, hadj_a⟩
        · -- Cannot have `y ∈ prefSub x` since `u.1 ∈ A` and `a, b ∈ TD.bag u` with not both in `adhesion u.1`!
          exfalso
          obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop_y⟩ := (hAT.2 y s(a, b)).mp hey
          have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq; rw [htop_y] at hsp
          have hab_y : a ∈ AT.bag y ∧ b ∈ AT.bag y := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
          have hya : y ∈ Tpref := (Finset.mem_inter.mp hy).1
          have ha_pref : a ∈ AT.bags Tpref := (AT.mem_bags_iff).mpr ⟨y, hya, hab_y.1⟩
          have hb_pref : b ∈ AT.bags Tpref := (AT.mem_bags_iff).mpr ⟨y, hya, hab_y.2⟩
          have ha_adh : a ∈ AT.adhesion u.1 := by
            by_contra hnot
            exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua)
              (hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨by simpa [TD, lambdaSubTD, hua] using ha_u, hnot⟩)) ha_pref
          have hb_adh : b ∈ AT.adhesion u.1 := by
            by_contra hnot
            exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua)
              (hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨by simpa [TD, lambdaSubTD, hua] using hb_u, hnot⟩)) hb_pref
          exact hnot_adh_u ⟨ha_adh, hb_adh⟩
        · have ha_eq : a_app = u.1 := by
            by_contra hne
            have hnot_u : a ∈ AT.adhesion u.1 ∧ b ∈ AT.adhesion u.1 := by
              obtain ⟨Y_a, hcan_a, hHa⟩ := hrep a_app ha_x
              have hY_sub : Y_a ⊆ AT.component a_app := ofAnnotatedTD_inducedBG_sdiff_bnd hAT a_app ▸ hcan_a.1
              rw [hHa, torsoFinGraph_toSimpleGraph] at hadj_a
              have hab_in : ∀ z, z ∈ (lam u.1).2.verts → z ∈ Y_a ∪ AT.adhesion a_app → z ∈ AT.adhesion u.1 := by
                intro z hzu hza
                by_contra hnot
                have hz_cmp_u : z ∈ AT.component u.1 := hY_cmp u.1 hu_sub (Finset.mem_sdiff.mpr ⟨hzu, hnot⟩)
                rcases Finset.mem_union.mp hza with h1 | h2
                · exact Finset.disjoint_left.mp
                    (AT.toRootedTD.disjoint_component_appendices hAT.1 hpref (Finset.mem_inter.mp ha_x).1 hua hne)
                    (hY_sub h1) hz_cmp_u
                · exact Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref hua) hz_cmp_u
                    (adhesion_appendix_subset_bags_prefix hpref (Finset.mem_inter.mp ha_x).1 h2)
              exact ⟨hab_in a (by simpa [TD, lambdaSubTD, hua] using ha_u) hadj_a.2.1,
                hab_in b (by simpa [TD, lambdaSubTD, hua] using hb_u) hadj_a.2.2.1⟩
            exact hnot_adh_u hnot_u
          subst ha_eq
          rw [hH, mem_edges_torsoFinGraph_iff]
          rwa [hH, torsoFinGraph_toSimpleGraph] at hadj_a
      · -- `u.1 ∈ prefSub x`:
        have ha_bu : a ∈ AT.bag u.1 := by simpa [TD, lambdaSubTD, hua] using ha_u
        have hb_bu : b ∈ AT.bag u.1 := by simpa [TD, lambdaSubTD, hua] using hb_u
        rcases hadj_BG.2.2 with ⟨y, hy, hey⟩ | ⟨a_app, ha_x, hadj_a⟩
        · apply Finset.mem_union_left
          obtain ⟨p, _, q, _, hp, hq, hGpq, hsym, htop_y⟩ := (hAT.2 y s(a, b)).mp hey
          have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 hp hq hGpq; rw [htop_y] at hsp
          have hanc_yu : AT.tree.Ancestor y u.1 :=
            hsp.2 u.1 (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          have hyu : y = u.1 := by
            by_contra hne
            cases hpu : AT.tree.parent u.1 with
            | none => exact hne (AT.tree.ancestor_antisymm hanc_yu (AT.tree.parent_eq_none_iff.mp hpu ▸ AT.tree.root_ancestor y))
            | some pu =>
              have hanc_yp := AT.tree.ancestor_parent_of_ne hanc_yu hne hpu
              have hpy : a ∈ AT.bag y ∧ b ∈ AT.bag y := by
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
              have hap := mem_bag_of_anc_between hAT.1 hanc_yp (AT.tree.ancestor_of_parent hpu) hpy.1 ha_bu
              have hbp := mem_bag_of_anc_between hAT.1 hanc_yp (AT.tree.ancestor_of_parent hpu) hpy.2 hb_bu
              apply hnot_adh_u; unfold RootedTD.adhesion; rw [hpu]
              exact ⟨Finset.mem_inter.mpr ⟨ha_bu, hap⟩, Finset.mem_inter.mpr ⟨hb_bu, hbp⟩⟩
          rwa [← hyu]
        · apply Finset.mem_union_right
          refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a_app, ?_, ?_⟩,
            Finset.mem_sdiff.mpr ⟨mem_pairFinset_iff.mpr ⟨hadj_BG.1, ha_bu, hb_bu⟩,
              fun h => hnot_adh_u (mem_pairFinset_iff.mp h).2⟩⟩
          · -- Show `a_app ∈ appSub AT.tree Tpref u.1` (because `u.1 = topEdgeNode a b` must be an ancestor of `a_app`!).
            have ha_dp : a_app ∈ dpSubNodes AT.tree Tpref x :=
              Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha_x).1, (Finset.mem_inter.mp ha_x).2⟩
            obtain ⟨Y_a, _, hHa⟩ := hrep a_app ha_x
            rw [hHa, torsoFinGraph_toSimpleGraph] at hadj_a
            have ha_in : a ∈ TD.bag ⟨a_app, ha_dp⟩ := by dsimp only [TD, lambdaSubTD]; simp only [(Finset.mem_inter.mp ha_x).1, ↓reduceIte, hHa, torsoFinGraph]; exact hadj_a.2.1
            have hb_in : b ∈ TD.bag ⟨a_app, ha_dp⟩ := by dsimp only [TD, lambdaSubTD]; simp only [(Finset.mem_inter.mp ha_x).1, ↓reduceIte, hHa, torsoFinGraph]; exact hadj_a.2.2.1
            have hanc_TD : TD.tree.Ancestor u ⟨a_app, ha_dp⟩ := by
              have h := (TD.toRootedTD.topEdgeNode_spec hTD_rooted ha_V hb_V hadj_BG).2 ⟨a_app, ha_dp⟩ ha_in hb_in
              rwa [htop_u] at h
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha_x).1, (AT.tree.mem_subtree_iff).mpr (hanc_to_T _ _ hanc_TD)⟩
          · obtain ⟨Y_a, _, hHa⟩ := hrep a_app ha_x
            rw [hHa, mem_edges_torsoFinGraph_iff]
            rwa [hHa, torsoFinGraph_toSimpleGraph] at hadj_a
  have hbnd_root : BG.bnd ⊆ TD.bag TD.tree.root := by
    dsimp only [BG, TD, lambdaSubBG, lambdaSubTD, dpSubTree]
    split_ifs with hxa
    · obtain ⟨Y_x, _, hH⟩ := hrep x (Finset.mem_inter.mpr ⟨hxa, AT.tree.self_mem_subtree x⟩)
      rw [hH]; dsimp only [torsoFinGraph]; exact Finset.subset_union_right
    · exact AT.toRootedTD.adhesion_subset_bag x
  exact ⟨⟨hTD_rooted, hTD_edges⟩, hbnd_root, rfl⟩

end AppendixHelpers

/-! ## Section 4: Bottom-Up Dynamic Program `ζ_x` (`[Dyn2023, App. A.3]`) -/

section ZetaDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Values in the bottom-up closure DP: `WithTop (ℕ ×ₗ ℕ)` ordered lexicographically with `⊤`
for infeasible states. -/
abbrev DPVal := WithTop (ℕ ×ₗ ℕ)

/-- Finite DP value representing `(size, depth)`. -/
def dpVal (s d : ℕ) : DPVal := some (toLex (s, d))

/-- Componentwise addition of DP values, absorbing `⊤`. -/
def dpAdd (a b : DPVal) : DPVal :=
  match a, b with
  | some p, some q => some (toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2))
  | _, _ => ⊤

lemma dpVal_le_dpVal_iff {s₁ d₁ s₂ d₂ : ℕ} :
    dpVal s₁ d₁ ≤ dpVal s₂ d₂ ↔ s₁ < s₂ ∨ (s₁ = s₂ ∧ d₁ ≤ d₂) := by
  change ((toLex (s₁, d₁) : ℕ ×ₗ ℕ) : WithTop (ℕ ×ₗ ℕ)) ≤
    ((toLex (s₂, d₂) : ℕ ×ₗ ℕ) : WithTop (ℕ ×ₗ ℕ)) ↔ _
  rw [WithTop.coe_le_coe, Prod.Lex.le_iff]; rfl

lemma dpVal_inj {s₁ d₁ s₂ d₂ : ℕ} (h : dpVal s₁ d₁ = dpVal s₂ d₂) : s₁ = s₂ ∧ d₁ = d₂ := by
  have h1 : toLex (s₁, d₁) = toLex (s₂, d₂) := Option.some.inj h
  exact Prod.ext_iff.mp (congrArg ofLex h1)

lemma dpAdd_dpVal (s₁ d₁ s₂ d₂ : ℕ) :
    dpAdd (dpVal s₁ d₁) (dpVal s₂ d₂) = dpVal (s₁ + s₂) (d₁ + d₂) := rfl

lemma dpAdd_top_left (b : DPVal) : dpAdd ⊤ b = ⊤ := rfl

lemma dpAdd_top_right (a : DPVal) : dpAdd a ⊤ = ⊤ := by cases a <;> rfl

lemma dpAdd_comm (a b : DPVal) : dpAdd a b = dpAdd b a := by
  cases a with
  | none => cases b <;> rfl
  | some p =>
    cases b with
    | none => rfl
    | some q =>
      change some (toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2)) =
        some (toLex ((ofLex q).1 + (ofLex p).1, (ofLex q).2 + (ofLex p).2))
      rw [Nat.add_comm (ofLex p).1, Nat.add_comm (ofLex p).2]

lemma dpAdd_mono {a₁ a₂ b₁ b₂ : DPVal} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    dpAdd a₁ b₁ ≤ dpAdd a₂ b₂ := by
  cases a₂ with
  | none => change dpAdd a₁ b₁ ≤ ⊤; exact le_top
  | some p₂ =>
    cases b₂ with
    | none => change dpAdd a₁ b₁ ≤ ⊤; exact le_top
    | some q₂ =>
      cases a₁ with
      | none => exact absurd ha (by change ¬ (⊤ : DPVal) ≤ (p₂ : DPVal); simp)
      | some p₁ =>
        cases b₁ with
        | none => exact absurd hb (by change ¬ (⊤ : DPVal) ≤ (q₂ : DPVal); simp)
        | some q₁ =>
          change dpVal (ofLex p₁).1 (ofLex p₁).2 ≤ dpVal (ofLex p₂).1 (ofLex p₂).2 at ha
          change dpVal (ofLex q₁).1 (ofLex q₁).2 ≤ dpVal (ofLex q₂).1 (ofLex q₂).2 at hb
          change dpVal ((ofLex p₁).1 + (ofLex q₁).1) ((ofLex p₁).2 + (ofLex q₁).2) ≤
            dpVal ((ofLex p₂).1 + (ofLex q₂).1) ((ofLex p₂).2 + (ofLex q₂).2)
          rw [dpVal_le_dpVal_iff] at ha hb ⊢
          omega

lemma exists_mem_eq_inf_of_ne_top {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → DPVal) (h : s.inf f ≠ ⊤) :
    ∃ a ∈ s, f a = s.inf f := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert x s hx ih =>
    rw [Finset.inf_insert] at h ⊢
    rcases le_total (f x) (s.inf f) with hle | hle
    · rw [inf_eq_left.mpr hle]; exact ⟨x, Finset.mem_insert_self _ _, rfl⟩
    · rw [inf_eq_right.mpr hle] at h ⊢
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, Finset.mem_insert_of_mem ha, hfa⟩

/-- Leaf boundaried graph for an appendix `x ∈ App(Tpref)` assigned representative graph `H`. -/
def appendixLeafBG (AT : AnnotatedTD V) (x : V) (H : FinGraph)
    (hsub : AT.adhesion x ⊆ H.verts) : BoundariedGraph where
  G :=
    { Adj := fun u v => H.toSimpleGraph.Adj u v ∧ ¬ (u ∈ AT.adhesion x ∧ v ∈ AT.adhesion x)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩ }
  verts := H.verts
  bnd := AT.adhesion x
  bnd_sub := hsub
  no_bnd_edges := fun _ hu _ hv ⟨_, h⟩ => h ⟨hu, hv⟩

/-- Leaf boundaried graph for a leaf `x ∈ Tpref` of `AT.tree`. -/
def prefixLeafBG (AT : AnnotatedTD V) (x : V) : BoundariedGraph where
  G :=
    { Adj := fun u v =>
        u ≠ v ∧ ¬ (u ∈ AT.adhesion x ∧ v ∈ AT.adhesion x) ∧ s(u, v) ∈ AT.edges x
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩ }
  verts := AT.bag x
  bnd := AT.adhesion x
  bnd_sub := by unfold RootedTD.adhesion; cases AT.tree.parent x <;> simp [Finset.inter_subset_left]
  no_bnd_edges := fun _ hu _ hv ⟨_, h, _⟩ => h ⟨hu, hv⟩

/-- Helper: `bkAutomaton.init` depends only on `verts`, `bnd`, and `G.Adj` on `verts`. -/
lemma bkAutomaton_init_congr {w W : ℕ} {BG₁ BG₂ : BoundariedGraph}
    (hv : BG₁.verts = BG₂.verts) (hb : BG₁.bnd = BG₂.bnd)
    (hadj : ∀ u ∈ BG₁.verts, ∀ v ∈ BG₁.verts, BG₁.G.Adj u v ↔ BG₂.G.Adj u v)
    (q : BKState w W) :
    (bkAutomaton w W).init BG₁ q ↔ (bkAutomaton w W).init BG₂ q := by
  simp only [bkAutomaton]
  constructor
  · rintro ⟨hX, qB, hqB, hcov, rfl⟩
    refine ⟨by rwa [← hb, ← hv], qB, by rwa [← hv], fun u hu v hv' h2 => ?_, ?_⟩
    · rw [← hv]; exact hcov u (hv ▸ hu) v (hv ▸ hv') ((hadj u (hv ▸ hu) v (hv ▸ hv')).mpr h2)
    · generalize_proofs _ _; revert hv hb; cases BG₁; cases BG₂; dsimp only; rintro rfl rfl; rfl
  · rintro ⟨hX, qB, hqB, hcov, rfl⟩
    refine ⟨by rwa [hb, hv], qB, by rwa [hv], fun u hu v hv' h1 => ?_, ?_⟩
    · rw [hv]; exact hcov u (hv ▸ hu) v (hv ▸ hv') ((hadj u hu v hv').mp h1)
    · generalize_proofs _ _; revert hv hb; cases BG₁; cases BG₂; dsimp only; rintro rfl rfl; rfl

/-- Total depth contribution of appendices inside `appSub AT.tree Tpref x`. -/
noncomputable def lambdaDepthSub (AT : AnnotatedTD V) (Tpref : Finset V) (x : V)
    (lam : V → ℕ × FinGraph) : ℕ :=
  ∑ a ∈ appSub AT.tree Tpref x, ((lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a)

lemma lambdaDepthSub_root (AT : AnnotatedTD V) (Tpref : Finset V) (lam : V → ℕ × FinGraph) :
    lambdaDepthSub AT Tpref AT.tree.root lam = lambdaDepth AT Tpref lam := by
  unfold lambdaDepthSub lambdaDepth appSub
  have hsub : AT.tree.subtree AT.tree.root = Finset.univ := by
    ext u; simp [RootedTree.mem_subtree_iff, AT.tree.root_ancestor]
  rw [hsub, Finset.inter_univ]

lemma appSub_root (AT : AnnotatedTD V) (Tpref : Finset V) :
    appSub AT.tree Tpref AT.tree.root = AT.tree.appendices Tpref := by
  unfold appSub
  have hsub : AT.tree.subtree AT.tree.root = Finset.univ := by
    ext u; simp [RootedTree.mem_subtree_iff, AT.tree.root_ancestor]
  rw [hsub, Finset.inter_univ]

lemma prefSub_root (AT : AnnotatedTD V) (Tpref : Finset V) :
    prefSub AT.tree Tpref AT.tree.root = Tpref := by
  unfold prefSub
  have hsub : AT.tree.subtree AT.tree.root = Finset.univ := by
    ext u; simp [RootedTree.mem_subtree_iff, AT.tree.root_ancestor]
  rw [hsub, Finset.inter_univ]

/-- For a child `y ∈ AT.tree.children x`, `AT.tree.height y < AT.tree.height x`. -/
lemma height_lt_of_mem_children {T : RootedTree V} {x y : V} (hy : y ∈ T.children x) :
    T.height y < T.height x := by
  have hle : T.height y ≤ (T.children x).sup T.height := Finset.le_sup (f := T.height) hy
  rw [T.height_eq_succ_sup_children ⟨y, hy⟩]; omega

/-- **Bottom-up DP `ζ_x(q, W)` (`[Dyn2023, App. A.3]`):**
Computes the lexicographically minimum `(size, depth)` achievable at node `x` for BK-state
`q : BKState (2k+1) (c+ℓ)` and boundary edge set `W ⊆ pairFinset (AT.adhesion x)`, given the
closure-automaton states `repMap : V → ClosureState` at appendices. -/
noncomputable def zetaDP (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) :
    V → BKState (2 * k + 1) (c + ℓ) → Finset (Sym2 ℕ) → DPVal :=
  fun x =>
    let BKA := bkAutomaton (2 * k + 1) (c + ℓ)
    if x ∈ AT.tree.appendices Tpref then
      fun q W =>
        ((repMap x).filter fun p =>
          ∃ hsub : AT.adhesion x ⊆ p.2.verts,
            p.2.edges ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.init (appendixLeafBG AT x p.2 hsub) q).inf fun p =>
          let s := (p.2.verts \ AT.adhesion x).card
          dpVal s (p.1 + AT.tree.depth x * s)
    else
      if h0 : AT.tree.children x = ∅ then
        fun q W =>
          if W = ∅ ∧ BKA.init (prefixLeafBG AT x) q then dpVal 0 0 else ⊤
      else if h1 : ∃ y, AT.tree.children x = {y} then
        let y := h1.choose
        have hy_lt : AT.tree.height y < AT.tree.height x :=
          height_lt_of_mem_children (by rw [h1.choose_spec]; exact Finset.mem_singleton_self _)
        let zy := zetaDP c k ℓ AT hbin Tpref repMap y
        fun q W =>
          (Finset.univ.product (pairFinset (AT.adhesion y)).powerset |>.filter fun p =>
            p.2 ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
              (AT.edges x ∪ (p.2 \ pairFinset (AT.adhesion x))) p.1 none q).inf fun p =>
            zy p.1 p.2
      else
        have h2 : ∃ y z, y ≠ z ∧ AT.tree.children x = {y, z} := by
          rcases AT.tree.binary_children_cases hbin x with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        let y := h2.choose
        let z := h2.choose_spec.choose
        have h2eq : AT.tree.children x = {y, z} := h2.choose_spec.choose_spec.2
        have hy_lt : AT.tree.height y < AT.tree.height x :=
          height_lt_of_mem_children (by rw [h2eq]; simp)
        have hz_lt : AT.tree.height z < AT.tree.height x :=
          height_lt_of_mem_children (by rw [h2eq]; simp)
        let zy := zetaDP c k ℓ AT hbin Tpref repMap y
        let zz := zetaDP c k ℓ AT hbin Tpref repMap z
        fun q W =>
          (((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
            (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p =>
            (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) (AT.adhesion z)
              (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
              p.1.1 (some p.2.1) q).inf fun p =>
            dpAdd (zy p.1.1 p.1.2) (zz p.2.1 p.2.2)
termination_by x => AT.tree.height x

/-- Unfolding lemma for `zetaDP` at an appendix `x ∈ App(Tpref)`. -/
lemma zetaDP_appendix (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x : V} (hx : x ∈ AT.tree.appendices Tpref)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDP c k ℓ AT hbin Tpref repMap x q W =
      ((repMap x).filter fun p =>
        ∃ hsub : AT.adhesion x ⊆ p.2.verts,
          p.2.edges ∩ pairFinset (AT.adhesion x) = W ∧
          (bkAutomaton (2 * k + 1) (c + ℓ)).init (appendixLeafBG AT x p.2 hsub) q).inf fun p =>
        let s := (p.2.verts \ AT.adhesion x).card
        dpVal s (p.1 + AT.tree.depth x * s) := by
  rw [zetaDP]; simp [hx]

/-- Unfolding lemma for `zetaDP` at a prefix leaf `x ∉ App(Tpref)` with `children x = ∅`. -/
lemma zetaDP_leaf (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x : V}
    (hx : x ∉ AT.tree.appendices Tpref) (h0 : AT.tree.children x = ∅)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDP c k ℓ AT hbin Tpref repMap x q W =
      if W = ∅ ∧ (bkAutomaton (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x) q then dpVal 0 0 else ⊤ := by
  rw [zetaDP]; simp [hx, h0]

/-- Unfolding lemma for `zetaDP` at a 1-child prefix node `x ∉ App(Tpref)` with `children x = {y}`. -/
lemma zetaDP_one_child (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x y : V}
    (hx : x ∉ AT.tree.appendices Tpref) (h1 : AT.tree.children x = {y})
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDP c k ℓ AT hbin Tpref repMap x q W =
      ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p =>
        p.2 ∩ pairFinset (AT.adhesion x) = W ∧
        (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
          (AT.edges x ∪ (p.2 \ pairFinset (AT.adhesion x))) p.1 none q).inf fun p =>
        zetaDP c k ℓ AT hbin Tpref repMap y p.1 p.2 := by
  rw [zetaDP]
  have h0 : AT.tree.children x ≠ ∅ := by rw [h1]; exact Finset.singleton_ne_empty y
  have hex : ∃ y', AT.tree.children x = {y'} := ⟨y, h1⟩
  have hy_eq : hex.choose = y := Finset.singleton_injective (hex.choose_spec.symm.trans h1)
  simp only [hx, ↓reduceIte, h0, ↓reduceDIte, hex]
  congr 1
  · ext p; simp [hy_eq]
  · ext p; simp [hy_eq]

/-- Unfolding lemma for `zetaDP` at a 2-child prefix node `x ∉ App(Tpref)` with `children x = {y, z}` (`y ≠ z`). -/
lemma zetaDP_two_children (c k ℓ : ℕ) (AT : AnnotatedTD V) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (repMap : V → ClosureState) {x y z : V}
    (hx : x ∉ AT.tree.appendices Tpref) (hne : y ≠ z) (h2 : AT.tree.children x = {y, z})
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) :
    zetaDP c k ℓ AT hbin Tpref repMap x q W =
      (((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
        (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p =>
        (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
        (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) (AT.adhesion z)
          (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
          p.1.1 (some p.2.1) q).inf fun p =>
        dpAdd (zetaDP c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2)
          (zetaDP c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2) := by
  rw [zetaDP]
  have h0 : AT.tree.children x ≠ ∅ := by rw [h2]; simp
  have h1 : ¬ ∃ u, AT.tree.children x = {u} := by
    rintro ⟨u, hu⟩; rw [h2] at hu
    have hcard : ({y, z} : Finset V).card = ({u} : Finset V).card := congrArg Finset.card hu
    rw [Finset.card_pair hne, Finset.card_singleton] at hcard; omega
  simp only [hx, ↓reduceIte, h0, h1, ↓reduceDIte]
  generalize_proofs hex
  set y' := hex.choose
  set z' := hex.choose_spec.choose
  have hpair : ({y', z'} : Finset V) = {y, z} := hex.choose_spec.choose_spec.2.symm.trans h2
  have hcases : (y' = y ∧ z' = z) ∨ (y' = z ∧ z' = y) := by
    have hy' : y' ∈ ({y, z} : Finset V) := hpair ▸ by simp
    have hz' : z' ∈ ({y, z} : Finset V) := hpair ▸ by simp
    have hne' : y' ≠ z' := hex.choose_spec.choose_spec.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hz'
    rcases hy' with h1' | h1' <;> rcases hz' with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne'
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hne'
  let F : V → V → DPVal := fun a b =>
    (((Finset.univ.product (pairFinset (AT.adhesion a)).powerset).product
      (Finset.univ.product (pairFinset (AT.adhesion b)).powerset)).filter fun p =>
      (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
      (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion a) (AT.adhesion b)
        (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
        p.1.1 (some p.2.1) q).inf (fun p =>
      dpAdd (zetaDP c k ℓ AT hbin Tpref repMap a p.1.1 p.1.2)
        (zetaDP c k ℓ AT hbin Tpref repMap b p.2.1 p.2.2))
  change F y' z' = F y z
  rcases hcases with ⟨hy', hz'⟩ | ⟨hy', hz'⟩
  · rw [hy', hz']
  · -- Swapped order: use `bkAutomaton_isSymmetric` and `dpAdd_comm`!
    have hswap : ∀ (a b : V), F a b ≤ F b a := by
      intro a b
      dsimp only [F]
      apply Finset.le_inf
      intro p hp
      obtain ⟨hmem, hW, htr⟩ := Finset.mem_filter.mp hp
      have hm1 := Finset.mem_product.mp hmem
      have hp' : (p.2, p.1) ∈ (((Finset.univ.product (pairFinset (AT.adhesion a)).powerset).product
          (Finset.univ.product (pairFinset (AT.adhesion b)).powerset)).filter fun r =>
          (r.1.2 ∪ r.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
          (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion a) (AT.adhesion b)
            (AT.edges x ∪ ((r.1.2 ∪ r.2.2) \ pairFinset (AT.adhesion x)))
            r.1.1 (some r.2.1) q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1.2, hm1.1⟩,
          by dsimp only; rw [Finset.union_comm p.2.2 p.1.2]; exact hW,
          by dsimp only; rw [Finset.union_comm p.2.2 p.1.2]; exact (bkAutomaton_isSymmetric (2 * k + 1) (c + ℓ) _ _ _ _ _ _ _ _).mpr htr⟩
      have hle := Finset.inf_le (f := fun r : (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) ×
            (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) =>
          dpAdd (zetaDP c k ℓ AT hbin Tpref repMap a r.1.1 r.1.2)
            (zetaDP c k ℓ AT hbin Tpref repMap b r.2.1 r.2.2)) hp'
      exact hle.trans_eq (dpAdd_comm _ _)
    rw [hy', hz']
    exact le_antisymm (hswap z y) (hswap y z)

/-- Achievability predicate characterizing the entries of `zetaDP`. -/
def AchievableAt {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG)
    (Tpref : Finset V) (hpref : AT.tree.IsPrefix Tpref)
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref)
    (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)) (s d : ℕ) : Prop :=
  ∃ (lam : V → ℕ × FinGraph) (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam),
    (∃ ρ, (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun
        (lambdaSubTD AT Tpref hpref x hx lam)
        (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam) ρ ∧
      ρ ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = q) ∧
    lambdaBndEdges AT Tpref x lam = W ∧
    lambdaSize AT (appSub AT.tree Tpref x) lam = s ∧
    lambdaDepthSub AT Tpref x lam = d

/-- Key edge-projection identity: for a prefix node `x ∈ Tpref` and a child `y ∈ AT.tree.children x`,
every edge of `(lam a).2` (`a ∈ appSub y`) with both endpoints in `AT.bag x` actually has both
endpoints in `AT.adhesion y`, hence lies in `lambdaBndEdges AT Tpref y lam`. -/
lemma lambdaEdges_inter_bag_parent_eq_bndEdges {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    {x y : V} (hx : x ∈ Tpref) (hy : y ∈ AT.tree.children x)
    {lam : V → ℕ × FinGraph} (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref y) lam) :
    ((appSub AT.tree Tpref y).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) =
      lambdaBndEdges AT Tpref y lam := by
  have hpy : AT.tree.parent y = some x := (AT.tree.mem_children_iff).mp hy
  have hadh_sub : AT.adhesion y ⊆ AT.bag x := by
    unfold RootedTD.adhesion; rw [hpy]; exact Finset.inter_subset_right
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [lambdaBndEdges, Finset.mem_inter, Finset.mem_biUnion, mem_pairFinset_iff]
    constructor
    · rintro ⟨⟨a, ha, hea⟩, hne, hux, hvx⟩
      refine ⟨⟨a, ha, hea⟩, hne, ?_, ?_⟩
      · obtain ⟨Y_a, hcan, _, hH⟩ := mem_reps_iff.mp (hlam a ha)
        have hY_cmp : Y_a ⊆ AT.component a := by
          exact ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
        rw [hH, mem_edges_torsoFinGraph_iff] at hea
        have hu_adh_a : u ∈ AT.adhesion a := by
          rcases Finset.mem_union.mp hea.2.1 with h1 | h2
          · exact absurd ((AT.mem_bags_iff).mpr ⟨x, hx, hux⟩)
              (Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1) (hY_cmp h1))
          · simpa [BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion] using h2
        have hu_ba : u ∈ AT.bag a := AT.toRootedTD.adhesion_subset_bag a hu_adh_a
        have hu_by : u ∈ AT.bag y := mem_bag_of_anc_between hAT.1 (AT.tree.ancestor_of_parent hpy)
          ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp ha).2) hux hu_ba
        unfold RootedTD.adhesion; rw [hpy]; exact Finset.mem_inter.mpr ⟨hu_by, hux⟩
      · obtain ⟨Y_a, hcan, _, hH⟩ := mem_reps_iff.mp (hlam a ha)
        have hY_cmp : Y_a ⊆ AT.component a := ofAnnotatedTD_inducedBG_sdiff_bnd hAT a ▸ hcan.1
        rw [hH, mem_edges_torsoFinGraph_iff] at hea
        have hv_adh_a : v ∈ AT.adhesion a := by
          rcases Finset.mem_union.mp hea.2.2.1 with h1 | h2
          · exact absurd ((AT.mem_bags_iff).mpr ⟨x, hx, hvx⟩)
              (Finset.disjoint_left.mp (AT.toRootedTD.disjoint_component_bags_prefix hAT.1 hpref (Finset.mem_inter.mp ha).1) (hY_cmp h1))
          · simpa [BoundariedTD.inducedBG, ofAnnotatedTD_bAdhesion] using h2
        have hv_ba : v ∈ AT.bag a := AT.toRootedTD.adhesion_subset_bag a hv_adh_a
        have hv_by : v ∈ AT.bag y := mem_bag_of_anc_between hAT.1 (AT.tree.ancestor_of_parent hpy)
          ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp ha).2) hvx hv_ba
        unfold RootedTD.adhesion; rw [hpy]; exact Finset.mem_inter.mpr ⟨hv_by, hvx⟩
    · rintro ⟨h, hne, huy, hvy⟩
      exact ⟨h, hne, hadh_sub huy, hadh_sub hvy⟩

/-- Helper: every child of `x ∈ Tpref` belongs to `dpNodes AT.tree Tpref`. -/
lemma child_mem_dpNodes {T : RootedTree V} {Tpref : Finset V} (_hpref : T.IsPrefix Tpref)
    {x y : V} (hx : x ∈ Tpref) (hy : y ∈ T.children x) :
    y ∈ dpNodes T Tpref := by
  by_cases hyp : y ∈ Tpref
  · exact Finset.mem_union_left _ hyp
  · exact Finset.mem_union_right _ ((T.mem_appendices_iff).mpr ⟨hyp, x, hx, (T.mem_children_iff).mp hy⟩)

/-- Helper: `dpSubNodes` children of a node `u ∈ dpSubNodes x`. -/
lemma dpSubTree_children_eq {T : RootedTree V} {Tpref : Finset V} (hpref : T.IsPrefix Tpref)
    {x : V} (hx : x ∈ dpNodes T Tpref) (u : {w : V // w ∈ dpSubNodes T Tpref x}) :
    ((dpSubTree T Tpref hpref x hx).children u).image Subtype.val =
      if u.1 ∈ T.appendices Tpref then ∅ else T.children u.1 := by
  ext v
  split_ifs with hua
  · simp only [Finset.mem_image, RootedTree.mem_children_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro w hpw rfl
    have hpar := (dpSubTree_parent_eq_some hpref hx hpw).2
    have hwu := appendix_no_strict_desc_in_dpNodes hpref hua (Finset.mem_inter.mp w.2).1
      (T.ancestor_of_parent hpar)
    have hd := T.depth_eq_succ_of_parent hpar; rw [hwu] at hd; omega
  · simp only [Finset.mem_image, RootedTree.mem_children_iff]
    have hup : u.1 ∈ Tpref := (Finset.mem_union.mp (Finset.mem_inter.mp u.2).1).resolve_right hua
    constructor
    · rintro ⟨w, hpw, rfl⟩
      exact (dpSubTree_parent_eq_some hpref hx hpw).2
    · intro hpv
      have hpv' : T.parent v = some u.1 := hpv
      have hv_dp : v ∈ dpSubNodes T Tpref x := Finset.mem_inter.mpr
        ⟨child_mem_dpNodes hpref hup ((T.mem_children_iff).mpr hpv'),
         (T.mem_subtree_iff).mpr (T.ancestor_trans ((T.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) (T.ancestor_of_parent hpv'))⟩
      have hvx : v ≠ x := by
        intro hEq
        have hdep1 := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2)
        have hdep2 := T.depth_eq_succ_of_parent hpv'; rw [hEq] at hdep2; omega
      refine ⟨⟨v, hv_dp⟩, ?_, rfl⟩
      have hmap := dpSubTree_parent_map_val hpref hx ⟨v, hv_dp⟩
      simp only [hvx, ↓reduceIte, hpv'] at hmap
      cases hpar : (dpSubTree T Tpref hpref x hx).parent ⟨v, hv_dp⟩ with
      | none => rw [hpar] at hmap; cases hmap
      | some q =>
        rw [hpar] at hmap
        exact congrArg some (Subtype.ext (Option.some.inj hmap))

/-- Helper: restrict or lift a `bkAutomaton` run between `lambdaSubTD` at `y` (child of `x ∈ Tpref`)
and the subtree of `y` inside `lambdaSubTD` at `x`, when `lam₁` and `lam₂` agree on `appSub y`. -/
lemma bkAutomaton_isRun_sub_transfer {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    {x y : V} (hx : x ∈ dpNodes AT.tree Tpref) (hy : y ∈ dpNodes AT.tree Tpref)
    (hy_sub : AT.tree.Ancestor x y)
    {lam_x lam_y : V → ℕ × FinGraph}
    (hlam_x : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam_x)
    (hlam_y : IsLambdaOn c AT hAT (appSub AT.tree Tpref y) lam_y)
    (hagree : ∀ a ∈ appSub AT.tree Tpref y, lam_x a = lam_y a) :
    let incl : {u : V // u ∈ dpSubNodes AT.tree Tpref y} → {u : V // u ∈ dpSubNodes AT.tree Tpref x} :=
      fun u => ⟨u.1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1,
        (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans hy_sub ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2))⟩⟩
    let TDx := lambdaSubTD AT Tpref hpref x hx lam_x
    let hTDx := lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_x
    let TDy := lambdaSubTD AT Tpref hpref y hy lam_y
    let hTDy := lambdaSubTD_isBoundariedTD hAT hpref y hy hlam_y
    (∀ ρx, (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun TDx hTDx ρx →
      (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun TDy hTDy (fun u => ρx (incl u))) ∧
    (∀ (u : {w : V // w ∈ dpSubNodes AT.tree Tpref y}),
      TDx.bag (incl u) = TDy.bag u ∧
      TDx.bAdhesion (incl u) = TDy.bAdhesion u ∧
      TDx.edges (incl u) = TDy.edges u ∧
      (TDx.tree.children (incl u) = ∅ ↔ TDy.tree.children u = ∅) ∧
      (TDy.tree.children u = ∅ →
        ∀ q, (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDx.inducedBG hTDx (incl u)) q ↔
             (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDy.inducedBG hTDy u) q)) := by
  intro incl TDx hTDx TDy hTDy
  have hsub_app : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref y},
      appSub AT.tree Tpref u.1 ⊆ appSub AT.tree Tpref y := fun u a ha =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
      (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2)
        ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp ha).2))⟩
  have hprops : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref y},
      TDx.bag (incl u) = TDy.bag u ∧
      TDx.bAdhesion (incl u) = TDy.bAdhesion u ∧
      TDx.edges (incl u) = TDy.edges u ∧
      (TDx.tree.children (incl u) = ∅ ↔ TDy.tree.children u = ∅) ∧
      (TDy.tree.children u = ∅ →
        ∀ q, (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDx.inducedBG hTDx (incl u)) q ↔
             (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDy.inducedBG hTDy u) q) := by
    intro u
    have hbag : TDx.bag (incl u) = TDy.bag u := by
      dsimp only [TDx, TDy, lambdaSubTD, incl]
      split_ifs with hua
      · rw [hagree u.1 (Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩)]
      · rfl
    have hbadh : TDx.bAdhesion (incl u) = TDy.bAdhesion u := by
      rw [lambdaSubTD_bAdhesion hAT hpref x hx hlam_x (incl u),
          lambdaSubTD_bAdhesion hAT hpref y hy hlam_y u]
    have hedges : TDx.edges (incl u) = TDy.edges u := by
      dsimp only [TDx, TDy, lambdaSubTD, incl]
      split_ifs with hua
      · rw [hagree u.1 (Finset.mem_inter.mpr ⟨hua, (Finset.mem_inter.mp u.2).2⟩)]
      · congr 1; congr 1
        exact Finset.biUnion_congr rfl fun a ha => by rw [hagree a (hsub_app u ha)]
    have hch_img : (TDx.tree.children (incl u)).image Subtype.val =
        (TDy.tree.children u).image Subtype.val := by
      dsimp only [TDx, TDy, lambdaSubTD]
      rw [dpSubTree_children_eq hpref hx (incl u), dpSubTree_children_eq hpref hy u]
    have hleaf_iff : TDx.tree.children (incl u) = ∅ ↔ TDy.tree.children u = ∅ := by
      rw [← Finset.image_eq_empty (f := Subtype.val), hch_img, Finset.image_eq_empty]
    have hinit_iff : TDy.tree.children u = ∅ →
        ∀ q, (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDx.inducedBG hTDx (incl u)) q ↔
             (bkAutomaton (2 * k + 1) (c + ℓ)).init (TDy.inducedBG hTDy u) q := by
      intro hl q
      have hlx : TDx.tree.children (incl u) = ∅ := hleaf_iff.mpr hl
      have hsub_x : TDx.tree.subtree (incl u) = {incl u} := by
        ext w; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · intro hanc; by_contra hne
          obtain ⟨c', hc', _⟩ := TDx.tree.exists_child_anc_of_strict hanc (Ne.symm hne)
          rw [hlx] at hc'; exact Finset.notMem_empty _ hc'
        · intro h; subst h; exact TDx.tree.ancestor_refl _
      have hsub_y : TDy.tree.subtree u = {u} := by
        ext w; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · intro hanc; by_contra hne
          obtain ⟨c', hc', _⟩ := TDy.tree.exists_child_anc_of_strict hanc (Ne.symm hne)
          rw [hl] at hc'; exact Finset.notMem_empty _ hc'
        · intro h; subst h; exact TDy.tree.ancestor_refl _
      have hv : (TDx.inducedBG hTDx (incl u)).verts = (TDy.inducedBG hTDy u).verts := by
        unfold BoundariedTD.inducedBG RootedTD.bags
        dsimp only
        rw [hsub_x, hsub_y, Finset.singleton_biUnion, Finset.singleton_biUnion, hbag]
      have hb : (TDx.inducedBG hTDx (incl u)).bnd = (TDy.inducedBG hTDy u).bnd := hbadh
      apply bkAutomaton_init_congr hv hb
      intro a _ b _
      unfold BoundariedTD.inducedBG
      dsimp only
      rw [hsub_x, hsub_y]
      simp only [Finset.mem_singleton, exists_eq_left, hedges]
    exact ⟨hbag, hbadh, hedges, hleaf_iff, hinit_iff⟩
  refine ⟨fun ρx hρx => ⟨?_, ?_, ?_⟩, hprops⟩
  · intro l hl
    exact ((hprops l).2.2.2.2 hl (ρx (incl l))).mp (hρx.1 (incl l) ((hprops l).2.2.2.1.mpr hl))
  · intro u v huv
    have huv_x : TDx.tree.children (incl u) = {incl v} := by
      have h1 : (TDx.tree.children (incl u)).image Subtype.val = {v.1} := by
        dsimp only [TDx, lambdaSubTD]; rw [dpSubTree_children_eq hpref hx (incl u)]
        have h2 : (TDy.tree.children u).image Subtype.val = {v.1} := by rw [huv]; simp
        dsimp only [TDy, lambdaSubTD] at h2; rw [dpSubTree_children_eq hpref hy u] at h2
        exact h2
      ext w
      constructor
      · intro hw
        have : w.1 ∈ ({v.1} : Finset V) := h1 ▸ Finset.mem_image_of_mem Subtype.val hw
        exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp this))
      · intro hw; rw [Finset.mem_singleton.mp hw]
        have : v.1 ∈ (TDx.tree.children (incl u)).image Subtype.val := h1 ▸ Finset.mem_singleton_self _
        obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp this
        have : w' = incl v := Subtype.ext hval
        rwa [← this]
    have htr := hρx.2.1 (incl u) (incl v) huv_x
    rw [(hprops u).1, (hprops u).2.1, (hprops v).2.1, (hprops u).2.2.1] at htr
    exact htr
  · intro u v w hne huvw
    have huvw_x : TDx.tree.children (incl u) = {incl v, incl w} := by
      have h1 : (TDx.tree.children (incl u)).image Subtype.val = {v.1, w.1} := by
        dsimp only [TDx, lambdaSubTD]; rw [dpSubTree_children_eq hpref hx (incl u)]
        have h2 : (TDy.tree.children u).image Subtype.val = {v.1, w.1} := by rw [huvw]; simp
        dsimp only [TDy, lambdaSubTD] at h2; rw [dpSubTree_children_eq hpref hy u] at h2
        exact h2
      ext z
      constructor
      · intro hz
        have : z.1 ∈ ({v.1, w.1} : Finset V) := h1 ▸ Finset.mem_image_of_mem Subtype.val hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · have : v.1 ∈ (TDx.tree.children (incl u)).image Subtype.val := h1 ▸ by simp
          obtain ⟨z', hz', hval⟩ := Finset.mem_image.mp this
          exact (Subtype.ext hval : z' = incl v) ▸ hz'
        · have : w.1 ∈ (TDx.tree.children (incl u)).image Subtype.val := h1 ▸ by simp
          obtain ⟨z', hz', hval⟩ := Finset.mem_image.mp this
          exact (Subtype.ext hval : z' = incl w) ▸ hz'
    have hne_x : incl v ≠ incl w := fun h => by
      have hval : (incl v).1 = (incl w).1 := congrArg Subtype.val h
      exact hne (Subtype.ext hval)
    have htr := hρx.2.2 (incl u) (incl v) (incl w) hne_x huvw_x
    rw [(hprops u).1, (hprops u).2.1, (hprops v).2.1, (hprops w).2.1, (hprops u).2.2.1] at htr
    exact htr

set_option maxHeartbeats 800000 in
/-- **Correctness of `zetaDP` (`[Dyn2023, App. A.3]`):**
Whenever `repMap a = reps c ...` for every appendix `a ∈ App(Tpref)` (which holds for the run of
`closureAutomaton c ℓ` by `lemma_A_4`), for every `x ∈ dpNodes AT.tree Tpref`, `q`, `W`:
1. Every achievable `(s, d)` satisfies `zetaDP ... x q W ≤ dpVal s d`.
2. Whenever `zetaDP ... x q W = dpVal s d`, `(s, d)` is achievable at `(x, q, W)`. -/
theorem zetaDP_correct {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    {repMap : V → ClosureState}
    (hrepMap : ∀ a ∈ AT.tree.appendices Tpref,
      repMap a = reps c ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD (ofAnnotatedTD_isBoundariedTD hAT) a)) :
    ∀ x (hx : x ∈ dpNodes AT.tree Tpref) (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)),
      (∀ s d, AchievableAt AT hAT Tpref hpref x hx q W s d →
        zetaDP c k ℓ AT hbin Tpref repMap x q W ≤ dpVal s d) ∧
      (∀ s d, zetaDP c k ℓ AT hbin Tpref repMap x q W = dpVal s d →
        AchievableAt AT hAT Tpref hpref x hx q W s d) := by
  -- Strong induction on `AT.tree.height x`!
  suffices h : ∀ n : ℕ, ∀ x, AT.tree.height x ≤ n → ∀ (hx : x ∈ dpNodes AT.tree Tpref)
      (q : BKState (2 * k + 1) (c + ℓ)) (W : Finset (Sym2 ℕ)),
      (∀ s d, AchievableAt AT hAT Tpref hpref x hx q W s d →
        zetaDP c k ℓ AT hbin Tpref repMap x q W ≤ dpVal s d) ∧
      (∀ s d, zetaDP c k ℓ AT hbin Tpref repMap x q W = dpVal s d →
        AchievableAt AT hAT Tpref hpref x hx q W s d) from
    fun x hx q W => h (AT.tree.height x) x le_rfl hx q W
  intro n
  induction n with
  | zero => intro x hle; exfalso; have := AT.tree.one_le_height x; omega
  | succ n ih =>
    intro x hle hx q W
    set BKA := bkAutomaton (2 * k + 1) (c + ℓ)
    by_cases hxa : x ∈ AT.tree.appendices Tpref
    · -- Case 1: `x ∈ App(Tpref)`!
      have happ_x : appSub AT.tree Tpref x = {x} := by
        ext a; simp only [appSub, Finset.mem_inter, RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hanc⟩
          exact appendix_no_strict_desc_in_dpNodes hpref hxa (Finset.mem_union_right _ ha) hanc
        · intro h; subst h; exact ⟨hxa, AT.tree.ancestor_refl _⟩
      have hpref_x : prefSub AT.tree Tpref x = ∅ := by
        ext u; simp only [prefSub, Finset.mem_inter, RootedTree.mem_subtree_iff, Finset.notMem_empty, iff_false, not_and]
        intro hup hanc
        have hEq := appendix_no_strict_desc_in_dpNodes hpref hxa (Finset.mem_union_left _ hup) hanc
        exact ((AT.tree.mem_appendices_iff).mp hxa).1 (hEq ▸ hup)
      have hdp_x : dpSubNodes AT.tree Tpref x = {x} := by
        ext u; simp only [dpSubNodes, Finset.mem_inter, RootedTree.mem_subtree_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hanc⟩; exact appendix_no_strict_desc_in_dpNodes hpref hxa hu hanc
        · intro h; subst h; exact ⟨hx, AT.tree.ancestor_refl _⟩
      have hinit_eq : ∀ (lam : V → ℕ × FinGraph) (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam)
          (hsub : AT.adhesion x ⊆ (lam x).2.verts),
          BKA.init ((lambdaSubTD AT Tpref hpref x hx lam).inducedBG
            (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam)
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩) q ↔
          BKA.init (appendixLeafBG AT x (lam x).2 hsub) q := by
        intro lam hlam hsub
        have hx_sub : x ∈ appSub AT.tree Tpref x := by rw [happ_x]; exact Finset.mem_singleton_self x
        set TD := lambdaSubTD AT Tpref hpref x hx lam
        set hTD := lambdaSubTD_isBoundariedTD hAT hpref x hx hlam
        set rx : {u : V // u ∈ dpSubNodes AT.tree Tpref x} := ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
        have hsub_rx : TD.tree.subtree rx = {rx} := by
          ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
          constructor
          · intro _; apply Subtype.ext; exact Finset.mem_singleton.mp (hdp_x ▸ u.2)
          · intro h; subst h; exact TD.tree.ancestor_refl _
        have hv : (TD.inducedBG hTD rx).verts = (appendixLeafBG AT x (lam x).2 hsub).verts := by
          unfold BoundariedTD.inducedBG RootedTD.bags; dsimp only
          rw [hsub_rx, Finset.singleton_biUnion]
          simp only [TD, rx, lambdaSubTD, hxa, ↓reduceIte, appendixLeafBG]
        have hb : (TD.inducedBG hTD rx).bnd = (appendixLeafBG AT x (lam x).2 hsub).bnd :=
          lambdaSubTD_bAdhesion hAT hpref x hx hlam rx
        apply bkAutomaton_init_congr hv hb
        intro u hu v hv'
        have hu_m : u ∈ (lam x).2.verts := by rw [hv] at hu; exact hu
        have hv_m : v ∈ (lam x).2.verts := by rw [hv] at hv'; exact hv'
        unfold BoundariedTD.inducedBG; dsimp only; rw [hsub_rx]
        simp only [Finset.mem_singleton, exists_eq_left,
          TD, rx, lambdaSubTD, hxa, ↓reduceIte, Finset.mem_sdiff, mem_pairFinset_iff, appendixLeafBG,
          FinGraph.toSimpleGraph]
        constructor
        · rintro ⟨hne, he, hnadh⟩
          exact ⟨⟨hne, hu_m, hv_m, he⟩, fun h => hnadh ⟨hne, h.1, h.2⟩⟩
        · rintro ⟨⟨hne, _, _, he⟩, hnadh⟩
          exact ⟨hne, he, fun h => hnadh h.2⟩
      rw [zetaDP_appendix c k ℓ AT hbin Tpref repMap hxa q W]
      constructor
      · rintro s d ⟨lam, hlam, ⟨ρ, hρ, hρx⟩, hW, hs, hd⟩
        have hx_sub : x ∈ appSub AT.tree Tpref x := by rw [happ_x]; exact Finset.mem_singleton_self x
        have hlam_mem : lam x ∈ repMap x := by rw [hrepMap x hxa]; exact hlam x hx_sub
        obtain ⟨Y_x, _, _, hH⟩ := mem_reps_iff.mp (hlam x hx_sub)
        have hsub : AT.adhesion x ⊆ (lam x).2.verts := by
          rw [hH]; dsimp only [torsoFinGraph, BoundariedTD.inducedBG]; rw [ofAnnotatedTD_bAdhesion]
          exact Finset.subset_union_right
        have hch_empty : (lambdaSubTD AT Tpref hpref x hx lam).tree.children
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = ∅ := by
          rw [← Finset.image_eq_empty (f := Subtype.val)]
          dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx]; simp [hxa]
        have hinit : BKA.init (appendixLeafBG AT x (lam x).2 hsub) q :=
          (hinit_eq lam hlam hsub).mp (hρx ▸ hρ.1 _ hch_empty)
        have hW' : (lam x).2.edges ∩ pairFinset (AT.adhesion x) = W := by
          simpa [lambdaBndEdges, happ_x] using hW
        have hmem_filt : lam x ∈ (repMap x).filter fun p =>
            ∃ hsub : AT.adhesion x ⊆ p.2.verts,
              p.2.edges ∩ pairFinset (AT.adhesion x) = W ∧
              BKA.init (appendixLeafBG AT x p.2 hsub) q :=
          Finset.mem_filter.mpr ⟨hlam_mem, hsub, hW', hinit⟩
        have hs' : ((lam x).2.verts \ AT.adhesion x).card = s := by
          simpa [lambdaSize, lambdaSizeAt, happ_x] using hs
        have hd' : (lam x).1 + AT.tree.depth x * ((lam x).2.verts \ AT.adhesion x).card = d := by
          simpa [lambdaDepthSub, lambdaSizeAt, happ_x] using hd
        have hle_inf := Finset.inf_le (f := fun p : ℕ × FinGraph =>
          let s := (p.2.verts \ AT.adhesion x).card
          dpVal s (p.1 + AT.tree.depth x * s)) hmem_filt
        dsimp only at hle_inf
        rwa [hd', hs'] at hle_inf
      · intro s d heq
        let S := (repMap x).filter fun p =>
          ∃ hsub : AT.adhesion x ⊆ p.2.verts,
            p.2.edges ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.init (appendixLeafBG AT x p.2 hsub) q
        let f : ℕ × FinGraph → DPVal := fun p =>
          let s := (p.2.verts \ AT.adhesion x).card
          dpVal s (p.1 + AT.tree.depth x * s)
        have hne_top : S.inf f ≠ (⊤ : DPVal) := by
          change _ ≠ (⊤ : DPVal)
          rw [heq]; exact WithTop.coe_ne_top
        obtain ⟨p, hp_filt, hp_val⟩ := exists_mem_eq_inf_of_ne_top S f hne_top
        obtain ⟨hp_rep, hsub, hW', hinit⟩ := Finset.mem_filter.mp hp_filt
        obtain ⟨hs, hd⟩ := dpVal_inj (hp_val.trans heq)
        let lam : V → ℕ × FinGraph := fun _ => p
        have hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
          intro a ha; have hax : a = x := Finset.mem_singleton.mp (happ_x ▸ ha)
          subst hax; rwa [← hrepMap a hxa]
        refine ⟨lam, hlam, ⟨fun _ => q, ⟨?_, ?_, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
        · intro l _
          have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ l.2))
          rw [hlx]; exact (hinit_eq lam hlam hsub).mpr hinit
        · intro u v huv
          have hux : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
          have h0 : (lambdaSubTD AT Tpref hpref x hx lam).tree.children u = ∅ := by
            rw [← Finset.image_eq_empty (f := Subtype.val)]
            dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx, hux]; simp [hxa]
          rw [h0] at huv; exact absurd huv.symm (Finset.singleton_ne_empty v)
        · intro u v w _ huvw
          have hux : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
          have h0 : (lambdaSubTD AT Tpref hpref x hx lam).tree.children u = ∅ := by
            rw [← Finset.image_eq_empty (f := Subtype.val)]
            dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx, hux]; simp [hxa]
          rw [h0] at huvw; exact absurd huvw.symm (Finset.insert_ne_empty v {w})
        · simpa [lambdaBndEdges, happ_x, lam] using hW'
        · simpa [lambdaSize, lambdaSizeAt, happ_x, lam] using hs
        · simpa [lambdaDepthSub, lambdaSizeAt, happ_x, lam] using hd
    · -- Case 2: `x ∉ App(Tpref)` ⇒ `x ∈ Tpref`!
      have hxp : x ∈ Tpref := (Finset.mem_union.mp hx).resolve_right hxa
      rcases AT.tree.binary_children_cases hbin x with h0 | ⟨y, h1⟩ | ⟨y, z, hne, h2⟩
      · -- Subcase 2a: `x` is a leaf of `AT.tree`!
        have hsub_x : AT.tree.subtree x = {x} := by
          ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
          constructor
          · intro hanc; by_contra hne
            obtain ⟨c', hc', _⟩ := AT.tree.exists_child_anc_of_strict hanc (Ne.symm hne)
            rw [h0] at hc'; exact Finset.notMem_empty _ hc'
          · intro h; subst h; exact AT.tree.ancestor_refl _
        have happ_x : appSub AT.tree Tpref x = ∅ := by
          ext a; simp only [appSub, hsub_x, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro ha rfl; exact hxa ha
        have hpref_x : prefSub AT.tree Tpref x = {x} := by
          ext u; simp [prefSub, hsub_x, hxp]
        have hdp_x : dpSubNodes AT.tree Tpref x = {x} := by
          ext u; simp [dpSubNodes, hsub_x, hx]
        have hinit_eq : ∀ (lam : V → ℕ × FinGraph) (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam),
            BKA.init ((lambdaSubTD AT Tpref hpref x hx lam).inducedBG
              (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam)
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩) q ↔
            BKA.init (prefixLeafBG AT x) q := by
          intro lam hlam
          set TD := lambdaSubTD AT Tpref hpref x hx lam
          set hTD := lambdaSubTD_isBoundariedTD hAT hpref x hx hlam
          set rx : {u : V // u ∈ dpSubNodes AT.tree Tpref x} := ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
          have hsub_rx : TD.tree.subtree rx = {rx} := by
            ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
            constructor
            · intro _; apply Subtype.ext; exact Finset.mem_singleton.mp (hdp_x ▸ u.2)
            · intro h; subst h; exact TD.tree.ancestor_refl _
          have hv : (TD.inducedBG hTD rx).verts = (prefixLeafBG AT x).verts := by
            unfold BoundariedTD.inducedBG RootedTD.bags; dsimp only
            rw [hsub_rx, Finset.singleton_biUnion]
            simp only [TD, rx, lambdaSubTD, hxa, ↓reduceIte, prefixLeafBG]
          have hb : (TD.inducedBG hTD rx).bnd = (prefixLeafBG AT x).bnd :=
            lambdaSubTD_bAdhesion hAT hpref x hx hlam rx
          apply bkAutomaton_init_congr hv hb
          intro u _ v _
          unfold BoundariedTD.inducedBG; dsimp only; rw [hsub_rx]
          simp only [Finset.mem_singleton, exists_eq_left,
            TD, rx, lambdaSubTD, hxa, ↓reduceIte, happ_x, Finset.biUnion_empty, Finset.empty_inter,
            Finset.union_empty, prefixLeafBG]
          constructor
          · rintro ⟨hne, he⟩
            refine ⟨hne, ?_, he⟩
            rintro ⟨hu_adh, hv_adh⟩
            obtain ⟨a, _, b, _, ha_VG, hb_VG, hGab, hsym, htop⟩ := (hAT.2 x s(u, v)).mp he
            cases hp : AT.tree.parent x with
            | none => unfold RootedTD.adhesion at hu_adh; rw [hp] at hu_adh; exact Finset.notMem_empty _ hu_adh
            | some p =>
              unfold RootedTD.adhesion at hu_adh hv_adh; rw [hp] at hu_adh hv_adh
              have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 ha_VG hb_VG hGab
              have hanc := hsp.2 p
                (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (Finset.mem_inter.mp hu_adh).2; exact (Finset.mem_inter.mp hv_adh).2])
                (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (Finset.mem_inter.mp hv_adh).2; exact (Finset.mem_inter.mp hu_adh).2])
              rw [htop] at hanc
              have := AT.tree.depth_le_of_ancestor hanc; have := AT.tree.depth_eq_succ_of_parent hp; omega
          · rintro ⟨hne, _, he⟩; exact ⟨hne, he⟩
        rw [zetaDP_leaf c k ℓ AT hbin Tpref repMap hxa h0 q W]
        constructor
        · rintro s d ⟨lam, hlam, ⟨ρ, hρ, hρx⟩, hW, hs, hd⟩
          have hch_empty : (lambdaSubTD AT Tpref hpref x hx lam).tree.children
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = ∅ := by
            rw [← Finset.image_eq_empty (f := Subtype.val)]
            dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx]; simp [hxa, h0]
          have hinit : BKA.init (prefixLeafBG AT x) q :=
            (hinit_eq lam hlam).mp (hρx ▸ hρ.1 _ hch_empty)
          have hW0 : W = ∅ := by simpa [lambdaBndEdges, happ_x] using hW.symm
          have hs0 : s = 0 := by simpa [lambdaSize, happ_x] using hs.symm
          have hd0 : d = 0 := by simpa [lambdaDepthSub, happ_x] using hd.symm
          dsimp only [BKA] at hinit
          simp [hW0, hinit, hs0, hd0]
        · intro s d heq
          split_ifs at heq with hcond
          · obtain ⟨hs, hd⟩ := dpVal_inj heq
            let lam : V → ℕ × FinGraph := fun _ => (0, { verts := ∅, edges := ∅ })
            have hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
              intro a ha; rw [happ_x] at ha; exact absurd ha (Finset.notMem_empty a)
            refine ⟨lam, hlam, ⟨fun _ => q, ⟨?_, ?_, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
            · intro l _
              have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
                Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ l.2))
              rw [hlx]; exact (hinit_eq lam hlam).mpr hcond.2
            · intro u v huv
              have hux : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
                Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
              have h0' : (lambdaSubTD AT Tpref hpref x hx lam).tree.children u = ∅ := by
                rw [← Finset.image_eq_empty (f := Subtype.val)]
                dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx, hux]; simp [hxa, h0]
              rw [h0'] at huv; exact absurd huv.symm (Finset.singleton_ne_empty v)
            · intro u v w _ huvw
              have hux : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ :=
                Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
              have h0' : (lambdaSubTD AT Tpref hpref x hx lam).tree.children u = ∅ := by
                rw [← Finset.image_eq_empty (f := Subtype.val)]
                dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx, hux]; simp [hxa, h0]
              rw [h0'] at huvw; exact absurd huvw (Finset.insert_ne_empty v {w}).symm
            · simp [lambdaBndEdges, happ_x, hcond.1]
            · rw [← hs]; simp [lambdaSize, happ_x]
            · rw [← hd]; simp [lambdaDepthSub, happ_x]
          · exact absurd heq WithTop.top_ne_coe
      · -- Subcase 2b: `AT.tree.children x = {y}`!
        have hy_ch : y ∈ AT.tree.children x := by rw [h1]; exact Finset.mem_singleton_self y
        have hy_dp : y ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hxp hy_ch
        have hy_lt : AT.tree.height y < AT.tree.height x := height_lt_of_mem_children hy_ch
        have hpy : AT.tree.parent y = some x := (AT.tree.mem_children_iff).mp hy_ch
        have hanc_xy : AT.tree.Ancestor x y := AT.tree.ancestor_of_parent hpy
        have happ_eq : appSub AT.tree Tpref x = appSub AT.tree Tpref y := by
          ext a; simp only [appSub, Finset.mem_inter, RootedTree.mem_subtree_iff]
          constructor
          · rintro ⟨ha, hanc⟩
            have hne_ax : a ≠ x := fun h => hxa (h ▸ ha)
            obtain ⟨c', hc', hanc_c⟩ := AT.tree.exists_child_anc_of_strict hanc hne_ax.symm
            rw [h1, Finset.mem_singleton] at hc'; subst hc'; exact ⟨ha, hanc_c⟩
          · rintro ⟨ha, hanc⟩; exact ⟨ha, AT.tree.ancestor_trans hanc_xy hanc⟩
        have hdp_sub_y : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hy_dp, (AT.tree.mem_subtree_iff).mpr hanc_xy⟩
        have hrx_ch : (dpSubTree AT.tree Tpref hpref x hx).children
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = {⟨y, hdp_sub_y⟩} := by
          have himg : ((dpSubTree AT.tree Tpref hpref x hx).children
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val = {y} := by
            rw [dpSubTree_children_eq hpref hx]; simp [hxa, h1]
          ext u; constructor
          · intro hu
            exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem Subtype.val hu)))
          · intro hu; rw [Finset.mem_singleton.mp hu]
            obtain ⟨w, hw, hval⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_singleton_self y)
            exact (Subtype.ext hval : w = ⟨y, hdp_sub_y⟩) ▸ hw
        have hadh_x_sub_bag_x : AT.adhesion x ⊆ AT.bag x := by
          unfold RootedTD.adhesion; cases AT.tree.parent x <;> simp [Finset.inter_subset_left]
        rw [zetaDP_one_child c k ℓ AT hbin Tpref repMap hxa h1 q W]
        constructor
        · rintro s d ⟨lam, hlam, ⟨ρ, hρ, hρx⟩, hW, hs, hd⟩
          have hlam_y : IsLambdaOn c AT hAT (appSub AT.tree Tpref y) lam := happ_eq ▸ hlam
          have htr_run := (bkAutomaton_isRun_sub_transfer hAT hpref hx hy_dp hanc_xy hlam hlam_y (fun _ _ => rfl)).1 ρ hρ
          set qy := ρ ⟨y, hdp_sub_y⟩
          set Wy := lambdaBndEdges AT Tpref y lam
          have hach_y : AchievableAt AT hAT Tpref hpref y hy_dp qy Wy s d :=
            ⟨lam, hlam_y, ⟨fun u => ρ ⟨u.1, _⟩, htr_run, rfl⟩, rfl, happ_eq ▸ hs,
             by unfold lambdaDepthSub at hd ⊢; rwa [← happ_eq]⟩
          have hle_y : zetaDP c k ℓ AT hbin Tpref repMap y qy Wy ≤ dpVal s d :=
            (ih y (by omega) hy_dp qy Wy).1 s d hach_y
          have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) = Wy := by
            rw [happ_eq]; exact lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hy_ch hlam_y
          have hW_eq : Wy ∩ pairFinset (AT.adhesion x) = W := by
            rw [← hW, ← hE_bag, Finset.inter_assoc,
                Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
          have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
              AT.edges x ∪ (Wy \ pairFinset (AT.adhesion x)) := by
            dsimp only [lambdaSubTD]; simp only [hxa, ↓reduceIte]
            congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
          have htr_x : BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
              (AT.edges x ∪ (Wy \ pairFinset (AT.adhesion x))) qy none q := by
            have h := hρ.2.1 ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ ⟨y, hdp_sub_y⟩ hrx_ch
            rw [hρx, lambdaSubTD_bAdhesion hAT hpref x hx hlam, lambdaSubTD_bAdhesion hAT hpref x hx hlam,
                hJ_eq] at h
            simpa [lambdaSubTD, hxa] using h
          have hmem_filt : (qy, Wy) ∈ ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p =>
              p.2 ∩ pairFinset (AT.adhesion x) = W ∧
              BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
                (AT.edges x ∪ (p.2 \ pairFinset (AT.adhesion x))) p.1 none q) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hW_eq, htr_x⟩
          exact le_trans (Finset.inf_le hmem_filt) hle_y
        · intro s d heq
          let S := (Finset.univ.product (pairFinset (AT.adhesion y)).powerset).filter fun p =>
            p.2 ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
              (AT.edges x ∪ (p.2 \ pairFinset (AT.adhesion x))) p.1 none q
          let f : BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ) → DPVal :=
            fun p => zetaDP c k ℓ AT hbin Tpref repMap y p.1 p.2
          have hne_top : S.inf f ≠ (⊤ : DPVal) := by
            change _ ≠ (⊤ : DPVal)
            rw [heq]; exact WithTop.coe_ne_top
          obtain ⟨⟨qy, Wy⟩, hp_filt, hp_val⟩ := exists_mem_eq_inf_of_ne_top S f hne_top
          obtain ⟨_, hW_eq, htr_x⟩ := Finset.mem_filter.mp hp_filt
          obtain ⟨lam, hlam_y, ⟨ρy, hρy, hρy_root⟩, hWy, hs, hd⟩ :=
            (ih y (by omega) hy_dp qy Wy).2 s d (hp_val.trans heq)
          have hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := happ_eq.symm ▸ hlam_y
          have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) = Wy := by
            rw [happ_eq, ← hWy]; exact lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hy_ch hlam_y
          have hW_x : lambdaBndEdges AT Tpref x lam = W := by
            rw [← hW_eq, ← hE_bag, Finset.inter_assoc,
                Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
          have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
              AT.edges x ∪ (Wy \ pairFinset (AT.adhesion x)) := by
            dsimp only [lambdaSubTD]; simp only [hxa, ↓reduceIte]
            congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
          -- Lift `ρy` from `dpSubNodes y` to `dpSubNodes x` by assigning `q` at `x`!
          have hmem_y : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u.1 ≠ x → u.1 ∈ dpSubNodes AT.tree Tpref y := by
            intro u hne_u
            obtain ⟨c', hc', hanc_c⟩ := AT.tree.exists_child_anc_of_strict
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) hne_u.symm
            rw [h1, Finset.mem_singleton] at hc'; subst hc'
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hanc_c⟩
          let ρ : {w : V // w ∈ dpSubNodes AT.tree Tpref x} → BKState (2 * k + 1) (c + ℓ) :=
            fun u => if h : u.1 = x then q else ρy ⟨u.1, hmem_y u h⟩
          have hprops := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hy_dp hanc_xy hlam hlam_y (fun _ _ => rfl)).2
          have hne_yx : y ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpy; rw [h] at this; omega
          have hρ_run : BKA.IsRun (lambdaSubTD AT Tpref hpref x hx lam)
              (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam) ρ := by
            refine ⟨?_, ?_, ?_⟩
            · intro l hl
              have hne_l : l.1 ≠ x := by
                intro hEq
                have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
                dsimp only [lambdaSubTD] at hl; rw [hlx, hrx_ch] at hl; exact Finset.singleton_ne_empty _ hl
              let ly : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨l.1, hmem_y l hne_l⟩
              have hly_leaf : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children ly = ∅ :=
                (hprops ly).2.2.2.1.mp (by convert hl using 1)
              simp only [ρ, hne_l, ↓reduceDIte]
              have h1 := ((hprops ly).2.2.2.2 hly_leaf (ρy ly)).mpr (hρy.1 ly hly_leaf)
              convert h1 using 2
            · intro u v huv
              by_cases hux : u.1 = x
              · have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hux
                have huv' : (dpSubTree AT.tree Tpref hpref x hx).children ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = {v} := by
                  dsimp only [lambdaSubTD] at huv; rwa [hu_eq] at huv
                have hv_eq : v = ⟨y, hdp_sub_y⟩ := Finset.singleton_injective (huv'.symm.trans hrx_ch)
                rw [hu_eq, hv_eq]
                simp only [ρ, ↓reduceDIte, hne_yx, hρy_root,
                  lambdaSubTD_bAdhesion hAT hpref x hx hlam, hJ_eq]
                simpa [lambdaSubTD, hxa] using htr_x
              · have hvx : v.1 ≠ x := by
                  intro hEq
                  have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huv ▸ Finset.mem_singleton_self v)
                  dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
                let uy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, hmem_y u hux⟩
                let vy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hmem_y v hvx⟩
                have huv_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy} := by
                  have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val = {v.1} := by
                    dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                    have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by rw [huv]; simp
                    dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                  ext w; constructor
                  · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                  · intro hw; rw [Finset.mem_singleton.mp hw]
                    obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                    exact (Subtype.ext hval : w' = vy) ▸ hw'
                simp only [ρ, hux, hvx, ↓reduceDIte]
                have htr := hρy.2.1 uy vy huv_y
                rw [← (hprops uy).1, ← (hprops uy).2.1, ← (hprops vy).2.1, ← (hprops uy).2.2.1] at htr
                exact htr
            · intro u v w hne_vw huvw
              have hux : u.1 ≠ x := by
                intro hEq
                have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
                dsimp only [lambdaSubTD] at huvw; rw [hu_eq, hrx_ch] at huvw
                have hc := congrArg Finset.card huvw
                rw [Finset.card_singleton, Finset.card_pair hne_vw] at hc; omega
              have hvx : v.1 ≠ x := by
                intro hEq
                have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huvw ▸ Finset.mem_insert_self v {w})
                dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
              have hwx : w.1 ≠ x := by
                intro hEq
                have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
                dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
              let uy : {z' : V // z' ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, hmem_y u hux⟩
              let vy : {z' : V // z' ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hmem_y v hvx⟩
              let wy : {z' : V // z' ∈ dpSubNodes AT.tree Tpref y} := ⟨w.1, hmem_y w hwx⟩
              have huvw_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy, wy} := by
                have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val = {v.1, w.1} := by
                  dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                  have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1, w.1} := by rw [huvw]; simp
                  dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                ext r; constructor
                · intro hr
                  have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                  rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
                · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl
                  · have hv_in : v.1 ∈ ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val := by rw [h1']; simp
                    obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hv_in
                    exact (Subtype.ext hval : r' = vy) ▸ hr'
                  · have hw_in : w.1 ∈ ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val := by rw [h1']; simp
                    obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hw_in
                    exact (Subtype.ext hval : r' = wy) ▸ hr'
              simp only [ρ, hux, hvx, hwx, ↓reduceDIte]
              have hne_vywy : vy ≠ wy := fun h => by
                have hval : vy.1 = wy.1 := congrArg Subtype.val h
                exact hne_vw (Subtype.ext hval)
              have htr := hρy.2.2 uy vy wy hne_vywy huvw_y
              rw [← (hprops uy).1, ← (hprops uy).2.1, ← (hprops vy).2.1, ← (hprops wy).2.1, ← (hprops uy).2.2.1] at htr
              exact htr
          exact ⟨lam, hlam, ⟨ρ, hρ_run, by simp [ρ]⟩, hW_x, happ_eq.symm ▸ hs,
            by unfold lambdaDepthSub at hd ⊢; rwa [happ_eq]⟩
      · -- Subcase 2c: `AT.tree.children x = {y, z}` with `y ≠ z`!
        have hy_ch : y ∈ AT.tree.children x := by rw [h2]; simp
        have hz_ch : z ∈ AT.tree.children x := by rw [h2]; simp
        have hy_dp : y ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hxp hy_ch
        have hz_dp : z ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hxp hz_ch
        have hy_lt : AT.tree.height y < AT.tree.height x := height_lt_of_mem_children hy_ch
        have hz_lt : AT.tree.height z < AT.tree.height x := height_lt_of_mem_children hz_ch
        have hpy : AT.tree.parent y = some x := (AT.tree.mem_children_iff).mp hy_ch
        have hpz : AT.tree.parent z = some x := (AT.tree.mem_children_iff).mp hz_ch
        have hanc_xy : AT.tree.Ancestor x y := AT.tree.ancestor_of_parent hpy
        have hanc_xz : AT.tree.Ancestor x z := AT.tree.ancestor_of_parent hpz
        have hsub_disj : Disjoint (AT.tree.subtree y) (AT.tree.subtree z) := by
          rw [Finset.disjoint_left]
          intro u huy huz
          rcases AT.tree.ancestor_total ((AT.tree.mem_subtree_iff).mp huy) ((AT.tree.mem_subtree_iff).mp huz) with hyz | hzy
          · have h1 := AT.tree.depth_le_of_ancestor hyz
            have h2 := AT.tree.depth_eq_succ_of_parent hpy
            have h3 := AT.tree.depth_eq_succ_of_parent hpz
            exact hne (AT.tree.eq_of_ancestor_of_depth_eq hyz (by omega))
          · have h1 := AT.tree.depth_le_of_ancestor hzy
            have h2 := AT.tree.depth_eq_succ_of_parent hpy
            have h3 := AT.tree.depth_eq_succ_of_parent hpz
            exact hne (AT.tree.eq_of_ancestor_of_depth_eq hzy (by omega)).symm
        have happ_disj : Disjoint (appSub AT.tree Tpref y) (appSub AT.tree Tpref z) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hsub_disj
        have happ_eq : appSub AT.tree Tpref x = appSub AT.tree Tpref y ∪ appSub AT.tree Tpref z := by
          ext a; simp only [appSub, Finset.mem_union, Finset.mem_inter, RootedTree.mem_subtree_iff]
          constructor
          · rintro ⟨ha, hanc⟩
            have hne_ax : a ≠ x := fun h => hxa (h ▸ ha)
            obtain ⟨c', hc', hanc_c⟩ := AT.tree.exists_child_anc_of_strict hanc hne_ax.symm
            rw [h2, Finset.mem_insert, Finset.mem_singleton] at hc'
            rcases hc' with rfl | rfl
            · exact Or.inl ⟨ha, hanc_c⟩
            · exact Or.inr ⟨ha, hanc_c⟩
          · rintro (⟨ha, hanc⟩ | ⟨ha, hanc⟩)
            · exact ⟨ha, AT.tree.ancestor_trans hanc_xy hanc⟩
            · exact ⟨ha, AT.tree.ancestor_trans hanc_xz hanc⟩
        have hdp_sub_y : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hy_dp, (AT.tree.mem_subtree_iff).mpr hanc_xy⟩
        have hdp_sub_z : z ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hz_dp, (AT.tree.mem_subtree_iff).mpr hanc_xz⟩
        have hrx_ch : (dpSubTree AT.tree Tpref hpref x hx).children
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = {⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} := by
          have himg : ((dpSubTree AT.tree Tpref hpref x hx).children
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val = {y, z} := by
            rw [dpSubTree_children_eq hpref hx]; simp [hxa, h2]
          ext u; constructor
          · intro hu
            have : u.1 ∈ ({y, z} : Finset V) := himg ▸ Finset.mem_image_of_mem Subtype.val hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
          · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · have hy_in : y ∈ ((dpSubTree AT.tree Tpref hpref x hx).children
                  ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val := by rw [himg]; simp
              obtain ⟨w, hw, hval⟩ := Finset.mem_image.mp hy_in
              exact (Subtype.ext hval : w = ⟨y, hdp_sub_y⟩) ▸ hw
            · have hz_in : z ∈ ((dpSubTree AT.tree Tpref hpref x hx).children
                  ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val := by rw [himg]; simp
              obtain ⟨w, hw, hval⟩ := Finset.mem_image.mp hz_in
              exact (Subtype.ext hval : w = ⟨z, hdp_sub_z⟩) ▸ hw
        have hadh_x_sub_bag_x : AT.adhesion x ⊆ AT.bag x := by
          unfold RootedTD.adhesion; cases AT.tree.parent x <;> simp [Finset.inter_subset_left]
        rw [zetaDP_two_children c k ℓ AT hbin Tpref repMap hxa hne h2 q W]
        constructor
        · rintro s d ⟨lam, hlam, ⟨ρ, hρ, hρx⟩, hW, hs, hd⟩
          have hlam_y : IsLambdaOn c AT hAT (appSub AT.tree Tpref y) lam := fun a ha =>
            hlam a (happ_eq ▸ Finset.mem_union_left _ ha)
          have hlam_z : IsLambdaOn c AT hAT (appSub AT.tree Tpref z) lam := fun a ha =>
            hlam a (happ_eq ▸ Finset.mem_union_right _ ha)
          have htr_y := (bkAutomaton_isRun_sub_transfer hAT hpref hx hy_dp hanc_xy hlam hlam_y (fun _ _ => rfl)).1 ρ hρ
          have htr_z := (bkAutomaton_isRun_sub_transfer hAT hpref hx hz_dp hanc_xz hlam hlam_z (fun _ _ => rfl)).1 ρ hρ
          set qy := ρ ⟨y, hdp_sub_y⟩
          set qz := ρ ⟨z, hdp_sub_z⟩
          set Wy := lambdaBndEdges AT Tpref y lam
          set Wz := lambdaBndEdges AT Tpref z lam
          set sy := lambdaSize AT (appSub AT.tree Tpref y) lam
          set sz := lambdaSize AT (appSub AT.tree Tpref z) lam
          set dy := lambdaDepthSub AT Tpref y lam
          set dz := lambdaDepthSub AT Tpref z lam
          have hs_eq : sy + sz = s := by
            rw [← hs]; unfold sy sz lambdaSize; rw [happ_eq, Finset.sum_union happ_disj]
          have hd_eq : dy + dz = d := by
            rw [← hd]; unfold dy dz lambdaDepthSub; rw [happ_eq, Finset.sum_union happ_disj]
          have hle_y : zetaDP c k ℓ AT hbin Tpref repMap y qy Wy ≤ dpVal sy dy :=
            (ih y (by omega) hy_dp qy Wy).1 sy dy ⟨lam, hlam_y, ⟨_, htr_y, rfl⟩, rfl, rfl, rfl⟩
          have hle_z : zetaDP c k ℓ AT hbin Tpref repMap z qz Wz ≤ dpVal sz dz :=
            (ih z (by omega) hz_dp qz Wz).1 sz dz ⟨lam, hlam_z, ⟨_, htr_z, rfl⟩, rfl, rfl, rfl⟩
          have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) = Wy ∪ Wz := by
            rw [happ_eq, Finset.union_biUnion, Finset.union_inter_distrib_right,
                lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hy_ch hlam_y,
                lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hz_ch hlam_z]
          have hW_eq : (Wy ∪ Wz) ∩ pairFinset (AT.adhesion x) = W := by
            rw [← hW, ← hE_bag, Finset.inter_assoc,
                Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
          have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
              AT.edges x ∪ ((Wy ∪ Wz) \ pairFinset (AT.adhesion x)) := by
            dsimp only [lambdaSubTD]; simp only [hxa, ↓reduceIte]
            congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
          have htr_x : BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) (AT.adhesion z)
              (AT.edges x ∪ ((Wy ∪ Wz) \ pairFinset (AT.adhesion x))) qy (some qz) q := by
            have h := hρ.2.2 ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
              ⟨y, hdp_sub_y⟩ ⟨z, hdp_sub_z⟩ (fun h => hne (congrArg Subtype.val h)) hrx_ch
            rw [hρx, lambdaSubTD_bAdhesion hAT hpref x hx hlam, lambdaSubTD_bAdhesion hAT hpref x hx hlam,
                lambdaSubTD_bAdhesion hAT hpref x hx hlam, hJ_eq] at h
            rcases h with h | h
            · simpa [lambdaSubTD, hxa] using h
            · exact (bkAutomaton_isSymmetric (2 * k + 1) (c + ℓ) _ _ _ _ _ _ _ _).mpr (by simpa [lambdaSubTD, hxa] using h)
          have hmem_filt : ((qy, Wy), (qz, Wz)) ∈
              (((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
                (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p =>
                (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
                BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) (AT.adhesion z)
                  (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
                  p.1.1 (some p.2.1) q) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
               Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩,
              hW_eq, htr_x⟩
          have hinf := Finset.inf_le (f := fun p : (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) ×
                (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) =>
              dpAdd (zetaDP c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2)
                (zetaDP c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2)) hmem_filt
          exact (hinf.trans (dpAdd_mono hle_y hle_z)).trans_eq (by rw [dpAdd_dpVal, hs_eq, hd_eq])
        · intro s d heq
          let S := ((Finset.univ.product (pairFinset (AT.adhesion y)).powerset).product
            (Finset.univ.product (pairFinset (AT.adhesion z)).powerset)).filter fun p =>
            (p.1.2 ∪ p.2.2) ∩ pairFinset (AT.adhesion x) = W ∧
            BKA.trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) (AT.adhesion z)
              (AT.edges x ∪ ((p.1.2 ∪ p.2.2) \ pairFinset (AT.adhesion x)))
              p.1.1 (some p.2.1) q
          let f : (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) ×
                (BKState (2 * k + 1) (c + ℓ) × Finset (Sym2 ℕ)) → DPVal :=
            fun p => dpAdd (zetaDP c k ℓ AT hbin Tpref repMap y p.1.1 p.1.2)
              (zetaDP c k ℓ AT hbin Tpref repMap z p.2.1 p.2.2)
          have hne_top : S.inf f ≠ (⊤ : DPVal) := by
            change _ ≠ (⊤ : DPVal)
            rw [heq]; exact WithTop.coe_ne_top
          obtain ⟨⟨⟨qy, Wy⟩, ⟨qz, Wz⟩⟩, hp_filt, hp_val⟩ := exists_mem_eq_inf_of_ne_top S f hne_top
          obtain ⟨_, hW_eq, htr_x⟩ := Finset.mem_filter.mp hp_filt
          have hadd_eq : dpAdd (zetaDP c k ℓ AT hbin Tpref repMap y qy Wy)
              (zetaDP c k ℓ AT hbin Tpref repMap z qz Wz) = dpVal s d := hp_val.trans heq
          -- Unpack finite values of `zetaDP y` and `zetaDP z`!
          cases hy_val : zetaDP c k ℓ AT hbin Tpref repMap y qy Wy with
          | none => rw [hy_val] at hadd_eq; change dpAdd ⊤ _ = _ at hadd_eq; rw [dpAdd_top_left] at hadd_eq; exact absurd hadd_eq WithTop.top_ne_coe
          | some py =>
            cases hz_val : zetaDP c k ℓ AT hbin Tpref repMap z qz Wz with
            | none => rw [hz_val] at hadd_eq; change dpAdd _ ⊤ = _ at hadd_eq; rw [dpAdd_top_right] at hadd_eq; exact absurd hadd_eq WithTop.top_ne_coe
            | some pz =>
              rw [hy_val, hz_val] at hadd_eq
              obtain ⟨hs_sum, hd_sum⟩ := dpVal_inj hadd_eq
              obtain ⟨lam_y, hlam_y, ⟨ρy, hρy, hρy_root⟩, hWy, hsy, hdy⟩ :=
                (ih y (by omega) hy_dp qy Wy).2 (ofLex py).1 (ofLex py).2 hy_val
              obtain ⟨lam_z, hlam_z, ⟨ρz, hρz, hρz_root⟩, hWz, hsz, hdz⟩ :=
                (ih z (by omega) hz_dp qz Wz).2 (ofLex pz).1 (ofLex pz).2 hz_val
              let lam : V → ℕ × FinGraph := fun a =>
                if a ∈ appSub AT.tree Tpref y then lam_y a else lam_z a
              have hagree_y : ∀ a ∈ appSub AT.tree Tpref y, lam a = lam_y a := fun a ha => by simp [lam, ha]
              have hagree_z : ∀ a ∈ appSub AT.tree Tpref z, lam a = lam_z a := fun a ha => by
                simp [lam, Finset.disjoint_right.mp happ_disj ha]
              have hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
                intro a ha
                rcases Finset.mem_union.mp (happ_eq ▸ ha) with hay | haz
                · rw [hagree_y a hay]; exact hlam_y a hay
                · rw [hagree_z a haz]; exact hlam_z a haz
              have hlam_y' : IsLambdaOn c AT hAT (appSub AT.tree Tpref y) lam := fun a ha =>
                hlam a (happ_eq ▸ Finset.mem_union_left _ ha)
              have hlam_z' : IsLambdaOn c AT hAT (appSub AT.tree Tpref z) lam := fun a ha =>
                hlam a (happ_eq ▸ Finset.mem_union_right _ ha)
              have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) = Wy ∪ Wz := by
                rw [happ_eq, Finset.union_biUnion, Finset.union_inter_distrib_right,
                    lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hy_ch hlam_y',
                    lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hxp hz_ch hlam_z']
                congr 1
                · rw [← hWy]; unfold lambdaBndEdges; congr 1
                  exact Finset.biUnion_congr rfl fun a ha => by rw [hagree_y a ha]
                · rw [← hWz]; unfold lambdaBndEdges; congr 1
                  exact Finset.biUnion_congr rfl fun a ha => by rw [hagree_z a ha]
              have hW_x : lambdaBndEdges AT Tpref x lam = W := by
                rw [← hW_eq, ← hE_bag, Finset.inter_assoc,
                    Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
              have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
                  ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
                  AT.edges x ∪ ((Wy ∪ Wz) \ pairFinset (AT.adhesion x)) := by
                dsimp only [lambdaSubTD]; simp only [hxa, ↓reduceIte]
                congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
              have hmem_yz : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u.1 ≠ x →
                  u.1 ∈ dpSubNodes AT.tree Tpref y ∨ u.1 ∈ dpSubNodes AT.tree Tpref z := by
                intro u hne_u
                obtain ⟨c', hc', hanc_c⟩ := AT.tree.exists_child_anc_of_strict
                  ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) hne_u.symm
                rw [h2, Finset.mem_insert, Finset.mem_singleton] at hc'
                rcases hc' with rfl | rfl
                · exact Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hanc_c⟩)
                · exact Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hanc_c⟩)
              let ρ : {w : V // w ∈ dpSubNodes AT.tree Tpref x} → BKState (2 * k + 1) (c + ℓ) :=
                fun u =>
                  if h : u.1 = x then q
                  else if hyu : u.1 ∈ dpSubNodes AT.tree Tpref y then ρy ⟨u.1, hyu⟩
                  else ρz ⟨u.1, (hmem_yz u h).resolve_left hyu⟩
              have hprops_y := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hy_dp hanc_xy hlam hlam_y hagree_y).2
              have hprops_z := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hz_dp hanc_xz hlam hlam_z hagree_z).2
              have hne_yx : y ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpy; rw [h] at this; omega
              have hne_zx : z ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpz; rw [h] at this; omega
              have hz_not_y : z ∉ dpSubNodes AT.tree Tpref y := fun h =>
                Finset.disjoint_right.mp hsub_disj (AT.tree.self_mem_subtree z) (Finset.mem_inter.mp h).2
              have hchild_in_y : ∀ {u v : {w : V // w ∈ dpSubNodes AT.tree Tpref x}},
                  v ∈ (dpSubTree AT.tree Tpref hpref x hx).children u →
                  u.1 ∈ dpSubNodes AT.tree Tpref y → v.1 ∈ dpSubNodes AT.tree Tpref y := by
                intro u v hv hu
                have hpar := (dpSubTree_parent_eq_some hpref hx (((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp hv)).2
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp v.2).1,
                  (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans
                    ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hu).2)
                    (AT.tree.ancestor_of_parent hpar))⟩
              have hchild_in_z : ∀ {u v : {w : V // w ∈ dpSubNodes AT.tree Tpref x}},
                  v ∈ (dpSubTree AT.tree Tpref hpref x hx).children u →
                  u.1 ∈ dpSubNodes AT.tree Tpref z → v.1 ∈ dpSubNodes AT.tree Tpref z := by
                intro u v hv hu
                have hpar := (dpSubTree_parent_eq_some hpref hx (((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp hv)).2
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp v.2).1,
                  (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans
                    ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hu).2)
                    (AT.tree.ancestor_of_parent hpar))⟩
              have hρ_run : BKA.IsRun (lambdaSubTD AT Tpref hpref x hx lam)
                  (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam) ρ := by
                refine ⟨?_, ?_, ?_⟩
                · intro l hl
                  have hne_l : l.1 ≠ x := by
                    intro hEq
                    have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
                    dsimp only [lambdaSubTD] at hl; rw [hlx, hrx_ch] at hl; exact Finset.insert_ne_empty _ _ hl
                  by_cases hly : l.1 ∈ dpSubNodes AT.tree Tpref y
                  · let ly : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨l.1, hly⟩
                    have hly_leaf : (lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children ly = ∅ :=
                      (hprops_y ly).2.2.2.1.mp (by convert hl using 1)
                    simp only [ρ, hne_l, hly, ↓reduceDIte]
                    have h1 := ((hprops_y ly).2.2.2.2 hly_leaf (ρy ly)).mpr (hρy.1 ly hly_leaf)
                    convert h1 using 2
                  · have hlz : l.1 ∈ dpSubNodes AT.tree Tpref z := (hmem_yz l hne_l).resolve_left hly
                    let lz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨l.1, hlz⟩
                    have hlz_leaf : (lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children lz = ∅ :=
                      (hprops_z lz).2.2.2.1.mp (by convert hl using 1)
                    simp only [ρ, hne_l, hly, ↓reduceDIte]
                    have h1 := ((hprops_z lz).2.2.2.2 hlz_leaf (ρz lz)).mpr (hρz.1 lz hlz_leaf)
                    convert h1 using 2
                · intro u v huv
                  have hux : u.1 ≠ x := by
                    intro hEq
                    have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
                    dsimp only [lambdaSubTD] at huv; rw [hu_eq, hrx_ch] at huv
                    have hc := congrArg Finset.card huv
                    have hne_yz_sub : (⟨y, hdp_sub_y⟩ : {w : V // w ∈ dpSubNodes AT.tree Tpref x}) ≠ ⟨z, hdp_sub_z⟩ :=
                      fun h => hne (congrArg Subtype.val h)
                    rw [Finset.card_pair hne_yz_sub, Finset.card_singleton] at hc; omega
                  have hvx : v.1 ≠ x := by
                    intro hEq
                    have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huv ▸ Finset.mem_singleton_self v)
                    dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
                  by_cases huy : u.1 ∈ dpSubNodes AT.tree Tpref y
                  · have hvy : v.1 ∈ dpSubNodes AT.tree Tpref y := hchild_in_y (huv ▸ Finset.mem_singleton_self v) huy
                    let uy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, huy⟩
                    let vy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hvy⟩
                    have huv_y : (lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy = {vy} := by
                      have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy).image Subtype.val = {v.1} := by
                        dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                        have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by rw [huv]; simp
                        dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                      ext w; constructor
                      · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                      · intro hw; rw [Finset.mem_singleton.mp hw]
                        obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                        exact (Subtype.ext hval : w' = vy) ▸ hw'
                    simp only [ρ, hux, hvx, huy, hvy, ↓reduceDIte]
                    have htr := hρy.2.1 uy vy huv_y
                    rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y uy).2.2.1] at htr
                    exact htr
                  · have huz : u.1 ∈ dpSubNodes AT.tree Tpref z := (hmem_yz u hux).resolve_left huy
                    have hvz : v.1 ∈ dpSubNodes AT.tree Tpref z := hchild_in_z (huv ▸ Finset.mem_singleton_self v) huz
                    have hvy : v.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                      Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hvz).2
                    let uz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨u.1, huz⟩
                    let vz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨v.1, hvz⟩
                    have huv_z : (lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz = {vz} := by
                      have h1' : ((lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz).image Subtype.val = {v.1} := by
                        dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hz_dp uz]
                        have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by rw [huv]; simp
                        dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                      ext w; constructor
                      · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                      · intro hw; rw [Finset.mem_singleton.mp hw]
                        obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                        exact (Subtype.ext hval : w' = vz) ▸ hw'
                    simp only [ρ, hux, hvx, huy, hvy, ↓reduceDIte]
                    have htr := hρz.2.1 uz vz huv_z
                    rw [← (hprops_z uz).1, ← (hprops_z uz).2.1, ← (hprops_z vz).2.1, ← (hprops_z uz).2.2.1] at htr
                    exact htr
                · intro u v w hne_vw huvw
                  by_cases hux : u.1 = x
                  · have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hux
                    dsimp only [lambdaSubTD] at huvw; rw [hu_eq, hrx_ch] at huvw
                    have hpair : ({v, w} : Finset _) = {⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} := huvw.symm
                    have hvw_cases : (v = ⟨y, hdp_sub_y⟩ ∧ w = ⟨z, hdp_sub_z⟩) ∨
                        (v = ⟨z, hdp_sub_z⟩ ∧ w = ⟨y, hdp_sub_y⟩) := by
                      have hv_m : v ∈ ({⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} : Finset _) := by rw [← hpair]; simp
                      have hw_m : w ∈ ({⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} : Finset _) := by rw [← hpair]; simp
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_m hw_m
                      rcases hv_m with rfl | rfl <;> rcases hw_m with rfl | rfl
                      · exact absurd rfl hne_vw
                      · exact Or.inl ⟨rfl, rfl⟩
                      · exact Or.inr ⟨rfl, rfl⟩
                      · exact absurd rfl hne_vw
                    rcases hvw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · left
                      rw [hu_eq]
                      have hy_in_y : y ∈ dpSubNodes AT.tree Tpref y := Finset.mem_inter.mpr ⟨hy_dp, AT.tree.self_mem_subtree y⟩
                      simp only [ρ, ↓reduceDIte, hne_yx, hne_zx, hy_in_y, hz_not_y, hρy_root, hρz_root,
                        lambdaSubTD_bAdhesion hAT hpref x hx hlam, hJ_eq]
                      simpa [lambdaSubTD, hxa] using htr_x
                    · right
                      rw [hu_eq]
                      have hy_in_y : y ∈ dpSubNodes AT.tree Tpref y := Finset.mem_inter.mpr ⟨hy_dp, AT.tree.self_mem_subtree y⟩
                      simp only [ρ, ↓reduceDIte, hne_yx, hne_zx, hy_in_y, hz_not_y, hρy_root, hρz_root,
                        lambdaSubTD_bAdhesion hAT hpref x hx hlam, hJ_eq]
                      simpa [lambdaSubTD, hxa] using htr_x
                  · have hvx : v.1 ≠ x := by
                      intro hEq
                      have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huvw ▸ Finset.mem_insert_self v {w})
                      dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
                    have hwx : w.1 ≠ x := by
                      intro hEq
                      have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
                      dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
                    by_cases huy : u.1 ∈ dpSubNodes AT.tree Tpref y
                    · have hvy : v.1 ∈ dpSubNodes AT.tree Tpref y := hchild_in_y (huvw ▸ Finset.mem_insert_self v {w}) huy
                      have hwy : w.1 ∈ dpSubNodes AT.tree Tpref y := hchild_in_y (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huy
                      let uy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, huy⟩
                      let vy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hvy⟩
                      let wy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨w.1, hwy⟩
                      have huvw_y : (lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy = {vy, wy} := by
                        have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy).image Subtype.val = {v.1, w.1} := by
                          dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                          have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1, w.1} := by rw [huvw]; simp
                          dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                        ext r; constructor
                        · intro hr
                          have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                          rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
                        · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                          rcases hr with rfl | rfl
                          · have hv_in : v.1 ∈ ((lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy).image Subtype.val := by rw [h1']; simp
                            obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hv_in
                            exact (Subtype.ext hval : r' = vy) ▸ hr'
                          · have hw_in : w.1 ∈ ((lambdaSubTD AT Tpref hpref y hy_dp lam_y).tree.children uy).image Subtype.val := by rw [h1']; simp
                            obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hw_in
                            exact (Subtype.ext hval : r' = wy) ▸ hr'
                      simp only [ρ, hux, hvx, hwx, huy, hvy, hwy, ↓reduceDIte]
                      have hne_vywy : vy ≠ wy := fun h => by
                        have hval : vy.1 = wy.1 := congrArg Subtype.val h; exact hne_vw (Subtype.ext hval)
                      have htr := hρy.2.2 uy vy wy hne_vywy huvw_y
                      rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y wy).2.1, ← (hprops_y uy).2.2.1] at htr
                      exact htr
                    · have huz : u.1 ∈ dpSubNodes AT.tree Tpref z := (hmem_yz u hux).resolve_left huy
                      have hvz : v.1 ∈ dpSubNodes AT.tree Tpref z := hchild_in_z (huvw ▸ Finset.mem_insert_self v {w}) huz
                      have hwz : w.1 ∈ dpSubNodes AT.tree Tpref z := hchild_in_z (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huz
                      have hvy : v.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                        Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hvz).2
                      have hwy : w.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                        Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hwz).2
                      let uz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨u.1, huz⟩
                      let vz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨v.1, hvz⟩
                      let wz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨w.1, hwz⟩
                      have huvw_z : (lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz = {vz, wz} := by
                        have h1' : ((lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz).image Subtype.val = {v.1, w.1} := by
                          dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hz_dp uz]
                          have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1, w.1} := by rw [huvw]; simp
                          dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                        ext r; constructor
                        · intro hr
                          have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                          rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
                        · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                          rcases hr with rfl | rfl
                          · have hv_in : v.1 ∈ ((lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz).image Subtype.val := by rw [h1']; simp
                            obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hv_in
                            exact (Subtype.ext hval : r' = vz) ▸ hr'
                          · have hw_in : w.1 ∈ ((lambdaSubTD AT Tpref hpref z hz_dp lam_z).tree.children uz).image Subtype.val := by rw [h1']; simp
                            obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp hw_in
                            exact (Subtype.ext hval : r' = wz) ▸ hr'
                      simp only [ρ, hux, hvx, hwx, huy, hvy, hwy, ↓reduceDIte]
                      have hne_vzwz : vz ≠ wz := fun h => by
                        have hval : vz.1 = wz.1 := congrArg Subtype.val h; exact hne_vw (Subtype.ext hval)
                      have htr := hρz.2.2 uz vz wz hne_vzwz huvw_z
                      rw [← (hprops_z uz).1, ← (hprops_z uz).2.1, ← (hprops_z vz).2.1, ← (hprops_z wz).2.1, ← (hprops_z uz).2.2.1] at htr
                      exact htr
              refine ⟨lam, hlam, ⟨ρ, hρ_run, by simp [ρ]⟩, hW_x, ?_, ?_⟩
              · unfold lambdaSize; rw [happ_eq, Finset.sum_union happ_disj]
                have hsum_y : ∑ a ∈ appSub AT.tree Tpref y, lambdaSizeAt AT lam a =
                    lambdaSize AT (appSub AT.tree Tpref y) lam_y :=
                  Finset.sum_congr rfl fun a ha => by unfold lambdaSizeAt; rw [hagree_y a ha]
                have hsum_z : ∑ a ∈ appSub AT.tree Tpref z, lambdaSizeAt AT lam a =
                    lambdaSize AT (appSub AT.tree Tpref z) lam_z :=
                  Finset.sum_congr rfl fun a ha => by unfold lambdaSizeAt; rw [hagree_z a ha]
                rw [hsum_y, hsum_z]
                exact (congrArg₂ (· + ·) hsy hsz).trans hs_sum
              · unfold lambdaDepthSub; rw [happ_eq, Finset.sum_union happ_disj]
                have hsum_y : ∑ a ∈ appSub AT.tree Tpref y, ((lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a) =
                    lambdaDepthSub AT Tpref y lam_y :=
                  Finset.sum_congr rfl fun a ha => by unfold lambdaSizeAt; rw [hagree_y a ha]
                have hsum_z : ∑ a ∈ appSub AT.tree Tpref z, ((lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a) =
                    lambdaDepthSub AT Tpref z lam_z :=
                  Finset.sum_congr rfl fun a ha => by unfold lambdaSizeAt; rw [hagree_z a ha]
                rw [hsum_y, hsum_z]
                exact (congrArg₂ (· + ·) hdy hdz).trans hd_sum

/-- **Root optimality of `zetaDP` (`[Dyn2023, Lemma 4.23, Step 1]`):**
Evaluating `zetaDP` at the root `AT.tree.root`, accepting BK state `emptyBKState (2k+1) (c+ℓ)`,
and empty boundary edge set `∅` using the run of `closureAutomaton c ℓ`:
1. Equals `⊤` if and only if there is NO `c`-small `k`-closure of `AT.bags Tpref`.
2. Equals `dpVal s d` if and only if there exists `lam ∈ Λ` with `tw(H^lam) ≤ 2k + 1` achieving
   `(s, d)` (and minimizing `(s, d)` lexicographically), in which case `lambdaVerts AT Tpref lam`
   is a `d_T`-minimal `c`-small `k`-closure of `AT.bags Tpref`! -/
theorem zetaDP_root_spec {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hW : AT.WidthAtMost ℓ) {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (hne : Tpref.Nonempty) :
    let repMap := (closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ)
      (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin
    let val := zetaDP c k ℓ AT hbin Tpref repMap AT.tree.root (emptyBKState (2 * k + 1) (c + ℓ)) ∅
    (val = ⊤ ↔ ∀ Y : Finset ℕ, ¬ (IsKClosure G VG k (AT.bags Tpref) Y ∧ IsCSmall AT.toRootedTD Tpref c Y)) ∧
    (∀ s d, val = dpVal s d →
      ∃ lam : V → ℕ × FinGraph,
        IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam ∧
        TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) ∧
        lambdaSize AT (AT.tree.appendices Tpref) lam = s ∧
        lambdaDepth AT Tpref lam = d ∧
        IsWeightMinimal G VG AT.toRootedTD Tpref k c
          (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) (lambdaVerts AT Tpref lam)) := by
  intro repMap val
  have hrepMap : ∀ a ∈ AT.tree.appendices Tpref,
      repMap a = reps c ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD (ofAnnotatedTD_isBoundariedTD hAT) a) :=
    fun a _ => lemma_A_4 c ℓ (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin a
  have hr_dp : AT.tree.root ∈ dpNodes AT.tree Tpref :=
    Finset.mem_union_left _ (AT.tree.root_mem_of_isPrefix_nonempty hpref hne)
  have hadh_r : AT.adhesion AT.tree.root = ∅ := by
    unfold RootedTD.adhesion; rw [AT.tree.parent_root]
  have hcorr := zetaDP_correct hAT hbin hpref hrepMap AT.tree.root hr_dp (emptyBKState (2 * k + 1) (c + ℓ)) ∅
  -- Bridge `AchievableAt` at root ↔ `IsLambdaOn ∧ TreewidthAtMost (lambdaGraph) (2k+1)` via `lemma_A_3`!
  have hach_iff : ∀ s d,
      AchievableAt AT hAT Tpref hpref AT.tree.root hr_dp (emptyBKState (2 * k + 1) (c + ℓ)) ∅ s d ↔
      ∃ lam : V → ℕ × FinGraph,
        IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam ∧
        TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) ∧
        lambdaSize AT (AT.tree.appendices Tpref) lam = s ∧
        lambdaDepth AT Tpref lam = d := by
    intro s d
    have htw_iff : ∀ (lam : V → ℕ × FinGraph)
        (hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref AT.tree.root) lam),
        (∃ ρ, (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun
            (lambdaSubTD AT Tpref hpref AT.tree.root hr_dp lam)
            (lambdaSubTD_isBoundariedTD hAT hpref AT.tree.root hr_dp hlam) ρ ∧
          ρ ⟨AT.tree.root, Finset.mem_inter.mpr ⟨hr_dp, AT.tree.self_mem_subtree AT.tree.root⟩⟩ =
            emptyBKState (2 * k + 1) (c + ℓ)) ↔
        TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) := by
      intro lam hlam
      have hacc := lemma_A_3 (2 * k + 1) (c + ℓ)
        (lambdaSubTD AT Tpref hpref AT.tree.root hr_dp lam)
        (lambdaSubTD_isBoundariedTD hAT hpref AT.tree.root hr_dp hlam)
        (dpSubTree_isBinary hpref hbin AT.tree.root hr_dp)
        (lambdaSubTD_widthAtMost hAT hW hpref AT.tree.root hr_dp hlam)
        hadh_r
      have hBG_eq_verts : (lambdaSubBG AT Tpref AT.tree.root lam
          (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam)).verts = lambdaVerts AT Tpref lam := by
        simp [lambdaSubBG, lambdaVerts, prefSub_root, appSub_root]
      have hBG_eq_G : (lambdaSubBG AT Tpref AT.tree.root lam
          (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam)).G = lambdaGraph AT Tpref lam := by
        ext u v; simp [lambdaSubBG, lambdaGraph, prefSub_root, appSub_root, hadh_r]
      rw [hBG_eq_verts, hBG_eq_G] at hacc
      exact hacc
    constructor
    · rintro ⟨lam, hlam, hrun, _, hs, hd⟩
      exact ⟨lam, appSub_root AT Tpref ▸ hlam, (htw_iff lam hlam).mp hrun,
        appSub_root AT Tpref ▸ hs, lambdaDepthSub_root AT Tpref lam ▸ hd⟩
    · rintro ⟨lam, hlam, htw, hs, hd⟩
      have hlam' : IsLambdaOn c AT hAT (appSub AT.tree Tpref AT.tree.root) lam := by
        rwa [appSub_root]
      refine ⟨lam, hlam', (htw_iff lam hlam').mpr htw, ?_, ?_, ?_⟩
      · unfold lambdaBndEdges; rw [hadh_r]; simp [pairFinset]
      · rwa [appSub_root]
      · rwa [lambdaDepthSub_root]
  have hcl7 := claim_A_7 (c := c) (k := k) hAT hpref hne
  constructor
  · constructor
    · intro htop
      apply hcl7.2
      intro lam hlam htw
      have hach := (hach_iff (lambdaSize AT (AT.tree.appendices Tpref) lam) (lambdaDepth AT Tpref lam)).mpr
        ⟨lam, hlam, htw, rfl, rfl⟩
      have hle : val ≤ dpVal (lambdaSize AT (AT.tree.appendices Tpref) lam) (lambdaDepth AT Tpref lam) :=
        hcorr.1 _ _ hach
      rw [htop] at hle
      exact absurd hle (by change ¬ (⊤ : DPVal) ≤ ((toLex (_, _) : ℕ ×ₗ ℕ) : DPVal); simp)
    · intro hno
      by_contra hne_top
      cases hval : val with
      | none => exact hne_top hval
      | some p =>
        obtain ⟨lam, hlam, htw, hs, hd⟩ := (hach_iff (ofLex p).1 (ofLex p).2).mp (hcorr.2 _ _ hval)
        have hmin : ∀ lam' : V → ℕ × FinGraph,
            IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam' →
            TreewidthAtMost (lambdaGraph AT Tpref lam') (lambdaVerts AT Tpref lam') (2 * k + 1) →
            lambdaSize AT (AT.tree.appendices Tpref) lam < lambdaSize AT (AT.tree.appendices Tpref) lam' ∨
            (lambdaSize AT (AT.tree.appendices Tpref) lam = lambdaSize AT (AT.tree.appendices Tpref) lam' ∧
              lambdaDepth AT Tpref lam ≤ lambdaDepth AT Tpref lam') := by
          intro lam' hlam' htw'
          have hle : val ≤ dpVal (lambdaSize AT (AT.tree.appendices Tpref) lam') (lambdaDepth AT Tpref lam') :=
            hcorr.1 _ _ ((hach_iff _ _).mpr ⟨lam', hlam', htw', rfl, rfl⟩)
          rw [hval] at hle
          change dpVal (ofLex p).1 (ofLex p).2 ≤ dpVal _ _ at hle
          rw [← hs, ← hd, dpVal_le_dpVal_iff] at hle
          exact hle
        have hwm := hcl7.1 lam hlam htw hmin
        exact hno (lambdaVerts AT Tpref lam) ⟨hwm.1, hwm.2.1⟩
  · intro s d hval
    obtain ⟨lam, hlam, htw, hs, hd⟩ := (hach_iff s d).mp (hcorr.2 s d hval)
    refine ⟨lam, hlam, htw, hs, hd, hcl7.1 lam hlam htw ?_⟩
    intro lam' hlam' htw'
    have hle : val ≤ dpVal (lambdaSize AT (AT.tree.appendices Tpref) lam') (lambdaDepth AT Tpref lam') :=
      hcorr.1 _ _ ((hach_iff _ _).mpr ⟨lam', hlam', htw', rfl, rfl⟩)
    rw [hval, ← hs, ← hd, dpVal_le_dpVal_iff] at hle
    exact hle

end ZetaDP

end MinorDecomp.Dyn
