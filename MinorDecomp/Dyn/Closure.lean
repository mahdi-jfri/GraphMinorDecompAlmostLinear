module

public import MinorDecomp.Dyn.AnnotatedTD
import MinorDecomp.Wram.FastArithHook

/-!
# Closures, torsos, and blockages (`[Dyn2023, Section 4]`)

This file formalizes the core combinatorial definitions and first lemmas of Section 4 ("Closures")
of Korhonen, Majewski, Nadara, Pilipczuk, and Sokołowski, *Dynamic Treewidth*
(`arXiv:2304.01744v1`, Sections 4, 4.1, 4.2, and 4.3):

* `torso G VG A`: the torso of `A ⊆ VG` in `G` (`u` and `v` are adjacent iff distinct, in `A`,
  and joined by a walk in `G[VG]` internally disjoint from `A`).
* `TreewidthAtMost G VG k`: `(G, VG)` admits a rooted tree decomposition on `Fin m` of width at
  most `k`.
* **Definition 1** (`IsKClosure`): `X ⊇ W` with `tw(torso_G(X)) ≤ 2k + 1`.
* **Lemma 4.1** (`lemma_4_1`, `lem:tw-torso-for-sum-of-bags`): if `(T, bag)` is a rooted tree
  decomposition of `(G, VG)` of width at most `k` and `S` is a nonempty lca-closed set of nodes
  of `T`, then `tw(torso_G(bags(S))) ≤ 2k + 1`.
* **Definition 2** (`IsCSmall`): `X ⊇ bags(T_pref)` with `|X ∩ cmp(t)| ≤ c` for every appendix
  `t ∈ App(T_pref)`.
* **Definitions 5–6** (`IsWeightMinimal`, `IsWeightLinked`) and **Lemma 4.9**
  (`lemma_4_9`, `lem:neighborhood-clique-lemma`): the open neighbourhood `N_G(C)` of any
  connected subset `C ⊆ VG \ X` is a clique in `torso_G(X)`.
* **Definition 7** (`IsBlockage`): component blockages and clique blockages in `T` with respect
  to `T_pref` and `X`.
* **Lemma 4.12** (`lemma_4_12`, `lem:blockage-all-internally-disjoint-paths`): every pair of
  vertices in a blockage bag is joined by a walk internally disjoint from `X`.
* **Lemma 4.13** (`lemma_4_13`, `lem:no-closure-under-blockage`): if `t` is a blockage with
  respect to `T_pref` and an `ω`-minimal `c`-small `k`-closure `X`, then `cmp(t) ∩ X = ∅`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Torsos and internally disjoint walks -/

/-- A walk `p` in `G` lies in `VG` and is internally disjoint from `A`: every vertex of `p` lies
in `VG`, and every internal vertex of `p` (other than its endpoints) avoids `A`. -/
def InternallyDisjointFrom {G : SimpleGraph ℕ} (VG A : Finset ℕ) {u v : ℕ}
    (p : G.Walk u v) : Prop :=
  (∀ w ∈ p.support, w ∈ VG) ∧ ∀ w ∈ p.support, w ∈ A → w = u ∨ w = v

/-- The torso `torso_G(A)` of a vertex subset `A ⊆ VG` in `G` (`[Dyn2023, §3]`): two distinct
vertices `u, v ∈ A` are adjacent iff there exists a walk in `G[VG]` between `u` and `v`
internally disjoint from `A`. -/
def torso (G : SimpleGraph ℕ) (VG A : Finset ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u ∈ A ∧ v ∈ A ∧ ∃ p : G.Walk u v, InternallyDisjointFrom VG A p
  symm := ⟨fun _ _ ⟨hne, hu, hv, p, hVG, hint⟩ =>
    ⟨hne.symm, hv, hu, p.reverse,
      fun w hw => hVG w (by simpa using hw),
      fun w hw hwA => (hint w (by simpa using hw) hwA).symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

lemma adj_torso_of_adj {G : SimpleGraph ℕ} {VG A : Finset ℕ} (hA : A ⊆ VG)
    {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hadj : G.Adj u v) :
    (torso G VG A).Adj u v := by
  refine ⟨G.ne_of_adj hadj, hu, hv, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
  · intro w hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hA hu
    · exact hA hv
  · intro w hw _
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    exact hw

/-- Helper: any vertex in the support of `p.append q` lies in `p.support` or `q.support`. -/
private lemma mem_support_append {α : Type*} {G : SimpleGraph α} {a b c : α}
    (p : G.Walk a b) (q : G.Walk b c) {w : α} (hw : w ∈ (p.append q).support) :
    w ∈ p.support ∨ w ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
  rcases hw with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_tail h)

/-- Open neighbourhood `N_G(C)` of `C ⊆ VG` inside `VG`. -/
noncomputable def openNeigh (G : SimpleGraph ℕ) (VG C : Finset ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun v => v ∉ C ∧ ∃ u ∈ C, G.Adj u v)
  VG.filter fun v => v ∉ C ∧ ∃ u ∈ C, G.Adj u v

/-- Closed neighbourhood `N_G[C] = C ∪ N_G(C)`. -/
noncomputable def closedNeigh (G : SimpleGraph ℕ) (VG C : Finset ℕ) : Finset ℕ :=
  C ∪ openNeigh G VG C

lemma mem_openNeigh_iff {G : SimpleGraph ℕ} {VG C : Finset ℕ} {v : ℕ} :
    v ∈ openNeigh G VG C ↔ v ∈ VG ∧ v ∉ C ∧ ∃ u ∈ C, G.Adj u v := by
  classical
  simp [openNeigh]

/-- **Lemma 4.9** (`[Dyn2023, §4.2]`, `lem:neighborhood-clique-lemma`): if `C ⊆ VG \ X` induces a
connected subgraph of `G`, then `N_G(C) ∩ X` is a clique in `torso_G(X)`. (When `C` is a connected
component of `G - X`, `N_G(C) ⊆ X`, so `N_G(C)` itself is a clique in `torso_G(X)`.) -/
theorem lemma_4_9 {G : SimpleGraph ℕ} {VG X C : Finset ℕ}
    (hCVG : C ⊆ VG) (hdisj : Disjoint C X)
    (hconn : (G.induce (C : Set ℕ)).Connected)
    {u v : ℕ} (hu : u ∈ openNeigh G VG C) (hv : v ∈ openNeigh G VG C)
    (huX : u ∈ X) (hvX : v ∈ X) (hne : u ≠ v) :
    (torso G VG X).Adj u v := by
  obtain ⟨huVG, _, a, haC, hua⟩ := mem_openNeigh_iff.mp hu
  obtain ⟨hvVG, _, b, hbC, hvb⟩ := mem_openNeigh_iff.mp hv
  obtain ⟨p⟩ := hconn.preconnected ⟨a, haC⟩ ⟨b, hbC⟩
  let q : G.Walk a b := p.map (SimpleGraph.Embedding.induce _).toHom
  let w : G.Walk u v := SimpleGraph.Walk.cons hua.symm (q.concat hvb)
  refine ⟨hne, huX, hvX, w, ?_, ?_⟩
  · intro z hz
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact huVG
    · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hCVG (RootedTD.mem_pred_of_mem_support_induce p hz)
      · exact hvVG
  · intro z hz hzX
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact absurd hzX (Finset.disjoint_left.mp hdisj
          (RootedTD.mem_pred_of_mem_support_induce p hz))
      · exact Or.inr rfl

/-! ## Treewidth, `k`-closures, `c`-smallness, and `ω`-minimality -/

/-- `(G, VG)` has treewidth at most `k`: there exists a rooted tree decomposition on `Fin m` of
`(G, VG)` of width at most `k`. -/
def TreewidthAtMost (G : SimpleGraph ℕ) (VG : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (D : RootedTD (Fin m)), D.IsRootedTD G VG ∧ D.WidthAtMost k

/-- Reindexing a `RootedTD V` along an equivalence `e : V ≃ V'` preserves validity and width. -/
def RootedTD.reindex {V V' : Type*} (D : RootedTD V) (e : V ≃ V') : RootedTD V' where
  tree := {
    root := e D.tree.root
    parent := fun v' => (D.tree.parent (e.symm v')).map e
    parent_root := by simp [D.tree.parent_root]
    reaches_root := by
      intro v'
      obtain ⟨k, hk⟩ := D.tree.reaches_root (e.symm v')
      refine ⟨k, ?_⟩
      have hstep : ∀ n (o : Option V),
          (parentStep (fun x => (D.tree.parent (e.symm x)).map e))^[n] (o.map e) =
            (D.tree.step^[n] o).map e := by
        intro n
        induction n with
        | zero => intro o; rfl
        | succ n ih =>
          intro o
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          have h1 : parentStep (fun x => (D.tree.parent (e.symm x)).map e) (o.map e) =
              (D.tree.step o).map e := by
            cases o with
            | none => rfl
            | some x => simp [parentStep, RootedTree.step]
          rw [h1, ih]
      have h1 := hstep k (some (e.symm v'))
      simp only [Option.map_some, Equiv.apply_symm_apply] at h1
      rw [h1]
      change (D.tree.step^[k] (some (e.symm v'))).map e = some (e D.tree.root)
      rw [show D.tree.step^[k] (some (e.symm v')) = some D.tree.root from hk]
      rfl
  }
  bag := fun v' => D.bag (e.symm v')

lemma RootedTD.reindex_isRootedTD {V V' : Type*} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (e : V ≃ V') :
    (D.reindex e).IsRootedTD G VG := by
  refine ⟨fun t => hD.1 (e.symm t), fun v hv => ?_, fun u hu v hv hadj => ?_, fun v hv => ?_⟩
  · obtain ⟨t, ht⟩ := hD.2.1 v hv
    exact ⟨e t, by simpa [reindex] using ht⟩
  · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u hu v hv hadj
    exact ⟨e t, by simpa [reindex] using hut, by simpa [reindex] using hvt⟩
  · have hconn := hD.2.2.2 v hv
    have hmap : ∀ {x y : {t : V // v ∈ D.bag t}},
        (D.tree.toSimpleGraph.induce {t : V | v ∈ D.bag t}).Adj x y →
        ((D.reindex e).tree.toSimpleGraph.induce {t : V' | v ∈ (D.reindex e).bag t}).Adj
          ⟨e x.1, by simpa [reindex] using x.2⟩ ⟨e y.1, by simpa [reindex] using y.2⟩ := by
      intro x y hxy
      rcases hxy with h | h
      · left
        change (D.tree.parent (e.symm (e x.1))).map e = some (e y.1)
        rw [Equiv.symm_apply_apply]
        exact congrArg (Option.map e) h
      · right
        change (D.tree.parent (e.symm (e y.1))).map e = some (e x.1)
        rw [Equiv.symm_apply_apply]
        exact congrArg (Option.map e) h
    have hreach : ∀ {x y : {t : V // v ∈ D.bag t}},
        (D.tree.toSimpleGraph.induce {t : V | v ∈ D.bag t}).Walk x y →
        ((D.reindex e).tree.toSimpleGraph.induce {t : V' | v ∈ (D.reindex e).bag t}).Reachable
          ⟨e x.1, by simpa [reindex] using x.2⟩ ⟨e y.1, by simpa [reindex] using y.2⟩ := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab q ih => exact (hmap hab).reachable.trans ih
    obtain ⟨⟨t₀, ht₀⟩⟩ := hconn.nonempty
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨e t₀, by simpa [reindex] using ht₀⟩⟩ }
    obtain ⟨p⟩ := hconn.preconnected ⟨e.symm x.1, x.2⟩ ⟨e.symm y.1, y.2⟩
    have hr := hreach p
    have hx : (⟨e (e.symm x.1), by simpa [reindex] using x.2⟩ :
        {t : V' // v ∈ (D.reindex e).bag t}) = x := Subtype.ext (e.apply_symm_apply x.1)
    have hy : (⟨e (e.symm y.1), by simpa [reindex] using y.2⟩ :
        {t : V' // v ∈ (D.reindex e).bag t}) = y := Subtype.ext (e.apply_symm_apply y.1)
    rwa [hx, hy] at hr

lemma RootedTD.reindex_widthAtMost {V V' : Type*} {D : RootedTD V} {k : ℕ}
    (hw : D.WidthAtMost k) (e : V ≃ V') : (D.reindex e).WidthAtMost k :=
  fun t => hw (e.symm t)

lemma treewidthAtMost_of_rootedTD {V : Type*} [Fintype V] {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {k : ℕ} (hw : D.WidthAtMost k) :
    TreewidthAtMost G VG k :=
  ⟨Fintype.card V, D.reindex (Fintype.equivFin V), D.reindex_isRootedTD hD _,
    D.reindex_widthAtMost hw _⟩

/-- Restricting a tree decomposition to a subgraph `H' ≤ H` on a subset `X' ⊆ X` preserves
treewidth bounds (intersect every bag with `X'`). -/
lemma treewidthAtMost_subgraph {H H' : SimpleGraph ℕ} {X X' : Finset ℕ} {k : ℕ}
    (hX : X' ⊆ X) (hsub : ∀ u ∈ X', ∀ v ∈ X', H'.Adj u v → H.Adj u v)
    (htw : TreewidthAtMost H X k) :
    TreewidthAtMost H' X' k := by
  rcases htw with ⟨m, D, hD, hw⟩
  let D' : RootedTD (Fin m) := ⟨D.tree, fun t => D.bag t ∩ X'⟩
  refine ⟨m, D', ?_, ?_⟩
  · refine ⟨fun t => Finset.inter_subset_right, fun v hv => ?_, fun u hu v hv hadj => ?_,
      fun v hv => ?_⟩
    · obtain ⟨t, ht⟩ := hD.2.1 v (hX hv)
      exact ⟨t, Finset.mem_inter.mpr ⟨ht, hv⟩⟩
    · obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u (hX hu) v (hX hv) (hsub u hu v hv hadj)
      exact ⟨t, Finset.mem_inter.mpr ⟨hut, hu⟩, Finset.mem_inter.mpr ⟨hvt, hv⟩⟩
    · have heq : ({t : Fin m | v ∈ D'.bag t} : Set (Fin m)) = {t : Fin m | v ∈ D.bag t} := by
        ext t; simp [D', hv]
      rw [heq]
      exact hD.2.2.2 v (hX hv)
  · intro t
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hw t)

/-- **Definition 1** (`[Dyn2023, §4]`): `X` is a `k`-closure of `W` in `(G, VG)` if `W ⊆ X ⊆ VG`
and `tw(torso_G(X)) ≤ 2k + 1`. -/
def IsKClosure (G : SimpleGraph ℕ) (VG : Finset ℕ) (k : ℕ) (W X : Finset ℕ) : Prop :=
  W ⊆ X ∧ X ⊆ VG ∧ TreewidthAtMost (torso G VG X) X (2 * k + 1)

/-- **Definition 2** (`[Dyn2023, §4.1]`): `X` is `c`-small with respect to `(T, bag)` and prefix
`T_pref` if `bags(T_pref) ⊆ X` and `|X ∩ cmp(t)| ≤ c` for every appendix `t ∈ App(T_pref)`. -/
def IsCSmall {V : Type*} [Fintype V] [DecidableEq V]
    (D : RootedTD V) (W : Finset V) (c : ℕ) (X : Finset ℕ) : Prop :=
  D.bags W ⊆ X ∧ ∀ t ∈ D.tree.appendices W, (X ∩ D.component t).card ≤ c

/-- **Definition 5** (`[Dyn2023, §4.2]`): `X` is an `ω`-minimal `c`-small `k`-closure of
`bags(T_pref)` if `X` is a `c`-small `k`-closure of `bags(T_pref)` minimizing `(|X|, ω(X))`
lexicographically. -/
def IsWeightMinimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V) (W : Finset V)
    (k c : ℕ) (ω : ℕ → ℤ) (X : Finset ℕ) : Prop :=
  IsKClosure G VG k (D.bags W) X ∧ IsCSmall D W c X ∧
  ∀ X' : Finset ℕ, IsKClosure G VG k (D.bags W) X' → IsCSmall D W c X' →
    X.card < X'.card ∨ (X.card = X'.card ∧ ∑ v ∈ X, ω v ≤ ∑ v ∈ X', ω v)

/-- **Definition 6** (`[Dyn2023, §4.2]`): `A` is `ω`-linked into `B` in `(G, VG)` if every
`(A, B)`-separator `S ⊆ VG` satisfies `|S| > |A|` or (`|S| = |A|` and `ω(S) ≥ ω(A)`). -/
def IsWeightLinked (G : SimpleGraph ℕ) (VG : Finset ℕ) (ω : ℕ → ℤ) (A B : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ VG →
    (∀ u ∈ A, ∀ v ∈ B, ∀ p : G.Walk u v, (∀ w ∈ p.support, w ∈ VG) →
      ∃ w ∈ p.support, w ∈ S) →
    A.card < S.card ∨ (A.card = S.card ∧ ∑ v ∈ A, ω v ≤ ∑ v ∈ S, ω v)

/-! ## Separation along walks and Lemma 4.1 (`lem:tw-torso-for-sum-of-bags`) -/

section WalkSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any walk in `G[VG]` starting in `cmp(t)` and ending outside `cmp(t)` must meet `adh(t)`. -/
lemma walk_meets_adhesion_of_mem_component_and_out {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (t : V)
    {a b : ℕ} (q : G.Walk a b) (hqVG : ∀ w ∈ q.support, w ∈ VG)
    (ha : a ∈ D.component t) (hb : b ∉ D.component t) :
    ∃ w ∈ q.support, w ∈ D.adhesion t := by
  induction q with
  | nil => exact absurd ha hb
  | @cons x y z hxy q' ih =>
    by_cases hy : y ∈ D.component t
    · obtain ⟨w, hw, hwadh⟩ := ih (fun w hw => hqVG w (List.mem_cons_of_mem x hw)) hy hb
      exact ⟨w, List.mem_cons_of_mem x hw, hwadh⟩
    · have hyVG : y ∈ VG := hqVG y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support _))
      by_cases hyadh : y ∈ D.adhesion t
      · exact ⟨y, List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support _), hyadh⟩
      · exfalso
        have hyout : y ∈ VG \ (D.component t ∪ D.adhesion t) :=
          Finset.mem_sdiff.mpr ⟨hyVG, fun h => by
            rcases Finset.mem_union.mp h with h | h
            · exact hy h
            · exact hyadh h⟩
        exact D.component_separation hD t x ha y hyout hxy

/-- Any walk in `G[VG]` between `a ∈ bag(ta)` and `b ∈ bag(tb)` meets `bag(z)` whenever `z` is
an ancestor of `ta` and not of `tb`. -/
lemma walk_meets_bag_of_subtree_and_out {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {z ta tb : V}
    {a b : ℕ} (q : G.Walk a b) (hqVG : ∀ w ∈ q.support, w ∈ VG)
    (ha : a ∈ D.bag ta) (hb : b ∈ D.bag tb)
    (hza : D.tree.Ancestor z ta) (hzb : ¬ D.tree.Ancestor z tb) :
    ∃ w ∈ q.support, w ∈ D.bag z := by
  by_cases ha_adh : a ∈ D.adhesion z
  · exact ⟨a, SimpleGraph.Walk.start_mem_support _, D.adhesion_subset_bag z ha_adh⟩
  · have ha_cmp : a ∈ D.component z :=
      (D.mem_component_iff).mpr ⟨⟨ta, hza, ha⟩, ha_adh⟩
    have hb_not : b ∉ D.component z := fun hbc => hzb (D.ancestor_of_mem_component hD hbc hb)
    obtain ⟨w, hw, hwadh⟩ := walk_meets_adhesion_of_mem_component_and_out hD z q hqVG ha_cmp hb_not
    exact ⟨w, hw, D.adhesion_subset_bag z hwadh⟩

/-- Any walk in `G[VG]` between `a ∈ bag(ta)` and `b ∈ bag(tb)` meets `bag(lca(ta, tb))`. -/
lemma walk_meets_bag_lca {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {ta tb : V}
    {a b : ℕ} (q : G.Walk a b) (hqVG : ∀ w ∈ q.support, w ∈ VG)
    (ha : a ∈ D.bag ta) (hb : b ∈ D.bag tb) :
    ∃ w ∈ q.support, w ∈ D.bag (D.tree.lca ta tb) := by
  set z := D.tree.lca ta tb with hz_def
  by_cases hza : z = ta
  · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hza ▸ ha⟩
  · rcases D.tree.lca_ancestor_left ta tb with ⟨k, hk⟩
    cases k with
    | zero => exact absurd (Option.some.inj hk).symm hza
    | succ m =>
      cases hc : D.tree.step^[m] (some ta) with
      | none => rw [Function.iterate_succ_apply', hc, RootedTree.step_none] at hk; cases hk
      | some c =>
        rw [Function.iterate_succ_apply', hc] at hk
        have hcz : D.tree.parent c = some z := hk
        have hca : D.tree.Ancestor c ta := ⟨m, hc⟩
        have hcb : ¬ D.tree.Ancestor c tb := by
          intro hcb
          have hc_lca : D.tree.Ancestor c z := (D.tree.ancestor_lca_iff).mpr ⟨hca, hcb⟩
          have hd1 := D.tree.depth_le_of_ancestor hc_lca
          have hd2 := D.tree.depth_eq_succ_of_parent hcz
          omega
        by_cases ha_adh : a ∈ D.adhesion c
        · exact ⟨a, SimpleGraph.Walk.start_mem_support _, D.adhesion_subset_parent_bag hcz ha_adh⟩
        · have ha_cmp : a ∈ D.component c :=
            (D.mem_component_iff).mpr ⟨⟨ta, hca, ha⟩, ha_adh⟩
          have hb_not : b ∉ D.component c := fun hbc => hcb (D.ancestor_of_mem_component hD hbc hb)
          obtain ⟨w, hw, hwadh⟩ :=
            walk_meets_adhesion_of_mem_component_and_out hD c q hqVG ha_cmp hb_not
          exact ⟨w, hw, D.adhesion_subset_parent_bag hcz hwadh⟩

end WalkSeparation

section Lemma4_1

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Helper: in a nonempty lca-closed set `S`, the minimum-depth element of `S` is an ancestor of
every element of `S`. -/
private lemma exists_root_of_isLcaClosed (T : RootedTree V) {S : Finset V}
    (hne : S.Nonempty) (hlca : T.IsLcaClosed S) :
    ∃ r ∈ S, ∀ t ∈ S, T.Ancestor r t := by
  obtain ⟨r, hrS, hrmin⟩ := Finset.exists_min_image S T.depth hne
  refine ⟨r, hrS, fun t htS => ?_⟩
  have hcS : T.lca r t ∈ S := hlca r hrS t htS
  have hd1 : T.depth r ≤ T.depth (T.lca r t) := hrmin (T.lca r t) hcS
  have hd2 : T.depth (T.lca r t) ≤ T.depth r := T.depth_le_of_ancestor (T.lca_ancestor_left r t)
  have heq : T.lca r t = r := T.eq_of_ancestor_of_depth_eq (T.lca_ancestor_left r t) (by omega)
  exact heq ▸ T.lca_ancestor_right r t

/-- Helper: strict ancestors of `t` inside `S`. -/
private noncomputable def strictAncIn (T : RootedTree V) (S : Finset V) (t : V) : Finset V :=
  letI := Classical.decPred (fun a => a ≠ t ∧ T.Ancestor a t)
  S.filter fun a => a ≠ t ∧ T.Ancestor a t

omit [Fintype V] [DecidableEq V] in
private lemma mem_strictAncIn_iff (T : RootedTree V) {S : Finset V} {t a : V} :
    a ∈ strictAncIn T S t ↔ a ∈ S ∧ a ≠ t ∧ T.Ancestor a t := by
  classical
  simp [strictAncIn]

/-- Compressed tree `U` on `{t : V // t ∈ S}` for a nonempty lca-closed `S` (`[Dyn2023, Lem 4.1]`):
the parent of `t ∈ S` is its deepest strict ancestor in `S`. -/
private noncomputable def compressedTree (T : RootedTree V) {S : Finset V}
    (hne : S.Nonempty) (hlca : T.IsLcaClosed S) : RootedTree {t : V // t ∈ S} := by
  classical
  let hr := exists_root_of_isLcaClosed T hne hlca
  let r : {t : V // t ∈ S} := ⟨hr.choose, hr.choose_spec.1⟩
  have hr_anc : ∀ t ∈ S, T.Ancestor r.1 t := hr.choose_spec.2
  let par : {t : V // t ∈ S} → Option {t : V // t ∈ S} := fun x =>
    if hne' : (strictAncIn T S x.1).Nonempty then
      let m := Finset.exists_max_image (strictAncIn T S x.1) T.depth hne'
      some ⟨m.choose, ((mem_strictAncIn_iff T).mp m.choose_spec.1).1⟩
    else none
  have hpar_root : par r = none := by
    have hempty : strictAncIn T S r.1 = ∅ := by
      ext a
      simp only [mem_strictAncIn_iff, Finset.notMem_empty, iff_false, not_and]
      intro haS hne' har
      exact hne' (T.ancestor_antisymm har (hr_anc a haS))
    simp [par, hempty]
  have hpar_lt : ∀ x y : {t : V // t ∈ S}, par x = some y → T.depth y.1 < T.depth x.1 := by
    intro x y hxy
    simp only [par] at hxy
    split_ifs at hxy with hne'
    · have hspec := (Finset.exists_max_image (strictAncIn T S x.1) T.depth hne').choose_spec
      have hy_eq : y.1 = (Finset.exists_max_image (strictAncIn T S x.1) T.depth hne').choose := by
        exact congrArg Subtype.val (Option.some.inj hxy).symm
      rw [hy_eq]
      have hfilt := (mem_strictAncIn_iff T).mp hspec.1
      have hle := T.depth_le_of_ancestor hfilt.2.2
      have hne_d : T.depth _ ≠ T.depth x.1 := fun hd =>
        hfilt.2.1 (T.eq_of_ancestor_of_depth_eq hfilt.2.2 hd)
      omega
  have hpar_none : ∀ x : {t : V // t ∈ S}, par x = none → x = r := by
    intro x hx
    by_contra hxr
    have hrx_ne : r.1 ≠ x.1 := fun h => hxr (Subtype.ext h.symm)
    have hmem : r.1 ∈ strictAncIn T S x.1 :=
      (mem_strictAncIn_iff T).mpr ⟨r.2, hrx_ne, hr_anc x.1 x.2⟩
    have hne' : (strictAncIn T S x.1).Nonempty := ⟨r.1, hmem⟩
    simp [par, hne'] at hx
  refine ⟨r, par, hpar_root, ?_⟩
  suffices h : ∀ d : ℕ, ∀ x : {t : V // t ∈ S}, T.depth x.1 ≤ d →
      ∃ k, (parentStep par)^[k] (some x) = some r from fun x => h (T.depth x.1) x le_rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    cases hpx : par x with
    | none => exact ⟨0, by rw [hpar_none x hpx]; rfl⟩
    | some y => have := hpar_lt x y hpx; omega
  | succ d ih =>
    intro x hx
    cases hpx : par x with
    | none => exact ⟨0, by rw [hpar_none x hpx]; rfl⟩
    | some y =>
      have hlt := hpar_lt x y hpx
      obtain ⟨k, hk⟩ := ih y (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      change (parentStep par)^[k] (par x) = some r
      rw [hpx]
      exact hk

/-- **Lemma 4.1** (`[Dyn2023, §4]`, `lem:tw-torso-for-sum-of-bags`):
Let `(T, bag)` be a rooted tree decomposition of `(G, VG)` of width at most `k`, and let `S` be a
nonempty lca-closed set of nodes of `T`. Then `tw(torso_G(bags(S))) ≤ 2k + 1`. -/
theorem lemma_4_1 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {k : ℕ} (hw : D.WidthAtMost k)
    {S : Finset V} (hne : S.Nonempty) (hlca : D.tree.IsLcaClosed S) :
    TreewidthAtMost (torso G VG (D.bags S)) (D.bags S) (2 * k + 1) := by
  classical
  let U := compressedTree D.tree hne hlca
  let bag' : {t : V // t ∈ S} → Finset ℕ := fun x =>
    match U.parent x with
    | none => D.bag x.1
    | some p => D.bag x.1 ∪ D.bag p.1
  let D' : RootedTD {t : V // t ∈ S} := ⟨U, bag'⟩
  have hU_par_anc : ∀ {x p : {t : V // t ∈ S}}, U.parent x = some p →
      p.1 ≠ x.1 ∧ D.tree.Ancestor p.1 x.1 ∧
      ∀ a ∈ S, a ≠ x.1 → D.tree.Ancestor a x.1 → D.tree.Ancestor a p.1 := by
    intro x p hxp
    change (if hne' : (strictAncIn D.tree S x.1).Nonempty then _ else none) = some p at hxp
    split_ifs at hxp with hne'
    have hspec := (Finset.exists_max_image (strictAncIn D.tree S x.1) D.tree.depth hne').choose_spec
    have hp_eq : p.1 = (Finset.exists_max_image (strictAncIn D.tree S x.1) D.tree.depth hne').choose :=
      congrArg Subtype.val (Option.some.inj hxp).symm
    rw [hp_eq]
    have hfilt := (mem_strictAncIn_iff D.tree).mp hspec.1
    refine ⟨hfilt.2.1, hfilt.2.2, fun a haS hax hanc => ?_⟩
    have ha_mem : a ∈ strictAncIn D.tree S x.1 := (mem_strictAncIn_iff D.tree).mpr ⟨haS, hax, hanc⟩
    have hle : D.tree.depth a ≤ D.tree.depth _ := hspec.2 a ha_mem
    rcases D.tree.ancestor_total hanc hfilt.2.2 with h | h
    · exact h
    · have hle' := D.tree.depth_le_of_ancestor h
      rw [D.tree.eq_of_ancestor_of_depth_eq h (by omega)]
      exact D.tree.ancestor_refl _
  have hU_anc_iff : ∀ x y : {t : V // t ∈ S}, U.Ancestor x y ↔ D.tree.Ancestor x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      induction m generalizing y with
      | zero => exact (congrArg Subtype.val (Option.some.inj hm)) ▸ D.tree.ancestor_refl _
      | succ m ih =>
        rw [Function.iterate_succ_apply] at hm
        change U.step^[m] (U.parent y) = some x at hm
        cases hpy : U.parent y with
        | none => rw [hpy, U.step_iterate_none] at hm; cases hm
        | some p =>
          rw [hpy] at hm
          exact D.tree.ancestor_trans (ih p hm) (hU_par_anc hpy).2.1
    · intro hxy
      suffices h : ∀ d : ℕ, ∀ y : {t : V // t ∈ S}, D.tree.depth y.1 ≤ d →
          D.tree.Ancestor x.1 y.1 → U.Ancestor x y from h (D.tree.depth y.1) y le_rfl hxy
      intro d
      induction d with
      | zero =>
        intro y hy hxy'
        have hd1 := D.tree.depth_le_of_ancestor hxy'
        have heq : x = y := Subtype.ext (D.tree.eq_of_ancestor_of_depth_eq hxy' (by omega))
        exact heq ▸ U.ancestor_refl _
      | succ d ih =>
        intro y hy hxy'
        by_cases heq : x = y
        · exact heq ▸ U.ancestor_refl _
        · have hne_xy : x.1 ≠ y.1 := fun h => heq (Subtype.ext h)
          cases hpy : U.parent y with
          | none =>
            have hmem : x.1 ∈ strictAncIn D.tree S y.1 :=
              (mem_strictAncIn_iff D.tree).mpr ⟨x.2, hne_xy, hxy'⟩
            have hne' : (strictAncIn D.tree S y.1).Nonempty := ⟨x.1, hmem⟩
            change (if h : (strictAncIn D.tree S y.1).Nonempty then _ else none) = none at hpy
            simp [hne'] at hpy
          | some p =>
            have ⟨hpne, hpanc, hpmax⟩ := hU_par_anc hpy
            have hxp : D.tree.Ancestor x.1 p.1 := hpmax x.1 x.2 hne_xy hxy'
            have hdp_lt : D.tree.depth p.1 < D.tree.depth y.1 := by
              have hle := D.tree.depth_le_of_ancestor hpanc
              have hne_d : D.tree.depth p.1 ≠ D.tree.depth y.1 :=
                fun hd => hpne (D.tree.eq_of_ancestor_of_depth_eq hpanc hd)
              omega
            exact U.ancestor_trans (ih p (by omega) hxp) (U.ancestor_of_parent hpy)
  have hbag_sub : ∀ x : {t : V // t ∈ S}, D.bag x.1 ⊆ D'.bag x := by
    intro x
    change D.bag x.1 ⊆ bag' x
    dsimp only [bag']
    cases U.parent x with
    | none => exact Finset.Subset.refl _
    | some p => exact Finset.subset_union_left
  have hwidth : D'.WidthAtMost (2 * k + 1) := by
    intro x
    change (bag' x).card ≤ 2 * k + 1 + 1
    dsimp only [bag']
    cases U.parent x with
    | none => dsimp only; have := hw x.1; omega
    | some p =>
      dsimp only
      have h1 := hw x.1
      have h2 := hw p.1
      have hu := Finset.card_union_le (D.bag x.1) (D.bag p.1)
      omega
  have hvalid : D'.IsRootedTD (torso G VG (D.bags S)) (D.bags S) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x v hv
      change v ∈ bag' x at hv
      dsimp only [bag'] at hv
      cases hpx : U.parent x with
      | none =>
        rw [hpx] at hv
        exact (D.mem_bags_iff).mpr ⟨x.1, x.2, hv⟩
      | some p =>
        rw [hpx, Finset.mem_union] at hv
        rcases hv with hv | hv
        · exact (D.mem_bags_iff).mpr ⟨x.1, x.2, hv⟩
        · exact (D.mem_bags_iff).mpr ⟨p.1, p.2, hv⟩
    · intro v hv
      obtain ⟨t, htS, hvt⟩ := (D.mem_bags_iff).mp hv
      exact ⟨⟨t, htS⟩, hbag_sub ⟨t, htS⟩ hvt⟩
    · -- Edge condition: build the path in `U` from `tu` up to `c = lca tu tv` and down to `tv`.
      intro u _ v _ hadj
      obtain ⟨_, huS, hvS, p, hpVG, hpint⟩ := hadj
      obtain ⟨tu, htuS, hutu⟩ := (D.mem_bags_iff).mp huS
      obtain ⟨tv, htvS, hvtv⟩ := (D.mem_bags_iff).mp hvS
      let xu : {t : V // t ∈ S} := ⟨tu, htuS⟩
      let xv : {t : V // t ∈ S} := ⟨tv, htvS⟩
      let c : {t : V // t ∈ S} := ⟨D.tree.lca tu tv, hlca tu htuS tv htvS⟩
      -- Helper: any ancestor walk in `U` from `x` to `a` stays among nodes between `a` and `x`.
      have hup_walk : ∀ {a x : {t : V // t ∈ S}}, U.Ancestor a x →
          ∃ q : U.toSimpleGraph.Walk x a, ∀ z ∈ q.support, U.Ancestor a z ∧ U.Ancestor z x := by
        intro a x hax
        rcases hax with ⟨m, hm⟩
        induction m generalizing x with
        | zero =>
          have heq : x = a := Option.some.inj hm
          subst heq
          exact ⟨SimpleGraph.Walk.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact ⟨U.ancestor_refl _, U.ancestor_refl _⟩⟩
        | succ m ih =>
          rw [Function.iterate_succ_apply] at hm
          change U.step^[m] (U.parent x) = some a at hm
          cases hpx : U.parent x with
          | none => rw [hpx, U.step_iterate_none] at hm; cases hm
          | some par =>
            rw [hpx] at hm
            obtain ⟨q', hq'⟩ := ih hm
            refine ⟨SimpleGraph.Walk.cons (Or.inl hpx) q', fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨⟨m + 1, by rw [Function.iterate_succ_apply]; change U.step^[m] (U.parent z) = _; rw [hpx]; exact hm⟩,
                U.ancestor_refl _⟩
            · obtain ⟨h1, h2⟩ := hq' z hz'
              exact ⟨h1, U.ancestor_trans h2 (U.ancestor_of_parent hpx)⟩
      obtain ⟨q₁, hq₁⟩ := hup_walk ((hU_anc_iff c xu).mpr (D.tree.lca_ancestor_left tu tv))
      obtain ⟨q₂, hq₂⟩ := hup_walk ((hU_anc_iff c xv).mpr (D.tree.lca_ancestor_right tu tv))
      let q : U.toSimpleGraph.Walk xu xv := q₁.append q₂.reverse
      -- Every node `z` on `q` has `u ∈ D.bag z.1 ∨ v ∈ D.bag z.1`.
      have hq_uv : ∀ z ∈ q.support, u ∈ D.bag z.1 ∨ v ∈ D.bag z.1 := by
        intro z hz
        have hz12 : z ∈ q₁.support ∨ z ∈ q₂.support := by
          rcases mem_support_append q₁ q₂.reverse hz with h | h
          · exact Or.inl h
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact Or.inr h
        have hmeet_z : ∃ w ∈ p.support, w ∈ D.bag z.1 := by
          by_cases hzc : z = c
          · subst hzc; exact walk_meets_bag_lca hD p hpVG hutu hvtv
          · rcases hz12 with hz1 | hz2
            · obtain ⟨hcz, hzx⟩ := hq₁ z hz1
              have hz_tu : D.tree.Ancestor z.1 tu := (hU_anc_iff z xu).mp hzx
              have hz_ntv : ¬ D.tree.Ancestor z.1 tv := by
                intro hz_tv
                have hz_c : D.tree.Ancestor z.1 c.1 :=
                  (D.tree.ancestor_lca_iff).mpr ⟨hz_tu, hz_tv⟩
                exact hzc (Subtype.ext (D.tree.ancestor_antisymm hz_c ((hU_anc_iff c z).mp hcz)))
              exact walk_meets_bag_of_subtree_and_out hD p hpVG hutu hvtv hz_tu hz_ntv
            · obtain ⟨hcz, hzy⟩ := hq₂ z hz2
              have hz_tv : D.tree.Ancestor z.1 tv := (hU_anc_iff z xv).mp hzy
              have hz_ntu : ¬ D.tree.Ancestor z.1 tu := by
                intro hz_tu
                have hz_c : D.tree.Ancestor z.1 c.1 :=
                  (D.tree.ancestor_lca_iff).mpr ⟨hz_tu, hz_tv⟩
                exact hzc (Subtype.ext (D.tree.ancestor_antisymm hz_c ((hU_anc_iff c z).mp hcz)))
              obtain ⟨w, hw, hwb⟩ := walk_meets_bag_of_subtree_and_out hD p.reverse
                (fun w hw => hpVG w (by simpa using hw)) hvtv hutu hz_tv hz_ntu
              exact ⟨w, by simpa using hw, hwb⟩
        obtain ⟨w, hwp, hwz⟩ := hmeet_z
        have hwS : w ∈ D.bags S := (D.mem_bags_iff).mpr ⟨z.1, z.2, hwz⟩
        rcases hpint w hwp hwS with rfl | rfl
        · exact Or.inl hwz
        · exact Or.inr hwz
      -- Induct on any walk `r` in `U` from `a` (with `u ∈ bag a`) to `b` (with `v ∈ bag b`)
      -- whose every vertex has `u ∈ bag z ∨ v ∈ bag z`: find a bag of `D'` containing both `u, v`.
      have hfind : ∀ {a b : {t : V // t ∈ S}} (r : U.toSimpleGraph.Walk a b),
          u ∈ D.bag a.1 → v ∈ D.bag b.1 →
          (∀ z ∈ r.support, u ∈ D.bag z.1 ∨ v ∈ D.bag z.1) →
          ∃ t : {t : V // t ∈ S}, u ∈ D'.bag t ∧ v ∈ D'.bag t := by
        intro a b r
        induction r with
        | nil =>
          intro hua hva _
          exact ⟨_, hbag_sub _ hua, hbag_sub _ hva⟩
        | @cons a d b had r' ih =>
          intro hua hvb hall
          rcases hall d (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _)) with
            hud | hvd
          · exact ih hud hvb (fun z hz => hall z (List.mem_cons_of_mem a hz))
          · -- `u ∈ D.bag a.1`, `v ∈ D.bag d.1`, and `U.toSimpleGraph.Adj a d`!
            rcases had with hap | hdp
            · refine ⟨a, hbag_sub a hua, ?_⟩
              change v ∈ bag' a; simp [bag', hap, hvd]
            · refine ⟨d, ?_, hbag_sub d hvd⟩
              change u ∈ bag' d; simp [bag', hdp, hua]
      exact hfind q hutu hvtv hq_uv
    · intro v hv
      obtain ⟨t₀, ht₀S, hvt₀⟩ := (D.mem_bags_iff).mp hv
      have hne_v : (S.filter fun t => v ∈ D.bag t).Nonempty :=
        ⟨t₀, Finset.mem_filter.mpr ⟨ht₀S, hvt₀⟩⟩
      obtain ⟨rv, hrv_mem, hrv_min⟩ := Finset.exists_min_image
        (S.filter fun t => v ∈ D.bag t) D.tree.depth hne_v
      have hrvS : rv ∈ S := (Finset.mem_filter.mp hrv_mem).1
      have hvrv : v ∈ D.bag rv := (Finset.mem_filter.mp hrv_mem).2
      have hrv_anc : ∀ t ∈ S, v ∈ D.bag t → D.tree.Ancestor rv t := by
        intro t htS hvt
        have hlca_S : D.tree.lca rv t ∈ S := hlca rv hrvS t htS
        have hlca_v : v ∈ D.bag (D.tree.lca rv t) := RootedTD.mem_bag_lca hD hvrv hvt
        have hd1 : D.tree.depth rv ≤ D.tree.depth (D.tree.lca rv t) :=
          hrv_min _ (Finset.mem_filter.mpr ⟨hlca_S, hlca_v⟩)
        have hd2 : D.tree.depth (D.tree.lca rv t) ≤ D.tree.depth rv :=
          D.tree.depth_le_of_ancestor (D.tree.lca_ancestor_left rv t)
        have heq := D.tree.eq_of_ancestor_of_depth_eq (D.tree.lca_ancestor_left rv t) (by omega)
        exact heq ▸ D.tree.lca_ancestor_right rv t
      have hreach_bag : ∀ x : {t : V // t ∈ S}, ∀ hx : v ∈ D.bag x.1,
          (U.toSimpleGraph.induce {y | v ∈ D'.bag y}).Reachable
            ⟨x, hbag_sub x hx⟩ ⟨⟨rv, hrvS⟩, hbag_sub ⟨rv, hrvS⟩ hvrv⟩ := by
        intro x hx
        have hanc_U : U.Ancestor ⟨rv, hrvS⟩ x := (hU_anc_iff _ _).mpr (hrv_anc x.1 x.2 hx)
        rcases hanc_U with ⟨m, hm⟩
        induction m generalizing x with
        | zero =>
          have heq : x = ⟨rv, hrvS⟩ := Option.some.inj hm
          subst heq
          exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          rw [Function.iterate_succ_apply] at hm
          change U.step^[m] (U.parent x) = some ⟨rv, hrvS⟩ at hm
          cases hpx : U.parent x with
          | none => rw [hpx, U.step_iterate_none] at hm; cases hm
          | some p =>
            rw [hpx] at hm
            have hp_anc_r : D.tree.Ancestor rv p.1 := (hU_anc_iff _ _).mp ⟨m, hm⟩
            have hp_anc_x : D.tree.Ancestor p.1 x.1 := (hU_par_anc hpx).2.1
            have hvVG : v ∈ VG := hD.1 rv hvrv
            have hvp : v ∈ D.bag p.1 :=
              D.mem_bag_of_ancestor_of_mem_bag hD hvVG
                (D.tree.ancestor_trans (D.topNode_ancestor_of_mem_bag hD hvVG hvrv) hp_anc_r)
                hp_anc_x hx
            have hadj : (U.toSimpleGraph.induce {y | v ∈ D'.bag y}).Adj
                ⟨x, hbag_sub x hx⟩ ⟨p, hbag_sub p hvp⟩ := Or.inl hpx
            exact hadj.reachable.trans (ih p hvp hm)
      have hreach_all : ∀ x : {y : {t : V // t ∈ S} // v ∈ D'.bag y},
          (U.toSimpleGraph.induce {y | v ∈ D'.bag y}).Reachable
            x ⟨⟨rv, hrvS⟩, hbag_sub ⟨rv, hrvS⟩ hvrv⟩ := by
        intro x
        have hx := x.2
        change v ∈ bag' x.1 at hx
        dsimp only [bag'] at hx
        cases hpx : U.parent x.1 with
        | none =>
          rw [hpx] at hx
          exact hreach_bag x.1 hx
        | some p =>
          rw [hpx, Finset.mem_union] at hx
          rcases hx with hx1 | hxp
          · exact hreach_bag x.1 hx1
          · have hadj : (U.toSimpleGraph.induce {y | v ∈ D'.bag y}).Adj x ⟨p, hbag_sub p hxp⟩ :=
              Or.inl hpx
            exact hadj.reachable.trans (hreach_bag p hxp)
      refine { preconnected := fun x y => (hreach_all x).trans (hreach_all y).symm,
               nonempty := ⟨⟨⟨rv, hrvS⟩, hbag_sub ⟨rv, hrvS⟩ hvrv⟩⟩ }
  exact treewidthAtMost_of_rootedTD hvalid hwidth

end Lemma4_1

/-! ## Blockages and Lemmas 4.12–4.13 (`[Dyn2023, §4.3]`) -/

section Blockages

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Raw blockage condition (without the "no strict ancestor" minimality clause): `t ∉ T_pref`
and either `bag(t)` lies in `N_G[C]` for some connected `C ⊆ VG \ X` intersecting `bag(t)`
(component blockage), or `bag(t) ⊆ X` is a clique in `torso_G(X)` (clique blockage). -/
def IsBlockageCandidate (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W : Finset V) (X : Finset ℕ) (t : V) : Prop :=
  t ∉ W ∧
  ((∃ C : Finset ℕ, C ⊆ VG \ X ∧ (G.induce (C : Set ℕ)).Connected ∧
      (D.bag t ∩ C).Nonempty ∧ D.bag t ⊆ closedNeigh G VG C) ∨
   (D.bag t ⊆ X ∧ ∀ u ∈ D.bag t, ∀ v ∈ D.bag t, u ≠ v → (torso G VG X).Adj u v))

/-- **Definition 7** (`[Dyn2023, §4.3]`): `t` is a blockage in `T` with respect to `T_pref` and
`X` if `t` satisfies the blockage condition and no strict ancestor of `t` does. -/
def IsBlockage (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W : Finset V) (X : Finset ℕ) (t : V) : Prop :=
  IsBlockageCandidate G VG D W X t ∧
  ∀ a : V, a ≠ t → D.tree.Ancestor a t → ¬ IsBlockageCandidate G VG D W X a

omit [Fintype V] [DecidableEq V] in
/-- **Lemma 4.12** (`[Dyn2023, §4.3]`, `lem:blockage-all-internally-disjoint-paths`):
If `t` is a blockage, then for every `u, v ∈ bag(t)` there exists a walk in `G[VG]` between `u`
and `v` internally disjoint from `X`. -/
theorem lemma_4_12 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W : Finset V} {X : Finset ℕ} {t : V}
    (hblk : IsBlockage G VG D W X t) {u v : ℕ} (hu : u ∈ D.bag t) (hv : v ∈ D.bag t) :
    ∃ p : G.Walk u v, InternallyDisjointFrom VG X p := by
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, fun w hw => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact hw ▸ hD.1 t hu, fun w hw _ => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact Or.inl hw⟩
  · rcases hblk.1.2 with ⟨C, hCVG, hCconn, _, hsub⟩ | ⟨_, hclique⟩
    · have hC_sub_VG : C ⊆ VG := fun x hx => (Finset.mem_sdiff.mp (hCVG hx)).1
      have hC_disj : Disjoint C X := Finset.disjoint_left.mpr fun x hx =>
        (Finset.mem_sdiff.mp (hCVG hx)).2
      -- Step from `u` into `C`, and from `v` into `C` (0 or 1 edges).
      have hreachC : ∀ x ∈ closedNeigh G VG C,
          ∃ a ∈ C, ∃ q : G.Walk x a,
            (∀ w ∈ q.support, w ∈ VG) ∧ ∀ w ∈ q.support, w ≠ x → w ∈ C := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxN
        · exact ⟨x, hxC, SimpleGraph.Walk.nil,
            fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hC_sub_VG hxC,
            fun w hw hne => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact absurd hw hne⟩
        · obtain ⟨hxVG, _, a, haC, hax⟩ := mem_openNeigh_iff.mp hxN
          refine ⟨a, haC, SimpleGraph.Walk.cons hax.symm SimpleGraph.Walk.nil, ?_, ?_⟩
          · intro w hw
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact hxVG
            · exact hC_sub_VG haC
          · intro w hw hne
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact absurd rfl hne
            · exact haC
      obtain ⟨a, haC, qu, hquVG, hquC⟩ := hreachC u (hsub hu)
      obtain ⟨b, hbC, qv, hqvVG, hqvC⟩ := hreachC v (hsub hv)
      obtain ⟨pC⟩ := hCconn.preconnected ⟨a, haC⟩ ⟨b, hbC⟩
      let qC : G.Walk a b := pC.map (SimpleGraph.Embedding.induce _).toHom
      refine ⟨qu.append (qC.append qv.reverse), ?_, ?_⟩
      · intro w hw
        rcases mem_support_append qu (qC.append qv.reverse) hw with hw1 | hw2
        · exact hquVG w hw1
        · rcases mem_support_append qC qv.reverse hw2 with hw3 | hw4
          · exact hC_sub_VG (RootedTD.mem_pred_of_mem_support_induce pC hw3)
          · exact hqvVG w (by simpa using hw4)
      · intro w hw hwX
        rcases mem_support_append qu (qC.append qv.reverse) hw with hw1 | hw2
        · by_cases hwu : w = u
          · exact Or.inl hwu
          · exact absurd hwX (Finset.disjoint_left.mp hC_disj (hquC w hw1 hwu))
        · rcases mem_support_append qC qv.reverse hw2 with hw3 | hw4
          · exact absurd hwX (Finset.disjoint_left.mp hC_disj
              (RootedTD.mem_pred_of_mem_support_induce pC hw3))
          · by_cases hwv : w = v
            · exact Or.inr hwv
            · exact absurd hwX (Finset.disjoint_left.mp hC_disj (hqvC w (by simpa using hw4) hwv))
    · obtain ⟨_, _, _, p, hp⟩ := hclique u hu v hv huv
      exact ⟨p, hp⟩

/-- Helper: split a walk `p : G.Walk u v` in `VG` starting outside `cmp(t)` that hits `adh(t)` at
its first vertex `a ∈ adh(t)`. The resulting prefix `p₁` avoids `cmp(t)` completely. -/
private lemma walk_first_hit_adhesion {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (t : V) {u v : ℕ}
    (p : G.Walk u v) (hpVG : ∀ w ∈ p.support, w ∈ VG)
    (hu_ncmp : u ∉ D.component t) (hhit : ∃ w ∈ p.support, w ∈ D.adhesion t) :
    ∃ (a : ℕ), a ∈ D.adhesion t ∧ ∃ (p₁ : G.Walk u a),
      (∀ w ∈ p₁.support, w ∈ p.support) ∧ ∀ w ∈ p₁.support, w ∉ D.component t := by
  induction p with
  | @nil u₀ =>
    obtain ⟨w, hw, hwS⟩ := hhit
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact ⟨u₀, hw ▸ hwS, SimpleGraph.Walk.nil, fun _ h => h,
      fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu_ncmp⟩
  | @cons x y z hxy q ih =>
    by_cases hxS : x ∈ D.adhesion t
    · exact ⟨x, hxS, SimpleGraph.Walk.nil,
        fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          rw [hw]; exact SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hxy q),
        fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          rw [hw]; exact hu_ncmp⟩
    · have hhit' : ∃ w ∈ q.support, w ∈ D.adhesion t := by
        obtain ⟨w, hw, hwS⟩ := hhit
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd hwS hxS
        · exact ⟨w, hw', hwS⟩
      have hxVG : x ∈ VG := hpVG x (SimpleGraph.Walk.start_mem_support _)
      have hy_ncmp : y ∉ D.component t := by
        intro hycmp
        have hxout : x ∈ VG \ (D.component t ∪ D.adhesion t) :=
          Finset.mem_sdiff.mpr ⟨hxVG, fun h => by
            rcases Finset.mem_union.mp h with h | h
            · exact hu_ncmp h
            · exact hxS h⟩
        exact D.component_separation hD t y hycmp x hxout hxy.symm
      obtain ⟨a, haS, p₁, hsub, hncmp⟩ :=
        ih (fun w hw => hpVG w (List.mem_cons_of_mem x hw)) hy_ncmp hhit'
      refine ⟨a, haS, SimpleGraph.Walk.cons hxy p₁, ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr (hsub w hw')
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hu_ncmp
        · exact hncmp w hw'

/-- **Lemma 4.13** (`[Dyn2023, §4.3]`, `lem:no-closure-under-blockage`):
If `X` is an `ω`-minimal `c`-small `k`-closure of `bags(T_pref)` (for a nonempty prefix `T_pref`)
and `t` is a blockage with respect to `T_pref` and `X`, then `cmp(t) ∩ X = ∅`. -/
theorem lemma_4_13 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W : Finset V} (hpref : D.tree.IsPrefix W)
    {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W k c ω X)
    {t : V} (hblk : IsBlockage G VG D W X t) :
    Disjoint (D.component t) X := by
  rw [Finset.disjoint_left]
  intro x₀ hx₀_cmp hx₀_X
  let X' : Finset ℕ := X \ D.component t
  have hX'_sub : X' ⊆ X := Finset.sdiff_subset
  have hX'_lt : X'.card < X.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hX'_sub, fun heq => by
      have : x₀ ∈ X' := heq ▸ hx₀_X
      exact (Finset.mem_sdiff.mp this).2 hx₀_cmp⟩)
  have hcmp_disj_W : Disjoint (D.component t) (D.bags W) := by
    rw [Finset.disjoint_left]
    intro v hvc hvw
    obtain ⟨s, hsW, hvs⟩ := (D.mem_bags_iff).mp hvw
    have hts : D.tree.Ancestor t s := D.ancestor_of_mem_component hD hvc hvs
    exact hblk.1.1 (D.tree.ancestor_mem_of_isPrefix hpref hsW hts)
  have hW_sub_X' : D.bags W ⊆ X' := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hmin.1.1 hv, Finset.disjoint_right.mp hcmp_disj_W hv⟩
  have hsmall' : IsCSmall D W c X' :=
    ⟨hW_sub_X', fun a ha =>
      le_trans (Finset.card_le_card (Finset.inter_subset_inter_right hX'_sub)) (hmin.2.1.2 a ha)⟩
  have hsub_torso : ∀ u ∈ X', ∀ v ∈ X', (torso G VG X').Adj u v → (torso G VG X).Adj u v := by
    intro u huX' v hvX' hadj
    obtain ⟨hne, _, _, p, hpVG, hpint⟩ := hadj
    have huX : u ∈ X := hX'_sub huX'
    have hvX : v ∈ X := hX'_sub hvX'
    have hu_ncmp : u ∉ D.component t := (Finset.mem_sdiff.mp huX').2
    have hv_ncmp : v ∉ D.component t := (Finset.mem_sdiff.mp hvX').2
    by_cases hhit : ∃ w ∈ p.support, w ∈ D.component t
    · have hhit_adh : ∃ w ∈ p.support, w ∈ D.adhesion t := by
        obtain ⟨w, hwp, hwcmp⟩ := hhit
        let q := p.dropUntil w hwp
        obtain ⟨z, hz, hzadh⟩ := walk_meets_adhesion_of_mem_component_and_out hD t q
          (fun z hz => hpVG z (SimpleGraph.Walk.support_dropUntil_subset_support p hwp hz)) hwcmp hv_ncmp
        exact ⟨z, SimpleGraph.Walk.support_dropUntil_subset_support p hwp hz, hzadh⟩
      obtain ⟨va, hva_adh, p₁, hp₁_sub, hp₁_ncmp⟩ :=
        walk_first_hit_adhesion hD t p hpVG hu_ncmp hhit_adh
      have hhit_adh_rev : ∃ w ∈ p.reverse.support, w ∈ D.adhesion t := by
        obtain ⟨w, hwp, hwadh⟩ := hhit_adh
        exact ⟨w, by simpa using hwp, hwadh⟩
      obtain ⟨vb, hvb_adh, p₂_rev, hp₂_sub, hp₂_ncmp⟩ :=
        walk_first_hit_adhesion hD t p.reverse
          (fun w hw => hpVG w (by simpa using hw)) hv_ncmp hhit_adh_rev
      obtain ⟨q_mid, hqVG, hqint⟩ :=
        lemma_4_12 hD hblk (D.adhesion_subset_bag t hva_adh) (D.adhesion_subset_bag t hvb_adh)
      refine ⟨hne, huX, hvX, p₁.append (q_mid.append p₂_rev.reverse), ?_, ?_⟩
      · intro w hw
        rcases mem_support_append p₁ (q_mid.append p₂_rev.reverse) hw with hw1 | hw2
        · exact hpVG w (hp₁_sub w hw1)
        · rcases mem_support_append q_mid p₂_rev.reverse hw2 with hw3 | hw4
          · exact hqVG w hw3
          · exact hpVG w (by simpa using hp₂_sub w (by simpa using hw4))
      · intro w hw hwX
        rcases mem_support_append p₁ (q_mid.append p₂_rev.reverse) hw with hw1 | hw2
        · have hwX' : w ∈ X' := Finset.mem_sdiff.mpr ⟨hwX, hp₁_ncmp w hw1⟩
          exact hpint w (hp₁_sub w hw1) hwX'
        · rcases mem_support_append q_mid p₂_rev.reverse hw2 with hw3 | hw4
          · rcases hqint w hw3 hwX with hwva | hwvb
            · subst hwva
              have hwaX' : w ∈ X' := Finset.mem_sdiff.mpr ⟨hwX,
                Finset.disjoint_right.mp (D.disjoint_component_adhesion t) hva_adh⟩
              exact hpint w (hp₁_sub w (SimpleGraph.Walk.end_mem_support _)) hwaX'
            · subst hwvb
              have hwbX' : w ∈ X' := Finset.mem_sdiff.mpr ⟨hwX,
                Finset.disjoint_right.mp (D.disjoint_component_adhesion t) hvb_adh⟩
              exact hpint w (by simpa using hp₂_sub w (SimpleGraph.Walk.end_mem_support _)) hwbX'
          · have hw2_supp : w ∈ p₂_rev.support := by simpa using hw4
            have hwX' : w ∈ X' := Finset.mem_sdiff.mpr ⟨hwX, hp₂_ncmp w hw2_supp⟩
            exact hpint w (by simpa using hp₂_sub w hw2_supp) hwX'
    · push Not at hhit
      refine ⟨hne, huX, hvX, p, hpVG, fun w hw hwX => ?_⟩
      exact hpint w hw (Finset.mem_sdiff.mpr ⟨hwX, hhit w hw⟩)
  have hcl' : IsKClosure G VG k (D.bags W) X' :=
    ⟨hW_sub_X', hX'_sub.trans hmin.1.2.1,
      treewidthAtMost_subgraph hX'_sub hsub_torso hmin.1.2.2⟩
  rcases hmin.2.2 X' hcl' hsmall' with hlt | ⟨heq, _⟩ <;> omega

end Blockages

end MinorDecomp.Dyn
