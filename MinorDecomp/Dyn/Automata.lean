module

public import MinorDecomp.Dyn.Closure
public import MinorDecomp.Statement.Graph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import MinorDecomp.Wram.FastArithHook

/-!
# Boundaried graphs, tree decomposition automata, Lemma A.1, and `RootedTD ↔ TreeDecomp` bridge

This file formalizes the mathematics of tree decomposition automata (`[Dyn2023, Appendix A.1–A.2]`,
`arXiv:2304.01744v1`) together with the bidirectional bridge between
`MinorDecomp.Dyn.RootedTD` and the statement's `MinorDecomp.TreeDecomp`:

* **Bridge (`RootedTD ↔ TreeDecomp`):**
  - `TreeDecomp.toRootedTD`: roots a valid `MinorDecomp.TreeDecomp` at node `0` via its unique
    paths in the tree, preserving bags, edges, and width.
  - `RootedTD.toTreeDecomp`: converts a valid `RootedTD (Fin m)` into a `MinorDecomp.TreeDecomp`
    preserving width (including the single-empty-bag convention for `G.n = 0`).
  - `treewidthAtMost_iff_exists_treeDecomp`: exact equivalence between `TreewidthAtMost` and
    existence of a width-`≤ k` `MinorDecomp.TreeDecomp`.
* **Definition 15** (`[Dyn2023, App. A.1]`):
  `BoundariedGraph`, `BoundariedTD`, `BoundariedTD.IsBoundariedTD`, `bAdhesion`, `bComponent`,
  induced boundaried subgraph `inducedBG` (`G_x`), and induced subtree decomposition `inducedSubTD`
  (`(T_x, bag_x, edges_x)`), with `inducedSubTD_isBoundariedTD`.
* **Definition 16** (`[Dyn2023, App. A.1]`):
  `DetTDAutomaton`, `DetTDAutomaton.IsSymmetric`, `DetTDAutomaton.IsRun`,
  `DetTDAutomaton.exists_unique_run`, `DetTDAutomaton.run`,
  `NondetTDAutomaton`, `NondetTDAutomaton.IsRun`, `NondetTDAutomaton.Accepts`, and powerset
  determinization `NondetTDAutomaton.determinize`.
* **Lemma A.1** (`[Dyn2023, App. A.2]`, `lem:automaton-height`), the part on
  component sizes: `cmpSizeAutomaton` (`lemma_A_1_cmpSize`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD (AnnotatedTD)

/-! ## Bridge between `MinorDecomp.TreeDecomp` and `MinorDecomp.Dyn.RootedTD` -/

section TreeDecompBridge

/-- Root any finite `SimpleGraph.IsTree` `T` at a chosen vertex `r` by letting `parent v` be the
next vertex along the unique path from `v` to `r`. -/
noncomputable def rootedTreeOfIsTree {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    RootedTree V := by
  let pathToRoot : ∀ v : V, T.Walk v r := fun v =>
    Classical.choose (hT.existsUnique_path v r).exists
  have pathToRoot_isPath : ∀ v : V, (pathToRoot v).IsPath := fun v =>
    Classical.choose_spec (hT.existsUnique_path v r).exists
  let par : V → Option V := fun v =>
    match pathToRoot v with
    | .nil => none
    | .cons (v := u) _ _ => some u
  -- Helper: the tail of the unique path from `v` to `r` is the unique path from `parent v` to `r`.
  have hstep_len : ∀ v u, par v = some u →
      (pathToRoot u).length + 1 = (pathToRoot v).length ∧ T.Adj v u := by
    intro v u hvu
    dsimp only [par] at hvu
    generalize hp : pathToRoot v = p at hvu
    cases p with
    | nil => cases hvu
    | @cons _ w _ hvw rest =>
      have hwu : w = u := Option.some.inj hvu
      subst hwu
      have hrest_path : rest.IsPath := by
        have hpath := pathToRoot_isPath v
        rw [hp] at hpath
        exact hpath.of_cons
      have huniq : rest = pathToRoot w :=
        (hT.existsUnique_path w r).unique hrest_path (pathToRoot_isPath w)
      rw [← huniq]
      exact ⟨by simp, hvw⟩
  have hpar_root : par r = none := by
    have hnil : pathToRoot r = .nil :=
      (hT.existsUnique_path r r).unique (pathToRoot_isPath r) SimpleGraph.Walk.IsPath.nil
    dsimp only [par]
    rw [hnil]
  refine { root := r, parent := par, parent_root := hpar_root, reaches_root := ?_ }
  intro v
  suffices h : ∀ n : ℕ, ∀ x : V, (pathToRoot x).length = n →
      ∃ k, (parentStep par)^[k] (some x) = some r from h (pathToRoot v).length v rfl
  intro n
  induction n with
  | zero =>
    intro x hlen
    have hxr : x = r := SimpleGraph.Walk.eq_of_length_eq_zero hlen
    exact ⟨0, by simp [hxr]⟩
  | succ n ih =>
    intro x hlen
    cases hp : par x with
    | none =>
      exfalso
      dsimp only [par] at hp
      generalize hq : pathToRoot x = q at hp hlen
      cases q with
      | nil => simp at hlen
      | cons _ _ => cases hp
    | some u =>
      obtain ⟨hu_len, _⟩ := hstep_len x u hp
      obtain ⟨k, hk⟩ := ih u (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      change (parentStep par)^[k] (par x) = some r
      rw [hp]
      exact hk

/-- The underlying undirected graph of `rootedTreeOfIsTree T hT r` is identically `T`. -/
lemma rootedTreeOfIsTree_toSimpleGraph {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    (rootedTreeOfIsTree T hT r).toSimpleGraph = T := by
  classical
  ext u v
  simp only [RootedTree.toSimpleGraph]
  have hadj_of_par : ∀ a b, (rootedTreeOfIsTree T hT r).parent a = some b → T.Adj a b := by
    intro a b hab
    dsimp only [rootedTreeOfIsTree] at hab
    generalize hp : Classical.choose (hT.existsUnique_path a r).exists = p at hab
    cases p with
    | nil => cases hab
    | @cons _ w _ haw _ =>
      have hwb : w = b := Option.some.inj hab
      exact hwb ▸ haw
  constructor
  · rintro (h | h)
    · exact hadj_of_par u v h
    · exact (hadj_of_par v u h).symm
  · intro huv
    let pu : T.Walk u r := Classical.choose (hT.existsUnique_path u r).exists
    have hpu : pu.IsPath := Classical.choose_spec (hT.existsUnique_path u r).exists
    let pv : T.Walk v r := Classical.choose (hT.existsUnique_path v r).exists
    have hpv : pv.IsPath := Classical.choose_spec (hT.existsUnique_path v r).exists
    by_cases hv_in : v ∈ pu.support
    · -- `u ∉ (pu.dropUntil v hv_in).support` since `pu` is a path starting at `u ≠ v`, so
      -- `cons huv (pu.dropUntil v hv_in)` is a path from `u` to `r`, hence equals `pu`!
      left
      let q := pu.dropUntil v hv_in
      have hq_path : q.IsPath := hpu.dropUntil hv_in
      have hu_not_q : u ∉ q.support := by
        intro huq
        have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec pu hv_in)
        rw [SimpleGraph.Walk.support_append] at hspec
        have hnodup : pu.support.Nodup := hpu.support_nodup
        rw [← hspec] at hnodup
        have hu_take : u ∈ (pu.takeUntil v hv_in).support := SimpleGraph.Walk.start_mem_support _
        have hu_tail : u ∈ q.support.tail := by
          cases hq : q with
          | nil =>
            rw [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at huq
            exact absurd huq (T.ne_of_adj huv)
          | cons _ rest =>
            rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at huq
            rcases huq with hEq | hrest
            · exact absurd hEq (T.ne_of_adj huv)
            · simpa [hq, SimpleGraph.Walk.support_cons] using hrest
        exact (List.nodup_append.mp hnodup).2.2 u hu_take u hu_tail rfl
      have hpath_u : (SimpleGraph.Walk.cons huv q).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff huv q).mpr ⟨hq_path, hu_not_q⟩
      have hpeq : pu = SimpleGraph.Walk.cons huv q :=
        (hT.existsUnique_path u r).unique hpu hpath_u
      dsimp only [rootedTreeOfIsTree]
      change (match pu with | .nil => none | .cons (v := w) _ _ => some w) = some v
      rw [hpeq]
    · right
      have hpath_v : (SimpleGraph.Walk.cons huv.symm pu).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff huv.symm pu).mpr ⟨hpu, hv_in⟩
      have hpeq : pv = SimpleGraph.Walk.cons huv.symm pu :=
        (hT.existsUnique_path v r).unique hpv hpath_v
      dsimp only [rootedTreeOfIsTree]
      change (match pv with | .nil => none | .cons (v := w) _ _ => some w) = some u
      rw [hpeq]

/-- Convert a valid statement `MinorDecomp.TreeDecomp` of `G` into a `RootedTD (Fin D.k)` with
identical bags and width. -/
noncomputable def treeDecompToRootedTD {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : RootedTD (Fin D.k) :=
  let hne : 0 < D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  { tree := rootedTreeOfIsTree D.tree hD.2.2.1 ⟨0, hne⟩
    bag := fun t => D.bag t.1 }

theorem treeDecompToRootedTD_isRootedTD {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) :
    (treeDecompToRootedTD hD).IsRootedTD G.adj (Finset.range G.n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t v hv
    exact Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv)
  · intro v hv
    exact hD.2.2.2.2.2.1 v (Finset.mem_range.mp hv)
  · intro u _ v _ hadj
    rcases hadj with ⟨_, e, he, hju | hjv⟩
    · obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
      exact ⟨t, hju.1 ▸ h1, hju.2 ▸ h2⟩
    · obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he
      exact ⟨t, hjv.2 ▸ h2, hjv.1 ▸ h1⟩
  · intro v hv
    have hne : 0 < D.k := by
      obtain ⟨t⟩ := hD.2.2.1.1.nonempty
      exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
    have htree : (treeDecompToRootedTD hD).tree.toSimpleGraph = D.tree :=
      rootedTreeOfIsTree_toSimpleGraph D.tree hD.2.2.1 ⟨0, hne⟩
    change ((treeDecompToRootedTD hD).tree.toSimpleGraph.induce {t : Fin D.k | v ∈ D.bag t.1}).Connected
    rw [htree]
    exact hD.2.2.2.2.2.2.2 v (Finset.mem_range.mp hv)

lemma treeDecompToRootedTD_widthAtMost {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {k : ℕ} (hw : ∀ t : Fin D.k, (D.bag t.1).card ≤ k + 1) :
    (treeDecompToRootedTD hD).WidthAtMost k :=
  hw

/-- Convert a `RootedTD (Fin m)` of `(G.adj, Finset.range G.n)` into a statement
`MinorDecomp.TreeDecomp` of `G` with the same width (respecting the `G.n = 0 → D.k = 1`
convention). -/
noncomputable def rootedTDToTreeDecomp (G : Graph) {m : ℕ} (D : RootedTD (Fin m)) : TreeDecomp :=
  if G.n = 0 then
    { bags := [[]], treeEdges := [] }
  else
    { bags := (List.finRange m).map fun t => (D.bag t).toList
      treeEdges := (List.finRange m).filterMap fun t =>
        (D.tree.parent t).map fun p => (t.1, p.1) }

theorem rootedTDToTreeDecomp_isTreeDecomposition {G : Graph} (hG : G.IsValid) {m : ℕ}
    {D : RootedTD (Fin m)} (hD : D.IsRootedTD G.adj (Finset.range G.n)) :
    (rootedTDToTreeDecomp G D).IsTreeDecomposition G := by
  unfold rootedTDToTreeDecomp
  split_ifs with h0
  · -- Empty graph `G.n = 0`: single empty bag.
    refine ⟨by simp, by simp, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact { preconnected := fun x y => by
                  have hx : x.1 < 1 := x.2
                  have hy : y.1 < 1 := y.2
                  have hEq : x = y := Fin.ext (by omega)
                  rw [hEq]
                nonempty := ⟨⟨0, by decide⟩⟩ }
      · intro v p hp
        have hlen := hp.three_le_length
        cases p with
        | nil => simp at hlen
        | @cons _ b _ hab _ =>
          have hv : v.1 < 1 := v.2
          have hb : b.1 < 1 := b.2
          exact hab.1 (Fin.ext (by omega))
    · intro t v hv
      have ht0 : t.1 = 0 := by have := t.2; simp [TreeDecomp.k] at this; omega
      simp [TreeDecomp.bag, ht0] at hv
    · intro v hv; omega
    · intro e he; have := hG e he; omega
    · intro v hv; omega
  · -- Nonempty graph `G.n > 0`.
    let TD : TreeDecomp :=
      { bags := (List.finRange m).map fun t => (D.bag t).toList
        treeEdges := (List.finRange m).filterMap fun t =>
          (D.tree.parent t).map fun p => (t.1, p.1) }
    have hk : TD.k = m := by simp [TD, TreeDecomp.k]
    have hbag : ∀ t : Fin m, TD.bag t.1 = D.bag t := by
      intro t
      ext v
      simp [TD, TreeDecomp.bag]
    have hmem_edges : ∀ e : ℕ × ℕ, e ∈ TD.treeEdges ↔
        ∃ t p : Fin m, D.tree.parent t = some p ∧ e = (t.1, p.1) := by
      intro e
      simp only [TD, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
      constructor
      · rintro ⟨t, p, htp, rfl⟩; exact ⟨t, p, htp, rfl⟩
      · rintro ⟨t, p, htp, rfl⟩; exact ⟨t, p, htp, rfl⟩
    have htree_adj : ∀ s t : Fin TD.k,
        TD.tree.Adj s t ↔ D.tree.toSimpleGraph.Adj (s.cast hk) (t.cast hk) := by
      intro s t
      simp only [TreeDecomp.tree, RootedTree.toSimpleGraph, Joins]
      constructor
      · rintro ⟨hne, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · obtain ⟨a, b, hab, rfl⟩ := (hmem_edges e).mp he
          left
          have ha : a = s.cast hk := Fin.ext h1
          have hb : b = t.cast hk := Fin.ext h2
          rwa [← ha, ← hb]
        · obtain ⟨a, b, hab, rfl⟩ := (hmem_edges e).mp he
          right
          have ha : a = t.cast hk := Fin.ext h1
          have hb : b = s.cast hk := Fin.ext h2
          rwa [← ha, ← hb]
      · rintro (h | h)
        · refine ⟨fun hEq => D.tree.parent_ne_self _ (by rw [← congrArg (Fin.cast hk) hEq] at h; exact h),
            ((s.cast hk).1, (t.cast hk).1), (hmem_edges _).mpr ⟨s.cast hk, t.cast hk, h, rfl⟩,
            Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨fun hEq => D.tree.parent_ne_self _ (by rw [congrArg (Fin.cast hk) hEq] at h; exact h),
            ((t.cast hk).1, (s.cast hk).1), (hmem_edges _).mpr ⟨t.cast hk, s.cast hk, h, rfl⟩,
            Or.inr ⟨rfl, rfl⟩⟩
    let isoTree : TD.tree ≃g D.tree.toSimpleGraph :=
      { toEquiv := finCongr hk
        map_rel_iff' := fun {s t} => (htree_adj s t).symm }
    refine ⟨?_, ?_, ?_, fun h => absurd h h0, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, p, htp, rfl⟩ := (hmem_edges e).mp he
      exact ⟨hk.symm ▸ t.2, hk.symm ▸ p.2, fun h => D.tree.parent_ne_self t (Fin.ext h ▸ htp)⟩
    · -- No duplicate undirected edges in `TD.treeEdges`.
      have hnodup_fin : (List.finRange m).Nodup := List.nodup_finRange m
      rw [List.nodup_map_iff_inj_on]
      · -- First show `TD.treeEdges.Nodup` (no pair appears twice).
        intro e₁ he₁ e₂ he₂ hsEq
        obtain ⟨t₁, p₁, h₁, rfl⟩ := (hmem_edges e₁).mp he₁
        obtain ⟨t₂, p₂, h₂, rfl⟩ := (hmem_edges e₂).mp he₂
        rcases Sym2.eq_iff.mp hsEq with ⟨ht, hp⟩ | ⟨h12, h21⟩
        · exact Prod.ext ht hp
        · exfalso
          have hd1 := D.tree.depth_eq_succ_of_parent h₁
          have hd2 := D.tree.depth_eq_succ_of_parent h₂
          have ht1 : t₁ = p₂ := Fin.ext h12
          have ht2 : t₂ = p₁ := Fin.ext h21.symm
          rw [ht1, ← ht2] at hd1
          omega
      · refine List.Nodup.filterMap ?_ hnodup_fin
        intro a b c ha hb
        simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
        rcases ha with ⟨pa, _, rfl⟩
        rcases hb with ⟨pb, _, hEq⟩
        exact Fin.ext (congrArg Prod.fst hEq).symm
    · -- `TD.tree.IsTree` via `isoTree` from `D.tree.toSimpleGraph_isTree`.
      refine ⟨?_, ?_⟩
      · obtain ⟨t₀⟩ := D.tree.toSimpleGraph_isTree.1.nonempty
        refine { preconnected := fun s t => ?_, nonempty := ⟨isoTree.symm t₀⟩ }
        have hr := (D.tree.toSimpleGraph_isTree.1.preconnected (isoTree s) (isoTree t)).map
          isoTree.symm.toHom
        simpa using hr
      · intro v p hp
        exact D.tree.toSimpleGraph_isTree.2 (p.map isoTree.toHom) (hp.map isoTree.injective)
    · intro t v hv
      rw [show TD.bag t.1 = D.bag (t.cast hk) from hbag (t.cast hk)] at hv
      exact Finset.mem_range.mp (hD.1 (t.cast hk) hv)
    · intro v hv
      obtain ⟨t, hvt⟩ := hD.2.1 v (Finset.mem_range.mpr hv)
      exact ⟨t.cast hk.symm, by rw [show TD.bag (t.cast hk.symm).1 = D.bag t from hbag t]; exact hvt⟩
    · intro e he
      have ⟨h1, h2⟩ := hG e he
      by_cases heq : e.1 = e.2
      · obtain ⟨t, ht⟩ := hD.2.1 e.1 (Finset.mem_range.mpr h1)
        exact ⟨t.cast hk.symm, by rw [show TD.bag (t.cast hk.symm).1 = D.bag t from hbag t]; exact ht,
          by rw [← heq, show TD.bag (t.cast hk.symm).1 = D.bag t from hbag t]; exact ht⟩
      · have hadj : G.adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨t, ht1, ht2⟩ := hD.2.2.1 e.1 (Finset.mem_range.mpr h1) e.2 (Finset.mem_range.mpr h2) hadj
        exact ⟨t.cast hk.symm, by rw [show TD.bag (t.cast hk.symm).1 = D.bag t from hbag t]; exact ht1,
          by rw [show TD.bag (t.cast hk.symm).1 = D.bag t from hbag t]; exact ht2⟩
    · intro v hv
      have hconn := hD.2.2.2 v (Finset.mem_range.mpr hv)
      have hmem_iff : ∀ t : Fin TD.k, v ∈ TD.bag t.1 ↔ v ∈ D.bag (t.cast hk) := fun t => by
        rw [show TD.bag t.1 = D.bag (t.cast hk) from hbag (t.cast hk)]
      let f : D.tree.toSimpleGraph.induce {t : Fin m | v ∈ D.bag t} →g
          TD.tree.induce {t : Fin TD.k | v ∈ TD.bag t.1} :=
        ⟨fun x => ⟨x.1.cast hk.symm, (hmem_iff (x.1.cast hk.symm)).mpr (by
            have : (x.1.cast hk.symm).cast hk = x.1 := by ext; rfl
            rw [this]; exact x.2)⟩,
          fun {a b} hab => (htree_adj _ _).mpr (by
            have ha : (a.1.cast hk.symm).cast hk = a.1 := Fin.ext rfl
            have hb : (b.1.cast hk.symm).cast hk = b.1 := Fin.ext rfl
            change D.tree.toSimpleGraph.Adj ((a.1.cast hk.symm).cast hk) ((b.1.cast hk.symm).cast hk)
            rw [ha, hb]; exact hab)⟩
      obtain ⟨⟨t₀, ht₀⟩⟩ := hconn.nonempty
      refine { preconnected := fun x y => ?_,
               nonempty := ⟨f ⟨t₀, ht₀⟩⟩ }
      have hr := (hconn.preconnected ⟨x.1.cast hk, (hmem_iff x.1).mp x.2⟩
        ⟨y.1.cast hk, (hmem_iff y.1).mp y.2⟩).map f
      have hx : f ⟨x.1.cast hk, (hmem_iff x.1).mp x.2⟩ = x := Subtype.ext (by ext; rfl)
      have hy : f ⟨y.1.cast hk, (hmem_iff y.1).mp y.2⟩ = y := Subtype.ext (by ext; rfl)
      rwa [hx, hy] at hr

lemma rootedTDToTreeDecomp_width {G : Graph} {m : ℕ} {D : RootedTD (Fin m)} {k : ℕ}
    (hw : D.WidthAtMost k) :
    ∀ t : Fin (rootedTDToTreeDecomp G D).k, ((rootedTDToTreeDecomp G D).bag t.1).card ≤ k + 1 := by
  intro t
  by_cases h0 : G.n = 0
  · have ht0 : t.1 = 0 := by
      have := t.2
      simp [rootedTDToTreeDecomp, h0, TreeDecomp.k] at this
      omega
    simp [rootedTDToTreeDecomp, h0, TreeDecomp.bag, ht0]
  · let TD : TreeDecomp :=
      { bags := (List.finRange m).map fun s => (D.bag s).toList
        treeEdges := (List.finRange m).filterMap fun s =>
          (D.tree.parent s).map fun p => (s.1, p.1) }
    have hEq : rootedTDToTreeDecomp G D = TD := by
      simp [rootedTDToTreeDecomp, h0, TD]
    have hk : TD.k = m := by simp [TD, TreeDecomp.k]
    let idx : ℕ := t.1
    have ht_lt : idx < m := by
      have h := t.2
      change idx < (rootedTDToTreeDecomp G D).k at h
      rw [hEq, hk] at h
      exact h
    have hbag : (rootedTDToTreeDecomp G D).bag idx = D.bag ⟨idx, ht_lt⟩ := by
      rw [hEq]
      ext v
      simp [TD, TreeDecomp.bag, ht_lt]
    change ((rootedTDToTreeDecomp G D).bag idx).card ≤ k + 1
    rw [hbag]
    exact hw ⟨idx, ht_lt⟩

/-- Exact equivalence between `TreewidthAtMost G.adj (Finset.range G.n) k` and existence of a
valid statement `MinorDecomp.TreeDecomp` of `G` with all bags of size `≤ k + 1`. -/
theorem treewidthAtMost_iff_exists_treeDecomp {G : Graph} (hG : G.IsValid) (k : ℕ) :
    TreewidthAtMost G.adj (Finset.range G.n) k ↔
      ∃ D : TreeDecomp, D.IsTreeDecomposition G ∧ ∀ t : Fin D.k, (D.bag t.1).card ≤ k + 1 := by
  constructor
  · rintro ⟨m, D, hD, hw⟩
    exact ⟨rootedTDToTreeDecomp G D, rootedTDToTreeDecomp_isTreeDecomposition hG hD,
      rootedTDToTreeDecomp_width hw⟩
  · rintro ⟨D, hD, hw⟩
    exact ⟨D.k, treeDecompToRootedTD hD, treeDecompToRootedTD_isRootedTD hD,
      treeDecompToRootedTD_widthAtMost hD hw⟩

end TreeDecompBridge

/-! ## Boundaried graphs and boundaried tree decompositions (`[Dyn2023, App. A.1, Def 15]`) -/

/-- **Definition 15 (boundaried graph)** (`[Dyn2023, App. A.1]`):
an undirected graph `(G, verts)` together with a boundary `bnd ⊆ verts` having no edges with both
endpoints in `bnd`. -/
structure BoundariedGraph where
  G : SimpleGraph ℕ
  verts : Finset ℕ
  bnd : Finset ℕ
  bnd_sub : bnd ⊆ verts
  no_bnd_edges : ∀ u ∈ bnd, ∀ v ∈ bnd, ¬ G.Adj u v

/-- **Definition 15 (boundaried tree decomposition)** (`[Dyn2023, App. A.1]`):
an annotated tree decomposition `(T, bag, edges)` together with a boundary `bnd`. -/
structure BoundariedTD (V : Type*) extends AnnotatedTD V where
  bnd : Finset ℕ

namespace BoundariedTD

variable {V : Type*}

/-- Treat a plain `AnnotatedTD` as a `BoundariedTD` with empty boundary. -/
def ofAnnotatedTD (A : AnnotatedTD V) : BoundariedTD V :=
  { toAnnotatedTD := A, bnd := ∅ }

/-- `BT` is a valid boundaried tree decomposition of `BG` (`[Dyn2023, App. A.1, Def 15]`):
`(T, bag, edges)` is an annotated TD of `(BG.G, BG.verts)`, `BG.bnd ⊆ bag(root)`, and
`BT.bnd = BG.bnd`. -/
def IsBoundariedTD [Fintype V] [DecidableEq V] (BG : BoundariedGraph) (BT : BoundariedTD V) : Prop :=
  BT.toAnnotatedTD.IsAnnotatedTD BG.G BG.verts ∧
  BG.bnd ⊆ BT.bag BT.tree.root ∧
  BT.bnd = BG.bnd

/-- Adhesion of `x` in a boundaried tree decomposition:
redefines the root adhesion to `BT.bnd`, and uses `bag(x) ∩ bag(parent x)` for non-root nodes. -/
def bAdhesion (BT : BoundariedTD V) (x : V) : Finset ℕ :=
  match BT.tree.parent x with
  | none => BT.bnd
  | some p => BT.bag x ∩ BT.bag p

lemma bAdhesion_root (BT : BoundariedTD V) : BT.bAdhesion BT.tree.root = BT.bnd := by
  unfold bAdhesion
  rw [BT.tree.parent_root]

lemma bAdhesion_eq_adhesion_of_ne_root (BT : BoundariedTD V) {x : V} (hx : x ≠ BT.tree.root) :
    BT.bAdhesion x = BT.adhesion x := by
  unfold bAdhesion RootedTD.adhesion
  cases hp : BT.tree.parent x with
  | none => exact absurd (BT.tree.parent_eq_none_iff.mp hp) hx
  | some p => rfl

lemma bAdhesion_ofAnnotatedTD (A : AnnotatedTD V) (x : V) :
    (ofAnnotatedTD A).bAdhesion x = A.adhesion x := by
  unfold bAdhesion RootedTD.adhesion ofAnnotatedTD
  cases A.tree.parent x <;> rfl

lemma bAdhesion_subset_bag [Fintype V] [DecidableEq V] {BG : BoundariedGraph}
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) (x : V) :
    BT.bAdhesion x ⊆ BT.bag x := by
  unfold bAdhesion
  cases hp : BT.tree.parent x with
  | none =>
    rw [BT.tree.parent_eq_none_iff.mp hp, hBT.2.2]
    exact hBT.2.1
  | some p => exact Finset.inter_subset_left

/-- Boundaried component `cmp_BT(x) = bags(subtree x) \ bAdhesion(x)`. -/
noncomputable def bComponent [Fintype V] [DecidableEq V] (BT : BoundariedTD V) (x : V) : Finset ℕ :=
  BT.bags (BT.tree.subtree x) \ BT.bAdhesion x

lemma bComponent_eq_component_of_ne_root [Fintype V] [DecidableEq V] (BT : BoundariedTD V)
    {x : V} (hx : x ≠ BT.tree.root) :
    BT.bComponent x = BT.component x := by
  unfold bComponent RootedTD.component
  rw [BT.bAdhesion_eq_adhesion_of_ne_root hx]

/-- The boundaried graph `G_x` induced by node `x` (`[Dyn2023, App. A.1]`): vertices
`⋃_{y ∈ subtree x} bag(y)`, edges `⋃_{y ∈ subtree x} edges(y)`, and boundary `bAdhesion(x)`. -/
noncomputable def inducedBG [Fintype V] [DecidableEq V] {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (x : V) : BoundariedGraph where
  G := {
    Adj := fun u v => u ≠ v ∧ ∃ y ∈ BT.tree.subtree x, s(u, v) ∈ BT.edges y
    symm := ⟨fun _ _ ⟨hne, y, hy, he⟩ => ⟨hne.symm, y, hy, by rwa [Sym2.eq_swap]⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  verts := BT.bags (BT.tree.subtree x)
  bnd := BT.bAdhesion x
  bnd_sub := (BT.bAdhesion_subset_bag hBT x).trans (fun v hv =>
    (BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hv⟩)
  no_bnd_edges := by
    intro u hu v hv ⟨_, y, hy, he⟩
    obtain ⟨hD, hAe⟩ := hBT.1
    obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hAe y s(u, v)).mp he
    have hadj_uv : BG.G.Adj u v := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_ab
      · exact hadj_ab.symm
    have htop_uv : BT.toRootedTD.topEdgeNode hD
        (hD.1 x (BT.bAdhesion_subset_bag hBT x hu))
        (hD.1 x (BT.bAdhesion_subset_bag hBT x hv)) = y := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htop
      · have hspec := BT.toRootedTD.topEdgeNode_spec hD ha hb hadj_ab
        have hspec' := BT.toRootedTD.topEdgeNode_spec hD hb ha hadj_ab.symm
        have h1 := hspec.2 _ hspec'.1.2 hspec'.1.1
        have h2 := hspec'.2 _ hspec.1.2 hspec.1.1
        exact (BT.tree.ancestor_antisymm h1 h2).symm.trans htop
    unfold bAdhesion at hu hv
    cases hp : BT.tree.parent x with
    | none =>
      rw [hp, hBT.2.2] at hu hv
      exact BG.no_bnd_edges u hu v hv hadj_uv
    | some p =>
      rw [hp] at hu hv
      have hup : u ∈ BT.bag p := (Finset.mem_inter.mp hu).2
      have hvp : v ∈ BT.bag p := (Finset.mem_inter.mp hv).2
      have hspec := BT.toRootedTD.topEdgeNode_spec hD
        (hD.1 p hup) (hD.1 p hvp) hadj_uv
      have hyp : BT.tree.Ancestor y p := htop_uv ▸ hspec.2 p hup hvp
      have hxy : BT.tree.Ancestor x y := (BT.tree.mem_subtree_iff).mp hy
      have hxp : BT.tree.Ancestor x p := BT.tree.ancestor_trans hxy hyp
      have h1 := BT.tree.depth_le_of_ancestor hxp
      have h2 := BT.tree.depth_eq_succ_of_parent hp
      omega

/-- The subtree rooted at `x` as a `RootedTree {y // y ∈ subtree x}`. -/
noncomputable def subtreeRootedTree [Fintype V] [DecidableEq V] (T : RootedTree V) (x : V) :
    RootedTree {y : V // y ∈ T.subtree x} := by
  let par : {y : V // y ∈ T.subtree x} → Option {y : V // y ∈ T.subtree x} := fun y =>
    if hyx : y.1 = x then none
    else
      match hp : T.parent y.1 with
      | none => none
      | some p => some ⟨p, (T.mem_subtree_iff).mpr
          (T.ancestor_parent_of_ne ((T.mem_subtree_iff).mp y.2) (Ne.symm hyx) hp)⟩
  refine { root := ⟨x, T.self_mem_subtree x⟩, parent := par, parent_root := by simp [par],
           reaches_root := ?_ }
  intro y
  suffices h : ∀ d : ℕ, ∀ z (hz : z ∈ T.subtree x), T.depth z - T.depth x = d →
      ∃ k, (parentStep par)^[k] (some ⟨z, hz⟩) = some ⟨x, T.self_mem_subtree x⟩ from
    h (T.depth y.1 - T.depth x) y.1 y.2 rfl
  intro d
  induction d with
  | zero =>
    intro z hz hd
    have hxz : T.Ancestor x z := (T.mem_subtree_iff).mp hz
    have hle := T.depth_le_of_ancestor hxz
    have hEq : x = z := T.eq_of_ancestor_of_depth_eq hxz (by omega)
    exact ⟨0, congrArg some (Subtype.ext hEq.symm)⟩
  | succ d ih =>
    intro z hz hd
    have hne : z ≠ x := fun h => by rw [h] at hd; simp at hd
    have hxz : T.Ancestor x z := (T.mem_subtree_iff).mp hz
    cases hp : T.parent z with
    | none =>
      have hzr : z = T.root := T.parent_eq_none_iff.mp hp
      have : T.depth z = 0 := by rw [hzr, T.depth_root]
      omega
    | some p =>
      have hxp : T.Ancestor x p := T.ancestor_parent_of_ne hxz (Ne.symm hne) hp
      have hp_sub : p ∈ T.subtree x := (T.mem_subtree_iff).mpr hxp
      have hdp := T.depth_eq_succ_of_parent hp
      have hle := T.depth_le_of_ancestor hxp
      obtain ⟨k, hk⟩ := ih p hp_sub (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep1 : parentStep par (some ⟨z, hz⟩) = some ⟨p, hp_sub⟩ := by
        change par ⟨z, hz⟩ = some ⟨p, hp_sub⟩
        dsimp only [par]
        simp only [hne, ↓reduceDIte]
        generalize_proofs hpf
        revert hpf
        rw [hp]
        intro _
        rfl
      rw [hstep1]
      exact hk

/-- The induced boundaried tree decomposition `(T_x, bag_x, edges_x)` on `subtree x`
(`[Dyn2023, App. A.1]`). -/
noncomputable def inducedSubTD [Fintype V] [DecidableEq V] (BT : BoundariedTD V) (x : V) :
    BoundariedTD {y : V // y ∈ BT.tree.subtree x} where
  tree := subtreeRootedTree BT.tree x
  bag y := BT.bag y.1
  edges y := BT.edges y.1
  bnd := BT.bAdhesion x

lemma subtreeRootedTree_ancestor_iff [Fintype V] [DecidableEq V] (T : RootedTree V) (x : V)
    {a b : {y : V // y ∈ T.subtree x}} :
    (subtreeRootedTree T x).Ancestor a b ↔ T.Ancestor a.1 b.1 := by
  have hpar_of_ne : ∀ (y : {y : V // y ∈ T.subtree x}) (hne : y.1 ≠ x) (p : V) (hp : T.parent y.1 = some p),
      (subtreeRootedTree T x).parent y = some ⟨p, (T.mem_subtree_iff).mpr
        (T.ancestor_parent_of_ne ((T.mem_subtree_iff).mp y.2) (Ne.symm hne) hp)⟩ := by
    intro y hne p hp
    dsimp only [subtreeRootedTree]
    simp only [hne, ↓reduceDIte]
    generalize_proofs hpf
    revert hpf
    rw [hp]
    intro _
    rfl
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero =>
      have : b = a := Option.some.inj hk
      exact this ▸ T.ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change (subtreeRootedTree T x).step^[k] ((subtreeRootedTree T x).parent b) = some a at hk
      by_cases hbx : b.1 = x
      · have hnone : (subtreeRootedTree T x).parent b = none := by
          dsimp only [subtreeRootedTree]; simp [hbx]
        rw [hnone, (subtreeRootedTree T x).step_iterate_none] at hk
        cases hk
      · cases hp : T.parent b.1 with
        | none =>
          have hxr : b.1 = T.root := T.parent_eq_none_iff.mp hp
          have hxb : T.Ancestor x b.1 := (T.mem_subtree_iff).mp b.2
          have := T.ancestor_antisymm hxb (hxr ▸ T.root_ancestor x)
          exact absurd this.symm hbx
        | some p =>
          rw [hpar_of_ne b hbx p hp] at hk
          exact T.ancestor_trans (ih hk) (T.ancestor_of_parent hp)
  · rintro ⟨k, hk⟩
    induction k generalizing b with
    | zero =>
      have : b = a := Subtype.ext (Option.some.inj hk)
      exact this ▸ (subtreeRootedTree T x).ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change T.step^[k] (T.parent b.1) = some a.1 at hk
      cases hp : T.parent b.1 with
      | none => rw [hp, T.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hp] at hk
        have hbx : b.1 ≠ x := by
          intro hEq
          have hap : T.Ancestor a.1 p := ⟨k, hk⟩
          have hxa : T.Ancestor x a.1 := (T.mem_subtree_iff).mp a.2
          have hxp : T.Ancestor x p := T.ancestor_trans hxa hap
          have h1 := T.depth_le_of_ancestor hxp
          have h2 := T.depth_eq_succ_of_parent (hEq ▸ hp)
          omega
        have hp_sub : p ∈ T.subtree x :=
          (T.mem_subtree_iff).mpr (T.ancestor_parent_of_ne ((T.mem_subtree_iff).mp b.2) (Ne.symm hbx) hp)
        exact (subtreeRootedTree T x).ancestor_trans
          (ih (b := ⟨p, hp_sub⟩) hk)
          ((subtreeRootedTree T x).ancestor_of_parent (hpar_of_ne b hbx p hp))

/-- `(T_x, bag_x, edges_x)` is a valid boundaried tree decomposition of `G_x`
(`[Dyn2023, App. A.1]`). -/
theorem inducedSubTD_isBoundariedTD [Fintype V] [DecidableEq V] {BG : BoundariedGraph}
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) (x : V) :
    (BT.inducedSubTD x).IsBoundariedTD (BT.inducedBG hBT x) := by
  have ⟨⟨hD, hAe⟩, _, _⟩ := hBT
  have hD_sub : (BT.inducedSubTD x).toRootedTD.IsRootedTD (BT.inducedBG hBT x).G
      (BT.inducedBG hBT x).verts := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y v hv
      exact (BT.mem_bags_iff).mpr ⟨y.1, y.2, hv⟩
    · intro v hv
      obtain ⟨y, hy, hvy⟩ := (BT.mem_bags_iff).mp hv
      exact ⟨⟨y, hy⟩, hvy⟩
    · intro u _ v _ ⟨_, y, hy, he⟩
      obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hAe y s(u, v)).mp he
      have hspec := BT.toRootedTD.topEdgeNode_spec hD ha hb hadj_ab
      rw [htop] at hspec
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨y, hy⟩, hspec.1.1, hspec.1.2⟩
      · exact ⟨⟨y, hy⟩, hspec.1.2, hspec.1.1⟩
    · -- Connectedness of `{y ∈ subtree x | v ∈ bag y}` in `subtreeRootedTree`.
      intro v hv
      obtain ⟨y₀, hy₀, hvy₀⟩ := (BT.mem_bags_iff).mp hv
      have hvVG : v ∈ BG.verts := hD.1 y₀ hvy₀
      let S : Set {y : V // y ∈ BT.tree.subtree x} := {y | v ∈ BT.bag y.1}
      -- Let `top_sub` be `x` if `v ∈ bag x`, else `BT.topNode hD hvVG` (which lies in `subtree x`!).
      have htop_mem : ∃ r₀ : {y : V // y ∈ BT.tree.subtree x},
          r₀ ∈ S ∧ ∀ y : {y : V // y ∈ BT.tree.subtree x}, y ∈ S →
            (subtreeRootedTree BT.tree x).Ancestor r₀ y := by
        by_cases hvx : v ∈ BT.bag x
        · exact ⟨⟨x, BT.tree.self_mem_subtree x⟩, hvx, fun y _ =>
            (subtreeRootedTree BT.tree x).root_ancestor y⟩
        · have htop_anc : BT.tree.Ancestor (BT.toRootedTD.topNode hD hvVG) y₀ :=
            BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvy₀
          have hxy₀ : BT.tree.Ancestor x y₀ := (BT.tree.mem_subtree_iff).mp hy₀
          have htop_in : BT.toRootedTD.topNode hD hvVG ∈ BT.tree.subtree x := by
            rw [BT.tree.mem_subtree_iff]
            rcases BT.tree.ancestor_total htop_anc hxy₀ with h | h
            · exact absurd (BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG h hxy₀ hvy₀) hvx
            · exact h
          refine ⟨⟨BT.toRootedTD.topNode hD hvVG, htop_in⟩,
            BT.toRootedTD.topNode_mem_bag hD hvVG, fun y hy => ?_⟩
          exact (subtreeRootedTree_ancestor_iff BT.tree x).mpr
            (BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hy)
      obtain ⟨r₀, hr₀S, hr₀anc⟩ := htop_mem
      have hreach : ∀ y : {y : {z : V // z ∈ BT.tree.subtree x} // y ∈ S},
          ((subtreeRootedTree BT.tree x).toSimpleGraph.induce S).Reachable ⟨r₀, hr₀S⟩ y := by
        rintro ⟨y, hyS⟩
        obtain ⟨k, hk⟩ := hr₀anc y hyS
        induction k generalizing y with
        | zero =>
          have : y = r₀ := Option.some.inj hk
          subst this
          exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          rw [Function.iterate_succ_apply] at hk
          change (subtreeRootedTree BT.tree x).step^[m] ((subtreeRootedTree BT.tree x).parent y) = some r₀ at hk
          cases hp : (subtreeRootedTree BT.tree x).parent y with
          | none => rw [hp, (subtreeRootedTree BT.tree x).step_iterate_none] at hk; cases hk
          | some p =>
            rw [hp] at hk
            have hr₀p : (subtreeRootedTree BT.tree x).Ancestor r₀ p := ⟨m, hk⟩
            have hpS : p ∈ S := by
              have h1 := (subtreeRootedTree_ancestor_iff BT.tree x).mp hr₀p
              have h2 := (subtreeRootedTree_ancestor_iff BT.tree x).mp
                ((subtreeRootedTree BT.tree x).ancestor_of_parent hp)
              have htop_r₀ := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hr₀S
              exact BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG
                (BT.tree.ancestor_trans htop_r₀ h1) h2 hyS
            have hadj_py : ((subtreeRootedTree BT.tree x).toSimpleGraph.induce S).Adj
                ⟨p, hpS⟩ ⟨y, hyS⟩ := Or.inr hp
            exact (ih p hpS hk).trans hadj_py.reachable
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b),
              nonempty := ⟨⟨r₀, hr₀S⟩⟩ }
  refine ⟨⟨hD_sub, fun y e => ?_⟩, BT.bAdhesion_subset_bag hBT x, rfl⟩
  constructor
  · intro he
    obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hAe y.1 e).mp he
    have hspec := BT.toRootedTD.topEdgeNode_spec hD ha hb hadj_ab
    rw [htop] at hspec
    have ha_sub : a ∈ (BT.inducedBG hBT x).verts := (BT.mem_bags_iff).mpr ⟨y.1, y.2, hspec.1.1⟩
    have hb_sub : b ∈ (BT.inducedBG hBT x).verts := (BT.mem_bags_iff).mpr ⟨y.1, y.2, hspec.1.2⟩
    have hadj_sub : (BT.inducedBG hBT x).G.Adj a b :=
      ⟨BG.G.ne_of_adj hadj_ab, y.1, y.2, hsym ▸ he⟩
    refine ⟨a, ha_sub, b, hb_sub, ha_sub, hb_sub, hadj_sub, hsym, ?_⟩
    have hspec_sub := (BT.inducedSubTD x).toRootedTD.topEdgeNode_spec hD_sub ha_sub hb_sub hadj_sub
    have h1 := hspec_sub.2 y hspec.1.1 hspec.1.2
    have h2 : (subtreeRootedTree BT.tree x).Ancestor y
        ((BT.inducedSubTD x).toRootedTD.topEdgeNode hD_sub ha_sub hb_sub) := by
      rw [subtreeRootedTree_ancestor_iff]
      exact hspec.2 _ hspec_sub.1.1 hspec_sub.1.2
    exact (subtreeRootedTree BT.tree x).ancestor_antisymm h1 h2
  · rintro ⟨a, _, b, _, ha_sub, hb_sub, ⟨hne_ab, z, hz, hez⟩, rfl, htop_sub⟩
    obtain ⟨u, _, v, _, hu, hv, hadj_uv, hsym, htop_z⟩ := (hAe z s(a, b)).mp hez
    have hspec := BT.toRootedTD.topEdgeNode_spec hD hu hv hadj_uv
    rw [htop_z] at hspec
    have hspec_sub := (BT.inducedSubTD x).toRootedTD.topEdgeNode_spec hD_sub ha_sub hb_sub
      ⟨hne_ab, z, hz, hez⟩
    rw [htop_sub] at hspec_sub
    have haz : a ∈ BT.bag z ∧ b ∈ BT.bag z := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hspec.1
      · exact ⟨hspec.1.2, hspec.1.1⟩
    have h1 : (subtreeRootedTree BT.tree x).Ancestor y ⟨z, hz⟩ := hspec_sub.2 ⟨z, hz⟩ haz.1 haz.2
    have h2 : (subtreeRootedTree BT.tree x).Ancestor ⟨z, hz⟩ y := by
      rw [subtreeRootedTree_ancestor_iff]
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hspec.2 y.1 hspec_sub.1.1 hspec_sub.1.2
      · exact hspec.2 y.1 hspec_sub.1.2 hspec_sub.1.1
    have hyz : y = ⟨z, hz⟩ := (subtreeRootedTree BT.tree x).ancestor_antisymm h1 h2
    change s(a, b) ∈ BT.edges y.1
    rw [congrArg Subtype.val hyz]
    exact hez

end BoundariedTD

/-! ## Tree decomposition automata (`[Dyn2023, App. A.1, Def 16]`) -/

/-- **Definition 16 (deterministic tree decomposition automaton)** (`[Dyn2023, App. A.1]`): a tuple
`(accept, init, trans)` over state space `Q` for width `ℓ`. Nodes with one child pass `none` as the
seventh argument `q'' : Option Q` (representing `⊥`). -/
structure DetTDAutomaton (ℓ : ℕ) (Q : Type*) where
  accept : Q → Prop
  init : BoundariedGraph → Q
  trans : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset (Sym2 ℕ) → Q → Option Q → Q

/-- Symmetry of a deterministic tree decomposition automaton with respect to swapping the two
children (`[Dyn2023, App. A.1]`). -/
def DetTDAutomaton.IsSymmetric {ℓ : ℕ} {Q : Type*} (A : DetTDAutomaton ℓ Q) : Prop :=
  ∀ B X Y Z J q₁ q₂, A.trans B X Y Z J q₁ (some q₂) = A.trans B X Z Y J q₂ (some q₁)

/-- A valid run `ρ : V → Q` of a deterministic TD automaton `A` on a binary boundaried TD `BT`
(`[Dyn2023, App. A.1, Def 16]`). -/
def DetTDAutomaton.IsRun {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : DetTDAutomaton ℓ Q) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (ρ : V → Q) : Prop :=
  (∀ l : V, BT.tree.children l = ∅ → ρ l = A.init (BT.inducedBG hBT l)) ∧
  (∀ x y : V, BT.tree.children x = {y} →
    ρ x = A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ y) none) ∧
  (∀ x y z : V, y ≠ z → BT.tree.children x = {y, z} →
    ρ x = A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
      (BT.edges x) (ρ y) (some (ρ z)) ∨
    ρ x = A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion z) (BT.bAdhesion y)
      (BT.edges x) (ρ z) (some (ρ y)))

/-- Helper: in a binary rooted tree, every node has `0`, `1`, or `2` children. -/
lemma RootedTree.binary_children_cases {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} (hbin : T.IsBinary) (x : V) :
    T.children x = ∅ ∨
    (∃ y : V, T.children x = {y}) ∨
    (∃ y z : V, y ≠ z ∧ T.children x = {y, z}) := by
  have hle : (T.children x).card ≤ 2 := hbin x
  by_cases h0 : (T.children x).card = 0
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · by_cases h1 : (T.children x).card = 1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      exact Or.inr (Or.inl ⟨y, hy⟩)
    · have h2 : (T.children x).card = 2 := by omega
      obtain ⟨y, z, hne, hyz⟩ := Finset.card_eq_two.mp h2
      exact Or.inr (Or.inr ⟨y, z, hne, hyz⟩)

/-- Every symmetric deterministic TD automaton has a **unique** run on every binary boundaried
tree decomposition (`[Dyn2023, App. A.1, Def 16]`). -/
theorem DetTDAutomaton.exists_unique_run {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) :
    ∃! ρ : V → Q, A.IsRun BT hBT ρ := by
  classical
  -- Construct `ρ` by strong recursion on `BT.tree.height x` (children have strictly smaller height).
  have hch_lt : ∀ {x y : V}, y ∈ BT.tree.children x → BT.tree.height y < BT.tree.height x := by
    intro x y hy
    have hle : BT.tree.height y ≤ (BT.tree.children x).sup BT.tree.height :=
      Finset.le_sup (f := BT.tree.height) hy
    rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]
    omega
  -- Existence by induction on `n = max height` (building `ρ` on `{x | height x ≤ n}`).
  have hex : ∀ n : ℕ, ∃ ρ : V → Q,
      (∀ l : V, BT.tree.height l ≤ n → BT.tree.children l = ∅ →
        ρ l = A.init (BT.inducedBG hBT l)) ∧
      (∀ x y : V, BT.tree.height x ≤ n → BT.tree.children x = {y} →
        ρ x = A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ y) none) ∧
      (∀ x y z : V, BT.tree.height x ≤ n → y ≠ z → BT.tree.children x = {y, z} →
        ρ x = A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
          (BT.edges x) (ρ y) (some (ρ z))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x => A.init (BT.inducedBG hBT x), ?_, ?_, ?_⟩
      · intro l _ _; rfl
      · intro x _ hx _; exfalso; have := BT.tree.one_le_height x; omega
      · intro x _ _ hx _ _; exfalso; have := BT.tree.one_le_height x; omega
    | succ n ih =>
      obtain ⟨ρ₀, h0_leaf, h0_one, h0_two⟩ := ih
      let ρ : V → Q := fun x =>
        if BT.tree.height x ≤ n then ρ₀ x
        else if BT.tree.children x = ∅ then A.init (BT.inducedBG hBT x)
        else if h1 : ∃ y, BT.tree.children x = {y} then
          let y := Classical.choose h1
          A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ₀ y) none
        else if h2 : ∃ y z, y ≠ z ∧ BT.tree.children x = {y, z} then
          let y := Classical.choose h2
          let z := Classical.choose (Classical.choose_spec h2)
          A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
            (BT.edges x) (ρ₀ y) (some (ρ₀ z))
        else ρ₀ x
      have hρ_le : ∀ w, BT.tree.height w ≤ n → ρ w = ρ₀ w := fun w hw => by
        simp [ρ, hw]
      refine ⟨ρ, ?_, ?_, ?_⟩
      · intro l hl hleaf
        by_cases hln : BT.tree.height l ≤ n
        · rw [hρ_le l hln]; exact h0_leaf l hln hleaf
        · simp [ρ, hln, hleaf]
      · intro x y hx hch
        have hy_le : BT.tree.height y ≤ n := by
          have := hch_lt (x := x) (y := y) (by rw [hch]; exact Finset.mem_singleton_self y)
          omega
        rw [hρ_le y hy_le]
        by_cases hxn : BT.tree.height x ≤ n
        · rw [hρ_le x hxn]; exact h0_one x y hxn hch
        · have hne0 : BT.tree.children x ≠ ∅ := by rw [hch]; exact Finset.singleton_ne_empty y
          have h1 : ∃ y', BT.tree.children x = {y'} := ⟨y, hch⟩
          have hy' : Classical.choose h1 = y := by
            have hspec := Classical.choose_spec h1
            exact (Finset.singleton_inj.mp (hch.symm.trans hspec)).symm
          dsimp only [ρ]
          simp only [hxn, ↓reduceIte, hne0, h1, ↓reduceDIte, hy']
      · intro x y z hx hne hch
        have hy_le : BT.tree.height y ≤ n := by
          have := hch_lt (x := x) (y := y) (by rw [hch]; simp)
          omega
        have hz_le : BT.tree.height z ≤ n := by
          have := hch_lt (x := x) (y := z) (by rw [hch]; simp)
          omega
        rw [hρ_le y hy_le, hρ_le z hz_le]
        by_cases hxn : BT.tree.height x ≤ n
        · rw [hρ_le x hxn]; exact h0_two x y z hxn hne hch
        · have hne0 : BT.tree.children x ≠ ∅ := by rw [hch]; simp
          have hne1 : ¬ ∃ y', BT.tree.children x = {y'} := by
            rintro ⟨y', hy'⟩
            have hc1 : (BT.tree.children x).card = 1 := by rw [hy']; simp
            have hc2 : (BT.tree.children x).card = 2 := by rw [hch, Finset.card_pair hne]
            omega
          have h2 : ∃ y' z', y' ≠ z' ∧ BT.tree.children x = {y', z'} := ⟨y, z, hne, hch⟩
          dsimp only [ρ]
          simp only [hxn, ↓reduceIte, hne0, hne1, h2, ↓reduceDIte]
          let y' := Classical.choose h2
          let z' := Classical.choose (Classical.choose_spec h2)
          have hspec := Classical.choose_spec (Classical.choose_spec h2)
          have hpair : ({y', z'} : Finset V) = {y, z} := hspec.2.symm.trans hch
          have hy'_mem : y' ∈ ({y, z} : Finset V) := by rw [← hpair]; simp
          have hz'_mem : z' ∈ ({y, z} : Finset V) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'_mem hz'_mem
          change A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y') (BT.bAdhesion z')
            (BT.edges x) (ρ₀ y') (some (ρ₀ z')) = _
          rcases hy'_mem with hy'y | hy'z
          · rcases hz'_mem with hz'y | hz'z
            · exact absurd (hy'y.trans hz'y.symm) hspec.1
            · rw [hy'y, hz'z]
          · rcases hz'_mem with hz'y | hz'z
            · rw [hy'z, hz'y]
              exact hsym _ _ _ _ _ _ _
            · exact absurd (hy'z.trans hz'z.symm) hspec.1
  let hMax := Finset.univ.sup BT.tree.height
  obtain ⟨ρ, hleaf, hone, htwo⟩ := hex hMax
  have hle_max : ∀ x : V, BT.tree.height x ≤ hMax := fun x => Finset.le_sup (Finset.mem_univ x)
  refine ⟨ρ, ⟨fun l hl => hleaf l (hle_max l) hl,
              fun x y hxy => hone x y (hle_max x) hxy,
              fun x y z hne hxyz => Or.inl (htwo x y z (hle_max x) hne hxyz)⟩, ?_⟩
  -- Uniqueness by strong induction on `BT.tree.height x`.
  intro ρ' hρ'
  funext x
  suffices h : ∀ d : ℕ, ∀ w : V, BT.tree.height w ≤ d → ρ' w = ρ w from h (BT.tree.height x) x le_rfl
  intro d
  induction d with
  | zero =>
    intro w hw; exfalso; have := BT.tree.one_le_height w; omega
  | succ d ih =>
    intro w hw
    rcases BT.tree.binary_children_cases hbin w with h0 | ⟨y, h1⟩ | ⟨y, z, hne, h2⟩
    · rw [hρ'.1 w h0, hleaf w (hle_max w) h0]
    · have hy_lt := hch_lt (x := w) (y := y) (by rw [h1]; simp)
      rw [hρ'.2.1 w y h1, hone w y (hle_max w) h1, ih y (by omega)]
    · have hy_lt := hch_lt (x := w) (y := y) (by rw [h2]; simp)
      have hz_lt := hch_lt (x := w) (y := z) (by rw [h2]; simp)
      rw [htwo w y z (hle_max w) hne h2]
      rcases hρ'.2.2 w y z hne h2 with h | h
      · rw [h, ih y (by omega), ih z (by omega)]
      · rw [h, ih y (by omega), ih z (by omega), hsym]

/-- The canonical run `ρ_A : V → Q` of a symmetric deterministic TD automaton `A` on a binary
boundaried TD `BT`. -/
noncomputable def DetTDAutomaton.run {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) : V → Q :=
  Classical.choose (A.exists_unique_run hsym BT hBT hbin).exists

lemma DetTDAutomaton.run_isRun {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) :
    A.IsRun BT hBT (A.run hsym BT hBT hbin) :=
  Classical.choose_spec (A.exists_unique_run hsym BT hBT hbin).exists

lemma DetTDAutomaton.eq_run_of_isRun {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) {BG : BoundariedGraph}
    (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary)
    {ρ : V → Q} (hρ : A.IsRun BT hBT ρ) :
    ρ = A.run hsym BT hBT hbin :=
  (A.exists_unique_run hsym BT hBT hbin).unique hρ (A.run_isRun hsym BT hBT hbin)

/-- **Definition 16 (nondeterministic tree decomposition automaton)** (`[Dyn2023, App. A.1]`):
initial relation `init` and transition relation `trans`. -/
structure NondetTDAutomaton (ℓ : ℕ) (Q : Type*) where
  accept : Q → Prop
  init : BoundariedGraph → Q → Prop
  trans : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset (Sym2 ℕ) → Q → Option Q → Q → Prop

/-- Symmetry of a nondeterministic TD automaton in its two children. -/
def NondetTDAutomaton.IsSymmetric {ℓ : ℕ} {Q : Type*} (A : NondetTDAutomaton ℓ Q) : Prop :=
  ∀ B X Y Z J q₁ q₂ q, A.trans B X Y Z J q₁ (some q₂) q ↔ A.trans B X Z Y J q₂ (some q₁) q

/-- A valid run `ρ : V → Q` of a nondeterministic TD automaton `A`. -/
def NondetTDAutomaton.IsRun {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : NondetTDAutomaton ℓ Q) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (ρ : V → Q) : Prop :=
  (∀ l : V, BT.tree.children l = ∅ → A.init (BT.inducedBG hBT l) (ρ l)) ∧
  (∀ x y : V, BT.tree.children x = {y} →
    A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ y) none (ρ x)) ∧
  (∀ x y z : V, y ≠ z → BT.tree.children x = {y, z} →
    A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
      (BT.edges x) (ρ y) (some (ρ z)) (ρ x) ∨
    A.trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion z) (BT.bAdhesion y)
      (BT.edges x) (ρ z) (some (ρ y)) (ρ x))

/-- `A` accepts `BT` iff it has an accepting run. -/
def NondetTDAutomaton.Accepts {ℓ : ℕ} {Q : Type*} {V : Type*} [Fintype V] [DecidableEq V]
    (A : NondetTDAutomaton ℓ Q) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) : Prop :=
  ∃ ρ : V → Q, A.IsRun BT hBT ρ ∧ A.accept (ρ BT.tree.root)

/-- Standard powerset determinization of a finite-state nondeterministic TD automaton
(`[Dyn2023, App. A.1]`). -/
noncomputable def NondetTDAutomaton.determinize {ℓ : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : NondetTDAutomaton ℓ Q) : DetTDAutomaton ℓ (Finset Q) where
  accept S := ∃ q ∈ S, A.accept q
  init BG :=
    letI := Classical.decPred (fun q : Q => A.init BG q)
    Finset.univ.filter fun q => A.init BG q
  trans B X Y Z J S₁ S₂ :=
    match S₂ with
    | none =>
      letI := Classical.decPred (fun q : Q => ∃ q₁ ∈ S₁, A.trans B X Y Z J q₁ none q)
      Finset.univ.filter fun q => ∃ q₁ ∈ S₁, A.trans B X Y Z J q₁ none q
    | some S₂' =>
      letI := Classical.decPred (fun q : Q => ∃ q₁ ∈ S₁, ∃ q₂ ∈ S₂',
        A.trans B X Y Z J q₁ (some q₂) q ∨ A.trans B X Z Y J q₂ (some q₁) q)
      Finset.univ.filter fun q => ∃ q₁ ∈ S₁, ∃ q₂ ∈ S₂',
        A.trans B X Y Z J q₁ (some q₂) q ∨ A.trans B X Z Y J q₂ (some q₁) q

lemma NondetTDAutomaton.determinize_isSymmetric {ℓ : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : NondetTDAutomaton ℓ Q) : A.determinize.IsSymmetric := by
  classical
  intro B X Y Z J S₁ S₂
  ext q
  simp only [determinize, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q₁, h1, q₂, h2, h | h⟩
    · exact ⟨q₂, h2, q₁, h1, Or.inr h⟩
    · exact ⟨q₂, h2, q₁, h1, Or.inl h⟩
  · rintro ⟨q₂, h2, q₁, h1, h | h⟩
    · exact ⟨q₁, h1, q₂, h2, Or.inr h⟩
    · exact ⟨q₁, h1, q₂, h2, Or.inl h⟩

/-! ## Lemma A.1: the component-size automaton (`[Dyn2023, App. A.2]`) -/

/-- The component-size automaton `C_ℓ` (`[Dyn2023, Lemma A.1]`). -/
def cmpSizeAutomaton (ℓ : ℕ) : DetTDAutomaton ℓ ℕ where
  accept _ := True
  init BG := (BG.verts \ BG.bnd).card
  trans B X _ _ _ q' q'' := q' + q''.getD 0 + (B \ X).card

lemma cmpSizeAutomaton_isSymmetric (ℓ : ℕ) : (cmpSizeAutomaton ℓ).IsSymmetric := by
  intro _ _ _ _ _ q₁ q₂
  simp [cmpSizeAutomaton]; omega

/-- Decomposition of `bComponent x` into the margin `bag x \ bAdhesion x` and the pairwise
disjoint components `bComponent c` of the children `c ∈ children x`. -/
lemma BoundariedTD.bComponent_eq_margin_union_children {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) (x : V) :
    BT.bComponent x =
      (BT.bag x \ BT.bAdhesion x) ∪ (BT.tree.children x).biUnion BT.bComponent := by
  have hD := hBT.1.1
  ext v
  simp only [BoundariedTD.bComponent, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
    BT.mem_bags_iff, BT.tree.mem_subtree_iff, BT.tree.mem_children_iff]
  constructor
  · rintro ⟨⟨s, hxs, hvs⟩, hvNotAdh⟩
    by_cases hvx : v ∈ BT.bag x
    · exact Or.inl ⟨hvx, hvNotAdh⟩
    · right
      have hne_xs : x ≠ s := fun h => hvx (h ▸ hvs)
      -- Find the unique child `c` of `x` on the path from `s` to `x`.
      have hex_c : ∃ c : V, BT.tree.parent c = some x ∧ BT.tree.Ancestor c s := by
        rcases hxs with ⟨k, hk⟩
        cases k with
        | zero => exact absurd (Option.some.inj hk).symm hne_xs
        | succ m =>
          suffices h : ∀ n : ℕ, ∀ w : V, BT.tree.step^[n + 1] (some w) = some x →
              ∃ c : V, BT.tree.parent c = some x ∧ BT.tree.Ancestor c w from h m s hk
          intro n
          induction n with
          | zero => intro w hw; exact ⟨w, hw, BT.tree.ancestor_refl w⟩
          | succ n ih =>
            intro w hw
            rw [Function.iterate_succ_apply] at hw
            change BT.tree.step^[n + 1] (BT.tree.parent w) = some x at hw
            cases hp : BT.tree.parent w with
            | none => rw [hp, BT.tree.step_iterate_none] at hw; cases hw
            | some p =>
              rw [hp] at hw
              obtain ⟨c, hcx, hcp⟩ := ih p hw
              exact ⟨c, hcx, BT.tree.ancestor_trans hcp (BT.tree.ancestor_of_parent hp)⟩
      obtain ⟨c, hcx, hcs⟩ := hex_c
      refine ⟨c, hcx, ⟨s, hcs, hvs⟩, ?_⟩
      intro hvAdhC
      unfold BoundariedTD.bAdhesion at hvAdhC
      rw [hcx] at hvAdhC
      exact hvx (Finset.mem_inter.mp hvAdhC).2
  · rintro (⟨hvx, hvNotAdh⟩ | ⟨c, hcx, ⟨s, hcs, hvs⟩, hvNotAdhC⟩)
    · exact ⟨⟨x, BT.tree.ancestor_refl x, hvx⟩, hvNotAdh⟩
    · have hxs : BT.tree.Ancestor x s := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hcx) hcs
      refine ⟨⟨s, hxs, hvs⟩, fun hvAdhX => ?_⟩
      have hvx : v ∈ BT.bag x := BT.bAdhesion_subset_bag hBT x hvAdhX
      -- `v ∈ bag x` and `v ∈ bag s` with `x → c ≤ s`, so `v ∈ bag c ∩ bag x = bAdhesion c`!
      have hvVG : v ∈ BG.verts := hD.1 x hvx
      have htop_x := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvx
      have hvc : v ∈ BT.bag c := BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG
        (BT.tree.ancestor_trans htop_x (BT.tree.ancestor_of_parent hcx)) hcs hvs
      apply hvNotAdhC
      unfold BoundariedTD.bAdhesion
      rw [hcx]
      exact Finset.mem_inter.mpr ⟨hvc, hvx⟩

/-- **Lemma A.1 (component-size automaton `C_ℓ`)** (`[Dyn2023, App. A.2]`, `lem:automaton-height`):
for any binary boundaried TD `BT`, the unique run of `C_ℓ` computes `|bComponent x|`
(which equals `|component x|` on any non-boundaried annotated TD). -/
theorem lemma_A_1_cmpSize {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ)
    {BG : BoundariedGraph} (BT : BoundariedTD V) (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (x : V) :
    (cmpSizeAutomaton ℓ).run (cmpSizeAutomaton_isSymmetric ℓ) BT hBT hbin x =
      (BT.bComponent x).card := by
  have hD := hBT.1.1
  have hdisj_margin : ∀ u c, BT.tree.parent c = some u →
      Disjoint (BT.bag u \ BT.bAdhesion u) (BT.bComponent c) := by
    intro u c hcu
    rw [Finset.disjoint_left]
    intro v hvu hvc
    have hvu_bag : v ∈ BT.bag u := (Finset.mem_sdiff.mp hvu).1
    have hne_cr : c ≠ BT.tree.root := fun h => by rw [h, BT.tree.parent_root] at hcu; cases hcu
    rw [BT.bComponent_eq_component_of_ne_root hne_cr] at hvc
    have hanc := BT.toRootedTD.ancestor_of_mem_component hD hvc hvu_bag
    have h1 := BT.tree.depth_le_of_ancestor hanc
    have h2 := BT.tree.depth_eq_succ_of_parent hcu
    omega
  have hdisj_sib : ∀ u y z, y ≠ z → BT.tree.parent y = some u → BT.tree.parent z = some u →
      Disjoint (BT.bComponent y) (BT.bComponent z) := by
    intro u y z hne hyu hzu
    have hne_yr : y ≠ BT.tree.root := fun h => by rw [h, BT.tree.parent_root] at hyu; cases hyu
    have hne_zr : z ≠ BT.tree.root := fun h => by rw [h, BT.tree.parent_root] at hzu; cases hzu
    rw [BT.bComponent_eq_component_of_ne_root hne_yr, BT.bComponent_eq_component_of_ne_root hne_zr]
    rw [Finset.disjoint_left]
    intro v hvy hvz
    obtain ⟨⟨s, hzs, hvs⟩, _⟩ := (BT.mem_component_iff).mp hvz
    have hys := BT.toRootedTD.ancestor_of_mem_component hD hvy hvs
    have hd1 := BT.tree.depth_eq_succ_of_parent hyu
    have hd2 := BT.tree.depth_eq_succ_of_parent hzu
    rcases BT.tree.ancestor_total hys hzs with h | h
    · exact hne (BT.tree.eq_of_ancestor_of_depth_eq h (by omega))
    · exact hne (BT.tree.eq_of_ancestor_of_depth_eq h (by omega)).symm
  have hrun : (cmpSizeAutomaton ℓ).IsRun BT hBT (fun u => (BT.bComponent u).card) := by
    refine ⟨?_, ?_, ?_⟩
    · intro l hleaf
      simp only [cmpSizeAutomaton, BoundariedTD.inducedBG, BoundariedTD.bComponent]
    · intro u y hch
      dsimp only
      have hyu : BT.tree.parent y = some u := (BT.tree.mem_children_iff).mp (by rw [hch]; simp)
      rw [BT.bComponent_eq_margin_union_children hBT u, hch, Finset.singleton_biUnion,
        Finset.card_union_of_disjoint (hdisj_margin u y hyu)]
      simp [cmpSizeAutomaton, Nat.add_comm]
    · intro u y z hne_yz hch
      left
      dsimp only
      have hyu : BT.tree.parent y = some u := (BT.tree.mem_children_iff).mp (by rw [hch]; simp)
      have hzu : BT.tree.parent z = some u := (BT.tree.mem_children_iff).mp (by rw [hch]; simp)
      rw [BT.bComponent_eq_margin_union_children hBT u, hch,
        show ({y, z} : Finset V).biUnion BT.bComponent = BT.bComponent y ∪ BT.bComponent z by
          ext w; simp,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hdisj_margin u y hyu, hdisj_margin u z hzu⟩),
        Finset.card_union_of_disjoint (hdisj_sib u y z hne_yz hyu hzu)]
      simp [cmpSizeAutomaton]
      omega
  exact congrFun ((cmpSizeAutomaton ℓ).eq_run_of_isRun (cmpSizeAutomaton_isSymmetric ℓ) BT hBT hbin hrun).symm x

end MinorDecomp.Dyn
