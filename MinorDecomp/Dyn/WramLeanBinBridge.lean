module

public import MinorDecomp.Dyn.WramLeanShallowRound
public import MinorDecomp.Dyn.Automata

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Bridge from `TreeDecomp` + `bfs` + `binTreeModel` to `rcLoopInv_init`

Connects a decoded `TreeDecomp` `D` (`D.IsTreeDecomposition G`), its BFS distance array `dist`
(`BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist`), and `binTreeModel` (`WramTDBinarize.lean`)
to `RcActiveTree`, a valid binary `RootedTD (Fin m)` `Dbin` of `(G.adj, Finset.range G.n)`, and
`rcLoopInv_init` (`WramLeanShallowRound.lean`) after remapping sentinel `mCap ↦ m`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section TreeBfsBridge

/-- Remap sentinel `mCap` to `m` in the first `m` entries of a pointer array. -/
def remapSentinel (mCap m : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.take m).map fun v => if v = mCap then m else v

lemma remapSentinel_length {mCap m : ℕ} {xs : List ℕ} (hm : m ≤ xs.length) :
    (remapSentinel mCap m xs).length = m := by
  simp [remapSentinel, hm]

lemma remapSentinel_getD {mCap m i : ℕ} {xs : List ℕ} (hm : m ≤ xs.length) (hi : i < m) :
    (remapSentinel mCap m xs).getD i m =
      if xs.getD i mCap = mCap then m else xs.getD i mCap := by
  have hi_l : i < (remapSentinel mCap m xs).length := by rw [remapSentinel_length hm]; exact hi
  rw [List.getD_eq_getElem _ _ hi_l]
  simp only [remapSentinel, List.getElem_map, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (by wr_omega)]

/-- In `adjOf (dupPairs D.treeEdges)`, edges match `D.tree.Adj` and every adjacency list is `Nodup`. -/
lemma td_adjOf_dupPairs_spec {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) :
    let K := D.k
    let Ga := adjOf (dupPairs D.treeEdges)
    (∀ u < K, ∀ v ∈ Ga u, v < K) ∧
    (∀ (u v : Fin K), v.1 ∈ Ga u.1 ↔ D.tree.Adj u v) ∧
    (∀ u < K, (Ga u).Nodup) ∧
    start Ga K = 2 * D.treeEdges.length := by
  intro K Ga
  have hvalid := hD.1
  have hnd_sym := hD.2.1
  have hlt : ∀ u < K, ∀ v ∈ Ga u, v < K := by
    intro u _ v hv
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (mem_adjOf_dupPairs_iff D.treeEdges u v).mp hv
    · exact (hvalid e he).2.1
    · exact (hvalid e he).1
  have hadj : ∀ (u v : Fin K), v.1 ∈ Ga u.1 ↔ D.tree.Adj u v := by
    intro u v
    rw [mem_adjOf_dupPairs_iff]
    constructor
    · rintro ⟨e, he, hj⟩
      have hne_e := (hvalid e he).2.2
      have hne : u ≠ v := by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · intro heq; rw [heq] at h1; exact hne_e (h1.trans h2.symm)
        · intro heq; rw [heq] at h2; exact hne_e (h1.trans h2.symm)
      exact ⟨hne, e, he, hj⟩
    · rintro ⟨_, e, he, hj⟩; exact ⟨e, he, hj⟩
  have hnodup : ∀ u < K, (Ga u).Nodup := by
    intro u _
    have hnd_edges : ∀ es : List (ℕ × ℕ),
        (∀ e ∈ es, e.1 ≠ e.2) → (es.map fun e => s(e.1, e.2)).Nodup → (adjOf (dupPairs es) u).Nodup := by
      intro es
      induction es with
      | nil => intro _ _; simp [adjOf, dupPairs]
      | cons e tl ih =>
        intro hne hnd
        have hne_e : e.1 ≠ e.2 := hne e (List.mem_cons_self ..)
        have hne_tl : ∀ e' ∈ tl, e'.1 ≠ e'.2 := fun e' h => hne e' (List.mem_cons_of_mem _ h)
        rw [List.map_cons, List.nodup_cons] at hnd
        have hih := ih hne_tl hnd.2
        have hstep : adjOf (dupPairs (e :: tl)) u =
            adjOf [(e.1, e.2), (e.2, e.1)] u ++ adjOf (dupPairs tl) u := by
          have hdp : dupPairs (e :: tl) = [(e.1, e.2), (e.2, e.1)] ++ dupPairs tl := by
            simp [dupPairs]
          rw [hdp]; unfold adjOf; rw [List.filter_append, List.map_append]
        rw [hstep, List.nodup_append]
        refine ⟨?_, hih, ?_⟩
        · simp only [adjOf, List.filter_cons, List.filter_nil]
          by_cases h1 : e.1 = u <;> by_cases h2 : e.2 = u
          · exact absurd (h1.trans h2.symm) hne_e
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro a ha b hb hab
          subst hab
          have ha_j : Joins e u a := by
            simp only [adjOf, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil,
              or_false, decide_eq_true_eq] at ha
            rcases ha with ⟨p, ⟨rfl | rfl, hp1⟩, rfl⟩
            · exact Or.inl ⟨hp1, rfl⟩
            · exact Or.inr ⟨rfl, hp1⟩
          obtain ⟨e', he', hj'⟩ := (mem_adjOf_dupPairs_iff tl u a).mp hb
          apply hnd.1
          rw [List.mem_map]
          refine ⟨e', he', ?_⟩
          rcases ha_j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [h1, h2, ← h3, ← h4]
          · rw [h1, h2, ← h3, ← h4, Sym2.eq_swap]
          · rw [h1, h2, ← h3, ← h4, Sym2.eq_swap]
          · rw [h1, h2, ← h3, ← h4]
    exact hnd_edges D.treeEdges (fun e he => (hvalid e he).2.2) hnd_sym
  have hstart : start Ga K = 2 * D.treeEdges.length := by
    have hsum := sum_countList (E := dupPairs D.treeEdges) (n := K) (by
      intro x hx
      unfold dupPairs at hx
      rw [List.mem_flatMap] at hx
      obtain ⟨e, he, hmem⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact (hvalid e he).1
      · exact (hvalid e he).2.1)
    have hcl_eq : ∀ u < K, (Ga u).length = cnt (dupPairs D.treeEdges) (dupPairs D.treeEdges).length u := by
      intro u _
      simp [Ga, adjOf, cnt, List.take_length]
    have hstart_eq : start Ga K = (countList (dupPairs D.treeEdges) K (dupPairs D.treeEdges).length).sum := by
      unfold start countList
      rw [List.map_congr_left fun u hu => hcl_eq u (List.mem_range.mp hu)]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hcntK : cnt (dupPairs D.treeEdges) (dupPairs D.treeEdges).length K = 0 := by
        unfold cnt; rw [List.take_length, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp only [decide_eq_true_eq]
        unfold dupPairs at hx; rw [List.mem_flatMap] at hx
        obtain ⟨e, he, hmem⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact Nat.ne_of_lt (hvalid e he).1
        · exact Nat.ne_of_lt (hvalid e he).2.1
      wr_omega
    rw [hstart_eq, hsum, dupPairs_length]
  exact ⟨hlt, hadj, hnodup, hstart⟩

/-- On `R := treeDecompToRootedTD hD`, `BfsDist` equals `R.tree.depth` at every node `u : Fin D.k`,
and `v ∈ treeChildren Ga dist u ↔ R.tree.parent v = some u`! -/
theorem bfs_eq_rootedTree_depth {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {dist : List ℕ} (hbfs : BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist) :
    let R := treeDecompToRootedTD hD
    let Ga := adjOf (dupPairs D.treeEdges)
    (∀ u : Fin D.k, dist.getD u.1 0 = R.tree.depth u) ∧
    (∀ u v : Fin D.k, v.1 ∈ treeChildren Ga dist u.1 ↔ R.tree.parent v = some u) := by
  intro R Ga
  have hspec := td_adjOf_dupPairs_spec hD
  have hadj := hspec.2.1
  have hlt := hspec.1
  have hsg : R.tree.toSimpleGraph = D.tree := rootedTreeOfIsTree_toSimpleGraph D.tree hD.2.2.1 _
  have hroot0 : R.tree.root.1 = 0 := rfl
  have hdep_par : ∀ x p : Fin D.k, R.tree.parent x = some p → R.tree.depth x = R.tree.depth p + 1 :=
    fun _ _ hp => R.tree.depth_eq_succ_of_parent hp
  -- Every node has a `WordRAM.Std.Path` of length `R.tree.depth u` from `0`!
  have hpath_dep : ∀ d (u : Fin D.k), R.tree.depth u = d → WordRAM.Std.Path Ga 0 u.1 d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hur : u = R.tree.root := (R.tree.depth_eq_zero_iff).mp hu
      rw [hur, hroot0]; exact .refl
    | succ d ih =>
      intro u hu
      cases hp : R.tree.parent u with
      | none =>
        have hur := R.tree.parent_eq_none_iff.mp hp
        rw [hur, R.tree.depth_root] at hu; wr_omega
      | some p =>
        have hdp : R.tree.depth p = d := by have := hdep_par u p hp; wr_omega
        have hpu_adj : D.tree.Adj p u := by rw [← hsg]; exact Or.inr hp
        exact .step (ih p hdp) ((hadj p u).mpr hpu_adj)
  -- Every `WordRAM.Std.Path Ga 0 u k` satisfies `R.tree.depth u ≤ k`!
  have hdep_le_path : ∀ k (u : Fin D.k), WordRAM.Std.Path Ga 0 u.1 k → R.tree.depth u ≤ k := by
    intro k
    induction k with
    | zero =>
      intro u hp
      generalize hu_eq : u.1 = un at hp
      cases hp with
      | refl =>
        have hur : u = R.tree.root := Fin.ext (hu_eq.trans hroot0.symm)
        rw [hur, R.tree.depth_root]
    | succ k ih =>
      intro u hp
      generalize hu_eq : u.1 = un at hp
      cases hp with
      | @step a _ _ hpa hau =>
        have ha_lt : a < D.k := by
          cases hpa with
          | refl => exact u.2.trans_le' (Nat.zero_le _)
          | @step a' _ _ _ ha' =>
            obtain ⟨e, he, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := (mem_adjOf_dupPairs_iff D.treeEdges a' a).mp ha'
            · exact (hD.1 e he).2.1
            · exact (hD.1 e he).1
        have hda := ih ⟨a, ha_lt⟩ hpa
        have hadj_au : D.tree.Adj ⟨a, ha_lt⟩ u := (hadj ⟨a, ha_lt⟩ u).mp (hu_eq ▸ hau)
        rw [← hsg] at hadj_au
        rcases hadj_au with hpar_a | hpar_u
        · have := hdep_par ⟨a, ha_lt⟩ u hpar_a; wr_omega
        · have := hdep_par u ⟨a, ha_lt⟩ hpar_u; wr_omega
  have hdist_eq : ∀ u : Fin D.k, dist.getD u.1 0 = R.tree.depth u := by
    intro u
    have hp0 := hpath_dep (R.tree.depth u) u rfl
    rcases hbfs.2 u.1 u.2 with ⟨_, hno⟩ | ⟨_, hisd⟩
    · exact absurd hp0 (hno _)
    · have h1 : dist.getD u.1 0 ≤ R.tree.depth u := by
        by_contra hgt; push Not at hgt; exact hisd.2 _ hgt hp0
      have h2 : R.tree.depth u ≤ dist.getD u.1 0 := hdep_le_path _ u hisd.1
      wr_omega
  refine ⟨hdist_eq, fun u v => ?_⟩
  simp only [treeChildren, List.mem_filter, decide_eq_true_eq, hdist_eq u, hdist_eq v]
  rw [hadj u v, ← hsg]
  constructor
  · rintro ⟨hpar_u | hpar_v, hlt_d⟩
    · have := hdep_par u v hpar_u; wr_omega
    · exact hpar_v
  · intro hpar_v
    exact ⟨Or.inr hpar_v, by have := hdep_par v u hpar_v; wr_omega⟩

end TreeBfsBridge

section BinarizeToRootedTD

/-- Invariant during `binNodeFold` on node `u`: tracks the dummy-node spine
`u → z_1 → ... → cur` (all mapping to `orig = u` with identical bag `D.bag u`) and the attached
children `treeChildren[0..processed)`. -/
def BinFoldInv (Ga : ℕ → List ℕ) (dist : List ℕ)
    (mCap B0 u : ℕ) (stInit : BinTreeState) (k rem cur : ℕ) (st : BinTreeState) : Prop :=
  let chPre := ((Ga u).take k).filter fun v => decide (dist.getD u 0 < dist.getD v 0)
  st.topBL.length = mCap ∧ st.topBag.length = mCap * B0 ∧
  st.cPar.length = mCap ∧ st.cLeft.length = mCap ∧ st.cRight.length = mCap ∧
  stInit.nextId ≤ st.nextId ∧ st.nextId ≤ stInit.nextId + chPre.length ∧
  rem + chPre.length = (treeChildren Ga dist u).length ∧
  (cur = u ∨ (stInit.nextId ≤ cur ∧ cur < st.nextId)) ∧
  (0 < rem → st.cRight.getD cur mCap = mCap) ∧
  (chPre.length = 0 → cur = u ∧ st.cLeft.getD u mCap = mCap) ∧
  (0 < chPre.length → st.cLeft.getD cur mCap < mCap) ∧
  -- Spine nodes in `[stInit.nextId, st.nextId)` plus `u`:
  (∀ x, stInit.nextId ≤ x → x < st.nextId →
    st.topBL.getD x 0 = stInit.topBL.getD u 0 ∧
    flatRow st.topBag B0 x = flatRow stInit.topBag B0 u ∧
    (st.cPar.getD x mCap = u ∨ (stInit.nextId ≤ st.cPar.getD x mCap ∧ st.cPar.getD x mCap < x)) ∧
    st.cRight.getD (st.cPar.getD x mCap) mCap = x ∧
    st.cLeft.getD x mCap ∈ chPre ∧
    (x = cur → 0 < rem → st.cRight.getD x mCap = mCap) ∧
    (x ≠ cur → stInit.nextId ≤ st.cRight.getD x mCap ∧ st.cRight.getD x mCap < st.nextId ∧
      st.cPar.getD (st.cRight.getD x mCap) mCap = x)) ∧
  -- Untouched slots:
  (∀ x < stInit.nextId, st.topBL.getD x 0 = stInit.topBL.getD x 0 ∧
    flatRow st.topBag B0 x = flatRow stInit.topBag B0 x) ∧
  (∀ x < stInit.nextId, x ≠ u → st.cLeft.getD x mCap = stInit.cLeft.getD x mCap ∧
    st.cRight.getD x mCap = stInit.cRight.getD x mCap) ∧
  (∀ x < stInit.nextId, x ∉ chPre → st.cPar.getD x mCap = stInit.cPar.getD x mCap) ∧
  (∀ x, st.nextId ≤ x → x < mCap →
    st.cPar.getD x mCap = mCap ∧ st.cLeft.getD x mCap = mCap ∧ st.cRight.getD x mCap = mCap) ∧
  -- Every attached child `v ∈ chPre` has `cPar[v] = u` or `cPar[v] ∈ [stInit.nextId, st.nextId)`,
  -- and is either `cLeft` or `cRight` of its parent!
  (∀ v ∈ chPre,
    let pv := st.cPar.getD v mCap
    (pv = u ∨ (stInit.nextId ≤ pv ∧ pv < st.nextId)) ∧
    (st.cLeft.getD pv mCap = v ∨ st.cRight.getD pv mCap = v)) ∧
  -- Conversely, every child `< mCap` of `u` or a spine node is either in `chPre` or a spine node!
  (∀ x, (x = u ∨ (stInit.nextId ≤ x ∧ x < st.nextId)) →
    (st.cLeft.getD x mCap < mCap →
      st.cLeft.getD x mCap ∈ chPre ∧ st.cPar.getD (st.cLeft.getD x mCap) mCap = x ∧
      st.cLeft.getD x mCap ≠ st.cRight.getD x mCap) ∧
    (st.cRight.getD x mCap < mCap →
      (st.cRight.getD x mCap ∈ chPre ∨ (stInit.nextId ≤ st.cRight.getD x mCap ∧ st.cRight.getD x mCap < st.nextId)) ∧
      st.cPar.getD (st.cRight.getD x mCap) mCap = x))

end BinarizeToRootedTD

end MinorDecomp.Dyn
