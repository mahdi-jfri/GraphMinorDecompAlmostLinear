module

public import MinorDecomp.Dyn.BKTrunk
import MinorDecomp.Wram.FastArithHook

/-!
# Bodlaender–Kloks treewidth automaton (`[BK96, §§3–5]`, `[Dyn2023, Lemma A.3]`)

This file constructs the nondeterministic tree decomposition automaton `bkAutomaton w W` (and its
powerset determinization `bkAutomatonDet w W`) deciding `TreewidthAtMost BG.G BG.verts w` on binary
boundaried tree decompositions of width `≤ W`, over the finite computable state space `BKState w W`
from `MinorDecomp/Dyn/BKTrunk.lean`, and proves `[Dyn2023, Appendix A.2, Lemma A.3]` from `[BK96]`
(H. L. Bodlaender & T. Kloks, *Efficient and Constructive Algorithms for the Pathwidth and
Treewidth of Graphs*, J. Algorithms 21(2), 1996, Sections 3–5).

## Main definitions and theorems

* `BKWitness` / `Realizes`: semantic witness invariant relating a state `q : BKState w W` to a
  width-`≤ w` rooted tree decomposition `D` of `(G, VG)` whose boundary `X`-trunk matches `q` up to
  `ExtLe` (`[BK96, §5]`).
* `subdivide_witness`: tree-decomposition bag-duplication lemma expanding trunk segment chains by
  arbitrary positive multiplicities (`[BK96, §5]`).
* `realizes_of_bkCharLe`, `realizes_addEdges`, `realizes_leaf`, `project_sound_introduce`,
  `join_sound`, `project_sound_forget`: the soundness lemmas for all automaton operations.
* `bkAutomaton w W : NondetTDAutomaton W (BKState w W)` and `bkAutomaton_isSymmetric`.
* `bkAutomatonDet w W : DetTDAutomaton W (Finset (BKState w W))`.
* `lemma_A_3`: exact acceptance characterization
  `Accepts BT hBT ↔ TreewidthAtMost BG.G BG.verts w` (and bridge to `MinorDecomp.TreeDecomp`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Section 1: Universal tree, TD, and list helpers -/

section TreeAndListHelpers

/-- Any `BKState w W` with `q.1.1 = 0` equals `emptyBKState w W`. -/
lemma bkState_eq_empty_of_fst_zero {w W : ℕ} {q : BKState w W} (h0 : q.1.1 = 0) :
    q = emptyBKState w W := by
  rcases q with ⟨⟨m, hm⟩, ⟨par, alp, sq⟩⟩
  simp only at h0
  subst h0
  unfold emptyBKState
  congr 1
  congr 1 <;> (funext i; exact Fin.elim0 i)

/-- Helper: `parentStep p` preserves `none` under iteration. -/
lemma parentStep_iterate_none {α : Type*} (p : α → Option α) :
    ∀ k : ℕ, (parentStep p)^[k] none = none
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact parentStep_iterate_none p k

/-- Helper: in a rooted parent function, only `⟨0, hm⟩` has `parent = none`. -/
lemma IsRootedParent.eq_zero_of_parent_none {m : ℕ} {hm : 0 < m}
    {par : Fin m → Option (Fin m)} (hpar : IsRootedParent hm par)
    (i : Fin m) (hnone : par i = none) : i = ⟨0, hm⟩ := by
  obtain ⟨k, hk⟩ := hpar.2 i
  cases k with
  | zero => exact Option.some.inj hk
  | succ k' =>
    rw [Function.iterate_succ_apply] at hk
    change (parentStep par)^[k'] (par i) = some ⟨0, hm⟩ at hk
    rw [hnone, parentStep_iterate_none] at hk
    cases hk

/-- Helper: if `x` is a strict ancestor of `w` in a `RootedTree`, some child of `x` is an ancestor of `w`. -/
lemma RootedTree.exists_child_anc_of_strict {U : Type*} [Fintype U] [DecidableEq U]
    (T : RootedTree U) {x w : U} (hanc : T.Ancestor x w) (hne : x ≠ w) :
    ∃ c ∈ T.children x, T.Ancestor c w := by
  obtain ⟨k, hk⟩ := hanc
  induction k generalizing w with
  | zero => exact absurd (Option.some.inj hk).symm hne
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    change T.step^[k] (T.parent w) = some x at hk
    cases hp : T.parent w with
    | none => rw [hp, T.step_iterate_none] at hk; cases hk
    | some p =>
      rw [hp] at hk
      by_cases hpx : x = p
      · exact ⟨w, (T.mem_children_iff).mpr (hpx ▸ hp), T.ancestor_refl w⟩
      · obtain ⟨c, hc, hcp⟩ := ih (w := p) hpx hk
        exact ⟨c, hc, T.ancestor_trans hcp (T.ancestor_of_parent hp)⟩

/-- Extract an element-wise upper bound witness from `ExtLe a b`. -/
lemma forall_exists_le_of_extLe {a b : List ℕ} (h : ExtLe a b) :
    ∀ x ∈ a, ∃ y ∈ b, x ≤ y := by
  obtain ⟨a', b', ha', hb', hlen, hle⟩ := h
  have hmem_ext : ∀ {s s' : List ℕ}, IsExtension s s' → ∀ z, z ∈ s ↔ z ∈ s' := by
    intro s s' hext
    induction hext with
    | nil => intro _; simp
    | cons hk _ ih =>
      intro z
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, ne_eq, Nat.ne_of_gt hk,
        not_false_eq_true, true_and, ih z]
  intro x hx
  have hx' : x ∈ a' := (hmem_ext ha' x).mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
  have hi_b : i < b'.length := hlen ▸ hi
  exact ⟨b'[i]'hi_b, (hmem_ext hb' _).mpr (List.getElem_mem hi_b), hle i hi⟩

/-- `IsExtension l a` iff `a = expandBy l ms` for some positive multiplicity list `ms` matching `l`. -/
lemma isExtension_iff_exists_expandBy {l a : List ℕ} :
    IsExtension l a ↔
      ∃ ms : List ℕ, ms.length = l.length ∧ (∀ m ∈ ms, 0 < m) ∧ a = expandBy l ms := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, fun _ hm => absurd hm List.not_mem_nil, rfl⟩
    | @cons x k hk xs a' _ ih =>
      obtain ⟨ms, hlen, hpos, rfl⟩ := ih
      refine ⟨k :: ms, by simp [hlen], ?_, rfl⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hk
      · exact hpos m hm'
  · rintro ⟨ms, hlen, hpos, rfl⟩
    exact expandBy_isExtension hlen.symm hpos

/-- Construct a `RootedTree α` from a parent function with a strict rank decrease `rank p < rank x`. -/
noncomputable def rootedTreeOfRank {α : Type*} [Fintype α] [DecidableEq α]
    (root : α) (parent : α → Option α) (rank : α → ℕ)
    (hroot : parent root = none)
    (hnone : ∀ x, parent x = none → x = root)
    (hrank : ∀ x p, parent x = some p → rank p < rank x) :
    RootedTree α where
  root := root
  parent := parent
  parent_root := hroot
  reaches_root := by
    intro v
    suffices h : ∀ d : ℕ, ∀ x : α, rank x ≤ d →
        ∃ k : ℕ, (fun o : Option α => o.bind parent)^[k] (some x) = some root from
      h (rank v) v le_rfl
    intro d
    induction d with
    | zero =>
      intro x hx
      cases hp : parent x with
      | none =>
        refine ⟨0, ?_⟩
        simp [hnone x hp]
      | some p =>
        have := hrank x p hp
        omega
    | succ d ih =>
      intro x hx
      cases hp : parent x with
      | none =>
        refine ⟨0, ?_⟩
        simp [hnone x hp]
      | some p =>
        have hlt := hrank x p hp
        obtain ⟨k, hk⟩ := ih p (by omega)
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change (fun o : Option α => o.bind parent)^[k] (parent x) = some root
        rw [hp]
        exact hk

/-- Universal criterion for `RootedTD.IsRootedTD`: connectedness of every vertex's bags follows
from a top bag `r₀` that is an ancestor of all bags containing `v` and upward bag-preservation. -/
lemma isRootedTD_of_top_upward {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (D : RootedTD α)
    (hsub : ∀ u, D.bag u ⊆ VG)
    (hedge : ∀ u ∈ VG, ∀ v ∈ VG, G.Adj u v → ∃ t, u ∈ D.bag t ∧ v ∈ D.bag t)
    (htop : ∀ v ∈ VG, ∃ r₀ : α, v ∈ D.bag r₀ ∧
      (∀ u, v ∈ D.bag u → D.tree.Ancestor r₀ u) ∧
      (∀ u p, v ∈ D.bag u → u ≠ r₀ → D.tree.parent u = some p → v ∈ D.bag p)) :
    D.IsRootedTD G VG := by
  refine ⟨hsub, fun v hv => by obtain ⟨r₀, hr₀, _, _⟩ := htop v hv; exact ⟨r₀, hr₀⟩, hedge, ?_⟩
  intro v hv
  obtain ⟨r₀, hr₀, hanc, hup⟩ := htop v hv
  have hreach : ∀ u (hu : v ∈ D.bag u),
      (D.tree.toSimpleGraph.induce {x | v ∈ D.bag x}).Reachable ⟨r₀, hr₀⟩ ⟨u, hu⟩ := by
    intro u hu
    obtain ⟨k, hk⟩ := hanc u hu
    induction k generalizing u with
    | zero =>
      have hEq : u = r₀ := Option.some.inj hk
      subst hEq
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change D.tree.step^[k] (D.tree.parent u) = some r₀ at hk
      cases hp : D.tree.parent u with
      | none => rw [hp, D.tree.step_iterate_none] at hk; cases hk
      | some p =>
        rw [hp] at hk
        have hu_ne : u ≠ r₀ := by
          intro hEq
          have h1 := D.tree.depth_le_of_ancestor (⟨k, hk⟩ : D.tree.Ancestor r₀ p)
          have h2 := D.tree.depth_eq_succ_of_parent hp
          rw [hEq] at h2; omega
        have hp_mem : v ∈ D.bag p := hup u p hu hu_ne hp
        have hadj : (D.tree.toSimpleGraph.induce {x | v ∈ D.bag x}).Adj ⟨p, hp_mem⟩ ⟨u, hu⟩ :=
          Or.inr hp
        exact (ih p hp_mem hk).trans hadj.reachable
  exact { preconnected := fun a b => (hreach a.1 a.2).symm.trans (hreach b.1 b.2),
          nonempty := ⟨⟨r₀, hr₀⟩⟩ }

/-- Re-rooting a `RootedTree U` at `r_new` preserves `parent u` for every strict descendant `u`
of `r_new`! -/
lemma rootedTreeOfIsTree_parent_of_ancestor {U : Type*} [Fintype U] [DecidableEq U]
    (T : RootedTree U) (r_new : U) {u p : U}
    (hanc : T.Ancestor r_new u) (hp : T.parent u = some p) (hne : u ≠ r_new) :
    (rootedTreeOfIsTree T.toSimpleGraph T.toSimpleGraph_isTree r_new).parent u = some p := by
  have hp_anc : T.Ancestor r_new p := T.ancestor_parent_of_ne hanc (Ne.symm hne) hp
  -- Build a simple path in `T.toSimpleGraph` from `u` to `r_new` starting with edge `u ~ p`.
  have hpath_from : ∀ {w : U}, T.Ancestor r_new w →
      ∃ q : T.toSimpleGraph.Walk w r_new, q.IsPath ∧ ∀ z ∈ q.support, T.depth z ≤ T.depth w := by
    intro w hw
    obtain ⟨k, hk⟩ := hw
    induction k generalizing w with
    | zero =>
      have hEq : w = r_new := Option.some.inj hk
      subst hEq
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change T.step^[k] (T.parent w) = some r_new at hk
      cases hpw : T.parent w with
      | none => rw [hpw, T.step_iterate_none] at hk; cases hk
      | some pw =>
        rw [hpw] at hk
        obtain ⟨q', hq'_path, hq'_dep⟩ := ih (w := pw) hk
        have hdw : T.depth w = T.depth pw + 1 := T.depth_eq_succ_of_parent hpw
        have hw_not : w ∉ q'.support := fun hw_in => by
          have := hq'_dep w hw_in; omega
        have hadj : T.toSimpleGraph.Adj w pw := Or.inl hpw
        refine ⟨SimpleGraph.Walk.cons hadj q',
          (SimpleGraph.Walk.cons_isPath_iff hadj q').mpr ⟨hq'_path, hw_not⟩, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · have := hq'_dep z hz'; omega
  obtain ⟨q, hq_path, hq_dep⟩ := hpath_from hp_anc
  have hdu : T.depth u = T.depth p + 1 := T.depth_eq_succ_of_parent hp
  have hu_not : u ∉ q.support := fun hu_in => by have := hq_dep u hu_in; omega
  have hadj : T.toSimpleGraph.Adj u p := Or.inl hp
  have hpath_u : (SimpleGraph.Walk.cons hadj q).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hadj q).mpr ⟨hq_path, hu_not⟩
  have huniq := (T.toSimpleGraph_isTree.existsUnique_path u r_new).unique
    (Classical.choose_spec (T.toSimpleGraph_isTree.existsUnique_path u r_new).exists) hpath_u
  unfold rootedTreeOfIsTree
  dsimp only
  generalize Classical.choose (T.toSimpleGraph_isTree.existsUnique_path u r_new).exists = w at huniq ⊢
  subst huniq
  rfl

/-- Restrict a `RootedTD U` of `(G, VG)` to an induced subgraph on `S ⊆ VG`: keeps the exact same
tree `D.tree` and replaces each bag by `D.bag u ∩ S`. -/
def restrictTD {U : Type*} [Fintype U] [DecidableEq U]
    (D : RootedTD U) (S : Finset ℕ) : RootedTD U where
  tree := D.tree
  bag u := D.bag u ∩ S

lemma restrictTD_isRootedTD {U : Type*} [Fintype U] [DecidableEq U]
    {G G' : SimpleGraph ℕ} {VG S : Finset ℕ}
    {D : RootedTD U} (hD : D.IsRootedTD G VG)
    (hS : S ⊆ VG)
    (hedge_sub : ∀ u ∈ S, ∀ v ∈ S, G'.Adj u v → G.Adj u v) :
    (restrictTD D S).IsRootedTD G' S := by
  refine ⟨fun u v hv => (Finset.mem_inter.mp hv).2, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu⟩ := hD.2.1 v (hS hv)
    exact ⟨u, Finset.mem_inter.mpr ⟨hu, hv⟩⟩
  · intro u hu v hv hadj
    obtain ⟨t, ht1, ht2⟩ := hD.2.2.1 u (hS hu) v (hS hv) (hedge_sub u hu v hv hadj)
    exact ⟨t, Finset.mem_inter.mpr ⟨ht1, hu⟩, Finset.mem_inter.mpr ⟨ht2, hv⟩⟩
  · intro v hv
    have hset : {u : U | v ∈ (restrictTD D S).bag u} = {u : U | v ∈ D.bag u} := by
      ext u; simp [restrictTD, hv]
    change (D.tree.toSimpleGraph.induce {u : U | v ∈ (restrictTD D S).bag u}).Connected
    rw [hset]
    exact hD.2.2.2 v (hS hv)

lemma restrictTD_widthAtMost {U : Type*} [Fintype U] [DecidableEq U]
    {D : RootedTD U} {w : ℕ} (hw : D.WidthAtMost w) (S : Finset ℕ) :
    (restrictTD D S).WidthAtMost w :=
  fun u => le_trans (Finset.card_le_card Finset.inter_subset_left) (hw u)

/-- Helper: `List.getElem` of `l.flatMap f` when we concatenate nonempty segments. -/
private lemma flatMap_ne_nil_of_forall {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) : l.flatMap f ≠ [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
  intro h0
  exact absurd h0 (hf x List.mem_cons_self)

private lemma flatMap_head {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) :
    (l.flatMap f).head (flatMap_ne_nil_of_forall hl hf) =
      (f (l.head hl)).head (hf _ (List.head_mem hl)) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.flatMap_cons, List.head_cons]
  exact List.head_append_of_ne_nil (hf x List.mem_cons_self)

private lemma flatMap_getLast {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) :
    (l.flatMap f).getLast (flatMap_ne_nil_of_forall hl hf) =
      (f (l.getLast hl)).getLast (hf _ (List.getLast_mem hl)) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne_ys : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hf_ys : ∀ z ∈ y :: ys, f z ≠ [] := fun z hz => hf z (List.mem_cons_of_mem _ hz)
      have hne_fm : (y :: ys).flatMap f ≠ [] := flatMap_ne_nil_of_forall hne_ys hf_ys
      have h1 : ((x :: y :: ys).flatMap f).getLast (flatMap_ne_nil_of_forall hl hf) =
          (f x ++ (y :: ys).flatMap f).getLast (List.append_ne_nil_of_right_ne_nil _ hne_fm) := by
        simp only [List.flatMap_cons]
      rw [h1, List.getLast_append_of_ne_nil _ hne_fm]
      simp only [List.getLast_cons hne_ys]
      exact ih hne_ys hf_ys

private lemma flatMap_adj_chain {α β : Type*} {l : List α} {f : α → List β}
    (R : β → β → Prop)
    (hf_ne : ∀ x ∈ l, f x ≠ [])
    (hf_in : ∀ x ∈ l, ∀ j (hj : j + 1 < (f x).length), R ((f x)[j + 1]'hj) ((f x)[j]'(by omega)))
    (hf_link : ∀ i (hi : i + 1 < l.length),
      R ((f (l[i + 1]'hi)).head (hf_ne _ (List.getElem_mem hi)))
        ((f (l[i]'(by omega))).getLast (hf_ne _ (List.getElem_mem (by omega))))) :
    ∀ j (hj : j + 1 < (l.flatMap f).length),
      R ((l.flatMap f)[j + 1]'hj) ((l.flatMap f)[j]'(by omega)) := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hx_ne : f x ≠ [] := hf_ne x List.mem_cons_self
    have hx_pos : 0 < (f x).length := List.length_pos_of_ne_nil hx_ne
    intro j hj
    have hj_len : j + 1 < (f x).length + (xs.flatMap f).length := by rwa [List.length_append] at hj
    by_cases h1 : j + 1 < (f x).length
    · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
      exact hf_in x List.mem_cons_self j h1
    · by_cases h2 : j + 1 = (f x).length
      · have hxs_ne : xs ≠ [] := by
          intro hnil
          rw [hnil] at hj_len
          simp only [List.flatMap_nil, List.length_nil] at hj_len
          omega
        have hf_xs_ne : ∀ z ∈ xs, f z ≠ [] := fun z hz => hf_ne z (List.mem_cons_of_mem _ hz)
        have hfm_ne : xs.flatMap f ≠ [] := flatMap_ne_nil_of_forall hxs_ne hf_xs_ne
        have hj_lt : j < (f x).length := by omega
        have hidx0 : j + 1 - (f x).length = 0 := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_left hj_lt]
        have hhead : (xs.flatMap f)[j + 1 - (f x).length]'(by omega) =
            (f (xs.head hxs_ne)).head (hf_xs_ne _ (List.head_mem hxs_ne)) := by
          have h0 : (xs.flatMap f)[j + 1 - (f x).length]'(by omega) =
              (xs.flatMap f)[0]'(List.length_pos_of_ne_nil hfm_ne) := by congr 1
          rw [h0, ← List.head_eq_getElem_zero]
          exact flatMap_head hxs_ne hf_xs_ne
        have hlast : (f x)[j]'hj_lt = (f x).getLast hx_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hhead, hlast]
        have hlen1 : 1 < (x :: xs).length := by
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hxs_ne; simp
        have hlnk := hf_link 0 hlen1
        have hx1 : (x :: xs)[1]'hlen1 = xs.head hxs_ne := by
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hxs_ne; rfl
        simpa [hx1] using hlnk
      · have hge : (f x).length ≤ j := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
        have hih := ih (fun z hz => hf_ne z (List.mem_cons_of_mem _ hz))
          (fun z hz => hf_in z (List.mem_cons_of_mem _ hz))
          (fun i hi => by
            have := hf_link (i + 1) (by simp; omega)
            simpa using this)
          (j - (f x).length) (by omega)
        have heq : j + 1 - (f x).length = (j - (f x).length) + 1 := by omega
        convert hih using 2

end TreeAndListHelpers

/-! ## Section 2: Realization Semantics (`BKWitness`, `Realizes`) -/

section Realization

/-- A concrete tree-decomposition witness realizing a non-empty-boundary state `q : BKState w W`
for a graph `(G, VG)` with boundary `X ⊆ VG` (`X ≠ ∅`), following `[BK96, §5]`. -/
structure BKWitness (w W : ℕ) (G : SimpleGraph ℕ) (VG X : Finset ℕ) (hX_sub : X ⊆ VG)
    (q : BKState w W) where
  n : ℕ
  D : RootedTD (Fin n)
  hD : D.IsRootedTD G VG
  hw : D.WidthAtMost w
  P : Fin q.1.1 → List (Fin n)
  hP_ne : ∀ i, P i ≠ []
  hP_chain : ∀ i j (hj : j + 1 < (P i).length),
    D.tree.parent ((P i)[j + 1]'hj) = some ((P i)[j]'(by omega))
  hP_root : ∀ hm : 0 < q.1.1, (P ⟨0, hm⟩).head (hP_ne _) = D.tree.root
  hP_par : ∀ i p, q.2.parent i = some p →
    D.tree.parent ((P i).head (hP_ne i)) = some ((P p).getLast (hP_ne p))
  hP_disj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ u ∈ P i₁, u ∉ P i₂
  hP_bag : ∀ i, ∀ u ∈ P i, D.bag u ∩ X = decodeBnd X (q.2.alpha i)
  hP_ext : ∀ i, ExtLe ((P i).map fun u => (D.bag u \ X).card) (q.2.seq i).1

/-- `Realizes w W G VG X hX_sub q`: semantic invariant of `bkAutomaton w W` on `(G, VG)` with
boundary `X ⊆ VG`. -/
def Realizes (w W : ℕ) (G : SimpleGraph ℕ) (VG X : Finset ℕ) (hX_sub : X ⊆ VG)
    (q : BKState w W) : Prop :=
  if X = ∅ then
    q.1.1 = 0 ∧ TreewidthAtMost G VG w
  else
    q.IsValid X.card ∧ Nonempty (BKWitness w W G VG X hX_sub q)

lemma realizes_treewidthAtMost {w W : ℕ} {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {hX_sub : X ⊆ VG} {q : BKState w W} (h : Realizes w W G VG X hX_sub q) :
    TreewidthAtMost G VG w := by
  unfold Realizes at h
  split_ifs at h with h0
  · exact h.2
  · obtain ⟨_, ⟨W'⟩⟩ := h
    exact ⟨W'.n, W'.D, W'.hD, W'.hw⟩

namespace BKWitness

variable {w W : ℕ} {G : SimpleGraph ℕ} {VG X : Finset ℕ} {hX_sub : X ⊆ VG} {q : BKState w W}

/-- Along any segment `P i`, tree depths strictly increase, so `P i` is `Nodup`. -/
lemma P_pairwise_depth_lt (wit : BKWitness w W G VG X hX_sub q) (i : Fin q.1.1) :
    (wit.P i).Pairwise (fun a b => wit.D.tree.depth a < wit.D.tree.depth b) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b' ih =>
    have hp := wit.hP_chain i b' hb
    have hd := wit.D.tree.depth_eq_succ_of_parent hp
    by_cases hEq : a = b'
    · subst hEq; omega
    · have := ih (by omega) (by omega); omega

lemma P_nodup (wit : BKWitness w W G VG X hX_sub q) (i : Fin q.1.1) : (wit.P i).Nodup :=
  (wit.P_pairwise_depth_lt i).imp (fun h hEq => by subst hEq; exact lt_irrefl _ h)

/-- Any element `(P i)[j]` is a descendant of `(P i).head _`, and `(P i).getLast _` is a
descendant of `(P i)[j]`. -/
lemma head_ancestor_getElem (wit : BKWitness w W G VG X hX_sub q) (i : Fin q.1.1)
    {j : ℕ} (hj : j < (wit.P i).length) :
    wit.D.tree.Ancestor ((wit.P i).head (wit.hP_ne i)) ((wit.P i)[j]'hj) := by
  induction j with
  | zero =>
    rw [← List.head_eq_getElem_zero]; exact wit.D.tree.ancestor_refl _
  | succ j' ih =>
    exact wit.D.tree.ancestor_trans (ih (by omega))
      (wit.D.tree.ancestor_of_parent (wit.hP_chain i j' hj))

lemma head_ancestor_mem (wit : BKWitness w W G VG X hX_sub q) {i : Fin q.1.1}
    {u : Fin wit.n} (hu : u ∈ wit.P i) :
    wit.D.tree.Ancestor ((wit.P i).head (wit.hP_ne i)) u := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  exact wit.head_ancestor_getElem i hj

/-- Ancestor relation in `q` lifts to ancestor relation in `wit.D.tree`! -/
lemma ancestor_of_q_ancestor (wit : BKWitness w W G VG X hX_sub q)
    {hm : 0 < q.1.1} {hpar : IsRootedParent hm q.2.parent} {i j : Fin q.1.1}
    (hanc : (rootedTreeOfParent hm q.2.parent hpar).Ancestor i j) :
    wit.D.tree.Ancestor ((wit.P i).head (wit.hP_ne i)) ((wit.P j).head (wit.hP_ne j)) := by
  obtain ⟨k, hk⟩ := hanc
  induction k generalizing j with
  | zero =>
    have hEq : j = i := Option.some.inj hk
    subst hEq; exact wit.D.tree.ancestor_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    change (parentStep q.2.parent)^[k] (q.2.parent j) = some i at hk
    cases hp : q.2.parent j with
    | none =>
      rw [hp, parentStep_iterate_none] at hk; cases hk
    | some p =>
      rw [hp] at hk
      have h1 := ih (j := p) hk
      have h2 := wit.head_ancestor_mem (List.getLast_mem (wit.hP_ne p))
      have h3 := wit.D.tree.ancestor_of_parent (wit.hP_par j p hp)
      exact wit.D.tree.ancestor_trans (wit.D.tree.ancestor_trans h1 h2) h3

/-- The trunk `⋃ i, wit.P i` is automatically upward-closed in `wit.D.tree`! -/
lemma upward_closed (wit : BKWitness w W G VG X hX_sub q)
    {hm : 0 < q.1.1} (hpar : IsRootedParent hm q.2.parent)
    {i : Fin q.1.1} {u p : Fin wit.n} (hu : u ∈ wit.P i) (hp : wit.D.tree.parent u = some p) :
    ∃ j : Fin q.1.1, p ∈ wit.P j := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
  cases idx with
  | zero =>
    have hhead : (wit.P i)[0]'hidx = (wit.P i).head (wit.hP_ne i) := (List.head_eq_getElem_zero _).symm
    rw [hhead] at hp
    cases hqp : q.2.parent i with
    | none =>
      have hi0 : i = ⟨0, hm⟩ := hpar.eq_zero_of_parent_none i hqp
      subst hi0
      rw [wit.hP_root hm, wit.D.tree.parent_root] at hp
      cases hp
    | some pj =>
      have hp' := wit.hP_par i pj hqp
      rw [hp] at hp'
      exact ⟨pj, Option.some.inj hp' ▸ List.getLast_mem (wit.hP_ne pj)⟩
  | succ idx' =>
    have hp' := wit.hP_chain i idx' hidx
    rw [hp] at hp'
    exact ⟨i, Option.some.inj hp' ▸ List.getElem_mem (by omega)⟩

/-- Any ancestor of a trunk node lies in the trunk. -/
lemma ancestor_mem_trunk (wit : BKWitness w W G VG X hX_sub q)
    {hm : 0 < q.1.1} (hpar : IsRootedParent hm q.2.parent)
    {i : Fin q.1.1} {u a : Fin wit.n} (hu : u ∈ wit.P i) (hanc : wit.D.tree.Ancestor a u) :
    ∃ j : Fin q.1.1, a ∈ wit.P j := by
  obtain ⟨k, hk⟩ := hanc
  induction k generalizing u i with
  | zero =>
    have hEq : u = a := Option.some.inj hk
    exact ⟨i, hEq ▸ hu⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    change wit.D.tree.step^[k] (wit.D.tree.parent u) = some a at hk
    cases hp : wit.D.tree.parent u with
    | none => rw [hp, wit.D.tree.step_iterate_none] at hk; cases hk
    | some p =>
      rw [hp] at hk
      obtain ⟨j, hj⟩ := wit.upward_closed hpar hu hp
      exact ih hj hk

/-- Every boundary vertex `v ∈ X` has its `topNode` inside the trunk `⋃ i, wit.P i`. -/
lemma topNode_mem_trunk (wit : BKWitness w W G VG X hX_sub q)
    (hq : q.IsValid X.card) (hX_ne : X.Nonempty)
    {v : ℕ} (hv : v ∈ X) :
    ∃ i : Fin q.1.1, wit.D.topNode wit.hD (hX_sub hv) ∈ wit.P i := by
  have hX_ne0 : X.card ≠ 0 := Finset.card_ne_zero.mpr hX_ne
  have hq2 := hq.2
  simp only [hX_ne0, ↓reduceDIte] at hq2
  obtain ⟨hm, hpar, _, htop_q, _⟩ := hq2
  have hv_mem_sort : v ∈ X.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_mem_sort
  have hidx_card : idx < X.card := by rwa [Finset.length_sort] at hidx
  obtain ⟨t, ht_mem, _⟩ := htop_q ⟨idx, hidx_card⟩
  have hv_dec : v ∈ decodeBnd X (q.2.alpha t) := by
    rw [mem_decodeBnd_iff]
    exact ⟨⟨idx, by have := hq.1; omega⟩, ht_mem, hidx, hget⟩
  have hv_bag : v ∈ wit.D.bag ((wit.P t).head (wit.hP_ne t)) := by
    have := wit.hP_bag t _ (List.head_mem (wit.hP_ne t))
    exact (Finset.mem_inter.mp (this.symm ▸ hv_dec)).1
  exact wit.ancestor_mem_trunk hpar (List.head_mem (wit.hP_ne t))
    (wit.D.topNode_ancestor_of_mem_bag wit.hD (hX_sub hv) hv_bag)

end BKWitness

end Realization

/-! ## Section 3: Witness Subdivision (`subdivide_witness`, `[BK96, §5]`) -/

section Subdivision

/-- Duplicate every trunk node `(wit.P i)[j]` into `(mult i)[j]` vertical copies (attaching hanging
subtrees to the last copy of their parent), expanding segment cost sequences by `expandBy` while
preserving `IsRootedTD`, `WidthAtMost w`, and all trunk structure (`[BK96, §5]`). -/
theorem subdivide_witness {w W : ℕ} {G : SimpleGraph ℕ} {VG X : Finset ℕ} {hX_sub : X ⊆ VG}
    {q : BKState w W} (hq : q.IsValid X.card) (hX_ne : X.Nonempty)
    (wit : BKWitness w W G VG X hX_sub q)
    (mult : Fin q.1.1 → List ℕ)
    (hmult_len : ∀ i, (mult i).length = (wit.P i).length)
    (hmult_pos : ∀ i, ∀ m ∈ mult i, 0 < m) :
    ∃ wit' : BKWitness w W G VG X hX_sub q,
      ∀ i, (wit'.P i).map (fun u => (wit'.D.bag u \ X).card) =
        expandBy ((wit.P i).map (fun u => (wit.D.bag u \ X).card)) (mult i) := by
  classical
  have hX_ne0 : X.card ≠ 0 := Finset.card_ne_zero.mpr hX_ne
  have hq2 := hq.2
  simp only [hX_ne0, ↓reduceDIte] at hq2
  obtain ⟨hm, hpar, _, _, _⟩ := hq2
  -- Helper: multiplicity of `(i, j)` is positive.
  let mAt (i : Fin q.1.1) (j : Fin (wit.P i).length) : ℕ :=
    (mult i)[j.1]'(by rw [hmult_len i]; exact j.2)
  have hmAt_pos : ∀ i j, 0 < mAt i j := fun i j => hmult_pos i _ (List.getElem_mem _)
  -- Vertex type `V' := TrunkCopy ⊕ Hang`.
  let TrunkCopy := Σ i : Fin q.1.1, Σ j : Fin (wit.P i).length, Fin (mAt i j)
  let Hang := {u : Fin wit.n // ∀ i : Fin q.1.1, u ∉ wit.P i}
  let V' := TrunkCopy ⊕ Hang
  let toOld : V' → Fin wit.n
    | Sum.inl ⟨i, j, _⟩ => (wit.P i)[j.1]'j.2
    | Sum.inr ⟨u, _⟩ => u
  -- Bottom copy of `(i, j)`.
  let botCopy (i : Fin q.1.1) (j : Fin (wit.P i).length) : V' :=
    Sum.inl ⟨i, j, ⟨mAt i j - 1, Nat.sub_lt (hmAt_pos i j) Nat.one_pos⟩⟩
  -- Top copy of `(i, j)`.
  let topCopy (i : Fin q.1.1) (j : Fin (wit.P i).length) : V' :=
    Sum.inl ⟨i, j, ⟨0, hmAt_pos i j⟩⟩
  -- Last index of `wit.P i`.
  let lastJ (i : Fin q.1.1) : Fin (wit.P i).length :=
    ⟨(wit.P i).length - 1, Nat.sub_lt (List.length_pos_of_ne_nil (wit.hP_ne i)) Nat.one_pos⟩
  have hlastJ_val : ∀ i, (wit.P i)[(lastJ i).1]'(lastJ i).2 = (wit.P i).getLast (wit.hP_ne i) :=
    fun i => (List.getLast_eq_getElem (wit.hP_ne i)).symm
  -- First index of `wit.P i`.
  let firstJ (i : Fin q.1.1) : Fin (wit.P i).length :=
    ⟨0, List.length_pos_of_ne_nil (wit.hP_ne i)⟩
  have hfirstJ_val : ∀ i, (wit.P i)[(firstJ i).1]'(firstJ i).2 = (wit.P i).head (wit.hP_ne i) :=
    fun i => (List.head_eq_getElem_zero (wit.hP_ne i)).symm
  -- Unique `(i, j)` for any trunk node `u ∈ ⋃ i, wit.P i`.
  have hex_ij : ∀ {u : Fin wit.n}, (∃ i, u ∈ wit.P i) →
      ∃ i : Fin q.1.1, ∃ j : Fin (wit.P i).length, (wit.P i)[j.1]'j.2 = u := by
    rintro u ⟨i, hi⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hi
    exact ⟨i, ⟨j, hj⟩, hget⟩
  -- Map any old node `u` to its bottom copy (if trunk) or `Sum.inr` (if hanging).
  let toBot (u : Fin wit.n) : V' :=
    if h : ∃ i, u ∈ wit.P i then
      let i := (hex_ij h).choose
      let j := (hex_ij h).choose_spec.choose
      botCopy i j
    else
      Sum.inr ⟨u, by push_neg at h; exact h⟩
  have htoOld_toBot : ∀ u, toOld (toBot u) = u := by
    intro u
    unfold toBot
    split_ifs with h
    · exact (hex_ij h).choose_spec.choose_spec
    · rfl
  -- Parent pointer on `V'`.
  let par' : V' → Option V'
    | Sum.inl ⟨i, j, k⟩ =>
      if hk : 0 < k.1 then
        some (Sum.inl ⟨i, j, ⟨k.1 - 1, by omega⟩⟩)
      else if hj : 0 < j.1 then
        some (botCopy i ⟨j.1 - 1, by omega⟩)
      else
        (q.2.parent i).map fun p => botCopy p (lastJ p)
    | Sum.inr ⟨u, hu⟩ =>
      (wit.D.tree.parent u).map toBot
  -- Root of `V'`.
  let root' : V' := topCopy ⟨0, hm⟩ (firstJ ⟨0, hm⟩)
  -- Check `par' x = some y` projects via `toOld` to either `toOld y = toOld x` (within chain)
  -- or `wit.D.tree.parent (toOld x) = some (toOld y)`.
  have hpar'_root : par' root' = none := by
    simp [par', root', topCopy, firstJ, hpar.1]
  have hpar'_none : ∀ x, par' x = none → x = root' := by
    rintro (⟨i, j, k⟩ | ⟨u, hu⟩) h
    · dsimp only [par'] at h
      by_cases hk : 0 < k.1
      · simp only [hk, ↓reduceDIte] at h; cases h
      · by_cases hj : 0 < j.1
        · simp only [hk, hj, ↓reduceDIte] at h; cases h
        · simp only [hk, hj, ↓reduceDIte] at h
          cases hqp : q.2.parent i with
          | some p => simp [hqp] at h
          | none =>
            have hi0 : i = ⟨0, hm⟩ := hpar.eq_zero_of_parent_none i hqp
            subst hi0
            have hj0 : j = firstJ ⟨0, hm⟩ := Fin.ext (by dsimp only [firstJ]; omega)
            subst hj0
            have hk0 : k = ⟨0, hmAt_pos ⟨0, hm⟩ (firstJ ⟨0, hm⟩)⟩ := Fin.ext (by dsimp; omega)
            subst hk0; rfl
    · dsimp only [par'] at h
      cases hp : wit.D.tree.parent u with
      | some p => rw [hp] at h; cases h
      | none =>
        exfalso
        have hu_r : u = wit.D.tree.root := wit.D.tree.parent_eq_none_iff.mp hp
        rw [← wit.hP_root hm] at hu_r
        exact hu ⟨0, hm⟩ (hu_r ▸ List.head_mem (wit.hP_ne _))
  -- Strict rank decrease for `par'`.
  let M : ℕ := 1 + Finset.univ.sup (fun i : Fin q.1.1 => (mult i).sum)
  have hmAt_lt_M : ∀ i j (k : Fin (mAt i j)), k.1 < M := by
    intro i j k
    have h1 : mAt i j ≤ (mult i).sum := List.le_sum_of_mem (List.getElem_mem _)
    have h2 : (mult i).sum ≤ Finset.univ.sup (fun i' : Fin q.1.1 => (mult i').sum) :=
      Finset.le_sup (f := fun i' : Fin q.1.1 => (mult i').sum) (Finset.mem_univ i)
    omega
  let rank : V' → ℕ
    | Sum.inl ⟨i, j, k⟩ => wit.D.tree.depth ((wit.P i)[j.1]'j.2) * M + k.1
    | Sum.inr ⟨u, _⟩ => wit.D.tree.depth u * M
  have hpar'_proj : ∀ x y, par' x = some y →
      (toOld y = toOld x ∧ rank y < rank x) ∨
      (wit.D.tree.parent (toOld x) = some (toOld y) ∧ rank y < rank x) := by
    rintro (⟨i, j, k⟩ | ⟨u, hu⟩) y h
    · dsimp only [par'] at h
      split_ifs at h with hk hj
      · obtain rfl := Option.some.inj h
        left
        refine ⟨rfl, ?_⟩
        dsimp only [rank]; omega
      · obtain rfl := Option.some.inj h
        right
        have hj' : j.1 - 1 + 1 = j.1 := by omega
        have hch := wit.hP_chain i (j.1 - 1) (by omega)
        have hpar_old : wit.D.tree.parent ((wit.P i)[j.1]'j.2) = some ((wit.P i)[j.1 - 1]'(by omega)) := by
          simpa [hj'] using hch
        have hdep : wit.D.tree.depth ((wit.P i)[j.1]'j.2) = wit.D.tree.depth ((wit.P i)[j.1 - 1]'(by omega)) + 1 :=
          wit.D.tree.depth_eq_succ_of_parent hpar_old
        have hlt : mAt i ⟨j.1 - 1, by omega⟩ - 1 < M :=
          hmAt_lt_M i ⟨j.1 - 1, by omega⟩ ⟨mAt i ⟨j.1 - 1, by omega⟩ - 1, Nat.sub_lt (hmAt_pos _ _) Nat.one_pos⟩
        refine ⟨hpar_old, ?_⟩
        dsimp only [rank, botCopy]
        rw [hdep, Nat.succ_mul]; omega
      · cases hqp : q.2.parent i with
        | none => rw [hqp] at h; cases h
        | some p =>
          rw [hqp] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          right
          have hj0 : (wit.P i)[j.1]'j.2 = (wit.P i).head (wit.hP_ne i) := by
            have : j.1 = 0 := by omega
            simp only [this]; exact (List.head_eq_getElem_zero _).symm
          have hpar_old : wit.D.tree.parent (toOld (Sum.inl ⟨i, j, k⟩)) = some (toOld (botCopy p (lastJ p))) := by
            change wit.D.tree.parent ((wit.P i)[j.1]'j.2) = some ((wit.P p)[(lastJ p).1]'(lastJ p).2)
            rw [hj0, hlastJ_val p]
            exact wit.hP_par i p hqp
          have hdep : wit.D.tree.depth ((wit.P i)[j.1]'j.2) = wit.D.tree.depth ((wit.P p)[(lastJ p).1]'(lastJ p).2) + 1 :=
            wit.D.tree.depth_eq_succ_of_parent hpar_old
          have hlt : mAt p (lastJ p) - 1 < M :=
            hmAt_lt_M p (lastJ p) ⟨mAt p (lastJ p) - 1, Nat.sub_lt (hmAt_pos _ _) Nat.one_pos⟩
          refine ⟨hpar_old, ?_⟩
          dsimp only [rank, botCopy]
          rw [hdep, Nat.succ_mul]; omega
    · dsimp only [par'] at h
      cases hp : wit.D.tree.parent u with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        right
        have hdep : wit.D.tree.depth u = wit.D.tree.depth p + 1 := wit.D.tree.depth_eq_succ_of_parent hp
        refine ⟨by simp [toOld, htoOld_toBot, hp], ?_⟩
        unfold toBot
        split_ifs with htr
        · dsimp only [rank, botCopy]
          have hget : (wit.P (hex_ij htr).choose)[(hex_ij htr).choose_spec.choose.1]'(hex_ij htr).choose_spec.choose.2 = p :=
            (hex_ij htr).choose_spec.choose_spec
          have hlt : mAt (hex_ij htr).choose (hex_ij htr).choose_spec.choose - 1 < M :=
            hmAt_lt_M (hex_ij htr).choose (hex_ij htr).choose_spec.choose
              ⟨mAt _ _ - 1, Nat.sub_lt (hmAt_pos _ _) Nat.one_pos⟩
          rw [hget, hdep, Nat.succ_mul]; omega
        · dsimp only [rank]; rw [hdep, Nat.succ_mul]; omega
  let T' : RootedTree V' := rootedTreeOfRank root' par' rank hpar'_root hpar'_none
    (fun x p hp => by rcases hpar'_proj x p hp with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h)
  let D_V' : RootedTD V' := ⟨T', fun x => wit.D.bag (toOld x)⟩
  -- Prove `D_V'.IsRootedTD G VG` via `isRootedTD_of_top_upward`!
  have hD_V' : D_V'.IsRootedTD G VG := by
    apply isRootedTD_of_top_upward D_V'
    · intro x; exact wit.hD.1 (toOld x)
    · intro u hu v hv hadj
      obtain ⟨t, ht1, ht2⟩ := wit.hD.2.2.1 u hu v hv hadj
      exact ⟨toBot t, by simp [D_V', htoOld_toBot, ht1], by simp [D_V', htoOld_toBot, ht2]⟩
    · intro v hv
      let r_old := wit.D.topNode wit.hD hv
      -- Top vertex in `toOld⁻¹(r_old)`!
      let r₀ : V' :=
        if h : ∃ i, r_old ∈ wit.P i then
          topCopy (hex_ij h).choose (hex_ij h).choose_spec.choose
        else
          Sum.inr ⟨r_old, by push_neg at h; exact h⟩
      have hr₀_old : toOld r₀ = r_old := by
        unfold r₀; split_ifs with h
        · exact (hex_ij h).choose_spec.choose_spec
        · rfl
      have hr₀_mem : v ∈ D_V'.bag r₀ := by
        change v ∈ wit.D.bag (toOld r₀); rw [hr₀_old]; exact wit.D.topNode_mem_bag wit.hD hv
      -- Clean uniqueness of top copy: if `toOld y = r_old` and `y` is a top copy (not `k.1 > 0`), then `y = r₀`!
      have htop_eq_r₀ : ∀ y : V', toOld y = r_old →
          (∀ i j k, y = Sum.inl ⟨i, j, k⟩ → k.1 = 0) → y = r₀ := by
        intro y hy_old hk0_all
        cases y with
        | inr uy =>
          have hEq : uy.1 = r_old := hy_old
          have hnot : ¬ ∃ i, r_old ∈ wit.P i := by
            rintro ⟨i, hi⟩; exact uy.2 i (hEq.symm ▸ hi)
          simp only [r₀, hnot, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext hEq)
        | inl ijk =>
          rcases ijk with ⟨i, j, k⟩
          have hk0 : k.1 = 0 := hk0_all i j k rfl
          have hex_r : ∃ i', r_old ∈ wit.P i' := ⟨i, by rw [← hy_old]; exact List.getElem_mem j.2⟩
          simp only [r₀, hex_r, ↓reduceDIte]
          have hget := (hex_ij hex_r).choose_spec.choose_spec
          have hi_eq : (hex_ij hex_r).choose = i := by
            by_contra hne'
            have h1 : (wit.P (hex_ij hex_r).choose)[(hex_ij hex_r).choose_spec.choose.1]'(hex_ij hex_r).choose_spec.choose.2 ∈
                wit.P (hex_ij hex_r).choose := List.getElem_mem _
            have h2 : r_old ∈ wit.P i := by rw [← hy_old]; exact List.getElem_mem j.2
            exact wit.hP_disj _ _ hne' _ h1 (by rw [hget]; exact h2)
          have hj_val : (hex_ij hex_r).choose_spec.choose.1 = j.1 := by
            have hfun : ∀ (i₁ i₂ : Fin q.1.1) (hEq : i₁ = i₂) (j₁ : Fin (wit.P i₁).length),
                (wit.P i₁)[j₁.1]'j₁.2 = (wit.P i₂)[j₁.1]'(hEq ▸ j₁.2) := by rintro i₁ _ rfl _; rfl
            have hget' : (wit.P i)[(hex_ij hex_r).choose_spec.choose.1]'(hi_eq ▸ (hex_ij hex_r).choose_spec.choose.2) =
                (wit.P i)[j.1]'j.2 := (hfun _ _ hi_eq _).symm.trans (hget.trans hy_old.symm)
            exact (List.Nodup.getElem_inj_iff (wit.P_nodup i)).mp hget'
          have hsig : (⟨i, j, k⟩ : TrunkCopy) =
              ⟨(hex_ij hex_r).choose, (hex_ij hex_r).choose_spec.choose, ⟨0, hmAt_pos _ _⟩⟩ := by
            have hfun : ∀ (i₁ i₂ : Fin q.1.1) (hi : i₁ = i₂)
                (j₁ : Fin (wit.P i₁).length) (j₂ : Fin (wit.P i₂).length) (hj : j₁.1 = j₂.1)
                (k₁ : Fin (mAt i₁ j₁)) (k₂ : Fin (mAt i₂ j₂)) (hk : k₁.1 = k₂.1),
                (⟨i₁, j₁, k₁⟩ : TrunkCopy) = ⟨i₂, j₂, k₂⟩ := by
              rintro i₁ _ rfl j₁ j₂ hj k₁ k₂ hk
              have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
              have hk' : k₁ = k₂ := Fin.ext hk; subst hk'; rfl
            exact hfun i _ hi_eq.symm j _ hj_val.symm k _ hk0
          exact congrArg Sum.inl hsig
      have hroot_eq_r₀ : ∀ y : V', par' y = none → wit.D.tree.Ancestor r_old (toOld y) → y = r₀ := by
        intro y hp hanc_y
        have hy_r := hpar'_none y hp
        have hy_old : toOld y = wit.D.tree.root := by
          rw [hy_r]; simp [toOld, root', topCopy, hfirstJ_val, wit.hP_root hm]
        have hr_root : r_old = wit.D.tree.root := by
          have h1 := wit.D.tree.depth_le_of_ancestor hanc_y
          rw [hy_old, wit.D.tree.depth_root] at h1
          exact (wit.D.tree.eq_of_ancestor_of_depth_eq (wit.D.tree.root_ancestor r_old) (by rw [wit.D.tree.depth_root]; omega)).symm
        exact htop_eq_r₀ y (hy_old.trans hr_root.symm) (fun i j k hEq =>
          congrArg (Sum.elim (fun s : TrunkCopy => s.2.2.1) (fun _ : Hang => 0)) (hEq.symm.trans hy_r))
      -- Helper: for any `x` with `wit.D.tree.Ancestor r_old (toOld x)`, `T'.Ancestor r₀ x`!
      have hanc_lift : ∀ x : V', wit.D.tree.Ancestor r_old (toOld x) → T'.Ancestor r₀ x := by
        intro x
        suffices h : ∀ d : ℕ, ∀ y : V', rank y ≤ d →
            wit.D.tree.Ancestor r_old (toOld y) → T'.Ancestor r₀ y from
          h (rank x) x le_rfl
        intro d
        induction d with
        | zero =>
          intro y hy hanc_y
          cases hp : par' y with
          | none => rw [hroot_eq_r₀ y hp hanc_y]; exact T'.ancestor_refl _
          | some p =>
            have hlt : rank p < rank y := by rcases hpar'_proj y p hp with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
            omega
        | succ d ih =>
          intro y hy hanc_y
          by_cases heq : y = r₀
          · rw [heq]; exact T'.ancestor_refl _
          · cases hp : par' y with
            | none => rw [hroot_eq_r₀ y hp hanc_y]; exact T'.ancestor_refl _
            | some p =>
              rcases hpar'_proj y p hp with ⟨hSame, hlt⟩ | ⟨hParOld, hlt⟩
              · exact T'.ancestor_trans (ih p (by omega) (hSame.symm ▸ hanc_y)) (T'.ancestor_of_parent hp)
              · have hne_old : toOld y ≠ r_old := fun hEqOld => heq (htop_eq_r₀ y hEqOld (fun i j k hy_eq => by
                  by_contra hkpos
                  have hk_gt : 0 < k.1 := Nat.pos_of_ne_zero hkpos
                  rw [hy_eq] at hp hParOld
                  dsimp only [par'] at hp
                  simp only [hk_gt, ↓reduceDIte, Option.some.injEq] at hp
                  subst hp
                  exact wit.D.tree.parent_ne_self _ hParOld))
                have hanc_p : wit.D.tree.Ancestor r_old (toOld p) :=
                  wit.D.tree.ancestor_parent_of_ne hanc_y (Ne.symm hne_old) hParOld
                exact T'.ancestor_trans (ih p (by omega) hanc_p) (T'.ancestor_of_parent hp)
      refine ⟨r₀, hr₀_mem, fun u hu => hanc_lift u (wit.D.topNode_ancestor_of_mem_bag wit.hD hv hu), ?_⟩
      intro u p hu hu_ne hp
      rcases hpar'_proj u p hp with ⟨hSame, _⟩ | ⟨hParOld, _⟩
      · change v ∈ wit.D.bag (toOld p); rw [hSame]; exact hu
      · have hanc_u := wit.D.topNode_ancestor_of_mem_bag wit.hD hv hu
        have hne_old : toOld u ≠ r_old := fun hEqOld => hu_ne (htop_eq_r₀ u hEqOld (fun i j k hu_eq => by
          by_contra hkpos
          have hk_gt : 0 < k.1 := Nat.pos_of_ne_zero hkpos
          rw [hu_eq] at hp hParOld
          change par' (Sum.inl ⟨i, j, k⟩) = some p at hp
          dsimp only [par'] at hp
          simp only [hk_gt, ↓reduceDIte, Option.some.injEq] at hp
          subst hp
          exact wit.D.tree.parent_ne_self _ hParOld))
        have hanc_p := wit.D.tree.ancestor_parent_of_ne hanc_u (Ne.symm hne_old) hParOld
        exact wit.D.mem_bag_of_ancestor_of_mem_bag wit.hD hv hanc_p (wit.D.tree.ancestor_of_parent hParOld) hu
  -- Define trunk chains `P_V' i` on `V'`.
  let segCopies (i : Fin q.1.1) (j : Fin (wit.P i).length) : List V' :=
    (List.finRange (mAt i j)).map fun k => Sum.inl ⟨i, j, k⟩
  let P_V' (i : Fin q.1.1) : List V' :=
    (List.finRange (wit.P i).length).flatMap (segCopies i)
  have hseg_ne : ∀ i j, segCopies i j ≠ [] := fun i j => by
    simp only [segCopies, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    exact Nat.ne_of_gt (hmAt_pos i j)
  have hP_V'_ne : ∀ i, P_V' i ≠ [] := fun i =>
    flatMap_ne_nil_of_forall (by simp [List.finRange_eq_nil_iff, wit.hP_ne i]) (fun j _ => hseg_ne i j)
  -- Show `(P_V' i).map cost = expandBy ((wit.P i).map cost) (mult i)`!
  have hP_V'_cost : ∀ i, (P_V' i).map (fun x => (D_V'.bag x \ X).card) =
      expandBy ((wit.P i).map (fun u => (wit.D.bag u \ X).card)) (mult i) := by
    intro i
    have hgen : ∀ (l : List (Fin wit.n)) (f : Fin wit.n → ℕ) (ms : List ℕ) (hlen : ms.length = l.length),
        ((List.finRange l.length).flatMap fun j => List.replicate (ms[j.1]'(hlen.symm ▸ j.2)) (f (l[j.1]'j.2))) =
          expandBy (l.map f) ms := by
      intro l f
      induction l with
      | nil => intro ms hlen; cases ms <;> simp_all [expandBy]
      | cons a as ih =>
        intro ms hlen
        cases ms with
        | nil => simp at hlen
        | cons m ms' =>
          simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
            Function.comp_def, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ, List.map_cons, expandBy]
          congr 1
          exact ih ms' (by simpa using hlen)
    have hmap_seg : ∀ j : Fin (wit.P i).length,
        (segCopies i j).map (fun x => (D_V'.bag x \ X).card) =
          List.replicate (mAt i j) ((wit.D.bag ((wit.P i)[j.1]'j.2) \ X).card) := by
      intro j
      simp only [segCopies, List.map_map, Function.comp_def, D_V', toOld]
      apply List.ext_getElem (by simp)
      intro k hk _
      simp
    rw [List.map_flatMap]
    rw [← hgen (wit.P i) (fun u => (wit.D.bag u \ X).card) (mult i) (hmult_len i)]
    exact List.flatMap_congr (fun j _ => hmap_seg j)
  -- Transport `D_V'` and `P_V'` to `Fin (Fintype.card V')` via `e := Fintype.equivFin V'`.
  let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let D' : RootedTD (Fin (Fintype.card V')) := D_V'.reindex e
  have hD' : D'.IsRootedTD G VG := D_V'.reindex_isRootedTD hD_V' e
  have hw' : D'.WidthAtMost w := D_V'.reindex_widthAtMost (fun x => wit.hw (toOld x)) e
  let P' : Fin q.1.1 → List (Fin (Fintype.card V')) := fun i => (P_V' i).map e
  have hP_V'_head : ∀ i, (P_V' i).head (hP_V'_ne i) = topCopy i (firstJ i) := by
    intro i
    rw [flatMap_head (by simp [List.finRange_eq_nil_iff, wit.hP_ne i]) (fun j _ => hseg_ne i j)]
    have h1 : (List.finRange (wit.P i).length).head (by simp [List.finRange_eq_nil_iff, wit.hP_ne i]) = firstJ i := by
      rw [List.head_eq_getElem_zero]; simp [firstJ]
    rw [h1]
    simp [segCopies, List.head_map, List.head_eq_getElem_zero, topCopy]
  have hP_V'_last : ∀ i, (P_V' i).getLast (hP_V'_ne i) = botCopy i (lastJ i) := by
    intro i
    rw [flatMap_getLast (by simp [List.finRange_eq_nil_iff, wit.hP_ne i]) (fun j _ => hseg_ne i j)]
    have h1 : (List.finRange (wit.P i).length).getLast (by simp [List.finRange_eq_nil_iff, wit.hP_ne i]) = lastJ i := by
      rw [List.getLast_eq_getElem]; simp [lastJ]
    rw [h1]
    simp [segCopies, List.getLast_map, List.getLast_eq_getElem, botCopy]
  have hP_V'_chain : ∀ i j (hj : j + 1 < (P_V' i).length),
      T'.parent ((P_V' i)[j + 1]'hj) = some ((P_V' i)[j]'(by omega)) := by
    intro i
    apply flatMap_adj_chain (fun a b => T'.parent a = some b) (fun j _ => hseg_ne i j)
    · intro j _ k hk
      simp only [segCopies, List.length_map, List.length_finRange] at hk
      simp only [segCopies, List.getElem_map, List.getElem_finRange]
      change par' (Sum.inl ⟨i, j, ⟨k + 1, hk⟩⟩) = some (Sum.inl ⟨i, j, ⟨k, by omega⟩⟩)
      simp [par']
    · intro idx hidx
      simp only [List.length_finRange] at hidx
      simp only [List.getElem_finRange]
      have hhd : (segCopies i ⟨idx + 1, hidx⟩).head (hseg_ne i _) = topCopy i ⟨idx + 1, hidx⟩ := by
        simp [segCopies, List.head_eq_getElem_zero, topCopy]
      have hlt : (segCopies i ⟨idx, by omega⟩).getLast (hseg_ne i _) = botCopy i ⟨idx, by omega⟩ := by
        simp [segCopies, List.getLast_eq_getElem, botCopy]
      change par' ((segCopies i ⟨idx + 1, hidx⟩).head (hseg_ne i _)) =
        some ((segCopies i ⟨idx, by omega⟩).getLast (hseg_ne i _))
      rw [hhd, hlt]
      simp [par', topCopy, botCopy]
  let wit' : BKWitness w W G VG X hX_sub q := {
    n := Fintype.card V'
    D := D'
    hD := hD'
    hw := hw'
    P := P'
    hP_ne := fun i => by simp [P', hP_V'_ne i]
    hP_chain := fun i j hj => by
      simp only [P', List.length_map] at hj
      simp only [P', List.getElem_map, D', RootedTD.reindex, Equiv.symm_apply_apply]
      rw [hP_V'_chain i j hj]; rfl
    hP_root := fun hm' => by
      rw [List.head_map, hP_V'_head ⟨0, hm'⟩]; rfl
    hP_par := fun i p hp => by
      rw [List.head_map, List.getLast_map, hP_V'_head i, hP_V'_last p]
      simp only [D', RootedTD.reindex, Equiv.symm_apply_apply]
      have hpar_i : T'.parent (topCopy i (firstJ i)) = some (botCopy p (lastJ p)) := by
        change par' (Sum.inl ⟨i, firstJ i, ⟨0, hmAt_pos i (firstJ i)⟩⟩) = _
        simp [par', firstJ, hp]
      rw [hpar_i]; rfl
    hP_disj := fun i₁ i₂ hne u hu1 hu2 => by
      obtain ⟨x₁, hx1, rfl⟩ := List.mem_map.mp hu1
      obtain ⟨x₂, hx2, hEq⟩ := List.mem_map.mp hu2
      have hxEq : x₁ = x₂ := e.injective hEq.symm
      subst hxEq
      obtain ⟨j₁, _, h1⟩ := List.mem_flatMap.mp hx1
      obtain ⟨j₂, _, h2⟩ := List.mem_flatMap.mp hx2
      obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨k₂, _, hEq'⟩ := List.mem_map.mp h2
      cases hEq'; exact hne rfl
    hP_bag := fun i u hu => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, _, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
      simpa [D', D_V', RootedTD.reindex, toOld] using wit.hP_bag i _ (List.getElem_mem j.2)
    hP_ext := fun i => by
      have hmap : (P' i).map (fun u => (D'.bag u \ X).card) =
          (P_V' i).map (fun x => (D_V'.bag x \ X).card) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _; simp [D', RootedTD.reindex]
      rw [hmap, hP_V'_cost i]
      have hext : IsExtension ((wit.P i).map fun u => (wit.D.bag u \ X).card)
          (expandBy ((wit.P i).map fun u => (wit.D.bag u \ X).card) (mult i)) :=
        expandBy_isExtension (by simp [hmult_len i]) (hmult_pos i)
      exact extLe_trans ⟨_, _, isExtension_refl _, hext, seqLe_refl _⟩ (wit.hP_ext i) }
  refine ⟨wit', fun i => ?_⟩
  have hmap : (P' i).map (fun u => (D'.bag u \ X).card) =
      (P_V' i).map (fun x => (D_V'.bag x \ X).card) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _; simp [D', RootedTD.reindex]
  rw [hmap, hP_V'_cost i]

end Subdivision

/-! ## Section 4: The Five Soundness Lemmas (`[BK96, §5]`) -/

section SoundnessLemmas

/-- **Soundness 1 (Monotonicity under `BKCharLe`):** if `q₁ ≼ q₂` and `q₁` is realized, then `q₂`
is realized (provided `q₂` is valid for `X.card`). -/
theorem realizes_of_bkCharLe {w W : ℕ} {G : SimpleGraph ℕ} {VG X : Finset ℕ} {hX_sub : X ⊆ VG}
    {q₁ q₂ : BKState w W} (h1 : Realizes w W G VG X hX_sub q₁)
    (hle : BKCharLe q₁ q₂) (hq₂ : q₂.IsValid X.card) :
    Realizes w W G VG X hX_sub q₂ := by
  unfold Realizes at h1 ⊢
  by_cases h0 : X = ∅
  · simp only [h0, ↓reduceIte] at h1 ⊢
    obtain ⟨_, htw⟩ := h1
    have hq₂0 : q₂.1.1 = 0 := by
      have hcard : X.card = 0 := by simp [h0]
      have h2 := hq₂.2; simp [hcard] at h2; exact congrArg Fin.val h2
    exact ⟨hq₂0, htw⟩
  · simp only [h0, ↓reduceIte] at h1 ⊢
    obtain ⟨hq₁, ⟨wit⟩⟩ := h1
    obtain ⟨e, hpar_e, hα_e, hseq_e⟩ := hle
    have hX_ne0 : X.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    have hq1_2 := hq₁.2; simp only [hX_ne0, ↓reduceDIte] at hq1_2
    have hq2_2 := hq₂.2; simp only [hX_ne0, ↓reduceDIte] at hq2_2
    obtain ⟨hm1, hpar1, _, _, _⟩ := hq1_2
    obtain ⟨hm2, hpar2, _, _, _⟩ := hq2_2
    have he_root : e ⟨0, hm1⟩ = ⟨0, hm2⟩ := by
      apply hpar2.eq_zero_of_parent_none
      rw [hpar_e, hpar1.1, Option.map_none]
    have he_symm_root : e.symm ⟨0, hm2⟩ = ⟨0, hm1⟩ := by
      rw [← he_root, Equiv.symm_apply_apply]
    refine ⟨hq₂, ⟨{
      n := wit.n
      D := wit.D
      hD := wit.hD
      hw := wit.hw
      P := fun i => wit.P (e.symm i)
      hP_ne := fun i => wit.hP_ne (e.symm i)
      hP_chain := fun i j hj => wit.hP_chain (e.symm i) j hj
      hP_root := fun _ => by rw [he_symm_root]; exact wit.hP_root hm1
      hP_par := fun i p hp => by
        have hp1 : q₁.2.parent (e.symm i) = some (e.symm p) := by
          have h := hpar_e (e.symm i)
          simp only [Equiv.apply_symm_apply] at h
          rw [hp] at h
          cases hq1p : q₁.2.parent (e.symm i) with
          | none => simp [hq1p] at h
          | some p1 =>
            simp only [hq1p, Option.map_some, Option.some.injEq] at h
            rw [h, Equiv.symm_apply_apply]
        exact wit.hP_par (e.symm i) (e.symm p) hp1
      hP_disj := fun i₁ i₂ hne => wit.hP_disj (e.symm i₁) (e.symm i₂) (fun h => hne (e.symm.injective h))
      hP_bag := fun i u hu => by
        have := hα_e (e.symm i); simp only [Equiv.apply_symm_apply] at this
        rw [this]; exact wit.hP_bag (e.symm i) u hu
      hP_ext := fun i => by
        have := hseq_e (e.symm i); simp only [Equiv.apply_symm_apply] at this
        exact extLe_trans (wit.hP_ext (e.symm i)) this }⟩⟩

/-- **Soundness 2 (Add edges inside boundary `B`):** adding edges inside `B` covered by `qB.2.alpha`
preserves realization of `qB`. -/
theorem realizes_addEdges {w W : ℕ} {G G' : SimpleGraph ℕ} {VG B : Finset ℕ} {hB_sub : B ⊆ VG}
    {qB : BKState w W} (hreal : Realizes w W G VG B hB_sub qB)
    (hedge : ∀ u ∈ VG, ∀ v ∈ VG, G'.Adj u v →
      G.Adj u v ∨ (u ∈ B ∧ v ∈ B ∧ ∃ i : Fin qB.1.1,
        u ∈ decodeBnd B (qB.2.alpha i) ∧ v ∈ decodeBnd B (qB.2.alpha i))) :
    Realizes w W G' VG B hB_sub qB := by
  unfold Realizes at hreal ⊢
  by_cases h0 : B = ∅
  · simp only [h0, ↓reduceIte] at hreal ⊢
    obtain ⟨hq0, n, D, hD, hw⟩ := hreal
    refine ⟨hq0, n, D, ⟨hD.1, hD.2.1, ?_, hD.2.2.2⟩, hw⟩
    intro u hu v hv hadj
    rcases hedge u hu v hv hadj with hG | ⟨huB, _, _⟩
    · exact hD.2.2.1 u hu v hv hG
    · rw [h0] at huB; exact absurd huB (Finset.notMem_empty _)
  · simp only [h0, ↓reduceIte] at hreal ⊢
    obtain ⟨hqB, ⟨wit⟩⟩ := hreal
    have hD' : wit.D.IsRootedTD G' VG := by
      refine ⟨wit.hD.1, wit.hD.2.1, ?_, wit.hD.2.2.2⟩
      intro u hu v hv hadj
      rcases hedge u hu v hv hadj with hG | ⟨_, _, i, hui, hvi⟩
      · exact wit.hD.2.2.1 u hu v hv hG
      · have hbag := wit.hP_bag i _ (List.head_mem (wit.hP_ne i))
        exact ⟨(wit.P i).head (wit.hP_ne i),
          (Finset.mem_inter.mp (hbag.symm ▸ hui)).1,
          (Finset.mem_inter.mp (hbag.symm ▸ hvi)).1⟩
    exact ⟨hqB, ⟨{ wit with hD := hD' }⟩⟩

/-- **Soundness 3 (Leaf realization):** any valid `qB` on `B = VG` whose `alpha` bags cover all
edges of `(G, B)` is realized directly by its own trunk `rootedTreeOfParent` with `0` internal
vertices! -/
theorem realizes_leaf {w W : ℕ} {G : SimpleGraph ℕ} {B : Finset ℕ}
    {qB : BKState w W} (hqB : qB.IsValid B.card)
    (hedge : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v →
      ∃ i : Fin qB.1.1, u ∈ decodeBnd B (qB.2.alpha i) ∧ v ∈ decodeBnd B (qB.2.alpha i)) :
    Realizes w W G B B (Finset.Subset.refl B) qB := by
  unfold Realizes
  split_ifs with h0
  · have hq0 : qB.1.1 = 0 := by
      have hcard : B.card = 0 := by simp [h0]
      have h2 := hqB.2; simp [hcard] at h2; exact congrArg Fin.val h2
    let T0 : RootedTree (Fin 1) :=
      { root := ⟨0, by omega⟩, parent := fun _ => none, parent_root := rfl,
        reaches_root := fun x => ⟨0, by simp [Fin.eq_zero x]⟩ }
    refine ⟨hq0, 1, ⟨T0, fun _ => ∅⟩, ?_, fun _ => by simp⟩
    refine ⟨fun _ _ h => absurd h (Finset.notMem_empty _),
      fun v hv => by rw [h0] at hv; exact absurd hv (Finset.notMem_empty _),
      fun u hu => by rw [h0] at hu; exact absurd hu (Finset.notMem_empty _),
      fun v hv => by rw [h0] at hv; exact absurd hv (Finset.notMem_empty _)⟩
  · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    have hB_ne0 : B.card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
    have hq2 := hqB.2; simp only [hB_ne0, ↓reduceDIte] at hq2
    obtain ⟨hm, hpar, hnode, htop_q, hconv_q⟩ := hq2
    let T := rootedTreeOfParent hm qB.2.parent hpar
    let D : RootedTD (Fin qB.1.1) := ⟨T, fun i => decodeBnd B (qB.2.alpha i)⟩
    have hD : D.IsRootedTD G B := by
      apply isRootedTD_of_top_upward D
      · intro i; exact decodeBnd_subset B (qB.2.alpha i)
      · exact hedge
      · intro v hv
        have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_sort
        have hidx_c : idx < B.card := by rwa [Finset.length_sort] at hidx
        obtain ⟨t, ht_in, ht_anc⟩ := htop_q ⟨idx, hidx_c⟩
        have hmem_iff : ∀ u, v ∈ D.bag u ↔ (⟨idx, by have := hqB.1; omega⟩ : Fin (W + 1)) ∈ qB.2.alpha u := by
          intro u
          change v ∈ decodeBnd B (qB.2.alpha u) ↔ _
          rw [mem_decodeBnd_iff]
          constructor
          · rintro ⟨x, hx, hx_lt, hx_eq⟩
            have hnodup := Finset.sort_nodup B (· ≤ ·)
            have hEq : x.1 = idx := (List.Nodup.getElem_inj_iff hnodup).mp (hx_eq.trans hget.symm)
            exact (Fin.ext hEq : x = ⟨idx, by have := hqB.1; omega⟩) ▸ hx
          · intro hx
            exact ⟨⟨idx, by have := hqB.1; omega⟩, hx, hidx, hget⟩
        refine ⟨t, (hmem_iff t).mpr ht_in, fun u hu => ht_anc u ((hmem_iff u).mp hu), ?_⟩
        intro u p hu hu_ne hp
        have hanc_tp := T.ancestor_parent_of_ne (ht_anc u ((hmem_iff u).mp hu)) (Ne.symm hu_ne) hp
        exact (hmem_iff p).mpr (hconv_q ⟨idx, hidx_c⟩ t p u hanc_tp (T.ancestor_of_parent hp) ht_in ((hmem_iff u).mp hu))
    have hw : D.WidthAtMost w := by
      intro i
      obtain ⟨hsub, hne, hbd⟩ := hnode i
      obtain ⟨c, cs, hseq⟩ := List.exists_cons_of_ne_nil hne
      have hc := hbd c (by rw [hseq]; exact List.mem_cons_self)
      have hcard := card_decodeBnd (X := B) hsub
      change (decodeBnd B (qB.2.alpha i)).card ≤ w + 1
      omega
    refine ⟨hqB, ⟨{
      n := qB.1.1
      D := D
      hD := hD
      hw := hw
      P := fun i => [i]
      hP_ne := fun _ => List.cons_ne_nil _ _
      hP_chain := fun _ _ hj => by simp at hj
      hP_root := fun _ => rfl
      hP_par := fun i p hp => hp
      hP_disj := fun i₁ i₂ hne u h1 h2 => by
        simp only [List.mem_singleton] at h1 h2; exact hne (h1.symm.trans h2)
      hP_bag := fun i u hu => by
        simp only [List.mem_singleton] at hu
        rw [hu]
        exact Finset.inter_eq_left.mpr (decodeBnd_subset B (qB.2.alpha i))
      hP_ext := fun i => by
        have hsdiff : (D.bag i \ B).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (decodeBnd_subset B _))
        simp only [List.map_cons, List.map_nil, hsdiff]
        exact extLe_const_zero (List.cons_ne_nil 0 []) (hnode i).2.1 (by simp) }⟩⟩

/-- **Soundness 4 (Multi-vertex Introduce / inverse of Delete, `[BK96, §5]`):**
given `Realizes G_y V_y Y q_y` where `V_y ∩ B = Y`, `qB` valid for `B`, and
`BKCharLe q_y (projectChar false qB B Y)`, we get `Realizes G_y (V_y ∪ B) B qB`! -/
theorem project_sound_introduce {w W : ℕ} {G_y : SimpleGraph ℕ} {V_y B Y : Finset ℕ}
    (hY_sub : Y ⊆ V_y) (hY_B : Y ⊆ B) (hinter : V_y ∩ B = Y)
    (hedge_Vy : ∀ u ∈ V_y ∪ B, ∀ v ∈ V_y ∪ B, G_y.Adj u v → u ∈ V_y ∧ v ∈ V_y)
    {q_y qB : BKState w W} (hqB : qB.IsValid B.card)
    (hreal_y : Realizes w W G_y V_y Y hY_sub q_y)
    (hle : BKCharLe q_y (projectChar w W false qB B Y hY_B hqB)) :
    Realizes w W G_y (V_y ∪ B) B Finset.subset_union_right qB := by
  classical
  by_cases hB0 : B = ∅
  · -- `B = ∅` implies `Y = ∅` and `V_y ∪ B = V_y`!
    have hY0 : Y = ∅ := Finset.subset_empty.mp (hB0 ▸ hY_B)
    have hEq : V_y ∪ B = V_y := by simp [hB0]
    unfold Realizes at hreal_y ⊢
    simp only [hB0, ↓reduceIte]
    simp only [hY0, ↓reduceIte] at hreal_y
    have hq0 : qB.1.1 = 0 := by
      have hcard : B.card = 0 := by simp [hB0]
      have h2 := hqB.2; simp [hcard] at h2; exact congrArg Fin.val h2
    exact ⟨hq0, by rw [Finset.union_empty]; exact hreal_y.2⟩
  · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    have hB_ne0 : B.card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
    have hq2 := hqB.2; simp only [hB_ne0, ↓reduceDIte] at hq2
    obtain ⟨hmB, hparB, hnodeB, htopB, hconvB⟩ := hq2
    let TB := rootedTreeOfParent hmB qB.2.parent hparB
    by_cases hY0 : Y = ∅
    · -- Subcase 1: `Y = ∅`, so `V_y` and `B` are disjoint! Attach `D₀` of `(G_y, V_y)` to `TB`!
      have hdisj : Disjoint V_y B := Finset.disjoint_iff_inter_eq_empty.mpr (hinter.trans hY0)
      obtain ⟨n₀, D₀, hD₀, hw₀⟩ := realizes_treewidthAtMost hreal_y
      let V' := Fin qB.1.1 ⊕ Fin n₀
      let par' : V' → Option V'
        | Sum.inl i => (qB.2.parent i).map Sum.inl
        | Sum.inr u => match D₀.tree.parent u with
          | none => some (Sum.inl ⟨0, hmB⟩)
          | some p => some (Sum.inr p)
      let M := 1 + Fintype.card (Fin qB.1.1)
      let rank : V' → ℕ
        | Sum.inl i => TB.depth i
        | Sum.inr u => M + D₀.tree.depth u
      have hpar'_root : par' (Sum.inl ⟨0, hmB⟩) = none := by simp [par', hparB.1]
      have hpar'_none : ∀ x, par' x = none → x = Sum.inl ⟨0, hmB⟩ := by
        rintro (i | u) h
        · dsimp only [par'] at h
          cases hp : qB.2.parent i with
          | some _ => rw [hp] at h; cases h
          | none => exact congrArg Sum.inl (hparB.eq_zero_of_parent_none i hp)
        · dsimp only [par'] at h
          cases hp : D₀.tree.parent u <;> simp [hp] at h
      have hpar'_rank : ∀ x p, par' x = some p → rank p < rank x := by
        rintro (i | u) p h
        · dsimp only [par'] at h
          cases hp : qB.2.parent i with
          | none => rw [hp] at h; cases h
          | some pi =>
            rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have := TB.depth_eq_succ_of_parent hp; dsimp only [rank]; omega
        · dsimp only [par'] at h
          cases hp : D₀.tree.parent u with
          | none =>
            rw [hp] at h; simp only [Option.some.injEq] at h; subst h
            have : TB.depth ⟨0, hmB⟩ = 0 := TB.depth_root
            dsimp only [rank, M]; omega
          | some pu =>
            rw [hp] at h; simp only [Option.some.injEq] at h; subst h
            have := D₀.tree.depth_eq_succ_of_parent hp; dsimp only [rank]; omega
      let T' := rootedTreeOfRank (Sum.inl ⟨0, hmB⟩) par' rank hpar'_root hpar'_none hpar'_rank
      let D_V' : RootedTD V' := ⟨T', fun x => match x with
        | Sum.inl i => decodeBnd B (qB.2.alpha i)
        | Sum.inr u => D₀.bag u⟩
      have hanc_inl : ∀ i j, TB.Ancestor i j → T'.Ancestor (Sum.inl i) (Sum.inl j) := by
        intro i j ⟨k, hk⟩
        induction k generalizing j with
        | zero => have hEq : j = i := Option.some.inj hk; subst hEq; exact T'.ancestor_refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply] at hk
          change (parentStep qB.2.parent)^[k] (qB.2.parent j) = some i at hk
          cases hp : qB.2.parent j with
          | none => rw [hp, parentStep_iterate_none] at hk; cases hk
          | some p =>
            rw [hp] at hk
            exact T'.ancestor_trans (ih (j := p) hk) (T'.ancestor_of_parent (by simp [T', rootedTreeOfRank, par', hp]))
      have hanc_inr : ∀ u v, D₀.tree.Ancestor u v → T'.Ancestor (Sum.inr u) (Sum.inr v) := by
        intro u v ⟨k, hk⟩
        induction k generalizing v with
        | zero => have hEq : v = u := Option.some.inj hk; subst hEq; exact T'.ancestor_refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply] at hk
          change D₀.tree.step^[k] (D₀.tree.parent v) = some u at hk
          cases hp : D₀.tree.parent v with
          | none => rw [hp, D₀.tree.step_iterate_none] at hk; cases hk
          | some p =>
            rw [hp] at hk
            exact T'.ancestor_trans (ih (v := p) hk) (T'.ancestor_of_parent (by simp [T', rootedTreeOfRank, par', hp]))
      have hD_V' : D_V'.IsRootedTD G_y (V_y ∪ B) := by
        apply isRootedTD_of_top_upward D_V'
        · rintro (i | u)
          · exact Finset.Subset.trans (decodeBnd_subset B _) Finset.subset_union_right
          · exact Finset.Subset.trans (hD₀.1 u) Finset.subset_union_left
        · intro u hu v hv hadj
          obtain ⟨hu', hv'⟩ := hedge_Vy u hu v hv hadj
          obtain ⟨t, ht1, ht2⟩ := hD₀.2.2.1 u hu' v hv' hadj
          exact ⟨Sum.inr t, ht1, ht2⟩
        · intro v hv
          rcases Finset.mem_union.mp hv with hv_Vy | hv_B
          · let r₀ := D₀.topNode hD₀ hv_Vy
            refine ⟨Sum.inr r₀, D₀.topNode_mem_bag hD₀ hv_Vy, ?_, ?_⟩
            · rintro (i | u) hu
              · exfalso
                exact Finset.disjoint_left.mp hdisj hv_Vy (decodeBnd_subset B _ hu)
              · exact hanc_inr r₀ u (D₀.topNode_ancestor_of_mem_bag hD₀ hv_Vy hu)
            · rintro (i | u) p hu hne hp
              · exfalso; exact Finset.disjoint_left.mp hdisj hv_Vy (decodeBnd_subset B _ hu)
              · change par' (Sum.inr u) = some p at hp; dsimp only [par'] at hp
                cases hpu : D₀.tree.parent u with
                | none =>
                  exfalso
                  have hu_r : u = D₀.tree.root := D₀.tree.parent_eq_none_iff.mp hpu
                  have hr_r : r₀ = D₀.tree.root :=
                    (D₀.tree.eq_of_ancestor_of_depth_eq (D₀.tree.root_ancestor r₀) (by
                      have hle : D₀.tree.depth r₀ ≤ D₀.tree.depth D₀.tree.root :=
                        D₀.tree.depth_le_of_ancestor (hu_r ▸ D₀.topNode_ancestor_of_mem_bag hD₀ hv_Vy hu)
                      rw [D₀.tree.depth_root] at hle ⊢; omega)).symm
                  exact hne (congrArg Sum.inr (hu_r.trans hr_r.symm))
                | some pu =>
                  rw [hpu] at hp; simp only [Option.some.injEq] at hp; subst hp
                  have hne_u : u ≠ r₀ := fun h => hne (congrArg Sum.inr h)
                  exact D₀.mem_bag_of_ancestor_of_mem_bag hD₀ hv_Vy
                    (D₀.tree.ancestor_parent_of_ne (D₀.topNode_ancestor_of_mem_bag hD₀ hv_Vy hu) (Ne.symm hne_u) hpu)
                    (D₀.tree.ancestor_of_parent hpu) hu
          · have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv_B
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_sort
            have hidx_c : idx < B.card := by rwa [Finset.length_sort] at hidx
            obtain ⟨t, ht_in, ht_anc⟩ := htopB ⟨idx, hidx_c⟩
            have hmem_iff : ∀ i, v ∈ decodeBnd B (qB.2.alpha i) ↔ (⟨idx, by have := hqB.1; omega⟩ : Fin (W + 1)) ∈ qB.2.alpha i := by
              intro i; rw [mem_decodeBnd_iff]
              constructor
              · rintro ⟨x, hx, _, hx_eq⟩
                have hEq : x.1 = idx := (List.Nodup.getElem_inj_iff (Finset.sort_nodup B (· ≤ ·))).mp (hx_eq.trans hget.symm)
                exact (Fin.ext hEq : x = ⟨idx, by have := hqB.1; omega⟩) ▸ hx
              · intro hx; exact ⟨⟨idx, by have := hqB.1; omega⟩, hx, hidx, hget⟩
            refine ⟨Sum.inl t, (hmem_iff t).mpr ht_in, ?_, ?_⟩
            · rintro (i | u) hu
              · exact hanc_inl t i (ht_anc i ((hmem_iff i).mp hu))
              · exfalso; exact Finset.disjoint_left.mp hdisj (hD₀.1 u hu) hv_B
            · rintro (i | u) p hu hne hp
              · change par' (Sum.inl i) = some p at hp; dsimp only [par'] at hp
                cases hpi : qB.2.parent i with
                | none => rw [hpi] at hp; cases hp
                | some pi =>
                  rw [hpi] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                  have hne_i : i ≠ t := fun h => hne (congrArg Sum.inl h)
                  exact (hmem_iff pi).mpr (hconvB ⟨idx, hidx_c⟩ t pi i
                    (TB.ancestor_parent_of_ne (ht_anc i ((hmem_iff i).mp hu)) (Ne.symm hne_i) hpi)
                    (TB.ancestor_of_parent hpi) ht_in ((hmem_iff i).mp hu))
              · exfalso; exact Finset.disjoint_left.mp hdisj (hD₀.1 u hu) hv_B
      have hw_V' : D_V'.WidthAtMost w := by
        rintro (i | u)
        · obtain ⟨hsub, hne, hbd⟩ := hnodeB i
          obtain ⟨c, cs, hseq⟩ := List.exists_cons_of_ne_nil hne
          have hc := hbd c (by rw [hseq]; exact List.mem_cons_self)
          have hcard := card_decodeBnd (X := B) hsub
          change (decodeBnd B (qB.2.alpha i)).card ≤ w + 1; omega
        · exact hw₀ u
      let e := Fintype.equivFin V'
      unfold Realizes; simp only [hB0, ↓reduceIte]
      refine ⟨hqB, ⟨{
        n := Fintype.card V'
        D := D_V'.reindex e
        hD := D_V'.reindex_isRootedTD hD_V' e
        hw := D_V'.reindex_widthAtMost hw_V' e
        P := fun i => [e (Sum.inl i)]
        hP_ne := fun _ => List.cons_ne_nil _ _
        hP_chain := fun _ _ hj => by simp at hj
        hP_root := fun _ => rfl
        hP_par := fun i p hp => by
          simp [RootedTD.reindex, D_V', T', rootedTreeOfRank, par', hp]
        hP_disj := fun i₁ i₂ hne u h1 h2 => by
          simp only [List.mem_singleton] at h1 h2
          have := e.injective (h1.symm.trans h2); cases this; exact hne rfl
        hP_bag := fun i u hu => by
          simp only [List.mem_singleton] at hu; subst hu
          simpa [RootedTD.reindex, D_V'] using Finset.inter_eq_left.mpr (decodeBnd_subset B (qB.2.alpha i))
        hP_ext := fun i => by
          have hsdiff : ((D_V'.reindex e).bag (e (Sum.inl i)) \ B).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (by
              simpa [RootedTD.reindex, D_V'] using decodeBnd_subset B (qB.2.alpha i)))
          simp only [List.map_cons, List.map_nil, hsdiff]
          exact extLe_const_zero (List.cons_ne_nil 0 []) (hnodeB i).2.1 (by simp) }⟩⟩
    · -- Subcase 2: `Y ≠ ∅`!
      have hY_ne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY0
      have hY_ne0 : Y.card ≠ 0 := Finset.card_ne_zero.mpr hY_ne
      let qProj := projectChar w W false qB B Y hY_B hqB
      have hqProj_val : qProj.IsValid Y.card := projectChar_isValid w W false qB B Y hY_B hqB
      have hreal_proj : Realizes w W G_y V_y Y hY_sub qProj :=
        realizes_of_bkCharLe hreal_y hle hqProj_val
      unfold Realizes at hreal_proj
      simp only [hY0, ↓reduceIte] at hreal_proj
      obtain ⟨_, ⟨wit0⟩⟩ := hreal_proj
      -- Identify `Lq := stateTrunkData qB hY_B hY_ne hqB` and rewrite `qProj = Lq.compress ...`.
      let Lq := stateTrunkData qB hY_B hY_ne hqB
      have hY_le : Lq.X.card ≤ W + 1 := le_trans (Finset.card_le_card hY_B) hqB.1
      let cZero : Fin qB.1.1 → List ℕ := fun j => (qB.2.seq j).1.map (· + 0)
      have hcZero_eq : ∀ j, cZero j = (qB.2.seq j).1 := fun j => by simp [cZero]
      have hqProj_def : ∃ hc_ne hc_bd, qProj = Lq.compress hY_le cZero hc_ne hc_bd := by
        refine ⟨fun j _ h => (hnodeB j).2.1 (List.map_eq_nil_iff.mp h), ?_, ?_⟩
        · intro j _ c hc
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          have hbd := (hnodeB j).2.2 c₀ hc₀
          have hcard := card_decodeBnd (X := B) (hnodeB j).1
          have hsub := Finset.card_le_card (Finset.inter_subset_left (s₁ := decodeBnd B (qB.2.alpha j)) (s₂ := Y))
          change (decodeBnd B (qB.2.alpha j) ∩ Y).card + (c₀ + 0) ≤ w + 1
          omega
        · unfold qProj projectChar; simp only [hY_ne, ↓reduceDIte]; rfl
      obtain ⟨hc_ne, hc_bd, hqProj_eq⟩ := hqProj_def
      -- Transport `wit0` across `hqProj_eq` so `qProj_raw := Lq.compress ...` has `qProj_raw.1.1 = Lq.segHeads.card` definitionally!
      let qProj_raw := Lq.compress hY_le cZero hc_ne hc_bd
      have hwit0_raw : Nonempty (BKWitness w W G_y V_y Y hY_sub qProj_raw) := by
        change Nonempty (BKWitness w W G_y V_y Y hY_sub (Lq.compress hY_le cZero hc_ne hc_bd))
        rw [← hqProj_eq]; exact ⟨wit0⟩
      obtain ⟨wit_raw⟩ := hwit0_raw
      have hqProj_raw_val : qProj_raw.IsValid Y.card := by
        change (Lq.compress hY_le cZero hc_ne hc_bd).IsValid Y.card
        rw [← hqProj_eq]; exact hqProj_val
      -- For each `i : Fin Lq.segHeads.card`, split `ExtLe (costs (wit_raw.P i)) ((Lq.segPath h).flatMap seq_qB)`!
      have hsplit : ∀ i : Fin Lq.segHeads.card,
          ∃ (ms : List ℕ) (parts : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length → List ℕ),
            ms.length = (wit_raw.P i).length ∧ (∀ m ∈ ms, 0 < m) ∧
            (∀ r, parts r ≠ []) ∧
            expandBy ((wit_raw.P i).map fun u => (wit_raw.D.bag u \ Y).card) ms =
              (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).flatMap parts ∧
            ∀ r, ExtLe (parts r) (qB.2.seq ((Lq.segPath (Lq.headEquiv.symm i).1)[r.1]'r.2)).1 := by
        intro i
        let h := Lq.headEquiv.symm i
        have hcost_ext : ExtLe ((wit_raw.P i).map fun u => (wit_raw.D.bag u \ Y).card)
            ((Lq.segPath h.1).flatMap fun j => (qB.2.seq j).1) := by
          have h1 := wit_raw.hP_ext i
          have h2 : ExtLe (qProj_raw.2.seq i).1 ((Lq.segPath h.1).flatMap cZero) :=
            (typicalReduces_extLe_both (typicalSeq_spec _).1).2
          have h3 : (Lq.segPath h.1).flatMap cZero = (Lq.segPath h.1).flatMap (fun j => (qB.2.seq j).1) :=
            List.flatMap_congr (fun j _ => hcZero_eq j)
          rw [h3] at h2
          exact extLe_trans h1 h2
        obtain ⟨parts, hparts_ne, hparts_ext, hparts_le⟩ :=
          extLe_flatMap_split (Lq.segPath_ne_nil h.2) (fun j _ => (hnodeB j).2.1) hcost_ext
        obtain ⟨ms, hms_len, hms_pos, hms_eq⟩ := isExtension_iff_exists_expandBy.mp hparts_ext
        exact ⟨ms, parts, by simpa using hms_len, hms_pos, hparts_ne, hms_eq.symm, hparts_le⟩
      let mult : Fin qProj_raw.1.1 → List ℕ := fun i => (hsplit i).choose
      let parts : ∀ i : Fin Lq.segHeads.card, Fin (Lq.segPath (Lq.headEquiv.symm i).1).length → List ℕ :=
        fun i => (hsplit i).choose_spec.choose
      have hsplit_spec : ∀ i : Fin Lq.segHeads.card,
          (mult i).length = (wit_raw.P i).length ∧ (∀ m ∈ mult i, 0 < m) ∧
          (∀ r, parts i r ≠ []) ∧
          expandBy ((wit_raw.P i).map fun u => (wit_raw.D.bag u \ Y).card) (mult i) =
            (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).flatMap (parts i) ∧
          ∀ r, ExtLe (parts i r) (qB.2.seq ((Lq.segPath (Lq.headEquiv.symm i).1)[r.1]'r.2)).1 :=
        fun i => (hsplit i).choose_spec.choose_spec
      -- Subdivide `wit_raw` by `mult`!
      obtain ⟨wit1, hP1_cost⟩ :=
        subdivide_witness hqProj_raw_val hY_ne wit_raw mult (fun i => (hsplit_spec i).1) (fun i => (hsplit_spec i).2.1)
      -- Split each `P1 i` into contiguous non-empty sublists `Q_idx i r` matching `(parts i r).length`!
      have hslice_list : ∀ (L : List (Fin wit1.n)) (lens : List ℕ),
          L.length = lens.sum →
          ∃ slices : Fin lens.length → List (Fin wit1.n),
            (∀ r, (slices r).length = lens[r.1]'r.2) ∧
            L = (List.finRange lens.length).flatMap slices := by
        intro L lens
        induction lens generalizing L with
        | nil =>
          intro hlen
          have hL : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, by simp [hL]⟩
        | cons d ds ih =>
          intro hlen
          simp only [List.sum_cons] at hlen
          have hd_le : d ≤ L.length := by omega
          obtain ⟨slices', hsl_len, hsl_eq⟩ := ih (L.drop d) (by simp [hlen])
          refine ⟨fun r => match r with
            | ⟨0, _⟩ => L.take d
            | ⟨r' + 1, hr'⟩ => slices' ⟨r', by simpa using hr'⟩, ?_, ?_⟩
          · rintro ⟨r, hr⟩
            cases r with
            | zero => simp [hd_le]
            | succ r' => exact hsl_len ⟨r', by simpa using hr⟩
          · simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
              Function.comp_def]
            change L = L.take d ++ (List.finRange ds.length).flatMap slices'
            rw [← hsl_eq, List.take_append_drop]
      have hslice_i : ∀ i : Fin Lq.segHeads.card,
          ∃ slices : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length → List (Fin wit1.n),
            (∀ r, slices r ≠ []) ∧
            wit1.P i = (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).flatMap slices ∧
            ∀ r, (slices r).map (fun u => (wit1.D.bag u \ Y).card) = parts i r := by
        intro i
        let m_i := (Lq.segPath (Lq.headEquiv.symm i).1).length
        let lens : List ℕ := (List.finRange m_i).map fun r => (parts i r).length
        have hlen_eq : (wit1.P i).length = lens.sum := by
          have h1 := congrArg List.length (hP1_cost i)
          rw [List.length_map, (hsplit_spec i).2.2.2.1, List.length_flatMap] at h1
          exact h1
        obtain ⟨slices0, hsl_len, hsl_eq⟩ := hslice_list (wit1.P i) lens hlen_eq
        have hlen_lens : lens.length = m_i := by simp [lens]
        let slices : Fin m_i → List (Fin wit1.n) := fun r => slices0 ⟨r.1, hlen_lens.symm ▸ r.2⟩
        have hsl_len' : ∀ r, (slices r).length = (parts i r).length := fun r => by
          have := hsl_len ⟨r.1, hlen_lens.symm ▸ r.2⟩
          simpa [slices, lens] using this
        have hsl_eq' : wit1.P i = (List.finRange m_i).flatMap slices := by
          have hfun : ∀ (n₁ n₂ : ℕ) (hEq : n₁ = n₂) (f : Fin n₁ → List (Fin wit1.n)),
              (List.finRange n₁).flatMap f = (List.finRange n₂).flatMap (fun r => f ⟨r.1, hEq.symm ▸ r.2⟩) := by
            rintro n₁ _ rfl _; rfl
          rw [hsl_eq, hfun lens.length m_i hlen_lens slices0]
        -- Prove each `(slices r).map cost = parts i r` by matching flattened lists of equal chunk lengths!
        have hchunk_eq : ∀ (k : ℕ) (A B : Fin k → List ℕ),
            (∀ r, (A r).length = (B r).length) →
            (List.finRange k).flatMap A = (List.finRange k).flatMap B →
            ∀ r, A r = B r := by
          intro k
          induction k with
          | zero => intro _ _ _ _ r; exact Fin.elim0 r
          | succ k ih =>
            intro A B hlen hfm r
            simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, Function.comp_def] at hfm
            have h0 := List.append_inj hfm (hlen 0)
            rcases r with ⟨r', hr'⟩
            cases r' with
            | zero => exact h0.1
            | succ r'' =>
              exact ih (fun x => A x.succ) (fun x => B x.succ) (fun x => hlen x.succ) h0.2 ⟨r'', by omega⟩
        have hmap_eq : ∀ r, (slices r).map (fun u => (wit1.D.bag u \ Y).card) = parts i r := by
          apply hchunk_eq m_i (fun r => (slices r).map fun u => (wit1.D.bag u \ Y).card) (parts i)
          · intro r; rw [List.length_map, hsl_len' r]
          · rw [← List.map_flatMap, ← hsl_eq', hP1_cost i, (hsplit_spec i).2.2.2.1]
        refine ⟨slices, fun r h => (hsplit_spec i).2.2.1 r (by rw [← hmap_eq r, h]; rfl), hsl_eq', hmap_eq⟩
      let slices := fun i => (hslice_i i).choose
      have hslices_ne : ∀ i r, slices i r ≠ [] := fun i => (hslice_i i).choose_spec.1
      have hslices_fm : ∀ i, wit1.P i = (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).flatMap (slices i) :=
        fun i => (hslice_i i).choose_spec.2.1
      have hslices_cost : ∀ i r, (slices i r).map (fun u => (wit1.D.bag u \ Y).card) = parts i r :=
        fun i => (hslice_i i).choose_spec.2.2
      -- For every `j ∈ Lq.trunkNodes`, extract its unique `(i_j, r_j)` and chain `Q j := slices i_j r_j`!
      have hidx_of_trunk : ∀ {j : Fin qB.1.1} (hj : j ∈ Lq.trunkNodes),
          ∃ r : Fin (Lq.segPath (Lq.segHead j)).length,
            (Lq.segPath (Lq.segHead j))[r.1]'r.2 = j := by
        intro j hj
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Lq.mem_segPath_segHead hj)
        exact ⟨⟨idx, hidx⟩, hget⟩
      let iOf {j : Fin qB.1.1} (hj : j ∈ Lq.trunkNodes) : Fin Lq.segHeads.card :=
        Lq.headEquiv ⟨Lq.segHead j, (Lq.segHead_spec hj).1⟩
      have hiOf_val : ∀ {j} (hj : j ∈ Lq.trunkNodes),
          (Lq.headEquiv.symm (iOf hj)).1 = Lq.segHead j := fun hj => by simp [iOf]
      let Q {j : Fin qB.1.1} (hj : j ∈ Lq.trunkNodes) : List (Fin wit1.n) :=
        slices (iOf hj) ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩
      have hQ_ne : ∀ {j} (hj : j ∈ Lq.trunkNodes), Q hj ≠ [] := fun hj => hslices_ne _ _
      -- Every `Q hj` is a slice of `wit1.P (iOf hj)` with `ExtLe` and `Q` partition property!
      have hQ_eq_slice : ∀ (i : Fin Lq.segHeads.card) (r : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length),
          let j := (Lq.segPath (Lq.headEquiv.symm i).1)[r.1]'r.2
          have hj : j ∈ Lq.trunkNodes := (Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 (List.getElem_mem r.2)).1
          Q hj = slices i r := by
        intro i r j hj
        have hsh_j : Lq.segHead j = (Lq.headEquiv.symm i).1 :=
          (Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 (List.getElem_mem r.2)).2.1
        have hi_eq : iOf hj = i := by
          apply Lq.headEquiv.symm.injective
          apply Subtype.ext
          rw [hiOf_val hj, hsh_j]
        have hnodup := Lq.segPath_nodup (Lq.headEquiv.symm i).2
        have hget1 := (hidx_of_trunk hj).choose_spec
        have hr_eq : (hidx_of_trunk hj).choose.1 = r.1 := by
          have hfun_g : ∀ (a b : Fin qB.1.1) (hEq : a = b) (k : ℕ) (hk : k < (Lq.segPath a).length),
              (Lq.segPath a)[k]'hk = (Lq.segPath b)[k]'(hEq ▸ hk) := by rintro a _ rfl _ _; rfl
          have h1 : (Lq.segPath (Lq.headEquiv.symm i).1)[(hidx_of_trunk hj).choose.1]'(hsh_j ▸ (hidx_of_trunk hj).choose.2) =
              (Lq.segPath (Lq.headEquiv.symm i).1)[r.1]'r.2 :=
            (hfun_g _ _ hsh_j _ _).symm.trans hget1
          exact (List.Nodup.getElem_inj_iff hnodup).mp h1
        have hfun : ∀ (i₁ i₂ : Fin Lq.segHeads.card) (hi : i₁ = i₂)
            (r₁ : Fin (Lq.segPath (Lq.headEquiv.symm i₁).1).length)
            (r₂ : Fin (Lq.segPath (Lq.headEquiv.symm i₂).1).length)
            (hr : r₁.1 = r₂.1), slices i₁ r₁ = slices i₂ r₂ := by
          rintro i₁ _ rfl r₁ r₂ hr; congr 1; exact Fin.ext hr
        exact hfun (iOf hj) i hi_eq _ r hr_eq
      have hQ_sub_P1 : ∀ {j} (hj : j ∈ Lq.trunkNodes), ∀ u ∈ Q hj, u ∈ wit1.P (iOf hj) := by
        intro j hj u hu
        rw [hslices_fm (iOf hj)]
        exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _, hu⟩
      have hQ_disj : ∀ {j₁ j₂} (h1 : j₁ ∈ Lq.trunkNodes) (h2 : j₂ ∈ Lq.trunkNodes),
          j₁ ≠ j₂ → ∀ u ∈ Q h1, u ∉ Q h2 := by
        intro j₁ j₂ h1 h2 hne u hu1 hu2
        by_cases hi : iOf h1 = iOf h2
        · -- Same segment `i`, distinct positions `r₁ ≠ r₂` in `wit1.P i` which is `Nodup`!
          have hnodup := wit1.P_nodup (iOf h1)
          rw [hslices_fm (iOf h1)] at hnodup
          let r₁ : Fin (Lq.segPath (Lq.headEquiv.symm (iOf h1)).1).length :=
            ⟨(hidx_of_trunk h1).choose.1, by rw [hiOf_val h1]; exact (hidx_of_trunk h1).choose.2⟩
          let r₂ : Fin (Lq.segPath (Lq.headEquiv.symm (iOf h1)).1).length :=
            ⟨(hidx_of_trunk h2).choose.1, by rw [hi, hiOf_val h2]; exact (hidx_of_trunk h2).choose.2⟩
          have hr_ne : r₁ ≠ r₂ := by
            intro hEq
            apply hne
            have h1g := (hidx_of_trunk h1).choose_spec
            have h2g := (hidx_of_trunk h2).choose_spec
            have hsh_eq : Lq.segHead j₁ = Lq.segHead j₂ := by
              have := congrArg (fun z => (Lq.headEquiv.symm z).1) hi
              rwa [hiOf_val h1, hiOf_val h2] at this
            have hval : (hidx_of_trunk h1).choose.1 = (hidx_of_trunk h2).choose.1 := congrArg Fin.val hEq
            have h1g' : (Lq.segPath (Lq.segHead j₁))[(hidx_of_trunk h1).choose.1]'((hidx_of_trunk h1).choose.2) =
                (Lq.segPath (Lq.segHead j₂))[(hidx_of_trunk h2).choose.1]'((hidx_of_trunk h2).choose.2) := by
              have hfun_g : ∀ (a b : Fin qB.1.1) (hEq : a = b) (k₁ k₂ : ℕ) (h1' : k₁ < (Lq.segPath a).length)
                  (h2' : k₂ < (Lq.segPath b).length), k₁ = k₂ → (Lq.segPath a)[k₁]'h1' = (Lq.segPath b)[k₂]'h2' := by
                rintro a _ rfl k₁ _ _ _ rfl; rfl
              exact hfun_g _ _ hsh_eq _ _ _ _ hval
            exact h1g.symm.trans (h1g'.trans h2g)
          have hu2' : u ∈ slices (iOf h1) r₂ := by
            have hfun : ∀ (i₁ i₂ : Fin Lq.segHeads.card) (hEq : i₁ = i₂)
                (k₁ : Fin (Lq.segPath (Lq.headEquiv.symm i₁).1).length)
                (k₂ : Fin (Lq.segPath (Lq.headEquiv.symm i₂).1).length)
                (hk : k₁.1 = k₂.1), slices i₁ k₁ = slices i₂ k₂ := by
              rintro i₁ _ rfl k₁ k₂ hk; congr 1; exact Fin.ext hk
            exact (hfun (iOf h1) (iOf h2) hi r₂ ⟨(hidx_of_trunk h2).choose.1, by rw [hiOf_val h2]; exact (hidx_of_trunk h2).choose.2⟩ rfl).symm ▸ hu2
          have hpair := List.nodup_flatMap.mp hnodup
          have hdis := (List.pairwise_iff_getElem.mp hpair.2) r₁.1 r₂.1 (by simp) (by simp)
          rcases lt_or_gt_of_ne (fun h => hr_ne (Fin.ext h)) with hlt | hgt
          · exact (List.disjoint_left.mp (by simpa using hdis hlt)) hu1 hu2'
          · exact (List.disjoint_left.mp (by simpa using (List.pairwise_iff_getElem.mp hpair.2) r₂.1 r₁.1 (by simp) (by simp) hgt)) hu2' hu1
        · exact wit1.hP_disj _ _ hi u (hQ_sub_P1 h1 u hu1) (hQ_sub_P1 h2 u hu2)
      -- Now check `wit1.D.tree.parent` on `Q hj` chains and links!
      have hQ_chain : ∀ {j} (hj : j ∈ Lq.trunkNodes) (k : ℕ) (hk : k + 1 < (Q hj).length),
          wit1.D.tree.parent ((Q hj)[k + 1]'hk) = some ((Q hj)[k]'(by omega)) := by
        intro j hj k hk
        -- `Q hj` is a contiguous sublist of `wit1.P (iOf hj)`, so adjacent elements in `Q hj` are adjacent in `wit1.P (iOf hj)`!
        let i := iOf hj
        let r : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length :=
          ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩
        have hfm := hslices_fm i
        have hsplit_fin : List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length =
            (List.finRange _).take r.1 ++ [r] ++ (List.finRange _).drop (r.1 + 1) := by
          have h1 := List.take_append_drop r.1 (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length)
          have h2 : (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).drop r.1 =
              r :: (List.finRange _).drop (r.1 + 1) := by
            rw [List.drop_eq_getElem_cons (by simp)]
            simp
          rw [h2] at h1
          simpa [List.append_assoc] using h1.symm
        rw [hsplit_fin, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at hfm
        let pre := ((List.finRange _).take r.1).flatMap (slices i)
        let suf := ((List.finRange _).drop (r.1 + 1)).flatMap (slices i)
        have hfm' : wit1.P i = pre ++ Q hj ++ suf := hfm
        have hlen_lt : pre.length + k + 1 < (wit1.P i).length := by rw [hfm']; simp; omega
        have hch := wit1.hP_chain i (pre.length + k) hlen_lt
        have hg1 : (wit1.P i)[pre.length + k + 1]'hlen_lt = (Q hj)[k + 1]'hk := by
          conv_lhs => simp only [hfm', List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          congr 1; omega
        have hg0 : (wit1.P i)[pre.length + k]'(by omega) = (Q hj)[k]'(by omega) := by
          conv_lhs => simp only [hfm', List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          congr 1; omega
        rwa [hg1, hg0] at hch
      have hQ_link : ∀ {j p} (hj : j ∈ Lq.trunkNodes) (hp : p ∈ Lq.trunkNodes),
          qB.2.parent j = some p →
          wit1.D.tree.parent ((Q hj).head (hQ_ne hj)) = some ((Q hp).getLast (hQ_ne hp)) := by
        intro j p hj hp hqp
        by_cases hj_head : j ∈ Lq.segHeads
        · -- `j` is a segment head (`j ≠ Lq.trunkRoot`), so `p` is the last node of `segPath (segHead p)`!
          have hj_ne_r : j ≠ Lq.trunkRoot := by
            intro hr
            have hd1 := Lq.T.depth_le_of_ancestor (Lq.mem_trunkNodes_iff.mp hp).1
            have hd2 := Lq.T.depth_eq_succ_of_parent hqp
            rw [hr] at hd2; omega
          have hp_last := Lq.parent_eq_segPath_getLast hj_head hj_ne_r hqp
          have hQ_congr : ∀ {a b : Fin qB.1.1} (_ : a = b) (ha : a ∈ Lq.trunkNodes) (hb : b ∈ Lq.trunkNodes),
              Q ha = Q hb := by rintro a _ rfl _ _; rfl
          have hhead_congr : ∀ {l₁ l₂ : List (Fin wit1.n)} (_ : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
              l₁.head h1 = l₂.head h2 := by rintro l₁ _ rfl _ _; rfl
          have hlast_congr : ∀ {l₁ l₂ : List (Fin wit1.n)} (_ : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
              l₁.getLast h1 = l₂.getLast h2 := by rintro l₁ _ rfl _ _; rfl
          have hj_first : (Q hj).head (hQ_ne hj) = (wit1.P (iOf hj)).head (wit1.hP_ne _) := by
            have hj_ne_p := Lq.segPath_ne_nil (Lq.headEquiv.symm (iOf hj)).2
            have hj_len : 0 < (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1).length := List.length_pos_of_ne_nil hj_ne_p
            have h0 : (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1)[0]'hj_len = j := by
              rw [← List.head_eq_getElem_zero hj_ne_p, Lq.segPath_head (Lq.headEquiv.symm (iOf hj)).2,
                hiOf_val hj, Lq.segHead_of_isSegHead (Lq.mem_segHeads_iff.mp hj_head)]
            have hQ0 : Q hj = slices (iOf hj) ⟨0, hj_len⟩ :=
              (hQ_congr h0.symm hj (Lq.segPath_mem_spec (Lq.headEquiv.symm (iOf hj)).2 (List.getElem_mem hj_len)).1).trans
                (hQ_eq_slice (iOf hj) ⟨0, hj_len⟩)
            have hfr_ne : List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1).length ≠ [] := by
              simp [List.finRange_eq_nil_iff, hj_ne_p]
            have hfm_ne : (List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1).length).flatMap (slices (iOf hj)) ≠ [] :=
              flatMap_ne_nil_of_forall hfr_ne (fun r _ => hslices_ne _ r)
            have hfin0 : (List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1).length).head hfr_ne =
                ⟨0, hj_len⟩ := by
              rw [List.head_eq_getElem_zero]; simp
            calc (Q hj).head (hQ_ne hj)
                = (slices (iOf hj) ⟨0, hj_len⟩).head (hslices_ne _ _) := hhead_congr hQ0 _ _
              _ = ((List.finRange _).flatMap (slices (iOf hj))).head hfm_ne := by
                  rw [flatMap_head hfr_ne (fun r _ => hslices_ne _ r), hfin0]
              _ = (wit1.P (iOf hj)).head (wit1.hP_ne _) := hhead_congr (hslices_fm (iOf hj)).symm _ _
          have hp_last_Q : (Q hp).getLast (hQ_ne hp) = (wit1.P (iOf hp)).getLast (wit1.hP_ne _) := by
            have hp_ne_p := Lq.segPath_ne_nil (Lq.headEquiv.symm (iOf hp)).2
            let lenp := (Lq.segPath (Lq.headEquiv.symm (iOf hp)).1).length
            have hlenp : 0 < lenp := List.length_pos_of_ne_nil hp_ne_p
            have hlast_g : (Lq.segPath (Lq.headEquiv.symm (iOf hp)).1)[lenp - 1]'(by omega) = p := by
              rw [← List.getLast_eq_getElem hp_ne_p]; simp only [hiOf_val hp]; exact hp_last.symm
            have hQl : Q hp = slices (iOf hp) ⟨lenp - 1, by omega⟩ :=
              (hQ_congr hlast_g.symm hp (Lq.segPath_mem_spec (Lq.headEquiv.symm (iOf hp)).2 (List.getElem_mem (show lenp - 1 < _ from by omega))).1).trans
                (hQ_eq_slice (iOf hp) ⟨lenp - 1, by omega⟩)
            have hfr_ne : List.finRange lenp ≠ [] := by simp [List.finRange_eq_nil_iff]; omega
            have hfm_ne : (List.finRange lenp).flatMap (slices (iOf hp)) ≠ [] :=
              flatMap_ne_nil_of_forall hfr_ne (fun r _ => hslices_ne _ r)
            have hfinl : (List.finRange lenp).getLast hfr_ne = ⟨lenp - 1, by omega⟩ := by
              rw [List.getLast_eq_getElem]; simp
            calc (Q hp).getLast (hQ_ne hp)
                = (slices (iOf hp) ⟨lenp - 1, by omega⟩).getLast (hslices_ne _ _) := hlast_congr hQl _ _
              _ = ((List.finRange lenp).flatMap (slices (iOf hp))).getLast hfm_ne := by
                  rw [flatMap_getLast hfr_ne (fun r _ => hslices_ne _ r), hfinl]
              _ = (wit1.P (iOf hp)).getLast (wit1.hP_ne _) := hlast_congr (hslices_fm (iOf hp)).symm _ _
          rw [hj_first, hp_last_Q]
          apply wit1.hP_par (iOf hj) (iOf hp)
          change (Lq.headParent (Lq.headEquiv.symm (iOf hj))).map Lq.headEquiv = some (iOf hp)
          have hsymm : Lq.headEquiv.symm (iOf hj) = ⟨j, hj_head⟩ := by
            apply Subtype.ext; rw [hiOf_val hj, Lq.segHead_of_isSegHead (Lq.mem_segHeads_iff.mp hj_head)]
          rw [hsymm, Lq.headParent_eq_some (h := ⟨j, hj_head⟩) hj_ne_r hqp]; rfl
        · -- `j` is NOT a segment head, so `j` immediately follows `p` in `Lq.segPath (Lq.segHead p)`!
          have hsh_eq : Lq.segHead j = Lq.segHead p :=
            Lq.segHead_eq_of_not_isSegHead hj (fun h => hj_head (Lq.mem_segHeads_iff.mpr h)) hqp
          have hi_eq : iOf hj = iOf hp := by
            apply Lq.headEquiv.symm.injective; apply Subtype.ext; rw [hiOf_val hj, hiOf_val hp, hsh_eq]
          let i := iOf hp
          have hi_val : (Lq.headEquiv.symm i).1 = Lq.segHead p := hiOf_val hp
          have hi_val_j : (Lq.headEquiv.symm i).1 = Lq.segHead j := hi_val.trans hsh_eq.symm
          let r_p : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length :=
            ⟨(hidx_of_trunk hp).choose.1, by rw [hi_val]; exact (hidx_of_trunk hp).choose.2⟩
          let r_j : Fin (Lq.segPath (Lq.headEquiv.symm i).1).length :=
            ⟨(hidx_of_trunk hj).choose.1, by rw [hi_val_j]; exact (hidx_of_trunk hj).choose.2⟩
          have hr_succ : r_j.1 = r_p.1 + 1 := by
            have hfun_g : ∀ (a b : Fin qB.1.1) (hEq : a = b) (k : ℕ) (hk : k < (Lq.segPath a).length),
                (Lq.segPath a)[k]'hk = (Lq.segPath b)[k]'(hEq ▸ hk) := by rintro a _ rfl _ _; rfl
            have hget_j : (Lq.segPath (Lq.headEquiv.symm i).1)[r_j.1]'r_j.2 = j :=
              (hfun_g _ _ hi_val_j.symm _ _).symm.trans (hidx_of_trunk hj).choose_spec
            have hget_p : (Lq.segPath (Lq.headEquiv.symm i).1)[r_p.1]'r_p.2 = p :=
              (hfun_g _ _ hi_val.symm _ _).symm.trans (hidx_of_trunk hp).choose_spec
            have hrj_pos : 0 < r_j.1 := by
              by_contra h0
              have h0' : r_j.1 = 0 := by omega
              have hi_ne_p := Lq.segPath_ne_nil (Lq.headEquiv.symm i).2
              have hget_0 : (Lq.segPath (Lq.headEquiv.symm i).1)[0]'(List.length_pos_of_ne_nil hi_ne_p) = j := by
                simpa [h0'] using hget_j
              have hj_hd : j = (Lq.headEquiv.symm i).1 := by
                rw [← hget_0, ← List.head_eq_getElem_zero hi_ne_p, Lq.segPath_head (Lq.headEquiv.symm i).2]
              exact hj_head (hj_hd ▸ (Lq.headEquiv.symm i).2)
            have hpar_prev := Lq.segPath_parent (Lq.headEquiv.symm i).2 (j := r_j.1 - 1) (by omega)
            have hprev_eq : (Lq.segPath (Lq.headEquiv.symm i).1)[r_j.1 - 1]'(by omega) = p := by
              have hrj_eq : r_j.1 - 1 + 1 = r_j.1 := by omega
              have h1 : Lq.T.parent j = some ((Lq.segPath (Lq.headEquiv.symm i).1)[r_j.1 - 1]'(by omega)) := by
                simpa [hrj_eq, hget_j] using hpar_prev
              exact Option.some.inj (h1.symm.trans hqp)
            have := (List.Nodup.getElem_inj_iff (Lq.segPath_nodup (Lq.headEquiv.symm i).2)).mp (hprev_eq.trans hget_p.symm)
            omega
          have hQj : Q hj = slices i r_j := by
            have hfun : ∀ (i₁ i₂ : Fin Lq.segHeads.card) (hEq : i₁ = i₂)
                (k₁ : Fin (Lq.segPath (Lq.headEquiv.symm i₁).1).length)
                (k₂ : Fin (Lq.segPath (Lq.headEquiv.symm i₂).1).length)
                (hk : k₁.1 = k₂.1), slices i₁ k₁ = slices i₂ k₂ := by
              rintro i₁ _ rfl k₁ k₂ hk; congr 1; exact Fin.ext hk
            exact hfun (iOf hj) i hi_eq _ r_j rfl
          have hQp : Q hp = slices i r_p := rfl
          -- `slices i r_p` and `slices i r_j` are consecutive in `wit1.P i`!
          have hfm := hslices_fm i
          have hsplit_fin : List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length =
              (List.finRange _).take r_p.1 ++ [r_p, r_j] ++ (List.finRange _).drop (r_p.1 + 2) := by
            have h1 := List.take_append_drop r_p.1 (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length)
            have h2 : (List.finRange (Lq.segPath (Lq.headEquiv.symm i).1).length).drop r_p.1 =
                r_p :: r_j :: (List.finRange _).drop (r_p.1 + 2) := by
              rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
              simp [Fin.ext_iff, hr_succ]
            rw [h2] at h1
            simpa [List.append_assoc] using h1.symm
          rw [hsplit_fin, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_nil, List.append_nil] at hfm
          let pre := ((List.finRange _).take r_p.1).flatMap (slices i)
          let suf := ((List.finRange _).drop (r_p.1 + 2)).flatMap (slices i)
          have hfm' : wit1.P i = pre ++ (Q hp ++ Q hj) ++ suf := by rwa [← hQp, ← hQj] at hfm
          have hlen_p : 0 < (Q hp).length := List.length_pos_of_ne_nil (hQ_ne hp)
          have hlen_j : 0 < (Q hj).length := List.length_pos_of_ne_nil (hQ_ne hj)
          have hidx_lt : pre.length + (Q hp).length - 1 + 1 < (wit1.P i).length := by
            rw [hfm']; simp; omega
          have hch := wit1.hP_chain i (pre.length + (Q hp).length - 1) hidx_lt
          have hg1 : (wit1.P i)[pre.length + (Q hp).length - 1 + 1]'hidx_lt = (Q hj).head (hQ_ne hj) := by
            conv_lhs => simp only [hfm', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by omega), List.head_eq_getElem_zero]
            congr 1; omega
          have hg0 : (wit1.P i)[pre.length + (Q hp).length - 1]'(by omega) = (Q hp).getLast (hQ_ne hp) := by
            conv_lhs => simp only [hfm', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
              List.getLast_eq_getElem]
            congr 1; omega
          rwa [hg1, hg0] at hch
      -- Check `(Q Lq.trunkRoot).head = wit1.D.tree.root`!
      have hQ_root_eq : (Q Lq.trunkRoot_mem_trunkNodes).head (hQ_ne Lq.trunkRoot_mem_trunkNodes) = wit1.D.tree.root := by
        have hQ_congr : ∀ {a b : Fin qB.1.1} (_ : a = b) (ha : a ∈ Lq.trunkNodes) (hb : b ∈ Lq.trunkNodes),
            Q ha = Q hb := by rintro a _ rfl _ _; rfl
        have hhead_congr : ∀ {l₁ l₂ : List (Fin wit1.n)} (_ : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
            l₁.head h1 = l₂.head h2 := by rintro l₁ _ rfl _ _; rfl
        have hr_mem := Lq.trunkRoot_mem_trunkNodes
        have hi_r : iOf hr_mem = ⟨0, Finset.card_pos.mpr ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩⟩ := by
          dsimp only [iOf]
          have : (⟨Lq.segHead Lq.trunkRoot, (Lq.segHead_spec hr_mem).1⟩ : {u // u ∈ Lq.segHeads}) =
              ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩ :=
            Subtype.ext (Lq.segHead_of_isSegHead (Lq.mem_segHeads_iff.mp Lq.trunkRoot_mem_segHeads))
          rw [this, Lq.headEquiv_root]
        have hr_ne_p := Lq.segPath_ne_nil (Lq.headEquiv.symm (iOf hr_mem)).2
        have hr_len : 0 < (Lq.segPath (Lq.headEquiv.symm (iOf hr_mem)).1).length := List.length_pos_of_ne_nil hr_ne_p
        have h0 : (Lq.segPath (Lq.headEquiv.symm (iOf hr_mem)).1)[0]'hr_len = Lq.trunkRoot := by
          rw [← List.head_eq_getElem_zero hr_ne_p, Lq.segPath_head (Lq.headEquiv.symm (iOf hr_mem)).2,
            hiOf_val hr_mem, Lq.segHead_of_isSegHead (Lq.mem_segHeads_iff.mp Lq.trunkRoot_mem_segHeads)]
        have hQ0 : Q hr_mem = slices (iOf hr_mem) ⟨0, hr_len⟩ :=
          (hQ_congr h0.symm hr_mem (Lq.segPath_mem_spec (Lq.headEquiv.symm (iOf hr_mem)).2 (List.getElem_mem hr_len)).1).trans
            (hQ_eq_slice (iOf hr_mem) ⟨0, hr_len⟩)
        have hfr_ne : List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hr_mem)).1).length ≠ [] := by
          simp [List.finRange_eq_nil_iff, hr_ne_p]
        have hfm_ne : (List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hr_mem)).1).length).flatMap (slices (iOf hr_mem)) ≠ [] :=
          flatMap_ne_nil_of_forall hfr_ne (fun r _ => hslices_ne _ r)
        have hfin0 : (List.finRange (Lq.segPath (Lq.headEquiv.symm (iOf hr_mem)).1).length).head hfr_ne =
            ⟨0, hr_len⟩ := by rw [List.head_eq_getElem_zero]; simp
        have hhd : (Q hr_mem).head (hQ_ne hr_mem) = (wit1.P (iOf hr_mem)).head (wit1.hP_ne _) :=
          calc (Q hr_mem).head (hQ_ne hr_mem)
              = (slices (iOf hr_mem) ⟨0, hr_len⟩).head (hslices_ne _ _) := hhead_congr hQ0 _ _
            _ = ((List.finRange _).flatMap (slices (iOf hr_mem))).head hfm_ne := by
                rw [flatMap_head hfr_ne (fun r _ => hslices_ne _ r), hfin0]
            _ = (wit1.P (iOf hr_mem)).head (wit1.hP_ne _) := hhead_congr (hslices_fm (iOf hr_mem)).symm _ _
        have h0_eq : (wit1.P (iOf hr_mem)).head (wit1.hP_ne _) =
            (wit1.P ⟨0, Finset.card_pos.mpr ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩⟩).head (wit1.hP_ne _) :=
          hhead_congr (congrArg wit1.P hi_r) _ _
        exact hhd.trans (h0_eq.trans (wit1.hP_root (Finset.card_pos.mpr ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩)))
      -- Build the final tree on `V_new := Fin wit1.n ⊕ {j : Fin qB.1.1 // j ∉ Lq.trunkNodes}`!
      let Out := {j : Fin qB.1.1 // j ∉ Lq.trunkNodes}
      let V_new := Fin wit1.n ⊕ Out
      let P_new (j : Fin qB.1.1) : List V_new :=
        if hj : j ∈ Lq.trunkNodes then (Q hj).map Sum.inl else [Sum.inr ⟨j, hj⟩]
      have hP_new_ne : ∀ j, P_new j ≠ [] := fun j => by
        unfold P_new; split_ifs with hj
        · simp [hQ_ne hj]
        · exact List.cons_ne_nil _ _
      -- Notice `qB.2.parent Lq.trunkRoot = some p` implies `p ∉ Lq.trunkNodes`!
      have hpar_r_out : ∀ {p}, qB.2.parent Lq.trunkRoot = some p → p ∉ Lq.trunkNodes := by
        intro p hp hpK
        have hd1 := Lq.T.depth_le_of_ancestor (Lq.mem_trunkNodes_iff.mp hpK).1
        have hd2 := Lq.T.depth_eq_succ_of_parent hp
        omega
      let par_new : V_new → Option V_new
        | Sum.inl u =>
          match wit1.D.tree.parent u with
          | some p => some (Sum.inl p)
          | none =>
            match hqp : qB.2.parent Lq.trunkRoot with
            | none => none
            | some p => some (Sum.inr ⟨p, hpar_r_out hqp⟩)
        | Sum.inr ⟨j, _⟩ =>
          match qB.2.parent j with
          | none => none
          | some p =>
            if hp : p ∈ Lq.trunkNodes then some (Sum.inl ((Q hp).getLast (hQ_ne hp)))
            else some (Sum.inr ⟨p, hp⟩)
      let root_new : V_new := (P_new ⟨0, hmB⟩).head (hP_new_ne ⟨0, hmB⟩)
      -- Strict rank for `par_new`!
      -- Use `rank_new (Sum.inl u) := TB.depth Lq.trunkRoot * M1 + wit1.D.tree.depth u`
      -- and `rank_new (Sum.inr ⟨j, _⟩) := TB.depth j * M1 + ...`?
      -- CAREFUL: `j ∉ Lq.trunkNodes` might hang BELOW a deep node of `wit1.D`!
      -- So set `M1 := 1 + Fintype.card (Fin wit1.n)` and `rank_new`:
      -- For `u ∈ Q hj`, `j ∈ Lq.trunkNodes` has `TB.depth j ≥ TB.depth Lq.trunkRoot`, and `wit1.D.tree.depth u` could be larger than `TB.depth j`.
      -- EVEN SIMPLER: define `baseDepth : Fin wit1.n → ℕ`: `TB.depth Lq.trunkRoot + wit1.D.tree.depth u`,
      -- and for `Sum.inr ⟨j, _⟩`:
      --   - if `j` is NOT a descendant of `Lq.trunkRoot` (including strict ancestors of `Lq.trunkRoot`!): `TB.depth j` (note `TB.depth p < TB.depth Lq.trunkRoot = baseDepth root_wit1`!)
      --   - if `j` IS a descendant of `Lq.trunkRoot`: `Fintype.card (Fin wit1.n) + 1 + TB.depth j` (strictly greater than EVERY `Sum.inl u` since `wit1.D.tree.depth u < Fintype.card (Fin wit1.n)`!!).
      -- CHECK ALL CASES OF THAT RANK:
      -- Let `K := Fintype.card (Fin wit1.n) + 1`!
      -- `rank_new (Sum.inl u) := TB.depth Lq.trunkRoot + wit1.D.tree.depth u`
      -- `rank_new (Sum.inr ⟨j, _⟩) := if TB.Ancestor Lq.trunkRoot j then K + TB.depth Lq.trunkRoot + TB.depth j else TB.depth j`!
      -- 1. `inl u → inl p`: `depth p < depth u` → strictly decreases!
      -- 2. `inl root_wit1 → inr p` (`parent Lq.trunkRoot = some p`): `¬ Ancestor Lq.trunkRoot p`, so `rank (inr p) = TB.depth p < TB.depth Lq.trunkRoot = rank (inl root_wit1)`!
      -- 3. `inr j → inl u` (`j ∉ Lq.trunkNodes`, `parent j = some p`, `p ∈ Lq.trunkNodes`):
      --    Since `p ∈ Lq.trunkNodes`, `Ancestor Lq.trunkRoot p`, so `Ancestor Lq.trunkRoot j`!
      --    Thus `rank (inr j) = K + TB.depth Lq.trunkRoot + TB.depth j`, while `rank (inl u) = TB.depth Lq.trunkRoot + wit1.D.tree.depth u < TB.depth Lq.trunkRoot + K ≤ rank (inr j)`!!
      -- 4. `inr j → inr p` (`j, p ∉ Lq.trunkNodes`, `parent j = some p`):
      --    - If `Ancestor Lq.trunkRoot p`, then `Ancestor Lq.trunkRoot j`, both get `+ K + TB.depth Lq.trunkRoot`, and `TB.depth p < TB.depth j`!
      --    - If `¬ Ancestor Lq.trunkRoot p` and `Ancestor Lq.trunkRoot j`: impossible (`j ≠ Lq.trunkRoot` since `j ∉ Lq.trunkNodes`, so `Ancestor Lq.trunkRoot j → Ancestor Lq.trunkRoot p`!).
      --    - If neither: `TB.depth p < TB.depth j`!
      -- OMG!! THAT RANK FUNCTION IS 100% AIRTIGHT!!
      let K : ℕ := Fintype.card (Fin wit1.n) + 1
      let rank_new : V_new → ℕ
        | Sum.inl u => TB.depth Lq.trunkRoot + wit1.D.tree.depth u
        | Sum.inr ⟨j, _⟩ =>
          if TB.Ancestor Lq.trunkRoot j then K + TB.depth Lq.trunkRoot + TB.depth j else TB.depth j
      have hpar_new_root_none : ∀ u, wit1.D.tree.parent u = none → qB.2.parent Lq.trunkRoot = none →
          par_new (Sum.inl u) = none := by
        intro u hu hqp; dsimp only [par_new]; rw [hu]; dsimp only; split <;> simp_all
      have hpar_new_root_some : ∀ u p (hp : p ∉ Lq.trunkNodes), wit1.D.tree.parent u = none →
          qB.2.parent Lq.trunkRoot = some p → par_new (Sum.inl u) = some (Sum.inr ⟨p, hp⟩) := by
        intro u p hp hu hqp; dsimp only [par_new]; rw [hu]; dsimp only; split <;> simp_all
      have hroot_new_par : par_new root_new = none := by
        dsimp only [root_new, P_new]
        split_ifs with h0
        · have h0_eq : Lq.trunkRoot = ⟨0, hmB⟩ := by
            have h1 := (Lq.mem_trunkNodes_iff.mp h0).1
            exact (TB.ancestor_antisymm (TB.root_ancestor Lq.trunkRoot) h1).symm
          have hhd : ((Q h0).map (Sum.inl : Fin wit1.n → V_new)).head (by simp [hQ_ne h0]) = Sum.inl wit1.D.tree.root := by
            rw [List.head_map]
            have : (Q h0).head (hQ_ne h0) = (Q Lq.trunkRoot_mem_trunkNodes).head (hQ_ne Lq.trunkRoot_mem_trunkNodes) := by
              revert h0; rw [← h0_eq]; intro _; rfl
            rw [this, hQ_root_eq]
          rw [hhd]
          exact hpar_new_root_none _ wit1.D.tree.parent_root (h0_eq ▸ hparB.1)
        · simp [par_new, hparB.1]
      have hpar_new_none : ∀ x, par_new x = none → x = root_new := by
        rintro (u | ⟨j, hj⟩) h
        · cases hpu : wit1.D.tree.parent u with
          | some _ => dsimp only [par_new] at h; rw [hpu] at h; cases h
          | none =>
            have hu_r : u = wit1.D.tree.root := wit1.D.tree.parent_eq_none_iff.mp hpu
            cases hqp : qB.2.parent Lq.trunkRoot with
            | some pq => rw [hpar_new_root_some u pq (hpar_r_out hqp) hpu hqp] at h; cases h
            | none =>
              have hr0 : Lq.trunkRoot = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none Lq.trunkRoot hqp
              have h0K : ⟨0, hmB⟩ ∈ Lq.trunkNodes := hr0 ▸ Lq.trunkRoot_mem_trunkNodes
              dsimp only [root_new, P_new]
              simp only [h0K, ↓reduceDIte, List.head_map, hu_r]
              congr 1
              have : (Q h0K).head (hQ_ne h0K) = (Q Lq.trunkRoot_mem_trunkNodes).head (hQ_ne Lq.trunkRoot_mem_trunkNodes) := by
                revert h0K; rw [← hr0]; intro _; rfl
              rw [this, hQ_root_eq]
        · dsimp only [par_new] at h
          cases hqp : qB.2.parent j with
          | some p =>
            simp only [hqp] at h; split_ifs at h <;> cases h
          | none =>
            have hj0 : j = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none j hqp
            subst hj0
            dsimp only [root_new, P_new]
            simp only [hj, ↓reduceDIte, List.head_cons]
      have hpar_new_rank : ∀ x p, par_new x = some p → rank_new p < rank_new x := by
        rintro (u | ⟨j, hj⟩) p h
        · cases hpu : wit1.D.tree.parent u with
          | some pu =>
            dsimp only [par_new] at h; rw [hpu] at h; simp only [Option.some.injEq] at h; subst h
            have := wit1.D.tree.depth_eq_succ_of_parent hpu; dsimp only [rank_new]; omega
          | none =>
            cases hqp : qB.2.parent Lq.trunkRoot with
            | none => rw [hpar_new_root_none u hpu hqp] at h; cases h
            | some pq =>
              rw [hpar_new_root_some u pq (hpar_r_out hqp) hpu hqp] at h
              simp only [Option.some.injEq] at h; subst h
              have hdep : TB.depth Lq.trunkRoot = TB.depth pq + 1 := TB.depth_eq_succ_of_parent hqp
              have hnot_anc : ¬ TB.Ancestor Lq.trunkRoot pq := fun ha => by
                have := TB.depth_le_of_ancestor ha; omega
              dsimp only [rank_new]; simp only [hnot_anc, ↓reduceIte]; omega
        · dsimp only [par_new] at h
          cases hqp : qB.2.parent j with
          | none => rw [hqp] at h; cases h
          | some pq =>
            simp only [hqp] at h
            split_ifs at h with hpK
            · simp only [Option.some.injEq] at h; subst h
              have hanc_j : TB.Ancestor Lq.trunkRoot j :=
                TB.ancestor_trans (Lq.mem_trunkNodes_iff.mp hpK).1 (TB.ancestor_of_parent hqp)
              have hlt := depth_lt_card wit1.D.tree ((Q hpK).getLast (hQ_ne hpK))
              dsimp only [rank_new, K]; simp only [hanc_j, ↓reduceIte]; omega
            · simp only [Option.some.injEq] at h; subst h
              have hdep : TB.depth j = TB.depth pq + 1 := TB.depth_eq_succ_of_parent hqp
              have hj_ne_r : j ≠ Lq.trunkRoot := fun heq => hj (heq ▸ Lq.trunkRoot_mem_trunkNodes)
              have hiff : TB.Ancestor Lq.trunkRoot j ↔ TB.Ancestor Lq.trunkRoot pq :=
                ⟨fun ha => TB.ancestor_parent_of_ne ha (Ne.symm hj_ne_r) hqp,
                 fun ha => TB.ancestor_trans ha (TB.ancestor_of_parent hqp)⟩
              dsimp only [rank_new]
              by_cases ha : TB.Ancestor Lq.trunkRoot pq
              · have haj := hiff.mpr ha; simp only [ha, haj, ↓reduceIte]; omega
              · have haj : ¬ TB.Ancestor Lq.trunkRoot j := fun h' => ha (hiff.mp h')
                simp only [ha, haj, ↓reduceIte]; omega
      let T_new := rootedTreeOfRank root_new par_new rank_new hroot_new_par hpar_new_none hpar_new_rank
      -- Helper: unique `j ∈ Lq.trunkNodes` for any `u ∈ ⋃ hj, Q hj`.
      have hmem_Q_unique : ∀ {u : Fin wit1.n}, (∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj) →
          ∃! j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj := by
        rintro u ⟨j, hj, hu⟩
        exact ⟨j, ⟨hj, hu⟩, fun j' ⟨hj', hu'⟩ => by
          by_contra hne; exact hQ_disj hj' hj hne u hu' hu⟩
      -- Bags of `D_new`:
      let bag_new : V_new → Finset ℕ
        | Sum.inl u =>
          if h : ∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj then
            wit1.D.bag u ∪ decodeBnd B (qB.2.alpha h.choose)
          else
            wit1.D.bag u
        | Sum.inr ⟨j, _⟩ => decodeBnd B (qB.2.alpha j)
      have hbag_new_Q : ∀ {j} (hj : j ∈ Lq.trunkNodes) {u} (hu : u ∈ Q hj),
          bag_new (Sum.inl u) = wit1.D.bag u ∪ decodeBnd B (qB.2.alpha j) := by
        intro j hj u hu
        have hex : ∃ j' : Fin qB.1.1, ∃ hj' : j' ∈ Lq.trunkNodes, u ∈ Q hj' := ⟨j, hj, hu⟩
        simp only [bag_new, hex, ↓reduceDIte]
        have heq : hex.choose = j := (hmem_Q_unique hex).unique hex.choose_spec ⟨hj, hu⟩
        rw [heq]
      -- Check `bag_new (Sum.inl u) ∩ B = decodeBnd B (qB.2.alpha j)` and `bag_new (Sum.inl u) \ B = wit1.D.bag u \ Y`!
      have hbag_Q_inter_B : ∀ {j} (hj : j ∈ Lq.trunkNodes) {u} (hu : u ∈ Q hj),
          bag_new (Sum.inl u) ∩ B = decodeBnd B (qB.2.alpha j) := by
        intro j hj u hu
        rw [hbag_new_Q hj hu, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (decodeBnd_subset B _)]
        apply Finset.union_eq_right.mpr
        have hsub1 : wit1.D.bag u ∩ B ⊆ wit1.D.bag u ∩ Y := by
          intro v hv
          obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_inter.mpr ⟨hv1, hinter ▸ Finset.mem_inter.mpr ⟨wit1.hD.1 u hv1, hv2⟩⟩
        have hbag1 := wit1.hP_bag (iOf hj) u (hQ_sub_P1 hj u hu)
        have hα_eq : Lq.α (Lq.headEquiv.symm (iOf hj)).1 = decodeBnd B (qB.2.alpha j) ∩ Y := by
          rw [hiOf_val hj, ← (Lq.segHead_spec hj).2.2.1]; rfl
        have hdec1 : decodeBnd Y (qProj_raw.2.alpha (iOf hj)) = decodeBnd B (qB.2.alpha j) ∩ Y := by
          change decodeBnd Y (encodeBnd Y (Lq.α (Lq.headEquiv.symm (iOf hj)).1)) = _
          rw [decodeBnd_encodeBnd (show Y.card ≤ W + 1 from hY_le) (Lq.hα_sub _), hα_eq]
        exact Finset.Subset.trans hsub1 (by rw [hbag1, hdec1]; exact Finset.inter_subset_left)
      have hbag_Q_sdiff_B : ∀ {j} (hj : j ∈ Lq.trunkNodes) {u} (hu : u ∈ Q hj),
          bag_new (Sum.inl u) \ B = wit1.D.bag u \ Y := by
        intro j hj u hu
        rw [hbag_new_Q hj hu, Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr (decodeBnd_subset B _), Finset.union_empty]
        ext v
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hv1, hv2⟩; exact ⟨hv1, fun h => hv2 (hY_B h)⟩
        · rintro ⟨hv1, hv2⟩; exact ⟨hv1, fun h => hv2 (hinter ▸ Finset.mem_inter.mpr ⟨wit1.hD.1 u hv1, h⟩)⟩
      let D_new : RootedTD V_new := ⟨T_new, bag_new⟩
      -- Check `D_new.WidthAtMost w`!
      have hw_new : D_new.WidthAtMost w := by
        rintro (u | ⟨j, hj⟩)
        · by_cases hex : ∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj
          · obtain ⟨j, hj, hu⟩ := hex
            have h1 := Finset.card_inter_add_card_sdiff (bag_new (Sum.inl u)) B
            rw [hbag_Q_inter_B hj hu, hbag_Q_sdiff_B hj hu] at h1
            have hc_mem : (wit1.D.bag u \ Y).card ∈ parts (iOf hj)
                ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩ := by
              rw [← hslices_cost]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
            have hpart_ext : ExtLe (parts (iOf hj)
                ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩) (qB.2.seq j).1 := by
              have hle' := (hsplit_spec (iOf hj)).2.2.2.2
                ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩
              have hget : (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1)[(hidx_of_trunk hj).choose.1]'(by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2) = j := by
                have hfun_g : ∀ (a b : Fin qB.1.1) (hEq : a = b) (k : ℕ) (hk : k < (Lq.segPath a).length),
                    (Lq.segPath a)[k]'hk = (Lq.segPath b)[k]'(hEq ▸ hk) := by rintro a _ rfl _ _; rfl
                exact (hfun_g _ _ (hiOf_val hj) _ _).trans (hidx_of_trunk hj).choose_spec
              rwa [hget] at hle'
            obtain ⟨c', hc'_mem, hc_le⟩ := forall_exists_le_of_extLe hpart_ext _ hc_mem
            have hbd := (hnodeB j).2.2 c' hc'_mem
            have hcard := card_decodeBnd (X := B) (hnodeB j).1
            change (bag_new (Sum.inl u)).card ≤ w + 1
            omega
          · change (bag_new (Sum.inl u)).card ≤ w + 1
            simp only [bag_new, hex, ↓reduceDIte]
            exact wit1.hw u
        · obtain ⟨hsub, hne, hbd⟩ := hnodeB j
          obtain ⟨c, cs, hseq⟩ := List.exists_cons_of_ne_nil hne
          have hc := hbd c (by rw [hseq]; exact List.mem_cons_self)
          have hcard := card_decodeBnd (X := B) hsub
          change (decodeBnd B (qB.2.alpha j)).card ≤ w + 1; omega
      -- Ancestor lifts into `T_new`!
      have hanc_inl : ∀ u₁ u₂, wit1.D.tree.Ancestor u₁ u₂ → T_new.Ancestor (Sum.inl u₁) (Sum.inl u₂) := by
        intro u₁ u₂ ⟨k, hk⟩
        induction k generalizing u₂ with
        | zero => have hEq : u₂ = u₁ := Option.some.inj hk; subst hEq; exact T_new.ancestor_refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply] at hk
          change wit1.D.tree.step^[k] (wit1.D.tree.parent u₂) = some u₁ at hk
          cases hp : wit1.D.tree.parent u₂ with
          | none => rw [hp, wit1.D.tree.step_iterate_none] at hk; cases hk
          | some p =>
            rw [hp] at hk
            exact T_new.ancestor_trans (ih p hk)
              (T_new.ancestor_of_parent (by change par_new (Sum.inl u₂) = some (Sum.inl p); simp [par_new, hp]))
      have hP_new_par : ∀ j p, qB.2.parent j = some p →
          T_new.parent ((P_new j).head (hP_new_ne j)) = some ((P_new p).getLast (hP_new_ne p)) := by
        intro j p hqp
        dsimp only [P_new]
        by_cases hj : j ∈ Lq.trunkNodes
        · by_cases hp : p ∈ Lq.trunkNodes
          · simp only [hj, hp, ↓reduceDIte, List.head_map, List.getLast_map]
            change par_new (Sum.inl ((Q hj).head (hQ_ne hj))) = some (Sum.inl ((Q hp).getLast (hQ_ne hp)))
            simp [par_new, hQ_link hj hp hqp]
          · -- `j ∈ Lq.trunkNodes`, `p ∉ Lq.trunkNodes` ⇒ `j = Lq.trunkRoot`!
            have hj_r : j = Lq.trunkRoot := by
              by_contra hne
              exact hp (Lq.parent_mem_trunkNodes hj hne hqp)
            subst hj_r
            simp only [hj, hp, ↓reduceDIte, List.head_map, List.getLast_singleton]
            change par_new (Sum.inl ((Q hj).head (hQ_ne hj))) = some (Sum.inr ⟨p, hp⟩)
            have hhd : (Q hj).head (hQ_ne hj) = wit1.D.tree.root := hQ_root_eq
            rw [hhd]
            exact hpar_new_root_some _ p hp wit1.D.tree.parent_root hqp
        · by_cases hp : p ∈ Lq.trunkNodes
          · simp only [hj, hp, ↓reduceDIte, List.head_cons, List.getLast_map]
            change par_new (Sum.inr ⟨j, hj⟩) = some (Sum.inl ((Q hp).getLast (hQ_ne hp)))
            simp [par_new, hqp, hp]
          · simp only [hj, hp, ↓reduceDIte, List.head_cons, List.getLast_singleton]
            change par_new (Sum.inr ⟨j, hj⟩) = some (Sum.inr ⟨p, hp⟩)
            simp [par_new, hqp, hp]
      have hP_new_chain : ∀ j k (hk : k + 1 < (P_new j).length),
          T_new.parent ((P_new j)[k + 1]'hk) = some ((P_new j)[k]'(by omega)) := by
        intro j k hk
        dsimp only [P_new] at hk ⊢
        split_ifs with hj
        · simp only [hj, ↓reduceDIte, List.length_map] at hk
          simp only [List.getElem_map]
          change par_new (Sum.inl ((Q hj)[k + 1]'hk)) = some (Sum.inl ((Q hj)[k]'(by omega)))
          simp [par_new, hQ_chain hj k hk]
        · simp only [hj, ↓reduceDIte, List.length_singleton] at hk; omega
      have hP_new_hd_anc : ∀ j u, u ∈ P_new j → T_new.Ancestor ((P_new j).head (hP_new_ne j)) u := by
        intro j u hu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        induction k with
        | zero => rw [← List.head_eq_getElem_zero]; exact T_new.ancestor_refl _
        | succ k' ih => exact T_new.ancestor_trans (ih (by omega) (List.getElem_mem (by omega))) (T_new.ancestor_of_parent (hP_new_chain j k' hk))
      have hP_new_anc_last : ∀ j u, u ∈ P_new j → T_new.Ancestor u ((P_new j).getLast (hP_new_ne j)) := by
        intro j u hu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        rw [List.getLast_eq_getElem]
        suffices h : ∀ d (hd : k + d < (P_new j).length), T_new.Ancestor ((P_new j)[k]'hk) ((P_new j)[k + d]'hd) by
          have h1 := h ((P_new j).length - 1 - k) (by omega)
          convert h1 using 2; omega
        intro d
        induction d with
        | zero => intro _; exact T_new.ancestor_refl _
        | succ d' ih =>
          intro hd
          exact T_new.ancestor_trans (ih (by omega))
            (T_new.ancestor_of_parent (by convert hP_new_chain j (k + d') (by omega) using 2))
      have hanc_TB : ∀ j₁ j₂, TB.Ancestor j₁ j₂ →
          T_new.Ancestor ((P_new j₁).head (hP_new_ne j₁)) ((P_new j₂).head (hP_new_ne j₂)) := by
        intro j₁ j₂ ⟨k, hk⟩
        induction k generalizing j₂ with
        | zero => have hEq : j₂ = j₁ := Option.some.inj hk; subst hEq; exact T_new.ancestor_refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply] at hk
          change (parentStep qB.2.parent)^[k] (qB.2.parent j₂) = some j₁ at hk
          cases hp : qB.2.parent j₂ with
          | none => rw [hp, parentStep_iterate_none] at hk; cases hk
          | some p =>
            rw [hp] at hk
            exact T_new.ancestor_trans
              (T_new.ancestor_trans (ih p hk) (hP_new_hd_anc p _ (List.getLast_mem _)))
              (T_new.ancestor_of_parent (hP_new_par j₂ p hp))
      -- Prove `D_new.IsRootedTD G_y (V_y ∪ B)` via `isRootedTD_of_top_upward`!
      have hD_new : D_new.IsRootedTD G_y (V_y ∪ B) := by
        apply isRootedTD_of_top_upward D_new
        · rintro (u | ⟨j, hj⟩)
          · by_cases hex : ∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj
            · obtain ⟨j, hj, hu⟩ := hex
              change bag_new (Sum.inl u) ⊆ V_y ∪ B
              rw [hbag_new_Q hj hu]
              exact Finset.union_subset (Finset.Subset.trans (wit1.hD.1 u) Finset.subset_union_left)
                (Finset.Subset.trans (decodeBnd_subset B _) Finset.subset_union_right)
            · change bag_new (Sum.inl u) ⊆ V_y ∪ B
              simp only [bag_new, hex, ↓reduceDIte]
              exact Finset.Subset.trans (wit1.hD.1 u) Finset.subset_union_left
          · exact Finset.Subset.trans (decodeBnd_subset B _) Finset.subset_union_right
        · intro u hu v hv hadj
          obtain ⟨hu', hv'⟩ := hedge_Vy u hu v hv hadj
          obtain ⟨t, ht1, ht2⟩ := wit1.hD.2.2.1 u hu' v hv' hadj
          have hsub_t : wit1.D.bag t ⊆ bag_new (Sum.inl t) := by
            dsimp only [bag_new]; split_ifs with hex
            · exact Finset.subset_union_left
            · exact Finset.Subset.refl _
          exact ⟨Sum.inl t, hsub_t ht1, hsub_t ht2⟩
        · intro v hv
          by_cases hvB : v ∈ B
          · -- `v ∈ B`: top node is `(P_new t).head _` where `t` is `v`'s top node in `qB`!
            have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvB
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_sort
            have hidx_c : idx < B.card := by rwa [Finset.length_sort] at hidx
            obtain ⟨t, ht_in, ht_anc⟩ := htopB ⟨idx, hidx_c⟩
            have hmem_dec : ∀ j, v ∈ decodeBnd B (qB.2.alpha j) ↔ (⟨idx, by have := hqB.1; omega⟩ : Fin (W + 1)) ∈ qB.2.alpha j := by
              intro j; rw [mem_decodeBnd_iff]
              constructor
              · rintro ⟨x, hx, _, hx_eq⟩
                have hEq : x.1 = idx := (List.Nodup.getElem_inj_iff (Finset.sort_nodup B (· ≤ ·))).mp (hx_eq.trans hget.symm)
                exact (Fin.ext hEq : x = ⟨idx, by have := hqB.1; omega⟩) ▸ hx
              · intro hx; exact ⟨⟨idx, by have := hqB.1; omega⟩, hx, hidx, hget⟩
            have hbag_B_iff_Q : ∀ {j} (hj : j ∈ Lq.trunkNodes) {u} (hu : u ∈ Q hj),
                v ∈ bag_new (Sum.inl u) ↔ v ∈ decodeBnd B (qB.2.alpha j) := by
              intro j hj u hu
              have := hbag_Q_inter_B hj hu
              constructor
              · intro h'; exact this ▸ Finset.mem_inter.mpr ⟨h', hvB⟩
              · intro h'; exact (Finset.mem_inter.mp (this.symm ▸ h')).1
            -- Also: if `v ∈ wit1.D.bag u` for ANY `u : Fin wit1.n`, then `v ∈ Y` and `t ∈ Lq.trunkNodes`!
            have hv_wit1 : ∀ u, v ∈ wit1.D.bag u → v ∈ Y := fun u hu =>
              hinter ▸ Finset.mem_inter.mpr ⟨wit1.hD.1 u hu, hvB⟩
            have hP_new_v : ∀ j x, x ∈ P_new j → (v ∈ bag_new x ↔ v ∈ decodeBnd B (qB.2.alpha j)) := by
              intro j x hx
              dsimp only [P_new] at hx
              split_ifs at hx with hj
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
                exact hbag_B_iff_Q hj hu
              · simp only [List.mem_singleton] at hx; subst hx; rfl
            let r₀ : V_new := (P_new t).head (hP_new_ne t)
            have hr₀_mem : v ∈ bag_new r₀ :=
              (hP_new_v t r₀ (List.head_mem (hP_new_ne t))).mpr ((hmem_dec t).mpr ht_in)
            -- Crucial: if `v ∈ Y`, then `t = Lq.topOf v hvY ∈ Lq.trunkNodes` AND `wit1.D.topNode v ∈ Q t`!
            have htop_wit1_in_Q : ∀ (hvY : v ∈ Y), ∃ htK : t ∈ Lq.trunkNodes,
                wit1.D.topNode wit1.hD (hY_sub hvY) ∈ Q htK := by
              intro hvY
              have ht_eq : Lq.topOf v hvY = t := by
                apply Lq.topOf_eq_of_spec
                · exact Finset.mem_inter.mpr ⟨(hmem_dec t).mpr ht_in, hvY⟩
                · intro u hu; exact ht_anc u ((hmem_dec u).mp (Finset.mem_inter.mp hu).1)
              have htK : t ∈ Lq.trunkNodes :=
                ht_eq ▸ Lq.termSet_subset_trunkNodes (Lq.mem_termSet_iff.mpr ⟨v, hvY, rfl⟩)
              refine ⟨htK, ?_⟩
              obtain ⟨i_top, hu_in⟩ := wit1.topNode_mem_trunk hqProj_raw_val hY_ne hvY
              rw [hslices_fm i_top] at hu_in
              obtain ⟨r_top, _, hu_sl⟩ := List.mem_flatMap.mp hu_in
              let j_top := (Lq.segPath (Lq.headEquiv.symm i_top).1)[r_top.1]'r_top.2
              have hj_top_K : j_top ∈ Lq.trunkNodes :=
                (Lq.segPath_mem_spec (Lq.headEquiv.symm i_top).2 (List.getElem_mem r_top.2)).1
              have hu_Q : wit1.D.topNode wit1.hD (hY_sub hvY) ∈ Q hj_top_K :=
                (hQ_eq_slice i_top r_top).symm ▸ hu_sl
              have hv_jtop : v ∈ decodeBnd B (qB.2.alpha j_top) :=
                (hbag_B_iff_Q hj_top_K hu_Q).mp (by
                  rw [hbag_new_Q hj_top_K hu_Q]; exact Finset.mem_union_left _ (wit1.D.topNode_mem_bag wit1.hD (hY_sub hvY)))
              have ht_anc_jtop : TB.Ancestor t j_top := ht_anc j_top ((hmem_dec j_top).mp hv_jtop)
              -- Also `v ∈ wit1.D.bag ((Q htK).head _)` since `v ∈ Y` and `v ∈ decodeBnd B (qB.2.alpha t)`!
              have hv_in_Qt : v ∈ wit1.D.bag ((Q htK).head (hQ_ne htK)) := by
                have hbag_t := wit1.hP_bag (iOf htK) _ (hQ_sub_P1 htK _ (List.head_mem (hQ_ne htK)))
                have hα_t : Lq.α (Lq.headEquiv.symm (iOf htK)).1 = decodeBnd B (qB.2.alpha t) ∩ Y := by
                  rw [hiOf_val htK, ← (Lq.segHead_spec htK).2.2.1]; rfl
                have hdec_t : decodeBnd Y (qProj_raw.2.alpha (iOf htK)) = decodeBnd B (qB.2.alpha t) ∩ Y := by
                  change decodeBnd Y (encodeBnd Y (Lq.α (Lq.headEquiv.symm (iOf htK)).1)) = _
                  rw [decodeBnd_encodeBnd (show Y.card ≤ W + 1 from hY_le) (Lq.hα_sub _), hα_t]
                have hv_int : v ∈ decodeBnd B (qB.2.alpha t) ∩ Y := Finset.mem_inter.mpr ⟨(hmem_dec t).mpr ht_in, hvY⟩
                exact (Finset.mem_inter.mp (hbag_t.symm ▸ hdec_t.symm ▸ hv_int)).1
              have hanc_top_Qt : wit1.D.tree.Ancestor (wit1.D.topNode wit1.hD (hY_sub hvY)) ((Q htK).head (hQ_ne htK)) :=
                wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hY_sub hvY) hv_in_Qt
              have hanc_Qt_top : T_new.Ancestor (Sum.inl ((Q htK).head (hQ_ne htK))) (Sum.inl (wit1.D.topNode wit1.hD (hY_sub hvY))) := by
                have h1 := hanc_TB t j_top ht_anc_jtop
                have h2 := hP_new_hd_anc j_top (Sum.inl (wit1.D.topNode wit1.hD (hY_sub hvY)))
                  (by simp only [P_new, hj_top_K, ↓reduceDIte]; exact List.mem_map_of_mem hu_Q)
                have h3 : (P_new t).head (hP_new_ne t) = Sum.inl ((Q htK).head (hQ_ne htK)) := by
                  simp [P_new, htK, List.head_map]
                rw [← h3]; exact T_new.ancestor_trans h1 h2
              have hEq_top : Sum.inl (wit1.D.topNode wit1.hD (hY_sub hvY)) = Sum.inl ((Q htK).head (hQ_ne htK)) :=
                T_new.ancestor_antisymm (hanc_inl _ _ hanc_top_Qt) hanc_Qt_top
              rw [Sum.inl.inj hEq_top]
              exact List.head_mem (hQ_ne htK)
            refine ⟨r₀, hr₀_mem, ?_, ?_⟩
            · rintro (u | ⟨j, hj⟩) hu
              · by_cases hex : ∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj
                · obtain ⟨j, hj, huQ⟩ := hex
                  have hvj := (hbag_B_iff_Q hj huQ).mp hu
                  exact T_new.ancestor_trans (hanc_TB t j (ht_anc j ((hmem_dec j).mp hvj)))
                    (hP_new_hd_anc j (Sum.inl u) (by simp only [P_new, hj, ↓reduceDIte]; exact List.mem_map_of_mem huQ))
                · have hu_bag1 : v ∈ wit1.D.bag u := by simpa [D_new, bag_new, hex] using hu
                  have hvY : v ∈ Y := hv_wit1 u hu_bag1
                  obtain ⟨htK, htop_Q⟩ := htop_wit1_in_Q hvY
                  have h1 : T_new.Ancestor r₀ (Sum.inl (wit1.D.topNode wit1.hD (hY_sub hvY))) :=
                    hP_new_hd_anc t _ (by simp only [P_new, htK, ↓reduceDIte]; exact List.mem_map_of_mem htop_Q)
                  exact T_new.ancestor_trans h1 (hanc_inl _ _ (wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hY_sub hvY) hu_bag1))
              · have hvj : v ∈ decodeBnd B (qB.2.alpha j) := hu
                have hanc := hanc_TB t j (ht_anc j ((hmem_dec j).mp hvj))
                simpa [P_new, hj] using hanc
            · rintro (u | ⟨j, hj⟩) p hu hne hp
              · by_cases hex : ∃ j : Fin qB.1.1, ∃ hj : j ∈ Lq.trunkNodes, u ∈ Q hj
                · obtain ⟨j, hj, huQ⟩ := hex
                  have hvj := (hbag_B_iff_Q hj huQ).mp hu
                  -- Either `p` is the predecessor in `Q hj` (same `j`), or `u = (Q hj).head` and `p` is in `P_new pj` (`parent j = some pj`)!
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem huQ
                  cases idx with
                  | zero =>
                    have hhd : (Q hj)[0]'hidx = (Q hj).head (hQ_ne hj) := (List.head_eq_getElem_zero _).symm
                    have hne_j : j ≠ t := by
                      intro hEq; subst hEq; apply hne
                      change Sum.inl ((Q hj)[0]'hidx) = (P_new j).head (hP_new_ne j)
                      simp [P_new, hj, List.head_map, hhd]
                    cases hqp : qB.2.parent j with
                    | none =>
                      exfalso
                      have hj0 : j = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none j hqp
                      have ht_j : TB.Ancestor t j := ht_anc j ((hmem_dec j).mp hvj)
                      exact hne_j (TB.ancestor_antisymm (by rw [hj0]; exact TB.root_ancestor t) ht_j)
                    | some pj =>
                      have hp_eq : p = (P_new pj).getLast (hP_new_ne pj) := by
                        have h1 := hP_new_par j pj hqp
                        have h2 : (P_new j).head (hP_new_ne j) = Sum.inl ((Q hj)[0]'hidx) := by
                          simp [P_new, hj, List.head_map, hhd]
                        rw [h2, hp] at h1
                        exact Option.some.inj h1
                      rw [hp_eq]
                      have hvpj : v ∈ decodeBnd B (qB.2.alpha pj) :=
                        (hmem_dec pj).mpr (hconvB ⟨idx, hidx_c⟩ t pj j
                          (TB.ancestor_parent_of_ne (ht_anc j ((hmem_dec j).mp hvj)) (Ne.symm hne_j) hqp)
                          (TB.ancestor_of_parent hqp) ht_in ((hmem_dec j).mp hvj))
                      exact (hP_new_v pj _ (List.getLast_mem (hP_new_ne pj))).mpr hvpj
                  | succ idx' =>
                    have hch := hQ_chain hj idx' hidx
                    have hp_eq : p = Sum.inl ((Q hj)[idx']'(by omega)) := by
                      change par_new (Sum.inl ((Q hj)[idx' + 1]'hidx)) = some p at hp
                      dsimp only [par_new] at hp
                      rw [hch] at hp; exact (Option.some.inj hp).symm
                    rw [hp_eq]
                    exact (hbag_B_iff_Q hj (List.getElem_mem (by omega))).mpr hvj
                · -- `u` is a hanging node of `wit1` (`u ≠ root`), so `p = Sum.inl pu` with `wit1.D.tree.parent u = some pu`!
                  have hu_bag1 : v ∈ wit1.D.bag u := by simpa [D_new, bag_new, hex] using hu
                  have hvY : v ∈ Y := hv_wit1 u hu_bag1
                  obtain ⟨htK, htop_Q⟩ := htop_wit1_in_Q hvY
                  have hu_ne_top : u ≠ wit1.D.topNode wit1.hD (hY_sub hvY) := fun hEq =>
                    hex ⟨t, htK, hEq ▸ htop_Q⟩
                  change par_new (Sum.inl u) = some p at hp
                  dsimp only [par_new] at hp
                  cases hpu : wit1.D.tree.parent u with
                  | none =>
                    exfalso
                    have hu_r : u = wit1.D.tree.root := wit1.D.tree.parent_eq_none_iff.mp hpu
                    exact hex ⟨Lq.trunkRoot, Lq.trunkRoot_mem_trunkNodes,
                      hu_r ▸ hQ_root_eq ▸ List.head_mem (hQ_ne Lq.trunkRoot_mem_trunkNodes)⟩
                  | some pu =>
                    rw [hpu] at hp; simp only [Option.some.injEq] at hp; subst hp
                    have hv_pu : v ∈ wit1.D.bag pu :=
                      wit1.D.mem_bag_of_ancestor_of_mem_bag wit1.hD (hY_sub hvY)
                        (wit1.D.tree.ancestor_parent_of_ne (wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hY_sub hvY) hu_bag1) (Ne.symm hu_ne_top) hpu)
                        (wit1.D.tree.ancestor_of_parent hpu) hu_bag1
                    change v ∈ bag_new (Sum.inl pu)
                    dsimp only [bag_new]; split_ifs
                    · exact Finset.mem_union_left _ hv_pu
                    · exact hv_pu
              · -- `Sum.inr ⟨j, hj⟩`: `j ≠ t` and `qB.2.parent j = some pj`!
                have hvj : v ∈ decodeBnd B (qB.2.alpha j) := hu
                have hne_j : j ≠ t := by
                  intro hEq; subst hEq; apply hne
                  simp [r₀, P_new, hj]
                cases hqp : qB.2.parent j with
                | none =>
                  exfalso
                  have hj0 : j = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none j hqp
                  exact hne_j (TB.ancestor_antisymm (by rw [hj0]; exact TB.root_ancestor t) (ht_anc j ((hmem_dec j).mp hvj)))
                | some pj =>
                  have hp_eq : p = (P_new pj).getLast (hP_new_ne pj) := by
                    have h1 := hP_new_par j pj hqp
                    have h2 : (P_new j).head (hP_new_ne j) = Sum.inr ⟨j, hj⟩ := by simp [P_new, hj]
                    rw [h2, hp] at h1
                    exact Option.some.inj h1
                  rw [hp_eq]
                  have hvpj : v ∈ decodeBnd B (qB.2.alpha pj) :=
                    (hmem_dec pj).mpr (hconvB ⟨idx, hidx_c⟩ t pj j
                      (TB.ancestor_parent_of_ne (ht_anc j ((hmem_dec j).mp hvj)) (Ne.symm hne_j) hqp)
                      (TB.ancestor_of_parent hqp) ht_in ((hmem_dec j).mp hvj))
                  exact (hP_new_v pj _ (List.getLast_mem (hP_new_ne pj))).mpr hvpj
          · -- `v ∉ B`, so `v ∈ V_y \ B`, and `v` ONLY appears in `Sum.inl` nodes with unchanged membership `v ∈ wit1.D.bag u`!
            have hvVy : v ∈ V_y := (Finset.mem_union.mp hv).resolve_right hvB
            have hbag_iff : ∀ x : V_new, v ∈ bag_new x ↔ ∃ u, x = Sum.inl u ∧ v ∈ wit1.D.bag u := by
              rintro (u | ⟨j, hj⟩)
              · constructor
                · intro h
                  refine ⟨u, rfl, ?_⟩
                  dsimp only [bag_new] at h; split_ifs at h with hex
                  · exact (Finset.mem_union.mp h).resolve_right (fun hB' => hvB (decodeBnd_subset B _ hB'))
                  · exact h
                · rintro ⟨_, hEq, h⟩; cases hEq
                  dsimp only [bag_new]; split_ifs
                  · exact Finset.mem_union_left _ h
                  · exact h
              · constructor
                · intro h; exact absurd (decodeBnd_subset B _ h) hvB
                · rintro ⟨_, h, _⟩; cases h
            let r₀ := wit1.D.topNode wit1.hD hvVy
            refine ⟨Sum.inl r₀, (hbag_iff _).mpr ⟨r₀, rfl, wit1.D.topNode_mem_bag wit1.hD hvVy⟩, ?_, ?_⟩
            · intro x hx
              obtain ⟨u, rfl, hu⟩ := (hbag_iff x).mp hx
              exact hanc_inl r₀ u (wit1.D.topNode_ancestor_of_mem_bag wit1.hD hvVy hu)
            · intro x p hx hne hp
              obtain ⟨u, rfl, hu⟩ := (hbag_iff x).mp hx
              have hu_ne : u ≠ r₀ := fun h => hne (congrArg Sum.inl h)
              change par_new (Sum.inl u) = some p at hp
              dsimp only [par_new] at hp
              cases hpu : wit1.D.tree.parent u with
              | none =>
                exfalso
                have hu_r : u = wit1.D.tree.root := wit1.D.tree.parent_eq_none_iff.mp hpu
                have hr_r : r₀ = wit1.D.tree.root :=
                  (wit1.D.tree.eq_of_ancestor_of_depth_eq (wit1.D.tree.root_ancestor r₀) (by
                    have hle : wit1.D.tree.depth r₀ ≤ wit1.D.tree.depth wit1.D.tree.root :=
                      wit1.D.tree.depth_le_of_ancestor (hu_r ▸ wit1.D.topNode_ancestor_of_mem_bag wit1.hD hvVy hu)
                    rw [wit1.D.tree.depth_root] at hle ⊢; omega)).symm
                exact hu_ne (hu_r.trans hr_r.symm)
              | some pu =>
                rw [hpu] at hp; simp only [Option.some.injEq] at hp; subst hp
                exact (hbag_iff _).mpr ⟨pu, rfl,
                  wit1.D.mem_bag_of_ancestor_of_mem_bag wit1.hD hvVy
                    (wit1.D.tree.ancestor_parent_of_ne (wit1.D.topNode_ancestor_of_mem_bag wit1.hD hvVy hu) (Ne.symm hu_ne) hpu)
                    (wit1.D.tree.ancestor_of_parent hpu) hu⟩
      -- Transport `D_new` and `P_new` to `Fin (Fintype.card V_new)`!
      let e := Fintype.equivFin V_new
      unfold Realizes; simp only [hB0, ↓reduceIte]
      refine ⟨hqB, ⟨{
        n := Fintype.card V_new
        D := D_new.reindex e
        hD := D_new.reindex_isRootedTD hD_new e
        hw := D_new.reindex_widthAtMost hw_new e
        P := fun j => (P_new j).map e
        hP_ne := fun j => by simp [hP_new_ne j]
        hP_chain := fun j k hk => by
          simp only [List.length_map] at hk
          simp only [List.getElem_map, RootedTD.reindex, Equiv.symm_apply_apply]
          rw [hP_new_chain j k hk]; rfl
        hP_root := fun _ => by rw [List.head_map]; rfl
        hP_par := fun j p hp => by
          rw [List.head_map, List.getLast_map]
          simp only [RootedTD.reindex, Equiv.symm_apply_apply]
          rw [hP_new_par j p hp]; rfl
        hP_disj := fun j₁ j₂ hne u hu1 hu2 => by
          obtain ⟨x₁, hx1, rfl⟩ := List.mem_map.mp hu1
          obtain ⟨x₂, hx2, hEq⟩ := List.mem_map.mp hu2
          have hxEq := e.injective hEq.symm; subst hxEq
          dsimp only [P_new] at hx1 hx2
          split_ifs at hx1 hx2 with h1 h2
          · obtain ⟨u₁, hu1', rfl⟩ := List.mem_map.mp hx1
            obtain ⟨u₂, hu2', hEq'⟩ := List.mem_map.mp hx2
            cases hEq'; exact hQ_disj h1 h2 hne u₁ hu1' hu2'
          · obtain ⟨_, _, h1'⟩ := List.mem_map.mp hx1
            simp only [List.mem_singleton] at hx2; rw [hx2] at h1'; cases h1'
          · obtain ⟨_, _, h2'⟩ := List.mem_map.mp hx2
            simp only [List.mem_singleton] at hx1; rw [hx1] at h2'; cases h2'
          · simp only [List.mem_singleton] at hx1 hx2
            rw [hx1] at hx2; cases hx2; exact hne rfl
        hP_bag := fun j u hu => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
          simp only [RootedTD.reindex, Equiv.symm_apply_apply, D_new]
          dsimp only [P_new] at hx
          split_ifs at hx with hj
          · obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hx
            exact hbag_Q_inter_B hj hu₀
          · simp only [List.mem_singleton] at hx; subst hx
            exact Finset.inter_eq_left.mpr (decodeBnd_subset B _)
        hP_ext := fun j => by
          have hmap : ((P_new j).map e).map (fun u => ((D_new.reindex e).bag u \ B).card) =
              (P_new j).map (fun x => (bag_new x \ B).card) := by
            rw [List.map_map]; apply List.map_congr_left; intro x _; simp [RootedTD.reindex, D_new]
          rw [hmap]
          dsimp only [P_new]
          split_ifs with hj
          · rw [List.map_map]
            have hcong : (Q hj).map ((fun x => (bag_new x \ B).card) ∘ Sum.inl) =
                (Q hj).map (fun u => (wit1.D.bag u \ Y).card) := by
              apply List.map_congr_left; intro u hu; simp [hbag_Q_sdiff_B hj hu]
            rw [hcong]
            have hcost := hslices_cost (iOf hj)
              ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩
            rw [hcost]
            have hle' := (hsplit_spec (iOf hj)).2.2.2.2
              ⟨(hidx_of_trunk hj).choose.1, by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2⟩
            have hget : (Lq.segPath (Lq.headEquiv.symm (iOf hj)).1)[(hidx_of_trunk hj).choose.1]'(by rw [hiOf_val hj]; exact (hidx_of_trunk hj).choose.2) = j := by
              have hfun_g : ∀ (a b : Fin qB.1.1) (hEq : a = b) (k : ℕ) (hk : k < (Lq.segPath a).length),
                  (Lq.segPath a)[k]'hk = (Lq.segPath b)[k]'(hEq ▸ hk) := by rintro a _ rfl _ _; rfl
              exact (hfun_g _ _ (hiOf_val hj) _ _).trans (hidx_of_trunk hj).choose_spec
            rwa [hget] at hle'
          · have hsdiff : (bag_new (Sum.inr ⟨j, hj⟩) \ B).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (decodeBnd_subset B _))
            simp only [List.map_cons, List.map_nil, hsdiff]
            exact extLe_const_zero (List.cons_ne_nil 0 []) (hnodeB j).2.1 (by simp) }⟩⟩

/-- **Soundness 5 (Join of two realized characteristics on the same boundary `B`, `[BK96, §5]`):**
given `Realizes G₁ V₁ B q₁`, `Realizes G₂ V₂ B q₂`, `V₁ ∩ V₂ = B`, and `BKJoin w W q₁ q₂ qB`,
we get `Realizes G_join (V₁ ∪ V₂) B qB` (where every edge of `G_join` on `V₁ ∪ V₂` comes from `G₁`
on `V₁` or `G₂` on `V₂`). -/
theorem join_sound {w W : ℕ} {G₁ G₂ G_join : SimpleGraph ℕ} {V₁ V₂ B : Finset ℕ}
    (hB1 : B ⊆ V₁) (hB2 : B ⊆ V₂) (hinter : V₁ ∩ V₂ = B)
    (hedge_join : ∀ u ∈ V₁ ∪ V₂, ∀ v ∈ V₁ ∪ V₂, G_join.Adj u v →
      (u ∈ V₁ ∧ v ∈ V₁ ∧ G₁.Adj u v) ∨ (u ∈ V₂ ∧ v ∈ V₂ ∧ G₂.Adj u v))
    {q₁ q₂ qB : BKState w W} (hqB : qB.IsValid B.card)
    (h1 : Realizes w W G₁ V₁ B hB1 q₁) (h2 : Realizes w W G₂ V₂ B hB2 q₂)
    (hjoin : BKJoin w W q₁ q₂ qB) :
    Realizes w W G_join (V₁ ∪ V₂) B (Finset.Subset.trans hB1 Finset.subset_union_left) qB := by
  classical
  by_cases hB0 : B = ∅
  · -- Disjoint graphs `V₁ ∩ V₂ = ∅`: attach `D₂` as a child of `D₁.tree.root`!
    have hdisj : Disjoint V₁ V₂ := Finset.disjoint_iff_inter_eq_empty.mpr (hinter.trans hB0)
    obtain ⟨n₁, D₁, hD₁, hw₁⟩ := realizes_treewidthAtMost h1
    obtain ⟨n₂, D₂, hD₂, hw₂⟩ := realizes_treewidthAtMost h2
    let V' := Fin n₁ ⊕ Fin n₂
    let par' : V' → Option V'
      | Sum.inl u => (D₁.tree.parent u).map Sum.inl
      | Sum.inr u => match D₂.tree.parent u with
        | none => some (Sum.inl D₁.tree.root)
        | some p => some (Sum.inr p)
    let M := 1 + n₁
    let rank : V' → ℕ
      | Sum.inl u => D₁.tree.depth u
      | Sum.inr u => M + D₂.tree.depth u
    have hr : par' (Sum.inl D₁.tree.root) = none := by simp [par', D₁.tree.parent_root]
    have hnone : ∀ x, par' x = none → x = Sum.inl D₁.tree.root := by
      rintro (u | u) h
      · dsimp only [par'] at h
        cases hp : D₁.tree.parent u with
        | some _ => rw [hp] at h; cases h
        | none => exact congrArg Sum.inl (D₁.tree.parent_eq_none_iff.mp hp)
      · dsimp only [par'] at h; cases hp : D₂.tree.parent u <;> simp [hp] at h
    have hrank : ∀ x p, par' x = some p → rank p < rank x := by
      rintro (u | u) p h
      · dsimp only [par'] at h
        cases hp : D₁.tree.parent u with
        | none => rw [hp] at h; cases h
        | some pu =>
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have := D₁.tree.depth_eq_succ_of_parent hp; dsimp only [rank]; omega
      · dsimp only [par'] at h
        cases hp : D₂.tree.parent u with
        | none =>
          rw [hp] at h; simp only [Option.some.injEq] at h; subst h
          dsimp only [rank, M]; rw [D₁.tree.depth_root]; omega
        | some pu =>
          rw [hp] at h; simp only [Option.some.injEq] at h; subst h
          have := D₂.tree.depth_eq_succ_of_parent hp; dsimp only [rank]; omega
    let T' := rootedTreeOfRank (Sum.inl D₁.tree.root) par' rank hr hnone hrank
    let D' : RootedTD V' := ⟨T', fun x => match x with | Sum.inl u => D₁.bag u | Sum.inr u => D₂.bag u⟩
    have hanc1 : ∀ u v, D₁.tree.Ancestor u v → T'.Ancestor (Sum.inl u) (Sum.inl v) := by
      intro u v ⟨k, hk⟩
      induction k generalizing v with
      | zero => have hEq : v = u := Option.some.inj hk; subst hEq; exact T'.ancestor_refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        change D₁.tree.step^[k] (D₁.tree.parent v) = some u at hk
        cases hp : D₁.tree.parent v with
        | none => rw [hp, D₁.tree.step_iterate_none] at hk; cases hk
        | some p => rw [hp] at hk; exact T'.ancestor_trans (ih (v := p) hk) (T'.ancestor_of_parent (by simp [T', rootedTreeOfRank, par', hp]))
    have hanc2 : ∀ u v, D₂.tree.Ancestor u v → T'.Ancestor (Sum.inr u) (Sum.inr v) := by
      intro u v ⟨k, hk⟩
      induction k generalizing v with
      | zero => have hEq : v = u := Option.some.inj hk; subst hEq; exact T'.ancestor_refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        change D₂.tree.step^[k] (D₂.tree.parent v) = some u at hk
        cases hp : D₂.tree.parent v with
        | none => rw [hp, D₂.tree.step_iterate_none] at hk; cases hk
        | some p => rw [hp] at hk; exact T'.ancestor_trans (ih (v := p) hk) (T'.ancestor_of_parent (by simp [T', rootedTreeOfRank, par', hp]))
    have hD' : D'.IsRootedTD G_join (V₁ ∪ V₂) := by
      apply isRootedTD_of_top_upward D'
      · rintro (u | u)
        · exact Finset.Subset.trans (hD₁.1 u) Finset.subset_union_left
        · exact Finset.Subset.trans (hD₂.1 u) Finset.subset_union_right
      · intro u hu v hv hadj
        rcases hedge_join u hu v hv hadj with ⟨hu1, hv1, hG1⟩ | ⟨hu2, hv2, hG2⟩
        · obtain ⟨t, ht1, ht2⟩ := hD₁.2.2.1 u hu1 v hv1 hG1; exact ⟨Sum.inl t, ht1, ht2⟩
        · obtain ⟨t, ht1, ht2⟩ := hD₂.2.2.1 u hu2 v hv2 hG2; exact ⟨Sum.inr t, ht1, ht2⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · let r₀ := D₁.topNode hD₁ hv1
          refine ⟨Sum.inl r₀, D₁.topNode_mem_bag hD₁ hv1, ?_, ?_⟩
          · rintro (u | u) hu
            · exact hanc1 r₀ u (D₁.topNode_ancestor_of_mem_bag hD₁ hv1 hu)
            · exfalso; exact Finset.disjoint_left.mp hdisj hv1 (hD₂.1 u hu)
          · rintro (u | u) p hu hne hp
            · change par' (Sum.inl u) = some p at hp; dsimp only [par'] at hp
              cases hpu : D₁.tree.parent u with
              | none => rw [hpu] at hp; cases hp
              | some pu =>
                rw [hpu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                have hne_u : u ≠ r₀ := fun h => hne (congrArg Sum.inl h)
                exact D₁.mem_bag_of_ancestor_of_mem_bag hD₁ hv1
                  (D₁.tree.ancestor_parent_of_ne (D₁.topNode_ancestor_of_mem_bag hD₁ hv1 hu) (Ne.symm hne_u) hpu)
                  (D₁.tree.ancestor_of_parent hpu) hu
            · exfalso; exact Finset.disjoint_left.mp hdisj hv1 (hD₂.1 u hu)
        · let r₀ := D₂.topNode hD₂ hv2
          refine ⟨Sum.inr r₀, D₂.topNode_mem_bag hD₂ hv2, ?_, ?_⟩
          · rintro (u | u) hu
            · exfalso; exact Finset.disjoint_left.mp hdisj (hD₁.1 u hu) hv2
            · exact hanc2 r₀ u (D₂.topNode_ancestor_of_mem_bag hD₂ hv2 hu)
          · rintro (u | u) p hu hne hp
            · exfalso; exact Finset.disjoint_left.mp hdisj (hD₁.1 u hu) hv2
            · change par' (Sum.inr u) = some p at hp; dsimp only [par'] at hp
              cases hpu : D₂.tree.parent u with
              | none =>
                exfalso
                have hu_r : u = D₂.tree.root := D₂.tree.parent_eq_none_iff.mp hpu
                have hr_r : r₀ = D₂.tree.root :=
                  (D₂.tree.eq_of_ancestor_of_depth_eq (D₂.tree.root_ancestor r₀) (by
                    have hle : D₂.tree.depth r₀ ≤ D₂.tree.depth D₂.tree.root :=
                      D₂.tree.depth_le_of_ancestor (hu_r ▸ D₂.topNode_ancestor_of_mem_bag hD₂ hv2 hu)
                    rw [D₂.tree.depth_root] at hle ⊢; omega)).symm
                exact hne (congrArg Sum.inr (hu_r.trans hr_r.symm))
              | some pu =>
                rw [hpu] at hp; simp only [Option.some.injEq] at hp; subst hp
                have hne_u : u ≠ r₀ := fun h => hne (congrArg Sum.inr h)
                exact D₂.mem_bag_of_ancestor_of_mem_bag hD₂ hv2
                  (D₂.tree.ancestor_parent_of_ne (D₂.topNode_ancestor_of_mem_bag hD₂ hv2 hu) (Ne.symm hne_u) hpu)
                  (D₂.tree.ancestor_of_parent hpu) hu
    have hq0 : qB.1.1 = 0 := by
      have hcard : B.card = 0 := by simp [hB0]
      have h2' := hqB.2; simp [hcard] at h2'; exact congrArg Fin.val h2'
    let e := Fintype.equivFin V'
    unfold Realizes; simp only [hB0, ↓reduceIte]
    exact ⟨hq0, Fintype.card V', D'.reindex e, D'.reindex_isRootedTD hD' e,
      D'.reindex_widthAtMost (fun x => by cases x with | inl u => exact hw₁ u | inr u => exact hw₂ u) e⟩
  · -- Nonempty boundary `B ≠ ∅`!
    have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    have hB_ne0 : B.card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
    have hqB2 := hqB.2; simp only [hB_ne0, ↓reduceDIte] at hqB2
    obtain ⟨hmB, hparB, hnodeB, htopB, hconvB⟩ := hqB2
    let TB := rootedTreeOfParent hmB qB.2.parent hparB
    unfold Realizes at h1 h2
    simp only [hB0, ↓reduceIte] at h1 h2
    obtain ⟨hq1_val, ⟨wit1_0⟩⟩ := h1
    obtain ⟨hq2_val, ⟨wit2_0⟩⟩ := h2
    obtain ⟨e₁, e₂, hp1, ha1, hp2, ha2, hsum⟩ := hjoin
    -- For each `i : Fin qB.1.1`, use `mem_typicalSums_iff` + `isSeqSum_mono_witness` to get
    -- positive multiplicities `mult1 (e₁.symm i)` and `mult2 (e₂.symm i)` aligning both chains!
    have halign : ∀ i : Fin qB.1.1,
        ∃ (ms1 ms2 : List ℕ),
          ms1.length = (wit1_0.P (e₁.symm i)).length ∧ (∀ m ∈ ms1, 0 < m) ∧
          ms2.length = (wit2_0.P (e₂.symm i)).length ∧ (∀ m ∈ ms2, 0 < m) ∧
          ms1.sum = ms2.sum ∧
          let a1 := expandBy ((wit1_0.P (e₁.symm i)).map fun u => (wit1_0.D.bag u \ B).card) ms1
          let a2 := expandBy ((wit2_0.P (e₂.symm i)).map fun u => (wit2_0.D.bag u \ B).card) ms2
          (∀ c ∈ List.zipWith (· + ·) a1 a2, c ≤ w + 1 - (qB.2.alpha i).card) ∧
          ExtLe (List.zipWith (· + ·) a1 a2) (qB.2.seq i).1 := by
      intro i
      obtain ⟨s, hs_sum, hs_bd, hs_typ⟩ := mem_typicalSums_iff.mp (hsum i)
      obtain ⟨a1, a2, s', ha1_ext, ha2_ext, hs'_ext, hlen12, hle_s'⟩ :=
        isSeqSum_mono_witness (wit1_0.hP_ext (e₁.symm i)) (wit2_0.hP_ext (e₂.symm i)) hs_sum
      obtain ⟨ms1, hms1_len, hms1_pos, rfl⟩ := isExtension_iff_exists_expandBy.mp ha1_ext
      obtain ⟨ms2, hms2_len, hms2_pos, rfl⟩ := isExtension_iff_exists_expandBy.mp ha2_ext
      have hlen1 : ms1.length = (wit1_0.P (e₁.symm i)).length := by simpa using hms1_len
      have hlen2 : ms2.length = (wit2_0.P (e₂.symm i)).length := by simpa using hms2_len
      have hsum_eq : ms1.sum = ms2.sum := by
        rw [← expandBy_length hms1_len.symm, ← expandBy_length hms2_len.symm]; exact hlen12
      have hzip_ext_s : ExtLe (List.zipWith (· + ·)
          (expandBy ((wit1_0.P (e₁.symm i)).map fun u => (wit1_0.D.bag u \ B).card) ms1)
          (expandBy ((wit2_0.P (e₂.symm i)).map fun u => (wit2_0.D.bag u \ B).card) ms2)) s :=
        ⟨_, s', isExtension_refl _, hs'_ext, hle_s'⟩
      refine ⟨ms1, ms2, hlen1, hms1_pos, hlen2, hms2_pos, hsum_eq, ?_, ?_⟩
      · intro c hc
        obtain ⟨y, hy, hcy⟩ := forall_exists_le_of_extLe hzip_ext_s c hc
        exact le_trans hcy (hs_bd y hy)
      · exact extLe_trans hzip_ext_s (hs_typ ▸ (typicalReduces_extLe_both (typicalSeq_spec s).1).1)
    let mult1 : Fin q₁.1.1 → List ℕ := fun i₁ => (halign (e₁ i₁)).choose
    let mult2 : Fin q₂.1.1 → List ℕ := fun i₂ => (halign (e₂ i₂)).choose_spec.choose
    have hmult1_len : ∀ i₁, (mult1 i₁).length = (wit1_0.P i₁).length := fun i₁ => by
      have h := (halign (e₁ i₁)).choose_spec.choose_spec.1
      simpa [mult1] using h
    have hmult1_pos : ∀ i₁, ∀ m ∈ mult1 i₁, 0 < m := fun i₁ =>
      (halign (e₁ i₁)).choose_spec.choose_spec.2.1
    have hmult2_len : ∀ i₂, (mult2 i₂).length = (wit2_0.P i₂).length := fun i₂ => by
      have h := (halign (e₂ i₂)).choose_spec.choose_spec.2.2.1
      simpa [mult2] using h
    have hmult2_pos : ∀ i₂, ∀ m ∈ mult2 i₂, 0 < m := fun i₂ =>
      (halign (e₂ i₂)).choose_spec.choose_spec.2.2.2.1
    -- Subdivide both `wit1_0` and `wit2_0`!
    obtain ⟨wit1, hP1_cost⟩ :=
      subdivide_witness hq1_val hB_ne wit1_0 mult1 hmult1_len hmult1_pos
    obtain ⟨wit2, hP2_cost⟩ :=
      subdivide_witness hq2_val hB_ne wit2_0 mult2 hmult2_len hmult2_pos
    -- Check that `(wit1.P (e₁.symm i)).length = (wit2.P (e₂.symm i)).length` for every `i : Fin qB.1.1`!
    let L (i : Fin qB.1.1) : ℕ := (wit1.P (e₁.symm i)).length
    have hL_pos : ∀ i, 0 < L i := fun i => List.length_pos_of_ne_nil (wit1.hP_ne (e₁.symm i))
    have hL_eq : ∀ i, (wit2.P (e₂.symm i)).length = L i := by
      intro i
      have h1 := congrArg List.length (hP1_cost (e₁.symm i))
      have h2 := congrArg List.length (hP2_cost (e₂.symm i))
      rw [List.length_map, expandBy_length (by simp [hmult1_len])] at h1
      rw [List.length_map, expandBy_length (by simp [hmult2_len])] at h2
      have hsum_i : (mult1 (e₁.symm i)).sum = (mult2 (e₂.symm i)).sum := by
        have := (halign i).choose_spec.choose_spec.2.2.2.2.1
        simpa [mult1, mult2] using this
      dsimp only [L]; omega
    -- Build glued tree on `V_join := Trunk ⊕ Hang1 ⊕ Hang2`!
    let Trunk := Σ i : Fin qB.1.1, Fin (L i)
    let Hang1 := {u : Fin wit1.n // ∀ i₁ : Fin q₁.1.1, u ∉ wit1.P i₁}
    let Hang2 := {u : Fin wit2.n // ∀ i₂ : Fin q₂.1.1, u ∉ wit2.P i₂}
    let V_join := Trunk ⊕ (Hang1 ⊕ Hang2)
    let u1Of (i : Fin qB.1.1) (k : Fin (L i)) : Fin wit1.n := (wit1.P (e₁.symm i))[k.1]'k.2
    let u2Of (i : Fin qB.1.1) (k : Fin (L i)) : Fin wit2.n := (wit2.P (e₂.symm i))[k.1]'(by rw [hL_eq i]; exact k.2)
    -- Map any node of `wit1` into `Trunk ⊕ Hang1` (and `wit2` into `Trunk ⊕ Hang2`).
    have hex1 : ∀ {u : Fin wit1.n}, (∃ i₁, u ∈ wit1.P i₁) →
        ∃ i : Fin qB.1.1, ∃ k : Fin (L i), u1Of i k = u := by
      rintro u ⟨i₁, hi₁⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi₁
      refine ⟨e₁ i₁, ⟨k, by dsimp only [L]; simpa using hk⟩, ?_⟩
      dsimp only [u1Of]; simpa using hget
    have hex2 : ∀ {u : Fin wit2.n}, (∃ i₂, u ∈ wit2.P i₂) →
        ∃ i : Fin qB.1.1, ∃ k : Fin (L i), u2Of i k = u := by
      rintro u ⟨i₂, hi₂⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi₂
      refine ⟨e₂ i₂, ⟨k, by rw [← hL_eq (e₂ i₂)]; simpa using hk⟩, ?_⟩
      dsimp only [u2Of]; simpa using hget
    let emb1 (u : Fin wit1.n) : V_join :=
      if h : ∃ i₁, u ∈ wit1.P i₁ then
        Sum.inl ⟨(hex1 h).choose, (hex1 h).choose_spec.choose⟩
      else Sum.inr (Sum.inl ⟨u, by push_neg at h; exact h⟩)
    let emb2 (u : Fin wit2.n) : V_join :=
      if h : ∃ i₂, u ∈ wit2.P i₂ then
        Sum.inl ⟨(hex2 h).choose, (hex2 h).choose_spec.choose⟩
      else Sum.inr (Sum.inr ⟨u, by push_neg at h; exact h⟩)
    have hemb1_trunk : ∀ i k, emb1 (u1Of i k) = Sum.inl ⟨i, k⟩ := by
      intro i k
      have hex : ∃ i₁, u1Of i k ∈ wit1.P i₁ := ⟨e₁.symm i, List.getElem_mem k.2⟩
      simp only [emb1, hex, ↓reduceDIte]
      have hget := (hex1 hex).choose_spec.choose_spec
      have hi_eq : (hex1 hex).choose = i := by
        by_contra hne
        have hmem1 : u1Of (hex1 hex).choose (hex1 hex).choose_spec.choose ∈ wit1.P (e₁.symm (hex1 hex).choose) :=
          List.getElem_mem (show (hex1 hex).choose_spec.choose.1 < (wit1.P (e₁.symm (hex1 hex).choose)).length from (hex1 hex).choose_spec.choose.2)
        have hmem2 : u1Of i k ∈ wit1.P (e₁.symm i) := List.getElem_mem k.2
        exact wit1.hP_disj _ _ (fun h => hne (e₁.symm.injective h)) _ hmem1 (hget.symm ▸ hmem2)
      have hk_val : (hex1 hex).choose_spec.choose.1 = k.1 := by
        have hfun : ∀ (i₁ i₂ : Fin qB.1.1) (hEq : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)),
            u1Of i₁ k₁ = u1Of i₂ k₂ → k₁.1 = k₂.1 := by
          rintro i₁ _ rfl k₁ k₂ h
          exact (List.Nodup.getElem_inj_iff (wit1.P_nodup (e₁.symm i₁))).mp h
        exact hfun _ _ hi_eq _ _ hget
      congr 1
      exact Sigma.ext hi_eq (by
        have hfun : ∀ (i₁ i₂ : Fin qB.1.1) (hEq : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)),
            k₁.1 = k₂.1 → HEq k₁ k₂ := by rintro i₁ _ rfl k₁ k₂ h; exact heq_of_eq (Fin.ext h)
        exact hfun _ _ hi_eq _ _ hk_val)
    have hemb2_trunk : ∀ i k, emb2 (u2Of i k) = Sum.inl ⟨i, k⟩ := by
      intro i k
      have hex : ∃ i₂, u2Of i k ∈ wit2.P i₂ := ⟨e₂.symm i, List.getElem_mem _⟩
      simp only [emb2, hex, ↓reduceDIte]
      have hget := (hex2 hex).choose_spec.choose_spec
      have hi_eq : (hex2 hex).choose = i := by
        by_contra hne
        have hmem1 : u2Of (hex2 hex).choose (hex2 hex).choose_spec.choose ∈ wit2.P (e₂.symm (hex2 hex).choose) :=
          List.getElem_mem (by rw [hL_eq]; exact (hex2 hex).choose_spec.choose.2)
        have hmem2 : u2Of i k ∈ wit2.P (e₂.symm i) := List.getElem_mem (by rw [hL_eq]; exact k.2)
        exact wit2.hP_disj _ _ (fun h => hne (e₂.symm.injective h)) _ hmem1 (hget.symm ▸ hmem2)
      have hk_val : (hex2 hex).choose_spec.choose.1 = k.1 := by
        have hfun : ∀ (i₁ i₂ : Fin qB.1.1) (hEq : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)),
            u2Of i₁ k₁ = u2Of i₂ k₂ → k₁.1 = k₂.1 := by
          rintro i₁ _ rfl k₁ k₂ h
          exact (List.Nodup.getElem_inj_iff (wit2.P_nodup (e₂.symm i₁))).mp h
        exact hfun _ _ hi_eq _ _ hget
      congr 1
      exact Sigma.ext hi_eq (by
        have hfun : ∀ (i₁ i₂ : Fin qB.1.1) (hEq : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)),
            k₁.1 = k₂.1 → HEq k₁ k₂ := by rintro i₁ _ rfl k₁ k₂ h; exact heq_of_eq (Fin.ext h)
        exact hfun _ _ hi_eq _ _ hk_val)
    -- Check `e₁.symm ⟨0, hmB⟩` and `e₂.symm ⟨0, hmB⟩` are the roots of `q₁, q₂`!
    have hq1_2 := hq1_val.2; simp only [hB_ne0, ↓reduceDIte] at hq1_2
    have hq2_2 := hq2_val.2; simp only [hB_ne0, ↓reduceDIte] at hq2_2
    obtain ⟨hm1, hpar1, _, _, _⟩ := hq1_2
    obtain ⟨hm2, hpar2, _, _, _⟩ := hq2_2
    have he1_root : e₁.symm ⟨0, hmB⟩ = ⟨0, hm1⟩ := by
      have h : e₁ ⟨0, hm1⟩ = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none _ (by rw [hp1, hpar1.1, Option.map_none])
      rw [← h, Equiv.symm_apply_apply]
    have he2_root : e₂.symm ⟨0, hmB⟩ = ⟨0, hm2⟩ := by
      have h : e₂ ⟨0, hm2⟩ = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none _ (by rw [hp2, hpar2.1, Option.map_none])
      rw [← h, Equiv.symm_apply_apply]
    -- Parent pointer on `V_join`!
    let par_j : V_join → Option V_join
      | Sum.inl ⟨i, k⟩ =>
        if hk : 0 < k.1 then
          some (Sum.inl ⟨i, ⟨k.1 - 1, by omega⟩⟩)
        else
          (qB.2.parent i).map fun p => Sum.inl ⟨p, ⟨L p - 1, Nat.sub_lt (hL_pos p) Nat.one_pos⟩⟩
      | Sum.inr (Sum.inl ⟨u, _⟩) => (wit1.D.tree.parent u).map emb1
      | Sum.inr (Sum.inr ⟨u, _⟩) => (wit2.D.tree.parent u).map emb2
    let root_j : V_join := Sum.inl ⟨⟨0, hmB⟩, ⟨0, hL_pos ⟨0, hmB⟩⟩⟩
    -- Notice `emb1` and `emb2` preserve parent pointers EVERYWHERE!
    have hemb1_par : ∀ u, par_j (emb1 u) = (wit1.D.tree.parent u).map emb1 := by
      intro u
      by_cases hex : ∃ i₁, u ∈ wit1.P i₁
      · obtain ⟨i, k, rfl⟩ := hex1 hex
        rw [hemb1_trunk i k]
        dsimp only [par_j]
        split_ifs with hk
        · have hk_lt : k.1 - 1 + 1 < (wit1.P (e₁.symm i)).length := by
            have := k.2; change k.1 < (wit1.P (e₁.symm i)).length at this; omega
          have hch := wit1.hP_chain (e₁.symm i) (k.1 - 1) hk_lt
          have hpar1_u : wit1.D.tree.parent (u1Of i k) = some (u1Of i ⟨k.1 - 1, by omega⟩) := by
            have hk_eq : k.1 - 1 + 1 = k.1 := by omega
            simpa [u1Of, hk_eq] using hch
          rw [hpar1_u, Option.map_some, hemb1_trunk]
        · have hk0 : u1Of i k = (wit1.P (e₁.symm i)).head (wit1.hP_ne _) := by
            have : k.1 = 0 := by omega
            dsimp only [u1Of]; simp only [this]; exact (List.head_eq_getElem_zero _).symm
          cases hqp : qB.2.parent i with
          | none =>
            have hi0 : i = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none i hqp
            subst hi0
            rw [hk0, he1_root, wit1.hP_root hm1, wit1.D.tree.parent_root]; rfl
          | some p =>
            have hqp1 : q₁.2.parent (e₁.symm i) = some (e₁.symm p) := by
              have h := hp1 (e₁.symm i); simp only [Equiv.apply_symm_apply] at h; rw [hqp] at h
              cases hq : q₁.2.parent (e₁.symm i) with
              | none => simp [hq] at h
              | some p1 => simp only [hq, Option.map_some, Option.some.injEq] at h; rw [h, Equiv.symm_apply_apply]
            have hpar1_u := wit1.hP_par (e₁.symm i) (e₁.symm p) hqp1
            rw [← hk0] at hpar1_u
            have hlast : (wit1.P (e₁.symm p)).getLast (wit1.hP_ne _) =
                u1Of p ⟨L p - 1, Nat.sub_lt (hL_pos p) Nat.one_pos⟩ := List.getLast_eq_getElem _
            rw [hpar1_u, hlast]; simp [hemb1_trunk]
      · simp only [emb1, hex, ↓reduceDIte, par_j]
    have hemb2_par : ∀ u, par_j (emb2 u) = (wit2.D.tree.parent u).map emb2 := by
      intro u
      by_cases hex : ∃ i₂, u ∈ wit2.P i₂
      · obtain ⟨i, k, rfl⟩ := hex2 hex
        rw [hemb2_trunk i k]
        dsimp only [par_j]
        split_ifs with hk
        · have hk_lt : k.1 - 1 + 1 < (wit2.P (e₂.symm i)).length := by
            have := k.2; have := hL_eq i; omega
          have hch := wit2.hP_chain (e₂.symm i) (k.1 - 1) hk_lt
          have hpar2_u : wit2.D.tree.parent (u2Of i k) = some (u2Of i ⟨k.1 - 1, by omega⟩) := by
            have hk_eq : k.1 - 1 + 1 = k.1 := by omega
            simpa [u2Of, hk_eq] using hch
          rw [hpar2_u, Option.map_some, hemb2_trunk]
        · have hk0 : u2Of i k = (wit2.P (e₂.symm i)).head (wit2.hP_ne _) := by
            have : k.1 = 0 := by omega
            dsimp only [u2Of]; simp only [this]; exact (List.head_eq_getElem_zero _).symm
          cases hqp : qB.2.parent i with
          | none =>
            have hi0 : i = ⟨0, hmB⟩ := hparB.eq_zero_of_parent_none i hqp
            subst hi0
            rw [hk0, he2_root, wit2.hP_root hm2, wit2.D.tree.parent_root]; rfl
          | some p =>
            have hqp2 : q₂.2.parent (e₂.symm i) = some (e₂.symm p) := by
              have h := hp2 (e₂.symm i); simp only [Equiv.apply_symm_apply] at h; rw [hqp] at h
              cases hq : q₂.2.parent (e₂.symm i) with
              | none => simp [hq] at h
              | some p2 => simp only [hq, Option.map_some, Option.some.injEq] at h; rw [h, Equiv.symm_apply_apply]
            have hpar2_u := wit2.hP_par (e₂.symm i) (e₂.symm p) hqp2
            rw [← hk0] at hpar2_u
            have hlast : (wit2.P (e₂.symm p)).getLast (wit2.hP_ne _) =
                u2Of p ⟨L p - 1, Nat.sub_lt (hL_pos p) Nat.one_pos⟩ := by
              rw [List.getLast_eq_getElem]; dsimp only [u2Of]; congr 1; exact congrArg (· - 1) (hL_eq p)
            rw [hpar2_u, hlast]; simp [hemb2_trunk]
      · simp only [emb2, hex, ↓reduceDIte, par_j]
    -- Strict rank for `par_j`!
    -- Notice on `Trunk`, `wit1.D.tree.depth (u1Of i k)` decreases by 1 along `par_j`, AND on `Hang1`, `wit1.D.tree.depth u` decreases by 1!
    -- For `Hang2`, `wit2.D.tree.depth u` might NOT match `wit1.D.tree.depth` at the trunk boundary — so put `Hang2` at rank `wit1.n + wit2.D.tree.depth u`!
    let rank_j : V_join → ℕ
      | Sum.inl ⟨i, k⟩ => wit1.D.tree.depth (u1Of i k)
      | Sum.inr (Sum.inl ⟨u, _⟩) => wit1.D.tree.depth u
      | Sum.inr (Sum.inr ⟨u, _⟩) => Fintype.card (Fin wit1.n) + wit2.D.tree.depth u
    have hpar_j_root : par_j root_j = none := by simp [par_j, root_j, hparB.1]
    have hpar_j_none : ∀ x, par_j x = none → x = root_j := by
      rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩) h
      · dsimp only [par_j] at h
        by_cases hk : 0 < k.1
        · simp only [hk, ↓reduceDIte] at h; cases h
        · simp only [hk, ↓reduceDIte] at h
          cases hqp : qB.2.parent i with
          | some _ => rw [hqp] at h; cases h
          | none =>
            have hk_zero : k.1 = 0 := by omega
            have hi0 := hparB.eq_zero_of_parent_none i hqp; subst hi0
            have hk0 : k = ⟨0, hL_pos ⟨0, hmB⟩⟩ := Fin.ext hk_zero
            subst hk0; rfl
      · dsimp only [par_j] at h
        cases hp : wit1.D.tree.parent u with
        | some _ => rw [hp] at h; cases h
        | none =>
          exfalso
          have hr := wit1.D.tree.parent_eq_none_iff.mp hp
          exact hu ⟨0, hm1⟩ (hr ▸ wit1.hP_root hm1 ▸ List.head_mem (wit1.hP_ne _))
      · dsimp only [par_j] at h
        cases hp : wit2.D.tree.parent u with
        | some _ => rw [hp] at h; cases h
        | none =>
          exfalso
          have hr := wit2.D.tree.parent_eq_none_iff.mp hp
          exact hu ⟨0, hm2⟩ (hr ▸ wit2.hP_root hm2 ▸ List.head_mem (wit2.hP_ne _))
    have hpar_j_rank : ∀ x p, par_j x = some p → rank_j p < rank_j x := by
      rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩) p h
      · have h1 := hemb1_par (u1Of i k)
        rw [hemb1_trunk i k, h] at h1
        cases hp1' : wit1.D.tree.parent (u1Of i k) with
        | none => simp [hp1'] at h1
        | some pu =>
          rw [hp1'] at h1; simp only [Option.map_some, Option.some.injEq] at h1
          have hdep := wit1.D.tree.depth_eq_succ_of_parent hp1'
          rw [h1]
          by_cases hex : ∃ i₁, pu ∈ wit1.P i₁
          · obtain ⟨ip, kp, rfl⟩ := hex1 hex
            rw [hemb1_trunk]; dsimp only [rank_j]; omega
          · simp only [emb1, hex, ↓reduceDIte, rank_j]; omega
      · dsimp only [par_j] at h
        cases hp1' : wit1.D.tree.parent u with
        | none => rw [hp1'] at h; cases h
        | some pu =>
          rw [hp1'] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hdep := wit1.D.tree.depth_eq_succ_of_parent hp1'
          by_cases hex : ∃ i₁, pu ∈ wit1.P i₁
          · obtain ⟨ip, kp, rfl⟩ := hex1 hex
            rw [hemb1_trunk]; dsimp only [rank_j]; omega
          · simp only [emb1, hex, ↓reduceDIte, rank_j]; omega
      · dsimp only [par_j] at h
        cases hp2' : wit2.D.tree.parent u with
        | none => rw [hp2'] at h; cases h
        | some pu =>
          rw [hp2'] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hdep := wit2.D.tree.depth_eq_succ_of_parent hp2'
          by_cases hex : ∃ i₂, pu ∈ wit2.P i₂
          · obtain ⟨ip, kp, rfl⟩ := hex2 hex
            rw [hemb2_trunk]; dsimp only [rank_j]
            have hlt := depth_lt_card wit1.D.tree (u1Of ip kp)
            omega
          · simp only [emb2, hex, ↓reduceDIte, rank_j]; omega
    let T_j := rootedTreeOfRank root_j par_j rank_j hpar_j_root hpar_j_none hpar_j_rank
    -- Ancestor lifts for `emb1` and `emb2`!
    have hanc_emb1 : ∀ u v, wit1.D.tree.Ancestor u v → T_j.Ancestor (emb1 u) (emb1 v) := by
      intro u v ⟨k, hk⟩
      induction k generalizing v with
      | zero => have hEq : v = u := Option.some.inj hk; subst hEq; exact T_j.ancestor_refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        change wit1.D.tree.step^[k] (wit1.D.tree.parent v) = some u at hk
        cases hp : wit1.D.tree.parent v with
        | none => rw [hp, wit1.D.tree.step_iterate_none] at hk; cases hk
        | some p =>
          rw [hp] at hk
          exact T_j.ancestor_trans (ih (v := p) hk)
            (T_j.ancestor_of_parent (by change par_j (emb1 v) = some (emb1 p); rw [hemb1_par, hp]; rfl))
    have hanc_emb2 : ∀ u v, wit2.D.tree.Ancestor u v → T_j.Ancestor (emb2 u) (emb2 v) := by
      intro u v ⟨k, hk⟩
      induction k generalizing v with
      | zero => have hEq : v = u := Option.some.inj hk; subst hEq; exact T_j.ancestor_refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        change wit2.D.tree.step^[k] (wit2.D.tree.parent v) = some u at hk
        cases hp : wit2.D.tree.parent v with
        | none => rw [hp, wit2.D.tree.step_iterate_none] at hk; cases hk
        | some p =>
          rw [hp] at hk
          exact T_j.ancestor_trans (ih (v := p) hk)
            (T_j.ancestor_of_parent (by change par_j (emb2 v) = some (emb2 p); rw [hemb2_par, hp]; rfl))
    -- Bags of `D_j`!
    let bag_j : V_join → Finset ℕ
      | Sum.inl ⟨i, k⟩ => wit1.D.bag (u1Of i k) ∪ wit2.D.bag (u2Of i k)
      | Sum.inr (Sum.inl ⟨u, _⟩) => wit1.D.bag u
      | Sum.inr (Sum.inr ⟨u, _⟩) => wit2.D.bag u
    let D_j : RootedTD V_join := ⟨T_j, bag_j⟩
    -- Key bag identities on trunk nodes `(i, k)`:
    have hbag_j_inter_B : ∀ i k, bag_j (Sum.inl ⟨i, k⟩) ∩ B = decodeBnd B (qB.2.alpha i) := by
      intro i k
      dsimp only [bag_j]
      rw [Finset.union_inter_distrib_right]
      have h1_b : wit1.D.bag (u1Of i k) ∩ B = decodeBnd B (qB.2.alpha i) := by
        rw [wit1.hP_bag (e₁.symm i) _ (List.getElem_mem k.2)]
        have := ha1 (e₁.symm i); simp only [Equiv.apply_symm_apply] at this; rw [this]
      have h2_b : wit2.D.bag (u2Of i k) ∩ B = decodeBnd B (qB.2.alpha i) := by
        rw [wit2.hP_bag (e₂.symm i) _ (List.getElem_mem _)]
        have := ha2 (e₂.symm i); simp only [Equiv.apply_symm_apply] at this; rw [this]
      rw [h1_b, h2_b, Finset.union_idempotent]
    have hbag_j_sdiff_card : ∀ i k,
        (bag_j (Sum.inl ⟨i, k⟩) \ B).card =
          (wit1.D.bag (u1Of i k) \ B).card + (wit2.D.bag (u2Of i k) \ B).card := by
      intro i k
      dsimp only [bag_j]
      rw [Finset.union_sdiff_distrib]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨h1', hnotB⟩ := Finset.mem_sdiff.mp hv1
      obtain ⟨h2', _⟩ := Finset.mem_sdiff.mp hv2
      exact hnotB (hinter ▸ Finset.mem_inter.mpr ⟨wit1.hD.1 _ h1', wit2.hD.1 _ h2'⟩)
    -- Trunk lists `P_j i` and their cost lists = `zipWith (+) (costs1) (costs2)`!
    let P_j (i : Fin qB.1.1) : List V_join := (List.finRange (L i)).map fun k => Sum.inl ⟨i, k⟩
    have hP_j_cost : ∀ i, (P_j i).map (fun x => (bag_j x \ B).card) =
        List.zipWith (· + ·)
          ((wit1.P (e₁.symm i)).map fun u => (wit1.D.bag u \ B).card)
          ((wit2.P (e₂.symm i)).map fun u => (wit2.D.bag u \ B).card) := by
      intro i
      apply List.ext_getElem
      · simp [P_j, L, hL_eq i]
      · intro k hk1 hk2
        simp only [P_j, List.length_map, List.length_finRange] at hk1
        simp only [P_j, List.getElem_map, List.getElem_finRange, List.getElem_zipWith]
        exact hbag_j_sdiff_card i ⟨k, hk1⟩
    -- Width `D_j.WidthAtMost w`!
    have hw_j : D_j.WidthAtMost w := by
      rintro (⟨i, k⟩ | ⟨u, _⟩ | ⟨u, _⟩)
      · have hsplit := Finset.card_inter_add_card_sdiff (bag_j (Sum.inl ⟨i, k⟩)) B
        rw [hbag_j_inter_B i k] at hsplit
        have hcost_mem : (bag_j (Sum.inl ⟨i, k⟩) \ B).card ∈
            List.zipWith (· + ·)
              (expandBy ((wit1_0.P (e₁.symm i)).map fun u => (wit1_0.D.bag u \ B).card) (mult1 (e₁.symm i)))
              (expandBy ((wit2_0.P (e₂.symm i)).map fun u => (wit2_0.D.bag u \ B).card) (mult2 (e₂.symm i))) := by
          rw [← hP1_cost (e₁.symm i), ← hP2_cost (e₂.symm i), ← hP_j_cost i]
          exact List.mem_map.mpr ⟨Sum.inl ⟨i, k⟩, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, rfl⟩
        have hbd_sum := (halign i).choose_spec.choose_spec.2.2.2.2.2.1 _ (by
          simpa [mult1, mult2] using hcost_mem)
        have hcard := card_decodeBnd (X := B) (hnodeB i).1
        have hle_w : (qB.2.alpha i).card ≤ w + 1 := by
          obtain ⟨c, cs, hseq⟩ := List.exists_cons_of_ne_nil (hnodeB i).2.1
          have := (hnodeB i).2.2 c (by rw [hseq]; exact List.mem_cons_self); omega
        change (bag_j (Sum.inl ⟨i, k⟩)).card ≤ w + 1
        omega
      · exact wit1.hw u
      · exact wit2.hw u
    -- Prove `D_j.IsRootedTD G_join (V₁ ∪ V₂)` via `isRootedTD_of_top_upward`!
    have hD_j : D_j.IsRootedTD G_join (V₁ ∪ V₂) := by
      apply isRootedTD_of_top_upward D_j
      · rintro (⟨i, k⟩ | ⟨u, _⟩ | ⟨u, _⟩)
        · exact Finset.union_subset
            (Finset.Subset.trans (wit1.hD.1 _) Finset.subset_union_left)
            (Finset.Subset.trans (wit2.hD.1 _) Finset.subset_union_right)
        · exact Finset.Subset.trans (wit1.hD.1 u) Finset.subset_union_left
        · exact Finset.Subset.trans (wit2.hD.1 u) Finset.subset_union_right
      · intro u hu v hv hadj
        rcases hedge_join u hu v hv hadj with ⟨hu1, hv1, hG1⟩ | ⟨hu2, hv2, hG2⟩
        · obtain ⟨t, ht1, ht2⟩ := wit1.hD.2.2.1 u hu1 v hv1 hG1
          have hsub : wit1.D.bag t ⊆ bag_j (emb1 t) := by
            by_cases hex : ∃ i₁, t ∈ wit1.P i₁
            · obtain ⟨i, k, rfl⟩ := hex1 hex; rw [hemb1_trunk]; exact Finset.subset_union_left
            · simp only [emb1, hex, ↓reduceDIte, bag_j]; exact Finset.Subset.refl _
          exact ⟨emb1 t, hsub ht1, hsub ht2⟩
        · obtain ⟨t, ht1, ht2⟩ := wit2.hD.2.2.1 u hu2 v hv2 hG2
          have hsub : wit2.D.bag t ⊆ bag_j (emb2 t) := by
            by_cases hex : ∃ i₂, t ∈ wit2.P i₂
            · obtain ⟨i, k, rfl⟩ := hex2 hex; rw [hemb2_trunk]; exact Finset.subset_union_right
            · simp only [emb2, hex, ↓reduceDIte, bag_j]; exact Finset.Subset.refl _
          exact ⟨emb2 t, hsub ht1, hsub ht2⟩
      · intro v hv
        by_cases hvB : v ∈ B
        · -- `v ∈ B`: `topNode` of `v` in `wit1` AND `wit2` BOTH map to the SAME top trunk node `r₀ = Sum.inl ⟨t, 0⟩`!
          have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvB
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_sort
          have hidx_c : idx < B.card := by rwa [Finset.length_sort] at hidx
          obtain ⟨t, ht_in, ht_anc⟩ := htopB ⟨idx, hidx_c⟩
          have hmem_dec : ∀ i, v ∈ decodeBnd B (qB.2.alpha i) ↔ (⟨idx, by have := hqB.1; omega⟩ : Fin (W + 1)) ∈ qB.2.alpha i := by
            intro i; rw [mem_decodeBnd_iff]
            constructor
            · rintro ⟨x, hx, _, hx_eq⟩
              have hEq : x.1 = idx := (List.Nodup.getElem_inj_iff (Finset.sort_nodup B (· ≤ ·))).mp (hx_eq.trans hget.symm)
              exact (Fin.ext hEq : x = ⟨idx, by have := hqB.1; omega⟩) ▸ hx
            · intro hx; exact ⟨⟨idx, by have := hqB.1; omega⟩, hx, hidx, hget⟩
          let r₀ : V_join := Sum.inl ⟨t, ⟨0, hL_pos t⟩⟩
          have hr₀_mem : v ∈ bag_j r₀ :=
            (Finset.mem_inter.mp ((hbag_j_inter_B t ⟨0, hL_pos t⟩).symm ▸ (hmem_dec t).mpr ht_in)).1
          -- Show `wit1.D.topNode v = u1Of t 0` and `wit2.D.topNode v = u2Of t 0`!
          have hanc_q1_lift : ∀ a b, TB.Ancestor a b → (rootedTreeOfParent hm1 q₁.2.parent hpar1).Ancestor (e₁.symm a) (e₁.symm b) := by
            intro a b ⟨steps, hst⟩
            induction steps generalizing b with
            | zero => have hEq := Option.some.inj hst; subst hEq; exact (rootedTreeOfParent hm1 q₁.2.parent hpar1).ancestor_refl _
            | succ s ih =>
              rw [Function.iterate_succ_apply] at hst
              change (parentStep qB.2.parent)^[s] (qB.2.parent b) = some a at hst
              cases hp : qB.2.parent b with
              | none => rw [hp, parentStep_iterate_none] at hst; cases hst
              | some p =>
                rw [hp] at hst
                have hp1' : q₁.2.parent (e₁.symm b) = some (e₁.symm p) := by
                  have h := hp1 (e₁.symm b); simp only [Equiv.apply_symm_apply] at h; rw [hp] at h
                  cases hq : q₁.2.parent (e₁.symm b) with
                  | none => simp [hq] at h
                  | some p1 => simp only [hq, Option.map_some, Option.some.injEq] at h; rw [h, Equiv.symm_apply_apply]
                exact (rootedTreeOfParent hm1 q₁.2.parent hpar1).ancestor_trans (ih p hst)
                  ((rootedTreeOfParent hm1 q₁.2.parent hpar1).ancestor_of_parent hp1')
          have hanc_q2_lift : ∀ a b, TB.Ancestor a b → (rootedTreeOfParent hm2 q₂.2.parent hpar2).Ancestor (e₂.symm a) (e₂.symm b) := by
            intro a b ⟨steps, hst⟩
            induction steps generalizing b with
            | zero => have hEq := Option.some.inj hst; subst hEq; exact (rootedTreeOfParent hm2 q₂.2.parent hpar2).ancestor_refl _
            | succ s ih =>
              rw [Function.iterate_succ_apply] at hst
              change (parentStep qB.2.parent)^[s] (qB.2.parent b) = some a at hst
              cases hp : qB.2.parent b with
              | none => rw [hp, parentStep_iterate_none] at hst; cases hst
              | some p =>
                rw [hp] at hst
                have hp2' : q₂.2.parent (e₂.symm b) = some (e₂.symm p) := by
                  have h := hp2 (e₂.symm b); simp only [Equiv.apply_symm_apply] at h; rw [hp] at h
                  cases hq : q₂.2.parent (e₂.symm b) with
                  | none => simp [hq] at h
                  | some p2 => simp only [hq, Option.map_some, Option.some.injEq] at h; rw [h, Equiv.symm_apply_apply]
                exact (rootedTreeOfParent hm2 q₂.2.parent hpar2).ancestor_trans (ih p hst)
                  ((rootedTreeOfParent hm2 q₂.2.parent hpar2).ancestor_of_parent hp2')
          have htop1 : wit1.D.topNode wit1.hD (hB1 hvB) = u1Of t ⟨0, hL_pos t⟩ := by
            obtain ⟨i₁, hi₁⟩ := wit1.topNode_mem_trunk hq1_val hB_ne hvB
            obtain ⟨i, k, hk_eq⟩ := hex1 ⟨i₁, hi₁⟩
            have hv_i : v ∈ decodeBnd B (qB.2.alpha i) := by
              have h1' := wit1.hP_bag (e₁.symm i) _ (List.getElem_mem k.2)
              have h2' := ha1 (e₁.symm i); simp only [Equiv.apply_symm_apply] at h2'
              rw [← h2'] at h1'
              exact h1' ▸ Finset.mem_inter.mpr ⟨by change v ∈ wit1.D.bag (u1Of i k); rw [hk_eq]; exact wit1.D.topNode_mem_bag wit1.hD (hB1 hvB), hvB⟩
            have hanc_t_i : TB.Ancestor t i := ht_anc i ((hmem_dec i).mp hv_i)
            have hv_in_u1t : v ∈ wit1.D.bag (u1Of t ⟨0, hL_pos t⟩) := by
              have h1' := wit1.hP_bag (e₁.symm t) _ (List.getElem_mem (hL_pos t))
              have h2' := ha1 (e₁.symm t); simp only [Equiv.apply_symm_apply] at h2'
              rw [← h2'] at h1'
              exact (Finset.mem_inter.mp (h1'.symm ▸ (hmem_dec t).mpr ht_in)).1
            have hanc1 : wit1.D.tree.Ancestor (u1Of i k) (u1Of t ⟨0, hL_pos t⟩) :=
              hk_eq ▸ wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hB1 hvB) hv_in_u1t
            have hanc2 : wit1.D.tree.Ancestor (u1Of t ⟨0, hL_pos t⟩) (u1Of i k) := by
              have ha := wit1.ancestor_of_q_ancestor (hanc_q1_lift t i hanc_t_i)
              have hb := wit1.head_ancestor_getElem (e₁.symm i) k.2
              have hhd_t : (wit1.P (e₁.symm t)).head (wit1.hP_ne _) = u1Of t ⟨0, hL_pos t⟩ := List.head_eq_getElem_zero _
              rw [hhd_t] at ha; exact wit1.D.tree.ancestor_trans ha hb
            exact hk_eq.symm.trans (wit1.D.tree.ancestor_antisymm hanc1 hanc2)
          have htop2 : wit2.D.topNode wit2.hD (hB2 hvB) = u2Of t ⟨0, hL_pos t⟩ := by
            obtain ⟨i₂, hi₂⟩ := wit2.topNode_mem_trunk hq2_val hB_ne hvB
            obtain ⟨i, k, hk_eq⟩ := hex2 ⟨i₂, hi₂⟩
            have hv_i : v ∈ decodeBnd B (qB.2.alpha i) := by
              have h1' := wit2.hP_bag (e₂.symm i) _ (List.getElem_mem (by rw [hL_eq]; exact k.2))
              have h2' := ha2 (e₂.symm i); simp only [Equiv.apply_symm_apply] at h2'
              rw [← h2'] at h1'
              exact h1' ▸ Finset.mem_inter.mpr ⟨by change v ∈ wit2.D.bag (u2Of i k); rw [hk_eq]; exact wit2.D.topNode_mem_bag wit2.hD (hB2 hvB), hvB⟩
            have hanc_t_i : TB.Ancestor t i := ht_anc i ((hmem_dec i).mp hv_i)
            have hv_in_u2t : v ∈ wit2.D.bag (u2Of t ⟨0, hL_pos t⟩) := by
              have h1' := wit2.hP_bag (e₂.symm t) _ (List.getElem_mem (by rw [hL_eq]; exact hL_pos t))
              have h2' := ha2 (e₂.symm t); simp only [Equiv.apply_symm_apply] at h2'
              rw [← h2'] at h1'
              exact (Finset.mem_inter.mp (h1'.symm ▸ (hmem_dec t).mpr ht_in)).1
            have hanc1 : wit2.D.tree.Ancestor (u2Of i k) (u2Of t ⟨0, hL_pos t⟩) :=
              hk_eq ▸ wit2.D.topNode_ancestor_of_mem_bag wit2.hD (hB2 hvB) hv_in_u2t
            have hanc2 : wit2.D.tree.Ancestor (u2Of t ⟨0, hL_pos t⟩) (u2Of i k) := by
              have ha := wit2.ancestor_of_q_ancestor (hanc_q2_lift t i hanc_t_i)
              have hb := wit2.head_ancestor_getElem (e₂.symm i) (by rw [hL_eq i]; exact k.2)
              have hhd_t : (wit2.P (e₂.symm t)).head (wit2.hP_ne _) = u2Of t ⟨0, hL_pos t⟩ := List.head_eq_getElem_zero _
              rw [hhd_t] at ha; exact wit2.D.tree.ancestor_trans ha hb
            exact hk_eq.symm.trans (wit2.D.tree.ancestor_antisymm hanc1 hanc2)
          refine ⟨r₀, hr₀_mem, ?_, ?_⟩
          · rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩) hmem
            · have hv1 : v ∈ wit1.D.bag (u1Of i k) := by
                have hdec : v ∈ decodeBnd B (qB.2.alpha i) := hbag_j_inter_B i k ▸ Finset.mem_inter.mpr ⟨hmem, hvB⟩
                have h1' := wit1.hP_bag (e₁.symm i) _ (List.getElem_mem k.2)
                have h2' := ha1 (e₁.symm i); simp only [Equiv.apply_symm_apply] at h2'
                rw [← h2'] at h1'; exact (Finset.mem_inter.mp (h1'.symm ▸ hdec)).1
              have hanc := hanc_emb1 _ _ (htop1 ▸ wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hB1 hvB) hv1)
              simpa [r₀, hemb1_trunk] using hanc
            · have hanc := hanc_emb1 _ _ (htop1 ▸ wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hB1 hvB) hmem)
              have hemb_u : emb1 u = Sum.inr (Sum.inl ⟨u, hu⟩) := by
                have hnot : ¬ ∃ i₁, u ∈ wit1.P i₁ := by push_neg; exact hu
                simp [emb1, hnot]
              simpa [r₀, hemb1_trunk, hemb_u] using hanc
            · have hanc := hanc_emb2 _ _ (htop2 ▸ wit2.D.topNode_ancestor_of_mem_bag wit2.hD (hB2 hvB) hmem)
              have hemb_u : emb2 u = Sum.inr (Sum.inr ⟨u, hu⟩) := by
                have hnot : ¬ ∃ i₂, u ∈ wit2.P i₂ := by push_neg; exact hu
                simp [emb2, hnot]
              simpa [r₀, hemb2_trunk, hemb_u] using hanc
          · rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩) p hmem hne hp
            · have hv1 : v ∈ wit1.D.bag (u1Of i k) := by
                have hdec : v ∈ decodeBnd B (qB.2.alpha i) := hbag_j_inter_B i k ▸ Finset.mem_inter.mpr ⟨hmem, hvB⟩
                have h1' := wit1.hP_bag (e₁.symm i) _ (List.getElem_mem k.2)
                have h2' := ha1 (e₁.symm i); simp only [Equiv.apply_symm_apply] at h2'
                rw [← h2'] at h1'; exact (Finset.mem_inter.mp (h1'.symm ▸ hdec)).1
              have hp1' := hemb1_par (u1Of i k)
              rw [hemb1_trunk i k] at hp1'
              change par_j (Sum.inl ⟨i, k⟩) = some p at hp
              rw [hp] at hp1'
              cases hpu : wit1.D.tree.parent (u1Of i k) with
              | none => simp [hpu] at hp1'
              | some pu =>
                rw [hpu] at hp1'; simp only [Option.map_some, Option.some.injEq] at hp1'
                have hu_ne : u1Of i k ≠ wit1.D.topNode wit1.hD (hB1 hvB) := by
                  rw [htop1]; intro hEq; apply hne
                  have := congrArg emb1 hEq; rw [hemb1_trunk, hemb1_trunk] at this; exact this
                have hv_pu : v ∈ wit1.D.bag pu :=
                  wit1.D.mem_bag_of_ancestor_of_mem_bag wit1.hD (hB1 hvB)
                    (wit1.D.tree.ancestor_parent_of_ne (wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hB1 hvB) hv1) (Ne.symm hu_ne) hpu)
                    (wit1.D.tree.ancestor_of_parent hpu) hv1
                rw [hp1']
                by_cases hex : ∃ i₁, pu ∈ wit1.P i₁
                · obtain ⟨ip, kp, rfl⟩ := hex1 hex; rw [hemb1_trunk]; exact Finset.mem_union_left _ hv_pu
                · simp only [emb1, hex, ↓reduceDIte, bag_j]; exact hv_pu
            · change par_j (Sum.inr (Sum.inl ⟨u, hu⟩)) = some p at hp
              dsimp only [par_j] at hp
              cases hpu : wit1.D.tree.parent u with
              | none => rw [hpu] at hp; cases hp
              | some pu =>
                rw [hpu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                have hu_ne : u ≠ wit1.D.topNode wit1.hD (hB1 hvB) := by
                  rw [htop1]; intro hEq; exact hu (e₁.symm t) (hEq ▸ List.getElem_mem (hL_pos t))
                have hv_pu : v ∈ wit1.D.bag pu :=
                  wit1.D.mem_bag_of_ancestor_of_mem_bag wit1.hD (hB1 hvB)
                    (wit1.D.tree.ancestor_parent_of_ne (wit1.D.topNode_ancestor_of_mem_bag wit1.hD (hB1 hvB) hmem) (Ne.symm hu_ne) hpu)
                    (wit1.D.tree.ancestor_of_parent hpu) hmem
                by_cases hex : ∃ i₁, pu ∈ wit1.P i₁
                · obtain ⟨ip, kp, rfl⟩ := hex1 hex; rw [hemb1_trunk]; exact Finset.mem_union_left _ hv_pu
                · simp only [emb1, hex, ↓reduceDIte, bag_j]; exact hv_pu
            · change par_j (Sum.inr (Sum.inr ⟨u, hu⟩)) = some p at hp
              dsimp only [par_j] at hp
              cases hpu : wit2.D.tree.parent u with
              | none => rw [hpu] at hp; cases hp
              | some pu =>
                rw [hpu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                have hu_ne : u ≠ wit2.D.topNode wit2.hD (hB2 hvB) := by
                  rw [htop2]; intro hEq; exact hu (e₂.symm t) (hEq ▸ List.getElem_mem _)
                have hv_pu : v ∈ wit2.D.bag pu :=
                  wit2.D.mem_bag_of_ancestor_of_mem_bag wit2.hD (hB2 hvB)
                    (wit2.D.tree.ancestor_parent_of_ne (wit2.D.topNode_ancestor_of_mem_bag wit2.hD (hB2 hvB) hmem) (Ne.symm hu_ne) hpu)
                    (wit2.D.tree.ancestor_of_parent hpu) hmem
                by_cases hex : ∃ i₂, pu ∈ wit2.P i₂
                · obtain ⟨ip, kp, rfl⟩ := hex2 hex; rw [hemb2_trunk]; exact Finset.mem_union_right _ hv_pu
                · simp only [emb2, hex, ↓reduceDIte, bag_j]; exact hv_pu
        · -- `v ∉ B`: either `v ∈ V₁ \ V₂` (only in `emb1`!) or `v ∈ V₂ \ V₁` (only in `emb2`!).
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · have hv_not2 : v ∉ V₂ := fun h2' => hvB (hinter ▸ Finset.mem_inter.mpr ⟨hv1, h2'⟩)
            have hbag1_iff : ∀ x : V_join, v ∈ bag_j x ↔ ∃ u, x = emb1 u ∧ v ∈ wit1.D.bag u := by
              rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩)
              · constructor
                · intro h
                  refine ⟨u1Of i k, (hemb1_trunk i k).symm, ?_⟩
                  exact (Finset.mem_union.mp h).resolve_right (fun h2' => hv_not2 (wit2.hD.1 _ h2'))
                · rintro ⟨u, hEq, hu⟩
                  have hu_eq : u = u1Of i k := by
                    by_cases hex : ∃ i₁, u ∈ wit1.P i₁
                    · obtain ⟨i', k', rfl⟩ := hex1 hex
                      rw [hemb1_trunk] at hEq; cases hEq; rfl
                    · simp only [emb1, hex, ↓reduceDIte] at hEq; cases hEq
                  subst hu_eq; exact Finset.mem_union_left _ hu
              · constructor
                · intro h
                  have hnot : ¬ ∃ i₁, u ∈ wit1.P i₁ := by push_neg; exact hu
                  exact ⟨u, by simp [emb1, hnot], h⟩
                · rintro ⟨u', hEq, hu'⟩
                  by_cases hex : ∃ i₁, u' ∈ wit1.P i₁
                  · obtain ⟨i', k', rfl⟩ := hex1 hex; rw [hemb1_trunk] at hEq; cases hEq
                  · simp only [emb1, hex, ↓reduceDIte] at hEq; cases hEq; exact hu'
              · constructor
                · intro h; exact absurd (wit2.hD.1 u h) hv_not2
                · rintro ⟨u', hEq, _⟩
                  by_cases hex : ∃ i₁, u' ∈ wit1.P i₁
                  · obtain ⟨i', k', rfl⟩ := hex1 hex; rw [hemb1_trunk] at hEq; cases hEq
                  · simp only [emb1, hex, ↓reduceDIte] at hEq; cases hEq
            let r₀ := wit1.D.topNode wit1.hD hv1
            refine ⟨emb1 r₀, (hbag1_iff _).mpr ⟨r₀, rfl, wit1.D.topNode_mem_bag wit1.hD hv1⟩, ?_, ?_⟩
            · intro x hx
              obtain ⟨u, rfl, hu⟩ := (hbag1_iff x).mp hx
              exact hanc_emb1 r₀ u (wit1.D.topNode_ancestor_of_mem_bag wit1.hD hv1 hu)
            · intro x p hx hne hp
              obtain ⟨u, rfl, hu⟩ := (hbag1_iff x).mp hx
              have hu_ne : u ≠ r₀ := fun h => hne (congrArg emb1 h)
              change par_j (emb1 u) = some p at hp
              rw [hemb1_par u] at hp
              cases hpu : wit1.D.tree.parent u with
              | none => rw [hpu] at hp; cases hp
              | some pu =>
                rw [hpu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                exact (hbag1_iff _).mpr ⟨pu, rfl,
                  wit1.D.mem_bag_of_ancestor_of_mem_bag wit1.hD hv1
                    (wit1.D.tree.ancestor_parent_of_ne (wit1.D.topNode_ancestor_of_mem_bag wit1.hD hv1 hu) (Ne.symm hu_ne) hpu)
                    (wit1.D.tree.ancestor_of_parent hpu) hu⟩
          · have hv_not1 : v ∉ V₁ := fun h1' => hvB (hinter ▸ Finset.mem_inter.mpr ⟨h1', hv2⟩)
            have hbag2_iff : ∀ x : V_join, v ∈ bag_j x ↔ ∃ u, x = emb2 u ∧ v ∈ wit2.D.bag u := by
              rintro (⟨i, k⟩ | ⟨u, hu⟩ | ⟨u, hu⟩)
              · constructor
                · intro h
                  refine ⟨u2Of i k, (hemb2_trunk i k).symm, ?_⟩
                  exact (Finset.mem_union.mp h).resolve_left (fun h1' => hv_not1 (wit1.hD.1 _ h1'))
                · rintro ⟨u, hEq, hu⟩
                  have hu_eq : u = u2Of i k := by
                    by_cases hex : ∃ i₂, u ∈ wit2.P i₂
                    · obtain ⟨i', k', rfl⟩ := hex2 hex
                      rw [hemb2_trunk] at hEq; cases hEq; rfl
                    · simp only [emb2, hex, ↓reduceDIte] at hEq; cases hEq
                  subst hu_eq; exact Finset.mem_union_right _ hu
              · constructor
                · intro h; exact absurd (wit1.hD.1 u h) hv_not1
                · rintro ⟨u', hEq, _⟩
                  by_cases hex : ∃ i₂, u' ∈ wit2.P i₂
                  · obtain ⟨i', k', rfl⟩ := hex2 hex; rw [hemb2_trunk] at hEq; cases hEq
                  · simp only [emb2, hex, ↓reduceDIte] at hEq; cases hEq
              · constructor
                · intro h
                  have hnot : ¬ ∃ i₂, u ∈ wit2.P i₂ := by push_neg; exact hu
                  exact ⟨u, by simp [emb2, hnot], h⟩
                · rintro ⟨u', hEq, hu'⟩
                  by_cases hex : ∃ i₂, u' ∈ wit2.P i₂
                  · obtain ⟨i', k', rfl⟩ := hex2 hex; rw [hemb2_trunk] at hEq; cases hEq
                  · simp only [emb2, hex, ↓reduceDIte] at hEq; cases hEq; exact hu'
            let r₀ := wit2.D.topNode wit2.hD hv2
            refine ⟨emb2 r₀, (hbag2_iff _).mpr ⟨r₀, rfl, wit2.D.topNode_mem_bag wit2.hD hv2⟩, ?_, ?_⟩
            · intro x hx
              obtain ⟨u, rfl, hu⟩ := (hbag2_iff x).mp hx
              exact hanc_emb2 r₀ u (wit2.D.topNode_ancestor_of_mem_bag wit2.hD hv2 hu)
            · intro x p hx hne hp
              obtain ⟨u, rfl, hu⟩ := (hbag2_iff x).mp hx
              have hu_ne : u ≠ r₀ := fun h => hne (congrArg emb2 h)
              change par_j (emb2 u) = some p at hp
              rw [hemb2_par u] at hp
              cases hpu : wit2.D.tree.parent u with
              | none => rw [hpu] at hp; cases hp
              | some pu =>
                rw [hpu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                exact (hbag2_iff _).mpr ⟨pu, rfl,
                  wit2.D.mem_bag_of_ancestor_of_mem_bag wit2.hD hv2
                    (wit2.D.tree.ancestor_parent_of_ne (wit2.D.topNode_ancestor_of_mem_bag wit2.hD hv2 hu) (Ne.symm hu_ne) hpu)
                    (wit2.D.tree.ancestor_of_parent hpu) hu⟩
    -- Transport `D_j` and `P_j` to `Fin (Fintype.card V_join)`!
    let e := Fintype.equivFin V_join
    unfold Realizes; simp only [hB0, ↓reduceIte]
    refine ⟨hqB, ⟨{
      n := Fintype.card V_join
      D := D_j.reindex e
      hD := D_j.reindex_isRootedTD hD_j e
      hw := D_j.reindex_widthAtMost hw_j e
      P := fun i => (P_j i).map e
      hP_ne := fun i => by
        simp only [P_j, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
        exact Nat.ne_of_gt (hL_pos i)
      hP_chain := fun i k hk => by
        simp only [P_j, List.length_map, List.length_finRange] at hk
        simp only [P_j, List.getElem_map, List.getElem_finRange, RootedTD.reindex,
          Equiv.symm_apply_apply]
        change (par_j (Sum.inl ⟨i, ⟨k + 1, hk⟩⟩)).map e = some (e (Sum.inl ⟨i, ⟨k, by omega⟩⟩))
        simp [par_j]
      hP_root := fun _ => by
        simp [P_j, List.head_map, List.head_eq_getElem_zero, RootedTD.reindex, D_j, T_j,
          rootedTreeOfRank, root_j]
      hP_par := fun i p hp => by
        simp only [P_j, List.head_map, List.getLast_map, List.head_eq_getElem_zero, List.getLast_eq_getElem,
          List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
          RootedTD.reindex, Equiv.symm_apply_apply]
        change (par_j (Sum.inl ⟨i, ⟨0, hL_pos i⟩⟩)).map e = some (e (Sum.inl ⟨p, ⟨L p - 1, _⟩⟩))
        simp [par_j, hp]
      hP_disj := fun i₁ i₂ hne u h1' h2' => by
        obtain ⟨x₁, hx1, rfl⟩ := List.mem_map.mp h1'
        obtain ⟨x₂, hx2, hEq⟩ := List.mem_map.mp h2'
        have hxEq := e.injective hEq.symm; subst hxEq
        obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨k₂, _, hEq'⟩ := List.mem_map.mp hx2
        cases hEq'; exact hne rfl
      hP_bag := fun i u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        simpa [RootedTD.reindex, D_j] using hbag_j_inter_B i k
      hP_ext := fun i => by
        have hmap : ((P_j i).map e).map (fun u => ((D_j.reindex e).bag u \ B).card) =
            (P_j i).map (fun x => (bag_j x \ B).card) := by
          rw [List.map_map]; apply List.map_congr_left; intro x _; simp [RootedTD.reindex, D_j]
        rw [hmap, hP_j_cost i, hP1_cost (e₁.symm i), hP2_cost (e₂.symm i)]
        have := (halign i).choose_spec.choose_spec.2.2.2.2.2.2
        simpa [mult1, mult2] using this }⟩⟩

/-- **Soundness 6 (Multi-vertex Forget, `addCost = true`, `[BK96, §5]`):**
given `Realizes G VG B qB` and `X ⊆ B`, `projectChar w W true qB B X` is realized for `(G, VG, X)`! -/
theorem project_sound_forget {w W : ℕ} {G : SimpleGraph ℕ} {VG B X : Finset ℕ}
    (hB_sub : B ⊆ VG) (hX_B : X ⊆ B)
    {qB : BKState w W} (hqB : qB.IsValid B.card)
    (hreal : Realizes w W G VG B hB_sub qB) :
    Realizes w W G VG X (Finset.Subset.trans hX_B hB_sub) (projectChar w W true qB B X hX_B hqB) := by
  classical
  by_cases hX0 : X = ∅
  · unfold Realizes
    simp only [hX0, ↓reduceIte]
    have hnot : ¬ X.Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hX0
    have hproj : projectChar w W true qB B X hX_B hqB = emptyBKState w W := by
      simp [projectChar, hnot]
    have h0 : (projectChar w W true qB B X hX_B hqB).1.1 = 0 := by rw [hproj]; rfl
    exact ⟨by subst hX0; exact h0, realizes_treewidthAtMost hreal⟩
  · have hX_ne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
    have hB_ne : B.Nonempty := hX_ne.mono hX_B
    have hB0 : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hB_ne
    have hB_ne0 : B.card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
    have hqB2 := hqB.2; simp only [hB_ne0, ↓reduceDIte] at hqB2
    obtain ⟨hmB, hparB, hnodeB, _, _⟩ := hqB2
    unfold Realizes at hreal ⊢
    simp only [hB0, ↓reduceIte] at hreal
    simp only [hX0, ↓reduceIte]
    obtain ⟨_, ⟨wit⟩⟩ := hreal
    -- Identify `Lq := stateTrunkData qB hX_B hX_ne hqB` and `qX := projectChar ... = Lq.compress ...`!
    let Lq := stateTrunkData qB hX_B hX_ne hqB
    have hX_le : Lq.X.card ≤ W + 1 := le_trans (Finset.card_le_card hX_B) hqB.1
    let cForget : Fin qB.1.1 → List ℕ :=
      fun j => (qB.2.seq j).1.map (· + (decodeBnd B (qB.2.alpha j) \ X).card)
    have hqX_def : ∃ hc_ne hc_bd, projectChar w W true qB B X hX_B hqB = Lq.compress hX_le cForget hc_ne hc_bd := by
      refine ⟨fun j _ h => (hnodeB j).2.1 (List.map_eq_nil_iff.mp h), ?_, ?_⟩
      · intro j _ c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hbd := (hnodeB j).2.2 c₀ hc₀
        have hcard := card_decodeBnd (X := B) (hnodeB j).1
        have hsplit := Finset.card_inter_add_card_sdiff (decodeBnd B (qB.2.alpha j)) X
        change (decodeBnd B (qB.2.alpha j) ∩ X).card + (c₀ + (decodeBnd B (qB.2.alpha j) \ X).card) ≤ w + 1
        omega
      · unfold projectChar; simp only [hX_ne, ↓reduceDIte]; rfl
    obtain ⟨hc_ne, hc_bd, hqX_eq⟩ := hqX_def
    refine ⟨projectChar_isValid w W true qB B X hX_B hqB, ?_⟩
    rw [hqX_eq]
    -- Re-root `wit.D.tree` at `r_new := (wit.P Lq.trunkRoot).head _`!
    let r_new : Fin wit.n := (wit.P Lq.trunkRoot).head (wit.hP_ne Lq.trunkRoot)
    let T_new : RootedTree (Fin wit.n) :=
      rootedTreeOfIsTree wit.D.tree.toSimpleGraph wit.D.tree.toSimpleGraph_isTree r_new
    let D_new : RootedTD (Fin wit.n) := ⟨T_new, wit.D.bag⟩
    have hT_graph : T_new.toSimpleGraph = wit.D.tree.toSimpleGraph :=
      rootedTreeOfIsTree_toSimpleGraph wit.D.tree.toSimpleGraph wit.D.tree.toSimpleGraph_isTree r_new
    have hD_new : D_new.IsRootedTD G VG := by
      refine ⟨wit.hD.1, wit.hD.2.1, wit.hD.2.2.1, fun v hv => ?_⟩
      change (T_new.toSimpleGraph.induce {u | v ∈ wit.D.bag u}).Connected
      rw [hT_graph]
      exact wit.hD.2.2.2 v hv
    -- Every node `u ∈ wit.P j` with `j ∈ Lq.trunkNodes` is a descendant of `r_new` in `wit.D.tree`!
    have hanc_r_new : ∀ {j : Fin qB.1.1}, j ∈ Lq.trunkNodes → ∀ u ∈ wit.P j, wit.D.tree.Ancestor r_new u := by
      intro j hj u hu
      have h1 := wit.ancestor_of_q_ancestor (hm := hmB) (hpar := hparB) (Lq.mem_trunkNodes_iff.mp hj).1
      exact wit.D.tree.ancestor_trans h1 (wit.head_ancestor_mem hu)
    -- Helper: `T_new.parent u = wit.D.tree.parent u` whenever `u ∈ wit.P j`, `j ∈ Lq.trunkNodes`, `u ≠ r_new`!
    have hpar_eq : ∀ {j : Fin qB.1.1}, j ∈ Lq.trunkNodes → ∀ {u p : Fin wit.n},
        u ∈ wit.P j → u ≠ r_new → wit.D.tree.parent u = some p → T_new.parent u = some p :=
      fun {_} hj {u _} hu hne hp => rootedTreeOfIsTree_parent_of_ancestor wit.D.tree r_new (hanc_r_new hj u hu) hp hne
    -- Define `P_new i := (Lq.segPath (Lq.headEquiv.symm i).1).flatMap wit.P`!
    dsimp only [LabeledTrunkData.compress]
    let P_new : Fin Lq.segHeads.card → List (Fin wit.n) :=
      fun i => (Lq.segPath (Lq.headEquiv.symm i).1).flatMap wit.P
    have hP_new_ne : ∀ i, P_new i ≠ [] := fun i =>
      flatMap_ne_nil_of_forall (Lq.segPath_ne_nil (Lq.headEquiv.symm i).2) (fun j _ => wit.hP_ne j)
    refine ⟨{
      n := wit.n
      D := D_new
      hD := hD_new
      hw := wit.hw
      P := P_new
      hP_ne := hP_new_ne
      hP_chain := fun i k hk => by
        apply flatMap_adj_chain (fun a b => T_new.parent a = some b)
          (fun j _ => wit.hP_ne j)
          (fun j hjP m hm => by
            have hjK := (Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 hjP).1
            have hch := wit.hP_chain j m hm
            have hne_r : (wit.P j)[m + 1]'hm ≠ r_new := by
              intro hEq
              have hd1 := wit.D.tree.depth_le_of_ancestor (hanc_r_new hjK ((wit.P j)[m]'(by omega)) (List.getElem_mem (by omega)))
              have hd2 := wit.D.tree.depth_eq_succ_of_parent hch
              rw [hEq] at hd2; omega
            exact hpar_eq hjK (List.getElem_mem hm) hne_r hch)
          (fun idx hidx => by
            set j1 := (Lq.segPath (Lq.headEquiv.symm i).1)[idx + 1]'hidx
            set j0 := (Lq.segPath (Lq.headEquiv.symm i).1)[idx]'(by omega)
            have hj1K := (Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 (List.getElem_mem hidx)).1
            have hj0K := (Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 (List.getElem_mem (show idx < (Lq.segPath (Lq.headEquiv.symm i).1).length from by omega))).1
            have hqp : qB.2.parent j1 = some j0 := Lq.segPath_parent (Lq.headEquiv.symm i).2 hidx
            have hpar_old := wit.hP_par j1 j0 hqp
            have hne_r : (wit.P j1).head (wit.hP_ne j1) ≠ r_new := by
              intro hEq
              have hd1 := wit.D.tree.depth_le_of_ancestor (hanc_r_new hj0K _ (List.getLast_mem (wit.hP_ne j0)))
              have hd2 := wit.D.tree.depth_eq_succ_of_parent hpar_old
              rw [hEq] at hd2; omega
            exact hpar_eq hj1K (List.head_mem (wit.hP_ne j1)) hne_r hpar_old)
          k hk
      hP_root := fun hm' => by
        dsimp only [P_new]
        rw [flatMap_head (Lq.segPath_ne_nil (Lq.headEquiv.symm ⟨0, hm'⟩).2) (fun j _ => wit.hP_ne j),
          Lq.segPath_head (Lq.headEquiv.symm ⟨0, hm'⟩).2]
        have h0 : (Lq.headEquiv.symm ⟨0, hm'⟩).1 = Lq.trunkRoot := by
          have : Lq.headEquiv.symm ⟨0, hm'⟩ = ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩ := by
            apply Lq.headEquiv.injective; rw [Equiv.apply_symm_apply]; exact Lq.headEquiv_root.symm
          exact congrArg Subtype.val this
        simp only [h0]; rfl
      hP_par := fun i p hp => by
        dsimp only [P_new]
        rw [flatMap_head (Lq.segPath_ne_nil (Lq.headEquiv.symm i).2) (fun j _ => wit.hP_ne j),
          flatMap_getLast (Lq.segPath_ne_nil (Lq.headEquiv.symm p).2) (fun j _ => wit.hP_ne j),
          Lq.segPath_head (Lq.headEquiv.symm i).2]
        let hi := Lq.headEquiv.symm i
        let hp_h := Lq.headEquiv.symm p
        have hhi_ne_r : hi.1 ≠ Lq.trunkRoot := by
          intro hr
          have : hi = ⟨Lq.trunkRoot, Lq.trunkRoot_mem_segHeads⟩ := Subtype.ext hr
          change (Lq.headParent hi).map Lq.headEquiv = some p at hp
          rw [this, Lq.headParent_root] at hp; cases hp
        cases hqp : qB.2.parent hi.1 with
        | none =>
          exact absurd hqp (Lq.parent_ne_none_of_mem_trunkNodes (Lq.mem_segHeads_iff.mp hi.2).1 hhi_ne_r)
        | some pj =>
          have hhp : Lq.headParent hi = some ⟨Lq.segHead pj, (Lq.segHead_spec (Lq.parent_mem_trunkNodes (Lq.mem_segHeads_iff.mp hi.2).1 hhi_ne_r hqp)).1⟩ :=
            Lq.headParent_eq_some hhi_ne_r hqp
          change (Lq.headParent hi).map Lq.headEquiv = some p at hp
          rw [hhp, Option.map_some] at hp
          have hp_eq := Option.some.inj hp
          have hsh_eq : Lq.segHead pj = hp_h.1 := by
            have := congrArg (fun z => (Lq.headEquiv.symm z).1) hp_eq
            simpa [hp_h] using this
          have hpj_last : pj = (Lq.segPath hp_h.1).getLast (Lq.segPath_ne_nil hp_h.2) := by
            have h1 := Lq.parent_eq_segPath_getLast hi.2 hhi_ne_r hqp
            simpa [hsh_eq] using h1
          have hpar_old := wit.hP_par hi.1 pj hqp
          have hpjK := Lq.parent_mem_trunkNodes (Lq.mem_segHeads_iff.mp hi.2).1 hhi_ne_r hqp
          have hne_r : (wit.P hi.1).head (wit.hP_ne hi.1) ≠ r_new := by
            intro hEq
            have hd1 := wit.D.tree.depth_le_of_ancestor (hanc_r_new hpjK _ (List.getLast_mem (wit.hP_ne pj)))
            have hd2 := wit.D.tree.depth_eq_succ_of_parent hpar_old
            rw [hEq] at hd2; omega
          have hres := hpar_eq (Lq.mem_segHeads_iff.mp hi.2).1 (List.head_mem (wit.hP_ne hi.1)) hne_r hpar_old
          simpa [hpj_last] using hres
      hP_disj := fun i₁ i₂ hne u hu1 hu2 => by
        obtain ⟨j₁, hj1, hu1'⟩ := List.mem_flatMap.mp hu1
        obtain ⟨j₂, hj2, hu2'⟩ := List.mem_flatMap.mp hu2
        have hj_ne : j₁ ≠ j₂ := fun hEq => by
          subst hEq
          have hne_h : (Lq.headEquiv.symm i₁).1 ≠ (Lq.headEquiv.symm i₂).1 :=
            fun h => hne (Lq.headEquiv.symm.injective (Subtype.ext h))
          exact Lq.segPath_disjoint (Lq.headEquiv.symm i₁).2 (Lq.headEquiv.symm i₂).2 hne_h hj1 hj2
        exact wit.hP_disj j₁ j₂ hj_ne u hu1' hu2'
      hP_bag := fun i u hu => by
        obtain ⟨j, hjP, huP⟩ := List.mem_flatMap.mp hu
        have hspec := Lq.segPath_mem_spec (Lq.headEquiv.symm i).2 hjP
        have hbag_B := wit.hP_bag j u huP
        change wit.D.bag u ∩ X = decodeBnd X (encodeBnd X (Lq.α (Lq.headEquiv.symm i).1))
        have hX_le' : X.card ≤ W + 1 := hX_le
        rw [decodeBnd_encodeBnd hX_le' (Lq.hα_sub _), ← hspec.2.2]
        change wit.D.bag u ∩ X = decodeBnd B (qB.2.alpha j) ∩ X
        rw [← hbag_B, Finset.inter_assoc, Finset.inter_eq_right.mpr hX_B]
      hP_ext := fun i => by
        let hi := Lq.headEquiv.symm i
        change ExtLe (((Lq.segPath hi.1).flatMap wit.P).map fun u => (wit.D.bag u \ X).card)
          (typicalSeq ((Lq.segPath hi.1).flatMap cForget))
        rw [List.map_flatMap]
        have h1 : ExtLe ((Lq.segPath hi.1).flatMap fun j => (wit.P j).map fun u => (wit.D.bag u \ X).card)
            ((Lq.segPath hi.1).flatMap cForget) := by
          apply extLe_flatMap
          intro j _
          have hstep : (wit.P j).map (fun u => (wit.D.bag u \ X).card) =
              ((wit.P j).map fun u => (wit.D.bag u \ B).card).map (· + (decodeBnd B (qB.2.alpha j) \ X).card) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro u hu
            have hbag_B := wit.hP_bag j u hu
            have hdisj : Disjoint (wit.D.bag u \ B) ((wit.D.bag u ∩ B) \ X) := by
              rw [Finset.disjoint_left]; intro v h1' h2'
              exact (Finset.mem_sdiff.mp h1').2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2').1).2
            have hunion : wit.D.bag u \ X = (wit.D.bag u \ B) ∪ ((wit.D.bag u ∩ B) \ X) := by
              ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
              by_cases hvB : v ∈ B <;> tauto
            have hcard : (wit.D.bag u \ X).card = (wit.D.bag u \ B).card + ((wit.D.bag u ∩ B) \ X).card := by
              rw [hunion, Finset.card_union_of_disjoint hdisj]
            simpa [hbag_B] using hcard
          rw [hstep]
          exact extLe_map_add _ (wit.hP_ext j)
        exact extLe_trans h1 (typicalReduces_extLe_both (typicalSeq_spec _).1).1 }⟩

end SoundnessLemmas

/-! ## Section 5: The Bodlaender–Kloks Automaton (`bkAutomaton`, `[Dyn2023, Lemma A.3]`) -/

section BKAutomatonDef

/-- Edge-coverage predicate on a boundary bag `B`: every edge `s(u, v) ∈ J` (`u ≠ v`, `u, v ∈ B`)
is contained in `decodeBnd B (qB.2.alpha i)` for some trunk node `i` of `qB`. -/
def BKEdgesCovered {w W : ℕ} (B : Finset ℕ) (J : Finset (Sym2 ℕ)) (qB : BKState w W) : Prop :=
  ∀ u v : ℕ, s(u, v) ∈ J → u ≠ v → u ∈ B → v ∈ B →
    ∃ i : Fin qB.1.1, u ∈ decodeBnd B (qB.2.alpha i) ∧ v ∈ decodeBnd B (qB.2.alpha i)

/-- **The Bodlaender–Kloks nondeterministic tree decomposition automaton `bkAutomaton w W`**
(`[BK96, §5]`, `[Dyn2023, Appendix A.2, Lemma A.3]`):
decides whether a boundaried graph `(G, VG, ∅)` given by a binary width-`≤ W` boundaried tree
decomposition has treewidth at most `w`, over the finite computable state space `BKState w W`. -/
noncomputable def bkAutomaton (w W : ℕ) : NondetTDAutomaton W (BKState w W) where
  accept q := q = emptyBKState w W
  init BG q :=
    ∃ (hX : BG.bnd ⊆ BG.verts) (qB : BKState w W) (hqB : qB.IsValid BG.verts.card),
      (∀ u ∈ BG.verts, ∀ v ∈ BG.verts, BG.G.Adj u v →
        ∃ i : Fin qB.1.1, u ∈ decodeBnd BG.verts (qB.2.alpha i) ∧ v ∈ decodeBnd BG.verts (qB.2.alpha i)) ∧
      q = projectChar w W true qB BG.verts BG.bnd hX hqB
  trans B X Y Z J q₁ oq₂ q :=
    match oq₂ with
    | none =>
      ∃ (hX : X ⊆ B) (hY : Y ⊆ B) (qB : BKState w W) (hqB : qB.IsValid B.card),
        BKEdgesCovered B J qB ∧
        BKCharLe q₁ (projectChar w W false qB B Y hY hqB) ∧
        q = projectChar w W true qB B X hX hqB
    | some q₂ =>
      ∃ (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
        (qyB qzB qB : BKState w W)
        (hqyB : qyB.IsValid B.card) (hqzB : qzB.IsValid B.card) (hqB : qB.IsValid B.card),
        BKEdgesCovered B J qB ∧
        BKCharLe q₁ (projectChar w W false qyB B Y hY hqyB) ∧
        BKCharLe q₂ (projectChar w W false qzB B Z hZ hqzB) ∧
        BKJoin w W qyB qzB qB ∧
        q = projectChar w W true qB B X hX hqB

/-- Symmetry of `bkAutomaton w W` in its two children (`bkJoin_symm`). -/
theorem bkAutomaton_isSymmetric (w W : ℕ) : (bkAutomaton w W).IsSymmetric := by
  intro B X Y Z J q₁ q₂ q
  constructor
  · rintro ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov, hle1, hle2, hjoin, rfl⟩
    exact ⟨hX, hZ, hY, qzB, qyB, qB, hqzB, hqyB, hqB, hcov, hle2, hle1, bkJoin_symm hjoin, rfl⟩
  · rintro ⟨hX, hZ, hY, qzB, qyB, qB, hqzB, hqyB, hqB, hcov, hle2, hle1, hjoin, rfl⟩
    exact ⟨hX, hY, hZ, qyB, qzB, qB, hqyB, hqzB, hqB, hcov, hle1, hle2, bkJoin_symm hjoin, rfl⟩

/-- **Deterministic Bodlaender–Kloks tree decomposition automaton `bkAutomatonDet w W`**
(`[Dyn2023, Lemma A.3]`): powerset determinization of `bkAutomaton w W` over the finite computable
state space `Finset (BKState w W)`. -/
noncomputable def bkAutomatonDet (w W : ℕ) : DetTDAutomaton W (Finset (BKState w W)) :=
  (bkAutomaton w W).determinize

theorem bkAutomatonDet_isSymmetric (w W : ℕ) : (bkAutomatonDet w W).IsSymmetric :=
  (bkAutomaton w W).determinize_isSymmetric

end BKAutomatonDef

/-! ## Section 6: Boundaried-TD Decomposition Helpers and Proof of `[Dyn2023, Lemma A.3]` -/

section LemmaA3Proof

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: in a boundaried TD, `bAdhesion y = (inducedBG y).verts ∩ bag x` whenever `y ∈ children x`. -/
private lemma bAdhesion_child_eq_inter {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {x y : V} (hy : y ∈ BT.tree.children x) :
    BT.bAdhesion y = (BT.inducedBG hBT y).verts ∩ BT.bag x := by
  have hpar : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
  have h1 : BT.bAdhesion y = BT.bag y ∩ BT.bag x := by
    simp [BoundariedTD.bAdhesion, hpar]
  rw [h1]
  ext v
  simp only [Finset.mem_inter, BoundariedTD.inducedBG]
  constructor
  · rintro ⟨hvy, hvx⟩
    exact ⟨(BT.mem_bags_iff).mpr ⟨y, BT.tree.self_mem_subtree y, hvy⟩, hvx⟩
  · rintro ⟨hvsub, hvx⟩
    obtain ⟨w, hw, hvw⟩ := (BT.mem_bags_iff).mp hvsub
    have hD := hBT.1.1
    have hvVG : v ∈ BG.verts := hD.1 x hvx
    have hanc_top_x := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvx
    have hanc_top_w := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvw
    have hxy : BT.tree.Ancestor x y := BT.tree.ancestor_of_parent hpar
    have hyw : BT.tree.Ancestor y w := (BT.tree.mem_subtree_iff).mp hw
    have htop_y : BT.tree.Ancestor (BT.toRootedTD.topNode hD hvVG) y :=
      BT.tree.ancestor_trans hanc_top_x hxy
    exact ⟨BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG htop_y hyw hvw, hvx⟩

/-- Helper: for two distinct children `y, z` of `x`, `(inducedBG y).verts ∩ (inducedBG z).verts ⊆ bag x`. -/
private lemma inducedBG_children_inter_subset_bag {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {x y z : V} (hne : y ≠ z)
    (hy : y ∈ BT.tree.children x) (hz : z ∈ BT.tree.children x) :
    (BT.inducedBG hBT y).verts ∩ (BT.inducedBG hBT z).verts ⊆ BT.bag x := by
  intro v hv
  obtain ⟨hvy, hvz⟩ := Finset.mem_inter.mp hv
  obtain ⟨wy, hwy, hvwy⟩ := (BT.mem_bags_iff).mp hvy
  obtain ⟨wz, hwz, hvwz⟩ := (BT.mem_bags_iff).mp hvz
  have hD := hBT.1.1
  have hvVG : v ∈ BG.verts := hD.1 wy hvwy
  have hpy := (BT.tree.mem_children_iff).mp hy
  have hpz := (BT.tree.mem_children_iff).mp hz
  have htop_wy := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvwy
  have htop_wz := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvwz
  have hxwy : BT.tree.Ancestor x wy := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpy) ((BT.tree.mem_subtree_iff).mp hwy)
  have hxwz : BT.tree.Ancestor x wz := BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpz) ((BT.tree.mem_subtree_iff).mp hwz)
  -- `topNode v` is an ancestor of BOTH `wy` (in `subtree y`) and `wz` (in `subtree z`), so it must be an ancestor of `x`!
  have htop_x : BT.tree.Ancestor (BT.toRootedTD.topNode hD hvVG) x := by
    rcases BT.tree.ancestor_total htop_wy hxwy with h | h
    · exact h
    · by_cases htx : BT.toRootedTD.topNode hD hvVG = x
      · rw [htx]; exact BT.tree.ancestor_refl x
      · exfalso
        have htop_y : BT.tree.Ancestor y (BT.toRootedTD.topNode hD hvVG) := by
          rcases BT.tree.ancestor_total htop_wy (BT.tree.mem_subtree_iff.mp hwy) with ha | hb
          · have h1 := BT.tree.depth_le_of_ancestor h
            have h2 := BT.tree.depth_le_of_ancestor ha
            have h3 := BT.tree.depth_eq_succ_of_parent hpy
            by_cases hdeq : BT.tree.depth x = BT.tree.depth (BT.toRootedTD.topNode hD hvVG)
            · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq h hdeq).symm htx
            · have hy_eq : BT.toRootedTD.topNode hD hvVG = y :=
                BT.tree.eq_of_ancestor_of_depth_eq ha (by omega)
              rw [hy_eq]; exact BT.tree.ancestor_refl y
          · exact hb
        have htop_z : BT.tree.Ancestor z (BT.toRootedTD.topNode hD hvVG) := by
          rcases BT.tree.ancestor_total htop_wz (BT.tree.mem_subtree_iff.mp hwz) with ha | hb
          · have h1 := BT.tree.depth_le_of_ancestor h
            have h2 := BT.tree.depth_le_of_ancestor ha
            have h3 := BT.tree.depth_eq_succ_of_parent hpz
            by_cases hdeq : BT.tree.depth x = BT.tree.depth (BT.toRootedTD.topNode hD hvVG)
            · exact absurd (BT.tree.eq_of_ancestor_of_depth_eq h hdeq).symm htx
            · have hz_eq : BT.toRootedTD.topNode hD hvVG = z :=
                BT.tree.eq_of_ancestor_of_depth_eq ha (by omega)
              rw [hz_eq]; exact BT.tree.ancestor_refl z
          · exact hb
        have hdy := BT.tree.depth_eq_succ_of_parent hpy
        have hdz := BT.tree.depth_eq_succ_of_parent hpz
        rcases BT.tree.ancestor_total htop_y htop_z with hyz | hzy
        · exact hne (BT.tree.eq_of_ancestor_of_depth_eq hyz (by omega))
        · exact hne (BT.tree.eq_of_ancestor_of_depth_eq hzy (by omega)).symm
  exact BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG htop_x hxwy hvwy

/-- Helper: subtree decomposition for a 1-child node `BT.tree.children x = {y}`. -/
private lemma subtree_eq_insert_child {T : RootedTree V} {x y : V} (hch : T.children x = {y}) :
    T.subtree x = insert x (T.subtree y) := by
  ext w
  simp only [Finset.mem_insert, T.mem_subtree_iff]
  constructor
  · intro hxw
    by_cases hEq : w = x
    · exact Or.inl hEq
    · right
      obtain ⟨c, hc, hcw⟩ := T.exists_child_anc_of_strict hxw (Ne.symm hEq)
      rw [hch, Finset.mem_singleton] at hc
      exact hc ▸ hcw
  · rintro (hEq | hyw)
    · rw [hEq]; exact T.ancestor_refl x
    · exact T.ancestor_trans (T.ancestor_of_parent ((T.mem_children_iff).mp (by rw [hch]; simp))) hyw

/-- Helper: subtree decomposition for a 2-child node `BT.tree.children x = {y, z}`. -/
private lemma subtree_eq_insert_children {T : RootedTree V} {x y z : V} (hch : T.children x = {y, z}) :
    T.subtree x = insert x (T.subtree y ∪ T.subtree z) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_union, T.mem_subtree_iff]
  constructor
  · intro hxw
    by_cases hEq : w = x
    · exact Or.inl hEq
    · right
      obtain ⟨c, hc, hcw⟩ := T.exists_child_anc_of_strict hxw (Ne.symm hEq)
      rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Or.inl hcw
      · exact Or.inr hcw
  · rintro (hEq | hyw | hzw)
    · rw [hEq]; exact T.ancestor_refl x
    · exact T.ancestor_trans (T.ancestor_of_parent ((T.mem_children_iff).mp (by rw [hch]; simp))) hyw
    · exact T.ancestor_trans (T.ancestor_of_parent ((T.mem_children_iff).mp (by rw [hch]; simp))) hzw

/-- Helper: vertex set of `inducedBG` at a leaf `l` is `BT.bag l`. -/
private lemma inducedBG_verts_leaf {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {l : V} (hl : BT.tree.children l = ∅) :
    (BT.inducedBG hBT l).verts = BT.bag l := by
  have hsub : BT.tree.subtree l = {l} := by
    ext w
    simp only [Finset.mem_singleton, BT.tree.mem_subtree_iff]
    constructor
    · intro hlw
      by_contra hne
      obtain ⟨c, hc, _⟩ := BT.tree.exists_child_anc_of_strict hlw (Ne.symm hne)
      rw [hl] at hc; exact Finset.notMem_empty c hc
    · rintro hEq; rw [hEq]; exact BT.tree.ancestor_refl l
  ext v
  simp only [BoundariedTD.inducedBG, BT.mem_bags_iff, hsub, Finset.mem_singleton, exists_eq_left]

/-- Helper: vertex set of `inducedBG` at a 1-child node `x` with child `y`. -/
private lemma inducedBG_verts_one {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {x y : V} (hch : BT.tree.children x = {y}) :
    (BT.inducedBG hBT x).verts = (BT.inducedBG hBT y).verts ∪ BT.bag x := by
  ext v
  simp only [BoundariedTD.inducedBG, Finset.mem_union, BT.mem_bags_iff,
    subtree_eq_insert_child hch, Finset.mem_insert]
  constructor
  · rintro ⟨w, rfl | hwy, hvw⟩
    · exact Or.inr hvw
    · exact Or.inl ⟨w, hwy, hvw⟩
  · rintro (⟨w, hwy, hvw⟩ | hvx)
    · exact ⟨w, Or.inr hwy, hvw⟩
    · exact ⟨x, Or.inl rfl, hvx⟩

/-- Helper: vertex set of `inducedBG` at a 2-child node `x` with children `y, z`. -/
private lemma inducedBG_verts_two {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) {x y z : V} (hch : BT.tree.children x = {y, z}) :
    (BT.inducedBG hBT x).verts = ((BT.inducedBG hBT y).verts ∪ BT.bag x) ∪ ((BT.inducedBG hBT z).verts ∪ BT.bag x) := by
  ext v
  simp only [BoundariedTD.inducedBG, Finset.mem_union, BT.mem_bags_iff,
    subtree_eq_insert_children hch, Finset.mem_insert]
  constructor
  · rintro ⟨w, rfl | hwy | hwz, hvw⟩
    · exact Or.inl (Or.inr hvw)
    · exact Or.inl (Or.inl ⟨w, hwy, hvw⟩)
    · exact Or.inr (Or.inl ⟨w, hwz, hvw⟩)
  · rintro ((⟨w, hwy, hvw⟩ | hvx) | (⟨w, hwz, hvw⟩ | hvx))
    · exact ⟨w, Or.inr (Or.inl hwy), hvw⟩
    · exact ⟨x, Or.inl rfl, hvx⟩
    · exact ⟨w, Or.inr (Or.inr hwz), hvw⟩
    · exact ⟨x, Or.inl rfl, hvx⟩

/-- Helper: `inducedBG` at `BT.tree.root` has the SAME vertices and edges as `BG`! -/
private lemma inducedBG_root_eq {BG : BoundariedGraph} {BT : BoundariedTD V}
    (hBT : BT.IsBoundariedTD BG) :
    (BT.inducedBG hBT BT.tree.root).verts = BG.verts ∧
    ∀ u ∈ BG.verts, ∀ v ∈ BG.verts, (BT.inducedBG hBT BT.tree.root).G.Adj u v ↔ BG.G.Adj u v := by
  have hsub_univ : BT.tree.subtree BT.tree.root = Finset.univ := by
    ext w; simp [BT.tree.mem_subtree_iff, BT.tree.root_ancestor w]
  have hverts : (BT.inducedBG hBT BT.tree.root).verts = BG.verts := by
    ext v
    simp only [BoundariedTD.inducedBG, BT.mem_bags_iff, hsub_univ, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => hBT.1.1.1 w hw, fun hv => hBT.1.1.2.1 v hv⟩
  refine ⟨hverts, fun u hu v hv => ?_⟩
  constructor
  · rintro ⟨hne, w, _, hw⟩
    obtain ⟨a, _, b, _, _, _, hadj, hsym, _⟩ := (hBT.1.2 w s(u, v)).mp hw
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    refine ⟨BG.G.ne_of_adj hadj, BT.toRootedTD.topEdgeNode hBT.1.1 hu hv,
      by rw [hsub_univ]; exact Finset.mem_univ _, ?_⟩
    exact (hBT.1.2 _ _).mpr ⟨u, hu, v, hv, hu, hv, hadj, rfl, rfl⟩

/-- **Soundness of `bkAutomaton w W`** (`[BK96, §5]`): every valid run `ρ` satisfies
`Realizes w W (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (BT.bAdhesion x) _ (ρ x)` at every
node `x`! -/
theorem bkAutomaton_sound (w W : ℕ) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary)
    {ρ : V → BKState w W} (hρ : (bkAutomaton w W).IsRun BT hBT ρ) :
    ∀ x : V, Realizes w W (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (BT.bAdhesion x)
      (BT.inducedBG hBT x).bnd_sub (ρ x) := by
  have hch_lt : ∀ {x y : V}, y ∈ BT.tree.children x → BT.tree.height y < BT.tree.height x := by
    intro x y hy
    have hle : BT.tree.height y ≤ (BT.tree.children x).sup BT.tree.height := Finset.le_sup (f := BT.tree.height) hy
    rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; omega
  suffices h : ∀ d : ℕ, ∀ x : V, BT.tree.height x ≤ d →
      Realizes w W (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (BT.bAdhesion x)
        (BT.inducedBG hBT x).bnd_sub (ρ x) from fun x => h (BT.tree.height x) x le_rfl
  intro d
  induction d with
  | zero => intro x hx; exfalso; have := BT.tree.one_le_height x; omega
  | succ d ih =>
    intro x hx
    rcases BT.tree.binary_children_cases hbin x with hleaf | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
    · -- Leaf `x`:
      obtain ⟨hX, qB, hqB, hcov, hρx⟩ := hρ.1 x hleaf
      have hreal_B := realizes_leaf hqB hcov
      have hreal_X := project_sound_forget (Finset.Subset.refl _) hX hqB hreal_B
      change Realizes w W (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (BT.inducedBG hBT x).bnd (BT.inducedBG hBT x).bnd_sub (ρ x)
      rw [hρx]; exact hreal_X
    · -- 1-child `x` with child `y`:
      have hy_mem : y ∈ BT.tree.children x := by rw [hy]; exact Finset.mem_singleton_self y
      have hreal_y := ih y (by have := hch_lt hy_mem; omega)
      obtain ⟨hX, hY, qB, hqB, hcov, hle_y, hρx⟩ := hρ.2.1 x y hy
      have hinter_y : (BT.inducedBG hBT y).verts ∩ BT.bag x = BT.bAdhesion y :=
        (bAdhesion_child_eq_inter hBT hy_mem).symm
      have hverts_x : (BT.inducedBG hBT x).verts = (BT.inducedBG hBT y).verts ∪ BT.bag x :=
        inducedBG_verts_one hBT hy
      have hedge_Vy : ∀ u ∈ (BT.inducedBG hBT y).verts ∪ BT.bag x,
          ∀ v ∈ (BT.inducedBG hBT y).verts ∪ BT.bag x,
          (BT.inducedBG hBT y).G.Adj u v → u ∈ (BT.inducedBG hBT y).verts ∧ v ∈ (BT.inducedBG hBT y).verts := by
        intro u _ v _ ⟨_, w, hw, he⟩
        obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
        have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj_ab
        rw [htop] at hsp
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
        · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
      have hreal_intro := project_sound_introduce (BT.inducedBG hBT y).bnd_sub hY hinter_y
        hedge_Vy hqB hreal_y hle_y
      -- Add edges of `BT.edges x` inside `BT.bag x`!
      have hreal_B : Realizes w W (BT.inducedBG hBT x).G ((BT.inducedBG hBT y).verts ∪ BT.bag x)
          (BT.bag x) Finset.subset_union_right qB := by
        apply realizes_addEdges hreal_intro
        intro u _ v _ ⟨hne_uv, w, hw, he⟩
        rw [subtree_eq_insert_child hy, Finset.mem_insert] at hw
        rcases hw with hwx' | hwy
        · right
          subst hwx'
          obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
          have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj_ab
          rw [htop] at hsp
          have huvB : u ∈ BT.bag w ∧ v ∈ BT.bag w := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hsp.1
            · exact ⟨hsp.1.2, hsp.1.1⟩
          exact ⟨huvB.1, huvB.2, hcov u v he hne_uv huvB.1 huvB.2⟩
        · exact Or.inl ⟨hne_uv, w, hwy, he⟩
      have hreal_X := project_sound_forget Finset.subset_union_right hX hqB hreal_B
      -- Transport across `hverts_x`!
      rw [hρx]
      have htr : ∀ (V₁ V₂ : Finset ℕ) (hEq : V₁ = V₂) (h1 : BT.bAdhesion x ⊆ V₁) (h2 : BT.bAdhesion x ⊆ V₂) (q : BKState w W),
          Realizes w W (BT.inducedBG hBT x).G V₁ (BT.bAdhesion x) h1 q →
          Realizes w W (BT.inducedBG hBT x).G V₂ (BT.bAdhesion x) h2 q := by
        rintro V₁ _ rfl _ _ _ h; exact h
      exact htr _ _ hverts_x.symm _ _ _ hreal_X
    · -- 2-child `x` with children `y, z` (by symmetry of `bkAutomaton`, handle the `(y, z)` order cleanly):
      have hstep : ∀ (a b : V), a ≠ b → BT.tree.children x = {a, b} →
          (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion a) (BT.bAdhesion b)
            (BT.edges x) (ρ a) (some (ρ b)) (ρ x) →
          Realizes w W (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts (BT.bAdhesion x)
            (BT.inducedBG hBT x).bnd_sub (ρ x) := by
        intro a b hab hch htr_ab
        have ha_mem : a ∈ BT.tree.children x := by rw [hch]; simp
        have hb_mem : b ∈ BT.tree.children x := by rw [hch]; simp
        have hreal_a := ih a (by have := hch_lt ha_mem; omega)
        have hreal_b := ih b (by have := hch_lt hb_mem; omega)
        obtain ⟨hX, hA, hB', qaB, qbB, qB, hqaB, hqbB, hqB, hcov, hle_a, hle_b, hjoin, hρx⟩ := htr_ab
        have hinter_a : (BT.inducedBG hBT a).verts ∩ BT.bag x = BT.bAdhesion a :=
          (bAdhesion_child_eq_inter hBT ha_mem).symm
        have hinter_b : (BT.inducedBG hBT b).verts ∩ BT.bag x = BT.bAdhesion b :=
          (bAdhesion_child_eq_inter hBT hb_mem).symm
        have hedge_sub : ∀ c : V, ∀ u ∈ (BT.inducedBG hBT c).verts ∪ BT.bag x,
            ∀ v ∈ (BT.inducedBG hBT c).verts ∪ BT.bag x,
            (BT.inducedBG hBT c).G.Adj u v → u ∈ (BT.inducedBG hBT c).verts ∧ v ∈ (BT.inducedBG hBT c).verts := by
          intro c u _ v _ ⟨_, w, hw, he⟩
          obtain ⟨u0, _, v0, _, hu0, hv0, hadj0, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
          have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu0 hv0 hadj0
          rw [htop] at hsp
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
          · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
        have hreal_aB := project_sound_introduce (BT.inducedBG hBT a).bnd_sub hA hinter_a
          (hedge_sub a) hqaB hreal_a hle_a
        have hreal_bB := project_sound_introduce (BT.inducedBG hBT b).bnd_sub hB' hinter_b
          (hedge_sub b) hqbB hreal_b hle_b
        -- Join `(V_a ∪ B, G_a)` and `(V_b ∪ B, G_b)` along `B`!
        have hinter_ab : ((BT.inducedBG hBT a).verts ∪ BT.bag x) ∩ ((BT.inducedBG hBT b).verts ∪ BT.bag x) = BT.bag x := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha1 | hx1, hb1 | hx2⟩
            · exact inducedBG_children_inter_subset_bag hBT hab ha_mem hb_mem (Finset.mem_inter.mpr ⟨ha1, hb1⟩)
            · exact hx2
            · exact hx1
            · exact hx1
          · intro hvx; exact ⟨Or.inr hvx, Or.inr hvx⟩
        let G_ab : SimpleGraph ℕ := (BT.inducedBG hBT a).G ⊔ (BT.inducedBG hBT b).G
        have hedge_c_raw : ∀ c : V, ∀ u v, (BT.inducedBG hBT c).G.Adj u v →
            u ∈ (BT.inducedBG hBT c).verts ∧ v ∈ (BT.inducedBG hBT c).verts := by
          intro c u v ⟨_, w, hw, he⟩
          obtain ⟨u0, _, v0, _, hu0, hv0, hadj0, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
          have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu0 hv0 hadj0
          rw [htop] at hsp
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩⟩
          · exact ⟨(BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.2⟩, (BT.mem_bags_iff).mpr ⟨w, hw, hsp.1.1⟩⟩
        have hreal_join := join_sound Finset.subset_union_right Finset.subset_union_right hinter_ab
          (G_join := G_ab) (fun u _ v _ hadj => by
            rcases hadj with ha_adj | hb_adj
            · obtain ⟨hu, hv⟩ := hedge_c_raw a u v ha_adj
              exact Or.inl ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv, ha_adj⟩
            · obtain ⟨hu, hv⟩ := hedge_c_raw b u v hb_adj
              exact Or.inr ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv, hb_adj⟩)
          hqB hreal_aB hreal_bB hjoin
        -- Add edges of `BT.edges x` inside `BT.bag x`!
        have hreal_B := realizes_addEdges (G' := (BT.inducedBG hBT x).G) hreal_join (by
          intro u _ v _ ⟨hne_uv, w, hw, he⟩
          rw [subtree_eq_insert_children hch, Finset.mem_insert, Finset.mem_union] at hw
          rcases hw with hwx' | hwa | hwb
          · right
            subst hwx'
            obtain ⟨u0, _, v0, _, hu0, hv0, hadj0, hsym, htop⟩ := (hBT.1.2 w s(u, v)).mp he
            have hsp := BT.toRootedTD.topEdgeNode_spec hBT.1.1 hu0 hv0 hadj0
            rw [htop] at hsp
            have huvB : u ∈ BT.bag w ∧ v ∈ BT.bag w := by
              rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hsp.1
              · exact ⟨hsp.1.2, hsp.1.1⟩
            exact ⟨huvB.1, huvB.2, hcov u v he hne_uv huvB.1 huvB.2⟩
          · exact Or.inl (Or.inl ⟨hne_uv, w, hwa, he⟩)
          · exact Or.inl (Or.inr ⟨hne_uv, w, hwb, he⟩))
        have hreal_X := project_sound_forget (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          hX hqB hreal_B
        have hverts_x := inducedBG_verts_two hBT hch
        rw [hρx]
        have htr : ∀ (V₁ V₂ : Finset ℕ) (hEq : V₁ = V₂) (h1 : BT.bAdhesion x ⊆ V₁) (h2 : BT.bAdhesion x ⊆ V₂) (q : BKState w W),
            Realizes w W (BT.inducedBG hBT x).G V₁ (BT.bAdhesion x) h1 q →
            Realizes w W (BT.inducedBG hBT x).G V₂ (BT.bAdhesion x) h2 q := by
          rintro V₁ _ rfl _ _ _ h; exact h
        exact htr _ _ hverts_x.symm _ _ _ hreal_X
      rcases hρ.2.2 x y z hne hyz with h1 | h2
      · exact hstep y z hne hyz h1
      · exact hstep z y (Ne.symm hne) (by rw [hyz, Finset.pair_comm]) h2

/-- Helper: every edge `u ~ v` in `(G, VG)` with `u, v ∈ B` is covered by some trunk node of
`extractChar w W D hD hw B hB_sub hB_le`! -/
private lemma extractChar_covers_edge {U : Type*} [Fintype U] [DecidableEq U]
    {w W : ℕ} {G : SimpleGraph ℕ} {VG B : Finset ℕ}
    (D : RootedTD U) (hD : D.IsRootedTD G VG) (hw : D.WidthAtMost w)
    (hB_sub : B ⊆ VG) (hB_le : B.card ≤ W + 1)
    {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) (hadj : G.Adj u v) :
    let qB := extractChar w W D hD hw B hB_sub hB_le
    ∃ i : Fin qB.1.1, u ∈ decodeBnd B (qB.2.alpha i) ∧ v ∈ decodeBnd B (qB.2.alpha i) := by
  intro qB
  have hB_ne : B.Nonempty := ⟨u, hu⟩
  let LB := tdTrunkData D hD B hB_sub hB_ne
  have hcost_B : ∀ t ∈ LB.trunkNodes, ∀ c ∈ [(D.bag t \ B).card], (LB.α t).card + c ≤ w + 1 := by
    intro t _ c hc; simp only [List.mem_singleton] at hc; subst hc
    have := Finset.card_inter_add_card_sdiff (D.bag t) B; have := hw t
    change (D.bag t ∩ B).card + (D.bag t \ B).card ≤ w + 1; omega
  have hqB_eq : qB = LB.compress hB_le (fun t => [(D.bag t \ B).card]) (fun _ _ => List.cons_ne_nil _ _) hcost_B := by
    simp [qB, extractChar, hB_ne, LB]
  -- Pick a bag `t` of `D` containing both `u` and `v`; then `topOf u` and `topOf v` are comparable ancestors of `t`,
  -- so the deeper one contains BOTH `u` and `v` and lies in `LB.segHeads`!
  obtain ⟨t, htu, htv⟩ := hD.2.2.1 u (hB_sub hu) v (hB_sub hv) hadj
  have hau := LB.topOf_ancestor u hu (Finset.mem_inter.mpr ⟨htu, hu⟩)
  have hav := LB.topOf_ancestor v hv (Finset.mem_inter.mpr ⟨htv, hv⟩)
  have hex_head : ∃ h ∈ LB.segHeads, u ∈ LB.α h ∧ v ∈ LB.α h := by
    rcases D.tree.ancestor_total hau hav with huv | hvu
    · refine ⟨LB.topOf v hv, LB.critNodes_subset_segHeads (LB.termSet_subset_critNodes (LB.mem_termSet_iff.mpr ⟨v, hv, rfl⟩)), ?_, LB.topOf_mem v hv⟩
      exact LB.hα_conv u hu _ _ t huv hav (LB.topOf_mem u hu) (Finset.mem_inter.mpr ⟨htu, hu⟩)
    · refine ⟨LB.topOf u hu, LB.critNodes_subset_segHeads (LB.termSet_subset_critNodes (LB.mem_termSet_iff.mpr ⟨u, hu, rfl⟩)), LB.topOf_mem u hu, ?_⟩
      exact LB.hα_conv v hv _ _ t hvu hau (LB.topOf_mem v hv) (Finset.mem_inter.mpr ⟨htv, hv⟩)
  obtain ⟨h, hh, hu_h, hv_h⟩ := hex_head
  rw [hqB_eq]
  refine ⟨LB.headEquiv ⟨h, hh⟩, ?_, ?_⟩
  · change u ∈ decodeBnd B (encodeBnd B (LB.α (LB.headEquiv.symm (LB.headEquiv ⟨h, hh⟩)).1))
    rw [Equiv.symm_apply_apply, decodeBnd_encodeBnd hB_le (LB.hα_sub h)]
    exact hu_h
  · change v ∈ decodeBnd B (encodeBnd B (LB.α (LB.headEquiv.symm (LB.headEquiv ⟨h, hh⟩)).1))
    rw [Equiv.symm_apply_apply, decodeBnd_encodeBnd hB_le (LB.hα_sub h)]
    exact hv_h

/-- **Completeness of `bkAutomaton w W`** (`[BK96, §5]`): if `TreewidthAtMost BG.G BG.verts w`,
then `bkAutomaton w W` accepts every binary width-`≤ W` boundaried TD `BT` of `BG`! -/
theorem bkAutomaton_complete (w W : ℕ) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) (hW : BT.WidthAtMost W)
    (hBG_bnd : BG.bnd = ∅) (htw : TreewidthAtMost BG.G BG.verts w) :
    (bkAutomaton w W).Accepts BT hBT := by
  classical
  obtain ⟨m, D, hD, hw⟩ := htw
  -- For every node `x : V`, restrict `D` to `V_x := (BT.inducedBG hBT x).verts`!
  have hVx_sub : ∀ x : V, (BT.inducedBG hBT x).verts ⊆ BG.verts := by
    intro x v hv
    obtain ⟨w, _, hvw⟩ := (BT.mem_bags_iff).mp hv
    exact hBT.1.1.1 w hvw
  have hGx_sub : ∀ x : V, ∀ u ∈ (BT.inducedBG hBT x).verts, ∀ v ∈ (BT.inducedBG hBT x).verts,
      (BT.inducedBG hBT x).G.Adj u v → BG.G.Adj u v := by
    intro x u _ v _ ⟨_, w, _, he⟩
    obtain ⟨a, _, b, _, _, _, hadj, hsym, _⟩ := (hBT.1.2 w s(u, v)).mp he
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  let Dx (x : V) : RootedTD (Fin m) := restrictTD D (BT.inducedBG hBT x).verts
  have hDx : ∀ x : V, (Dx x).IsRootedTD (BT.inducedBG hBT x).G (BT.inducedBG hBT x).verts :=
    fun x => restrictTD_isRootedTD hD (hVx_sub x) (hGx_sub x)
  have hwx : ∀ x : V, (Dx x).WidthAtMost w := fun x => restrictTD_widthAtMost hw _
  have hB_le : ∀ x : V, (BT.bag x).card ≤ W + 1 := fun x => hW x
  have hX_le : ∀ x : V, (BT.bAdhesion x).card ≤ W + 1 :=
    fun x => le_trans (Finset.card_le_card (BT.bAdhesion_subset_bag hBT x)) (hW x)
  -- Target characteristic `target x := extractChar (Dx x) (BT.bAdhesion x)`!
  let target (x : V) : BKState w W :=
    extractChar w W (Dx x) (hDx x) (hwx x) (BT.bAdhesion x) (BT.inducedBG hBT x).bnd_sub (hX_le x)
  -- Construct a run `ρ` bottom-up on `BT.tree.height x` maintaining `BKCharLe (ρ x) (target x)`!
  have hch_lt : ∀ {x y : V}, y ∈ BT.tree.children x → BT.tree.height y < BT.tree.height x := by
    intro x y hy
    have hle : BT.tree.height y ≤ (BT.tree.children x).sup BT.tree.height := Finset.le_sup (f := BT.tree.height) hy
    rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; omega
  -- Helper for 1-child step: given `ρ_y` with `BKCharLe ρ_y (target y)`, construct `q_x` with valid `trans` and `BKCharLe q_x (target x)`.
  have hone_step : ∀ (x y : V) (hch : BT.tree.children x = {y}) (q_y : BKState w W),
      BKCharLe q_y (target y) →
      ∃ q_x : BKState w W,
        (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) q_y none q_x ∧
        BKCharLe q_x (target x) := by
    intro x y hch q_y hle_y
    have hy_mem : y ∈ BT.tree.children x := by rw [hch]; simp
    have hX_B : BT.bAdhesion x ⊆ BT.bag x := BT.bAdhesion_subset_bag hBT x
    have hY_B : BT.bAdhesion y ⊆ BT.bag x := by
      rw [bAdhesion_child_eq_inter hBT hy_mem]; exact Finset.inter_subset_right
    have hB_Vx : BT.bag x ⊆ (BT.inducedBG hBT x).verts := by
      rw [inducedBG_verts_one hBT hch]; exact Finset.subset_union_right
    let qB := extractChar w W (Dx x) (hDx x) (hwx x) (BT.bag x) hB_Vx (hB_le x)
    have hqB := extractChar_isValid w W (Dx x) (hDx x) (hwx x) (BT.bag x) hB_Vx (hB_le x)
    -- 1. `BKEdgesCovered (BT.bag x) (BT.edges x) qB`!
    have hcov : BKEdgesCovered (BT.bag x) (BT.edges x) qB := by
      intro u v he hne hu hv
      have hadj : (BT.inducedBG hBT x).G.Adj u v := ⟨hne, x, BT.tree.self_mem_subtree x, he⟩
      exact extractChar_covers_edge (Dx x) (hDx x) (hwx x) hB_Vx (hB_le x) hu hv hadj
    -- 2. `projectChar false qB B Y ≃ target y` via `projectChar_extractChar_iso false`!
    have hinter_y : (BT.inducedBG hBT y).verts ∩ BT.bag x = BT.bAdhesion y :=
      (bAdhesion_child_eq_inter hBT hy_mem).symm
    have hverts_x := inducedBG_verts_one hBT hch
    have hiso_y := projectChar_extractChar_iso w W false (Dx x) (hDx x) (hwx x)
      (Dx y) (hDx y) (hwx y) rfl hB_Vx (hB_le x) hY_B (BT.inducedBG hBT y).bnd_sub
      (fun u => by
        change (D.bag u ∩ (BT.inducedBG hBT y).verts) ∩ BT.bAdhesion y =
          (D.bag u ∩ (BT.inducedBG hBT x).verts) ∩ BT.bAdhesion y
        have hsub_y : BT.bAdhesion y ⊆ (BT.inducedBG hBT y).verts := (BT.inducedBG hBT y).bnd_sub
        rw [Finset.inter_assoc, Finset.inter_assoc,
          Finset.inter_eq_right.mpr hsub_y,
          Finset.inter_eq_right.mpr (Finset.Subset.trans hY_B hB_Vx)])
      (fun u => by
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1; ext v
        simp only [Dx, restrictTD, Finset.mem_sdiff, Finset.mem_inter, hverts_x, Finset.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, Or.inl h2⟩, fun hB => h3 (hinter_y ▸ Finset.mem_inter.mpr ⟨h2, hB⟩)⟩
        · rintro ⟨⟨h1, h2 | hB⟩, h3⟩
          · exact ⟨⟨h1, h2⟩, fun hY => h3 (hY_B hY)⟩
          · exact absurd hB h3)
    -- 3. `projectChar true qB B X ≃ target x` via `projectChar_extractChar_iso true`!
    have hiso_x := projectChar_extractChar_iso w W true (Dx x) (hDx x) (hwx x)
      (Dx x) (hDx x) (hwx x) rfl hB_Vx (hB_le x) hX_B (BT.inducedBG hBT x).bnd_sub
      (fun _ => rfl)
      (fun u => by
        simp only [↓reduceIte]
        have hdisj : Disjoint ((Dx x).bag u \ BT.bag x) (((Dx x).bag u ∩ BT.bag x) \ BT.bAdhesion x) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
        have hunion : (Dx x).bag u \ BT.bAdhesion x =
            ((Dx x).bag u \ BT.bag x) ∪ (((Dx x).bag u ∩ BT.bag x) \ BT.bAdhesion x) := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          by_cases hvB : v ∈ BT.bag x <;> tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj])
    exact ⟨projectChar w W true qB (BT.bag x) (BT.bAdhesion x) hX_B hqB,
      ⟨hX_B, hY_B, qB, hqB, hcov, bkCharLe_trans hle_y hiso_y.2, rfl⟩,
      hiso_x.1⟩
  -- Helper for 2-child step!
  have htwo_step : ∀ (x y z : V) (hne : y ≠ z) (hch : BT.tree.children x = {y, z})
      (q_y q_z : BKState w W),
      BKCharLe q_y (target y) → BKCharLe q_z (target z) →
      ∃ q_x : BKState w W,
        (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
          (BT.edges x) q_y (some q_z) q_x ∧
        BKCharLe q_x (target x) := by
    intro x y z hne hch q_y q_z hle_y hle_z
    have hy_mem : y ∈ BT.tree.children x := by rw [hch]; simp
    have hz_mem : z ∈ BT.tree.children x := by rw [hch]; simp
    have hX_B : BT.bAdhesion x ⊆ BT.bag x := BT.bAdhesion_subset_bag hBT x
    have hY_B : BT.bAdhesion y ⊆ BT.bag x := by rw [bAdhesion_child_eq_inter hBT hy_mem]; exact Finset.inter_subset_right
    have hZ_B : BT.bAdhesion z ⊆ BT.bag x := by rw [bAdhesion_child_eq_inter hBT hz_mem]; exact Finset.inter_subset_right
    have hB_Vx : BT.bag x ⊆ (BT.inducedBG hBT x).verts := by
      rw [inducedBG_verts_two hBT hch]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    -- Define `DyB := restrictTD D (V_y ∪ B)` and `DzB := restrictTD D (V_z ∪ B)` on the SAME tree `D.tree`!
    let VyB := (BT.inducedBG hBT y).verts ∪ BT.bag x
    let VzB := (BT.inducedBG hBT z).verts ∪ BT.bag x
    have hVyB_sub : VyB ⊆ BG.verts := Finset.union_subset (hVx_sub y) (fun v hv => hBT.1.1.1 x hv)
    have hVzB_sub : VzB ⊆ BG.verts := Finset.union_subset (hVx_sub z) (fun v hv => hBT.1.1.1 x hv)
    let DyB := restrictTD D VyB
    let DzB := restrictTD D VzB
    have hDyB : DyB.IsRootedTD (BT.inducedBG hBT y).G VyB :=
      restrictTD_isRootedTD hD hVyB_sub (fun u _ v _ hadj => by
        obtain ⟨_, w, _, he⟩ := hadj
        obtain ⟨a, _, b, _, _, _, hadj0, hsym, _⟩ := (hBT.1.2 w s(u, v)).mp he
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj0
        · exact hadj0.symm)
    have hDzB : DzB.IsRootedTD (BT.inducedBG hBT z).G VzB :=
      restrictTD_isRootedTD hD hVzB_sub (fun u _ v _ hadj => by
        obtain ⟨_, w, _, he⟩ := hadj
        obtain ⟨a, _, b, _, _, _, hadj0, hsym, _⟩ := (hBT.1.2 w s(u, v)).mp he
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj0
        · exact hadj0.symm)
    have hwyB : DyB.WidthAtMost w := restrictTD_widthAtMost hw _
    have hwzB : DzB.WidthAtMost w := restrictTD_widthAtMost hw _
    let qyB := extractChar w W DyB hDyB hwyB (BT.bag x) Finset.subset_union_right (hB_le x)
    let qzB := extractChar w W DzB hDzB hwzB (BT.bag x) Finset.subset_union_right (hB_le x)
    let qB := extractChar w W (Dx x) (hDx x) (hwx x) (BT.bag x) hB_Vx (hB_le x)
    have hqyB := extractChar_isValid w W DyB hDyB hwyB (BT.bag x) Finset.subset_union_right (hB_le x)
    have hqzB := extractChar_isValid w W DzB hDzB hwzB (BT.bag x) Finset.subset_union_right (hB_le x)
    have hqB := extractChar_isValid w W (Dx x) (hDx x) (hwx x) (BT.bag x) hB_Vx (hB_le x)
    -- 1. `BKEdgesCovered`:
    have hcov : BKEdgesCovered (BT.bag x) (BT.edges x) qB := fun u v he hne' hu hv =>
      extractChar_covers_edge (Dx x) (hDx x) (hwx x) hB_Vx (hB_le x) hu hv ⟨hne', x, BT.tree.self_mem_subtree x, he⟩
    -- 2. `target y ≃ projectChar false qyB B Y` and `target z ≃ projectChar false qzB B Z`!
    have hinter_y : (BT.inducedBG hBT y).verts ∩ BT.bag x = BT.bAdhesion y := (bAdhesion_child_eq_inter hBT hy_mem).symm
    have hinter_z : (BT.inducedBG hBT z).verts ∩ BT.bag x = BT.bAdhesion z := (bAdhesion_child_eq_inter hBT hz_mem).symm
    have hiso_y := projectChar_extractChar_iso w W false DyB hDyB hwyB
      (Dx y) (hDx y) (hwx y) rfl Finset.subset_union_right (hB_le x) hY_B (BT.inducedBG hBT y).bnd_sub
      (fun u => by
        change (D.bag u ∩ (BT.inducedBG hBT y).verts) ∩ BT.bAdhesion y = (D.bag u ∩ VyB) ∩ BT.bAdhesion y
        have hsub_y : BT.bAdhesion y ⊆ (BT.inducedBG hBT y).verts := (BT.inducedBG hBT y).bnd_sub
        rw [Finset.inter_assoc, Finset.inter_assoc,
          Finset.inter_eq_right.mpr hsub_y,
          Finset.inter_eq_right.mpr (Finset.Subset.trans hY_B Finset.subset_union_right)])
      (fun u => by
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1; ext v
        simp only [Dx, DyB, VyB, restrictTD, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, Or.inl h2⟩, fun hB => h3 (hinter_y ▸ Finset.mem_inter.mpr ⟨h2, hB⟩)⟩
        · rintro ⟨⟨h1, h2 | hB⟩, h3⟩
          · exact ⟨⟨h1, h2⟩, fun hY => h3 (hY_B hY)⟩
          · exact absurd hB h3)
    have hiso_z := projectChar_extractChar_iso w W false DzB hDzB hwzB
      (Dx z) (hDx z) (hwx z) rfl Finset.subset_union_right (hB_le x) hZ_B (BT.inducedBG hBT z).bnd_sub
      (fun u => by
        change (D.bag u ∩ (BT.inducedBG hBT z).verts) ∩ BT.bAdhesion z = (D.bag u ∩ VzB) ∩ BT.bAdhesion z
        have hsub_z : BT.bAdhesion z ⊆ (BT.inducedBG hBT z).verts := (BT.inducedBG hBT z).bnd_sub
        rw [Finset.inter_assoc, Finset.inter_assoc,
          Finset.inter_eq_right.mpr hsub_z,
          Finset.inter_eq_right.mpr (Finset.Subset.trans hZ_B Finset.subset_union_right)])
      (fun u => by
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1; ext v
        simp only [Dx, DzB, VzB, restrictTD, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, Or.inl h2⟩, fun hB => h3 (hinter_z ▸ Finset.mem_inter.mpr ⟨h2, hB⟩)⟩
        · rintro ⟨⟨h1, h2 | hB⟩, h3⟩
          · exact ⟨⟨h1, h2⟩, fun hZ => h3 (hZ_B hZ)⟩
          · exact absurd hB h3)
    -- 3. Construct `qB'` with the same `(m, parent, alpha)` as `qB`, `BKJoin w W qyB qzB qB'`, `qB'.IsValid`,
    -- `BKEdgesCovered B J qB'`, and `BKCharLe (projectChar true qB' B X) (projectChar true qB B X)` (`[BK96, Lemma 3.14]`)!
    have hex_qB' : ∃ (qB' : BKState w W) (hqB' : qB'.IsValid (BT.bag x).card),
        BKEdgesCovered (BT.bag x) (BT.edges x) qB' ∧
        BKJoin w W qyB qzB qB' ∧
        BKCharLe (projectChar w W true qB' (BT.bag x) (BT.bAdhesion x) hX_B hqB')
          (projectChar w W true qB (BT.bag x) (BT.bAdhesion x) hX_B hqB) := by
      by_cases hB_ne : (BT.bag x).Nonempty
      · let Ly := tdTrunkData DyB hDyB (BT.bag x) Finset.subset_union_right hB_ne
        let Lz := tdTrunkData DzB hDzB (BT.bag x) Finset.subset_union_right hB_ne
        let Lx := tdTrunkData (Dx x) (hDx x) (BT.bag x) hB_Vx hB_ne
        have hLy_eq : Ly = Lx := by
          have hα : ∀ u, DyB.bag u ∩ BT.bag x = (Dx x).bag u ∩ BT.bag x := fun u => by
            change (D.bag u ∩ VyB) ∩ BT.bag x = (D.bag u ∩ (BT.inducedBG hBT x).verts) ∩ BT.bag x
            rw [Finset.inter_assoc, Finset.inter_assoc,
              Finset.inter_eq_right.mpr Finset.subset_union_right,
              Finset.inter_eq_right.mpr hB_Vx]
          unfold Ly Lx tdTrunkData
          congr 1; funext u; exact hα u
        have hLz_eq : Lz = Lx := by
          have hα : ∀ u, DzB.bag u ∩ BT.bag x = (Dx x).bag u ∩ BT.bag x := fun u => by
            change (D.bag u ∩ VzB) ∩ BT.bag x = (D.bag u ∩ (BT.inducedBG hBT x).verts) ∩ BT.bag x
            rw [Finset.inter_assoc, Finset.inter_assoc,
              Finset.inter_eq_right.mpr Finset.subset_union_right,
              Finset.inter_eq_right.mpr hB_Vx]
          unfold Lz Lx tdTrunkData
          congr 1; funext u; exact hα u
        have hcard_sum : ∀ u : Fin m,
            ((Dx x).bag u \ BT.bag x).card = (DyB.bag u \ BT.bag x).card + (DzB.bag u \ BT.bag x).card := by
          intro u
          have hunion : (Dx x).bag u \ BT.bag x = (DyB.bag u \ BT.bag x) ∪ (DzB.bag u \ BT.bag x) := by
            ext v
            simp only [Dx, DyB, DzB, VyB, VzB, restrictTD, Finset.mem_sdiff, Finset.mem_inter,
              Finset.mem_union, inducedBG_verts_two hBT hch]
            tauto
          have hdisj : Disjoint (DyB.bag u \ BT.bag x) (DzB.bag u \ BT.bag x) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            obtain ⟨h1', hnotB⟩ := Finset.mem_sdiff.mp h1
            obtain ⟨h2', _⟩ := Finset.mem_sdiff.mp h2
            have hv1 : v ∈ (BT.inducedBG hBT y).verts := (Finset.mem_union.mp (Finset.mem_inter.mp h1').2).resolve_right hnotB
            have hv2 : v ∈ (BT.inducedBG hBT z).verts := (Finset.mem_union.mp (Finset.mem_inter.mp h2').2).resolve_right hnotB
            exact hnotB (inducedBG_children_inter_subset_bag hBT hne hy_mem hz_mem (Finset.mem_inter.mpr ⟨hv1, hv2⟩))
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hcy : ∀ u ∈ Lx.trunkNodes, ∀ c ∈ [(DyB.bag u \ BT.bag x).card], (Lx.α u).card + c ≤ w + 1 := by
          intro u _ c hc; simp only [List.mem_singleton] at hc; subst hc
          have h1 := Finset.card_inter_add_card_sdiff (DyB.bag u) (BT.bag x); have h2 := hwyB u
          have hα : DyB.bag u ∩ BT.bag x = Lx.α u := by
            change (D.bag u ∩ VyB) ∩ BT.bag x = (D.bag u ∩ (BT.inducedBG hBT x).verts) ∩ BT.bag x
            rw [Finset.inter_assoc, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right,
              Finset.inter_eq_right.mpr hB_Vx]
          rw [hα] at h1; omega
        have hcz : ∀ u ∈ Lx.trunkNodes, ∀ c ∈ [(DzB.bag u \ BT.bag x).card], (Lx.α u).card + c ≤ w + 1 := by
          intro u _ c hc; simp only [List.mem_singleton] at hc; subst hc
          have h1 := Finset.card_inter_add_card_sdiff (DzB.bag u) (BT.bag x); have h2 := hwzB u
          have hα : DzB.bag u ∩ BT.bag x = Lx.α u := by
            change (D.bag u ∩ VzB) ∩ BT.bag x = (D.bag u ∩ (BT.inducedBG hBT x).verts) ∩ BT.bag x
            rw [Finset.inter_assoc, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right,
              Finset.inter_eq_right.mpr hB_Vx]
          rw [hα] at h1; omega
        have hcx : ∀ u ∈ Lx.trunkNodes, ∀ c ∈ [((Dx x).bag u \ BT.bag x).card], (Lx.α u).card + c ≤ w + 1 := by
          intro u _ c hc; simp only [List.mem_singleton] at hc; subst hc
          have h1 := Finset.card_inter_add_card_sdiff ((Dx x).bag u) (BT.bag x); have h2 := hwx x u
          change ((Dx x).bag u ∩ BT.bag x).card + ((Dx x).bag u \ BT.bag x).card ≤ w + 1; omega
        have hcomp_eq : ∀ (L₁ L₂ : LabeledTrunkData (Fin m)) (hL : L₁ = L₂)
            (h1 : L₁.X.card ≤ W + 1) (h2 : L₂.X.card ≤ W + 1)
            (f : Fin m → List ℕ) (hne1 hne2 hbd1 hbd2),
            L₁.compress (w := w) (W := W) h1 f hne1 hbd1 = L₂.compress (w := w) (W := W) h2 f hne2 hbd2 := by
          rintro L₁ _ rfl _ _ _ _ _ _ _; rfl
        have hqyB_eq : qyB = Lx.compress (hB_le x) (fun u => [(DyB.bag u \ BT.bag x).card]) (fun _ _ => List.cons_ne_nil _ _) hcy := by
          unfold qyB extractChar; simp only [hB_ne, ↓reduceDIte]
          exact hcomp_eq Ly Lx hLy_eq _ _ _ _ _ _ _
        have hqzB_eq : qzB = Lx.compress (hB_le x) (fun u => [(DzB.bag u \ BT.bag x).card]) (fun _ _ => List.cons_ne_nil _ _) hcz := by
          unfold qzB extractChar; simp only [hB_ne, ↓reduceDIte]
          exact hcomp_eq Lz Lx hLz_eq _ _ _ _ _ _ _
        have hqB_eq : qB = Lx.compress (hB_le x) (fun u => [((Dx x).bag u \ BT.bag x).card]) (fun _ _ => List.cons_ne_nil _ _) hcx := by
          unfold qB extractChar; simp only [hB_ne, ↓reduceDIte]; rfl
        -- By `[BK96, Lemma 3.14]` (`isSeqSum_typicalSeq`), for each trunk node `i`, pick `c'_i` with
        -- `IsSeqSum (typ sy) (typ sz) c'_i` and `ExtLe c'_i sx`!
        let qB_c := Lx.compress (hB_le x) (fun u => [((Dx x).bag u \ BT.bag x).card]) (fun _ _ => List.cons_ne_nil _ _) hcx
        have hnode_c : ∀ i : Fin Lx.segHeads.card,
            ∃ c' : List ℕ,
              IsSeqSum
                (typicalSeq ((Lx.segPath (Lx.headEquiv.symm i).1).flatMap fun u => [(DyB.bag u \ BT.bag x).card]))
                (typicalSeq ((Lx.segPath (Lx.headEquiv.symm i).1).flatMap fun u => [(DzB.bag u \ BT.bag x).card])) c' ∧
              c' ≠ [] ∧
              (∀ a ∈ c', (qB_c.2.alpha i).card + a ≤ w + 1) ∧
              ExtLe (typicalSeq c') (qB_c.2.seq i).1 := by
          intro i
          let P_i := Lx.segPath (Lx.headEquiv.symm i).1
          let sy := P_i.flatMap fun u => [(DyB.bag u \ BT.bag x).card]
          let sz := P_i.flatMap fun u => [(DzB.bag u \ BT.bag x).card]
          let sx := P_i.flatMap fun u => [((Dx x).bag u \ BT.bag x).card]
          have hsum_raw : IsSeqSum sy sz sx := by
            refine ⟨sy, sz, isExtension_refl sy, isExtension_refl sz, by simp [sy, sz], ?_⟩
            have hzip : ∀ (l : List (Fin m)),
                l.flatMap (fun u => [((Dx x).bag u \ BT.bag x).card]) =
                  List.zipWith (· + ·) (l.flatMap fun u => [(DyB.bag u \ BT.bag x).card])
                    (l.flatMap fun u => [(DzB.bag u \ BT.bag x).card]) := by
              intro l
              induction l with
              | nil => rfl
              | cons a as ih => simp [List.flatMap_cons, hcard_sum a, ih]
            exact hzip P_i
          obtain ⟨c', hc'_sum, hc'_le⟩ := isSeqSum_typicalSeq hsum_raw
          have hne_sy : sy ≠ [] := flatMap_ne_nil_of_forall (Lx.segPath_ne_nil (Lx.headEquiv.symm i).2) (fun _ _ => List.cons_ne_nil _ _)
          have hc'_ne : c' ≠ [] := by
            obtain ⟨a', b', ha', _, hlen', rfl⟩ := hc'_sum
            intro hnil
            have htyp_ne : typicalSeq sy ≠ [] := typicalSeq_ne_nil_of_ne_nil hne_sy
            have ha'_ne : a' ≠ [] := by
              intro h0; subst h0
              obtain ⟨ms, hms_len, hms_pos, hms_eq⟩ := isExtension_iff_exists_expandBy.mp ha'
              cases ht : typicalSeq sy with
              | nil => exact htyp_ne ht
              | cons a₀ as₀ =>
                rw [ht] at hms_len hms_eq
                cases ms with
                | nil => simp at hms_len
                | cons m₀ ms₀ =>
                  have hlen := congrArg List.length hms_eq
                  rw [expandBy_length hms_len.symm] at hlen
                  simp only [List.length_nil, List.sum_cons] at hlen
                  have := hms_pos m₀ List.mem_cons_self; omega
            have hzip_len : (List.zipWith (· + ·) a' b').length = a'.length := by simp [hlen']
            rw [hnil] at hzip_len; exact ha'_ne (List.eq_nil_of_length_eq_zero hzip_len.symm)
          have hbd_c' : ∀ a ∈ c', (qB_c.2.alpha i).card + a ≤ w + 1 := by
            intro a ha
            obtain ⟨b, hb, hab⟩ := forall_exists_le_of_extLe hc'_le a ha
            obtain ⟨u, huP, hbu⟩ := List.mem_flatMap.mp hb
            simp only [List.mem_singleton] at hbu; subst hbu
            have hspec := Lx.segPath_mem_spec (Lx.headEquiv.symm i).2 huP
            have hcard_α : (qB_c.2.alpha i).card = (Lx.α u).card := by
              change (encodeBnd (W := W) (BT.bag x) (Lx.α (Lx.headEquiv.symm i).1)).card = (Lx.α u).card
              rw [card_encodeBnd (hB_le x) (Lx.hα_sub _), ← hspec.2.2]
            have h1 := hcx u hspec.1 _ List.mem_cons_self
            omega
          have htyp_le : ExtLe (typicalSeq c') (qB_c.2.seq i).1 :=
            (extLe_iff_typicalSeq c' sx).mp hc'_le
          exact ⟨c', hc'_sum, hc'_ne, hbd_c', htyp_le⟩
        let seq' : Fin qB_c.1.1 → BKTypicalSeq w := fun i =>
          let c' := (hnode_c i).choose
          have hc'_ne := (hnode_c i).choose_spec.2.1
          have hc'_bd : ∀ a ∈ c', a ≤ w + 1 := fun a ha => by have := (hnode_c i).choose_spec.2.2.1 a ha; omega
          ⟨typicalSeq c', typicalSeq_mem_allTypicalSeqs hc'_ne hc'_bd⟩
        let qB' : BKState w W := ⟨qB_c.1, ⟨qB_c.2.parent, qB_c.2.alpha, seq'⟩⟩
        have hqB_c_val : qB_c.IsValid (BT.bag x).card := by
          change (Lx.compress (hB_le x) (fun u => [((Dx x).bag u \ BT.bag x).card]) (fun _ _ => List.cons_ne_nil _ _) hcx).IsValid _
          rw [← hqB_eq]; exact hqB
        have hqB'_val : qB'.IsValid (BT.bag x).card := by
          have hB_ne0 : (BT.bag x).card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
          refine ⟨hqB_c_val.1, ?_⟩
          have h2 := hqB_c_val.2; simp only [hB_ne0, ↓reduceDIte] at h2 ⊢
          obtain ⟨hm_c, hpar_c, hnd_c, htop_c, hconv_c⟩ := h2
          refine ⟨hm_c, hpar_c, fun i => ⟨(hnd_c i).1, typicalSeq_ne_nil_of_ne_nil (hnode_c i).choose_spec.2.1, ?_⟩, htop_c, hconv_c⟩
          intro a ha
          exact (hnode_c i).choose_spec.2.2.1 a ((typicalSeq_spec _).2.2.1 a ha)
        have hcov' : BKEdgesCovered (BT.bag x) (BT.edges x) qB' := by
          intro u v he hne' hu hv
          have := hcov u v he hne' hu hv
          rwa [hqB_eq] at this
        have hjoin' : BKJoin w W qyB qzB qB' := by
          rw [hqyB_eq, hqzB_eq]
          dsimp only [BKJoin, qB', qB_c, LabeledTrunkData.compress]
          refine ⟨Equiv.refl _, Equiv.refl _, fun _ => by simp, fun _ => rfl, fun _ => by simp, fun _ => rfl, fun i => ?_⟩
          simp only [Equiv.refl_symm, Equiv.refl_apply, seq']
          rw [mem_typicalSums_iff]
          refine ⟨(hnode_c i).choose, (hnode_c i).choose_spec.1, fun a ha => ?_, rfl⟩
          have hba := (hnode_c i).choose_spec.2.2.1 a ha
          change a ≤ w + 1 - (qB_c.2.alpha i).card; omega
        have hproj_le : BKCharLe (projectChar w W true qB' (BT.bag x) (BT.bAdhesion x) hX_B hqB'_val)
            (projectChar w W true qB (BT.bag x) (BT.bAdhesion x) hX_B hqB) := by
          have hfun : ∀ (q₁ q₂ : BKState w W) (he : q₁ = q₂) (h1 : q₁.IsValid (BT.bag x).card) (h2 : q₂.IsValid (BT.bag x).card),
              projectChar w W true q₁ (BT.bag x) (BT.bAdhesion x) hX_B h1 =
              projectChar w W true q₂ (BT.bag x) (BT.bAdhesion x) hX_B h2 := by
            rintro q₁ _ rfl _ _; rfl
          rw [hfun qB qB_c hqB_eq hqB hqB_c_val]
          have hmono : ∀ (m₀ : Fin (bkMaxNodes W + 1)) (par₀ : Fin m₀.1 → Option (Fin m₀.1))
              (alp₀ : Fin m₀.1 → Finset (Fin (W + 1))) (sq₁ sq₂ : Fin m₀.1 → BKTypicalSeq w)
              (h1 : BKState.IsValid (⟨m₀, ⟨par₀, alp₀, sq₁⟩⟩ : BKState w W) (BT.bag x).card)
              (h2 : BKState.IsValid (⟨m₀, ⟨par₀, alp₀, sq₂⟩⟩ : BKState w W) (BT.bag x).card),
              (∀ j, ExtLe (sq₁ j).1 (sq₂ j).1) →
              BKCharLe (projectChar w W true ⟨m₀, ⟨par₀, alp₀, sq₁⟩⟩ (BT.bag x) (BT.bAdhesion x) hX_B h1)
                (projectChar w W true ⟨m₀, ⟨par₀, alp₀, sq₂⟩⟩ (BT.bag x) (BT.bAdhesion x) hX_B h2) := by
            intro m₀ par₀ alp₀ sq₁ sq₂ h1 h2 hle_sq
            by_cases hX_ne : (BT.bAdhesion x).Nonempty
            · simp only [projectChar, hX_ne, ↓reduceDIte]
              have hcomp_mono : ∀ (L₁ L₂ : LabeledTrunkData (Fin m₀.1)) (hL : L₁ = L₂)
                  (hc1 : L₁.X.card ≤ W + 1) (hc2 : L₂.X.card ≤ W + 1)
                  (f₁ f₂ : Fin m₀.1 → List ℕ) (hne1 hne2 hbd1 hbd2),
                  (∀ j, ExtLe (f₁ j) (f₂ j)) →
                  BKCharLe (L₁.compress (w := w) (W := W) hc1 f₁ hne1 hbd1)
                    (L₂.compress (w := w) (W := W) hc2 f₂ hne2 hbd2) := by
                rintro L₁ _ rfl _ _ f₁ f₂ _ _ _ _ hf
                dsimp only [LabeledTrunkData.compress, BKCharLe]
                refine ⟨Equiv.refl _, fun _ => by simp, fun _ => rfl, fun i => ?_⟩
                change ExtLe (typicalSeq ((L₁.segPath (L₁.headEquiv.symm i).1).flatMap f₁))
                  (typicalSeq ((L₁.segPath (L₁.headEquiv.symm i).1).flatMap f₂))
                exact (extLe_iff_typicalSeq _ _).mp (extLe_flatMap _ (fun j _ => hf j))
              exact hcomp_mono
                (stateTrunkData (⟨m₀, ⟨par₀, alp₀, sq₁⟩⟩ : BKState w W) hX_B hX_ne h1)
                (stateTrunkData (⟨m₀, ⟨par₀, alp₀, sq₂⟩⟩ : BKState w W) hX_B hX_ne h2)
                rfl _ _ _ _ _ _ _ _ (fun j => extLe_map_add _ (hle_sq j))
            · simp only [projectChar, hX_ne, ↓reduceDIte]; exact bkCharLe_refl _
          exact hmono qB_c.1 qB_c.2.parent qB_c.2.alpha seq' qB_c.2.seq hqB'_val hqB_c_val
            (fun j => (hnode_c j).choose_spec.2.2.2)
        exact ⟨qB', hqB'_val, hcov', hjoin', hproj_le⟩
      · have h1 : qyB = emptyBKState w W := by simp [qyB, extractChar, hB_ne]
        have h2 : qzB = emptyBKState w W := by simp [qzB, extractChar, hB_ne]
        have h3 : qB = emptyBKState w W := by simp [qB, extractChar, hB_ne]
        refine ⟨qB, hqB, hcov, ?_, bkCharLe_refl _⟩
        rw [h1, h2, h3]
        exact ⟨Equiv.refl _, Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨qB', hqB', hcov', hjoin', hproj_le⟩ := hex_qB'
    -- 4. `projectChar true qB' B X ≼ projectChar true qB B X ≃ target x`!
    have hiso_x := projectChar_extractChar_iso w W true (Dx x) (hDx x) (hwx x)
      (Dx x) (hDx x) (hwx x) rfl hB_Vx (hB_le x) hX_B (BT.inducedBG hBT x).bnd_sub
      (fun _ => rfl)
      (fun u => by
        simp only [↓reduceIte]
        have hdisj : Disjoint ((Dx x).bag u \ BT.bag x) (((Dx x).bag u ∩ BT.bag x) \ BT.bAdhesion x) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
        have hunion : (Dx x).bag u \ BT.bAdhesion x =
            ((Dx x).bag u \ BT.bag x) ∪ (((Dx x).bag u ∩ BT.bag x) \ BT.bAdhesion x) := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          by_cases hvB : v ∈ BT.bag x <;> tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj])
    exact ⟨projectChar w W true qB' (BT.bag x) (BT.bAdhesion x) hX_B hqB',
      ⟨hX_B, hY_B, hZ_B, qyB, qzB, qB', hqyB, hqzB, hqB', hcov',
       bkCharLe_trans hle_y hiso_y.2, bkCharLe_trans hle_z hiso_z.2, hjoin', rfl⟩,
      bkCharLe_trans hproj_le hiso_x.1⟩
  -- Build the run `ρ` by induction on `n = max height`!
  have hex : ∀ n : ℕ, ∃ ρ : V → BKState w W,
      (∀ x : V, BT.tree.height x ≤ n → BKCharLe (ρ x) (target x)) ∧
      (∀ l : V, BT.tree.height l ≤ n → BT.tree.children l = ∅ →
        (bkAutomaton w W).init (BT.inducedBG hBT l) (ρ l)) ∧
      (∀ x y : V, BT.tree.height x ≤ n → BT.tree.children x = {y} →
        (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ y) none (ρ x)) ∧
      (∀ x y z : V, BT.tree.height x ≤ n → y ≠ z → BT.tree.children x = {y, z} →
        (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
          (BT.edges x) (ρ y) (some (ρ z)) (ρ x) ∨
        (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion z) (BT.bAdhesion y)
          (BT.edges x) (ρ z) (some (ρ y)) (ρ x)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => emptyBKState w W, ?_, ?_, ?_, ?_⟩
      · intro x hx; exfalso; have := BT.tree.one_le_height x; omega
      · intro l hl _; exfalso; have := BT.tree.one_le_height l; omega
      · intro x _ hx _; exfalso; have := BT.tree.one_le_height x; omega
      · intro x _ _ hx _ _; exfalso; have := BT.tree.one_le_height x; omega
    | succ n ih =>
      obtain ⟨ρ₀, h0_le, h0_leaf, h0_one, h0_two⟩ := ih
      -- Define choice at height `n + 1`:
      have hleaf_step : ∀ l : V, BT.tree.children l = ∅ →
          ∃ q_l : BKState w W, (bkAutomaton w W).init (BT.inducedBG hBT l) q_l ∧ BKCharLe q_l (target l) := by
        intro l hl
        have hVl : (BT.inducedBG hBT l).verts = BT.bag l := inducedBG_verts_leaf hBT hl
        have hVl_le : (BT.inducedBG hBT l).verts.card ≤ W + 1 := hVl ▸ hB_le l
        let qB := extractChar w W (Dx l) (hDx l) (hwx l) (BT.inducedBG hBT l).verts (Finset.Subset.refl _) hVl_le
        have hqB := extractChar_isValid w W (Dx l) (hDx l) (hwx l) (BT.inducedBG hBT l).verts (Finset.Subset.refl _) hVl_le
        have hcov : ∀ u ∈ (BT.inducedBG hBT l).verts, ∀ v ∈ (BT.inducedBG hBT l).verts,
            (BT.inducedBG hBT l).G.Adj u v →
            ∃ i : Fin qB.1.1, u ∈ decodeBnd (BT.inducedBG hBT l).verts (qB.2.alpha i) ∧
              v ∈ decodeBnd (BT.inducedBG hBT l).verts (qB.2.alpha i) :=
          fun u hu v hv hadj => extractChar_covers_edge (Dx l) (hDx l) (hwx l) (Finset.Subset.refl _) hVl_le hu hv hadj
        have hiso := projectChar_extractChar_iso w W true (Dx l) (hDx l) (hwx l)
          (Dx l) (hDx l) (hwx l) rfl (Finset.Subset.refl _) hVl_le
          (BT.inducedBG hBT l).bnd_sub (BT.inducedBG hBT l).bnd_sub
          (fun _ => rfl)
          (fun u => by
            simp only [↓reduceIte]
            have hsub : (Dx l).bag u ⊆ (BT.inducedBG hBT l).verts := (hDx l).1 u
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty, zero_add,
              Finset.inter_eq_left.mpr hsub])
        exact ⟨projectChar w W true qB (BT.inducedBG hBT l).verts (BT.inducedBG hBT l).bnd
            (BT.inducedBG hBT l).bnd_sub hqB,
          ⟨(BT.inducedBG hBT l).bnd_sub, qB, hqB, hcov, rfl⟩,
          hiso.1⟩
      have hnode_val : ∀ x : V, BT.tree.height x = n + 1 →
          ∃ q_x : BKState w W,
            BKCharLe q_x (target x) ∧
            (BT.tree.children x = ∅ → (bkAutomaton w W).init (BT.inducedBG hBT x) q_x) ∧
            (∀ y, BT.tree.children x = {y} →
              (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) ∅ (BT.edges x) (ρ₀ y) none q_x) ∧
            (∀ y z, y ≠ z → BT.tree.children x = {y, z} →
              (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion y) (BT.bAdhesion z)
                (BT.edges x) (ρ₀ y) (some (ρ₀ z)) q_x ∨
              (bkAutomaton w W).trans (BT.bag x) (BT.bAdhesion x) (BT.bAdhesion z) (BT.bAdhesion y)
                (BT.edges x) (ρ₀ z) (some (ρ₀ y)) q_x) := by
        intro x hx
        rcases BT.tree.binary_children_cases hbin x with hleaf | ⟨y₀, hy₀⟩ | ⟨y₀, z₀, hne₀, hyz₀⟩
        · obtain ⟨q_x, hinit, hle⟩ := hleaf_step x hleaf
          refine ⟨q_x, hle, fun _ => hinit,
            fun y hy => by rw [hleaf] at hy; exact absurd hy.symm (Finset.singleton_ne_empty y),
            fun y z _ hyz => by rw [hleaf] at hyz; exact absurd hyz.symm (Finset.insert_ne_empty y {z})⟩
        · have hy_lt : BT.tree.height y₀ ≤ n := by
            have := hch_lt (x := x) (y := y₀) (by rw [hy₀]; simp); omega
          obtain ⟨q_x, htr, hle⟩ := hone_step x y₀ hy₀ (ρ₀ y₀) (h0_le y₀ hy_lt)
          refine ⟨q_x, hle,
            fun h0 => by rw [hy₀] at h0; exact absurd h0 (Finset.singleton_ne_empty y₀),
            fun y hy => by
              have hy_eq : y = y₀ := Finset.singleton_inj.mp (hy.symm.trans hy₀)
              subst hy_eq; exact htr,
            fun y z hne hyz => by
              exfalso
              have h1 : (BT.tree.children x).card = 1 := by rw [hy₀]; simp
              have h2 : (BT.tree.children x).card = 2 := by rw [hyz, Finset.card_pair hne]
              omega⟩
        · have hy_lt : BT.tree.height y₀ ≤ n := by have := hch_lt (x := x) (y := y₀) (by rw [hyz₀]; simp); omega
          have hz_lt : BT.tree.height z₀ ≤ n := by have := hch_lt (x := x) (y := z₀) (by rw [hyz₀]; simp); omega
          obtain ⟨q_x, htr, hle⟩ := htwo_step x y₀ z₀ hne₀ hyz₀ (ρ₀ y₀) (ρ₀ z₀) (h0_le y₀ hy_lt) (h0_le z₀ hz_lt)
          refine ⟨q_x, hle,
            fun h0 => by rw [hyz₀] at h0; exact absurd h0 (Finset.insert_ne_empty y₀ {z₀}),
            fun y hy => by
              exfalso
              have h1 : (BT.tree.children x).card = 1 := by rw [hy]; simp
              have h2 : (BT.tree.children x).card = 2 := by rw [hyz₀, Finset.card_pair hne₀]
              omega,
            fun y z hne hyz => by
              have hpair : ({y, z} : Finset V) = {y₀, z₀} := hyz.symm.trans hyz₀
              have hy_in : y ∈ ({y₀, z₀} : Finset V) := by rw [← hpair]; simp
              have hz_in : z ∈ ({y₀, z₀} : Finset V) := by rw [← hpair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in hz_in
              rcases hy_in with rfl | rfl
              · rcases hz_in with rfl | rfl
                · exact absurd rfl hne
                · exact Or.inl htr
              · rcases hz_in with rfl | rfl
                · exact Or.inr htr
                · exact absurd rfl hne⟩
      let ρ : V → BKState w W := fun x =>
        if hx : BT.tree.height x = n + 1 then (hnode_val x hx).choose else ρ₀ x
      have hρ_le : ∀ w, BT.tree.height w ≤ n → ρ w = ρ₀ w := fun w hw => by
        have hne : BT.tree.height w ≠ n + 1 := by omega
        simp [ρ, hne]
      refine ⟨ρ, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxn : BT.tree.height x ≤ n
        · rw [hρ_le x hxn]; exact h0_le x hxn
        · have hx1 : BT.tree.height x = n + 1 := by omega
          simp only [ρ, hx1, ↓reduceDIte]
          exact (hnode_val x hx1).choose_spec.1
      · intro l hl hleaf
        by_cases hln : BT.tree.height l ≤ n
        · rw [hρ_le l hln]; exact h0_leaf l hln hleaf
        · have hl1 : BT.tree.height l = n + 1 := by omega
          simp only [ρ, hl1, ↓reduceDIte]
          exact (hnode_val l hl1).choose_spec.2.1 hleaf
      · intro x y hx hch
        have hy_le : BT.tree.height y ≤ n := by
          have := hch_lt (x := x) (y := y) (by rw [hch]; simp); omega
        rw [hρ_le y hy_le]
        by_cases hxn : BT.tree.height x ≤ n
        · rw [hρ_le x hxn]; exact h0_one x y hxn hch
        · have hx1 : BT.tree.height x = n + 1 := by omega
          simp only [ρ, hx1, ↓reduceDIte]
          exact (hnode_val x hx1).choose_spec.2.2.1 y hch
      · intro x y z hx hne hch
        have hy_le : BT.tree.height y ≤ n := by have := hch_lt (x := x) (y := y) (by rw [hch]; simp); omega
        have hz_le : BT.tree.height z ≤ n := by have := hch_lt (x := x) (y := z) (by rw [hch]; simp); omega
        rw [hρ_le y hy_le, hρ_le z hz_le]
        by_cases hxn : BT.tree.height x ≤ n
        · rw [hρ_le x hxn]; exact h0_two x y z hxn hne hch
        · have hx1 : BT.tree.height x = n + 1 := by omega
          simp only [ρ, hx1, ↓reduceDIte]
          exact (hnode_val x hx1).choose_spec.2.2.2 y z hne hch
  let hMax := Finset.univ.sup BT.tree.height
  obtain ⟨ρ, hle_all, hleaf_all, hone_all, htwo_all⟩ := hex hMax
  have hle_max : ∀ x : V, BT.tree.height x ≤ hMax := fun x => Finset.le_sup (Finset.mem_univ x)
  refine ⟨ρ, ⟨fun l hl => hleaf_all l (hle_max l) hl,
              fun x y hch => hone_all x y (hle_max x) hch,
              fun x y z hne hch => htwo_all x y z (hle_max x) hne hch⟩, ?_⟩
  -- At the root, `BT.bAdhesion BT.tree.root = BG.bnd = ∅`, so `target root = emptyBKState w W`,
  -- and `BKCharLe (ρ root) (emptyBKState w W)` forces `ρ root = emptyBKState w W`!
  have hroot_adh : BT.bAdhesion BT.tree.root = ∅ := by
    rw [BT.bAdhesion_root, hBT.2.2, hBG_bnd]
  have htarget_root : target BT.tree.root = emptyBKState w W := by
    have hnot : ¬ (BT.bAdhesion BT.tree.root).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hroot_adh
    simp [target, extractChar, hnot]
  obtain ⟨e, _, _, _⟩ := htarget_root ▸ hle_all BT.tree.root (hle_max BT.tree.root)
  have h0 : (ρ BT.tree.root).1.1 = 0 := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_fin, emptyBKState] at hcard; exact hcard
  exact bkState_eq_empty_of_fst_zero h0

/-- **`[Dyn2023, Appendix A.2, Lemma A.3]` (Bodlaender–Kloks treewidth automaton, `[BK96, §§3–5]`):**
For every `w, W : ℕ`, the nondeterministic tree decomposition automaton `bkAutomaton w W` over the
finite computable state space `BKState w W` (bounded by `bkState_card_le`) accepts a binary
width-`≤ W` boundaried tree decomposition `BT` of a boundaryless graph `BG` (`BG.bnd = ∅`) if and
only if `BG` has treewidth at most `w`. -/
theorem lemma_A_3 (w W : ℕ) {BG : BoundariedGraph} (BT : BoundariedTD V)
    (hBT : BT.IsBoundariedTD BG) (hbin : BT.tree.IsBinary) (hW : BT.WidthAtMost W)
    (hBG_bnd : BG.bnd = ∅) :
    (bkAutomaton w W).Accepts BT hBT ↔ TreewidthAtMost BG.G BG.verts w := by
  constructor
  · rintro ⟨ρ, hρ, _⟩
    have hreal_root := bkAutomaton_sound w W BT hBT hbin hρ BT.tree.root
    obtain ⟨n, D, hD, hw⟩ := realizes_treewidthAtMost hreal_root
    obtain ⟨hverts, hadj⟩ := inducedBG_root_eq hBT
    refine ⟨n, D, ?_, hw⟩
    rw [hverts] at hD
    refine ⟨hD.1, hD.2.1, fun u hu v hv h => hD.2.2.1 u hu v hv ((hadj u hu v hv).mpr h), hD.2.2.2⟩
  · exact bkAutomaton_complete w W BT hBT hbin hW hBG_bnd

end LemmaA3Proof

end MinorDecomp.Dyn
