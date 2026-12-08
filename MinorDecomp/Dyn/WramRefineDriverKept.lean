module

public import MinorDecomp.Dyn.WramRefineGraftSpec

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# What the graft gives, and the nodes it keeps

After the graft of step 6, the arrays hold a new decomposition `D'` (`RefGraftOut`). This file
proves two things about it that the rest of `refRefine` needs.

* `RefGraftOut.props`: `D'` is a binary decomposition of `G` of width at most `leanDynWidth k`,
  and the potential drops as `RefPotentialDrop` says. This is Lemma 5.23
  (`RefGraftPre.final_props`) moved along the isomorphism between `D'` and the refined
  decomposition.
* `refKept_eq`: below a node that the graft keeps, nothing changed. The children of a kept node
  are kept, since the parent of a listed node is listed (`RefNewOrderOk.parent_mem`). So the
  whole subtree is kept, and by induction on the height the run of any symmetric automaton, the
  size of the subtree and the vertices of the subtree are as in `D`. The rebuild uses this: it
  only recomputes the listed nodes, and reuses the old values at the kept ones.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftOutProps

/-- **The output of the graft is valid and lowers the potential.** By `RefGraftOut.refined`, `D'`
is isomorphic to the refined decomposition for some choice, and that decomposition has the
properties of Lemma 5.23 (`RefGraftPre.final_props`). An isomorphism keeps validity, binarity,
width and potential (`RefGraftTDIso`). -/
theorem RefGraftOut.props {d : RefGraftIn} {h' : DynHdr} {a' : DynTDArrays} {m' : ℕ}
    {D' : AnnotatedTD (Fin m')} {nid' : Fin m' → ℕ} {ord : List ℕ}
    (ho : RefGraftOut d h' a' D' nid' ord) (hp : RefGraftPre d) :
    D'.toRootedTD.IsRootedTD d.G (Finset.range d.n) ∧ D'.tree.IsBinary ∧
      D'.toRootedTD.WidthAtMost (leanDynWidth d.k) ∧
      RefPotentialDrop d.M d.k d.D.toRootedTD hp.isAnn.1 d.W.toFinset D'.toRootedTD := by
  obtain ⟨leafOf, xsOf, hc, ⟨e⟩⟩ := ho.refined hp
  obtain ⟨g1, g2, g3, g4⟩ := hp.final_props hc
  refine ⟨e.isRootedTD_iff.mpr g1, e.isBinary_iff.mpr g2, (e.widthAtMost_iff _).mpr g3, d.X,
    hp.closure, ?_⟩
  rw [e.tdPotential_eq]
  exact g4

end RefGraftOutProps

section RefKept

variable {m m' : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} {D' : AnnotatedTD (Fin m')}
  {nid' : Fin m' → ℕ} {ord : List ℕ}

/-- The vertices of a subtree are the bag of its root and the vertices of the subtrees of its
children (`subtree_eq_insert_biUnion_children`). -/
lemma refBags_subtree {V : Type*} [Fintype V] [DecidableEq V] (D : RootedTD V) (v : V) :
    D.bags (D.tree.subtree v) =
      D.bag v ∪ (D.tree.children v).biUnion fun c => D.bags (D.tree.subtree c) := by
  unfold RootedTD.bags
  rw [D.tree.subtree_eq_insert_biUnion_children v, Finset.biUnion_insert,
    Finset.biUnion_biUnion]

/-- The subtree of a leaf is the leaf alone. -/
lemma refSubtree_leaf {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) {v : V}
    (hv : T.children v = ∅) : T.subtree v = {v} := by
  rw [T.subtree_eq_insert_biUnion_children v, hv, Finset.biUnion_empty]
  rfl

/-- The children of a node outside the list are outside the list too, since the parent of a
listed node is listed. -/
lemma RefNewOrderOk.child_not_mem (hord : RefNewOrderOk D nid D' nid' ord) {y c : Fin m'}
    (hy : nid' y ∉ ord) (hc : D'.tree.parent c = some y) : nid' c ∉ ord :=
  fun h => hy (hord.parent_mem c y hc h)

/-- A child `c'` of a kept node `y` (kept as `x`) is outside the list and is kept as a child of
`x`. The child of `x` with the slot of `c'` is the node that `c'` is kept as, since the slots of
`D` are distinct. -/
lemma refKept_child (hord : RefNewOrderOk D nid D' nid' ord) (hinj : Function.Injective nid)
    {x : Fin m} {y : Fin m'} (hy : nid' y ∉ ord) (hk : RefKeptNode D nid D' nid' x y)
    {c' : Fin m'} (hc' : D'.tree.parent c' = some y) :
    ∃ c : Fin m, D.tree.parent c = some x ∧ nid' c' ∉ ord ∧ RefKeptNode D nid D' nid' c c' := by
  have hc'n := hord.child_not_mem hy hc'
  obtain ⟨c, hcn, hcp⟩ := hk.children_new c' hc'
  obtain ⟨x', hk'⟩ := hord.kept c' hc'n
  have hx' : x' = c := hinj (hk'.nid_eq.symm.trans hcn.symm)
  subst hx'
  exact ⟨x', hcp, hc'n, hk'⟩

/-- A child `c` of `x`, for a node `y` kept as `x`, has the slot of a child of `y`
(`RefKeptNode.children_old`), so the slot of a member of `S` when `S` is the set of children of
`y`. -/
lemma refKept_child_old {x : Fin m} {y : Fin m'}
    (hk : RefKeptNode D nid D' nid' x y) {S : Finset (Fin m')}
    (hS : D'.tree.children y = S) {c : Fin m} (hc : D.tree.parent c = some x) :
    ∃ c' ∈ S, nid' c' = nid c := by
  obtain ⟨c', hc'n, hc'p⟩ := hk.children_old c hc
  exact ⟨c', hS ▸ (D'.tree.mem_children_iff).mpr hc'p, hc'n⟩

/-- **Below a kept node nothing changed.** For a node `y` of `D'` outside the list, kept as the
node `x` of `D`, the run of a symmetric automaton at `y` is its run at `x`, and so are the size
of the subtree and the vertices of the subtree.

The proof goes by induction on the height of `y`. The children of `y` are kept as the children
of `x` (`refKept_child`, `refKept_child_old`), with smaller heights. The bag, the edges and the
adhesion of `y` are those of `x` (`RefKeptNode`), so the run equation at `y` (`IsRun`) is the one
at `x`. At a leaf the subtrees are single nodes, so the induced graphs agree. -/
theorem refKept_eq {G : SimpleGraph ℕ} {VG : Finset ℕ} {ℓ : ℕ} {Q : Type*}
    (hord : RefNewOrderOk D nid D' nid' ord) (hinj : Function.Injective nid)
    (hinj' : Function.Injective nid')
    (hD : D.IsAnnotatedTD G VG) (hbin : D.tree.IsBinary)
    (hD' : D'.IsAnnotatedTD G VG) (hbin' : D'.tree.IsBinary)
    (A : DetTDAutomaton ℓ Q) (hsym : A.IsSymmetric) {x : Fin m} {y : Fin m'}
    (hy : nid' y ∉ ord) (hk : RefKeptNode D nid D' nid' x y) :
    let BG : BoundariedGraph :=
      ⟨G, VG, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    A.run hsym (BoundariedTD.ofAnnotatedTD D') (BG := BG) ⟨hD', Finset.empty_subset _, rfl⟩
        hbin' y =
      A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hD, Finset.empty_subset _, rfl⟩
        hbin x ∧
    D'.tree.size y = D.tree.size x ∧
    D'.bags (D'.tree.subtree y) = D.bags (D.tree.subtree x) := by
  intro BG
  have hrun := A.run_isRun hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG)
    ⟨hD, Finset.empty_subset _, rfl⟩ hbin
  have hrun' := A.run_isRun hsym (BoundariedTD.ofAnnotatedTD D') (BG := BG)
    ⟨hD', Finset.empty_subset _, rfl⟩ hbin'
  have hch_lt : ∀ y c : Fin m', D'.tree.parent c = some y →
      D'.tree.height c < D'.tree.height y := by
    intro y c hc
    have hmem : c ∈ D'.tree.children y := (D'.tree.mem_children_iff).mpr hc
    have hheq := D'.tree.height_eq_succ_sup_children ⟨c, hmem⟩
    have hle : D'.tree.height c ≤ (D'.tree.children y).sup D'.tree.height :=
      Finset.le_sup (f := D'.tree.height) hmem
    wr_omega
  induction hH : D'.tree.height y using Nat.strongRecOn generalizing x y with
  | ind H ih =>
    have hbag : (BoundariedTD.ofAnnotatedTD D').bag y = (BoundariedTD.ofAnnotatedTD D).bag x :=
      hk.bag_eq
    have hedg : (BoundariedTD.ofAnnotatedTD D').edges y =
        (BoundariedTD.ofAnnotatedTD D).edges x := hk.edges_eq
    have hadh : ∀ {x₁ : Fin m} {y₁ : Fin m'}, RefKeptNode D nid D' nid' x₁ y₁ →
        (BoundariedTD.ofAnnotatedTD D').bAdhesion y₁ =
          (BoundariedTD.ofAnnotatedTD D).bAdhesion x₁ := by
      intro x₁ y₁ hk₁
      rw [BoundariedTD.bAdhesion_ofAnnotatedTD, BoundariedTD.bAdhesion_ofAnnotatedTD]
      exact hk₁.adhesion_eq
    -- the IH for a child `c'` of `y`
    have hchild : ∀ c' : Fin m', D'.tree.parent c' = some y →
        ∃ c : Fin m, D.tree.parent c = some x ∧ RefKeptNode D nid D' nid' c c' ∧
          A.run hsym (BoundariedTD.ofAnnotatedTD D') (BG := BG)
              ⟨hD', Finset.empty_subset _, rfl⟩ hbin' c' =
            A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG)
              ⟨hD, Finset.empty_subset _, rfl⟩ hbin c ∧
          D'.tree.size c' = D.tree.size c ∧
          D'.bags (D'.tree.subtree c') = D.bags (D.tree.subtree c) := by
      intro c' hc'
      obtain ⟨c, hcp, hc'n, hkc⟩ := refKept_child hord hinj hy hk hc'
      have hlt : D'.tree.height c' < H := hH ▸ hch_lt y c' hc'
      exact ⟨c, hcp, hkc, ih _ hlt hc'n hkc rfl⟩
    rcases D'.tree.binary_children_cases hbin' y with h0 | ⟨c', h1⟩ | ⟨c₁', c₂', hne', h2⟩
    · -- `y` is a leaf, so `x` is a leaf
      have h0x : D.tree.children x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        obtain ⟨c', hc', -⟩ := refKept_child_old hk h0 ((D.tree.mem_children_iff).mp hc)
        exact Finset.notMem_empty c' hc'
      have hs' := refSubtree_leaf D'.tree h0
      have hs := refSubtree_leaf D.tree h0x
      have hbags : D'.bags (D'.tree.subtree y) = D.bags (D.tree.subtree x) := by
        rw [hs', hs]
        unfold RootedTD.bags
        rw [Finset.singleton_biUnion, Finset.singleton_biUnion]
        exact hk.bag_eq
      refine ⟨?_, ?_, hbags⟩
      · rw [hrun'.1 y h0, hrun.1 x h0x]
        congr 1
        have hbg_ext : ∀ (a b : BoundariedGraph), a.G = b.G → a.verts = b.verts →
            a.bnd = b.bnd → a = b := by
          intro a b h1 h2 h3; cases a; cases b; simp_all
        apply hbg_ext
        · ext u v
          simp only [BoundariedTD.inducedBG]
          change (u ≠ v ∧ ∃ w ∈ D'.tree.subtree y, s(u, v) ∈ D'.edges w) ↔
            (u ≠ v ∧ ∃ w ∈ D.tree.subtree x, s(u, v) ∈ D.edges w)
          rw [hs', hs]
          simp only [Finset.mem_singleton, exists_eq_left, hk.edges_eq]
        · exact hbags
        · exact hadh hk
      · rw [D'.tree.size_eq_one_add_sum_children, D.tree.size_eq_one_add_sum_children, h0, h0x,
          Finset.sum_empty, Finset.sum_empty]
    · -- one child
      have hc'p : D'.tree.parent c' = some y :=
        (D'.tree.mem_children_iff).mp (h1 ▸ Finset.mem_singleton_self c')
      obtain ⟨c, hcp, hkc, hr, hsz, hbg⟩ := hchild c' hc'p
      have h1x : D.tree.children x = {c} := by
        ext c₂
        rw [Finset.mem_singleton, D.tree.mem_children_iff]
        constructor
        · intro hc₂
          obtain ⟨c₂', hc₂', hn⟩ := refKept_child_old hk h1 hc₂
          rw [Finset.mem_singleton.mp hc₂'] at hn
          exact hinj (hn.symm.trans hkc.nid_eq)
        · rintro rfl; exact hcp
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun'.2.1 y c' h1, hrun.2.1 x c h1x, hbag, hadh hk, hadh hkc, hedg, hr]
      · rw [D'.tree.size_eq_one_add_sum_children, D.tree.size_eq_one_add_sum_children, h1, h1x,
          Finset.sum_singleton, Finset.sum_singleton, hsz]
      · rw [refBags_subtree, refBags_subtree, h1, h1x, Finset.singleton_biUnion,
          Finset.singleton_biUnion, hbg]
        exact congrArg (· ∪ D.bags (D.tree.subtree c)) hk.bag_eq
    · -- two children
      have hp₁ : D'.tree.parent c₁' = some y :=
        (D'.tree.mem_children_iff).mp (h2 ▸ Finset.mem_insert_self c₁' {c₂'})
      have hp₂ : D'.tree.parent c₂' = some y :=
        (D'.tree.mem_children_iff).mp
          (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂'))
      obtain ⟨c₁, hcp₁, hk₁, hr₁, hsz₁, hbg₁⟩ := hchild c₁' hp₁
      obtain ⟨c₂, hcp₂, hk₂, hr₂, hsz₂, hbg₂⟩ := hchild c₂' hp₂
      have hne : c₁ ≠ c₂ := by
        intro h
        apply hne'
        apply hinj'
        rw [hk₁.nid_eq, hk₂.nid_eq, h]
      have h2x : D.tree.children x = {c₁, c₂} := by
        ext c
        rw [Finset.mem_insert, Finset.mem_singleton, D.tree.mem_children_iff]
        constructor
        · intro hc
          obtain ⟨c', hc', hn⟩ := refKept_child_old hk h2 hc
          rcases Finset.mem_insert.mp hc' with rfl | hc'
          · exact Or.inl (hinj (hn.symm.trans hk₁.nid_eq))
          · rw [Finset.mem_singleton.mp hc'] at hn
            exact Or.inr (hinj (hn.symm.trans hk₂.nid_eq))
        · rintro (rfl | rfl)
          · exact hcp₁
          · exact hcp₂
      refine ⟨?_, ?_, ?_⟩
      · have ex : A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG)
              ⟨hD, Finset.empty_subset _, rfl⟩ hbin x =
            A.trans ((BoundariedTD.ofAnnotatedTD D).bag x)
              ((BoundariedTD.ofAnnotatedTD D).bAdhesion x)
              ((BoundariedTD.ofAnnotatedTD D).bAdhesion c₁)
              ((BoundariedTD.ofAnnotatedTD D).bAdhesion c₂)
              ((BoundariedTD.ofAnnotatedTD D).edges x)
              (A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG)
                ⟨hD, Finset.empty_subset _, rfl⟩ hbin c₁)
              (some (A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG)
                ⟨hD, Finset.empty_subset _, rfl⟩ hbin c₂)) := by
          rcases hrun.2.2 x c₁ c₂ hne h2x with h | h
          · exact h
          · rw [h, hsym]
        rcases hrun'.2.2 y c₁' c₂' hne' h2 with h | h
        · rw [h, ex, hbag, hadh hk, hadh hk₁, hadh hk₂, hedg, hr₁, hr₂]
        · rw [h, ex, hbag, hadh hk, hadh hk₁, hadh hk₂, hedg, hr₁, hr₂, hsym]
      · rw [D'.tree.size_eq_one_add_sum_children, D.tree.size_eq_one_add_sum_children, h2, h2x,
          Finset.sum_pair hne', Finset.sum_pair hne, hsz₁, hsz₂]
      · rw [refBags_subtree, refBags_subtree, h2, h2x, Finset.biUnion_insert,
          Finset.biUnion_insert, Finset.singleton_biUnion, Finset.singleton_biUnion, hbg₁, hbg₂,
          hk.bag_eq]

/-- The component of a kept node is its component in `D`: the vertices of the subtrees agree
(`refKept_eq`), and so do the adhesions (`RefKeptNode.adhesion_eq`). -/
lemma refKept_component {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (hord : RefNewOrderOk D nid D' nid' ord) (hinj : Function.Injective nid)
    (hinj' : Function.Injective nid')
    (hD : D.IsAnnotatedTD G VG) (hbin : D.tree.IsBinary)
    (hD' : D'.IsAnnotatedTD G VG) (hbin' : D'.tree.IsBinary) {x : Fin m} {y : Fin m'}
    (hy : nid' y ∉ ord) (hk : RefKeptNode D nid D' nid' x y) :
    D'.component y = D.component x := by
  have h := (refKept_eq (ℓ := 0) hord hinj hinj' hD hbin hD' hbin'
    ⟨fun _ => True, fun _ => (), fun _ _ _ _ _ _ _ => ()⟩ (fun _ _ _ _ _ _ _ => rfl) hy hk).2.2
  unfold RootedTD.component
  rw [h, hk.adhesion_eq]

end RefKept

end MinorDecomp.Dyn
