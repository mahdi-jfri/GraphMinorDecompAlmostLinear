module

public import MinorDecomp.Dyn.WramRefineDriverKept
public import MinorDecomp.Dyn.WramRefineDriverRebuild
public import MinorDecomp.Dyn.WramShrinkRebuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The rebuild after the graft: its precondition and its result

After the graft, the arrays hold the new decomposition `D'` with node names `nid'`
(`RefActiveRep`), and the list `ord` names the nodes whose heights, sizes and states are out of
date, each before its parent. Every other node has its old values, and they are exact for `D'`
(`refKept_eq`). The rebuild `tdRebuildBottomUp` recomputes the listed nodes in order. This file
proves, for any symmetric automaton:

* `refRebuildInv_stats`: once the rebuild has done the first `i` nodes of the list, every node
  that is done or not listed holds its exact height, size, component size and state. The proof
  goes by induction on the height: a child of a done node is done before it or is not listed.
* `refRebuildPre_generic`: the precondition `TdRebuildPre` of the rebuild along `ord`, given the
  precondition of the evaluator at every node.

Then the two instances: `refClRebuildPre` for the closure automaton and `refWitRebuildPre` for
the witness automaton.

The rebuild names the nodes by their slots. `refHbOf D nid x` is the graph of the bag at the slot
`x`, and `refQOf nid ρ q0 x` the state there, for the node of `D` with name `x`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section RefRebuildSlots

variable {m : ℕ}

/-- The graph of the bag at the slot `x`: the bag and the edges of the node of `D` with name `x`,
and the empty graph at a slot of no node. -/
noncomputable def refHbOf (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (x : ℕ) : FinGraph :=
  if h : ∃ v, nid v = x then bagFinGraph (D.bag h.choose) (D.edges h.choose) else ⟨∅, ∅⟩

/-- The state at the slot `x`: the state `ρ v` of the node `v` with name `x`, and `q0` at a slot
of no node. -/
noncomputable def refQOf {Q : Type*} (nid : Fin m → ℕ) (ρ : Fin m → Q) (q0 : Q) (x : ℕ) : Q :=
  if h : ∃ v, nid v = x then ρ h.choose else q0

lemma refHbOf_nid {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} (hinj : Function.Injective nid)
    (v : Fin m) : refHbOf D nid (nid v) = bagFinGraph (D.bag v) (D.edges v) := by
  have h : ∃ w, nid w = nid v := ⟨v, rfl⟩
  rw [refHbOf, dite_eq_left_of_eq_true (eq_true h), hinj h.choose_spec]

lemma refQOf_nid {Q : Type*} {nid : Fin m → ℕ} {ρ : Fin m → Q} {q0 : Q}
    (hinj : Function.Injective nid) (v : Fin m) : refQOf nid ρ q0 (nid v) = ρ v := by
  have h : ∃ w, nid w = nid v := ⟨v, rfl⟩
  rw [refQOf, dite_eq_left_of_eq_true (eq_true h), hinj h.choose_spec]

variable {n k : ℕ} {G : SimpleGraph ℕ} {h : DynHdr} {a : DynTDArrays} {D : AnnotatedTD (Fin m)}
  {nid : Fin m → ℕ}

/-- The adhesion that the rebuild computes from the parent link and the bags is the adhesion of
the node. -/
lemma refAdh_eq (hrep : RefActiveRep n k G h a D nid) (v : Fin m) :
    (if a.par.getD (nid v) h.cap = h.cap then ∅
      else (refHbOf D nid (nid v)).verts ∩ (refHbOf D nid (a.par.getD (nid v) h.cap)).verts) =
      D.toRootedTD.adhesion v := by
  have hpar := hrep.parent_eq v
  cases hp : D.tree.parent v with
  | none =>
    rw [hp] at hpar; dsimp only at hpar
    rw [hpar]; simp [RootedTD.adhesion, hp]
  | some p =>
    rw [hp] at hpar; dsimp only at hpar
    have hp_ne : nid p ≠ h.cap := (hrep.nid_lt p).ne
    simp only [hpar, hp_ne, ↓reduceIte, refHbOf_nid hrep.nid_inj, bagFinGraph,
      RootedTD.adhesion, hp]

/-- The children of `v` in the order of `tdChildOrder`: none, one, or two distinct ones, named by
the slots that `tdChildOrder` picks. -/
lemma refChildOrder_spec (hrep : RefActiveRep n k G h a D nid) (v : Fin m) :
    (tdChildOrder h.cap (a.left.getD (nid v) h.cap) (a.right.getD (nid v) h.cap) =
        (0, h.cap, h.cap) ∧ D.tree.children v = ∅) ∨
    (∃ y, tdChildOrder h.cap (a.left.getD (nid v) h.cap) (a.right.getD (nid v) h.cap) =
        (1, nid y, h.cap) ∧ D.tree.children v = {y}) ∨
    (∃ y z, y ≠ z ∧ tdChildOrder h.cap (a.left.getD (nid v) h.cap) (a.right.getD (nid v) h.cap) =
        (2, nid y, nid z) ∧ D.tree.children v = {y, z}) := by
  have hch := hrep.children_eq v
  dsimp only at hch
  obtain ⟨h00, h10, h01, h11, hl_le, hr_le⟩ := hch
  by_cases hl : a.left.getD (nid v) h.cap < h.cap <;>
    by_cases hr : a.right.getD (nid v) h.cap < h.cap
  · obtain ⟨y, z, hyz, hy, hz, hc⟩ := h11 hl hr
    refine Or.inr (Or.inr ⟨y, z, hyz, ?_, hc⟩)
    simp only [tdChildOrder, hl, hr, ↓reduceIte, hy, hz]
  · obtain ⟨y, hy, hc⟩ := h10 hl (by wr_omega)
    refine Or.inr (Or.inl ⟨y, ?_, hc⟩)
    simp only [tdChildOrder, hl, hr, ↓reduceIte, hy]
  · obtain ⟨z, hz, hc⟩ := h01 (by wr_omega) hr
    refine Or.inr (Or.inl ⟨z, ?_, hc⟩)
    simp only [tdChildOrder, hl, hr, ↓reduceIte, hz]
  · refine Or.inl ⟨?_, h00 (by wr_omega) (by wr_omega)⟩
    simp only [tdChildOrder, hl, hr, ↓reduceIte]

/-- A slot below `cap` in the left or right array of `v` is the slot of a child of `v`. -/
lemma refLink_child (hrep : RefActiveRep n k G h a D nid) (v : Fin m) {s : ℕ}
    (hs : s = a.left.getD (nid v) h.cap ∨ s = a.right.getD (nid v) h.cap) (hlt : s < h.cap) :
    ∃ y, nid y = s ∧ D.tree.parent y = some v := by
  have hch := hrep.children_eq v
  dsimp only at hch
  obtain ⟨h00, h10, h01, h11, hl_le, hr_le⟩ := hch
  have hpar : ∀ {y : Fin m} {S : Finset (Fin m)}, D.tree.children v = S → y ∈ S →
      D.tree.parent y = some v := fun hS hy => (D.tree.mem_children_iff).mp (hS ▸ hy)
  by_cases hl : a.left.getD (nid v) h.cap < h.cap <;>
    by_cases hr : a.right.getD (nid v) h.cap < h.cap
  · obtain ⟨y, z, -, hy, hz, hc⟩ := h11 hl hr
    rcases hs with rfl | rfl
    · exact ⟨y, hy, hpar hc (by simp)⟩
    · exact ⟨z, hz, hpar hc (by simp)⟩
  · obtain ⟨y, hy, hc⟩ := h10 hl (by wr_omega)
    rcases hs with rfl | rfl
    · exact ⟨y, hy, hpar hc (by simp)⟩
    · wr_omega
  · obtain ⟨z, hz, hc⟩ := h01 (by wr_omega) hr
    rcases hs with rfl | rfl
    · wr_omega
    · exact ⟨z, hz, hpar hc (by simp)⟩
  · rcases hs with rfl | rfl <;> wr_omega

/-- A child of the node at place `j` of a bottom-up list is either not listed or listed before
`j`. -/
lemma refChild_before {ord : List ℕ}
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m),
      nid c = ord[i] → nid y = ord[j] → D.tree.parent c = some y → i < j)
    {v c : Fin m} {j : ℕ} (hj : j < ord.length) (hjv : ord.getD j 0 = nid v)
    (hc : D.tree.parent c = some v) :
    nid c ∉ ord ∨ ∃ j' < j, ord.getD j' 0 = nid c := by
  by_cases hmem : nid c ∈ ord
  · right
    obtain ⟨j', hj', hj'eq⟩ := List.getElem_of_mem hmem
    have hlt := hbu j' j hj' hj c v hj'eq.symm
      (by rw [← List.getD_eq_getElem _ 0 hj]; exact hjv.symm) hc
    exact ⟨j', hlt, by rw [List.getD_eq_getElem _ _ hj', hj'eq]⟩
  · exact Or.inl hmem

/-- The height of a child is below the height of its parent. -/
lemma refHeight_child_lt {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) {v c : V}
    (hc : T.parent c = some v) : T.height c < T.height v := by
  have hmem : c ∈ T.children v := (T.mem_children_iff).mpr hc
  have hheq := T.height_eq_succ_sup_children ⟨c, hmem⟩
  have hle : T.height c ≤ (T.children v).sup T.height := Finset.le_sup (f := T.height) hmem
  wr_omega

/-- The component of a node is the disjoint union of the components of its children and the part
of its bag outside its adhesion, so its size is the sum. -/
lemma refComponent_card {V : Type*} [Fintype V] [DecidableEq V] {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (v : V) :
    (AT.component v).card =
      (∑ c ∈ AT.tree.children v, (AT.component c).card) + (AT.bag v \ AT.adhesion v).card := by
  have hdecomp : AT.component v =
      (AT.tree.children v).biUnion AT.component ∪ (AT.bag v \ AT.adhesion v) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, RootedTD.component,
      RootedTD.mem_bags_iff]
    constructor
    · rintro ⟨⟨w, hw, huw⟩, hnot_adh⟩
      by_cases huv : u ∈ AT.bag v
      · exact Or.inr ⟨huv, hnot_adh⟩
      · left
        rw [AT.tree.subtree_eq_insert_biUnion_children, Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact absurd huw huv
        · rcases Finset.mem_biUnion.mp hw with ⟨c, hc, hwc⟩
          have hpc := (AT.tree.mem_children_iff).mp hc
          refine ⟨c, hc, ⟨w, hwc, huw⟩, fun hu_c => huv ?_⟩
          have hadh_c : AT.adhesion c ⊆ AT.bag v := by
            simp [RootedTD.adhesion, hpc]
          exact hadh_c hu_c
    · rintro (⟨c, hc, ⟨w, hwc, huw⟩, hnot_c⟩ | ⟨huv, hnot_adh⟩)
      · have hpc := (AT.tree.mem_children_iff).mp hc
        have hwv : w ∈ AT.tree.subtree v := by
          rw [AT.tree.subtree_eq_insert_biUnion_children]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hwc⟩)
        have hnot_v : u ∉ AT.bag v :=
          Finset.disjoint_left.mp (child_component_disjoint_parent_bag hAT.1 hpc)
            (Finset.mem_sdiff.mpr ⟨(AT.toRootedTD.mem_bags_iff).mpr ⟨w, hwc, huw⟩, hnot_c⟩)
        exact ⟨⟨w, hwv, huw⟩, fun ha => hnot_v (AT.adhesion_subset_bag v ha)⟩
      · exact ⟨⟨v, AT.tree.self_mem_subtree v, huv⟩, hnot_adh⟩
  have hdisj_ba : Disjoint ((AT.tree.children v).biUnion AT.component)
      (AT.bag v \ AT.adhesion v) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases Finset.mem_biUnion.mp hu1 with ⟨c, hc, huc⟩
    have hpar_c := (AT.tree.mem_children_iff).mp hc
    exact Finset.disjoint_left.mp (child_component_disjoint_parent_bag hAT.1 hpar_c) huc
      (Finset.mem_sdiff.mp hu2).1
  have hpw : Set.PairwiseDisjoint (AT.tree.children v : Set V) AT.component := by
    intro c1 hc1 c2 hc2 hne
    exact distinct_children_components_disjoint hAT.1
      ((AT.tree.mem_children_iff).mp hc1) ((AT.tree.mem_children_iff).mp hc2) hne
  rw [hdecomp, Finset.card_union_of_disjoint hdisj_ba, Finset.card_biUnion hpw]

end RefRebuildSlots

section RefRebuildStats

variable {m n k : ℕ} {G : SimpleGraph ℕ} {h : DynHdr} {a : DynTDArrays}
  {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}

/-- The values of a node that are exact for `D`: its height, its size, the size of its
component, and its state `q` as a row of `S` words. -/
def RefNodeExact {Q : Type*} (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop) (k S : ℕ)
    (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (dyn : TdDynArrays) (v : Fin m) (q : Q) :
    Prop :=
  dyn.hList.getD (nid v) 0 = D.tree.height v ∧ dyn.sList.getD (nid v) 0 = D.tree.size v ∧
    dyn.cList.getD (nid v) 0 = (D.component v).card ∧
    StateRep (dynEllAut k) (D.adhesion v) q (flatRow dyn.stateFlat S (nid v))

/-- **The rebuild makes the done nodes exact.** After the first `i` nodes of the bottom-up list
`ord`, every node that is done or not listed is exact, provided the nodes that are not listed
were exact on entry (`hkept`).

A node that is not listed keeps its values (`TdRebuildInv`), which were exact. A done node
was recomputed from its children, and each child is done before it or not listed
(`refChild_before`). By induction on the height the children are exact, and then the equations
of `TdRebuildInv` are the equations of the height, the size and the component. -/
theorem refRebuildInv_stats {Q : Type*} {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop} {S i : ℕ}
    (hrep : RefActiveRep n k G h a D nid) (hAT : D.IsAnnotatedTD G (Finset.range n))
    {ord : List ℕ}
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m),
      nid c = ord[i] → nid y = ord[j] → D.tree.parent c = some y → i < j)
    {ρ : Fin m → Q} {q0 : Q} {dyn0 dyn : TdDynArrays}
    (hkept : ∀ v : Fin m, nid v ∉ ord → RefNodeExact StateRep k S D nid dyn0 v (ρ v))
    (hinv : TdRebuildInv A StateRep h.cap (dynEllAut k) S a.par a.left a.right (refHbOf D nid)
      (refQOf nid ρ q0) dyn0 ord i dyn) :
    ∀ v : Fin m, (nid v ∉ ord ∨ ∃ j < i, ord.getD j 0 = nid v) →
      RefNodeExact StateRep k S D nid dyn v (ρ v) := by
  obtain ⟨hi_le, -, -, -, -, hkeep, hdone⟩ := hinv
  suffices hH : ∀ H : ℕ, ∀ v : Fin m, D.tree.height v = H →
      (nid v ∉ ord ∨ ∃ j < i, ord.getD j 0 = nid v) →
      RefNodeExact StateRep k S D nid dyn v (ρ v) from
    fun v hv => hH _ v rfl hv
  intro H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro v hvH hcond
    rcases hcond with hk | ⟨j, hj, hjv⟩
    · have hne : ∀ j < i, ord.getD j 0 ≠ nid v := by
        intro j hj heq
        apply hk
        rw [← heq, List.getD_eq_getElem _ _ (by wr_omega)]
        exact List.getElem_mem _
      obtain ⟨e1, e2, e3, e4⟩ := hkeep (nid v) (hrep.nid_lt v) hne
      obtain ⟨k1, k2, k3, k4⟩ := hkept v hk
      exact ⟨e1.trans k1, e2.trans k2, e3.trans k3, e4 ▸ k4⟩
    · have hjl : j < ord.length := by wr_omega
      have hdj := hdone j hj
      dsimp only at hdj
      rw [hjv, refAdh_eq hrep v, refQOf_nid hrep.nid_inj v] at hdj
      have hcard : (refHbOf D nid (nid v)).verts.card - (D.toRootedTD.adhesion v).card =
          (D.bag v \ D.adhesion v).card := by
        rw [refHbOf_nid hrep.nid_inj]
        exact (card_sdiff_adhesion_eq D.toRootedTD v).symm
      rw [hcard] at hdj
      have hch_ih : ∀ c : Fin m, c ∈ D.tree.children v →
          dyn.hList.getD (nid c) 0 = D.tree.height c ∧
          dyn.sList.getD (nid c) 0 = D.tree.size c ∧
          dyn.cList.getD (nid c) 0 = (D.component c).card := by
        intro c hc
        have hpc := (D.tree.mem_children_iff).mp hc
        have hlt := refHeight_child_lt D.tree hpc
        have hc' := refChild_before hbu hjl hjv hpc
        have h1 := ih (D.tree.height c) (by wr_omega) c rfl
          (hc'.imp id fun ⟨j', hj', he⟩ => ⟨j', by wr_omega, he⟩)
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      have hseq := D.tree.size_eq_one_add_sum_children v
      have hcmp_eq := refComponent_card hAT v
      have hch := hrep.children_eq v
      dsimp only at hch
      obtain ⟨h00, h10, h01, h11, hl_le, hr_le⟩ := hch
      wr_set l := a.left.getD (nid v) h.cap
      wr_set r := a.right.getD (nid v) h.cap
      obtain ⟨hdj_h, hdj_s, hdj_c, hdj_st⟩ := hdj
      by_cases hl : l < h.cap <;> by_cases hr : r < h.cap
      · obtain ⟨y, z, hyz, hy_eq, hz_eq, hcheq⟩ := h11 hl hr
        have hy_ih := hch_ih y (by rw [hcheq]; simp)
        have hz_ih := hch_ih z (by rw [hcheq]; simp)
        have hheq := D.tree.height_eq_succ_sup_children ⟨y, by rw [hcheq]; simp⟩
        simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
        rw [← hy_eq, ← hz_eq, hy_ih.1, hz_ih.1] at hdj_h
        rw [← hy_eq, ← hz_eq, hy_ih.2.1, hz_ih.2.1] at hdj_s
        rw [← hy_eq, ← hz_eq, hy_ih.2.2, hz_ih.2.2] at hdj_c
        rw [hcheq] at hheq hseq hcmp_eq
        simp only [Finset.sup_insert, Finset.sup_singleton, Finset.sum_pair hyz] at hheq hseq
        simp only [Finset.sum_pair hyz] at hcmp_eq
        exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
      · obtain ⟨y, hy_eq, hcheq⟩ := h10 hl (by wr_omega)
        have hy_ih := hch_ih y (by rw [hcheq]; simp)
        have hheq := D.tree.height_eq_succ_sup_children ⟨y, by rw [hcheq]; simp⟩
        simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
        rw [← hy_eq, hy_ih.1] at hdj_h
        rw [← hy_eq, hy_ih.2.1] at hdj_s
        rw [← hy_eq, hy_ih.2.2] at hdj_c
        rw [hcheq] at hheq hseq hcmp_eq
        simp only [Finset.sup_singleton, Finset.sum_singleton] at hheq hseq hcmp_eq
        exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
      · obtain ⟨z, hz_eq, hcheq⟩ := h01 (by wr_omega) hr
        have hz_ih := hch_ih z (by rw [hcheq]; simp)
        have hheq := D.tree.height_eq_succ_sup_children ⟨z, by rw [hcheq]; simp⟩
        simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
        rw [← hz_eq, hz_ih.1] at hdj_h
        rw [← hz_eq, hz_ih.2.1] at hdj_s
        rw [← hz_eq, hz_ih.2.2] at hdj_c
        rw [hcheq] at hheq hseq hcmp_eq
        simp only [Finset.sup_singleton, Finset.sum_singleton] at hheq hseq hcmp_eq
        exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
      · have hch_eq := h00 (by wr_omega) (by wr_omega)
        have hheq := D.tree.height_leaf hch_eq
        simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
        rw [hch_eq] at hseq hcmp_eq
        simp only [Finset.sum_empty] at hseq hcmp_eq
        exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩

end RefRebuildStats

section RefRebuildPreSec

variable {m n k : ℕ} {G : SimpleGraph ℕ} {h : DynHdr} {a : DynTDArrays}
  {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}

/-- The input of the rebuild of the decomposition `D` that the arrays `a` hold, along the list
`ord`: the states `ρ` of the nodes, the start values `dyn0`, the row size `S`, and the scratch size
`scrWords` and the context `ctx` of the evaluator. -/
noncomputable def refRebuildInOf {Q : Type*} (h : DynHdr) (a : DynTDArrays)
    (k S scrWords : ℕ) (ord : List ℕ) (dyn0 : TdDynArrays) (D : AnnotatedTD (Fin m))
    (nid : Fin m → ℕ) (ρ : Fin m → Q) (q0 : Q) (ctx : List ℕ) : TdRebuildIn Q :=
  ⟨h.cap, dynEllAut k, S, scrWords, ord, a.par, a.left, a.right, a.bagLen, a.bag, a.edges, dyn0,
    refHbOf D nid, refQOf nid ρ q0, ctx⟩

/-- The edges stored at a node of a valid annotated decomposition join two vertices of its bag,
so its bag graph keeps all of them. -/
lemma refBag_edges {V : Type*} [Fintype V] [DecidableEq V] {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (v : V) :
    (bagFinGraph (AT.bag v) (AT.edges v)).edges = AT.edges v := by
  apply bagFinGraph_edges_eq
  intro e he
  obtain ⟨u, _, w, _, hu', hw', hadj, rfl, htop⟩ := hAT.2 v e |>.mp he
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj, fun z hz => ?_⟩
  have hmem := (AT.toRootedTD.topEdgeNode_spec hAT.1 hu' hw' hadj).1
  rw [htop] at hmem
  rw [Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact hmem.1
  · exact hmem.2

/-- The height and the size at a node are at most the number `m` of nodes, and the component has
at most `n` vertices, since the bags lie in `range n`. -/
lemma refNode_bounds (hAT : D.IsAnnotatedTD G (Finset.range n)) (v : Fin m) :
    D.tree.height v ≤ m ∧ D.tree.size v ≤ m ∧ (D.component v).card ≤ n := by
  have hs_le : D.tree.size v ≤ m := by
    unfold RootedTree.size; simpa using Finset.card_le_univ (D.tree.subtree v)
  refine ⟨le_trans (D.tree.height_le_size v) hs_le, hs_le, ?_⟩
  have hsub : D.component v ⊆ Finset.range n := fun u hu => by
    obtain ⟨w, _, huw⟩ := (D.toRootedTD.mem_bags_iff).mp (Finset.mem_sdiff.mp hu).1
    exact hAT.1.1 w huw
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- At a leaf, the graph that the run reads is the leaf graph of its bag and adhesion: the
subtree is the leaf alone, and an edge of the bag is an edge of the graph unless both ends lie in
the adhesion (`annotatedTD_no_edge_in_adhesion`). -/
lemma refLeafBG_eq (hAT : D.IsAnnotatedTD G (Finset.range n)) {v : Fin m}
    (hleaf : D.tree.children v = ∅) :
    (BoundariedTD.ofAnnotatedTD D).inducedBG
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hAT, Finset.empty_subset _, rfl⟩ v =
      leafBG (bagFinGraph (D.bag v) (D.edges v)) (D.adhesion v) := by
  have hsub_eq := refSubtree_leaf D.tree hleaf
  have hbadh : (BoundariedTD.ofAnnotatedTD D).bAdhesion v = D.adhesion v :=
    BoundariedTD.bAdhesion_ofAnnotatedTD D v
  have hbg_ext : ∀ (a b : BoundariedGraph), a.G = b.G → a.verts = b.verts → a.bnd = b.bnd →
      a = b := by
    intro a b h1 h2 h3; cases a; cases b; simp_all
  apply hbg_ext
  · ext u w
    simp only [leafBG, BoundariedTD.inducedBG, BoundariedTD.ofAnnotatedTD, hsub_eq,
      Finset.mem_singleton, exists_eq_left, bagFinGraph, FinGraph.toSimpleGraph]
    have hno := annotatedTD_no_edge_in_adhesion hAT v
    constructor
    · rintro ⟨hne, he⟩
      obtain ⟨u', _, w', _, hu', hw', hadj', hsym, htop⟩ := (hAT.2 v s(u, w)).mp he
      have huv_bag := (D.toRootedTD.topEdgeNode_spec hAT.1 hu' hw' hadj').1
      rw [htop] at huv_bag
      have huv_in : u ∈ D.bag v ∧ w ∈ D.bag v := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_bag
        · exact ⟨huv_bag.2, huv_bag.1⟩
      have hcan_e : s(u, w) ∈ (bagFinGraph (D.bag v) (D.edges v)).edges := by
        rw [refBag_edges hAT v]; exact he
      refine ⟨⟨hne, huv_in.1, huv_in.2, hcan_e⟩, fun ⟨huA, hwA⟩ => ?_⟩
      exact hno u huA w hwA ⟨hne, huv_in.1, huv_in.2, hcan_e⟩
    · rintro ⟨⟨hne, hu, hw, he⟩, _⟩
      exact ⟨hne, (Finset.mem_filter.mp he).1⟩
  · ext u
    simp [BoundariedTD.inducedBG, BoundariedTD.ofAnnotatedTD, RootedTD.mem_bags_iff, hsub_eq,
      leafBG, bagFinGraph]
  · simp only [leafBG, BoundariedTD.inducedBG, hbadh, bagFinGraph]
    exact (Finset.inter_eq_left.mpr (D.adhesion_subset_bag v)).symm

/-- **The precondition of the rebuild after the graft.** For a symmetric automaton with run `ρ`
on `D`, the rebuild along a bottom-up list `ord` of slots of `D` has its precondition
`TdRebuildPre`, if the nodes that are not listed are exact on entry (`hkept`) and the evaluator
has its precondition at every node (`hextra`).

At a listed node `x`, the bag facts come from `RefActiveRep`. A child `y` of `x` is not listed
after `x` (`bottomUp`). If it is not done before `x` either, it is not listed at all, so its
state is exact by `hkept`. Once the children are done or kept, they are exact
(`refRebuildInv_stats`), so the run equation at `x` (`IsRun`) is what the evaluator computes, and
the values of the children are at most `m` and `n`, which bounds the new values. -/
theorem refRebuildPre_generic {Q : Type*} {ws S scrWords : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q} (hsym : (A (dynEllAut k)).IsSymmetric)
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop} {ExtraPre : TDAutEvalIn Q → Prop}
    (hrep : RefActiveRep n k G h a D nid) (hAT : D.IsAnnotatedTD G (Finset.range n))
    (hW : D.toRootedTD.WidthAtMost (dynEllAut k)) {ρ : Fin m → Q} {q0 : Q}
    (hρ : (A (dynEllAut k)).IsRun (BoundariedTD.ofAnnotatedTD D)
      (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩)
      ⟨hAT, Finset.empty_subset _, rfl⟩ ρ)
    {ord : List ℕ} (hnd : ord.Nodup) (hmem : ∀ s ∈ ord, ∃ y : Fin m, nid y = s)
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m),
      nid c = ord[i] → nid y = ord[j] → D.tree.parent c = some y → i < j)
    {dyn0 : TdDynArrays} {ctx : List ℕ}
    (hh_len : dyn0.hList.length = h.cap) (hs_len : dyn0.sList.length = h.cap)
    (hc_len : dyn0.cList.length = h.cap) (hst_len : dyn0.stateFlat.length = h.cap * S)
    (hkept : ∀ v : Fin m, nid v ∉ ord → RefNodeExact StateRep k S D nid dyn0 v (ρ v))
    (hctx : CtxOk (dynEllAut k) ctx) (hscr1 : 1 ≤ scrWords)
    (hws : h.cap + h.cap * (dynBagCap k * dynBagCap k) + h.cap * S + 3 * dynBagCap k +
      scrWords + ord.length + 2 * m + 2 * n + 64 < 2 ^ ws)
    (hextra : ∀ (v : Fin m) (dyn : TdDynArrays),
      ExtraPre ((refRebuildInOf h a k S scrWords ord dyn0 D nid ρ q0 ctx).nodeAt dyn
        (nid v)).toEvalIn) :
    TdRebuildPre ws A StateRep CtxOk ExtraPre
      (refRebuildInOf h a k S scrWords ord dyn0 D nid ρ q0 ctx) := by
  have hinj := hrep.nid_inj
  unfold refRebuildInOf
  refine ⟨hnd, hrep.par_len, hrep.left_len, hrep.right_len, hrep.bagLen_len, hrep.bag_len,
    hrep.edges_len, hh_len, hs_len, hc_len, hst_len, hctx, hscr1, ?_, fun i hi => ?_⟩
  · unfold dynBagCap at hws
    dsimp only
    wr_omega
  dsimp only at hi ⊢
  have hi' : i < ord.length := hi
  obtain ⟨xv, hxv⟩ := hmem (ord[i]'hi') (List.getElem_mem hi')
  simp only [← hxv]
  -- the facts on a child of `xv`
  have hchild : ∀ yv : Fin m, D.tree.parent yv = some xv →
      nid yv < h.cap ∧ nid yv ≠ nid xv ∧ a.par.getD (nid yv) h.cap = nid xv ∧
      a.bagLen.getD (nid yv) 0 = (refHbOf D nid (nid yv)).verts.card ∧
      (refHbOf D nid (nid yv)).verts.card ≤ dynEllAut k + 1 ∧
      flatRow a.bag (dynEllAut k + 1) (nid yv) =
        encodeBagRow (dynEllAut k + 1) (refHbOf D nid (nid yv)).verts ∧
      (∀ j, i ≤ j → j < ord.length → ord.getD j 0 ≠ nid yv) ∧
      ((∀ j < i, ord.getD j 0 ≠ nid yv) →
        StateRep (dynEllAut k)
          ((refHbOf D nid (nid yv)).verts ∩ (refHbOf D nid (nid xv)).verts)
          (refQOf nid ρ q0 (nid yv)) (flatRow dyn0.stateFlat S (nid yv))) := by
    intro yv hyv
    have hne : yv ≠ xv := fun he => by
      have := D.tree.depth_eq_succ_of_parent hyv
      rw [he] at this
      wr_omega
    have hpy := hrep.parent_eq yv
    rw [hyv] at hpy
    have hlater : ∀ j, i ≤ j → j < ord.length → ord.getD j 0 ≠ nid yv := by
      intro j hij hj heq
      have := hbu j i hj hi' yv xv (by rw [← List.getD_eq_getElem _ 0 hj]; exact heq.symm) hxv
        hyv
      wr_omega
    rw [refHbOf_nid hinj, refHbOf_nid hinj, refQOf_nid hinj]
    refine ⟨hrep.nid_lt yv, fun he => hne (hinj he), hpy, hrep.bagLen_eq yv, hW yv,
      hrep.bag_eq yv, hlater, fun hbefore => ?_⟩
    have hnot : nid yv ∉ ord := by
      intro hmem'
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem'
      by_cases hij : i ≤ j
      · exact hlater j hij hj (by rw [List.getD_eq_getElem _ _ hj, hjeq])
      · exact hbefore j (by wr_omega) (by rw [List.getD_eq_getElem _ _ hj, hjeq])
    have hk := (hkept yv hnot).2.2.2
    have hadh : (bagFinGraph (D.bag yv) (D.edges yv)).verts ∩
        (bagFinGraph (D.bag xv) (D.edges xv)).verts = D.adhesion yv := by
      simp [bagFinGraph, RootedTD.adhesion, hyv]
    rw [hadh]
    exact hk
  have hxi : ord.getD i 0 = nid xv := by rw [List.getD_eq_getElem _ _ hi', hxv]
  -- the bounds on the values of the children, once they are done or kept
  have hbounds : ∀ dyn : TdDynArrays,
      TdRebuildInv A StateRep h.cap (dynEllAut k) S a.par a.left a.right (refHbOf D nid)
        (refQOf nid ρ q0) dyn0 ord i dyn →
      ∀ s, (s = a.left.getD (nid xv) h.cap ∨ s = a.right.getD (nid xv) h.cap) →
        (if s < h.cap then dyn.hList.getD s 0 else 0) ≤ m ∧
        (if s < h.cap then dyn.sList.getD s 0 else 0) ≤ m ∧
        (if s < h.cap then dyn.cList.getD s 0 else 0) ≤ n := by
    intro dyn hinv s hs
    by_cases hlt : s < h.cap
    · obtain ⟨y, hy, hpy⟩ := refLink_child hrep xv hs hlt
      have hc := refChild_before hbu hi' hxi hpy
      obtain ⟨e1, e2, e3, -⟩ := refRebuildInv_stats hrep hAT hbu hkept hinv y hc
      obtain ⟨b1, b2, b3⟩ := refNode_bounds hAT y
      simp only [hlt, ↓reduceIte]
      rw [← hy, e1, e2, e3]
      exact ⟨b1, b2, b3⟩
    · simp [hlt]
  have hword : ∀ dyn : TdDynArrays,
      TdRebuildInv A StateRep h.cap (dynEllAut k) S a.par a.left a.right (refHbOf D nid)
        (refQOf nid ρ q0) dyn0 ord i dyn →
      let l := a.left.getD (nid xv) h.cap
      let r := a.right.getD (nid xv) h.cap
      1 + max (if l < h.cap then dyn.hList.getD l 0 else 0)
          (if r < h.cap then dyn.hList.getD r 0 else 0) < 2 ^ ws ∧
        1 + (if l < h.cap then dyn.sList.getD l 0 else 0) +
          (if r < h.cap then dyn.sList.getD r 0 else 0) < 2 ^ ws ∧
        (if l < h.cap then dyn.cList.getD l 0 else 0) +
          (if r < h.cap then dyn.cList.getD r 0 else 0) + (dynEllAut k + 1) < 2 ^ ws := by
    intro dyn hinv l r
    obtain ⟨l1, l2, l3⟩ := hbounds dyn hinv l (Or.inl rfl)
    obtain ⟨r1, r2, r3⟩ := hbounds dyn hinv r (Or.inr rfl)
    have hmx := max_le l1 r1
    unfold dynBagCap at hws
    refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  have hadh_x := refAdh_eq hrep xv
  have hbadh := BoundariedTD.bAdhesion_ofAnnotatedTD D
  have hpar_x := hrep.parent_eq xv
  refine ⟨hrep.nid_lt xv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hp : D.tree.parent xv with
    | none => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]
    | some p => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]; exact (hrep.nid_lt p).le
  · rw [refHbOf_nid hinj]; exact bagFinGraph_isCanonical _ _
  · rw [refHbOf_nid hinj]; exact hW xv
  · rw [refHbOf_nid hinj]; exact hrep.bagLen_eq xv
  · rw [refHbOf_nid hinj]; exact hrep.bag_eq xv
  · rw [refHbOf_nid hinj]; exact hrep.edgeMat_eq xv
  · intro hp_lt
    cases hp : D.tree.parent xv with
    | none => rw [hp] at hpar_x; dsimp only at hpar_x; wr_omega
    | some p =>
      rw [hp] at hpar_x; dsimp only at hpar_x
      have hp_ne : p ≠ xv := fun he => by
        have := D.tree.depth_eq_succ_of_parent hp
        rw [he] at this
        wr_omega
      rw [hpar_x, refHbOf_nid hinj]
      exact ⟨fun he => hp_ne (hinj he), hrep.bagLen_eq p, hW p, hrep.bag_eq p⟩
  rcases refChildOrder_spec hrep xv with ⟨ho, hc0⟩ | ⟨yv, ho, hc1⟩ | ⟨yv, zv, hyz, ho, hc2⟩
  all_goals rw [ho]
  all_goals dsimp only
  · refine ⟨fun h => absurd h (by wr_omega), fun h => absurd h (by wr_omega), fun dyn hinv => ?_⟩
    refine ⟨?_, hextra xv dyn, hword dyn hinv⟩
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdAutEvalResult]
    rw [ho]
    simp only [↓reduceIte]
    rw [hadh_x, refHbOf_nid hinj xv, refQOf_nid hinj xv, hρ.1 xv hc0, refLeafBG_eq hAT hc0]
  · have hpy : D.tree.parent yv = some xv := (D.tree.mem_children_iff).mp (by rw [hc1]; simp)
    refine ⟨fun _ => hchild yv hpy, fun h => absurd h (by wr_omega), fun dyn hinv => ?_⟩
    refine ⟨?_, hextra xv dyn, hword dyn hinv⟩
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdAutEvalResult]
    rw [ho]
    simp only [show (1 : ℕ) ≥ 1 by wr_omega, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte]
    rw [hadh_x]
    simp only [refHbOf_nid hinj, refQOf_nid hinj]
    have hay : D.bag yv ∩ D.bag xv = D.adhesion yv := by simp [RootedTD.adhesion, hpy]
    change (A (dynEllAut k)).trans (D.bag xv) (D.adhesion xv) (D.bag yv ∩ D.bag xv) ∅
      (bagFinGraph (D.bag xv) (D.edges xv)).edges (ρ yv) none = ρ xv
    rw [refBag_edges hAT xv, hρ.2.1 xv yv hc1, hbadh, hbadh, hay]
    rfl
  · have hpy : D.tree.parent yv = some xv := (D.tree.mem_children_iff).mp (by rw [hc2]; simp)
    have hpz : D.tree.parent zv = some xv := (D.tree.mem_children_iff).mp (by rw [hc2]; simp)
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := hchild zv hpz
    refine ⟨fun _ => hchild yv hpy, fun _ => ⟨z1, z2, fun he => hyz (hinj he).symm, z3, z4, z5,
      z6, z7, z8⟩, fun dyn hinv => ?_⟩
    refine ⟨?_, hextra xv dyn, hword dyn hinv⟩
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdAutEvalResult]
    rw [ho]
    simp only [show (2 : ℕ) ≥ 1 by wr_omega, show (2 : ℕ) ≠ 0 by wr_omega,
      show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
    rw [hadh_x]
    simp only [refHbOf_nid hinj, refQOf_nid hinj]
    have hay : D.bag yv ∩ D.bag xv = D.adhesion yv := by simp [RootedTD.adhesion, hpy]
    have haz : D.bag zv ∩ D.bag xv = D.adhesion zv := by simp [RootedTD.adhesion, hpz]
    change (A (dynEllAut k)).trans (D.bag xv) (D.adhesion xv) (D.bag yv ∩ D.bag xv)
      (D.bag zv ∩ D.bag xv) (bagFinGraph (D.bag xv) (D.edges xv)).edges (ρ yv) (some (ρ zv)) =
      ρ xv
    rw [refBag_edges hAT xv]
    rcases hρ.2.2 xv yv zv hyz hc2 with h2 | h2
    · rw [h2, hbadh, hbadh, hbadh, hay, haz]
      rfl
    · rw [h2, hbadh, hbadh, hbadh, hay, haz, hsym]
      rfl

end RefRebuildPreSec

section RefRebuildInstances

variable {m n k : ℕ} {G : SimpleGraph ℕ} {h : DynHdr} {a : DynTDArrays}
  {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}

/-- The run of the closure automaton `closureAutomaton (leanSmallClosureC k) (dynEllAut k)` on
`D`. -/
noncomputable def refClRun (k : ℕ) (hAT : D.IsAnnotatedTD G (Finset.range n))
    (hbin : D.tree.IsBinary) : Fin m → ClosureState :=
  (closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run (closureAutomaton_isSymmetric _ _)
    (BoundariedTD.ofAnnotatedTD D)
    (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩)
    ⟨hAT, Finset.empty_subset _, rfl⟩ hbin

/-- The run of the witness automaton `hornerWitnessAutomaton (dynEllAut k) numColors vcol φ` on
`D`. -/
noncomputable def refWitRun {numColors : ℕ} (k : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (φ : MSO2Formula numColors) (hAT : D.IsAnnotatedTD G (Finset.range n))
    (hbin : D.tree.IsBinary) : Fin m → WitnessState (dynEllAut k) numColors φ :=
  (hornerWitnessAutomaton (dynEllAut k) numColors vcol φ).run
    (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D)
    (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _,
      fun _ h => absurd h (Finset.notMem_empty _)⟩)
    ⟨hAT, Finset.empty_subset _, rfl⟩ hbin

/-- The default witness state at a slot of no node (it is never read). -/
def refWitQ0 (ℓ numColors : ℕ) (φ : MSO2Formula numColors) : WitnessState ℓ numColors φ :=
  ⟨fun _ => (witnessDTA ℓ numColors φ).init, fun _ _ => none⟩

/-- **The precondition of the closure rebuild after the graft** (`refRebuildPre_generic` for the
closure automaton). The evaluator `clAutWrap` needs, at each node, that the candidates of its
children are unique on each class. The components of distinct children are disjoint and miss
the bag of the parent (`child_component_disjoint_parent_bag`,
`distinct_children_components_disjoint`), and each entry of the state of a child lives in the
component of the child (`closureRun_entry_props`), so `candUniqOnClass_of_disjoint` applies. The
first parts of the entries are at most `c m`, which bounds the words. -/
theorem refClRebuildPre {ws : ℕ} (hrep : RefActiveRep n k G h a D nid)
    (hAT : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (hW : D.toRootedTD.WidthAtMost (dynEllAut k))
    {ord : List ℕ} (hnd : ord.Nodup) (hmem : ∀ s ∈ ord, ∃ y : Fin m, nid y = s)
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m),
      nid c = ord[i] → nid y = ord[j] → D.tree.parent c = some y → i < j)
    {dyn0 : TdDynArrays}
    (hh_len : dyn0.hList.length = h.cap) (hs_len : dyn0.sList.length = h.cap)
    (hc_len : dyn0.cList.length = h.cap) (hst_len : dyn0.stateFlat.length = h.cap * dynScl k)
    (hkept : ∀ v : Fin m, nid v ∉ ord →
      RefNodeExact (clStateRowRep (leanSmallClosureC k)) k (dynScl k) D nid dyn0 v
        (refClRun k hAT hbin v))
    (hws : h.cap + h.cap * (dynBagCap k * dynBagCap k) + h.cap * dynScl k + 3 * dynBagCap k +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + ord.length + 2 * m + 2 * n +
      2 * leanSmallClosureC k * (m + 1) + 64 < 2 ^ ws) :
    TdRebuildPre ws (fun e => closureAutomaton (leanSmallClosureC k) e)
      (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
      (clAutExtraPre (leanSmallClosureC k) ws)
      (refRebuildInOf h a k (dynScl k) (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k))
        ord dyn0 D nid (refClRun k hAT hbin) ∅ [leanSmallClosureC k, dynEllAut k]) := by
  have hinj := hrep.nid_inj
  wr_set c := leanSmallClosureC k with hc
  wr_set ell := dynEllAut k with hell
  have hscr1 : 1 ≤ clAutWrapScrWords c ell := by
    unfold clAutWrapScrWords
    have : 1 ≤ clMaxVerts c ell := by unfold clMaxVerts; wr_omega
    wr_nlinarith
  refine refRebuildPre_generic (A := fun e => closureAutomaton c e)
    (closureAutomaton_isSymmetric c ell) hrep hAT hW
    ((closureAutomaton c ell).run_isRun _ _ _ hbin) hnd hmem hbu hh_len hs_len hc_len hst_len
    hkept rfl hscr1 (by wr_omega) (fun xv dyn => ?_)
  dsimp only [clAutExtraPre, TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, refRebuildInOf]
  have hadh_x := refAdh_eq hrep xv
  have hcap1 : 1 ≤ h.cap := by have := hrep.nid_lt xv; wr_omega
  have hS_le : dynScl k ≤ h.cap * dynScl k := Nat.le_mul_of_pos_left _ hcap1
  have hmul : 2 * c * (m + 1) = 2 * (c * m) + 2 * c := by ring
  rcases refChildOrder_spec hrep xv with ⟨ho, hc0⟩ | ⟨yv, ho, hc1⟩ | ⟨yv, zv, hyz, ho, hc2⟩
  · rw [ho]
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_, fun _ => by wr_omega, fun h => absurd h (by wr_omega),
      fun h => absurd h (by wr_omega), by wr_omega⟩
    · rw [hadh_x, refHbOf_nid hinj]
      exact clTargetCands_zero_candUniq c _ (D.adhesion_subset_bag xv) _ _ _ _
    · intro _
      rw [hadh_x, refHbOf_nid hinj]
      exact annotatedTD_no_edge_in_adhesion hAT xv
  · have hpy : D.tree.parent yv = some xv := (D.tree.mem_children_iff).mp (by rw [hc1]; simp)
    have hy_adh : D.bag yv ∩ D.bag xv = D.adhesion yv := by simp [RootedTD.adhesion, hpy]
    obtain ⟨hy_p, hy_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin yv
    rw [ho]
    dsimp only
    refine ⟨rfl, rfl, ?_, fun h => absurd h (by wr_omega), fun h => absurd h (by wr_omega),
      fun _ qy hqy => ?_, fun h => absurd h (by wr_omega), by wr_omega⟩
    · simp only [show (1 : ℕ) ≥ 1 by wr_omega, ↓reduceIte]
      rw [hadh_x]
      simp only [refHbOf_nid hinj, refQOf_nid hinj, bagFinGraph, clTargetCands, hy_adh]
      exact candUniqOnClass_of_disjoint
        (child_component_disjoint_parent_bag hAT.1 hpy)
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
        (D.adhesion_subset_bag xv)
        (fun q hq => (hy_p q hq).2)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
        hy_u
        (fun q1 h1 q2 h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · rw [refQOf_nid hinj] at hqy
      have hq1 := (hy_p qy hqy).1
      wr_omega
  · have hpy : D.tree.parent yv = some xv := (D.tree.mem_children_iff).mp (by rw [hc2]; simp)
    have hpz : D.tree.parent zv = some xv := (D.tree.mem_children_iff).mp (by rw [hc2]; simp)
    have hy_adh : D.bag yv ∩ D.bag xv = D.adhesion yv := by simp [RootedTD.adhesion, hpy]
    have hz_adh : D.bag zv ∩ D.bag xv = D.adhesion zv := by simp [RootedTD.adhesion, hpz]
    obtain ⟨hy_p, hy_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin yv
    obtain ⟨hz_p, hz_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin zv
    rw [ho]
    dsimp only
    refine ⟨rfl, rfl, ?_, fun h => absurd h (by wr_omega), fun h => absurd h (by wr_omega),
      fun h => absurd h (by wr_omega), fun _ qy hqy qz hqz => ?_, by wr_omega⟩
    · simp only [show (2 : ℕ) ≥ 1 by wr_omega, ↓reduceIte]
      rw [hadh_x]
      simp only [refHbOf_nid hinj, refQOf_nid hinj, bagFinGraph, clTargetCands, hy_adh, hz_adh]
      exact candUniqOnClass_of_disjoint
        (child_component_disjoint_parent_bag hAT.1 hpy)
        (child_component_disjoint_parent_bag hAT.1 hpz)
        (distinct_children_components_disjoint hAT.1 hpy hpz hyz)
        (D.adhesion_subset_bag xv)
        (fun q hq => (hy_p q hq).2) (fun q hq => (hz_p q hq).2) hy_u hz_u
    · rw [refQOf_nid hinj] at hqy hqz
      have hq1 := (hy_p qy hqy).1
      have hq2 := (hz_p qz hqz).1
      wr_omega

/-- **The precondition of the witness rebuild after the graft** (`refRebuildPre_generic` for the
witness automaton). The evaluator `witEval` needs that the vertices of each bag are below `n`,
which holds since the bags lie in `range n`. -/
theorem refWitRebuildPre {ws numColors : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    {φ : MSO2Formula numColors} (hrep : RefActiveRep n k G h a D nid)
    (hAT : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (hW : D.toRootedTD.WidthAtMost (dynEllAut k))
    {ord : List ℕ} (hnd : ord.Nodup) (hmem : ∀ s ∈ ord, ∃ y : Fin m, nid y = s)
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m),
      nid c = ord[i] → nid y = ord[j] → D.tree.parent c = some y → i < j)
    {dyn0 : TdDynArrays}
    (hh_len : dyn0.hList.length = h.cap) (hs_len : dyn0.sList.length = h.cap)
    (hc_len : dyn0.cList.length = h.cap)
    (hst_len : dyn0.stateFlat.length =
      h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hkept : ∀ v : Fin m, nid v ∉ ord →
      RefNodeExact (witStateRepFamily (dynEllAut k) n
          (witnessDTA (dynEllAut k) numColors φ).numStates) k
        (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) D nid dyn0 v
        (refWitRun k vcol φ hAT hbin v))
    (hws : h.cap + h.cap * (dynBagCap k * dynBagCap k) +
      h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates + 3 * dynBagCap k +
      witEvalScrWords (dynEllAut k) + ord.length + 2 * m + 2 * n +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates + 64 < 2 ^ ws) :
    TdRebuildPre ws
      (witAutFamily (dynEllAut k) numColors vcol (witnessDTA (dynEllAut k) numColors φ))
      (witStateRepFamily (dynEllAut k) n (witnessDTA (dynEllAut k) numColors φ).numStates)
      (witCtxOk (dynEllAut k) n numColors vcol (witnessDTA (dynEllAut k) numColors φ))
      (witExtraPre (dynEllAut k) n numColors (witnessDTA (dynEllAut k) numColors φ) ws)
      (refRebuildInOf h a k (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
        (witEvalScrWords (dynEllAut k)) ord dyn0 D nid (refWitRun k vcol φ hAT hbin)
        (refWitQ0 (dynEllAut k) numColors φ)
        (witCtxList (dynEllAut k) n numColors vcol (witnessDTA (dynEllAut k) numColors φ))) := by
  have hinj := hrep.nid_inj
  refine refRebuildPre_generic
    (A := witAutFamily (dynEllAut k) numColors vcol (witnessDTA (dynEllAut k) numColors φ))
    (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) hrep hAT hW
    ((hornerWitnessAutomaton (dynEllAut k) numColors vcol φ).run_isRun _ _ _ hbin) hnd hmem hbu
    hh_len hs_len hc_len hst_len hkept ⟨rfl, rfl⟩ (witEvalScrWords_pos _) (by wr_omega)
    (fun xv dyn => ?_)
  dsimp only [witExtraPre, TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, refRebuildInOf]
  have hcap1 : 1 ≤ h.cap := by have := hrep.nid_lt xv; wr_omega
  have hS_le : dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates ≤
      h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates :=
    Nat.le_mul_of_pos_left _ hcap1
  refine ⟨rfl, rfl, fun v hv => ?_, by unfold dynSwit at hS_le hws ⊢; wr_omega⟩
  rw [refHbOf_nid hinj] at hv
  exact Finset.mem_range.mp (hAT.1.1 xv hv)

end RefRebuildInstances

end MinorDecomp.Dyn
