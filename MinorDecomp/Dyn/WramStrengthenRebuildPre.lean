module

public import MinorDecomp.Dyn.WramStrengthenGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Rebuild Preconditions for `dynStrengthen` (`WramStrengthenRebuildPre`)

Proves `TdRebuildPre` (`WramPrefixDriver`) for both the closure and witness bottom-up automaton
rebuilds along the bottom-up path prefix `W_fin.map nid` on `strengthenAnnTD D hD hu hv`:

* `strengthen_tdRebuildPre_generic`: generic `TdRebuildPre` builder for any symmetric
  `DetTDAutomaton`, factored into private lemmas for child ordering (`strengthen_childOrder_spec`),
  single-node automaton evaluation (`strengthen_tdAutEvalResult_eq`), and cached `height`/`size`/
  `cmpSize` exactness (`strengthen_dyn_stats_exact`).
* `strengthen_clAutExtraPre`: proves `clAutExtraPre` at every node of `strengthenAnnTD`.
* `strengthen_witExtraPre`: proves `witExtraPre` at every node of `strengthenAnnTD`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenRebuildPre

private lemma strengthen_childOrder_spec {numColors m : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) (x : Fin m) :
    let l := a.left.getD (nid x) h.cap
    let r := a.right.getD (nid x) h.cap
    let ord := tdChildOrder h.cap l r
    (ord.1 = 0 → D.tree.children x = ∅) ∧
    (ord.1 ≥ 1 → ∃ y : Fin m, nid y = ord.2.1 ∧ D.tree.parent y = some x) ∧
    (ord.1 = 1 → ∃ y : Fin m, nid y = ord.2.1 ∧ D.tree.children x = {y}) ∧
    (ord.1 = 2 → ∃ y z : Fin m, y ≠ z ∧ nid y = ord.2.1 ∧ nid z = ord.2.2 ∧
      D.tree.children x = {y, z}) := by
  wr_set l := a.left.getD (nid x) h.cap
  wr_set r := a.right.getD (nid x) h.cap
  obtain ⟨h0, h1, h2, h3, hl_le, hr_le⟩ := hv.clRep.children_eq x
  change l ≤ h.cap at hl_le; change r ≤ h.cap at hr_le
  unfold tdChildOrder
  by_cases hl : l < h.cap
  · by_cases hr : r < h.cap
    · simp only [hl, hr, ↓reduceIte]
      obtain ⟨y, z, hyz, hny, hnz, hch⟩ := h3 hl hr
      have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_self y {z})
      exact ⟨by wr_omega, fun _ => ⟨y, hny, hpy⟩, by wr_omega, fun _ => ⟨y, z, hyz, hny, hnz, hch⟩⟩
    · have hr_eq : r = h.cap := by wr_omega
      simp only [hl, hr, ↓reduceIte]
      obtain ⟨y, hny, hch⟩ := h1 hl hr_eq
      have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self y)
      exact ⟨by wr_omega, fun _ => ⟨y, hny, hpy⟩, fun _ => ⟨y, hny, hch⟩, by wr_omega⟩
  · have hl_eq : l = h.cap := by wr_omega
    by_cases hr : r < h.cap
    · simp only [hl, hr, ↓reduceIte]
      obtain ⟨z, hnz, hch⟩ := h2 hl_eq hr
      have hpz : D.tree.parent z = some x :=
        (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self z)
      exact ⟨by wr_omega, fun _ => ⟨z, hnz, hpz⟩, fun _ => ⟨z, hnz, hch⟩, by wr_omega⟩
    · have hr_eq : r = h.cap := by wr_omega
      simp only [hl, hr, ↓reduceIte]
      exact ⟨fun _ => h0 hl_eq hr_eq, by wr_omega, by wr_omega, by wr_omega⟩

private lemma strengthen_adhesion_of_parent {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) {y x : Fin m}
    (hpy : D.tree.parent y = some x) :
    let D₁ := strengthenAnnTD D hD hu hv_lt
    D₁.bag y ∩ D₁.bag x = D₁.adhesion y := by
  intro D₁
  unfold RootedTD.adhesion
  have hpy₁ : D₁.tree.parent y = some x := hpy
  rw [hpy₁]

private lemma strengthen_tdAutEvalResult_eq {numColors m : ℕ} {M k S scrWords : ℕ}
    {Q : Type*} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (hsym : ∀ ell : ℕ, (A ell).IsSymmetric)
    {blList bagFlat edgesFlat ctx : List ℕ} (dyn0 dyn : TdDynArrays) (x : Fin m) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
    let BG₁ : BoundariedGraph :=
      ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ₁ := (A (dynEllAut k)).run (hsym _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qOf : ℕ → Q := fun idx =>
      if hex : ∃ y : Fin m, nid y = idx then ρ₁ (Classical.choose hex) else ρ₁ tu
    tdAutEvalResult A
      ((TdRebuildIn.mk h.cap (dynEllAut k) S scrWords (W_fin.map nid)
        a.par a.left a.right blList bagFlat edgesFlat
        dyn0 (annSlotFinGraph D₁ nid) qOf ctx).nodeAt dyn (nid x)).toEvalIn =
      qOf (nid x) := by
  intro tu tv W_fin D₁ hD₁ BG₁ ρ₁ qOf
  have hcl := hv.clRep
  have hnid_lt : ∀ z : Fin m, nid z < h.cap := hcl.nid_lt
  have hpar_eq₁ : ∀ z : Fin m, a.par.getD (nid z) h.cap =
      match D₁.tree.parent z with | none => h.cap | some p => nid p := fun z => by
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    have hp := hcl.parent_eq z
    cases hpz : D.tree.parent z <;> simpa [hpz, DynTDArrays.toClFlatTD] using hp
  have hqOf_nid : ∀ y : Fin m, qOf (nid y) = ρ₁ y := fun y => by
    dsimp only [qOf]; have hex : ∃ z : Fin m, nid z = nid y := ⟨y, rfl⟩
    rw [dite_eq_left hex, hcl.nid_inj (Classical.choose_spec hex)]
  have hhb_x := annSlotFinGraph_nid (D := D₁) hcl.nid_inj x
  have hch_x := strengthen_childOrder_spec hv x
  have hrun₁ := (A (dynEllAut k)).run_isRun (hsym _) (BoundariedTD.ofAnnotatedTD D₁)
    (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
  rw [hqOf_nid x]
  dsimp only [ρ₁]
  unfold tdAutEvalResult TdRecomputeNodeIn.toEvalIn TdRebuildIn.nodeAt
  dsimp only
  have hadh_x : (if a.par.getD (nid x) h.cap = h.cap then ∅
      else (annSlotFinGraph D₁ nid (nid x)).verts ∩
        (annSlotFinGraph D₁ nid (a.par.getD (nid x) h.cap)).verts) =
      (BoundariedTD.ofAnnotatedTD D₁).bAdhesion x := by
    rw [annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ x]
    unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD RootedTD.adhesion
    cases D₁.tree.parent x <;> rfl
  have hbg_x : (annSlotFinGraph D₁ nid (nid x)) = ⟨D₁.bag x, D₁.edges x⟩ := by
    rw [hhb_x, bagFinGraph_eq_mk_of_isAnnotatedTD hD₁ x]
  wr_set ord := tdChildOrder h.cap (a.left.getD (nid x) h.cap) (a.right.getD (nid x) h.cap)
  by_cases ho0 : ord.1 = 0
  · rw [ite_eq_left ho0, hrun₁.1 x (hch_x.1 ho0)]
    congr 1
    rw [hadh_x]
    unfold leafBG BoundariedTD.inducedBG
    simp only [BoundariedGraph.mk.injEq]
    have hsub_eq : (BoundariedTD.ofAnnotatedTD D₁).tree.subtree x = {x} := by
      change D.tree.subtree x = {x}
      rw [D.tree.subtree_eq_insert_biUnion_children, hch_x.1 ho0, Finset.biUnion_empty]; rfl
    refine ⟨?_, ?_, ?_⟩
    · ext a1 b1
      simp only [hbg_x, FinGraph.toSimpleGraph, hsub_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hne, _, _, he⟩, _⟩; exact ⟨hne, x, rfl, he⟩
      · rintro ⟨hne, w, hw, he⟩
        rw [hw] at he
        have hcan := bagFinGraph_isCanonical (D₁.bag x) (D₁.edges x) s(a1, b1)
          (by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD₁ x]; exact he)
        refine ⟨⟨hne, hcan.2 a1 (Sym2.mem_mk_left _ _), hcan.2 b1 (Sym2.mem_mk_right _ _), he⟩, ?_⟩
        rintro ⟨ha1, hb1⟩
        have hadh_eq : (BoundariedTD.ofAnnotatedTD D₁).bAdhesion x = D₁.adhesion x := by
          unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD RootedTD.adhesion
          cases D₁.tree.parent x <;> rfl
        rw [hadh_eq] at ha1 hb1
        exact annotatedTD_no_edge_in_adhesion hD₁ x a1 ha1 b1 hb1
          ⟨hne, hcan.2 a1 (Sym2.mem_mk_left _ _), hcan.2 b1 (Sym2.mem_mk_right _ _),
            by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD₁ x]; exact he⟩
    · simp only [hbg_x, RootedTD.bags, hsub_eq, Finset.singleton_biUnion]; rfl
    · rw [hbg_x]
      exact Finset.inter_eq_left.mpr (by
        unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD
        cases D₁.tree.parent x <;> simp [Finset.inter_subset_left])
  · rw [ite_eq_right ho0]
    by_cases ho1 : ord.1 = 1
    · rw [ite_eq_left ho1]
      obtain ⟨y, hny, hch1⟩ := hch_x.2.2.1 ho1
      have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (hch1 ▸ Finset.mem_singleton_self y)
      rw [hrun₁.2.1 x y hch1]
      have h1 : (annSlotFinGraph D₁ nid ord.2.1).verts ∩ (annSlotFinGraph D₁ nid (nid x)).verts =
          (BoundariedTD.ofAnnotatedTD D₁).bAdhesion y := by
        rw [← hny, annSlotFinGraph_nid hcl.nid_inj y, hbg_x]
        unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD
        have hpy₁ : D₁.tree.parent y = some x := hpy
        change D₁.bag y ∩ D₁.bag x = _; rw [hpy₁]
      rw [hadh_x, h1, hbg_x, ← hny, hqOf_nid y]
      have ho1_ge : (tdChildOrder h.cap (a.left.getD (nid x) h.cap) (a.right.getD (nid x) h.cap)).1 ≥ 1 := by
        change ord.1 ≥ 1; wr_omega
      simp only [ho1_ge, ↓reduceIte]; rfl
    · rw [ite_eq_right ho1]
      have ho2 : ord.1 = 2 := by
        unfold ord tdChildOrder at ho0 ho1 ⊢; split_ifs at ho0 ho1 ⊢ <;> wr_omega
      obtain ⟨y, z, hyz, hny, hnz, hch2⟩ := hch_x.2.2.2 ho2
      have hpy : D.tree.parent y = some x :=
        (D.tree.mem_children_iff).mp (hch2 ▸ Finset.mem_insert_self y {z})
      have hpz : D.tree.parent z = some x :=
        (D.tree.mem_children_iff).mp (hch2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have h1 : (annSlotFinGraph D₁ nid ord.2.1).verts ∩ (annSlotFinGraph D₁ nid (nid x)).verts =
          (BoundariedTD.ofAnnotatedTD D₁).bAdhesion y := by
        rw [← hny, annSlotFinGraph_nid hcl.nid_inj y, hbg_x]
        unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD
        have hpy₁ : D₁.tree.parent y = some x := hpy
        change D₁.bag y ∩ D₁.bag x = _; rw [hpy₁]
      have h2 : (annSlotFinGraph D₁ nid ord.2.2).verts ∩ (annSlotFinGraph D₁ nid (nid x)).verts =
          (BoundariedTD.ofAnnotatedTD D₁).bAdhesion z := by
        rw [← hnz, annSlotFinGraph_nid hcl.nid_inj z, hbg_x]
        unfold BoundariedTD.bAdhesion BoundariedTD.ofAnnotatedTD
        have hpz₁ : D₁.tree.parent z = some x := hpz
        change D₁.bag z ∩ D₁.bag x = _; rw [hpz₁]
      rw [hadh_x, h1, h2, hbg_x, ← hny, ← hnz, hqOf_nid y, hqOf_nid z]
      have ho2_eq : (tdChildOrder h.cap (a.left.getD (nid x) h.cap) (a.right.getD (nid x) h.cap)).1 = 2 := ho2
      simp only [ho2_eq, show (2 : ℕ) ≥ 1 by wr_omega, ↓reduceIte]
      dsimp only [ρ₁]
      rcases hrun₁.2.2 x y z hyz hch2 with hrun_yz | hrun_zy
      · exact hrun_yz.symm
      · rw [hrun_zy, hsym]; rfl

private lemma strengthen_dyn_stats_exact {numColors m : ℕ} {M k S : ℕ}
    {Q : Type*} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    {hList0 sList0 cList0 stateFlat0 : List ℕ}
    (qOf : ℕ → Q) (dyn : TdDynArrays) (i : ℕ)
    (hi : i ≤ (treePathPrefixBU D.tree
      (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu))
      (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt))).length)
    (hstat_out : ∀ y : Fin m,
      y ∉ pathToRoot D.tree (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)) ∪
           pathToRoot D.tree (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)) →
      hList0.getD (nid y) 0 = D.tree.height y ∧
      sList0.getD (nid y) 0 = D.tree.size y ∧
      cList0.getD (nid y) 0 = (D.component y).card)
    (hinv : TdRebuildInv A StateRep h.cap (dynEllAut k) S a.par a.left a.right
      (annSlotFinGraph (strengthenAnnTD D hv.isAnn hu hv_lt) nid) qOf
      ⟨hList0, sList0, cList0, stateFlat0⟩
      ((treePathPrefixBU D.tree
         (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu))
         (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt))).map nid)
      i dyn) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    ∀ y : Fin m,
      (∃ j < i, (W_fin.map nid).getD j 0 = nid y) ∨
        y ∉ pathToRoot D.tree tu ∪ pathToRoot D.tree tv →
      dyn.hList.getD (nid y) 0 = D.tree.height y ∧
      dyn.sList.getD (nid y) 0 = D.tree.size y ∧
      dyn.cList.getD (nid y) 0 = (D₁.component y).card := by
  intro tu tv W_fin D₁ y hy_case
  change i ≤ W_fin.length at hi
  have hcl := hv.clRep
  have hnid_lt : ∀ z : Fin m, nid z < h.cap := hcl.nid_lt
  have hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
  have hW_ok := treePathPrefixBU_refPrefixOk D tu tv
  have hW_set := treePathPrefixBU_toFinset D.tree tu tv
  have hpar_eq₁ : ∀ z : Fin m, a.par.getD (nid z) h.cap =
      match D₁.tree.parent z with | none => h.cap | some p => nid p := fun z => by
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    have hp := hcl.parent_eq z
    cases hpz : D.tree.parent z <;> simpa [hpz, DynTDArrays.toClFlatTD] using hp
  induction hht : D.tree.height y using Nat.strongRecOn generalizing y with
  | ind d ih =>
    rw [← hht]
    rcases hy_case with ⟨j, hj, hget⟩ | hy_out
    · have hst := hinv.2.2.2.2.2.2 j hj
      rw [hget] at hst
      have hrec : ∀ z : Fin m, D.tree.parent z = some y →
          dyn.hList.getD (nid z) 0 = D.tree.height z ∧
          dyn.sList.getD (nid z) 0 = D.tree.size z ∧
          dyn.cList.getD (nid z) 0 = (D₁.component z).card := by
        intro z hpz
        have hhz : D.tree.height z < d := by
          have hdz := D.tree.depth_eq_succ_of_parent hpz
          have hle : D.tree.height z + 1 ≤ D.tree.height y := by
            unfold RootedTree.height
            obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ ⟨z, D.tree.self_mem_subtree z⟩
              (fun q => D.tree.depth q - D.tree.depth z + 1)
            rw [hqe]
            have hanc_zq : D.tree.Ancestor z q := (D.tree.mem_subtree_iff).mp hq
            have hq_y : q ∈ D.tree.subtree y := (D.tree.mem_subtree_iff).mpr
              (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpz) hanc_zq)
            have hdq := D.tree.depth_le_of_ancestor hanc_zq
            have : D.tree.depth q - D.tree.depth z + 1 + 1 = D.tree.depth q - D.tree.depth y + 1 := by wr_omega
            rw [this]; exact Finset.le_sup (f := fun q => D.tree.depth q - D.tree.depth y + 1) hq_y
          wr_omega
        apply ih _ hhz z _ rfl
        by_cases hzW : z ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
        · left
          have hz_in : z ∈ W_fin := List.mem_toFinset.mp (hW_set ▸ hzW)
          obtain ⟨r, hr, hrg⟩ := List.getElem_of_mem hz_in
          have hj_fin : j < W_fin.length := by wr_omega
          have hy_eq : W_fin[j]'hj_fin = y := by
            rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map] at hget
            exact hcl.nid_inj hget
          have hr_lt_j : r < j := hW_ok.bottomUp r j hr hj_fin (by rw [hrg, hy_eq]; exact hpz)
          exact ⟨r, by wr_omega, by rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, hrg]⟩
        · exact Or.inr hzW
      have hadh_y : (if a.par.getD (nid y) h.cap = h.cap then ∅
          else (annSlotFinGraph D₁ nid (nid y)).verts ∩
            (annSlotFinGraph D₁ nid (a.par.getD (nid y) h.cap)).verts) = D₁.adhesion y :=
        annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ y
      have hcmp_eq := annotatedTD_card_component_rec hD₁ hv.isBin y
      have hs_eq := D.tree.size_eq_one_add_sum_children y
      obtain ⟨hl0, hl1, hl2, hl3, hl_le, hr_le⟩ := hcl.children_eq y
      change a.left.getD (nid y) h.cap ≤ h.cap at hl_le
      change a.right.getD (nid y) h.cap ≤ h.cap at hr_le
      have hcard_y : (bagFinGraph (D₁.bag y) (D₁.edges y)).verts.card = (D₁.bag y).card := rfl
      have hnid_y := annSlotFinGraph_nid (D := D₁) hcl.nid_inj y
      dsimp only [D₁] at hadh_y hcmp_eq hcard_y hnid_y ⊢
      rw [hst.1, hst.2.1, hst.2.2.1, hadh_y, hnid_y, hcard_y]
      by_cases hly : a.left.getD (nid y) h.cap < h.cap
      · by_cases hry : a.right.getD (nid y) h.cap < h.cap
        · obtain ⟨c1, c2, hcne, hc1, hc2, hch⟩ := hl3 hly hry
          change nid c1 = a.left.getD (nid y) h.cap at hc1
          change nid c2 = a.right.getD (nid y) h.cap at hc2
          have hp1 : D.tree.parent c1 = some y := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_self _ _)
          have hp2 : D.tree.parent c2 = some y := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hr1 := hrec c1 hp1; have hr2 := hrec c2 hp2
          dsimp only [D₁] at hr1 hr2
          have hh_eq := D.tree.height_eq_succ_sup_children (p := y) ⟨c1, by rw [hch]; simp⟩
          simp only [hly, hry, ↓reduceIte]
          rw [← hc1, ← hc2, hr1.1, hr1.2.1, hr1.2.2, hr2.1, hr2.2.1, hr2.2.2,
            hh_eq, hs_eq, hcmp_eq.2.2 c1 c2 hcne hch, hch, Finset.sup_insert, Finset.sup_singleton,
            Finset.sum_pair hcne]
          exact ⟨rfl, by wr_omega, by wr_omega⟩
        · have hry_eq : a.right.getD (nid y) h.cap = h.cap := by wr_omega
          obtain ⟨c1, hc1, hch⟩ := hl1 hly hry_eq
          change nid c1 = a.left.getD (nid y) h.cap at hc1
          have hp1 : D.tree.parent c1 = some y := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
          have hr1 := hrec c1 hp1
          dsimp only [D₁] at hr1
          have hh_eq := D.tree.height_eq_succ_sup_children (p := y) ⟨c1, by rw [hch]; simp⟩
          simp only [hly, hry, ↓reduceIte]
          rw [← hc1, hr1.1, hr1.2.1, hr1.2.2,
            hh_eq, hs_eq, hcmp_eq.2.1 c1 hch, hch, Finset.sup_singleton, Finset.sum_singleton]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · have hly_eq : a.left.getD (nid y) h.cap = h.cap := by wr_omega
        by_cases hry : a.right.getD (nid y) h.cap < h.cap
        · obtain ⟨c2, hc2, hch⟩ := hl2 hly_eq hry
          change nid c2 = a.right.getD (nid y) h.cap at hc2
          have hp2 : D.tree.parent c2 = some y := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
          have hr2 := hrec c2 hp2
          dsimp only [D₁] at hr2
          have hh_eq := D.tree.height_eq_succ_sup_children (p := y) ⟨c2, by rw [hch]; simp⟩
          simp only [hly, hry, ↓reduceIte]
          rw [← hc2, hr2.1, hr2.2.1, hr2.2.2,
            hh_eq, hs_eq, hcmp_eq.2.1 c2 hch, hch, Finset.sup_singleton, Finset.sum_singleton]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        · have hry_eq : a.right.getD (nid y) h.cap = h.cap := by wr_omega
          have hch := hl0 hly_eq hry_eq
          have hh_eq := D.tree.height_leaf hch
          simp only [hly, hry, ↓reduceIte]
          rw [hh_eq, hs_eq, hcmp_eq.1 hch, hch, Finset.sum_empty]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    · have hnot_in : ∀ j < i, (W_fin.map nid).getD j 0 ≠ nid y := by
        intro j hj heq
        have hj_fin : j < W_fin.length := by wr_omega
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map] at heq
        have hyj : W_fin[j]'hj_fin = y := hcl.nid_inj heq
        exact hy_out (hW_set ▸ List.mem_toFinset.mpr (hyj ▸ List.getElem_mem hj_fin))
      have hkeep := hinv.2.2.2.2.2.1 (nid y) (hnid_lt y) hnot_in
      have hs0 := hstat_out y hy_out
      have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt y hy_out
      exact ⟨hkeep.1.trans hs0.1, hkeep.2.1.trans hs0.2.1,
        hkeep.2.2.1.trans (hs0.2.2.trans (by rw [hout.2.2.2]))⟩

/-- Generic `TdRebuildPre` builder on `strengthenAnnTD` for any symmetric `DetTDAutomaton`
(parameterized by the automaton's `ExtraPre` and `CtxOk`), given the already-exact arrays
`blList`, `bagFlat`, `edgesFlat` matching `D₁ = strengthenAnnTD D hD hu hv`. -/
theorem strengthen_tdRebuildPre_generic {numColors m ws : ℕ} {M k S scrWords : ℕ}
    {Q : Type*} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (hsym : ∀ ell : ℕ, (A ell).IsSymmetric)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop)
    {blList bagFlat edgesFlat hList0 sList0 cList0 stateFlat0 ctx : List ℕ}
    (hbl_l : blList.length = h.cap)
    (hbag_l : bagFlat.length = h.cap * dynBagCap k)
    (hedg_l : edgesFlat.length = h.cap * (dynBagCap k * dynBagCap k))
    (hh0_l : hList0.length = h.cap) (hs0_l : sList0.length = h.cap)
    (hc0_l : cList0.length = h.cap) (hst0_l : stateFlat0.length = h.cap * S)
    (hctx : CtxOk (dynEllAut k) ctx) (hscr : 1 ≤ scrWords)
    (hws : h.cap + h.cap * (dynBagCap k * dynBagCap k) + h.cap * S +
      3 * dynBagCap k + scrWords + h.cap + 64 < 2 ^ ws)
    (hgeom : ∀ x : Fin m,
      blList.getD (nid x) 0 = ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x).card ∧
      flatRow bagFlat (dynBagCap k) (nid x) = encodeBagRow (dynBagCap k) ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x) ∧
      flatRow edgesFlat (dynBagCap k * dynBagCap k) (nid x) =
        encodeClAdj (dynBagCap k) (bagFinGraph ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x)
          ((strengthenAnnTD D hv.isAnn hu hv_lt).edges x)))
    (hstat_out : ∀ x : Fin m,
      x ∉ pathToRoot D.tree (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)) ∪
           pathToRoot D.tree (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)) →
      hList0.getD (nid x) 0 = D.tree.height x ∧
      sList0.getD (nid x) 0 = D.tree.size x ∧
      cList0.getD (nid x) 0 = (D.component x).card ∧
      StateRep (dynEllAut k) (D.adhesion x)
        ((A (dynEllAut k)).run (hsym _) (BoundariedTD.ofAnnotatedTD D)
          (BG := ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hv.isAnn, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow stateFlat0 S (nid x)))
    (hn_ws : 2 * m + 2 * s.n + dynBagCap k + 8 < 2 ^ ws)
    (hextra : ∀ (x : Fin m) (dyn : TdDynArrays),
      let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
      let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
      let W_fin := treePathPrefixBU D.tree tu tv
      let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
      let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
      let BG₁ : BoundariedGraph :=
        ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      let ρ₁ := (A (dynEllAut k)).run (hsym _) (BoundariedTD.ofAnnotatedTD D₁)
        (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
      let qOf : ℕ → Q := fun idx =>
        if hex : ∃ y : Fin m, nid y = idx then ρ₁ (Classical.choose hex) else ρ₁ tu
      let dIn : TdRebuildIn Q :=
        ⟨h.cap, dynEllAut k, S, scrWords, W_fin.map nid,
         a.par, a.left, a.right, blList, bagFlat, edgesFlat,
         ⟨hList0, sList0, cList0, stateFlat0⟩, annSlotFinGraph D₁ nid, qOf, ctx⟩
      ExtraPre (dIn.nodeAt dyn (nid x)).toEvalIn) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
    let BG₁ : BoundariedGraph :=
      ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ₁ := (A (dynEllAut k)).run (hsym _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qOf : ℕ → Q := fun idx =>
      if hex : ∃ y : Fin m, nid y = idx then ρ₁ (Classical.choose hex) else ρ₁ tu
    TdRebuildPre ws A StateRep CtxOk ExtraPre
      ⟨h.cap, dynEllAut k, S, scrWords, W_fin.map nid,
       a.par, a.left, a.right, blList, bagFlat, edgesFlat,
       ⟨hList0, sList0, cList0, stateFlat0⟩, annSlotFinGraph D₁ nid, qOf, ctx⟩ := by
  intro tu tv W_fin D₁ hD₁ BG₁ ρ₁ qOf
  have hcl := hv.clRep
  have hnid_lt : ∀ z : Fin m, nid z < h.cap := hcl.nid_lt
  have hws0 := hcl.wellSized
  have hW_ok := treePathPrefixBU_refPrefixOk D tu tv
  have hpar_eq : ∀ z : Fin m, a.par.getD (nid z) h.cap =
      match D.tree.parent z with | none => h.cap | some p => nid p := fun z => by
    have hp := hcl.parent_eq z
    cases hpz : D.tree.parent z <;> simpa [hpz, DynTDArrays.toClFlatTD] using hp
  have hW_set := treePathPrefixBU_toFinset D.tree tu tv
  have hm_le_cap : m ≤ h.cap := by have := hv.mLive_eq; have := hv.free_sum; wr_omega
  have hW_len_le : (W_fin.map nid).length ≤ h.cap := by
    rw [List.length_map]
    have h1 : W_fin.length = W_fin.toFinset.card := (List.toFinset_card_of_nodup hW_ok.nodup).symm
    have h2 : W_fin.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h2; wr_omega
  have hqOf_nid : ∀ y : Fin m, qOf (nid y) = ρ₁ y := fun y => by
    dsimp only [qOf]; have hex : ∃ z : Fin m, nid z = nid y := ⟨y, rfl⟩
    rw [dite_eq_left hex, hcl.nid_inj (Classical.choose_spec hex)]
  have hD₁_w : ∀ y : Fin m, (D₁.bag y).card ≤ dynBagCap k := fun y => by
    have := hv.width_le y
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]; split_ifs
    · have := Finset.card_insert_le u (D.bag y); unfold dynBagCap dynEllAut; wr_omega
    · unfold dynBagCap dynEllAut; wr_omega
  have hws_goal : h.cap + h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) + h.cap * S +
      3 * (dynEllAut k + 1) + scrWords + (W_fin.map nid).length + 64 < 2 ^ ws := by
    have hB_eq : dynBagCap k = dynEllAut k + 1 := rfl
    rw [hB_eq] at hws
    wr_omega
  refine ⟨hW_ok.nodup.map hcl.nid_inj, hws0.2.1, hws0.2.2.1, hws0.2.2.2.1, hbl_l, hbag_l, hedg_l,
    hh0_l, hs0_l, hc0_l, hst0_l, hctx, hscr, hws_goal, ?_⟩
  intro i hi
  have hi_fin : i < W_fin.length := by simpa using hi
  wr_set x := W_fin[i]'hi_fin
  have hx_eq : (W_fin.map nid)[i]'hi = nid x := by rw [List.getElem_map]
  dsimp only
  rw [hx_eq]
  have hx_lt : nid x < h.cap := hcl.nid_lt x
  have hpx_eq := hpar_eq x
  have hpx_le : a.par.getD (nid x) h.cap ≤ h.cap := by
    rw [hpx_eq]; cases D.tree.parent x with
    | none => exact le_rfl
    | some p => exact le_of_lt (hcl.nid_lt p)
  have hhb_x := annSlotFinGraph_nid (D := D₁) hcl.nid_inj x
  have hch_x := strengthen_childOrder_spec hv x
  refine ⟨hx_lt, hpx_le, annSlotFinGraph_isCanonical D₁ nid (nid x),
    by rw [hhb_x]; exact hD₁_w x,
    by rw [hhb_x]; exact (hgeom x).1,
    by rw [hhb_x]; exact (hgeom x).2.1,
    by rw [hhb_x]; exact (hgeom x).2.2, ?_, ?_, ?_, ?_⟩
  · intro hpx_lt
    cases hp : D.tree.parent x with
    | none => rw [hp] at hpx_eq; dsimp only at hpx_eq; wr_omega
    | some p =>
      rw [hp] at hpx_eq; dsimp only at hpx_eq
      rw [hpx_eq, annSlotFinGraph_nid hcl.nid_inj p]
      have hne_px : p ≠ x := fun h => by
        subst h; have := D.tree.depth_eq_succ_of_parent hp; wr_omega
      exact ⟨fun h => hne_px (hcl.nid_inj h), (hgeom p).1, hD₁_w p, (hgeom p).2.1⟩
  · intro hord1
    obtain ⟨y, hny, hpy⟩ := hch_x.2.1 hord1
    rw [← hny, annSlotFinGraph_nid hcl.nid_inj y]
    have hne_yx : y ≠ x := fun h => by subst h; have := D.tree.depth_eq_succ_of_parent hpy; wr_omega
    have hpy_eq : a.par.getD (nid y) h.cap = nid x := by rw [hpar_eq y, hpy]
    have hnot_ge : ∀ j, i ≤ j → j < (W_fin.map nid).length → (W_fin.map nid).getD j 0 ≠ nid y := by
      intro j hij hj heq
      have hj_fin : j < W_fin.length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
      have hyj : W_fin[j]'hj_fin = y := hcl.nid_inj heq
      have hlt := hW_ok.bottomUp j i hj_fin hi_fin (by rwa [hyj])
      wr_omega
    refine ⟨hcl.nid_lt y, fun h => hne_yx (hcl.nid_inj h), hpy_eq,
      (hgeom y).1, hD₁_w y, (hgeom y).2.1, hnot_ge, fun hnot_lt => ?_⟩
    have hy_not_W : y ∉ pathToRoot D.tree tu ∪ pathToRoot D.tree tv := by
      intro hyW
      have hy_list : y ∈ W_fin := List.mem_toFinset.mp (hW_set ▸ hyW)
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hy_list
      have hj_m : j < (W_fin.map nid).length := by simpa using hj
      have hj_getD : (W_fin.map nid).getD j 0 = nid y := by
        rw [List.getD_eq_getElem _ _ hj_m, List.getElem_map, hget]
      by_cases hji : j < i
      · exact hnot_lt j hji hj_getD
      · exact hnot_ge j (by wr_omega) hj_m hj_getD
    have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt y hy_not_W
    have hrun_out := strengthenAnnTD_run_outside_eq hv.isAnn hv.isBin hu hv_lt huv (A (dynEllAut k)) (hsym _) y hy_not_W
    have hadh_y : (D₁.bag y ∩ (annSlotFinGraph D₁ nid (nid x)).verts) = D.adhesion y := by
      rw [hhb_x]
      change D₁.bag y ∩ D₁.bag x = D.adhesion y
      have h1 : D₁.bag y ∩ D₁.bag x = D₁.adhesion y := strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpy
      rw [h1, hout.2.2.1]
    change StateRep (dynEllAut k) ((bagFinGraph (D₁.bag y) (D₁.edges y)).verts ∩ (annSlotFinGraph D₁ nid (nid x)).verts)
      (qOf (nid y)) (flatRow stateFlat0 S (nid y))
    rw [hqOf_nid y]; dsimp only [ρ₁]; rw [hrun_out]
    have : (bagFinGraph (D₁.bag y) (D₁.edges y)).verts = D₁.bag y := rfl
    rw [this, hadh_y]
    exact (hstat_out y hy_not_W).2.2.2
  · intro hord2
    obtain ⟨y, z, hyz, hny, hnz, hch2⟩ := hch_x.2.2.2 hord2
    have hpz : D.tree.parent z = some x :=
      (D.tree.mem_children_iff).mp (hch2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    rw [← hnz, annSlotFinGraph_nid hcl.nid_inj z]
    have hne_zx : z ≠ x := fun h => by subst h; have := D.tree.depth_eq_succ_of_parent hpz; wr_omega
    have hpz_eq : a.par.getD (nid z) h.cap = nid x := by rw [hpar_eq z, hpz]
    have hnot_ge : ∀ j, i ≤ j → j < (W_fin.map nid).length → (W_fin.map nid).getD j 0 ≠ nid z := by
      intro j hij hj heq
      have hj_fin : j < W_fin.length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
      have hzj : W_fin[j]'hj_fin = z := hcl.nid_inj heq
      have hlt := hW_ok.bottomUp j i hj_fin hi_fin (by rwa [hzj])
      wr_omega
    refine ⟨hcl.nid_lt z, fun h => hne_zx (hcl.nid_inj h),
      fun h => hyz.symm (hcl.nid_inj (h.trans hny.symm)), hpz_eq,
      (hgeom z).1, hD₁_w z, (hgeom z).2.1, hnot_ge, fun hnot_lt => ?_⟩
    have hz_not_W : z ∉ pathToRoot D.tree tu ∪ pathToRoot D.tree tv := by
      intro hzW
      have hz_list : z ∈ W_fin := List.mem_toFinset.mp (hW_set ▸ hzW)
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hz_list
      have hj_m : j < (W_fin.map nid).length := by simpa using hj
      have hj_getD : (W_fin.map nid).getD j 0 = nid z := by
        rw [List.getD_eq_getElem _ _ hj_m, List.getElem_map, hget]
      by_cases hji : j < i
      · exact hnot_lt j hji hj_getD
      · exact hnot_ge j (by wr_omega) hj_m hj_getD
    have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt z hz_not_W
    have hrun_out := strengthenAnnTD_run_outside_eq hv.isAnn hv.isBin hu hv_lt huv (A (dynEllAut k)) (hsym _) z hz_not_W
    have hadh_z : (D₁.bag z ∩ (annSlotFinGraph D₁ nid (nid x)).verts) = D.adhesion z := by
      rw [hhb_x]
      change D₁.bag z ∩ D₁.bag x = D.adhesion z
      have h1 : D₁.bag z ∩ D₁.bag x = D₁.adhesion z := strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpz
      rw [h1, hout.2.2.1]
    change StateRep (dynEllAut k) ((bagFinGraph (D₁.bag z) (D₁.edges z)).verts ∩ (annSlotFinGraph D₁ nid (nid x)).verts)
      (qOf (nid z)) (flatRow stateFlat0 S (nid z))
    rw [hqOf_nid z]; dsimp only [ρ₁]; rw [hrun_out]
    have : (bagFinGraph (D₁.bag z) (D₁.edges z)).verts = D₁.bag z := rfl
    rw [this, hadh_z]
    exact (hstat_out z hz_not_W).2.2.2
  · intro dyn hinv
    have heval_eq := strengthen_tdAutEvalResult_eq hv hu hv_lt huv A hsym
      (S := S) (scrWords := scrWords) (blList := blList) (bagFlat := bagFlat)
      (edgesFlat := edgesFlat) (ctx := ctx) ⟨hList0, sList0, cList0, stateFlat0⟩ dyn x
    have hstat_le : ∀ w : Fin m, (D.tree.parent w = some x) →
        dyn.hList.getD (nid w) 0 ≤ m ∧ dyn.sList.getD (nid w) 0 ≤ m ∧ dyn.cList.getD (nid w) 0 ≤ s.n := by
      intro w hpw
      have hw_case : (∃ j < i, (W_fin.map nid).getD j 0 = nid w) ∨
          w ∉ pathToRoot D.tree tu ∪ pathToRoot D.tree tv := by
        by_cases hwW : w ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
        · left
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hW_set ▸ hwW))
          have hlt := hW_ok.bottomUp j i hj hi_fin (by rw [hget]; exact hpw)
          exact ⟨j, hlt, by rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, hget]⟩
        · exact Or.inr hwW
      have hex := strengthen_dyn_stats_exact hv hu hv_lt huv A StateRep qOf dyn i (le_of_lt hi_fin)
        (fun y hy => ⟨(hstat_out y hy).1, (hstat_out y hy).2.1, (hstat_out y hy).2.2.1⟩)
        hinv w hw_case
      have h1 : D.tree.height w ≤ m := by
        have := D.tree.height_le_size w; have : D.tree.size w ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        simp only [Fintype.card_fin] at this; wr_omega
      have h2 : D.tree.size w ≤ m := by
        have : D.tree.size w ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        simp only [Fintype.card_fin] at this; wr_omega
      have h3 : (D₁.component w).card ≤ s.n := by
        have hsub : D₁.component w ⊆ Finset.range s.n := by
          intro z hz; obtain ⟨y, _, hzy⟩ := (D₁.mem_bags_iff).mp (Finset.mem_sdiff.mp hz).1
          exact hD₁.1.1 y hzy
        have := Finset.card_le_card hsub; simpa using this
      exact ⟨hex.1 ▸ h1, hex.2.1 ▸ h2, hex.2.2 ▸ h3⟩
    have hbounds :
        let l := a.left.getD (nid x) h.cap
        let r := a.right.getD (nid x) h.cap
        let lh := if l < h.cap then dyn.hList.getD l 0 else 0
        let rh := if r < h.cap then dyn.hList.getD r 0 else 0
        let ls := if l < h.cap then dyn.sList.getD l 0 else 0
        let rs := if r < h.cap then dyn.sList.getD r 0 else 0
        let lc := if l < h.cap then dyn.cList.getD l 0 else 0
        let rc := if r < h.cap then dyn.cList.getD r 0 else 0
        1 + max lh rh < 2 ^ ws ∧ 1 + ls + rs < 2 ^ ws ∧ lc + rc + (dynEllAut k + 1) < 2 ^ ws := by
      dsimp only
      obtain ⟨_, h1, h2, h3, hl_le, hr_le⟩ := hcl.children_eq x
      wr_set l := a.left.getD (nid x) h.cap
      wr_set r := a.right.getD (nid x) h.cap
      change l ≤ h.cap at hl_le; change r ≤ h.cap at hr_le
      have hl_b : (if l < h.cap then dyn.hList.getD l 0 else 0) ≤ m ∧
          (if l < h.cap then dyn.sList.getD l 0 else 0) ≤ m ∧
          (if l < h.cap then dyn.cList.getD l 0 else 0) ≤ s.n := by
        by_cases hl : l < h.cap
        · simp only [hl, ↓reduceIte]
          by_cases hr : r < h.cap
          · obtain ⟨c1, _, _, hc1, _, hch⟩ := h3 hl hr
            change nid c1 = l at hc1
            rw [← hc1]; exact hstat_le c1 ((D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_self _ _))
          · obtain ⟨c1, hc1, hch⟩ := h1 hl (show r = h.cap by wr_omega)
            change nid c1 = l at hc1
            rw [← hc1]; exact hstat_le c1 ((D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _))
        · simp [hl]
      have hr_b : (if r < h.cap then dyn.hList.getD r 0 else 0) ≤ m ∧
          (if r < h.cap then dyn.sList.getD r 0 else 0) ≤ m ∧
          (if r < h.cap then dyn.cList.getD r 0 else 0) ≤ s.n := by
        by_cases hr : r < h.cap
        · simp only [hr, ↓reduceIte]
          by_cases hl : l < h.cap
          · obtain ⟨_, c2, _, _, hc2, hch⟩ := h3 hl hr
            change nid c2 = r at hc2
            rw [← hc2]; exact hstat_le c2 ((D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · obtain ⟨c2, hc2, hch⟩ := h2 (show l = h.cap by wr_omega) hr
            change nid c2 = r at hc2
            rw [← hc2]; exact hstat_le c2 ((D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _))
        · simp [hr]
      unfold dynBagCap at hn_ws; wr_omega
    exact ⟨heval_eq, hextra x dyn, hbounds⟩

/-- `clAutExtraPre` holds at every node of `strengthenAnnTD`. -/
theorem strengthen_clAutExtraPre {numColors m ws : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    {blList bagFlat edgesFlat : List ℕ} (dyn : TdDynArrays) (x : Fin m)
    (hws : 2 * leanSmallClosureC k * (m + 1) + dynScl k +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + 64 < 2 ^ ws) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
    let BG₁ : BoundariedGraph :=
      ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ₁ := (closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
      (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qOf : ℕ → ClosureState := fun idx =>
      if hex : ∃ y : Fin m, nid y = idx then ρ₁ (Classical.choose hex) else ρ₁ tu
    let dIn : TdRebuildIn ClosureState :=
      ⟨h.cap, dynEllAut k, dynScl k, clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k),
       W_fin.map nid, a.par, a.left, a.right, blList, bagFlat, edgesFlat,
       dyn, annSlotFinGraph D₁ nid, qOf, [leanSmallClosureC k, dynEllAut k]⟩
    clAutExtraPre (leanSmallClosureC k) ws (dIn.nodeAt dyn (nid x)).toEvalIn := by
  intro tu tv W_fin D₁ hD₁ BG₁ ρ₁ qOf dIn
  have hcl := hv.clRep
  have hnid_lt : ∀ z : Fin m, nid z < h.cap := hcl.nid_lt
  have hqOf_nid : ∀ y : Fin m, qOf (nid y) = ρ₁ y := fun y => by
    dsimp only [qOf]; have hex : ∃ z : Fin m, nid z = nid y := ⟨y, rfl⟩
    rw [dite_eq_left hex, hcl.nid_inj (Classical.choose_spec hex)]
  have hhb_x : annSlotFinGraph D₁ nid (nid x) = bagFinGraph (D₁.bag x) (D₁.edges x) :=
    annSlotFinGraph_nid hcl.nid_inj x
  have hpar_eq₁ : ∀ z : Fin m, a.par.getD (nid z) h.cap =
      match D₁.tree.parent z with | none => h.cap | some p => nid p := fun z => by
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    have hp := hcl.parent_eq z
    cases hpz : D.tree.parent z <;> simpa [hpz, DynTDArrays.toClFlatTD] using hp
  have hadh_x : (if a.par.getD (nid x) h.cap = h.cap then ∅
      else (annSlotFinGraph D₁ nid (nid x)).verts ∩
        (annSlotFinGraph D₁ nid (a.par.getD (nid x) h.cap)).verts) = D₁.adhesion x :=
    annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ x
  have hXB : D₁.adhesion x ⊆ D₁.bag x := by
    unfold RootedTD.adhesion; cases D₁.tree.parent x <;> simp [Finset.inter_subset_left]
  obtain ⟨_, hl1, hl2, hl3, hl_le, hr_le⟩ := hcl.children_eq x
  wr_set l := a.left.getD (nid x) h.cap
  wr_set r := a.right.getD (nid x) h.cap
  change l ≤ h.cap at hl_le; change r ≤ h.cap at hr_le
  have hc_pos : 2 * leanSmallClosureC k < 2 ^ ws := by
    have : 1 ≤ m + 1 := by wr_omega
    have : 2 * leanSmallClosureC k ≤ 2 * leanSmallClosureC k * (m + 1) := Nat.le_mul_of_pos_right _ this
    wr_omega
  refine ⟨rfl, rfl, ?_, ?_, fun _ => hc_pos, ?_, ?_,
    by dsimp only [TdRecomputeNodeIn.toEvalIn, TdRebuildIn.nodeAt, dIn]; wr_omega⟩
  · unfold TdRecomputeNodeIn.toEvalIn TdRebuildIn.nodeAt; dsimp only [dIn]
    rw [hadh_x]
    by_cases hl : l < h.cap
    · by_cases hr : r < h.cap
      · obtain ⟨y, z, hyz, hny, hnz, hch⟩ := hl3 hl hr
        change nid y = l at hny; change nid z = r at hnz
        have hpy : D.tree.parent y = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_self _ _)
        have hpz : D.tree.parent z = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hord : tdChildOrder h.cap l r = (2, l, r) := by unfold tdChildOrder; simp [hl, hr]
        rw [hord]; dsimp only
        rw [hhb_x, ← hny, ← hnz, hqOf_nid y, hqOf_nid z,
          annSlotFinGraph_nid hcl.nid_inj y, annSlotFinGraph_nid hcl.nid_inj z]
        have hy_adh : (bagFinGraph (D₁.bag y) (D₁.edges y)).verts ∩ (bagFinGraph (D₁.bag x) (D₁.edges x)).verts = D₁.adhesion y :=
          strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpy
        have hz_adh : (bagFinGraph (D₁.bag z) (D₁.edges z)).verts ∩ (bagFinGraph (D₁.bag x) (D₁.edges x)).verts = D₁.adhesion z :=
          strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpz
        rw [hy_adh, hz_adh]
        have hpy_props := closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin y
        have hpz_props := closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin z
        unfold clTargetCands; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
        exact candUniqOnClass_of_disjoint
          (child_component_disjoint_parent_bag hD₁.1 hpy)
          (child_component_disjoint_parent_bag hD₁.1 hpz)
          (distinct_children_components_disjoint hD₁.1 hpy hpz hyz)
          hXB
          (fun q hq => (hpy_props.1 q hq).2) (fun q hq => (hpz_props.1 q hq).2)
          hpy_props.2 hpz_props.2
      · obtain ⟨y, hny, hch⟩ := hl1 hl (show r = h.cap by wr_omega)
        change nid y = l at hny
        have hpy : D.tree.parent y = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
        have hord : tdChildOrder h.cap l r = (1, l, h.cap) := by unfold tdChildOrder; simp [hl, hr]
        rw [hord]; dsimp only
        rw [hhb_x, ← hny, hqOf_nid y, annSlotFinGraph_nid hcl.nid_inj y]
        have hy_adh : (bagFinGraph (D₁.bag y) (D₁.edges y)).verts ∩ (bagFinGraph (D₁.bag x) (D₁.edges x)).verts = D₁.adhesion y :=
          strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpy
        rw [hy_adh]
        have hpy_props := closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin y
        unfold clTargetCands; simp only [one_ne_zero, ↓reduceIte]
        exact candUniqOnClass_of_disjoint (C_z := ∅)
          (child_component_disjoint_parent_bag hD₁.1 hpy)
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
          hXB
          (fun q hq => (hpy_props.1 q hq).2)
          (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
          hpy_props.2
          (fun q₁ h1 q₂ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · by_cases hr : r < h.cap
      · obtain ⟨y, hny, hch⟩ := hl2 (show l = h.cap by wr_omega) hr
        change nid y = r at hny
        have hpy : D.tree.parent y = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
        have hord : tdChildOrder h.cap l r = (1, r, h.cap) := by unfold tdChildOrder; simp [hl, hr]
        rw [hord]; dsimp only
        rw [hhb_x, ← hny, hqOf_nid y, annSlotFinGraph_nid hcl.nid_inj y]
        have hy_adh : (bagFinGraph (D₁.bag y) (D₁.edges y)).verts ∩ (bagFinGraph (D₁.bag x) (D₁.edges x)).verts = D₁.adhesion y :=
          strengthen_adhesion_of_parent hv.isAnn hu hv_lt hpy
        rw [hy_adh]
        have hpy_props := closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin y
        unfold clTargetCands; simp only [one_ne_zero, ↓reduceIte]
        exact candUniqOnClass_of_disjoint (C_z := ∅)
          (child_component_disjoint_parent_bag hD₁.1 hpy)
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
          hXB
          (fun q hq => (hpy_props.1 q hq).2)
          (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
          hpy_props.2
          (fun q₁ h1 q₂ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
      · have hord : tdChildOrder h.cap l r = (0, h.cap, h.cap) := by unfold tdChildOrder; simp [hl, hr]
        rw [hord]; dsimp only; rw [hhb_x]
        exact clTargetCands_zero_candUniq _ _ hXB _ _ _ _
  · intro _ u1 hu1 v1 hv1
    dsimp only [TdRecomputeNodeIn.toEvalIn, TdRebuildIn.nodeAt, dIn] at hu1 hv1 ⊢
    rw [hadh_x] at hu1 hv1; rw [hhb_x]
    exact annotatedTD_no_edge_in_adhesion hD₁ x u1 hu1 v1 hv1
  · intro har1 qy hqy
    dsimp only [TdRecomputeNodeIn.toEvalIn, TdRebuildIn.nodeAt, dIn] at har1 hqy ⊢
    have h1 : ∃ y : Fin m, nid y = (tdChildOrder h.cap l r).2.1 := by
      have hch := strengthen_childOrder_spec hv x
      obtain ⟨y, hny, _⟩ := hch.2.2.1 har1
      exact ⟨y, hny⟩
    obtain ⟨y, hny⟩ := h1
    rw [← hny, hqOf_nid y] at hqy
    have hqy_le := ((closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin y).1 qy hqy).1
    have hmul : 2 * leanSmallClosureC k * (m + 1) = 2 * (leanSmallClosureC k * m) + 2 * leanSmallClosureC k := by ring
    wr_omega
  · intro har2 qy hqy qz hqz
    dsimp only [TdRecomputeNodeIn.toEvalIn, TdRebuildIn.nodeAt, dIn] at har2 hqy hqz ⊢
    have hch := strengthen_childOrder_spec hv x
    obtain ⟨y, z, _, hny, hnz, _⟩ := hch.2.2.2 har2
    rw [← hny, hqOf_nid y] at hqy
    rw [← hnz, hqOf_nid z] at hqz
    have hqy_le := ((closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin y).1 qy hqy).1
    have hqz_le := ((closureRun_entry_props (c := leanSmallClosureC k) (ℓ := dynEllAut k) hD₁ hv.isBin z).1 qz hqz).1
    have hmul : 2 * leanSmallClosureC k * (m + 1) = 2 * (leanSmallClosureC k * m) + 2 * leanSmallClosureC k := by ring
    wr_omega

/-- `witExtraPre` holds at every node of `strengthenAnnTD`. -/
theorem strengthen_witExtraPre {numColors m ws : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    {blList bagFlat edgesFlat : List ℕ} (dyn : TdDynArrays) (x : Fin m)
    (hws : s.n + dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates +
      witEvalScrWords (dynEllAut k) + 64 < 2 ^ ws) :
    let A := witnessDTA (dynEllAut k) numColors φ
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
    let BG₁ : BoundariedGraph :=
      ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ₁ := (witAutFamily (dynEllAut k) numColors s.colorMask A (dynEllAut k)).run
      (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
      (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
    let qOf : ℕ → WitnessStateOf (dynEllAut k) A.numStates := fun idx =>
      if hex : ∃ y : Fin m, nid y = idx then ρ₁ (Classical.choose hex) else ρ₁ tu
    let dIn : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) :=
      ⟨h.cap, dynEllAut k, dynSwit k A.numStates, witEvalScrWords (dynEllAut k),
       W_fin.map nid, a.par, a.left, a.right, blList, bagFlat, edgesFlat,
       dyn, annSlotFinGraph D₁ nid, qOf,
       witCtxList (dynEllAut k) s.n numColors s.colorMask A⟩
    witExtraPre (dynEllAut k) s.n numColors A ws (dIn.nodeAt dyn (nid x)).toEvalIn := by
  intro A tu tv W_fin D₁ hD₁ BG₁ ρ₁ qOf dIn
  refine ⟨rfl, rfl, ?_, hws⟩
  intro w hw
  dsimp only [TdRecomputeNodeIn.toEvalIn, TdRebuildIn.nodeAt, dIn] at hw
  rw [annSlotFinGraph_nid hv.clRep.nid_inj x] at hw
  exact Finset.mem_range.mp (hD₁.1.1 x hw)

end StrengthenRebuildPre

end MinorDecomp.Dyn
