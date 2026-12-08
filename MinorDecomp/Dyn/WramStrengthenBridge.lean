module

public import MinorDecomp.Dyn.WramStrengthenRebuildPre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Final `RefDynValid` Bridge for `dynStrengthen` (`WramStrengthenBridge`)

Combines the slot-graph geometry agreement (`WramStrengthenGeom`) with the postconditions of
the closure and witness `tdRebuildBottomUp` calls (`WramStrengthenRebuildPre`) along the
bottom-up path prefix `W_fin.map nid` to establish `RefDynValid` (`WramRefineDriverSpec`) on
`strengthenAnnTD D hD hu hv` for `s.addEdge hu hv huv`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenFinalBridge

/-- Final bridge to `RefDynValid`: combining geometry agreement with the postconditions of the
closure and witness `tdRebuildBottomUp` calls along `W_fin.map nid` yields `RefDynValid` on
`strengthenAnnTD D hD hu hv` for `s.addEdge hu hv huv`. -/
theorem strengthen_refDynValid_of_rebuild {numColors m : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v)
    {blList bagFlat edgesFlat top1 hL₁ sL₁ cL₁ stCl hL sL cL stWit : List ℕ}
    (hbl_l : blList.length = h.cap)
    (hbag_l : bagFlat.length = h.cap * dynBagCap k)
    (hedg_l : edgesFlat.length = h.cap * (dynBagCap k * dynBagCap k))
    (htop_l : top1.length = s.n)
    (hgeom : ∀ x : Fin m,
      blList.getD (nid x) 0 = ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x).card ∧
      flatRow bagFlat (dynBagCap k) (nid x) = encodeBagRow (dynBagCap k) ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x) ∧
      flatRow edgesFlat (dynBagCap k * dynBagCap k) (nid x) =
        encodeClAdj (dynBagCap k) (bagFinGraph ((strengthenAnnTD D hv.isAnn hu hv_lt).bag x)
          ((strengthenAnnTD D hv.isAnn hu hv_lt).edges x)))
    (htop_D₁ : ∀ w (hw : w < s.n),
      top1.getD w h.cap = nid ((strengthenAnnTD D hv.isAnn hu hv_lt).toRootedTD.topNode
        (strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv).1 (Finset.mem_range.mpr hw)))
    (hret : ∀ idx < h.cap, (∀ x : Fin m, nid x ≠ idx) → blList.getD idx 0 = 0)
    (hcl_inv :
      let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
      let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
      let W_fin := treePathPrefixBU D.tree tu tv
      let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
      let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
      let BG₁ : BoundariedGraph :=
        ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      let ρCl := (closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
        (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D₁)
        (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
      let qCl : ℕ → ClosureState := fun idx =>
        if hex : ∃ y : Fin m, nid y = idx then ρCl (Classical.choose hex) else ρCl tu
      TdRebuildInv (fun ell => closureAutomaton (leanSmallClosureC k) ell)
        (clStateRowRep (leanSmallClosureC k)) h.cap (dynEllAut k) (dynScl k)
        a.par a.left a.right (annSlotFinGraph D₁ nid) qCl
        ⟨a.height, a.size, a.cmp, a.clState⟩ (W_fin.map nid) (W_fin.map nid).length
        ⟨hL₁, sL₁, cL₁, stCl⟩)
    (hwit_inv :
      let A := witnessDTA (dynEllAut k) numColors φ
      let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
      let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
      let W_fin := treePathPrefixBU D.tree tu tv
      let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
      let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
      let BG₁ : BoundariedGraph :=
        ⟨(s.addEdge hu hv_lt huv).adj, Finset.range s.n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      let ρWit := (witAutFamily (dynEllAut k) numColors s.colorMask A (dynEllAut k)).run
        (hornerWitnessAutomatonOf_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
        (BG := BG₁) ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin
      let qWit : ℕ → WitnessStateOf (dynEllAut k) A.numStates := fun idx =>
        if hex : ∃ y : Fin m, nid y = idx then ρWit (Classical.choose hex) else ρWit tu
      TdRebuildInv (witAutFamily (dynEllAut k) numColors s.colorMask A)
        (witStateRepFamily (dynEllAut k) s.n A.numStates) h.cap (dynEllAut k) (dynSwit k A.numStates)
        a.par a.left a.right (annSlotFinGraph D₁ nid) qWit
        ⟨hL₁, sL₁, cL₁, a.witState⟩ (W_fin.map nid) (W_fin.map nid).length
        ⟨hL, sL, cL, stWit⟩) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let s' := s.addEdge hu hv_lt huv
    let a' : DynTDArrays :=
      { par := a.par, left := a.left, right := a.right,
        bagLen := blList, bag := bagFlat, edges := edgesFlat,
        dep := a.dep, height := hL, size := sL, cmp := cL,
        top := top1, clState := stCl, witState := stWit, freeStack := a.freeStack }
    RefDynValid M k φ h a' s' D₁ nid W_fin.toFinset := by
  intro tu tv W_fin D₁ s' a'
  have hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
  have hcl := hv.clRep
  have hwit := hv.witRep
  have hnid_lt : ∀ z : Fin m, nid z < h.cap := hcl.nid_lt
  have hpar_eq₁ : ∀ z : Fin m, a.par.getD (nid z) h.cap =
      match D₁.tree.parent z with | none => h.cap | some p => nid p := fun z => by
    dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]
    have hp := hcl.parent_eq z
    cases hpz : D.tree.parent z <;> simpa [hpz, DynTDArrays.toClFlatTD] using hp
  have hW_set := treePathPrefixBU_toFinset D.tree tu tv
  have hws_cl := hcl.wellSized
  have hws_wit := hwit.wellSized
  have hstats : ∀ x : Fin m,
      hL.getD (nid x) 0 = D.tree.height x ∧
      sL.getD (nid x) 0 = D.tree.size x ∧
      cL.getD (nid x) 0 = (D₁.component x).card := by
    intro x
    induction hht : D.tree.height x using Nat.strongRecOn generalizing x with
    | ind d ih =>
      rw [← hht]
      by_cases hxW : x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hW_set ▸ hxW))
        have hj_m : j < (W_fin.map nid).length := by simpa using hj
        have hst := hwit_inv.2.2.2.2.2.2 j hj_m
        have hgetD : (W_fin.map nid).getD j 0 = nid x := by
          rw [List.getD_eq_getElem _ _ hj_m, List.getElem_map, hget]
        rw [hgetD] at hst
        dsimp only at hst
        have hrec : ∀ z : Fin m, D.tree.parent z = some x →
            hL.getD (nid z) 0 = D.tree.height z ∧
            sL.getD (nid z) 0 = D.tree.size z ∧
            cL.getD (nid z) 0 = (D₁.component z).card := by
          intro z hpz
          have hhz : D.tree.height z < d := by
            have hdz := D.tree.depth_eq_succ_of_parent hpz
            have hle : D.tree.height z + 1 ≤ D.tree.height x := by
              unfold RootedTree.height
              obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ ⟨z, D.tree.self_mem_subtree z⟩
                (fun q => D.tree.depth q - D.tree.depth z + 1)
              rw [hqe]
              have hanc_zq : D.tree.Ancestor z q := (D.tree.mem_subtree_iff).mp hq
              have hq_x : q ∈ D.tree.subtree x := (D.tree.mem_subtree_iff).mpr
                (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpz) hanc_zq)
              have hdq := D.tree.depth_le_of_ancestor hanc_zq
              have : D.tree.depth q - D.tree.depth z + 1 + 1 = D.tree.depth q - D.tree.depth x + 1 := by wr_omega
              rw [this]; exact Finset.le_sup (f := fun q => D.tree.depth q - D.tree.depth x + 1) hq_x
            wr_omega
          exact ih _ hhz z rfl
        have hadh_x : (if a.par.getD (nid x) h.cap = h.cap then ∅
            else (annSlotFinGraph D₁ nid (nid x)).verts ∩
              (annSlotFinGraph D₁ nid (a.par.getD (nid x) h.cap)).verts) = D₁.adhesion x :=
          annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ x
        have hcmp_eq := annotatedTD_card_component_rec hD₁ hv.isBin x
        have hs_eq := D.tree.size_eq_one_add_sum_children x
        obtain ⟨hl0, hl1, hl2, hl3, hl_le, hr_le⟩ := hcl.children_eq x
        change a.left.getD (nid x) h.cap ≤ h.cap at hl_le
        change a.right.getD (nid x) h.cap ≤ h.cap at hr_le
        have hcard_x : (bagFinGraph (D₁.bag x) (D₁.edges x)).verts.card = (D₁.bag x).card := rfl
        have hnid_x := annSlotFinGraph_nid (D := D₁) hcl.nid_inj x
        dsimp only [D₁] at hadh_x hcmp_eq hcard_x hnid_x ⊢
        rw [hst.1, hst.2.1, hst.2.2.1, hadh_x, hnid_x, hcard_x]
        by_cases hlx : a.left.getD (nid x) h.cap < h.cap
        · by_cases hrx : a.right.getD (nid x) h.cap < h.cap
          · obtain ⟨c1, c2, hcne, hc1, hc2, hch⟩ := hl3 hlx hrx
            change nid c1 = a.left.getD (nid x) h.cap at hc1
            change nid c2 = a.right.getD (nid x) h.cap at hc2
            have hp1 : D.tree.parent c1 = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_self _ _)
            have hp2 : D.tree.parent c2 = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hr1 := hrec c1 hp1; have hr2 := hrec c2 hp2
            dsimp only [D₁] at hr1 hr2
            have hh_eq := D.tree.height_eq_succ_sup_children (p := x) ⟨c1, by rw [hch]; simp⟩
            simp only [hlx, hrx, ↓reduceIte]
            rw [← hc1, ← hc2, hr1.1, hr1.2.1, hr1.2.2, hr2.1, hr2.2.1, hr2.2.2,
              hh_eq, hs_eq, hcmp_eq.2.2 c1 c2 hcne hch, hch, Finset.sup_insert, Finset.sup_singleton,
              Finset.sum_pair hcne]
            exact ⟨rfl, by wr_omega, by wr_omega⟩
          · obtain ⟨c1, hc1, hch⟩ := hl1 hlx (show a.right.getD (nid x) h.cap = h.cap by wr_omega)
            change nid c1 = a.left.getD (nid x) h.cap at hc1
            have hp1 : D.tree.parent c1 = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
            have hr1 := hrec c1 hp1
            dsimp only [D₁] at hr1
            have hh_eq := D.tree.height_eq_succ_sup_children (p := x) ⟨c1, by rw [hch]; simp⟩
            simp only [hlx, hrx, ↓reduceIte]
            rw [← hc1, hr1.1, hr1.2.1, hr1.2.2,
              hh_eq, hs_eq, hcmp_eq.2.1 c1 hch, hch, Finset.sup_singleton, Finset.sum_singleton]
            exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        · by_cases hrx : a.right.getD (nid x) h.cap < h.cap
          · obtain ⟨c2, hc2, hch⟩ := hl2 (show a.left.getD (nid x) h.cap = h.cap by wr_omega) hrx
            change nid c2 = a.right.getD (nid x) h.cap at hc2
            have hp2 : D.tree.parent c2 = some x := (D.tree.mem_children_iff).mp (hch ▸ Finset.mem_singleton_self _)
            have hr2 := hrec c2 hp2
            dsimp only [D₁] at hr2
            have hh_eq := D.tree.height_eq_succ_sup_children (p := x) ⟨c2, by rw [hch]; simp⟩
            simp only [hlx, hrx, ↓reduceIte]
            rw [← hc2, hr2.1, hr2.2.1, hr2.2.2,
              hh_eq, hs_eq, hcmp_eq.2.1 c2 hch, hch, Finset.sup_singleton, Finset.sum_singleton]
            exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
          · have hch := hl0 (show a.left.getD (nid x) h.cap = h.cap by wr_omega)
              (show a.right.getD (nid x) h.cap = h.cap by wr_omega)
            have hh_eq := D.tree.height_leaf hch
            simp only [hlx, hrx, ↓reduceIte]
            rw [hh_eq, hs_eq, hcmp_eq.1 hch, hch, Finset.sum_empty]
            exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · have hnot : ∀ j < (W_fin.map nid).length, (W_fin.map nid).getD j 0 ≠ nid x := by
          intro j hj heq
          have hj_fin : j < W_fin.length := by simpa using hj
          rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
          exact hxW (hW_set ▸ List.mem_toFinset.mpr (hcl.nid_inj heq ▸ List.getElem_mem hj_fin))
        have hk2 := hwit_inv.2.2.2.2.2.1 (nid x) (hnid_lt x) hnot
        have hk1 := hcl_inv.2.2.2.2.2.1 (nid x) (hnid_lt x) hnot
        have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt x hxW
        have hh_old : a.height.getD (nid x) 0 = D.tree.height x := hcl.height_eq x
        have hs_old : a.size.getD (nid x) 0 = D.tree.size x := hcl.size_eq x
        have hc_old : a.cmp.getD (nid x) 0 = (D.component x).card := hcl.cmpsize_eq x
        exact ⟨hk2.1.trans (hk1.1.trans hh_old),
          hk2.2.1.trans (hk1.2.1.trans hs_old),
          hk2.2.2.1.trans (hk1.2.2.1.trans (hc_old.trans (by rw [hout.2.2.2])))⟩
  have hcl_state : ∀ x : Fin m,
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D₁.adhesion x)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D₁)
          (BG := ⟨s'.adj, Finset.range s'.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow stCl (dynScl k) (nid x)) := by
    intro x
    by_cases hxW : x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hW_set ▸ hxW))
      have hj_m : j < (W_fin.map nid).length := by simpa using hj
      have hst := (hcl_inv.2.2.2.2.2.2 j hj_m).2.2.2
      have hgetD : (W_fin.map nid).getD j 0 = nid x := by
        rw [List.getD_eq_getElem _ _ hj_m, List.getElem_map, hget]
      rw [hgetD] at hst
      dsimp only at hst
      have hadh_x : (if a.par.getD (nid x) h.cap = h.cap then ∅
          else (annSlotFinGraph D₁ nid (nid x)).verts ∩
            (annSlotFinGraph D₁ nid (a.par.getD (nid x) h.cap)).verts) = D₁.adhesion x :=
        annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ x
      dsimp only [D₁] at hadh_x
      rw [hadh_x] at hst
      have hex : ∃ y : Fin m, nid y = nid x := ⟨x, rfl⟩
      rw [dite_eq_left hex, hcl.nid_inj (Classical.choose_spec hex)] at hst
      exact hst
    · have hnot : ∀ j < (W_fin.map nid).length, (W_fin.map nid).getD j 0 ≠ nid x := by
        intro j hj heq
        have hj_fin : j < W_fin.length := by simpa using hj
        rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
        exact hxW (hW_set ▸ List.mem_toFinset.mpr (hcl.nid_inj heq ▸ List.getElem_mem hj_fin))
      have hk1 := (hcl_inv.2.2.2.2.2.1 (nid x) (hnid_lt x) hnot).2.2.2
      have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt x hxW
      have hrun := strengthenAnnTD_run_outside_eq hv.isAnn hv.isBin hu hv_lt huv
        (closureAutomaton (leanSmallClosureC k) (dynEllAut k)) (closureAutomaton_isSymmetric _ _) x hxW
      rw [hk1, hout.2.2.1]
      change clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D.adhesion x)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D₁)
          (BG := ⟨s'.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow a.clState (dynScl k) (nid x))
      rw [hrun]
      exact hcl.state_eq x
  have hwit_state : ∀ x : Fin m,
      witStateRep (dynEllAut k) s'.n (witnessDTA (dynEllAut k) numColors φ).numStates (D₁.adhesion x)
        ((hornerWitnessAutomaton (dynEllAut k) numColors s'.colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
          (BG := ⟨s'.adj, Finset.range s'.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow stWit (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid x)) := by
    intro x
    by_cases hxW : x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hW_set ▸ hxW))
      have hj_m : j < (W_fin.map nid).length := by simpa using hj
      have hst := (hwit_inv.2.2.2.2.2.2 j hj_m).2.2.2
      have hgetD : (W_fin.map nid).getD j 0 = nid x := by
        rw [List.getD_eq_getElem _ _ hj_m, List.getElem_map, hget]
      rw [hgetD] at hst
      dsimp only at hst
      have hadh_x : (if a.par.getD (nid x) h.cap = h.cap then ∅
          else (annSlotFinGraph D₁ nid (nid x)).verts ∩
            (annSlotFinGraph D₁ nid (a.par.getD (nid x) h.cap)).verts) = D₁.adhesion x :=
        annSlotFinGraph_adhesion_eq hcl.nid_inj hnid_lt hpar_eq₁ x
      dsimp only [D₁] at hadh_x
      rw [hadh_x] at hst
      have hex : ∃ y : Fin m, nid y = nid x := ⟨x, rfl⟩
      rw [dite_eq_left hex, hcl.nid_inj (Classical.choose_spec hex)] at hst
      exact hst
    · have hnot : ∀ j < (W_fin.map nid).length, (W_fin.map nid).getD j 0 ≠ nid x := by
        intro j hj heq
        have hj_fin : j < W_fin.length := by simpa using hj
        rw [List.getD_eq_getElem _ _ hj, List.getElem_map] at heq
        exact hxW (hW_set ▸ List.mem_toFinset.mpr (hcl.nid_inj heq ▸ List.getElem_mem hj_fin))
      have hk2 := (hwit_inv.2.2.2.2.2.1 (nid x) (hnid_lt x) hnot).2.2.2
      have hout := strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt x hxW
      have hrun := strengthenAnnTD_run_outside_eq hv.isAnn hv.isBin hu hv_lt huv
        (hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ)
        (hornerWitnessAutomaton_isSymmetric _ _ _ _) x hxW
      rw [hk2, hout.2.2.1]
      change witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates (D.adhesion x)
        ((hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D₁)
          (BG := ⟨s'.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD₁, Finset.empty_subset _, rfl⟩ hv.isBin x)
        (flatRow a.witState (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid x))
      rw [hrun]
      exact hwit.state_eq x
  exact
    { one_le_M := hv.one_le_M
      params := hv.params
      mLive_eq := hv.mLive_eq
      free_sum := hv.free_sum
      isAnn := hD₁
      isBin := hv.isBin
      width_all := fun t => by
        have := hv.width_le t
        dsimp only [D₁, strengthenAnnTD, addVertexOnPrefix]; split_ifs
        · have := Finset.card_insert_le u (D.bag t); unfold dynEllAut; wr_omega
        · unfold dynEllAut; wr_omega
      width_out := fun t ht => by
        have ht' : t ∉ pathToRoot D.tree tu ∪ pathToRoot D.tree tv := by rwa [← hW_set]
        rw [(strengthenAnnTD_outside_eq D hv.isAnn hu hv_lt t ht').1]
        exact hv.width_le t
      clRep :=
        { wellSized := ⟨hws_cl.1, hws_cl.2.1, hws_cl.2.2.1, hws_cl.2.2.2.1, hbl_l, hbag_l, hedg_l,
            hwit_inv.2.1, hwit_inv.2.2.1, hwit_inv.2.2.2.1, htop_l, hcl_inv.2.2.2.2.1⟩
          nid_lt := hcl.nid_lt
          nid_inj := hcl.nid_inj
          root_eq := hcl.root_eq
          parent_eq := hcl.parent_eq
          children_eq := hcl.children_eq
          bagLen_eq := fun x => (hgeom x).1
          bag_eq := fun x => (hgeom x).2.1
          edgeMat_eq := fun x => (hgeom x).2.2
          height_eq := fun x => (hstats x).1
          size_eq := fun x => (hstats x).2.1
          cmpsize_eq := fun x => (hstats x).2.2
          top_eq := htop_D₁
          state_eq := hcl_state }
      witRep :=
        { wellSized := ⟨hws_wit.1, hws_wit.2.1, hws_wit.2.2.1, hws_wit.2.2.2.1, hbl_l, hbag_l, hedg_l,
            hwit_inv.2.1, hwit_inv.2.2.1, hwit_inv.2.2.2.1, htop_l, hwit_inv.2.2.2.2.1⟩
          nid_lt := hwit.nid_lt
          nid_inj := hwit.nid_inj
          root_eq := hwit.root_eq
          parent_eq := hwit.parent_eq
          children_eq := hwit.children_eq
          bagLen_eq := fun x => (hgeom x).1
          bag_eq := fun x => (hgeom x).2.1
          edgeMat_eq := fun x => (hgeom x).2.2
          height_eq := fun x => (hstats x).1
          size_eq := fun x => (hstats x).2.1
          cmpsize_eq := fun x => (hstats x).2.2
          top_eq := htop_D₁
          state_eq := hwit_state }
      dep_len := hv.dep_len
      free_len := hv.free_len
      free_nodup := hv.free_nodup
      free_lt := hv.free_lt
      free_partition := hv.free_partition
      retired_zero := fun idx hidx hno => ⟨hret idx hidx hno, (hv.retired_zero idx hidx hno).2⟩ }

end StrengthenFinalBridge

end MinorDecomp.Dyn
