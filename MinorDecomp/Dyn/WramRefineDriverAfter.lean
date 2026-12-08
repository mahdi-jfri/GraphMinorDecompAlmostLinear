module

public import MinorDecomp.Dyn.WramRefineDriverRebuildPre

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# After the graft and the rebuild: the new decomposition is valid

The graft leaves the new decomposition `D'` in the arrays of the tree (`RefActiveRep`), and the
two rebuilds recompute the heights, sizes, component sizes and states of the listed nodes. This
file puts the pieces together.

* `refKept_clExact`, `refKept_witExact`: the nodes that the graft keeps are exact in the old
  arrays of sizes, component sizes and states, since their subtrees did not change
  (`refKept_eq`).
* `refRebuildDone_exact`: after the rebuild of the whole list, every node is exact
  (`refRebuildInv_stats`).
* `refAfter_coreValid`: the arrays then hold `D'` in the sense of `DynTDCoreValid`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section RefAfter

/-- A header with the same fixed fields matches the same parameters. -/
lemma refParams_of_fixedEq {h h' : DynHdr} {M k numColors Q n : ℕ}
    (hp : h.ParamsMatch M k numColors Q n) (hf : h'.FixedEq h) :
    h'.ParamsMatch M k numColors Q n := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, f33⟩ := hf
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hp
  exact ⟨f1.symm.trans p1, f2.symm.trans p2, f3.symm.trans p3, f4.symm.trans p4,
    f5.symm.trans p5, f6.symm.trans p6, f7.symm.trans p7, f8.symm.trans p8, f9.symm.trans p9,
    f10.symm.trans p10, f11.symm.trans p11, f12.symm.trans p12, f13.symm.trans p13,
    f33.symm.trans p14⟩

variable {m m' n k : ℕ} {G : SimpleGraph ℕ} {h' : DynHdr} {a' : DynTDArrays}
  {D' : AnnotatedTD (Fin m')} {nid' : Fin m' → ℕ}

/-- **After the rebuild of the whole list, every node is exact.** A node is listed, so done, or
it is not listed (`refRebuildInv_stats` with `i = |ord|`). -/
theorem refRebuildDone_exact {Q : Type*} {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop} {S : ℕ}
    (hrep : RefActiveRep n k G h' a' D' nid') (hAT : D'.IsAnnotatedTD G (Finset.range n))
    {ord : List ℕ}
    (hbu : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length) (c y : Fin m'),
      nid' c = ord[i] → nid' y = ord[j] → D'.tree.parent c = some y → i < j)
    {ρ : Fin m' → Q} {q0 : Q} {dyn0 dyn : TdDynArrays}
    (hkept : ∀ v : Fin m', nid' v ∉ ord → RefNodeExact StateRep k S D' nid' dyn0 v (ρ v))
    (hinv : TdRebuildInv A StateRep h'.cap (dynEllAut k) S a'.par a'.left a'.right
      (refHbOf D' nid') (refQOf nid' ρ q0) dyn0 ord ord.length dyn) :
    ∀ v : Fin m', RefNodeExact StateRep k S D' nid' dyn v (ρ v) := by
  intro v
  apply refRebuildInv_stats hrep hAT hbu hkept hinv v
  by_cases hm : nid' v ∈ ord
  · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    exact Or.inr ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hjeq]⟩
  · exact Or.inl hm

variable {numColors : ℕ} {M : ℕ} {φ : MSO2Formula numColors} {h : DynHdr} {a : DynTDArrays}
  {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
  {W : Finset (Fin m)} {ord : List ℕ}

/-- **The kept nodes are exact for the closure automaton.** The node `v` of `D'` outside the list
is kept as a node `x` of `D` with the same slot. The old arrays hold the size, the component size
and the closure state of `x` (`RefDynValid.clRep`), and these are the values of `v`
(`refKept_eq`, `refKept_component`). The new height array is exact everywhere
(`RefActiveRep.height_eq`). -/
theorem refKept_clExact (hv : RefDynValid M k φ h a s D nid W)
    (hrep' : RefActiveRep s.n k s.adj h' a' D' nid') (hord : RefNewOrderOk D nid D' nid' ord)
    (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin' : D'.tree.IsBinary) :
    ∀ v : Fin m', nid' v ∉ ord →
      RefNodeExact (clStateRowRep (leanSmallClosureC k)) k (dynScl k) D' nid'
        ⟨a'.height, a.size, a.cmp, a.clState⟩ v (refClRun k hAT' hbin' v) := by
  intro v hv'
  obtain ⟨x, hk⟩ := hord.kept v hv'
  have hR := hv.clRep
  obtain ⟨hrun, hsz, -⟩ := refKept_eq hord hR.nid_inj hrep'.nid_inj hv.isAnn hv.isBin hAT' hbin'
    (closureAutomaton (leanSmallClosureC k) (dynEllAut k)) (closureAutomaton_isSymmetric _ _)
    hv' hk
  have hcmp := refKept_component hord hR.nid_inj hrep'.nid_inj hv.isAnn hv.isBin hAT' hbin' hv'
    hk
  refine ⟨hrep'.height_eq v, ?_, ?_, ?_⟩
  · change a.size.getD (nid' v) 0 = D'.tree.size v
    rw [hk.nid_eq, hsz]
    exact hR.size_eq x
  · change a.cmp.getD (nid' v) 0 = (D'.component v).card
    rw [hk.nid_eq, hcmp]
    exact hR.cmpsize_eq x
  · change clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D'.adhesion v)
      (refClRun k hAT' hbin' v) (flatRow a.clState (dynScl k) (nid' v))
    rw [hk.nid_eq, hk.adhesion_eq]
    unfold refClRun
    rw [hrun]
    exact hR.state_eq x

/-- **The kept nodes are exact for the witness automaton**, once the closure rebuild has made the
heights, sizes and component sizes exact (`hcl`). The witness state of a kept node is its old
state (`RefDynValid.witRep`, `refKept_eq`). -/
theorem refKept_witExact (hv : RefDynValid M k φ h a s D nid W)
    (hrep' : RefActiveRep s.n k s.adj h' a' D' nid') (hord : RefNewOrderOk D nid D' nid' ord)
    (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin' : D'.tree.IsBinary)
    {dyn : TdDynArrays}
    (hcl : ∀ v : Fin m', RefNodeExact (clStateRowRep (leanSmallClosureC k)) k (dynScl k) D'
      nid' dyn v (refClRun k hAT' hbin' v)) :
    ∀ v : Fin m', nid' v ∉ ord →
      RefNodeExact (witStateRepFamily (dynEllAut k) s.n
          (witnessDTA (dynEllAut k) numColors φ).numStates) k
        (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) D' nid'
        ⟨dyn.hList, dyn.sList, dyn.cList, a.witState⟩ v
        (refWitRun k s.colorMask φ hAT' hbin' v) := by
  intro v hv'
  obtain ⟨x, hk⟩ := hord.kept v hv'
  have hR := hv.witRep
  obtain ⟨hrun, -, -⟩ := refKept_eq hord hR.nid_inj hrep'.nid_inj hv.isAnn hv.isBin hAT' hbin'
    (hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ)
    (hornerWitnessAutomaton_isSymmetric _ _ _ _) hv' hk
  obtain ⟨c1, c2, c3, -⟩ := hcl v
  refine ⟨c1, c2, c3, ?_⟩
  change witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates
    (D'.adhesion v) (refWitRun k s.colorMask φ hAT' hbin' v)
    (flatRow a.witState (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid' v))
  rw [hk.nid_eq, hk.adhesion_eq]
  unfold refWitRun
  rw [hrun]
  exact hR.state_eq x

/-- **The new decomposition is valid.** After the graft and the two rebuilds, the arrays hold
`D'` in the steady sense `DynTDCoreValid`: the links, bags, edges, top nodes and free slots are as
the graft left them (`RefActiveRep`), the parameters are kept (`refParams_of_fixedEq`), and the
heights, sizes, component sizes and both states are exact (`hcl`, `hwit`). -/
theorem refAfter_coreValid (hv : RefDynValid M k φ h a s D nid W) (hfix : h'.FixedEq h)
    (hrep' : RefActiveRep s.n k s.adj h' a' D' nid')
    (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin' : D'.tree.IsBinary)
    (hW' : D'.toRootedTD.WidthAtMost (leanDynWidth k))
    {dynCl dynWit : TdDynArrays}
    (hcl : ∀ v : Fin m', RefNodeExact (clStateRowRep (leanSmallClosureC k)) k (dynScl k) D'
      nid' dynCl v (refClRun k hAT' hbin' v))
    (hwit : ∀ v : Fin m', RefNodeExact (witStateRepFamily (dynEllAut k) s.n
          (witnessDTA (dynEllAut k) numColors φ).numStates) k
        (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) D' nid' dynWit v
        (refWitRun k s.colorMask φ hAT' hbin' v))
    (hhL : dynWit.hList.length = h'.cap) (hsL : dynWit.sList.length = h'.cap)
    (hcL : dynWit.cList.length = h'.cap) (hstCl : dynCl.stateFlat.length = h'.cap * dynScl k)
    (hstWit : dynWit.stateFlat.length =
      h'.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) :
    DynTDCoreValid M k φ h'
      ⟨a'.par, a'.left, a'.right, a'.bagLen, a'.bag, a'.edges, a'.dep, dynWit.hList,
        dynWit.sList, dynWit.cList, a'.top, dynCl.stateFlat, dynWit.stateFlat, a'.freeStack⟩
      s D' nid' := by
  have hroot_lt : h'.root < h'.cap := by rw [hrep'.root_eq]; exact hrep'.nid_lt _
  have hpar : ∀ v : Fin m', a'.par.getD (nid' v) h'.cap =
      match D'.tree.parent v with | none => h'.cap | some p => nid' p := hrep'.parent_eq
  refine ⟨hv.one_le_M, refParams_of_fixedEq hv.params hfix, hrep'.mLive_eq, hrep'.free_sum,
    hAT', hbin', hW', ?_, ?_, hrep'.dep_len, hrep'.free_len, hrep'.free_nodup, hrep'.free_lt,
    hrep'.free_partition, hrep'.retired_zero⟩
  · exact
      { wellSized := ⟨hroot_lt, hrep'.par_len, hrep'.left_len, hrep'.right_len,
          hrep'.bagLen_len, hrep'.bag_len, hrep'.edges_len, hhL, hsL, hcL, hrep'.top_len, hstCl⟩
        nid_lt := hrep'.nid_lt
        nid_inj := hrep'.nid_inj
        root_eq := hrep'.root_eq
        parent_eq := fun v => by
          have hq := hpar v
          cases hpv : D'.tree.parent v <;> simp only [hpv] at hq ⊢ <;> exact hq
        children_eq := hrep'.children_eq
        bagLen_eq := hrep'.bagLen_eq
        bag_eq := hrep'.bag_eq
        edgeMat_eq := hrep'.edgeMat_eq
        height_eq := fun v => (hwit v).1
        size_eq := fun v => (hwit v).2.1
        cmpsize_eq := fun v => (hwit v).2.2.1
        top_eq := fun u hu => hrep'.top_eq hAT'.1 u hu
        state_eq := fun v => (hcl v).2.2.2 }
  · exact
      { wellSized := ⟨hroot_lt, hrep'.par_len, hrep'.left_len, hrep'.right_len,
          hrep'.bagLen_len, hrep'.bag_len, hrep'.edges_len, hhL, hsL, hcL, hrep'.top_len,
          hstWit⟩
        nid_lt := hrep'.nid_lt
        nid_inj := hrep'.nid_inj
        root_eq := hrep'.root_eq
        parent_eq := fun v => by
          have hq := hpar v
          cases hpv : D'.tree.parent v <;> simp only [hpv] at hq ⊢ <;> exact hq
        children_eq := hrep'.children_eq
        bagLen_eq := hrep'.bagLen_eq
        bag_eq := hrep'.bag_eq
        edgeMat_eq := hrep'.edgeMat_eq
        height_eq := fun v => (hwit v).1
        size_eq := fun v => (hwit v).2.1
        cmpsize_eq := fun v => (hwit v).2.2.1
        top_eq := fun u hu => hrep'.top_eq hAT'.1 u hu
        state_eq := fun v => (hwit v).2.2.2 }

end RefAfter

end MinorDecomp.Dyn
