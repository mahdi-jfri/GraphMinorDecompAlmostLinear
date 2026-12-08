module

public import MinorDecomp.Dyn.WramShrinkMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Bottom-Up Rebuild Bridges for `dynShrink` (`WramShrinkRebuild`)

Connects the installed flat binary tree `FlatBinTree` and bottom-up reverse BFS order `botOrd`
(`WramShrinkMath.lean`) to `TdRebuildPre` / `TdRebuildInv` (`WramPrefixDriver.lean`) for both
`closureAutomaton` and `hornerWitnessAutomaton`, concluding `DynTDCoreValid` (`WramDynLayout.lean`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section ShrinkRebuildGeneric

/-- In a `FlatBinTree`, the non-sentinel entries of `(left[x], right[x])` match
`D.tree.children x`. -/
lemma flatBinTree_children_eq {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList) (x : Fin ms) :
    let l := leftList.getD x.1 cap
    let r := rightList.getD x.1 cap
    (l = cap → r = cap → D.tree.children x = ∅) ∧
    (l < cap → r = cap → ∃ y : Fin ms, y.1 = l ∧ D.tree.children x = {y}) ∧
    (l = cap → r < cap → ∃ z : Fin ms, z.1 = r ∧ D.tree.children x = {z}) ∧
    (l < cap → r < cap → ∃ y z : Fin ms, y ≠ z ∧ y.1 = l ∧ z.1 = r ∧ D.tree.children x = {y, z}) ∧
    l ≤ cap ∧ r ≤ cap := by
  intro l r
  have hms := ht.ms_le
  have hl := ht.left_ok x
  have hr := ht.right_ok x
  have hl_le : l ≤ cap := by rcases hl with h | ⟨h, _, _⟩ <;> wr_omega
  have hr_le : r ≤ cap := by rcases hr with h | ⟨h, _⟩ <;> wr_omega
  refine ⟨?_, ?_, ?_, ?_, hl_le, hr_le⟩
  · intro hlc hrc
    ext y; simp only [RootedTree.mem_children_iff, Finset.notMem_empty, iff_false]
    intro hy
    rcases ht.children_cover x y hy with h1 | h2
    · have := y.isLt; wr_omega
    · have := y.isLt; wr_omega
  · intro hlt hrc
    rcases hl with h1 | ⟨hl_lt, hl_par, _⟩
    · wr_omega
    · refine ⟨⟨l, hl_lt⟩, rfl, ?_⟩
      ext y; simp only [RootedTree.mem_children_iff, Finset.mem_singleton]
      constructor
      · intro hy
        rcases ht.children_cover x y hy with h1 | h2
        · exact Fin.ext h1.symm
        · have := y.isLt; wr_omega
      · rintro rfl; exact hl_par
  · intro hlc hrt
    rcases hr with h1 | ⟨hr_lt, hr_par⟩
    · wr_omega
    · refine ⟨⟨r, hr_lt⟩, rfl, ?_⟩
      ext y; simp only [RootedTree.mem_children_iff, Finset.mem_singleton]
      constructor
      · intro hy
        rcases ht.children_cover x y hy with h1 | h2
        · have := y.isLt; wr_omega
        · exact Fin.ext h2.symm
      · rintro rfl; exact hr_par
  · intro hlt hrt
    rcases hl with h1 | ⟨hl_lt, hl_par, hne⟩
    · wr_omega
    · rcases hr with h2 | ⟨hr_lt, hr_par⟩
      · wr_omega
      · refine ⟨⟨l, hl_lt⟩, ⟨r, hr_lt⟩, fun h => hne (congrArg Fin.val h), rfl, rfl, ?_⟩
        ext y; simp only [RootedTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          rcases ht.children_cover x y hy with h1 | h2
          · exact Or.inl (Fin.ext h1.symm)
          · exact Or.inr (Fin.ext h2.symm)
        · rintro (rfl | rfl)
          · exact hl_par
          · exact hr_par

/-- Prefix statistics lemma: for any `k ≤ ms` under `TdRebuildInv` along `botOrd`, every already
processed node `botOrd[j]` (`j < k`) already holds its exact `height`, `size`, `cmpsize`, and
`StateRep`. -/
lemma tdRebuildInv_prefix_stats {Q : Type*} {ms cap ell S : ℕ}
    {A : ∀ ell' : ℕ, DetTDAutomaton ell' Q}
    {StateRep : ∀ _ell' : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {G : SimpleGraph ℕ} {n : ℕ} {AT : AnnotatedTD (Fin ms)}
    (hAT : AT.IsAnnotatedTD G (Finset.range n))
    {parList leftList rightList : List ℕ}
    (ht : FlatBinTree ms cap AT.toRootedTD parList leftList rightList)
    {qOf : ℕ → Q} {dyn0 dyn : TdDynArrays} {k : ℕ}
    (hinv : TdRebuildInv A StateRep cap ell S parList leftList rightList
      (fun x => if hx : x < ms then bagFinGraph (AT.bag ⟨x, hx⟩) (AT.edges ⟨x, hx⟩) else ⟨∅, ∅⟩)
      qOf dyn0 (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse k dyn) :
    let botOrd := (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse
    ∀ v : Fin ms, (∃ j < k, botOrd.getD j 0 = v.1) →
      dyn.hList.getD v.1 0 = AT.tree.height v ∧
      dyn.sList.getD v.1 0 = AT.tree.size v ∧
      dyn.cList.getD v.1 0 = (AT.component v).card ∧
      StateRep ell (AT.adhesion v) (qOf v.1) (flatRow dyn.stateFlat S v.1) := by
  intro botOrd
  have hrev := bfsReverse_bottomUp ht
  have hblen : botOrd.length = ms := hrev.1
  have hall : ∀ x : Fin ms, x.1 ∈ botOrd := hrev.2.2.1
  have hbot_par := hrev.2.2.2.2
  have hk_le : k ≤ ms := by have := hinv.1; wr_omega
  have hdone := hinv.2.2.2.2.2.2
  have hadh_eq : ∀ v : Fin ms,
      (if parList.getD v.1 cap = cap then ∅
       else (if hx : v.1 < ms then bagFinGraph (AT.bag ⟨v.1, hx⟩) (AT.edges ⟨v.1, hx⟩) else ⟨∅, ∅⟩).verts ∩
         (if hx : parList.getD v.1 cap < ms then
           bagFinGraph (AT.bag ⟨parList.getD v.1 cap, hx⟩) (AT.edges ⟨parList.getD v.1 cap, hx⟩)
          else ⟨∅, ∅⟩).verts) = AT.adhesion v := by
    intro v
    have hpar := ht.par_eq v
    have hms := ht.ms_le
    cases hp : AT.tree.parent v with
    | none => rw [hp] at hpar; dsimp only at hpar; rw [hpar]; simp [RootedTD.adhesion, hp]
    | some p =>
      rw [hp] at hpar; dsimp only at hpar
      have hp_ne : p.1 ≠ cap := by have := p.isLt; wr_omega
      simp only [hpar, hp_ne, ↓reduceIte, v.isLt, p.isLt, ↓reduceDIte, bagFinGraph, RootedTD.adhesion, hp]
  suffices h : ∀ H : ℕ, ∀ v : Fin ms, AT.tree.height v = H → (∃ j < k, botOrd.getD j 0 = v.1) →
      dyn.hList.getD v.1 0 = AT.tree.height v ∧
      dyn.sList.getD v.1 0 = AT.tree.size v ∧
      dyn.cList.getD v.1 0 = (AT.component v).card ∧
      StateRep ell (AT.adhesion v) (qOf v.1) (flatRow dyn.stateFlat S v.1) from
    fun v hv => h (AT.tree.height v) v rfl hv
  intro H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro v hvH ⟨j, hjk, hjv⟩
    have hj_len : j < botOrd.length := by wr_omega
    have hdj := hdone j hjk
    dsimp only at hdj
    rw [hjv, hadh_eq v] at hdj
    have hcard_sdiff : ((if hx : v.1 < ms then bagFinGraph (AT.bag ⟨v.1, hx⟩) (AT.edges ⟨v.1, hx⟩) else ⟨∅, ∅⟩).verts.card -
        (AT.adhesion v).card) = (AT.bag v \ AT.adhesion v).card := by
      simp only [v.isLt, ↓reduceDIte, bagFinGraph]
      exact (card_sdiff_adhesion_eq AT.toRootedTD v).symm
    rw [hcard_sdiff] at hdj
    have hch := flatBinTree_children_eq ht v
    have hchild_lt : ∀ c : Fin ms, c ∈ AT.tree.children v → AT.tree.height c < AT.tree.height v := by
      intro c hc
      have hheq := AT.tree.height_eq_succ_sup_children ⟨c, hc⟩
      have hle : AT.tree.height c ≤ (AT.tree.children v).sup AT.tree.height :=
        Finset.le_sup (f := AT.tree.height) hc
      wr_omega
    have hchild_before : ∀ c : Fin ms, c ∈ AT.tree.children v → ∃ j' < k, botOrd.getD j' 0 = c.1 := by
      intro c hc
      have hpc : AT.tree.parent c = some v := (AT.tree.mem_children_iff).mp hc
      have hbv : botOrd[j]'hj_len = v.1 := by rw [← List.getD_eq_getElem _ 0 hj_len]; exact hjv
      have hpc' : AT.tree.parent c = some ⟨botOrd[j]'hj_len, by rw [hbv]; exact v.isLt⟩ := by
        convert hpc using 2; exact Fin.ext hbv
      obtain ⟨j', hj'_len, hj'_eq⟩ := List.getElem_of_mem (hall c)
      have hj'_lt : j' < j := by
        by_contra hge
        exact hbot_par j hj_len (by rw [hbv]; exact v.isLt) c hpc' j' (by wr_omega) hj'_len
          (by rw [List.getD_eq_getElem _ _ hj'_len, hj'_eq])
      exact ⟨j', by wr_omega, by rw [List.getD_eq_getElem _ _ hj'_len, hj'_eq]⟩
    have hch_ih : ∀ c : Fin ms, c ∈ AT.tree.children v →
        dyn.hList.getD c.1 0 = AT.tree.height c ∧
        dyn.sList.getD c.1 0 = AT.tree.size c ∧
        dyn.cList.getD c.1 0 = (AT.component c).card := by
      intro c hc
      have h1 := ih (AT.tree.height c) (by rw [← hvH]; exact hchild_lt c hc) c rfl (hchild_before c hc)
      exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    wr_set l := leftList.getD v.1 cap
    wr_set r := rightList.getD v.1 cap
    have hseq := AT.tree.size_eq_one_add_sum_children v
    have hcmp_eq : (AT.component v).card =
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
      have hdisj_ba : Disjoint ((AT.tree.children v).biUnion AT.component) (AT.bag v \ AT.adhesion v) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        rcases Finset.mem_biUnion.mp hu1 with ⟨c, hc, huc⟩
        have hpar_c := (AT.tree.mem_children_iff).mp hc
        exact Finset.disjoint_left.mp (child_component_disjoint_parent_bag hAT.1 hpar_c) huc
          (Finset.mem_sdiff.mp hu2).1
      have hpw : Set.PairwiseDisjoint (AT.tree.children v : Set (Fin ms)) AT.component := by
        intro c1 hc1 c2 hc2 hne
        exact distinct_children_components_disjoint hAT.1
          ((AT.tree.mem_children_iff).mp hc1) ((AT.tree.mem_children_iff).mp hc2) hne
      rw [hdecomp, Finset.card_union_of_disjoint hdisj_ba, Finset.card_biUnion hpw]
    have ⟨hdj_h, hdj_s, hdj_c, hdj_st⟩ :
        dyn.hList.getD v.1 0 = 1 + max (if l < cap then dyn.hList.getD l 0 else 0)
            (if r < cap then dyn.hList.getD r 0 else 0) ∧
        dyn.sList.getD v.1 0 = 1 + (if l < cap then dyn.sList.getD l 0 else 0) +
            (if r < cap then dyn.sList.getD r 0 else 0) ∧
        dyn.cList.getD v.1 0 = (if l < cap then dyn.cList.getD l 0 else 0) +
            (if r < cap then dyn.cList.getD r 0 else 0) + (AT.bag v \ AT.adhesion v).card ∧
        StateRep ell (AT.adhesion v) (qOf v.1) (flatRow dyn.stateFlat S v.1) := hdj
    by_cases hl : l < cap <;> by_cases hr : r < cap
    · obtain ⟨y, z, hyz, hy_eq, hz_eq, hcheq⟩ := hch.2.2.2.1 hl hr
      have hy_ih := hch_ih y (by rw [hcheq]; simp)
      have hz_ih := hch_ih z (by rw [hcheq]; simp)
      have hheq := AT.tree.height_eq_succ_sup_children ⟨y, by rw [hcheq]; simp⟩
      simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
      rw [← hy_eq, ← hz_eq, hy_ih.1, hz_ih.1] at hdj_h
      rw [← hy_eq, ← hz_eq, hy_ih.2.1, hz_ih.2.1] at hdj_s
      rw [← hy_eq, ← hz_eq, hy_ih.2.2, hz_ih.2.2] at hdj_c
      rw [hcheq] at hheq hseq hcmp_eq
      simp only [Finset.sup_insert, Finset.sup_singleton, Finset.sum_pair hyz] at hheq hseq hcmp_eq
      exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
    · have hreq : r = cap := by have := hch.2.2.2.2.2; wr_omega
      obtain ⟨y, hy_eq, hcheq⟩ := hch.2.1 hl hreq
      have hy_ih := hch_ih y (by rw [hcheq]; simp)
      have hheq := AT.tree.height_eq_succ_sup_children ⟨y, by rw [hcheq]; simp⟩
      simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
      rw [← hy_eq, hy_ih.1] at hdj_h
      rw [← hy_eq, hy_ih.2.1] at hdj_s
      rw [← hy_eq, hy_ih.2.2] at hdj_c
      rw [hcheq] at hheq hseq hcmp_eq
      simp only [Finset.sup_singleton, Finset.sum_singleton] at hheq hseq hcmp_eq
      exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
    · have hleq : l = cap := by have := hch.2.2.2.2.1; wr_omega
      obtain ⟨z, hz_eq, hcheq⟩ := hch.2.2.1 hleq hr
      have hz_ih := hch_ih z (by rw [hcheq]; simp)
      have hheq := AT.tree.height_eq_succ_sup_children ⟨z, by rw [hcheq]; simp⟩
      simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
      rw [← hz_eq, hz_ih.1] at hdj_h
      rw [← hz_eq, hz_ih.2.1] at hdj_s
      rw [← hz_eq, hz_ih.2.2] at hdj_c
      rw [hcheq] at hheq hseq hcmp_eq
      simp only [Finset.sup_singleton, Finset.sum_singleton] at hheq hseq hcmp_eq
      exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩
    · have hleq : l = cap := by have := hch.2.2.2.2.1; wr_omega
      have hreq : r = cap := by have := hch.2.2.2.2.2; wr_omega
      have hch_eq := hch.1 hleq hreq
      have hheq := AT.tree.height_leaf hch_eq
      simp only [hl, hr, ↓reduceIte] at hdj_h hdj_s hdj_c
      rw [hch_eq] at hseq hcmp_eq
      simp only [Finset.sum_empty] at hseq hcmp_eq
      exact ⟨by wr_omega, by wr_omega, by wr_omega, hdj_st⟩

lemma tdRebuildInv_full_stats {Q : Type*} {ms cap ell S : ℕ}
    {A : ∀ ell' : ℕ, DetTDAutomaton ell' Q}
    {StateRep : ∀ _ell' : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {G : SimpleGraph ℕ} {n : ℕ} {AT : AnnotatedTD (Fin ms)}
    (hAT : AT.IsAnnotatedTD G (Finset.range n))
    {parList leftList rightList : List ℕ}
    (ht : FlatBinTree ms cap AT.toRootedTD parList leftList rightList)
    {qOf : ℕ → Q} {dyn0 dyn : TdDynArrays}
    (hinv : TdRebuildInv A StateRep cap ell S parList leftList rightList
      (fun x => if hx : x < ms then bagFinGraph (AT.bag ⟨x, hx⟩) (AT.edges ⟨x, hx⟩) else ⟨∅, ∅⟩)
      qOf dyn0 (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse ms dyn) :
    ∀ v : Fin ms,
      dyn.hList.getD v.1 0 = AT.tree.height v ∧
      dyn.sList.getD v.1 0 = AT.tree.size v ∧
      dyn.cList.getD v.1 0 = (AT.component v).card ∧
      StateRep ell (AT.adhesion v) (qOf v.1) (flatRow dyn.stateFlat S v.1) := by
  have hrev := bfsReverse_bottomUp ht
  intro v
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (hrev.2.2.1 v)
  exact tdRebuildInv_prefix_stats hAT ht hinv v ⟨j, by wr_omega, by rw [List.getD_eq_getElem _ _ hj, hjv]⟩

/-- Generic `TdRebuildPre` builder on `botOrd` for any symmetric `DetTDAutomaton` whose `ExtraPre`
and `CtxOk` hold at every node. -/
theorem shrink_tdRebuildPre_generic {Q : Type*} [Inhabited Q] {ws ms cap n ell S scrWords : ℕ}
    {A : ∀ ell' : ℕ, DetTDAutomaton ell' Q}
    (hsym : (A ell).IsSymmetric)
    {StateRep : ∀ _ell' : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell' : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {G : SimpleGraph ℕ} {AT : AnnotatedTD (Fin ms)}
    (hAT : AT.IsAnnotatedTD G (Finset.range n))
    (hbin : AT.tree.IsBinary)
    (hW : AT.toRootedTD.WidthAtMost ell)
    {parList leftList rightList blList bagFlat edgesFlat : List ℕ}
    {dyn0 : TdDynArrays} {ctx : List ℕ}
    (ht : FlatBinTree ms cap AT.toRootedTD parList leftList rightList)
    (hbl_len : blList.length = cap) (hbag_len : bagFlat.length = cap * (ell + 1))
    (hedg_len : edgesFlat.length = cap * ((ell + 1) * (ell + 1)))
    (hh_len : dyn0.hList.length = cap) (hs_len : dyn0.sList.length = cap)
    (hc_len : dyn0.cList.length = cap) (hst_len : dyn0.stateFlat.length = cap * S)
    (hbl_eq : ∀ x : Fin ms, blList.getD x.1 0 = (AT.bag x).card)
    (hbag_eq : ∀ x : Fin ms, flatRow bagFlat (ell + 1) x.1 = encodeBagRow (ell + 1) (AT.bag x))
    (hedg_eq : ∀ x : Fin ms, flatRow edgesFlat ((ell + 1) * (ell + 1)) x.1 =
      encodeClAdj (ell + 1) (bagFinGraph (AT.bag x) (AT.edges x)))
    (hctx : CtxOk ell ctx) (hscr1 : 1 ≤ scrWords)
    (hws : cap + cap * ((ell + 1) * (ell + 1)) + cap * S + 3 * (ell + 1) + scrWords + 2 * ms + 2 * n + 64 < 2 ^ ws)
    (hextra : ∀ (x : Fin ms) (dyn : TdDynArrays),
      let BG : BoundariedGraph :=
        ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
      let ρ := (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT) (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ hbin
      let d : TdRebuildIn Q :=
        ⟨cap, ell, S, scrWords, (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse,
         parList, leftList, rightList, blList, bagFlat, edgesFlat, dyn0,
         (fun u => if hu : u < ms then bagFinGraph (AT.bag ⟨u, hu⟩) (AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
         (fun u => if hu : u < ms then ρ ⟨u, hu⟩ else default), ctx⟩
      ExtraPre (d.nodeAt dyn x.1).toEvalIn) :
    let BG : BoundariedGraph :=
      ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ := (A ell).run hsym (BoundariedTD.ofAnnotatedTD AT) (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ hbin
    TdRebuildPre ws A StateRep CtxOk ExtraPre
      ⟨cap, ell, S, scrWords, (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse,
       parList, leftList, rightList, blList, bagFlat, edgesFlat, dyn0,
       (fun u => if hu : u < ms then bagFinGraph (AT.bag ⟨u, hu⟩) (AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
       (fun u => if hu : u < ms then ρ ⟨u, hu⟩ else default), ctx⟩ := by
  intro BG ρ
  wr_set botOrd := (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse
  wr_set hbOf : ℕ → FinGraph := fun u => if hu : u < ms then bagFinGraph (AT.bag ⟨u, hu⟩) (AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩
  wr_set qOf : ℕ → Q := fun u => if hu : u < ms then ρ ⟨u, hu⟩ else default
  wr_set d : TdRebuildIn Q :=
    ⟨cap, ell, S, scrWords, botOrd, parList, leftList, rightList, blList, bagFlat, edgesFlat,
     dyn0, hbOf, qOf, ctx⟩
  have hrev := bfsReverse_bottomUp ht
  have hblen : botOrd.length = ms := hrev.1
  have hnd : botOrd.Nodup := hrev.2.1
  have hall : ∀ x : Fin ms, x.1 ∈ botOrd := hrev.2.2.1
  have hlt_ms := hrev.2.2.2.1
  have hbot_par := hrev.2.2.2.2
  have hms := ht.ms_le
  have hrun_isRun := (A ell).run_isRun hsym (BoundariedTD.ofAnnotatedTD AT)
    (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ hbin
  have hH_edges : ∀ v : Fin ms, (bagFinGraph (AT.bag v) (AT.edges v)).edges = AT.edges v := by
    intro v; apply bagFinGraph_edges_eq; intro e he
    obtain ⟨u, _, w, _, hu', hw', hadj, rfl, htop⟩ := hAT.2 v e |>.mp he
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj hadj, fun z hz => ?_⟩
    have hmem := (AT.toRootedTD.topEdgeNode_spec hAT.1 hu' hw' hadj).1
    rw [htop] at hmem; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact hmem.1; exact hmem.2]
  have hch_not_later : ∀ (i : ℕ) (hi : i < botOrd.length) (hx : botOrd[i]'hi < ms) (c : Fin ms),
      AT.tree.parent c = some ⟨botOrd[i]'hi, hx⟩ →
      (∀ j, i ≤ j → j < botOrd.length → botOrd.getD j 0 ≠ c.1) ∧
      (∃ j < i, botOrd.getD j 0 = c.1) := by
    intro i hi hx c hc
    have h1 := hbot_par i hi hx c hc
    refine ⟨h1, ?_⟩
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (hall c)
    have hj_lt : j < i := by
      by_contra hge
      exact h1 j (by wr_omega) hj (by rw [List.getD_eq_getElem _ _ hj, hjc])
    exact ⟨j, hj_lt, by rw [List.getD_eq_getElem _ _ hj, hjc]⟩
  refine ⟨hnd, ht.par_len, ht.left_len, ht.right_len, hbl_len, hbag_len, hedg_len,
    hh_len, hs_len, hc_len, hst_len, hctx, hscr1, by dsimp [d]; wr_omega, fun i hi => ?_⟩
  wr_set x := botOrd[i]'hi
  have hx_ms : x < ms := hlt_ms i hi
  wr_set xv : Fin ms := ⟨x, hx_ms⟩
  have hpar_x : parList.getD x cap = match AT.tree.parent xv with | none => cap | some p => p.1 := ht.par_eq xv
  have hch_x := flatBinTree_children_eq ht xv
  have hhb_x : hbOf x = bagFinGraph (AT.bag xv) (AT.edges xv) := by simp [hbOf, hx_ms, xv]
  have hq_x : qOf x = ρ xv := by simp [qOf, hx_ms, xv]
  dsimp only [d]
  refine ⟨lt_of_lt_of_le hx_ms hms, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hp : AT.tree.parent xv with
    | none => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]
    | some p => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]; exact le_of_lt (lt_of_lt_of_le p.isLt hms)
  · rw [hhb_x]; exact bagFinGraph_isCanonical _ _
  · rw [hhb_x]; exact hW xv
  · rw [hhb_x]; exact hbl_eq xv
  · rw [hhb_x]; exact hbag_eq xv
  · rw [hhb_x]; exact hedg_eq xv
  · intro hp_lt
    cases hp : AT.tree.parent xv with
    | none => rw [hp] at hpar_x; dsimp only at hpar_x; wr_omega
    | some p =>
      rw [hp] at hpar_x; dsimp only at hpar_x
      have hp_ne : p.1 ≠ x := fun h => by
        have hpv : p = xv := Fin.ext h
        have h1 := AT.tree.depth_eq_succ_of_parent hp
        rw [hpv] at h1; wr_omega
      have hhb_p : hbOf p.1 = bagFinGraph (AT.bag p) (AT.edges p) := by simp [hbOf, p.isLt]
      rw [hpar_x, hhb_p]
      exact ⟨hp_ne, hbl_eq p, hW p, hbag_eq p⟩
  · intro har1
    wr_set l := leftList.getD x cap
    wr_set r := rightList.getD x cap
    have hy_prop : ∃ y : Fin ms, y.1 = (tdChildOrder cap l r).2.1 ∧ AT.tree.parent y = some xv := by
      unfold tdChildOrder at har1 ⊢
      by_cases hl : l < cap <;> by_cases hr : r < cap
      · obtain ⟨y, _, _, hy, _, hcheq⟩ := hch_x.2.2.2.1 hl hr
        simp only [hl, hr, ↓reduceIte]; exact ⟨y, hy, (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)⟩
      · have hreq : r = cap := by have := hch_x.2.2.2.2.2; wr_omega
        obtain ⟨y, hy, hcheq⟩ := hch_x.2.1 hl hreq
        simp only [hl, hr, ↓reduceIte]; exact ⟨y, hy, (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)⟩
      · have hleq : l = cap := by have := hch_x.2.2.2.2.1; wr_omega
        obtain ⟨z, hz, hcheq⟩ := hch_x.2.2.1 hleq hr
        simp only [hl, hr, ↓reduceIte]; exact ⟨z, hz, (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)⟩
      · simp [hl, hr] at har1
    obtain ⟨y, hy_eq, hy_par⟩ := hy_prop
    rw [← hy_eq]
    have hpy := ht.par_eq y; rw [hy_par] at hpy; dsimp only at hpy
    have hy_ne : y.1 ≠ x := fun h => by
      have : y = xv := Fin.ext h; have hd := AT.tree.depth_eq_succ_of_parent hy_par; rw [this] at hd; wr_omega
    have hhb_y : hbOf y.1 = bagFinGraph (AT.bag y) (AT.edges y) := by simp [hbOf, y.isLt]
    obtain ⟨hnot_ge, ⟨j_lt, hj_lt, hj_eq⟩⟩ := hch_not_later i hi hx_ms y hy_par
    refine ⟨lt_of_lt_of_le y.isLt hms, hy_ne, hpy, by rw [hhb_y]; exact hbl_eq y,
      by rw [hhb_y]; exact hW y, by rw [hhb_y]; exact hbag_eq y, hnot_ge,
      fun hno => absurd hj_eq (hno j_lt hj_lt)⟩
  · intro har2
    wr_set l := leftList.getD x cap
    wr_set r := rightList.getD x cap
    have hlr : l < cap ∧ r < cap := by
      unfold tdChildOrder at har2
      by_cases hl : l < cap <;> by_cases hr : r < cap <;> simp [hl, hr] at har2
      exact ⟨hl, hr⟩
    have hord2 : (tdChildOrder cap l r).2.1 = l ∧ (tdChildOrder cap l r).2.2 = r := by
      unfold tdChildOrder; simp [hlr.1, hlr.2]
    obtain ⟨y, z, hyz, hy_eq, hz_eq, hcheq⟩ := hch_x.2.2.2.1 hlr.1 hlr.2
    have hz_par : AT.tree.parent z = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
    rw [hord2.1, hord2.2, ← hy_eq, ← hz_eq]
    have hpz := ht.par_eq z; rw [hz_par] at hpz; dsimp only at hpz
    have hz_ne_x : z.1 ≠ x := fun h => by
      have : z = xv := Fin.ext h; have hd := AT.tree.depth_eq_succ_of_parent hz_par; rw [this] at hd; wr_omega
    have hz_ne_y : z.1 ≠ y.1 := fun h => hyz (Fin.ext h.symm)
    have hhb_z : hbOf z.1 = bagFinGraph (AT.bag z) (AT.edges z) := by simp [hbOf, z.isLt]
    obtain ⟨hnot_ge, ⟨j_lt, hj_lt, hj_eq⟩⟩ := hch_not_later i hi hx_ms z hz_par
    refine ⟨lt_of_lt_of_le z.isLt hms, hz_ne_x, hz_ne_y, hpz, by rw [hhb_z]; exact hbl_eq z,
      by rw [hhb_z]; exact hW z, by rw [hhb_z]; exact hbag_eq z, hnot_ge,
      fun hno => absurd hj_eq (hno j_lt hj_lt)⟩
  · intro dyn hinv
    refine ⟨?_, hextra xv dyn, ?_⟩
    · wr_set l := leftList.getD x cap
      wr_set r := rightList.getD x cap
      have hadh_x : (if parList.getD x cap = cap then ∅ else (hbOf x).verts ∩ (hbOf (parList.getD x cap)).verts) =
          AT.adhesion xv := by
        cases hp : AT.tree.parent xv with
        | none => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]; simp [RootedTD.adhesion, hp]
        | some p =>
          rw [hp] at hpar_x; dsimp only at hpar_x
          have hp_ne : p.1 ≠ cap := by have := p.isLt; wr_omega
          simp only [hpar_x, hp_ne, ↓reduceIte, hbOf, hx_ms, p.isLt, ↓reduceDIte, bagFinGraph,
            RootedTD.adhesion, hp, Fin.eta, xv]
      have hbadh_x : (BoundariedTD.ofAnnotatedTD AT).bAdhesion xv = AT.adhesion xv := by
        unfold BoundariedTD.bAdhesion RootedTD.adhesion BoundariedTD.ofAnnotatedTD
        cases AT.tree.parent xv <;> simp
      dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, tdAutEvalResult, d]
      rw [hq_x, hadh_x, hhb_x]
      by_cases hl : l < cap <;> by_cases hr : r < cap
      · obtain ⟨y, z, hyz, hy_eq, hz_eq, hcheq⟩ := hch_x.2.2.2.1 hl hr
        have hord : tdChildOrder cap l r = (2, l, r) := by unfold tdChildOrder; simp [hl, hr]
        have hy_par : AT.tree.parent y = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
        have hz_par : AT.tree.parent z = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
        have hrun2 := hrun_isRun.2.2 xv y z hyz hcheq
        have hadh_y : (BoundariedTD.ofAnnotatedTD AT).bAdhesion y = (AT.bag y) ∩ (AT.bag xv) := by
          simp [BoundariedTD.bAdhesion, BoundariedTD.ofAnnotatedTD, hy_par]
        have hadh_z : (BoundariedTD.ofAnnotatedTD AT).bAdhesion z = (AT.bag z) ∩ (AT.bag xv) := by
          simp [BoundariedTD.bAdhesion, BoundariedTD.ofAnnotatedTD, hz_par]
        rw [hord]; dsimp only
        simp only [show (2 : ℕ) ≥ 1 by wr_omega, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega,
          ↓reduceIte, ← hy_eq, ← hz_eq, hbOf, qOf, y.isLt, z.isLt, ↓reduceDIte, Fin.eta]
        change (A ell).trans (AT.bag xv) (AT.adhesion xv) (AT.bag y ∩ AT.bag xv) (AT.bag z ∩ AT.bag xv)
          (bagFinGraph (AT.bag xv) (AT.edges xv)).edges (ρ y) (some (ρ z)) = ρ xv
        rw [hH_edges xv]; dsimp only [ρ]
        rcases hrun2 with h2 | h2
        · rw [h2, hbadh_x, hadh_y, hadh_z]; rfl
        · rw [h2, hbadh_x, hadh_y, hadh_z, hsym]; rfl
      · have hreq : r = cap := by have := hch_x.2.2.2.2.2; wr_omega
        obtain ⟨y, hy_eq, hcheq⟩ := hch_x.2.1 hl hreq
        have hord : tdChildOrder cap l r = (1, l, cap) := by unfold tdChildOrder; simp [hl, hr]
        have hy_par : AT.tree.parent y = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
        have hrun1 := hrun_isRun.2.1 xv y hcheq
        have hadh_y : (BoundariedTD.ofAnnotatedTD AT).bAdhesion y = (AT.bag y) ∩ (AT.bag xv) := by
          simp [BoundariedTD.bAdhesion, BoundariedTD.ofAnnotatedTD, hy_par]
        rw [hord]; dsimp only
        simp only [show (1 : ℕ) ≥ 1 by wr_omega, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hy_eq,
          hbOf, qOf, y.isLt, ↓reduceDIte, Fin.eta]
        change (A ell).trans (AT.bag xv) (AT.adhesion xv) (AT.bag y ∩ AT.bag xv) ∅
          (bagFinGraph (AT.bag xv) (AT.edges xv)).edges (ρ y) none = ρ xv
        rw [hH_edges xv]; dsimp only [ρ]; rw [hrun1, hbadh_x, hadh_y]; rfl
      · have hleq : l = cap := by have := hch_x.2.2.2.2.1; wr_omega
        obtain ⟨z, hz_eq, hcheq⟩ := hch_x.2.2.1 hleq hr
        have hord : tdChildOrder cap l r = (1, r, cap) := by unfold tdChildOrder; simp [hl, hr]
        have hz_par : AT.tree.parent z = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
        have hrun1 := hrun_isRun.2.1 xv z hcheq
        have hadh_z : (BoundariedTD.ofAnnotatedTD AT).bAdhesion z = (AT.bag z) ∩ (AT.bag xv) := by
          simp [BoundariedTD.bAdhesion, BoundariedTD.ofAnnotatedTD, hz_par]
        rw [hord]; dsimp only
        simp only [show (1 : ℕ) ≥ 1 by wr_omega, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, ← hz_eq,
          hbOf, qOf, z.isLt, ↓reduceDIte, Fin.eta]
        change (A ell).trans (AT.bag xv) (AT.adhesion xv) (AT.bag z ∩ AT.bag xv) ∅
          (bagFinGraph (AT.bag xv) (AT.edges xv)).edges (ρ z) none = ρ xv
        rw [hH_edges xv]; dsimp only [ρ]; rw [hrun1, hbadh_x, hadh_z]; rfl
      · have hleq : l = cap := by have := hch_x.2.2.2.2.1; wr_omega
        have hreq : r = cap := by have := hch_x.2.2.2.2.2; wr_omega
        have hord : tdChildOrder cap l r = (0, cap, cap) := by unfold tdChildOrder; simp [hl, hr]
        have hcheq := hch_x.1 hleq hreq
        have hrun0 := hrun_isRun.1 xv hcheq
        rw [hord]; dsimp only
        simp only [↓reduceIte]
        dsimp only [ρ]; rw [hrun0]; congr 1
        have hsub_eq : AT.tree.subtree xv = {xv} := by
          ext w; simp only [Finset.mem_singleton, AT.tree.mem_subtree_iff]
          constructor
          · intro hanc
            by_contra hne
            have hstep : ∀ d' : ℕ, ∀ u : Fin ms, AT.tree.depth u - AT.tree.depth xv = d' →
                AT.tree.Ancestor xv u → u ≠ xv → ∃ c ∈ AT.tree.children xv, True := by
              intro d'; induction d' with
              | zero =>
                intro u hd ha hne'
                have := AT.tree.depth_le_of_ancestor ha
                exact absurd (AT.tree.eq_of_ancestor_of_depth_eq ha (by wr_omega)).symm hne'
              | succ d' ihd =>
                intro u hd ha hne'
                cases hp : AT.tree.parent u with
                | none =>
                  have := AT.tree.parent_eq_none_iff.mp hp
                  rw [this, AT.tree.depth_root] at hd
                  have := AT.tree.depth_le_of_ancestor ha; wr_omega
                | some p =>
                  by_cases hpx : p = xv
                  · exact ⟨u, (AT.tree.mem_children_iff).mpr (hpx ▸ hp), trivial⟩
                  · have hap := AT.tree.ancestor_parent_of_ne ha (Ne.symm hne') hp
                    have hle := AT.tree.depth_le_of_ancestor hap
                    have hdp := AT.tree.depth_eq_succ_of_parent hp
                    exact ihd p (by wr_omega) hap hpx
            obtain ⟨c, hc, _⟩ := hstep (AT.tree.depth w - AT.tree.depth xv) w rfl hanc hne
            rw [hcheq] at hc; exact Finset.notMem_empty c hc
          · rintro rfl; exact AT.tree.ancestor_refl xv
        have hbg_verts : ((BoundariedTD.ofAnnotatedTD AT).inducedBG (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ xv).verts = AT.bag xv := by
          ext u; simp [BoundariedTD.inducedBG, BoundariedTD.ofAnnotatedTD, RootedTD.mem_bags_iff, hsub_eq]
        have hbg_ext : ∀ (a b : BoundariedGraph), a.G = b.G → a.verts = b.verts → a.bnd = b.bnd → a = b := by
          intro a b h1 h2 h3; cases a; cases b; simp_all
        apply hbg_ext
        · ext u v
          simp only [leafBG, BoundariedTD.inducedBG, BoundariedTD.ofAnnotatedTD, hsub_eq,
            Finset.mem_singleton, exists_eq_left, bagFinGraph, FinGraph.toSimpleGraph]
          have hno := annotatedTD_no_edge_in_adhesion hAT xv
          constructor
          · rintro ⟨⟨hne, hu, hv, he⟩, _⟩
            exact ⟨hne, (Finset.mem_filter.mp he).1⟩
          · rintro ⟨hne, he⟩
            obtain ⟨u', _, v', _, hu', hv', hadj', hsym, htop⟩ := (hAT.2 xv s(u, v)).mp he
            have huv_bag := (AT.toRootedTD.topEdgeNode_spec hAT.1 hu' hv' hadj').1
            rw [htop] at huv_bag
            have huv_in : u ∈ AT.bag xv ∧ v ∈ AT.bag xv := by
              rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv_bag
              · exact ⟨huv_bag.2, huv_bag.1⟩
            have hcan_e : s(u, v) ∈ (bagFinGraph (AT.bag xv) (AT.edges xv)).edges := by
              rw [hH_edges xv]; exact he
            refine ⟨⟨hne, huv_in.1, huv_in.2, hcan_e⟩, fun ⟨huA, hvA⟩ => ?_⟩
            exact hno u huA v hvA ⟨hne, huv_in.1, huv_in.2, hcan_e⟩
        · exact hbg_verts.symm
        · simp [leafBG, BoundariedTD.inducedBG, hbadh_x]; exact AT.adhesion_subset_bag xv
    · -- Word-size bounds on `height`, `size`, `cmpsize` of children of `xv`:
      have hchild_stat : ∀ c : Fin ms, AT.tree.parent c = some xv →
          dyn.hList.getD c.1 0 ≤ ms ∧ dyn.sList.getD c.1 0 ≤ ms ∧ dyn.cList.getD c.1 0 ≤ n := by
        intro c hc
        obtain ⟨_, hbef⟩ := hch_not_later i hi hx_ms c hc
        obtain ⟨hh, hs, hcmp, _⟩ := tdRebuildInv_prefix_stats hAT ht hinv c hbef
        have hs_le : AT.tree.size c ≤ ms := by
          unfold RootedTree.size; simpa using Finset.card_le_univ (AT.tree.subtree c)
        have hh_le : AT.tree.height c ≤ ms := le_trans (AT.tree.height_le_size c) hs_le
        have hcmp_le : (AT.component c).card ≤ n := by
          have hsub : AT.component c ⊆ Finset.range n := fun u hu => by
            obtain ⟨w, _, huw⟩ := (AT.toRootedTD.mem_bags_iff).mp (Finset.mem_sdiff.mp hu).1
            exact hAT.1.1 w huw
          exact le_trans (Finset.card_le_card hsub) (by simp)
        wr_omega
      wr_set l := leftList.getD x cap
      wr_set r := rightList.getD x cap
      have hl_b : (if l < cap then dyn.hList.getD l 0 else 0) ≤ ms ∧
          (if l < cap then dyn.sList.getD l 0 else 0) ≤ ms ∧
          (if l < cap then dyn.cList.getD l 0 else 0) ≤ n := by
        by_cases hl : l < cap
        · rcases ht.left_ok xv with h1 | ⟨hl_lt, hl_par, _⟩
          · exact absurd h1 (ne_of_lt hl)
          · simp only [hl, ↓reduceIte]; exact hchild_stat ⟨l, hl_lt⟩ hl_par
        · simp [hl]
      have hr_b : (if r < cap then dyn.hList.getD r 0 else 0) ≤ ms ∧
          (if r < cap then dyn.sList.getD r 0 else 0) ≤ ms ∧
          (if r < cap then dyn.cList.getD r 0 else 0) ≤ n := by
        by_cases hr : r < cap
        · rcases ht.right_ok xv with h1 | ⟨hr_lt, hr_par⟩
          · exact absurd h1 (ne_of_lt hr)
          · simp only [hr, ↓reduceIte]; exact hchild_stat ⟨r, hr_lt⟩ hr_par
        · simp [hr]
      wr_omega

end ShrinkRebuildGeneric

section ShrinkRebuildInstances

/-- Instantiates `shrink_tdRebuildPre_generic` for `closureAutomaton (leanSmallClosureC k)`. -/
theorem shrink_clRebuildPre {ws ms cap n k : ℕ} {G : SimpleGraph ℕ}
    {AT : AnnotatedTD (Fin ms)} (hAT : AT.IsAnnotatedTD G (Finset.range n))
    (hbin : AT.tree.IsBinary) (hW : AT.toRootedTD.WidthAtMost (leanDynWidth k))
    {parList leftList rightList blList bagFlat edgesFlat : List ℕ}
    {dyn0 : TdDynArrays}
    (ht : FlatBinTree ms cap AT.toRootedTD parList leftList rightList)
    (hbl_len : blList.length = cap) (hbag_len : bagFlat.length = cap * (dynEllAut k + 1))
    (hedg_len : edgesFlat.length = cap * ((dynEllAut k + 1) * (dynEllAut k + 1)))
    (hh_len : dyn0.hList.length = cap) (hs_len : dyn0.sList.length = cap)
    (hc_len : dyn0.cList.length = cap) (hst_len : dyn0.stateFlat.length = cap * dynScl k)
    (hbl_eq : ∀ x : Fin ms, blList.getD x.1 0 = (AT.bag x).card)
    (hbag_eq : ∀ x : Fin ms, flatRow bagFlat (dynEllAut k + 1) x.1 = encodeBagRow (dynEllAut k + 1) (AT.bag x))
    (hedg_eq : ∀ x : Fin ms, flatRow edgesFlat ((dynEllAut k + 1) * (dynEllAut k + 1)) x.1 =
      encodeClAdj (dynEllAut k + 1) (bagFinGraph (AT.bag x) (AT.edges x)))
    (hws : cap + cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) + cap * dynScl k +
      3 * (dynEllAut k + 1) + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
      2 * ms + 2 * n + 2 * leanSmallClosureC k * (ms + 1) + 64 < 2 ^ ws) :
    let ell := dynEllAut k
    let c := leanSmallClosureC k
    let BG : BoundariedGraph :=
      ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ := (closureAutomaton c ell).run (closureAutomaton_isSymmetric c ell)
      (BoundariedTD.ofAnnotatedTD AT) (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ hbin
    TdRebuildPre ws (fun e => closureAutomaton c e) (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)
      ⟨cap, ell, dynScl k, clAutWrapScrWords c ell,
       (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse,
       parList, leftList, rightList, blList, bagFlat, edgesFlat, dyn0,
       (fun u => if hu : u < ms then bagFinGraph (AT.bag ⟨u, hu⟩) (AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
       (fun u => if hu : u < ms then ρ ⟨u, hu⟩ else ∅), [c, ell]⟩ := by
  intro ell c BG ρ
  have hW' : AT.toRootedTD.WidthAtMost ell := fun v =>
    le_trans (hW v) (by unfold ell dynEllAut; wr_omega)
  have hscr1 : 1 ≤ clAutWrapScrWords c ell := by
    unfold clAutWrapScrWords
    have : 1 ≤ clMaxVerts c ell := by unfold clMaxVerts; wr_omega
    wr_nlinarith
  refine shrink_tdRebuildPre_generic (Q := ClosureState) (closureAutomaton_isSymmetric c ell)
    hAT hbin hW' ht hbl_len hbag_len hedg_len hh_len hs_len hc_len hst_len
    hbl_eq hbag_eq hedg_eq rfl hscr1 (by dsimp only [ell, c]; wr_omega) (fun xv dyn => ?_)
  -- Discharge `clAutExtraPre c ws` at node `xv : Fin ms`:
  dsimp only [clAutExtraPre, TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
  have hpar_x := ht.par_eq xv
  have hch_x := flatBinTree_children_eq ht xv
  have hhb_x : (if hu : xv.1 < ms then bagFinGraph (AT.bag ⟨xv.1, hu⟩) (AT.edges ⟨xv.1, hu⟩) else ⟨∅, ∅⟩) =
      bagFinGraph (AT.bag xv) (AT.edges xv) := by simp [xv.isLt]
  have hadh_x : (if parList.getD xv.1 cap = cap then ∅
      else (if hu : xv.1 < ms then bagFinGraph (AT.bag ⟨xv.1, hu⟩) (AT.edges ⟨xv.1, hu⟩) else ⟨∅, ∅⟩).verts ∩
        (if hu : parList.getD xv.1 cap < ms then
          bagFinGraph (AT.bag ⟨parList.getD xv.1 cap, hu⟩) (AT.edges ⟨parList.getD xv.1 cap, hu⟩)
         else ⟨∅, ∅⟩).verts) = AT.adhesion xv := by
    have hms := ht.ms_le
    cases hp : AT.tree.parent xv with
    | none => rw [hp] at hpar_x; dsimp only at hpar_x; rw [hpar_x]; simp [RootedTD.adhesion, hp]
    | some p =>
      rw [hp] at hpar_x; dsimp only at hpar_x
      have hp_ne : p.1 ≠ cap := by have := p.isLt; wr_omega
      simp only [hpar_x, hp_ne, ↓reduceIte, xv.isLt, p.isLt, ↓reduceDIte, bagFinGraph, RootedTD.adhesion, hp]
  have hcap_ge1 : 1 ≤ cap := le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) xv.isLt) ht.ms_le
  have hS_le : dynScl k ≤ cap * dynScl k := Nat.le_mul_of_pos_left _ hcap_ge1
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, by dsimp only [ell, c]; wr_omega⟩
  · -- `CandUniqOnClass`
    rw [hadh_x, hhb_x]
    wr_set l := leftList.getD xv.1 cap
    wr_set r := rightList.getD xv.1 cap
    by_cases hl : l < cap <;> by_cases hr : r < cap
    · obtain ⟨y, z, hyz, hy_eq, hz_eq, hcheq⟩ := hch_x.2.2.2.1 hl hr
      have hord : tdChildOrder cap l r = (2, l, r) := by unfold tdChildOrder; simp [hl, hr]
      have hy_par : AT.tree.parent y = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
      have hz_par : AT.tree.parent z = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
      have hy_adh : AT.bag y ∩ AT.bag xv = AT.adhesion y := by simp [RootedTD.adhesion, hy_par]
      have hz_adh : AT.bag z ∩ AT.bag xv = AT.adhesion z := by simp [RootedTD.adhesion, hz_par]
      obtain ⟨hy_p, hy_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin y
      obtain ⟨hz_p, hz_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin z
      rw [hord]; dsimp only
      simp only [← hy_eq, ← hz_eq, y.isLt, z.isLt, ↓reduceDIte, Fin.eta,
        show (2 : ℕ) ≥ 1 by wr_omega, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega,
        ↓reduceIte, bagFinGraph, clTargetCands, hy_adh, hz_adh]
      exact candUniqOnClass_of_disjoint
        (child_component_disjoint_parent_bag hAT.1 hy_par)
        (child_component_disjoint_parent_bag hAT.1 hz_par)
        (distinct_children_components_disjoint hAT.1 hy_par hz_par hyz)
        (AT.adhesion_subset_bag xv)
        (fun q hq => (hy_p q hq).2) (fun q hq => (hz_p q hq).2) hy_u hz_u
    · have hreq : r = cap := by have := hch_x.2.2.2.2.2; wr_omega
      obtain ⟨y, hy_eq, hcheq⟩ := hch_x.2.1 hl hreq
      have hord : tdChildOrder cap l r = (1, l, cap) := by unfold tdChildOrder; simp [hl, hr]
      have hy_par : AT.tree.parent y = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
      have hy_adh : AT.bag y ∩ AT.bag xv = AT.adhesion y := by simp [RootedTD.adhesion, hy_par]
      obtain ⟨hy_p, hy_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin y
      rw [hord]; dsimp only
      simp only [← hy_eq, y.isLt, ↓reduceDIte, Fin.eta,
        show (1 : ℕ) ≥ 1 by wr_omega, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, bagFinGraph, clTargetCands, hy_adh]
      exact candUniqOnClass_of_disjoint
        (child_component_disjoint_parent_bag hAT.1 hy_par)
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
        (AT.adhesion_subset_bag xv)
        (fun q hq => (hy_p q hq).2)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
        hy_u
        (fun q1 h1 q2 h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · have hleq : l = cap := by have := hch_x.2.2.2.2.1; wr_omega
      obtain ⟨z, hz_eq, hcheq⟩ := hch_x.2.2.1 hleq hr
      have hord : tdChildOrder cap l r = (1, r, cap) := by unfold tdChildOrder; simp [hl, hr]
      have hz_par : AT.tree.parent z = some xv := (AT.tree.mem_children_iff).mp (by rw [hcheq]; simp)
      have hz_adh : AT.bag z ∩ AT.bag xv = AT.adhesion z := by simp [RootedTD.adhesion, hz_par]
      obtain ⟨hz_p, hz_u⟩ := closureRun_entry_props (c := c) (ℓ := ell) hAT hbin z
      rw [hord]; dsimp only
      simp only [← hz_eq, z.isLt, ↓reduceDIte, Fin.eta,
        show (1 : ℕ) ≥ 1 by wr_omega, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, bagFinGraph, clTargetCands, hz_adh]
      exact candUniqOnClass_of_disjoint
        (child_component_disjoint_parent_bag hAT.1 hz_par)
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
        (AT.adhesion_subset_bag xv)
        (fun q hq => (hz_p q hq).2)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
        hz_u
        (fun q1 h1 q2 h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · have hord : tdChildOrder cap l r = (0, cap, cap) := by unfold tdChildOrder; simp [hl, hr]
      rw [hord]; dsimp only
      exact clTargetCands_zero_candUniq c _ (AT.adhesion_subset_bag xv) _ _ _ _
  · intro _; rw [hadh_x, hhb_x]; exact annotatedTD_no_edge_in_adhesion hAT xv
  · intro _; have h1 : 2 * c ≤ 2 * c * (ms + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ms); dsimp only [c] at *; wr_omega
  · intro har1 qy hqy
    wr_set l := leftList.getD xv.1 cap
    wr_set r := rightList.getD xv.1 cap
    have hy_lt : (tdChildOrder cap l r).2.1 < ms := by
      unfold tdChildOrder at har1 ⊢
      by_cases hl : l < cap <;> by_cases hr : r < cap
      · simp [hl, hr] at har1
      · rcases ht.left_ok xv with h1 | ⟨hl_lt, _, _⟩
        · wr_omega
        · simp [hl, hr]; exact hl_lt
      · rcases ht.right_ok xv with h1 | ⟨hr_lt, _⟩
        · wr_omega
        · simp [hl, hr]; exact hr_lt
      · simp [hl, hr] at har1
    simp only [hy_lt, ↓reduceDIte] at hqy
    have hq1 := ((closureRun_entry_props (c := c) (ℓ := ell) hAT hbin ⟨_, hy_lt⟩).1 qy hqy).1
    have hmul : 2 * c * (ms + 1) = 2 * (c * ms) + 2 * c := by ring
    dsimp only [c] at *; wr_omega
  · intro har2 qy hqy qz hqz
    wr_set l := leftList.getD xv.1 cap
    wr_set r := rightList.getD xv.1 cap
    have hlr : l < cap ∧ r < cap := by
      unfold tdChildOrder at har2
      by_cases hl : l < cap <;> by_cases hr : r < cap <;> simp [hl, hr] at har2
      exact ⟨hl, hr⟩
    have hord : tdChildOrder cap l r = (2, l, r) := by unfold tdChildOrder; simp [hlr.1, hlr.2]
    rcases ht.left_ok xv with h1 | ⟨hl_lt, _, _⟩
    · wr_omega
    rcases ht.right_ok xv with h2 | ⟨hr_lt, _⟩
    · wr_omega
    have hl_lt' : l < ms := hl_lt
    have hr_lt' : r < ms := hr_lt
    simp only [hord, hl_lt', hr_lt', ↓reduceDIte] at hqy hqz
    have hq1 := ((closureRun_entry_props (c := c) (ℓ := ell) hAT hbin ⟨l, hl_lt⟩).1 qy hqy).1
    have hq2 := ((closureRun_entry_props (c := c) (ℓ := ell) hAT hbin ⟨r, hr_lt⟩).1 qz hqz).1
    have hmul : 2 * c * (ms + 1) = 2 * (c * ms) + 2 * c := by ring
    dsimp only [c] at *; wr_omega

/-- Instantiates `shrink_tdRebuildPre_generic` for `witAutFamily` (`hornerWitnessAutomaton`). -/
theorem shrink_witRebuildPre {ws ms cap numColors k : ℕ} {s : ColoredGraph numColors}
    {φ : MSO2Formula numColors}
    {AT : AnnotatedTD (Fin ms)} (hAT : AT.IsAnnotatedTD s.adj (Finset.range s.n))
    (hbin : AT.tree.IsBinary) (hW : AT.toRootedTD.WidthAtMost (leanDynWidth k))
    {parList leftList rightList blList bagFlat edgesFlat : List ℕ}
    {dyn0 : TdDynArrays}
    (ht : FlatBinTree ms cap AT.toRootedTD parList leftList rightList)
    (hbl_len : blList.length = cap) (hbag_len : bagFlat.length = cap * (dynEllAut k + 1))
    (hedg_len : edgesFlat.length = cap * ((dynEllAut k + 1) * (dynEllAut k + 1)))
    (hh_len : dyn0.hList.length = cap) (hs_len : dyn0.sList.length = cap)
    (hc_len : dyn0.cList.length = cap)
    (hst_len : dyn0.stateFlat.length = cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hbl_eq : ∀ x : Fin ms, blList.getD x.1 0 = (AT.bag x).card)
    (hbag_eq : ∀ x : Fin ms, flatRow bagFlat (dynEllAut k + 1) x.1 = encodeBagRow (dynEllAut k + 1) (AT.bag x))
    (hedg_eq : ∀ x : Fin ms, flatRow edgesFlat ((dynEllAut k + 1) * (dynEllAut k + 1)) x.1 =
      encodeClAdj (dynEllAut k + 1) (bagFinGraph (AT.bag x) (AT.edges x)))
    (hws : let ell := dynEllAut k
           let A := witnessDTA ell numColors φ
           let Q := A.numStates
           let σ := treeAlphabetSize ell (2 ^ numColors) 1
           cap + cap * ((ell + 1) * (ell + 1)) + cap * dynSwit k Q +
             3 * (ell + 1) + witEvalScrWords ell + σ * 2 * Q * Q + 2 * ms + 2 * s.n + 64 < 2 ^ ws) :
    let ell := dynEllAut k
    let A := witnessDTA ell numColors φ
    let Q := A.numStates
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let ρ := (witAutFamily ell numColors s.colorMask A ell).run
      (hornerWitnessAutomatonOf_isSymmetric ell numColors s.colorMask A)
      (BoundariedTD.ofAnnotatedTD AT) (BG := BG) ⟨hAT, Finset.empty_subset _, rfl⟩ hbin
    let defQ : WitnessStateOf ell Q := ⟨fun _ => A.init, fun _ _ => none⟩
    TdRebuildPre ws (witAutFamily ell numColors s.colorMask A)
      (witStateRepFamily ell s.n Q) (witCtxOk ell s.n numColors s.colorMask A)
      (witExtraPre ell s.n numColors A ws)
      ⟨cap, ell, dynSwit k Q, witEvalScrWords ell,
       (bfsQueueRun cap leftList rightList AT.tree.root.1 ms).reverse,
       parList, leftList, rightList, blList, bagFlat, edgesFlat, dyn0,
       (fun u => if hu : u < ms then bagFinGraph (AT.bag ⟨u, hu⟩) (AT.edges ⟨u, hu⟩) else ⟨∅, ∅⟩),
       (fun u => if hu : u < ms then ρ ⟨u, hu⟩ else defQ),
       witCtxList ell s.n numColors s.colorMask A⟩ := by
  intro ell A Q BG ρ defQ
  let _ : Inhabited (WitnessStateOf ell Q) := ⟨defQ⟩
  have hW' : AT.toRootedTD.WidthAtMost ell := fun v =>
    le_trans (hW v) (by unfold ell dynEllAut; wr_omega)
  refine shrink_tdRebuildPre_generic (Q := WitnessStateOf ell Q)
    (hornerWitnessAutomatonOf_isSymmetric ell numColors s.colorMask A)
    hAT hbin hW' ht hbl_len hbag_len hedg_len hh_len hs_len hc_len hst_len
    hbl_eq hbag_eq hedg_eq ⟨rfl, rfl⟩ (witEvalScrWords_pos ell) (by dsimp only [ell, A, Q]; wr_omega) (fun xv dyn => ?_)
  dsimp only [witExtraPre, TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
  have hcap_ge1 : 1 ≤ cap := le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) xv.isLt) ht.ms_le
  have hS_le : dynSwit k Q ≤ cap * dynSwit k Q := Nat.le_mul_of_pos_left _ hcap_ge1
  refine ⟨rfl, rfl, fun v hv => ?_, by dsimp only [ell, A, Q, dynSwit] at hS_le hws ⊢; wr_omega⟩
  simp only [xv.isLt, ↓reduceDIte, bagFinGraph] at hv
  exact Finset.mem_range.mp (hAT.1.1 xv hv)

/-- Combines the postconditions of `tdShrinkInstall`, `tdComputeDepths`, `tdUpdateTopList`,
`tdPlaceAllEdges`, `tdRebuildBottomUp` (closure), and `witTdRebuildBottomUp` (witness) into
`DynTDCoreValid M k φ h' a' s AT Fin.val`. -/
theorem shrink_dynTDCoreValid {numColors ms M k : ℕ} {φ : MSO2Formula numColors}
    {h' : DynHdr} {a' : DynTDArrays} {s : ColoredGraph numColors}
    {AT : AnnotatedTD (Fin ms)}
    (hM : 1 ≤ M)
    (hParams : h'.ParamsMatch M k numColors (witnessDTA (dynEllAut k) numColors φ).numStates s.n)
    (hmLive : h'.mLive = ms) (hroot : h'.root = AT.tree.root.1) (hnFree : h'.nFree = h'.cap - ms)
    (hAT : AT.IsAnnotatedTD s.adj (Finset.range s.n))
    (hbin : AT.tree.IsBinary) (hW : AT.toRootedTD.WidthAtMost (leanDynWidth k))
    (ht : FlatBinTree ms h'.cap AT.toRootedTD a'.par a'.left a'.right)
    (hbl_len : a'.bagLen.length = h'.cap) (hbag_len : a'.bag.length = h'.cap * (dynEllAut k + 1))
    (hedg_len : a'.edges.length = h'.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)))
    (hdep_len : a'.dep.length = h'.cap) (htop_len : a'.top.length = s.n)
    (hh_len : a'.height.length = h'.cap) (hs_len : a'.size.length = h'.cap)
    (hc_len : a'.cmp.length = h'.cap)
    (hcl_len : a'.clState.length = h'.cap * dynScl k)
    (hwit_len : a'.witState.length = h'.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hfree_len : a'.freeStack.length = h'.cap)
    (hbl_eq : ∀ v : Fin ms, a'.bagLen.getD v.1 0 = (AT.bag v).card)
    (hbag_eq : ∀ v : Fin ms, flatRow a'.bag (dynEllAut k + 1) v.1 = encodeBagRow (dynEllAut k + 1) (AT.bag v))
    (hedg_eq : ∀ v : Fin ms, flatRow a'.edges ((dynEllAut k + 1) * (dynEllAut k + 1)) v.1 =
      encodeClAdj (dynEllAut k + 1) (bagFinGraph (AT.bag v) (AT.edges v)))
    (htop_eq : ∀ u (hu : u < s.n), a'.top.getD u h'.cap = (AT.toRootedTD.topNode hAT.1 (Finset.mem_range.mpr hu)).1)
    (hstats : ∀ v : Fin ms,
      a'.height.getD v.1 0 = AT.tree.height v ∧
      a'.size.getD v.1 0 = AT.tree.size v ∧
      a'.cmp.getD v.1 0 = (AT.component v).card)
    (hcl_eq : ∀ v : Fin ms,
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) (AT.adhesion v)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run (closureAutomaton_isSymmetric _ _)
          (BoundariedTD.ofAnnotatedTD AT)
          (BG := ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hAT, Finset.empty_subset _, rfl⟩ hbin v)
        (flatRow a'.clState (dynScl k) v.1))
    (hwit_eq : ∀ v : Fin ms,
      witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates (AT.adhesion v)
        ((hornerWitnessAutomaton (dynEllAut k) numColors s.colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _)
          (BoundariedTD.ofAnnotatedTD AT)
          (BG := ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hAT, Finset.empty_subset _, rfl⟩ hbin v)
        (flatRow a'.witState (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) v.1))
    (hret : ∀ x < h'.cap, ms ≤ x → a'.bagLen.getD x 0 = 0 ∧ a'.par.getD x h'.cap = h'.cap)
    (hfree_tk : a'.freeStack.take (h'.cap - ms) = (List.range (h'.cap - ms)).map (ms + ·)) :
    DynTDCoreValid M k φ h' a' s AT Fin.val := by
  have hms_le : ms ≤ h'.cap := ht.ms_le
  have hroot_lt : h'.root < h'.cap := by rw [hroot]; exact lt_of_lt_of_le AT.tree.root.isLt hms_le
  refine ⟨hM, hParams, hmLive, by wr_omega, hAT, hbin, hW, ?_, ?_, hdep_len, hfree_len, ?_, ?_, ?_, ?_⟩
  · refine
      { wellSized := ⟨hroot_lt, ht.par_len, ht.left_len, ht.right_len,
          hbl_len, hbag_len, hedg_len, hh_len, hs_len, hc_len, htop_len, hcl_len⟩
        nid_lt := fun v => lt_of_lt_of_le v.isLt hms_le
        nid_inj := fun _ _ h => Fin.ext h
        root_eq := hroot
        parent_eq := fun v => by have := ht.par_eq v; cases hp : AT.tree.parent v <;> simpa [DynTDArrays.toClFlatTD, DynTDArrays.toWitFlatTD, hp] using this
        children_eq := fun v => flatBinTree_children_eq ht v
        bagLen_eq := hbl_eq
        bag_eq := hbag_eq
        edgeMat_eq := hedg_eq
        height_eq := fun v => (hstats v).1
        size_eq := fun v => (hstats v).2.1
        cmpsize_eq := fun v => (hstats v).2.2
        top_eq := htop_eq
        state_eq := hcl_eq }
  · refine
      { wellSized := ⟨hroot_lt, ht.par_len, ht.left_len, ht.right_len,
          hbl_len, hbag_len, hedg_len, hh_len, hs_len, hc_len, htop_len, hwit_len⟩
        nid_lt := fun v => lt_of_lt_of_le v.isLt hms_le
        nid_inj := fun _ _ h => Fin.ext h
        root_eq := hroot
        parent_eq := fun v => by have := ht.par_eq v; cases hp : AT.tree.parent v <;> simpa [DynTDArrays.toClFlatTD, DynTDArrays.toWitFlatTD, hp] using this
        children_eq := fun v => flatBinTree_children_eq ht v
        bagLen_eq := hbl_eq
        bag_eq := hbag_eq
        edgeMat_eq := hedg_eq
        height_eq := fun v => (hstats v).1
        size_eq := fun v => (hstats v).2.1
        cmpsize_eq := fun v => (hstats v).2.2
        top_eq := htop_eq
        state_eq := hwit_eq }
  · rw [hnFree, hfree_tk]
    exact (List.nodup_range).map (fun _ _ h => by wr_omega)
  · rw [hnFree, hfree_tk]
    intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; wr_omega
  · intro x hx
    rw [hnFree, hfree_tk, List.mem_map]
    constructor
    · rintro ⟨v, rfl⟩ ⟨i, _, hi_eq⟩; have := v.isLt; wr_omega
    · intro hnot
      have hx_lt : x < ms := by
        by_contra hge
        exact hnot ⟨x - ms, List.mem_range.mpr (by wr_omega), by wr_omega⟩
      exact ⟨⟨x, hx_lt⟩, rfl⟩
  · intro x hx hnot
    have hge : ms ≤ x := by
      by_contra hlt
      exact hnot ⟨x, by wr_omega⟩ rfl
    exact hret x hx hge

end ShrinkRebuildInstances

end MinorDecomp.Dyn
