module

public import MinorDecomp.Dyn.WramImproveHeightSpec
public import MinorDecomp.Dyn.WramUnbalDriver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Live-Node Path Model for `hiLongestPath` (`[Dyn2023, §6]`)

Defines the live-node-only preconditions `DynImproveLive`, `HiUnbalStepLivePre`, and
`HiUnbalLoopLivePre` (avoiding any invariants on retired node slots), proves
`dynImproveLive_of_core` and establishes the exact
correspondence `hiLongestPathModel_tree_props` between `hiLongestPathModel` starting at `nid r`
and a top-down longest root-to-leaf path `P : List (Fin m)` and its appendix list
`side : List (Fin m)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Live-Node Preconditions (`DynImproveLive`, `HiUnbalLoopLivePre`) -/

section LivePreconditions

/-- Live-node invariant for `hiLongestPath` and `hiGetUnbalStep`: avoids any assumptions on
retired node slots outside `Live`. -/
def DynImproveLive (cap : ℕ) (leftList rightList heightList : List ℕ) (Live : ℕ → Prop) : Prop :=
  ∀ x, Live x →
    x < cap ∧
    leftList.getD x cap ≤ cap ∧ rightList.getD x cap ≤ cap ∧
    (leftList.getD x cap < cap →
      Live (leftList.getD x cap) ∧
      heightList.getD (leftList.getD x cap) 0 < heightList.getD x 0) ∧
    (rightList.getD x cap < cap →
      Live (rightList.getD x cap) ∧
      heightList.getD (rightList.getD x cap) 0 < heightList.getD x 0) ∧
    1 ≤ heightList.getD x 0

/-- Live-node precondition of one `hiGetUnbalStep` iteration. -/
def HiUnbalStepLivePre (ws : ℕ) (Live : ℕ → Prop) (d : HiUnbalStepIn) : Prop :=
  let top := d.st.stN.length
  let r := d.st.stN.getD (top - 1) 0
  let j := d.st.stJ.getD (top - 1) 0
  let H := d.heightList.getD r 0
  let lp := hiLongestPathModel d.cap d.leftList d.rightList d.heightList H r
  0 < top ∧ d.st.stJ.length = top ∧ top ≤ d.capSt ∧
  d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
  d.heightList.length = d.cap ∧ d.sizeList.length = d.cap ∧
  d.seqHList.length = d.a + 1 ∧ d.seqNList.length = d.a + 1 ∧
  Live r ∧
  DynImproveLive d.cap d.leftList d.rightList d.heightList Live ∧
  lp.1.length = H ∧
  d.st.outW.length + H ≤ d.capW ∧ H ≤ d.capSide ∧
  (top - 1) + lp.2.length ≤ d.capSt ∧
  (∀ s ∈ lp.2, s < d.cap) ∧
  (j < d.a →
    d.cap + d.capSt + d.seqHList.getD (j + 1) 0 + d.seqNList.getD (j + 1) 0 + (j + 1) + 32 < 2 ^ ws) ∧
  d.cap + d.capSt + d.capW + d.capSide + d.a + 64 < 2 ^ ws

/-- Live-node precondition along an entire `fuel`-step run of `hiGetUnbalLoop`. -/
def HiUnbalLoopLivePre (ws : ℕ) (Live : ℕ → Prop) (d : HiUnbalStepIn) : ℕ → Prop
  | 0 => d.st.stN.length = 0
  | fuel' + 1 =>
    if 0 < d.st.stN.length then
      HiUnbalStepLivePre ws Live d ∧
      HiUnbalLoopLivePre ws Live
        (HiUnbalStepIn.mk d.cap d.a d.capSt d.capW d.capSide d.leftList d.rightList
          d.heightList d.sizeList d.seqHList d.seqNList
          (hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
            d.seqHList d.seqNList d.st))
        fuel'
    else True

lemma dynImproveLive_of_core {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) :
    DynImproveLive h.cap a.left a.right a.height (fun x => ∃ v : Fin m, nid v = x) := by
  intro x ⟨v, hvx⟩
  subst hvx
  have hcl := hv.clRep
  have hlt : nid v < h.cap := hcl.nid_lt v
  have hch := hcl.children_eq v
  dsimp only [DynTDArrays.toClFlatTD] at hch
  have hH : ∀ u : Fin m, a.height.getD (nid u) 0 = D.tree.height u := hcl.height_eq
  refine ⟨hlt, hch.2.2.2.2.1, hch.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro hl_lt
    by_cases hr_lt : a.right.getD (nid v) h.cap < h.cap
    · obtain ⟨y, z, -, hyl, -, hchv⟩ := hch.2.2.2.1 hl_lt hr_lt
      have hy_ch : y ∈ D.tree.children v := by rw [hchv]; simp
      have hhlt : D.tree.height y < D.tree.height v := by
        have hsup := D.tree.height_eq_succ_sup_children ⟨y, hy_ch⟩
        have hle : D.tree.height y ≤ (D.tree.children v).sup D.tree.height :=
          Finset.le_sup (f := D.tree.height) hy_ch
        wr_omega
      refine ⟨⟨y, hyl⟩, ?_⟩
      rw [← hyl, hH y, hH v]; exact hhlt
    · have hr_eq : a.right.getD (nid v) h.cap = h.cap := by wr_omega
      obtain ⟨y, hyl, hchv⟩ := hch.2.1 hl_lt hr_eq
      have hy_ch : y ∈ D.tree.children v := by rw [hchv]; simp
      have hhlt : D.tree.height y < D.tree.height v := by
        have hsup := D.tree.height_eq_succ_sup_children ⟨y, hy_ch⟩
        have hle : D.tree.height y ≤ (D.tree.children v).sup D.tree.height :=
          Finset.le_sup (f := D.tree.height) hy_ch
        wr_omega
      refine ⟨⟨y, hyl⟩, ?_⟩
      rw [← hyl, hH y, hH v]; exact hhlt
  · intro hr_lt
    by_cases hl_lt : a.left.getD (nid v) h.cap < h.cap
    · obtain ⟨y, z, -, -, hzr, hchv⟩ := hch.2.2.2.1 hl_lt hr_lt
      have hz_ch : z ∈ D.tree.children v := by rw [hchv]; simp
      have hhlt : D.tree.height z < D.tree.height v := by
        have hsup := D.tree.height_eq_succ_sup_children ⟨z, hz_ch⟩
        have hle : D.tree.height z ≤ (D.tree.children v).sup D.tree.height :=
          Finset.le_sup (f := D.tree.height) hz_ch
        wr_omega
      refine ⟨⟨z, hzr⟩, ?_⟩
      rw [← hzr, hH z, hH v]; exact hhlt
    · have hl_eq : a.left.getD (nid v) h.cap = h.cap := by wr_omega
      obtain ⟨z, hzr, hchv⟩ := hch.2.2.1 hl_eq hr_lt
      have hz_ch : z ∈ D.tree.children v := by rw [hchv]; simp
      have hhlt : D.tree.height z < D.tree.height v := by
        have hsup := D.tree.height_eq_succ_sup_children ⟨z, hz_ch⟩
        have hle : D.tree.height z ≤ (D.tree.children v).sup D.tree.height :=
          Finset.le_sup (f := D.tree.height) hz_ch
        wr_omega
      refine ⟨⟨z, hzr⟩, ?_⟩
      rw [← hzr, hH z, hH v]; exact hhlt
  · rw [hH v]; exact D.tree.one_le_height v

end LivePreconditions

/-! ## Section 2: Exact Single-Path Correspondence on `RootedTree (Fin m)` -/

section SinglePathCorrespondence

/-- Disjointness of `T.subtree x` and `T.subtree y` for distinct children `x ≠ y` of the same
parent `u`. -/
private lemma subtree_disjoint_of_children {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {u x y : V} (hx : T.parent x = some u) (hy : T.parent y = some u)
    (hne : x ≠ y) : Disjoint (T.subtree x) (T.subtree y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  have hax := (T.mem_subtree_iff).mp hzx
  have hay := (T.mem_subtree_iff).mp hzy
  have hdx := T.depth_eq_succ_of_parent hx
  have hdy := T.depth_eq_succ_of_parent hy
  rcases T.ancestor_total hax hay with hxy | hyx
  · exact hne (T.eq_of_ancestor_of_depth_eq hxy (by wr_omega))
  · exact hne (T.eq_of_ancestor_of_depth_eq hyx (by wr_omega)).symm

/-- Exact correspondence between `hiLongestPathModel` starting at `nid r` and a concrete
top-down longest root-to-leaf path `P` and appendix list `side` in `T`. -/
lemma hiLongestPathModel_tree_props {m cap : ℕ} (T : RootedTree (Fin m))
    (leftList rightList heightList : List ℕ) (nid : Fin m → ℕ)
    (hnid_lt : ∀ v, nid v < cap)
    (hch : ∀ v : Fin m,
      let l := leftList.getD (nid v) cap
      let r := rightList.getD (nid v) cap
      (l = cap → r = cap → T.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ T.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ T.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        T.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hH : ∀ v : Fin m, heightList.getD (nid v) 0 = T.height v) :
    ∀ k : ℕ, ∀ r : Fin m, T.height r ≤ k →
      ∃ (P side : List (Fin m)),
        P.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).1 ∧
        side.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).2 ∧
        P.Nodup ∧ side.Nodup ∧
        P.length = T.height r ∧ side.length ≤ P.length ∧
        IsSubtreePrefix T r P.toFinset ∧
        (∀ i j (hi : i < P.length) (hj : j < P.length), T.parent P[i] = some P[j] → j < i) ∧
        T.height r * T.height r ≤ 2 * ∑ t ∈ P.toFinset, T.height t ∧
        side.toFinset = T.appendices P.toFinset ∧
        (∀ a ∈ T.appendices P.toFinset, a ∈ T.subtree r ∧ T.height a ≤ P.toFinset.card) ∧
        Set.PairwiseDisjoint (T.appendices P.toFinset : Set (Fin m)) T.subtree ∧
        (T.appendices P.toFinset).card ≤ 2 * P.toFinset.card := by
  intro k
  induction k with
  | zero => intro r hr; have := T.one_le_height r; wr_omega
  | succ k ih =>
    intro r hr
    have hch_r := hch r
    dsimp only at hch_r
    wr_set l := leftList.getD (nid r) cap
    wr_set rC := rightList.getD (nid r) cap
    have step_one : ∀ (c : Fin m),
        T.children r = {c} →
        hiPathStep cap leftList rightList heightList (nid r) = (nid c, none) →
        ∃ (P side : List (Fin m)),
          P.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).1 ∧
          side.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).2 ∧
          P.Nodup ∧ side.Nodup ∧
          P.length = T.height r ∧ side.length ≤ P.length ∧
          IsSubtreePrefix T r P.toFinset ∧
          (∀ i j (hi : i < P.length) (hj : j < P.length), T.parent P[i] = some P[j] → j < i) ∧
          T.height r * T.height r ≤ 2 * ∑ t ∈ P.toFinset, T.height t ∧
          side.toFinset = T.appendices P.toFinset ∧
          (∀ a ∈ T.appendices P.toFinset, a ∈ T.subtree r ∧ T.height a ≤ P.toFinset.card) ∧
          Set.PairwiseDisjoint (T.appendices P.toFinset : Set (Fin m)) T.subtree ∧
          (T.appendices P.toFinset).card ≤ 2 * P.toFinset.card := by
      intro c hch_eq hps
      have hc_ch : c ∈ T.children r := by rw [hch_eq]; simp
      have hpc : T.parent c = some r := (T.mem_children_iff).mp hc_ch
      have hhr : T.height r = T.height c + 1 := by
        rw [T.height_eq_succ_sup_children ⟨c, hc_ch⟩, hch_eq]; simp; wr_omega
      obtain ⟨Pc, sidec, hPm, hSm, hPnd, hSnd, hPlen, hSlen, hPref, hTop, hSum, hAppEq, hAppP,
        hAppD, hAppC⟩ := ih c (by wr_omega)
      have hr_not_Pc : r ∉ Pc := fun hm => by
        have h1 := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (hPref.2.1 (List.mem_toFinset.mpr hm)))
        have h2 := T.depth_eq_succ_of_parent hpc
        wr_omega
      have hmod : hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r) =
          (nid r :: (hiLongestPathModel cap leftList rightList heightList (T.height c) (nid c)).1,
           (hiLongestPathModel cap leftList rightList heightList (T.height c) (nid c)).2) := by
        rw [hhr]; dsimp only [hiLongestPathModel]
        simp only [hnid_lt r, ↓reduceIte, hps]
      have hPfin : (r :: Pc).toFinset = insert r Pc.toFinset := List.toFinset_cons
      have hr_not_fin : r ∉ Pc.toFinset := by simpa using hr_not_Pc
      have happ_eq : T.appendices (r :: Pc).toFinset = T.appendices Pc.toFinset := by
        rw [hPfin]; ext a
        simp only [RootedTree.mem_appendices_iff, Finset.mem_insert]
        constructor
        · rintro ⟨hanot, p, hpr | hpPc, hap⟩
          · rw [hpr] at hap
            have ha_ch : a ∈ T.children r := (T.mem_children_iff).mpr hap
            rw [hch_eq, Finset.mem_singleton] at ha_ch
            exact absurd (Or.inr (ha_ch ▸ hPref.1)) hanot
          · exact ⟨fun haPc => hanot (Or.inr haPc), p, hpPc, hap⟩
        · rintro ⟨haPc, p, hpPc, hap⟩
          refine ⟨?_, p, Or.inr hpPc, hap⟩
          rintro (har | haPc')
          · rw [har] at hap
            have hdp := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (hPref.2.1 hpPc))
            have hd1 := T.depth_eq_succ_of_parent hap
            have hd2 := T.depth_eq_succ_of_parent hpc
            wr_omega
          · exact haPc haPc'
      refine ⟨r :: Pc, sidec, ?_, ?_, List.nodup_cons.mpr ⟨hr_not_Pc, hPnd⟩, hSnd,
        by simp [hPlen, hhr], by simp; wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmod, List.map_cons, hPm]
      · rw [hmod, hSm]
      · rw [hPfin]
        refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with hvr | hvc
          · exact hvr ▸ T.self_mem_subtree r
          · exact (T.mem_subtree_iff).mpr
              (T.ancestor_trans (T.ancestor_of_parent hpc) ((T.mem_subtree_iff).mp (hPref.2.1 hvc)))
        · intro v hv hvr p hp
          rcases Finset.mem_insert.mp hv with hveq | hvc
          · exact absurd hveq hvr
          · by_cases hvc_eq : v = c
            · rw [hvc_eq] at hp
              have : p = r := Option.some.inj (hp.symm.trans hpc)
              exact this ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hPref.2.2 v hvc hvc_eq p hp)
      · intro i j hi hj hpij
        rcases i with _ | i'
        · exfalso
          simp only [List.getElem_cons_zero] at hpij
          rcases j with _ | j'
          · exact T.parent_ne_self r hpij
          · simp only [List.getElem_cons_succ] at hpij
            have h1 := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp
              (hPref.2.1 (List.mem_toFinset.mpr (List.getElem_mem (by simp at hj; wr_omega)))))
            have h2 := T.depth_eq_succ_of_parent hpij
            have h3 := T.depth_eq_succ_of_parent hpc
            wr_omega
        · rcases j with _ | j'
          · wr_omega
          · simp only [List.getElem_cons_succ] at hpij
            have := hTop i' j' (by simp at hi; wr_omega) (by simp at hj; wr_omega) hpij
            wr_omega
      · rw [hPfin, Finset.sum_insert hr_not_fin, hhr]
        have hsq : (T.height c + 1) * (T.height c + 1) =
            T.height c * T.height c + 2 * T.height c + 1 := by ring
        wr_omega
      · rw [happ_eq, hAppEq]
      · rw [happ_eq, hPfin, Finset.card_insert_of_notMem hr_not_fin]
        intro a ha
        obtain ⟨hsub, hha⟩ := hAppP a ha
        exact ⟨(T.mem_subtree_iff).mpr
            (T.ancestor_trans (T.ancestor_of_parent hpc) ((T.mem_subtree_iff).mp hsub)), by wr_omega⟩
      · rw [happ_eq]; exact hAppD
      · rw [happ_eq, hPfin, Finset.card_insert_of_notMem hr_not_fin]; wr_omega
    have step_two : ∀ (c s : Fin m),
        c ≠ s → T.children r = {c, s} → T.height s ≤ T.height c →
        hiPathStep cap leftList rightList heightList (nid r) = (nid c, some (nid s)) →
        ∃ (P side : List (Fin m)),
          P.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).1 ∧
          side.map nid = (hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r)).2 ∧
          P.Nodup ∧ side.Nodup ∧
          P.length = T.height r ∧ side.length ≤ P.length ∧
          IsSubtreePrefix T r P.toFinset ∧
          (∀ i j (hi : i < P.length) (hj : j < P.length), T.parent P[i] = some P[j] → j < i) ∧
          T.height r * T.height r ≤ 2 * ∑ t ∈ P.toFinset, T.height t ∧
          side.toFinset = T.appendices P.toFinset ∧
          (∀ a ∈ T.appendices P.toFinset, a ∈ T.subtree r ∧ T.height a ≤ P.toFinset.card) ∧
          Set.PairwiseDisjoint (T.appendices P.toFinset : Set (Fin m)) T.subtree ∧
          (T.appendices P.toFinset).card ≤ 2 * P.toFinset.card := by
      intro c s hcs hch_eq hhs_le hps
      have hc_ch : c ∈ T.children r := by rw [hch_eq]; simp
      have hs_ch : s ∈ T.children r := by rw [hch_eq]; simp
      have hpc : T.parent c = some r := (T.mem_children_iff).mp hc_ch
      have hps_par : T.parent s = some r := (T.mem_children_iff).mp hs_ch
      have hhr : T.height r = T.height c + 1 := by
        rw [T.height_eq_succ_sup_children ⟨c, hc_ch⟩, hch_eq]
        have hsup : ({c, s} : Finset (Fin m)).sup T.height = max (T.height c) (T.height s) := by
          simp [Finset.sup_insert, Finset.sup_singleton]
        rw [hsup]; wr_omega
      obtain ⟨Pc, sidec, hPm, hSm, hPnd, hSnd, hPlen, hSlen, hPref, hTop, hSum, hAppEq, hAppP,
        hAppD, hAppC⟩ := ih c (by wr_omega)
      have hr_not_Pc : r ∉ Pc := fun hm => by
        have h1 := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (hPref.2.1 (List.mem_toFinset.mpr hm)))
        have h2 := T.depth_eq_succ_of_parent hpc
        wr_omega
      have hdisj_cs : Disjoint (T.subtree c) (T.subtree s) :=
        subtree_disjoint_of_children T hpc hps_par hcs
      have hs_not_sidec : s ∉ sidec := fun hm => by
        have hs_app : s ∈ T.appendices Pc.toFinset := hAppEq ▸ List.mem_toFinset.mpr hm
        have hs_subc := (hAppP s hs_app).1
        exact Finset.disjoint_left.mp hdisj_cs hs_subc (T.self_mem_subtree s)
      have hmod : hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r) =
          (nid r :: (hiLongestPathModel cap leftList rightList heightList (T.height c) (nid c)).1,
           nid s :: (hiLongestPathModel cap leftList rightList heightList (T.height c) (nid c)).2) := by
        rw [hhr]; dsimp only [hiLongestPathModel]
        simp only [hnid_lt r, ↓reduceIte, hps]
      have hPfin : (r :: Pc).toFinset = insert r Pc.toFinset := List.toFinset_cons
      have hr_not_fin : r ∉ Pc.toFinset := by simpa using hr_not_Pc
      have happ_eq : T.appendices (r :: Pc).toFinset = insert s (T.appendices Pc.toFinset) := by
        rw [hPfin]; ext a
        simp only [RootedTree.mem_appendices_iff, Finset.mem_insert]
        constructor
        · rintro ⟨hanot, p, hpr | hpPc, hap⟩
          · rw [hpr] at hap
            have ha_ch : a ∈ T.children r := (T.mem_children_iff).mpr hap
            rw [hch_eq, Finset.mem_insert, Finset.mem_singleton] at ha_ch
            rcases ha_ch with hac | has
            · exact absurd (Or.inr (hac ▸ hPref.1)) hanot
            · left; exact has
          · right; exact ⟨fun haPc => hanot (Or.inr haPc), p, hpPc, hap⟩
        · rintro (has | ⟨haPc, p, hpPc, hap⟩)
          · refine ⟨?_, r, Or.inl rfl, has ▸ hps_par⟩
            rintro (har | hsPc)
            · have hsr : s = r := has.symm.trans har
              exact T.parent_ne_self r (hsr ▸ hps_par)
            · exact Finset.disjoint_left.mp hdisj_cs (hPref.2.1 (has ▸ hsPc)) (T.self_mem_subtree s)
          · refine ⟨?_, p, Or.inr hpPc, hap⟩
            rintro (har | haPc')
            · rw [har] at hap
              have hdp := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp (hPref.2.1 hpPc))
              have hd1 := T.depth_eq_succ_of_parent hap
              have hd2 := T.depth_eq_succ_of_parent hpc
              wr_omega
            · exact haPc haPc'
      refine ⟨r :: Pc, s :: sidec, ?_, ?_,
        List.nodup_cons.mpr ⟨hr_not_Pc, hPnd⟩, List.nodup_cons.mpr ⟨hs_not_sidec, hSnd⟩,
        by simp [hPlen, hhr], by simp; wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmod, List.map_cons, hPm]
      · rw [hmod, List.map_cons, hSm]
      · rw [hPfin]
        refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_insert.mp hv with hvr | hvc
          · exact hvr ▸ T.self_mem_subtree r
          · exact (T.mem_subtree_iff).mpr
              (T.ancestor_trans (T.ancestor_of_parent hpc) ((T.mem_subtree_iff).mp (hPref.2.1 hvc)))
        · intro v hv hvr p hp
          rcases Finset.mem_insert.mp hv with hveq | hvc
          · exact absurd hveq hvr
          · by_cases hvc_eq : v = c
            · rw [hvc_eq] at hp
              have : p = r := Option.some.inj (hp.symm.trans hpc)
              exact this ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hPref.2.2 v hvc hvc_eq p hp)
      · intro i j hi hj hpij
        rcases i with _ | i'
        · exfalso
          simp only [List.getElem_cons_zero] at hpij
          rcases j with _ | j'
          · exact T.parent_ne_self r hpij
          · simp only [List.getElem_cons_succ] at hpij
            have h1 := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp
              (hPref.2.1 (List.mem_toFinset.mpr (List.getElem_mem (by simp at hj; wr_omega)))))
            have h2 := T.depth_eq_succ_of_parent hpij
            have h3 := T.depth_eq_succ_of_parent hpc
            wr_omega
        · rcases j with _ | j'
          · wr_omega
          · simp only [List.getElem_cons_succ] at hpij
            have := hTop i' j' (by simp at hi; wr_omega) (by simp at hj; wr_omega) hpij
            wr_omega
      · rw [hPfin, Finset.sum_insert hr_not_fin, hhr]
        have hsq : (T.height c + 1) * (T.height c + 1) =
            T.height c * T.height c + 2 * T.height c + 1 := by ring
        wr_omega
      · rw [happ_eq, List.toFinset_cons, hAppEq]
      · rw [happ_eq, hPfin, Finset.card_insert_of_notMem hr_not_fin]
        intro a ha
        rcases Finset.mem_insert.mp ha with har | ha'
        · subst har
          have hcardPc : Pc.toFinset.card = T.height c := by
            rw [List.toFinset_card_of_nodup hPnd, hPlen]
          exact ⟨(T.mem_subtree_iff).mpr (T.ancestor_of_parent hps_par), by wr_omega⟩
        · obtain ⟨hsub, hha⟩ := hAppP a ha'
          exact ⟨(T.mem_subtree_iff).mpr
              (T.ancestor_trans (T.ancestor_of_parent hpc) ((T.mem_subtree_iff).mp hsub)), by wr_omega⟩
      · rw [happ_eq]
        intro a ha b hb hne
        change Disjoint (T.subtree a) (T.subtree b)
        rcases Finset.mem_insert.mp ha with har | ha' <;>
        rcases Finset.mem_insert.mp hb with hbr | hb'
        · exact absurd (har.trans hbr.symm) hne
        · subst har
          have hb_subc : T.subtree b ⊆ T.subtree c := fun z hz =>
            (T.mem_subtree_iff).mpr (T.ancestor_trans ((T.mem_subtree_iff).mp (hAppP b hb').1)
              ((T.mem_subtree_iff).mp hz))
          exact hdisj_cs.symm.mono_right hb_subc
        · subst hbr
          have ha_subc : T.subtree a ⊆ T.subtree c := fun z hz =>
            (T.mem_subtree_iff).mpr (T.ancestor_trans ((T.mem_subtree_iff).mp (hAppP a ha').1)
              ((T.mem_subtree_iff).mp hz))
          exact hdisj_cs.mono_left ha_subc
        · exact hAppD ha' hb' hne
      · rw [happ_eq, hPfin, Finset.card_insert_of_notMem hr_not_fin]
        have hle := Finset.card_insert_le s (T.appendices Pc.toFinset)
        wr_omega
    by_cases hl : l < cap
    · by_cases hrC : rC < cap
      · obtain ⟨y, z, hyz, hyl, hzr, hch_eq⟩ := hch_r.2.2.2.1 hl hrC
        by_cases hcmp : T.height z ≤ T.height y
        · apply step_two y z hyz hch_eq hcmp
          unfold hiPathStep
          change (if l < cap then if rC < cap then
            if heightList.getD rC 0 ≤ heightList.getD l 0 then (l, some rC) else (rC, some l)
            else (l, none) else if rC < cap then (rC, none) else (cap, none)) = (nid y, some (nid z))
          rw [← hyl, ← hzr, hH y, hH z]
          simp only [hyl, hzr, hl, hrC, hcmp, ↓reduceIte]
        · have hcmp' : T.height y ≤ T.height z := by wr_omega
          apply step_two z y hyz.symm (by rw [hch_eq, Finset.pair_comm]) hcmp'
          unfold hiPathStep
          change (if l < cap then if rC < cap then
            if heightList.getD rC 0 ≤ heightList.getD l 0 then (l, some rC) else (rC, some l)
            else (l, none) else if rC < cap then (rC, none) else (cap, none)) = (nid z, some (nid y))
          rw [← hyl, ← hzr, hH y, hH z]
          simp only [hyl, hzr, hl, hrC, hcmp, ↓reduceIte]
      · have hr_eq : rC = cap := by wr_omega
        obtain ⟨y, hyl, hch_eq⟩ := hch_r.2.1 hl hr_eq
        apply step_one y hch_eq
        unfold hiPathStep
        change (if l < cap then if rC < cap then
          if heightList.getD rC 0 ≤ heightList.getD l 0 then (l, some rC) else (rC, some l)
          else (l, none) else if rC < cap then (rC, none) else (cap, none)) = (nid y, none)
        simp only [hl, hrC, hyl, ↓reduceIte]
    · have hl_eq : l = cap := by wr_omega
      by_cases hrC : rC < cap
      · obtain ⟨z, hzr, hch_eq⟩ := hch_r.2.2.1 hl_eq hrC
        apply step_one z hch_eq
        unfold hiPathStep
        change (if l < cap then if rC < cap then
          if heightList.getD rC 0 ≤ heightList.getD l 0 then (l, some rC) else (rC, some l)
          else (l, none) else if rC < cap then (rC, none) else (cap, none)) = (nid z, none)
        simp only [hl, hrC, hzr, ↓reduceIte]
      · have hr_eq : rC = cap := by wr_omega
        have hch_emp : T.children r = ∅ := hch_r.1 hl_eq hr_eq
        have hhr : T.height r = 1 := T.height_leaf hch_emp
        have hps : hiPathStep cap leftList rightList heightList (nid r) = (cap, none) := by
          unfold hiPathStep
          change (if l < cap then if rC < cap then
            if heightList.getD rC 0 ≤ heightList.getD l 0 then (l, some rC) else (rC, some l)
            else (l, none) else if rC < cap then (rC, none) else (cap, none)) = (cap, none)
          simp only [hl, hrC, ↓reduceIte]
        have hmod : hiLongestPathModel cap leftList rightList heightList (T.height r) (nid r) =
            ([nid r], []) := by
          rw [hhr]; dsimp only [hiLongestPathModel]
          simp only [hnid_lt r, ↓reduceIte, hps]
        have happ_emp : T.appendices ({r} : Finset (Fin m)) = ∅ := by
          ext a; simp only [RootedTree.mem_appendices_iff, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, not_exists]
          intro _ p hp hap; rw [hp] at hap
          have : a ∈ T.children r := (T.mem_children_iff).mpr hap
          rw [hch_emp] at this; exact Finset.notMem_empty a this
        refine ⟨[r], [], by rw [hmod]; rfl, by rw [hmod]; rfl, List.nodup_singleton r,
          List.nodup_nil, by simp [hhr], by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          exact ⟨Finset.mem_singleton_self r, Finset.singleton_subset_iff.mpr (T.self_mem_subtree r),
            fun v hv hne => absurd (Finset.mem_singleton.mp hv) hne⟩
        · intro i j hi hj hpij
          simp only [List.length_singleton] at hi hj
          have hi0 : i = 0 := by wr_omega
          have hj0 : j = 0 := by wr_omega
          subst hi0; subst hj0
          exact absurd hpij (T.parent_ne_self r)
        · simp [hhr]
        · simp [happ_emp]
        · simp [happ_emp]
        · simp [happ_emp]
        · simp [happ_emp]

end SinglePathCorrespondence

end MinorDecomp.Dyn
