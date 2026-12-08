module

public import MinorDecomp.Dyn.WramRefineGraftBridge3i
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 3b Semantic Bridge (Part 1): Tree Realization & Isomorphism

This file establishes the first half of the Phase 3b pure semantic bridge:
1. Flat `LTree` child/parent/uniqueness helpers (`RefGraftLTreeFlat.internal_children`,
   `RefGraftLTreeFlat.par_eq_expPar_eq_root`) and `LTree.map_map`.
2. Leaf-count prefix-sum bucket helpers (`refGraftLeafCountSum_succ`, `mono`, `exists_bucket`,
   `Ico_disjoint`).
3. `refGraft_phase3b_realize`: realizes the full `refGraftFinal` (`WramRefineGraftSpec`) on
   `RefGraftLocV G VG AT.toRootedTD Tpref X kNew` from the output of
   `refGraftBuildWeightedTreesModelU` (`Bridge3g`), producing `D_loc` and `RefGraftTDIso`
   together with all parent/bag lookup invariants consumed by `WramRefineGraftBridge3k`.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Flat `LTree` & Leaf-Count Interval Helpers -/

section RefGraftPhase3bHelpers

/-- Composition law for `LTree.map`. -/
public lemma LTree.map_map {α β γ : Type*} (g : β → γ) (f : α → β) :
    ∀ t : LTree α, (t.map f).map g = t.map (g ∘ f) := by
  intro t; induction t with
  | leaf a => rfl
  | unary u ih => simp only [LTree.map, ih]
  | binary l r ihl ihr => simp only [LTree.map, ihl, ihr]

/-- Structural child and parent invariants extracted from `RefGraftLTreeFlat`. -/
public lemma RefGraftLTreeFlat.internal_children {localCap : ℕ} {parL leftL rightL : List ℕ} :
    ∀ {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ},
      RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints →
      (root ∈ ints ∨ root ∈ t.leaves) ∧
      parL.getD root localCap = expPar ∧
      (∀ u ∈ ints,
        let l := leftL.getD u localCap
        let r := rightL.getD u localCap
        l < localCap ∧ r < localCap ∧ l ≠ r ∧
        parL.getD l localCap = u ∧ parL.getD r localCap = u ∧
        (l ∈ ints ∨ l ∈ t.leaves) ∧ (r ∈ ints ∨ r ∈ t.leaves) ∧
        (parL.getD u localCap = expPar ∨ parL.getD u localCap ∈ ints)) ∧
      (∀ v ∈ t.leaves, parL.getD v localCap = expPar ∨ parL.getD v localCap ∈ ints) := by
  intro t
  induction t with
  | leaf a =>
    intro root expPar ints h
    rcases h with ⟨rfl, _, rfl, hp⟩
    refine ⟨Or.inr (by simp [LTree.leaves]), hp, fun _ hu => absurd hu (Finset.notMem_empty _), ?_⟩
    intro v hv
    simp only [LTree.leaves, List.mem_singleton] at hv
    exact Or.inl (hv ▸ hp)
  | unary _ =>
    intro _ _ _ h; exact h.elim
  | binary lT rT ihl ihr =>
    intro root expPar ints h
    rcases h with ⟨rl, rr, intsL, intsR, _, hp, hl, hr, hne, _, _, _, rfl, hL, hR⟩
    obtain ⟨hrl_mem, hrl_p, hintL, hlvL⟩ := ihl hL
    obtain ⟨hrr_mem, hrr_p, hintR, hlvR⟩ := ihr hR
    have hmemL : ∀ x, (x ∈ intsL ∨ x ∈ lT.leaves) →
        x ∈ insert root (intsL ∪ intsR) ∨ x ∈ (LTree.binary lT rT).leaves := by
      intro x hx; rcases hx with h1 | h2
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
      · exact Or.inr (by simp [LTree.leaves, h2])
    have hmemR : ∀ x, (x ∈ intsR ∨ x ∈ rT.leaves) →
        x ∈ insert root (intsL ∪ intsR) ∨ x ∈ (LTree.binary lT rT).leaves := by
      intro x hx; rcases hx with h1 | h2
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1))
      · exact Or.inr (by simp [LTree.leaves, h2])
    have hlt_of_L : ∀ x, (x ∈ intsL ∨ x ∈ lT.leaves) → x < localCap := fun x hx =>
      hx.elim (hL.ints_lt x) (hL.leaves_lt x)
    have hlt_of_R : ∀ x, (x ∈ intsR ∨ x ∈ rT.leaves) → x < localCap := fun x hx =>
      hx.elim (hR.ints_lt x) (hR.leaves_lt x)
    refine ⟨Or.inl (Finset.mem_insert_self ..), hp, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · refine ⟨hl.symm ▸ hlt_of_L rl hrl_mem, hr.symm ▸ hlt_of_R rr hrr_mem,
          by rw [hl, hr]; exact hne, by rw [hl]; exact hrl_p, by rw [hr]; exact hrr_p,
          hl.symm ▸ hmemL rl hrl_mem, hr.symm ▸ hmemR rr hrr_mem, Or.inl hp⟩
      · rcases Finset.mem_union.mp hu' with huL | huR
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hintL u huL
          refine ⟨h1, h2, h3, h4, h5, hmemL _ h6, hmemL _ h7, Or.inr ?_⟩
          rcases h8 with heq | hm
          · exact heq.symm ▸ Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hintR u huR
          refine ⟨h1, h2, h3, h4, h5, hmemR _ h6, hmemR _ h7, Or.inr ?_⟩
          rcases h8 with heq | hm
          · exact heq.symm ▸ Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
    · intro v hv
      simp only [LTree.leaves, List.mem_append] at hv
      rcases hv with hvL | hvR
      · rcases hlvL v hvL with heq | hm
        · exact Or.inr (heq.symm ▸ Finset.mem_insert_self ..)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
      · rcases hlvR v hvR with heq | hm
        · exact Or.inr (heq.symm ▸ Finset.mem_insert_self ..)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))

/-- In `RefGraftLTreeFlat`, if `expPar ∉ ints`, then `root` is the unique element of
`ints ∪ t.leaves` whose parent in `parL` equals `expPar`. -/
public lemma RefGraftLTreeFlat.par_eq_expPar_eq_root {localCap : ℕ} {parL leftL rightL : List ℕ} :
    ∀ {t : LTree ℕ} {root expPar : ℕ} {ints : Finset ℕ},
      RefGraftLTreeFlat localCap parL leftL rightL t root expPar ints →
      expPar ∉ ints →
      ∀ v, (v ∈ ints ∨ v ∈ t.leaves) → parL.getD v localCap = expPar → v = root := by
  intro t
  induction t with
  | leaf a =>
    intro root expPar ints h _ v hv _
    rcases h with ⟨rfl, _, rfl, _⟩
    rcases hv with hI | hL
    · exact absurd hI (Finset.notMem_empty _)
    · simpa [LTree.leaves] using hL
  | unary _ => intro _ _ _ h; exact h.elim
  | binary lT rT _ _ =>
    intro root expPar ints h hexp v hv hpv
    rcases h with ⟨rl, rr, intsL, intsR, _, _, _, _, _, _, _, _, rfl, hL, hR⟩
    have hexp_ne_r : expPar ≠ root := fun he => hexp (he ▸ Finset.mem_insert_self ..)
    have hexp_notL : expPar ∉ intsL := fun hm => hexp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
    have hexp_notR : expPar ∉ intsR := fun hm => hexp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
    rcases hv with hI | hLv
    · rcases Finset.mem_insert.mp hI with rfl | hU
      · rfl
      · rcases Finset.mem_union.mp hU with h1 | h2
        · rcases (hL.internal_children).2.2.1 v h1 |>.2.2.2.2.2.2.2 with hEq | hIn
          · exact absurd (hpv.symm.trans hEq) hexp_ne_r
          · exact absurd (hpv ▸ hIn) hexp_notL
        · rcases (hR.internal_children).2.2.1 v h2 |>.2.2.2.2.2.2.2 with hEq | hIn
          · exact absurd (hpv.symm.trans hEq) hexp_ne_r
          · exact absurd (hpv ▸ hIn) hexp_notR
    · simp only [LTree.leaves, List.mem_append] at hLv
      rcases hLv with h1 | h2
      · rcases (hL.internal_children).2.2.2 v h1 with hEq | hIn
        · exact absurd (hpv.symm.trans hEq) hexp_ne_r
        · exact absurd (hpv ▸ hIn) hexp_notL
      · rcases (hR.internal_children).2.2.2 v h2 with hEq | hIn
        · exact absurd (hpv.symm.trans hEq) hexp_ne_r
        · exact absurd (hpv ▸ hIn) hexp_notR

/-- Step equation for `refGraftLeafCountSum`. -/
public lemma refGraftLeafCountSum_succ (leafCount : List ℕ) (m : ℕ) :
    refGraftLeafCountSum leafCount (m + 1) =
      refGraftLeafCountSum leafCount m + leafCount.getD m 0 := by
  unfold refGraftLeafCountSum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- Monotonicity of `refGraftLeafCountSum`. -/
public lemma refGraftLeafCountSum_mono (leafCount : List ℕ) {a b : ℕ} (h : a ≤ b) :
    refGraftLeafCountSum leafCount a ≤ refGraftLeafCountSum leafCount b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by wr_omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [refGraftLeafCountSum_succ]
      exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (Nat.le_add_right ..)

/-- Every `x < refGraftLeafCountSum leafCount m` falls into `[sum j, sum j + leafCount[j])`
for some `j < m`. -/
public lemma refGraftLeafCountSum_exists_bucket (leafCount : List ℕ) :
    ∀ m x, x < refGraftLeafCountSum leafCount m →
      ∃ j < m, refGraftLeafCountSum leafCount j ≤ x ∧
        x < refGraftLeafCountSum leafCount j + leafCount.getD j 0 := by
  intro m; induction m with
  | zero => intro x hx; simp [refGraftLeafCountSum] at hx
  | succ m ih =>
    intro x hx
    rw [refGraftLeafCountSum_succ] at hx
    by_cases hlt : x < refGraftLeafCountSum leafCount m
    · obtain ⟨j, hj, hlo, hhi⟩ := ih x hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hlt, hx⟩

/-- Per-leaf `Finset.Ico` intervals `[base + sum j, base + sum j + leafCount[j])` are pairwise
disjoint for distinct leaf indices `j₁ ≠ j₂`. -/
public lemma refGraftLeafCountSum_Ico_disjoint (leafCount : List ℕ) (base : ℕ)
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint
      (Finset.Ico (base + refGraftLeafCountSum leafCount j₁)
        (base + refGraftLeafCountSum leafCount j₁ + leafCount.getD j₁ 0))
      (Finset.Ico (base + refGraftLeafCountSum leafCount j₂)
        (base + refGraftLeafCountSum leafCount j₂ + leafCount.getD j₂ 0)) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [Finset.mem_Ico] at h1 h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm := refGraftLeafCountSum_mono leafCount (Nat.succ_le_of_lt hlt)
    rw [refGraftLeafCountSum_succ] at hm; wr_omega
  · have hm := refGraftLeafCountSum_mono leafCount (Nat.succ_le_of_lt hgt)
    rw [refGraftLeafCountSum_succ] at hm; wr_omega

end RefGraftPhase3bHelpers

/-! ## Section 2: Core Phase 3b Realization (`refGraft_phase3b_realize`) -/

section RefGraftPhase3bRealize

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Intermediate bundle produced by `refGraft_phase3b_realize` and consumed by
`WramRefineGraftBridge3k` to finish `hch_new`, `hbag_new`, and `hadh_blk`. -/
public structure RefGraftPhase3bCore {ms capIn capX : ℕ}
    (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (Tpref : Finset V) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} (X : Finset ℕ)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (n B BX cap nTot nBlk maxNodes S_base localCap : ℕ) (nid : V → ℕ) (blkL : List ℕ)
    (D_s : RootedTD (Fin ms))
    (inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (p2b : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes
      (expandSubBase inBL ms ms) S_base localCap nid blkL p1 cn)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (st0 st : RefGraftLeafBuildState) where
  D_loc : RootedTD (RefGraftLocV G VG AT.toRootedTD Tpref X (expandSubBase inBL ms ms + cn.nCN + p1.numComps))
  hst_pL : st.locPar.length = localCap
  hst_lL : st.locLeft.length = localCap
  hst_rL : st.locRight.length = localCap
  hst_blL : st.locBL.length = localCap
  hst_bfL : st.locBag.length = localCap * B
  hD_root : D_loc.tree.root = Sum.inl ⟨(expandedTD hIn hExp hmX_le).tree.root.1,
    lt_of_lt_of_le (expandedTD hIn hExp hmX_le).tree.root.2 (by wr_omega)⟩
  hiso : Nonempty (RefGraftTDIso D_loc
    (refGraftFinal hAT.1 hbin hpref hne hmin (expandedTD hIn hExp hmX_le) hbinX p3a.leafOf p3a.xsOf).toRootedTD)
  hD_bin : D_loc.tree.IsBinary
  hD_par_inl : ∀ u : Fin (expandSubBase inBL ms ms + cn.nCN + p1.numComps),
    D_loc.tree.parent (Sum.inl u) =
      if h : st.locPar.getD u.1 localCap < expandSubBase inBL ms ms + cn.nCN + p1.numComps then
        some (Sum.inl ⟨st.locPar.getD u.1 localCap, h⟩)
      else none
  hD_par_blk : ∀ (b : V) (hb : b ∈ blockages G VG AT.toRootedTD Tpref X) (bIdx : ℕ),
    bIdx < nBlk → blkL.getD bIdx 0 = nid b →
    D_loc.tree.parent (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) =
      if h : st.locPar.getD (S_base + bIdx) localCap < expandSubBase inBL ms ms + cn.nCN + p1.numComps then
        some (Sum.inl ⟨st.locPar.getD (S_base + bIdx) localCap, h⟩)
      else none
  hD_par_nonblk : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
    x.1 ∉ blockages G VG AT.toRootedTD Tpref X →
    ∃ q : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
      AT.tree.parent x.1 = some q.1 ∧ D_loc.tree.parent (Sum.inr x) = some (Sum.inr q)
  hD_bag_inl : ∀ u : Fin (expandSubBase inBL ms ms + cn.nCN + p1.numComps),
    D_loc.bag (Sum.inl u) = ((flatRow st.locBag B u.1).take (st.locBL.getD u.1 0)).toFinset
  hD_bag_inr : ∀ x : { x : V // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x },
    D_loc.bag (Sum.inr x) = AT.bag x.1
  hwt_done : ∀ (j : ℕ) (hj_lt : j < expandSubBase inBL ms ms) (hj : 0 < p3a.leafCount.getD j 0),
    let baseJ := st0.nextFree + refGraftLeafCountSum p3a.leafCount j
    let kJ := p3a.leafCount.getD j 0
    let uExtraJ := baseJ + (kJ - 1)
    let walkJ := refGraftLeafComps p3a.targetLeaf p1.numComps j
    let hneJ : walkJ ≠ [] := List.ne_nil_of_length_pos (by rw [← p3a.hgroup_cnt j hj_lt]; exact hj)
    let ltJ := (refGraftWeightedLTree (fun cid => p2b.unitWeight.getD cid 0) walkJ hneJ).map
      (fun cid => p2b.unitRoot.getD cid 0)
    ∃ rootJ < localCap,
      RefGraftLTreeFlat localCap st.locPar st.locLeft st.locRight ltJ rootJ uExtraJ (Finset.Ico baseJ uExtraJ) ∧
      st.locPar.getD uExtraJ localCap = j ∧
      st.locLeft.getD uExtraJ localCap = rootJ ∧
      st.locRight.getD uExtraJ localCap = localCap ∧
      st.locLeft.getD j localCap = uExtraJ ∧
      st.locRight.getD j localCap = localCap ∧
      (∀ u, baseJ ≤ u ∧ u < baseJ + kJ →
        st.locBL.getD u 0 = st0.locBL.getD j 0 ∧ flatRow st.locBag B u = flatRow st0.locBag B j)
  hwt_par_u : ∀ u < localCap,
    (∀ cid < p1.numComps, p3a.targetLeaf.getD cid 0 < expandSubBase inBL ms ms → u ≠ p2b.unitRoot.getD cid 0) →
    ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + p1.numComps) →
    st.locPar.getD u localCap = st0.locPar.getD u localCap
  hwt_lr_u : ∀ u < localCap,
    (∀ j < expandSubBase inBL ms ms, 0 < p3a.leafCount.getD j 0 → u ≠ j) →
    ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + p1.numComps) →
    st.locLeft.getD u localCap = st0.locLeft.getD u localCap ∧
    st.locRight.getD u localCap = st0.locRight.getD u localCap
  hwt_bag_u : ∀ u < localCap,
    ¬ (st0.nextFree ≤ u ∧ u < st0.nextFree + p1.numComps) →
    st.locBL.getD u 0 = st0.locBL.getD u 0 ∧ flatRow st.locBag B u = flatRow st0.locBag B u

/-- Realizes `refGraftFinal` on `RefGraftLocV` from `refGraftBuildWeightedTreesModelU` and
returns `RefGraftPhase3bCore`. -/
public lemma refGraft_phase3b_realize
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk maxNodes ms capIn capX S_base localCap : ℕ}
    {nid : V → ℕ} {blkL : List ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hnid_inj : Function.Injective nid)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_nd : (blkL.take nBlk).Nodup)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (cn : RefGraftCNOut G VG AT Tpref X n B cap nTot nBlk maxNodes nid blkL p1)
    (p2b : RefGraftPhase2bOut G VG AT Tpref X n B cap nTot nBlk maxNodes
      (expandSubBase inBL ms ms) S_base localCap nid blkL p1 cn)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (hS_base : expandSubBase inBL ms ms + cn.nCN + p1.numComps ≤ S_base)
    (hlocalCap : localCap = S_base + nBlk)
    {st0 : RefGraftLeafBuildState}
    (hst0_nf : st0.nextFree = expandSubBase inBL ms ms + cn.nCN)
    (hst0_bc : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bCount.length)
    (hst0_bo : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bOff.length)
    (hst0_bu : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bCur.length)
    (hst0_bi : p1.numComps ≤ st0.bItems.length)
    (hst0_br : LTree.ceilLog2 p1.numComps + 1 ≤ st0.bRoots.length)
    (hst0_pL : st0.locPar.length = localCap) (hst0_lL : st0.locLeft.length = localCap)
    (hst0_rL : st0.locRight.length = localCap) (hst0_blL : st0.locBL.length = localCap)
    (hst0_bfL : st0.locBag.length = localCap * B)
    (hst0_dx : ∀ u : Fin (expandSubBase inBL ms ms),
      let DX := expandedTD hIn hExp hmX_le
      (match DX.tree.parent u with
        | none => st0.locPar.getD u.1 localCap = localCap
        | some p => st0.locPar.getD u.1 localCap = p.1) ∧
      (st0.locLeft.getD u.1 localCap < localCap →
        ∃ c : Fin (expandSubBase inBL ms ms), c.1 = st0.locLeft.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (st0.locRight.getD u.1 localCap < localCap →
        ∃ c : Fin (expandSubBase inBL ms ms), c.1 = st0.locRight.getD u.1 localCap ∧ DX.tree.parent c = some u) ∧
      (st0.locLeft.getD u.1 localCap < localCap → st0.locRight.getD u.1 localCap < localCap →
        st0.locLeft.getD u.1 localCap ≠ st0.locRight.getD u.1 localCap) ∧
      (∀ c : Fin (expandSubBase inBL ms ms), DX.tree.parent c = some u →
        c.1 = st0.locLeft.getD u.1 localCap ∨ c.1 = st0.locRight.getD u.1 localCap) ∧
      st0.locLeft.getD u.1 localCap ≤ localCap ∧ st0.locRight.getD u.1 localCap ≤ localCap ∧
      st0.locBL.getD u.1 0 = (DX.bag u).card ∧ (DX.bag u).card ≤ B ∧
      flatRow st0.locBag B u.1 = encodeBagRow B (DX.bag u))
    (hst0_hi : ∀ u < localCap, expandSubBase inBL ms ms ≤ u →
      st0.locPar.getD u localCap = p2b.locPar.getD u localCap ∧
      st0.locLeft.getD u localCap = p2b.locLeft.getD u localCap ∧
      st0.locRight.getD u localCap = p2b.locRight.getD u localCap ∧
      st0.locBL.getD u 0 = p2b.locBL.getD u 0 ∧
      flatRow st0.locBag B u = flatRow p2b.locBag B u) :
    let mX := expandSubBase inBL ms ms
    let st := refGraftBuildWeightedTreesModelU B localCap
      p3a.leafHead p3a.leafCount p3a.leafNext p2b.unitWeight p2b.unitRoot mX st0
    Nonempty (RefGraftPhase3bCore G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk maxNodes S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 cn p2b p3a st0 st) := by
  let D := AT.toRootedTD
  let mX := expandSubBase inBL ms ms
  let DX := expandedTD hIn hExp hmX_le
  let kNew := mX + cn.nCN + p1.numComps
  have hmX_pos : 0 < mX := lt_of_le_of_lt (Nat.zero_le _) DX.tree.root.2
  have hkNew_le_S : kNew ≤ S_base := hS_base
  have hkNew_le_loc : kNew ≤ localCap := by wr_omega
  have htgt_lt : ∀ cid < p1.numComps, p3a.targetLeaf.getD cid 0 < mX := fun cid hcid => by
    rw [p3a.htgt_eq cid hcid]; exact (p3a.leafOf _).2
  have hsum_mX : refGraftLeafCountSum p3a.leafCount mX = p1.numComps :=
    refGraftLeafCountSum_eq_numComps htgt_lt p3a.hgroup_cnt
  have hcnt_le_num : ∀ ell < mX, p3a.leafCount.getD ell 0 ≤ p1.numComps := fun ell hell => by
    have h1 := refGraftLeafCountSum_mono p3a.leafCount (Nat.succ_le_of_lt hell)
    rw [refGraftLeafCountSum_succ] at h1; wr_omega
  have hceil_mono : ∀ a b, a ≤ b → LTree.ceilLog2 a ≤ LTree.ceilLog2 b := fun a b hab => by
    unfold LTree.ceilLog2
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · wr_omega
    · exact Nat.add_le_add_right (Nat.log_mono_right (by wr_omega)) 1
  have hleaf_empty : ∀ ell < mX, 0 < p3a.leafCount.getD ell 0 →
      st0.locLeft.getD ell localCap = localCap ∧ st0.locRight.getD ell localCap = localCap := by
    intro ell hell hpos
    have hB := p3a.hgroup_xsOf ell hell hpos
    have hch0 := (p3a.hleafOf_spec _ hB.1).1; rw [hB.2.1] at hch0
    have hdx := hst0_dx ⟨ell, hell⟩
    constructor
    · by_contra hneL
      obtain ⟨ch, _, hpar_ch⟩ := hdx.2.1 (lt_of_le_of_ne hdx.2.2.2.2.2.1 hneL)
      have : ch ∈ DX.tree.children ⟨ell, hell⟩ := (DX.tree.mem_children_iff).mpr hpar_ch
      rw [hch0] at this; exact Finset.notMem_empty _ this
    · by_contra hneR
      obtain ⟨ch, _, hpar_ch⟩ := hdx.2.2.1 (lt_of_le_of_ne hdx.2.2.2.2.2.2.1 hneR)
      have : ch ∈ DX.tree.children ⟨ell, hell⟩ := (DX.tree.mem_children_iff).mpr hpar_ch
      rw [hch0] at this; exact Finset.notMem_empty _ this
  have hbag_ell_pad : ∀ ell < mX,
      (flatRow st0.locBag B ell).drop (st0.locBL.getD ell 0) =
        List.replicate (B - st0.locBL.getD ell 0) 0 := by
    intro ell hell
    have hdx := hst0_dx ⟨ell, hell⟩
    rw [hdx.2.2.2.2.2.2.2.2.2, hdx.2.2.2.2.2.2.2.1]
    simp [encodeBagRow, Finset.length_sort]
  have hfresh_empty : ∀ u, st0.nextFree ≤ u ∧ u < st0.nextFree + p1.numComps →
      st0.locPar.getD u localCap = localCap ∧ st0.locLeft.getD u localCap = localCap ∧
      st0.locRight.getD u localCap = localCap ∧ st0.locBL.getD u 0 = 0 ∧
      flatRow st0.locBag B u = List.replicate B 0 := by
    intro u ⟨hlo, hhi⟩
    have hhi_eq := hst0_hi u (by wr_omega) (by wr_omega)
    have hp2 := p2b.hint_untouched u (by wr_omega) (by wr_omega)
    exact ⟨hhi_eq.1.trans hp2.1, hhi_eq.2.1.trans hp2.2.1, hhi_eq.2.2.1.trans hp2.2.2.1,
      hhi_eq.2.2.2.1.trans hp2.2.2.2.1, hhi_eq.2.2.2.2.trans hp2.2.2.2.2⟩
  have hroots_lt_and_disj : ∀ cid < p1.numComps,
      p2b.unitRoot.getD cid 0 < localCap ∧
      (p2b.unitRoot.getD cid 0 < mX + cn.nCN ∨ S_base ≤ p2b.unitRoot.getD cid 0) := by
    intro cid hcid
    rcases p1.hisUnb_bool cid hcid with hu | hb
    · obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid).mp hu
      have hr := (p2b.hroot_unb cid hcid C hC).1
      have he := cn.hchain_lt cid hcid (cn.compCount.getD cid 0 - 1) (by have := cn.hunb_pos cid hcid C hC; wr_omega)
      rw [hr]; exact ⟨by wr_omega, Or.inl (by wr_omega)⟩
    · obtain ⟨b, hb_eq, hbIdx, hbEq, _⟩ := (p1.hisUnb_zero_iff cid hcid).mp hb
      rw [(p2b.hroot_blk cid hcid b hb_eq _ hbIdx hbEq).1]; exact ⟨by wr_omega, Or.inr (by wr_omega)⟩
  have hroots_inj : ∀ c1 < p1.numComps, ∀ c2 < p1.numComps,
      p2b.unitRoot.getD c1 0 = p2b.unitRoot.getD c2 0 → c1 = c2 := by
    intro c1 h1 c2 h2 heq
    rcases p1.hisUnb_bool c1 h1 with hu1 | hb1 <;> rcases p1.hisUnb_bool c2 h2 with hu2 | hb2
    · obtain ⟨C1, hC1⟩ := (p1.hisUnb_iff c1 h1).mp hu1
      obtain ⟨C2, hC2⟩ := (p1.hisUnb_iff c2 h2).mp hu2
      rw [(p2b.hroot_unb c1 h1 C1 hC1).1, (p2b.hroot_unb c2 h2 C2 hC2).1] at heq
      have he_eq : refGraftChainAt cn.cnNext (cn.compHead.getD c1 0) (cn.compCount.getD c1 0 - 1) =
          refGraftChainAt cn.cnNext (cn.compHead.getD c2 0) (cn.compCount.getD c2 0 - 1) := by wr_omega
      have ho1 := cn.hchain_owner c1 h1 (cn.compCount.getD c1 0 - 1) (by have := cn.hunb_pos c1 h1 C1 hC1; wr_omega)
      have ho2 := cn.hchain_owner c2 h2 (cn.compCount.getD c2 0 - 1) (by have := cn.hunb_pos c2 h2 C2 hC2; wr_omega)
      rw [← ho1, he_eq, ho2]
    · obtain ⟨C1, hC1⟩ := (p1.hisUnb_iff c1 h1).mp hu1
      obtain ⟨b2, hb2_eq, hbIdx2, hbEq2, _⟩ := (p1.hisUnb_zero_iff c2 h2).mp hb2
      have he1 := cn.hchain_lt c1 h1 (cn.compCount.getD c1 0 - 1) (by have := cn.hunb_pos c1 h1 C1 hC1; wr_omega)
      rw [(p2b.hroot_unb c1 h1 C1 hC1).1, (p2b.hroot_blk c2 h2 b2 hb2_eq _ hbIdx2 hbEq2).1] at heq; wr_omega
    · obtain ⟨b1, hb1_eq, hbIdx1, hbEq1, _⟩ := (p1.hisUnb_zero_iff c1 h1).mp hb1
      obtain ⟨C2, hC2⟩ := (p1.hisUnb_iff c2 h2).mp hu2
      have he2 := cn.hchain_lt c2 h2 (cn.compCount.getD c2 0 - 1) (by have := cn.hunb_pos c2 h2 C2 hC2; wr_omega)
      rw [(p2b.hroot_blk c1 h1 b1 hb1_eq _ hbIdx1 hbEq1).1, (p2b.hroot_unb c2 h2 C2 hC2).1] at heq; wr_omega
    · obtain ⟨b1, hb1_eq, hbIdx1, hbEq1, _⟩ := (p1.hisUnb_zero_iff c1 h1).mp hb1
      obtain ⟨b2, hb2_eq, hbIdx2, hbEq2, _⟩ := (p1.hisUnb_zero_iff c2 h2).mp hb2
      rw [(p2b.hroot_blk c1 h1 b1 hb1_eq _ hbIdx1 hbEq1).1, (p2b.hroot_blk c2 h2 b2 hb2_eq _ hbIdx2 hbEq2).1] at heq
      have hi_eq : p1.blkOfCid.getD c1 0 = p1.blkOfCid.getD c2 0 := by wr_omega
      have hb_eq : b1 = b2 := hnid_inj (hbEq1.symm.trans (hi_eq ▸ hbEq2))
      have hU : (p1.eUnit ⟨c1, h1⟩).1 = (p1.eUnit ⟨c2, h2⟩).1 := by
        rw [hb1_eq, hb2_eq, hb_eq]
      exact congrArg Fin.val (p1.eUnit.injective (Subtype.ext hU))
  -- Apply `refGraftBuildWeightedTreesModelU_realizes` at `ell = mX` and generalize `st`
  have hwt := refGraftBuildWeightedTreesModelU_realizes
    (B := B) (mX := mX) (numComps := p1.numComps) (localCap := localCap)
    (targetLeaf := p3a.targetLeaf) (leafHead := p3a.leafHead) (leafCount := p3a.leafCount)
    (leafNext := p3a.leafNext) (unitWeight := p2b.unitWeight) (unitRoot := p2b.unitRoot)
    (st0 := st0) (by wr_omega)
    (fun ell hell _ => le_trans (Nat.add_le_add_right (hceil_mono _ _ (hcnt_le_num ell hell)) 1) hst0_bc)
    (fun ell hell _ => le_trans (Nat.add_le_add_right (hceil_mono _ _ (hcnt_le_num ell hell)) 1) hst0_bo)
    (fun ell hell _ => le_trans (Nat.add_le_add_right (hceil_mono _ _ (hcnt_le_num ell hell)) 1) hst0_bu)
    (fun ell hell _ => le_trans (hcnt_le_num ell hell) hst0_bi)
    (fun ell hell _ => le_trans (Nat.add_le_add_right (hceil_mono _ _ (hcnt_le_num ell hell)) 1) hst0_br)
    hst0_pL hst0_lL hst0_rL hst0_blL hst0_bfL htgt_lt p3a.hgroup_cnt p3a.hgroup_walk
    hleaf_empty (fun ell hell => by have hdx := hst0_dx ⟨ell, hell⟩; rw [hdx.2.2.2.2.2.2.2.1]; exact hdx.2.2.2.2.2.2.2.2.1)
    hbag_ell_pad hfresh_empty (by wr_omega)
    (fun cid hcid => (hroots_lt_and_disj cid hcid).1) hroots_inj
    (fun cid hcid h => by rcases (hroots_lt_and_disj cid hcid).2 with h1 | h2 <;> wr_omega)
    mX le_rfl
  dsimp only at hwt ⊢
  revert hwt
  generalize refGraftBuildWeightedTreesModelU B localCap
    p3a.leafHead p3a.leafCount p3a.leafNext p2b.unitWeight p2b.unitRoot mX st0 = st
  rintro ⟨_, _, _, _, _, _, hst_pL, hst_lL, hst_rL, hst_blL, hst_bfL,
    hwt_done, hwt_par_u, hwt_lr_u, hwt_bag_u⟩
  rw [hsum_mX] at hwt_par_u hwt_lr_u hwt_bag_u
  have hblk_idx_ex : ∀ b ∈ blockages G VG D Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b := fun b hb => by
    have hmem : nid b ∈ blkL.take nBlk := (hblkL_mem (nid b)).mpr ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hmem; obtain ⟨i, hi, heq⟩ := hmem
    rw [List.length_take] at hi
    refine ⟨i, by wr_omega, ?_⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at heq
  have hblk_idx_uniq : ∀ i1 < nBlk, ∀ i2 < nBlk, blkL.getD i1 0 = blkL.getD i2 0 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have hg1 : (blkL.take nBlk)[i1]'(by rw [List.length_take]; wr_omega) = blkL.getD i1 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    have hg2 : (blkL.take nBlk)[i2]'(by rw [List.length_take]; wr_omega) = blkL.getD i2 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (List.Nodup.getElem_inj_iff hblkL_nd).mp (hg1.trans (heq.trans hg2.symm))
  -- Define `parLoc` and `bagLoc` on `RefGraftLocV`
  let parLoc : RefGraftLocV G VG D Tpref X kNew → Option (RefGraftLocV G VG D Tpref X kNew) := fun v =>
    match v with
    | Sum.inl u =>
      if h : st.locPar.getD u.1 localCap < kNew then some (Sum.inl ⟨st.locPar.getD u.1 localCap, h⟩)
      else none
    | Sum.inr x =>
      if hxb : x.1 ∈ blockages G VG D Tpref X then
        let bIdx := (hblk_idx_ex x.1 hxb).choose
        if h : st.locPar.getD (S_base + bIdx) localCap < kNew then
          some (Sum.inl ⟨st.locPar.getD (S_base + bIdx) localCap, h⟩)
        else none
      else
        have hq := refGraft_kept_parent_spec x.2.choose_spec.2 (fun he => hxb (he ▸ x.2.choose_spec.1))
        some (Sum.inr ⟨hq.choose, x.2.choose, x.2.choose_spec.1, hq.choose_spec.2⟩)
  let bagLoc : RefGraftLocV G VG D Tpref X kNew → Finset ℕ := fun v =>
    match v with
    | Sum.inl u => ((flatRow st.locBag B u.1).take (st.locBL.getD u.1 0)).toFinset
    | Sum.inr x => AT.bag x.1
  have hparLoc_inl : ∀ u p : Fin kNew, st.locPar.getD u.1 localCap = p.1 →
      parLoc (Sum.inl u) = some (Sum.inl p) := fun u p hp => by
    dsimp only [parLoc]; rw [dite_eq_left (by rw [hp]; exact p.2)]; congr 2; exact Fin.ext hp
  have hparLoc_blk_eq : ∀ (b : V) (hb : b ∈ blockages G VG D Tpref X) (bIdx : ℕ) (hbIdx : bIdx < nBlk),
      blkL.getD bIdx 0 = nid b →
      parLoc (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) =
        if h : st.locPar.getD (S_base + bIdx) localCap < kNew then
          some (Sum.inl ⟨st.locPar.getD (S_base + bIdx) localCap, h⟩)
        else none := by
    intro b hb bIdx hbIdx hbEq
    dsimp only [parLoc]; rw [dite_eq_left hb]
    have hi_eq : (hblk_idx_ex b hb).choose = bIdx :=
      hblk_idx_uniq _ (hblk_idx_ex b hb).choose_spec.1 bIdx hbIdx
        ((hblk_idx_ex b hb).choose_spec.2.trans hbEq.symm)
    rw [hi_eq]
  have hparLoc_blk : ∀ (b : V) (hb : b ∈ blockages G VG D Tpref X) (bIdx : ℕ) (hbIdx : bIdx < nBlk),
      blkL.getD bIdx 0 = nid b → ∀ p : Fin kNew, st.locPar.getD (S_base + bIdx) localCap = p.1 →
      parLoc (Sum.inr ⟨b, b, hb, AT.tree.ancestor_refl b⟩) = some (Sum.inl p) := by
    intro b hb bIdx hbIdx hbEq p hp
    rw [hparLoc_blk_eq b hb bIdx hbIdx hbEq, dite_eq_left (by rw [hp]; exact p.2)]
    congr 2; exact Fin.ext hp
  have hparLoc_nonblk : ∀ x : { x : V // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x },
      x.1 ∉ blockages G VG D Tpref X →
      ∃ q : { x : V // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x },
        AT.tree.parent x.1 = some q.1 ∧ parLoc (Sum.inr x) = some (Sum.inr q) := by
    intro x hxb
    have hq := refGraft_kept_parent_spec x.2.choose_spec.2 (fun he => hxb (he ▸ x.2.choose_spec.1))
    refine ⟨⟨hq.choose, x.2.choose, x.2.choose_spec.1, hq.choose_spec.2⟩, hq.choose_spec.1, ?_⟩
    dsimp only [parLoc]; exact dite_eq_right hxb
  have hpar_dx_eq : ∀ u < mX, st.locPar.getD u localCap = st0.locPar.getD u localCap := fun u hu =>
    hwt_par_u u (by wr_omega) (fun cid hcid _ => by
      rcases p1.hisUnb_bool cid hcid with hu' | hb'
      · obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid).mp hu'
        rw [(p2b.hroot_unb cid hcid C hC).1]; wr_omega
      · obtain ⟨b, hb_eq, hbIdx, hbEq, _⟩ := (p1.hisUnb_zero_iff cid hcid).mp hb'
        rw [(p2b.hroot_blk cid hcid b hb_eq _ hbIdx hbEq).1]; wr_omega) (by wr_omega)
  have hpar_cn_eq : ∀ e < cn.nCN, (∀ cid < p1.numComps, mX + e ≠ p2b.unitRoot.getD cid 0) →
      st.locPar.getD (mX + e) localCap = p2b.locPar.getD (mX + e) localCap := fun e he hnr =>
    (hwt_par_u (mX + e) (by wr_omega) (fun cid hcid _ => hnr cid hcid) (by wr_omega)).trans
      (hst0_hi (mX + e) (by wr_omega) (by wr_omega)).1
  have hpar_blk_eq : ∀ bIdx < nBlk, (∀ cid < p1.numComps, S_base + bIdx ≠ p2b.unitRoot.getD cid 0) →
      st.locPar.getD (S_base + bIdx) localCap = p2b.locPar.getD (S_base + bIdx) localCap := fun bIdx hbIdx hnr =>
    (hwt_par_u (S_base + bIdx) (by wr_omega) (fun cid hcid _ => hnr cid hcid) (by wr_omega)).trans
      (hst0_hi (S_base + bIdx) (by wr_omega) (by wr_omega)).1
  have hbag_dx_eq : ∀ u : Fin mX, bagLoc (Sum.inl ⟨u.1, by wr_omega⟩) = DX.bag u := by
    intro u
    have hbu := hwt_bag_u u.1 (by wr_omega) (by wr_omega)
    have hdx := hst0_dx u
    dsimp only [bagLoc]
    rw [hbu.2, hdx.2.2.2.2.2.2.2.2.2, hbu.1, hdx.2.2.2.2.2.2.2.1]
    exact refGraft_encodeBagRow_take_toFinset
  have hbagLoc_cn : ∀ (cid : ℕ) (hcid : cid < p1.numComps) (C : Finset ℕ),
      (p1.eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
      ∀ k (hk : k < cn.compCount.getD cid 0),
        let e := refGraftChainAt cn.cnNext (cn.compHead.getD cid 0) k
        ∀ t : V, cn.cnNode.getD e 0 = nid t →
          bagLoc (Sum.inl ⟨mX + e, by have := cn.hchain_lt cid hcid k hk; wr_omega⟩) =
            compBag G VG AT.toRootedTD Tpref X C t := by
    intro cid hcid C hC k hk e t htn
    have he_lt := cn.hchain_lt cid hcid k hk
    have hbu := hwt_bag_u (mX + e) (by wr_omega) (by wr_omega)
    have hhi := hst0_hi (mX + e) (by wr_omega) (by wr_omega)
    have hnb := p2b.hnode_bag cid hcid C hC k hk t htn
    dsimp only [bagLoc]
    rw [hbu.2, hhi.2.2.2.2, hnb.2, hbu.1, hhi.2.2.2.1, hnb.1]
    exact refGraft_encodeBagRow_take_toFinset
  have hmX_cn_le : mX + cn.nCN ≤ kNew := Nat.le_add_right _ _
  have hunit_real := refGraft_unit_real hAT hbin hpref hne hmin hnid_inj hblkL_len hblkL_mem
    hmX_pos hkNew_le_S hlocalCap p1 cn p2b hmX_cn_le st.locPar
    hpar_cn_eq hpar_blk_eq hparLoc_inl hparLoc_blk hparLoc_nonblk hbagLoc_cn (fun _ => rfl)
  -- Graft realization per non-empty leaf
  let wUnit : RefGraftUnit V → ℕ := refGraftUnitHeight G VG D Tpref X
  let treeOf : Finset ℕ → BTree := fun B_set =>
    if h : p3a.xsOf B_set = [] then BTree.leaf B_set
    else BTree.unary B_set ((refGraftWeightedLTree wUnit (p3a.xsOf B_set) h).attachDirect B_set
      (refGraftUnitBTree hAT.1 hbin hpref hne hmin))
  let graft : Fin mX → Option BTree := fun u =>
    if h : ∃ B_set ∈ refGraftAllIfaces G VG D Tpref X, p3a.leafOf B_set = u then some (treeOf h.choose)
    else none
  let baseOf : Fin mX → ℕ := fun j => mX + cn.nCN + refGraftLeafCountSum p3a.leafCount j.1
  let kOf : Fin mX → ℕ := fun j => p3a.leafCount.getD j.1 0
  let uExtraOf : Fin mX → ℕ := fun j => baseOf j + (kOf j - 1)
  have hbase_end_le : ∀ j : Fin mX, baseOf j + kOf j ≤ kNew := fun j => by
    have h1 := refGraftLeafCountSum_mono p3a.leafCount (Nat.succ_le_of_lt j.2)
    rw [refGraftLeafCountSum_succ] at h1; dsimp only [baseOf, kOf, kNew]; wr_omega
  let gRoot : Fin mX → RefGraftLocV G VG D Tpref X kNew := fun j =>
    if h : 0 < kOf j then Sum.inl ⟨uExtraOf j, lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.sub_lt h Nat.zero_lt_one) (baseOf j)) (hbase_end_le j)⟩
    else Sum.inl ⟨0, by wr_omega⟩
  let gS : Fin mX → Finset (RefGraftLocV G VG D Tpref X kNew) := fun j =>
    if 0 < kOf j then
      (Finset.Ico (baseOf j) (baseOf j + kOf j)).attach.image
        (fun ⟨u, hu⟩ => Sum.inl ⟨u, lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (hbase_end_le j)⟩) ∪
      ((Finset.range p1.numComps).filter fun cid => p3a.targetLeaf.getD cid 0 = j.1).attach.biUnion
        (fun ⟨cid, hcid⟩ => refGraftUnitLocSet p1 cn hmX_cn_le cid (Finset.mem_range.mp (Finset.mem_filter.mp hcid).1))
    else ∅
  -- Helper: no element of `refGraftUnitLocSet ... cid` is `Sum.inl v` with `v < mX` or `v ≥ mX + cn.nCN`
  have hunitSet_inl_range : ∀ (cid : ℕ) (hcid : cid < p1.numComps) (v : Fin kNew),
      Sum.inl v ∈ refGraftUnitLocSet p1 cn hmX_cn_le cid hcid → mX ≤ v.1 ∧ v.1 < mX + cn.nCN := by
    intro cid hcid v hv
    dsimp only [refGraftUnitLocSet] at hv
    cases hU : (p1.eUnit ⟨cid, hcid⟩).1 with
    | unblocked C =>
      rw [hU] at hv
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv with ⟨⟨e, he⟩, hEq⟩ | hF
      · have he_lt := Finset.mem_range.mp (Finset.mem_filter.mp he).1
        have hve : mX + e = v.1 := congrArg Fin.val (Sum.inl.inj hEq)
        exact ⟨by wr_omega, by wr_omega⟩
      · exact False.elim hF
    | blocked b =>
      rw [hU] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hgraft_real : ∀ (j : Fin mX) (T : BTree), graft j = some T →
      0 < kOf j ∧
      RefGraftBTreeReal parLoc bagLoc T (gRoot j) (some (Sum.inl ⟨j.1, by wr_omega⟩)) (gS j) := by
    intro j T hgr
    dsimp only [graft] at hgr
    split_ifs at hgr with hex
    · cases hgr
      have hj_pos : 0 < kOf j := by
        by_contra h0; push Not at h0
        exact p3a.hgroup_zero j.1 j.2 (Nat.eq_zero_of_le_zero h0) hex.choose hex.choose_spec.1 hex.choose_spec.2
      refine ⟨hj_pos, ?_⟩
      have hB := p3a.hgroup_xsOf j.1 j.2 hj_pos
      have hB_eq : hex.choose = DX.bag j :=
        p3a.hleafOf_inj hex.choose hex.choose_spec.1 (DX.bag j) hB.1 (hex.choose_spec.2.trans hB.2.1.symm)
      rw [hB_eq]
      obtain ⟨rootJ, _, hflatJ, hp_uJ, _, _, _, _, hbagJ⟩ := hwt_done j.1 j.2 hj_pos
      wr_set walkJ := refGraftLeafComps p3a.targetLeaf p1.numComps j.1
      have hwalk_len : walkJ.length = kOf j := (p3a.hgroup_cnt j.1 j.2).symm
      have hneW : walkJ ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hneX : p3a.xsOf (DX.bag j) ≠ [] := by
        rw [hB.2.2]; intro h; exact hneW (by simpa using congrArg List.length h)
      let cidOfU : RefGraftUnit V → ℕ := fun u =>
        if h : u ∈ refGraftUnits G VG D Tpref X then (p1.eUnit.symm ⟨u, h⟩).1 else 0
      let uRootOfU : RefGraftUnit V → ℕ := fun u => p2b.unitRoot.getD (cidOfU u) 0
      have hcid_eUnit : ∀ cid (hcid : cid < p1.numComps), cidOfU (p1.eUnit ⟨cid, hcid⟩).1 = cid := by
        intro cid hcid; dsimp only [cidOfU]
        rw [dite_eq_left (p1.eUnit ⟨cid, hcid⟩).2]
        exact congrArg Fin.val (p1.eUnit.symm_apply_apply ⟨cid, hcid⟩)
      have hw_match : ∀ cid ∈ walkJ,
          wUnit (if h : cid < p1.numComps then (p1.eUnit ⟨cid, h⟩).1 else RefGraftUnit.unblocked ∅) =
            p2b.unitWeight.getD cid 0 := fun cid hcid => by
        have hlt := (refGraftLeafComps_mem_iff .. |>.mp hcid).1
        rw [dite_eq_left hlt]; exact (p2b.hweight_eq cid hlt).symm
      have hxs_map : p3a.xsOf (DX.bag j) =
          walkJ.map (fun cid => if h : cid < p1.numComps then (p1.eUnit ⟨cid, h⟩).1 else RefGraftUnit.unblocked ∅) := by
        rw [hB.2.2]
        have : ∀ (l : List ℕ) (hl : ∀ cid ∈ l, cid < p1.numComps),
            l.attach.map (fun ⟨cid, hm⟩ => (p1.eUnit ⟨cid, hl cid hm⟩).1) =
              l.map (fun cid => if h : cid < p1.numComps then (p1.eUnit ⟨cid, h⟩).1 else RefGraftUnit.unblocked ∅) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hl
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              dite_eq_left (hl x (List.mem_cons_self ..))]
            congr 1; exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        exact this walkJ (fun c hc => (refGraftLeafComps_mem_iff .. |>.mp hc).1)
      wr_set ltU := refGraftWeightedLTree wUnit (p3a.xsOf (DX.bag j)) hneX
      have hlt_map_eq : ltU.map uRootOfU =
          (refGraftWeightedLTree (fun cid => p2b.unitWeight.getD cid 0) walkJ hneW).map
            (fun cid => p2b.unitRoot.getD cid 0) := by
        have h1 : (refGraftWeightedLTree (fun cid => p2b.unitWeight.getD cid 0) walkJ hneW).map
            (fun cid => if h : cid < p1.numComps then (p1.eUnit ⟨cid, h⟩).1 else RefGraftUnit.unblocked ∅) = ltU := by
          rw [refGraftWeightedLTree_map _ wUnit _ walkJ hneW hw_match]
          dsimp only [ltU]; congr 1; exact hxs_map.symm
        rw [← h1, LTree.map_map]
        have hcongr : ∀ (T' : LTree ℕ), (∀ cid ∈ T'.leaves, cid < p1.numComps) →
            T'.map (uRootOfU ∘ fun cid => if h : cid < p1.numComps then (p1.eUnit ⟨cid, h⟩).1 else RefGraftUnit.unblocked ∅) =
              T'.map (fun cid => p2b.unitRoot.getD cid 0) := by
          intro T'; induction T' with
          | leaf c =>
            intro hc; have hlt := hc c (by simp [LTree.leaves])
            simp only [LTree.map, Function.comp_def, dite_eq_left hlt, uRootOfU, hcid_eUnit c hlt]
          | unary t ih => intro hc; simp only [LTree.map]; congr 1; exact ih hc
          | binary l r ihl ihr =>
            intro hc; simp only [LTree.map]; congr 1
            · exact ihl (fun c hm => hc c (by simp [LTree.leaves, hm]))
            · exact ihr (fun c hm => hc c (by simp [LTree.leaves, hm]))
        exact hcongr _ (fun cid hcid =>
          (refGraftLeafComps_mem_iff .. |>.mp (refGraftWeightedLTree_leaves_sub _ _ _ cid hcid)).1)
      have hposU : ∀ u ∈ p3a.xsOf (DX.bag j), 1 ≤ wUnit u := fun u _ => by
        cases u with
        | unblocked C => exact D.tree.one_le_height (homeBag G VG D Tpref X C)
        | blocked b => exact D.tree.one_le_height b
      obtain ⟨hltU_perm, hltU_nu, _, _⟩ := refGraftWeightedLTree_spec wUnit (p3a.xsOf (DX.bag j)) hneX hposU
      have hltU_nd : ltU.leaves.Nodup := hltU_perm.nodup_iff.mpr (p3a.hxsOf_nd (DX.bag j) hB.1)
      let ints0 := Finset.Ico (baseOf j) (uExtraOf j)
      have hints0_lt : ∀ u ∈ ints0, u < kNew := fun u hu =>
        lt_of_lt_of_le (lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (Nat.add_le_add_left (Nat.sub_le ..) _)) (hbase_end_le j)
      have huExtra_lt : uExtraOf j < kNew :=
        lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt hj_pos Nat.zero_lt_one) (baseOf j)) (hbase_end_le j)
      let nodeOf : ℕ → RefGraftLocV G VG D Tpref X kNew := fun u =>
        if h : u < kNew then Sum.inl ⟨u, h⟩ else Sum.inl ⟨0, lt_of_lt_of_le hmX_pos (le_trans (Nat.le_add_right ..) hmX_cn_le)⟩
      let leafNodeU : RefGraftUnit V → RefGraftLocV G VG D Tpref X kNew := fun u =>
        if h : u ∈ refGraftUnits G VG D Tpref X then
          refGraftUnitLocRoot p1 cn p2b hmX_cn_le (p1.eUnit.symm ⟨u, h⟩).1 (p1.eUnit.symm ⟨u, h⟩).2
        else Sum.inl ⟨0, lt_of_lt_of_le hmX_pos (le_trans (Nat.le_add_right ..) hmX_cn_le)⟩
      let leafSU : RefGraftUnit V → Finset (RefGraftLocV G VG D Tpref X kNew) := fun u =>
        if h : u ∈ refGraftUnits G VG D Tpref X then
          refGraftUnitLocSet p1 cn hmX_cn_le (p1.eUnit.symm ⟨u, h⟩).1 (p1.eUnit.symm ⟨u, h⟩).2
        else ∅
      have hflatU : RefGraftLTreeFlat localCap st.locPar st.locLeft st.locRight
          (ltU.map uRootOfU) rootJ (uExtraOf j) ints0 := by
        rw [hlt_map_eq]; dsimp only [ints0, uExtraOf, baseOf, kOf]; rw [← hst0_nf]; exact hflatJ
      have hbag_u_eq : ∀ u (hu : baseOf j ≤ u ∧ u < baseOf j + kOf j),
          bagLoc (Sum.inl ⟨u, lt_of_lt_of_le hu.2 (hbase_end_le j)⟩) = DX.bag j := by
        intro u hu
        have hb := hbagJ u (by rw [hst0_nf]; exact hu)
        have hdx := hst0_dx j
        dsimp only [bagLoc]
        rw [hb.2, hdx.2.2.2.2.2.2.2.2.2, hb.1, hdx.2.2.2.2.2.2.2.1]
        exact refGraft_encodeBagRow_take_toFinset
      have hreal_lt := RefGraftBTreeReal.of_LTreeFlat (par := parLoc) (bag := bagLoc)
        (pTop := uExtraOf j) (ints0 := ints0) (leaves0 := refGraftUnits G VG D Tpref X)
        (DX.bag j) (refGraftUnitBTree hAT.1 hbin hpref hne hmin) uRootOfU
        nodeOf leafNodeU leafSU
        (fun u1 h1 u2 h2 heq => by
          dsimp only [nodeOf] at heq
          rw [dite_eq_left (hints0_lt u1 h1), dite_eq_left (hints0_lt u2 h2)] at heq
          exact congrArg Fin.val (Sum.inl.inj heq))
        (fun u hu p hp hpar => by
          have hp_lt : p < kNew := hp.elim (hints0_lt p) (fun he => he ▸ huExtra_lt)
          dsimp only [nodeOf]; rw [dite_eq_left (hints0_lt u hu), dite_eq_left hp_lt]
          exact hparLoc_inl ⟨u, hints0_lt u hu⟩ ⟨p, hp_lt⟩ hpar)
        (fun u hu => by
          dsimp only [nodeOf]; rw [dite_eq_left (hints0_lt u hu)]
          have hI := Finset.mem_Ico.mp hu
          exact hbag_u_eq u ⟨hI.1, lt_of_lt_of_le hI.2 (Nat.add_le_add_left (Nat.sub_le ..) _)⟩)
        (fun u hu p hp hpar => by
          have hp_lt : p < kNew := hp.elim (hints0_lt p) (fun he => he ▸ huExtra_lt)
          dsimp only [nodeOf, leafNodeU, leafSU, uRootOfU, cidOfU] at hpar ⊢
          rw [dite_eq_left hu] at hpar
          rw [dite_eq_left hu, dite_eq_left hu, dite_eq_left hp_lt]
          have heq_u : (p1.eUnit (p1.eUnit.symm ⟨u, hu⟩)).1 = u := congrArg Subtype.val (p1.eUnit.apply_symm_apply ⟨u, hu⟩)
          have hr := hunit_real (p1.eUnit.symm ⟨u, hu⟩).1 (p1.eUnit.symm ⟨u, hu⟩).2 ⟨p, hp_lt⟩ hpar
          rw [heq_u] at hr; exact hr)
        (fun u hu v hv hmem => by
          dsimp only [nodeOf, leafSU] at hmem
          rw [dite_eq_left (hints0_lt v hv), dite_eq_left hu] at hmem
          have hv_ge : mX + cn.nCN ≤ v := le_trans (Nat.le_add_right ..) (Finset.mem_Ico.mp hv).1
          exact Nat.not_lt_of_ge hv_ge (hunitSet_inl_range _ _ _ hmem).2)
        (fun u1 hu1 u2 hu2 hne12 => by
          dsimp only [leafSU]; rw [dite_eq_left hu1, dite_eq_left hu2]
          exact refGraftUnitLocSet_disjoint hAT hpref hne hmin p1 cn hmX_cn_le
            (p1.eUnit.symm ⟨u1, hu1⟩).2 (p1.eUnit.symm ⟨u2, hu2⟩).2
            (fun heq => hne12 (congrArg Subtype.val (p1.eUnit.symm.injective (Fin.ext heq)))))
        ltU rootJ (uExtraOf j) ints0 hltU_nu hltU_nd
        (fun u hu => (Finset.mem_filter.mp ((p3a.hxsOf_mem (DX.bag j) hB.1 u).mp (hltU_perm.mem_iff.mp hu))).1)
        (fun _ hu => hu) (Or.inr rfl) hflatU
      clear hflatJ hflatU
      have huExtra_not_S : Sum.inl ⟨uExtraOf j, huExtra_lt⟩ ∉
          ints0.image nodeOf ∪ ltU.leaves.toFinset.biUnion leafSU := by
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
        rintro (⟨v, hv, heq⟩ | ⟨u, hu, hmem⟩)
        · dsimp only [nodeOf] at heq; rw [dite_eq_left (hints0_lt v hv)] at heq
          exact Nat.ne_of_lt (Finset.mem_Ico.mp hv).2 (congrArg Fin.val (Sum.inl.inj heq))
        · have hu_mem := (Finset.mem_filter.mp ((p3a.hxsOf_mem (DX.bag j) hB.1 u).mp
            (hltU_perm.mem_iff.mp (List.mem_toFinset.mp hu)))).1
          dsimp only [leafSU] at hmem; rw [dite_eq_left hu_mem] at hmem
          have huE_ge : mX + cn.nCN ≤ uExtraOf j := le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
          exact Nat.not_lt_of_ge huE_ge (hunitSet_inl_range _ _ _ hmem).2
      have hS_eq : insert (Sum.inl ⟨uExtraOf j, huExtra_lt⟩)
          (ints0.image nodeOf ∪ ltU.leaves.toFinset.biUnion leafSU) = gS j := by
        dsimp only [gS]; simp only [hj_pos, ↓reduceIte]
        ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
          Finset.mem_attach, List.mem_toFinset, true_and]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, hmem⟩)
          · left; exact ⟨⟨uExtraOf j, Finset.mem_Ico.mpr ⟨Nat.le_add_right ..,
              Nat.add_lt_add_left (Nat.sub_lt hj_pos Nat.zero_lt_one) _⟩⟩, rfl⟩
          · left; dsimp only [nodeOf]; rw [dite_eq_left (hints0_lt u hu)]
            have hI := Finset.mem_Ico.mp hu
            exact ⟨⟨u, Finset.mem_Ico.mpr ⟨hI.1, lt_of_lt_of_le hI.2 (Nat.add_le_add_left (Nat.sub_le ..) _)⟩⟩, rfl⟩
          · right
            have hu_inv := (p3a.hxsOf_mem (DX.bag j) hB.1 u).mp (hltU_perm.mem_iff.mp hu)
            have hu_mem := (Finset.mem_filter.mp hu_inv).1
            have hu_if := (Finset.mem_filter.mp hu_inv).2
            wr_set cid := (p1.eUnit.symm ⟨u, hu_mem⟩).1
            have hcid_lt : cid < p1.numComps := (p1.eUnit.symm ⟨u, hu_mem⟩).2
            have heq_u : (p1.eUnit ⟨cid, hcid_lt⟩).1 = u := congrArg Subtype.val (p1.eUnit.apply_symm_apply ⟨u, hu_mem⟩)
            have htgt_j : p3a.targetLeaf.getD cid 0 = j.1 := by rw [p3a.htgt_eq cid hcid_lt, heq_u, hu_if, hB.2.1]
            dsimp only [leafSU] at hmem; rw [dite_eq_left hu_mem] at hmem
            exact ⟨⟨cid, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcid_lt, htgt_j⟩⟩, hmem⟩
        · rintro (⟨⟨u, hu⟩, rfl⟩ | ⟨⟨cid, hcid⟩, hmem⟩)
          · have hI := Finset.mem_Ico.mp hu
            by_cases hue : u = uExtraOf j
            · left; exact congrArg Sum.inl (Fin.ext hue)
            · right; left; refine ⟨u, Finset.mem_Ico.mpr ⟨hI.1, ?_⟩, ?_⟩
              · have h1 : baseOf j + kOf j = (baseOf j + (kOf j - 1)).succ := by
                  rw [Nat.succ_eq_add_one, Nat.add_assoc (baseOf j), Nat.sub_add_cancel hj_pos]
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (h1 ▸ hI.2)) hue
              · dsimp only [nodeOf]; rw [dite_eq_left (lt_of_lt_of_le hI.2 (hbase_end_le j))]
          · right; right
            have hcid_f := Finset.mem_filter.mp hcid
            have hcid_lt := Finset.mem_range.mp hcid_f.1
            wr_set u := (p1.eUnit ⟨cid, hcid_lt⟩).1
            have hu_mem : u ∈ refGraftUnits G VG D Tpref X := (p1.eUnit ⟨cid, hcid_lt⟩).2
            have hu_if : refGraftUnitIface G VG D Tpref X u = DX.bag j :=
              p3a.hleafOf_inj _ (Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩) (DX.bag j) hB.1
                ((Fin.ext ((p3a.htgt_eq cid hcid_lt).symm.trans hcid_f.2)).trans hB.2.1.symm)
            refine ⟨u, hltU_perm.mem_iff.mpr ((p3a.hxsOf_mem (DX.bag j) hB.1 u).mpr
              (Finset.mem_filter.mpr ⟨hu_mem, hu_if⟩)), ?_⟩
            dsimp only [leafSU]; rw [dite_eq_left hu_mem]
            have hsym : p1.eUnit.symm ⟨u, hu_mem⟩ = ⟨cid, hcid_lt⟩ := p1.eUnit.symm_apply_apply ⟨cid, hcid_lt⟩
            simpa only [hsym] using hmem
      dsimp only [treeOf]; rw [dite_eq_right hneX]
      dsimp only [gRoot]; rw [dite_eq_left hj_pos, ← hS_eq]
      dsimp only [nodeOf] at hreal_lt; rw [dite_eq_left huExtra_lt] at hreal_lt
      exact RefGraftBTreeReal.unary (par := parLoc) (bag := bagLoc) (DX.bag j) _ (Sum.inl ⟨uExtraOf j, huExtra_lt⟩) _
        (some (Sum.inl ⟨j.1, lt_of_lt_of_le j.2 (le_trans (Nat.le_add_right ..) hmX_cn_le)⟩)) _
        (hparLoc_inl ⟨uExtraOf j, huExtra_lt⟩ ⟨j.1, lt_of_lt_of_le j.2 (le_trans (Nat.le_add_right ..) hmX_cn_le)⟩
          (by dsimp only [uExtraOf, baseOf, kOf]; rw [← hst0_nf]; exact hp_uJ))
        (hbag_u_eq (uExtraOf j) ⟨Nat.le_add_right .., Nat.add_lt_add_left (Nat.sub_lt hj_pos Nat.zero_lt_one) _⟩)
        huExtra_not_S hreal_lt
  -- Realize `refGraftFinal` on `DX`
  let fDX : Fin mX → RefGraftLocV G VG D Tpref X kNew := fun u => Sum.inl ⟨u.1, by wr_omega⟩
  have hreal_final := RefGraftBTreeReal.of_rootedTDToBTree (par := parLoc) (bag := bagLoc)
    DX hbinX graft fDX gRoot gS DX.tree.root
    (fun x _ y _ hxy => by dsimp only [fDX] at hxy; exact Fin.ext (Fin.mk.inj (Sum.inl.inj hxy)))
    (fun w _ => hbag_dx_eq w)
    (fun w _ pW _ hpw => by
      have hdx := (hst0_dx w).1; rw [hpw] at hdx
      exact hparLoc_inl ⟨w.1, by wr_omega⟩ ⟨pW.1, by wr_omega⟩ ((hpar_dx_eq w.1 w.2).trans hdx))
    (fun w _ _ T hgr => (hgraft_real w T hgr).2)
    (fun w _ hgr => by
      dsimp only [gS]; rw [ite_eq_right]; intro hpos
      have hB := p3a.hgroup_xsOf w.1 w.2 hpos
      rcases hgr with hne_ch | hgr_none
      · have hch0 := (p3a.hleafOf_spec _ hB.1).1; rw [hB.2.1] at hch0; exact hne_ch hch0
      · dsimp only [graft] at hgr_none
        rw [dite_eq_left ⟨DX.bag w, hB.1, hB.2.1⟩] at hgr_none; cases hgr_none)
    (fun w _ x _ hv => by
      dsimp only [gS] at hv; split_ifs at hv with hpos
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hv
        rcases hv with ⟨⟨y, hy⟩, _, hEq⟩ | ⟨⟨cid, hcid⟩, _, hmem⟩
        · dsimp only [fDX] at hEq
          have hy_ge : mX ≤ y := le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (Finset.mem_Ico.mp hy).1)
          have hy_eq : y = x.1 := Fin.mk.inj (Sum.inl.inj hEq)
          exact Nat.not_lt_of_ge hy_ge (hy_eq ▸ x.2)
        · dsimp only [fDX] at hmem
          exact Nat.not_lt_of_ge (hunitSet_inl_range _ _ _ hmem).1 x.2
      · exact Finset.notMem_empty _ hv)
    (fun u _ v _ huv => by
      dsimp only [gS]; split_ifs with hu hv
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hz1 hz2
        rcases hz1 with ⟨⟨x1, hx1⟩, _, rfl⟩ | ⟨⟨c1, hc1⟩, _, hm1⟩ <;>
          rcases hz2 with ⟨⟨x2, hx2⟩, _, hEq⟩ | ⟨⟨c2, hc2⟩, _, hm2⟩
        · have hx_eq : x2 = x1 := congrArg Fin.val (Sum.inl.inj hEq)
          exact Finset.disjoint_left.mp
            (refGraftLeafCountSum_Ico_disjoint p3a.leafCount (mX + cn.nCN) (fun h => huv (Fin.ext h)))
            hx1 (hx_eq ▸ hx2)
        · have hx1_ge : mX + cn.nCN ≤ x1 := le_trans (Nat.le_add_right ..) (Finset.mem_Ico.mp hx1).1
          exact Nat.not_lt_of_ge hx1_ge (hunitSet_inl_range _ _ _ hm2).2
        · have hx2_ge : mX + cn.nCN ≤ x2 := le_trans (Nat.le_add_right ..) (Finset.mem_Ico.mp hx2).1
          rw [← hEq] at hm1
          exact Nat.not_lt_of_ge hx2_ge (hunitSet_inl_range _ _ _ hm1).2
        · have hc1_f := Finset.mem_filter.mp hc1
          have hc2_f := Finset.mem_filter.mp hc2
          have hne_c : c1 ≠ c2 := fun he => huv (Fin.ext (hc1_f.2.symm.trans (he ▸ hc2_f.2)))
          exact Finset.disjoint_left.mp
            (refGraftUnitLocSet_disjoint hAT hpref hne hmin p1 cn hmX_cn_le
              (Finset.mem_range.mp hc1_f.1) (Finset.mem_range.mp hc2_f.1) hne_c) hm1 hm2
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _)
    DX.tree.root (DX.tree.self_mem_subtree _) none (by
      have hrp := (hst0_dx DX.tree.root).1; rw [DX.tree.parent_root] at hrp
      have hst_r : st.locPar.getD DX.tree.root.1 localCap = localCap :=
        (hpar_dx_eq DX.tree.root.1 DX.tree.root.2).trans hrp
      dsimp only [fDX, parLoc]; exact dite_eq_right (by rw [hst_r]; wr_omega))
  -- Cover `Finset.univ`
  have hS_univ : (DX.tree.subtree DX.tree.root).image fDX ∪
      (DX.tree.subtree DX.tree.root).biUnion gS = Finset.univ := by
    have hsub_u : DX.tree.subtree DX.tree.root = Finset.univ := by
      ext u; simp [DX.tree.mem_subtree_iff, DX.tree.root_ancestor]
    rw [hsub_u]; ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases v with
    | inl u =>
      by_cases hu1 : u.1 < mX
      · exact Or.inl ⟨⟨u.1, hu1⟩, rfl⟩
      · by_cases hu2 : u.1 < mX + cn.nCN
        · right
          wr_set e := u.1 - mX
          have he_lt : e < cn.nCN := by wr_omega
          wr_set cid := cn.ownerCid e
          have hcid_lt : cid < p1.numComps := (cn.howner_in_chain e he_lt).1
          have hcid_unb : p1.isUnb.getD cid 0 = 1 := by
            rcases p1.hisUnb_bool cid hcid_lt with hu | hb
            · exact hu
            · obtain ⟨_, k', hk', _⟩ := cn.howner_in_chain e he_lt
              obtain ⟨b, hb_eq, _, _, _⟩ := (p1.hisUnb_zero_iff cid hcid_lt).mp hb
              have h0 := cn.hblk_zero cid hcid_lt b hb_eq; dsimp only [cid] at h0; wr_omega
          obtain ⟨C, hC⟩ := (p1.hisUnb_iff cid hcid_lt).mp hcid_unb
          wr_set j : Fin mX := ⟨p3a.targetLeaf.getD cid 0, htgt_lt cid hcid_lt⟩
          have hj_pos : 0 < kOf j := by
            dsimp only [kOf]; rw [p3a.hgroup_cnt j.1 j.2]
            exact List.length_pos_iff_exists_mem.mpr ⟨cid, (refGraftLeafComps_mem_iff ..).mpr ⟨hcid_lt, rfl⟩⟩
          refine ⟨j, ?_⟩
          dsimp only [gS]; simp only [hj_pos, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]; right
          refine ⟨⟨cid, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcid_lt, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
          dsimp only [refGraftUnitLocSet]; rw [hC, Finset.mem_union, Finset.mem_image]; left
          refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
          congr 1; apply Fin.ext; dsimp only [e]; wr_omega
        · right
          have hlt_sum : u.1 - (mX + cn.nCN) < refGraftLeafCountSum p3a.leafCount mX := by
            rw [hsum_mX]; have := u.2; dsimp only [kNew] at this; wr_omega
          obtain ⟨j, hj_lt, hlo, hhi⟩ := refGraftLeafCountSum_exists_bucket p3a.leafCount mX _ hlt_sum
          have hj_pos : 0 < kOf ⟨j, hj_lt⟩ := by dsimp only [kOf]; wr_omega
          refine ⟨⟨j, hj_lt⟩, ?_⟩
          dsimp only [gS]; simp only [hj_pos, ↓reduceIte, Finset.mem_union, Finset.mem_image]; left
          refine ⟨⟨u.1, Finset.mem_Ico.mpr ⟨by dsimp only [baseOf]; wr_omega,
            by dsimp only [baseOf, kOf]; wr_omega⟩⟩, Finset.mem_attach _ _, rfl⟩
    | inr x =>
      right
      obtain ⟨b, hbB, hanc⟩ := x.2
      rcases refGraft_blockage_owner_unit hAT.1 hpref hne hmin hbB with ⟨C, hCu, hbA⟩ | hBu
      · wr_set cid := (p1.eUnit.symm ⟨RefGraftUnit.unblocked C, hCu⟩).1
        have hcid_lt : cid < p1.numComps := (p1.eUnit.symm ⟨RefGraftUnit.unblocked C, hCu⟩).2
        have hC : (p1.eUnit ⟨cid, hcid_lt⟩).1 = RefGraftUnit.unblocked C :=
          congrArg Subtype.val (p1.eUnit.apply_symm_apply ⟨RefGraftUnit.unblocked C, hCu⟩)
        wr_set j : Fin mX := ⟨p3a.targetLeaf.getD cid 0, htgt_lt cid hcid_lt⟩
        have hj_pos : 0 < kOf j := by
          dsimp only [kOf]; rw [p3a.hgroup_cnt j.1 j.2]
          exact List.length_pos_iff_exists_mem.mpr ⟨cid, (refGraftLeafComps_mem_iff ..).mpr ⟨hcid_lt, rfl⟩⟩
        refine ⟨j, ?_⟩
        dsimp only [gS]; simp only [hj_pos, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]; right
        refine ⟨⟨cid, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcid_lt, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only [refGraftUnitLocSet]; rw [hC, Finset.mem_union]; right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hbA, hanc⟩⟩
      · wr_set cid := (p1.eUnit.symm ⟨RefGraftUnit.blocked b, hBu⟩).1
        have hcid_lt : cid < p1.numComps := (p1.eUnit.symm ⟨RefGraftUnit.blocked b, hBu⟩).2
        have hb_eq : (p1.eUnit ⟨cid, hcid_lt⟩).1 = RefGraftUnit.blocked b :=
          congrArg Subtype.val (p1.eUnit.apply_symm_apply ⟨RefGraftUnit.blocked b, hBu⟩)
        wr_set j : Fin mX := ⟨p3a.targetLeaf.getD cid 0, htgt_lt cid hcid_lt⟩
        have hj_pos : 0 < kOf j := by
          dsimp only [kOf]; rw [p3a.hgroup_cnt j.1 j.2]
          exact List.length_pos_iff_exists_mem.mpr ⟨cid, (refGraftLeafComps_mem_iff ..).mpr ⟨hcid_lt, rfl⟩⟩
        refine ⟨j, ?_⟩
        dsimp only [gS]; simp only [hj_pos, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion]; right
        refine ⟨⟨cid, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcid_lt, rfl⟩⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only [refGraftUnitLocSet]; rw [hb_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩
  rw [hS_univ] at hreal_final
  obtain ⟨D_loc, hD_root, hD_par, hD_bag, hiso⟩ := hreal_final.toRootedTD_iso
  have hD_bin : D_loc.tree.IsBinary := by
    obtain ⟨e⟩ := hiso; exact (e.isBinary_iff).mpr (BTree.toRootedTree_isBinary _)
  exact ⟨{
    D_loc := D_loc
    hst_pL := hst_pL
    hst_lL := hst_lL
    hst_rL := hst_rL
    hst_blL := hst_blL
    hst_bfL := hst_bfL
    hD_root := hD_root
    hiso := hiso
    hD_bin := hD_bin
    hD_par_inl := fun u => by rw [hD_par]
    hD_par_blk := fun b hb bIdx hbIdx hbEq => by rw [hD_par]; exact hparLoc_blk_eq b hb bIdx hbIdx hbEq
    hD_par_nonblk := fun x hxb => by
      obtain ⟨q, hqp, hparq⟩ := hparLoc_nonblk x hxb
      exact ⟨q, hqp, by rw [hD_par]; exact hparq⟩
    hD_bag_inl := fun u => by rw [hD_bag]
    hD_bag_inr := fun x => by rw [hD_bag]
    hwt_done := hwt_done
    hwt_par_u := hwt_par_u
    hwt_lr_u := hwt_lr_u
    hwt_bag_u := hwt_bag_u
  }⟩

end RefGraftPhase3bRealize

end MinorDecomp.Dyn
