module

public import MinorDecomp.Dyn.WramDynOpsRebuild
public import MinorDecomp.Dyn.WramDynOpsPath
public import MinorDecomp.Dyn.DynMSO2Rep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Bridge and Shared-Bag Check for `dynAddEdge`

Provides the depth-free fast-path infrastructure for `dynAddEdge`:
* `dynSharedBag_iff_height`: characterizes `∃ t, u ∈ D.bag t ∧ v ∈ D.bag t` using cached `height`
  on `topNode u` and `topNode v` (without requiring exact depths).
* `dynAddEdgeTD`, `dynAddEdgeTD_isAnnotatedTD`, `dynRun_eq_off_path_addEdge`, and
  `dynAddEdgeFast_coreValid`: annotated-TD validity, off-path automaton run invariance, and
  `DynTDCoreValid` preservation after inserting edge `{u, v}` at the shared-bag `topEdgeNode` and
  rebuilding closure and witness states along its root path.
* `dynCheckSharedBagH`, `dynCheckSharedBagHSpec`, and `dynCheckSharedBagH_meets`: height-comparing
  shared-bag membership test in `O(B)` time using `clIdxOf`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Height-Based Shared-Bag Characterization and Fast-Path `AnnotatedTD` -/

section AddEdgeFastMath

/-- Height-selected candidate node among `topNode u` and `topNode v` (the one with strictly smaller
height, breaking ties to `topNode u`). -/
noncomputable def dynAddEdgeHNode {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) : V :=
  if D.tree.height (D.topNode hD hv) < D.tree.height (D.topNode hD hu)
  then D.topNode hD hv else D.topNode hD hu

/-- Two vertices `u, v ∈ VG` share a bag in `D` iff the height-deeper of `topNode u, topNode v`
contains the other vertex. -/
theorem dynSharedBag_iff_height {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) :
    (∃ t : V, u ∈ D.bag t ∧ v ∈ D.bag t) ↔
      (if D.tree.height (D.topNode hD hv) < D.tree.height (D.topNode hD hu)
       then u ∈ D.bag (D.topNode hD hv) else v ∈ D.bag (D.topNode hD hu)) := by
  wr_set tu := D.topNode hD hu
  wr_set tv := D.topNode hD hv
  have hu_tu : u ∈ D.bag tu := D.topNode_mem_bag hD hu
  have hv_tv : v ∈ D.bag tv := D.topNode_mem_bag hD hv
  constructor
  · rintro ⟨t, hut, hvt⟩
    have htu_t := D.topNode_ancestor_of_mem_bag hD hu hut
    have htv_t := D.topNode_ancestor_of_mem_bag hD hv hvt
    by_cases heq : tu = tv
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      exact hv_tv
    · rcases D.tree.ancestor_total htu_t htv_t with huv | hvu
      · have hlt : D.tree.height tv < D.tree.height tu :=
          dynHeight_lt_of_strict_ancestor D.tree huv heq
        simp only [hlt, ↓reduceIte]
        exact D.mem_bag_of_ancestor_of_mem_bag hD hu huv htv_t hut
      · have hlt : D.tree.height tu < D.tree.height tv :=
          dynHeight_lt_of_strict_ancestor D.tree hvu (Ne.symm heq)
        simp only [show ¬ D.tree.height tv < D.tree.height tu by wr_omega, ↓reduceIte]
        exact D.mem_bag_of_ancestor_of_mem_bag hD hv hvu htu_t hvt
  · intro h
    split_ifs at h with hlt
    · exact ⟨tv, h, hv_tv⟩
    · exact ⟨tu, hu_tu, h⟩

/-- Both `u` and `v` belong to `D.bag (dynAddEdgeHNode hD hu hv)` whenever they share a bag. -/
lemma dynAddEdgeHNode_mem_bag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG)
    (hsh : ∃ t : V, u ∈ D.bag t ∧ v ∈ D.bag t) :
    u ∈ D.bag (dynAddEdgeHNode hD hu hv) ∧ v ∈ D.bag (dynAddEdgeHNode hD hu hv) := by
  have hiff := (dynSharedBag_iff_height hD hu hv).mp hsh
  unfold dynAddEdgeHNode
  split_ifs at hiff ⊢
  · exact ⟨hiff, D.topNode_mem_bag hD hv⟩
  · exact ⟨D.topNode_mem_bag hD hu, hiff⟩

/-- The annotated tree decomposition after inserting edge `{u, v}` into a shared bag: identical
tree and bags, with `s(u, v)` inserted into the edge annotation of `x`. -/
noncomputable def dynAddEdgeTD {m : ℕ} (D : AnnotatedTD (Fin m)) (x : Fin m)
    (u v : ℕ) : AnnotatedTD (Fin m) where
  toRootedTD := D.toRootedTD
  edges := fun w => if w = x then insert s(u, v) (D.edges w) else D.edges w

/-- On a shared-bag edge insertion, `dynAddEdgeHNode hD hu hv` equals `topEdgeNode` in the
updated rooted TD for `s.addEdge hu hv hne`. -/
lemma dynAddEdgeHNode_eq_topEdgeNode {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hR : D.toRootedTD.IsRootedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (hne : u ≠ v)
    (hsh : ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t) :
    let hR' : D.toRootedTD.IsRootedTD (s.addEdge hu hv hne).adj (Finset.range s.n) :=
      ⟨hR.1, hR.2.1, fun a ha b hb hadj => by
        rcases Finset.mem_insert.mp hadj.2 with heq | hold
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsh
          · obtain ⟨t, h1, h2⟩ := hsh; exact ⟨t, h2, h1⟩
        · exact hR.2.2.1 a ha b hb ⟨hadj.1, hold⟩,
       hR.2.2.2⟩
    dynAddEdgeHNode hR (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) =
      D.toRootedTD.topEdgeNode hR' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) := by
  intro hR'
  have hadj' : (s.addEdge hu hv hne).adj.Adj u v := ⟨hne, Finset.mem_insert_self _ _⟩
  have htop_u : D.toRootedTD.topNode hR' (Finset.mem_range.mpr hu) =
      D.toRootedTD.topNode hR (Finset.mem_range.mpr hu) := by
    have h1 := D.toRootedTD.topNode_mem_bag hR (Finset.mem_range.mpr hu)
    have h2 := D.toRootedTD.topNode_mem_bag hR' (Finset.mem_range.mpr hu)
    exact D.tree.ancestor_antisymm
      (D.toRootedTD.topNode_ancestor_of_mem_bag hR' (Finset.mem_range.mpr hu) h1)
      (D.toRootedTD.topNode_ancestor_of_mem_bag hR (Finset.mem_range.mpr hu) h2)
  have htop_v : D.toRootedTD.topNode hR' (Finset.mem_range.mpr hv) =
      D.toRootedTD.topNode hR (Finset.mem_range.mpr hv) := by
    have h1 := D.toRootedTD.topNode_mem_bag hR (Finset.mem_range.mpr hv)
    have h2 := D.toRootedTD.topNode_mem_bag hR' (Finset.mem_range.mpr hv)
    exact D.tree.ancestor_antisymm
      (D.toRootedTD.topNode_ancestor_of_mem_bag hR' (Finset.mem_range.mpr hv) h1)
      (D.toRootedTD.topNode_ancestor_of_mem_bag hR (Finset.mem_range.mpr hv) h2)
  rw [dynTopEdgeNode_eq_of_height hR' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hadj',
    htop_u, htop_v]
  rfl

/-- `dynAddEdgeTD D x u v` (with `x = dynAddEdgeHNode hD.1 hu hv`) is a valid annotated tree
decomposition of `s.addEdge hu hv hne`. -/
theorem dynAddEdgeTD_isAnnotatedTD {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (hne : u ≠ v)
    (hsh : ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t) :
    let x := dynAddEdgeHNode hD.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
    (dynAddEdgeTD D x u v).IsAnnotatedTD (s.addEdge hu hv hne).adj (Finset.range s.n) := by
  intro x
  rcases hD with ⟨hR, hE⟩
  have hR' : (dynAddEdgeTD D x u v).toRootedTD.IsRootedTD (s.addEdge hu hv hne).adj (Finset.range s.n) := by
    refine ⟨hR.1, hR.2.1, fun a ha b hb hadj => ?_, hR.2.2.2⟩
    rcases Finset.mem_insert.mp hadj.2 with heq | hold
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsh
      · obtain ⟨t, h1, h2⟩ := hsh; exact ⟨t, h2, h1⟩
    · exact hR.2.2.1 a ha b hb ⟨hadj.1, hold⟩
  have hx_eq : x = D.toRootedTD.topEdgeNode hR' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) :=
    dynAddEdgeHNode_eq_topEdgeNode hR hu hv hne hsh
  have htop_congr : ∀ {a b : ℕ} (ha : a ∈ Finset.range s.n) (hb : b ∈ Finset.range s.n),
      D.toRootedTD.topEdgeNode hR' ha hb = D.toRootedTD.topEdgeNode hR ha hb := fun ha hb => by
    have hta : D.toRootedTD.topNode hR' ha = D.toRootedTD.topNode hR ha :=
      D.tree.ancestor_antisymm
        (D.toRootedTD.topNode_ancestor_of_mem_bag hR' ha (D.toRootedTD.topNode_mem_bag hR ha))
        (D.toRootedTD.topNode_ancestor_of_mem_bag hR ha (D.toRootedTD.topNode_mem_bag hR' ha))
    have htb : D.toRootedTD.topNode hR' hb = D.toRootedTD.topNode hR hb :=
      D.tree.ancestor_antisymm
        (D.toRootedTD.topNode_ancestor_of_mem_bag hR' hb (D.toRootedTD.topNode_mem_bag hR hb))
        (D.toRootedTD.topNode_ancestor_of_mem_bag hR hb (D.toRootedTD.topNode_mem_bag hR' hb))
    unfold RootedTD.topEdgeNode
    rw [hta, htb]
  refine ⟨hR', fun w e => ?_⟩
  simp only [dynAddEdgeTD]
  split_ifs with hwx
  · subst hwx
    rw [Finset.mem_insert, hE x e]
    constructor
    · rintro (rfl | ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩)
      · exact ⟨u, Finset.mem_range.mpr hu, v, Finset.mem_range.mpr hv,
          Finset.mem_range.mpr hu, Finset.mem_range.mpr hv,
          ⟨hne, Finset.mem_insert_self _ _⟩, rfl, hx_eq.symm⟩
      · exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_insert_of_mem hadj.2⟩, rfl,
          (htop_congr ha' hb').trans htop⟩
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      rcases Finset.mem_insert.mp hadj.2 with heq | hold
      · exact Or.inl heq
      · exact Or.inr ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, hold⟩, rfl,
          (htop_congr ha' hb').symm.trans htop⟩
  · rw [hE w e]
    constructor
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, Finset.mem_insert_of_mem hadj.2⟩, rfl,
        (htop_congr ha' hb').trans htop⟩
    · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop⟩
      rcases Finset.mem_insert.mp hadj.2 with heq | hold
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwx (htop.symm.trans hx_eq.symm)
        · have hsym : D.toRootedTD.topEdgeNode hR' hb' ha' =
              D.toRootedTD.topEdgeNode hR' ha' hb' := by
            have h1 := D.toRootedTD.topEdgeNode_spec hR' hb' ha' hadj.symm
            have h2 := D.toRootedTD.topEdgeNode_spec hR' ha' hb' hadj
            exact D.tree.ancestor_antisymm (h1.2 _ h2.1.2 h2.1.1) (h2.2 _ h1.1.2 h1.1.1)
          exact hwx (htop.symm.trans (hsym.symm.trans hx_eq.symm))
      · exact ⟨a, ha, b, hb, ha', hb', ⟨hadj.1, hold⟩, rfl,
          (htop_congr ha' hb').symm.trans htop⟩

/-- For `dynAddEdgeTD D x u v`, every node `w` not an ancestor of `x` keeps the exact same
canonical run for ANY symmetric `DetTDAutomaton` (covering both `closureAutomaton` and
`hornerWitnessAutomaton`). -/
theorem dynRun_eq_off_path_addEdge {numColors m ell : ℕ} {Q : Type*}
    {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin : D.tree.IsBinary)
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (hne : u ≠ v)
    (hsh : ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t)
    (A : DetTDAutomaton ell Q) (hsym : A.IsSymmetric) :
    let x := dynAddEdgeHNode hD.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
    let D' := dynAddEdgeTD D x u v
    let hD' := dynAddEdgeTD_isAnnotatedTD hD hu hv hne hsh
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let BG' : BoundariedGraph :=
      ⟨(s.addEdge hu hv hne).adj, Finset.range s.n, ∅, Finset.empty_subset _,
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    ∀ w : Fin m, ¬ D.tree.Ancestor w x →
      A.run hsym (BoundariedTD.ofAnnotatedTD D') (BG := BG') ⟨hD', Finset.empty_subset _, rfl⟩ hbin w =
      A.run hsym (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hD, Finset.empty_subset _, rfl⟩ hbin w := by
  intro x D' hD' BG BG' w hna
  let BT := BoundariedTD.ofAnnotatedTD D
  let BT' := BoundariedTD.ofAnnotatedTD D'
  have hBT : BT.IsBoundariedTD BG := ⟨hD, Finset.empty_subset _, rfl⟩
  have hBT' : BT'.IsBoundariedTD BG' := ⟨hD', Finset.empty_subset _, rfl⟩
  have hrun := A.run_isRun hsym BT hBT hbin
  have hrun' := A.run_isRun hsym BT' hBT' hbin
  induction hsz : D.tree.size w using Nat.strongRecOn generalizing w with
  | ind sz ih =>
    have hwx : w ≠ x := fun h => hna (h ▸ D.tree.ancestor_refl x)
    have hch_not_anc : ∀ c ∈ D.tree.children w, ¬ D.tree.Ancestor c x := fun c hc hcx =>
      hna (D.tree.ancestor_trans (D.tree.ancestor_of_parent ((D.tree.mem_children_iff).mp hc)) hcx)
    have hch_sz : ∀ c ∈ D.tree.children w, D.tree.size c < sz := fun c hc => by
      have h1 := D.tree.size_eq_one_add_sum_children w
      have h2 := Finset.single_le_sum (f := D.tree.size) (fun _ _ => Nat.zero_le _) hc
      wr_omega
    have hcard_le : (D.tree.children w).card ≤ 2 := hbin w
    rcases Nat.lt_or_eq_of_le hcard_le with hlt | hcard2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt0 | hcard1
      · have hch0 : D.tree.children w = ∅ := Finset.card_eq_zero.mp (by wr_omega)
        rw [hrun'.1 w hch0, hrun.1 w hch0]
        congr 1
        have hbg1 := leafBG_eq_inducedBG hBT' hch0
        have hbg2 := leafBG_eq_inducedBG hBT hch0
        rw [← hbg1, ← hbg2]
        simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynAddEdgeTD,
          hwx, ↓reduceIte]
      · obtain ⟨y, hch1⟩ := Finset.card_eq_one.mp hcard1
        have hy_mem : y ∈ D.tree.children w := by rw [hch1]; simp
        rw [hrun'.2.1 w y hch1, hrun.2.1 w y hch1,
          ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl]
        simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynAddEdgeTD,
          hwx, ↓reduceIte]
    · obtain ⟨y, z, hyz, hch2⟩ := Finset.card_eq_two.mp hcard2
      have hy_mem : y ∈ D.tree.children w := by rw [hch2]; simp
      have hz_mem : z ∈ D.tree.children w := by rw [hch2]; simp
      have ihy := ih (D.tree.size y) (hch_sz y hy_mem) y (hch_not_anc y hy_mem) rfl
      have ihz := ih (D.tree.size z) (hch_sz z hz_mem) z (hch_not_anc z hz_mem) rfl
      have hsame_tr : ∀ qy qz,
          A.trans (BT'.bag w) (BT'.bAdhesion w) (BT'.bAdhesion y) (BT'.bAdhesion z) (BT'.edges w) qy (some qz) =
          A.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion y) (BT.bAdhesion z) (BT.edges w) qy (some qz) :=
        fun qy qz => by
          simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynAddEdgeTD,
            hwx, ↓reduceIte]
      have hsame_tr2 : ∀ qz qy,
          A.trans (BT'.bag w) (BT'.bAdhesion w) (BT'.bAdhesion z) (BT'.bAdhesion y) (BT'.edges w) qz (some qy) =
          A.trans (BT.bag w) (BT.bAdhesion w) (BT.bAdhesion z) (BT.bAdhesion y) (BT.edges w) qz (some qy) :=
        fun qz qy => by
          simp only [BT', BT, BoundariedTD.ofAnnotatedTD, BoundariedTD.bAdhesion, D', dynAddEdgeTD,
            hwx, ↓reduceIte]
      rcases hrun'.2.2 w y z hyz hch2 with h1' | h2' <;>
      rcases hrun.2.2 w y z hyz hch2 with h1 | h2
      · rw [h1', h1, ihy, ihz, hsame_tr]
      · rw [h1', h2, ihy, ihz, hsame_tr, hsym]
      · rw [h2', h1, ihy, ihz, hsame_tr2, hsym]
      · rw [h2', h2, ihy, ihz, hsame_tr2]

/-- Assembles `DynTDCoreValid M k φ h a' (s.addEdge hu hv hne) D' nid` after the fast path of
`dynAddEdge` (inserting edge `{u, v}` at `x = dynAddEdgeHNode` and rebuilding closure and witness
automata along `dynNodePath D.tree x`). -/
theorem dynAddEdgeFast_coreValid {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (hne : u ≠ v)
    (hsh : ∃ t : Fin m, u ∈ D.bag t ∧ v ∈ D.bag t)
    {hL' sL' cL' clF' witF' : List ℕ}
    (hhl : hL'.length = h.cap) (hsl : sL'.length = h.cap) (hcl : cL'.length = h.cap)
    (hcll : clF'.length = h.cap * dynScl k)
    (hwitl : witF'.length = h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hstats : ∀ w : Fin m,
      hL'.getD (nid w) 0 = D.tree.height w ∧
      sL'.getD (nid w) 0 = D.tree.size w ∧
      cL'.getD (nid w) 0 = (D.component w).card)
    (hcl_st : ∀ w : Fin m,
      let x := dynAddEdgeHNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
      let D' := dynAddEdgeTD D x u v
      let hD' := dynAddEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt hne hsh
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D'.adhesion w)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨(s.addEdge hu hv_lt hne).adj, Finset.range s.n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ hv.isBin w)
        (flatRow clF' (dynScl k) (nid w)))
    (hwit_st : ∀ w : Fin m,
      let x := dynAddEdgeHNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
      let D' := dynAddEdgeTD D x u v
      let hD' := dynAddEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt hne hsh
      witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates (D'.adhesion w)
        ((hornerWitnessAutomaton (dynEllAut k) numColors (s.addEdge hu hv_lt hne).colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨(s.addEdge hu hv_lt hne).adj, Finset.range s.n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ hv.isBin w)
        (flatRow witF' (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid w))) :
    let x := dynAddEdgeHNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
    let D' := dynAddEdgeTD D x u v
    let edges' := flatSetRow a.edges (h.B * h.B) (nid x)
      (encodeClAdj h.B ⟨D.bag x, insert s(u, v) (D.edges x)⟩)
    let a' : DynTDArrays :=
      { a with edges := edges', height := hL', size := sL', cmp := cL',
               clState := clF', witState := witF' }
    DynTDCoreValid M k φ h a' (s.addEdge hu hv_lt hne) D' nid := by
  intro x D' edges' a'
  have hB : h.B = dynBagCap k := hv.params.2.2.2.2.1
  have hedges_len_old : a.edges.length = h.cap * (dynBagCap k * dynBagCap k) :=
    hv.clRep.wellSized.2.2.2.2.2.2.1
  have hedges_len : edges'.length = h.cap * (dynBagCap k * dynBagCap k) := by
    dsimp only [edges']; rw [hB]
    exact flatSetRow_length hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)
  have hedge_row : ∀ w : Fin m,
      flatRow edges' ((dynEllAut k + 1) * (dynEllAut k + 1)) (nid w) =
        encodeClAdj (dynEllAut k + 1) (bagFinGraph (D'.bag w) (D'.edges w)) := fun w => by
    have hD' := dynAddEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt hne hsh
    change flatRow edges' (dynBagCap k * dynBagCap k) (nid w) = _
    by_cases hwx : w = x
    · rw [hwx]
      dsimp only [edges']; rw [hB]
      rw [flatRow_flatSetRow_self hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)]
      rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD' x]
      simp [dynAddEdgeTD, x, dynBagCap]
    · dsimp only [edges']; rw [hB]
      rw [flatRow_flatSetRow_ne hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)
        (hv.clRep.nid_lt w) (fun heq => hwx (hv.clRep.nid_inj heq))]
      have hrow : flatRow a.edges (dynBagCap k * dynBagCap k) (nid w) =
          encodeClAdj (dynEllAut k + 1) (bagFinGraph (D.bag w) (D.edges w)) := hv.clRep.edgeMat_eq w
      simpa [D', dynAddEdgeTD, hwx] using hrow
  have hcl_ws : (a'.toClFlatTD k (s.addEdge hu hv_lt hne).n h).WellSized :=
    ⟨hv.clRep.wellSized.1, hv.clRep.wellSized.2.1, hv.clRep.wellSized.2.2.1,
     hv.clRep.wellSized.2.2.2.1, hv.clRep.wellSized.2.2.2.2.1, hv.clRep.wellSized.2.2.2.2.2.1,
     hedges_len, hhl, hsl, hcl, hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hcll⟩
  have hwit_ws : (a'.toWitFlatTD k (witnessDTA (dynEllAut k) numColors φ).numStates
      (s.addEdge hu hv_lt hne).n h).WellSized :=
    ⟨hv.witRep.wellSized.1, hv.witRep.wellSized.2.1, hv.witRep.wellSized.2.2.1,
     hv.witRep.wellSized.2.2.2.1, hv.witRep.wellSized.2.2.2.2.1, hv.witRep.wellSized.2.2.2.2.2.1,
     hedges_len, hhl, hsl, hcl, hv.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hwitl⟩
  refine ⟨hv.one_le_M, hv.params, hv.mLive_eq, hv.free_sum,
    dynAddEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt hne hsh, hv.isBin, hv.width_le,
    ⟨hcl_ws, hv.clRep.nid_lt, hv.clRep.nid_inj, hv.clRep.root_eq, hv.clRep.parent_eq,
     hv.clRep.children_eq, hv.clRep.bagLen_eq, hv.clRep.bag_eq, hedge_row,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.clRep.top_eq, hcl_st⟩,
    ⟨hwit_ws, hv.witRep.nid_lt, hv.witRep.nid_inj, hv.witRep.root_eq, hv.witRep.parent_eq,
     hv.witRep.children_eq, hv.witRep.bagLen_eq, hv.witRep.bag_eq, hedge_row,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.witRep.top_eq, hwit_st⟩,
    hv.dep_len, hv.free_len, hv.free_nodup, hv.free_lt, hv.free_partition, hv.retired_zero⟩

end AddEdgeFastMath

/-! ## Section 2: Height-Comparing Shared-Bag Test (`dynCheckSharedBagH`) -/

section CheckSharedBagH

/-- Checks whether vertices `u` and `v` share a bag by comparing cached heights of `top[u]` and
`top[v]` and searching the smaller-height bag with `idxOfP`. Returns `1` if shared, `0` otherwise. -/
wram_def dynCheckSharedBagH (idxOfP : ℕ) (pTop, pHeight, pBagLen, pBag, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  hu := mem[pHeight + tu]
  hv := mem[pHeight + tv]
  if hv < hu {
    lv := mem[pBagLen + tv]
    idx := idxOfP(pBag + tv * B, lv, u)
    if idx < lv {
      return 1
    } else {
      return 0
    }
  } else {
    lu := mem[pBagLen + tu]
    idx := idxOfP(pBag + tu * B, lu, v)
    if idx < lu {
      return 1
    } else {
      return 0
    }
  }
}

/-- Input bundle for `dynCheckSharedBagH`. -/
structure DynCheckSharedHIn where
  n : ℕ
  cap : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  topList : List ℕ
  hList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  bagU : Finset ℕ
  bagV : Finset ℕ

def dynCheckSharedBagHSpec (ws : ℕ) : Spec DynCheckSharedHIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ),
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      ⌜args = [pTop, pHeight, pBagLen, pBag, d.B, d.u, d.v] ∧
        1 ≤ d.B ∧ d.u < d.n ∧ d.v < d.n ∧
        d.topList.length = d.n ∧ d.hList.length = d.cap ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        tu < d.cap ∧ tv < d.cap ∧
        d.bagU.card ≤ d.B ∧ d.bagV.card ≤ d.B ∧
        d.blList.getD tu 0 = d.bagU.card ∧ d.blList.getD tv 0 = d.bagV.card ∧
        flatRow d.bagFlat d.B tu = encodeBagRow d.B d.bagU ∧
        flatRow d.bagFlat d.B tv = encodeBagRow d.B d.bagV ∧
        d.n + d.cap * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.hList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat
  post := fun d args o =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ),
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      let ans := if d.hList.getD tv 0 < d.hList.getD tu 0
                 then (if d.u ∈ d.bagV then 1 else 0)
                 else (if d.v ∈ d.bagU then 1 else 0)
      ⌜args = [pTop, pHeight, pBagLen, pBag, d.B, d.u, d.v] ∧ o = ans⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.hList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat

private lemma encodeBagRow_split_sorted {B : ℕ} {S : Finset ℕ} (_hcard : S.card ≤ B) (p : ℕ) :
    Assn.list p (encodeBagRow B S) =
      Assn.list p (S.sort (· ≤ ·)) * Assn.list (p + S.card) (List.replicate (B - S.card) 0) := by
  unfold encodeBagRow
  rw [Assn.list_append, Finset.length_sort]

set_option maxHeartbeats 600000 in
theorem dynCheckSharedBagH_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ} {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dynCheckSharedBagH idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((dynCheckSharedBagHSpec ws).withCost fun d _ => Tidx d.B + 100) := by
  sep_enter d with hB hu hv htoplen hlen hbllen hbaglen htu_cap htv_cap
    hcardU hcardV hblU hblV hbagU hbagV hws
  sep_words
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  have htu_get : d.topList[d.u]'(by wr_omega) = tu := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have htv_get : d.topList[d.v]'(by wr_omega) = tv := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hhu_get : d.hList[tu]'(by wr_omega) = d.hList.getD tu 0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hhv_get : d.hList[tv]'(by wr_omega) = d.hList.getD tv 0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hcap_pos : 0 < d.cap := by wr_omega
  have hB_lt : d.B ≤ d.cap * d.B := Nat.le_mul_of_pos_left _ hcap_pos
  have htuB_lt : tu * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right htu_cap (by wr_omega)
  have htvB_lt : tv * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right htv_cap (by wr_omega)
  have hpBag_end : pBag + d.cap * d.B ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos (by wr_omega)))
    rwa [hbaglen] at this
  sep_step -- tu
  have htu1 : tu_1 = tu := by rw [htu_1, htu_get]
  subst htu1
  sep_step -- tv
  have htv1 : tv_1 = tv := by rw [htv_1, htv_get]
  subst htv1
  sep_step -- hu
  have hhu1 : hu_1 = d.hList.getD tu 0 := by rw [hhu_1, hhu_get]
  subst hhu1
  sep_step -- hv
  have hhv1 : hv_1 = d.hList.getD tv 0 := by rw [hhv_1, hhv_get]
  subst hhv1
  sep_step -- if hv < hu
  · -- Branch hv < hu: search bagV for u
    have hblV_get : d.blList[tv]'(by wr_omega) = d.bagV.card := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblV
    sep_step -- lv
    wr_set vs := d.bagV.sort (· ≤ ·)
    have hvs_len : vs.length = d.bagV.card := Finset.length_sort _
    have hTidx_le : (Tidx vs.length : ℤ) ≤ Tidx d.B :=
      Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
    sep_apply (assn_flat_split_row pBag hbaglen htv_cap)
    sep_apply (show Assn.list (pBag + tv * d.B) (flatRow d.bagFlat d.B tv) =
        Assn.list (pBag + tv * d.B) vs *
        Assn.list (pBag + tv * d.B + d.bagV.card) (List.replicate (d.B - d.bagV.card) 0) by
      rw [hbagV, encodeBagRow_split_sorted hcardV])
    sep_step from (vs, d.u) -- idx := idxOfP(...)
    sep_apply (show Assn.list (pBag + tv * d.B) vs *
        Assn.list (pBag + tv * d.B + d.bagV.card) (List.replicate (d.B - d.bagV.card) 0) =
        Assn.list (pBag + tv * d.B) (flatRow d.bagFlat d.B tv) by
      rw [hbagV, encodeBagRow_split_sorted hcardV])
    sep_apply (assn_flat_split_row pBag hbaglen htv_cap).symm
    have hmem_iff : vs.idxOf d.u < d.bagV.card ↔ d.u ∈ d.bagV := by
      rw [← hvs_len, List.idxOf_lt_length_iff, Finset.mem_sort]
    sep_step -- if idx < lv
    · have huV : d.u ∈ d.bagV := hmem_iff.mp (by wr_omega)
      sep_step
      simp only [show d.hList.getD tv 0 < d.hList.getD tu 0 by wr_omega, ↓reduceIte, huV]
    · have huV : d.u ∉ d.bagV := fun h => by have := hmem_iff.mpr h; wr_omega
      sep_step
      simp only [show d.hList.getD tv 0 < d.hList.getD tu 0 by wr_omega, ↓reduceIte, huV]
  · -- Branch ¬ (hv < hu): search bagU for v
    have hblU_get : d.blList[tu]'(by wr_omega) = d.bagU.card := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblU
    sep_step -- lu
    wr_set us := d.bagU.sort (· ≤ ·)
    have hus_len : us.length = d.bagU.card := Finset.length_sort _
    have hTidx_le : (Tidx us.length : ℤ) ≤ Tidx d.B :=
      Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
    sep_apply (assn_flat_split_row pBag hbaglen htu_cap)
    sep_apply (show Assn.list (pBag + tu * d.B) (flatRow d.bagFlat d.B tu) =
        Assn.list (pBag + tu * d.B) us *
        Assn.list (pBag + tu * d.B + d.bagU.card) (List.replicate (d.B - d.bagU.card) 0) by
      rw [hbagU, encodeBagRow_split_sorted hcardU])
    sep_step from (us, d.v) -- idx := idxOfP(...)
    sep_apply (show Assn.list (pBag + tu * d.B) us *
        Assn.list (pBag + tu * d.B + d.bagU.card) (List.replicate (d.B - d.bagU.card) 0) =
        Assn.list (pBag + tu * d.B) (flatRow d.bagFlat d.B tu) by
      rw [hbagU, encodeBagRow_split_sorted hcardU])
    sep_apply (assn_flat_split_row pBag hbaglen htu_cap).symm
    have hmem_iff : us.idxOf d.v < d.bagU.card ↔ d.v ∈ d.bagU := by
      rw [← hus_len, List.idxOf_lt_length_iff, Finset.mem_sort]
    sep_step -- if idx < lu
    · have hvU : d.v ∈ d.bagU := hmem_iff.mp (by wr_omega)
      sep_step
      simp only [show ¬ (d.hList.getD tv 0 < d.hList.getD tu 0) by wr_omega, ↓reduceIte, hvU]
    · have hvU : d.v ∉ d.bagU := fun h => by have := hmem_iff.mpr h; wr_omega
      sep_step
      simp only [show ¬ (d.hList.getD tv 0 < d.hList.getD tu 0) by wr_omega, ↓reduceIte, hvU]

end CheckSharedBagH

end MinorDecomp.Dyn
