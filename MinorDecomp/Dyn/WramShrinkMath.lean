module

public import MinorDecomp.Dyn.WramDynLayout
public import MinorDecomp.Dyn.WramGraphExtract
public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridges for `dynShrink` (`[Dyn2023, §6 & Lemma 3.9]`)

Provides the pure combinatorial and representation lemmas needed by `WramShrinkProcs.lean` and
`WramShrinkDriver.lean`:

* **Graph extraction (`extractGraph_of_dynCoreValid`):** running `tdExtractGraph` over slots
  `0 .. cap - 1` of any `DynTDCoreValid` state produces a simple graph `G₀` with `G₀.n = s.n`,
  `G₀.adj = s.adj`, and (when `s.HasTreewidthAtMost k`) `¬ G₀.TreewidthGt k`, `G₀.m ≤ k * s.n`,
  and `leanBudget (C (k + 2)) C' G₀ ≤ M * (s.n + 1)`.
* **Shallow output annotation & thresholds (`annotatedOfRootedTD`, `shallow_height_lt_limit`):**
  annotates `D_out : RootedTD (Fin ms)` from `tdLeanToShallow` into `AT : AnnotatedTD (Fin ms)`
  with `AT.IsAnnotatedTD s.adj (Finset.range s.n)`, `WidthAtMost (leanDynWidth k)`,
  `ms < leanShrinkThreshLin M k s.n`, `2 * tdPotential (leanDynWidth k) D_out ≤ shrinkT`, and
  `D_out.tree.height D_out.tree.root < leanHeightLimitLin M k s.n`.
* **BFS ordering & flat-array restoration (`bfsOrder_valid`, `computeDepths_of_bfs`,
  `updateTopList_of_bfs`, `placeAllEdges_of_simple`):** proves that BFS from `root` on any
  binary `RootedTD (Fin ms)` visits every node once in top-down order (`topOrd`) and its reverse
  (`botOrd`) is a valid bottom-up order, restoring exact `dep`, `top`, `edgeMat`, `height`,
  `size`, `cmpsize`, closure states (`clAutExtraPre` via `lemma_A_4` + `candUniqOnClass_of_disjoint`),
  and witness states (`witExtraPre`), concluding `DynTDCoreValid`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Graph Extraction from `DynTDCoreValid` -/

section ShrinkExtractMath

lemma topEdgeNode_symm_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) :
    D.topEdgeNode hD hu hv = D.topEdgeNode hD hv hu := by
  have h1 := D.topEdgeNode_spec hD hu hv hadj
  have h2 := D.topEdgeNode_spec hD hv hu hadj.symm
  exact D.tree.ancestor_antisymm (h1.2 _ h2.1.2 h2.1.1) (h2.2 _ h1.1.2 h1.1.1)

/-- Extracting all edges across slots `0 .. cap - 1` of a `DynTDCoreValid` state recovers a
simple graph `G₀` with `G₀.n = s.n` and `G₀.adj = s.adj`. -/
theorem extractGraph_of_dynCoreValid {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) :
    let G0 : Graph := ⟨s.n, extractGraphEdges h.B a.bagLen a.bag a.edges h.cap⟩
    G0.n = s.n ∧ G0.IsSimple ∧ G0.adj = s.adj := by
  intro G0
  have hB_eq : h.B = dynEllAut k + 1 := hv.params.2.2.2.2.1
  have hrep := hv.clRep
  have hws := hrep.wellSized
  rcases hv.isAnn with ⟨hD, hEdgeSpec⟩
  -- For any slot `x < h.cap`: either `x = nid v` for unique `v` or `x` is retired (`bagLen = 0`).
  have hbag_empty : ∀ x < h.cap, (∀ v : Fin m, nid v ≠ x) →
      extractBagEdges h.B (flatRow a.bag h.B x) (flatRow a.edges (h.B * h.B) x)
        (a.bagLen.getD x 0) = [] := by
    intro x hx hret
    rw [(hv.retired_zero x hx hret).1]; rfl
  have hbag_live : ∀ v : Fin m,
      let H := bagFinGraph (D.bag v) (D.edges v)
      extractBagEdges h.B (flatRow a.bag h.B (nid v)) (flatRow a.edges (h.B * h.B) (nid v))
        (a.bagLen.getD (nid v) 0) =
      extractBagEdges h.B (encodeBagRow h.B H.verts) (encodeClAdj h.B H) H.verts.card := by
    intro v
    have hbl := hrep.bagLen_eq v
    have hbg := hrep.bag_eq v
    have hed := hrep.edgeMat_eq v
    dsimp only [DynTDArrays.toClFlatTD] at hbl hbg hed
    rw [hB_eq, hbl, hbg, hed]; rfl
  have hH_edges : ∀ v : Fin m, (bagFinGraph (D.bag v) (D.edges v)).edges = D.edges v := by
    intro v
    apply bagFinGraph_edges_eq
    intro e he
    obtain ⟨u, hu, w, hw, hu', hw', hadj, rfl, htop⟩ := (hEdgeSpec v e).mp he
    refine ⟨by simpa [Sym2.mk_isDiag_iff] using s.adj.ne_of_adj hadj, ?_⟩
    intro z hz
    rw [Sym2.mem_iff] at hz
    have hmem := (D.toRootedTD.topEdgeNode_spec hD hu' hw' hadj).1
    rw [htop] at hmem
    rcases hz with rfl | rfl
    · exact hmem.1
    · exact hmem.2
  have hH_card : ∀ v : Fin m, (bagFinGraph (D.bag v) (D.edges v)).verts.card ≤ h.B := by
    intro v
    rw [hB_eq]
    have hw := hv.width_le v
    change (D.bag v).card ≤ dynEllAut k + 1
    unfold dynEllAut; wr_omega
  -- Characterization of membership in `G0.edges`:
  have hmem_iff : ∀ p : ℕ × ℕ, p ∈ G0.edges ↔
      p.1 < p.2 ∧ p.1 < s.n ∧ p.2 < s.n ∧ s.adj.Adj p.1 p.2 := by
    intro p
    change p ∈ extractGraphEdges h.B a.bagLen a.bag a.edges h.cap ↔ _
    rw [mem_extractGraphEdges_iff]
    constructor
    · rintro ⟨x, hx, hp⟩
      by_cases hex : ∃ v : Fin m, nid v = x
      · rcases hex with ⟨v, rfl⟩
        rw [hbag_live v] at hp
        have hspec := extractBagEdges_canonical_spec
          (bagFinGraph_isCanonical (D.bag v) (D.edges v)) (hH_card v)
        obtain ⟨hlt, he⟩ := hspec.1 p hp
        rw [hH_edges v] at he
        obtain ⟨u, hu, w, hw, _, _, hadj, heq, _⟩ := (hEdgeSpec v s(p.1, p.2)).mp he
        have hsym := Sym2.eq_iff.mp heq
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hlt, Finset.mem_range.mp hu, Finset.mem_range.mp hw, hadj⟩
        · exact ⟨hlt, Finset.mem_range.mp hw, Finset.mem_range.mp hu, hadj.symm⟩
      · push Not at hex
        rw [hbag_empty x hx hex] at hp
        cases hp
    · rintro ⟨hlt, h1, h2, hadj⟩
      wr_set v := D.toRootedTD.topEdgeNode hD (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2)
      refine ⟨nid v, hrep.nid_lt v, ?_⟩
      rw [hbag_live v]
      have hspec := extractBagEdges_canonical_spec
        (bagFinGraph_isCanonical (D.bag v) (D.edges v)) (hH_card v)
      have he_mem : s(p.1, p.2) ∈ (bagFinGraph (D.bag v) (D.edges v)).edges := by
        rw [hH_edges v, hEdgeSpec v s(p.1, p.2)]
        exact ⟨p.1, Finset.mem_range.mpr h1, p.2, Finset.mem_range.mpr h2,
          Finset.mem_range.mpr h1, Finset.mem_range.mpr h2, hadj, rfl, rfl⟩
      exact hspec.2.1 p.1 p.2 hlt he_mem
  -- Pairwise distinctness of `s(p.1, p.2)` across all slots `0 .. k - 1`:
  have hnd : ∀ k' ≤ h.cap,
      ((extractGraphEdges h.B a.bagLen a.bag a.edges k').map fun p => s(p.1, p.2)).Nodup := by
    intro k' hk'
    induction k' with
    | zero => simp [extractGraphEdges]
    | succ x ih =>
      dsimp only [extractGraphEdges]
      rw [List.map_append, List.nodup_append]
      refine ⟨ih (by wr_omega), ?_, ?_⟩
      · by_cases hex : ∃ v : Fin m, nid v = x
        · rcases hex with ⟨v, rfl⟩
          rw [hbag_live v]
          exact (extractBagEdges_canonical_spec
            (bagFinGraph_isCanonical (D.bag v) (D.edges v)) (hH_card v)).2.2
        · push Not at hex
          rw [hbag_empty x (by wr_omega) hex]; simp
      · intro e1 he1 e2 he2 heq
        subst heq
        rw [List.mem_map] at he1 he2
        rcases he1 with ⟨p1, hp1, rfl⟩
        rcases he2 with ⟨p2, hp2, heq2⟩
        rw [mem_extractGraphEdges_iff] at hp1
        rcases hp1 with ⟨x1, hx1_lt, hp1⟩
        by_cases hex1 : ∃ v1 : Fin m, nid v1 = x1
        · rcases hex1 with ⟨v1, rfl⟩
          by_cases hex2 : ∃ v2 : Fin m, nid v2 = x
          · rcases hex2 with ⟨v2, rfl⟩
            rw [hbag_live v1] at hp1
            rw [hbag_live v2] at hp2
            have he1' := ((extractBagEdges_canonical_spec
              (bagFinGraph_isCanonical (D.bag v1) (D.edges v1)) (hH_card v1)).1 p1 hp1).2
            have he2' := ((extractBagEdges_canonical_spec
              (bagFinGraph_isCanonical (D.bag v2) (D.edges v2)) (hH_card v2)).1 p2 hp2).2
            rw [hH_edges v1] at he1'
            rw [hH_edges v2, heq2] at he2'
            obtain ⟨u1, _, w1, _, hu1, hw1, hadj1, h1eq, htop1⟩ := (hEdgeSpec v1 s(p1.1, p1.2)).mp he1'
            obtain ⟨u2, _, w2, _, hu2, hw2, _, h2eq, htop2⟩ := (hEdgeSpec v2 s(p1.1, p1.2)).mp he2'
            have hsym : s(u1, w1) = s(u2, w2) := h1eq.symm.trans h2eq
            have hv_eq : v1 = v2 := by
              rw [← htop1, ← htop2]
              rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact topEdgeNode_symm_of_adj hD hu1 hw1 hadj1
            subst hv_eq; wr_omega
          · push Not at hex2
            rw [hbag_empty x (by wr_omega) hex2] at hp2; cases hp2
        · push Not at hex1
          rw [hbag_empty x1 (by wr_omega) hex1] at hp1; cases hp1
  refine ⟨rfl, ⟨?_, ?_, hnd h.cap le_rfl⟩, ?_⟩
  · intro p hp
    have := (hmem_iff p).mp hp
    exact ⟨this.2.1, this.2.2.1⟩
  · intro p hp
    have := (hmem_iff p).mp hp
    wr_omega
  · ext u v
    constructor
    · rintro ⟨hne, p, hp, hcase⟩
      have hmp := (hmem_iff p).mp hp
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmp.2.2.2
      · exact hmp.2.2.2.symm
    · intro hadj
      have hne := s.adj.ne_of_adj hadj
      have hv_e := s.edges_valid s(u, v) hadj.2
      have hu_lt : u < s.n := hv_e.2 u (by simp)
      have hv_lt : v < s.n := hv_e.2 v (by simp)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨hne, (u, v), (hmem_iff (u, v)).mpr ⟨hlt, hu_lt, hv_lt, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne, (v, u), (hmem_iff (v, u)).mpr ⟨hgt, hv_lt, hu_lt, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Combined treewidth, edge-count, and linear `leanBudget` consequences for `G₀` extracted from
a `DynTDCoreValid` state when `s.HasTreewidthAtMost k`. -/
theorem extractGraph_tw_budget {numColors m M k : ℕ} {C : ℕ → ℕ} {C' : ℕ}
    {φ : MSO2Formula numColors} {h : DynHdr} {a : DynTDArrays}
    {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    (htw : s.HasTreewidthAtMost k)
    (hM : C (k + 2) + C' * (k + 1) ≤ M) :
    let G0 : Graph := ⟨s.n, extractGraphEdges h.B a.bagLen a.bag a.edges h.cap⟩
    G0.IsSimple ∧ G0.adj = s.adj ∧ ¬ G0.TreewidthGt k ∧
    G0.m ≤ k * s.n ∧ leanBudget (C (k + 2)) C' G0 ≤ M * (s.n + 1) := by
  intro G0
  obtain ⟨hn, hsimp, hadj⟩ := extractGraph_of_dynCoreValid hv
  have hntw : ¬ G0.TreewidthGt k :=
    (ColoredGraph.hasTreewidthAtMost_iff_not_treewidthGt (G := s) (G₀ := G0) hsimp.1 hn hadj k).mp htw
  have hm : G0.m ≤ k * s.n := by
    simpa [hn] using simple_graph_edges_le_tw_mul_n hsimp hntw
  have hbud : leanBudget (C (k + 2)) C' G0 ≤ M * (s.n + 1) := by
    have h1 := leanBudget_linear_of_simple_tw C C' hsimp hntw
    rw [hn] at h1
    exact le_trans h1 (Nat.mul_le_mul_right (s.n + 1) hM)
  exact ⟨hsimp, hadj, hntw, hm, hbud⟩

end ShrinkExtractMath

/-! ## Section 2: Annotating `D_out` and Height / Size Threshold Bounds -/

section ShrinkAnnotateMath

/-- Canonical `AnnotatedTD` obtained from a valid `RootedTD` `D` of `(G, Finset.range n)` by
assigning each edge `s(u, v)` of `G` on `Finset.range n` to `D.topEdgeNode hD hu hv`. -/
noncomputable def annotatedOfRootedTD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {n : ℕ} (D : RootedTD V) (hD : D.IsRootedTD G (Finset.range n)) :
    AnnotatedTD V where
  toRootedTD := D
  edges t :=
    ((Finset.range n ×ˢ Finset.range n).filter fun p =>
      G.Adj p.1 p.2 ∧
      ∃ (hu : p.1 ∈ Finset.range n) (hv : p.2 ∈ Finset.range n),
        D.topEdgeNode hD hu hv = t).image fun p => s(p.1, p.2)

lemma annotatedOfRootedTD_isAnnotatedTD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {n : ℕ} (D : RootedTD V) (hD : D.IsRootedTD G (Finset.range n)) :
    (annotatedOfRootedTD D hD).IsAnnotatedTD G (Finset.range n) := by
  refine ⟨hD, fun t e => ?_⟩
  simp only [annotatedOfRootedTD, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hadj, hu', hv', htop⟩, rfl⟩
    exact ⟨u, hu, v, hv, hu', hv', hadj, rfl, htop⟩
  · rintro ⟨u, hu, v, hv, hu', hv', hadj, rfl, htop⟩
    exact ⟨(u, v), ⟨⟨hu, hv⟩, hadj, hu', hv', htop⟩, rfl⟩

/-- The shallow height bound `24 * Nat.log 2 K_orig + 25` from `tdLeanToShallow` is strictly
below `leanHeightLimitLin M k n` whenever `K_orig ≤ M * (n + 1)` and `1 ≤ M`. -/
theorem shallow_height_lt_limit {M k n K_orig : ℕ}
    (_hM : 1 ≤ M) (hK : K_orig ≤ M * (n + 1)) :
    24 * Nat.log 2 K_orig + 25 < leanHeightLimitLin M k n := by
  wr_set N := leanShrinkThreshLin M k n
  wr_set c := leanHeightStepCLin M k n
  have hK_le_N : K_orig ≤ N := by
    have hg : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
    have h1 : M * (n + 1) ≤ 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by
      have ha : 1 ≤ 36 * gFun (leanDynWidth k) (leanDynWidth k + 1) := by wr_omega
      calc M * (n + 1) = 1 * (M * (n + 1)) := (one_mul _).symm
        _ ≤ (36 * gFun (leanDynWidth k) (leanDynWidth k + 1)) * (M * (n + 1)) :=
            Nat.mul_le_mul_right _ ha
        _ = 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1) * (n + 1) := by ring
    unfold N leanShrinkThreshLin; wr_omega
  have hlog : Nat.log 2 K_orig ≤ Nat.log 2 N := Nat.log_mono_right hK_le_N
  have hpot_ge : 100 ≤ leanRefinePotConst M k (leanSmallClosureC k) := by
    unfold leanRefinePotConst
    have hg : 1 ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) := gFun_pos _ _
    have h52 : 100 ≤ 52 * (leanDynWidth k + 4) := by unfold leanDynWidth; wr_omega
    calc 100 = 1 * 100 := (one_mul 100).symm
      _ ≤ gFun (leanDynWidth k) (leanDynWidth k + 1) *
            (14 * M * (2 ^ (leanDynWidth k + 2) + 1) * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) *
              ((48 * (Nat.log 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k)) + 2) + leanDynWidth k + 52) +
               (2 * (Nat.log 2 (2 * (leanDynWidth k + 3 + 2 * leanSmallClosureC k) + 2) + 4) + 6)) +
             (leanSmallClosureC k + leanDynWidth k + 3) ^ (2 * k + 2) *
              (48 * (Nat.log 2 (M * (leanDynWidth k + 3 + 2 * leanSmallClosureC k)) + 2) + leanDynWidth k + 52) +
             52 * (leanDynWidth k + 4)) :=
          Nat.mul_le_mul hg (by wr_omega)
  have hc_ge : 2000 * (Nat.log 2 N + 1) ≤ c := by
    refine le_trans ?_ (le_max_right 2 _)
    have h1 : 2000 ≤ 20 * leanRefinePotConst M k (leanSmallClosureC k) := by wr_omega
    exact Nat.mul_le_mul_right _ h1
  have hlim : c + 1 ≤ leanHeightLimitLin M k n := le_max_right _ _
  wr_omega

end ShrinkAnnotateMath

/-! ## Section 3: Pure BFS Queue Model on Binary `RootedTD (Fin ms)` -/

section ShrinkBfsMath

/-- One step of the BFS queue on `(leftList, rightList)` with sentinel `cap`: appends valid
children (`< cap`) of `q[head]` to `q`. -/
def bfsChildrenOf (cap : ℕ) (leftList rightList : List ℕ) (x : ℕ) : List ℕ :=
  (if leftList.getD x cap < cap then [leftList.getD x cap] else []) ++
  (if rightList.getD x cap < cap then [rightList.getD x cap] else [])

def bfsQueueStep (cap : ℕ) (leftList rightList : List ℕ) (q : List ℕ) (head : ℕ) : List ℕ :=
  q ++ bfsChildrenOf cap leftList rightList (q.getD head 0)

def bfsQueueRun (cap : ℕ) (leftList rightList : List ℕ) (root : ℕ) : ℕ → List ℕ
  | 0 => [root]
  | k + 1 => bfsQueueStep cap leftList rightList (bfsQueueRun cap leftList rightList root k) k

lemma bfsQueueRun_prefix (cap : ℕ) (leftList rightList : List ℕ) (root : ℕ) :
    ∀ k, ∃ suf, bfsQueueRun cap leftList rightList root (k + 1) =
      bfsQueueRun cap leftList rightList root k ++ suf :=
  fun k => ⟨bfsChildrenOf cap leftList rightList ((bfsQueueRun cap leftList rightList root k).getD k 0), rfl⟩

lemma bfsQueueRun_prefix_le (cap : ℕ) (leftList rightList : List ℕ) (root : ℕ) :
    ∀ a b, a ≤ b → ∃ suf, bfsQueueRun cap leftList rightList root b =
      bfsQueueRun cap leftList rightList root a ++ suf := by
  intro a b hab
  induction hab with
  | refl => exact ⟨[], by simp⟩
  | @step b _ ih =>
    rcases ih with ⟨s1, h1⟩
    rcases bfsQueueRun_prefix cap leftList rightList root b with ⟨s2, h2⟩
    exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩

lemma bfsQueueRun_length_mono (cap : ℕ) (leftList rightList : List ℕ) (root : ℕ) {a b : ℕ} (h : a ≤ b) :
    (bfsQueueRun cap leftList rightList root a).length ≤ (bfsQueueRun cap leftList rightList root b).length := by
  obtain ⟨suf, hs⟩ := bfsQueueRun_prefix_le cap leftList rightList root a b h
  rw [hs, List.length_append]; wr_omega

lemma bfsQueueRun_getD_stable (cap : ℕ) (leftList rightList : List ℕ) (root : ℕ) {a b i : ℕ}
    (hab : a ≤ b) (hi : i < (bfsQueueRun cap leftList rightList root a).length) :
    (bfsQueueRun cap leftList rightList root b).getD i 0 =
      (bfsQueueRun cap leftList rightList root a).getD i 0 := by
  obtain ⟨suf, hs⟩ := bfsQueueRun_prefix_le cap leftList rightList root a b hab
  rw [hs, List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
    List.getElem_append_left hi, ← List.getD_eq_getElem _ _ hi]

/-- Flat binary tree representation on `0 .. ms - 1` inside capacity `cap ≥ ms`. -/
structure FlatBinTree (ms cap : ℕ) (D : RootedTD (Fin ms))
    (parList leftList rightList : List ℕ) : Prop where
  ms_le : ms ≤ cap
  par_len : parList.length = cap
  left_len : leftList.length = cap
  right_len : rightList.length = cap
  par_eq : ∀ x : Fin ms, parList.getD x.1 cap =
    match D.tree.parent x with | none => cap | some p => p.1
  left_ok : ∀ x : Fin ms,
    leftList.getD x.1 cap = cap ∨
      ∃ h : leftList.getD x.1 cap < ms,
        D.tree.parent ⟨leftList.getD x.1 cap, h⟩ = some x ∧
        leftList.getD x.1 cap ≠ rightList.getD x.1 cap
  right_ok : ∀ x : Fin ms,
    rightList.getD x.1 cap = cap ∨
      ∃ h : rightList.getD x.1 cap < ms,
        D.tree.parent ⟨rightList.getD x.1 cap, h⟩ = some x
  children_cover : ∀ x y : Fin ms, D.tree.parent y = some x →
    leftList.getD x.1 cap = y.1 ∨ rightList.getD x.1 cap = y.1

lemma flatBinTree_bfsChildren_spec {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList : List ℕ} (ht : FlatBinTree ms cap D parList leftList rightList)
    (x : Fin ms) :
    (bfsChildrenOf cap leftList rightList x.1).Nodup ∧
    (∀ y ∈ bfsChildrenOf cap leftList rightList x.1, ∃ h : y < ms, D.tree.parent ⟨y, h⟩ = some x) ∧
    (∀ y : Fin ms, D.tree.parent y = some x → y.1 ∈ bfsChildrenOf cap leftList rightList x.1) := by
  have hms := ht.ms_le
  have hl := ht.left_ok x
  have hr := ht.right_ok x
  refine ⟨?_, ?_, ?_⟩
  · unfold bfsChildrenOf
    rcases hl with hl | ⟨hl_lt, _, hne⟩ <;> rcases hr with hr | ⟨hr_lt, _⟩
    · rw [hl, hr]; simp
    · rw [hl, show (if rightList.getD x.1 cap < cap then [rightList.getD x.1 cap] else []) =
        [rightList.getD x.1 cap] by simp only [show rightList.getD x.1 cap < cap by wr_omega, ↓reduceIte]]; simp
    · rw [hr, show (if leftList.getD x.1 cap < cap then [leftList.getD x.1 cap] else []) =
        [leftList.getD x.1 cap] by simp only [show leftList.getD x.1 cap < cap by wr_omega, ↓reduceIte]]; simp
    · rw [show (if leftList.getD x.1 cap < cap then [leftList.getD x.1 cap] else []) =
          [leftList.getD x.1 cap] by simp only [show leftList.getD x.1 cap < cap by wr_omega, ↓reduceIte],
        show (if rightList.getD x.1 cap < cap then [rightList.getD x.1 cap] else []) =
          [rightList.getD x.1 cap] by simp only [show rightList.getD x.1 cap < cap by wr_omega, ↓reduceIte]]
      simpa using hne
  · intro y hy
    unfold bfsChildrenOf at hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · split_ifs at hy with hlc
      · rw [List.mem_singleton] at hy; subst hy
        rcases hl with h1 | ⟨h1, h2, _⟩
        · wr_omega
        · exact ⟨h1, h2⟩
      · cases hy
    · split_ifs at hy with hrc
      · rw [List.mem_singleton] at hy; subst hy
        rcases hr with h1 | ⟨h1, h2⟩
        · wr_omega
        · exact ⟨h1, h2⟩
      · cases hy
  · intro y hy
    unfold bfsChildrenOf
    rcases ht.children_cover x y hy with h1 | h2
    · rw [List.mem_append]; left
      rw [h1, show (if y.1 < cap then [y.1] else []) = [y.1] by simp only [show y.1 < cap by wr_omega, ↓reduceIte]]
      exact List.mem_singleton.mpr rfl
    · rw [List.mem_append]; right
      rw [h2, show (if y.1 < cap then [y.1] else []) = [y.1] by simp only [show y.1 < cap by wr_omega, ↓reduceIte]]
      exact List.mem_singleton.mpr rfl

/-- Core BFS correctness theorem on `FlatBinTree`: after `k ≤ ms` queue steps starting from
`[D.tree.root.1]`, the queue is `Nodup`, contains only nodes `< ms`, has length `≥ min (k + 1) ms`
(so at step `k < ms`, `k < q.length`, and at step `ms`, `q.length = ms`), and visits every node
strictly after its parent. -/
theorem bfsQueueRun_correct {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList) :
    let q := bfsQueueRun cap leftList rightList D.tree.root.1 ms
    (∀ k ≤ ms, (bfsQueueRun cap leftList rightList D.tree.root.1 k).Nodup ∧
      (∀ y ∈ bfsQueueRun cap leftList rightList D.tree.root.1 k, y < ms)) ∧
    (∀ k < ms, k < (bfsQueueRun cap leftList rightList D.tree.root.1 k).length) ∧
    q.length = ms ∧ q.Nodup ∧ (∀ x : Fin ms, x.1 ∈ q) ∧
    (∀ i (hi : i < q.length) (hx : q[i]'hi < ms) (p : Fin ms),
      D.tree.parent ⟨q[i]'hi, hx⟩ = some p →
      ∃ j < i, q.getD j 0 = p.1) := by
  have hstep : ∀ k,
      (∀ j < k, j < (bfsQueueRun cap leftList rightList D.tree.root.1 j).length) →
      let qk := bfsQueueRun cap leftList rightList D.tree.root.1 k
      qk.Nodup ∧
      (∀ y ∈ qk, y < ms) ∧
      (∀ i (hi : i < qk.length),
        (i = 0 ∧ qk[i]'hi = D.tree.root.1) ∨
        ∃ j < k, j < i ∧ ∃ (hx : qk[i]'hi < ms) (hp : qk.getD j 0 < ms),
          D.tree.parent ⟨qk[i]'hi, hx⟩ = some ⟨qk.getD j 0, hp⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [bfsQueueRun], fun y hy => by
        simp [bfsQueueRun] at hy; subst hy; exact D.tree.root.isLt, ?_⟩
      intro i hi
      simp [bfsQueueRun] at hi
      subst hi; left; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hlt
      obtain ⟨hnd, hmem_lt, hpar_idx⟩ := ih (fun j hj => hlt j (by wr_omega))
      wr_set qk := bfsQueueRun cap leftList rightList D.tree.root.1 k
      have hk_len : k < qk.length := hlt k (Nat.lt_succ_self k)
      wr_set x := qk[k]'hk_len
      have hx_get : qk.getD k 0 = x := List.getD_eq_getElem _ _ hk_len
      have hx_lt : x < ms := hmem_lt x (List.getElem_mem hk_len)
      obtain ⟨hch_nd, hch_par, _⟩ := flatBinTree_bfsChildren_spec ht ⟨x, hx_lt⟩
      have hqsucc : bfsQueueRun cap leftList rightList D.tree.root.1 (k + 1) =
          qk ++ bfsChildrenOf cap leftList rightList x := by
        change qk ++ bfsChildrenOf cap leftList rightList (qk.getD k 0) = _
        rw [hx_get]
      have hdisj : ∀ a ∈ qk, ∀ b ∈ bfsChildrenOf cap leftList rightList x, a ≠ b := by
        intro a ha b hb hab
        subst hab
        obtain ⟨hb_lt, hb_par⟩ := hch_par a hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rcases hpar_idx i hi with ⟨rfl, hroot⟩ | ⟨j, hjk, _, _, hp_lt, hpar_a⟩
        · have hroot_eq : (⟨qk[0]'hi, hb_lt⟩ : Fin ms) = D.tree.root := Fin.ext hroot
          rw [hroot_eq, D.tree.parent_root] at hb_par; cases hb_par
        · have heq := Option.some.inj (hb_par.symm.trans hpar_a)
          have hval : x = qk.getD j 0 := congrArg Fin.val heq
          have hj_lt : j < qk.length := by wr_omega
          rw [List.getD_eq_getElem _ _ hj_lt] at hval
          have := (List.Nodup.getElem_inj_iff hnd).mp hval
          wr_omega
      change (bfsQueueRun cap leftList rightList D.tree.root.1 (k + 1)).Nodup ∧ _
      rw [hqsucc]
      refine ⟨List.nodup_append.mpr ⟨hnd, hch_nd, hdisj⟩, ?_, ?_⟩
      · intro y hy
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · exact hmem_lt y hy
        · exact (hch_par y hy).1
      · intro i hi
        by_cases hik : i < qk.length
        · rw [List.getElem_append_left hik]
          rcases hpar_idx i hik with ⟨h0, hr⟩ | ⟨j, hjk, hji, hx', hp', hpeq⟩
          · exact Or.inl ⟨h0, hr⟩
          · right
            have hj_eq : (qk ++ bfsChildrenOf cap leftList rightList x).getD j 0 = qk.getD j 0 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
                List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
            exact ⟨j, by wr_omega, hji, hx', by rwa [hj_eq], by simp only [hj_eq]; exact hpeq⟩
        · right
          have hy_mem : (qk ++ bfsChildrenOf cap leftList rightList x)[i]'hi ∈
              bfsChildrenOf cap leftList rightList x := by
            rw [List.getElem_append_right (by wr_omega)]
            exact List.getElem_mem _
          obtain ⟨hy_lt, hy_par⟩ := hch_par _ hy_mem
          have hk_eq : (qk ++ bfsChildrenOf cap leftList rightList x).getD k 0 = x := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
              List.getElem_append_left hk_len]
          exact ⟨k, Nat.lt_succ_self k, by wr_omega, hy_lt, by rwa [hk_eq], by simp only [hk_eq]; exact hy_par⟩
  have hlen_gt : ∀ k ≤ ms,
      (∀ j < k, j < (bfsQueueRun cap leftList rightList D.tree.root.1 j).length) ∧
      (k < ms → k < (bfsQueueRun cap leftList rightList D.tree.root.1 k).length) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun j hj => by wr_omega, fun _ => by simp [bfsQueueRun]⟩
    | succ k ih =>
      obtain ⟨hprev, hk_gt⟩ := ih (by wr_omega)
      have hall : ∀ j < k + 1, j < (bfsQueueRun cap leftList rightList D.tree.root.1 j).length := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
        · exact hprev j h
        · exact hk_gt (by wr_omega)
      refine ⟨hall, fun hk1_lt => ?_⟩
      by_contra hle
      push Not at hle
      wr_set q1 := bfsQueueRun cap leftList rightList D.tree.root.1 (k + 1) with hq1_def
      have hq1_ge : k + 1 ≤ q1.length := by
        have h0 := hk_gt (by wr_omega)
        have h1 := bfsQueueRun_length_mono cap leftList rightList D.tree.root.1 (Nat.le_succ k)
        rw [← hq1_def] at h1; wr_omega
      have hq1_eq : q1.length = k + 1 := by wr_omega
      have hclosed : ∀ x : Fin ms, x.1 ∈ q1 → ∀ y : Fin ms, D.tree.parent y = some x → y.1 ∈ q1 := by
        intro x hx y hy
        obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
        have hj_lt : j < k + 1 := by wr_omega
        have hch := (flatBinTree_bfsChildren_spec ht x).2.2 y hy
        have hj_get : (bfsQueueRun cap leftList rightList D.tree.root.1 j).getD j 0 = x.1 := by
          have := bfsQueueRun_getD_stable cap leftList rightList D.tree.root.1 (a := j) (b := k + 1)
            (by wr_omega) (hall j hj_lt)
          rw [← hq1_def, List.getD_eq_getElem _ _ hj, hjx] at this
          exact this.symm
        have hmem_j1 : y.1 ∈ bfsQueueRun cap leftList rightList D.tree.root.1 (j + 1) := by
          dsimp only [bfsQueueRun, bfsQueueStep]
          rw [hj_get]; exact List.mem_append_right _ hch
        obtain ⟨suf, hs⟩ := bfsQueueRun_prefix_le cap leftList rightList D.tree.root.1 (j + 1) (k + 1) (by wr_omega)
        rw [hq1_def, hs]; exact List.mem_append_left suf hmem_j1
      have hroot_in : D.tree.root.1 ∈ q1 := by
        obtain ⟨suf, hs⟩ := bfsQueueRun_prefix_le cap leftList rightList D.tree.root.1 0 (k + 1) (Nat.zero_le _)
        rw [hq1_def, hs]; exact List.mem_append_left suf (by simp [bfsQueueRun])
      have hall_in : ∀ d : ℕ, ∀ v : Fin ms, D.tree.depth v = d → v.1 ∈ q1 := by
        intro d; induction d with
        | zero =>
          intro v hv
          have := D.tree.depth_eq_zero_iff.mp hv
          subst this; exact hroot_in
        | succ d ihd =>
          intro v hv
          cases hp : D.tree.parent v with
          | none =>
            have hvr := D.tree.parent_eq_none_iff.mp hp
            rw [hvr, D.tree.depth_root] at hv; wr_omega
          | some p =>
            have hdp := D.tree.depth_eq_succ_of_parent hp
            exact hclosed p (ihd p (by wr_omega)) v hp
      have hsub : Finset.range ms ⊆ q1.toFinset := by
        intro v hv
        have hv' := Finset.mem_range.mp hv
        exact List.mem_toFinset.mpr (hall_in (D.tree.depth ⟨v, hv'⟩) ⟨v, hv'⟩ rfl)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      have hcard2 := List.toFinset_card_le q1
      wr_omega
  have hall_lt : ∀ k < ms, k < (bfsQueueRun cap leftList rightList D.tree.root.1 k).length :=
    fun k hk => (hlen_gt k (le_of_lt hk)).2 hk
  have hms_step := hstep ms hall_lt
  wr_set q := bfsQueueRun cap leftList rightList D.tree.root.1 ms with hq_def
  have hq_le : q.length ≤ ms := by
    have hsub : q.toFinset ⊆ Finset.range ms := fun y hy =>
      Finset.mem_range.mpr (hms_step.2.1 y (List.mem_toFinset.mp hy))
    calc q.length = q.toFinset.card := (List.toFinset_card_of_nodup hms_step.1).symm
      _ ≤ (Finset.range ms).card := Finset.card_le_card hsub
      _ = ms := Finset.card_range ms
  have hq_ge : ms ≤ q.length := by
    rcases Nat.eq_zero_or_pos ms with rfl | hpos
    · exact Nat.zero_le _
    · have h1 := hall_lt (ms - 1) (by wr_omega)
      have h2 := bfsQueueRun_length_mono cap leftList rightList D.tree.root.1 (show ms - 1 ≤ ms by wr_omega)
      rw [← hq_def] at h2; wr_omega
  have hq_len : q.length = ms := le_antisymm hq_le hq_ge
  have hq_all : ∀ x : Fin ms, x.1 ∈ q := by
    have hsub : q.toFinset ⊆ Finset.range ms := fun y hy =>
      Finset.mem_range.mpr (hms_step.2.1 y (List.mem_toFinset.mp hy))
    have heq : q.toFinset = Finset.range ms := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hms_step.1, hq_len, Finset.card_range])
    intro x
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr x.isLt)
  refine ⟨fun k hk => ?_, hall_lt, hq_len, hms_step.1, hq_all, ?_⟩
  · obtain ⟨h1, h2, _⟩ := hstep k (fun j hj => hall_lt j (by wr_omega))
    exact ⟨h1, h2⟩
  · intro i hi hx p hp
    rcases hms_step.2.2 i hi with ⟨rfl, hroot⟩ | ⟨j, _, hji, _, _, hpeq⟩
    · have hroot_eq : (⟨q[0]'hi, hx⟩ : Fin ms) = D.tree.root := Fin.ext hroot
      rw [hroot_eq, D.tree.parent_root] at hp; cases hp
    · have hp_eq := Option.some.inj (hp.symm.trans hpeq)
      exact ⟨j, hji, (congrArg Fin.val hp_eq).symm⟩

/-! ### Top-down `dep`, `top`, edge placement, and bottom-up rebuild bridges -/

lemma computeDepthsModel_of_bfs {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList dep0 : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList)
    (hdep0 : dep0.length = cap) :
    let topOrd := bfsQueueRun cap leftList rightList D.tree.root.1 ms
    ∀ k ≤ ms, ∀ j < k, ∀ (hx : topOrd.getD j 0 < ms),
      (computeDepthsModel cap topOrd parList dep0 k).getD (topOrd.getD j 0) 0 =
        D.tree.depth ⟨topOrd.getD j 0, hx⟩ := by
  intro topOrd
  have hbfs := bfsQueueRun_correct ht
  have hlen : topOrd.length = ms := hbfs.2.2.1
  have hnd : topOrd.Nodup := hbfs.2.2.2.1
  have hpar_before := hbfs.2.2.2.2.2
  intro k hk
  induction k with
  | zero => intro j hj; wr_omega
  | succ k ih =>
    intro j hj hx
    dsimp only [computeDepthsModel]
    have hk_lt : k < ms := by wr_omega
    have hxk_lt : topOrd.getD k 0 < ms := by
      have h1 := (hbfs.1 ms le_rfl).2 (topOrd[k]'(by wr_omega)) (List.getElem_mem _)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)]
    have hdlen : (computeDepthsModel cap topOrd parList dep0 k).length = cap := by
      rw [computeDepthsModel_length, hdep0]
    have hms := ht.ms_le
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
    · have hne : topOrd.getD k 0 ≠ topOrd.getD j 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
        intro heq; have := (List.Nodup.getElem_inj_iff hnd).mp heq; wr_omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hdlen]; wr_omega),
        List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ (by rw [hdlen]; wr_omega)]
      exact ih (by wr_omega) j hjk hx
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hdlen]; wr_omega), List.getElem_set_self]
      have hpar := ht.par_eq ⟨topOrd.getD j 0, hx⟩
      cases hp : D.tree.parent ⟨topOrd.getD j 0, hx⟩ with
      | none =>
        rw [hp] at hpar
        simp only [hpar, ↓reduceIte]
        have hroot := D.tree.parent_eq_none_iff.mp hp
        rw [hroot, D.tree.depth_root]
      | some p =>
        rw [hp] at hpar
        dsimp only at hpar
        have hp_lt_ms : p.1 < ms := p.isLt
        have hp_ne : p.1 ≠ cap := by wr_omega
        simp only [hpar, hp_ne, ↓reduceIte]
        have hj_ord : j < topOrd.length := by wr_omega
        have hxp : D.tree.parent ⟨topOrd[j]'hj_ord, by
            rw [← List.getD_eq_getElem _ 0 hj_ord]; exact hx⟩ = some p := by
          convert hp using 2; exact Fin.ext (List.getD_eq_getElem _ 0 hj_ord).symm
        obtain ⟨j', hj'_lt, hj'_eq⟩ := hpar_before j hj_ord _ p hxp
        rw [← hj'_eq, ih (by wr_omega) j' hj'_lt (by rw [hj'_eq]; exact p.isLt)]
        have hp_fin : (⟨topOrd.getD j' 0, by rw [hj'_eq]; exact p.isLt⟩ : Fin ms) = p := Fin.ext hj'_eq
        rw [hp_fin, D.tree.depth_eq_succ_of_parent hp]

lemma updateTopListModel_of_bfs {ms cap n : ℕ} {G : SimpleGraph ℕ}
    {D : RootedTD (Fin ms)} (hD : D.IsRootedTD G (Finset.range n))
    {parList leftList rightList top0 : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList)
    (htop0 : top0.length = n) :
    let topOrd := bfsQueueRun cap leftList rightList D.tree.root.1 ms
    let bagOf : ℕ → Finset ℕ := fun x => if hx : x < ms then D.bag ⟨x, hx⟩ else ∅
    ∀ u (hu : u < n),
      (updateTopListModel cap topOrd parList bagOf top0 ms).getD u 0 =
        (D.topNode hD (Finset.mem_range.mpr hu)).1 := by
  intro topOrd bagOf u hu
  have hbfs := bfsQueueRun_correct ht
  have hlen : topOrd.length = ms := hbfs.2.2.1
  have hall : ∀ x : Fin ms, x.1 ∈ topOrd := hbfs.2.2.2.2.1
  have hms := ht.ms_le
  -- Prove by induction on `k ≤ ms`: `top[u]` equals `topNode(u).1` once `topNode(u).1 ∈ topOrd.take k`.
  have hstep : ∀ k ≤ ms,
      (updateTopListModel cap topOrd parList bagOf top0 k).getD u 0 =
        if ∃ j < k, topOrd.getD j 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1
        then (D.topNode hD (Finset.mem_range.mpr hu)).1
        else top0.getD u 0 := by
    intro k hk
    induction k with
    | zero => simp [updateTopListModel]
    | succ k ih =>
      dsimp only [updateTopListModel]
      have hk_lt : k < ms := by wr_omega
      have hxk_lt : topOrd.getD k 0 < ms := by
        have h1 := (hbfs.1 ms le_rfl).2 (topOrd[k]'(by wr_omega)) (List.getElem_mem _)
        rwa [List.getD_eq_getElem _ _ (by wr_omega)]
      wr_set v : Fin ms := ⟨topOrd.getD k 0, hxk_lt⟩
      have htl : (updateTopListModel cap topOrd parList bagOf top0 k).length = n := by
        rw [updateTopListModel_length, htop0]
      have hbx : bagOf v.1 = D.bag v := by
        dsimp only [bagOf, v]; rw [dite_eq_left_of_eq_true (eq_true hxk_lt)]
      have hpar := ht.par_eq v
      have hbp : decide (parList.getD v.1 cap < cap) = (D.tree.parent v).isSome ∧
          (match D.tree.parent v with | none => ∅ | some p => D.bag p) =
            if parList.getD v.1 cap < cap then bagOf (parList.getD v.1 cap) else ∅ := by
        cases hp : D.tree.parent v with
        | none =>
          rw [hp] at hpar; rw [hpar]; simp
        | some p =>
          rw [hp] at hpar; rw [hpar]
          have hp_lt : p.1 < cap := by wr_omega
          simp [hp_lt, bagOf, p.isLt]
      have hupd := updateTopOneModel_correct hD (nid := Fin.val) v htl hu
      dsimp only at hupd
      rw [hbx]
      have hcase_bp : bagOf (parList.getD v.1 cap) =
          (match D.tree.parent v with | none => ∅ | some p => D.bag p) ∨
          (D.tree.parent v).isSome = false := by
        cases hp : D.tree.parent v with
        | none => right; simp
        | some p =>
          left; rw [hp] at hpar; rw [hpar]; simp [bagOf, p.isLt]
      have hget : (updateTopOneModel v.1 (decide (parList.getD v.1 cap < cap))
          ((D.bag v).sort (· ≤ ·)) ((bagOf (parList.getD v.1 cap)).sort (· ≤ ·))
          (updateTopListModel cap topOrd parList bagOf top0 k) (D.bag v).card).getD u 0 =
          if v = D.topNode hD (Finset.mem_range.mpr hu) then v.1
          else (updateTopListModel cap topOrd parList bagOf top0 k).getD u 0 := by
        rw [hbp.1]
        rcases hcase_bp with h1 | h2
        · rw [h1]
          cases hp : D.tree.parent v with
          | none => simp only [hp] at hupd ⊢; exact hupd
          | some p => simp only [hp] at hupd ⊢; exact hupd
        · rw [h2] at hupd ⊢
          have hign : ∀ (l1 l2 : List ℕ) (m' : ℕ),
              updateTopOneModel v.1 false ((D.bag v).sort (· ≤ ·)) l1
                (updateTopListModel cap topOrd parList bagOf top0 k) m' =
              updateTopOneModel v.1 false ((D.bag v).sort (· ≤ ·)) l2
                (updateTopListModel cap topOrd parList bagOf top0 k) m' := by
            intro l1 l2 m'; induction m' with
            | zero => rfl
            | succ m' ihm => simp [updateTopOneModel, ihm]
          rw [hign _ _ (D.bag v).card, hupd]
      rw [hget, ih (by wr_omega)]
      by_cases hv : v = D.topNode hD (Finset.mem_range.mpr hu)
      · have hex : ∃ j < k + 1, topOrd.getD j 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1 :=
          ⟨k, Nat.lt_succ_self k, congrArg Fin.val hv⟩
        simp only [hv, ↓reduceIte, hex]
      · have hne : topOrd.getD k 0 ≠ (D.topNode hD (Finset.mem_range.mpr hu)).1 :=
          fun heq => hv (Fin.ext heq)
        have hiff : (∃ j < k + 1, topOrd.getD j 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1) ↔
            (∃ j < k, topOrd.getD j 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1) := by
          constructor
          · rintro ⟨j, hj, hjeq⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
            · exact ⟨j, h, hjeq⟩
            · exact absurd hjeq hne
          · rintro ⟨j, hj, hjeq⟩; exact ⟨j, by wr_omega, hjeq⟩
        simp only [hv, ↓reduceIte, hiff]
  rw [hstep ms le_rfl]
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem (hall (D.topNode hD (Finset.mem_range.mpr hu)))
  have hex : ∃ j < ms, topOrd.getD j 0 = (D.topNode hD (Finset.mem_range.mpr hu)).1 :=
    ⟨j, by wr_omega, by rw [List.getD_eq_getElem _ _ hj, hjeq]⟩
  simp only [hex, ↓reduceIte]

/-- Pure edge-placement model: inserts `G0.edges[0..i)` into `edgesFlat` via `tdPlaceEdge`. -/
noncomputable def placeEdgesPrefix {ms : ℕ} {G : SimpleGraph ℕ} {n : ℕ}
    (D : RootedTD (Fin ms)) (hD : D.IsRootedTD G (Finset.range n))
    (edges : List (ℕ × ℕ)) (i : ℕ) (x : Fin ms) : Finset (Sym2 ℕ) :=
  ((edges.take i).filter fun p =>
    if h : p.1 < n ∧ p.2 < n then
      decide (D.topEdgeNode hD (Finset.mem_range.mpr h.1) (Finset.mem_range.mpr h.2) = x)
    else false).toFinset.image fun p => s(p.1, p.2)

lemma placeEdgesPrefix_zero {ms n : ℕ} {G : SimpleGraph ℕ}
    (D : RootedTD (Fin ms)) (hD : D.IsRootedTD G (Finset.range n))
    (edges : List (ℕ × ℕ)) (x : Fin ms) :
    placeEdgesPrefix D hD edges 0 x = ∅ := by
  simp [placeEdgesPrefix]

lemma placeEdgesPrefix_succ {ms n : ℕ} {G : SimpleGraph ℕ}
    (D : RootedTD (Fin ms)) (hD : D.IsRootedTD G (Finset.range n))
    {edges : List (ℕ × ℕ)} {i : ℕ} (hi : i < edges.length)
    (hu : (edges[i]'hi).1 < n) (hv : (edges[i]'hi).2 < n) (x : Fin ms) :
    let p := edges[i]'hi
    let tx := D.topEdgeNode hD (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
    placeEdgesPrefix D hD edges (i + 1) x =
      if tx = x then insert s(p.1, p.2) (placeEdgesPrefix D hD edges i x)
      else placeEdgesPrefix D hD edges i x := by
  intro p tx
  unfold placeEdgesPrefix
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, List.filter_nil]
  have hmem : (edges[i]'hi).1 < n ∧ (edges[i]'hi).2 < n := ⟨hu, hv⟩
  by_cases htx : tx = x
  · have hb : (if h : (edges[i]'hi).1 < n ∧ (edges[i]'hi).2 < n then
        decide (D.topEdgeNode hD (Finset.mem_range.mpr h.1) (Finset.mem_range.mpr h.2) = x)
        else false) = true := by
      rw [dite_eq_left_of_eq_true (eq_true hmem)]; exact decide_eq_true htx
    simp only [hb, ↓reduceIte, htx]
    ext e
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_append, List.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨q, hq | rfl, rfl⟩
      · exact Or.inr ⟨q, hq, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨p, Or.inr rfl, rfl⟩
      · exact ⟨q, Or.inl hq, rfl⟩
  · have hb : (if h : (edges[i]'hi).1 < n ∧ (edges[i]'hi).2 < n then
        decide (D.topEdgeNode hD (Finset.mem_range.mpr h.1) (Finset.mem_range.mpr h.2) = x)
        else false) = false := by
      rw [dite_eq_left_of_eq_true (eq_true hmem)]; exact decide_eq_false htx
    simp only [hb, Bool.false_eq_true, ↓reduceIte, htx, List.append_nil]

lemma placeEdgesPrefix_full {ms n : ℕ} {G0 : Graph}
    (hsimp : G0.IsSimple) (hn : G0.n = n)
    (D : RootedTD (Fin ms)) (hD : D.IsRootedTD G0.adj (Finset.range n)) (x : Fin ms) :
    placeEdgesPrefix D hD G0.edges G0.edges.length x = (annotatedOfRootedTD D hD).edges x := by
  ext e
  rw [(annotatedOfRootedTD_isAnnotatedTD D hD).2 x e]
  unfold placeEdgesPrefix
  rw [List.take_length]
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hmem, hcond⟩, rfl⟩
    obtain ⟨hu0, hv0⟩ := hsimp.1 (u, v) hmem
    have hu : u < n := hn ▸ hu0
    have hv : v < n := hn ▸ hv0
    have hne : u ≠ v := hsimp.2.1 (u, v) hmem
    have hadj : G0.adj.Adj u v := ⟨hne, (u, v), hmem, Or.inl ⟨rfl, rfl⟩⟩
    have hcond' : D.topEdgeNode hD (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) = x := by
      simp only [hu, hv, and_self, ↓reduceDIte, decide_eq_true_eq] at hcond
      exact hcond
    exact ⟨u, Finset.mem_range.mpr hu, v, Finset.mem_range.mpr hv,
      Finset.mem_range.mpr hu, Finset.mem_range.mpr hv, hadj, rfl, hcond'⟩
  · rintro ⟨u, hu, v, hv, hu', hv', hadj, rfl, htop⟩
    obtain ⟨_, p, hp, hcase⟩ := hadj
    obtain ⟨hp1, hp2⟩ := hsimp.1 p hp
    have h1 : p.1 < n := hn ▸ hp1
    have h2 : p.2 < n := hn ▸ hp2
    rcases p with ⟨a, b⟩
    dsimp only at h1 h2 hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(a, b), ⟨hp, ?_⟩, rfl⟩
      simp only [h1, h2, and_self, ↓reduceDIte, decide_eq_true_eq]
      exact htop
    · refine ⟨(a, b), ⟨hp, ?_⟩, Sym2.eq_swap⟩
      simp only [h1, h2, and_self, ↓reduceDIte, decide_eq_true_eq]
      have hadj_ab : G0.adj.Adj a b := ⟨hsimp.2.1 (a, b) hp, (a, b), hp, Or.inl ⟨rfl, rfl⟩⟩
      rw [topEdgeNode_symm_of_adj hD hv' hu' hadj_ab]; exact htop

lemma bagFinGraph_empty_encodeClAdj (B : ℕ) (S : Finset ℕ) :
    encodeClAdj B (bagFinGraph S ∅) = List.replicate (B * B) 0 := by
  have hlen : (encodeClAdj B (bagFinGraph S ∅)).length = B * B := encodeClAdj_length B _
  apply List.ext_getElem
  · rw [hlen, List.length_replicate]
  · intro idx hi1 hi2
    rw [List.getElem_replicate]
    have hzero : ∀ a ∈ encodeClAdj B (bagFinGraph S ∅), a = 0 := by
      intro a ha
      unfold encodeClAdj at ha
      rw [List.mem_map] at ha
      rcases ha with ⟨_, _, rfl⟩
      split
      · rename_i u v _ _
        have hna : ¬ (bagFinGraph S ∅).toSimpleGraph.Adj u v := by
          intro hadj; exact Finset.notMem_empty _ (Finset.mem_filter.mp hadj.2.2.2).1
        simp [hna]
      · rfl
    exact hzero _ (List.getElem_mem hi1)

/-! ### Closure & Witness Automaton `TdRebuildPre` Bridges -/

/-- For any `AnnotatedTD (Fin ms)` of `(G, Finset.range n)` with width `≤ ℓ`, every entry `(p, H)`
in the `closureAutomaton c ℓ` run at node `v` has `p ≤ c * ms`, `H.verts \ adh(v) ⊆ component(v)`,
and is uniquely determined by `H.verts \ adh(v)`. -/
lemma closureRun_entry_props {ms n c ℓ : ℕ} {G : SimpleGraph ℕ}
    {AT : AnnotatedTD (Fin ms)} (hAT : AT.IsAnnotatedTD G (Finset.range n))
    (hbin : AT.tree.IsBinary) (v : Fin ms) :
    let BG : BoundariedGraph :=
      ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let BT := BoundariedTD.ofAnnotatedTD AT
    let hBT : BT.IsBoundariedTD BG := ⟨hAT, Finset.empty_subset _, rfl⟩
    let ρ := (closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ) BT hBT hbin
    (∀ q ∈ ρ v, q.1 ≤ c * ms ∧ q.2.verts \ AT.adhesion v ⊆ AT.component v) ∧
    (∀ q₁ ∈ ρ v, ∀ q₂ ∈ ρ v,
      q₁.2.verts \ AT.adhesion v = q₂.2.verts \ AT.adhesion v → q₁ = q₂) := by
  intro BG BT hBT ρ
  have hrun : ρ v = reps c (BT.inducedBG hBT v) (BT.inducedSubTD v)
      (BT.inducedSubTD_isBoundariedTD hBT v) := lemma_A_4 c ℓ BT hBT hbin v
  have hadh_eq : BT.bAdhesion v = AT.adhesion v := by
    unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
    cases AT.tree.parent v <;> simp
  have hcmp_eq : BT.bComponent v = AT.component v := by
    unfold BoundariedTD.bComponent RootedTD.component
    rw [hadh_eq]; rfl
  have hbnd_eq : (BT.inducedBG hBT v).bnd = AT.adhesion v := hadh_eq
  have hdepth_le : ∀ u : ℕ, bDepthFun (BT.inducedSubTD v) (BT.inducedSubTD_isBoundariedTD hBT v) u ≤ ms := by
    intro u
    unfold bDepthFun
    split_ifs with hu
    · wr_set T := (BT.inducedSubTD v).tree
      wr_set w := (BT.inducedSubTD v).toRootedTD.topNode (BT.inducedSubTD_isBoundariedTD hBT v).1.1 hu
      have hle_h : T.depth w + 1 ≤ T.height T.root := by
        unfold RootedTree.height
        have := Finset.le_sup (f := fun y => T.depth y - T.depth T.root + 1)
          ((T.mem_subtree_iff).mpr (T.root_ancestor w))
        rw [T.depth_root, Nat.sub_zero] at this
        simpa [T.depth_root] using this
      have hle_s : T.height T.root ≤ T.size T.root := T.height_le_size T.root
      have hle_c : T.size T.root ≤ Fintype.card {x : Fin ms // x ∈ BT.tree.subtree v} :=
        Finset.card_le_univ _
      have hle_m : Fintype.card {x : Fin ms // x ∈ BT.tree.subtree v} ≤ ms := by
        simpa using Fintype.card_subtype_le (p := fun x : Fin ms => x ∈ BT.tree.subtree v)
      wr_omega
    · wr_omega
  refine ⟨fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ hsd => ?_⟩
  · rw [hrun] at hq
    obtain ⟨Y, hcan, hp, hH⟩ := mem_reps_iff.mp hq
    have hY_sub : Y ⊆ AT.component v := by
      have h1 := hcan.1
      change Y ⊆ BT.bComponent v at h1
      rwa [← hcmp_eq]
    have hdisj : Disjoint Y (AT.adhesion v) := by
      rw [← hadh_eq]
      exact Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcan.1 hu)).2
    have hH_sdiff : q.2.verts \ AT.adhesion v = Y := by
      rw [hH]; simp only [torsoFinGraph, hbnd_eq]
      exact Finset.union_sdiff_cancel_right hdisj
    have hp_le : q.1 ≤ c * ms := by
      rw [hp]; unfold bDepthSum
      calc ∑ u ∈ Y, bDepthFun (BT.inducedSubTD v) (BT.inducedSubTD_isBoundariedTD hBT v) u
          ≤ ∑ _u ∈ Y, ms := Finset.sum_le_sum fun u _ => hdepth_le u
        _ = Y.card * ms := by simp
        _ ≤ c * ms := Nat.mul_le_mul_right ms hcan.2.1
    exact ⟨hp_le, hH_sdiff ▸ hY_sub⟩
  · rw [hrun] at hq₁ hq₂
    obtain ⟨Y₁, hcan₁, hp₁, hH₁⟩ := mem_reps_iff.mp hq₁
    obtain ⟨Y₂, hcan₂, hp₂, hH₂⟩ := mem_reps_iff.mp hq₂
    have hdisj₁ : Disjoint Y₁ (AT.adhesion v) := by
      rw [← hadh_eq]
      exact Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcan₁.1 hu)).2
    have hdisj₂ : Disjoint Y₂ (AT.adhesion v) := by
      rw [← hadh_eq]
      exact Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hcan₂.1 hu)).2
    have h1 : q₁.2.verts \ AT.adhesion v = Y₁ := by
      rw [hH₁]; simp only [torsoFinGraph, hbnd_eq]
      exact Finset.union_sdiff_cancel_right hdisj₁
    have h2 : q₂.2.verts \ AT.adhesion v = Y₂ := by
      rw [hH₂]; simp only [torsoFinGraph, hbnd_eq]
      exact Finset.union_sdiff_cancel_right hdisj₂
    have hYeq : Y₁ = Y₂ := h1.symm.trans (hsd.trans h2)
    subst hYeq
    exact Prod.ext (hp₁.trans hp₂.symm) (hH₁.trans hH₂.symm)

/-- In any `AnnotatedTD`, no edge of `AT.edges x` has both endpoints in `AT.adhesion x`. -/
lemma annotatedTD_no_edge_in_adhesion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {n : ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (x : V) :
    ∀ u ∈ AT.adhesion x, ∀ v ∈ AT.adhesion x,
      ¬ (bagFinGraph (AT.bag x) (AT.edges x)).toSimpleGraph.Adj u v := by
  rcases hAT with ⟨hD, hEdgeSpec⟩
  intro u hu v hv hadj
  have he : s(u, v) ∈ AT.edges x := (Finset.mem_filter.mp hadj.2.2.2).1
  obtain ⟨u', _, v', _, hu', hv', hadj', heq, htop⟩ := (hEdgeSpec x s(u, v)).mp he
  cases hp : AT.tree.parent x with
  | none =>
    simp [RootedTD.adhesion, hp] at hu
  | some p =>
    simp [RootedTD.adhesion, hp] at hu hv
    have htop_or : AT.toRootedTD.topNode hD hu' = x ∨ AT.toRootedTD.topNode hD hv' = x := by
      unfold RootedTD.topEdgeNode at htop
      split_ifs at htop <;> [exact Or.inr htop; exact Or.inl htop]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases htop_or with h1 | h2
      · exact ((topNode_iff_not_mem_parent_bag hD hu' x).mp h1.symm).2 p hp hu.2
      · exact ((topNode_iff_not_mem_parent_bag hD hv' x).mp h2.symm).2 p hp hv.2
    · rcases htop_or with h1 | h2
      · exact ((topNode_iff_not_mem_parent_bag hD hu' x).mp h1.symm).2 p hp hv.2
      · exact ((topNode_iff_not_mem_parent_bag hD hv' x).mp h2.symm).2 p hp hu.2

/-- Leaf `CandUniqOnClass` for `clTargetCands 0`. -/
lemma clTargetCands_zero_candUniq (c : ℕ) (HB : FinGraph) {X : Finset ℕ} (hXB : X ⊆ HB.verts)
    (Y_adh Z_adh : Finset ℕ) (qy qz : ClosureState) :
    CandUniqOnClass X (clTargetCands 0 c HB X Y_adh Z_adh qy qz) := by
  unfold clTargetCands
  simp only [↓reduceIte]
  exact candUniqOnClass_of_disjoint (C_y := ∅) (C_z := ∅)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    hXB
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; simp)
    (fun q₁ h1 q₂ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    (fun q₁ h1 q₂ h2 _ => (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)

/-- Helper: component of a child `y` of `x` is disjoint from `bag x`. -/
lemma child_component_disjoint_parent_bag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {x y : V} (hp : D.tree.parent y = some x) :
    Disjoint (D.component y) (D.bag x) := by
  rw [Finset.disjoint_left]
  intro u huy hux
  rcases Finset.mem_sdiff.mp huy with ⟨hu_sub, hu_not_adh⟩
  apply hu_not_adh
  simp only [RootedTD.adhesion, hp, Finset.mem_inter]
  refine ⟨?_, hux⟩
  obtain ⟨w, hw_sub, huw⟩ := (D.mem_bags_iff).mp hu_sub
  have hy_anc_w : D.tree.Ancestor y w := (D.tree.mem_subtree_iff).mp hw_sub
  have hnot_anc : ¬ D.tree.Ancestor y x := fun hyx => by
    have h1 := D.tree.depth_le_of_ancestor hyx
    have h2 := D.tree.depth_eq_succ_of_parent hp
    wr_omega
  exact D.mem_bag_of_ancestor_between hD huw hux hy_anc_w hnot_anc

/-- Helper: components of two distinct children `y ≠ z` of `x` are disjoint. -/
lemma distinct_children_components_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {x y z : V}
    (hpy : D.tree.parent y = some x) (hpz : D.tree.parent z = some x) (hyz : y ≠ z) :
    Disjoint (D.component y) (D.component z) := by
  rw [Finset.disjoint_left]
  intro u huy huz
  have hu_not_x : u ∉ D.bag x := Finset.disjoint_left.mp (child_component_disjoint_parent_bag hD hpy) huy
  obtain ⟨wy, hwy, huwy⟩ := (D.mem_bags_iff).mp (Finset.mem_sdiff.mp huy).1
  obtain ⟨wz, hwz, huwz⟩ := (D.mem_bags_iff).mp (Finset.mem_sdiff.mp huz).1
  have hu_VG : u ∈ VG := hD.1 wy huwy
  have htop_wy := D.topNode_ancestor_of_mem_bag hD hu_VG huwy
  have htop_wz := D.topNode_ancestor_of_mem_bag hD hu_VG huwz
  wr_set t := D.topNode hD hu_VG
  have hy_wy : D.tree.Ancestor y wy := (D.tree.mem_subtree_iff).mp hwy
  have hz_wz : D.tree.Ancestor z wz := (D.tree.mem_subtree_iff).mp hwz
  have hcomp_y := D.tree.ancestor_total htop_wy hy_wy
  have hcomp_z := D.tree.ancestor_total htop_wz hz_wz
  rcases hcomp_y with hty | hyt
  · by_cases hteq : t = y
    · subst hteq
      rcases hcomp_z with hyz_anc | hzy_anc
      · have hdy := D.tree.depth_eq_succ_of_parent hpy
        have hdz := D.tree.depth_eq_succ_of_parent hpz
        exact hyz (D.tree.eq_of_ancestor_of_depth_eq hyz_anc (by wr_omega))
      · have hdy := D.tree.depth_eq_succ_of_parent hpy
        have hdz := D.tree.depth_eq_succ_of_parent hpz
        exact hyz (D.tree.eq_of_ancestor_of_depth_eq hzy_anc (by wr_omega)).symm
    · have htx : D.tree.Ancestor t x := D.tree.ancestor_parent_of_ne hty hteq hpy
      have hux : u ∈ D.bag x := D.mem_bag_of_ancestor_of_mem_bag hD hu_VG htx
        (D.tree.ancestor_trans (D.tree.ancestor_of_parent hpy) hy_wy) huwy
      exact hu_not_x hux
  · have hy_wz := D.tree.ancestor_trans hyt htop_wz
    rcases D.tree.ancestor_total hy_wz hz_wz with hyz_anc | hzy_anc
    · have hdy := D.tree.depth_eq_succ_of_parent hpy
      have hdz := D.tree.depth_eq_succ_of_parent hpz
      exact hyz (D.tree.eq_of_ancestor_of_depth_eq hyz_anc (by wr_omega))
    · have hdy := D.tree.depth_eq_succ_of_parent hpy
      have hdz := D.tree.depth_eq_succ_of_parent hpz
      exact hyz (D.tree.eq_of_ancestor_of_depth_eq hzy_anc (by wr_omega)).symm

/-- Reversing the BFS order `topOrd` yields a `Nodup` bottom-up order `botOrd` of `0 .. ms - 1`
in which every child appears strictly before its parent. -/
lemma bfsReverse_bottomUp {ms cap : ℕ} {D : RootedTD (Fin ms)}
    {parList leftList rightList : List ℕ}
    (ht : FlatBinTree ms cap D parList leftList rightList) :
    let topOrd := bfsQueueRun cap leftList rightList D.tree.root.1 ms
    let botOrd := topOrd.reverse
    botOrd.length = ms ∧ botOrd.Nodup ∧ (∀ x : Fin ms, x.1 ∈ botOrd) ∧
    (∀ i (hi : i < botOrd.length), botOrd[i]'hi < ms) ∧
    (∀ i (hi : i < botOrd.length), ∀ (hx : botOrd[i]'hi < ms) (y : Fin ms),
      D.tree.parent y = some ⟨botOrd[i]'hi, hx⟩ →
      ∀ j, i ≤ j → j < botOrd.length → botOrd.getD j 0 ≠ y.1) := by
  intro topOrd botOrd
  have hbfs := bfsQueueRun_correct ht
  have hlen : topOrd.length = ms := hbfs.2.2.1
  have hnd : topOrd.Nodup := hbfs.2.2.2.1
  have hall : ∀ x : Fin ms, x.1 ∈ topOrd := hbfs.2.2.2.2.1
  have hpar := hbfs.2.2.2.2.2
  have hblen : botOrd.length = ms := by rw [List.length_reverse, hlen]
  refine ⟨hblen, List.nodup_reverse.mpr hnd, fun x => List.mem_reverse.mpr (hall x),
    fun i hi => (hbfs.1 ms le_rfl).2 _ (List.mem_reverse.mp (List.getElem_mem hi)), ?_⟩
  intro i hi hx y hy j hij hj heq
  rw [List.getD_eq_getElem _ _ hj] at heq
  have hbi : botOrd[i]'hi = topOrd[ms - 1 - i]'(by wr_omega) := by
    simp [botOrd, List.getElem_reverse, hlen]
  have hbj : botOrd[j]'hj = topOrd[ms - 1 - j]'(by wr_omega) := by
    simp [botOrd, List.getElem_reverse, hlen]
  have hy_top : topOrd[ms - 1 - j]'(by wr_omega) = y.1 := hbj.symm.trans heq
  have hpar_y : D.tree.parent ⟨topOrd[ms - 1 - j]'(by wr_omega), by rw [hy_top]; exact y.isLt⟩ =
      some ⟨topOrd[ms - 1 - i]'(by wr_omega), by rw [← hbi]; exact hx⟩ := by
    convert hy using 1
    · exact congrArg D.tree.parent (Fin.ext hy_top)
    · exact congrArg some (Fin.ext hbi.symm)
  obtain ⟨r, hr_lt, hr_eq⟩ := hpar (ms - 1 - j) (by wr_omega) (by rw [hy_top]; exact y.isLt) _ hpar_y
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hr_eq
  have hidx_eq := (List.Nodup.getElem_inj_iff hnd).mp hr_eq
  wr_omega

end ShrinkBfsMath

end MinorDecomp.Dyn
