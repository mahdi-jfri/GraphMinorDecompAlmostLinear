module

public import MinorDecomp.Folio.RocBagAssembleAlgo
public import MinorDecomp.Folio.RocPrep
public import MinorDecomp.TreeDecomp.BagOwnershipSub1
import MinorDecomp.Wram.FastArithHook

/-!
# Postorder tree mathematics and linear-size bounds for the rows-or-clique step of Lemma 14.1
(`RocPostorderMath`)

This file proves the mathematical invariants for the bottom-up postorder pass of **the
rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. **Rooted subtree partition (`rocSubNodes`, `rocSubV`, `rocSubE`, `rocSubGraphOrig`):**
   Given a deduplicated `m`-lean tree decomposition `D'` of `addCliqueGraph G X.toFinset` rooted
   at a bag `r` containing `X`, with `dist`, `par`, `high`, `children`, `seps`, and `ownedE`
   produced by `BagOwnershipSub1` and `RocPrep`:
   - `rocSubNodes_partition`: `rocSubNodes u = {u} ∪ ⋃_{c ∈ children u} rocSubNodes c` (disjoint).
   - `rocSubV_partition` / `rocSubE_partition`: child subtree vertex/edge sets satisfy every
     intersection and disjointness condition required by `IsBagLiftStep` (`RocTableOps.lean`).
   - `rocSubV_root`, `rocSubE_root`, `rocSubGraphOrig_root_adj`: at `r`, `rocSubGraphOrig r` has
     vertex set `Finset.range G.n`, edge set `Finset.range G.m`, and adjacency equal to `G.adj`.
2. **Bag-step assembly, folio transfer, `m`-linkedness, and clique propagation:**
   - `rocBagStep_assembly_props`: given bounded child replacements `H_c` preserving detail-`d'`
     folios on `S_c` (`|S_c| ≤ H_c.n ≤ eMax`), the assembled graph
     `J_u = rocAssembledGraph G B_u ownedE_u chSeps chGraphs` satisfies:
     1. `RocBagPeelCond h m eMax J_u (Finset.range B_u.length) (S_u.map B_u.idxOf).toFinset`,
     2. `folioVia J_u S_u.toFinset B_u.idxOf _ d' = folio (rocSubGraphOrig u) S_u.toFinset d'`,
     3. `(completeGraph h).HasMinor J_u → (completeGraph h).HasMinor G`,
     4. `BagAssemblyView G d' eMax` (when paired with a model-mode table `tbl_u`).
3. **Computable runtime parameters and linear sum bounds:**
   - `rocEMaxOf`, `rocParamP`, `rocParamQ` and their `Computable` proofs.
   - `rocPostorder_sum_J_size`: `∑_{u < k} (J_u.size + 1)` is bounded by
     `(eMax * eMax + 3) * (totalBagSize D' + G.m + 2 * D'.k)`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Computable runtime parameter functions -/

/-- Uniform upper bound `eMax(eBound, m, d') = sup_{s < m} eBound (s, d')` on the order of any
bounded child replacement graph produced during the postorder pass (the rows-or-clique step of Lemma
14.1). -/
def rocEMaxOf (eBound : ℕ × ℕ → ℕ) (m d' : ℕ) : ℕ :=
  (Finset.range m).sup fun s => eBound (s, d')

theorem le_rocEMaxOf (eBound : ℕ × ℕ → ℕ) {s m d' : ℕ} (hs : s < m) :
    eBound (s, d') ≤ rocEMaxOf eBound m d' :=
  Finset.le_sup (f := fun s => eBound (s, d')) (Finset.mem_range.mpr hs)

theorem computable_rocEMaxOf {eBound : ℕ × ℕ → ℕ} (he : Computable eBound) :
    Computable (fun x : ℕ × ℕ => rocEMaxOf eBound x.1 x.2) := by
  have hrec := Computable.nat_rec
    (f := fun p : ℕ × ℕ => p.1)
    (g := fun _ : ℕ × ℕ => 0)
    (h := fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      r.2 + (eBound (r.1, p.2) - r.2))
    Computable.fst (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_sub.to_comp.comp
        (he.comp (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.fst)))
        (Computable.snd.comp Computable.snd)))
  refine hrec.of_eq fun ⟨m, d'⟩ => ?_
  induction m with
  | zero => simp [rocEMaxOf]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [ih]
    unfold rocEMaxOf
    rw [Finset.range_add_one, Finset.sup_insert]
    change _ = max (eBound (m, d')) ((Finset.range m).sup fun s => eBound (s, d'))
    wr_omega

/-- Apex-grid side parameter `p(h, m, eMax) = t(h)^2 * max m (eMax + 1)` passed to `rocProcessBag`
(the rows-or-clique step of Lemma 14.1). -/
def rocParamP (h m eMax : ℕ) : ℕ :=
  let t := rowsOrCliqueT h
  t * t * max m (eMax + 1)

theorem computable_rocParamP :
    Computable (fun x : ℕ × ℕ × ℕ => rocParamP x.1 x.2.1 x.2.2) := by
  have ht : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueT x.1) :=
    computable_rowsOrCliqueT.comp Computable.fst
  have hm : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) :=
    Computable.fst.comp Computable.snd
  have he1 : Computable (fun x : ℕ × ℕ × ℕ => x.2.2 + 1) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 1)
  have hmax : Computable (fun x : ℕ × ℕ × ℕ => max x.2.1 (x.2.2 + 1)) := by
    have heq : (fun x : ℕ × ℕ × ℕ => max x.2.1 (x.2.2 + 1)) =
        fun x => x.2.1 + ((x.2.2 + 1) - x.2.1) := by funext x; wr_omega
    rw [heq]
    exact Primrec.nat_add.to_comp.comp hm (Primrec.nat_sub.to_comp.comp he1 hm)
  exact Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp ht ht) hmax

/-! ## Section 2: Rooted subtree partition (`rocSubNodes`, `rocSubV`, `rocSubE`, `rocSubGraphOrig`) -/

/-- Nodes in the subtree rooted at `u` of `D.tree` rooted at `r`. -/
noncomputable def rocSubNodes {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k) :
    Finset (Fin D.k) :=
  letI := Classical.decEq (Fin D.k)
  Finset.univ.filter fun w => u ∈ (treePath hT r w).support

/-- Original vertices appearing in at least one bag in the subtree rooted at `u`. -/
noncomputable def rocSubV {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k) : Finset ℕ :=
  (rocSubNodes hT r u).biUnion fun w => D.bag w.1

/-- Original edge IDs owned by bags in the subtree rooted at `u`. -/
noncomputable def rocSubE (G : Graph) {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k)
    (dist high : List ℕ) (u : Fin D.k) : Finset ℕ :=
  (rocSubNodes hT r u).biUnion fun w => (ownedEdgeIdsFun G dist high w.1).toFinset

/-- Original-vertex-indexed subtree graph `G_u` on `0..G.n - 1` carrying the edges in `rocSubE u`. -/
noncomputable def rocSubGraphOrig (G : Graph) {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k)
    (dist high : List ℕ) (u : Fin D.k) : Graph where
  n := G.n
  edges := (rocSubE G hT r dist high u).toList.map fun j => G.edges.getD j (0, 0)

theorem mem_rocSubNodes_self {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k) :
    u ∈ rocSubNodes hT r u := by
  classical
  simp [rocSubNodes, SimpleGraph.Walk.end_mem_support]

theorem rocSubNodes_root {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k) :
    rocSubNodes hT r r = Finset.univ := by
  classical
  ext w; simp [rocSubNodes, SimpleGraph.Walk.start_mem_support]

theorem rocSubNodes_trans {D : TreeDecomp} (hT : D.tree.IsTree) {r u v w : Fin D.k}
    (huv : v ∈ rocSubNodes hT r u) (hvw : w ∈ rocSubNodes hT r v) :
    w ∈ rocSubNodes hT r u := by
  classical
  simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at huv hvw ⊢
  rw [← treePath_split hT hvw, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl huv

theorem rocSubNodes_parent_mem {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k)
    {par : List ℕ} (hpar : IsParentArray D r par)
    {u c : Fin D.k} (hc : c.1 ∈ childrenFun par r.1 D.k u.1) :
    c ∈ rocSubNodes hT r u := by
  classical
  obtain ⟨_, hne, hpc⟩ := mem_childrenFun_iff.mp hc
  have hne' : c ≠ r := fun h => hne (congrArg Fin.val h)
  obtain ⟨hp_lt, hadj, hdist⟩ := hpar.2 c hne'
  have hu_eq : (⟨par.getD c.1 0, hp_lt⟩ : Fin D.k) = u := Fin.ext hpc
  rw [← hu_eq]
  simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact parent_mem_treePath hT hadj hdist

/-- In a rooted tree, every node `w ∈ rocSubNodes u \ {u}` lies in `rocSubNodes c` for a unique
child `c ∈ childrenFun par r D.k u`. -/
theorem rocSubNodes_child_partition {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k)
    {par : List ℕ} (hpar : IsParentArray D r par) (u : Fin D.k) :
    (∀ c ∈ childrenFun par r.1 D.k u.1,
      ∃ hc : c < D.k, u ∉ rocSubNodes hT r ⟨c, hc⟩ ∧
        rocSubNodes hT r ⟨c, hc⟩ ⊆ rocSubNodes hT r u) ∧
    (∀ c₁ ∈ childrenFun par r.1 D.k u.1, ∀ c₂ ∈ childrenFun par r.1 D.k u.1, c₁ ≠ c₂ →
      ∀ (h₁ : c₁ < D.k) (h₂ : c₂ < D.k),
        Disjoint (rocSubNodes hT r ⟨c₁, h₁⟩) (rocSubNodes hT r ⟨c₂, h₂⟩)) ∧
    (∀ w ∈ rocSubNodes hT r u, w = u ∨
      ∃ c ∈ childrenFun par r.1 D.k u.1, ∃ hc : c < D.k, w ∈ rocSubNodes hT r ⟨c, hc⟩) := by
  classical
  have hchild_dist : ∀ {c : ℕ}, c ∈ childrenFun par r.1 D.k u.1 →
      ∃ hc : c < D.k, D.tree.dist r u + 1 = D.tree.dist r ⟨c, hc⟩ ∧ D.tree.Adj u ⟨c, hc⟩ := by
    intro c hc
    obtain ⟨hc_lt, hne, hpc⟩ := mem_childrenFun_iff.mp hc
    have hne' : (⟨c, hc_lt⟩ : Fin D.k) ≠ r := fun h => hne (congrArg Fin.val h)
    obtain ⟨hp_lt, hadj, hdist⟩ := hpar.2 ⟨c, hc_lt⟩ hne'
    have hu_eq : (⟨par.getD c 0, hp_lt⟩ : Fin D.k) = u := Fin.ext hpc
    rw [hu_eq] at hadj hdist
    exact ⟨hc_lt, hdist, hadj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨hc_lt, hdist, _⟩ := hchild_dist hc
    refine ⟨hc_lt, ?_, fun w hw => rocSubNodes_trans hT (rocSubNodes_parent_mem hT r hpar hc) hw⟩
    intro hu_in
    simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
    have hle := dist_le_of_mem_treePath hT hu_in
    wr_omega
  · intro c₁ hc₁ c₂ hc₂ hne h₁ h₂
    obtain ⟨_, hd₁, ha₁⟩ := hchild_dist hc₁
    obtain ⟨_, hd₂, ha₂⟩ := hchild_dist hc₂
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hp := treePath_isPath hT r w
    -- Both `c₁` and `c₂` lie on `treePath r w` at equal distance `dist r u + 1` from `r`.
    have htake₁ := treePath_takeUntil hT hw₁
    have htake₂ := treePath_takeUntil hT hw₂
    -- Since `c₁, c₂` lie on the unique path from `r` to `w`, one must precede the other.
    have hsplit₁ := treePath_split hT hw₁
    have hmem₂ : (⟨c₂, h₂⟩ : Fin D.k) ∈
        ((treePath hT r ⟨c₁, h₁⟩).append (treePath hT ⟨c₁, h₁⟩ w)).support := by
      rw [hsplit₁]; exact hw₂
    rw [SimpleGraph.Walk.mem_support_append_iff] at hmem₂
    rcases hmem₂ with hpre | hsuf
    · have heq := eq_of_mem_treePath_of_dist_ge hT hpre (by wr_omega)
      exact hne (congrArg Fin.val heq.symm)
    · have hsplit₂ := treePath_split hT hw₂
      have hmem₁ : (⟨c₁, h₁⟩ : Fin D.k) ∈
          ((treePath hT r ⟨c₂, h₂⟩).append (treePath hT ⟨c₂, h₂⟩ w)).support := by
        rw [hsplit₂]; exact hw₁
      rw [SimpleGraph.Walk.mem_support_append_iff] at hmem₁
      rcases hmem₁ with hpre | _
      · have heq := eq_of_mem_treePath_of_dist_ge hT hpre (by wr_omega)
        exact hne (congrArg Fin.val heq)
      · -- `c₁` is on `treePath c₂ w` and `c₂` is on `treePath c₁ w`: contradicts `IsPath`!
        have hdrop := treePath_dropUntil hT hw₁
        have hpath_c1w : (treePath hT ⟨c₁, h₁⟩ w).IsPath := treePath_isPath hT _ _
        have hlen_le1 : D.tree.dist ⟨c₂, h₂⟩ w ≤ D.tree.dist ⟨c₁, h₁⟩ w := by
          have := dist_add_dist_of_mem_treePath hT hsuf
          wr_omega
        have h1 := dist_add_dist_of_mem_treePath hT hw₁
        have h2 := dist_add_dist_of_mem_treePath hT hw₂
        have h3 := dist_add_dist_of_mem_treePath hT hsuf
        have h0 : D.tree.dist ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ = 0 := by wr_omega
        have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (fun hnr => hnr (hT.connected _ _))
        exact hne (congrArg Fin.val heq)
  · intro w hw
    simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      -- Take the vertex immediately following `u` on `treePath r w` (i.e. on `treePath u w`).
      cases hq : treePath hT u w with
      | nil => exact absurd rfl hwu
      | @cons _ c _ huc rest =>
        have hpc : par.getD c.1 0 = u.1 := by
          have hc_on : c ∈ (treePath hT r w).support := by
            rw [← treePath_split hT hw, hq, SimpleGraph.Walk.mem_support_append_iff]
            exact Or.inr (List.mem_cons_of_mem _ rest.start_mem_support)
          have hdist_r : D.tree.dist r u + D.tree.dist u w = D.tree.dist r w :=
            dist_add_dist_of_mem_treePath hT hw
          have hq_len : (SimpleGraph.Walk.cons huc rest).length = D.tree.dist u w := by
            rw [← hq]; exact treePath_length_eq_dist hT u w
          have hrest_p : rest.IsPath := (hq ▸ treePath_isPath hT u w).of_cons
          have hrest_len : rest.length = D.tree.dist c w := by
            rw [treePath_unique hT hrest_p]; exact treePath_length_eq_dist hT c w
          have hdist_c : D.tree.dist r c + D.tree.dist c w = D.tree.dist r w :=
            dist_add_dist_of_mem_treePath hT hc_on
          have hstep_d : D.tree.dist r u + 1 = D.tree.dist r c := by
            simp only [SimpleGraph.Walk.length_cons] at hq_len; wr_omega
          have hc_ne_r : c ≠ r := by
            intro hcr; subst hcr; simp at hstep_d
          obtain ⟨hp_lt, hadj_p, hdist_p⟩ := hpar.2 c hc_ne_r
          obtain ⟨p₀, _, huniq_p⟩ := exists_unique_parent hT r c hc_ne_r
          have hu_p0 : u = p₀ := huniq_p u ⟨huc, by wr_omega⟩
          have hpar_p0 : (⟨par.getD c.1 0, hp_lt⟩ : Fin D.k) = p₀ :=
            huniq_p ⟨par.getD c.1 0, hp_lt⟩ ⟨hadj_p, by wr_omega⟩
          exact congrArg Fin.val (hpar_p0.trans hu_p0.symm)
        have hc_ne_r : c.1 ≠ r.1 := by
          intro hcr
          have hc_eq : c = r := Fin.ext hcr
          have hlen_u : D.tree.dist r u = 0 := by
            have h1 := dist_add_dist_of_mem_treePath hT hw
            have hq_len : (SimpleGraph.Walk.cons huc rest).length = D.tree.dist u w := by
              rw [← hq]; exact treePath_length_eq_dist hT u w
            have hrest_p : rest.IsPath := (hq ▸ treePath_isPath hT u w).of_cons
            have hrest_len : rest.length = D.tree.dist c w := by
              rw [treePath_unique hT hrest_p]; exact treePath_length_eq_dist hT c w
            have hcw : D.tree.dist c w = D.tree.dist r w := by rw [hc_eq]
            simp only [SimpleGraph.Walk.length_cons] at hq_len; wr_omega
          have : r = u := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hlen_u).resolve_right
            (fun hnr => hnr (hT.connected r u))
          exact huc.ne (this.symm.trans hc_eq.symm)
        refine ⟨c.1, mem_childrenFun_iff.mpr ⟨c.2, hc_ne_r, hpc⟩, c.2, ?_⟩
        simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← treePath_split hT hw, hq, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inr (List.mem_cons_of_mem _ rest.start_mem_support)

/-- Root subtree covers all vertices `< G.n` and all edges `< G.m`, with `adj = G.adj`. -/
theorem rocSubGraphOrig_root {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1) :
    rocSubV hD.2.2.1 r r = Finset.range G.n ∧
    rocSubE G hD.2.2.1 r dist high r = Finset.range G.m ∧
    (rocSubGraphOrig G hD.2.2.1 r dist high r).adj = G.adj := by
  have hV : rocSubV hD.2.2.1 r r = Finset.range G.n := by
    ext v
    simp only [rocSubV, rocSubNodes_root, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨w, hv⟩; exact hD.2.2.2.2.1 w v hv
    · intro hv; exact hD.2.2.2.2.2.1 v hv
  have hE : rocSubE G hD.2.2.1 r dist high r = Finset.range G.m := by
    ext j
    simp only [rocSubE, rocSubNodes_root, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, mem_ownedEdgeIdsFun_iff, Finset.mem_range]
    constructor
    · rintro ⟨_, hj, _⟩; exact hj
    · intro hj
      have hown := rocEdgeOwner_mem_bag hG hD r hdist hhigh hj
      exact ⟨⟨rocEdgeOwner dist high (G.edges.getD j (0, 0)), hown.1⟩, hj, rfl⟩
  refine ⟨hV, hE, ?_⟩
  ext a b
  change (a ≠ b ∧ ∃ e ∈ (rocSubE G hD.2.2.1 r dist high r).toList.map
      (fun j => G.edges.getD j (0, 0)), Joins e a b) ↔
    (a ≠ b ∧ ∃ e ∈ G.edges, Joins e a b)
  constructor
  · rintro ⟨hne, e, he, hj⟩
    obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp he
    have hj_lt : j < G.m := Finset.mem_range.mp (hE ▸ Finset.mem_toList.mp hj_mem)
    exact ⟨hne, G.edges.getD j (0, 0), by rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt, hj⟩
  · rintro ⟨hne, e, he, hj⟩
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨hne, G.edges[j]'hj_lt, List.mem_map.mpr ⟨j, ?_, List.getD_eq_getElem _ _ hj_lt⟩, hj⟩
    exact Finset.mem_toList.mpr (hE ▸ Finset.mem_range.mpr hj_lt)

/-- Every vertex in `rocSubV u` is `< G.n`, every edge in `rocSubE u` is `< G.m` with both
endpoints in `rocSubV u`, and `(rocSubGraphOrig u).adj ≤ G.adj`. -/
theorem rocSubGraphOrig_basic {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1) (u : Fin D.k) :
    rocSubV hD.2.2.1 r u ⊆ Finset.range G.n ∧
    rocSubE G hD.2.2.1 r dist high u ⊆ Finset.range G.m ∧
    (∀ j ∈ rocSubE G hD.2.2.1 r dist high u,
      (G.edges.getD j (0, 0)).1 ∈ rocSubV hD.2.2.1 r u ∧
      (G.edges.getD j (0, 0)).2 ∈ rocSubV hD.2.2.1 r u) ∧
    (rocSubGraphOrig G hD.2.2.1 r dist high u).IsValid ∧
    (∀ a b, (rocSubGraphOrig G hD.2.2.1 r dist high u).adj.Adj a b → G.adj.Adj a b) := by
  have hV : rocSubV hD.2.2.1 r u ⊆ Finset.range G.n := by
    intro v hv
    obtain ⟨w, _, hvw⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_range.mpr (hD.2.2.2.2.1 w v hvw)
  have hE : rocSubE G hD.2.2.1 r dist high u ⊆ Finset.range G.m := by
    intro j hj
    obtain ⟨w, _, hjw⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_range.mpr (mem_ownedEdgeIdsFun_iff.mp (List.mem_toFinset.mp hjw)).1
  have hE_end : ∀ j ∈ rocSubE G hD.2.2.1 r dist high u,
      (G.edges.getD j (0, 0)).1 ∈ rocSubV hD.2.2.1 r u ∧
      (G.edges.getD j (0, 0)).2 ∈ rocSubV hD.2.2.1 r u := by
    intro j hj
    obtain ⟨w, hw_sub, hjw⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hj_lt, hown_eq⟩ := mem_ownedEdgeIdsFun_iff.mp (List.mem_toFinset.mp hjw)
    have hmem := rocEdgeOwner_mem_bag hG hD r hdist hhigh hj_lt
    dsimp only at hmem
    rw [hown_eq] at hmem
    exact ⟨Finset.mem_biUnion.mpr ⟨w, hw_sub, hmem.2.1⟩,
      Finset.mem_biUnion.mpr ⟨w, hw_sub, hmem.2.2⟩⟩
  have hval : (rocSubGraphOrig G hD.2.2.1 r dist high u).IsValid := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj_sub := Finset.mem_toList.mp hj
    have hend := hE_end j hj_sub
    exact ⟨Finset.mem_range.mp (hV hend.1), Finset.mem_range.mp (hV hend.2)⟩
  have hadj : ∀ a b, (rocSubGraphOrig G hD.2.2.1 r dist high u).adj.Adj a b → G.adj.Adj a b := by
    rintro a b ⟨hne, e, he, hj⟩
    obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp he
    have hj_lt : j < G.m := Finset.mem_range.mp (hE (Finset.mem_toList.mp hj_mem))
    exact ⟨hne, G.edges.getD j (0, 0), by rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt, hj⟩
  exact ⟨hV, hE, hE_end, hval, hadj⟩

/-- Running intersection at a bag `u`: for any child `c` of `u`, `rocSubV c ∩ D.bag u = S_c`, and
for distinct children `c₁ ≠ c₂`, `rocSubV c₁ ∩ rocSubV c₂ ⊆ D.bag u`. -/
theorem rocSubV_child_inter {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {par high : List ℕ}
    (hpar : IsParentArray D r par)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    (u : Fin D.k) :
    (∀ c ∈ childrenFun par r.1 D.k u.1, ∀ hc : c < D.k,
      (sepFun X r.1 high (bagFun D) c).toFinset ⊆ rocSubV hD.2.2.1 r ⟨c, hc⟩ ∧
      rocSubV hD.2.2.1 r ⟨c, hc⟩ ∩ D.bag u.1 = (sepFun X r.1 high (bagFun D) c).toFinset) ∧
    (∀ c₁ ∈ childrenFun par r.1 D.k u.1, ∀ c₂ ∈ childrenFun par r.1 D.k u.1, c₁ ≠ c₂ →
      ∀ (h₁ : c₁ < D.k) (h₂ : c₂ < D.k),
        rocSubV hD.2.2.1 r ⟨c₁, h₁⟩ ∩ rocSubV hD.2.2.1 r ⟨c₂, h₂⟩ ⊆ D.bag u.1) := by
  classical
  have hT := hD.2.2.1
  have hsep_eq : ∀ {c : ℕ} (hc_mem : c ∈ childrenFun par r.1 D.k u.1) (hc : c < D.k),
      (sepFun X r.1 high (bagFun D) c).toFinset = D.bag c ∩ D.bag u.1 := by
    intro c hc_mem hc
    obtain ⟨_, hne, hpc⟩ := mem_childrenFun_iff.mp hc_mem
    have hne' : (⟨c, hc⟩ : Fin D.k) ≠ r := fun h => hne (congrArg Fin.val h)
    rw [sepFun_nonroot_toFinset hD r hpar hhigh hne', hpc]
  -- Helper: if `v ∈ D.bag w₁` and `v ∈ D.bag w₂`, then `v ∈ D.bag x` for any `x` on `treePath w₁ w₂`.
  have hbag_path : ∀ {v : ℕ} {w₁ w₂ x : Fin D.k},
      v ∈ D.bag w₁.1 → v ∈ D.bag w₂.1 → x ∈ (treePath hT w₁ w₂).support → v ∈ D.bag x.1 := by
    intro v w₁ w₂ x h1 h2 hx
    have hv : v < G.n := hD.2.2.2.2.1 w₁ v h1
    exact treePath_subset_of_connected_induce hT (hD.2.2.2.2.2.2.2 v hv) h1 h2 x hx
  refine ⟨?_, ?_⟩
  · intro c hc_mem hc
    rw [hsep_eq hc_mem hc]
    refine ⟨fun v hv => Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, mem_rocSubNodes_self hT r ⟨c, hc⟩,
        (Finset.mem_inter.mp hv).1⟩, ?_⟩
    ext v
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hv_sub, hv_u⟩
      refine ⟨?_, hv_u⟩
      obtain ⟨w, hw_c, hv_w⟩ := Finset.mem_biUnion.mp hv_sub
      -- `c` lies on `treePath u w` since `u = par c` and `c ∈ (treePath r w).support`.
      have hcu : (⟨c, hc⟩ : Fin D.k) ∈ rocSubNodes hT r u := rocSubNodes_parent_mem hT r hpar hc_mem
      have hwu : w ∈ rocSubNodes hT r u := rocSubNodes_trans hT hcu hw_c
      simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hw_c hwu
      have hsp_u := treePath_split hT hwu
      have hc_on : (⟨c, hc⟩ : Fin D.k) ∈
          ((treePath hT r u).append (treePath hT u w)).support := by
        rw [hsp_u]; exact hw_c
      rw [SimpleGraph.Walk.mem_support_append_iff] at hc_on
      rcases hc_on with hpre | hsuf
      · exfalso
        have hdis := (rocSubNodes_child_partition hT r hpar u).1 c hc_mem
        obtain ⟨_, hu_not, _⟩ := hdis
        have := dist_le_of_mem_treePath hT hpre
        obtain ⟨_, hne, hpc⟩ := mem_childrenFun_iff.mp hc_mem
        obtain ⟨hp_lt, _, hdist_c⟩ := hpar.2 ⟨c, hc⟩ (fun h => hne (congrArg Fin.val h))
        have hu_eq : (⟨par.getD c 0, hp_lt⟩ : Fin D.k) = u := Fin.ext hpc
        rw [hu_eq] at hdist_c; wr_omega
      · exact hbag_path hv_u hv_w hsuf
    · rintro ⟨hv_c, hv_u⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, mem_rocSubNodes_self hT r ⟨c, hc⟩, hv_c⟩, hv_u⟩
  · intro c₁ hc₁ c₂ hc₂ hne h₁ h₂ v hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    obtain ⟨w₁, hw₁, hvw₁⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨w₂, hw₂, hvw₂⟩ := Finset.mem_biUnion.mp hv₂
    -- `u` lies on `treePath w₁ w₂`, because `treePath u w₁` and `treePath u w₂` meet only at `u`!
    have hdisj := (rocSubNodes_child_partition hT r hpar u).2.1 c₁ hc₁ c₂ hc₂ hne h₁ h₂
    have hsub₁ := (rocSubNodes_child_partition hT r hpar u).1 c₁ hc₁
    have hsub₂ := (rocSubNodes_child_partition hT r hpar u).1 c₂ hc₂
    have hp₁ : (treePath hT u w₁).IsPath := treePath_isPath hT u w₁
    have hp₂ : (treePath hT u w₂).IsPath := treePath_isPath hT u w₂
    -- Show `u` is the only common vertex of `treePath u w₁` and `treePath u w₂`.
    have hon_sub : ∀ {c : ℕ} (hc_m : c ∈ childrenFun par r.1 D.k u.1) (hc : c < D.k) {w x : Fin D.k},
        w ∈ rocSubNodes hT r ⟨c, hc⟩ → x ∈ (treePath hT u w).support → x ≠ u →
        x ∈ rocSubNodes hT r ⟨c, hc⟩ := by
      intro c hc_m hc w x hw hx hxu
      have hcu := rocSubNodes_parent_mem (c := ⟨c, hc⟩) hT r hpar hc_m
      have hwu := rocSubNodes_trans hT hcu hw
      simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hw hwu ⊢
      have hsp_c := treePath_split hT hw
      have hx_rw : x ∈ (treePath hT r w).support := by
        rw [← treePath_split hT hwu, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr hx
      obtain ⟨_, hne_r, hpc⟩ := mem_childrenFun_iff.mp hc_m
      obtain ⟨hp_lt, hadj_c, hdist_c⟩ := hpar.2 ⟨c, hc⟩ (fun h => hne_r (congrArg Fin.val h))
      have hu_eq : (⟨par.getD c 0, hp_lt⟩ : Fin D.k) = u := Fin.ext hpc
      rw [hu_eq] at hadj_c hdist_c
      have hdist_u_x : D.tree.dist r u < D.tree.dist r x := by
        have h1 := dist_add_dist_of_mem_treePath hT hwu
        have h2 := dist_add_dist_of_mem_treePath hT hx
        have h3 := dist_add_dist_of_mem_treePath hT hx_rw
        have hxu_pos : 0 < D.tree.dist u x := by
          by_contra h0
          have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp (by wr_omega)).resolve_right
            (fun hnr => hnr (hT.connected u x))
          exact hxu heq.symm
        have hsp_x := treePath_split hT hx_rw
        have hxu_mem : u ∈ (treePath hT r x).support := by
          have hmem_u : u ∈ ((treePath hT r x).append (treePath hT x w)).support := by
            rw [hsp_x]; exact hwu
          rw [SimpleGraph.Walk.mem_support_append_iff] at hmem_u
          rcases hmem_u with hpre | hsuf
          · exact hpre
          · exfalso
            have h4 := dist_add_dist_of_mem_treePath hT hsuf
            have hux_pos : 0 < D.tree.dist x u := by
              rw [SimpleGraph.dist_comm]; exact hxu_pos
            wr_omega
        have h4 := dist_add_dist_of_mem_treePath hT hxu_mem
        wr_omega
      have hx_sp : x ∈ ((treePath hT r ⟨c, hc⟩).append (treePath hT ⟨c, hc⟩ w)).support := by
        rw [hsp_c]; exact hx_rw
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx_sp
      rcases hx_sp with hpre | hsuf
      · have hle := dist_le_of_mem_treePath hT hpre
        have heq := eq_of_mem_treePath_of_dist_ge hT hpre (by wr_omega)
        subst heq; exact SimpleGraph.Walk.end_mem_support _
      · have hsp_x := treePath_split hT hx_rw
        have hc_on_x : (⟨c, hc⟩ : Fin D.k) ∈
            ((treePath hT r x).append (treePath hT x w)).support := by
          rw [hsp_x]; exact hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hc_on_x
        rcases hc_on_x with hpre | hsuf'
        · exact hpre
        · have h1 := dist_add_dist_of_mem_treePath hT hsuf'
          have h2 := dist_add_dist_of_mem_treePath hT hsuf
          have h0 : D.tree.dist x ⟨c, hc⟩ = 0 := by wr_omega
          have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (fun hnr => hnr (hT.connected x ⟨c, hc⟩))
          subst heq; exact SimpleGraph.Walk.end_mem_support _
    have hconcat_path : ((treePath hT u w₁).reverse.append (treePath hT u w₂)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      have hnd₁ : (treePath hT u w₁).reverse.support.Nodup := hp₁.reverse.support_nodup
      have hnd₂ : (treePath hT u w₂).support.tail.Nodup := hp₂.support_nodup.tail
      rw [List.nodup_append]
      refine ⟨hnd₁, hnd₂, ?_⟩
      intro x hx₁ y hy₂ hEq
      subst hEq
      have hx₁' : x ∈ (treePath hT u w₁).support := by
        simpa [SimpleGraph.Walk.support_reverse] using hx₁
      have hx₂' : x ∈ (treePath hT u w₂).support := List.mem_of_mem_tail hy₂
      have hxu : x ≠ u := by
        intro hEq
        have hcons : (treePath hT u w₂).support = u :: (treePath hT u w₂).support.tail := by
          cases treePath hT u w₂ <;> rfl
        have hnd_full := hp₂.support_nodup
        rw [hcons, List.nodup_cons] at hnd_full
        exact hnd_full.1 (hEq ▸ hy₂)
      exact Finset.disjoint_left.mp hdisj
        (hon_sub hc₁ h₁ hw₁ hx₁' hxu) (hon_sub hc₂ h₂ hw₂ hx₂' hxu)
    have huniq := treePath_unique hT hconcat_path
    have hu_on : u ∈ (treePath hT w₁ w₂).support := by
      rw [← huniq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    exact hbag_path hvw₁ hvw₂ hu_on

/-- Partition of `rocSubV u` and `rocSubE u` into bag `u` plus its children `C_u`. -/
theorem rocSubVE_partition {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {par dist high : List ℕ}
    (hpar : IsParentArray D r par)
    (u : Fin D.k) :
    let C := childrenFun par r.1 D.k u.1
    have hC_lt : ∀ i < C.length, C.getD i 0 < D.k := fun i hi =>
      (mem_childrenFun_iff (par := par) (root := r.1) (k := D.k) (u := u.1).mp
        (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).1
    (∀ i (hi : i < C.length),
      Disjoint (rocSubE G hD.2.2.1 r dist high ⟨C.getD i 0, hC_lt i hi⟩)
        (ownedEdgeIdsFun G dist high u.1).toFinset) ∧
    (∀ i (hi : i < C.length) j (hj : j < C.length), i ≠ j →
      Disjoint (rocSubE G hD.2.2.1 r dist high ⟨C.getD i 0, hC_lt i hi⟩)
        (rocSubE G hD.2.2.1 r dist high ⟨C.getD j 0, hC_lt j hj⟩)) ∧
    rocSubV hD.2.2.1 r u = D.bag u.1 ∪
      (Finset.range C.length).biUnion (fun i =>
        if hi : i < C.length then rocSubV hD.2.2.1 r ⟨C.getD i 0, hC_lt i hi⟩ else ∅) ∧
    rocSubE G hD.2.2.1 r dist high u = (ownedEdgeIdsFun G dist high u.1).toFinset ∪
      (Finset.range C.length).biUnion (fun i =>
        if hi : i < C.length then rocSubE G hD.2.2.1 r dist high ⟨C.getD i 0, hC_lt i hi⟩ else ∅) := by
  classical
  intro C hC_lt
  have hT := hD.2.2.1
  have hpart := rocSubNodes_child_partition hT r hpar u
  have hC_nd : C.Nodup := childrenFun_nodup par r.1 D.k u.1
  have hC_mem : ∀ {i : ℕ} (hi : i < C.length), C.getD i 0 ∈ C := fun hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hown_disj : ∀ {a b : Fin D.k}, a ≠ b →
      Disjoint (ownedEdgeIdsFun G dist high a.1).toFinset
        (ownedEdgeIdsFun G dist high b.1).toFinset := by
    intro a b hab
    rw [Finset.disjoint_left]; intro j hja hjb
    have ha := (mem_ownedEdgeIdsFun_iff.mp (List.mem_toFinset.mp hja)).2
    have hb := (mem_ownedEdgeIdsFun_iff.mp (List.mem_toFinset.mp hjb)).2
    exact hab (Fin.ext (ha.symm.trans hb))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.disjoint_left]; intro j hjc hju
    obtain ⟨w, hw_c, hjw⟩ := Finset.mem_biUnion.mp hjc
    have hwu : w ≠ u := by
      intro hEq; subst hEq
      exact (hpart.1 _ (hC_mem hi)).2.1 hw_c
    exact Finset.disjoint_left.mp (hown_disj hwu) hjw hju
  · intro i hi j hj hij
    have hne : C.getD i 0 ≠ C.getD j 0 := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro hEq; exact hij ((List.Nodup.getElem_inj_iff hC_nd).mp hEq)
    have hnd_disj := hpart.2.1 _ (hC_mem hi) _ (hC_mem hj) hne (hC_lt i hi) (hC_lt j hj)
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨w₁, hw₁, hew₁⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨w₂, hw₂, hew₂⟩ := Finset.mem_biUnion.mp he₂
    have hw_ne : w₁ ≠ w₂ := fun hEq => Finset.disjoint_left.mp hnd_disj hw₁ (hEq ▸ hw₂)
    exact Finset.disjoint_left.mp (hown_disj hw_ne) hew₁ hew₂
  · ext v
    simp only [rocSubV, Finset.mem_biUnion, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨w, hw, hvw⟩
      rcases hpart.2.2 w hw with rfl | ⟨c, hc_mem, hc_lt, hwc⟩
      · exact Or.inl hvw
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
        refine Or.inr ⟨i, hi, ?_⟩
        split_ifs
        · rw [Finset.mem_biUnion]
          refine ⟨w, ?_, hvw⟩
          have hget : C.getD i 0 = C[i]'hi := List.getD_eq_getElem _ _ hi
          exact (show (⟨C.getD i 0, _⟩ : Fin D.k) = ⟨C[i]'hi, hc_lt⟩ from Fin.ext hget) ▸ hwc
        · exact absurd hi ‹_›
    · rintro (hvu | ⟨i, hi, hvc⟩)
      · exact ⟨u, mem_rocSubNodes_self hT r u, hvu⟩
      · split_ifs at hvc
        rw [Finset.mem_biUnion] at hvc
        obtain ⟨w, hwc, hvw⟩ := hvc
        exact ⟨w, (hpart.1 _ (hC_mem hi)).2.2 hwc, hvw⟩
  · ext e
    simp only [rocSubE, Finset.mem_biUnion, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨w, hw, hew⟩
      rcases hpart.2.2 w hw with rfl | ⟨c, hc_mem, hc_lt, hwc⟩
      · exact Or.inl hew
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
        refine Or.inr ⟨i, hi, ?_⟩
        split_ifs
        · rw [Finset.mem_biUnion]
          refine ⟨w, ?_, hew⟩
          have hget : C.getD i 0 = C[i]'hi := List.getD_eq_getElem _ _ hi
          exact (show (⟨C.getD i 0, _⟩ : Fin D.k) = ⟨C[i]'hi, hc_lt⟩ from Fin.ext hget) ▸ hwc
        · exact absurd hi ‹_›
    · rintro (heu | ⟨i, hi, hec⟩)
      · exact ⟨u, mem_rocSubNodes_self hT r u, heu⟩
      · split_ifs at hec
        rw [Finset.mem_biUnion] at hec
        obtain ⟨w, hwc, hew⟩ := hec
        exact ⟨w, (hpart.1 _ (hC_mem hi)).2.2 hwc, hew⟩

/-! ## Section 3: Bag-step assembly, folio transfer, `m`-linkedness, and clique transfer -/

/-- Helper: shortcut `k` pairwise vertex-disjoint `(Z₁, Z₂)`-paths from `G` into
`addCliqueGraph H S` keeping every vertex inside `U`, whenever every exit from `U` goes through
`S` and every edge of `G[U]` missing from `H` has both endpoints in `S`. -/
theorem rocShortcutDisjointPathsIn {G H : Graph} {U S Z₁ Z₂ : Finset ℕ} {k : ℕ}
    (hHn : H.n = G.n) (hU : U ⊆ Finset.range G.n) (hZ₁ : Z₁ ⊆ U) (hZ₂ : Z₂ ⊆ U)
    (hexit : ∀ u v, G.adj.Adj u v → u ∈ U → v ∉ U → u ∈ S)
    (hinside : ∀ u v, G.adj.Adj u v → u ∈ U → v ∈ U → ¬ H.adj.Adj u v → u ∈ S ∧ v ∈ S)
    (hdp : G.HasDisjointPaths Z₁ Z₂ k) :
    ∃ Q : Fin k → (addCliqueGraph H S).XYPath Z₁ Z₂,
      (∀ i j, i ≠ j → ∀ v, v ∈ (Q i).walk.support → v ∉ (Q j).walk.support) ∧
      (∀ i, ∀ v ∈ (Q i).walk.support, v ∈ U) := by
  classical
  obtain ⟨P, hPdisj⟩ := hdp
  have hfirst_hit : ∀ {x y : ℕ} (q : G.adj.Walk x y), x ∉ U → y ∈ U →
      ∃ (z : ℕ) (hz : z ∈ q.support) (p_last : ℕ), z ∈ U ∧ p_last ∉ U ∧ G.adj.Adj p_last z := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy hx
    | @cons x₁ x₂ _ h12 rest ih =>
      intro hx₁ hy
      by_cases hx₂ : x₂ ∈ U
      · exact ⟨x₂, List.mem_cons_of_mem _ rest.start_mem_support, x₁, hx₂, hx₁, h12⟩
      · obtain ⟨z, hz, p, hzU, hpU, hpz⟩ := ih hx₂ hy
        exact ⟨z, List.mem_cons_of_mem _ hz, p, hzU, hpU, hpz⟩
  have hshort : ∀ (n : ℕ) {a b : ℕ} (w : G.adj.Walk a b), w.length ≤ n → a ∈ U → b ∈ U →
      ∃ w' : (addCliqueGraph H S).adj.Walk a b, ∀ v ∈ w'.support, v ∈ w.support ∧ v ∈ U := by
    intro n
    induction n with
    | zero =>
      intro a b w hlen ha _
      cases w with
      | nil =>
        exact ⟨.nil, fun v hv => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          subst hv; exact ⟨List.mem_cons_self, ha⟩⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a b w hlen ha hb
      cases w with
      | nil =>
        exact ⟨.nil, fun v hv => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          subst hv; exact ⟨List.mem_cons_self, ha⟩⟩
      | @cons _ a₂ _ hadj rest =>
        have hlen_r : rest.length ≤ n := by simp at hlen; wr_omega
        by_cases ha₂ : a₂ ∈ U
        · obtain ⟨w', hw'⟩ := ih rest hlen_r ha₂ hb
          have hstep : (addCliqueGraph H S).adj.Adj a a₂ := by
            rw [addCliqueGraph_adj_iff]
            by_cases hH : H.adj.Adj a a₂
            · exact Or.inl hH
            · obtain ⟨h1, h2⟩ := hinside a a₂ hadj ha ha₂ hH
              exact Or.inr ⟨hadj.ne, h1, h2, hHn.symm ▸ Finset.mem_range.mp (hU ha),
                hHn.symm ▸ Finset.mem_range.mp (hU ha₂)⟩
          refine ⟨.cons hstep w', fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hvr
          · exact ⟨List.mem_cons_self, ha⟩
          · exact ⟨List.mem_cons_of_mem _ (hw' v hvr).1, (hw' v hvr).2⟩
        · have haS : a ∈ S := hexit a a₂ hadj ha ha₂
          obtain ⟨y, hyS, p_last, hyU, hp_notU, hpy⟩ := hfirst_hit rest ha₂ hb
          have hyS_mem : y ∈ S := hexit y p_last hpy.symm hyU hp_notU
          let suf := rest.dropUntil y hyS
          have hsuf_len : suf.length ≤ n :=
            le_trans (SimpleGraph.Walk.length_dropUntil_le_length rest hyS) hlen_r
          obtain ⟨w', hw'⟩ := ih suf hsuf_len hyU hb
          have hw'_sub : ∀ v ∈ w'.support, v ∈ (SimpleGraph.Walk.cons hadj rest).support ∧ v ∈ U := by
            intro v hv
            have h1 := hw' v hv
            exact ⟨List.mem_cons_of_mem _ (rest.support_dropUntil_subset_support hyS h1.1), h1.2⟩
          by_cases hay : a = y
          · subst hay; exact ⟨w', hw'_sub⟩
          · have hstep : (addCliqueGraph H S).adj.Adj a y :=
              (addCliqueGraph_adj_iff S).mpr (Or.inr ⟨hay, haS, hyS_mem,
                hHn.symm ▸ Finset.mem_range.mp (hU ha), hHn.symm ▸ Finset.mem_range.mp (hU hyU)⟩)
            refine ⟨.cons hstep w', fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with rfl | hvr
            · exact ⟨List.mem_cons_self, ha⟩
            · exact hw'_sub v hvr
  have hex_Q : ∀ i : Fin k, ∃ q : (addCliqueGraph H S).XYPath Z₁ Z₂,
      ∀ v ∈ q.walk.support, v ∈ (P i).walk.support ∧ v ∈ U := by
    intro i
    obtain ⟨w', hw'⟩ := hshort (P i).walk.length (P i).walk le_rfl
      (hZ₁ (P i).start_mem) (hZ₂ (P i).finish_mem)
    exact ⟨⟨(P i).start, (P i).finish, (P i).start_mem, (P i).finish_mem, w'.toPath.1, w'.toPath.2⟩,
      fun v hv => hw' v (w'.support_toPath_subset_support hv)⟩
  choose Q hQ using hex_Q
  exact ⟨Q, fun i j hij v hvi hvj => hPdisj i j hij v (hQ i v hvi).1 (hQ j v hvj).1,
    fun i v hv => (hQ i v hv).2⟩

/-- Renumbered vertex list for subtree `u`: bag `u` occupies `0..|B_u| - 1`, followed by the
sorted private subtree vertices `rocSubV u \ D.bag u`. -/
noncomputable def rocSubVertList {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k) : List ℕ :=
  bagFun D u.1 ++ (rocSubV hT r u \ D.bag u.1).sort (· ≤ ·)

theorem rocSubVertList_nodup {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k)
    (hBnd : (bagFun D u.1).Nodup) : (rocSubVertList hT r u).Nodup := by
  unfold rocSubVertList
  rw [List.nodup_append]
  refine ⟨hBnd, Finset.sort_nodup _ _, fun a ha b hb hEq => ?_⟩
  subst hEq
  rw [Finset.mem_sort, Finset.mem_sdiff] at hb
  exact hb.2 ((mem_bag_iff_mem_bagFun D u.1 a).mpr ha)

theorem rocSubVertList_toFinset {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k) :
    (rocSubVertList hT r u).toFinset = rocSubV hT r u := by
  ext v
  simp only [rocSubVertList, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    Finset.mem_sort, Finset.mem_sdiff]
  constructor
  · rintro (hb | ⟨hs, _⟩)
    · exact Finset.mem_biUnion.mpr ⟨u, mem_rocSubNodes_self hT r u,
        (mem_bag_iff_mem_bagFun D u.1 v).mpr hb⟩
    · exact hs
  · intro hv
    by_cases hb : v ∈ D.bag u.1
    · exact Or.inl ((mem_bag_iff_mem_bagFun D u.1 v).mp hb)
    · exact Or.inr ⟨hv, hb⟩

theorem rocSubVertList_idxOf_bag {D : TreeDecomp} (hT : D.tree.IsTree) (r u : Fin D.k)
    {v : ℕ} (hv : v ∈ bagFun D u.1) :
    (rocSubVertList hT r u).idxOf v = (bagFun D u.1).idxOf v := by
  unfold rocSubVertList
  have hlt : (bagFun D u.1).idxOf v < (bagFun D u.1).length := List.idxOf_lt_length_of_mem hv
  have h1 := List.getElem_idxOf hlt
  have hgo : ∀ (L₁ L₂ : List ℕ), v ∈ L₁ → (L₁ ++ L₂).idxOf v = L₁.idxOf v := by
    intro L₁ L₂ hmem
    induction L₁ with
    | nil => simp at hmem
    | cons a tl ih =>
      simp only [List.cons_append, List.idxOf_cons]
      by_cases hva : a == v
      · simp [hva]
      · have hne : v ≠ a := fun h => by subst h; simp at hva
        have htl : v ∈ tl := (List.mem_cons.mp hmem).resolve_left hne
        simp [hva, ih htl]
  exact hgo _ _ hv

/-- Renumbered subtree graph `G_u` on `0..(rocSubV u).card - 1` (with bag `u` occupying
`0..|B_u| - 1` and private vertices occupying `|B_u|..(rocSubV u).card - 1`). -/
noncomputable def rocSubGraph (G : Graph) {D : TreeDecomp} (hT : D.tree.IsTree) (r : Fin D.k)
    (dist high : List ℕ) (u : Fin D.k) : Graph where
  n := (rocSubVertList hT r u).length
  edges := (rocSubE G hT r dist high u).toList.map fun j =>
    let e := G.edges.getD j (0, 0)
    ((rocSubVertList hT r u).idxOf e.1, (rocSubVertList hT r u).idxOf e.2)

theorem rocSubGraph_isValid {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1) (u : Fin D.k) :
    (rocSubGraph G hD.2.2.1 r dist high u).IsValid := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have hend := (rocSubGraphOrig_basic hG hD r hdist hhigh u).2.2.1 j (Finset.mem_toList.mp hj)
  have h1 : (G.edges.getD j (0, 0)).1 ∈ rocSubVertList hD.2.2.1 r u :=
    List.mem_toFinset.mp (rocSubVertList_toFinset hD.2.2.1 r u ▸ hend.1)
  have h2 : (G.edges.getD j (0, 0)).2 ∈ rocSubVertList hD.2.2.1 r u :=
    List.mem_toFinset.mp (rocSubVertList_toFinset hD.2.2.1 r u ▸ hend.2)
  exact ⟨List.idxOf_lt_length_of_mem h1, List.idxOf_lt_length_of_mem h2⟩

theorem rocSubGraph_adj_iff {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    {u : Fin D.k} (hBnd : (bagFun D u.1).Nodup) {x y : ℕ} :
    (rocSubGraph G hD.2.2.1 r dist high u).adj.Adj x y ↔
      x < (rocSubVertList hD.2.2.1 r u).length ∧ y < (rocSubVertList hD.2.2.1 r u).length ∧
      x ≠ y ∧ ∃ j ∈ rocSubE G hD.2.2.1 r dist high u,
        Joins (G.edges.getD j (0, 0))
          ((rocSubVertList hD.2.2.1 r u).getD x 0) ((rocSubVertList hD.2.2.1 r u).getD y 0) := by
  wr_set L := rocSubVertList hD.2.2.1 r u
  have hLnd : L.Nodup := rocSubVertList_nodup hD.2.2.1 r u hBnd
  have hLfin : L.toFinset = rocSubV hD.2.2.1 r u := rocSubVertList_toFinset hD.2.2.1 r u
  have hval := rocSubGraph_isValid hG hD r hdist hhigh u
  constructor
  · intro hadj
    have hlt := hval.adj_lt hadj
    rcases hadj with ⟨hne, e, he, hj⟩
    obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp he
    have hj_sub := Finset.mem_toList.mp hj_mem
    have hend := (rocSubGraphOrig_basic hG hD r hdist hhigh u).2.2.1 j hj_sub
    have h1 : (G.edges.getD j (0, 0)).1 ∈ L := List.mem_toFinset.mp (hLfin ▸ hend.1)
    have h2 : (G.edges.getD j (0, 0)).2 ∈ L := List.mem_toFinset.mp (hLfin ▸ hend.2)
    refine ⟨hlt.1, hlt.2, hne, j, hj_sub, ?_⟩
    rcases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨by rw [← hx]; exact (getD_idxOf_of_mem h1).symm,
        by rw [← hy]; exact (getD_idxOf_of_mem h2).symm⟩
    · exact Or.inr ⟨by rw [← hx]; exact (getD_idxOf_of_mem h1).symm,
        by rw [← hy]; exact (getD_idxOf_of_mem h2).symm⟩
  · rintro ⟨hx, hy, hne, j, hj_sub, hj⟩
    refine ⟨hne, _, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj_sub, rfl⟩, ?_⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by dsimp only; rw [h1, idxOf_getD_of_nodup hLnd hx],
        by dsimp only; rw [h2, idxOf_getD_of_nodup hLnd hy]⟩
    · exact Or.inr ⟨by dsimp only; rw [h1, idxOf_getD_of_nodup hLnd hy],
        by dsimp only; rw [h2, idxOf_getD_of_nodup hLnd hx]⟩

/-- A `K_h`-minor in `rocSubGraph u` directly yields a `K_h`-minor in `G`. -/
theorem hasMinor_G_of_rocSubGraph {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    {u : Fin D.k} (hBnd : (bagFun D u.1).Nodup) {h : ℕ}
    (hmin : (completeGraph h).HasMinor (rocSubGraph G hD.2.2.1 r dist high u)) :
    (completeGraph h).HasMinor G := by
  classical
  wr_set L := rocSubVertList hD.2.2.1 r u
  have hLnd : L.Nodup := rocSubVertList_nodup hD.2.2.1 r u hBnd
  have hLfin : L.toFinset = rocSubV hD.2.2.1 r u := rocSubVertList_toFinset hD.2.2.1 r u
  have hbasic := rocSubGraphOrig_basic hG hD r hdist hhigh u
  have hLlt : ∀ x < L.length, L.getD x 0 < G.n := fun x hx => by
    have hm : L.getD x 0 ∈ L := by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    exact Finset.mem_range.mp (hbasic.1 (hLfin ▸ List.mem_toFinset.mpr hm))
  have hadj_map : ∀ {x y : ℕ},
      (rocSubGraph G hD.2.2.1 r dist high u).adj.Adj x y → G.adj.Adj (L.getD x 0) (L.getD y 0) := by
    intro x y hxy
    obtain ⟨hx, hy, hne, j, hj_sub, hj⟩ := (rocSubGraph_adj_iff hG hD r hdist hhigh hBnd).mp hxy
    have hj_lt : j < G.m := Finset.mem_range.mp (hbasic.2.1 hj_sub)
    have hne' : L.getD x 0 ≠ L.getD y 0 := fun hEq =>
      hne (injOn_getD_of_nodup hLnd (Finset.mem_range.mpr hx) (Finset.mem_range.mpr hy) hEq)
    exact ⟨hne', G.edges.getD j (0, 0), by rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt, hj⟩
  obtain ⟨M, hM⟩ := hmin
  have hex_e : ∀ j : Fin (completeGraph h).m, ∃ idx : Fin G.m,
      ∃ a ∈ (M.branch.getD ((completeGraph h).edge j).1 []).map (fun x => L.getD x 0),
      ∃ b ∈ (M.branch.getD ((completeGraph h).edge j).2 []).map (fun x => L.getD x 0),
        Joins (G.edge idx) a b := by
    intro j
    obtain ⟨hm, x, hx, y, hy, hj⟩ := hM.2.2.2.2.2 j
    have hlt := completeGraph_isValid h _ (List.getElem_mem j.2)
    have hne_end : ((completeGraph h).edge j).1 ≠ ((completeGraph h).edge j).2 :=
      (completeGraph_isSimple h).2.1 _ (List.getElem_mem j.2)
    have hxy_ne : x ≠ y := fun hEq =>
      Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt.1 _ hlt.2 hne_end) hx (hEq ▸ hy)
    have hxy_adj : (rocSubGraph G hD.2.2.1 r dist high u).adj.Adj x y :=
      ⟨hxy_ne, _, List.getElem_mem hm, hj⟩
    obtain ⟨_, e, he_mem, hje⟩ := hadj_map hxy_adj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_mem
    exact ⟨⟨idx, hidx⟩, L.getD x 0, List.mem_map_of_mem hx, L.getD y 0, List.mem_map_of_mem hy, hje⟩
  choose fIdx fa hfa fb hfb hfj using hex_e
  let M' : MinorModel :=
    { branch := M.branch.map (List.map fun x => L.getD x 0)
      edge := (List.finRange (completeGraph h).m).map fun j => (fIdx j).1 }
  have hM'_bset : ∀ x < h,
      M'.branchSet x = (fun v => L.getD v 0) '' M.branchSet x := by
    intro x hx
    ext v
    have hx_len : x < M.branch.length := by rw [hM.1]; exact hx
    change v ∈ M'.branch.getD x [] ↔ v ∈ (fun v => L.getD v 0) '' M.branchSet x
    dsimp only [M']
    rw [List.getD_eq_getElem _ _ (by simp [hx_len]), List.getElem_map, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, by change a ∈ M.branch.getD x []; rwa [List.getD_eq_getElem _ _ hx_len], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, by change a ∈ M.branch.getD x [] at ha; rwa [List.getD_eq_getElem _ _ hx_len] at ha, rfl⟩
  refine ⟨M', by simp [M', hM.1], by simp [M'], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    rw [hM'_bset x hx] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact hLlt a (hM.2.2.1 x hx a ha)
  · intro x hx
    rw [hM'_bset x hx]
    have hconn := hM.2.2.2.1 x hx
    have hne_inst : Nonempty ((fun v => L.getD v 0) '' M.branchSet x) := by
      obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
      exact ⟨⟨L.getD a 0, a, ha, rfl⟩⟩
    refine ⟨?_⟩
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    have hwalk : ∀ {p q : (M.branchSet x : Set ℕ)},
        ((rocSubGraph G hD.2.2.1 r dist high u).adj.induce (M.branchSet x)).Walk p q →
        (G.adj.induce ((fun v => L.getD v 0) '' M.branchSet x)).Reachable
          ⟨L.getD p.1 0, p.1, p.2, rfl⟩ ⟨L.getD q.1 0, q.1, q.2, rfl⟩ := by
      intro p q walk
      induction walk with
      | nil => exact .refl _
      | @cons p₁ p₂ p₃ hstep _ ih =>
        have hadj' : (G.adj.induce ((fun v => L.getD v 0) '' M.branchSet x)).Adj
            ⟨L.getD p₁.1 0, p₁.1, p₁.2, rfl⟩ ⟨L.getD p₂.1 0, p₂.1, p₂.2, rfl⟩ := hadj_map hstep
        exact .trans hadj'.reachable ih
    exact hwalk w
  · intro x hx y hy hxy
    rw [hM'_bset x hx, hM'_bset y hy, Set.disjoint_left]
    rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    have ha_lt : a < L.length := hM.2.2.1 x hx a ha
    have hb_lt : b < L.length := hM.2.2.1 y hy b hb
    have hab := injOn_getD_of_nodup hLnd (Finset.mem_range.mpr ha_lt) (Finset.mem_range.mpr hb_lt) hEq.symm
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) ha (hab ▸ hb)
  · intro j
    have hlt := completeGraph_isValid h _ (List.getElem_mem j.2)
    have hget : M'.edge.getD j.1 0 = (fIdx j).1 := by
      dsimp only [M']
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]; rfl
    have hfa' : fa j ∈ M'.branchSet ((completeGraph h).edge j).1 := by
      change fa j ∈ M'.branchSet ((completeGraph h).edges[j.1]'j.2).1
      rw [hM'_bset _ hlt.1]
      obtain ⟨a, ha, hEq⟩ := List.mem_map.mp (hfa j)
      exact ⟨a, ha, hEq⟩
    have hfb' : fb j ∈ M'.branchSet ((completeGraph h).edge j).2 := by
      change fb j ∈ M'.branchSet ((completeGraph h).edges[j.1]'j.2).2
      rw [hM'_bset _ hlt.2]
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp (hfb j)
      exact ⟨b, hb, hEq⟩
    refine ⟨hget.symm ▸ (fIdx j).2, fa j, hfa', fb j, hfb', ?_⟩
    have hfin : (⟨M'.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin G.m) = fIdx j := Fin.ext hget
    rw [hfin]; exact hfj j

private lemma folioVia_congr_on {G : Graph} {X : Finset ℕ} {f g : ℕ → ℕ}
    {hf : Set.InjOn f X} {hg : Set.InjOn g X} (hfg : ∀ v ∈ X, f v = g v) (d : ℕ) :
    folioVia G X f hf d = folioVia G X g hg d := by
  rw [folioVia_eq_iff]
  intro R _
  have hlbl : ∀ u, (R.map f hf).label u = (R.map g hg).label u := fun u => by
    simp only [Row.map]
    exact Finset.image_congr fun x hx => hfg x (R.label_subset u hx)
  have himg : X.image f = X.image g := Finset.image_congr fun x hx => hfg x hx
  constructor
  · rintro ⟨N⟩
    exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
      (fun u => (congrArg (N.branch u ∩ ·) himg.symm).trans ((N.branch_inter_names u).trans (hlbl u)))
      N.has_join⟩
  · rintro ⟨N⟩
    exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
      (fun u => (congrArg (N.branch u ∩ ·) himg).trans ((N.branch_inter_names u).trans (hlbl u).symm))
      N.has_join⟩

/-- Root `rocSubGraph r` is isomorphic (`GraphIso`) to `G`, hence has the exact same detail-`d'`
folio on `X` along `(bagFun D r).idxOf`. -/
theorem rocSubGraph_root_folio {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hG : G.IsValid) (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    (hBnd : (bagFun D r.1).Nodup) (hXsub : ∀ v ∈ X, v ∈ bagFun D r.1)
    (d' : ℕ) :
    folioVia (rocSubGraph G hD.2.2.1 r dist high r) X.toFinset
      (fun v => (bagFun D r.1).idxOf v)
      (fun a ha b hb hEq => by
        dsimp only at hEq
        have ha' := getD_idxOf_of_mem (hXsub a (List.mem_toFinset.mp ha))
        have hb' := getD_idxOf_of_mem (hXsub b (List.mem_toFinset.mp hb))
        rw [← ha', ← hb', hEq]) d' =
      folio G X.toFinset d' := by
  wr_set L := rocSubVertList hD.2.2.1 r r
  have hLnd : L.Nodup := rocSubVertList_nodup hD.2.2.1 r r hBnd
  have hroot := rocSubGraphOrig_root hG hD r hdist hhigh
  have hLfin : L.toFinset = Finset.range G.n := by
    rw [rocSubVertList_toFinset, hroot.1]
  let e : GraphIso G (rocSubGraph G hD.2.2.1 r dist high r) :=
    { toFun := fun v => L.idxOf v
      invFun := fun x => L.getD x 0
      to_lt := fun v hv => by
        have hm : v ∈ L := List.mem_toFinset.mp (hLfin ▸ Finset.mem_range.mpr hv)
        exact List.idxOf_lt_length_of_mem hm
      inv_lt := fun x hx => by
        have hm : L.getD x 0 ∈ L := by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
        exact Finset.mem_range.mp (hLfin ▸ List.mem_toFinset.mpr hm)
      left_inv := fun v hv => by
        have hm : v ∈ L := List.mem_toFinset.mp (hLfin ▸ Finset.mem_range.mpr hv)
        exact getD_idxOf_of_mem hm
      right_inv := fun x hx => idxOf_getD_of_nodup hLnd hx
      map_adj := fun u hu v hv => by
        have hum : u ∈ L := List.mem_toFinset.mp (hLfin ▸ Finset.mem_range.mpr hu)
        have hvm : v ∈ L := List.mem_toFinset.mp (hLfin ▸ Finset.mem_range.mpr hv)
        rw [rocSubGraph_adj_iff hG hD r hdist hhigh hBnd,
          getD_idxOf_of_mem hum, getD_idxOf_of_mem hvm]
        constructor
        · rintro ⟨_, _, hne, j, hj_sub, hj⟩
          have hj_lt : j < G.m := Finset.mem_range.mp (hroot.2.1 ▸ hj_sub)
          exact ⟨fun hEq => hne (congrArg (fun x => L.idxOf x) hEq), G.edges.getD j (0, 0),
            by rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt, hj⟩
        · rintro ⟨hne, ed, hed, hj⟩
          obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hed
          refine ⟨List.idxOf_lt_length_of_mem hum, List.idxOf_lt_length_of_mem hvm,
            fun hEq => hne (by rw [← getD_idxOf_of_mem hum, ← getD_idxOf_of_mem hvm, hEq]),
            j, hroot.2.1 ▸ Finset.mem_range.mpr hj_lt, ?_⟩
          rwa [List.getD_eq_getElem _ _ hj_lt] }
  have hX_range : X.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hD.2.2.2.2.1 r v ((mem_bag_iff_mem_bagFun D r.1 v).mpr
      (hXsub v (List.mem_toFinset.mp hv))))
  have hfol := e.folioVia_eq hX_range d'
  rw [← hfol]
  exact folioVia_congr_on (fun v hv =>
    (rocSubVertList_idxOf_bag hD.2.2.1 r r (hXsub v (List.mem_toFinset.mp hv))).symm) d'

/-- True child piece `P_true i` for bag `u`, whose graph is `rocSubGraph (C[i])` and whose terminal
embedding maps `p ∈ rocChPorts B chSeps i` (`p = B.idxOf v`, `v ∈ S_c`) to `(subList c).idxOf v`. -/
noncomputable def rocTrueChildPiece {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hG : G.IsValid) (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {par dist high : List ℕ} (hpar : IsParentArray D r par)
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    (_hBnd : ∀ t < D.k, (bagFun D t).Nodup)
    (u : Fin D.k)
    (i : Fin ((childrenFun par r.1 D.k u.1).map (sepFun X r.1 high (bagFun D))).length) :
    Piece (rocChPorts (bagFun D u.1)
      ((childrenFun par r.1 D.k u.1).map (sepFun X r.1 high (bagFun D))) i) :=
  let C := childrenFun par r.1 D.k u.1
  let B := bagFun D u.1
  let hi_C : i.1 < C.length := by simpa using i.2
  let c : Fin D.k := ⟨C[i.1]'hi_C, (mem_childrenFun_iff.mp (List.getElem_mem hi_C)).1⟩
  let Lc := rocSubVertList hD.2.2.1 r c
  { graph := rocSubGraph G hD.2.2.1 r dist high c
    portVert := fun p => Lc.idxOf (B.getD p 0)
    valid := rocSubGraph_isValid hG hD r hdist hhigh c
    portVert_lt := fun p hp => by
      simp only [rocChPorts, List.mem_toFinset, List.mem_map, List.getElem_map] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      have hinter := (rocSubV_child_inter (X := X) hD r hpar hhigh u).1 c.1 (List.getElem_mem hi_C) c.2
      have hv_B : v ∈ B := (mem_bag_iff_mem_bagFun D u.1 v).mp
        (Finset.mem_inter.mp (hinter.2.symm ▸ List.mem_toFinset.mpr hv)).2
      rw [getD_idxOf_of_mem hv_B]
      have hv_c : v ∈ Lc := List.mem_toFinset.mp
        (rocSubVertList_toFinset hD.2.2.1 r c ▸ hinter.1 (List.mem_toFinset.mpr hv))
      exact List.idxOf_lt_length_of_mem hv_c
    portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
      simp only [rocChPorts, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.getElem_map] at hp₁ hp₂
      obtain ⟨v₁, hv₁, rfl⟩ := hp₁
      obtain ⟨v₂, hv₂, rfl⟩ := hp₂
      have hinter := (rocSubV_child_inter (X := X) hD r hpar hhigh u).1 c.1 (List.getElem_mem hi_C) c.2
      have hv₁_B : v₁ ∈ B := (mem_bag_iff_mem_bagFun D u.1 v₁).mp
        (Finset.mem_inter.mp (hinter.2.symm ▸ List.mem_toFinset.mpr hv₁)).2
      have hv₂_B : v₂ ∈ B := (mem_bag_iff_mem_bagFun D u.1 v₂).mp
        (Finset.mem_inter.mp (hinter.2.symm ▸ List.mem_toFinset.mpr hv₂)).2
      dsimp only at hEq
      rw [getD_idxOf_of_mem hv₁_B, getD_idxOf_of_mem hv₂_B] at hEq
      have h1 : v₁ ∈ Lc := List.mem_toFinset.mp
        (rocSubVertList_toFinset hD.2.2.1 r c ▸ hinter.1 (List.mem_toFinset.mpr hv₁))
      have h2 : v₂ ∈ Lc := List.mem_toFinset.mp
        (rocSubVertList_toFinset hD.2.2.1 r c ▸ hinter.1 (List.mem_toFinset.mpr hv₂))
      have hv_eq : v₁ = v₂ := by rw [← getD_idxOf_of_mem h1, ← getD_idxOf_of_mem h2, hEq]
      rw [hv_eq] }

/-- True subtree assembly of `rocSubGraph u` from its bag context `rocBagCtxGraph G B_u ownedE_u`
and true child pieces `rocTrueChildPiece`. -/
noncomputable def rocTrueSubAssembly {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hG : G.IsValid) (hD : D.IsTreeDecomposition G) (r : Fin D.k)
    {par dist high : List ℕ} (hpar : IsParentArray D r par)
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    (hBnd : ∀ t < D.k, (bagFun D t).Nodup)
    (u : Fin D.k) :
    let B := bagFun D u.1
    let ownedE := ownedEdgeIdsFun G dist high u.1
    let chSeps := (childrenFun par r.1 D.k u.1).map (sepFun X r.1 high (bagFun D))
    have hOE : ∀ eid ∈ ownedE, eid < G.m ∧
        (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B := by
      intro eid heid
      obtain ⟨hlt, hown⟩ := mem_ownedEdgeIdsFun_iff.mp heid
      have hm := rocEdgeOwner_mem_bag hG hD r hdist hhigh hlt
      dsimp only at hm
      rw [hown] at hm
      exact ⟨hlt, (mem_bag_iff_mem_bagFun D u.1 _).mp hm.2.1,
        (mem_bag_iff_mem_bagFun D u.1 _).mp hm.2.2⟩
    Assembly (rocSubGraph G hD.2.2.1 r dist high u)
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE))
      (rocChPorts B chSeps)
      (rocTrueChildPiece hG hD r hpar hdist hhigh hBnd u) := by
  classical
  intro B ownedE chSeps hOE
  wr_set C := childrenFun par r.1 D.k u.1
  wr_set Lu := rocSubVertList hD.2.2.1 r u
  have hLu_nd : Lu.Nodup := rocSubVertList_nodup hD.2.2.1 r u (hBnd u.1 u.2)
  have hLu_fin : Lu.toFinset = rocSubV hD.2.2.1 r u := rocSubVertList_toFinset hD.2.2.1 r u
  have hpart := rocSubVE_partition (dist := dist) (high := high) hD r hpar u
  have hinter := rocSubV_child_inter (X := X) hD r hpar hhigh u
  have hC_nd : C.Nodup := childrenFun_nodup par r.1 D.k u.1
  let childOf : Fin chSeps.length → Fin D.k := fun i =>
    let hi : i.1 < C.length := by simpa [chSeps] using i.2
    ⟨C[i.1]'hi, (mem_childrenFun_iff.mp (List.getElem_mem hi)).1⟩
  have hgetD_mem : ∀ {L : List ℕ} {x : ℕ}, x < L.length → L.getD x 0 ∈ L := fun h => by
    rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  have hchild_subV : ∀ i : Fin chSeps.length,
      rocSubV hD.2.2.1 r (childOf i) ⊆ rocSubV hD.2.2.1 r u := fun i v hv => by
    rw [hpart.2.2.1]
    have hi : i.1 < C.length := by simpa [chSeps] using i.2
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr hi, ?_⟩)
    split_ifs
    · have hget : C.getD i.1 0 = C[i.1]'hi := List.getD_eq_getElem _ _ hi
      exact (show (⟨C.getD i.1 0, _⟩ : Fin D.k) = childOf i from Fin.ext hget) ▸ hv
    · exact absurd hi ‹_›
  have hsc_sub_B : ∀ (i : Fin chSeps.length), ∀ v ∈ chSeps.getD i.1 [], v ∈ B := fun i v hv => by
    have hi : i.1 < C.length := by simpa [chSeps] using i.2
    have hsc_eq : chSeps.getD i.1 [] = sepFun X r.1 high (bagFun D) (childOf i).1 := by
      dsimp only [chSeps, childOf]; rw [List.getD_eq_getElem _ _ i.2, List.getElem_map]
    have h2 := (hinter.1 (childOf i).1 (List.getElem_mem hi) (childOf i).2).2
    rw [hsc_eq] at hv
    exact (mem_bag_iff_mem_bagFun D u.1 v).mp (Finset.mem_inter.mp (h2.symm ▸ List.mem_toFinset.mpr hv)).2
  exact
    { ports_subset := fun i p hp => by
        simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        have hv' : v ∈ chSeps.getD i.1 [] := by rw [List.getD_eq_getElem chSeps [] i.2]; exact hv
        exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (hsc_sub_B i v hv'))
      ctx_lt := fun v hv => by
        have hlen_le : B.length ≤ Lu.length := by simp [Lu, rocSubVertList, B]
        exact lt_of_lt_of_le (Finset.mem_range.mp hv) hlen_le
      emb := fun i x => Lu.idxOf ((rocSubVertList hD.2.2.1 r (childOf i)).getD x 0)
      emb_lt := fun i x hx => by
        have hxm : (rocSubVertList hD.2.2.1 r (childOf i)).getD x 0 ∈
            rocSubVertList hD.2.2.1 r (childOf i) := hgetD_mem hx
        have hxv : (rocSubVertList hD.2.2.1 r (childOf i)).getD x 0 ∈ rocSubV hD.2.2.1 r u :=
          hchild_subV i (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr hxm)
        exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hLu_fin ▸ hxv))
      emb_inj := fun i x₁ hx₁ x₂ hx₂ hEq => by
        wr_set Lc := rocSubVertList hD.2.2.1 r (childOf i)
        have hLc_nd : Lc.Nodup := rocSubVertList_nodup hD.2.2.1 r (childOf i)
          (hBnd (childOf i).1 (childOf i).2)
        have hm₁ : Lc.getD x₁ 0 ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i
          (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr (hgetD_mem hx₁)))
        have hm₂ : Lc.getD x₂ 0 ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i
          (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr (hgetD_mem hx₂)))
        dsimp only at hEq
        have hv_eq : Lc.getD x₁ 0 = Lc.getD x₂ 0 := by
          rw [← getD_idxOf_of_mem hm₁, ← getD_idxOf_of_mem hm₂, hEq]
        exact injOn_getD_of_nodup hLc_nd (Finset.mem_range.mpr hx₁) (Finset.mem_range.mpr hx₂) hv_eq
      emb_port := fun i p hp => by
        simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        have hv' : v ∈ chSeps.getD i.1 [] := by rw [List.getD_eq_getElem chSeps [] i.2]; exact hv
        have hi : i.1 < C.length := by simpa [chSeps] using i.2
        have hsc_eq : chSeps.getD i.1 [] = sepFun X r.1 high (bagFun D) (childOf i).1 := by
          dsimp only [chSeps, childOf]; rw [List.getD_eq_getElem _ _ i.2, List.getElem_map]
        have hv_c : v ∈ rocSubVertList hD.2.2.1 r (childOf i) := List.mem_toFinset.mp
          (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸
            (hinter.1 (childOf i).1 (List.getElem_mem hi) (childOf i).2).1
              (hsc_eq ▸ List.mem_toFinset.mpr hv'))
        change Lu.idxOf ((rocSubVertList hD.2.2.1 r (childOf i)).getD
          ((rocSubVertList hD.2.2.1 r (childOf i)).idxOf (B.getD (B.idxOf v) 0)) 0) = B.idxOf v
        rw [getD_idxOf_of_mem (hsc_sub_B i v hv'), getD_idxOf_of_mem hv_c]
        exact rocSubVertList_idxOf_bag hD.2.2.1 r u (hsc_sub_B i v hv')
      emb_mem_ctx := fun i x hx => by
        have hi : i.1 < C.length := by simpa [chSeps] using i.2
        wr_set Lc := rocSubVertList hD.2.2.1 r (childOf i)
        wr_set v := Lc.getD x 0
        constructor
        · intro hctx
          have hv_c_mem : v ∈ Lc := hgetD_mem hx
          have hv_c : v ∈ rocSubV hD.2.2.1 r (childOf i) :=
            rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr hv_c_mem
          have hv_Lu : v ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i hv_c)
          have hidx_lt : Lu.idxOf v < B.length := Finset.mem_range.mp hctx
          have hv_B : v ∈ B := by
            have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv_Lu)
            have htake : Lu[Lu.idxOf v]'(List.idxOf_lt_length_of_mem hv_Lu) = B[Lu.idxOf v]'hidx_lt := by
              simp only [Lu, rocSubVertList]; exact List.getElem_append_left hidx_lt
            rw [← hget, htake]; exact List.getElem_mem hidx_lt
          have hv_sc : v ∈ chSeps[i.1]'i.2 := by
            have hsc_eq : chSeps[i.1]'i.2 = sepFun X r.1 high (bagFun D) (childOf i).1 := by
              dsimp only [chSeps, childOf]; rw [List.getElem_map]
            rw [hsc_eq, ← List.mem_toFinset, ← (hinter.1 (childOf i).1 (List.getElem_mem hi) (childOf i).2).2]
            exact Finset.mem_inter.mpr ⟨hv_c, (mem_bag_iff_mem_bagFun D u.1 v).mpr hv_B⟩
          refine ⟨B.idxOf v, ?_, ?_⟩
          · simp only [rocChPorts, List.mem_toFinset, List.mem_map]; exact ⟨v, hv_sc, rfl⟩
          · change Lc.idxOf (B.getD (B.idxOf v) 0) = x
            rw [getD_idxOf_of_mem hv_B]
            exact idxOf_getD_of_nodup (rocSubVertList_nodup hD.2.2.1 r (childOf i)
              (hBnd (childOf i).1 (childOf i).2)) hx
        · rintro ⟨p, hp, rfl⟩
          simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
          obtain ⟨w, hw, rfl⟩ := hp
          have hw' : w ∈ chSeps.getD i.1 [] := by rw [List.getD_eq_getElem chSeps [] i.2]; exact hw
          have hsc_eq : chSeps.getD i.1 [] = sepFun X r.1 high (bagFun D) (childOf i).1 := by
            dsimp only [chSeps, childOf]; rw [List.getD_eq_getElem _ _ i.2, List.getElem_map]
          have hw_c : w ∈ Lc := List.mem_toFinset.mp
            (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸
              (hinter.1 (childOf i).1 (List.getElem_mem hi) (childOf i).2).1
                (hsc_eq ▸ List.mem_toFinset.mpr hw'))
          change Lu.idxOf (Lc.getD (Lc.idxOf (B.getD (B.idxOf w) 0)) 0) ∈ Finset.range B.length
          rw [getD_idxOf_of_mem (hsc_sub_B i w hw'), getD_idxOf_of_mem hw_c,
            rocSubVertList_idxOf_bag hD.2.2.1 r u (hsc_sub_B i w hw')]
          exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (hsc_sub_B i w hw'))
      private_disjoint := fun i j hij x hx y hy hEq => by
        have hi : i.1 < C.length := by simpa [chSeps] using i.2
        have hj : j.1 < C.length := by simpa [chSeps] using j.2
        wr_set Li := rocSubVertList hD.2.2.1 r (childOf i)
        wr_set Lj := rocSubVertList hD.2.2.1 r (childOf j)
        wr_set v₁ := Li.getD x 0
        wr_set v₂ := Lj.getD y 0
        have hv₁_c : v₁ ∈ rocSubV hD.2.2.1 r (childOf i) :=
          rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr (hgetD_mem hx)
        have hv₂_c : v₂ ∈ rocSubV hD.2.2.1 r (childOf j) :=
          rocSubVertList_toFinset hD.2.2.1 r (childOf j) ▸ List.mem_toFinset.mpr (hgetD_mem hy)
        have hv₁_Lu : v₁ ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i hv₁_c)
        have hv₂_Lu : v₂ ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV j hv₂_c)
        have hv_eq : v₁ = v₂ := by rw [← getD_idxOf_of_mem hv₁_Lu, ← getD_idxOf_of_mem hv₂_Lu, hEq]
        have hc_ne : (childOf i).1 ≠ (childOf j).1 := fun h =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp h))
        have hv_B : v₁ ∈ B := (mem_bag_iff_mem_bagFun D u.1 v₁).mp
          (hinter.2 _ (List.getElem_mem hi) _ (List.getElem_mem hj) hc_ne _ _
            (Finset.mem_inter.mpr ⟨hv₁_c, hv_eq ▸ hv₂_c⟩))
        change Lu.idxOf v₁ ∈ Finset.range B.length
        rw [rocSubVertList_idxOf_bag hD.2.2.1 r u hv_B]
        exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem hv_B)
      vert_cover := fun x hx => by
        wr_set v := Lu.getD x 0
        have hv_sub : v ∈ rocSubV hD.2.2.1 r u :=
          hLu_fin ▸ List.mem_toFinset.mpr (hgetD_mem hx)
        rw [hpart.2.2.1, Finset.mem_union] at hv_sub
        rcases hv_sub with hv_u | hv_ch
        · left
          have hv_B : v ∈ B := (mem_bag_iff_mem_bagFun D u.1 v).mp hv_u
          have hx_eq : x = B.idxOf v := by
            rw [← idxOf_getD_of_nodup hLu_nd hx]
            exact rocSubVertList_idxOf_bag hD.2.2.1 r u hv_B
          exact Finset.mem_range.mpr (hx_eq ▸ List.idxOf_lt_length_of_mem hv_B)
        · right
          obtain ⟨i_n, hi_r, hv_i⟩ := Finset.mem_biUnion.mp hv_ch
          have hi_C : i_n < C.length := Finset.mem_range.mp hi_r
          split_ifs at hv_i
          · let i : Fin chSeps.length := ⟨i_n, by simpa [chSeps] using hi_C⟩
            have hget : C.getD i_n 0 = C[i_n]'hi_C := List.getD_eq_getElem _ _ hi_C
            have hv_ci : v ∈ rocSubV hD.2.2.1 r (childOf i) :=
              (show (⟨C.getD i_n 0, _⟩ : Fin D.k) = childOf i from Fin.ext hget) ▸ hv_i
            wr_set Lc := rocSubVertList hD.2.2.1 r (childOf i)
            have hv_Lc : v ∈ Lc := List.mem_toFinset.mp (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ hv_ci)
            refine ⟨i, Lc.idxOf v, List.idxOf_lt_length_of_mem hv_Lc, ?_⟩
            change Lu.idxOf (Lc.getD (Lc.idxOf v) 0) = x
            rw [getD_idxOf_of_mem hv_Lc]
            exact idxOf_getD_of_nodup hLu_nd hx
          · exact absurd hi_C ‹_›
      adj_iff := fun x y => by
        rw [rocSubGraph_adj_iff hG hD r hdist hhigh (hBnd u.1 u.2)]
        constructor
        · rintro ⟨hx, hy, hne, j, hj_u, hj⟩
          rw [hpart.2.2.2, Finset.mem_union] at hj_u
          rcases hj_u with hj_own | hj_ch
          · left
            have hj_mem : j ∈ ownedE := List.mem_toFinset.mp hj_own
            have h1 := (hOE j hj_mem).2.1
            have h2 := (hOE j hj_mem).2.2
            have hidx_e : (B.idxOf (G.edges.getD j (0, 0)).1, B.idxOf (G.edges.getD j (0, 0)).2) ∈
                (rocBagCtxGraph G B ownedE).edges :=
              List.mem_map.mpr ⟨j, hj_mem, rfl⟩
            refine ⟨hne, _, hidx_e, ?_⟩
            rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨by rw [← rocSubVertList_idxOf_bag hD.2.2.1 r u h1, h1',
                idxOf_getD_of_nodup hLu_nd hx],
                by rw [← rocSubVertList_idxOf_bag hD.2.2.1 r u h2, h2',
                idxOf_getD_of_nodup hLu_nd hy]⟩
            · exact Or.inr ⟨by rw [← rocSubVertList_idxOf_bag hD.2.2.1 r u h1, h1',
                idxOf_getD_of_nodup hLu_nd hy],
                by rw [← rocSubVertList_idxOf_bag hD.2.2.1 r u h2, h2',
                idxOf_getD_of_nodup hLu_nd hx]⟩
          · right
            obtain ⟨i_n, hi_r, hj_i⟩ := Finset.mem_biUnion.mp hj_ch
            have hi_C : i_n < C.length := Finset.mem_range.mp hi_r
            split_ifs at hj_i
            · let i : Fin chSeps.length := ⟨i_n, by simpa [chSeps] using hi_C⟩
              have hget : C.getD i_n 0 = C[i_n]'hi_C := List.getD_eq_getElem _ _ hi_C
              have hj_ci : j ∈ rocSubE G hD.2.2.1 r dist high (childOf i) :=
                (show (⟨C.getD i_n 0, _⟩ : Fin D.k) = childOf i from Fin.ext hget) ▸ hj_i
              have hend := (rocSubGraphOrig_basic hG hD r hdist hhigh (childOf i)).2.2.1 j hj_ci
              wr_set Lc := rocSubVertList hD.2.2.1 r (childOf i)
              have hLc_fin := rocSubVertList_toFinset hD.2.2.1 r (childOf i)
              have h1_c : (G.edges.getD j (0, 0)).1 ∈ Lc := List.mem_toFinset.mp (hLc_fin ▸ hend.1)
              have h2_c : (G.edges.getD j (0, 0)).2 ∈ Lc := List.mem_toFinset.mp (hLc_fin ▸ hend.2)
              have hvx_c : Lu.getD x 0 ∈ Lc := by
                rcases hj with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> [exact h1' ▸ h1_c; exact h2' ▸ h2_c]
              have hvy_c : Lu.getD y 0 ∈ Lc := by
                rcases hj with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> [exact h2' ▸ h2_c; exact h1' ▸ h1_c]
              refine ⟨i, Lc.idxOf (Lu.getD x 0), List.idxOf_lt_length_of_mem hvx_c,
                Lc.idxOf (Lu.getD y 0), List.idxOf_lt_length_of_mem hvy_c, ?_, ?_, ?_⟩
              · change (rocSubGraph G hD.2.2.1 r dist high (childOf i)).adj.Adj _ _
                rw [rocSubGraph_adj_iff hG hD r hdist hhigh (hBnd (childOf i).1 (childOf i).2)]
                refine ⟨List.idxOf_lt_length_of_mem hvx_c, List.idxOf_lt_length_of_mem hvy_c,
                  fun hEq => hne (by
                    have hveq : Lu.getD x 0 = Lu.getD y 0 := by
                      rw [← getD_idxOf_of_mem hvx_c, ← getD_idxOf_of_mem hvy_c, hEq]
                    exact injOn_getD_of_nodup hLu_nd (Finset.mem_range.mpr hx)
                      (Finset.mem_range.mpr hy) hveq),
                  j, hj_ci, ?_⟩
                rwa [getD_idxOf_of_mem hvx_c, getD_idxOf_of_mem hvy_c]
              · change Lu.idxOf (Lc.getD (Lc.idxOf (Lu.getD x 0)) 0) = x
                rw [getD_idxOf_of_mem hvx_c, idxOf_getD_of_nodup hLu_nd hx]
              · change Lu.idxOf (Lc.getD (Lc.idxOf (Lu.getD y 0)) 0) = y
                rw [getD_idxOf_of_mem hvy_c, idxOf_getD_of_nodup hLu_nd hy]
            · exact absurd hi_C ‹_›
        · rintro (hctx | ⟨i, a, ha, b, hb, hadj_c, rfl, rfl⟩)
          · have hlt := (rocBagCtxGraph_isValid hOE).adj_lt hctx
            rcases hctx with ⟨hne, e, he, hj⟩
            obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp he
            have hj_u : j ∈ rocSubE G hD.2.2.1 r dist high u := by
              rw [hpart.2.2.2]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hj_mem)
            have h1 := (hOE j hj_mem).2.1
            have h2 := (hOE j hj_mem).2.2
            have hlen_le : B.length ≤ Lu.length := by simp [Lu, rocSubVertList, B]
            have hget_B : ∀ z < B.length, Lu.getD z 0 = B.getD z 0 := fun z hz => by
              rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hz hlen_le),
                List.getD_eq_getElem _ _ hz]
              dsimp only [Lu, rocSubVertList, B]
              exact List.getElem_append_left hz
            refine ⟨lt_of_lt_of_le hlt.1 hlen_le, lt_of_lt_of_le hlt.2 hlen_le, hne, j, hj_u, ?_⟩
            rw [hget_B x hlt.1, hget_B y hlt.2]
            rcases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨by rw [← hx]; exact (getD_idxOf_of_mem h1).symm,
                by rw [← hy]; exact (getD_idxOf_of_mem h2).symm⟩
            · exact Or.inr ⟨by rw [← hx]; exact (getD_idxOf_of_mem h1).symm,
                by rw [← hy]; exact (getD_idxOf_of_mem h2).symm⟩
          · obtain ⟨_, _, hne_ab, j, hj_ci, hj⟩ :=
              (rocSubGraph_adj_iff hG hD r hdist hhigh (hBnd (childOf i).1 (childOf i).2)).mp hadj_c
            wr_set Lc := rocSubVertList hD.2.2.1 r (childOf i)
            have hi : i.1 < C.length := by simpa [chSeps] using i.2
            have hget : C.getD i.1 0 = C[i.1]'hi := List.getD_eq_getElem _ _ hi
            have hj_u : j ∈ rocSubE G hD.2.2.1 r dist high u := by
              rw [hpart.2.2.2]
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr hi, ?_⟩)
              split_ifs
              · exact (show (⟨C.getD i.1 0, _⟩ : Fin D.k) = childOf i from Fin.ext hget).symm ▸ hj_ci
              · exact absurd hi ‹_›
            have hva_Lu : Lc.getD a 0 ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i
              (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr (hgetD_mem ha)))
            have hvb_Lu : Lc.getD b 0 ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hchild_subV i
              (rocSubVertList_toFinset hD.2.2.1 r (childOf i) ▸ List.mem_toFinset.mpr (hgetD_mem hb)))
            refine ⟨List.idxOf_lt_length_of_mem hva_Lu, List.idxOf_lt_length_of_mem hvb_Lu,
              fun hEq => hne_ab (injOn_getD_of_nodup (rocSubVertList_nodup hD.2.2.1 r (childOf i)
                (hBnd (childOf i).1 (childOf i).2)) (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb)
                (by change Lc.getD a 0 = Lc.getD b 0
                    rw [← getD_idxOf_of_mem hva_Lu, ← getD_idxOf_of_mem hvb_Lu, hEq])),
              j, hj_u, ?_⟩
            rwa [getD_idxOf_of_mem hva_Lu, getD_idxOf_of_mem hvb_Lu] }

/-- `m`-linkedness of `addCliqueGraph (rocSubGraph u) S_u_ren` on `Finset.range |B_u|`, transferred
from `D.IsLean (addCliqueGraph G X.toFinset) m` via `rocShortcutDisjointPathsIn`
(the rows-or-clique step of Lemma 14.1). -/
theorem rocSubGraph_linked_on_bag {G : Graph} {D : TreeDecomp} {X : List ℕ} {m : ℕ}
    (hG : G.IsValid) (_hX : ∀ v ∈ X, v < G.n)
    (hLean : D.IsLean (addCliqueGraph G X.toFinset) m)
    (r : Fin D.k) (hrX : X.toFinset ⊆ D.bag r.1)
    {par dist high : List ℕ}
    (hpar : IsParentArray D r par)
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hLean.1 r v hv).1)
    (hBnd : ∀ t < D.k, (bagFun D t).Nodup)
    (u : Fin D.k) :
    let B := bagFun D u.1
    let S := sepFun X r.1 high (bagFun D) u.1
    let hD_G : D.IsTreeDecomposition G := by
      refine ⟨hLean.1.1, hLean.1.2.1, hLean.1.2.2.1, hLean.1.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · exact hLean.1.2.2.2.2.1
      · exact hLean.1.2.2.2.2.2.1
      · intro e he
        exact hLean.1.2.2.2.2.2.2.1 e (by simp [addCliqueGraph, he])
      · exact hLean.1.2.2.2.2.2.2.2
    ∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ Finset.range B.length → Z₂ ⊆ Finset.range B.length →
      Z₁.card = m → Z₂.card = m →
      (addCliqueGraph (rocSubGraph G hD_G.2.2.1 r dist high u)
        (S.map fun v => B.idxOf v).toFinset).HasDisjointPaths Z₁ Z₂ m := by
  classical
  intro B S hD_G Z₁ Z₂ hZ₁ hZ₂ hZ₁c hZ₂c
  have hT := hD_G.2.2.1
  wr_set GX := addCliqueGraph G X.toFinset
  wr_set U := rocSubV hT r u
  wr_set H_orig := rocSubGraphOrig G hT r dist high u
  wr_set Lu := rocSubVertList hT r u
  have hLu_nd : Lu.Nodup := rocSubVertList_nodup hT r u (hBnd u.1 u.2)
  have hLu_fin : Lu.toFinset = U := rocSubVertList_toFinset hT r u
  have hbasic := rocSubGraphOrig_basic hG hD_G r hdist hhigh u
  have hS_sub_B : ∀ v ∈ S, v ∈ B := by
    intro v hv
    by_cases hur : u = r
    · have hsr : S = X := by dsimp only [S]; rw [hur]; exact sepFun_root X r.1 high (bagFun D)
      rw [hsr] at hv
      have : v ∈ D.bag u.1 := hur ▸ hrX (List.mem_toFinset.mpr hv)
      exact (mem_bag_iff_mem_bagFun D u.1 v).mp this
    · have hsf := sepFun_nonroot_toFinset (X := X) hLean.1 r hpar hhigh hur
      have : v ∈ D.bag u.1 ∩ D.bag (par.getD u.1 0) := hsf ▸ List.mem_toFinset.mpr hv
      exact (mem_bag_iff_mem_bagFun D u.1 v).mp (Finset.mem_inter.mp this).1
  -- Key running-intersection helper: any `v ∈ U ∩ D.bag w` with `w ∉ rocSubNodes u` lies in `S`.
  have hcross_S : ∀ {v : ℕ} {w : Fin D.k}, v ∈ U → v ∈ D.bag w.1 → w ∉ rocSubNodes hT r u →
      v ∈ S.toFinset := by
    intro v w hvU hvw hw_not
    have hur : u ≠ r := by
      intro hEq; subst hEq; exact hw_not (by rw [rocSubNodes_root]; exact Finset.mem_univ w)
    rw [sepFun_nonroot_toFinset hLean.1 r hpar hhigh hur]
    obtain ⟨w₁, hw₁_sub, hvw₁⟩ := Finset.mem_biUnion.mp hvU
    have hv_lt : v < G.n := hD_G.2.2.2.2.1 w₁ v hvw₁
    obtain ⟨hp_lt, hadj_p, hdist_p⟩ := hpar.2 u hur
    let p : Fin D.k := ⟨par.getD u.1 0, hp_lt⟩
    have hanc₁ : highestBag hLean.1 r v hv_lt ∈ (treePath hT r w₁).support :=
      highestBag_isAncestor hLean.1 r hv_lt hvw₁
    have hanc₂ : highestBag hLean.1 r v hv_lt ∈ (treePath hT r w).support :=
      highestBag_isAncestor hLean.1 r hv_lt hvw
    have hu_on_w1 : u ∈ (treePath hT r w₁).support := by
      simpa [rocSubNodes] using hw₁_sub
    have hhb_not_sub : highestBag hLean.1 r v hv_lt ∉ rocSubNodes hT r u := by
      intro hhb_in
      simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hhb_in
      exact hw_not (rocSubNodes_trans hT (by simpa [rocSubNodes] using hhb_in)
        (by simpa [rocSubNodes] using hanc₂))
    have hhb_ne_u : highestBag hLean.1 r v hv_lt ≠ u := fun hEq =>
      hhb_not_sub (hEq ▸ mem_rocSubNodes_self hT r u)
    -- On `treePath r w₁`, both `highestBag v` and `u` appear; since `u ∉ treePath r (highestBag v)`,
    -- `highestBag v` precedes `u`, so `u` and `p` lie on `treePath (highestBag v) w₁`!
    have hsp_hb := treePath_split hT hanc₁
    have hu_in_sp : u ∈ ((treePath hT r (highestBag hLean.1 r v hv_lt)).append
        (treePath hT (highestBag hLean.1 r v hv_lt) w₁)).support := by
      rw [hsp_hb]; exact hu_on_w1
    rw [SimpleGraph.Walk.mem_support_append_iff] at hu_in_sp
    have hu_after : u ∈ (treePath hT (highestBag hLean.1 r v hv_lt) w₁).support :=
      hu_in_sp.resolve_left (fun h => hhb_not_sub (by simpa [rocSubNodes] using h))
    have hv_u : v ∈ D.bag u.1 :=
      treePath_subset_of_connected_induce hT (hLean.1.2.2.2.2.2.2.2 v hv_lt)
        (highestBag_mem hLean.1 r hv_lt) hvw₁ u hu_after
    have hp_on_ru : p ∈ (treePath hT r u).support := parent_mem_treePath hT hadj_p hdist_p
    have hp_on_rw1 : p ∈ (treePath hT r w₁).support := by
      rw [← treePath_split hT hu_on_w1, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hp_on_ru
    have hhb_on_ru : highestBag hLean.1 r v hv_lt ∈ (treePath hT r u).support := by
      have hsp_u := treePath_split hT hu_on_w1
      have hhb_sp : highestBag hLean.1 r v hv_lt ∈
          ((treePath hT r u).append (treePath hT u w₁)).support := by
        rw [hsp_u]; exact hanc₁
      rw [SimpleGraph.Walk.mem_support_append_iff] at hhb_sp
      exact hhb_sp.resolve_right (fun h => hhb_not_sub (by
        have h2 := dist_add_dist_of_mem_treePath hT hu_after
        have h3 := dist_add_dist_of_mem_treePath hT h
        have h4 := dist_add_dist_of_mem_treePath hT hu_on_w1
        have h5 := dist_add_dist_of_mem_treePath hT hanc₁
        have h0 : D.tree.dist u (highestBag hLean.1 r v hv_lt) = 0 := by wr_omega
        have hEq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (fun hnr => hnr (hT.connected _ _))
        exact absurd hEq.symm hhb_ne_u))
    have hp_after : p ∈ (treePath hT (highestBag hLean.1 r v hv_lt) w₁).support := by
      have hp_sp : p ∈ ((treePath hT r (highestBag hLean.1 r v hv_lt)).append
          (treePath hT (highestBag hLean.1 r v hv_lt) w₁)).support := by
        rw [hsp_hb]; exact hp_on_rw1
      rw [SimpleGraph.Walk.mem_support_append_iff] at hp_sp
      rcases hp_sp with hpre | hsuf
      · have hdist_hb_le : D.tree.dist r (highestBag hLean.1 r v hv_lt) ≤ D.tree.dist r p := by
          have h1 := dist_le_of_mem_treePath hT hhb_on_ru
          have h2 : D.tree.dist r (highestBag hLean.1 r v hv_lt) ≠ D.tree.dist r u := fun hEq =>
            hhb_ne_u (eq_of_mem_treePath_of_dist_eq hT hhb_on_ru hEq)
          have hdp : D.tree.dist r p + 1 = D.tree.dist r u := hdist_p
          wr_omega
        have hpeq := eq_of_mem_treePath_of_dist_ge hT hpre hdist_hb_le
        rw [hpeq]; exact SimpleGraph.Walk.start_mem_support _
      · exact hsuf
    have hv_p : v ∈ D.bag p.1 :=
      treePath_subset_of_connected_induce hT (hLean.1.2.2.2.2.2.2.2 v hv_lt)
        (highestBag_mem hLean.1 r hv_lt) hvw₁ p hp_after
    exact Finset.mem_inter.mpr ⟨hv_u, hv_p⟩
  -- Check `hexit` and `hinside` for `rocShortcutDisjointPathsIn`:
  have hexit : ∀ a b, GX.adj.Adj a b → a ∈ U → b ∉ U → a ∈ S.toFinset := by
    intro a b hab haU hb_not
    rw [addCliqueGraph_adj_iff] at hab
    rcases hab with hG_ab | ⟨_, haX, hbX, _, _⟩
    · rcases hG_ab with ⟨_, e, he, hj⟩
      obtain ⟨w, hw1, hw2⟩ := hD_G.2.2.2.2.2.2.1 e he
      have hwa : a ∈ D.bag w.1 := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hwb : b ∈ D.bag w.1 := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hw_not : w ∉ rocSubNodes hT r u := fun hw_in =>
        hb_not (Finset.mem_biUnion.mpr ⟨w, hw_in, hwb⟩)
      exact hcross_S haU hwa hw_not
    · have hw_not : r ∉ rocSubNodes hT r u := fun hr_in =>
        hb_not (Finset.mem_biUnion.mpr ⟨r, hr_in, hrX hbX⟩)
      exact hcross_S haU (hrX haX) hw_not
  have hinside : ∀ a b, GX.adj.Adj a b → a ∈ U → b ∈ U → ¬ H_orig.adj.Adj a b →
      a ∈ S.toFinset ∧ b ∈ S.toFinset := by
    intro a b hab haU hbU hnotH
    rw [addCliqueGraph_adj_iff] at hab
    rcases hab with hG_ab | ⟨_, haX, hbX, _, _⟩
    · rcases hG_ab with ⟨hne, e, he, hj⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
      have hown := rocEdgeOwner_mem_bag hG hD_G r hdist hhigh hj_lt
      dsimp only at hown
      let w : Fin D.k := ⟨rocEdgeOwner dist high (G.edges.getD j (0, 0)), hown.1⟩
      have hj_not : j ∉ rocSubE G hT r dist high u := fun hj_in => by
        apply hnotH
        refine ⟨hne, G.edges.getD j (0, 0), List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj_in, rfl⟩, ?_⟩
        rwa [List.getD_eq_getElem _ _ hj_lt]
      have hw_not : w ∉ rocSubNodes hT r u := fun hw_in =>
        hj_not (Finset.mem_biUnion.mpr ⟨w, hw_in, List.mem_toFinset.mpr
          (mem_ownedEdgeIdsFun_iff.mpr ⟨hj_lt, rfl⟩)⟩)
      have hget : G.edges.getD j (0, 0) = G.edges[j]'hj_lt := List.getD_eq_getElem _ _ hj_lt
      have h1 : (G.edges[j]'hj_lt).1 ∈ D.bag w.1 := by simpa only [w, hget] using hown.2.1
      have h2 : (G.edges[j]'hj_lt).2 ∈ D.bag w.1 := by simpa only [w, hget] using hown.2.2
      have hwa : a ∈ D.bag w.1 := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; exact h2]
      have hwb : b ∈ D.bag w.1 := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h2; exact h1]
      exact ⟨hcross_S haU hwa hw_not, hcross_S hbU hwb hw_not⟩
    · by_cases hur : u = r
      · have hsr : S = X := by dsimp only [S]; rw [hur]; exact sepFun_root X r.1 high (bagFun D)
        rw [hsr]; exact ⟨haX, hbX⟩
      · have hr_not : r ∉ rocSubNodes hT r u := by
          intro hr_in
          simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hr_in
          rw [treePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hr_in
          exact hur hr_in
        exact ⟨hcross_S haU (hrX haX) hr_not, hcross_S hbU (hrX hbX) hr_not⟩
  -- Map `Z₁, Z₂ ⊆ Finset.range B.length` to `Z₁', Z₂' ⊆ D.bag u.1`!
  let Z₁' := Z₁.image fun p => B.getD p 0
  let Z₂' := Z₂.image fun p => B.getD p 0
  have hZ₁'_sub : Z₁' ⊆ D.bag u.1 := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_bag_iff_mem_bagFun D u.1 _).mpr (by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp (hZ₁ hp))]; exact List.getElem_mem _)
  have hZ₂'_sub : Z₂' ⊆ D.bag u.1 := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_bag_iff_mem_bagFun D u.1 _).mpr (by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp (hZ₂ hp))]; exact List.getElem_mem _)
  have hZ₁'_card : Z₁'.card = m := by
    rw [Finset.card_image_of_injOn ((injOn_getD_of_nodup (hBnd u.1 u.2)).mono hZ₁), hZ₁c]
  have hZ₂'_card : Z₂'.card = m := by
    rw [Finset.card_image_of_injOn ((injOn_getD_of_nodup (hBnd u.1 u.2)).mono hZ₂), hZ₂c]
  have hdp_GX : GX.HasDisjointPaths Z₁' Z₂' m :=
    hLean.hasDisjointPaths_same_bag_equal (t := u) hZ₁'_sub hZ₂'_sub le_rfl hZ₁'_card hZ₂'_card
  have hbag_sub_U : D.bag u.1 ⊆ U := fun v hv =>
    Finset.mem_biUnion.mpr ⟨u, mem_rocSubNodes_self hT r u, hv⟩
  obtain ⟨Q, hQdisj, hQinU⟩ := rocShortcutDisjointPathsIn (G := GX) (H := H_orig) (U := U) (S := S.toFinset)
    rfl hbasic.1 (hZ₁'_sub.trans hbag_sub_U) (hZ₂'_sub.trans hbag_sub_U) hexit hinside hdp_GX
  -- Map each path `Q i` (vertices in `U`) via `Lu.idxOf` into `addCliqueGraph (rocSubGraph u) S_ren`!
  wr_set S_ren := (S.map fun v => B.idxOf v).toFinset
  have hadj_trans : ∀ {a b : ℕ}, a ∈ U → b ∈ U →
      (addCliqueGraph H_orig S.toFinset).adj.Adj a b →
      (addCliqueGraph (rocSubGraph G hT r dist high u) S_ren).adj.Adj (Lu.idxOf a) (Lu.idxOf b) := by
    intro a b haU hbU hab
    have haLu : a ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ haU)
    have hbLu : b ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hbU)
    have hne : Lu.idxOf a ≠ Lu.idxOf b := fun hEq =>
      hab.ne (by rw [← getD_idxOf_of_mem haLu, ← getD_idxOf_of_mem hbLu, hEq])
    rw [addCliqueGraph_adj_iff] at hab ⊢
    rcases hab with ⟨_, e, he, hj⟩ | ⟨_, haS, hbS, _, _⟩
    · left
      obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp he
      rw [rocSubGraph_adj_iff hG hD_G r hdist hhigh (hBnd u.1 u.2)]
      refine ⟨List.idxOf_lt_length_of_mem haLu, List.idxOf_lt_length_of_mem hbLu, hne,
        j, Finset.mem_toList.mp hj_mem, ?_⟩
      rwa [getD_idxOf_of_mem haLu, getD_idxOf_of_mem hbLu]
    · right
      have haS' : a ∈ S := List.mem_toFinset.mp haS
      have hbS' : b ∈ S := List.mem_toFinset.mp hbS
      refine ⟨hne, ?_, ?_, List.idxOf_lt_length_of_mem haLu, List.idxOf_lt_length_of_mem hbLu⟩
      · rw [rocSubVertList_idxOf_bag hT r u (hS_sub_B a haS')]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem haS')
      · rw [rocSubVertList_idxOf_bag hT r u (hS_sub_B b hbS')]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem hbS')
  have hex_P' : ∀ i : Fin m, ∃ p' : (addCliqueGraph (rocSubGraph G hT r dist high u) S_ren).XYPath Z₁ Z₂,
      ∀ x ∈ p'.walk.support, ∃ v ∈ (Q i).walk.support, Lu.idxOf v = x := by
    intro i
    have hmap_walk : ∀ {a b : ℕ} (w : (addCliqueGraph H_orig S.toFinset).adj.Walk a b),
        (∀ v ∈ w.support, v ∈ U) →
        ∃ w' : (addCliqueGraph (rocSubGraph G hT r dist high u) S_ren).adj.Walk (Lu.idxOf a) (Lu.idxOf b),
          ∀ x ∈ w'.support, ∃ v ∈ w.support, Lu.idxOf v = x := by
      intro a b w
      induction w with
      | @nil a =>
        intro _
        exact ⟨.nil, fun x hx => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact ⟨a, List.mem_cons_self, hx.symm⟩⟩
      | @cons a₁ a₂ a₃ hstep rest ih =>
        intro hmemU
        obtain ⟨w', hw'⟩ := ih (fun v hv => hmemU v (List.mem_cons_of_mem _ hv))
        have hstep' := hadj_trans (hmemU a₁ List.mem_cons_self)
          (hmemU a₂ (List.mem_cons_of_mem _ rest.start_mem_support)) hstep
        refine ⟨.cons hstep' w', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨a₁, List.mem_cons_self, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := hw' x hxr
          exact ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
    obtain ⟨w', hw'⟩ := hmap_walk (Q i).walk (hQinU i)
    have hs_mem : Lu.idxOf (Q i).start ∈ Z₁ := by
      obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp (Q i).start_mem
      rw [← hEq, rocSubVertList_idxOf_bag hT r u (by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp (hZ₁ hp))]; exact List.getElem_mem _),
        idxOf_getD_of_nodup (hBnd u.1 u.2) (Finset.mem_range.mp (hZ₁ hp))]
      exact hp
    have hf_mem : Lu.idxOf (Q i).finish ∈ Z₂ := by
      obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp (Q i).finish_mem
      rw [← hEq, rocSubVertList_idxOf_bag hT r u (by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp (hZ₂ hp))]; exact List.getElem_mem _),
        idxOf_getD_of_nodup (hBnd u.1 u.2) (Finset.mem_range.mp (hZ₂ hp))]
      exact hp
    exact ⟨⟨Lu.idxOf (Q i).start, Lu.idxOf (Q i).finish, hs_mem, hf_mem, w'.toPath.1, w'.toPath.2⟩,
      fun x hx => hw' x (w'.support_toPath_subset_support hx)⟩
  choose P' hP' using hex_P'
  refine ⟨P', fun i j hij x hxi hxj => ?_⟩
  obtain ⟨v₁, hv₁, hEq₁⟩ := hP' i x hxi
  obtain ⟨v₂, hv₂, hEq₂⟩ := hP' j x hxj
  have hv₁_Lu : v₁ ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hQinU i v₁ hv₁)
  have hv₂_Lu : v₂ ∈ Lu := List.mem_toFinset.mp (hLu_fin ▸ hQinU j v₂ hv₂)
  have hveq : v₁ = v₂ := by rw [← getD_idxOf_of_mem hv₁_Lu, ← getD_idxOf_of_mem hv₂_Lu, hEq₁, hEq₂]
  exact hQdisj i j hij v₁ hv₁ (hveq ▸ hv₂)

/-- Master bag-step theorem: at any bag `u`, given valid bounded child replacements `H_c`
preserving detail-`d'` folios of `rocSubGraph c` on `S_c` (`|S_c| ≤ H_c.n ≤ eMax`), the concrete
assembled graph `J_u = rocAssembledGraph G B_u ownedE_u chSeps chGraphs` satisfies:
1. `J_u.IsValid`,
2. `RocBagPeelCond h m eMax J_u (Finset.range B_u.length) (S_u.map B_u.idxOf).toFinset`,
3. `folioVia J_u S_u.toFinset B_u.idxOf _ d' = folioVia (rocSubGraph u) S_u.toFinset B_u.idxOf _ d'`,
4. `(completeGraph h).HasMinor J_u → (completeGraph h).HasMinor G`. -/
theorem rocBagStep_props {G : Graph} {D : TreeDecomp} {X : List ℕ} {h m d' eMax : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n) (hXm : X.length < m)
    (hh2 : 2 ≤ h) (hhd : h ≤ d') (hrm : rowsOrCliqueR h + (m - 1) / 2 < m)
    (hLean : D.IsLean (addCliqueGraph G X.toFinset) m)
    (r : Fin D.k) (hrX : X.toFinset ⊆ D.bag r.1)
    {par dist high : List ℕ}
    (hpar : IsParentArray D r par)
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hLean.1 r v hv).1)
    (hBnd : ∀ t < D.k, (bagFun D t).Nodup)
    (u : Fin D.k)
    {chGraphs : List Graph}
    (hchLen : chGraphs.length = (childrenFun par r.1 D.k u.1).length)
    (hchProps : ∀ i (hi : i < chGraphs.length),
      let hiC : i < (childrenFun par r.1 D.k u.1).length := hchLen ▸ hi
      let c : Fin D.k := ⟨(childrenFun par r.1 D.k u.1)[i]'hiC,
        (mem_childrenFun_iff.mp (List.getElem_mem hiC)).1⟩
      let sc := sepFun X r.1 high (bagFun D) c.1
      let H := chGraphs[i]'hi
      have hsc_nd : sc.Nodup := sepFun_nodup hXnd hBnd c.2
      H.IsValid ∧ sc.length ≤ H.n ∧ H.n ≤ eMax ∧
      folioVia H sc.toFinset (fun v => sc.idxOf v) (injOn_idxOf_toFinset hsc_nd) d' =
        folioVia (rocSubGraph G hLean.1.2.2.1 r dist high c) sc.toFinset
          (fun v => (rocSubVertList hLean.1.2.2.1 r c).idxOf v)
          (fun a ha b hb hEq => by
            have hsc_c := ((rocSubV_child_inter (X := X) hLean.1 r hpar hhigh u).1 c.1
              (List.getElem_mem hiC) c.2).1
            have ha' : a ∈ rocSubVertList hLean.1.2.2.1 r c := List.mem_toFinset.mp
              (rocSubVertList_toFinset hLean.1.2.2.1 r c ▸ hsc_c ha)
            have hb' : b ∈ rocSubVertList hLean.1.2.2.1 r c := List.mem_toFinset.mp
              (rocSubVertList_toFinset hLean.1.2.2.1 r c ▸ hsc_c hb)
            dsimp only at hEq
            rw [← getD_idxOf_of_mem ha', ← getD_idxOf_of_mem hb', hEq]) d') :
    let B := bagFun D u.1
    let ownedE := ownedEdgeIdsFun G dist high u.1
    let S := sepFun X r.1 high (bagFun D) u.1
    let chSeps := (childrenFun par r.1 D.k u.1).map (sepFun X r.1 high (bagFun D))
    let J := rocAssembledGraph G B ownedE chSeps chGraphs
    J.IsValid ∧
    RocBagPeelCond h m eMax J (Finset.range B.length) (S.map fun v => B.idxOf v).toFinset ∧
    folio J (S.map fun v => B.idxOf v).toFinset d' =
      folio (rocSubGraph G hLean.1.2.2.1 r dist high u) (S.map fun v => B.idxOf v).toFinset d' ∧
    ((completeGraph h).HasMinor J → (completeGraph h).HasMinor G) := by
  classical
  intro B ownedE S chSeps J
  have hD_G : D.IsTreeDecomposition G :=
    ⟨hLean.1.1, hLean.1.2.1, hLean.1.2.2.1, hLean.1.2.2.2.1, hLean.1.2.2.2.2.1,
     hLean.1.2.2.2.2.2.1, fun e he => hLean.1.2.2.2.2.2.2.1 e (by simp [addCliqueGraph, he]),
     hLean.1.2.2.2.2.2.2.2⟩
  have hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B := by
    intro eid heid
    obtain ⟨hlt, hown⟩ := mem_ownedEdgeIdsFun_iff.mp heid
    have hm := rocEdgeOwner_mem_bag hG hD_G r hdist hhigh hlt
    dsimp only at hm
    rw [hown] at hm
    exact ⟨hlt, (mem_bag_iff_mem_bagFun D u.1 _).mp hm.2.1,
      (mem_bag_iff_mem_bagFun D u.1 _).mp hm.2.2⟩
  have hS_sub : ∀ v ∈ S, v ∈ B := by
    intro v hv
    by_cases hur : u = r
    · have hsr : S = X := by dsimp only [S]; rw [hur]; exact sepFun_root X r.1 high (bagFun D)
      rw [hsr] at hv
      have : v ∈ D.bag u.1 := hur ▸ hrX (List.mem_toFinset.mpr hv)
      exact (mem_bag_iff_mem_bagFun D u.1 v).mp this
    · have hsf := sepFun_nonroot_toFinset (X := X) hLean.1 r hpar hhigh hur
      exact (mem_bag_iff_mem_bagFun D u.1 v).mp (Finset.mem_inter.mp (hsf ▸ List.mem_toFinset.mpr hv)).1
  have hSm : S.length < m := sepFun_length_lt hLean r hpar hhigh hXnd hXm hBnd u
  have hchSeps_ok : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B := by
    intro sc hsc
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hsc
    have hc_lt : c < D.k := (mem_childrenFun_iff.mp hc_mem).1
    refine ⟨sepFun_nodup hXnd hBnd hc_lt, fun v hv => ?_⟩
    have h2 := ((rocSubV_child_inter (X := X) hD_G r hpar hhigh u).1 c hc_mem hc_lt).2
    exact (mem_bag_iff_mem_bagFun D u.1 v).mp
      (Finset.mem_inter.mp (h2.symm ▸ List.mem_toFinset.mpr hv)).2
  have hchLen' : chGraphs.length = chSeps.length := by simp [chSeps, hchLen]
  have hchG_ok : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n ∧
      (chGraphs[i]'hi).n ≤ eMax := by
    intro i hi
    have hp := hchProps i hi
    have hi_cs : i < chSeps.length := hchLen' ▸ hi
    have hsc_eq : chSeps.getD i [] = sepFun X r.1 high (bagFun D)
        ((childrenFun par r.1 D.k u.1)[i]'(hchLen ▸ hi)) := by
      dsimp only [chSeps]
      rw [List.getD_eq_getElem _ _ hi_cs, List.getElem_map]
    rw [hsc_eq]; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hch_fol : ∀ i : Fin chSeps.length,
      (rocChPiece B (hBnd u.1 u.2) chSeps hchSeps_ok chGraphs hchLen'
        (fun j hj => ⟨(hchG_ok j hj).1, (hchG_ok j hj).2.1⟩) i).folio d' =
        (rocTrueChildPiece hG hD_G r hpar hdist hhigh hBnd u i).folio d' := by
    intro i
    have hi_g : i.1 < chGraphs.length := hchLen'.symm ▸ i.2
    have hi_C : i.1 < (childrenFun par r.1 D.k u.1).length := by simpa [chSeps] using i.2
    let c : Fin D.k := ⟨(childrenFun par r.1 D.k u.1)[i.1]'hi_C,
      (mem_childrenFun_iff.mp (List.getElem_mem hi_C)).1⟩
    wr_set sc := sepFun X r.1 high (bagFun D) c.1
    have hsc_eq : chSeps.getD i.1 [] = sc := by
      dsimp only [chSeps, sc, c]
      rw [List.getD_eq_getElem _ _ i.2, List.getElem_map]
    have hsc_elem : chSeps[i.1]'i.2 = sc := by
      rw [← List.getD_eq_getElem _ _ i.2]; exact hsc_eq
    have hsc_nd : sc.Nodup := sepFun_nodup hXnd hBnd c.2
    have hsc_sub_B : ∀ v ∈ sc, v ∈ B := (hchSeps_ok sc (hsc_elem ▸ List.getElem_mem i.2)).2
    have hp_fol := (hchProps i.1 hi_g).2.2.2
    unfold Piece.folio
    rw [folioVia_eq_iff]
    intro R hR
    have hbi_inj : Set.InjOn (fun p => B.getD p 0) (rocChPorts B chSeps i : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      simp only [rocChPorts, Finset.mem_coe, List.mem_toFinset, List.mem_map, hsc_elem] at hp₁ hp₂
      obtain ⟨v₁, hv₁, rfl⟩ := hp₁; obtain ⟨v₂, hv₂, rfl⟩ := hp₂
      dsimp only at hEq
      rw [getD_idxOf_of_mem (hsc_sub_B v₁ hv₁), getD_idxOf_of_mem (hsc_sub_B v₂ hv₂)] at hEq
      rw [hEq]
    have hbi_img : (rocChPorts B chSeps i).image (fun p => B.getD p 0) = sc.toFinset := by
      ext v
      simp only [Finset.mem_image, rocChPorts, List.mem_toFinset, List.mem_map, hsc_elem]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [getD_idxOf_of_mem (hsc_sub_B w hw)]
      · intro hv; exact ⟨B.idxOf v, ⟨v, hv, rfl⟩, getD_idxOf_of_mem (hsc_sub_B v hv)⟩
    let R_sc : Row sc.toFinset :=
      { n := R.n
        graph := R.graph
        label := fun v => (R.label v).image fun p => B.getD p 0
        label_subset := fun v => by
          rw [← hbi_img]; exact Finset.image_subset_image (R.label_subset v)
        label_disjoint := fun v₁ v₂ hv => by
          rw [Finset.disjoint_left]; intro x hx₁ hx₂
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨p₂, hp₂, hEq⟩ := Finset.mem_image.mp hx₂
          have hp_eq := hbi_inj (R.label_subset v₁ hp₁) (R.label_subset v₂ hp₂) hEq.symm
          exact Finset.disjoint_left.mp (R.label_disjoint v₁ v₂ hv) hp₁ (hp_eq ▸ hp₂) }
    have hR_sc_det : R_sc.detail ≤ d' := by
      have hdet : R_sc.detail = R.detail := by
        unfold Row.detail; congr 1; ext v; simp [R_sc]
      rwa [hdet]
    have h1 := (folioVia_eq_iff.mp hp_fol) R_sc hR_sc_det
    let P_ch := rocChPiece B (hBnd u.1 u.2) chSeps hchSeps_ok chGraphs hchLen'
      (fun j hj => ⟨(hchG_ok j hj).1, (hchG_ok j hj).2.1⟩) i
    let P_tr := rocTrueChildPiece hG hD_G r hpar hdist hhigh hBnd u i
    have hPch_pv : ∀ p, P_ch.portVert p = sc.idxOf (B.getD p 0) := fun p => by
      dsimp only [P_ch, rocChPiece]; rw [hsc_elem]
    have hPtr_pv : ∀ p, P_tr.portVert p = (rocSubVertList hD_G.2.2.1 r c).idxOf (B.getD p 0) :=
      fun _ => rfl
    have himgL : (rocChPorts B chSeps i).image P_ch.portVert = sc.toFinset.image (fun v => sc.idxOf v) := by
      rw [← hbi_img, Finset.image_image]
      exact Finset.image_congr fun p _ => hPch_pv p
    have himgR : (rocChPorts B chSeps i).image P_tr.portVert =
        sc.toFinset.image (fun v => (rocSubVertList hD_G.2.2.1 r c).idxOf v) := by
      rw [← hbi_img, Finset.image_image]
      exact Finset.image_congr fun p _ => hPtr_pv p
    have hsc_inj : Set.InjOn (fun w => (rocSubVertList hD_G.2.2.1 r c).idxOf w) sc.toFinset := by
      intro a ha b hb hEq
      dsimp only at hEq
      have hsc_c := ((rocSubV_child_inter (X := X) hLean.1 r hpar hhigh u).1 c.1
        (List.getElem_mem hi_C) c.2).1
      have ha' : a ∈ rocSubVertList hD_G.2.2.1 r c := List.mem_toFinset.mp
        (rocSubVertList_toFinset hD_G.2.2.1 r c ▸ hsc_c ha)
      have hb' : b ∈ rocSubVertList hD_G.2.2.1 r c := List.mem_toFinset.mp
        (rocSubVertList_toFinset hD_G.2.2.1 r c ▸ hsc_c hb)
      rw [← getD_idxOf_of_mem ha', ← getD_idxOf_of_mem hb', hEq]
    have hlblL : ∀ v, (R.map P_ch.portVert P_ch.portVert_inj).label v =
        (R_sc.map (fun w => sc.idxOf w) (injOn_idxOf_toFinset hsc_nd)).label v := fun v => by
      simp only [Row.map, R_sc, Finset.image_image]
      exact Finset.image_congr fun p _ => hPch_pv p
    have hlblR : ∀ v, (R.map P_tr.portVert P_tr.portVert_inj).label v =
        (R_sc.map (fun w => (rocSubVertList hD_G.2.2.1 r c).idxOf w) hsc_inj).label v := fun v => by
      simp only [Row.map, R_sc, Finset.image_image]
      exact Finset.image_congr fun p _ => hPtr_pv p
    have hL_iff : (R.map P_ch.portVert P_ch.portVert_inj).HasModel P_ch.graph ↔
        (R_sc.map (fun w => sc.idxOf w) (injOn_idxOf_toFinset hsc_nd)).HasModel (chGraphs[i.1]'hi_g) := by
      constructor
      · rintro ⟨N⟩
        exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
          (fun v => (congrArg (N.branch v ∩ ·) himgL.symm).trans ((N.branch_inter_names v).trans (hlblL v)))
          N.has_join⟩
      · rintro ⟨N⟩
        exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
          (fun v => (congrArg (N.branch v ∩ ·) himgL).trans ((N.branch_inter_names v).trans (hlblL v).symm))
          N.has_join⟩
    have hR_iff : (R.map P_tr.portVert P_tr.portVert_inj).HasModel P_tr.graph ↔
        (R_sc.map (fun w => (rocSubVertList hD_G.2.2.1 r c).idxOf w) hsc_inj).HasModel
          (rocSubGraph G hD_G.2.2.1 r dist high c) := by
      constructor
      · rintro ⟨N⟩
        exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
          (fun v => (congrArg (N.branch v ∩ ·) himgR.symm).trans ((N.branch_inter_names v).trans (hlblR v)))
          N.has_join⟩
      · rintro ⟨N⟩
        exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
          (fun v => (congrArg (N.branch v ∩ ·) himgR).trans ((N.branch_inter_names v).trans (hlblR v).symm))
          N.has_join⟩
    exact hL_iff.trans (h1.trans hR_iff.symm)
  have hA_true := rocTrueSubAssembly (X := X) hG hD_G r hpar hdist hhigh hBnd u
  have hJ_val : J.IsValid := rocAssembledGraph_isValid hOE hchSeps_ok hchLen' (fun i hi => (hchG_ok i hi).1)
  have hpeel : RocBagPeelCond h m eMax J (Finset.range B.length) (S.map fun v => B.idxOf v).toFinset :=
    rocAssembledGraph_peelCond (rocSubGraph_isValid hG hD_G r hdist hhigh u) hh2 hrm
      (hBnd u.1 u.2) hOE hS_sub hSm hchSeps_ok hchLen' hchG_ok hA_true hch_fol
      (rocSubGraph_linked_on_bag hG hXlt hLean r hrX hpar hdist hhigh hBnd u)
  have hfol_eq : folio J (S.map fun v => B.idxOf v).toFinset d' =
      folio (rocSubGraph G hLean.1.2.2.1 r dist high u) (S.map fun v => B.idxOf v).toFinset d' :=
    rocAssembledGraph_folio_eq (hBnd u.1 u.2) hOE hS_sub hchSeps_ok hchLen'
      (fun j hj => ⟨(hchG_ok j hj).1, (hchG_ok j hj).2.1⟩) hA_true hch_fol
  refine ⟨hJ_val, hpeel, hfol_eq, fun hKh_J => ?_⟩
  have hKh_sub : (completeGraph h).HasMinor (rocSubGraph G hLean.1.2.2.1 r dist high u) :=
    hasMinor_completeGraph_of_folio_eq hhd hfol_eq hKh_J
  exact hasMinor_G_of_rocSubGraph hG hD_G r hdist hhigh (hBnd u.1 u.2) hKh_sub

/-! ## Section 4: Linear sum bound across all bags of the postorder pass -/

/-- For a simple graph `H`, `H.m ≤ H.n * H.n`. -/
theorem Graph.IsSimple.m_le_n_sq {H : Graph} (hH : H.IsSimple) : H.m ≤ H.n * H.n := by
  have hnd : H.edges.Nodup := List.Nodup.of_map _ hH.2.2
  have hsub : H.edges.toFinset ⊆ Finset.range H.n ×ˢ Finset.range H.n := by
    intro e he
    have hlt := hH.1 e (List.mem_toFinset.mp he)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩
  calc H.m = H.edges.length := rfl
    _ = H.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range H.n ×ˢ Finset.range H.n).card := Finset.card_le_card hsub
    _ = H.n * H.n := by simp [Finset.card_product]

/-- Upper bound on a single assembled bag graph's size in terms of `|B_u|`, `|ownedE_u|`,
child degree `deg_u`, and child order bound `eMax`. -/
theorem rocAssembledGraph_size_le_deg {G : Graph} {B ownedE : List ℕ}
    {chSeps : List (List ℕ)} {chGraphs : List Graph} {eMax : ℕ}
    (hchSimple : ∀ H ∈ chGraphs, H.IsSimple ∧ H.n ≤ eMax) :
    (rocAssembledGraph G B ownedE chSeps chGraphs).size ≤
      B.length + ownedE.length + chGraphs.length * (eMax + eMax * eMax) := by
  have hbase := rocAssembledGraph_size_le G B ownedE chSeps chGraphs
  have hsum : ((List.range chGraphs.length).map fun i => (chGraphs.getD i ⟨0, []⟩).size).sum ≤
      chGraphs.length * (eMax + eMax * eMax) := by
    clear hbase
    induction chGraphs with
    | nil => simp
    | cons H tl ih =>
      have hH := hchSimple H List.mem_cons_self
      have hHm : H.m ≤ eMax * eMax := le_trans hH.1.m_le_n_sq (Nat.mul_le_mul hH.2 hH.2)
      have hHs : H.size ≤ eMax + eMax * eMax := by unfold Graph.size; wr_omega
      have htl := ih (fun x hx => hchSimple x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def]
      have htail : ((List.range tl.length).map fun x => ((H :: tl).getD (x + 1) ⟨0, []⟩).size) =
          (List.range tl.length).map fun x => (tl.getD x ⟨0, []⟩).size :=
        List.map_congr_left fun _ _ => rfl
      rw [htail]
      have hmul : (tl.length + 1) * (eMax + eMax * eMax) =
          tl.length * (eMax + eMax * eMax) + (eMax + eMax * eMax) := by
        rw [Nat.add_mul, Nat.one_mul]
      change H.size + _ ≤ _
      wr_omega
  wr_omega

end MinorDecomp
