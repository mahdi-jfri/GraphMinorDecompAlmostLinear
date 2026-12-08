module

public import MinorDecomp.Dyn.WramRefineGraftBridge4b
public import MinorDecomp.Dyn.WramRefineGraftSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 4b Specification Theorem (`refGraft_phase4b_spec`)

Bridges the second half of Phase 4 (`refGraftBfsOrder`, `refGraftReverseArr`, `tdComputeDepths`,
`refGraftUpdateHeights`, `tdUpdateTopList`, and `refGraftPlaceEdges`) from `RefGraftPhase4aOut`
into the final active tree decomposition `D' : AnnotatedTD (Fin out4a.m')`, proving:
1. `refGraftPlaceEdgesMap_mem_iff`: exact edge-set membership after `e` steps of edge placement.
2. `refGraft_phase4b_spec`: proves all 6 Phase 4b WRAM precondition bundles, `D'.IsAnnotatedTD`,
   `RefGraftActiveTD` on `(g3, dep1, height1, top1, free2, D', out4a.nid')` with `left, right ≤ cap`,
   and `RefNewOrderOk AT nid D' out4a.nid' ord`.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftPhase4bSpecProof

/-- Exact membership characterization for `refGraftPlaceEdgesMap` starting from empty edge sets. -/
public lemma refGraftPlaceEdgesMap_mem_iff (topList depList edgeU edgeV : List ℕ) (e x : ℕ)
    (a : Sym2 ℕ) :
    a ∈ refGraftPlaceEdgesMap topList depList edgeU edgeV (fun _ => ∅) e x ↔
      ∃ i < e, a = s(edgeU.getD i 0, edgeV.getD i 0) ∧
        refGraftEdgeTarget topList depList (edgeU.getD i 0) (edgeV.getD i 0) = x := by
  induction e with
  | zero => simp [refGraftPlaceEdgesMap]
  | succ e ih =>
    dsimp only [refGraftPlaceEdgesMap]
    wr_set t := refGraftEdgeTarget topList depList (edgeU.getD e 0) (edgeV.getD e 0)
    by_cases hxt : x = t
    · subst x
      rw [Function.update_self, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl, ht⟩)
        · exact ⟨e, Nat.lt_succ_self e, rfl, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl, ht⟩
      · rintro ⟨i, hi, rfl, ht⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl, ht⟩
        · exact Or.inl rfl
    · rw [Function.update_of_ne hxt, ih]
      constructor
      · rintro ⟨i, hi, rfl, ht⟩; exact ⟨i, Nat.lt_succ_of_lt hi, rfl, ht⟩
      · rintro ⟨i, hi, rfl, ht⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact ⟨i, hlt, rfl, ht⟩
        · exact absurd ht.symm hxt

/-- Target of `refGraftEdgeTarget` equals `nid' (D'.topEdgeNode)` whenever both endpoints have
valid `top` and `dep` entries and `G.Adj u v`. -/
private lemma refGraftEdgeTarget_eq_topEdgeNode {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D' : RootedTD V'}
    (hD' : D'.IsRootedTD G VG) {nid' : V' → ℕ} {top1 dep1 : List ℕ}
    {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v)
    (htu : top1.getD u 0 = nid' (D'.topNode hD' hu))
    (htv : top1.getD v 0 = nid' (D'.topNode hD' hv))
    (hdu : dep1.getD (nid' (D'.topNode hD' hu)) 0 = D'.tree.depth (D'.topNode hD' hu))
    (hdv : dep1.getD (nid' (D'.topNode hD' hv)) 0 = D'.tree.depth (D'.topNode hD' hv)) :
    refGraftEdgeTarget top1 dep1 u v = nid' (D'.topEdgeNode hD' hu hv) := by
  dsimp only [refGraftEdgeTarget, RootedTD.topEdgeNode]
  rw [htu, htv, hdu, hdv]
  obtain ⟨s, hus, hvs⟩ := hD'.2.2.1 u hu v hv hadj
  have htu_s := D'.topNode_ancestor_of_mem_bag hD' hu hus
  have htv_s := D'.topNode_ancestor_of_mem_bag hD' hv hvs
  by_cases h1 : D'.tree.depth (D'.topNode hD' hv) ≤ D'.tree.depth (D'.topNode hD' hu)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : D'.tree.depth (D'.topNode hD' hu) ≤ D'.tree.depth (D'.topNode hD' hv)
    · simp only [h2, ↓reduceIte]
      have hdeq : D'.tree.depth (D'.topNode hD' hu) = D'.tree.depth (D'.topNode hD' hv) := Nat.le_antisymm h2 h1
      rcases D'.tree.ancestor_total htu_s htv_s with ha | ha
      · rw [D'.tree.eq_of_ancestor_of_depth_eq ha hdeq]
      · rw [D'.tree.eq_of_ancestor_of_depth_eq ha hdeq.symm]
    · simp only [h2, ↓reduceIte]
  · have h2 : D'.tree.depth (D'.topNode hD' hu) ≤ D'.tree.depth (D'.topNode hD' hv) := by wr_omega
    simp only [h1, h2, ↓reduceIte]

/-- Core `IsAnnotatedTD` and edge-row correctness proof for Phase 4b. -/
private lemma refGraft_phase4b_edges_spec {m m' n B cap nEdges : ℕ}
    {G : SimpleGraph ℕ} {AT : AnnotatedTD (Fin m)} {Tpref : Finset (Fin m)} {X : Finset ℕ}
    {D'_td : RootedTD (Fin m')} {kNew : ℕ}
    (eLoc : Fin m' ≃ RefGraftLocV G (Finset.range n) AT.toRootedTD Tpref X kNew)
    {nid : Fin m → ℕ} {nid' : Fin m' → ℕ}
    {top1 dep1 edgeU edgeV blList bagFlat edgesFlat0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G (Finset.range n))
    (hD' : D'_td.IsRootedTD G (Finset.range n))
    (hnid'_inj : Function.Injective nid') (hnid'_lt : ∀ y : Fin m', nid' y < cap)
    (htop1_len : top1.length = n) (hdep1_len : dep1.length = cap)
    (hbl_len : blList.length = cap) (hbag_len : bagFlat.length = cap * B)
    (hedg_len : edgesFlat0.length = cap * (B * B))
    (heU_len : nEdges ≤ edgeU.length) (heV_len : nEdges ≤ edgeV.length)
    (hedge_spec : ∀ u v, (∃ e < nEdges, edgeU.getD e 0 = u ∧ edgeV.getD e 0 = v) ↔
      u < v ∧ ∃ t ∈ exploration G (Finset.range n) AT.toRootedTD Tpref X, s(u, v) ∈ AT.edges t)
    (hnode_bag : ∀ y : Fin m', (D'_td.bag y).card ≤ B ∧ blList.getD (nid' y) 0 = (D'_td.bag y).card ∧
      flatRow bagFlat B (nid' y) = encodeBagRow B (D'_td.bag y))
    (hnew_edges_zero : ∀ y : Fin m', (∃ u, eLoc y = Sum.inl u) →
      flatRow edgesFlat0 (B * B) (nid' y) = encodeClAdj B ⟨D'_td.bag y, ∅⟩)
    (hkept_spec : ∀ (y : Fin m')
      (x : { x : Fin m // ∃ b ∈ blockages G (Finset.range n) AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
      eLoc y = Sum.inr x →
      nid' y = nid x.1 ∧ D'_td.bag y = AT.bag x.1 ∧ D'_td.adhesion y = AT.toRootedTD.adhesion x.1 ∧
      flatRow edgesFlat0 (B * B) (nid' y) = encodeClAdj B (bagFinGraph (AT.bag x.1) (AT.edges x.1)))
    (htop1_eq : ∀ u (hu : u < n), top1.getD u 0 = nid' (D'_td.topNode hD' (Finset.mem_range.mpr hu)))
    (hdep1_new : ∀ y : Fin m', (∃ u, eLoc y = Sum.inl u) → dep1.getD (nid' y) 0 = D'_td.tree.depth y)
    (bagOf : ℕ → Finset ℕ) (hbagOf_eq : ∀ y : Fin m', bagOf (nid' y) = D'_td.bag y) :
    let edgeOf0 : ℕ → Finset (Sym2 ℕ) := fun _ => ∅
    let edges1 := refGraftPlaceEdgesFlat B top1 dep1 edgeU edgeV bagOf edgeOf0 edgesFlat0 nEdges
    RefGraftPlaceEdgesValid ⟨nEdges, cap, n, B, edgeU, edgeV, top1, dep1, blList, bagFlat,
      edgesFlat0, bagOf, edgeOf0⟩ ∧
    edges1.length = cap * (B * B) ∧
    ∃ D' : AnnotatedTD (Fin m'),
      D'.toRootedTD = D'_td ∧
      (∀ (y : Fin m')
        (x : { x : Fin m // ∃ b ∈ blockages G (Finset.range n) AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
        eLoc y = Sum.inr x → D'.edges y = AT.edges x.1) ∧
      D'.IsAnnotatedTD G (Finset.range n) ∧
      (∀ y : Fin m', flatRow edges1 (B * B) (nid' y) = encodeClAdj B (bagFinGraph (D'.bag y) (D'.edges y))) := by
  intro edgeOf0 edges1
  let D' : AnnotatedTD (Fin m') := ⟨D'_td, fun y =>
    match eLoc y with
    | Sum.inl _ => refGraftPlaceEdgesMap top1 dep1 edgeU edgeV edgeOf0 nEdges (nid' y)
    | Sum.inr x => AT.edges x.1⟩
  obtain ⟨hD, hAT_edges⟩ := hAT
  have hkept_iff : ∀ x : Fin m, (∃ b ∈ blockages G (Finset.range n) AT.toRootedTD Tpref X, AT.tree.Ancestor b x) ↔
      x ∉ exploration G (Finset.range n) AT.toRootedTD Tpref X := by
    intro x; rw [mem_exploration_iff]; push Not
    constructor
    · rintro ⟨b, hb, hanc⟩; exact ⟨b, hanc, mem_blockages_iff.mp hb⟩
    · rintro ⟨b, hanc, hb⟩; exact ⟨b, mem_blockages_iff.mpr hb, hanc⟩
  -- Any vertex appearing in a bag of `t ∈ exploration` has a NEW `D'_td.topNode`!
  have htop_new_of_exp : ∀ t ∈ exploration G (Finset.range n) AT.toRootedTD Tpref X,
      ∀ w (hw : w < n), w ∈ AT.bag t → ∃ u, eLoc (D'_td.topNode hD' (Finset.mem_range.mpr hw)) = Sum.inl u := by
    intro t htE w hw hwt
    cases hy : eLoc (D'_td.topNode hD' (Finset.mem_range.mpr hw)) with
    | inl u => exact ⟨u, rfl⟩
    | inr x =>
      exfalso
      have hs := hkept_spec _ x hy
      have htop_old : x.1 = AT.toRootedTD.topNode hD (Finset.mem_range.mpr hw) :=
        (refGraft_kept_topNode_iff hD hD' hs.2.1 hs.2.2.1 (Finset.mem_range.mpr hw)).mp rfl
      have hanc_xt : AT.tree.Ancestor x.1 t := htop_old ▸ AT.toRootedTD.topNode_ancestor_of_mem_bag hD (Finset.mem_range.mpr hw) hwt
      obtain ⟨b, hbB, hbx⟩ := x.2
      exact (hkept_iff t).mp ⟨b, hbB, AT.tree.ancestor_trans hbx hanc_xt⟩ htE
  -- For every extracted edge `i < nEdges`, prove endpoint validity and exact `topEdgeNode` target!
  have hedge_info : ∀ i < nEdges,
      let u := edgeU.getD i 0
      let v := edgeV.getD i 0
      ∃ (hu : u < n) (hv : v < n),
        u < v ∧ G.Adj u v ∧
        (∃ u1, eLoc (D'_td.topNode hD' (Finset.mem_range.mpr hu)) = Sum.inl u1) ∧
        (∃ v1, eLoc (D'_td.topNode hD' (Finset.mem_range.mpr hv)) = Sum.inl v1) ∧
        refGraftEdgeTarget top1 dep1 u v =
          nid' (D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)) ∧
        (∃ uStar, eLoc (D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)) = Sum.inl uStar) := by
    intro i hi
    obtain ⟨huv, t, htE, hmem_e⟩ := (hedge_spec _ _).mp ⟨i, hi, rfl, rfl⟩
    obtain ⟨a, ha, b, hb, ha', hb', hadj, heq, htopE⟩ := (hAT_edges t _).mp hmem_e
    have hab_eq : (edgeU.getD i 0 = a ∧ edgeV.getD i 0 = b) ∨ (edgeU.getD i 0 = b ∧ edgeV.getD i 0 = a) :=
      Sym2.eq_iff.mp heq
    have hu_n : edgeU.getD i 0 < n := by
      rcases hab_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Finset.mem_range.mp (by assumption)
    have hv_n : edgeV.getD i 0 < n := by
      rcases hab_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Finset.mem_range.mp (by assumption)
    have hadj_uv : G.Adj (edgeU.getD i 0) (edgeV.getD i 0) := by
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    have hbag_t := (AT.toRootedTD.topEdgeNode_spec hD ha' hb' hadj).1
    rw [htopE] at hbag_t
    have hu_t : edgeU.getD i 0 ∈ AT.bag t := by rcases hab_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hbag_t.1; exact hbag_t.2]
    have hv_t : edgeV.getD i 0 ∈ AT.bag t := by rcases hab_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hbag_t.2; exact hbag_t.1]
    have hnew_u := htop_new_of_exp t htE _ hu_n hu_t
    have hnew_v := htop_new_of_exp t htE _ hv_n hv_t
    have htgt := refGraftEdgeTarget_eq_topEdgeNode hD' (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n)
      hadj_uv (htop1_eq _ hu_n) (htop1_eq _ hv_n) (hdep1_new _ hnew_u) (hdep1_new _ hnew_v)
    have hnew_star : ∃ uStar, eLoc (D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n)) = Sum.inl uStar := by
      dsimp only [RootedTD.topEdgeNode]; split_ifs <;> [exact hnew_v; exact hnew_u]
    exact ⟨hu_n, hv_n, huv, hadj_uv, hnew_u, hnew_v, htgt, hnew_star⟩
  have htgt_lt : ∀ i < nEdges, refGraftEdgeTarget top1 dep1 (edgeU.getD i 0) (edgeV.getD i 0) < cap := fun i hi => by
    obtain ⟨_, _, _, _, _, _, htgt, _⟩ := hedge_info i hi
    rw [htgt]; exact hnid'_lt _
  -- 1. `RefGraftPlaceEdgesValid`
  have hvalid : RefGraftPlaceEdgesValid ⟨nEdges, cap, n, B, edgeU, edgeV, top1, dep1, blList, bagFlat,
      edgesFlat0, bagOf, edgeOf0⟩ := by
    rw [RefGraftPlaceEdgesValid_def]
    refine ⟨heU_len, heV_len, htop1_len, hdep1_len, hbl_len, hbag_len, hedg_len,
      fun _ a ha => absurd ha (Finset.notMem_empty a), ?_, ?_⟩
    · rintro x _ ⟨i, hi, rfl⟩
      obtain ⟨hu, hv, _, _, _, _, htgt, hnew_star⟩ := hedge_info i hi
      wr_set yStar := D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
      dsimp only
      rw [htgt, hbagOf_eq yStar]
      obtain ⟨hcard, hbl, hbag⟩ := hnode_bag yStar
      exact ⟨hcard, hbl, hbag, hnew_edges_zero yStar hnew_star⟩
    · intro i hi
      obtain ⟨hu, hv, huv, hadj, _, _, htgt, _⟩ := hedge_info i hi
      wr_set yStar := D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv)
      have hspec := (D'_td.topEdgeNode_spec hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hadj).1
      refine ⟨hu, hv, Nat.ne_of_lt huv, by rw [htop1_eq _ hu]; exact hnid'_lt _,
        by rw [htop1_eq _ hv]; exact hnid'_lt _, ?_, ?_⟩
      · dsimp only; rw [htgt, hbagOf_eq yStar]; exact hspec.1
      · dsimp only; rw [htgt, hbagOf_eq yStar]; exact hspec.2
  -- 2. `edges1.length = cap * (B * B)`
  have hedges1_len : edges1.length = cap * (B * B) :=
    refGraftPlaceEdgesFlat_length hedg_len htgt_lt nEdges le_rfl
  -- 3. `D'.IsAnnotatedTD G (Finset.range n)`
  have hD'_ann : D'.IsAnnotatedTD G (Finset.range n) := by
    refine ⟨hD', fun y e => ?_⟩
    dsimp only [D']
    cases hy : eLoc y with
    | inr x =>
      have hs := hkept_spec y x hy
      rw [hAT_edges x.1 e]
      constructor
      · rintro ⟨u, hu, v, hv, hu', hv', hadj, rfl, htop⟩
        exact ⟨u, hu, v, hv, hu', hv', hadj, rfl,
          (refGraft_kept_topEdgeNode_iff hD hD' hs.2.1 hs.2.2.1 hu' hv' hadj).mpr htop⟩
      · rintro ⟨u, hu, v, hv, hu', hv', hadj, rfl, htop⟩
        exact ⟨u, hu, v, hv, hu', hv', hadj, rfl,
          (refGraft_kept_topEdgeNode_iff hD hD' hs.2.1 hs.2.2.1 hu' hv' hadj).mp htop⟩
    | inl uLoc =>
      rw [refGraftPlaceEdgesMap_mem_iff]
      constructor
      · rintro ⟨i, hi, rfl, htgt_eq⟩
        obtain ⟨hu, hv, _, hadj, _, _, htgt, _⟩ := hedge_info i hi
        have hy_eq : D'_td.topEdgeNode hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) = y :=
          hnid'_inj (htgt.symm.trans htgt_eq)
        exact ⟨_, Finset.mem_range.mpr hu, _, Finset.mem_range.mpr hv,
          Finset.mem_range.mpr hu, Finset.mem_range.mpr hv, hadj, rfl, hy_eq⟩
      · rintro ⟨a, ha, b, hb, ha', hb', hadj, rfl, htop'⟩
        have hab_ne : a ≠ b := G.ne_of_adj hadj
        -- Normalize endpoints to `(u, v)` with `u < v`
        have hex_uv : ∃ u v, u < v ∧ (∃ (hu : u ∈ Finset.range n) (hv : v ∈ Finset.range n),
            G.Adj u v ∧ s(a, b) = s(u, v) ∧ D'_td.topEdgeNode hD' hu hv = y) := by
          rcases lt_or_gt_of_ne hab_ne with hlt | hlt
          · exact ⟨a, b, hlt, ha', hb', hadj, rfl, htop'⟩
          · refine ⟨b, a, hlt, hb', ha', hadj.symm, Sym2.eq_swap, ?_⟩
            -- `topEdgeNode` is symmetric in `a, b` when `G.Adj a b`!
            have hs1 := D'_td.topEdgeNode_spec hD' ha' hb' hadj
            have hs2 := D'_td.topEdgeNode_spec hD' hb' ha' hadj.symm
            have h1 := hs2.2 _ hs1.1.2 hs1.1.1
            have h2 := hs1.2 _ hs2.1.2 hs2.1.1
            exact (D'_td.tree.ancestor_antisymm h1 h2).trans htop'
        obtain ⟨u, v, huv, hu', hv', hadj_uv, hsym, htop_uv⟩ := hex_uv
        wr_set tOld := AT.toRootedTD.topEdgeNode hD hu' hv'
        have htOld_exp : tOld ∈ exploration G (Finset.range n) AT.toRootedTD Tpref X := by
          by_contra htNE
          wr_set xKept : { x : Fin m // ∃ b ∈ blockages G (Finset.range n) AT.toRootedTD Tpref X, AT.tree.Ancestor b x } :=
            ⟨tOld, (hkept_iff tOld).mpr htNE⟩
          have hs := hkept_spec (eLoc.symm (Sum.inr xKept)) xKept (eLoc.apply_symm_apply _)
          have htop_k : D'_td.topEdgeNode hD' hu' hv' = eLoc.symm (Sum.inr xKept) :=
            (refGraft_kept_topEdgeNode_iff hD hD' hs.2.1 hs.2.2.1 hu' hv' hadj_uv).mpr rfl
          have : eLoc y = Sum.inr xKept := by rw [← htop_uv, htop_k, eLoc.apply_symm_apply]
          rw [hy] at this; cases this
        have hmem_old : s(u, v) ∈ AT.edges tOld :=
          (hAT_edges tOld _).mpr ⟨u, hu', v, hv', hu', hv', hadj_uv, rfl, rfl⟩
        obtain ⟨i, hi, hiU, hiV⟩ := (hedge_spec u v).mpr ⟨huv, tOld, htOld_exp, hmem_old⟩
        obtain ⟨hu_i, hv_i, _, _, _, _, htgt_i, _⟩ := hedge_info i hi
        refine ⟨i, hi, by rw [hiU, hiV]; exact hsym, ?_⟩
        rw [htgt_i]; congr 1
        have heq_u : edgeU.getD i 0 = u := hiU
        have heq_v : edgeV.getD i 0 = v := hiV
        subst heq_u; subst heq_v; exact htop_uv
  -- 4. Exact `edges1` flat row for every `y : Fin m'`
  refine ⟨hvalid, hedges1_len, D', rfl, fun y x hy => by dsimp only [D']; rw [hy], hD'_ann, fun y => ?_⟩
  have hbag_fin : ∀ {S : Finset ℕ} {E : Finset (Sym2 ℕ)}, FinGraph.IsCanonical ⟨S, E⟩ →
      bagFinGraph S E = ⟨S, E⟩ := by
    intro S E hcan; dsimp only [bagFinGraph]; congr 1; ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun he => hcan e he
  have hcan_all : ∀ x, FinGraph.IsCanonical ⟨bagOf x, refGraftPlaceEdgesMap top1 dep1 edgeU edgeV edgeOf0 nEdges x⟩ :=
    refGraftPlaceEdges_canonical (fun _ a ha => absurd ha (Finset.notMem_empty a))
      (fun i hi => by
        obtain ⟨hu, hv, huv, hadj, _, _, htgt, _⟩ := hedge_info i hi
        have hspec := (D'_td.topEdgeNode_spec hD' (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv) hadj).1
        exact ⟨Nat.ne_of_lt huv, by rw [htgt, hbagOf_eq]; exact hspec.1, by rw [htgt, hbagOf_eq]; exact hspec.2⟩)
      nEdges le_rfl
  cases hy : eLoc y with
  | inl uLoc =>
    dsimp only [D']; rw [hy]
    rw [← hbagOf_eq y, hbag_fin (hcan_all (nid' y))]
    exact refGraftPlaceEdgesFlat_row hedg_len htgt_lt (hnid'_lt y)
      (by rw [hbagOf_eq y]; exact hnew_edges_zero y ⟨uLoc, hy⟩) nEdges le_rfl
  | inr x =>
    dsimp only [D']; rw [hy]
    have hnot_tgt : ∀ i < nEdges, refGraftEdgeTarget top1 dep1 (edgeU.getD i 0) (edgeV.getD i 0) ≠ nid' y := by
      intro i hi heq
      obtain ⟨_, _, _, _, _, _, htgt, ⟨uStar, huStar⟩⟩ := hedge_info i hi
      have hyeq := hnid'_inj (htgt.symm.trans heq)
      rw [hyeq, hy] at huStar; cases huStar
    rw [refGraftPlaceEdgesFlat_row_untouched hedg_len htgt_lt (hnid'_lt y) nEdges le_rfl hnot_tgt]
    have hs := hkept_spec y x hy
    rw [hs.2.1]; exact hs.2.2.2

/-- Full Phase 4b pure semantic bridge: proves all 6 Phase 4b WRAM preconditions, `RefGraftActiveTD`,
`hlr'`, and `RefNewOrderOk` for the updated active tree decomposition `D'`. -/
public lemma refGraft_phase4b_spec {m ms capIn capX : ℕ}
    {G : SimpleGraph ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap mLive root nFree nTot nBlk S_base localCap : ℕ}
    {nid : Fin m → ℕ} {blkL : List ℕ}
    {g0 g2 : TdGeomArrays} {dep0 height0 top0 free0 free2 topOrd0 ordOut0 : List ℕ}
    {nFree' rootG : ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G (Finset.range n) AT.toRootedTD Tpref k c
      (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hactive : RefGraftActiveTD G (Finset.range n) n B cap mLive root nFree g0 dep0 height0 top0 free0 AT nid)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G (Finset.range n) AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G (Finset.range n) AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G (Finset.range n) AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G (Finset.range n) AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    (out4a : RefGraftPhase4aOut G (Finset.range n) AT hAT hbin Tpref hpref hne X hmin
      n B BX cap mLive root nFree nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a out3b g2 height0 free2 nFree' rootG)
    (hfin_props :
      (refGraftFinal hAT.1 hbin hpref hne hmin (expandedTD hIn hExp hmX_le) hbinX p3a.leafOf p3a.xsOf).toRootedTD.IsRootedTD G (Finset.range n) ∧
      (refGraftFinal hAT.1 hbin hpref hne hmin (expandedTD hIn hExp hmX_le) hbinX p3a.leafOf p3a.xsOf).toRootedTD.tree.IsBinary)
    (heU_len : p1.nEdges ≤ p1.edgeU.length) (heV_len : p1.nEdges ≤ p1.edgeV.length)
    (htopOrd0_len : out3b.kNew ≤ topOrd0.length) (hordOut0_len : out3b.kNew ≤ ordOut0.length) :
    let kNew := out3b.kNew
    let bfsRes := refGraftBfsOrdModel cap g2.leftList g2.rightList p1.inBlk kNew (1, topOrd0.set 0 rootG)
    let topOrd := bfsRes.2.take kNew
    let ordOut := topOrd.reverse ++ ordOut0.drop kNew
    let ord := ordOut.take kNew
    let dep1 := computeDepthsModel cap topOrd g2.parList dep0 kNew
    let height1 := refGraftUpdateHeightsModel cap ordOut g2.leftList g2.rightList kNew height0
    let bagOf : ℕ → Finset ℕ := fun s =>
      if h : ∃ y : Fin out4a.m', out4a.nid' y = s then out4a.D'_td.bag h.choose else ∅
    let edgeOf0 : ℕ → Finset (Sym2 ℕ) := fun _ => ∅
    let top1 := updateTopListModel cap ord g2.parList bagOf top0 ord.length
    let edges1 := refGraftPlaceEdgesFlat B top1 dep1 p1.edgeU p1.edgeV bagOf edgeOf0 g2.edgesFlat p1.nEdges
    let g3 : TdGeomArrays := ⟨g2.parList, g2.leftList, g2.rightList, g2.blList, g2.bagFlat, edges1⟩
    -- 1. `refGraftBfsOrder` validity
    RefGraftBfsOrderValid ⟨kNew, rootG, cap, g2.leftList, g2.rightList, p1.inBlk, topOrd0⟩ ∧
    bfsRes.1 = kNew ∧
    -- 2. `tdComputeDepths` preconditions (independent of `ws`)
    topOrd.length = kNew ∧
    (∀ i (hi : i < topOrd.length), topOrd[i]'hi < cap ∧ g2.parList.getD (topOrd[i]'hi) cap ≤ cap) ∧
    (∀ i (hi : i < topOrd.length),
      let dcur := computeDepthsModel cap topOrd g2.parList dep0 i
      let p := g2.parList.getD (topOrd[i]'hi) cap
      p < cap → dcur.getD p 0 + 1 ≤ cap) ∧
    -- 3. `refGraftUpdateHeights` preconditions (independent of `ws`)
    kNew ≤ ordOut.length ∧
    (∀ i < kNew, ordOut.getD i 0 < cap) ∧
    (∀ i < kNew,
      (refGraftUpdateHeightsModel cap ordOut g2.leftList g2.rightList (i + 1) height0).getD (ordOut.getD i 0) 0 ≤ cap) ∧
    -- 4. `tdUpdateTopList` preconditions
    (∀ i (hi : i < ord.length),
      let x := ord[i]'hi
      let p := g2.parList.getD x cap
      x < cap ∧ p ≤ cap ∧
      g2.blList.getD x 0 = (bagOf x).card ∧ (bagOf x).card ≤ B ∧
      flatRow g2.bagFlat B x = encodeBagRow B (bagOf x) ∧
      (∀ u ∈ bagOf x, u < n) ∧
      (p < cap → p ≠ x ∧ g2.blList.getD p 0 = (bagOf p).card ∧ (bagOf p).card ≤ B ∧
        flatRow g2.bagFlat B p = encodeBagRow B (bagOf p))) ∧
    -- 5. `refGraftPlaceEdges` validity
    RefGraftPlaceEdgesValid ⟨p1.nEdges, cap, n, B, p1.edgeU, p1.edgeV, top1, dep1,
      g2.blList, g2.bagFlat, g2.edgesFlat, bagOf, edgeOf0⟩ ∧
    -- 6. Final `D'` with `RefGraftActiveTD`, `hlr'`, and `RefNewOrderOk`
    ∃ D' : AnnotatedTD (Fin out4a.m'),
      D'.toRootedTD = out4a.D'_td ∧
      RefGraftActiveTD G (Finset.range n) n B cap out4a.m' rootG nFree' g3 dep1 height1 top1 free2 D' out4a.nid' ∧
      (∀ y : Fin out4a.m', g3.leftList.getD (out4a.nid' y) cap ≤ cap ∧ g3.rightList.getD (out4a.nid' y) cap ≤ cap) ∧
      RefNewOrderOk AT nid D' out4a.nid' ord ∧
      ord.length = kNew := by
  intro kNew bfsRes topOrd ordOut ord dep1 height1 bagOf edgeOf0 top1 edges1 g3
  obtain ⟨-, -, hB_pos, -, -, -, -, -, -, -, -, -, hdep0_len, hheight0_len, htop0_len, -,
    -, -, hVG_lt, -, htop0_spec, -, -, -, -⟩ := hactive
  -- Transport `IsRootedTD` and `IsBinary` to `out4a.D'_td`
  obtain ⟨eIso⟩ := out4a.hiso
  have hD'_td : out4a.D'_td.IsRootedTD G (Finset.range n) := refGraftTDIso_isRootedTD eIso hfin_props.1
  have hD'_bin : out4a.D'_td.tree.IsBinary := refGraftTDIso_isBinary eIso hfin_props.2
  have hm'_le_cap : Fintype.card (Fin out4a.m') ≤ cap := by
    rw [Fintype.card_fin]; have := out4a.hfree_sum; exact Nat.le_trans (Nat.le_add_right _ _) (le_of_eq this)
  -- Prefix `F_new` of newly allocated nodes
  let F_new : Finset (Fin out4a.m') := Finset.univ.filter fun y => ∃ u, out4a.eLoc y = Sum.inl u
  have hF_mem : ∀ y : Fin out4a.m', y ∈ F_new ↔ ∃ u, out4a.eLoc y = Sum.inl u := fun y => by
    simp only [F_new, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF_card : F_new.card = kNew := by
    have hbij : F_new = (Finset.univ : Finset (Fin kNew)).image (fun u => out4a.eLoc.symm (Sum.inl u)) := by
      ext y; simp only [hF_mem, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hy⟩; exact ⟨u, out4a.eLoc.injective (by rw [out4a.eLoc.apply_symm_apply, hy])⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, out4a.eLoc.apply_symm_apply _⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (out4a.eLoc.symm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hF_pref : out4a.D'_td.tree.IsPrefix F_new := fun c hc p hcp =>
    (hF_mem p).mpr (out4a.hnew_parent c p hcp ((hF_mem c).mp hc))
  have hF_root : out4a.D'_td.tree.root ∈ F_new := (hF_mem _).mpr out4a.hnew_root
  -- `inBlk` vanishes on `F_new` and is nonzero on blockage children of `F_new`
  have hinBlk_in : ∀ y ∈ F_new, p1.inBlk.getD (out4a.nid' y) 0 = 0 := by
    intro y hyF
    apply p1.hinBlk_zero (out4a.nid' y) (out4a.hnid'_lt y)
    intro bIdx hbIdx heq
    have hmem : blkL.getD bIdx 0 ∈ blkL.take nBlk := by
      rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hbIdx hblkL_len)]
      have : blkL[bIdx]'(lt_of_lt_of_le hbIdx hblkL_len) =
          (blkL.take nBlk)[bIdx]'(by rw [List.length_take, Nat.min_eq_left hblkL_len]; exact hbIdx) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨b, hbB, hbn⟩ := (hblkL_mem _).mp hmem
    obtain ⟨_, _, _, hnot_inl⟩ := (out4a.hkept_blk_iff y).mp ⟨b, hbB, heq.symm.trans hbn.symm⟩
    exact hnot_inl ((hF_mem y).mp hyF)
  have hinBlk_out : ∀ c p : Fin out4a.m', out4a.D'_td.tree.parent c = some p → p ∈ F_new → c ∉ F_new →
      p1.inBlk.getD (out4a.nid' c) 0 ≠ 0 := by
    intro c p hcp hpF hcNF
    obtain ⟨b, hbB, hcb⟩ := (out4a.hkept_blk_iff c).mpr ⟨p, hcp, (hF_mem p).mp hpF, fun h => hcNF ((hF_mem c).mpr h)⟩
    have hmem : nid b ∈ blkL.take nBlk := (hblkL_mem _).mpr ⟨b, hbB, rfl⟩
    obtain ⟨bIdx, hbIdx, hbEq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hbIdx
    have hbIdx_lt : bIdx < nBlk := lt_of_lt_of_le hbIdx (Nat.min_le_left _ _)
    have hbEq' : blkL.getD bIdx 0 = nid b := by
      rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hbIdx (Nat.min_le_right _ _))]; rwa [List.getElem_take] at hbEq
    rw [hcb, ← hbEq', p1.hinBlk_set bIdx hbIdx_lt]; exact Nat.succ_ne_zero _
  -- Step 1: BFS order (`refGraftBfsOrdModel_spec`)
  have hbfs := refGraftBfsOrdModel_spec (D := out4a.D'_td) hF_pref hF_root out4a.hnid'_inj out4a.hnid'_lt
    out4a.hleft_len out4a.hright_len p1.hinBlk_len
    (fun x => (out4a.hnode x).2.2.2.2.2.2.1) (fun x => (out4a.hnode x).2.2.2.2.2.2.2.1)
    (fun x => (out4a.hnode x).2.2.2.2.2.2.2.2.1) (fun x => (out4a.hnode x).2.2.2.2.2.2.2.2.2)
    hinBlk_in hinBlk_out (by rw [hF_card]; exact htopOrd0_len)
  rw [hF_card, ← out4a.hrootG] at hbfs
  obtain ⟨hbfs_valid, hbfs_fin, htopOrd_nd, htopOrd_mem, htopOrd_topDown⟩ := hbfs
  change bfsRes.1 = kNew at hbfs_fin
  change topOrd.Nodup at htopOrd_nd
  change ∀ s, s ∈ topOrd ↔ ∃ y ∈ F_new, out4a.nid' y = s at htopOrd_mem
  have hbfs_len : bfsRes.2.length = topOrd0.length := by
    dsimp only [bfsRes]; rw [refGraftBfsOrdModel_length, List.length_set]
  have htopOrd_len : topOrd.length = kNew := by
    dsimp only [topOrd]; rw [List.length_take, hbfs_len]; exact Nat.min_eq_left htopOrd0_len
  have htopOrd_get : ∀ i < kNew, topOrd.getD i 0 = bfsRes.2.getD i 0 := fun i hi => by
    dsimp only [topOrd]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, hbfs_len, Nat.min_eq_left htopOrd0_len]; exact hi),
      List.getElem_take, ← List.getD_eq_getElem _ _ (by rw [hbfs_len]; exact lt_of_lt_of_le hi htopOrd0_len)]
  have htopOrd_topDown' : ∀ i j, i < topOrd.length → j < topOrd.length → ∀ x y : Fin out4a.m',
      topOrd.getD i 0 = out4a.nid' x → topOrd.getD j 0 = out4a.nid' y → out4a.D'_td.tree.parent y = some x → i < j := by
    intro i j hi hj x y hix hjy hpy
    rw [htopOrd_len] at hi hj
    exact htopOrd_topDown i j hi hj x y ((htopOrd_get i hi).symm.trans hix) ((htopOrd_get j hj).symm.trans hjy) hpy
  -- Step 2: Reversed bottom-up order `ord = ordOut.take kNew = topOrd.reverse`
  have hordOut_len : ordOut.length = ordOut0.length := by
    dsimp only [ordOut]; rw [List.length_append, List.length_reverse, htopOrd_len, List.length_drop]
    exact Nat.add_sub_of_le hordOut0_len
  have hord_eq : ord = topOrd.reverse := by
    dsimp only [ord, ordOut]
    rw [List.take_append_of_le_length (by rw [List.length_reverse, htopOrd_len]),
      List.take_of_length_le (by rw [List.length_reverse, htopOrd_len])]
  have hord_len : ord.length = kNew := by rw [hord_eq, List.length_reverse, htopOrd_len]
  have hord_nd : ord.Nodup := by rw [hord_eq]; exact List.nodup_reverse.mpr htopOrd_nd
  have hord_mem : ∀ s, s ∈ ord ↔ ∃ y ∈ F_new, out4a.nid' y = s := fun s => by
    rw [hord_eq, List.mem_reverse]; exact htopOrd_mem s
  have hord_get_rev : ∀ i < kNew, ordOut.getD i 0 = topOrd.getD (kNew - 1 - i) 0 := fun i hi => by
    have hi1 : i < ordOut.length := by rw [hordOut_len]; exact lt_of_lt_of_le hi hordOut0_len
    have hi2 : i < ord.length := by rw [hord_len]; exact hi
    have h1 : ordOut.getD i 0 = ord[i]'hi2 := by
      rw [List.getD_eq_getElem _ _ hi1]; dsimp only [ord]; rw [List.getElem_take]
    rw [h1]
    have h2 : ord[i]'hi2 = topOrd.reverse[i]'(by rw [List.length_reverse, htopOrd_len]; exact hi) := by
      simp only [hord_eq]
    rw [h2, List.getElem_reverse, List.getD_eq_getElem _ _ (by rw [htopOrd_len]; wr_omega)]
    congr 1; rw [htopOrd_len]
  have hord_botUp : ∀ i j, i < kNew → j < kNew → ∀ c p : Fin out4a.m',
      ordOut.getD i 0 = out4a.nid' c → ordOut.getD j 0 = out4a.nid' p → out4a.D'_td.tree.parent c = some p → i < j := by
    intro i j hi hj c p hic hjp hcp
    rw [hord_get_rev i hi] at hic; rw [hord_get_rev j hj] at hjp
    have hlt := htopOrd_topDown' (kNew - 1 - j) (kNew - 1 - i) (by rw [htopOrd_len]; wr_omega)
      (by rw [htopOrd_len]; wr_omega) p c hjp hic hcp
    wr_omega
  -- Step 3: `computeDepthsModel` on `topOrd`
  obtain ⟨hdep_inv, hdep_pre⟩ := refGraft_computeDepths_spec hF_pref out4a.hnid'_inj out4a.hnid'_lt
    hm'_le_cap out4a.hpar_len hdep0_len
    (fun y => by have hp := (out4a.hnode y).2.2.2.1; cases h : out4a.D'_td.tree.parent y <;> simpa [h] using hp)
    htopOrd_nd htopOrd_mem htopOrd_topDown'
  have hdep1_len : dep1.length = cap := by dsimp only [dep1]; rw [computeDepthsModel_length, hdep0_len]
  have hdep1_new : ∀ y : Fin out4a.m', (∃ u, out4a.eLoc y = Sum.inl u) → dep1.getD (out4a.nid' y) 0 = out4a.D'_td.tree.depth y := by
    intro y hy
    have hmem : out4a.nid' y ∈ topOrd := (htopOrd_mem _).mpr ⟨y, (hF_mem y).mpr hy, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hget' : topOrd.getD i 0 = out4a.nid' y := by rw [List.getD_eq_getElem _ _ hi]; exact hget
    have h := hdep_inv topOrd.length le_rfl i hi y hget'
    rwa [htopOrd_len] at h
  -- Step 4: `refGraftUpdateHeightsModel` on `ordOut`
  have hh0_kept : ∀ y : Fin out4a.m', y ∉ F_new → height0.getD (out4a.nid' y) 0 = out4a.D'_td.tree.height y := by
    intro y hyNF
    cases hy : out4a.eLoc y with
    | inl u => exact absurd ((hF_mem y).mpr ⟨u, hy⟩) hyNF
    | inr x => exact (out4a.hkept_spec y x hy).2.2.2.2.1
  obtain ⟨hh_inv, hh_pre⟩ := refGraft_updateHeights_spec out4a.hnid'_inj out4a.hnid'_lt hm'_le_cap hheight0_len
    (by rw [hordOut_len]; exact hordOut0_len)
    (fun x => (out4a.hnode x).2.2.2.2.2.2.1) (fun x => (out4a.hnode x).2.2.2.2.2.2.2.1)
    (fun x => (out4a.hnode x).2.2.2.2.2.2.2.2.2) hh0_kept hord_nd hord_mem hord_botUp
  have hheight1_len : height1.length = cap := by dsimp only [height1]; rw [refGraftUpdateHeightsModel_length, hheight0_len]
  have hheight1_all : ∀ y : Fin out4a.m', height1.getD (out4a.nid' y) 0 = out4a.D'_td.tree.height y := by
    intro y
    by_cases hyF : y ∈ F_new
    · have hm : out4a.nid' y ∈ ord := (hord_mem _).mpr ⟨y, hyF, rfl⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
      have hi_lt : i < kNew := hord_len ▸ hi
      have hget' : ordOut.getD i 0 = out4a.nid' y := by
        rw [List.getD_eq_getElem _ _ (by rw [hordOut_len]; exact lt_of_lt_of_le hi_lt hordOut0_len)]
        dsimp only [ord] at hget; rwa [List.getElem_take] at hget
      exact (hh_inv kNew le_rfl).2 i hi_lt y hget'
    · exact (hh_inv kNew le_rfl).1 y hyF
  -- Step 5: `updateTopListModel` on `ord`
  have hbagOf_eq : ∀ y : Fin out4a.m', bagOf (out4a.nid' y) = out4a.D'_td.bag y := fun y => by
    dsimp only [bagOf]
    have hex : ∃ z : Fin out4a.m', out4a.nid' z = out4a.nid' y := ⟨y, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg out4a.D'_td.bag (out4a.hnid'_inj hex.choose_spec)
  have htop0_kept : ∀ u (hu : u < n), out4a.D'_td.topNode hD'_td (Finset.mem_range.mpr hu) ∉ F_new →
      top0.getD u 0 = out4a.nid' (out4a.D'_td.topNode hD'_td (Finset.mem_range.mpr hu)) := by
    intro u hu hnotF
    cases hy : out4a.eLoc (out4a.D'_td.topNode hD'_td (Finset.mem_range.mpr hu)) with
    | inl uL => exact absurd ((hF_mem _).mpr ⟨uL, hy⟩) hnotF
    | inr x =>
      have hs := out4a.hkept_spec _ x hy
      have hx_top : x.1 = AT.toRootedTD.topNode hAT.1 (Finset.mem_range.mpr hu) :=
        (refGraft_kept_topNode_iff hAT.1 hD'_td hs.2.1 hs.2.2.1 (Finset.mem_range.mpr hu)).mp rfl
      rw [htop0_spec hAT.1 u (Finset.mem_range.mpr hu), ← hx_top, hs.1]
  have htop1_len : top1.length = n := by dsimp only [top1]; rw [updateTopListModel_length, htop0_len]
  have htop1_eq : ∀ u (hu : u < n), top1.getD u 0 = out4a.nid' (out4a.D'_td.topNode hD'_td (Finset.mem_range.mpr hu)) :=
    refGraft_updateTopList_spec hD'_td out4a.hnid'_inj out4a.hnid'_lt htop0_len hbagOf_eq
      (fun y => by have hp := (out4a.hnode y).2.2.2.1; cases h : out4a.D'_td.tree.parent y <;> simpa [h] using hp)
      hord_mem htop0_kept
  -- Step 6: `refGraftPlaceEdgesFlat` and final `D'`
  obtain ⟨hplace_valid, hedges1_len, D', hD'_toTD, hD'_kept_edges, hD'_ann, hedges1_rows⟩ :=
    refGraft_phase4b_edges_spec out4a.eLoc hAT hD'_td out4a.hnid'_inj out4a.hnid'_lt
      htop1_len hdep1_len out4a.hbl_len out4a.hbag_len out4a.hedges_len heU_len heV_len p1.hedge_spec
      (fun y => ⟨(out4a.hnode y).1, (out4a.hnode y).2.1, (out4a.hnode y).2.2.1⟩)
      out4a.hnew_edges_zero
      (fun y x hy => let h := out4a.hkept_spec y x hy; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      htop1_eq hdep1_new bagOf hbagOf_eq
  -- Assemble all conclusions!
  refine ⟨hbfs_valid, hbfs_fin, htopOrd_len, ?_, hdep_pre,
    by rw [hordOut_len]; exact hordOut0_len, ?_, hh_pre, ?_, hplace_valid, ?_⟩
  · intro i hi
    obtain ⟨y, _, hyi⟩ := (htopOrd_mem _).mp (List.getElem_mem hi)
    rw [← hyi]
    refine ⟨out4a.hnid'_lt y, ?_⟩
    have hp := (out4a.hnode y).2.2.2.1
    cases hpy : out4a.D'_td.tree.parent y with
    | none => rw [hpy] at hp; dsimp only at hp; exact le_of_eq hp
    | some p => rw [hpy] at hp; dsimp only at hp; rw [hp]; exact le_of_lt (out4a.hnid'_lt p)
  · intro i hi
    have hm : ordOut.getD i 0 ∈ ord := by
      rw [List.getD_eq_getElem _ _ (by rw [hordOut_len]; exact lt_of_lt_of_le hi hordOut0_len)]
      have : ordOut[i]'(by rw [hordOut_len]; exact lt_of_lt_of_le hi hordOut0_len) =
          ord[i]'(hord_len.symm ▸ hi) := by dsimp only [ord]; rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨y, _, hyEq⟩ := (hord_mem _).mp hm
    rw [← hyEq]; exact out4a.hnid'_lt y
  · intro i hi
    obtain ⟨y, _, hyi⟩ := (hord_mem _).mp (List.getElem_mem hi)
    dsimp only; rw [← hyi, hbagOf_eq y]
    have hny := out4a.hnode y
    have hpar_le : g2.parList.getD (out4a.nid' y) cap ≤ cap := by
      have hp := hny.2.2.2.1
      cases hpy : out4a.D'_td.tree.parent y with
      | none => rw [hpy] at hp; dsimp only at hp; exact le_of_eq hp
      | some p => rw [hpy] at hp; dsimp only at hp; rw [hp]; exact le_of_lt (out4a.hnid'_lt p)
    refine ⟨out4a.hnid'_lt y, hpar_le, hny.2.1, hny.1, hny.2.2.1,
      fun u hu => Finset.mem_range.mp (hD'_td.1 y hu), fun hp_lt => ?_⟩
    have hp := hny.2.2.2.1
    cases hpy : out4a.D'_td.tree.parent y with
    | none => rw [hpy] at hp; dsimp only at hp; wr_omega
    | some p =>
      rw [hpy] at hp; dsimp only at hp
      rw [hp, hbagOf_eq p]
      have hnp := out4a.hnode p
      have hne_py : p ≠ y := fun he => by
        subst he
        have := out4a.D'_td.tree.depth_eq_succ_of_parent hpy; wr_omega
      exact ⟨fun h => hne_py (out4a.hnid'_inj h), hnp.2.1, hnp.1, hnp.2.2.1⟩
  · -- Assemble `D'` with `RefGraftActiveTD`, `hlr'`, and `RefNewOrderOk`
    refine ⟨D', hD'_toTD, ?_, fun y => ⟨(out4a.hnode y).2.2.2.2.1, (out4a.hnode y).2.2.2.2.2.1⟩, ?_, hord_len⟩
    · -- `RefGraftActiveTD`
      refine ⟨hD'_ann, hD'_toTD.symm ▸ hD'_bin, hB_pos, (Fintype.card_fin out4a.m').symm, out4a.hfree_sum,
        by rw [hD'_toTD]; exact out4a.hrootG,
        out4a.hpar_len, out4a.hleft_len, out4a.hright_len, out4a.hbl_len, out4a.hbag_len, hedges1_len,
        hdep1_len, hheight1_len, htop1_len, out4a.hfree_len, out4a.hnid'_inj, out4a.hnid'_lt, hVG_lt,
        fun y => ?_, fun hD'_alt v hv => by
          have htop_eq' : D'.toRootedTD.topNode hD'_alt hv = out4a.D'_td.topNode hD'_td hv := by
            generalize D'.toRootedTD = T at hD'_alt hD'_toTD
            subst hD'_toTD; congr 1
          rw [htop_eq']; exact htop1_eq v (Finset.mem_range.mp hv),
        out4a.hfree_nodup, out4a.hfree_sub, out4a.hfree_part, out4a.hret_zero⟩
      have hny := out4a.hnode y
      refine ⟨by rw [hD'_toTD]; exact hny.1, by rw [hD'_toTD]; exact hny.2.1,
        by rw [hD'_toTD]; exact hny.2.2.1, hedges1_rows y,
        by have hp := hny.2.2.2.1; rw [hD'_toTD]; cases h : out4a.D'_td.tree.parent y <;> simpa [h] using hp,
        by rw [hD'_toTD]; exact hny.2.2.2.2.2.2.1, by rw [hD'_toTD]; exact hny.2.2.2.2.2.2.2.1,
        hny.2.2.2.2.2.2.2.2.1, by rw [hD'_toTD]; exact hny.2.2.2.2.2.2.2.2.2,
        by rw [hD'_toTD]; exact hheight1_all y⟩
    · -- `RefNewOrderOk`
      refine ⟨hord_nd, fun s hs => by obtain ⟨y, _, rfl⟩ := (hord_mem s).mp hs; exact ⟨y, rfl⟩,
        fun c p hcp hc => by
          rw [hD'_toTD] at hcp
          obtain ⟨c', hc'F, hc'eq⟩ := (hord_mem _).mp hc
          have hceq : c' = c := out4a.hnid'_inj hc'eq
          exact (hord_mem _).mpr ⟨p, hF_pref c (hceq ▸ hc'F) p hcp, rfl⟩,
        fun i j hi hj c p hci hpj hcp => by
          rw [hD'_toTD] at hcp
          have hi_lt : i < kNew := hord_len ▸ hi
          have hj_lt : j < kNew := hord_len ▸ hj
          have hci' : ordOut.getD i 0 = out4a.nid' c := by
            rw [List.getD_eq_getElem _ _ (by rw [hordOut_len]; exact lt_of_lt_of_le hi_lt hordOut0_len)]
            dsimp only [ord] at hci; rw [List.getElem_take] at hci; exact hci.symm
          have hpj' : ordOut.getD j 0 = out4a.nid' p := by
            rw [List.getD_eq_getElem _ _ (by rw [hordOut_len]; exact lt_of_lt_of_le hj_lt hordOut0_len)]
            dsimp only [ord] at hpj; rw [List.getElem_take] at hpj; exact hpj.symm
          exact hord_botUp i j hi_lt hj_lt c p hci' hpj' hcp,
        fun y hyNot => ?_⟩
      cases hy : out4a.eLoc y with
      | inl u => exact absurd ((hord_mem _).mpr ⟨y, (hF_mem y).mpr ⟨u, hy⟩, rfl⟩) hyNot
      | inr x =>
        have hs := out4a.hkept_spec y x hy
        refine ⟨x.1, hs.1, by rw [hD'_toTD]; exact hs.2.1, hD'_kept_edges y x hy,
          by rw [hD'_toTD]; exact hs.2.2.1,
          by rw [hD'_toTD]; exact hs.2.2.2.2.2.1, by rw [hD'_toTD]; exact hs.2.2.2.2.2.2⟩

end RefGraftPhase4bSpecProof

end MinorDecomp.Dyn
