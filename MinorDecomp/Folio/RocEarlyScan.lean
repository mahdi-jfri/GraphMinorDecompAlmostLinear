module

public import MinorDecomp.Folio.RocBagApex
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.RowsOrCliqueApex
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Early-clique prefix graph, `K_h`-row scanner, and `K_h`-model extractor (`RocEarlyScan`)

This file provides the pure mathematics and linear-time Word-RAM building blocks for the early
clique recovery phase of **the rows-or-clique step of Lemma 14.1** (Section 14):

1. **Prefix induced subgraphs `G_k = inducedSubgraph G (Finset.range k)`:**
   - `inducedOrigV_range`: `inducedOrigV G (Finset.range k) = List.range k` for `k ≤ G.n`, so
     vertex IDs are preserved identically in `G_k` and edge IDs map back via `rocIndOrigE`.
   - `inducedSubgraph_range_hasMinor_mono`: `K_h`-minor containment is monotone in `k`.
   - `rocBuildPrefixGraph`: builds `G_k` + `origV` + `origE` in `O(G.size + 1)` time.
2. **Simple-graph completeness and `K_h`-row characterization:**
   - `isSimple_complete_iff_edges_len`: a simple graph on `h` vertices is complete iff
     `2 * H.m = h * (h - 1)`.
   - `hasKhRow_iff_hasMinor`: in any value-mode folio row list `IsFolioRows G [] _ h rows`,
     `(completeGraph h).HasMinor G` iff some `R ∈ rows` has `R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1)`.
   - `rocHasKhRow`: scans `encodeConcreteRows rows` (at `X = []`) in `O(rows.length + 1)` time.
3. **`K_h`-model extraction from a model-mode folio table (`rocExtractKhModel`):**
   - `minorModel_of_khRowWitness`: turns any valid `RowWitness` of a `K_h` row in `G_k` into a
     `MinorModel` of `completeGraph h` in `G`.
   - `rocSkipEncLists`, `rocFillKhSlots`, `rocEmitKhEdges`, `rocExtractKhModel`: deterministic
     Word-RAM procedures extracting `1 :: M.encode` in `O(tblLen + h^2 + 1)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure mathematics of vertex prefixes `G_k` -/

lemma filter_range_lt {n k : ℕ} (hk : k ≤ n) :
    (List.range n).filter (fun v => decide (v ∈ Finset.range k)) = List.range k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by wr_omega
    subst hk0; rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hkn : k ≤ n
    · have hnot : ¬ (n ∈ Finset.range k) := by simp; wr_omega
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih hkn
    · have hkeq : k = n + 1 := by wr_omega
      subst hkeq
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      have hfilt : (List.range n).filter (fun v => decide (v ∈ Finset.range (n + 1))) = List.range n := by
        rw [List.filter_eq_self]
        intro v hv
        simp [Finset.mem_range, Nat.lt_succ_of_lt (List.mem_range.mp hv)]
      simp only [hmem, decide_true, ↓reduceIte, hfilt, List.range_succ]

theorem inducedOrigV_range {G : Graph} {k : ℕ} (hk : k ≤ G.n) :
    inducedOrigV G (Finset.range k) = List.range k :=
  filter_range_lt hk

theorem inducedSubgraph_range_n {G : Graph} {k : ℕ} (hk : k ≤ G.n) :
    (inducedSubgraph G (Finset.range k)).n = k := by
  change (inducedOrigV G (Finset.range k)).length = k
  rw [inducedOrigV_range hk, List.length_range]

theorem inducedNewId_range {k v : ℕ} (hv : v < k) :
    inducedNewId (Finset.range k) v = v := by
  unfold inducedNewId Wram.subNewId
  have hfilt : (List.range v).filter (fun u => decide (u ∈ Finset.range k)) = List.range v := by
    rw [List.filter_eq_self]
    intro u hu
    simp [Finset.mem_range, lt_trans (List.mem_range.mp hu) hv]
  rw [hfilt, List.length_range]

private lemma inducedSubgraph_range_m (G : Graph) (k : ℕ) :
    (inducedSubgraph G (Finset.range k)).m = (rocIndOrigE G (Finset.range k)).length := by
  unfold inducedSubgraph Wram.subGraph Wram.subEdges rocIndOrigE rocIndEdgePred Graph.m
  simp

theorem inducedSubgraph_range_edge_eq {G : Graph} {k : ℕ} (_hk : k ≤ G.n)
    {j : ℕ} (hj : j < (inducedSubgraph G (Finset.range k)).m) :
    let e0 := (rocIndOrigE G (Finset.range k)).getD j 0
    e0 < G.m ∧
    G.edges.getD e0 (0, 0) = (inducedSubgraph G (Finset.range k)).edges.getD j (0, 0) := by
  intro e0
  have hlen : (inducedSubgraph G (Finset.range k)).m = (rocIndOrigE G (Finset.range k)).length :=
    inducedSubgraph_range_m G k
  have hj' : j < (rocIndOrigE G (Finset.range k)).length := hlen ▸ hj
  have he0_mem : e0 ∈ rocIndOrigE G (Finset.range k) := by
    dsimp only [e0]; rw [List.getD_eq_getElem _ 0 hj']; exact List.getElem_mem hj'
  obtain ⟨he0_lt, hpred⟩ := Wram.mem_subOrigE_iff.mp he0_mem
  have hlt12 : (G.edges.getD e0 (0, 0)).1 < k ∧ (G.edges.getD e0 (0, 0)).2 < k := by
    simpa [rocIndEdgePred, Finset.mem_range] using hpred
  refine ⟨he0_lt, ?_⟩
  rw [List.getD_eq_getElem _ _ hj]
  have hmap : (inducedSubgraph G (Finset.range k)).edges[j]'hj =
      (inducedNewId (Finset.range k) (G.edges.getD ((rocIndOrigE G (Finset.range k))[j]'hj') (0, 0)).1,
       inducedNewId (Finset.range k) (G.edges.getD ((rocIndOrigE G (Finset.range k))[j]'hj') (0, 0)).2) :=
    List.getElem_map (f := fun idx =>
      let e := G.edges.getD idx (0, 0)
      (inducedNewId (Finset.range k) e.1, inducedNewId (Finset.range k) e.2))
      (l := rocIndOrigE G (Finset.range k)) (i := j) (h := by simpa [List.length_map] using hj')
  rw [hmap]
  have hget : (rocIndOrigE G (Finset.range k))[j]'hj' = e0 := by
    dsimp only [e0]; rw [List.getD_eq_getElem _ 0 hj']
  rw [hget, inducedNewId_range hlt12.1, inducedNewId_range hlt12.2]

theorem inducedSubgraph_range_self {G : Graph} (hG : G.IsValid) :
    inducedSubgraph G (Finset.range G.n) = G := by
  have hOE : rocIndOrigE G (Finset.range G.n) = List.range G.m := by
    unfold rocIndOrigE Wram.subOrigE
    rw [List.filter_eq_self]
    intro j hj
    have hjlt : j < G.m := List.mem_range.mp hj
    have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem hjlt
    have hlt := hG _ hmem
    simp only [rocIndEdgePred, Finset.mem_range, decide_eq_true_eq]
    exact hlt
  cases G with
  | mk n edges =>
    unfold inducedSubgraph Wram.subGraph Wram.subEdges
    congr 1
    · exact inducedSubgraph_range_n (G := ⟨n, edges⟩) le_rfl
    · change (rocIndOrigE ⟨n, edges⟩ (Finset.range n)).map _ = edges
      rw [hOE]
      apply List.ext_getElem (by simp [Graph.m])
      intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      have hlt := hG edges[i] (List.getElem_mem hi2)
      have hget : edges.getD i (0, 0) = edges[i] := List.getD_eq_getElem edges (0, 0) hi2
      change (inducedNewId (Finset.range n) (edges.getD i (0, 0)).1,
              inducedNewId (Finset.range n) (edges.getD i (0, 0)).2) = edges[i]
      rw [hget, inducedNewId_range hlt.1, inducedNewId_range hlt.2]

/-- Prefix monotonicity of `HasMinor`: if `k₁ ≤ k₂ ≤ G.n`, any `H`-minor in `G_{k₁}` lifts
identically to `G_{k₂}` (and hence to `G` at `k₂ = G.n`). -/
theorem inducedSubgraph_range_hasMinor_mono {G H : Graph} {k₁ k₂ : ℕ}
    (hG : G.IsValid) (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ G.n)
    (hmin : H.HasMinor (inducedSubgraph G (Finset.range k₁))) :
    H.HasMinor (inducedSubgraph G (Finset.range k₂)) := by
  classical
  obtain ⟨M, hM⟩ := hmin
  let G1 := inducedSubgraph G (Finset.range k₁)
  let G2 := inducedSubgraph G (Finset.range k₂)
  have hG1n : G1.n = k₁ := inducedSubgraph_range_n (le_trans h12 h2n)
  have hG2n : G2.n = k₂ := inducedSubgraph_range_n h2n
  have hedge_lift : ∀ j < G1.m, ∃ j2 < G2.m, G2.edges.getD j2 (0, 0) = G1.edges.getD j (0, 0) := by
    intro j hj
    obtain ⟨he0_lt, he0_eq⟩ := inducedSubgraph_range_edge_eq (le_trans h12 h2n) hj
    wr_set e0 := (rocIndOrigE G (Finset.range k₁)).getD j 0
    have hlt1 : (G.edges.getD e0 (0, 0)).1 < k₁ ∧ (G.edges.getD e0 (0, 0)).2 < k₁ := by
      have hG1v := inducedSubgraph_isValid hG (Finset.range k₁)
      have hmem : G1.edges.getD j (0, 0) ∈ G1.edges := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hv := hG1v _ hmem
      rw [← he0_eq, hG1n] at hv; exact hv
    have he0_in2 : e0 ∈ rocIndOrigE G (Finset.range k₂) := by
      rw [rocIndOrigE, Wram.mem_subOrigE_iff]
      refine ⟨he0_lt, ?_⟩
      simp only [rocIndEdgePred, Finset.mem_range, decide_eq_true_eq]
      exact ⟨lt_of_lt_of_le hlt1.1 h12, lt_of_lt_of_le hlt1.2 h12⟩
    obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.mp he0_in2
    have hj2_m : j2 < G2.m := by
      rw [show G2.m = (rocIndOrigE G (Finset.range k₂)).length from inducedSubgraph_range_m G k₂]
      exact hj2
    obtain ⟨_, he2_eq⟩ := inducedSubgraph_range_edge_eq h2n hj2_m
    have he2_e0 : (rocIndOrigE G (Finset.range k₂)).getD j2 0 = e0 := by
      rw [List.getD_eq_getElem _ 0 hj2]; exact hget2
    rw [he2_e0] at he2_eq
    exact ⟨j2, hj2_m, he2_eq.symm.trans he0_eq⟩
  have hadj_lift : ∀ {u v : ℕ}, G1.adj.Adj u v → G2.adj.Adj u v := by
    intro u v ⟨hne, e, he, hjoin⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨j2, hj2, hEq⟩ := hedge_lift j hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj2] at hEq
    exact ⟨hne, G2.edges[j2]'hj2, List.getElem_mem hj2, hEq.symm ▸ hjoin⟩
  have hex_e : ∀ j : Fin H.m, ∃ j2 < G2.m,
      ∃ a ∈ M.branchSet (H.edge j).1, ∃ b ∈ M.branchSet (H.edge j).2,
        Joins (G2.edges.getD j2 (0, 0)) a b := by
    intro j
    obtain ⟨hm1, a, ha, b, hb, hj1⟩ := hM.2.2.2.2.2 j
    obtain ⟨j2, hj2, hEq⟩ := hedge_lift (M.edge.getD j.1 0) hm1
    have hj1' : Joins (G1.edges.getD (M.edge.getD j.1 0) (0, 0)) a b := by
      rw [List.getD_eq_getElem _ _ hm1]; exact hj1
    exact ⟨j2, hj2, a, ha, b, hb, hEq.symm ▸ hj1'⟩
  choose f2 hf2_lt fa hfa fb hfb hfj using hex_e
  let M2 : MinorModel :=
    { branch := M.branch
      edge := (List.finRange H.m).map fun j => f2 j }
  refine ⟨M2, hM.1, by simp [M2], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    have := hM.2.2.1 x hx v hv
    rw [hG1n] at this; rw [hG2n]; wr_omega
  · intro x hx
    have hconn := hM.2.2.2.1 x hx
    refine { nonempty := hconn.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨w⟩ := hconn.preconnected a b
    let emb : G1.adj.induce (M.branchSet x) →g G2.adj.induce (M.branchSet x) :=
      ⟨id, fun h => hadj_lift h⟩
    exact ⟨w.map emb⟩
  · exact hM.2.2.2.2.1
  · intro j
    have hget : M2.edge.getD j.1 0 = f2 j := by
      dsimp only [M2]
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]; rfl
    have hlt2 : M2.edge.getD j.1 0 < G2.m := hget ▸ hf2_lt j
    refine ⟨hlt2, fa j, hfa j, fb j, hfb j, ?_⟩
    have hjeq : G2.edge ⟨M2.edge.getD j.1 0, hlt2⟩ = G2.edges.getD (f2 j) (0, 0) := by
      rw [List.getD_eq_getElem _ _ (hf2_lt j)]
      change G2.edges[M2.edge.getD j.1 0]'hlt2 = G2.edges[f2 j]'(hf2_lt j)
      congr 1
    rw [hjeq]; exact hfj j

theorem not_hasMinor_completeGraph_range_zero {G : Graph} {h : ℕ} (hh : 2 ≤ h) :
    ¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range 0)) := by
  rintro ⟨M, hM⟩
  have hn0 : (inducedSubgraph G (Finset.range 0)).n = 0 := inducedSubgraph_range_n (Nat.zero_le _)
  obtain ⟨⟨v, hv⟩⟩ := (hM.2.2.2.1 0 (by simp [completeGraph]; wr_omega)).nonempty
  have hlt := hM.2.2.1 0 (by simp [completeGraph]; wr_omega) v hv
  wr_omega

/-- When `MU = List.replicate k 1 ++ List.replicate (G.n - k) 0` (`k ≤ G.n`), `Wram.inducedGraph`
agrees with `inducedSubgraph G (Finset.range k)` and its original vertex/edge maps. -/
theorem inducedGraph_prefix_eq {G : Graph} (hG : G.IsValid) {k : ℕ} (hk : k ≤ G.n) :
    let MU := List.replicate k 1 ++ List.replicate (G.n - k) 0
    Wram.inducedGraph G MU = inducedSubgraph G (Finset.range k) ∧
    Wram.inducedOrigV G MU = inducedOrigV G (Finset.range k) ∧
    Wram.inducedOrigE G MU = rocIndOrigE G (Finset.range k) := by
  intro MU
  have hP : ∀ v < G.n, Wram.markPred MU v = decide (v ∈ Finset.range k) := by
    intro v hv
    have hlen : MU.length = G.n := by simp [MU]; wr_omega
    have hget : MU.getD v 0 = if v < k then 1 else 0 := by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]
      dsimp only [MU]
      split_ifs with hlt
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]
    simp only [Wram.markPred, hget, Finset.mem_range]
    split_ifs with h <;> simp [h]
  have hQ : ∀ e ∈ G.edges, Wram.inducedEdgePred MU e = rocIndEdgePred (Finset.range k) e := by
    intro e he
    have hlt := hG e he
    simp only [Wram.inducedEdgePred, rocIndEdgePred, hP e.1 hlt.1, hP e.2 hlt.2]
    by_cases h1 : e.1 ∈ Finset.range k <;> by_cases h2 : e.2 ∈ Finset.range k <;> simp [h1, h2]
  have hOV : Wram.inducedOrigV G MU = inducedOrigV G (Finset.range k) := by
    unfold Wram.inducedOrigV inducedOrigV Wram.subOrigV
    exact List.filter_congr fun v hv => hP v (List.mem_range.mp hv)
  have hOE : Wram.inducedOrigE G MU = rocIndOrigE G (Finset.range k) := by
    unfold Wram.inducedOrigE rocIndOrigE Wram.subOrigE
    refine List.filter_congr fun j hj => ?_
    have hj_lt : j < G.m := List.mem_range.mp hj
    have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    exact hQ _ he_mem
  have hGeq : Wram.inducedGraph G MU = inducedSubgraph G (Finset.range k) := by
    unfold Wram.inducedGraph inducedSubgraph Wram.subGraph
    congr 1
    · exact congrArg List.length hOV
    · unfold Wram.subEdges
      have hOE' : Wram.subOrigE G (Wram.inducedEdgePred MU) =
          Wram.subOrigE G (fun e => decide (e.1 ∈ Finset.range k ∧ e.2 ∈ Finset.range k)) := hOE
      rw [hOE']
      apply List.map_congr_left
      intro j hj
      have hj_lt : j < G.m := (Wram.mem_subOrigE_iff.mp hj).1
      have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
        rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
      have hlt := hG _ he_mem
      have hnid1 : Wram.subNewId (Wram.markPred MU) (G.edges.getD j (0, 0)).1 =
          Wram.subNewId (fun v => decide (v ∈ Finset.range k)) (G.edges.getD j (0, 0)).1 := by
        unfold Wram.subNewId; congr 1
        exact List.filter_congr fun u hu => hP u (lt_trans (List.mem_range.mp hu) hlt.1)
      have hnid2 : Wram.subNewId (Wram.markPred MU) (G.edges.getD j (0, 0)).2 =
          Wram.subNewId (fun v => decide (v ∈ Finset.range k)) (G.edges.getD j (0, 0)).2 := by
        unfold Wram.subNewId; congr 1
        exact List.filter_congr fun u hu => hP u (lt_trans (List.mem_range.mp hu) hlt.2)
      exact Prod.ext hnid1 hnid2
  exact ⟨hGeq, hOV, hOE⟩

/-! ## Section 2: Complete-graph row characterization & `K_h`-model lifting -/

private lemma filterMap_lt_eq_range (h u : ℕ) :
    ((List.range h).filterMap fun v => if u < v then some (u, v) else none) =
    (List.range (h - (u + 1))).map fun d => (u, u + 1 + d) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, ih]
    by_cases hlt : u < h
    · have hsub : h + 1 - (u + 1) = (h - (u + 1)) + 1 := by wr_omega
      simp only [hlt, ↓reduceIte, hsub, List.range_succ, List.map_append, List.map_singleton]
      exact congrArg (List.append _) (congrArg List.singleton (Prod.ext rfl (by wr_omega)))
    · have hsub1 : h + 1 - (u + 1) = 0 := by wr_omega
      have hsub2 : h - (u + 1) = 0 := by wr_omega
      simp [hlt, hsub1, hsub2]

theorem two_mul_completeGraph_m (h : ℕ) :
    2 * (completeGraph h).m = h * (h - 1) := by
  have hsum : ∀ n : ℕ, 2 * ((List.range n).map fun i => n - (i + 1)).sum = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ((List.range (n + 1)).map fun i => (n + 1) - (i + 1)).sum =
          n + ((List.range n).map fun i => n - (i + 1)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
        rfl
      rw [hstep, Nat.mul_add, ih]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  unfold Graph.m completeGraph
  rw [List.length_flatMap]
  have hmap : ((List.range h).map fun u =>
      ((List.range h).filterMap fun v => if u < v then some (u, v) else none).length) =
      ((List.range h).map fun i => h - (i + 1)) := by
    apply List.map_congr_left
    intro i _
    rw [filterMap_lt_eq_range h i]; simp
  rw [hmap]
  exact hsum h

theorem completeGraph_m_eq (h : ℕ) : (completeGraph h).m = h * (h - 1) / 2 := by
  have := two_mul_completeGraph_m h; wr_omega

/-- A simple graph `H` on `h` vertices is complete iff `2 * H.m = h * (h - 1)`. -/
theorem isSimple_complete_iff_edges_len {H : Graph} {h : ℕ}
    (hS : H.IsSimple) (hn : H.n = h) :
    2 * H.m = h * (h - 1) ↔ ∀ u v, u < h → v < h → u ≠ v → H.adj.Adj u v := by
  let f : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
  let LK := (completeGraph h).edges.map f
  let LH := H.edges.map f
  have hLK_nd : LK.Nodup := (completeGraph_isSimple h).2.2
  have hLH_nd : LH.Nodup := hS.2.2
  have hsub : LH.toFinset ⊆ LK.toFinset := by
    intro p hp
    simp only [LH, LK, List.mem_toFinset, List.mem_map] at hp ⊢
    obtain ⟨e, he, rfl⟩ := hp
    have hlt := hS.1 e he
    have hne := hS.2.1 e he
    refine ⟨(min e.1 e.2, max e.1 e.2), mem_completeGraph_edges_iff.mpr ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h1 | h2
      · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]; wr_omega
      · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; wr_omega
    · rcases le_or_gt e.1 e.2 with h1 | h2
      · rw [min_eq_left h1, max_eq_right h1]
      · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; exact Sym2.eq_swap
  have hcardK : LK.toFinset.card = (completeGraph h).m := by
    rw [List.toFinset_card_of_nodup hLK_nd]; simp [LK, Graph.m]
  have hcardH : LH.toFinset.card = H.m := by
    rw [List.toFinset_card_of_nodup hLH_nd]; simp [LH, Graph.m]
  have h2K : 2 * (completeGraph h).m = h * (h - 1) := two_mul_completeGraph_m h
  constructor
  · intro hlen u v hu hv hne
    have hEq_set : LH.toFinset = LK.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardK, hcardH]; wr_omega)
    have hmemK : s(u, v) ∈ LK.toFinset := by
      simp only [LK, List.mem_toFinset, List.mem_map]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact ⟨(u, v), mem_completeGraph_edges_iff.mpr ⟨h1, hv⟩, rfl⟩
      · exact ⟨(v, u), mem_completeGraph_edges_iff.mpr ⟨h2, hu⟩, Sym2.eq_swap⟩
    rw [← hEq_set] at hmemK
    simp only [LH, List.mem_toFinset, List.mem_map] at hmemK
    obtain ⟨e, he, hsym⟩ := hmemK
    rw [Sym2.eq_iff] at hsym
    exact ⟨hne, e, he, hsym⟩
  · intro hadj
    have hsup : LK.toFinset ⊆ LH.toFinset := by
      intro p hp
      simp only [LK, LH, List.mem_toFinset, List.mem_map] at hp ⊢
      obtain ⟨e, he, rfl⟩ := hp
      obtain ⟨h12, h2h⟩ := mem_completeGraph_edges_iff.mp he
      obtain ⟨_, e', he', hj⟩ := hadj e.1 e.2 (lt_trans h12 h2h) h2h (ne_of_lt h12)
      refine ⟨e', he', ?_⟩
      exact Sym2.eq_iff.mpr hj
    have hEq_set : LH.toFinset = LK.toFinset := Finset.Subset.antisymm hsub hsup
    have := congrArg Finset.card hEq_set
    rw [hcardH, hcardK] at this
    wr_omega

/-- In any complete value-mode folio row list `IsFolioRows G [] List.nodup_nil h rows`,
`(completeGraph h).HasMinor G` iff some `R ∈ rows` has `R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1)`. -/
theorem hasKhRow_iff_hasMinor {G : Graph} {h : ℕ} {rows : List ConcreteRow}
    (hrows : IsFolioRows G [] List.nodup_nil h rows) :
    (∃ R ∈ rows, R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1)) ↔
    (completeGraph h).HasMinor G := by
  classical
  constructor
  · rintro ⟨R, hRmem, hRn, hRm⟩
    obtain ⟨hRv, _, ⟨M⟩⟩ := hrows.1 R hRmem
    have hcomp := (isSimple_complete_iff_edges_len hRv.1 hRn).mp hRm
    have hex_e : ∀ j : Fin (completeGraph h).m, ∃ eid : Fin G.m,
        ∃ a ∈ M.branch ⟨((completeGraph h).edge j).1, by change _ < R.graph.n; rw [hRn]; exact (completeGraph_isValid h _ (List.getElem_mem j.2)).1⟩,
        ∃ b ∈ M.branch ⟨((completeGraph h).edge j).2, by change _ < R.graph.n; rw [hRn]; exact (completeGraph_isValid h _ (List.getElem_mem j.2)).2⟩,
          Joins (G.edge eid) a b := by
      intro j
      have hlt := completeGraph_isValid h _ (List.getElem_mem j.2)
      have hne := (completeGraph_isSimple h).2.1 _ (List.getElem_mem j.2)
      exact M.has_join _ _ (hcomp _ _ hlt.1 hlt.2 hne)
    choose fIdx fa hfa fb hfb hfj using hex_e
    let M' : MinorModel :=
      { branch := (List.finRange h).map fun u => (M.branch ⟨u.1, by change _ < R.graph.n; rw [hRn]; exact u.2⟩).toList
        edge := (List.finRange (completeGraph h).m).map fun j => (fIdx j).1 }
    have hM'_bset : ∀ (x : ℕ) (hx : x < h),
        M'.branchSet x = (M.branch ⟨x, by change _ < R.graph.n; rw [hRn]; exact hx⟩ : Set ℕ) := by
      intro x hx; ext v
      change v ∈ M'.branch.getD x [] ↔ v ∈ M.branch _
      rw [List.getD_eq_getElem _ _ (by simp [M', hx]), List.getElem_map, List.getElem_finRange]
      simp
    refine ⟨M', by simp [M', completeGraph], by simp [M'], ?_, ?_, ?_, ?_⟩
    · intro x hx v hv; rw [hM'_bset x hx] at hv; exact M.branch_subset _ v hv
    · intro x hx; rw [hM'_bset x hx]; exact M.branch_connected _
    · intro x hx y hy hxy
      rw [hM'_bset x hx, hM'_bset y hy, Finset.disjoint_coe]
      exact M.branch_disjoint _ _ (fun hEq => hxy (congrArg Fin.val hEq))
    · intro j
      have hlt : ((completeGraph h).edge j).1 < h ∧ ((completeGraph h).edge j).2 < h :=
        completeGraph_isValid h ((completeGraph h).edge j) (List.getElem_mem j.2)
      have hget : M'.edge.getD j.1 0 = (fIdx j).1 := by
        dsimp only [M']
        rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]; rfl
      refine ⟨hget.symm ▸ (fIdx j).2, fa j, by rw [hM'_bset _ hlt.1]; exact hfa j,
        fb j, by rw [hM'_bset _ hlt.2]; exact hfb j, ?_⟩
      have hfin : (⟨M'.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin G.m) = fIdx j := Fin.ext hget
      rw [hfin]; exact hfj j
  · rintro ⟨M, hM⟩
    let R0 : Row ([] : List ℕ).toFinset :=
      { n := h
        graph := ⊤
        label := fun _ => ∅
        label_subset := fun _ => Finset.empty_subset _
        label_disjoint := fun _ _ _ => Finset.disjoint_empty_left _ }
    have hR0_det : R0.detail ≤ h := by
      calc R0.detail = (Finset.univ.filter fun _ : Fin h => (∅ : Finset ℕ) = ∅).card := rfl
        _ ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_filter_le _ _
        _ = h := by simp
    have hR0_mod : R0.HasModel G := by
      let br (u : Fin h) : Finset ℕ := (M.branch.getD u.1 []).toFinset
      have hbr_mem : ∀ (u : Fin h) (v : ℕ), v ∈ br u ↔ v ∈ M.branchSet u.1 := fun _ _ => List.mem_toFinset
      have hbr_coe : ∀ u : Fin h, (br u : Set ℕ) = M.branchSet u.1 := fun u => by ext v; exact hbr_mem u v
      refine ⟨RowModel.mkOfAdj br
        (fun u v hv => hM.2.2.1 u.1 u.2 v ((hbr_mem u v).mp hv))
        (fun u => by rw [hbr_coe u]; exact hM.2.2.2.1 u.1 u.2)
        (fun u v huv => by
          rw [Finset.disjoint_left]; intro x hxu hxv
          exact Set.disjoint_left.mp (hM.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv))
            ((hbr_mem u x).mp hxu) ((hbr_mem v x).mp hxv))
        (fun _ => by simp [R0])
        (fun u v huv => ?_)⟩
      have hu : u.1 < h := u.2
      have hv : v.1 < h := v.2
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
      have hminmax : min u.1 v.1 < max u.1 v.1 ∧ max u.1 v.1 < h := by
        rcases lt_or_gt_of_ne hne with h1 | h2
        · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]; wr_omega
        · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; wr_omega
      have he : (min u.1 v.1, max u.1 v.1) ∈ (completeGraph h).edges :=
        mem_completeGraph_edges_iff.mpr hminmax
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      change a ∈ M.branchSet ((completeGraph h).edges[j]'hj).1 at ha
      change b ∈ M.branchSet ((completeGraph h).edges[j]'hj).2 at hb
      rw [hEq] at ha hb
      have hab : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ (lt_trans hminmax.1 hminmax.2) _ hminmax.2 (ne_of_lt hminmax.1)) ha (h ▸ hb)
      have hadj : G.adj.Adj a b := ⟨hab, G.edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hjoin⟩
      rcases le_or_gt u.1 v.1 with hle | hgt
      · rw [Nat.min_eq_left hle] at ha; rw [Nat.max_eq_right hle] at hb
        exact ⟨a, (hbr_mem u a).mpr ha, b, (hbr_mem v b).mpr hb, hadj⟩
      · rw [Nat.min_eq_right (le_of_lt hgt)] at ha; rw [Nat.max_eq_left (le_of_lt hgt)] at hb
        exact ⟨b, (hbr_mem u b).mpr hb, a, (hbr_mem v a).mpr ha, hadj.symm⟩
    have hc_mem : (⟦R0⟧ : RowClass ([] : List ℕ).toFinset) ∈ folio G ([] : List ℕ).toFinset h :=
      ⟨hR0_det, hR0_mod⟩
    obtain ⟨R, hRmem, hRv, hEq⟩ := hrows.2.2 _ hc_mem
    have hequiv : RowEquiv (R.toRow [] List.nodup_nil hRv) R0 := Quotient.exact hEq
    obtain ⟨e⟩ := hequiv
    have hRn : R.graph.n = h := by
      have := Fintype.card_congr e.toGraphIso.toEquiv
      simpa [ConcreteRow.toRow, R0] using this
    refine ⟨R, hRmem, hRn, (isSimple_complete_iff_edges_len hRv.1 hRn).mpr fun u v hu hv hne => ?_⟩
    have h1 : (⟨u, by change _ < R.graph.n; rw [hRn]; exact hu⟩ : Fin (R.toRow [] List.nodup_nil hRv).n) ≠
        ⟨v, by change _ < R.graph.n; rw [hRn]; exact hv⟩ := fun h => hne (congrArg Fin.val h)
    have h2 : e.toGraphIso ⟨u, by change _ < R.graph.n; rw [hRn]; exact hu⟩ ≠
        e.toGraphIso ⟨v, by change _ < R.graph.n; rw [hRn]; exact hv⟩ :=
      fun h => h1 (e.toGraphIso.injective h)
    exact (e.toGraphIso.map_rel_iff).mp h2

/-- Existence of a `K_h`-entry in a complete model-mode folio table when `(completeGraph h).HasMinor G`. -/
theorem exists_khEntry_of_folioTable {G : Graph} {h : ℕ}
    {entries : List (ConcreteRow × RowWitness)}
    (hent : IsFolioTable G [] List.nodup_nil h entries)
    (hmin : (completeGraph h).HasMinor G) :
    ∃ p ∈ entries, p.1.graph.n = h ∧ 2 * p.1.graph.m = h * (h - 1) := by
  obtain ⟨R, hRmem, hRn, hRm⟩ := (hasKhRow_iff_hasMinor hent.toIsFolioRows).mpr hmin
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hRmem
  exact ⟨p, hp, hRn, hRm⟩

/-- Lift a valid `RowWitness` of a complete `h`-vertex concrete row `R` in `G_k` into a
`MinorModel` of `completeGraph h` in `G` by keeping `W.branches` and mapping join edges via
`rocIndOrigE G (Finset.range k)`. -/
theorem minorModel_of_khRowWitness {G : Graph} {k h : ℕ} {R : ConcreteRow} {W : RowWitness}
    (_hG : G.IsValid) (hk : k ≤ G.n) (hRn : R.graph.n = h)
    (hW : W.IsValid (inducedSubgraph G (Finset.range k)) [] R)
    (slot : ℕ → ℕ → ℕ)
    (hslot : ∀ u v, u < v → v < h →
      slot u v < R.graph.m ∧ Joins (R.graph.edges.getD (slot u v) (0, 0)) u v) :
    let origE := rocIndOrigE G (Finset.range k)
    let M : MinorModel :=
      { branch := W.branches
        edge := (completeGraph h).edges.map fun e =>
          origE.getD (W.joinEdges.getD (slot e.1 e.2) 0) 0 }
    M.IsModel (completeGraph h) G := by
  intro origE M
  let Gk := inducedSubgraph G (Finset.range k)
  have hGkn : Gk.n = k := inducedSubgraph_range_n hk
  have hadj_Gk_G : ∀ {u v : ℕ}, Gk.adj.Adj u v → G.adj.Adj u v := by
    intro u v ⟨hne, e, he, hj⟩
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨he0_lt, he0_eq⟩ := inducedSubgraph_range_edge_eq hk hjlt
    rw [List.getD_eq_getElem _ _ hjlt, List.getD_eq_getElem _ _ he0_lt] at he0_eq
    exact ⟨hne, G.edges[origE.getD j 0]'he0_lt, List.getElem_mem he0_lt, he0_eq.symm ▸ hj⟩
  refine ⟨by simp [M, completeGraph, hW.1, hRn], by simp [M, Graph.m], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    have hx' : x < R.graph.n := hRn.symm ▸ hx
    have hlt := (hW.2.2.2.1 x hx').2.1 v (List.mem_toFinset.mpr hv)
    rw [hGkn] at hlt; wr_omega
  · intro x hx
    have hx' : x < R.graph.n := hRn.symm ▸ hx
    have htree := (hW.2.2.2.1 x hx').2.2.2.2.2
    have hconn : ((branchTreeGraph Gk (W.branchTrees.getD x [])).induce
        ((W.branches.getD x []).toFinset : Set ℕ)).Connected := htree.1
    have hset_eq : M.branchSet x = ((W.branches.getD x []).toFinset : Set ℕ) := by
      ext v; simp [M, MinorModel.branchSet]
    rw [hset_eq]
    refine { nonempty := hconn.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨w⟩ := hconn.preconnected a b
    let emb : (branchTreeGraph Gk (W.branchTrees.getD x [])).induce ((W.branches.getD x []).toFinset : Set ℕ) →g
        G.adj.induce ((W.branches.getD x []).toFinset : Set ℕ) :=
      ⟨id, fun h => hadj_Gk_G (branchTreeGraph_le_adj Gk _ h)⟩
    exact ⟨w.map emb⟩
  · intro x hx y hy hxy
    have hx' : x < R.graph.n := hRn.symm ▸ hx
    have hy' : y < R.graph.n := hRn.symm ▸ hy
    have hdisj := hW.2.2.2.2.1 x hx' y hy' hxy
    rw [Set.disjoint_left]
    intro v hvx hvy
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hvx) (List.mem_toFinset.mpr hvy)
  · intro j
    have he_mem := List.getElem_mem j.2
    obtain ⟨h12, h2h⟩ := mem_completeGraph_edges_iff.mp he_mem
    wr_set u := ((completeGraph h).edge j).1
    wr_set v := ((completeGraph h).edge j).2
    obtain ⟨hs_lt, hs_join⟩ := hslot u v h12 h2h
    obtain ⟨hje_lt, a, ha, b, hb, hje_join⟩ := hW.2.2.2.2.2 ⟨slot u v, hs_lt⟩
    obtain ⟨he0_lt, he0_eq⟩ := inducedSubgraph_range_edge_eq hk hje_lt
    have hMe_get : M.edge.getD j.1 0 = origE.getD (W.joinEdges.getD (slot u v) 0) 0 := by
      dsimp only [M]
      rw [List.getD_eq_getElem _ _ (by simp; exact j.2), List.getElem_map]; rfl
    have hMe_lt : M.edge.getD j.1 0 < G.m := hMe_get ▸ he0_lt
    have hedge_eq : G.edge ⟨M.edge.getD j.1 0, hMe_lt⟩ =
        Gk.edges.getD (W.joinEdges.getD (slot u v) 0) (0, 0) := by
      rw [← he0_eq, List.getD_eq_getElem _ _ he0_lt]
      change G.edges[M.edge.getD j.1 0]'hMe_lt = G.edges[origE.getD (W.joinEdges.getD (slot u v) 0) 0]'he0_lt
      congr 1
    have hje_join' : Joins (Gk.edges.getD (W.joinEdges.getD (slot u v) 0) (0, 0)) a b := by
      rw [List.getD_eq_getElem _ _ hje_lt]; exact hje_join
    have ha_get : (R.graph.edge ⟨slot u v, hs_lt⟩) = R.graph.edges.getD (slot u v) (0, 0) := by
      rw [List.getD_eq_getElem _ _ hs_lt]; rfl
    rw [ha_get] at ha hb
    rcases hs_join with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      exact ⟨hMe_lt, a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb, hedge_eq.symm ▸ hje_join'⟩
    · rw [h1] at ha; rw [h2] at hb
      exact ⟨hMe_lt, b, List.mem_toFinset.mp hb, a, List.mem_toFinset.mp ha,
        hedge_eq.symm ▸ Or.symm hje_join'⟩

/-! ## Section 3: Build vertex-prefix graph `G_k` (`rocBuildPrefixGraph`) -/

/-- Build `G_k = inducedSubgraph G (Finset.range k)` at `cur + G.n` with mark buffer `keep` at `cur`,
returning `cur + rocOffGraphSp G`. -/
wram_def rocBuildPrefixGraph (fillP inducedP : ℕ) (gPtr, k, cur) {
  n := mem[gPtr]
  keep := cur
  ign := fillP(keep, k, 1)
  gk := keep + n
  endCur := inducedP(gPtr, keep, gk)
  return endCur
}

/-- Named input for `rocBuildPrefixGraphSpec`. -/
structure RocPrefixGraphInput where
  G : Graph
  k : ℕ
  gPtr : ℕ
  cur : ℕ

/-- Specification of `rocBuildPrefixGraph`. -/
def rocBuildPrefixGraphSpec (w : ℕ) : Spec RocPrefixGraphInput where
  pre := fun inp args =>
    let sp := rocOffGraphSp inp.G
    let cost := Wram.inducedSubgraphCost inp.G.n inp.G.m + 20 * inp.G.n +
      (2 + 2 * inp.G.n + 3 * inp.G.m) + 100
    ⌜args = [inp.gPtr, inp.k, inp.cur] ∧
      inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.cur + sp < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.free inp.cur sp *
    $ (cost : ℤ)
  post := fun inp args v =>
    let U := Finset.range inp.k
    let Gk := inducedSubgraph inp.G U
    let origV := inducedOrigV inp.G U
    let origE := rocIndOrigE inp.G U
    ⌜args = [inp.gPtr, inp.k, inp.cur] ∧
      v = inp.cur + rocOffGraphSp inp.G⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.block inp.cur inp.G.n *
    Wram.subGraphAssn (inp.cur + inp.G.n) inp.G.n inp.G.m Gk origV origE

theorem rocBuildPrefixGraph_meets {w : ℕ} {p : Program} {f fillP inducedP : ℕ}
    (hproc : p.procs[f]? = some (rocBuildPrefixGraph fillP inducedP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20))
    (hinduced : 1 < 2 ^ w → Meets w p inducedP
      ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m)) :
    Meets w p f (rocBuildPrefixGraphSpec w) := by
  sep_enter ⟨G, k, gPtr, cur⟩ with hG hk hgW hcurW hw1
  have hinduced' := hinduced hw1
  have hcurW' : cur + (G.n + (2 + 2 * G.n + 3 * G.m)) < 2 ^ w := by
    simpa [rocOffGraphSp] using hcurW
  have hfree_split : Assn.free cur (rocOffGraphSp G) =
      Assn.list cur (List.replicate k 0) *
      Assn.list (cur + k) (List.replicate (G.n - k) 0) *
      Assn.free (cur + G.n) (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := by
    have hsum : rocOffGraphSp G = k + ((G.n - k) + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) := by
      unfold rocOffGraphSp; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add']
    change Assn.list cur (List.replicate k 0) *
        (Assn.list (cur + k) (List.replicate (G.n - k) 0) *
          Assn.free (cur + k + (G.n - k)) _) = _
    rw [show cur + k + (G.n - k) = cur + G.n by wr_omega, mul_assoc]
  have hG_split : Assn.list gPtr G.encode =
      (gPtr ↦ G.n) * ((gPtr + 1) ↦ G.m) * Assn.list (gPtr + 1 + 1) (edgeCells G.edges) :=
    Wram.list_encode_eq gPtr G
  sep_apply hfree_split
  sep_apply hG_split
  sep_step -- n := mem[gPtr]
  sep_apply hG_split.symm
  sep_step -- keep := cur
  sep_step from (List.replicate k 0, 1) -- fillP(keep, k, 1)
  have hmu_join : Assn.list cur (List.replicate (List.replicate k 0).length 1) *
      Assn.list (cur + k) (List.replicate (G.n - k) 0) =
      Assn.list cur (List.replicate k 1 ++ List.replicate (G.n - k) 0) := by
    simp [Assn.list_append]
  sep_apply hmu_join
  sep_step -- gk := keep + n
  have hmu_len : (List.replicate k 1 ++ List.replicate (G.n - k) 0).length = G.n := by
    simp; wr_omega
  have hmark_eq := inducedGraph_prefix_eq hG hk
  have hg2 : gPtr + 1 + 1 < 2 ^ w := by
    have : 2 ≤ G.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply (roc_free_eq_tank_mul_debt (cur + G.n) (1 + 1 + (G.m + G.m) + G.n + G.m + G.n))
  sep_step from (G, List.replicate k 1 ++ List.replicate (G.n - k) 0, 0) -- inducedP(gPtr, keep, gk)
  sep_apply (list_le_block_of_len hmu_len)
  rw [hmark_eq.1, hmark_eq.2.1, hmark_eq.2.2]
  sep_step -- return endCur
  unfold rocOffGraphSp; wr_omega

/-! ## Section 4: Scan `encodeConcreteRows` for `K_h` (`rocHasKhRow`) -/

private lemma concreteRow_encode_zero_len {R : ConcreteRow} (hR : R.IsValid 0) :
    R.encode.length = 2 + 2 * R.graph.m + 1 + R.graph.n := by
  have hlab_nil : ∀ u < R.labels.length, R.labels.getD u [] = [] := by
    intro u hu
    rw [hR.2.1] at hu
    have hall := (hR.2.2.1 u hu).2
    cases h : R.labels.getD u [] with
    | nil => rfl
    | cons x _ => exact absurd (hall x (by rw [h]; simp)) (by wr_omega)
  have hlab_eq : R.labels = List.replicate R.graph.n [] := by
    apply List.ext_getElem (by simp [hR.2.1])
    intro i hi1 hi2
    have h1 := hlab_nil i hi1
    rw [List.getD_eq_getElem _ _ hi1] at h1
    simp [h1]
  have henc_lab : (encLists R.labels).length = 1 + R.graph.n := by
    rw [hlab_eq]
    unfold encLists
    simp [encList]; wr_omega
  have hG_len : R.graph.encode.length = 2 + 2 * R.graph.m := by
    simpa [Graph.m, Nat.add_assoc] using graph_encode_length R.graph
  simp only [ConcreteRow.encode, List.length_append, hG_len, henc_lab]
  wr_omega

/-- Scan `encodeConcreteRows rows` (at `X = []`) and return `1` iff some row has
`rN = h ∧ 2 * rE = h * (h - 1)`. -/
wram_def rocHasKhRow (h, tblPtr) {
  cnt := mem[tblPtr]
  need := h * (h - 1)
  pos := tblPtr + 1
  found := 0
  for i in 0 .. cnt {
    rN := mem[pos]
    rE := mem[pos + 1]
    if rN == h {
      if rE + rE == need {
        found := 1
      }
    }
    pos := pos + 3 + rE + rE + rN
  }
  return found
}

/-- Specification of `rocHasKhRow`. -/
def rocHasKhRowSpec (w : ℕ) : Spec (ℕ × List ConcreteRow) where
  pre := fun (h, rows) args => ⨆ tblPtr : ℕ,
    let enc := encodeConcreteRows rows
    ⌜args = [h, tblPtr] ∧
      (∀ R ∈ rows, R.IsValid 0) ∧
      tblPtr + enc.length < 2 ^ w ∧
      h * h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tblPtr enc *
    $ ((55 * rows.length + 50 : ℕ) : ℤ)
  post := fun (h, rows) args v => ⨆ tblPtr : ℕ,
    let enc := encodeConcreteRows rows
    ⌜args = [h, tblPtr] ∧
      (v = 1 ↔ ∃ R ∈ rows, R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1)) ∧
      (v = 0 ∨ v = 1)⌝ *
    Assn.list tblPtr enc

private lemma encodeConcreteRows_split (rows : List ConcreteRow) (i : ℕ) :
    encodeConcreteRows rows =
      [rows.length] ++ (rows.take i).flatMap ConcreteRow.encode ++
        (rows.drop i).flatMap ConcreteRow.encode := by
  unfold encodeConcreteRows
  conv_lhs => rw [← List.take_append_drop i rows, List.flatMap_append]
  simp

theorem rocHasKhRow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocHasKhRow) :
    Meets w p f (rocHasKhRowSpec w) := by
  sep_enter ⟨h, rows⟩ with hvalid htblW hhhW hw1
  wr_set enc := encodeConcreteRows rows
  have henc_pos : 1 ≤ enc.length := by simp [enc, encodeConcreteRows]
  have henc_cons : Assn.list tblPtr enc =
      (tblPtr ↦ rows.length) * Assn.list (tblPtr + 1) (rows.flatMap ConcreteRow.encode) :=
    Assn.list_cons tblPtr rows.length (rows.flatMap ConcreteRow.encode)
  sep_apply henc_cons
  sep_step -- cnt := mem[tblPtr]
  sep_apply henc_cons.symm
  have hneed_w : h * (h - 1) < 2 ^ w := by
    have : h * (h - 1) ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h 1)
    wr_omega
  sep_step -- need := h * (h - 1)
  sep_step -- pos := tblPtr + 1
  sep_step -- found := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    let prefLen := ((rows.take i).flatMap ConcreteRow.encode).length
    ⟨[h, tblPtr, rows.length, h * (h - 1), tblPtr + 1 + prefLen, st.1, i, st.2.1, st.2.2],
     i ≤ rows.length ∧ (st.1 = 0 ∨ st.1 = 1) ∧
       (st.1 = 1 ↔ ∃ R ∈ rows.take i, R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1)),
     (45 * (rows.length - i) + 15 : ℤ),
     [Assn.list tblPtr enc]⟩) with ⟨fnd, rN0, rE0⟩
  · wr_set R := rows[i]'hhi
    have hR_mem : R ∈ rows := List.getElem_mem hhi
    have hRv : R.IsValid 0 := hvalid R hR_mem
    have hR_len : R.encode.length = 2 + 2 * R.graph.m + 1 + R.graph.n := concreteRow_encode_zero_len hRv
    have hdrop_eq : rows.drop i = R :: rows.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake_eq : rows.take (i + 1) = rows.take i ++ [R] := List.take_succ_eq_append_getElem hhi
    wr_set pref := (rows.take i).flatMap ConcreteRow.encode
    wr_set suf := (rows.drop (i + 1)).flatMap ConcreteRow.encode
    have henc_eq : enc = [rows.length] ++ pref ++ R.encode ++ suf := by
      dsimp only [enc, pref, suf]
      rw [encodeConcreteRows_split rows i, hdrop_eq, List.flatMap_cons]
      simp [List.append_assoc]
    have hR_enc : R.encode = R.graph.n :: R.graph.m ::
        ((R.graph.edges.flatMap fun e => [e.1, e.2]) ++ encLists R.labels) := by
      simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]
    have hsplit : Assn.list tblPtr enc =
        Assn.list tblPtr ([rows.length] ++ pref) *
        ((tblPtr + 1 + pref.length) ↦ R.graph.n) *
        ((tblPtr + 1 + pref.length + 1) ↦ R.graph.m) *
        Assn.list (tblPtr + 1 + pref.length + 2)
          ((R.graph.edges.flatMap fun e => [e.1, e.2]) ++ encLists R.labels ++ suf) := by
      have henc_eq' : enc = ([rows.length] ++ pref) ++
          (R.graph.n :: R.graph.m :: ((R.graph.edges.flatMap fun e => [e.1, e.2]) ++ encLists R.labels ++ suf)) := by
        rw [henc_eq, hR_enc]; simp [List.append_assoc]
      rw [henc_eq', Assn.list_append, Assn.list_cons, Assn.list_cons]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show tblPtr + (0 + 1 + pref.length) = tblPtr + 1 + pref.length by wr_omega,
        show tblPtr + 1 + pref.length + 1 + 1 = tblPtr + 1 + pref.length + 2 by wr_omega]
      ac_rfl
    have hpref_next : ((rows.take (i + 1)).flatMap ConcreteRow.encode).length =
        pref.length + (3 + R.graph.m + R.graph.m + R.graph.n) := by
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton, List.length_append, hR_len]
      dsimp only [pref]; wr_omega
    have hpos_next_w : tblPtr + 1 + pref.length + 3 + R.graph.m + R.graph.m + R.graph.n < 2 ^ w := by
      have hlen_enc : enc.length = 1 + pref.length + R.encode.length + suf.length := by
        rw [henc_eq]; simp [List.length_append]; wr_omega
      wr_omega
    sep_apply hsplit
    sep_step -- rN := mem[pos]
    sep_step -- rE := mem[pos + 1]
    sep_apply hsplit.symm
    sep_step -- if rN == h
    · sep_step -- if rE + rE == need
      · sep_step -- found := 1
        sep_step -- pos := pos + 3 + rE + rE + rN
        constructor
        · intro _; exact ⟨R, by rw [htake_eq]; simp, hrN ▸ hcond, by wr_omega⟩
        · intro _; rfl
      · sep_step -- nop
        sep_step -- pos := pos + 3 + rE + rE + rN
        rw [hinv_2, htake_eq]
        constructor
        · rintro ⟨R', hR', h1, h2⟩; exact ⟨R', List.mem_append_left _ hR', h1, h2⟩
        · rintro ⟨R', hR', h1, h2⟩
          rcases List.mem_append.mp hR' with h | h
          · exact ⟨R', h, h1, h2⟩
          · rw [List.mem_singleton] at h; subst h; wr_omega
    · sep_step -- nop
      sep_step -- pos := pos + 3 + rE + rE + rN
      rw [hinv_2, htake_eq]
      constructor
      · rintro ⟨R', hR', h1, h2⟩; exact ⟨R', List.mem_append_left _ hR', h1, h2⟩
      · rintro ⟨R', hR', h1, h2⟩
        rcases List.mem_append.mp hR' with h | h
        · exact ⟨R', h, h1, h2⟩
        · rw [List.mem_singleton] at h; subst h; exact absurd h1 (hrN ▸ hcond)
  · rw [List.take_length] at hinv_2
    sep_step -- return found

/-! ## Section 5: Skip `encLists` (`rocSkipEncLists`), fill slots, and extract `K_h`-model -/

/-- Advance `ptr` past an `encLists Ls` block in `O(Ls.length + 1)` time. -/
wram_def rocSkipEncLists (ptr) {
  k := mem[ptr]
  pos := ptr + 1
  for i in 0 .. k {
    len := mem[pos]
    pos := pos + 1 + len
  }
  return pos
}

/-- Specification of `rocSkipEncLists`. -/
def rocSkipEncListsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun Ls args => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ ptr + (encLists Ls).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ptr (encLists Ls) *
    $ ((30 * Ls.length + 30 : ℕ) : ℤ)
  post := fun Ls args v => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ v = ptr + (encLists Ls).length⌝ *
    Assn.list ptr (encLists Ls)

theorem rocSkipEncLists_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocSkipEncLists) :
    Meets w p f (rocSkipEncListsSpec w) := by
  sep_enter Ls with hptrW hw1
  have henc_pos : 1 ≤ (encLists Ls).length := by simp [encLists]
  have hcons : Assn.list ptr (encLists Ls) =
      (ptr ↦ Ls.length) * Assn.list (ptr + 1) (Ls.flatMap encList) :=
    Assn.list_cons ptr Ls.length (Ls.flatMap encList)
  sep_apply hcons
  sep_step -- k := mem[ptr]
  sep_apply hcons.symm
  sep_step -- pos := ptr + 1
  sep_for (fun i (st : ℕ) =>
    let prefLen := ((Ls.take i).flatMap encList).length
    ⟨[ptr, Ls.length, ptr + 1 + prefLen, i, st],
     i ≤ Ls.length,
     (18 * (Ls.length - i) + 10 : ℤ),
     [Assn.list ptr (encLists Ls)]⟩) with len0
  · wr_set L := Ls[i]'hhi
    wr_set pref := (Ls.take i).flatMap encList
    wr_set suf := (Ls.drop (i + 1)).flatMap encList
    have henc : encLists Ls = ([Ls.length] ++ pref) ++ (L.length :: (L ++ suf)) := by
      unfold encLists
      conv_lhs => rw [← List.take_append_drop i Ls, List.drop_eq_getElem_cons hhi,
        List.flatMap_append, List.flatMap_cons]
      simp [pref, suf, encList, L]
    have hsplit : Assn.list ptr (encLists Ls) =
        Assn.list ptr ([Ls.length] ++ pref) *
        ((ptr + 1 + pref.length) ↦ L.length) *
        Assn.list (ptr + 1 + pref.length + 1) (L ++ suf) := by
      rw [henc, Assn.list_append, Assn.list_cons]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show ptr + (0 + 1 + pref.length) = ptr + 1 + pref.length by wr_omega]
      ac_rfl
    have hpref_next : ((Ls.take (i + 1)).flatMap encList).length = pref.length + 1 + L.length := by
      rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
        List.length_append]
      simp [pref, encList, L]; wr_omega
    have hpos_w : ptr + 1 + pref.length + 1 + L.length < 2 ^ w := by
      have hlen : (encLists Ls).length = 1 + pref.length + (1 + L.length) + suf.length := by
        rw [henc]; simp [List.length_append]; wr_omega
      wr_omega
    sep_apply hsplit
    sep_step -- len := mem[pos]
    sep_apply hsplit.symm
    sep_step -- pos := pos + 1 + len
  · sep_step -- return pos
    simp [encLists]; wr_omega

/-- Fill `slotBuf[u * h + v] := j` and `slotBuf[v * h + u] := j` for each edge `j` of `edges`. -/
wram_def rocFillKhSlots (h, ePtr, rE, slotBuf) {
  for j in 0 .. rE {
    u := mem[ePtr + j + j]
    v := mem[ePtr + j + j + 1]
    mem[slotBuf + u * h + v] := j
    mem[slotBuf + v * h + u] := j
  }
  return 0
}

/-- Specification of `rocFillKhSlots`. -/
def rocFillKhSlotsSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (h, edges, s0) args => ⨆ (ePtr : ℕ) (slotBuf : ℕ),
    ⌜args = [h, ePtr, edges.length, slotBuf] ∧
      (∀ e ∈ edges, e.1 < h ∧ e.2 < h ∧ e.1 ≠ e.2) ∧
      s0.length = h * h ∧
      ePtr + 2 * edges.length < 2 ^ w ∧
      slotBuf + h * h < 2 ^ w ∧
      h * h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (edgeCells edges) *
    Assn.list slotBuf s0 *
    $ ((55 * edges.length + 25 : ℕ) : ℤ)
  post := fun (h, edges, _) args v => ⨆ (ePtr : ℕ) (slotBuf : ℕ) (s1 : List ℕ),
    ⌜args = [h, ePtr, edges.length, slotBuf] ∧
      v = 0 ∧ s1.length = h * h ∧
      (∀ u < h, ∀ v < h, ∀ j < edges.length,
        Joins (edges.getD j (0, 0)) u v →
        s1.getD (u * h + v) 0 < edges.length ∧
        Joins (edges.getD (s1.getD (u * h + v) 0) (0, 0)) u v)⌝ *
    Assn.list ePtr (edgeCells edges) *
    Assn.list slotBuf s1

private lemma edgeCells_split (edges : List (ℕ × ℕ)) (j : ℕ) (hj : j < edges.length) :
    edgeCells edges = edgeCells (edges.take j) ++
      [(edges[j]'hj).1, (edges[j]'hj).2] ++ edgeCells (edges.drop (j + 1)) := by
  unfold edgeCells
  have h : edges = edges.take j ++ edges[j]'hj :: edges.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => rw [h]
  rw [List.flatMap_append, List.flatMap_cons]
  simp

private lemma length_edgeCells_roc (edges : List (ℕ × ℕ)) :
    (edgeCells edges).length = 2 * edges.length := by
  induction edges with
  | nil => simp [edgeCells]
  | cons e es ih =>
    simp only [edgeCells, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem rocFillKhSlots_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocFillKhSlots) :
    Meets w p f (rocFillKhSlotsSpec w) := by
  sep_enter ⟨h, edges, s0⟩ with hlt hs0len heW hslW hhhW hw1
  sep_for (fun j (st : List ℕ × ℕ × ℕ) =>
    ⟨[h, ePtr, edges.length, slotBuf, j, st.2.1, st.2.2],
     j ≤ edges.length ∧ st.1.length = h * h ∧
       (∀ u < h, ∀ v < h, ∀ k < j, Joins (edges.getD k (0, 0)) u v →
         st.1.getD (u * h + v) 0 < edges.length ∧
         Joins (edges.getD (st.1.getD (u * h + v) 0) (0, 0)) u v),
     (45 * (edges.length - j) + 10 : ℤ),
     [Assn.list ePtr (edgeCells edges), Assn.list slotBuf st.1]⟩) with ⟨s, u0, v0⟩
  · wr_set e := edges[j]'hhi
    have he_lt := hlt e (List.getElem_mem hhi)
    have hsplit : Assn.list ePtr (edgeCells edges) =
        Assn.list ePtr (edgeCells (edges.take j)) *
        ((ePtr + j + j) ↦ e.1) * ((ePtr + j + j + 1) ↦ e.2) *
        Assn.list (ePtr + j + j + 2) (edgeCells (edges.drop (j + 1))) := by
      rw [edgeCells_split edges j hhi]
      simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
        List.length_append, List.length_cons, List.length_nil,
        length_edgeCells_roc, List.length_take, Nat.min_eq_left (le_of_lt hhi)]
      rw [show ePtr + 2 * j = ePtr + j + j by wr_omega,
        show ePtr + (2 * j + 2) = ePtr + j + j + 2 by wr_omega]
      ac_rfl
    have huv_lt : e.1 * h + e.2 < h * h := by
      have : e.1 * h + e.2 < (e.1 + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right h (by wr_omega))
    have hvu_lt : e.2 * h + e.1 < h * h := by
      have : e.2 * h + e.1 < (e.2 + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right h (by wr_omega))
    have huv_ne : e.1 * h + e.2 ≠ e.2 * h + e.1 := by
      intro hEq
      have h1 : (e.1 * h + e.2) / h = e.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt he_lt.2.1]; wr_omega
      have h2 : (e.2 * h + e.1) / h = e.2 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt he_lt.1]; wr_omega
      exact he_lt.2.2 (h1.symm.trans ((congrArg (· / h) hEq).trans h2))
    sep_apply hsplit
    sep_step -- u := mem[ePtr + j + j]
    sep_step -- v := mem[ePtr + j + j + 1]
    sep_apply hsplit.symm
    sep_step -- mem[slotBuf + u * h + v] := j
    sep_step -- mem[slotBuf + v * h + u] := j
    intro x hx y hy k hk hjk
    wr_set idx := x * h + y
    have hidx_lt : idx < h * h := by
      have : x * h + y < (x + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right h (by wr_omega))
    have hlen2 : ((s.set (e.1 * h + e.2) j).set (e.2 * h + e.1) j).length = h * h := by
      simp [hinv_1]
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]
    by_cases h2 : idx = e.2 * h + e.1
    · have hget2 : ((s.set (e.1 * h + e.2) j).set (e.2 * h + e.1) j)[idx]'(by wr_omega) = j := by
        simp [h2]
      rw [hget2]
      have hxy : x = e.2 ∧ y = e.1 := by
        have hq : idx / h = e.2 := by
          rw [h2, Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt he_lt.1]; wr_omega
        have hq' : idx / h = x := by
          dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hy]; wr_omega
        have hr : idx % h = e.1 := by
          rw [h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he_lt.1]
        have hr' : idx % h = y := by
          dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
        exact ⟨hq'.symm.trans hq, hr'.symm.trans hr⟩
      refine ⟨hhi, ?_⟩
      rw [List.getD_eq_getElem _ _ hhi]
      exact Or.inr ⟨hxy.2.symm, hxy.1.symm⟩
    · rw [List.getElem_set_ne (Ne.symm h2)]
      by_cases h1 : idx = e.1 * h + e.2
      · have hget1 : (s.set (e.1 * h + e.2) j)[idx]'(by simp [hinv_1]; wr_omega) = j := by
          simp [h1]
        rw [hget1]
        have hxy : x = e.1 ∧ y = e.2 := by
          have hq : idx / h = e.1 := by
            rw [h1, Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt he_lt.2.1]; wr_omega
          have hq' : idx / h = x := by
            dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hy]; wr_omega
          have hr : idx % h = e.2 := by
            rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he_lt.2.1]
          have hr' : idx % h = y := by
            dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
          exact ⟨hq'.symm.trans hq, hr'.symm.trans hr⟩
        refine ⟨hhi, ?_⟩
        rw [List.getD_eq_getElem _ _ hhi]
        exact Or.inl ⟨hxy.1.symm, hxy.2.symm⟩
      · rw [List.getElem_set_ne (Ne.symm h1)]
        have hklt : k < j := by
          by_contra hge
          have hkj : k = j := by wr_omega
          subst hkj
          rw [List.getD_eq_getElem _ _ hhi] at hjk
          rcases hjk with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact h1 (by dsimp only [idx]; rw [ha, hb])
          · exact h2 (by dsimp only [idx]; rw [ha, hb])
        have hprev := hinv_2 x hx y hy k hklt hjk
        rw [List.getD_eq_getElem _ 0 (by wr_omega)] at hprev
        exact hprev
  · sep_step -- return 0

/-- Emit the `(completeGraph h).m` mapped original edge IDs at `dst` from `joinEdges`, `origE`,
and `slotBuf`. -/
wram_def rocEmitKhEdges (h, jPtr, oePtr, slotBuf, dst) {
  pos := dst
  for u in 0 .. h {
    cnt := h - (u + 1)
    for d in 0 .. cnt {
      v := u + 1 + d
      s := mem[slotBuf + u * h + v]
      e := mem[jPtr + s]
      oe := mem[oePtr + e]
      mem[pos] := oe
      pos := pos + 1
    }
  }
  return pos
}

/-- Specification of `rocEmitKhEdges`. -/
def rocEmitKhEdgesSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (h, joinEdges, origE, slots) args => ⨆ (jPtr : ℕ) (oePtr : ℕ) (slotBuf : ℕ) (dst : ℕ),
    let mK := (completeGraph h).m
    ⌜args = [h, jPtr, oePtr, slotBuf, dst] ∧
      slots.length = h * h ∧
      (∀ u < h, ∀ v < h, u < v →
        slots.getD (u * h + v) 0 < joinEdges.length ∧
        joinEdges.getD (slots.getD (u * h + v) 0) 0 < origE.length) ∧
      jPtr + joinEdges.length < 2 ^ w ∧
      oePtr + origE.length < 2 ^ w ∧
      slotBuf + h * h < 2 ^ w ∧
      dst + mK < 2 ^ w ∧
      h * h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list jPtr joinEdges *
    Assn.list oePtr origE *
    Assn.list slotBuf slots *
    Assn.free dst mK *
    $ ((75 * mK + 55 * h + 50 : ℕ) : ℤ)
  post := fun (h, joinEdges, origE, slots) args v => ⨆ (jPtr : ℕ) (oePtr : ℕ) (slotBuf : ℕ) (dst : ℕ),
    let outE := (completeGraph h).edges.map fun e =>
      origE.getD (joinEdges.getD (slots.getD (e.1 * h + e.2) 0) 0) 0
    ⌜args = [h, jPtr, oePtr, slotBuf, dst] ∧
      v = dst + (completeGraph h).m⌝ *
    Assn.list jPtr joinEdges *
    Assn.list oePtr origE *
    Assn.list slotBuf slots *
    Assn.list dst outE

private def khRowEdges (h u : ℕ) : List (ℕ × ℕ) :=
  (List.range (h - (u + 1))).map fun d => (u, u + 1 + d)

private def khEdgesTake (h u : ℕ) : List (ℕ × ℕ) :=
  (List.range u).flatMap (khRowEdges h)

private def khRowPref (u d : ℕ) : List (ℕ × ℕ) :=
  (List.range d).map fun k => (u, u + 1 + k)

private lemma khEdgesTake_succ (h u : ℕ) :
    khEdgesTake h (u + 1) = khEdgesTake h u ++ khRowEdges h u := by
  simp [khEdgesTake, List.range_succ, List.flatMap_append]

private lemma khEdgesTake_h (h : ℕ) : khEdgesTake h h = (completeGraph h).edges := by
  unfold khEdgesTake khRowEdges completeGraph
  apply List.flatMap_congr
  intro u _
  exact (filterMap_lt_eq_range h u).symm

private lemma khRowPref_succ (u d : ℕ) :
    khRowPref u (d + 1) = khRowPref u d ++ [(u, u + 1 + d)] := by
  simp [khRowPref, List.range_succ]

theorem rocEmitKhEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocEmitKhEdges) :
    Meets w p f (rocEmitKhEdgesSpec w) := by
  sep_enter ⟨h, joinEdges, origE, slots⟩ with hslLen hbounds hjW hoeW hslW hdstW hhhW hw1
  wr_set mK := (completeGraph h).m
  let mapE : ℕ × ℕ → ℕ := fun e => origE.getD (joinEdges.getD (slots.getD (e.1 * h + e.2) 0) 0) 0
  have hlen_le : ∀ u ≤ h, (khEdgesTake h u).length ≤ mK := fun u hu => by
    have : khEdgesTake h h = khEdgesTake h u ++ ((List.range (h - u)).map (u + ·)).flatMap (khRowEdges h) := by
      unfold khEdgesTake
      have h1 : List.range h = List.range u ++ (List.range (h - u)).map (u + ·) := by
        rw [← List.range_add, Nat.add_sub_of_le hu]
      rw [h1, List.flatMap_append]
    have h2 := congrArg List.length this
    rw [khEdgesTake_h, List.length_append] at h2
    change (khEdgesTake h u).length ≤ (completeGraph h).edges.length
    wr_omega
  sep_step -- pos := dst
  sep_for (fun u (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pref := (khEdgesTake h u).map mapE
    ⟨[h, jPtr, oePtr, slotBuf, dst, dst + pref.length, u, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     u ≤ h,
     (75 * (mK - pref.length) + 45 * (h - u) + 10 : ℤ),
     [Assn.list jPtr joinEdges,
      Assn.list oePtr origE,
      Assn.list slotBuf slots,
      Assn.list dst pref,
      Assn.free (dst + pref.length) (mK - pref.length)]⟩) with ⟨cnt0, d0, v0, s0, e0, oe0⟩
  · sep_step -- cnt := h - (u + 1)
    wr_set prefU := (khEdgesTake h u).map mapE
    have hrow_len_le : prefU.length + (h - (u + 1)) ≤ mK := by
      have h1 := hlen_le (u + 1) (by wr_omega)
      rw [khEdgesTake_succ, List.length_append] at h1
      have h2 : (khRowEdges h u).length = h - (u + 1) := by simp [khRowEdges]
      simp only [prefU, List.length_map]; wr_omega
    sep_for (fun d (st : ℕ × ℕ × ℕ × ℕ) =>
      let rowP := (khRowPref u d).map mapE
      ⟨[h, jPtr, oePtr, slotBuf, dst, dst + prefU.length + rowP.length, u, h - (u + 1), d, st.1, st.2.1, st.2.2.1, st.2.2.2],
       d ≤ h - (u + 1),
       (75 * (mK - (prefU.length + rowP.length)) - 9 * ((h - (u + 1)) - d) + 45 * (h - u) - 10 : ℤ),
       [Assn.list jPtr joinEdges,
        Assn.list oePtr origE,
        Assn.list slotBuf slots,
        Assn.list dst (prefU ++ rowP),
        Assn.free (dst + prefU.length + rowP.length) (mK - (prefU.length + rowP.length))]⟩)
      with ⟨v1, s1, e1, oe1⟩
    · wr_set rowP := (khRowPref u d).map mapE
      have hrowP_len : rowP.length = d := by simp [rowP, khRowPref]
      have hrem_pos : 1 ≤ mK - (prefU.length + rowP.length) := by wr_omega
      have hv_lt : u + 1 + d < h := by wr_omega
      have hslot_idx : u * h + (u + 1 + d) < h * h := by
        have : u * h + (u + 1 + d) < (u + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right h (by wr_omega))
      obtain ⟨hs_lt, he_lt⟩ := hbounds u (by wr_omega) (u + 1 + d) hv_lt (by wr_omega)
      have hfree_cons : Assn.free (dst + prefU.length + rowP.length) (mK - (prefU.length + rowP.length)) =
          ((dst + prefU.length + rowP.length) ↦ 0) *
          Assn.free (dst + prefU.length + rowP.length + 1) (mK - (prefU.length + rowP.length + 1)) := by
        rw [show mK - (prefU.length + rowP.length) = (mK - (prefU.length + rowP.length + 1)) + 1 by wr_omega,
          Assn.free_succ]
      sep_apply hfree_cons
      sep_step -- v := u + 1 + d
      sep_step -- s := mem[slotBuf + u * h + v]
      have hs_eq : slots[u * h + (u + 1 + d)]'(by wr_omega) = slots.getD (u * h + (u + 1 + d)) 0 :=
        (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hs_lt' : slots[u * h + (u + 1 + d)]'(by wr_omega) < joinEdges.length := hs_eq ▸ hs_lt
      sep_step -- e := mem[jPtr + s]
      have he_eq : joinEdges[slots[u * h + (u + 1 + d)]'(by wr_omega)]'hs_lt' =
          joinEdges.getD (slots.getD (u * h + (u + 1 + d)) 0) 0 := by
        rw [List.getD_eq_getElem _ 0 hs_lt]; congr 1
      have he_lt' : joinEdges[slots[u * h + (u + 1 + d)]'(by wr_omega)]'hs_lt' < origE.length := he_eq ▸ he_lt
      sep_step -- oe := mem[oePtr + e]
      have hoe_eq : origE[joinEdges[slots[u * h + (u + 1 + d)]'(by wr_omega)]'hs_lt']'he_lt' =
          mapE (u, u + 1 + d) := by
        dsimp only [mapE]; rw [List.getD_eq_getElem _ 0 he_lt]; congr 1
      have hoe_eq' : oe = mapE (u, u + 1 + d) := by
        rw [hoe]; convert hoe_eq; simp [hs, hv]
      sep_step -- mem[pos] := oe
      have hrow_next : (khRowPref u (d + 1)).map mapE = rowP ++ [mapE (u, u + 1 + d)] := by
        rw [khRowPref_succ, List.map_append, List.map_singleton]
      have hlen_next : ((khRowPref u (d + 1)).map mapE).length = rowP.length + 1 := by
        rw [hrow_next, List.length_append, List.length_singleton]
      have hlist_join : Assn.list dst (prefU ++ rowP) *
          ((dst + prefU.length + rowP.length) ↦ oe) =
          Assn.list dst (prefU ++ (khRowPref u (d + 1)).map mapE) := by
        rw [hoe_eq']
        conv_rhs => rw [hrow_next, ← List.append_assoc, Assn.list_append, Assn.list_cons,
          Assn.list_nil, mul_one, List.length_append]
        rw [show dst + (prefU.length + rowP.length) = dst + prefU.length + rowP.length by wr_omega]
      have hfree_next : Assn.free (dst + prefU.length + rowP.length + 1) (mK - (prefU.length + rowP.length + 1)) =
          Assn.free (dst + prefU.length + ((khRowPref u (d + 1)).map mapE).length)
            (mK - (prefU.length + ((khRowPref u (d + 1)).map mapE).length)) := by
        rw [hlen_next, show dst + prefU.length + rowP.length + 1 = dst + prefU.length + (rowP.length + 1) by wr_omega,
          show prefU.length + rowP.length + 1 = prefU.length + (rowP.length + 1) by wr_omega]
      sep_apply hlist_join
      sep_apply hfree_next
      sep_step -- pos := pos + 1
    · simp only [khRowPref, List.range_zero, List.map_nil, List.append_nil]
    · simp only [khRowPref, List.range_zero, List.map_nil, List.length_nil, Nat.add_zero, Nat.sub_zero]
      sep_entail
    · rw [hcnt, khEdgesTake_succ, List.map_append]; rfl
    · have hjoin_eq : prefU ++ (khRowPref u cnt).map mapE = (khEdgesTake h (u + 1)).map mapE := by
        rw [hcnt, khEdgesTake_succ, List.map_append]; rfl
      have hlen_eq : prefU.length + ((khRowPref u cnt).map mapE).length =
          ((khEdgesTake h (u + 1)).map mapE).length := by
        rw [← List.length_append, hjoin_eq]
      rw [show dst + prefU.length + ((khRowPref u cnt).map mapE).length =
          dst + ((khEdgesTake h (u + 1)).map mapE).length by wr_omega, hlen_eq]
      sep_entail
    · have hjoin_eq : prefU ++ (khRowPref u cnt).map mapE = (khEdgesTake h (u + 1)).map mapE := by
        rw [hcnt, khEdgesTake_succ, List.map_append]; rfl
      have hlen_eq : prefU.length + ((khRowPref u cnt).map mapE).length =
          ((khEdgesTake h (u + 1)).map mapE).length := by
        rw [← List.length_append, hjoin_eq]
      wr_omega
  · have hlen_h : ((khEdgesTake h h).map mapE).length = mK := by
      rw [khEdgesTake_h, List.length_map]; rfl
    rw [khEdgesTake_h] at hlen_h ⊢
    sep_step -- return pos
  · simp only [khEdgesTake, List.range_zero, List.flatMap_nil, List.map_nil, List.length_nil,
      Assn.list_nil, one_mul, Nat.add_zero, Nat.sub_zero]
    sep_entail

/-- Write `1 :: M.encode` at `outBuf` from a matched `K_h`-row `(R, W)` inside an encoded folio
table, returning `(1 :: M.encode).length`. -/
wram_def rocWriteKhModel (copyP fillSlotsP emitEdgesP : ℕ)
    (h, ePtr, rE, bPos, tPos, jPos, oePtr, outBuf, slotBuf) {
  bLen := tPos - bPos
  ign := fillSlotsP(h, ePtr, rE, slotBuf)
  mem[outBuf] := 1
  ign := copyP(bPos, outBuf + 1, bLen)
  mem[outBuf + 1 + bLen] := rE
  endP := emitEdgesP(h, jPos + 1, oePtr, slotBuf, outBuf + 2 + bLen)
  return endP - outBuf
}

/-- Named input for `rocWriteKhModelSpec`. -/
structure RocWriteKhInput where
  G : Graph
  k : ℕ
  h : ℕ
  R : ConcreteRow
  W : RowWitness
  ePtr : ℕ
  bPos : ℕ
  jPos : ℕ
  oePtr : ℕ
  outBuf : ℕ
  outCap : ℕ
  slotBuf : ℕ
  slots : List ℕ

/-- Specification of `rocWriteKhModel`. -/
def rocWriteKhModelSpec (w : ℕ) : Spec RocWriteKhInput where
  pre := fun inp args =>
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    let mK := inp.h * (inp.h - 1) / 2
    let bLen := (encLists inp.W.branches).length
    let cost := 17 * bLen + 135 * mK + 60 * inp.h + 150
    ⌜args = [inp.h, inp.ePtr, inp.R.graph.m, inp.bPos, inp.bPos + bLen, inp.jPos,
        inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧ 2 ≤ inp.h ∧
      inp.R.IsValid 0 ∧ inp.R.graph.n = inp.h ∧ 2 * inp.R.graph.m = inp.h * (inp.h - 1) ∧
      inp.W.IsValid (inducedSubgraph inp.G (Finset.range inp.k)) [] inp.R ∧
      inp.slots.length = inp.h * inp.h ∧
      2 + bLen + mK ≤ inp.outCap ∧
      inp.ePtr + 2 * inp.R.graph.m < 2 ^ w ∧
      inp.bPos + bLen < 2 ^ w ∧
      inp.jPos + 1 + inp.W.joinEdges.length < 2 ^ w ∧
      inp.oePtr + origE.length < 2 ^ w ∧
      inp.outBuf + inp.outCap < 2 ^ w ∧
      inp.slotBuf + inp.h * inp.h < 2 ^ w ∧
      inp.h * inp.h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.ePtr (edgeCells inp.R.graph.edges) *
    Assn.list inp.bPos (encLists inp.W.branches) *
    Assn.list (inp.jPos + 1) inp.W.joinEdges *
    Assn.list inp.oePtr origE *
    Assn.free inp.outBuf inp.outCap *
    Assn.list inp.slotBuf inp.slots *
    $ (cost : ℤ)
  post := fun inp args v =>
    ⨆ (M : MinorModel) (s1 : List ℕ),
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    let bLen := (encLists inp.W.branches).length
    ⌜args = [inp.h, inp.ePtr, inp.R.graph.m, inp.bPos, inp.bPos + bLen, inp.jPos,
        inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      v = (1 :: M.encode).length ∧ v ≤ inp.outCap ∧
      s1.length = inp.h * inp.h ∧
      M.IsModel (completeGraph inp.h) inp.G⌝ *
    Assn.list inp.ePtr (edgeCells inp.R.graph.edges) *
    Assn.list inp.bPos (encLists inp.W.branches) *
    Assn.list (inp.jPos + 1) inp.W.joinEdges *
    Assn.list inp.oePtr origE *
    Assn.list inp.outBuf (1 :: M.encode) *
    Assn.free (inp.outBuf + v) (inp.outCap - v) *
    Assn.list inp.slotBuf s1

theorem rocWriteKhModel_meets {w : ℕ} {p : Program}
    {f copyP fillSlotsP emitEdgesP : ℕ}
    (hproc : p.procs[f]? = some (rocWriteKhModel copyP fillSlotsP emitEdgesP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfill : Meets w p fillSlotsP (rocFillKhSlotsSpec w))
    (hemit : Meets w p emitEdgesP (rocEmitKhEdgesSpec w)) :
    Meets w p f (rocWriteKhModelSpec w) := by
  sep_enter ⟨G, k, h, R, W, ePtr, bPos, jPos, oePtr, outBuf, outCap, slotBuf, slots⟩
    with hG hk hh2 hRv hRn hRm hWv hslLen hcap heW hbW hjW hoeW houtW hslW hhhW hw1
  wr_set origE := rocIndOrigE G (Finset.range k)
  wr_set mK := (completeGraph h).m
  wr_set bLen := (encLists W.branches).length
  have h2mK : 2 * mK = h * (h - 1) := two_mul_completeGraph_m h
  have hmK_div : h * (h - 1) / 2 = mK := (completeGraph_m_eq h).symm
  rw [hmK_div] at hcap ⊢
  have hR_m_eq : R.graph.m = mK := by wr_omega
  have hR_edge_lt : ∀ e ∈ R.graph.edges, e.1 < h ∧ e.2 < h ∧ e.1 ≠ e.2 := fun e he => by
    have hv := hRv.1.1 e he
    exact ⟨hRn ▸ hv.1, hRn ▸ hv.2, hRv.1.2.1 e he⟩
  sep_step -- bLen := tPos - bPos
  have hbsub : bLen_1 = bLen := by wr_omega
  rw [hbsub]
  have heW' : ePtr + 2 * R.graph.edges.length < 2 ^ w := heW
  sep_step from (h, R.graph.edges, slots) with _ hs1Len hslots_ok -- fillSlotsP
  have hcomp := (isSimple_complete_iff_edges_len hRv.1 hRn).mp hRm
  have hslot_uv : ∀ u v, u < v → v < h →
      s1.getD (u * h + v) 0 < R.graph.m ∧
      Joins (R.graph.edges.getD (s1.getD (u * h + v) 0) (0, 0)) u v := by
    intro u v huv hvh
    obtain ⟨_, e, he, hj⟩ := hcomp u v (lt_trans huv hvh) hvh (ne_of_lt huv)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have hj' : Joins (R.graph.edges.getD idx (0, 0)) u v := by
      rw [List.getD_eq_getElem _ _ hidx]; exact hj
    exact hslots_ok u (lt_trans huv hvh) v hvh idx hidx hj'
  have hout_split : Assn.free outBuf outCap =
      (outBuf ↦ 0) *
      Assn.list (outBuf + 1) (List.replicate bLen 0) *
      ((outBuf + 1 + bLen) ↦ 0) *
      Assn.free (outBuf + 2 + bLen) mK *
      Assn.free (outBuf + 2 + bLen + mK) (outCap - (2 + bLen + mK)) := by
    have hsum : outCap = 1 + (bLen + (1 + (mK + (outCap - (2 + bLen + mK))))) := by wr_omega
    conv_lhs => rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have hf1 : ∀ a : ℕ, Assn.free a 1 = (a ↦ 0) := fun a => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [hf1 outBuf, hf1 (outBuf + 1 + bLen)]
    change (outBuf ↦ 0) *
        (Assn.list (outBuf + 1) (List.replicate bLen 0) *
          (((outBuf + 1 + bLen) ↦ 0) *
            (Assn.free (outBuf + 1 + bLen + 1) mK *
              Assn.free (outBuf + 1 + bLen + 1 + mK) _))) = _
    rw [show outBuf + 1 + bLen + 1 = outBuf + 2 + bLen by wr_omega]
    ac_rfl
  sep_apply hout_split
  sep_step -- mem[outBuf] := 1
  sep_step from (encLists W.branches, List.replicate bLen 0) -- copyP
  sep_step -- mem[outBuf + 1 + bLen] := rE
  have hbounds : ∀ u < h, ∀ v < h, u < v →
      s1.getD (u * h + v) 0 < W.joinEdges.length ∧
      W.joinEdges.getD (s1.getD (u * h + v) 0) 0 < origE.length := by
    intro u _ v hv huv
    obtain ⟨hs, _⟩ := hslot_uv u v huv hv
    refine ⟨by rw [hWv.2.2.1]; exact hs, ?_⟩
    obtain ⟨hje_lt, _⟩ := hWv.2.2.2.2.2 ⟨s1.getD (u * h + v) 0, hs⟩
    rw [← inducedSubgraph_range_m G k]; exact hje_lt
  sep_step from (h, W.joinEdges, origE, s1) -- endP := emitEdgesP(...)
  let M : MinorModel :=
    { branch := W.branches
      edge := (completeGraph h).edges.map fun e =>
        origE.getD (W.joinEdges.getD (s1.getD (e.1 * h + e.2) 0) 0) 0 }
  have hM_ok : M.IsModel (completeGraph h) G :=
    minorModel_of_khRowWitness hG hk hRn hWv (fun u v => s1.getD (u * h + v) 0) hslot_uv
  have hM_len : (1 :: M.encode).length = 2 + bLen + mK := by
    simp [M, MinorModel.encode, encList, bLen, mK, Graph.m]; wr_omega
  have hout_join : (outBuf ↦ 1) *
      Assn.list (outBuf + 1) (encLists W.branches) *
      ((outBuf + 1 + bLen) ↦ R.graph.m) *
      Assn.list (outBuf + 2 + bLen) M.edge =
      Assn.list outBuf (1 :: M.encode) := by
    simp only [M, MinorModel.encode, encList, Assn.list_cons, Assn.list_append,
      List.length_map, hR_m_eq,
      show (completeGraph h).edges.length = mK from rfl, bLen]
    rw [show outBuf + 1 + (encLists W.branches).length + 1 =
      outBuf + 2 + (encLists W.branches).length by wr_omega]
    ac_rfl
  sep_apply hout_join
  have hret_eq : outBuf + 2 + bLen + mK - outBuf = 2 + bLen + mK := by wr_omega
  have hfree_eq : Assn.free (outBuf + 2 + bLen + mK) (outCap - (2 + bLen + mK)) =
      Assn.free (outBuf + (outBuf + 2 + bLen + mK - outBuf)) (outCap - (outBuf + 2 + bLen + mK - outBuf)) := by
    rw [hret_eq, show outBuf + (2 + bLen + mK) = outBuf + 2 + bLen + mK by wr_omega]
  sep_apply hfree_eq
  sep_step -- return endP - outBuf

/-- Advance `pos` past a single encoded `(R, W)` entry (at `X = []`). -/
wram_def rocSkipEntry (skipP : ℕ) (pos) {
  rN := mem[pos]
  rE := mem[pos + 1]
  bPos := pos + 3 + rE + rE + rN
  tPos := skipP(bPos)
  jPos := skipP(tPos)
  jLen := mem[jPos]
  return jPos + 1 + jLen
}

/-- Specification of `rocSkipEntry`. -/
def rocSkipEntrySpec (w : ℕ) : Spec (ConcreteRow × RowWitness) where
  pre := fun q args => ⨆ pos : ℕ,
    let block := q.1.encode ++ q.2.encode
    ⌜args = [pos] ∧ q.1.IsValid 0 ∧ pos + block.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pos block *
    $ ((35 * (q.2.branches.length + q.2.branchTrees.length) + 100 : ℕ) : ℤ)
  post := fun q args v => ⨆ pos : ℕ,
    let block := q.1.encode ++ q.2.encode
    ⌜args = [pos] ∧ v = pos + block.length⌝ *
    Assn.list pos block

theorem rocSkipEntry_meets {w : ℕ} {p : Program} {f skipP : ℕ}
    (hproc : p.procs[f]? = some (rocSkipEntry skipP))
    (hskip : Meets w p skipP (rocSkipEncListsSpec w)) :
    Meets w p f (rocSkipEntrySpec w) := by
  sep_enter q with hRv hposW hw1
  wr_set R := q.1; wr_set W := q.2
  have hR_len : R.encode.length = 2 + 2 * R.graph.m + 1 + R.graph.n := concreteRow_encode_zero_len hRv
  have hR_enc : R.encode = R.graph.n :: R.graph.m :: (edgeCells R.graph.edges ++ encLists R.labels) := by
    simp [ConcreteRow.encode, Graph.encode, encPairs, edgeCells, Graph.m]
  obtain ⟨pB, hpB_def⟩ : ∃ x, x = pos + R.encode.length := ⟨_, rfl⟩
  obtain ⟨pT, hpT_def⟩ : ∃ x, x = pB + (encLists W.branches).length := ⟨_, rfl⟩
  obtain ⟨pJ, hpJ_def⟩ : ∃ x, x = pT + (encLists W.branchTrees).length := ⟨_, rfl⟩
  have hblk_len : (R.encode ++ W.encode).length =
      R.encode.length + (encLists W.branches).length + (encLists W.branchTrees).length +
      (1 + W.joinEdges.length) := by
    simp [RowWitness.encode, encList]; wr_omega
  have hsplit_hd : Assn.list pos (R.encode ++ W.encode) =
      (pos ↦ R.graph.n) * ((pos + 1) ↦ R.graph.m) *
      Assn.list (pos + 2) (edgeCells R.graph.edges ++ encLists R.labels ++ W.encode) := by
    have h1 : R.encode ++ W.encode =
        R.graph.n :: R.graph.m :: (edgeCells R.graph.edges ++ encLists R.labels ++ W.encode) := by
      rw [hR_enc]; simp [List.append_assoc]
    conv_lhs => rw [h1, Assn.list_cons, Assn.list_cons]
    rw [show pos + 1 + 1 = pos + 2 by wr_omega]; ac_rfl
  have hsplit_w : Assn.list pos (R.encode ++ W.encode) =
      Assn.list pos R.encode *
      Assn.list pB (encLists W.branches) *
      Assn.list pT (encLists W.branchTrees) *
      (pJ ↦ W.joinEdges.length) *
      Assn.list (pJ + 1) W.joinEdges := by
    have h1 : R.encode ++ W.encode =
        R.encode ++ (encLists W.branches ++ (encLists W.branchTrees ++ (W.joinEdges.length :: W.joinEdges))) := by
      simp [RowWitness.encode, encList, List.append_assoc]
    conv_lhs => rw [h1, Assn.list_append]
    rw [← hpB_def]
    conv_lhs => arg 2; rw [Assn.list_append]
    rw [← hpT_def]
    conv_lhs => arg 2; arg 2; rw [Assn.list_append, Assn.list_cons]
    rw [← hpJ_def]; ac_rfl
  sep_apply hsplit_hd
  sep_step -- rN := mem[pos]
  sep_step -- rE := mem[pos + 1]
  sep_apply hsplit_hd.symm
  sep_step -- bPos := pos + 3 + rE + rE + rN
  have hbPos_eq : bPos = pB := by wr_omega
  rw [hbPos_eq]
  sep_apply hsplit_w
  sep_step from W.branches -- tPos := skipP(bPos)
  have htPos_eq : tPos = pT := by wr_omega
  rw [htPos_eq]
  sep_step from W.branchTrees -- jPos := skipP(tPos)
  have hjPos_eq : jPos = pJ := by wr_omega
  rw [hjPos_eq]
  sep_step -- jLen := mem[jPos]
  sep_apply hsplit_w.symm
  sep_step -- return jPos + 1 + jLen
  dsimp only [R, W] at *
  wr_omega

/-- If the encoded `(R, W)` entry at `pos` is a `K_h`-row, write `1 :: M.encode` at `outBuf` and
return `(1 :: M.encode).length > 0`; otherwise leave `outBuf` and `slotBuf` untouched and return `0`. -/
wram_def rocTryWriteKhEntry (skipP writeKhP : ℕ)
    (h, need, pos, oePtr, outBuf, slotBuf) {
  rN := mem[pos]
  rE := mem[pos + 1]
  outLen := 0
  if rN == h {
    if rE + rE == need {
      bPos := pos + 3 + rE + rE + rN
      tPos := skipP(bPos)
      jPos := skipP(tPos)
      outLen := writeKhP(h, pos + 2, rE, bPos, tPos, jPos, oePtr, outBuf, slotBuf)
    }
  }
  return outLen
}

/-- Named input for `rocTryWriteKhEntrySpec`. -/
structure RocTryEntryInput where
  G : Graph
  k : ℕ
  h : ℕ
  q : ConcreteRow × RowWitness
  pos : ℕ
  oePtr : ℕ
  outBuf : ℕ
  outCap : ℕ
  slotBuf : ℕ
  slots : List ℕ

/-- Opaque assertion bundle for the output and slot buffers in `rocExtractKhModel_meets`. -/
@[irreducible] def rocExtBufs (outBuf outCap slotBuf outLen : ℕ)
    (M : MinorModel) (slots : List ℕ) : Assn :=
  (if outLen = 0 then Assn.free outBuf outCap
   else Assn.list outBuf (1 :: M.encode) * Assn.free (outBuf + outLen) (outCap - outLen)) *
  Assn.list slotBuf slots

theorem rocExtBufs_eq (outBuf outCap slotBuf outLen : ℕ)
    (M : MinorModel) (slots : List ℕ) :
    rocExtBufs outBuf outCap slotBuf outLen M slots =
      (if outLen = 0 then Assn.free outBuf outCap
       else Assn.list outBuf (1 :: M.encode) * Assn.free (outBuf + outLen) (outCap - outLen)) *
      Assn.list slotBuf slots := by
  unfold rocExtBufs; rfl

/-- Specification of `rocTryWriteKhEntry`. -/
def rocTryWriteKhEntrySpec (w : ℕ) : Spec RocTryEntryInput where
  pre := fun inp args =>
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    let block := inp.q.1.encode ++ inp.q.2.encode
    let mK := inp.h * (inp.h - 1) / 2
    let extra := if inp.q.1.graph.n = inp.h ∧ 2 * inp.q.1.graph.m = inp.h * (inp.h - 1)
      then 35 * (inp.q.2.branches.length + inp.q.2.branchTrees.length) +
           17 * (encLists inp.q.2.branches).length + 135 * mK + 60 * inp.h + 280
      else 60
    ⌜args = [inp.h, inp.h * (inp.h - 1), inp.pos, inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧ 2 ≤ inp.h ∧
      inp.q.1.IsValid 0 ∧
      inp.q.2.IsValid (inducedSubgraph inp.G (Finset.range inp.k)) [] inp.q.1 ∧
      inp.slots.length = inp.h * inp.h ∧
      block.length + mK + 4 ≤ inp.outCap ∧
      inp.pos + block.length < 2 ^ w ∧
      inp.oePtr + origE.length < 2 ^ w ∧
      inp.outBuf + inp.outCap < 2 ^ w ∧
      inp.slotBuf + inp.h * inp.h < 2 ^ w ∧
      inp.h * inp.h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.pos block *
    Assn.list inp.oePtr origE *
    Assn.free inp.outBuf inp.outCap *
    Assn.list inp.slotBuf inp.slots *
    $ (extra : ℤ)
  post := fun inp args v =>
    ⨆ (M : MinorModel) (s1 : List ℕ),
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    let block := inp.q.1.encode ++ inp.q.2.encode
    ⌜args = [inp.h, inp.h * (inp.h - 1), inp.pos, inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      s1.length = inp.h * inp.h ∧
      (v = 0 ↔ ¬ (inp.q.1.graph.n = inp.h ∧ 2 * inp.q.1.graph.m = inp.h * (inp.h - 1))) ∧
      (v ≠ 0 → v = (1 :: M.encode).length ∧ v ≤ inp.outCap ∧
        M.IsModel (completeGraph inp.h) inp.G)⌝ *
    rocExtBufs inp.outBuf inp.outCap inp.slotBuf v M s1 *
    Assn.list inp.pos block *
    Assn.list inp.oePtr origE

theorem rocTryWriteKhEntry_meets {w : ℕ} {p : Program} {f skipP writeKhP : ℕ}
    (hproc : p.procs[f]? = some (rocTryWriteKhEntry skipP writeKhP))
    (hskip : Meets w p skipP (rocSkipEncListsSpec w))
    (hwrite : Meets w p writeKhP (rocWriteKhModelSpec w)) :
    Meets w p f (rocTryWriteKhEntrySpec w) := by
  sep_enter ⟨G, k, h, q, pos, oePtr, outBuf, outCap, slotBuf, slots⟩
    with hG hk hh2 hRv hWv hslLen hcap hposW hoeW houtW hslW hhhW hw1
  wr_set R := q.1; wr_set W := q.2
  wr_set origE := rocIndOrigE G (Finset.range k)
  have hR_len : R.encode.length = 2 + 2 * R.graph.m + 1 + R.graph.n := concreteRow_encode_zero_len hRv
  have hR_enc : R.encode = R.graph.n :: R.graph.m :: (edgeCells R.graph.edges ++ encLists R.labels) := by
    simp [ConcreteRow.encode, Graph.encode, encPairs, edgeCells, Graph.m]
  have hsplit_hd : Assn.list pos (R.encode ++ W.encode) =
      (pos ↦ R.graph.n) * ((pos + 1) ↦ R.graph.m) *
      Assn.list (pos + 2) (edgeCells R.graph.edges ++ encLists R.labels ++ W.encode) := by
    have h1 : R.encode ++ W.encode =
        R.graph.n :: R.graph.m :: (edgeCells R.graph.edges ++ encLists R.labels ++ W.encode) := by
      rw [hR_enc]; simp [List.append_assoc]
    conv_lhs => rw [h1, Assn.list_cons, Assn.list_cons]
    rw [show pos + 1 + 1 = pos + 2 by wr_omega]; ac_rfl
  sep_apply hsplit_hd
  sep_step -- rN := mem[pos]
  sep_step -- rE := mem[pos + 1]
  sep_apply hsplit_hd.symm
  sep_step -- outLen := 0
  let dummyM : MinorModel := ⟨[], []⟩
  sep_step -- if rN == h
  · have hRn : R.graph.n = h := hrN.symm.trans hcond
    have hrE2 : rE + rE < 2 ^ w := by simp only [List.length_append] at hposW; wr_omega
    sep_step -- if rE + rE == need
    · have hRm : 2 * R.graph.m = h * (h - 1) := by wr_omega
      have hmatch : R.graph.n = h ∧ 2 * R.graph.m = h * (h - 1) := ⟨hRn, hRm⟩
      obtain ⟨pB, hpB_def⟩ : ∃ x, x = pos + R.encode.length := ⟨_, rfl⟩
      obtain ⟨pT, hpT_def⟩ : ∃ x, x = pB + (encLists W.branches).length := ⟨_, rfl⟩
      obtain ⟨pJ, hpJ_def⟩ : ∃ x, x = pT + (encLists W.branchTrees).length := ⟨_, rfl⟩
      have hblk_len : (R.encode ++ W.encode).length =
          R.encode.length + (encLists W.branches).length + (encLists W.branchTrees).length +
          (1 + W.joinEdges.length) := by
        simp [RowWitness.encode, encList]; wr_omega
      have hsplit_e : Assn.list pos R.encode =
          Assn.list pos [R.graph.n, R.graph.m] *
          Assn.list (pos + 2) (edgeCells R.graph.edges) *
          Assn.list (pos + 2 + 2 * R.graph.m) (encLists R.labels) := by
        have hecl := length_edgeCells_roc R.graph.edges
        have hRm_eq : R.graph.edges.length = R.graph.m := rfl
        have h1 : R.encode = [R.graph.n, R.graph.m] ++ (edgeCells R.graph.edges ++ encLists R.labels) := by
          rw [hR_enc]; simp
        conv_lhs => rw [h1, Assn.list_append]
        rw [show pos + [R.graph.n, R.graph.m].length = pos + 2 by simp]
        conv_lhs => arg 2; rw [Assn.list_append]
        rw [show pos + 2 + (edgeCells R.graph.edges).length = pos + 2 + 2 * R.graph.m by wr_omega]
        ac_rfl
      have hsplit_w : Assn.list pos (R.encode ++ W.encode) =
          Assn.list pos R.encode *
          Assn.list pB (encLists W.branches) *
          Assn.list pT (encLists W.branchTrees) *
          Assn.list pJ (encList W.joinEdges) := by
        have h1 : R.encode ++ W.encode =
            R.encode ++ (encLists W.branches ++ (encLists W.branchTrees ++ encList W.joinEdges)) := by
          simp [RowWitness.encode, List.append_assoc]
        conv_lhs => rw [h1, Assn.list_append]
        rw [← hpB_def]
        conv_lhs => arg 2; rw [Assn.list_append]
        rw [← hpT_def]
        conv_lhs => arg 2; arg 2; rw [Assn.list_append]
        rw [← hpJ_def]; ac_rfl
      have hsplit_j : Assn.list pJ (encList W.joinEdges) =
          (pJ ↦ W.joinEdges.length) * Assn.list (pJ + 1) W.joinEdges :=
        Assn.list_cons pJ W.joinEdges.length W.joinEdges
      sep_step -- reassociate seq
      sep_step -- bPos := pos + 3 + rE + rE + rN
      have hbPos_eq : bPos = pB := by wr_omega
      rw [hbPos_eq]
      sep_apply hsplit_w
      sep_step -- reassociate seq
      sep_step from W.branches -- tPos := skipP(bPos)
      have htPos_eq : tPos = pT := by wr_omega
      rw [htPos_eq]
      sep_step -- reassociate seq
      sep_step from W.branchTrees -- jPos := skipP(tPos)
      have hjPos_eq : jPos = pJ := by wr_omega
      rw [hjPos_eq]
      sep_apply hsplit_e
      sep_apply hsplit_j
      have hb_le : (encLists W.branches).length ≤ (R.encode ++ W.encode).length := by wr_omega
      sep_step from ⟨G, k, h, R, W, pos + 2, pB, pJ, oePtr, outBuf, outCap, slotBuf, slots⟩
        with _ _ hs1_len hM_ok hout_le -- outLen := writeKhP(...)
      have hout_ne0 : outLen ≠ 0 := by wr_omega
      sep_apply (show Assn.list outBuf (1 :: M.encode) *
          Assn.free (outBuf + outLen) (outCap - outLen) *
          Assn.list slotBuf s1 =
          rocExtBufs outBuf outCap slotBuf outLen M s1 by
        rw [rocExtBufs_eq]; simp [hout_ne0])
      sep_apply hsplit_e.symm
      sep_apply hsplit_j.symm
      sep_apply hsplit_w.symm
      have hmK_le : R.graph.m = h * (h - 1) / 2 := by wr_omega
      sep_step -- return outLen
      exact ⟨fun h0 => absurd h0 hout_ne0, fun hne => absurd hmatch hne⟩
    · have hnot : ¬ (q.1.graph.n = h ∧ 2 * q.1.graph.m = h * (h - 1)) := by
        dsimp only [R] at hRn hrE; wr_omega
      sep_step -- nop
      sep_apply (show Assn.free outBuf outCap * Assn.list slotBuf slots =
          rocExtBufs outBuf outCap slotBuf 0 dummyM slots by
        rw [rocExtBufs_eq]; simp)
      sep_step -- return 0
  · have hnot : ¬ (q.1.graph.n = h ∧ 2 * q.1.graph.m = h * (h - 1)) :=
      fun ⟨h1, _⟩ => hcond (hrN.trans h1)
    sep_step -- nop
    sep_apply (show Assn.free outBuf outCap * Assn.list slotBuf slots =
        rocExtBufs outBuf outCap slotBuf 0 dummyM slots by
      rw [rocExtBufs_eq]; simp)
    sep_step -- return 0

/-- Scan `encodeFolioTable entries` (at `X = []`) to find the `K_h` entry `(R, W)` and write
`1 :: M.encode` at `outBuf` (using `slotBuf` of length `h * h`), returning `(1 :: M.encode).length`. -/
wram_def rocExtractKhModel (skipEntryP tryWriteP : ℕ)
    (h, tblPtr, oePtr, outBuf, slotBuf) {
  cnt := mem[tblPtr]
  need := h * (h - 1)
  pos := tblPtr + 1
  outLen := 0
  for i in 0 .. cnt {
    if outLen == 0 {
      outLen := tryWriteP(h, need, pos, oePtr, outBuf, slotBuf)
      nextPos := skipEntryP(pos)
      pos := nextPos
    }
  }
  return outLen
}

/-- Named input for `rocExtractKhModelSpec`. -/
structure RocExtractKhInput where
  G : Graph
  k : ℕ
  h : ℕ
  entries : List (ConcreteRow × RowWitness)
  tblPtr : ℕ
  oePtr : ℕ
  outBuf : ℕ
  outCap : ℕ
  slotBuf : ℕ

/-- Specification of `rocExtractKhModel`: given a complete detail-`h` folio table of `G_k`
(with `(completeGraph h).HasMinor G_k`), writes `1 :: M.encode` at `outBuf` for a valid
`K_h`-minor model `M` in `G` and returns `(1 :: M.encode).length`. -/
def rocExtractKhModelSpec (w : ℕ) : Spec RocExtractKhInput where
  pre := fun inp args =>
    let enc := encodeFolioTable inp.entries
    let mK := inp.h * (inp.h - 1) / 2
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    let cost := 140 * enc.length + 150 * mK + 110 * inp.h + 390
    ⌜args = [inp.h, inp.tblPtr, inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧ 2 ≤ inp.h ∧
      IsFolioTable (inducedSubgraph inp.G (Finset.range inp.k)) [] List.nodup_nil inp.h inp.entries ∧
      (completeGraph inp.h).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)) ∧
      enc.length + mK + 4 ≤ inp.outCap ∧
      inp.tblPtr + enc.length < 2 ^ w ∧
      inp.oePtr + origE.length < 2 ^ w ∧
      inp.outBuf + inp.outCap < 2 ^ w ∧
      inp.slotBuf + inp.h * inp.h < 2 ^ w ∧
      inp.h * inp.h < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.oePtr origE *
    Assn.free inp.outBuf inp.outCap *
    Assn.free inp.slotBuf (inp.h * inp.h) *
    $ (cost : ℤ)
  post := fun inp args v =>
    ⨆ M : MinorModel,
    let enc := encodeFolioTable inp.entries
    let origE := rocIndOrigE inp.G (Finset.range inp.k)
    ⌜args = [inp.h, inp.tblPtr, inp.oePtr, inp.outBuf, inp.slotBuf] ∧
      v = (1 :: M.encode).length ∧ v ≤ inp.outCap ∧
      M.IsModel (completeGraph inp.h) inp.G⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.oePtr origE *
    Assn.list inp.outBuf (1 :: M.encode) *
    Assn.free (inp.outBuf + v) (inp.outCap - v) *
    Assn.block inp.slotBuf (inp.h * inp.h)

/-- Opaque suffix-length potential for `rocExtractKhModel_meets` so `sep_step` never unfolds
`List.flatMap`. -/
@[irreducible] private def rocExtSufLen (entries : List (ConcreteRow × RowWitness)) (i : ℕ) : ℕ :=
  ((entries.drop i).flatMap fun p => p.1.encode ++ p.2.encode).length

private lemma rocExtSufLen_zero (entries : List (ConcreteRow × RowWitness)) :
    rocExtSufLen entries 0 = (entries.flatMap fun p => p.1.encode ++ p.2.encode).length := by
  unfold rocExtSufLen; simp

private lemma rocExtSufLen_step {entries : List (ConcreteRow × RowWitness)} {i : ℕ}
    (hi : i < entries.length) :
    rocExtSufLen entries i =
      ((entries[i]'hi).1.encode ++ (entries[i]'hi).2.encode).length + rocExtSufLen entries (i + 1) := by
  unfold rocExtSufLen
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.length_append]

private lemma encodeFolioTable_split (entries : List (ConcreteRow × RowWitness)) (i : ℕ) :
    encodeFolioTable entries =
      [entries.length] ++
        (entries.take i).flatMap (fun p => p.1.encode ++ p.2.encode) ++
        (entries.drop i).flatMap (fun p => p.1.encode ++ p.2.encode) := by
  unfold encodeFolioTable
  conv_lhs => rw [← List.take_append_drop i entries, List.flatMap_append]
  simp

private lemma length_encLists_ge (ls : List (List ℕ)) :
    ls.length + 1 ≤ (encLists ls).length := by
  unfold encLists
  have hsum : ∀ xs : List (List ℕ), xs.length ≤ (xs.map fun a => (encList a).length).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [encList]; wr_omega
  simp only [List.length_cons, List.length_flatMap]
  have := hsum ls; wr_omega

private lemma entry_enc_len_ge (p : ConcreteRow × RowWitness) :
    3 + p.2.branches.length + p.2.branchTrees.length + 1 ≤ (p.1.encode ++ p.2.encode).length := by
  have h1 : 3 ≤ p.1.encode.length := by
    simp only [ConcreteRow.encode, Graph.encode, encPairs, encLists, List.length_append, List.length_cons]
    wr_omega
  have h2 := length_encLists_ge p.2.branches
  have h3 := length_encLists_ge p.2.branchTrees
  have h4 : 1 ≤ (encList p.2.joinEdges).length := by simp [encList]
  simp only [RowWitness.encode, List.length_append]
  wr_omega

theorem rocExtractKhModel_meets {w : ℕ} {p : Program}
    {f skipEntryP tryWriteP : ℕ}
    (hproc : p.procs[f]? = some (rocExtractKhModel skipEntryP tryWriteP))
    (hskipE : Meets w p skipEntryP (rocSkipEntrySpec w))
    (htry : Meets w p tryWriteP (rocTryWriteKhEntrySpec w)) :
    Meets w p f (rocExtractKhModelSpec w) := by
  sep_enter ⟨G, k, h, entries, tblPtr, oePtr, outBuf, outCap, slotBuf⟩
    with hG hk hh2 hent hKh hcap htblW hoeW houtW hslW hhhW hw1
  obtain ⟨enc, henc_def⟩ : ∃ x, x = encodeFolioTable entries := ⟨_, rfl⟩
  obtain ⟨origE, horigE_def⟩ : ∃ x, x = rocIndOrigE G (Finset.range k) := ⟨_, rfl⟩
  obtain ⟨mK, hmK_def⟩ : ∃ x, x = h * (h - 1) / 2 := ⟨_, rfl⟩
  rw [← henc_def] at hcap htblW ⊢
  rw [← horigE_def] at hoeW ⊢
  rw [← hmK_def] at hcap ⊢
  have henc_pos : 1 ≤ enc.length := by rw [henc_def]; simp [encodeFolioTable]
  have hneed_w : h * (h - 1) < 2 ^ w := by
    have : h * (h - 1) ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h 1)
    wr_omega
  have hcons : Assn.list tblPtr enc =
      (tblPtr ↦ entries.length) *
      Assn.list (tblPtr + 1) (entries.flatMap fun p => p.1.encode ++ p.2.encode) := by
    rw [henc_def]; exact Assn.list_cons tblPtr entries.length _
  sep_apply hcons
  sep_step -- cnt := mem[tblPtr]
  sep_apply hcons.symm
  sep_step -- need := h * (h - 1)
  sep_step -- pos := tblPtr + 1
  sep_step -- outLen := 0
  let dummyM : MinorModel := ⟨[], []⟩
  sep_apply (show Assn.free outBuf outCap * Assn.free slotBuf (h * h) =
      rocExtBufs outBuf outCap slotBuf 0 dummyM (List.replicate (h * h) 0) by
    rw [rocExtBufs_eq]; rfl)
  sep_for (fun i (st : ℕ × ℕ × ℕ × MinorModel × List ℕ) =>
    let prefLen := ((entries.take i).flatMap fun p => p.1.encode ++ p.2.encode).length
    ⟨[h, tblPtr, oePtr, outBuf, slotBuf, entries.length, h * (h - 1), st.1, st.2.1, i, st.2.2.1],
     i ≤ entries.length ∧ st.2.2.2.2.length = h * h ∧
       (st.2.1 = 0 → st.1 = tblPtr + 1 + prefLen ∧
         ∀ q ∈ entries.take i, ¬ (q.1.graph.n = h ∧ 2 * q.1.graph.m = h * (h - 1))) ∧
       (st.2.1 ≠ 0 → st.2.1 = (1 :: st.2.2.2.1.encode).length ∧ st.2.1 ≤ outCap ∧
         st.2.2.2.1.IsModel (completeGraph h) G),
     (125 * rocExtSufLen entries i + 10 * (entries.length - i) +
       (if st.2.1 = 0 then 145 * mK + 100 * h + 310 else 0) + 25 : ℤ),
     [rocExtBufs outBuf outCap slotBuf st.2.1 st.2.2.2.1 st.2.2.2.2,
      Assn.list tblPtr enc,
      Assn.list oePtr origE]⟩)
    with ⟨pos0, outLen0, nextPos0, M0, slots⟩
  · wr_set q := entries[i]'hhi
    have hq_mem : q ∈ entries := List.getElem_mem hhi
    obtain ⟨hRv, _, hWv⟩ := hent.1 q hq_mem
    have hdrop_eq : entries.drop i = q :: entries.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake_eq : entries.take (i + 1) = entries.take i ++ [q] := List.take_succ_eq_append_getElem hhi
    obtain ⟨pref, hpref_def⟩ : ∃ x, x = (entries.take i).flatMap fun p => p.1.encode ++ p.2.encode := ⟨_, rfl⟩
    obtain ⟨suf, hsuf_def⟩ : ∃ x, x = (entries.drop (i + 1)).flatMap fun p => p.1.encode ++ p.2.encode := ⟨_, rfl⟩
    have hsuf_step : rocExtSufLen entries i = (q.1.encode ++ q.2.encode).length + rocExtSufLen entries (i + 1) :=
      rocExtSufLen_step hhi
    sep_step -- if outLen == 0
    · obtain ⟨hpos0, hnoPrev⟩ := hinv_2 hcond
      rw [hpos0, ← hpref_def]
      obtain ⟨pQ, hpQ_def⟩ : ∃ x, x = tblPtr + 1 + pref.length := ⟨_, rfl⟩
      rw [← hpQ_def]
      have henc_eq : enc = ([entries.length] ++ pref) ++ ((q.1.encode ++ q.2.encode) ++ suf) := by
        rw [henc_def, hpref_def, hsuf_def]
        rw [encodeFolioTable_split entries i, hdrop_eq, List.flatMap_cons]
      have hsplit : Assn.list tblPtr enc =
          Assn.list tblPtr ([entries.length] ++ pref) *
          Assn.list pQ (q.1.encode ++ q.2.encode) *
          Assn.list (pQ + (q.1.encode ++ q.2.encode).length) suf := by
        conv_lhs => rw [henc_eq, Assn.list_append]
        rw [show tblPtr + ([entries.length] ++ pref).length = pQ by simp; wr_omega]
        conv_lhs => arg 2; rw [Assn.list_append]
        ac_rfl
      have hlen_enc : enc.length = 1 + pref.length + (q.1.encode ++ q.2.encode).length + suf.length := by
        rw [henc_eq]; simp [List.length_append]; wr_omega
      have hWlen_ge := entry_enc_len_ge q
      have hb_le : (encLists q.2.branches).length ≤ (q.1.encode ++ q.2.encode).length := by
        simp [RowWitness.encode]; wr_omega
      sep_apply hsplit
      sep_apply (rocExtBufs_eq outBuf outCap slotBuf outLen0 M0 slots)
      simp only [hcond, ↓reduceIte]
      rw [horigE_def, hmK_def]
      sep_step from ⟨G, k, h, q, pQ, oePtr, outBuf, outCap, slotBuf, slots⟩
        with hs1_len hout_iff hout_nz -- outLen := tryWriteP(...)
      rw [← horigE_def, ← hmK_def]
      sep_step from q -- nextPos := skipEntryP(pos)
      sep_apply hsplit.symm
      have hpref_next : ((entries.take (i + 1)).flatMap fun p => p.1.encode ++ p.2.encode).length =
          pref.length + (q.1.encode ++ q.2.encode).length := by
        rw [htake_eq, List.flatMap_append, List.flatMap_singleton, List.length_append, ← hpref_def]
      rw [hsuf_step]
      by_cases h0 : outLen = 0
      · have hnotq := hout_iff.mp h0
        simp only [hnotq, ↓reduceIte]
        sep_step -- pos := nextPos
        intro _
        refine ⟨by wr_omega, fun q' hq' => ?_⟩
        rw [htake_eq, List.mem_append, List.mem_singleton] at hq'
        rcases hq' with h1 | rfl
        · exact hnoPrev q' h1
        · exact hnotq
      · have hmatch : q.1.graph.n = h ∧ 2 * q.1.graph.m = h * (h - 1) := by
          by_contra hne; exact h0 (hout_iff.mpr hne)
        simp only [hmatch, and_self, ↓reduceIte]
        sep_step -- pos := nextPos
    · rw [hsuf_step]
      sep_step -- nop
  · -- Post-loop (`i = entries.length`): must have `outLen0 ≠ 0`!
    have hnz : outLen0 ≠ 0 := by
      intro h0
      obtain ⟨_, hnoAll⟩ := hinv_2 h0
      obtain ⟨q, hq, h1, h2⟩ := exists_khEntry_of_folioTable hent hKh
      exact hnoAll q (by rwa [List.take_length]) ⟨h1, h2⟩
    obtain ⟨hout_eq, hout_le, hM_ok⟩ := hinv_3 hnz
    sep_apply (rocExtBufs_eq outBuf outCap slotBuf outLen0 M0 slots)
    simp only [hnz, ↓reduceIte]
    sep_apply (list_le_block_of_len hinv_1)
    rw [henc_def, horigE_def]
    sep_step -- return outLen
  · -- Loop entry credits
    have h1 : rocExtSufLen entries 0 + 1 = enc.length := by
      rw [rocExtSufLen_zero, henc_def]; simp [encodeFolioTable]
    have h2 : 4 * entries.length ≤ rocExtSufLen entries 0 := by
      rw [rocExtSufLen_zero]
      have : ∀ ls : List (ConcreteRow × RowWitness),
          4 * ls.length ≤ (ls.flatMap fun p => p.1.encode ++ p.2.encode).length := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih =>
          have hx := entry_enc_len_ge x
          simp only [List.length_cons, List.flatMap_cons, List.length_append] at hx ⊢
          wr_omega
      exact this entries
    simp only [↓reduceIte, Nat.sub_zero]
    wr_omega

/-! ## Section 6: Module `rocEarlyScanMod` -/

/-- Deterministic Word-RAM module bundling prefix-graph construction, `K_h`-row scanning, and
`K_h`-model extraction. -/
def rocEarlyScanMod : Module String :=
  ⟨[("rocBuildPrefixGraph", fun idx => rocBuildPrefixGraph (idx "fill") (idx "inducedSubgraph")),
    ("rocHasKhRow", fun _ => rocHasKhRow),
    ("rocSkipEncLists", fun _ => rocSkipEncLists),
    ("rocFillKhSlots", fun _ => rocFillKhSlots),
    ("rocEmitKhEdges", fun _ => rocEmitKhEdges),
    ("rocWriteKhModel", fun idx => rocWriteKhModel (idx "copy") (idx "rocFillKhSlots")
      (idx "rocEmitKhEdges")),
    ("rocSkipEntry", fun idx => rocSkipEntry (idx "rocSkipEncLists")),
    ("rocTryWriteKhEntry", fun idx => rocTryWriteKhEntry (idx "rocSkipEncLists")
      (idx "rocWriteKhModel")),
    ("rocExtractKhModel", fun idx => rocExtractKhModel (idx "rocSkipEntry")
      (idx "rocTryWriteKhEntry"))]⟩

theorem rocEarlyScanMod_noRand : rocEarlyScanMod.NoRand := by
  unfold rocEarlyScanMod; wram_no_rand

end MinorDecomp
