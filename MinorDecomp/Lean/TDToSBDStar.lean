module

public import MinorDecomp.Lean.TDToSBDStep
import MinorDecomp.Wram.FastArithHook

/-!
# The star that the program of Main Lemma 4.2 starts from

The program of Main Lemma 4.2 (Korhonen, arXiv:2411.02658v1) first stores
a star: a center node `0` and, for each hyperedge `e < N = |V(G)| + |E(G)|` of `H(G)`, a leaf node
`e + 1` joined to the center by tree edge `e + 1`. The torso of the center has one arena edge per
leaf: arena edge `e` holds the boundary `bd({e})` of `{e}` in `H(G)`, with arena vertex numbers
equal to the vertex numbers of `G`.

* `starBdList G e` is this boundary as the program writes it, and `starBdList_toFinset` shows that
  it is `bd({e})`.
* `StarFacts G S` lists the values that the program writes. `StarFacts.validAdh` shows that they
  give a valid stored decomposition with correct adhesions, and `StarFacts.starTreeInv` shows that
  they give the invariant of the split loop before the first split.
-/

public section

namespace MinorDecomp

open Finset

/-! ## The boundary of one hyperedge -/

/-- The boundary of the one hyperedge `e` of `H(G)`, as the program writes it: for the hyperedge
`{e}` of a vertex, the vertex `e` when some edge of `G` has `e` as an end; for the hyperedge of an
edge `uv`, its two ends. -/
@[expose] def starBdList (G : Graph) (e : ℕ) : List ℕ :=
  if e < G.n then (if ∃ p ∈ G.edges, p.1 = e ∨ p.2 = e then [e] else [])
  else [(G.edges.getD (e - G.n) (0, 0)).1, (G.edges.getD (e - G.n) (0, 0)).2]

private lemma ofGraphNat_inc_lt {G : Graph} {e : ℕ} (he : e < G.n) : (HGraph.ofGraphNat G).inc e = {e} := by
  simp [HGraph.ofGraphNat, he]

private lemma ofGraphNat_inc_ge {G : Graph} {e : ℕ} (he : G.n ≤ e) :
    (HGraph.ofGraphNat G).inc e =
      {(G.edges.getD (e - G.n) (0, 0)).1, (G.edges.getD (e - G.n) (0, 0)).2} := by
  simp [HGraph.ofGraphNat, Nat.not_lt.mpr he]

private lemma getD_mem_edges {G : Graph} {j : ℕ} (hj : j < G.m) : G.edges.getD j (0, 0) ∈ G.edges := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- The list `starBdList G e` is the boundary of `{e}` in `H(G)`. -/
lemma starBdList_toFinset {G : Graph} (hG : G.IsValid) {e : ℕ} (he : e < G.n + G.m) :
    (starBdList G e).toFinset = (HGraph.ofGraphNat G).bd {e} := by
  classical
  ext v
  rw [List.mem_toFinset, HGraph.mem_bd]
  have heE : e ∈ (HGraph.ofGraphNat G).edges := by simp [HGraph.ofGraphNat, he]
  by_cases hen : e < G.n
  · have hinc := ofGraphNat_inc_lt hen
    by_cases hx : ∃ p ∈ G.edges, p.1 = e ∨ p.2 = e
    · simp only [starBdList, hen, hx, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨⟨v, mem_singleton_self _, heE, by rw [hinc]; exact mem_singleton_self _⟩, ?_⟩
        obtain ⟨p, hp, hpe⟩ := hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        refine ⟨G.n + j, by simp [HGraph.ofGraphNat, Graph.m]; wr_omega,
          by rw [mem_singleton]; wr_omega, ?_⟩
        rw [ofGraphNat_inc_ge (by wr_omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hj]
        rcases hpe with h | h
        · rw [h]; exact mem_insert_self _ _
        · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
      · rintro ⟨⟨e', he', -, hv⟩, -⟩
        rw [mem_singleton] at he'
        subst he'
        rw [hinc, mem_singleton] at hv
        exact hv
    · simp only [starBdList, hen, hx, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      rintro ⟨e', he', -, hv⟩ ⟨e'', he'', hne, hv'⟩
      rw [mem_singleton] at he'
      subst he'
      rw [hinc, mem_singleton] at hv
      subst hv
      rw [mem_singleton] at hne
      by_cases hn : e'' < G.n
      · rw [ofGraphNat_inc_lt hn, mem_singleton] at hv'
        exact hne hv'.symm
      · have hN : e'' < G.n + G.m := by simpa [HGraph.ofGraphNat] using he''
        rw [ofGraphNat_inc_ge (by wr_omega), mem_insert, mem_singleton] at hv'
        exact hx ⟨_, getD_mem_edges (G := G) (j := e'' - G.n) (by wr_omega), by
          rcases hv' with h | h <;> [left; right] <;> exact h.symm⟩
  · have hj : e - G.n < G.m := by wr_omega
    have hp := getD_mem_edges hj
    have hval := hG _ hp
    simp only [starBdList, hen, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    have hinc := ofGraphNat_inc_ge (G := G) (Nat.not_lt.mp hen)
    constructor
    · intro hv
      have hvn : v < G.n := by rcases hv with rfl | rfl <;> wr_omega
      refine ⟨⟨e, mem_singleton_self _, heE, ?_⟩, ⟨v, by simp [HGraph.ofGraphNat]; wr_omega,
        by rw [mem_singleton]; wr_omega, by rw [ofGraphNat_inc_lt hvn]; exact mem_singleton_self _⟩⟩
      rw [hinc, mem_insert, mem_singleton]
      exact hv
    · rintro ⟨⟨e', he', -, hv⟩, -⟩
      rw [mem_singleton] at he'
      subst he'
      rw [hinc, mem_insert, mem_singleton] at hv
      exact hv

lemma starBdList_lt {G : Graph} (hG : G.IsValid) {e : ℕ} (he : e < G.n + G.m) :
    ∀ v ∈ starBdList G e, v < G.n := by
  intro v hv
  unfold starBdList at hv
  split_ifs at hv with h1 h2
  · rw [List.mem_singleton] at hv; wr_omega
  · simp at hv
  · have hval := hG _ (getD_mem_edges (G := G) (j := e - G.n) (by wr_omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hval.1
    · exact hval.2

lemma starBdList_nodup {G : Graph} (hG : G.IsSimple) {e : ℕ} (he : e < G.n + G.m) :
    (starBdList G e).Nodup := by
  unfold starBdList
  split_ifs with h1 h2
  · exact List.nodup_singleton _
  · exact List.nodup_nil
  · have hne := hG.2.1 _ (getD_mem_edges (G := G) (j := e - G.n) (by wr_omega))
    rw [List.nodup_cons, List.mem_singleton]
    exact ⟨hne, List.nodup_singleton _⟩

lemma starBdList_length_le (G : Graph) (e : ℕ) : (starBdList G e).length ≤ 2 := by
  unfold starBdList
  split_ifs <;> simp

/-! ## A star is a tree -/

/-- A graph in which every edge joins a center `c` to another node is a tree. -/
private lemma isTree_of_star {V : Type*} {T : SimpleGraph V} (c : V)
    (hadj : ∀ x y, T.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (x ≠ c ∧ y = c)) : T.IsTree := by
  have hreach : ∀ x, T.Reachable x c := fun x => by
    by_cases hx : x = c
    · rw [hx]
    · exact ((hadj x c).mpr (Or.inr ⟨hx, rfl⟩)).reachable
  refine ⟨{ preconnected := fun x y => (hreach x).trans (hreach y).symm, nonempty := ⟨c⟩ }, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.isBridge_iff]
  -- An end `ℓ ≠ c` of the edge has no other neighbour, so it is cut off once the edge is gone.
  have key : ∀ ℓ y, ℓ ≠ c → T.Adj ℓ y → s(ℓ, y) = s(v, w) → ∀ z, ℓ ≠ z →
      ¬ (T.deleteEdges {s(v, w)}).Reachable ℓ z := by
    intro ℓ y hℓ hℓy hs z hz ⟨p⟩
    cases p with
    | nil => exact hz rfl
    | @cons _ y' _ h _ =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
      have hc : ∀ u, T.Adj ℓ u → u = c := fun u hu => by
        rcases (hadj ℓ u).mp hu with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hℓ
        · exact h
      apply h.2
      rw [hc y' h.1, ← hc y hℓy]
      exact hs
  rcases (hadj v w).mp hvw with ⟨-, hw⟩ | ⟨hv, -⟩
  · exact fun hr => key w v hw hvw.symm Sym2.eq_swap v hvw.ne.symm hr.symm
  · exact key v w hv hvw rfl w hvw.ne

/-! ## The values the program writes -/

/-- The values that the star program writes into the store, for `N = |V(G)| + |E(G)|`
hyperedges: node `0` is the center, node `e + 1` is the leaf of hyperedge `e`, tree edge `e + 1`
joins them with half-edge `2(e + 1)` at the center, and arena edge `e` holds `bd({e})`. -/
structure StarFacts (G : Graph) (S : SBDState) : Prop where
  sv : S.StructValid
  nodeNext : S.nodeNext = G.n + G.m + 1
  teNext : S.teNext = G.n + G.m + 1
  root : S.root = 0
  vNext : S.vNext = G.n
  nActive : ∀ x < S.capN, S.nActive.getD x 0 = if x ≤ G.n + G.m then 1 else 0
  nIsLeaf0 : S.nIsLeaf.getD 0 0 = 0
  nIsLeaf : ∀ e < G.n + G.m, S.nIsLeaf.getD (e + 1) 0 = 1
  nLeafEdge : ∀ e < G.n + G.m, S.nLeafEdge.getD (e + 1) 0 = e
  nDeg0 : S.nDeg.getD 0 0 = G.n + G.m
  nDeg : ∀ e < G.n + G.m, S.nDeg.getD (e + 1) 0 = 1
  nSize0 : S.nSize.getD 0 0 = G.n + G.m + ∑ e ∈ range (G.n + G.m), (starBdList G e).length
  nPar0 : S.nParEdge.getD 0 0 = 0
  nPar : ∀ e < G.n + G.m, S.nParEdge.getD (e + 1) 0 = e + 1
  teActive : ∀ e < G.n + G.m, S.teActive.getD (e + 1) 0 = 1
  hNode0 : ∀ e < G.n + G.m, S.hNode.getD (2 * (e + 1)) 0 = 0
  hNode1 : ∀ e < G.n + G.m, S.hNode.getD (2 * (e + 1) + 1) 0 = e + 1
  hOpp0 : ∀ e < G.n + G.m, S.hOpp.getD (2 * (e + 1)) 0 = 2 * (e + 1) + 1
  hOpp1 : ∀ e < G.n + G.m, S.hOpp.getD (2 * (e + 1) + 1) 0 = 2 * (e + 1)
  hEdge0 : ∀ e < G.n + G.m, S.hEdge.getD (2 * (e + 1)) 0 = e + 1
  hEdge1 : ∀ e < G.n + G.m, S.hEdge.getD (2 * (e + 1) + 1) 0 = e + 1
  dll0 : ValidDLL (S.nEdgeHead.getD 0 0) S.hPrev S.hNext (2 * S.teNext) (S.nodeHalfEdges 0)
  mem0 : ∀ h, h ∈ S.nodeHalfEdges 0 ↔ ∃ e < G.n + G.m, h = 2 * (e + 1)
  dllL : ∀ e < G.n + G.m,
    ValidDLL (S.nEdgeHead.getD (e + 1) 0) S.hPrev S.hNext (2 * S.teNext) (S.nodeHalfEdges (e + 1))
  memL : ∀ e < G.n + G.m, S.nodeHalfEdges (e + 1) = [2 * (e + 1) + 1]
  adh : ∀ e < G.n + G.m,
    ValidSLL (S.teAdhHead.getD (e + 1) 0) S.aNext S.adhNext (S.teAdhSlots (e + 1)) ∧
    (S.teAdhSlots (e + 1)).length = S.teAdhLen.getD (e + 1) 0 ∧
    ((S.teAdhSlots (e + 1)).map (fun a => S.aVert.getD a 0)).Nodup ∧
    ((S.teAdhSlots (e + 1)).map (fun a => S.aVert.getD a 0)).toFinset = (starBdList G e).toFinset ∧
    ∀ a ∈ S.teAdhSlots (e + 1), S.aVert.getD a 0 < S.capVG
  adhLen : ∀ e < G.n + G.m, S.teAdhLen.getD (e + 1) 0 = (starBdList G e).length
  hgEdges : S.hg.toHGraph.edges = range (G.n + G.m)
  hgInc : ∀ e < G.n + G.m, S.hg.toHGraph.inc e = (starBdList G e).toFinset
  hTorsoE : ∀ e < G.n + G.m, S.hTorsoE.getD (2 * (e + 1)) 0 = e
  eToH : ∀ e < G.n + G.m, S.eToH.getD e 0 = 2 * (e + 1)
  vGlob : ∀ v < G.n, S.vGlob.getD v 0 = v
  capVG : G.n ≤ S.capVG

namespace StarFacts

variable {G : Graph} {S : SBDState}

private lemma active_le (hS : StarFacts G S) (x : S.ActiveNode) : x.1 ≤ G.n + G.m := by
  have h := hS.nActive x.1 x.2.1
  rw [x.2.2] at h
  split_ifs at h with hx
  · exact hx

lemma active_of_le (hS : StarFacts G S) {x : ℕ} (hx : x ≤ G.n + G.m) :
    x < S.capN ∧ S.nActive.getD x 0 = 1 := by
  have hlt : x < S.capN := by have := hS.sv.nodeNext_le; rw [hS.nodeNext] at this; wr_omega
  refine ⟨hlt, ?_⟩
  rw [hS.nActive x hlt, ite_eq_left hx]

lemma center_lt (hS : StarFacts G S) : 0 < S.capN := (hS.active_of_le (Nat.zero_le _)).1

lemma center_act (hS : StarFacts G S) : S.nActive.getD 0 0 = 1 :=
  (hS.active_of_le (Nat.zero_le _)).2

/-- The center node. -/
@[expose] def center (hS : StarFacts G S) : S.ActiveNode := ⟨0, hS.center_lt, hS.center_act⟩

/-- The leaf node of hyperedge `e`. -/
@[expose] def leaf (hS : StarFacts G S) {e : ℕ} (he : e < G.n + G.m) : S.ActiveNode :=
  ⟨e + 1, (hS.active_of_le (by wr_omega)).1, (hS.active_of_le (by wr_omega)).2⟩

private lemma isActiveTE_iff (hS : StarFacts G S) {te : ℕ} : S.isActiveTE te ↔ 1 ≤ te ∧ te ≤ G.n + G.m := by
  constructor
  · rintro ⟨h1, h2, -⟩
    rw [hS.teNext] at h2
    wr_omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by rw [hS.teNext]; wr_omega, ?_⟩
    have := hS.teActive (te - 1) (by wr_omega)
    rwa [Nat.sub_add_cancel h1] at this

/-- Two active nodes are adjacent when one of them is the center and the other is not. -/
lemma adj_iff (hS : StarFacts G S) (x y : S.ActiveNode) :
    S.activeTree.Adj x y ↔ (x.1 = 0 ∧ y.1 ≠ 0) ∨ (x.1 ≠ 0 ∧ y.1 = 0) := by
  have hx := hS.active_le x
  have hy := hS.active_le y
  change S.activeAdj x y ↔ _
  constructor
  · rintro ⟨hne, te, hte, h⟩
    obtain ⟨h1, h2⟩ := hS.isActiveTE_iff.mp hte
    have e0 := hS.hNode0 (te - 1) (by wr_omega)
    have e1 := hS.hNode1 (te - 1) (by wr_omega)
    rw [Nat.sub_add_cancel h1] at e0 e1
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; wr_omega
    · right; wr_omega
  · intro h
    refine ⟨fun hxy => by rw [hxy] at h; wr_omega, ?_⟩
    rcases h with ⟨h0, hne⟩ | ⟨hne, h0⟩
    · refine ⟨y.1, hS.isActiveTE_iff.mpr ⟨by wr_omega, hy⟩, Or.inl ⟨?_, ?_⟩⟩
      · have := hS.hNode0 (y.1 - 1) (by wr_omega)
        rw [Nat.sub_add_cancel (by wr_omega)] at this
        rw [this, h0]
      · have := hS.hNode1 (y.1 - 1) (by wr_omega)
        rwa [Nat.sub_add_cancel (by wr_omega)] at this
    · refine ⟨x.1, hS.isActiveTE_iff.mpr ⟨by wr_omega, hx⟩, Or.inr ⟨?_, ?_⟩⟩
      · have := hS.hNode0 (x.1 - 1) (by wr_omega)
        rw [Nat.sub_add_cancel (by wr_omega)] at this
        rw [this, h0]
      · have := hS.hNode1 (x.1 - 1) (by wr_omega)
        rwa [Nat.sub_add_cancel (by wr_omega)] at this

lemma isTree (hS : StarFacts G S) : S.activeTree.IsTree := by
  refine isTree_of_star hS.center fun x y => ?_
  rw [hS.adj_iff]
  have hc : ∀ z : S.ActiveNode, z = hS.center ↔ z.1 = 0 := fun z =>
    ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  rw [hc, hc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, fun h => h2 ((hc y).mp h)⟩
    · exact Or.inr ⟨fun h => h1 ((hc x).mp h), h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, fun h => h2 ((hc y).mpr h)⟩
    · exact Or.inr ⟨fun h => h1 ((hc x).mpr h), h2⟩

private lemma degree_leaf (hS : StarFacts G S) (x : S.ActiveNode) (hx : x.1 ≠ 0) :
    S.activeTree.degree x ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card (s := S.activeTree.neighborFinset x) (t := {hS.center}) ?_).trans
    (by rw [card_singleton])
  intro y hy
  rw [SimpleGraph.mem_neighborFinset, hS.adj_iff] at hy
  rw [mem_singleton]
  exact Subtype.ext (by rcases hy with h | h <;> [wr_omega; exact h.2])

private lemma three_le_degree_center (hS : StarFacts G S) (hN : 3 ≤ G.n + G.m) :
    3 ≤ S.activeTree.degree hS.center := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : ({hS.leaf (e := 0) (by wr_omega), hS.leaf (e := 1) (by wr_omega),
      hS.leaf (e := 2) (by wr_omega)} : Finset S.ActiveNode) ⊆ S.activeTree.neighborFinset hS.center := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, hS.adj_iff]
    simp only [mem_insert, mem_singleton] at hy
    left
    refine ⟨rfl, ?_⟩
    rcases hy with rfl | rfl | rfl <;> simp [leaf]
  refine le_trans ?_ (card_le_card h1)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [leaf]
  · simp [leaf]

private lemma degree_le_one_iff (hS : StarFacts G S) (hN : 3 ≤ G.n + G.m) (x : S.ActiveNode) :
    S.activeTree.degree x ≤ 1 ↔ x.1 ≠ 0 := by
  constructor
  · intro h hx
    have : x = hS.center := Subtype.ext hx
    have := hS.three_le_degree_center hN
    subst_vars
    wr_omega
  · exact hS.degree_leaf x

private lemma two_le_degree_iff (hS : StarFacts G S) (hN : 3 ≤ G.n + G.m) (x : S.ActiveNode) :
    2 ≤ S.activeTree.degree x ↔ x.1 = 0 := by
  have := hS.degree_le_one_iff hN x
  constructor
  · intro h
    by_contra hx
    have := this.mpr hx
    wr_omega
  · intro hx
    have : x = hS.center := Subtype.ext hx
    subst this
    have := hS.three_le_degree_center hN
    wr_omega

private lemma nodeHalfEdges_toFinset (hS : StarFacts G S) :
    (S.nodeHalfEdges 0).toFinset = (range (G.n + G.m)).image (fun e => 2 * (e + 1)) := by
  ext h
  rw [List.mem_toFinset, hS.mem0, mem_image]
  simp only [mem_range]
  exact ⟨fun ⟨e, he, h'⟩ => ⟨e, he, h'.symm⟩, fun ⟨e, he, h'⟩ => ⟨e, he, h'.symm⟩⟩

private lemma length_nodeHalfEdges (hS : StarFacts G S) : (S.nodeHalfEdges 0).length = G.n + G.m := by
  rw [← List.toFinset_card_of_nodup hS.dll0.nodup, hS.nodeHalfEdges_toFinset,
    card_image_of_injective _ (fun a b (h : 2 * (a + 1) = 2 * (b + 1)) => by wr_omega), card_range]

private lemma isActiveH_iff (hS : StarFacts G S) (h : ℕ) :
    S.isActiveH h ↔ ∃ e < G.n + G.m, h = 2 * (e + 1) ∨ h = 2 * (e + 1) + 1 := by
  constructor
  · rintro ⟨hte, hh⟩
    obtain ⟨h1, h2⟩ := hS.isActiveTE_iff.mp hte
    refine ⟨S.hEdge.getD h 0 - 1, by wr_omega, ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact hh
  · rintro ⟨e, he, rfl | rfl⟩
    · refine ⟨?_, Or.inl ?_⟩
      · rw [hS.hEdge0 e he]; exact hS.isActiveTE_iff.mpr ⟨by wr_omega, by wr_omega⟩
      · rw [hS.hEdge0 e he]
    · refine ⟨?_, Or.inr ?_⟩
      · rw [hS.hEdge1 e he]; exact hS.isActiveTE_iff.mpr ⟨by wr_omega, by wr_omega⟩
      · rw [hS.hEdge1 e he]

private lemma sum_adhLen (hS : StarFacts G S) :
    ((S.nodeHalfEdges 0).map (fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0)).sum =
      ∑ e ∈ range (G.n + G.m), (starBdList G e).length := by
  rw [← List.sum_toFinset _ hS.dll0.nodup, hS.nodeHalfEdges_toFinset,
    sum_image (fun a _ b _ (h : 2 * (a + 1) = 2 * (b + 1)) => by wr_omega)]
  refine sum_congr rfl fun e he => ?_
  rw [mem_range] at he
  rw [hS.hEdge0 e he, hS.adhLen e he]

private lemma mem_torsoEdgeSet0 (hS : StarFacts G S) {e : ℕ} : e ∈ S.torsoEdgeSet 0 ↔ e < G.n + G.m := by
  simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨e', he', rfl⟩ := (hS.mem0 h).mp hh
    rw [hS.hTorsoE e' he']
    exact he'
  · intro he
    exact ⟨2 * (e + 1), (hS.mem0 _).mpr ⟨e, he, rfl⟩, hS.hTorsoE e he⟩

/-- **The star is valid.** -/
theorem valid (hS : StarFacts G S) (hG : G.IsValid) (hN : 3 ≤ G.n + G.m) :
    S.Valid (HGraph.ofGraphNat G) := by
  classical
  have hedges : (HGraph.ofGraphNat G).edges = range (G.n + G.m) := rfl
  have hle : ∀ x : S.ActiveNode, x.1 ≠ 0 → ∃ e < G.n + G.m, x.1 = e + 1 := fun x hx =>
    ⟨x.1 - 1, by have := hS.active_le x; wr_omega, by wr_omega⟩
  have hr1 : S.root < S.capN := by rw [hS.root]; exact hS.center_lt
  have hr2 : S.nActive.getD S.root 0 = 1 := by rw [hS.root]; exact hS.center_act
  have hroot : (⟨S.root, hr1, hr2⟩ : S.ActiveNode) = hS.center := Subtype.ext hS.root
  exact
  { hS.sv with
    root_lt := by rw [hS.root, hS.nodeNext]; wr_omega
    root_active := hr2
    active_lt := fun t ht hact => by
      rw [hS.nActive t ht] at hact
      split_ifs at hact with h
      · rw [hS.nodeNext]; wr_omega
    active_bin := fun t ht => by
      rw [hS.nActive t ht]
      split_ifs <;> simp
    te_valid := by
      intro te hte
      obtain ⟨h1, h2⟩ := hS.isActiveTE_iff.mp hte
      obtain ⟨e, rfl⟩ : ∃ e, te = e + 1 := ⟨te - 1, by wr_omega⟩
      have he : e < G.n + G.m := by wr_omega
      dsimp only
      rw [hS.hNode0 e he, hS.hNode1 e he, hS.hOpp0 e he, hS.hOpp1 e he, hS.hEdge0 e he,
        hS.hEdge1 e he, hS.nodeNext]
      exact ⟨by wr_omega, (hS.active_of_le (Nat.zero_le _)).2, by wr_omega,
        (hS.active_of_le (by wr_omega)).2, by wr_omega, rfl, rfl, rfl, rfl⟩
    node_dll := by
      intro t ht hact
      have htN : t ≤ G.n + G.m := by
        rw [hS.nActive t ht] at hact
        split_ifs at hact with h
        · exact h
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · refine ⟨hS.dll0, by rw [hS.length_nodeHalfEdges, hS.nDeg0], fun h => ?_, ?_⟩
        · rw [hS.mem0, hS.isActiveH_iff]
          constructor
          · rintro ⟨e, he, rfl⟩
            exact ⟨⟨e, he, Or.inl rfl⟩, hS.hNode0 e he⟩
          · rintro ⟨⟨e, he, rfl | rfl⟩, hn⟩
            · exact ⟨e, he, rfl⟩
            · rw [hS.hNode1 e he] at hn; wr_omega
        · intro h₁ hh₁ h₂ hh₂ heq
          obtain ⟨e₁, he₁, rfl⟩ := (hS.mem0 _).mp hh₁
          obtain ⟨e₂, he₂, rfl⟩ := (hS.mem0 _).mp hh₂
          rw [hS.hOpp0 e₁ he₁, hS.hOpp0 e₂ he₂, hS.hNode1 e₁ he₁, hS.hNode1 e₂ he₂] at heq
          wr_omega
      · obtain ⟨e, rfl⟩ : ∃ e, t = e + 1 := ⟨t - 1, by wr_omega⟩
        have he : e < G.n + G.m := by wr_omega
        refine ⟨hS.dllL e he, by rw [hS.memL e he, hS.nDeg e he]; rfl, fun h => ?_, ?_⟩
        · rw [hS.memL e he, List.mem_singleton, hS.isActiveH_iff]
          constructor
          · rintro rfl
            exact ⟨⟨e, he, Or.inr rfl⟩, hS.hNode1 e he⟩
          · rintro ⟨⟨e', he', rfl | rfl⟩, hn⟩
            · rw [hS.hNode0 e' he'] at hn; wr_omega
            · rw [hS.hNode1 e' he'] at hn
              rw [show e' = e by wr_omega]
        · intro h₁ hh₁ h₂ hh₂ _
          rw [hS.memL e he, List.mem_singleton] at hh₁ hh₂
          rw [hh₁, hh₂]
    isTree := hS.isTree
    leaf_flag := fun x => by
      by_cases hx : x.1 = 0
      · have h1 : S.nIsLeaf.getD x.1 0 = 0 := by rw [hx]; exact hS.nIsLeaf0
        rw [h1, hS.degree_le_one_iff hN]
        exact ⟨by simp [hx], Or.inl rfl⟩
      · obtain ⟨e, he, hxe⟩ := hle x hx
        have h1 : S.nIsLeaf.getD x.1 0 = 1 := by rw [hxe]; exact hS.nIsLeaf e he
        rw [h1, hS.degree_le_one_iff hN]
        exact ⟨by simp [hx], Or.inr rfl⟩
    supercubic := fun x => by
      by_cases hx : x.1 = 0
      · right
        have : x = hS.center := Subtype.ext hx
        rw [this]
        exact hS.three_le_degree_center hN
      · exact Or.inl (hS.degree_leaf x hx)
    leaf_mem := fun x hx => by
      obtain ⟨e, he, hxe⟩ := hle x ((hS.degree_le_one_iff hN x).mp hx)
      rw [hxe, hS.nLeafEdge e he, hedges]
      exact mem_range.mpr he
    leaf_inj := fun x y hx hy hxy => by
      obtain ⟨e, he, hxe⟩ := hle x ((hS.degree_le_one_iff hN x).mp hx)
      obtain ⟨e', he', hye⟩ := hle y ((hS.degree_le_one_iff hN y).mp hy)
      rw [hxe, hye, hS.nLeafEdge e he, hS.nLeafEdge e' he'] at hxy
      exact Subtype.ext (by rw [hxe, hye, hxy])
    leaf_surj := fun e he => by
      rw [hedges, mem_range] at he
      exact ⟨hS.leaf he, hS.degree_leaf _ (by simp [leaf]), hS.nLeafEdge e he⟩
    par_root := by rw [hS.root]; exact hS.nPar0
    par_nonroot := by
      intro x hx
      rw [hS.root] at hx
      obtain ⟨e, he, hxe⟩ := hle x hx
      dsimp only
      have hte : S.nParEdge.getD x.1 0 = e + 1 := by rw [hxe]; exact hS.nPar e he
      rw [hte]
      have hadj : S.activeTree.Adj x hS.center := (hS.adj_iff _ _).mpr (Or.inr ⟨hx, rfl⟩)
      refine ⟨hS.isActiveTE_iff.mpr ⟨by wr_omega, by wr_omega⟩, hS.center, hadj,
        Or.inr ⟨hS.hNode0 e he, by rw [hS.hNode1 e he, hxe]⟩, ?_⟩
      rw [hroot]
      exact adj_mem_treeBranch hS.isTree hadj
    adh_sll := by
      intro te hte
      obtain ⟨h1, h2⟩ := hS.isActiveTE_iff.mp hte
      obtain ⟨e, rfl⟩ : ∃ e, te = e + 1 := ⟨te - 1, by wr_omega⟩
      obtain ⟨a1, a2, a3, -, a5⟩ := hS.adh e (by wr_omega)
      exact ⟨a1, a2, a3, a5⟩
    arena_edge_of_half := by
      intro x hx h hh
      have hx0 := (hS.two_le_degree_iff hN x).mp hx
      rw [hx0] at hh
      obtain ⟨e, he, rfl⟩ := (hS.mem0 _).mp hh
      dsimp only
      rw [hS.hTorsoE e he, hS.eToH e he, hS.hEdge0 e he, hS.hgEdges, hS.hgInc e he,
        (hS.adh e he).2.2.2.1]
      refine ⟨mem_range.mpr he, rfl, ?_⟩
      ext v
      rw [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hS.vGlob u (starBdList_lt hG he u (List.mem_toFinset.mp hu))]
        exact hu
      · intro hv
        exact ⟨v, hv, hS.vGlob v (starBdList_lt hG he v (List.mem_toFinset.mp hv))⟩
    arena_edges_cover := by
      intro e he
      rw [hS.hgEdges, mem_range] at he
      refine ⟨hS.center, (hS.two_le_degree_iff hN _).mpr rfl, ?_, ?_⟩
      · rw [hS.eToH e he]
        exact (hS.mem0 _).mpr ⟨e, he, rfl⟩
      · rw [hS.eToH e he, hS.hTorsoE e he]
    arena_verts_lt := by
      intro e he lv hlv
      rw [hS.hgEdges, mem_range] at he
      rw [hS.hgInc e he, List.mem_toFinset] at hlv
      have := starBdList_lt hG he lv hlv
      rw [hS.vNext, hS.vGlob lv this]
      exact ⟨this, lt_of_lt_of_le this hS.capVG⟩
    arena_verts_disj := by
      intro x y hxy hx hy
      exact absurd (Subtype.ext (((hS.two_le_degree_iff hN x).mp hx).trans
        ((hS.two_le_degree_iff hN y).mp hy).symm)) hxy
    arena_vGlob_inj := by
      intro x hx lv₁ h₁ lv₂ h₂ heq
      have hx0 := (hS.two_le_degree_iff hN x).mp hx
      have hlt : ∀ lv ∈ S.torsoVertSet x.1, lv < G.n := by
        intro lv hlv
        rw [hx0, SBDState.torsoVertSet, HGraph.mem_edgeVerts] at hlv
        obtain ⟨e, he, hlv⟩ := hlv
        have he' := hS.mem_torsoEdgeSet0.mp he
        rw [hS.hgInc e he', List.mem_toFinset] at hlv
        exact starBdList_lt hG he' lv hlv
      rw [hS.vGlob lv₁ (hlt lv₁ h₁), hS.vGlob lv₂ (hlt lv₂ h₂)] at heq
      exact heq
    node_size_eq := by
      intro x hx
      rw [(hS.two_le_degree_iff hN x).mp hx, hS.nSize0, hS.nDeg0, hS.sum_adhLen] }

private lemma leafVal_eq {H : HGraph ℕ ℕ} (hV : S.Valid H) (x : S.ActiveNode)
    (hx : S.activeTree.degree x ≤ 1) : hV.toSBD.leafVal x hx = S.nLeafEdge.getD x.1 0 := rfl

/-- **The star has correct adhesions.** -/
theorem validAdh (hS : StarFacts G S) (hG : G.IsValid) (hN : 3 ≤ G.n + G.m) :
    S.ValidAdh (HGraph.ofGraphNat G) := by
  refine ⟨hS.valid hG hN, fun te hte => ?_⟩
  obtain ⟨h1, h2⟩ := hS.isActiveTE_iff.mp hte
  obtain ⟨e, rfl⟩ : ∃ e, te = e + 1 := ⟨te - 1, by wr_omega⟩
  have he : e < G.n + G.m := by wr_omega
  dsimp only
  suffices key : ∀ u v : S.ActiveNode, u.1 = 0 → v.1 = e + 1 →
      ((S.teAdhSlots (e + 1)).map (fun a => S.aVert.getD a 0)).toFinset =
        (hS.valid hG hN).toSBD.adh u v from key _ _ (hS.hNode0 e he) (hS.hNode1 e he)
  intro u v hu hv
  wr_set hV := hS.valid hG hN
  have hadj : S.activeTree.Adj v u := (hS.adj_iff _ _).mpr (Or.inr ⟨by wr_omega, hu⟩)
  have hvdeg : S.activeTree.degree v ≤ 1 := hS.degree_leaf v (by wr_omega)
  have h1 : hV.toSBD.adh u v = hV.toSBD.adh v u := hV.toSBD.adh_symm hadj
  have h2 : hV.toSBD.adh v u = (HGraph.ofGraphNat G).bd {e} := by
    unfold SuperbranchDecomp.adh
    rw [hV.toSBD.edgeSide_leaf hvdeg hadj, leafVal_eq, hv, hS.nLeafEdge e he]
  exact (hS.adh e he).2.2.2.1.trans ((starBdList_toFinset hG he).trans (h2.symm.trans h1.symm))

/-- **The star gives the invariant of the split loop before the first split**, with the identity
as the table of arena edges. -/
theorem starTreeInv (hS : StarFacts G S) (hG : G.IsValid) (hN : 3 ≤ G.n + G.m) (X : LeafCtx)
    (hXN : X.N = G.n + G.m) (z c : Fin X.D.k) {j : ℕ} (hj : X.D.k ≤ j) (lab : ℕ → Fin X.D.k) :
    StarTreeInv G X z c j 0 S (List.range (X.N + X.D.k)) lab where
  vA := hS.validAdh hG hN
  len := List.length_range
  cN_lt := hS.center_lt
  cN_act := hS.center_act
  cN_int := hS.nIsLeaf0
  top := by
    intro hV ht i hi
    obtain ⟨e, he, rfl⟩ := (X.isTop_init hj).mp hi
    rw [hXN] at he
    have hge : (List.range (X.N + X.D.k)).getD (X.enc (.inl e)) 0 = e := by
      simp only [LeafCtx.enc]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; wr_omega), List.getElem_range]
    rw [hge]
    have heT : e ∈ S.torsoEdgeSet 0 := hS.mem_torsoEdgeSet0.mpr he
    refine ⟨heT, ?_⟩
    have hnbr : arenaEdgeNbr hV ⟨0, hS.center_lt, hS.center_act⟩ ht e = hS.leaf he := by
      apply Subtype.ext
      rw [arenaEdgeNbr_val hV ht heT, hS.eToH e he, hS.hOpp0 e he, hS.hNode1 e he]
      rfl
    rw [hnbr]
    have hadj : S.activeTree.Adj (hS.leaf he) ⟨0, hS.center_lt, hS.center_act⟩ :=
      (hS.adj_iff _ _).mpr (Or.inr ⟨by simp [leaf], rfl⟩)
    rw [hV.toSBD.edgeSide_leaf (hS.degree_leaf _ (by simp [leaf])) hadj, leafVal_eq,
      show (hS.leaf he).1 = e + 1 from rfl, hS.nLeafEdge e he]
    rfl
  edges := by
    intro hV x y hxy
    rcases (hS.adj_iff x y).mp hxy with ⟨-, hy⟩ | ⟨hx, -⟩
    · exact Or.inr (Or.inl (hS.degree_leaf y hy))
    · exact Or.inl (hS.degree_leaf x hx)
  nodes := by
    intro hV t ht htc
    exact absurd ((hS.two_le_degree_iff hN t).mp ht) htc

end StarFacts

end MinorDecomp
