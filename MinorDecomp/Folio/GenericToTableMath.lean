module

public import MinorDecomp.Folio.GenericFolioSpec
public import MinorDecomp.Folio.TableOpsMath
public import MinorDecomp.Folio.Contract
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridge from `IsGenericFolioOutput` to `IsFolioTable`

Bridges the flat output `out` of `[KPS, Lemma 8.1]` (`genericFolioSpec`,
`MinorDecomp/Folio/GenericFolioSpec.lean`) to the deduplicated detail-`d` folio table
`IsFolioTable G X hnd d entries` (`MinorDecomp/Folio/Contract.lean`):

1. **`isTree_of_isBranchTree`**: `IsBranchTree G V es` (`GenericFolio.lean`) implies
   `((branchTreeGraph G es).induce (V : Set ℕ)).IsTree` (`Contract.lean`).
2. **`reconstructRowFromWitness`**: given `(G, X)` and a chunk `(brVerts, jEdges)` from
   `IsEncodedRowTreeModel G spec names hbij hinj words`, reconstructs the exact `ConcreteRow` on
   `X` (`labels[u]` = positions `p < X.length` with `X[p] ∈ brVerts[u]`, `edges[j]` = ordered
   branch-index pair of the endpoints of `G.edges[jEdges[j]]`) such that `R.IsValid X.length`,
   `R.detail ≤ δ`, `W.IsValid G X R`, and `RowIso (R.toRow X hnd hR) (spec.toRow names hbij hinj)`.
3. **`isFolioTable_of_genericDedup`**: scanning all reconstructed `(R_i, W_i)` chunks of an
   `IsGenericFolioOutput G X.toFinset δ out` and keeping one representative per `rowIsoCheck`
   equivalence class produces a valid, deduplicated, complete `IsFolioTable G X hnd δ entries`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: `IsBranchTree` implies `branchTreeGraph` is a tree -/

theorem edgeListAdj_eq_branchTreeGraph (G : Graph) (es : List ℕ) :
    edgeListAdj G es = branchTreeGraph G es := by
  ext u v
  simp only [edgeListAdj, branchTreeGraph]
  constructor
  · rintro ⟨hne, j, hje, hj, hjoin⟩
    refine ⟨hne, j, hje, hj, ?_⟩
    rwa [List.getD_eq_getElem _ _ hj]
  · rintro ⟨hne, j, hje, hj, hjoin⟩
    refine ⟨hne, j, hje, hj, ?_⟩
    rwa [List.getD_eq_getElem _ _ hj] at hjoin

/-- Every `IsBranchTree G V es` yields a tree in `branchTreeGraph G es` induced on `V`. -/
theorem isTree_of_isBranchTree {G : Graph} {V : Finset ℕ} {es : List ℕ}
    (hbt : IsBranchTree G V es) :
    ((branchTreeGraph G es).induce (V : Set ℕ)).IsTree := by
  classical
  obtain ⟨_, _, hes_nd, hes_len, hes_spec, hconn⟩ := hbt
  rw [edgeListAdj_eq_branchTreeGraph] at hconn
  wr_set H := (branchTreeGraph G es).induce (V : Set ℕ)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hge : Nat.card (V : Set ℕ) ≤ Nat.card H.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  have hVcard : Nat.card (V : Set ℕ) = V.card := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe V
  let mapEdge : ℕ → Option (Sym2 (V : Set ℕ)) := fun j =>
    if h : j ∈ es then
      let hs := hes_spec j h
      some s(⟨(G.edge ⟨j, hs.1⟩).1, hs.2.1⟩, ⟨(G.edge ⟨j, hs.1⟩).2, hs.2.2.1⟩)
    else none
  have hsurj : ∀ e ∈ H.edgeFinset, ∃ j ∈ es.toFinset, mapEdge j = some e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨hne, j, hje, hj, hjoin⟩ := he
      refine ⟨j, List.mem_toFinset.mpr hje, ?_⟩
      simp only [mapEdge, hje, ↓reduceDIte, Option.some.injEq]
      have hjoin' : Joins (G.edge ⟨j, hj⟩) a.1 b.1 := by
        rw [List.getD_eq_getElem _ _ hj] at hjoin; exact hjoin
      rcases hjoin' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sym2.eq_iff]; exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · rw [Sym2.eq_iff]; exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hsub : H.edgeFinset ⊆ es.toFinset.biUnion fun j => (mapEdge j).toFinset := by
    intro e he
    obtain ⟨j, hj, hmj⟩ := hsurj e he
    exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [hmj]⟩
  have hle_es : H.edgeFinset.card ≤ es.length := by
    calc H.edgeFinset.card
        ≤ (es.toFinset.biUnion fun j => (mapEdge j).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ es.toFinset, (mapEdge j).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ es.toFinset, 1 := Finset.sum_le_sum fun j _ => by cases mapEdge j <;> simp
      _ = es.toFinset.card := by simp
      _ = es.length := List.toFinset_card_of_nodup hes_nd
  have hedgeCard : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  wr_omega

/-! ## Section 2: Reconstructing `ConcreteRow` from one encoded `RowTreeModel` chunk -/

/-- Branch index owning vertex `v` in `brVerts` (or `brVerts.length` if none). -/
def branchOwner (brVerts : List (List ℕ)) (v : ℕ) : ℕ :=
  ((List.range brVerts.length).find? fun u => decide (v ∈ brVerts.getD u [])).getD brVerts.length

/-- Reconstruct the `ConcreteRow` on `X` directly from `(G, X, brVerts, jEdges)` of a witness chunk:
- `labels[u]` lists the name positions `X.idxOf v` for `v ∈ brVerts[u] ∩ X` (in branch scan order);
- `edges[j]` is `(min b₁ b₂, max b₁ b₂)` where `b₁, b₂` are the branch owners of `G.edges[jEdges[j]]`. -/
def reconstructRowFromWitness (G : Graph) (X : List ℕ)
    (brVerts : List (List ℕ)) (jEdges : List ℕ) : ConcreteRow where
  graph :=
    { n := brVerts.length
      edges := jEdges.map fun eid =>
        let e := G.edges.getD eid (0, 0)
        let b1 := branchOwner brVerts e.1
        let b2 := branchOwner brVerts e.2
        (min b1 b2, max b1 b2) }
  labels := brVerts.map fun bv =>
    bv.filterMap fun v => if v ∈ X then some (X.idxOf v) else none

/-- Key reconstruction theorem: for any chunk satisfying `IsEncodedRowTreeModel G spec names`,
the reconstructed `ConcreteRow` and `RowWitness` are valid, have detail `≤ δ`, encode to `words`,
and yield a `Row X.toFinset` name-fixing isomorphic (`RowIso`) to `spec.toRow names`! -/
theorem reconstructRow_of_encodedRowTreeModel {G : Graph} {X : List ℕ} (hX_nd : X.Nodup)
    {δ : ℕ} {spec : RowSpec X.toFinset.card δ}
    {names : Fin X.toFinset.card → ℕ} (hbij : ∀ i, names i ∈ X.toFinset)
    (hinj : Function.Injective names) {words : List ℕ}
    (henc : IsEncodedRowTreeModel G spec names hbij hinj words) :
    ∃ (W : RowWitness) (R : ConcreteRow) (hR : R.IsValid X.length),
      words = W.encode ∧
      R = reconstructRowFromWitness G X W.branches W.joinEdges ∧
      R.graph.n = spec.rN ∧
      R.graph.edges = spec.rEdges ∧
      R.detail ≤ δ ∧
      W.IsValid G X R ∧
      Nonempty (RowIso (R.toRow X hX_nd hR) (spec.toRow names hbij hinj)) := by
  obtain ⟨M, brVerts, jEdges, hbr_len, hbr_spec, hje_len, hje_spec, hwords⟩ := henc
  let W : RowWitness := ⟨brVerts, List.ofFn M.treeEdges, jEdges⟩
  let R : ConcreteRow := reconstructRowFromWitness G X brVerts jEdges
  have hRn : R.graph.n = spec.rN := hbr_len
  have hW_enc : words = W.encode := hwords
  have hbrOwner : ∀ (u : ℕ) (hu : u < spec.rN) (v : ℕ),
      v ∈ M.branch ⟨u, hu⟩ → branchOwner brVerts v = u := by
    intro u hu v hv
    have hv_in : v ∈ brVerts.getD u [] := List.mem_toFinset.mp ((hbr_spec ⟨u, hu⟩).2.symm ▸ hv)
    unfold branchOwner
    have hmem_range : u ∈ List.range brVerts.length := List.mem_range.mpr (by wr_omega)
    cases hf : (List.range brVerts.length).find? (fun k => decide (v ∈ brVerts.getD k [])) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf u hmem_range
      exact absurd hv_in (by simpa using hnone)
    | some k =>
      have hk_lt : k < spec.rN := by
        have := List.mem_range.mp (List.mem_of_find?_eq_some hf); wr_omega
      have hk_v : v ∈ brVerts.getD k [] := of_decide_eq_true (by simpa using List.find?_some hf)
      have hk_M : v ∈ M.branch ⟨k, hk_lt⟩ := (hbr_spec ⟨k, hk_lt⟩).2 ▸ List.mem_toFinset.mpr hk_v
      simp only [Option.getD_some]
      by_contra hne
      exact Finset.disjoint_left.mp (M.branch_disjoint ⟨k, hk_lt⟩ ⟨u, hu⟩ (fun h => hne (congrArg Fin.val h))) hk_M hv
  have hR_edges : R.graph.edges = spec.rEdges := by
    apply List.ext_getElem (by simp [R, reconstructRowFromWitness, hje_len])
    intro j hj1 hj2
    simp only [R, reconstructRowFromWitness, List.getElem_map]
    obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hje_spec ⟨j, hj2⟩
    have hlt_e := spec.rEdges_lt (spec.rEdges[j]'hj2) (List.getElem_mem hj2)
    have hget : jEdges[j]'(by wr_omega) = jEdges.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    rw [hget]
    have hGget : G.edges.getD (jEdges.getD j 0) (0, 0) = G.edge ⟨jEdges.getD j 0, hm⟩ :=
      List.getD_eq_getElem _ _ hm
    rw [hGget]
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hbrOwner _ (Nat.lt_trans hlt_e.1 hlt_e.2) a ha, hbrOwner _ hlt_e.2 b hb,
        min_eq_left (Nat.le_of_lt hlt_e.1), max_eq_right (Nat.le_of_lt hlt_e.1)]
    · rw [h1, h2, hbrOwner _ hlt_e.2 b hb, hbrOwner _ (Nat.lt_trans hlt_e.1 hlt_e.2) a ha,
        min_eq_right (Nat.le_of_lt hlt_e.1), max_eq_left (Nat.le_of_lt hlt_e.1)]
  have hR_simple : R.graph.IsSimple := by
    refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
    · rw [hR_edges] at he
      have h := spec.rEdges_lt e he
      exact ⟨by wr_omega, by wr_omega⟩
    · rw [hR_edges] at he
      have h := spec.rEdges_lt e he; wr_omega
    · rw [hR_edges]
      refine List.Nodup.map_on (fun e₁ h₁ e₂ h₂ hEq => ?_) spec.rEdges_nd
      have hlt1 := spec.rEdges_lt e₁ h₁
      have hlt2 := spec.rEdges_lt e₂ h₂
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · wr_omega
  have hlbl_get : ∀ u (hu : u < spec.rN),
      R.labels.getD u [] =
        (brVerts.getD u []).filterMap fun v => if v ∈ X then some (X.idxOf v) else none := by
    intro u hu
    rw [List.getD_eq_getElem _ _ (by simp [R, reconstructRowFromWitness, hbr_len, hu]),
      List.getD_eq_getElem _ _ (by wr_omega)]
    simp [R, reconstructRowFromWitness]
  have hlbl_nodup_lt : ∀ u (hu : u < spec.rN),
      (R.labels.getD u []).Nodup ∧ ∀ i ∈ R.labels.getD u [], i < X.length := by
    intro u hu
    rw [hlbl_get u hu]
    refine ⟨?_, ?_⟩
    · refine List.Nodup.filterMap (fun v₁ v₂ p hp₁ hp₂ => ?_) (hbr_spec ⟨u, hu⟩).1
      split_ifs at hp₁ hp₂ with h1 h2
      · exact injOn_idxOf_toFinset hX_nd (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
          ((Option.some.inj hp₁).trans (Option.some.inj hp₂).symm)
      all_goals contradiction
    · intro i hi
      rw [List.mem_filterMap] at hi
      obtain ⟨v, _, hv⟩ := hi
      split_ifs at hv with hvX
      · simp only [Option.some.injEq] at hv; subst hv
        exact List.idxOf_lt_length_of_mem hvX
  have hlbl_map_eq : ∀ u (hu : u < spec.rN),
      ((R.labels.getD u []).map fun i => X.getD i 0).toFinset = M.branch ⟨u, hu⟩ ∩ X.toFinset := by
    intro u hu
    ext x
    rw [hlbl_get u hu, Finset.mem_inter, ← (hbr_spec ⟨u, hu⟩).2]
    simp only [List.mem_toFinset, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨i, ⟨v, hv_br, hv_if⟩, rfl⟩
      split_ifs at hv_if with hvX
      · simp only [Option.some.injEq] at hv_if; subst hv_if
        rw [getD_idxOf_of_mem hvX]
        exact ⟨hv_br, hvX⟩
    · rintro ⟨hx_br, hxX⟩
      exact ⟨X.idxOf x, ⟨x, hx_br, by simp [hxX]⟩, getD_idxOf_of_mem hxX⟩
  have hR_val : R.IsValid X.length := by
    refine ⟨hR_simple, by simp [R, reconstructRowFromWitness],
      fun u hu => hlbl_nodup_lt u (by wr_omega),
      fun u hu v hv huv => ?_⟩
    have hu' : u < spec.rN := by wr_omega
    have hv' : v < spec.rN := by wr_omega
    rw [Finset.disjoint_left]
    intro i hiu hiv
    have hxi_u : X.getD i 0 ∈ M.branch ⟨u, hu'⟩ := by
      have : X.getD i 0 ∈ M.branch ⟨u, hu'⟩ ∩ X.toFinset := by
        rw [← hlbl_map_eq u hu']; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_toFinset.mp hiu, rfl⟩)
      exact (Finset.mem_inter.mp this).1
    have hxi_v : X.getD i 0 ∈ M.branch ⟨v, hv'⟩ := by
      have : X.getD i 0 ∈ M.branch ⟨v, hv'⟩ ∩ X.toFinset := by
        rw [← hlbl_map_eq v hv']; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_toFinset.mp hiv, rfl⟩)
      exact (Finset.mem_inter.mp this).1
    exact Finset.disjoint_left.mp (M.branch_disjoint ⟨u, hu'⟩ ⟨v, hv'⟩ (fun h => huv (congrArg Fin.val h))) hxi_u hxi_v
  have hiso : RowIso (R.toRow X hX_nd hR_val) (spec.toRow names hbij hinj) :=
    { toGraphIso :=
        { toEquiv :=
            { toFun := fun u => ⟨u.1, by change u.1 < spec.rN; have := u.2; change u.1 < R.graph.n at this; wr_omega⟩
              invFun := fun u => ⟨u.1, by change u.1 < R.graph.n; have := u.2; change u.1 < spec.rN at this; wr_omega⟩
              left_inv := fun _ => Fin.ext rfl
              right_inv := fun _ => Fin.ext rfl }
          map_rel_iff' := fun {u v} => by
            change (min u.1 v.1, max u.1 v.1) ∈ spec.rEdges ↔ R.graph.adj.Adj u.1 v.1
            simp only [Graph.adj, hR_edges]
            constructor
            · intro hmem
              have hlt := spec.rEdges_lt _ hmem
              refine ⟨by wr_omega, (min u.1 v.1, max u.1 v.1), hmem, ?_⟩
              by_cases hle : u.1 ≤ v.1
              · exact Or.inl ⟨min_eq_left hle, max_eq_right hle⟩
              · exact Or.inr ⟨min_eq_right (Nat.le_of_not_le hle), max_eq_left (Nat.le_of_not_le hle)⟩
            · rintro ⟨hne, e, he, hjoin⟩
              have hlt := spec.rEdges_lt e he
              rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have : u.1 < v.1 := by wr_omega
                rwa [min_eq_left (Nat.le_of_lt this), max_eq_right (Nat.le_of_lt this), ← h1, ← h2]
              · have : v.1 < u.1 := by wr_omega
                rwa [min_eq_right (Nat.le_of_lt this), max_eq_left (Nat.le_of_lt this), ← h1, ← h2] }
      map_label := fun u => by
        have hu' : u.1 < spec.rN := by have := u.2; change u.1 < R.graph.n at this; wr_omega
        change (spec.toRow names hbij hinj).label ⟨u.1, hu'⟩ =
          ((R.labels.getD u.1 []).map fun i => X.getD i 0).toFinset
        rw [hlbl_map_eq u.1 hu', M.branch_inter_names ⟨u.1, hu'⟩] }
  have hR_det : R.detail ≤ δ := by
    rw [← ConcreteRow.toRow_detail X hX_nd R hR_val, hiso.detail_eq]
    exact spec.toRow_detail_le names hbij hinj
  have hW_val : W.IsValid G X R := by
    refine ⟨rfl, by simp [W, R, reconstructRowFromWitness, hbr_len]; rfl,
      by simp [W, R, reconstructRowFromWitness, Graph.m, hje_len], ?_, ?_, ?_⟩
    · intro u hu
      have hu' : u < spec.rN := by wr_omega
      have hbt := M.branch_tree ⟨u, hu'⟩
      have htr_eq : W.branchTrees.getD u [] = M.treeEdges ⟨u, hu'⟩ := by
        simp only [W]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hu'), List.getElem_ofFn]
      refine ⟨(hbr_spec ⟨u, hu'⟩).1, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact hbt.2.1 v ((hbr_spec ⟨u, hu'⟩).2 ▸ hv)
      · rw [(hbr_spec ⟨u, hu'⟩).2, hlbl_map_eq u hu']
      · rw [htr_eq]; exact hbt.2.2.1
      · intro eid heid
        rw [htr_eq] at heid
        obtain ⟨hm, h1, h2, _⟩ := hbt.2.2.2.2.1 eid heid
        rw [(hbr_spec ⟨u, hu'⟩).2, List.getD_eq_getElem _ _ hm]
        exact ⟨hm, h1, h2⟩
      · rw [htr_eq, (hbr_spec ⟨u, hu'⟩).2]
        exact isTree_of_isBranchTree hbt
    · intro u hu v hv huv
      have hu' : u < spec.rN := by wr_omega
      have hv' : v < spec.rN := by wr_omega
      rw [(hbr_spec ⟨u, hu'⟩).2, (hbr_spec ⟨v, hv'⟩).2]
      exact M.branch_disjoint ⟨u, hu'⟩ ⟨v, hv'⟩ (fun h => huv (congrArg Fin.val h))
    · intro j
      have hj' : j.1 < spec.rEdges.length := by
        have := j.2; change j.1 < R.graph.edges.length at this; rwa [hR_edges] at this
      obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hje_spec ⟨j.1, hj'⟩
      have hlt_e := spec.rEdges_lt _ (List.getElem_mem hj')
      have he_eq : R.graph.edge j = spec.rEdges[j.1]'hj' := by
        change R.graph.edges[j.1]'j.2 = _; simp [hR_edges]
      rw [he_eq]
      refine ⟨hm, a, (hbr_spec ⟨_, Nat.lt_trans hlt_e.1 hlt_e.2⟩).2.symm ▸ ha,
        b, (hbr_spec ⟨_, hlt_e.2⟩).2.symm ▸ hb, hjoin⟩
  exact ⟨W, R, hR_val, hW_enc, rfl, hbr_len, hR_edges, hR_det, hW_val, ⟨hiso⟩⟩

/-! ## Section 3: Deduplicated folio table from reconstructed generic-folio chunks -/

private lemma encList_append_inj {a b r₁ r₂ : List ℕ}
    (h : encList a ++ r₁ = encList b ++ r₂) : a = b ∧ r₁ = r₂ := by
  simp only [encList, List.cons_append] at h
  obtain ⟨hlen, hrest⟩ := List.cons.inj h
  exact List.append_inj hrest hlen

private lemma encLists_flatMap_append_inj :
    ∀ {xs ys : List (List ℕ)} {r₁ r₂ : List ℕ},
      xs.length = ys.length →
      xs.flatMap encList ++ r₁ = ys.flatMap encList ++ r₂ →
      xs = ys ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r₁, r₂, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hxy, hrest⟩ := encList_append_inj h
    obtain ⟨hxs, hr⟩ := encLists_flatMap_append_inj (by simpa using hlen) hrest
    exact ⟨congrArg₂ List.cons hxy hxs, hr⟩

theorem encLists_append_inj {xs ys : List (List ℕ)} {r₁ r₂ : List ℕ}
    (h : encLists xs ++ r₁ = encLists ys ++ r₂) : xs = ys ∧ r₁ = r₂ := by
  simp only [encLists, List.cons_append] at h
  obtain ⟨hlen, hrest⟩ := List.cons.inj h
  exact encLists_flatMap_append_inj hlen hrest

/-- If `entries` is a deduplicated sublist of reconstructed `(R_i, W_i)` pairs covering every chunk
of `IsGenericFolioOutput G X.toFinset δ out` up to `rowIsoCheck`, then `entries` satisfies
`IsFolioTable G X hX_nd δ entries`! -/
theorem isFolioTable_of_genericDedup {G : Graph} {X : List ℕ} (hX_nd : X.Nodup) {δ : ℕ}
    {out : List ℕ} (hgen : IsGenericFolioOutput G X.toFinset δ out)
    {raw entries : List (ConcreteRow × RowWitness)}
    (hraw_cover : ∀ (names : Fin X.toFinset.card → ℕ) (hbij : ∀ i, names i ∈ X.toFinset)
      (hinj : Function.Injective names) (chunks : List (List ℕ)),
      chunks.length = (allCanonicalRowSpecs X.toFinset.card δ).length →
      (∀ i : Fin (allCanonicalRowSpecs X.toFinset.card δ).length,
        IsEncodedRowTreeModel G ((allCanonicalRowSpecs X.toFinset.card δ)[i]) names hbij hinj
          (chunks.getD i.1 [])) →
      out = chunks.flatten →
      ∃ hlen : raw.length = chunks.length,
        ∀ i (hi : i < chunks.length),
          (raw[i]'(hlen.symm ▸ hi)).2.encode = chunks.getD i [] ∧
          (raw[i]'(hlen.symm ▸ hi)).1 =
            reconstructRowFromWitness G X (raw[i]'(hlen.symm ▸ hi)).2.branches (raw[i]'(hlen.symm ▸ hi)).2.joinEdges)
    (hent_sub : ∀ e ∈ entries, e ∈ raw)
    (hent_nd : ∀ i (hi : i < entries.length) j (hj : j < entries.length), i < j →
      rowIsoCheck X.length (entries[i]'hi).1 (entries[j]'hj).1 = false)
    (hent_cov : ∀ r ∈ raw, ∃ e ∈ entries, rowIsoCheck X.length r.1 e.1 = true) :
    IsFolioTable G X hX_nd δ entries := by
  obtain ⟨names, hbij, hinj, chunks, hclen, hchunks, hout⟩ := hgen
  obtain ⟨hraw_len, hraw_i⟩ := hraw_cover names hbij hinj chunks hclen hchunks hout
  have hraw_prop : ∀ i (hi : i < raw.length),
      ∃ (hR : (raw[i]'hi).1.IsValid X.length),
        (raw[i]'hi).1.detail ≤ δ ∧
        (raw[i]'hi).2.IsValid G X (raw[i]'hi).1 ∧
        Nonempty (RowIso ((raw[i]'hi).1.toRow X hX_nd hR)
          (((allCanonicalRowSpecs X.toFinset.card δ)[i]'(by wr_omega)).toRow names hbij hinj)) := by
    intro i hi
    have hi_c : i < chunks.length := by wr_omega
    have hi_s : i < (allCanonicalRowSpecs X.toFinset.card δ).length := by wr_omega
    obtain ⟨W, R, hR, hW_enc, hR_def, _, _, hdet, hW_val, ⟨hiso⟩⟩ :=
      reconstructRow_of_encodedRowTreeModel hX_nd hbij hinj (hchunks ⟨i, hi_s⟩)
    obtain ⟨hWi_enc, hRi_def⟩ := hraw_i i hi_c
    have hW_eq : (raw[i]'hi).2 = W := by
      have henc_eq : (raw[i]'hi).2.encode = W.encode := hWi_enc.trans hW_enc
      have h1 : encLists (raw[i]'hi).2.branches ++ (encLists (raw[i]'hi).2.branchTrees ++ encList (raw[i]'hi).2.joinEdges) =
          encLists W.branches ++ (encLists W.branchTrees ++ encList W.joinEdges) := by
        simpa [RowWitness.encode, List.append_assoc] using henc_eq
      obtain ⟨hbr, hrest⟩ := encLists_append_inj h1
      obtain ⟨htr, hjn⟩ := encLists_append_inj hrest
      have hjn' : (raw[i]'hi).2.joinEdges = W.joinEdges := (List.cons.inj hjn).2
      cases hW0 : (raw[i]'hi).2
      simp only [hW0] at hbr htr hjn'
      change RowWitness.mk _ _ _ = RowWitness.mk _ _ _
      rw [hbr, htr, hjn']
    have hR_eq : (raw[i]'hi).1 = R := by
      rw [hRi_def, hW_eq, ← hR_def]
    refine ⟨hR_eq ▸ hR, hR_eq ▸ hdet, ?_, ?_⟩
    · rw [hW_eq, hR_eq]; exact hW_val
    · cases hR_eq; exact ⟨hiso⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hent_sub e he)
    obtain ⟨hR, hdet, hW, _⟩ := hraw_prop i hi
    exact ⟨hR, hdet, hW⟩
  · intro i hi j hj hij hRi hRj hEq
    have hiso : rowIsoCheck X.length (entries[i]'hi).1 (entries[j]'hj).1 = true :=
      (rowIsoCheck_eq_true_iff hX_nd hRi hRj).mpr (Quotient.exact hEq)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hent_nd i hi j hj hlt] at hiso; exact Bool.noConfusion hiso
    · have hiso' : rowIsoCheck X.length (entries[j]'hj).1 (entries[i]'hi).1 = true :=
        (rowIsoCheck_eq_true_iff hX_nd hRj hRi).mpr (Quotient.exact hEq.symm)
      rw [hent_nd j hj i hi hgt] at hiso'; exact Bool.noConfusion hiso'
  · intro c hc
    induction c using Quotient.ind with
    | _ R₀ =>
      have hR₀_det : R₀.detail ≤ δ := hc.1
      obtain ⟨spec, hspec_mem, ⟨iso⟩⟩ := exists_iso_mem_allCanonicalRowSpecs names hbij hinj R₀ hR₀_det
      obtain ⟨i, hi_s, hispec⟩ := List.getElem_of_mem hspec_mem
      have hi_r : i < raw.length := by wr_omega
      obtain ⟨hRi, _, _, ⟨hiso_i⟩⟩ := hraw_prop i hi_r
      obtain ⟨e, he_mem, hiso_re⟩ := hent_cov (raw[i]'hi_r) (List.getElem_mem hi_r)
      obtain ⟨j, hj_r, rfl⟩ := List.getElem_of_mem (hent_sub e he_mem)
      obtain ⟨hRe, _, _, _⟩ := hraw_prop j hj_r
      obtain ⟨iso1⟩ := (rowIsoCheck_eq_true_iff hX_nd hRi hRe).mp hiso_re
      refine ⟨raw[j]'hj_r, he_mem, hRe, Quotient.sound ?_⟩
      have hiso2 : RowIso ((raw[i]'hi_r).1.toRow X hX_nd hRi) R₀ := by
        rw [hispec] at hiso_i; exact hiso_i.trans iso.symm
      exact ⟨iso1.symm.trans hiso2⟩

end MinorDecomp
