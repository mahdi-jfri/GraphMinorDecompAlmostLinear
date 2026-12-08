module

public import MinorDecomp.Wall.FlatTransAlgoBlockExistence
public import MinorDecomp.Wall.SubstripFlat
public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Wram.ComponentsOff
public import MinorDecomp.Wram.Induced
import MinorDecomp.Society.Disk
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical bridge for strip isolation testing, flatness testing, and substrip extraction

This file proves the pure graph-theoretic and array-model bridges used by:
* the block isolation & flatness test in `findFlatTransaction` (`[GSW, Lemma 7.1]`), and
* the substrip extraction & disk-drawing pass in Lemma 10.6.

## Main exports
1. `delEdgeOrig`, `delEdgeNewId`, `canonicalLiftPath`, `canonicalLiftTx`: order-preserving
   canonical edge lifting from `S.graph` into `deleteVertsGraph S.graph Z`, together with
   `canonicalLiftTx_block_planar`.
2. `strip_isolation_test_iff` and `strip_verts_edges_of_isolated`: running `compOff` on `S.graph`
   off `H ∪ Z` decides `IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ` exactly and
   produces the exact vertex and edge sets `(V_st, E_st)` of `stripSubgraph`.
3. `maskSubGraph`, `stripRenumberedSociety`, `liftRendition`: renumbering `(V_st, E_st)` into a
   society `S_st` with `S_st.size ≤ S.size`, `S_st.HasOrdinaryRendition ↔ IsFlatTransaction`,
   `S_st.HasProperCross ↔ ¬ IsFlatTransaction`, and lifting any ordinary rendition `R_st` of `S_st`
   to `R_lifted.IsRenditionOn S.graph V_st E_st (XQ ++ YQ) ∧ R_lifted.IsOrdinary`.
4. `substrip_compOff_verts_edges`: for any isolated planar transaction `Q` of `n ≥ 2` paths in
   `deleteVertsSociety S Z`, running `compOff` on `S.graph` off `Bd ∪ Z` and collecting components
   hit by internal boundary society vertices `(XQ ∪ YQ) \ Bd` yields exact `(V_st, E_st)` (Lemma
   10.6).
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

@[expose] public section

/-! ## 1. Canonical edge-reindexed lifting into `deleteVertsGraph S.graph Z` -/

/-- Boolean predicate: edge index `e < G.m` has neither endpoint in `Z`. -/
def edgeMissesZ (G : Graph) (Z : Finset ℕ) (e : ℕ) : Bool :=
  decide (e < G.m ∧ (G.edges.getD e (0, 0)).1 ∉ Z ∧ (G.edges.getD e (0, 0)).2 ∉ Z)

/-- Original edge indices surviving in `deleteVertsGraph G Z`, in strictly increasing order. -/
def delEdgeOrig (G : Graph) (Z : Finset ℕ) : List ℕ :=
  (List.range G.m).filter (edgeMissesZ G Z)

/-- Canonical new edge index of `e` in `deleteVertsGraph G Z`. -/
def delEdgeNewId (G : Graph) (Z : Finset ℕ) (e : ℕ) : ℕ :=
  ((List.range e).filter (edgeMissesZ G Z)).length

/-- Canonical lifting of a `Z`-avoiding path `P` in `G` to `deleteVertsGraph G Z`. -/
def canonicalLiftPath (G : Graph) (Z : Finset ℕ) (P : Path) : Path :=
  ⟨P.verts, P.edges.map (delEdgeNewId G Z)⟩

/-- Canonical lifting of a `Z`-avoiding transaction `T` in `G` to `deleteVertsGraph G Z`. -/
def canonicalLiftTx (G : Graph) (Z : Finset ℕ) (T : Transaction) : Transaction :=
  ⟨T.paths.map (canonicalLiftPath G Z)⟩

private lemma range_filter_map_eq_take_filter {α : Type*} [Inhabited α] (l : List α)
    (p : α → Bool) : ∀ k ≤ l.length,
    ((List.range k).filter fun i => p (l.getD i default)).map (fun i => l.getD i default) =
      (l.take k).filter p := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : k < l.length := by wr_omega
    rw [List.range_succ, List.filter_append, List.map_append, ih (by wr_omega),
      List.take_succ_eq_append_getElem hklt, List.filter_append]
    simp only [List.filter_cons, List.filter_nil, List.getD_eq_getElem _ _ hklt]
    cases hp : p (l[k]'hklt) <;> simp [List.getElem?_eq_getElem hklt]

lemma deleteVertsGraph_edges_eq_map (G : Graph) (Z : Finset ℕ) :
    (deleteVertsGraph G Z).edges = (delEdgeOrig G Z).map (fun e => G.edges.getD e (0, 0)) := by
  let p : ℕ × ℕ → Bool := fun e => !(decide (e.1 ∈ Z) || decide (e.2 ∈ Z))
  have hfilt : delEdgeOrig G Z = (List.range G.edges.length).filter (fun i => p (G.edges.getD i (0, 0))) := by
    unfold delEdgeOrig
    refine List.filter_congr fun i hi => ?_
    have hilt : i < G.m := List.mem_range.mp hi
    simp only [edgeMissesZ, p, hilt, true_and]
    by_cases h1 : (G.edges.getD i (0, 0)).1 ∈ Z <;> by_cases h2 : (G.edges.getD i (0, 0)).2 ∈ Z <;>
      simp_all
  rw [hfilt]
  have h := range_filter_map_eq_take_filter G.edges p G.edges.length le_rfl
  rw [List.take_length] at h
  exact h.symm

lemma delEdgeOrig_length (G : Graph) (Z : Finset ℕ) :
    (delEdgeOrig G Z).length = (deleteVertsGraph G Z).m := by
  change (delEdgeOrig G Z).length = (deleteVertsGraph G Z).edges.length
  rw [deleteVertsGraph_edges_eq_map, List.length_map]

lemma delEdgeNewId_lt {G : Graph} {Z : Finset ℕ} {e : ℕ}
    (he : e < G.m) (hmiss : edgeMissesZ G Z e = true) :
    delEdgeNewId G Z e < (deleteVertsGraph G Z).m := by
  rw [← delEdgeOrig_length G Z]
  exact subNewId_lt he hmiss

lemma delEdgeOrig_getD_delEdgeNewId {G : Graph} {Z : Finset ℕ} {e : ℕ}
    (he : e < G.m) (hmiss : edgeMissesZ G Z e = true) :
    (delEdgeOrig G Z).getD (delEdgeNewId G Z e) 0 = e :=
  subOrigV_getD_subNewId he hmiss

lemma delEdgeNewId_delEdgeOrig_getD {G : Graph} {Z : Finset ℕ} {j : ℕ}
    (hj : j < (deleteVertsGraph G Z).m) :
    delEdgeNewId G Z ((delEdgeOrig G Z).getD j 0) = j :=
  subNewId_subOrigV_getD (delEdgeOrig_length G Z ▸ hj)

lemma delEdgeOrig_getD_lt_and_miss {G : Graph} {Z : Finset ℕ} {j : ℕ}
    (hj : j < (deleteVertsGraph G Z).m) :
    (delEdgeOrig G Z).getD j 0 < G.m ∧
    edgeMissesZ G Z ((delEdgeOrig G Z).getD j 0) = true :=
  subOrigV_getD_lt_and_pred (delEdgeOrig_length G Z ▸ hj)

lemma deleteVertsGraph_edge_eq_delEdgeOrig {G : Graph} {Z : Finset ℕ} {j : ℕ}
    (hj : j < (deleteVertsGraph G Z).m) :
    (deleteVertsGraph G Z).edge ⟨j, hj⟩ = G.edges.getD ((delEdgeOrig G Z).getD j 0) (0, 0) := by
  have hj' : j < (delEdgeOrig G Z).length := delEdgeOrig_length G Z ▸ hj
  change (deleteVertsGraph G Z).edges[j]'hj = _
  simp only [deleteVertsGraph_edges_eq_map, List.getElem_map, List.getD_eq_getElem _ _ hj']

lemma deleteVertsGraph_edge_delEdgeNewId {G : Graph} {Z : Finset ℕ} {e : ℕ}
    (he : e < G.m) (hmiss : edgeMissesZ G Z e = true) :
    (deleteVertsGraph G Z).edge ⟨delEdgeNewId G Z e, delEdgeNewId_lt he hmiss⟩ = G.edge ⟨e, he⟩ := by
  rw [deleteVertsGraph_edge_eq_delEdgeOrig, delEdgeOrig_getD_delEdgeNewId he hmiss,
    List.getD_eq_getElem _ _ he]
  rfl

lemma canonicalLiftPath_isPathIn {S : Society} {Z : Finset ℕ} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hnoZ : ∀ v ∈ P.verts, v ∉ Z) :
    (canonicalLiftPath S.graph Z P).IsPathIn (deleteVertsSociety S Z).graph
      {v | v < (deleteVertsSociety S Z).graph.n} {e | e < (deleteVertsSociety S Z).graph.m} := by
  refine ⟨hP.1, hP.2.1, by simp [canonicalLiftPath, hP.2.2.1], hP.2.2.2.1, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < P.edges.length := by simpa [canonicalLiftPath] using hi
  obtain ⟨hm, _, hjo⟩ := hP.2.2.2.2 ⟨i, hi'⟩
  have hi1 : i < P.verts.length := by have := hP.2.2.1; wr_omega
  have hi2 : i + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
  have hu_noZ : P.verts.getD i 0 ∉ Z := by
    rw [List.getD_eq_getElem _ _ hi1]; exact hnoZ _ (List.getElem_mem hi1)
  have hv_noZ : P.verts.getD (i + 1) 0 ∉ Z := by
    rw [List.getD_eq_getElem _ _ hi2]; exact hnoZ _ (List.getElem_mem hi2)
  have hmiss : edgeMissesZ S.graph Z (P.edges[i]'hi') = true := by
    simp only [edgeMissesZ, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    rw [List.getD_eq_getElem _ _ (by exact hm)]
    have hjo' : Joins (S.graph.edges[P.edges[i]'hi']'hm) (P.verts.getD i 0) (P.verts.getD (i + 1) 0) := hjo
    rcases hjo' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hu_noZ, hv_noZ⟩
    · rw [h1, h2]; exact ⟨hv_noZ, hu_noZ⟩
  have hget : (canonicalLiftPath S.graph Z P).edges[i]'hi = delEdgeNewId S.graph Z (P.edges[i]'hi') := by
    simp [canonicalLiftPath]
  have hlt : (canonicalLiftPath S.graph Z P).edges[i]'hi < (deleteVertsSociety S Z).graph.m :=
    hget ▸ delEdgeNewId_lt hm hmiss
  refine ⟨hlt, hlt, ?_⟩
  have heq : (deleteVertsSociety S Z).graph.edge ⟨(canonicalLiftPath S.graph Z P).edges[i]'hi, hlt⟩ =
      S.graph.edge ⟨P.edges[i]'hi', hm⟩ := by
    have h1 : (⟨(canonicalLiftPath S.graph Z P).edges[i]'hi, hlt⟩ : Fin (deleteVertsSociety S Z).graph.m) =
        ⟨delEdgeNewId S.graph Z (P.edges[i]'hi'), delEdgeNewId_lt hm hmiss⟩ := Fin.ext hget
    rw [h1]
    exact deleteVertsGraph_edge_delEdgeNewId hm hmiss
  change Joins ((deleteVertsSociety S Z).graph.edge ⟨(canonicalLiftPath S.graph Z P).edges[i]'hi, hlt⟩)
    (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
  rw [heq]; exact hjo

/-- Canonical lifting of a `Z`-avoiding contiguous block `L .. R` of `D : OrthTransData` yields a
valid planar transaction with segments `(D.subBankX L R, D.subBankY L R)` in `deleteVertsSociety S Z`. -/
theorem canonicalLiftTx_block_planar
    {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hplanar : IsPlanarWithSegments S P X Y)
    {Z : Finset ℕ} {L R_idx : Fin w} (hLR : L < R_idx)
    (hnoZ : ∀ j : Fin w, L ≤ j → j ≤ R_idx → ∀ v ∈ (D.pO j).verts, v ∉ Z) :
    let m := R_idx.1 - L.1 + 1
    let Q_orig : Transaction := ⟨List.ofFn fun t : Fin m => D.pO ⟨L.1 + t.1, by have := R_idx.2; wr_omega⟩⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    Q.paths.length = m ∧
    (∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩ ∧
      Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩) ∧
    IsPlanarWithSegments (deleteVertsSociety S Z) Q (D.subBankX L R_idx) (D.subBankY L R_idx) := by
  intro m Q_orig Q
  obtain ⟨Q', hQ'len, hQ'props, hQ'pl⟩ := D.block_subtransaction hS hplanar hLR hnoZ
  have hQlen : Q.paths.length = m := by simp [Q, canonicalLiftTx, Q_orig, m]
  have hQget : ∀ t : Fin Q.paths.length,
      Q.paths[t] = canonicalLiftPath S.graph Z (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩) := by
    intro ⟨t, ht⟩
    have htm : t < m := by wr_omega
    simp only [Q, canonicalLiftTx, Q_orig, Fin.getElem_fin, List.getElem_map, List.getElem_ofFn]
  have hQprops : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩ ∧
      Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩ := by
    intro t
    rw [hQget t]
    exact ⟨rfl, D.hpO_first _, D.hpO_last _⟩
  refine ⟨hQlen, hQprops, ?_⟩
  -- Build `IsPlanarWithSegments` by transferring endpoint/segment data from `hQ'pl`
  have htx : Q.IsTransaction (deleteVertsSociety S Z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
      have hqt := hQget ⟨t, ht⟩
      simp only [Fin.getElem_fin] at hqt
      rw [hqt]
      let col : Fin w := ⟨L.1 + t, by have := R_idx.2; wr_omega⟩
      have hcol_noZ : ∀ v ∈ (D.pO col).verts, v ∉ Z :=
        hnoZ col (Fin.mk_le_mk.mpr (by wr_omega)) (Fin.mk_le_mk.mpr (by dsimp [m] at hQlen; wr_omega))
      exact ⟨canonicalLiftPath_isPathIn (D.hpO_path col).1 hcol_noZ, (D.hpO_path col).2⟩
    · intro i j hne v hvi hvj
      rw [(hQprops i).1] at hvi
      rw [(hQprops j).1] at hvj
      exact Set.disjoint_left.mp (D.hpO_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; wr_omega)))) hvi hvj
    · obtain ⟨A, B, hA, hB, hAB, hends⟩ := hQ'pl.1.2.2
      refine ⟨A, B, hA, hB, hAB, fun q hq => ?_⟩
      rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
      have ht' : t < Q'.paths.length := by wr_omega
      have hp1 := hQprops ⟨t, ht⟩
      have hp2 := hQ'props ⟨t, ht'⟩
      simp only [Fin.getElem_fin] at hp1 hp2
      have hfeq : (Q.paths[t]'ht).first = (Q'.paths[t]'ht').first := hp1.2.1.trans hp2.2.1.symm
      have hleq : (Q.paths[t]'ht).last = (Q'.paths[t]'ht').last := hp1.2.2.trans hp2.2.2.symm
      rw [hfeq, hleq]
      exact hends (Q'.paths[t]'ht') (List.getElem_mem ht')
  obtain ⟨xs, ys, hxs_len, hys_len, hends', hxs_sub, hys_sub⟩ := hQ'pl.2.2.2.2.2.2
  refine ⟨htx, by wr_omega, hQ'pl.2.2.1, hQ'pl.2.2.2.1, hQ'pl.2.2.2.2.1, hQ'pl.2.2.2.2.2.1,
    xs, ys, hxs_len.trans (by wr_omega), hys_len.trans (by wr_omega), fun i => ?_, hxs_sub, hys_sub⟩
  have hi' : i.1 < Q'.paths.length := by wr_omega
  have hp1 := hQprops i
  have hp2 := hQ'props ⟨i.1, hi'⟩
  simp only [Fin.getElem_fin] at hp1 hp2
  have hfeq : (Q.paths[i.1]'i.2).first = (Q'.paths[i.1]'hi').first := hp1.2.1.trans hp2.2.1.symm
  have hleq : (Q.paths[i.1]'i.2).last = (Q'.paths[i.1]'hi').last := hp1.2.2.trans hp2.2.2.symm
  simpa only [Fin.getElem_fin, hfeq, hleq] using hends' ⟨i.1, hi'⟩

/-! ## 2. Strip isolation test and exact `(V_st, E_st)` via `compOff` on `S.graph` -/

private lemma deleteVertsGraph_adj_iff {G : Graph} {Z : Finset ℕ} {u v : ℕ} :
    (deleteVertsGraph G Z).adj.Adj u v ↔ u ∉ Z ∧ v ∉ Z ∧ G.adj.Adj u v := by
  constructor
  · rintro ⟨hne, e, he, hjo⟩
    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not] at he
    obtain ⟨heG, h1, h2⟩ := he
    rcases hjo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, hne, e, heG, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h2, h1, hne, e, heG, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hu, hv, hne, e, heG, hjo⟩
    refine ⟨hne, e, ?_, hjo⟩
    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨heG, ?_⟩
    rcases hjo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩

private lemma sameOffComp_iff_induce_reachable {S : Society} {Z : Finset ℕ}
    {Q : Transaction} {u v : ℕ}
    (hu : u < S.graph.n) (huH : u ∉ (stripBaseH (deleteVertsSociety S Z) Q).verts) (huZ : u ∉ Z) :
    SameOffComp (deleteVertsSociety S Z).graph (stripBaseH (deleteVertsSociety S Z) Q) u v ↔
      ∃ (hv : v < S.graph.n) (hvOut : v ∉ ((stripBaseH (deleteVertsSociety S Z) Q).verts ∪ (Z : Set ℕ))),
        (S.graph.adj.induce {x : ℕ | x < S.graph.n ∧
          x ∉ ((stripBaseH (deleteVertsSociety S Z) Q).verts ∪ (Z : Set ℕ))}).Reachable
          ⟨u, hu, fun h => h.elim huH huZ⟩ ⟨v, hv, hvOut⟩ := by
  let X_off : Set ℕ := (stripBaseH (deleteVertsSociety S Z) Q).verts ∪ (Z : Set ℕ)
  constructor
  · intro h
    induction h with
    | refl => exact ⟨hu, fun h => h.elim huH huZ, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hstep ih =>
      obtain ⟨hb, hbOut, hreach⟩ := ih
      obtain ⟨_, hc_lt, _, hcH, hadj⟩ := hstep
      change (deleteVertsGraph S.graph Z).adj.Adj b c at hadj
      rw [deleteVertsGraph_adj_iff] at hadj
      have hcOut : c ∉ X_off := fun h => h.elim hcH hadj.2.1
      refine ⟨hc_lt, hcOut, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact hadj.2.2
  · rintro ⟨hv, hvOut, ⟨wk⟩⟩
    have haux : ∀ (a b : {x : ℕ // x < S.graph.n ∧ x ∉ X_off}),
        (S.graph.adj.induce {x : ℕ | x < S.graph.n ∧ x ∉ X_off}).Walk a b →
        SameOffComp (deleteVertsSociety S Z).graph (stripBaseH (deleteVertsSociety S Z) Q) a.1 b.1 := by
      intro a b w0
      induction w0 with
      | nil => exact Relation.ReflTransGen.refl
      | @cons p q r hpq _ ih =>
        have hadj : (deleteVertsSociety S Z).graph.adj.Adj p.1 q.1 :=
          deleteVertsGraph_adj_iff.mpr ⟨fun h => p.2.2 (Or.inr h), fun h => q.2.2 (Or.inr h), hpq⟩
        exact Relation.ReflTransGen.head ⟨p.2.1, q.2.1, fun h => p.2.2 (Or.inl h),
          fun h => q.2.2 (Or.inl h), hadj⟩ ih
    exact haux ⟨u, hu, fun h => h.elim huH huZ⟩ ⟨v, hv, hvOut⟩ wk

private lemma sameOffComp_start_not_mem_Z {S : Society} {Z : Finset ℕ} {Q : Transaction}
    {v0 u0 a0 : ℕ} {j0 : Fin (deleteVertsSociety S Z).graph.m}
    (hsame0 : SameOffComp (deleteVertsSociety S Z).graph (stripBaseH (deleteVertsSociety S Z) Q) v0 u0)
    (hjo0 : Joins ((deleteVertsSociety S Z).graph.edge j0) u0 a0) : v0 ∉ Z := by
  rcases Relation.ReflTransGen.cases_head hsame0 with rfl | ⟨w, hst, _⟩
  · have hlt_orig := delEdgeOrig_getD_lt_and_miss j0.2
    have hmiss := hlt_orig.2
    simp only [edgeMissesZ, decide_eq_true_eq] at hmiss
    have hedge : (deleteVertsSociety S Z).graph.edge j0 =
        S.graph.edges.getD ((delEdgeOrig S.graph Z).getD j0.1 0) (0, 0) :=
      deleteVertsGraph_edge_eq_delEdgeOrig j0.2
    rw [hedge] at hjo0
    rcases hjo0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hmiss.2.1
    · exact h2 ▸ hmiss.2.2
  · exact (deleteVertsGraph_adj_iff.mp hst.2.2.2.2).1

/-- Exact soundness of the `compOff` isolation test on `S.graph` off `H ∪ Z`:
`IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ` holds iff:
1. No `Z`-avoiding edge of `S.graph` joins `Core = V(H') \ Bd` to `H \ H'`, AND
2. No component `c < numComp` of `S.graph - (H ∪ Z)` has both an attachment in `Core` and an
   attachment in `H \ H'`. -/
theorem strip_isolation_test_iff
    {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    (hZ_sites : ∀ z ∈ Z, z ∉ S.sites)
    {Q : Transaction} {XQ YQ : List ℕ}
    (hP : IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ)
    (hQ_noZ : ∀ q ∈ Q.paths, ∀ v ∈ q.verts, v ∉ Z)
    {numComp : ℕ} {L_comp : List ℕ} {N_comp : ℕ → List ℕ}
    (hCO : IsCompOff S.graph
      ((stripBaseH (deleteVertsSociety S Z) Q).verts ∪ (Z : Set ℕ)) numComp L_comp N_comp) :
    let SZ := deleteVertsSociety S Z
    let H := stripBaseH SZ Q
    let H' := stripBaseH' Q XQ YQ
    let Core := stripInnerCore Q XQ YQ
    IsIsolatedTransaction SZ Q XQ YQ ↔
      (∀ (j : Fin S.graph.m) (u v : ℕ), Joins (S.graph.edge j) u v →
        u ∉ Z → v ∉ Z → u ∈ Core → v ∈ H.verts → v ∈ H'.verts) ∧
      (∀ c < numComp, ¬ ((∃ x ∈ N_comp c, x ∈ Core) ∧ (∃ y ∈ N_comp c, y ∈ H.verts ∧ y ∉ H'.verts))) := by
  intro SZ H H' Core
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hH_noZ : ∀ v ∈ H.verts, v ∉ Z := fun v hv hvZ => by
    rcases hv with ⟨q, hq, hvq⟩ | hvs
    · exact hQ_noZ q hq v hvq hvZ
    · exact hZ_sites v hvZ hvs
  have hH'_sub_H : H'.verts ⊆ H.verts := fun v hv => by
    rcases hv with hvP | (hvX | hvY)
    · exact Or.inl hvP
    · exact Or.inr (isSegmentList_subset hP.2.2.1 v hvX)
    · exact Or.inr (isSegmentList_subset hP.2.2.2.1 v hvY)
  have hH_lt : ∀ v ∈ H.verts, v < S.graph.n := (stripBaseH_isSubgraphOf hSZ hP.1).1
  let X_off : Set ℕ := H.verts ∪ (Z : Set ℕ)
  constructor
  · intro hIso
    refine ⟨?_, ?_⟩
    · intro j u v hjo huZ hvZ huCore hvH
      have hmiss : edgeMissesZ S.graph Z j.1 = true := by
        simp only [edgeMissesZ, decide_eq_true_eq, List.getD_eq_getElem _ _ j.2]
        refine ⟨j.2, ?_⟩
        rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ huZ, h2 ▸ hvZ⟩
        · exact ⟨h1 ▸ hvZ, h2 ▸ huZ⟩
      let j' : Fin SZ.graph.m := ⟨delEdgeNewId S.graph Z j.1, delEdgeNewId_lt j.2 hmiss⟩
      have hjo' : Joins (SZ.graph.edge j') u v := by
        rw [show SZ.graph.edge j' = S.graph.edge j from deleteVertsGraph_edge_delEdgeNewId j.2 hmiss]
        exact hjo
      have hvSt : v ∈ (stripSubgraph SZ Q XQ YQ).verts :=
        hIso j' u v hjo' ⟨Or.inl huCore.1, huCore.2⟩
      rcases hvSt with hvH' | ⟨_, _, _, hnotDel⟩
      · exact hvH'
      · by_contra hnot'; exact hnotDel ⟨hvH, hnot'⟩
    · intro c hc ⟨⟨x, hxN, hxCore⟩, ⟨y, hyN, hyH, hyNotH'⟩⟩
      obtain ⟨hx_lt, _, ux, hux_lt, hux_out, hux_c, hadj_x⟩ := ((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hxN
      obtain ⟨hy_lt, _, uy, huy_lt, huy_out, huy_c, hadj_y⟩ := ((hCO.2.2.2.2.2.2.2 c hc).2 y).mp hyN
      have hreach := (hCO.2.2.2.2.1 ux hux_lt hux_out uy huy_lt huy_out).mp (hux_c.trans huy_c.symm)
      have hsame : SameOffComp SZ.graph H ux uy :=
        (sameOffComp_iff_induce_reachable hux_lt (fun h => hux_out (Or.inl h)) (fun h => hux_out (Or.inr h))).mpr
          ⟨huy_lt, huy_out, hreach⟩
      -- `ux` is adjacent to `x ∈ Core`, so `ux ∈ V_st` and `ux ∉ Bd`; then `uy ∈ V_st` and `y ∈ V_st`, contradicting `y ∈ H \ H'`!
      have hadj_x_SZ : SZ.graph.adj.Adj ux x :=
        deleteVertsGraph_adj_iff.mpr ⟨fun h => hux_out (Or.inr h), hH_noZ x (hH'_sub_H hxCore.1), hadj_x⟩
      have hadj_y_SZ : SZ.graph.adj.Adj uy y :=
        deleteVertsGraph_adj_iff.mpr ⟨fun h => huy_out (Or.inr h), hH_noZ y hyH, hadj_y⟩
      obtain ⟨_, e_x, he_x, hjo_x⟩ := hadj_x_SZ
      rcases List.mem_iff_getElem.mp he_x with ⟨jx, hjx, hgx⟩
      have hux_St : ux ∈ (stripSubgraph SZ Q XQ YQ).verts :=
        hIso ⟨jx, hjx⟩ x ux (by change Joins (SZ.graph.edges[jx]'hjx) x ux; rw [hgx]; exact hjo_x.symm) ⟨Or.inl hxCore.1, hxCore.2⟩
      have hwalk_St : ∀ {a b : ℕ}, SameOffComp SZ.graph H a b →
          a ∉ H.verts → a ∈ (stripSubgraph SZ Q XQ YQ).verts → b ∈ (stripSubgraph SZ Q XQ YQ).verts := by
        intro a b hs
        induction hs with
        | refl => intro _ h; exact h
        | @tail p q _ hstep ih =>
          intro haOut haSt
          have hpSt := ih haOut haSt
          have hpNotBd : p ∉ boundaryPathsVerts Q := fun hbd => hstep.2.2.1 (by
            rcases hbd with ⟨P0, hP0, hv⟩ | ⟨P0, hP0, hv⟩
            · exact Or.inl ⟨P0, List.mem_of_head? hP0, hv⟩
            · exact Or.inl ⟨P0, List.mem_of_getLast? hP0, hv⟩)
          obtain ⟨_, e_pq, he_pq, hjo_pq⟩ := hstep.2.2.2.2
          rcases List.mem_iff_getElem.mp he_pq with ⟨jpq, hjpq, hgpq⟩
          exact hIso ⟨jpq, hjpq⟩ p q (by change Joins (SZ.graph.edges[jpq]'hjpq) p q; rw [hgpq]; exact hjo_pq) ⟨hpSt, hpNotBd⟩
      have huy_St : uy ∈ (stripSubgraph SZ Q XQ YQ).verts :=
        hwalk_St hsame (fun h => hux_out (Or.inl h)) hux_St
      have huy_notBd : uy ∉ boundaryPathsVerts Q := fun hbd => huy_out (Or.inl (by
        rcases hbd with ⟨P0, hP0, hv⟩ | ⟨P0, hP0, hv⟩
        · exact Or.inl ⟨P0, List.mem_of_head? hP0, hv⟩
        · exact Or.inl ⟨P0, List.mem_of_getLast? hP0, hv⟩))
      obtain ⟨_, e_y, he_y, hjo_y⟩ := hadj_y_SZ
      rcases List.mem_iff_getElem.mp he_y with ⟨jy, hjy, hgy⟩
      have hy_St : y ∈ (stripSubgraph SZ Q XQ YQ).verts :=
        hIso ⟨jy, hjy⟩ uy y (by change Joins (SZ.graph.edges[jy]'hjy) uy y; rw [hgy]; exact hjo_y) ⟨huy_St, huy_notBd⟩
      rcases hy_St with hyH' | ⟨_, _, _, hnotDel⟩
      · exact hyNotH' hyH'
      · exact hnotDel ⟨hyH, hyNotH'⟩
  · rintro ⟨hchords, hcomps⟩
    refine isIsolatedTransaction_of_bridges_stay_in_H' hSZ hP ?_ ?_
    · intro B hB y ⟨hyB, hyH⟩
      by_contra hyNotH'
      rcases hB.1 with ⟨e, he, _, h1, h2, rfl⟩ | ⟨v0, hv0_lt, hv0_outH, ⟨j0, u0, a0, hsame0, _, _⟩, rfl⟩
      · obtain ⟨x, ⟨hxB, hxH⟩, hxCore⟩ := hB.2
        have hlt_orig := delEdgeOrig_getD_lt_and_miss he
        let j : Fin S.graph.m := ⟨(delEdgeOrig S.graph Z).getD e 0, hlt_orig.1⟩
        have hedge_eq : S.graph.edge j = SZ.graph.edge ⟨e, he⟩ := by
          change S.graph.edge j = (deleteVertsGraph S.graph Z).edge ⟨e, he⟩
          rw [deleteVertsGraph_edge_eq_delEdgeOrig he]
          exact (List.getD_eq_getElem _ _ hlt_orig.1).symm
        have hmiss := hlt_orig.2
        simp only [edgeMissesZ, decide_eq_true_eq, List.getD_eq_getElem _ _ hlt_orig.1] at hmiss
        have h1Z : (SZ.graph.edge ⟨e, he⟩).1 ∉ Z := by
          rw [← hedge_eq]; exact hmiss.2.1
        have h2Z : (SZ.graph.edge ⟨e, he⟩).2 ∉ Z := by
          rw [← hedge_eq]; exact hmiss.2.2
        rcases hxB with hxEq | hxEq <;> rcases hyB with hyEq | hyEq
        · exact hyNotH' ((hyEq.trans hxEq.symm) ▸ hxCore.1)
        · exact hyNotH' (hchords j x y (by rw [hedge_eq]; exact Or.inl ⟨hxEq.symm, hyEq.symm⟩) (hxEq ▸ h1Z) (hyEq ▸ h2Z) hxCore hyH)
        · exact hyNotH' (hchords j x y (by rw [hedge_eq]; exact Or.inr ⟨hyEq.symm, hxEq.symm⟩) (hxEq ▸ h2Z) (hyEq ▸ h1Z) hxCore hyH)
        · exact hyNotH' ((hyEq.trans hxEq.symm) ▸ hxCore.1)
      · have hv0_noZ : v0 ∉ Z := sameOffComp_start_not_mem_Z (S := S) hsame0 ‹_›
        have hv0_out : v0 ∉ X_off := fun h => h.elim hv0_outH hv0_noZ
        let c := L_comp.getD v0 0
        have hc_lt : c < numComp := hCO.2.2.2.1 v0 hv0_lt hv0_out
        obtain ⟨x, ⟨hxB, hxH⟩, hxCore⟩ := hB.2
        have hx_in_N : x ∈ N_comp c := by
          rcases hxB with hsame_x | ⟨_, jx, ux, hsame_ux, hjo_x⟩
          · obtain ⟨_, huxOut, _⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_x
            exact (huxOut (Or.inl hxH)).elim
          · obtain ⟨hux_lt, hux_out, hreach⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_ux
            have hux_c : L_comp.getD ux 0 = c :=
              ((hCO.2.2.2.2.1 v0 hv0_lt hv0_out ux hux_lt hux_out).mpr hreach).symm
            have hne_ux : ux ≠ x := fun h => hux_out (Or.inl (h ▸ hxH))
            have hadj_ux : S.graph.adj.Adj ux x :=
              (deleteVertsGraph_adj_iff.mp ⟨hne_ux, SZ.graph.edge jx, List.getElem_mem jx.2, hjo_x⟩).2.2
            exact ((hCO.2.2.2.2.2.2.2 c hc_lt).2 x).mpr
              ⟨hH_lt x hxH, Or.inl hxH, ux, hux_lt, hux_out, hux_c, hadj_ux⟩
        have hy_in_N : y ∈ N_comp c := by
          rcases hyB with hsame_y | ⟨_, jy, uy, hsame_uy, hjo_y⟩
          · obtain ⟨_, huyOut, _⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_y
            exact (huyOut (Or.inl hyH)).elim
          · obtain ⟨huy_lt, huy_out, hreach⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_uy
            have huy_c : L_comp.getD uy 0 = c :=
              ((hCO.2.2.2.2.1 v0 hv0_lt hv0_out uy huy_lt huy_out).mpr hreach).symm
            have hne_uy : uy ≠ y := fun h => huy_out (Or.inl (h ▸ hyH))
            have hadj_uy : S.graph.adj.Adj uy y :=
              (deleteVertsGraph_adj_iff.mp ⟨hne_uy, SZ.graph.edge jy, List.getElem_mem jy.2, hjo_y⟩).2.2
            exact ((hCO.2.2.2.2.2.2.2 c hc_lt).2 y).mpr
              ⟨hH_lt y hyH, Or.inl hyH, uy, huy_lt, huy_out, huy_c, hadj_uy⟩
        exact hcomps c hc_lt ⟨⟨x, hx_in_N, hxCore⟩, ⟨y, hy_in_N, hyH, hyNotH'⟩⟩
    · intro j u v hjo huCore hvH
      have hlt_orig := delEdgeOrig_getD_lt_and_miss j.2
      let j0 : Fin S.graph.m := ⟨(delEdgeOrig S.graph Z).getD j.1 0, hlt_orig.1⟩
      have hedge_eq : S.graph.edge j0 = SZ.graph.edge j := by
        change S.graph.edge j0 = (deleteVertsGraph S.graph Z).edge ⟨j.1, j.2⟩
        rw [deleteVertsGraph_edge_eq_delEdgeOrig j.2]
        exact (List.getD_eq_getElem _ _ hlt_orig.1).symm
      exact hchords j0 u v (hedge_eq.symm ▸ hjo) (hH_noZ u (hH'_sub_H huCore.1)) (hH_noZ v hvH) huCore hvH

/-- When `Q = canonicalLiftTx S.graph Z Q_orig` is isolated in `SZ = deleteVertsSociety S Z`,
`compOff` off `H ∪ Z` yields the EXACT vertex set `V_st` and original-graph edge set `E_st` of
`stripSubgraph SZ Q XQ YQ`. -/
theorem strip_verts_edges_of_isolated
    {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    (hZ_sites : ∀ z ∈ Z, z ∉ S.sites)
    {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hQ_noZ : ∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z)
    (hQ_paths : ∀ q ∈ Q_orig.paths, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP : IsPlanarWithSegments (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig) XQ YQ)
    (_hIso : IsIsolatedTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig) XQ YQ)
    {numComp : ℕ} {L_comp : List ℕ} {N_comp : ℕ → List ℕ}
    (hCO : IsCompOff S.graph
      ((stripBaseH (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig)).verts ∪ (Z : Set ℕ))
      numComp L_comp N_comp) :
    let SZ := deleteVertsSociety S Z
    let Q := canonicalLiftTx S.graph Z Q_orig
    let H := stripBaseH SZ Q
    let H' := stripBaseH' Q XQ YQ
    let Core := stripInnerCore Q XQ YQ
    let Bd := boundaryPathsVerts Q
    let V_st := (stripSubgraph SZ Q XQ YQ).verts
    (∀ v : ℕ, v ∈ V_st ↔ v < S.graph.n ∧
      (v ∈ H'.verts ∨ (v ∉ H.verts ∧ v ∉ Z ∧ ∃ x ∈ N_comp (L_comp.getD v 0), x ∈ Core))) ∧
    (∀ e : ℕ, (e < S.graph.m ∧
      ((∃ q ∈ Q_orig.paths, e ∈ q.edges) ∨
        ((S.graph.edges.getD e (0, 0)).1 ∈ V_st ∧ (S.graph.edges.getD e (0, 0)).2 ∈ V_st ∧
          ((S.graph.edges.getD e (0, 0)).1 ∉ Bd ∨ (S.graph.edges.getD e (0, 0)).2 ∉ Bd)))) ↔
      ∃ (_ : e < S.graph.m) (_ : edgeMissesZ S.graph Z e = true),
        delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) := by
  intro SZ Q H H' Core Bd V_st
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hQ_noZ' : ∀ q ∈ Q.paths, ∀ v ∈ q.verts, v ∉ Z := by
    intro q hq v hv
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQ_noZ q0 hq0 v hv
  have hH_noZ : ∀ v ∈ H.verts, v ∉ Z := fun v hv hvZ => by
    rcases hv with ⟨q, hq, hvq⟩ | hvs
    · exact hQ_noZ' q hq v hvq hvZ
    · exact hZ_sites v hvZ hvs
  have hH'_sub_H : H'.verts ⊆ H.verts := fun v hv => by
    rcases hv with hvP | (hvX | hvY)
    · exact Or.inl hvP
    · exact Or.inr (isSegmentList_subset hP.2.2.1 v hvX)
    · exact Or.inr (isSegmentList_subset hP.2.2.2.1 v hvY)
  have hH_lt : ∀ v ∈ H.verts, v < S.graph.n := (stripBaseH_isSubgraphOf hSZ hP.1).1
  let X_off : Set ℕ := H.verts ∪ (Z : Set ℕ)
  have hV_iff : ∀ v : ℕ, v ∈ V_st ↔ v < S.graph.n ∧
      (v ∈ H'.verts ∨ (v ∉ H.verts ∧ v ∉ Z ∧ ∃ x ∈ N_comp (L_comp.getD v 0), x ∈ Core)) := by
    intro v
    constructor
    · intro hvSt
      have hv_lt : v < S.graph.n := (stripSubgraph_isSubgraphOf hSZ hP).1 v hvSt
      refine ⟨hv_lt, ?_⟩
      rcases hvSt with hvH' | ⟨B, hB, hvB, hvNotDel⟩
      · exact Or.inl hvH'
      · by_cases hvH : v ∈ H.verts
        · left; by_contra hnot'; exact hvNotDel ⟨hvH, hnot'⟩
        · rcases hB.1 with ⟨_, _, _, h1, h2, rfl⟩ | ⟨v0, hv0_lt, hv0_outH, ⟨j0, u0, a0, hsame0, _, _⟩, rfl⟩
          · rcases hvB with rfl | rfl <;> exact (hvH (by assumption)).elim
          · have hsame_v : SameOffComp SZ.graph H v0 v := by
              rcases hvB with h | ⟨h, _⟩
              · exact h
              · exact (hvH h).elim
            have hv0_noZ : v0 ∉ Z := sameOffComp_start_not_mem_Z (S := S) hsame0 ‹_›
            have hv0_out : v0 ∉ X_off := fun h => h.elim hv0_outH hv0_noZ
            obtain ⟨_, hv_out, hreach_v⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_v
            have hv_noZ : v ∉ Z := fun h => hv_out (Or.inr h)
            refine Or.inr ⟨hvH, hv_noZ, ?_⟩
            have hLv : L_comp.getD v0 0 = L_comp.getD v 0 :=
              (hCO.2.2.2.2.1 v0 hv0_lt hv0_out v hv_lt hv_out).mpr hreach_v
            have hc_lt : L_comp.getD v 0 < numComp := hCO.2.2.2.1 v hv_lt hv_out
            obtain ⟨x, ⟨hxB, hxH⟩, hxCore⟩ := hB.2
            rcases hxB with hsame_x | ⟨_, jx, ux, hsame_ux, hjo_x⟩
            · obtain ⟨_, huxOut, _⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_x
              exact (huxOut (Or.inl hxH)).elim
            · obtain ⟨hux_lt, hux_out, hreach_ux⟩ := (sameOffComp_iff_induce_reachable (S := S) hv0_lt hv0_outH hv0_noZ).mp hsame_ux
              have hLux : L_comp.getD ux 0 = L_comp.getD v 0 :=
                ((hCO.2.2.2.2.1 v0 hv0_lt hv0_out ux hux_lt hux_out).mpr hreach_ux).symm.trans hLv
              have hne_ux : ux ≠ x := fun h => hux_out (Or.inl (h ▸ hxH))
              have hadj_ux : S.graph.adj.Adj ux x :=
                (deleteVertsGraph_adj_iff.mp ⟨hne_ux, SZ.graph.edge jx, List.getElem_mem jx.2, hjo_x⟩).2.2
              exact ⟨x, ((hCO.2.2.2.2.2.2.2 _ hc_lt).2 x).mpr
                ⟨hH_lt x hxH, Or.inl hxH, ux, hux_lt, hux_out, hLux, hadj_ux⟩, hxCore⟩
    · rintro ⟨hv_lt, hvH' | ⟨hvH, hvZ, x, hxN, hxCore⟩⟩
      · exact Or.inl hvH'
      · have hv_out : v ∉ X_off := fun h => h.elim hvH hvZ
        have hc_lt : L_comp.getD v 0 < numComp := hCO.2.2.2.1 v hv_lt hv_out
        obtain ⟨hx_lt, _, ux, hux_lt, hux_out, hux_c, hadj_x⟩ := ((hCO.2.2.2.2.2.2.2 _ hc_lt).2 x).mp hxN
        have hreach := (hCO.2.2.2.2.1 v hv_lt hv_out ux hux_lt hux_out).mp hux_c.symm
        have hsame : SameOffComp SZ.graph H v ux :=
          (sameOffComp_iff_induce_reachable hv_lt hvH hvZ).mpr ⟨hux_lt, hux_out, hreach⟩
        have hadj_SZ : SZ.graph.adj.Adj ux x :=
          deleteVertsGraph_adj_iff.mpr ⟨fun h => hux_out (Or.inr h), hH_noZ x (hH'_sub_H hxCore.1), hadj_x⟩
        obtain ⟨_, ex, hex, hjo_x⟩ := hadj_SZ
        rcases List.mem_iff_getElem.mp hex with ⟨jx, hjx, hgx⟩
        let B := compBridge SZ.graph H v
        have hjo_jx : Joins (SZ.graph.edge ⟨jx, hjx⟩) ux x := by
          change Joins (SZ.graph.edges[jx]'hjx) ux x; rw [hgx]; exact hjo_x
        have hB_br : IsHBridge SZ.graph H B :=
          Or.inr ⟨v, hv_lt, hvH, ⟨⟨jx, hjx⟩, ux, x, hsame, hH'_sub_H hxCore.1, hjo_jx⟩, rfl⟩
        have hx_att : x ∈ bridgeAttachments H B :=
          ⟨Or.inr ⟨hH'_sub_H hxCore.1, ⟨jx, hjx⟩, ux, hsame, hjo_jx⟩, hH'_sub_H hxCore.1⟩
        have hB_st : IsStripBridge SZ Q XQ YQ B := ⟨hB_br, ⟨x, hx_att, hxCore⟩⟩
        exact Or.inr ⟨B, hB_st, Or.inl (sameOffComp_refl _ _ v), fun h => hvH h.1⟩
  have hV_noZ : ∀ v ∈ V_st, v ∉ Z := fun v hv => by
    rcases (hV_iff v).mp hv with ⟨_, hvH' | ⟨_, hvZ, _⟩⟩
    · exact hH_noZ v (hH'_sub_H hvH')
    · exact hvZ
  refine ⟨hV_iff, ?_⟩
  intro e
  constructor
  · rintro ⟨he, hQ | ⟨huV, hvV, hnotBd⟩⟩
    · rcases hQ with ⟨q0, hq0, heq0⟩
      have hqp := hQ_paths q0 hq0
      rcases List.mem_iff_getElem.mp heq0 with ⟨k, hk, rfl⟩
      obtain ⟨hm, _, hjo⟩ := hqp.2.2.2.2 ⟨k, hk⟩
      have hk1 : k < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hk2 : k + 1 < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hmiss : edgeMissesZ S.graph Z (q0.edges[k]'hk) = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        refine ⟨hm, ?_⟩
        rw [List.getD_eq_getElem _ _ (by exact hm)]
        have hu := hQ_noZ q0 hq0 _ (List.getElem_mem hk1)
        have hv := hQ_noZ q0 hq0 _ (List.getElem_mem hk2)
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hjo
        have hjo' : Joins (S.graph.edges[q0.edges[k]'hk]'hm) (q0.verts[k]'hk1) (q0.verts[k + 1]'hk2) := hjo
        rcases hjo' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hu, hv⟩
        · rw [h1, h2]; exact ⟨hv, hu⟩
      refine ⟨he, hmiss, Or.inl ⟨canonicalLiftPath S.graph Z q0, List.mem_map.mpr ⟨q0, hq0, rfl⟩,
        List.mem_map.mpr ⟨q0.edges[k]'hk, List.getElem_mem hk, rfl⟩⟩⟩
    · have hmiss : edgeMissesZ S.graph Z e = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        exact ⟨he, hV_noZ _ huV, hV_noZ _ hvV⟩
      refine ⟨he, hmiss, ?_⟩
      let j' : Fin SZ.graph.m := ⟨delEdgeNewId S.graph Z e, delEdgeNewId_lt he hmiss⟩
      have hedge' : SZ.graph.edge j' = S.graph.edges.getD e (0, 0) :=
        (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem _ _ he).symm
      -- If `j' ∈ H'.edges`, done; otherwise it's a chord or component bridge edge with an end in `V_st \ Bd`!
      by_cases hj'H' : j'.1 ∈ H'.edges
      · exact Or.inl hj'H'
      · -- Reuse the exact case analysis of `edge_mem_stripSubgraph_of_isolated`
        have hstep_end : ∀ {u v : ℕ}, Joins (SZ.graph.edge j') u v → u ∈ V_st → u ∉ Bd → v ∈ V_st →
            j'.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := by
          intro u v hjo huSt huNotBd hvSt
          have hu_lt : u < S.graph.n := (hV_iff u).mp huSt |>.1
          have hv_lt : v < S.graph.n := (hV_iff v).mp hvSt |>.1
          by_cases huH : u ∈ H.verts
          · have huH' : u ∈ H'.verts := by
              rcases (hV_iff u).mp huSt with ⟨_, h | ⟨hnot, _⟩⟩
              · exact h
              · exact (hnot huH).elim
            by_cases hvH : v ∈ H.verts
            · have hvH' : v ∈ H'.verts := by
                rcases (hV_iff v).mp hvSt with ⟨_, h | ⟨hnot, _⟩⟩
                · exact h
                · exact (hnot hvH).elim
              let B := chordBridge SZ.graph j'.1 j'.2
              have hB_br : IsHBridge SZ.graph H B := Or.inl ⟨j'.1, j'.2, hj'H',
                by rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ huH; exact h1 ▸ hvH],
                by rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hvH; exact h2 ▸ huH], rfl⟩
              have hu_att : u ∈ bridgeAttachments H B := by
                refine ⟨?_, huH⟩
                rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl h1.symm
                · exact Or.inr h2.symm
              have hB_st : IsStripBridge SZ Q XQ YQ B := ⟨hB_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
              refine Or.inr ⟨B, hB_st, rfl, j'.2, ?_, ?_⟩
              · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ⟨Or.inl rfl, fun h => h.2 (h1 ▸ huH')⟩
                · exact ⟨Or.inl rfl, fun h => h.2 (h1 ▸ hvH')⟩
              · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact ⟨Or.inr rfl, fun h => h.2 (h2 ▸ hvH')⟩
                · exact ⟨Or.inr rfl, fun h => h.2 (h2 ▸ huH')⟩
            · let B := compBridge SZ.graph H v
              have hB_br : IsHBridge SZ.graph H B :=
                Or.inr ⟨v, hv_lt, hvH, ⟨j', v, u, sameOffComp_refl _ _ v, huH, hjo.symm⟩, rfl⟩
              have hu_att : u ∈ bridgeAttachments H B :=
                ⟨Or.inr ⟨huH, j', v, sameOffComp_refl _ _ v, hjo.symm⟩, huH⟩
              have hB_st : IsStripBridge SZ Q XQ YQ B := ⟨hB_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
              refine Or.inr ⟨B, hB_st, ⟨j'.2, ?_⟩, j'.2, ?_, ?_⟩
              · rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩
                · right; rw [h2]; exact sameOffComp_refl _ _ v
                · left; rw [h1]; exact sameOffComp_refl _ _ v
              · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ⟨h1 ▸ hu_att.1, fun h => h.2 (h1 ▸ huH')⟩
                · refine ⟨Or.inl (by rw [h1]; exact sameOffComp_refl _ _ v), fun h => hvH (h1 ▸ h.1)⟩
              · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩
                · refine ⟨Or.inl (by rw [h2]; exact sameOffComp_refl _ _ v), fun h => hvH (h2 ▸ h.1)⟩
                · exact ⟨h2 ▸ hu_att.1, fun h => h.2 (h2 ▸ huH')⟩
          · rcases huSt with huH' | ⟨B, hB, huB, _⟩
            · exact (huH (hH'_sub_H huH')).elim
            · rcases hB.1 with ⟨_, _, _, h1, h2, rfl⟩ | ⟨c, _, _, _, rfl⟩
              · rcases huB with rfl | rfl <;> exact (huH (by assumption)).elim
              · have hcu : SameOffComp SZ.graph H c u := by
                  rcases huB with h | ⟨h, _⟩
                  · exact h
                  · exact (huH h).elim
                have hv_in_B : v ∈ (trimBridge SZ.graph H H' (compBridge SZ.graph H c)).verts := by
                  by_cases hvH : v ∈ H.verts
                  · have hvH' : v ∈ H'.verts := by
                      rcases (hV_iff v).mp hvSt with ⟨_, h | ⟨hnot, _⟩⟩
                      · exact h
                      · exact (hnot hvH).elim
                    exact ⟨Or.inr ⟨hvH, j', u, hcu, hjo⟩, fun h => h.2 hvH'⟩
                  · by_cases huv : u = v
                    · subst huv; exact ⟨Or.inl hcu, fun h => huH h.1⟩
                    · have hadj_uv : SZ.graph.adj.Adj u v := ⟨huv, SZ.graph.edge j', List.getElem_mem j'.2, hjo⟩
                      exact ⟨Or.inl (Relation.ReflTransGen.tail hcu ⟨hu_lt, hv_lt, huH, hvH, hadj_uv⟩), fun h => hvH h.1⟩
                refine Or.inr ⟨compBridge SZ.graph H c, hB, ⟨j'.2, ?_⟩, j'.2, ?_, ?_⟩
                · rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl (h1 ▸ hcu)
                  · exact Or.inr (h2 ▸ hcu)
                · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ⟨h1 ▸ Or.inl hcu, fun h => huH (h1 ▸ h.1)⟩
                  · exact h1 ▸ hv_in_B
                · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact h2 ▸ hv_in_B
                  · exact ⟨h2 ▸ Or.inl hcu, fun h => huH (h2 ▸ h.1)⟩
        rcases hnotBd with huNotBd | hvNotBd
        · exact hstep_end (hedge'.symm ▸ Or.inl ⟨rfl, rfl⟩) huV huNotBd hvV
        · exact hstep_end (hedge'.symm ▸ Or.inr ⟨rfl, rfl⟩) hvV hvNotBd huV
  · rintro ⟨he, hmiss, hj_st⟩
    refine ⟨he, ?_⟩
    rcases hj_st with hjH' | ⟨B, hB, hjB, hlt, h1, h2⟩
    · left
      rcases hjH' with ⟨q, hq, heq⟩
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      rcases List.mem_map.mp heq with ⟨e0, he0, hdeq⟩
      have hqp := hQ_paths q0 hq0
      rcases List.mem_iff_getElem.mp he0 with ⟨k, hk, rfl⟩
      obtain ⟨hm0, _, hjo0⟩ := hqp.2.2.2.2 ⟨k, hk⟩
      have hk1 : k < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hk2 : k + 1 < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hmiss0 : edgeMissesZ S.graph Z (q0.edges[k]'hk) = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        refine ⟨hm0, ?_⟩
        rw [List.getD_eq_getElem _ _ (by exact hm0)]
        have hu := hQ_noZ q0 hq0 _ (List.getElem_mem hk1)
        have hv := hQ_noZ q0 hq0 _ (List.getElem_mem hk2)
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hjo0
        have hjo0' : Joins (S.graph.edges[q0.edges[k]'hk]'hm0) (q0.verts[k]'hk1) (q0.verts[k + 1]'hk2) := hjo0
        rcases hjo0' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hu, hv⟩
        · rw [h1, h2]; exact ⟨hv, hu⟩
      have he0_eq : q0.edges[k]'hk = e := by
        calc q0.edges[k]'hk = (delEdgeOrig S.graph Z).getD (delEdgeNewId S.graph Z (q0.edges[k]'hk)) 0 :=
              (delEdgeOrig_getD_delEdgeNewId hm0 hmiss0).symm
          _ = (delEdgeOrig S.graph Z).getD (delEdgeNewId S.graph Z e) 0 := by rw [hdeq]
          _ = e := delEdgeOrig_getD_delEdgeNewId he hmiss
      exact ⟨q0, hq0, he0_eq ▸ List.getElem_mem hk⟩
    · right
      have hedge_eq : SZ.graph.edge ⟨delEdgeNewId S.graph Z e, hlt⟩ = S.graph.edges.getD e (0, 0) :=
        (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem _ _ he).symm
      rw [hedge_eq] at h1 h2
      refine ⟨Or.inr ⟨B, hB, h1⟩, Or.inr ⟨B, hB, h2⟩, ?_⟩
      rcases hB.1 with ⟨e', he', _, _, _, rfl⟩ | ⟨c, _, hc_out, _, rfl⟩
      · have he_eq : delEdgeNewId S.graph Z e = e' := hjB
        obtain ⟨x, ⟨hxB, _⟩, hxCore⟩ := hB.2
        have hx_end : x = (S.graph.edges.getD e (0, 0)).1 ∨ x = (S.graph.edges.getD e (0, 0)).2 := by
          have : SZ.graph.edge ⟨e', he'⟩ = S.graph.edges.getD e (0, 0) := by
            have hfin : (⟨e', he'⟩ : Fin SZ.graph.m) = ⟨delEdgeNewId S.graph Z e, hlt⟩ := Fin.ext he_eq.symm
            rw [hfin, hedge_eq]
          rw [← this]; exact hxB
        rcases hx_end with rfl | rfl
        · exact Or.inl hxCore.2
        · exact Or.inr hxCore.2
      · obtain ⟨_, hmem_c⟩ := hjB
        have hnotBd_of_out : ∀ w, SameOffComp SZ.graph H c w → w ∉ Bd := fun w hcw hwBd => by
          have hwH : w ∈ H.verts := by
            rcases hwBd with ⟨P0, hP0, hv⟩ | ⟨P0, hP0, hv⟩
            · exact Or.inl ⟨P0, List.mem_of_head? hP0, hv⟩
            · exact Or.inl ⟨P0, List.mem_of_getLast? hP0, hv⟩
          cases hcw with
          | refl => exact hc_out hwH
          | tail _ hst => exact hst.2.2.2.1 hwH
        rw [hedge_eq] at hmem_c
        rcases hmem_c with hc1 | hc2
        · exact Or.inl (hnotBd_of_out _ hc1)
        · exact Or.inr (hnotBd_of_out _ hc2)

/-! ## 3. Mask-filtered subgraph `maskSubGraph`, strip society isomorphism, and rendition lifting -/

/-- Original edge indices selected by an edge mask `M_E` of length `G.m`. -/
def maskOrigE (G : Graph) (M_E : List ℕ) : List ℕ :=
  (List.range G.m).filter fun e => decide (M_E.getD e 0 ≠ 0)

/-- Renumbered subgraph keeping vertices with `M_V[v] ≠ 0` and edges with `M_E[e] ≠ 0`. -/
def maskSubGraph (G : Graph) (M_V M_E : List ℕ) : Graph where
  n := (subOrigV G.n (markPred M_V)).length
  edges := (maskOrigE G M_E).map fun e =>
    (subNewId (markPred M_V) (G.edges.getD e (0, 0)).1,
     subNewId (markPred M_V) (G.edges.getD e (0, 0)).2)

/-- Renumbered strip society `(maskSubGraph G M_V M_E, (XQ ++ YQ).map newId)`. -/
def stripRenumberedSociety (G : Graph) (M_V M_E XQ YQ : List ℕ) : Society where
  graph := maskSubGraph G M_V M_E
  sites := (XQ ++ YQ).map (subNewId (markPred M_V))

lemma maskOrigE_length_le (G : Graph) (M_E : List ℕ) : (maskOrigE G M_E).length ≤ G.m := by
  unfold maskOrigE
  calc ((List.range G.m).filter _).length ≤ (List.range G.m).length := List.length_filter_le _ _
    _ = G.m := List.length_range

lemma maskSubGraph_m (G : Graph) (M_V M_E : List ℕ) :
    (maskSubGraph G M_V M_E).m = (maskOrigE G M_E).length := by
  simp [maskSubGraph, Graph.m]

lemma maskOrigE_getD_lt_and_pred {G : Graph} {M_E : List ℕ} {k : ℕ}
    (hk : k < (maskOrigE G M_E).length) :
    (maskOrigE G M_E).getD k 0 < G.m ∧ M_E.getD ((maskOrigE G M_E).getD k 0) 0 ≠ 0 := by
  have h := subOrigV_getD_lt_and_pred (n := G.m) (P := fun e => decide (M_E.getD e 0 ≠ 0)) hk
  exact ⟨h.1, of_decide_eq_true h.2⟩

lemma maskOrigE_nodup (G : Graph) (M_E : List ℕ) : (maskOrigE G M_E).Nodup :=
  subOrigV_nodup G.m _

lemma maskSubGraph_isValid {G : Graph} (hG : G.IsValid) {M_V M_E : List ℕ}
    (hclosed : ∀ e < G.m, M_E.getD e 0 ≠ 0 →
      M_V.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (G.edges.getD e (0, 0)).2 0 ≠ 0) :
    (maskSubGraph G M_V M_E).IsValid := by
  intro pair hpair
  rcases List.mem_map.mp hpair with ⟨e, he, rfl⟩
  rw [maskOrigE, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  have hlt := hG (G.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1)
  obtain ⟨h1, h2⟩ := hclosed e he.1 he.2
  exact ⟨subNewId_lt hlt.1 (decide_eq_true h1), subNewId_lt hlt.2 (decide_eq_true h2)⟩

lemma stripRenumberedSociety_isValid {S : Society} (hS : S.IsValid)
    {M_V M_E XQ YQ : List ℕ}
    (hclosed : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 →
      M_V.getD (S.graph.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (S.graph.edges.getD e (0, 0)).2 0 ≠ 0)
    (hXY_nd : (XQ ++ YQ).Nodup)
    (hXY_mem : ∀ v ∈ XQ ++ YQ, v < S.graph.n ∧ M_V.getD v 0 ≠ 0) :
    (stripRenumberedSociety S.graph M_V M_E XQ YQ).IsValid := by
  refine ⟨maskSubGraph_isValid hS.1 hclosed, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hXY_nd
    intro a ha b hb hab
    obtain ⟨ha_lt, ha_m⟩ := hXY_mem a ha
    obtain ⟨hb_lt, hb_m⟩ := hXY_mem b hb
    calc a = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) a) 0 :=
          (subOrigV_getD_subNewId ha_lt (decide_eq_true ha_m)).symm
      _ = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) b) 0 := by rw [hab]
      _ = b := subOrigV_getD_subNewId hb_lt (decide_eq_true hb_m)
  · intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    obtain ⟨hv_lt, hv_m⟩ := hXY_mem v hv
    exact subNewId_lt hv_lt (decide_eq_true hv_m)

private lemma list_map_idxOf_inj {l : List ℕ} {f : ℕ → ℕ}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) {a : ℕ} (ha : a ∈ l) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · simp
    · by_cases hax : a = x
      · subst hax; simp
      · have hfax : f a ≠ f x := fun h => hax (hinj a (List.mem_cons_of_mem _ hxs) x List.mem_cons_self h)
        rw [List.idxOf_cons_ne _ hfax.symm, List.idxOf_cons_ne _ (Ne.symm hax)]
        exact congrArg Nat.succ (ih (fun p hp q hq => hinj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) hxs)

private lemma crosses_map_inj {l : List ℕ} {f : ℕ → ℕ}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b)
    {u₁ u₂ v₁ v₂ : ℕ} (hu1 : u₁ ∈ l) (hu2 : u₂ ∈ l) (hv1 : v₁ ∈ l) (hv2 : v₂ ∈ l) :
    Crosses (l.map f) (f u₁) (f u₂) (f v₁) (f v₂) ↔ Crosses l u₁ u₂ v₁ v₂ := by
  simp only [Crosses, CyclicBetween,
    list_map_idxOf_inj hinj hu1, list_map_idxOf_inj hinj hu2,
    list_map_idxOf_inj hinj hv1, list_map_idxOf_inj hinj hv2]

/-- The renumbered strip society has a proper cross iff `stripSociety SZ Q XQ YQ` does, and admits
an ordinary rendition iff `IsFlatTransaction SZ Q XQ YQ`. -/
theorem stripRenumberedSociety_iff_flat
    {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    {Q : Transaction} {XQ YQ : List ℕ}
    (hP : IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ)
    {M_V M_E : List ℕ}
    (hMV_iff : ∀ v < S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts)
    (hME_iff : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ S.graph Z e = true),
        delEdgeNewId S.graph Z e ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges) :
    let SZ := deleteVertsSociety S Z
    let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
    S_st.IsValid ∧
    (S_st.HasProperCross ↔ (stripSociety SZ Q XQ YQ).HasProperCross) ∧
    (S_st.HasOrdinaryRendition ↔ IsFlatTransaction SZ Q XQ YQ) := by
  intro SZ S_st
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hSt_sub := stripSubgraph_isSubgraphOf hSZ hP
  have hSt_val := stripSociety_isValid hSZ hP
  have hclosed : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 →
      M_V.getD (S.graph.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (S.graph.edges.getD e (0, 0)).2 0 ≠ 0 := by
    intro e he hme
    obtain ⟨hmiss, heSt⟩ := (hME_iff e he).mp hme
    obtain ⟨hlt, h1, h2⟩ := hSt_sub.2 _ heSt
    have hedge : SZ.graph.edge ⟨delEdgeNewId S.graph Z e, hlt⟩ = S.graph.edges.getD e (0, 0) :=
      (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem S.graph.edges (0, 0) he).symm
    have hlt_S := hS.1 (S.graph.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he)
    rw [hedge] at h1 h2
    exact ⟨(hMV_iff _ hlt_S.1).mpr h1, (hMV_iff _ hlt_S.2).mpr h2⟩
  have hXY_mem : ∀ v ∈ XQ ++ YQ, v < S.graph.n ∧ M_V.getD v 0 ≠ 0 := fun v hv => by
    have hv_lt : v < S.graph.n := hSt_val.2.2 v hv
    refine ⟨hv_lt, (hMV_iff v hv_lt).mpr (Or.inl (Or.inr (List.mem_append.mp hv)))⟩
  have hSst_val : S_st.IsValid := stripRenumberedSociety_isValid hS hclosed hSt_val.2.1 hXY_mem
  have hMV_inj : ∀ a ∈ XQ ++ YQ, ∀ b ∈ XQ ++ YQ,
      subNewId (markPred M_V) a = subNewId (markPred M_V) b → a = b := fun a ha b hb hab => by
    obtain ⟨ha_lt, ha_m⟩ := hXY_mem a ha
    obtain ⟨hb_lt, hb_m⟩ := hXY_mem b hb
    calc a = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) a) 0 :=
          (subOrigV_getD_subNewId ha_lt (decide_eq_true ha_m)).symm
      _ = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) b) 0 := by rw [hab]
      _ = b := subOrigV_getD_subNewId hb_lt (decide_eq_true hb_m)
  -- Forward and backward path transport between `S_st` and `stripSociety SZ Q XQ YQ`
  have hcross_iff : S_st.HasCross ↔ (stripSociety SZ Q XQ YQ).HasCross := by
    let origV := subOrigV S.graph.n (markPred M_V)
    let origE := maskOrigE S.graph M_E
    constructor
    · -- `S_st.HasCross → (stripSociety SZ Q XQ YQ).HasCross`
      have hlift : ∀ P' : Path,
          P'.IsPathIn S_st.graph {v | v < S_st.graph.n} {e | e < S_st.graph.m} →
          ∃ P : Path, P.verts = P'.verts.map (fun u => origV.getD u 0) ∧
            P.IsPathIn (stripSociety SZ Q XQ YQ).graph {v | v < S.graph.n}
              {e | e < (stripSociety SZ Q XQ YQ).graph.m} ∧
            P.first = origV.getD P'.first 0 ∧ P.last = origV.getD P'.last 0 := by
        intro P' hP'
        have hstep : ∀ i : Fin P'.edges.length,
            ∃ k : Fin (stripSociety SZ Q XQ YQ).graph.m,
              (stripSociety SZ Q XQ YQ).graph.edge k =
                (origV.getD (S_st.graph.edge ⟨P'.edges[i], (hP'.2.2.2.2 i).1⟩).1 0,
                 origV.getD (S_st.graph.edge ⟨P'.edges[i], (hP'.2.2.2.2 i).1⟩).2 0) := by
          intro i
          have hlt := (hP'.2.2.2.2 i).1
          have hlt_oe : P'.edges[i] < origE.length := by simpa [S_st, stripRenumberedSociety, maskSubGraph_m, origE] using hlt
          obtain ⟨he_lt, he_m⟩ := maskOrigE_getD_lt_and_pred hlt_oe
          wr_set e := origE.getD P'.edges[i] 0
          obtain ⟨hmiss, heSt⟩ := (hME_iff e he_lt).mp he_m
          have hmem : SZ.graph.edge ⟨delEdgeNewId S.graph Z e, delEdgeNewId_lt he_lt hmiss⟩ ∈
              (stripSociety SZ Q XQ YQ).graph.edges := by
            classical
            unfold stripSociety; dsimp only; rw [List.mem_filterMap]
            exact ⟨⟨delEdgeNewId S.graph Z e, delEdgeNewId_lt he_lt hmiss⟩, List.mem_finRange _,
              by rw [ite_eq_left (decide_eq_true heSt)]⟩
          rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
          refine ⟨⟨k, hk⟩, hgk.trans ?_⟩
          change (deleteVertsGraph S.graph Z).edge ⟨delEdgeNewId S.graph Z e, delEdgeNewId_lt he_lt hmiss⟩ = _
          rw [deleteVertsGraph_edge_delEdgeNewId he_lt hmiss]
          have hSedge : S_st.graph.edge ⟨P'.edges[i], hlt⟩ =
              (subNewId (markPred M_V) (S.graph.edges.getD e (0, 0)).1,
               subNewId (markPred M_V) (S.graph.edges.getD e (0, 0)).2) := by
            change S_st.graph.edges[P'.edges[i]]'hlt = _
            simp only [S_st, stripRenumberedSociety, maskSubGraph, List.getElem_map]
            rw [← List.getD_eq_getElem _ 0 hlt_oe]
          rw [hSedge]
          obtain ⟨h1m, h2m⟩ := hclosed e he_lt he_m
          have hltS := hS.1 (S.graph.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt)
          rw [subOrigV_getD_subNewId hltS.1 (decide_eq_true h1m),
              subOrigV_getD_subNewId hltS.2 (decide_eq_true h2m)]
          change S.graph.edges[e]'he_lt = _
          rw [List.getD_eq_getElem _ _ he_lt]
        let P : Path := ⟨P'.verts.map (fun u => origV.getD u 0), List.ofFn fun i : Fin P'.edges.length => (hstep i).choose.1⟩
        refine ⟨P, rfl, ⟨mt List.map_eq_nil_iff.mp hP'.1, ?_, by simp [P, hP'.2.2.1], ?_, ?_⟩, ?_, ?_⟩
        · refine List.Nodup.map_on ?_ hP'.2.1
          intro a ha b hb hab
          have ha' : a < origV.length := hP'.2.2.2.1 a ha
          have hb' : b < origV.length := hP'.2.2.2.1 b hb
          calc a = subNewId (markPred M_V) (origV.getD a 0) := (subNewId_subOrigV_getD ha').symm
            _ = subNewId (markPred M_V) (origV.getD b 0) := by rw [hab]
            _ = b := subNewId_subOrigV_getD hb'
        · intro v hv
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact (subOrigV_getD_lt_and_pred (hP'.2.2.2.1 u hu)).1
        · intro ⟨i, hi⟩
          have hi' : i < P'.edges.length := by simpa [P] using hi
          have hget : P.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P]
          have hlt := (hstep ⟨i, hi'⟩).choose.2
          refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
          have hge : (stripSociety SZ Q XQ YQ).graph.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩ =
              (stripSociety SZ Q XQ YQ).graph.edge (hstep ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
          have hi1 : i < P'.verts.length := by have := hP'.2.2.1; wr_omega
          have hi2 : i + 1 < P'.verts.length := by have := hP'.2.2.1; wr_omega
          have hv1 : P.verts.getD i 0 = origV.getD (P'.verts.getD i 0) 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [P, hi1]), List.getD_eq_getElem _ _ hi1]; simp [P]
          have hv2 : P.verts.getD (i + 1) 0 = origV.getD (P'.verts.getD (i + 1) 0) 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [P, hi2]), List.getD_eq_getElem _ _ hi2]; simp [P]
          change Joins ((stripSociety SZ Q XQ YQ).graph.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩) _ _
          rw [hge, (hstep ⟨i, hi'⟩).choose_spec, hv1, hv2]
          rcases (hP'.2.2.2.2 ⟨i, hi'⟩).2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨congrArg (fun x => origV.getD x 0) ha, congrArg (fun x => origV.getD x 0) hb⟩
          · exact Or.inr ⟨congrArg (fun x => origV.getD x 0) ha, congrArg (fun x => origV.getD x 0) hb⟩
        · cases hpv : P'.verts with | nil => exact (hP'.1 hpv).elim | cons a _ => simp [P, Path.first, hpv]
        · have hgd : ∀ l : List ℕ, l ≠ [] → (l.map fun u => origV.getD u 0).getLastD 0 = origV.getD (l.getLastD 0) 0 := by
            intro l hl; induction l with
            | nil => exact (hl rfl).elim
            | cons a t ih => cases t with | nil => rfl | cons b t' => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
          exact hgd P'.verts hP'.1
      rintro ⟨Q1, Q2, hQ1, hQ2, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
      obtain ⟨P1, hP1v, hP1p, hP1f, hP1l⟩ := hlift Q1 hQ1
      obtain ⟨P2, hP2v, hP2p, hP2f, hP2l⟩ := hlift Q2 hQ2
      have hback : ∀ u ∈ S_st.sites, ∃ v ∈ XQ ++ YQ, u = subNewId (markPred M_V) v ∧ origV.getD u 0 = v := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        obtain ⟨hv_lt, hv_m⟩ := hXY_mem v hv
        exact ⟨v, hv, rfl, subOrigV_getD_subNewId hv_lt (decide_eq_true hv_m)⟩
      obtain ⟨a1, ha1, hu_a1, ho_a1⟩ := hback _ hf1
      obtain ⟨b1, hb1, hu_b1, ho_b1⟩ := hback _ hl1
      obtain ⟨a2, ha2, hu_a2, ho_a2⟩ := hback _ hf2
      obtain ⟨b2, hb2, hu_b2, ho_b2⟩ := hback _ hl2
      refine ⟨P1, P2, hP1p, hP2p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv1 hv2
        rw [hP1v, List.mem_map] at hv1; rw [hP2v, List.mem_map] at hv2
        obtain ⟨u1, hu1, rfl⟩ := hv1; obtain ⟨u2, hu2, heq⟩ := hv2
        have hu_eq : u1 = u2 := by
          calc u1 = subNewId (markPred M_V) (origV.getD u1 0) := (subNewId_subOrigV_getD (hQ1.2.2.2.1 u1 hu1)).symm
            _ = subNewId (markPred M_V) (origV.getD u2 0) := by rw [heq]
            _ = u2 := subNewId_subOrigV_getD (hQ2.2.2.2.1 u2 hu2)
        exact hdisj u1 hu1 (hu_eq ▸ hu2)
      · rw [hP1f, hP1l, ho_a1, ho_b1]; intro h; exact hne1 (hu_a1.trans (h ▸ hu_b1.symm))
      · rw [hP2f, hP2l, ho_a2, ho_b2]; intro h; exact hne2 (hu_a2.trans (h ▸ hu_b2.symm))
      · rw [hP1f, ho_a1]; exact ha1
      · rw [hP1l, ho_b1]; exact hb1
      · rw [hP2f, ho_a2]; exact ha2
      · rw [hP2l, ho_b2]; exact hb2
      · rw [hP1f, hP1l, hP2f, hP2l, ho_a1, ho_b1, ho_a2, ho_b2]
        rw [hu_a1, hu_b1, hu_a2, hu_b2] at hcr
        exact (crosses_map_inj hMV_inj ha1 hb1 ha2 hb2).mp hcr
    · -- `(stripSociety SZ Q XQ YQ).HasCross → S_st.HasCross`
      have hproj : ∀ P : Path,
          P.IsPathIn (stripSociety SZ Q XQ YQ).graph {v | v < S.graph.n}
            {e | e < (stripSociety SZ Q XQ YQ).graph.m} →
          P.first ∈ XQ ++ YQ →
          ∃ P' : Path, P'.verts = P.verts.map (subNewId (markPred M_V)) ∧
            P'.IsPathIn S_st.graph {v | v < S_st.graph.n} {e | e < S_st.graph.m} ∧
            P'.first = subNewId (markPred M_V) P.first ∧ P'.last = subNewId (markPred M_V) P.last := by
        intro P hP hfP
        have hv_mem : ∀ v ∈ P.verts, v < S.graph.n ∧ M_V.getD v 0 ≠ 0 := by
          intro v hv
          rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
          by_cases hlen1 : P.verts.length = 1
          · have h0 : idx = 0 := by wr_omega
            subst h0
            have : P.verts[0]'hidx = P.first := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_some_head hP.1, List.head_eq_getElem_zero]; rfl
            rw [this]; exact hXY_mem _ hfP
          · have he_idx : ∃ k : Fin P.edges.length, P.verts[idx]'hidx = P.verts.getD k.1 0 ∨ P.verts[idx]'hidx = P.verts.getD (k.1 + 1) 0 := by
              have hle := hP.2.2.1
              by_cases h0 : idx < P.edges.length
              · exact ⟨⟨idx, h0⟩, Or.inl (List.getD_eq_getElem _ _ hidx).symm⟩
              · exact ⟨⟨idx - 1, by wr_omega⟩, Or.inr (by
                  have h1 : idx - 1 + 1 = idx := by wr_omega
                  simp only [h1]; exact (List.getD_eq_getElem _ _ hidx).symm)⟩
            obtain ⟨k, hk_end⟩ := he_idx
            obtain ⟨hm, _, hjo⟩ := hP.2.2.2.2 k
            have hmemE : (stripSociety SZ Q XQ YQ).graph.edge ⟨P.edges[k], hm⟩ ∈
                (stripSociety SZ Q XQ YQ).graph.edges := List.getElem_mem hm
            classical
            unfold stripSociety at hmemE; dsimp only at hmemE; rw [List.mem_filterMap] at hmemE
            rcases hmemE with ⟨jSZ, _, hjSZ⟩
            split_ifs at hjSZ with hdec
            have hjSt : jSZ.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := of_decide_eq_true hdec
            have heq_e := Option.some.inj hjSZ
            obtain ⟨_, h1, h2⟩ := hSt_sub.2 _ hjSt
            rw [heq_e] at h1 h2
            have hvSt : P.verts[idx]'hidx ∈ (stripSubgraph SZ Q XQ YQ).verts := by
              rcases hk_end with he | he <;> rw [he] <;> rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact ha ▸ h1
              · exact hb ▸ h2
              · exact hb ▸ h2
              · exact ha ▸ h1
            have hv_lt := hP.2.2.2.1 _ (List.getElem_mem hidx)
            exact ⟨hv_lt, (hMV_iff _ hv_lt).mpr hvSt⟩
        have hstep : ∀ i : Fin P.edges.length,
            ∃ k : Fin S_st.graph.m,
              Joins (S_st.graph.edge k) (subNewId (markPred M_V) (P.verts.getD i 0))
                (subNewId (markPred M_V) (P.verts.getD (i + 1) 0)) := by
          intro i
          obtain ⟨hm, _, hjo⟩ := hP.2.2.2.2 i
          have hmemE : (stripSociety SZ Q XQ YQ).graph.edge ⟨P.edges[i], hm⟩ ∈
              (stripSociety SZ Q XQ YQ).graph.edges := List.getElem_mem hm
          classical
          unfold stripSociety at hmemE; dsimp only at hmemE; rw [List.mem_filterMap] at hmemE
          rcases hmemE with ⟨jSZ, _, hjSZ⟩
          split_ifs at hjSZ with hdec
          have hjSt : jSZ.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := of_decide_eq_true hdec
          have heq_e := Option.some.inj hjSZ
          have hlt_orig := delEdgeOrig_getD_lt_and_miss jSZ.2
          wr_set e := (delEdgeOrig S.graph Z).getD jSZ.1 0
          have he_m : M_E.getD e 0 ≠ 0 := (hME_iff e hlt_orig.1).mpr
            ⟨hlt_orig.2, by rwa [delEdgeNewId_delEdgeOrig_getD jSZ.2]⟩
          have he_in : e ∈ maskOrigE S.graph M_E := by
            rw [maskOrigE, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hlt_orig.1, he_m⟩
          rcases List.mem_iff_getElem.mp he_in with ⟨k, hk, hgk⟩
          have hk' : k < S_st.graph.m := by simpa [S_st, stripRenumberedSociety, maskSubGraph_m] using hk
          refine ⟨⟨k, hk'⟩, ?_⟩
          have hSedge : S_st.graph.edge ⟨k, hk'⟩ =
              (subNewId (markPred M_V) (S.graph.edges.getD e (0, 0)).1,
               subNewId (markPred M_V) (S.graph.edges.getD e (0, 0)).2) := by
            change S_st.graph.edges[k]'hk' = _
            simp only [S_st, stripRenumberedSociety, maskSubGraph, List.getElem_map]
            rw [hgk]
          have hSZedge : S.graph.edges.getD e (0, 0) = (stripSociety SZ Q XQ YQ).graph.edge ⟨P.edges[i], hm⟩ :=
            (deleteVertsGraph_edge_eq_delEdgeOrig jSZ.2).symm.trans heq_e
          rw [hSedge, hSZedge]
          rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨congrArg (subNewId (markPred M_V)) ha, congrArg (subNewId (markPred M_V)) hb⟩
          · exact Or.inr ⟨congrArg (subNewId (markPred M_V)) ha, congrArg (subNewId (markPred M_V)) hb⟩
        let P' : Path := ⟨P.verts.map (subNewId (markPred M_V)), List.ofFn fun i : Fin P.edges.length => (hstep i).choose.1⟩
        refine ⟨P', rfl, ⟨mt List.map_eq_nil_iff.mp hP.1, ?_, by simp [P', hP.2.2.1], ?_, ?_⟩, ?_, ?_⟩
        · refine List.Nodup.map_on ?_ hP.2.1
          intro a ha b hb hab
          obtain ⟨ha_lt, ha_m⟩ := hv_mem a ha; obtain ⟨hb_lt, hb_m⟩ := hv_mem b hb
          calc a = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) a) 0 :=
                (subOrigV_getD_subNewId ha_lt (decide_eq_true ha_m)).symm
            _ = (subOrigV S.graph.n (markPred M_V)).getD (subNewId (markPred M_V) b) 0 := by rw [hab]
            _ = b := subOrigV_getD_subNewId hb_lt (decide_eq_true hb_m)
        · intro u hu
          rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
          obtain ⟨hv_lt, hv_m⟩ := hv_mem v hv
          exact subNewId_lt hv_lt (decide_eq_true hv_m)
        · intro ⟨i, hi⟩
          have hi' : i < P.edges.length := by simpa [P'] using hi
          have hget : P'.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P']
          have hlt := (hstep ⟨i, hi'⟩).choose.2
          refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
          have hge : S_st.graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩ = S_st.graph.edge (hstep ⟨i, hi'⟩).choose := by
            congr 1; exact Fin.ext hget
          have hi1 : i < P.verts.length := by have := hP.2.2.1; wr_omega
          have hi2 : i + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
          have hv1 : P'.verts.getD i 0 = subNewId (markPred M_V) (P.verts.getD i 0) := by
            rw [List.getD_eq_getElem _ _ (by simp [P', hi1]), List.getD_eq_getElem _ _ hi1]; simp [P']
          have hv2 : P'.verts.getD (i + 1) 0 = subNewId (markPred M_V) (P.verts.getD (i + 1) 0) := by
            rw [List.getD_eq_getElem _ _ (by simp [P', hi2]), List.getD_eq_getElem _ _ hi2]; simp [P']
          change Joins (S_st.graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩) _ _
          rw [hge, hv1, hv2]; exact (hstep ⟨i, hi'⟩).choose_spec
        · cases hpv : P.verts with | nil => exact (hP.1 hpv).elim | cons a _ => simp [P', Path.first, hpv]
        · have hgd : ∀ l : List ℕ, l ≠ [] → (l.map (subNewId (markPred M_V))).getLastD 0 = subNewId (markPred M_V) (l.getLastD 0) := by
            intro l hl; induction l with
            | nil => exact (hl rfl).elim
            | cons a t ih => cases t with | nil => rfl | cons b t' => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
          exact hgd P.verts hP.1
      rintro ⟨P1, P2, hP1, hP2, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
      obtain ⟨Q1, hQ1v, hQ1p, hQ1f, hQ1l⟩ := hproj P1 hP1 hf1
      obtain ⟨Q2, hQ2v, hQ2p, hQ2f, hQ2l⟩ := hproj P2 hP2 hf2
      refine ⟨Q1, Q2, hQ1p, hQ2p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu1 hu2
        rw [hQ1v, List.mem_map] at hu1; rw [hQ2v, List.mem_map] at hu2
        obtain ⟨v1, hv1, rfl⟩ := hu1; obtain ⟨v2, hv2, heq⟩ := hu2
        have hv1_lt := hP1.2.2.2.1 v1 hv1; have hv2_lt := hP2.2.2.2.1 v2 hv2
        have hv1_m : M_V.getD v1 0 ≠ 0 := by
          have : subNewId (markPred M_V) v1 < S_st.graph.n := hQ1p.2.2.2.1 _ (hQ1v ▸ List.mem_map.mpr ⟨v1, hv1, rfl⟩)
          -- `v1` is in `P1.verts`, whose endpoints are in `XQ ++ YQ` and edges in `stripSubgraph`
          by_cases h1 : P1.verts.length = 1
          · rcases List.mem_iff_getElem.mp hv1 with ⟨idx, hidx, rfl⟩
            have h0 : idx = 0 := by wr_omega
            subst h0
            have : P1.verts[0]'hidx = P1.first := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_some_head hP1.1, List.head_eq_getElem_zero]; rfl
            exact (hXY_mem _ (this ▸ hf1)).2
          · rcases List.mem_iff_getElem.mp hv1 with ⟨idx, hidx, rfl⟩
            have hle := hP1.2.2.1
            have hk : ∃ k : Fin P1.edges.length, P1.verts[idx]'hidx = P1.verts.getD k.1 0 ∨ P1.verts[idx]'hidx = P1.verts.getD (k.1 + 1) 0 := by
              by_cases h0 : idx < P1.edges.length
              · exact ⟨⟨idx, h0⟩, Or.inl (List.getD_eq_getElem _ _ hidx).symm⟩
              · exact ⟨⟨idx - 1, by wr_omega⟩, Or.inr (by
                  have h1' : idx - 1 + 1 = idx := by wr_omega
                  simp only [h1']; exact (List.getD_eq_getElem _ _ hidx).symm)⟩
            obtain ⟨k, hke⟩ := hk; obtain ⟨hm, _, hjo⟩ := hP1.2.2.2.2 k
            have hmemE : (stripSociety SZ Q XQ YQ).graph.edge ⟨P1.edges[k], hm⟩ ∈ (stripSociety SZ Q XQ YQ).graph.edges := List.getElem_mem hm
            classical
            unfold stripSociety at hmemE; dsimp only at hmemE; rw [List.mem_filterMap] at hmemE
            rcases hmemE with ⟨jSZ, _, hjSZ⟩; split_ifs at hjSZ with hdec
            obtain ⟨_, ha, hb⟩ := hSt_sub.2 _ (of_decide_eq_true hdec)
            rw [Option.some.inj hjSZ] at ha hb
            exact (hMV_iff _ hv1_lt).mpr (by rcases hke with h | h <;> rw [h] <;> rcases hjo with ⟨p, q⟩ | ⟨p, q⟩ <;> [exact p ▸ ha; exact q ▸ hb; exact q ▸ hb; exact p ▸ ha])
        have hv2_m : M_V.getD v2 0 ≠ 0 := by
          by_cases h2 : P2.verts.length = 1
          · rcases List.mem_iff_getElem.mp hv2 with ⟨idx, hidx, rfl⟩
            have h0 : idx = 0 := by wr_omega
            subst h0
            have : P2.verts[0]'hidx = P2.first := by
              unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_some_head hP2.1, List.head_eq_getElem_zero]; rfl
            exact (hXY_mem _ (this ▸ hf2)).2
          · rcases List.mem_iff_getElem.mp hv2 with ⟨idx, hidx, rfl⟩
            have hle := hP2.2.2.1
            have hk : ∃ k : Fin P2.edges.length, P2.verts[idx]'hidx = P2.verts.getD k.1 0 ∨ P2.verts[idx]'hidx = P2.verts.getD (k.1 + 1) 0 := by
              by_cases h0 : idx < P2.edges.length
              · exact ⟨⟨idx, h0⟩, Or.inl (List.getD_eq_getElem _ _ hidx).symm⟩
              · exact ⟨⟨idx - 1, by wr_omega⟩, Or.inr (by
                  have h1' : idx - 1 + 1 = idx := by wr_omega
                  simp only [h1']; exact (List.getD_eq_getElem _ _ hidx).symm)⟩
            obtain ⟨k, hke⟩ := hk; obtain ⟨hm, _, hjo⟩ := hP2.2.2.2.2 k
            have hmemE : (stripSociety SZ Q XQ YQ).graph.edge ⟨P2.edges[k], hm⟩ ∈ (stripSociety SZ Q XQ YQ).graph.edges := List.getElem_mem hm
            classical
            unfold stripSociety at hmemE; dsimp only at hmemE; rw [List.mem_filterMap] at hmemE
            rcases hmemE with ⟨jSZ, _, hjSZ⟩; split_ifs at hjSZ with hdec
            obtain ⟨_, ha, hb⟩ := hSt_sub.2 _ (of_decide_eq_true hdec)
            rw [Option.some.inj hjSZ] at ha hb
            exact (hMV_iff _ hv2_lt).mpr (by rcases hke with h | h <;> rw [h] <;> rcases hjo with ⟨p, q⟩ | ⟨p, q⟩ <;> [exact p ▸ ha; exact q ▸ hb; exact q ▸ hb; exact p ▸ ha])
        have hv_eq : v1 = v2 := by
          calc v1 = origV.getD (subNewId (markPred M_V) v1) 0 := (subOrigV_getD_subNewId hv1_lt (decide_eq_true hv1_m)).symm
            _ = origV.getD (subNewId (markPred M_V) v2) 0 := by rw [heq]
            _ = v2 := subOrigV_getD_subNewId hv2_lt (decide_eq_true hv2_m)
        exact hdisj v1 hv1 (hv_eq ▸ hv2)
      · rw [hQ1f, hQ1l]; intro h; exact hne1 (hMV_inj _ hf1 _ hl1 h)
      · rw [hQ2f, hQ2l]; intro h; exact hne2 (hMV_inj _ hf2 _ hl2 h)
      · rw [hQ1f]; exact List.mem_map.mpr ⟨_, hf1, rfl⟩
      · rw [hQ1l]; exact List.mem_map.mpr ⟨_, hl1, rfl⟩
      · rw [hQ2f]; exact List.mem_map.mpr ⟨_, hf2, rfl⟩
      · rw [hQ2l]; exact List.mem_map.mpr ⟨_, hl2, rfl⟩
      · rw [hQ1f, hQ1l, hQ2f, hQ2l]
        exact (crosses_map_inj hMV_inj hf1 hl1 hf2 hl2).mpr hcr
  have hprop_iff : S_st.HasProperCross ↔ (stripSociety SZ Q XQ YQ).HasProperCross := by
    rw [Society.hasProperCross_iff_hasCross hSst_val, Society.hasProperCross_iff_hasCross hSt_val]
    exact hcross_iff
  have hord_iff : S_st.HasOrdinaryRendition ↔ IsFlatTransaction SZ Q XQ YQ := by
    rw [lemma_8_3_iff hSst_val, hprop_iff, ← isFlatTransaction_iff_no_properCross hSZ hP]
  exact ⟨hSst_val, hprop_iff, hord_iff⟩

/-- Lift a rendition `R_st` of `stripRenumberedSociety G M_V M_E XQ YQ` back to `G` via
`(origV, origE)`. -/
def liftRendition (origV origE : List ℕ) (R_st : Rendition) : Rendition where
  map := { toMap := R_st.map.toMap, lab := fun x => (R_st.map.lab x).map (fun u => origV.getD u 0) }
  outer := R_st.outer
  cells := R_st.cells.map fun c =>
    { ports := c.ports.map (fun u => origV.getD u 0)
      verts := c.verts.map (fun u => origV.getD u 0)
      edges := c.edges.map (fun e => origE.getD e 0)
      face := c.face }
  center := R_st.center

private lemma liftRendition_cells_getElem (origV origE : List ℕ) (R_st : Rendition)
    (i : ℕ) (hi : i < (liftRendition origV origE R_st).cells.length) :
    (liftRendition origV origE R_st).cells[i]'hi =
      { ports := (R_st.cells[i]'(by simpa [liftRendition] using hi)).ports.map (fun u => origV.getD u 0)
        verts := (R_st.cells[i]'(by simpa [liftRendition] using hi)).verts.map (fun u => origV.getD u 0)
        edges := (R_st.cells[i]'(by simpa [liftRendition] using hi)).edges.map (fun e => origE.getD e 0)
        face := (R_st.cells[i]'(by simpa [liftRendition] using hi)).face } := by
  change (R_st.cells.map _)[i]'(by simpa [liftRendition] using hi) = _
  rw [List.getElem_map]

/-- Lifting an ordinary rendition of `stripRenumberedSociety G M_V M_E XQ YQ` produces an ordinary
`IsRenditionOn G (markSet M_V) {e | e < G.m ∧ M_E[e] ≠ 0} (XQ ++ YQ)`. -/
theorem liftRendition_isRenditionOn
    {G : Graph} (hG : G.IsValid) {M_V M_E XQ YQ : List ℕ}
    (hMV_len : M_V.length = G.n)
    (hclosed : ∀ e < G.m, M_E.getD e 0 ≠ 0 →
      M_V.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (G.edges.getD e (0, 0)).2 0 ≠ 0)
    (hXY_mem : ∀ v ∈ XQ ++ YQ, v < G.n ∧ M_V.getD v 0 ≠ 0)
    {R_st : Rendition}
    (hR : R_st.IsRendition (stripRenumberedSociety G M_V M_E XQ YQ))
    (hOrd : R_st.IsOrdinary) :
    let origV := subOrigV G.n (markPred M_V)
    let origE := maskOrigE G M_E
    let R' := liftRendition origV origE R_st
    R'.IsRenditionOn G (markSet M_V) {e | e < G.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
    R'.IsOrdinary := by
  intro origV origE R'
  wr_set S_st := stripRenumberedSociety G M_V M_E XQ YQ
  have horigV_inj : ∀ {u₁ u₂ : ℕ}, u₁ < origV.length → u₂ < origV.length →
      origV.getD u₁ 0 = origV.getD u₂ 0 → u₁ = u₂ := by
    intro u₁ u₂ hu1 hu2 heq
    calc u₁ = subNewId (markPred M_V) (origV.getD u₁ 0) := (subNewId_subOrigV_getD hu1).symm
      _ = subNewId (markPred M_V) (origV.getD u₂ 0) := by rw [heq]
      _ = u₂ := subNewId_subOrigV_getD hu2
  have horigV_mem : ∀ {u : ℕ}, u < origV.length → origV.getD u 0 ∈ markSet M_V := fun hu => by
    obtain ⟨hlt, hp⟩ := subOrigV_getD_lt_and_pred hu
    exact ⟨hMV_len.symm ▸ hlt, of_decide_eq_true hp⟩
  have horigE_inj : ∀ {e₁ e₂ : ℕ}, e₁ < origE.length → e₂ < origE.length →
      origE.getD e₁ 0 = origE.getD e₂ 0 → e₁ = e₂ := by
    intro e₁ e₂ he1 he2 heq
    rw [List.getD_eq_getElem _ _ he1, List.getD_eq_getElem _ _ he2] at heq
    exact ((maskOrigE_nodup G M_E).getElem_inj_iff).mp heq
  obtain ⟨hMapVal, hEuler, hNodes, hOuter, hCells, hDiffOuter, hDiffCells,
    hCellEdges, hEdgeUniq, hVertCov, hNodePort, hTwoCells⟩ := hR
  have hIsNode_iff : ∀ v : ℕ, R'.map.IsNode v ↔ ∃ u < origV.length, R_st.map.IsNode u ∧ origV.getD u 0 = v := by
    intro v
    constructor
    · rintro ⟨x, hx⟩
      simp only [R', liftRendition, Option.map_eq_some_iff] at hx
      rcases hx with ⟨u, hux, rfl⟩
      exact ⟨u, hNodes u ⟨x, hux⟩, ⟨x, hux⟩, rfl⟩
    · rintro ⟨u, _, ⟨x, hux⟩, rfl⟩
      exact ⟨x, by simp [R', liftRendition, hux]⟩
  constructor
  · refine ⟨?_, hEuler, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `R'.map.IsValid`
      refine ⟨hMapVal.1, fun x => ?_, fun x y v hx hy => ?_⟩
      · exact ⟨by simp [R', liftRendition, (hMapVal.2.1 x).1], by simp [R', liftRendition, (hMapVal.2.1 x).2]⟩
      · simp only [R', liftRendition, Option.map_eq_some_iff] at hx hy
        rcases hx with ⟨u1, hx1, rfl⟩; rcases hy with ⟨u2, hy2, heq⟩
        have hu := horigV_inj (hNodes u1 ⟨x, hx1⟩) (hNodes u2 ⟨y, hy2⟩) heq.symm
        exact hMapVal.2.2 x y u1 hx1 (hu ▸ hy2)
    · -- `∀ v, R'.map.IsNode v → v ∈ markSet M_V`
      intro v hv
      obtain ⟨u, hu, _, rfl⟩ := (hIsNode_iff v).mp hv
      exact horigV_mem hu
    · -- `AppearsAround R'.outer (XQ ++ YQ)`
      obtain ⟨ho, x, hsf, pos, hmono, hlen, hlab⟩ := hOuter
      have hlenS : S_st.sites.length = (XQ ++ YQ).length := by
        simp [S_st, stripRenumberedSociety]
      refine ⟨ho, x, hsf, fun i => pos ⟨i.1, hlenS.symm ▸ i.2⟩,
        fun i j hij => hmono (Fin.mk_lt_mk.mpr hij), fun i => hlen _, fun i => ?_⟩
      simp only [R', liftRendition]
      have hl := hlab ⟨i.1, hlenS.symm ▸ i.2⟩
      change (R_st.map.lab (R_st.map.faceStep^[pos ⟨i.1, _⟩] x)).map (fun u => origV.getD u 0) = some ((XQ ++ YQ)[i])
      rw [hl]; simp only [Option.map_some, Option.some.injEq]
      have hget : S_st.sites[i.1]'(hlenS.symm ▸ i.2) =
          subNewId (markPred M_V) ((XQ ++ YQ)[i.1]'i.2) := by
        simp only [S_st, stripRenumberedSociety, List.getElem_map]
      rw [Fin.getElem_fin, hget]
      obtain ⟨hv_lt, hv_m⟩ := hXY_mem _ (List.getElem_mem i.2)
      exact subOrigV_getD_subNewId hv_lt (decide_eq_true hv_m)
    · -- `hCells`
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      obtain ⟨hnd, hpv, hvlt, hf, x, hsf, pos, hmono, hlen, hlab⟩ := hCells c hc
      refine ⟨?_, ?_, ?_, hf, x, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
        fun i j hij => hmono (Fin.mk_lt_mk.mpr hij), fun i => hlen _, fun i => ?_⟩
      · refine List.Nodup.map_on ?_ hnd
        intro a ha b hb hab
        exact horigV_inj (hvlt a (hpv a ha)) (hvlt b (hpv b hb)) hab
      · intro v hv
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact List.mem_map.mpr ⟨u, hpv u hu, rfl⟩
      · intro v hv
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact horigV_mem (hvlt u hu)
      · simp only [R', liftRendition]
        have hl := hlab ⟨i.1, by simpa using i.2⟩
        change (R_st.map.lab (R_st.map.faceStep^[pos ⟨i.1, _⟩] x)).map (fun u => origV.getD u 0) = _
        rw [hl]; simp
    · -- `hDiffOuter`
      intro c' hc' hcf ho
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact hDiffOuter c hc hcf ho
    · -- `hDiffCells`
      intro i j hne hi hj
      have hi' : i.1 < R_st.cells.length := by simpa [R', liftRendition] using i.2
      have hj' : j.1 < R_st.cells.length := by simpa [R', liftRendition] using j.2
      have hfi : R'.cells[i].face = (R_st.cells[i.1]'hi').face := by
        simpa only [Fin.getElem_fin] using congrArg Cell.face (liftRendition_cells_getElem origV origE R_st i.1 i.2)
      have hfj : R'.cells[j].face = (R_st.cells[j.1]'hj').face := by
        simpa only [Fin.getElem_fin] using congrArg Cell.face (liftRendition_cells_getElem origV origE R_st j.1 j.2)
      have hi'' : R_st.cells[i.1].face < R_st.map.F := hfi ▸ hi
      have hj'' : R_st.cells[j.1].face < R_st.map.F := hfj ▸ hj
      have hne' : (⟨i.1, hi'⟩ : Fin R_st.cells.length) ≠ ⟨j.1, hj'⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      have h1 : (⟨R'.cells[i].face, hi⟩ : Fin R_st.map.F) = ⟨R_st.cells[i.1].face, hi''⟩ := Fin.ext hfi
      have h2 : (⟨R'.cells[j].face, hj⟩ : Fin R_st.map.F) = ⟨R_st.cells[j.1].face, hj''⟩ := Fin.ext hfj
      change ¬ R_st.map.SameFace ⟨R'.cells[i].face, hi⟩ ⟨R'.cells[j].face, hj⟩
      rw [h1, h2]
      exact hDiffCells ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne' hi'' hj''
    · -- `hCellEdges`
      intro c' hc' e he'
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp he' with ⟨k, hk, rfl⟩
      obtain ⟨hk_lt, h1, h2⟩ := hCellEdges c hc k hk
      have hk_oe : k < origE.length := by simpa [S_st, stripRenumberedSociety, maskSubGraph_m, origE] using hk_lt
      obtain ⟨he_lt, he_m⟩ := maskOrigE_getD_lt_and_pred hk_oe
      refine ⟨he_lt, ⟨he_lt, he_m⟩, ?_, ?_⟩
      · have hSedge : S_st.graph.edge ⟨k, hk_lt⟩ =
            (subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).1,
             subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).2) := by
          change S_st.graph.edges[k]'hk_lt = _
          simp only [S_st, stripRenumberedSociety, maskSubGraph, List.getElem_map]
          rw [← List.getD_eq_getElem _ 0 hk_oe]
        rw [hSedge] at h1
        obtain ⟨h1m, _⟩ := hclosed _ he_lt he_m
        have hlt1 := (hG (G.edges.getD (origE.getD k 0) (0, 0)) (by rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt)).1
        have heq1 : (G.edge ⟨origE.getD k 0, he_lt⟩).1 = origV.getD (subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).1) 0 := by
          rw [subOrigV_getD_subNewId hlt1 (decide_eq_true h1m), List.getD_eq_getElem _ _ he_lt]; rfl
        rw [heq1]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
      · have hSedge : S_st.graph.edge ⟨k, hk_lt⟩ =
            (subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).1,
             subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).2) := by
          change S_st.graph.edges[k]'hk_lt = _
          simp only [S_st, stripRenumberedSociety, maskSubGraph, List.getElem_map]
          rw [← List.getD_eq_getElem _ 0 hk_oe]
        rw [hSedge] at h2
        obtain ⟨_, h2m⟩ := hclosed _ he_lt he_m
        have hlt2 := (hG (G.edges.getD (origE.getD k 0) (0, 0)) (by rw [List.getD_eq_getElem _ _ he_lt]; exact List.getElem_mem he_lt)).2
        have heq2 : (G.edge ⟨origE.getD k 0, he_lt⟩).2 = origV.getD (subNewId (markPred M_V) (G.edges.getD (origE.getD k 0) (0, 0)).2) 0 := by
          rw [subOrigV_getD_subNewId hlt2 (decide_eq_true h2m), List.getD_eq_getElem _ _ he_lt]; rfl
        rw [heq2]; exact List.mem_map.mpr ⟨_, h2, rfl⟩
    · -- `hEdgeUniq`
      intro e ⟨he_lt, he_m⟩
      have he_in : e ∈ origE := by
        rw [show origE = maskOrigE G M_E from rfl, maskOrigE, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨he_lt, he_m⟩
      rcases List.mem_iff_getElem.mp he_in with ⟨k, hk, hgk⟩
      have hk_m : k < S_st.graph.m := by simpa [S_st, stripRenumberedSociety, maskSubGraph_m, origE] using hk
      obtain ⟨i, hi_mem, hi_uniq⟩ := hEdgeUniq k hk_m
      refine ⟨⟨i.1, by simp [R', liftRendition, i.2]⟩, ?_, ?_⟩
      · let iR' : Fin R'.cells.length := ⟨i.1, by simp [R', liftRendition, i.2]⟩
        have hedg : R'.cells[iR'].edges = R_st.cells[i].edges.map (fun e => origE.getD e 0) :=
          congrArg Cell.edges (liftRendition_cells_getElem origV origE R_st i.1 iR'.2)
        change e ∈ R'.cells[iR'].edges
        rw [hedg, List.mem_map]
        exact ⟨k, hi_mem, (List.getD_eq_getElem _ _ hk).trans hgk⟩
      · intro i' hi'
        have hi'_lt : i'.1 < R_st.cells.length := by simpa [R', liftRendition] using i'.2
        have hedg : R'.cells[i'].edges = (R_st.cells[i'.1]'hi'_lt).edges.map (fun e => origE.getD e 0) :=
          congrArg Cell.edges (liftRendition_cells_getElem origV origE R_st i'.1 i'.2)
        rw [hedg, List.mem_map] at hi'
        rcases hi' with ⟨k', hk'm, hk'eq⟩
        have hk'_lt : k' < origE.length := by
          have := (hCellEdges _ (List.getElem_mem _) k' hk'm).1
          simpa [S_st, stripRenumberedSociety, maskSubGraph_m, origE] using this
        have hkeq : k' = k := horigE_inj hk'_lt hk (hk'eq.trans (hgk.symm.trans (List.getD_eq_getElem _ _ hk).symm))
        exact Fin.ext (by have := congrArg Fin.val (hi_uniq ⟨i'.1, hi'_lt⟩ (hkeq ▸ hk'm)); simpa using this)
    · -- `hVertCov`
      intro v hv
      have hv_lt : v < G.n := hMV_len ▸ hv.1
      have hu_lt : subNewId (markPred M_V) v < S_st.graph.n := subNewId_lt hv_lt (decide_eq_true hv.2)
      have hback : origV.getD (subNewId (markPred M_V) v) 0 = v :=
        subOrigV_getD_subNewId hv_lt (decide_eq_true hv.2)
      rcases hVertCov _ hu_lt with hnode | ⟨c, hc, hvc⟩
      · exact Or.inl ((hIsNode_iff v).mpr ⟨_, hu_lt, hnode, hback⟩)
      · exact Or.inr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, List.mem_map.mpr ⟨_, hvc, hback⟩⟩
    · -- `hNodePort`
      intro c' hc' v hv hnode
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      obtain ⟨u2, hu2_lt, hu2_node, hu2_eq⟩ := (hIsNode_iff _).mp hnode
      have hu_lt := (hCells c hc).2.2.1 u hu
      have heq := horigV_inj hu_lt hu2_lt hu2_eq.symm
      exact List.mem_map.mpr ⟨u, hNodePort c hc u hu (heq ▸ hu2_node), rfl⟩
    · -- `hTwoCells`
      intro i j hne v hvi hvj
      have hi' : i.1 < R_st.cells.length := by simpa [R', liftRendition] using i.2
      have hj' : j.1 < R_st.cells.length := by simpa [R', liftRendition] using j.2
      have hci : R'.cells[i].verts = (R_st.cells[i.1]'hi').verts.map (fun u => origV.getD u 0) :=
        congrArg Cell.verts (liftRendition_cells_getElem origV origE R_st i.1 i.2)
      have hcj : R'.cells[j].verts = (R_st.cells[j.1]'hj').verts.map (fun u => origV.getD u 0) :=
        congrArg Cell.verts (liftRendition_cells_getElem origV origE R_st j.1 j.2)
      rw [hci, List.mem_map] at hvi; rw [hcj, List.mem_map] at hvj
      rcases hvi with ⟨u1, hu1, rfl⟩; rcases hvj with ⟨u2, hu2, heq⟩
      have hu1_lt := (hCells _ (List.getElem_mem hi')).2.2.1 u1 hu1
      have hu2_lt := (hCells _ (List.getElem_mem hj')).2.2.1 u2 hu2
      have hu_eq := horigV_inj hu1_lt hu2_lt heq.symm
      have hne' : (⟨i.1, hi'⟩ : Fin R_st.cells.length) ≠ ⟨j.1, hj'⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      have hnode := hTwoCells ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne' u1 hu1 (hu_eq ▸ hu2)
      exact (hIsNode_iff _).mpr ⟨u1, hu1_lt, hnode, rfl⟩
  · -- `R'.IsOrdinary`
    intro c' hc'
    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
    simpa using hOrd c hc

/-! ## 4. Lemma 10.6 substrip extraction via `compOff` off `Bd ∪ Z` -/

/-- **Lemma 10.6 substrip search:**
Given an isolated planar transaction `Q = canonicalLiftTx S.graph Z Q_orig` of `n ≥ 2` paths in
`SZ = deleteVertsSociety S Z`, running `compOff` on `S.graph` off `Bd ∪ Z` (where `Bd = V(P_0) ∪ V(P_{n-1})`)
and marking components containing an internal boundary society vertex `s ∈ (XQ ∪ YQ) \ Bd` recovers
the EXACT vertex set `V_st` and edge set `E_st` of `stripSubgraph SZ Q XQ YQ`. -/
theorem substrip_compOff_verts_edges
    {S : Society} (hS : S.IsValid) {Z : Finset ℕ}
    (hZ_sites : ∀ z ∈ Z, z ∉ S.sites)
    {Q_orig : Transaction} {XQ YQ : List ℕ}
    (hQ2 : 2 ≤ Q_orig.paths.length)
    (hQ_noZ : ∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z)
    (hQ_paths : ∀ q ∈ Q_orig.paths, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP : IsPlanarWithSegments (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig) XQ YQ)
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) (canonicalLiftTx S.graph Z Q_orig) XQ YQ)
    {numComp : ℕ} {L_comp : List ℕ} {N_comp : ℕ → List ℕ}
    (hCO : IsCompOff S.graph
      (boundaryPathsVerts (canonicalLiftTx S.graph Z Q_orig) ∪ (Z : Set ℕ)) numComp L_comp N_comp) :
    let SZ := deleteVertsSociety S Z
    let Q := canonicalLiftTx S.graph Z Q_orig
    let Bd := boundaryPathsVerts Q
    let V_st := (stripSubgraph SZ Q XQ YQ).verts
    let P0 := Q_orig.paths[0]'(by wr_omega)
    let Pn := Q_orig.paths[Q_orig.paths.length - 1]'(by wr_omega)
    (∀ v : ℕ, v ∈ V_st ↔ v < S.graph.n ∧
      (v ∈ Bd ∨ (v ∉ Bd ∧ v ∉ Z ∧
        ∃ s : ℕ, (s ∈ XQ ∨ s ∈ YQ) ∧ s ∉ Bd ∧ L_comp.getD s 0 = L_comp.getD v 0))) ∧
    (∀ e : ℕ, (e < S.graph.m ∧
      (e ∈ P0.edges ∨ e ∈ Pn.edges ∨
        ((S.graph.edges.getD e (0, 0)).1 ∈ V_st ∧ (S.graph.edges.getD e (0, 0)).2 ∈ V_st ∧
          ((S.graph.edges.getD e (0, 0)).1 ∉ Bd ∨ (S.graph.edges.getD e (0, 0)).2 ∉ Bd)))) ↔
      ∃ (_ : e < S.graph.m) (_ : edgeMissesZ S.graph Z e = true),
        delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) := by
  intro SZ Q Bd V_st P0 Pn
  have hSZ : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hQ_noZ' : ∀ q ∈ Q.paths, ∀ v ∈ q.verts, v ∉ Z := by
    intro q hq v hv
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQ_noZ q0 hq0 v hv
  have hH_noZ : ∀ v ∈ (stripBaseH SZ Q).verts, v ∉ Z := fun v hv hvZ => by
    rcases hv with ⟨q, hq, hvq⟩ | hvs
    · exact hQ_noZ' q hq v hvq hvZ
    · exact hZ_sites v hvZ hvs
  have hBd_sub_H' : Bd ⊆ (stripBaseH' Q XQ YQ).verts := fun v hv => by
    rcases hv with ⟨q, hq, hvq⟩ | ⟨q, hq, hvq⟩
    · exact Or.inl ⟨q, List.mem_of_head? hq, hvq⟩
    · exact Or.inl ⟨q, List.mem_of_getLast? hq, hvq⟩
  have hBd_noZ : ∀ v ∈ Bd, v ∉ Z := fun v hv => by
    rcases hv with ⟨q, hq, hvq⟩ | ⟨q, hq, hvq⟩
    · exact hQ_noZ' q (List.mem_of_head? hq) v hvq
    · exact hQ_noZ' q (List.mem_of_getLast? hq) v hvq
  have hXY_lt : ∀ s, (s ∈ XQ ∨ s ∈ YQ) → s < S.graph.n := fun s hs => by
    rcases hs with h | h
    · exact hS.2.2 s (isSegmentList_subset hP.2.2.1 s h)
    · exact hS.2.2 s (isSegmentList_subset hP.2.2.2.1 s h)
  have hXY_noZ : ∀ s, (s ∈ XQ ∨ s ∈ YQ) → s ∉ Z := fun s hs => by
    rcases hs with h | h
    · exact fun hz => hZ_sites s hz (isSegmentList_subset hP.2.2.1 s h)
    · exact fun hz => hZ_sites s hz (isSegmentList_subset hP.2.2.2.1 s h)
  let X_off : Set ℕ := Bd ∪ (Z : Set ℕ)
  -- Helper: a vertex `v ∈ H' \ Bd` is in the same `G - (Bd ∪ Z)` component as some `s ∈ (XQ ∪ YQ) \ Bd`
  have hH'_reaches_bank : ∀ v ∈ stripInnerCore Q XQ YQ,
      ∃ s : ℕ, (s ∈ XQ ∨ s ∈ YQ) ∧ s ∉ Bd ∧ L_comp.getD s 0 = L_comp.getD v 0 := by
    intro v ⟨hvH', hvNotBd⟩
    rcases hvH' with ⟨q, hq, hvq⟩ | hvXY
    · rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
      have hq_path := (hP.1.1 _ (List.getElem_mem hidx)).1
      have hq_ne : (Q.paths[idx]'hidx).verts ≠ [] := hq_path.1
      have hfirst_mem : (Q.paths[idx]'hidx).first ∈ (Q.paths[idx]'hidx).verts := by
        cases hqv : (Q.paths[idx]'hidx).verts with | nil => exact (hq_ne hqv).elim | cons a _ => simp [Path.first, hqv]
      have hq_disj_Bd : ∀ x ∈ (Q.paths[idx]'hidx).verts, x ∉ Bd := by
        intro x hx hxBd
        have hlenQ : Q.paths.length = Q_orig.paths.length := by simp [Q, canonicalLiftTx]
        have hne0 : idx ≠ 0 := by
          intro h0; subst h0; apply hvNotBd; left
          exact ⟨Q.paths[0]'hidx, by
            rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by wr_omega)), List.head_eq_getElem_zero]; rfl, hvq⟩
        have hnel : idx ≠ Q.paths.length - 1 := by
          intro hl; subst hl; apply hvNotBd; right
          exact ⟨Q.paths[Q.paths.length - 1]'hidx, by
            rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by wr_omega)), List.getLast_eq_getElem]; rfl, hvq⟩
        have hQ2' : 2 ≤ Q.paths.length := by wr_omega
        have hlenQ' : (canonicalLiftTx S.graph Z Q_orig).paths.length = Q.paths.length := rfl
        rcases hxBd with ⟨q0, hq0, hxq0⟩ | ⟨qn, hqn, hxqn⟩
        · have hq0_eq : q0 = Q.paths[0]'(by wr_omega) := Option.some.inj (by rw [← hq0, List.head?_eq_some_head (List.ne_nil_of_length_pos (by wr_omega)), List.head_eq_getElem_zero])
          exact hP.1.2.1 ⟨idx, hlenQ'.symm ▸ hidx⟩ ⟨0, by wr_omega⟩ (fun h => hne0 (congrArg Fin.val h)) x hx (hq0_eq ▸ hxq0)
        · have hqn_eq : qn = Q.paths[Q.paths.length - 1]'(by wr_omega) := Option.some.inj (by rw [← hqn, List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by wr_omega)), List.getLast_eq_getElem])
          exact hP.1.2.1 ⟨idx, hlenQ'.symm ▸ hidx⟩ ⟨Q.paths.length - 1, by wr_omega⟩ (fun h => hnel (congrArg Fin.val h)) x hx (hqn_eq ▸ hxqn)
      -- First endpoint of `Q.paths[idx]` lies in `XQ ∪ YQ`
      obtain ⟨xs, ys, hxs, hys, hends, hsubX, hsubY⟩ := hP.2.2.2.2.2.2
      have hfirst_XY : (Q.paths[idx]'hidx).first ∈ XQ ∨ (Q.paths[idx]'hidx).first ∈ YQ := by
        rcases hends ⟨idx, hidx⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hsubX.subset (h1 ▸ List.getElem_mem _))
        · exact Or.inr (hsubY.subset (List.mem_reverse.mpr (h1 ▸ List.getElem_mem _)))
      refine ⟨(Q.paths[idx]'hidx).first, hfirst_XY, hq_disj_Bd _ hfirst_mem, ?_⟩
      -- Walk along `Q.paths[idx]` stays in `S.graph - (Bd ∪ Z)`
      have hwalk_Q : ∀ (k : ℕ) (hk : k < (Q.paths[idx]'hidx).verts.length),
          L_comp.getD ((Q.paths[idx]'hidx).verts[0]'(List.length_pos_of_ne_nil hq_ne)) 0 =
          L_comp.getD ((Q.paths[idx]'hidx).verts[k]'hk) 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hk0 : k < (Q.paths[idx]'hidx).verts.length := by wr_omega
          have hek : k < (Q.paths[idx]'hidx).edges.length := by have := hq_path.2.2.1; wr_omega
          obtain ⟨hm, _, hjo⟩ := hq_path.2.2.2.2 ⟨k, hek⟩
          rw [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk] at hjo
          have hne : (Q.paths[idx]'hidx).verts[k]'hk0 ≠ (Q.paths[idx]'hidx).verts[k + 1]'hk := fun h => by
            have := (hq_path.2.1.getElem_inj_iff).mp h; wr_omega
          have hadj_SZ : SZ.graph.adj.Adj ((Q.paths[idx]'hidx).verts[k]'hk0) ((Q.paths[idx]'hidx).verts[k + 1]'hk) :=
            ⟨hne, SZ.graph.edge ⟨_, hm⟩, List.getElem_mem hm, hjo⟩
          have hadj_S : S.graph.adj.Adj _ _ := (deleteVertsGraph_adj_iff.mp hadj_SZ).2.2
          have hu_lt := hq_path.2.2.2.1 _ (List.getElem_mem hk0)
          have hv_lt := hq_path.2.2.2.1 _ (List.getElem_mem hk)
          have hu_out : (Q.paths[idx]'hidx).verts[k]'hk0 ∉ X_off := fun h =>
            h.elim (hq_disj_Bd _ (List.getElem_mem hk0)) (hQ_noZ' _ (List.getElem_mem hidx) _ (List.getElem_mem hk0))
          have hv_out : (Q.paths[idx]'hidx).verts[k + 1]'hk ∉ X_off := fun h =>
            h.elim (hq_disj_Bd _ (List.getElem_mem hk)) (hQ_noZ' _ (List.getElem_mem hidx) _ (List.getElem_mem hk))
          exact (ih hk0).trans ((hCO.2.2.2.2.1 _ hu_lt hu_out _ hv_lt hv_out).mpr (SimpleGraph.Adj.reachable hadj_S))
      rcases List.mem_iff_getElem.mp hvq with ⟨k, hk, rfl⟩
      have h0eq : (Q.paths[idx]'hidx).verts[0]'(List.length_pos_of_ne_nil hq_ne) = (Q.paths[idx]'hidx).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_some_head hq_ne, List.head_eq_getElem_zero]; rfl
      rw [← h0eq]; exact hwalk_Q k hk
    · exact ⟨v, hvXY, hvNotBd, rfl⟩
  have hV_iff : ∀ v : ℕ, v ∈ V_st ↔ v < S.graph.n ∧
      (v ∈ Bd ∨ (v ∉ Bd ∧ v ∉ Z ∧
        ∃ s : ℕ, (s ∈ XQ ∨ s ∈ YQ) ∧ s ∉ Bd ∧ L_comp.getD s 0 = L_comp.getD v 0)) := by
    intro v
    constructor
    · intro hvSt
      have hv_lt : v < S.graph.n := (stripSubgraph_isSubgraphOf hSZ hP).1 v hvSt
      refine ⟨hv_lt, ?_⟩
      by_cases hvBd : v ∈ Bd
      · exact Or.inl hvBd
      · right
        rcases hvSt with hvH' | ⟨B, hB, hvB, hvNotDel⟩
        · have hvZ : v ∉ Z := hH_noZ v (by
            rcases hvH' with h | (h | h)
            · exact Or.inl h
            · exact Or.inr (isSegmentList_subset hP.2.2.1 v h)
            · exact Or.inr (isSegmentList_subset hP.2.2.2.1 v h))
          exact ⟨hvBd, hvZ, hH'_reaches_bank v ⟨hvH', hvBd⟩⟩
        · by_cases hvH : v ∈ (stripBaseH SZ Q).verts
          · have hvH' : v ∈ (stripBaseH' Q XQ YQ).verts := by
              by_contra hnot'; exact hvNotDel ⟨hvH, hnot'⟩
            exact ⟨hvBd, hH_noZ v hvH, hH'_reaches_bank v ⟨hvH', hvBd⟩⟩
          · rcases hB.1 with ⟨_, _, _, h1, h2, rfl⟩ | ⟨v0, hv0_lt, hv0_outH, ⟨j0, u0, a0, hsame0, _, _⟩, rfl⟩
            · rcases hvB with rfl | rfl <;> exact (hvH (by assumption)).elim
            · have hsame_v : SameOffComp SZ.graph (stripBaseH SZ Q) v0 v := by
                rcases hvB with h | ⟨h, _⟩
                · exact h
                · exact (hvH h).elim
              obtain ⟨x, ⟨hxB, hxH⟩, hxCore⟩ := hB.2
              rcases hxB with hsame_x | ⟨_, jx, ux, hsame_ux, hjo_x⟩
              · have : x ∉ (stripBaseH SZ Q).verts := by
                  cases hsame_x with | refl => exact hv0_outH | tail _ hst => exact hst.2.2.2.1
                exact (this hxH).elim
              · -- Walk `v ↔ v0 ↔ ux — x` stays outside `Bd ∪ Z`!
                have hsame_comp : ∀ {a b : ℕ}, SameOffComp SZ.graph (stripBaseH SZ Q) a b →
                    a < S.graph.n → a ∉ (stripBaseH SZ Q).verts → a ∉ Z →
                    b ∉ Z ∧ L_comp.getD a 0 = L_comp.getD b 0 := by
                  intro a b hs
                  induction hs with
                  | refl => intro _ _ haZ; exact ⟨haZ, rfl⟩
                  | @tail p q _ hst ih =>
                    intro ha_lt haH haZ
                    obtain ⟨hpZ, hLap⟩ := ih ha_lt haH haZ
                    have hadj := deleteVertsGraph_adj_iff.mp hst.2.2.2.2
                    have hp_out : p ∉ X_off := fun h => h.elim (fun hbd => hst.2.2.1 (by
                      rcases hbd with ⟨P1, hP1, hv1⟩ | ⟨P1, hP1, hv1⟩
                      · exact Or.inl ⟨P1, List.mem_of_head? hP1, hv1⟩
                      · exact Or.inl ⟨P1, List.mem_of_getLast? hP1, hv1⟩)) hpZ
                    have hq_out : q ∉ X_off := fun h => h.elim (fun hbd => hst.2.2.2.1 (by
                      rcases hbd with ⟨P1, hP1, hv1⟩ | ⟨P1, hP1, hv1⟩
                      · exact Or.inl ⟨P1, List.mem_of_head? hP1, hv1⟩
                      · exact Or.inl ⟨P1, List.mem_of_getLast? hP1, hv1⟩)) hadj.2.1
                    exact ⟨hadj.2.1, hLap.trans ((hCO.2.2.2.2.1 p hst.1 hp_out q hst.2.1 hq_out).mpr
                      (SimpleGraph.Adj.reachable hadj.2.2))⟩
                have hv0_noZ : v0 ∉ Z := sameOffComp_start_not_mem_Z (S := S) hsame0 ‹_›
                obtain ⟨hvZ, hLv⟩ := hsame_comp hsame_v hv0_lt hv0_outH hv0_noZ
                obtain ⟨huxZ, hLux⟩ := hsame_comp hsame_ux hv0_lt hv0_outH hv0_noZ
                have hux_lt : ux < S.graph.n := by cases hsame_ux with | refl => exact hv0_lt | tail _ hst => exact hst.2.1
                have hux_outH : ux ∉ (stripBaseH SZ Q).verts := by cases hsame_ux with | refl => exact hv0_outH | tail _ hst => exact hst.2.2.2.1
                have hux_out : ux ∉ X_off := fun h => h.elim (fun hbd => hux_outH (by
                  rcases hbd with ⟨P1, hP1, hv1⟩ | ⟨P1, hP1, hv1⟩
                  · exact Or.inl ⟨P1, List.mem_of_head? hP1, hv1⟩
                  · exact Or.inl ⟨P1, List.mem_of_getLast? hP1, hv1⟩)) huxZ
                have hx_lt : x < S.graph.n := (stripBaseH_isSubgraphOf hSZ hP.1).1 x hxH
                have hx_out : x ∉ X_off := fun h => h.elim hxCore.2 (hH_noZ x hxH)
                have hne_ux : ux ≠ x := fun h => hux_outH (h ▸ hxH)
                have hadj_S : S.graph.adj.Adj ux x :=
                  (deleteVertsGraph_adj_iff.mp ⟨hne_ux, SZ.graph.edge jx, List.getElem_mem jx.2, hjo_x⟩).2.2
                have hLx : L_comp.getD ux 0 = L_comp.getD x 0 :=
                  (hCO.2.2.2.2.1 ux hux_lt hux_out x hx_lt hx_out).mpr (SimpleGraph.Adj.reachable hadj_S)
                obtain ⟨s, hsXY, hsNotBd, hLs⟩ := hH'_reaches_bank x hxCore
                exact ⟨hvBd, hvZ, s, hsXY, hsNotBd, hLs.trans (hLx.symm.trans (hLux.symm.trans hLv))⟩
    · rintro ⟨hv_lt, hvBd | ⟨hvBd, hvZ, s, hsXY, hsNotBd, hLs⟩⟩
      · exact Or.inl (hBd_sub_H' hvBd)
      · have hs_lt := hXY_lt s hsXY
        have hs_out : s ∉ X_off := fun h => h.elim hsNotBd (hXY_noZ s hsXY)
        have hv_out : v ∉ X_off := fun h => h.elim hvBd hvZ
        obtain ⟨wk⟩ := (hCO.2.2.2.2.1 s hs_lt hs_out v hv_lt hv_out).mp hLs
        have hstep_walk : ∀ (a b : {x : ℕ // x < S.graph.n ∧ x ∉ X_off}),
            (S.graph.adj.induce {x : ℕ | x < S.graph.n ∧ x ∉ X_off}).Walk a b →
            a.1 ∈ V_st → b.1 ∈ V_st := by
          intro a b w0
          induction w0 with
          | nil => intro h; exact h
          | @cons p q r hpq _ ih =>
            intro hpSt
            have hadj_SZ : SZ.graph.adj.Adj p.1 q.1 :=
              deleteVertsGraph_adj_iff.mpr ⟨fun h => p.2.2 (Or.inr h), fun h => q.2.2 (Or.inr h), hpq⟩
            obtain ⟨_, epq, hepq, hjopq⟩ := hadj_SZ
            rcases List.mem_iff_getElem.mp hepq with ⟨jpq, hjpq, hgpq⟩
            exact ih (hIso ⟨jpq, hjpq⟩ p.1 q.1 (by change Joins (SZ.graph.edges[jpq]'hjpq) p.1 q.1; rw [hgpq]; exact hjopq) ⟨hpSt, fun h => p.2.2 (Or.inl h)⟩)
        exact hstep_walk ⟨s, hs_lt, hs_out⟩ ⟨v, hv_lt, hv_out⟩ wk (Or.inl (Or.inr hsXY))
  -- Now prove the edge characterization using `strip_verts_edges_of_isolated`!
  -- Any internal path `Q_orig.paths[k]` (`0 < k < len - 1`) has ALL vertices in `V_st \ Bd`,
  -- so its edges are already covered by `u ∈ V_st ∧ v ∈ V_st ∧ (u ∉ Bd ∨ v ∉ Bd)`!
  refine ⟨hV_iff, ?_⟩
  have hQ_int_edges : ∀ q ∈ Q_orig.paths, ∀ e ∈ q.edges,
      e ∈ P0.edges ∨ e ∈ Pn.edges ∨
        ((S.graph.edges.getD e (0, 0)).1 ∈ V_st ∧ (S.graph.edges.getD e (0, 0)).2 ∈ V_st ∧
          ((S.graph.edges.getD e (0, 0)).1 ∉ Bd ∨ (S.graph.edges.getD e (0, 0)).2 ∉ Bd)) := by
    intro q hq e heq
    rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
    by_cases h0 : idx = 0
    · subst h0; exact Or.inl heq
    · by_cases hl : idx = Q_orig.paths.length - 1
      · exact Or.inr (Or.inl (by subst hl; exact heq))
      · right; right
        have hqp := hQ_paths _ (List.getElem_mem hidx)
        rcases List.mem_iff_getElem.mp heq with ⟨k, hk, rfl⟩
        obtain ⟨hm, _, hjo⟩ := hqp.2.2.2.2 ⟨k, hk⟩
        have hk1 : k < (Q_orig.paths[idx]'hidx).verts.length := by have := hqp.2.2.1; wr_omega
        have hk2 : k + 1 < (Q_orig.paths[idx]'hidx).verts.length := by have := hqp.2.2.1; wr_omega
        have hu_mem : (Q_orig.paths[idx]'hidx).verts[k]'hk1 ∈ (Q.paths[idx]'(by simp [Q, canonicalLiftTx, hidx])).verts := by
          simp only [Q, canonicalLiftTx, List.getElem_map]; exact List.getElem_mem hk1
        have hv_mem : (Q_orig.paths[idx]'hidx).verts[k + 1]'hk2 ∈ (Q.paths[idx]'(by simp [Q, canonicalLiftTx, hidx])).verts := by
          simp only [Q, canonicalLiftTx, List.getElem_map]; exact List.getElem_mem hk2
        have hu_St : (Q_orig.paths[idx]'hidx).verts[k]'hk1 ∈ V_st :=
          Or.inl (Or.inl ⟨_, List.getElem_mem (by simp [Q, canonicalLiftTx, hidx]), hu_mem⟩)
        have hv_St : (Q_orig.paths[idx]'hidx).verts[k + 1]'hk2 ∈ V_st :=
          Or.inl (Or.inl ⟨_, List.getElem_mem (by simp [Q, canonicalLiftTx, hidx]), hv_mem⟩)
        have hu_notBd : (Q_orig.paths[idx]'hidx).verts[k]'hk1 ∉ Bd := by
          intro hbd
          have hlenQ : Q.paths.length = Q_orig.paths.length := by simp [Q, canonicalLiftTx]
          have hlenQ' : (canonicalLiftTx S.graph Z Q_orig).paths.length = Q.paths.length := rfl
          have hQ2' : 2 ≤ Q.paths.length := by wr_omega
          have hidxQ : idx < (canonicalLiftTx S.graph Z Q_orig).paths.length := by wr_omega
          rcases hbd with ⟨q0, hq0, hxq0⟩ | ⟨qn, hqn, hxqn⟩
          · have hq0_eq : q0 = Q.paths[0]'(by wr_omega) := Option.some.inj (by rw [← hq0, List.head?_eq_some_head (List.ne_nil_of_length_pos (by wr_omega)), List.head_eq_getElem_zero])
            exact hP.1.2.1 ⟨idx, hidxQ⟩ ⟨0, by wr_omega⟩ (fun h => h0 (congrArg Fin.val h)) _ hu_mem (hq0_eq ▸ hxq0)
          · have hqn_eq : qn = Q.paths[Q.paths.length - 1]'(by wr_omega) := Option.some.inj (by rw [← hqn, List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by wr_omega)), List.getLast_eq_getElem])
            exact hP.1.2.1 ⟨idx, hidxQ⟩ ⟨Q.paths.length - 1, by wr_omega⟩ (fun h => hl (by have := congrArg Fin.val h; dsimp at this; wr_omega)) _ hu_mem (hqn_eq ▸ hxqn)
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hjo
        rw [List.getD_eq_getElem _ _ (by exact hm)]
        have hjo' : Joins (S.graph.edges[(Q_orig.paths[idx]'hidx).edges[k]'hk]'hm)
            ((Q_orig.paths[idx]'hidx).verts[k]'hk1) ((Q_orig.paths[idx]'hidx).verts[k + 1]'hk2) := hjo
        rcases hjo' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hu_St, hv_St, Or.inl hu_notBd⟩
        · rw [h1, h2]; exact ⟨hv_St, hu_St, Or.inr hu_notBd⟩
  intro e
  have hV_noZ : ∀ v ∈ V_st, v ∉ Z := fun v hv => by
    rcases (hV_iff v).mp hv with ⟨_, hvBd | ⟨_, hvZ, _⟩⟩
    · exact hBd_noZ v hvBd
    · exact hvZ
  have hE_iff_Q : (e < S.graph.m ∧
      ((∃ q ∈ Q_orig.paths, e ∈ q.edges) ∨
        ((S.graph.edges.getD e (0, 0)).1 ∈ V_st ∧ (S.graph.edges.getD e (0, 0)).2 ∈ V_st ∧
          ((S.graph.edges.getD e (0, 0)).1 ∉ Bd ∨ (S.graph.edges.getD e (0, 0)).2 ∉ Bd)))) ↔
      (e < S.graph.m ∧
        (e ∈ P0.edges ∨ e ∈ Pn.edges ∨
          ((S.graph.edges.getD e (0, 0)).1 ∈ V_st ∧ (S.graph.edges.getD e (0, 0)).2 ∈ V_st ∧
            ((S.graph.edges.getD e (0, 0)).1 ∉ Bd ∨ (S.graph.edges.getD e (0, 0)).2 ∉ Bd)))) := by
    constructor
    · rintro ⟨he, ⟨q, hq, heq⟩ | hrest⟩
      · exact ⟨he, hQ_int_edges q hq e heq⟩
      · exact ⟨he, Or.inr (Or.inr hrest)⟩
    · rintro ⟨he, h0 | hn | hrest⟩
      · exact ⟨he, Or.inl ⟨P0, List.getElem_mem _, h0⟩⟩
      · exact ⟨he, Or.inl ⟨Pn, List.getElem_mem _, hn⟩⟩
      · exact ⟨he, Or.inr hrest⟩
  rw [← hE_iff_Q]
  -- Reuse the exact edge equivalence proof from `strip_verts_edges_of_isolated`!
  constructor
  · rintro ⟨he, hQ | ⟨huV, hvV, hnotBd⟩⟩
    · rcases hQ with ⟨q0, hq0, heq0⟩
      have hqp := hQ_paths q0 hq0
      rcases List.mem_iff_getElem.mp heq0 with ⟨k, hk, rfl⟩
      obtain ⟨hm, _, hjo⟩ := hqp.2.2.2.2 ⟨k, hk⟩
      have hk1 : k < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hk2 : k + 1 < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hmiss : edgeMissesZ S.graph Z (q0.edges[k]'hk) = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        refine ⟨hm, ?_⟩
        rw [List.getD_eq_getElem _ _ (by exact hm)]
        have hu := hQ_noZ q0 hq0 _ (List.getElem_mem hk1)
        have hv := hQ_noZ q0 hq0 _ (List.getElem_mem hk2)
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hjo
        have hjo' : Joins (S.graph.edges[q0.edges[k]'hk]'hm) (q0.verts[k]'hk1) (q0.verts[k + 1]'hk2) := hjo
        rcases hjo' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hu, hv⟩
        · rw [h1, h2]; exact ⟨hv, hu⟩
      exact ⟨he, hmiss, Or.inl ⟨canonicalLiftPath S.graph Z q0, List.mem_map.mpr ⟨q0, hq0, rfl⟩,
        List.mem_map.mpr ⟨q0.edges[k]'hk, List.getElem_mem hk, rfl⟩⟩⟩
    · have hmiss : edgeMissesZ S.graph Z e = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        exact ⟨he, hV_noZ _ huV, hV_noZ _ hvV⟩
      refine ⟨he, hmiss, ?_⟩
      let j' : Fin SZ.graph.m := ⟨delEdgeNewId S.graph Z e, delEdgeNewId_lt he hmiss⟩
      have hedge' : SZ.graph.edge j' = S.graph.edges.getD e (0, 0) :=
        (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem _ _ he).symm
      by_cases hj'H' : j'.1 ∈ (stripBaseH' Q XQ YQ).edges
      · exact Or.inl hj'H'
      · have hH'_sub_H : (stripBaseH' Q XQ YQ).verts ⊆ (stripBaseH SZ Q).verts := fun v hv => by
          rcases hv with h | (h | h)
          · exact Or.inl h
          · exact Or.inr (isSegmentList_subset hP.2.2.1 v h)
          · exact Or.inr (isSegmentList_subset hP.2.2.2.1 v h)
        have hstep_end : ∀ {u v : ℕ}, Joins (SZ.graph.edge j') u v → u ∈ V_st → u ∉ Bd → v ∈ V_st →
            j'.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := by
          intro u v hjo huSt huNotBd hvSt
          have hu_lt : u < S.graph.n := (hV_iff u).mp huSt |>.1
          have hv_lt : v < S.graph.n := (hV_iff v).mp hvSt |>.1
          have hmemH' : ∀ x, x ∈ V_st → x ∈ (stripBaseH SZ Q).verts → x ∈ (stripBaseH' Q XQ YQ).verts := by
            intro x hx1 hxH
            rcases hx1 with h | ⟨_, _, _, hnd⟩
            · exact h
            · by_contra hnot'; exact hnd ⟨hxH, hnot'⟩
          by_cases huH : u ∈ (stripBaseH SZ Q).verts
          · have huH' := hmemH' u huSt huH
            by_cases hvH : v ∈ (stripBaseH SZ Q).verts
            · have hvH' := hmemH' v hvSt hvH
              let B := chordBridge SZ.graph j'.1 j'.2
              have hB_br : IsHBridge SZ.graph (stripBaseH SZ Q) B := Or.inl ⟨j'.1, j'.2, hj'H',
                by rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ huH; exact h1 ▸ hvH],
                by rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hvH; exact h2 ▸ huH], rfl⟩
              have hu_att : u ∈ bridgeAttachments (stripBaseH SZ Q) B := by
                refine ⟨?_, huH⟩
                rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl h1.symm
                · exact Or.inr h2.symm
              have hB_st : IsStripBridge SZ Q XQ YQ B := ⟨hB_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
              refine Or.inr ⟨B, hB_st, rfl, j'.2, ?_, ?_⟩
              · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact ⟨Or.inl rfl, fun h => h.2 (h1 ▸ huH')⟩; exact ⟨Or.inl rfl, fun h => h.2 (h1 ▸ hvH')⟩]
              · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact ⟨Or.inr rfl, fun h => h.2 (h2 ▸ hvH')⟩; exact ⟨Or.inr rfl, fun h => h.2 (h2 ▸ huH')⟩]
            · let B := compBridge SZ.graph (stripBaseH SZ Q) v
              have hB_br : IsHBridge SZ.graph (stripBaseH SZ Q) B :=
                Or.inr ⟨v, hv_lt, hvH, ⟨j', v, u, sameOffComp_refl _ _ v, huH, hjo.symm⟩, rfl⟩
              have hu_att : u ∈ bridgeAttachments (stripBaseH SZ Q) B :=
                ⟨Or.inr ⟨huH, j', v, sameOffComp_refl _ _ v, hjo.symm⟩, huH⟩
              have hB_st : IsStripBridge SZ Q XQ YQ B := ⟨hB_br, ⟨u, hu_att, ⟨huH', huNotBd⟩⟩⟩
              refine Or.inr ⟨B, hB_st, ⟨j'.2, ?_⟩, j'.2, ?_, ?_⟩
              · rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩
                · right; rw [h2]; exact sameOffComp_refl _ _ v
                · left; rw [h1]; exact sameOffComp_refl _ _ v
              · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ⟨h1 ▸ hu_att.1, fun h => h.2 (h1 ▸ huH')⟩
                · refine ⟨Or.inl (by rw [h1]; exact sameOffComp_refl _ _ v), fun h => hvH (h1 ▸ h.1)⟩
              · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩
                · refine ⟨Or.inl (by rw [h2]; exact sameOffComp_refl _ _ v), fun h => hvH (h2 ▸ h.1)⟩
                · exact ⟨h2 ▸ hu_att.1, fun h => h.2 (h2 ▸ huH')⟩
          · rcases huSt with huH' | ⟨B, hB, huB, _⟩
            · exact (huH (hH'_sub_H huH')).elim
            · rcases hB.1 with ⟨_, _, _, h1, h2, rfl⟩ | ⟨c, _, _, _, rfl⟩
              · rcases huB with rfl | rfl <;> exact (huH (by assumption)).elim
              · have hcu : SameOffComp SZ.graph (stripBaseH SZ Q) c u := by
                  rcases huB with h | ⟨h, _⟩
                  · exact h
                  · exact (huH h).elim
                have hv_in_B : v ∈ (trimBridge SZ.graph (stripBaseH SZ Q) (stripBaseH' Q XQ YQ) (compBridge SZ.graph (stripBaseH SZ Q) c)).verts := by
                  by_cases hvH : v ∈ (stripBaseH SZ Q).verts
                  · exact ⟨Or.inr ⟨hvH, j', u, hcu, hjo⟩, fun h => h.2 (hmemH' v hvSt hvH)⟩
                  · by_cases huv : u = v
                    · subst huv; exact ⟨Or.inl hcu, fun h => huH h.1⟩
                    · have hadj_uv : SZ.graph.adj.Adj u v := ⟨huv, SZ.graph.edge j', List.getElem_mem j'.2, hjo⟩
                      exact ⟨Or.inl (Relation.ReflTransGen.tail hcu ⟨hu_lt, hv_lt, huH, hvH, hadj_uv⟩), fun h => hvH h.1⟩
                refine Or.inr ⟨compBridge SZ.graph (stripBaseH SZ Q) c, hB, ⟨j'.2, ?_⟩, j'.2, ?_, ?_⟩
                · rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl (h1 ▸ hcu); exact Or.inr (h2 ▸ hcu)]
                · rcases hjo with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact ⟨h1 ▸ Or.inl hcu, fun h => huH (h1 ▸ h.1)⟩; exact h1 ▸ hv_in_B]
                · rcases hjo with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hv_in_B; exact ⟨h2 ▸ Or.inl hcu, fun h => huH (h2 ▸ h.1)⟩]
        rcases hnotBd with huNotBd | hvNotBd
        · exact hstep_end (hedge'.symm ▸ Or.inl ⟨rfl, rfl⟩) huV huNotBd hvV
        · exact hstep_end (hedge'.symm ▸ Or.inr ⟨rfl, rfl⟩) hvV hvNotBd huV
  · rintro ⟨he, hmiss, hj_st⟩
    refine ⟨he, ?_⟩
    rcases hj_st with hjH' | ⟨B, hB, hjB, hlt, h1, h2⟩
    · left
      rcases hjH' with ⟨q, hq, heq⟩
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      rcases List.mem_map.mp heq with ⟨e0, he0, hdeq⟩
      have hqp := hQ_paths q0 hq0
      rcases List.mem_iff_getElem.mp he0 with ⟨k, hk, rfl⟩
      obtain ⟨hm0, _, hjo0⟩ := hqp.2.2.2.2 ⟨k, hk⟩
      have hk1 : k < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hk2 : k + 1 < q0.verts.length := by have := hqp.2.2.1; wr_omega
      have hmiss0 : edgeMissesZ S.graph Z (q0.edges[k]'hk) = true := by
        simp only [edgeMissesZ, decide_eq_true_eq]
        refine ⟨hm0, ?_⟩
        rw [List.getD_eq_getElem _ _ (by exact hm0)]
        have hu := hQ_noZ q0 hq0 _ (List.getElem_mem hk1)
        have hv := hQ_noZ q0 hq0 _ (List.getElem_mem hk2)
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hjo0
        have hjo0' : Joins (S.graph.edges[q0.edges[k]'hk]'hm0) (q0.verts[k]'hk1) (q0.verts[k + 1]'hk2) := hjo0
        rcases hjo0' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hu, hv⟩
        · rw [h1, h2]; exact ⟨hv, hu⟩
      have he0_eq : q0.edges[k]'hk = e := by
        calc q0.edges[k]'hk = (delEdgeOrig S.graph Z).getD (delEdgeNewId S.graph Z (q0.edges[k]'hk)) 0 :=
              (delEdgeOrig_getD_delEdgeNewId hm0 hmiss0).symm
          _ = (delEdgeOrig S.graph Z).getD (delEdgeNewId S.graph Z e) 0 := by rw [hdeq]
          _ = e := delEdgeOrig_getD_delEdgeNewId he hmiss
      exact ⟨q0, hq0, he0_eq ▸ List.getElem_mem hk⟩
    · right
      have hedge_eq : SZ.graph.edge ⟨delEdgeNewId S.graph Z e, hlt⟩ = S.graph.edges.getD e (0, 0) :=
        (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem _ _ he).symm
      rw [hedge_eq] at h1 h2
      refine ⟨Or.inr ⟨B, hB, h1⟩, Or.inr ⟨B, hB, h2⟩, ?_⟩
      rcases hB.1 with ⟨e', he', _, _, _, rfl⟩ | ⟨c, _, hc_out, _, rfl⟩
      · have he_eq : delEdgeNewId S.graph Z e = e' := hjB
        obtain ⟨x, ⟨hxB, _⟩, hxCore⟩ := hB.2
        have hx_end : x = (S.graph.edges.getD e (0, 0)).1 ∨ x = (S.graph.edges.getD e (0, 0)).2 := by
          have : SZ.graph.edge ⟨e', he'⟩ = S.graph.edges.getD e (0, 0) := by
            have hfin : (⟨e', he'⟩ : Fin SZ.graph.m) = ⟨delEdgeNewId S.graph Z e, hlt⟩ := Fin.ext he_eq.symm
            rw [hfin, hedge_eq]
          rw [← this]; exact hxB
        rcases hx_end with rfl | rfl <;> [exact Or.inl hxCore.2; exact Or.inr hxCore.2]
      · obtain ⟨_, hmem_c⟩ := hjB
        have hnotBd_of_out : ∀ w, SameOffComp SZ.graph (stripBaseH SZ Q) c w → w ∉ Bd := fun w hcw hwBd => by
          have hwH : w ∈ (stripBaseH SZ Q).verts := by
            rcases hwBd with ⟨P1, hP1, hv⟩ | ⟨P1, hP1, hv⟩
            · exact Or.inl ⟨P1, List.mem_of_head? hP1, hv⟩
            · exact Or.inl ⟨P1, List.mem_of_getLast? hP1, hv⟩
          cases hcw with | refl => exact hc_out hwH | tail _ hst => exact hst.2.2.2.1 hwH
        rw [hedge_eq] at hmem_c
        rcases hmem_c with hc1 | hc2 <;> [exact Or.inl (hnotBd_of_out _ hc1); exact Or.inr (hnotBd_of_out _ hc2)]

end

end MinorDecomp.Wall
