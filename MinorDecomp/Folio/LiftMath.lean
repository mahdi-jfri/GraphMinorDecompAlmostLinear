module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Folio.TableOpsMath
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematics of algorithmic lifting by exchange (Lemma 14.2, Section 14)

This file formalizes the constructive witness-lifting half of **Lemma 14.2 (Replacement along an
attachment set)** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Given the local realizations, such a family lifts in linear time at fixed attachment size.
>
> *Proof.* Choose a tree in each connected set and assign each used edge to one subgraph or to the
> common graph. Restrict these trees to a replaced subgraph. Every resulting component that is
> needed by the family meets its attachment set; a component that misses it has no required terminal
> and can be discarded. The intersections of the remaining components with the attachment set form a
> disjoint terminal partition. Pad unused attachment vertices by singleton blocks, so that no local
> connected set can use an attachment vertex assigned to another set. Realize this partition in the
> other subgraph, discard the padding, and glue equal attachment vertices. The connected sets remain
> disjoint and retain their required terminals. The reverse argument proves equivalence. Grouping
> edge lists by their assigned subgraph and trimming the resulting trees takes linear time outside
> the local realization calls.

## Main definitions and theorems

1. **`ConcreteGlue G uList c`**: concrete representation of an assembly `J` formed by gluing `c`
   replaced bounded graphs `repPiece i` (matching the detail-`d` folios of original component pieces
   `origPiece i`) to the context `uList` (`U = uList.toFinset`), together with vertex owner/local
   maps (`vOwner`, `vLocal`) and single-supplier edge maps (`eSup`, `eOrigId`).
2. **`IsLocalPieceRow CG W_J R_J i parts partBranch R_i`**: relational specification of the
   concrete local row `R_i` extracted for piece `i` from a global witness `W_J` in `J`:
   - `IsLocalPieceRow.isValid`: `R_i.IsValid (ports i).length`;
   - `IsLocalPieceRow.detail_le`: `R_i.detail ≤ R_J.detail`;
   - `IsLocalPieceRow.hasModel`: `(R_i.toRow (List.range a_i) ...).HasModel (repPiece i)`.
3. **Gluing lifted local witnesses and trimming (`IsGluedWitnessLift`, `IsGluedWitnessLift.isValid`)**:
   given one lifted `RowWitness W_i` in `(origPiece i, List.range a_i)` per used piece `i`,
   dropping the padding, gluing equal terminals to their original context vertices, collecting
   context and lifted branch-tree edges per global branch, and trimming each global branch once to a
   spanning tree produces a valid `RowWitness W_G` of `R_J` in `(G, X)`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Concrete gluing data with single-supplier edges -/

/-- Concrete gluing of `c` original pieces `origPiece i` and their replaced bounded graphs
`repPiece i` along a nodup context vertex list `uList` (`U = uList.toFinset ⊆ V(G)`), forming
the replaced assembly `J` with single-supplier edges (`eSup eid = 0` for context `G[U]`, or
`i + 1` for piece `repPiece i`). -/
structure ConcreteGlue (G : Graph) (uList : List ℕ) (c : ℕ) where
  hG : G.IsValid
  hu_nd : uList.Nodup
  hu_lt : ∀ v ∈ uList, v < G.n
  /-- For each piece `i : Fin c`, its nodup list of terminal positions in
  `{0, …, uList.length - 1}`. -/
  ports : Fin c → List ℕ
  ports_nd : ∀ i, (ports i).Nodup
  ports_lt : ∀ i, ∀ p ∈ ports i, p < uList.length
  /-- Original component pieces `G_i` and their embeddings into `G`. -/
  origPiece : Fin c → Graph
  origPiece_valid : ∀ i, (origPiece i).IsValid
  origPiece_ge : ∀ i, (ports i).length ≤ (origPiece i).n
  origVert : Fin c → ℕ → ℕ
  origVert_lt : ∀ i, ∀ w < (origPiece i).n, origVert i w < G.n
  origVert_inj : ∀ i, Set.InjOn (origVert i) (Set.Iio (origPiece i).n)
  origVert_port : ∀ i, ∀ p < (ports i).length,
    origVert i p = uList.getD ((ports i).getD p 0) 0
  origVert_priv : ∀ i, ∀ w < (origPiece i).n, (ports i).length ≤ w → origVert i w ∉ uList
  origVert_priv_disj : ∀ i j : Fin c, i ≠ j →
    ∀ w₁ < (origPiece i).n, (ports i).length ≤ w₁ →
    ∀ w₂ < (origPiece j).n, (ports j).length ≤ w₂ →
    origVert i w₁ ≠ origVert j w₂
  origEdge : Fin c → ℕ → ℕ
  origEdge_spec : ∀ i, ∀ e < (origPiece i).m,
    origEdge i e < G.m ∧
    Joins (G.edges.getD (origEdge i e) (0, 0))
      (origVert i ((origPiece i).edges.getD e (0, 0)).1)
      (origVert i ((origPiece i).edges.getD e (0, 0)).2)
  /-- Replaced bounded realizing pieces `H_i` and the glued graph `J`. -/
  repPiece : Fin c → Graph
  repPiece_valid : ∀ i, (repPiece i).IsValid
  repPiece_ge : ∀ i, (ports i).length ≤ (repPiece i).n
  J : Graph
  J_valid : J.IsValid
  u_le_Jn : uList.length ≤ J.n
  repEmb : Fin c → ℕ → ℕ
  repEmb_lt : ∀ i, ∀ w < (repPiece i).n, repEmb i w < J.n
  repEmb_inj : ∀ i, Set.InjOn (repEmb i) (Set.Iio (repPiece i).n)
  repEmb_port : ∀ i, ∀ p < (ports i).length, repEmb i p = (ports i).getD p 0
  repEmb_priv : ∀ i, ∀ w < (repPiece i).n, (ports i).length ≤ w → uList.length ≤ repEmb i w
  repEmb_priv_disj : ∀ i j : Fin c, i ≠ j →
    ∀ w₁ < (repPiece i).n, (ports i).length ≤ w₁ →
    ∀ w₂ < (repPiece j).n, (ports j).length ≤ w₂ →
    repEmb i w₁ ≠ repEmb j w₂
  /-- Vertex ownership in `J`: `0` for context `v < uList.length`, else `i + 1` with `vLocal`. -/
  vOwner : ℕ → ℕ
  vLocal : ℕ → ℕ
  vOwner_ctx : ∀ v < J.n, vOwner v = 0 ↔ v < uList.length
  vOwner_priv : ∀ v < J.n, uList.length ≤ v →
    ∃ hi : vOwner v - 1 < c,
      vOwner v = (vOwner v - 1) + 1 ∧
      (ports ⟨vOwner v - 1, hi⟩).length ≤ vLocal v ∧
      vLocal v < (repPiece ⟨vOwner v - 1, hi⟩).n ∧
      repEmb ⟨vOwner v - 1, hi⟩ (vLocal v) = v
  /-- Single-supplier edge table for `J`: `eSup eid = 0` for context `G[U]`, else `i + 1`. -/
  eSup : ℕ → ℕ
  eOrigId : ℕ → ℕ
  eSup_ctx : ∀ eid < J.m, eSup eid = 0 →
    (J.edges.getD eid (0, 0)).1 < uList.length ∧
    (J.edges.getD eid (0, 0)).2 < uList.length ∧
    eOrigId eid < G.m ∧
    Joins (G.edges.getD (eOrigId eid) (0, 0))
      (uList.getD (J.edges.getD eid (0, 0)).1 0)
      (uList.getD (J.edges.getD eid (0, 0)).2 0)
  eSup_piece : ∀ eid < J.m, eSup eid ≠ 0 →
    ∃ hi : eSup eid - 1 < c,
      eSup eid = (eSup eid - 1) + 1 ∧
      ∃ w₁ < (repPiece ⟨eSup eid - 1, hi⟩).n,
      ∃ w₂ < (repPiece ⟨eSup eid - 1, hi⟩).n,
        repEmb ⟨eSup eid - 1, hi⟩ w₁ = (J.edges.getD eid (0, 0)).1 ∧
        repEmb ⟨eSup eid - 1, hi⟩ w₂ = (J.edges.getD eid (0, 0)).2 ∧
        (repPiece ⟨eSup eid - 1, hi⟩).adj.Adj w₁ w₂

namespace ConcreteGlue

variable {G : Graph} {uList : List ℕ} {c : ℕ} (CG : ConcreteGlue G uList c)

/-- Any `J`-edge incident to a private vertex of piece `i` MUST have supplier `i + 1`. -/
theorem eSup_eq_of_priv_end {eid : ℕ} (heid : eid < CG.J.m) {i : Fin c} {w : ℕ}
    (hw : w < (CG.repPiece i).n) (hpriv : (CG.ports i).length ≤ w)
    (hinc : (CG.J.edges.getD eid (0, 0)).1 = CG.repEmb i w ∨
            (CG.J.edges.getD eid (0, 0)).2 = CG.repEmb i w) :
    CG.eSup eid = i.1 + 1 := by
  have hge : uList.length ≤ CG.repEmb i w := CG.repEmb_priv i w hw hpriv
  by_cases h0 : CG.eSup eid = 0
  · exfalso
    have hc := CG.eSup_ctx eid heid h0
    rcases hinc with h1 | h2 <;> wr_omega
  · obtain ⟨hj, hsup_eq, w₁, hw₁, w₂, hw₂, he1, he2, _⟩ := CG.eSup_piece eid heid h0
    let j : Fin c := ⟨CG.eSup eid - 1, hj⟩
    have hij : j = i := by
      by_contra hne
      rcases hinc with h1 | h2
      · have heq : CG.repEmb j w₁ = CG.repEmb i w := he1.trans h1
        have hw₁_priv : (CG.ports j).length ≤ w₁ := by
          by_contra hlt; push Not at hlt
          have := CG.repEmb_port j w₁ hlt
          have hplt := CG.ports_lt j ((CG.ports j).getD w₁ 0)
            (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
          wr_omega
        exact CG.repEmb_priv_disj j i hne w₁ hw₁ hw₁_priv w hw hpriv heq
      · have heq : CG.repEmb j w₂ = CG.repEmb i w := he2.trans h2
        have hw₂_priv : (CG.ports j).length ≤ w₂ := by
          by_contra hlt; push Not at hlt
          have := CG.repEmb_port j w₂ hlt
          have hplt := CG.ports_lt j ((CG.ports j).getD w₂ 0)
            (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
          wr_omega
        exact CG.repEmb_priv_disj j i hne w₂ hw₂ hw₂_priv w hw hpriv heq
    have hval : CG.eSup eid - 1 = i.1 := congrArg Fin.val hij
    wr_omega

/-- In `J`, `repEmb i w` lies in the context `[0, uList.length)` iff `w` is a terminal
(`w < (ports i).length`). -/
theorem repEmb_lt_uList_iff {i : Fin c} {w : ℕ} (hw : w < (CG.repPiece i).n) :
    CG.repEmb i w < uList.length ↔ w < (CG.ports i).length := by
  constructor
  · intro hlt; by_contra hge; push Not at hge
    have := CG.repEmb_priv i w hw hge; wr_omega
  · intro hlt
    rw [CG.repEmb_port i w hlt]
    exact CG.ports_lt i _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)

/-! ## Section 2: Local row extraction for a piece `i` from a global witness `W_J` -/

/-- The local forest adjacency on `repPiece i` induced by the `i`-supplied tree edges of global
branch `u` in `W_J`. -/
def localBranchAdj (W_J : RowWitness) (i : Fin c) (u : ℕ) : SimpleGraph ℕ where
  Adj w₁ w₂ :=
    w₁ ≠ w₂ ∧ w₁ < (CG.repPiece i).n ∧ w₂ < (CG.repPiece i).n ∧
    ∃ eid ∈ W_J.branchTrees.getD u [],
      eid < CG.J.m ∧ CG.eSup eid = i.1 + 1 ∧
      Joins (CG.J.edges.getD eid (0, 0)) (CG.repEmb i w₁) (CG.repEmb i w₂)
  symm := ⟨fun _ _ ⟨hne, h1, h2, eid, heid, hm, hsup, hj⟩ =>
    ⟨hne.symm, h2, h1, eid, heid, hm, hsup, hj.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Every edge of `localBranchAdj` is an adjacency of `repPiece i`. -/
theorem localBranchAdj_le_repPiece (W_J : RowWitness) (i : Fin c) (u : ℕ) :
    CG.localBranchAdj W_J i u ≤ (CG.repPiece i).adj := by
  intro w₁ w₂ ⟨_, hw₁, hw₂, eid, _, hm, hsup, hj⟩
  obtain ⟨hj_lt, _, a₁, ha₁, a₂, ha₂, he1, he2, hadj⟩ := CG.eSup_piece eid hm (by wr_omega)
  have hfi : (⟨CG.eSup eid - 1, hj_lt⟩ : Fin c) = i := Fin.ext (show CG.eSup eid - 1 = i.1 by wr_omega)
  subst hfi
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hw1_eq := CG.repEmb_inj _ ha₁ hw₁ (he1.trans h1)
    have hw2_eq := CG.repEmb_inj _ ha₂ hw₂ (he2.trans h2)
    rwa [← hw1_eq, ← hw2_eq]
  · have hw1_eq := CG.repEmb_inj _ ha₁ hw₂ (he1.trans h1)
    have hw2_eq := CG.repEmb_inj _ ha₂ hw₁ (he2.trans h2)
    exact SimpleGraph.adj_symm (CG.repPiece _).adj (by rwa [← hw1_eq, ← hw2_eq])

/-- Relational specification of the concrete local row `R_i` extracted at piece `i` from a valid
global witness `W_J` of `R_J` in `(J, X_J)` (Lemma 14.2):
* `parts[idx]` (`idx < parts.length`) are nonempty nodup vertex sets in `repPiece i`, each
  carrying a global branch ID `partBranch[idx] < R_J.graph.n`, partitioning the intersection of
  each global branch with `repPiece i` into its connected components in `localBranchAdj`;
* `padPorts` lists the terminals `< (ports i).length` not met by any part;
* `R_i.graph.n = parts.length + padPorts.length`, `R_i.graph.IsSimple`;
* `R_i.labels[idx]` records the terminals in `parts[idx]` (for `idx < parts.length`), and
  `R_i.labels[parts.length + t] = [padPorts[t]]` (singleton padding);
* every edge of `R_i.graph` joins two distinct parts `idx₁, idx₂ < parts.length` that are adjacent
  in `repPiece i`, and every `i`-supplied joining edge of `W_J` induces an edge of `R_i.graph`. -/
structure IsLocalPieceRow (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness) (i : Fin c)
    (parts : List (List ℕ)) (partBranch : List ℕ) (padPorts : List ℕ) (R_i : ConcreteRow) : Prop where
  parts_len : partBranch.length = parts.length
  partBranch_lt : ∀ idx < parts.length, partBranch.getD idx 0 < R_J.graph.n
  part_nd : ∀ idx < parts.length, (parts.getD idx []).Nodup
  part_lt : ∀ idx < parts.length, ∀ w ∈ parts.getD idx [], w < (CG.repPiece i).n
  part_mem_global : ∀ idx < parts.length, ∀ w ∈ parts.getD idx [],
    CG.repEmb i w ∈ (W_J.branches.getD (partBranch.getD idx 0) []).toFinset
  part_conn : ∀ idx < parts.length,
    ((CG.localBranchAdj W_J i (partBranch.getD idx 0)).induce
      ((parts.getD idx []).toFinset : Set ℕ)).Connected
  part_disj : ∀ idx₁ < parts.length, ∀ idx₂ < parts.length, idx₁ ≠ idx₂ →
    Disjoint (parts.getD idx₁ []).toFinset (parts.getD idx₂ []).toFinset
  part_cover : ∀ u < R_J.graph.n, ∀ w < (CG.repPiece i).n,
    CG.repEmb i w ∈ (W_J.branches.getD u []).toFinset →
    ∃ idx < parts.length, partBranch.getD idx 0 = u ∧ w ∈ parts.getD idx []
  part_closed : ∀ idx < parts.length, ∀ w₁ ∈ parts.getD idx [], ∀ w₂ < (CG.repPiece i).n,
    (CG.localBranchAdj W_J i (partBranch.getD idx 0)).Adj w₁ w₂ → w₂ ∈ parts.getD idx []
  pad_nd : padPorts.Nodup
  pad_iff : ∀ p, p ∈ padPorts ↔
    p < (CG.ports i).length ∧ ∀ idx < parts.length, p ∉ parts.getD idx []
  row_n : R_i.graph.n = parts.length + padPorts.length
  row_simple : R_i.graph.IsSimple
  row_labels_len : R_i.labels.length = R_i.graph.n
  row_label_part : ∀ idx < parts.length,
    (R_i.labels.getD idx []).Nodup ∧
    (R_i.labels.getD idx []).toFinset =
      (parts.getD idx []).toFinset ∩ Finset.range (CG.ports i).length
  row_label_pad : ∀ t < padPorts.length,
    R_i.labels.getD (parts.length + t) [] = [padPorts.getD t 0]
  row_edge_sound : ∀ e ∈ R_i.graph.edges,
    e.1 < parts.length ∧ e.2 < parts.length ∧
    ∃ w₁ ∈ parts.getD e.1 [], ∃ w₂ ∈ parts.getD e.2 [], (CG.repPiece i).adj.Adj w₁ w₂
  row_edge_complete : ∀ j : Fin R_J.graph.m,
    CG.eSup (W_J.joinEdges.getD j.1 0) = i.1 + 1 →
    ∀ w₁ < (CG.repPiece i).n, ∀ w₂ < (CG.repPiece i).n,
      Joins (CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0)) (CG.repEmb i w₁) (CG.repEmb i w₂) →
      ∀ idx₁ < parts.length, partBranch.getD idx₁ 0 = (R_J.graph.edge j).1 → w₁ ∈ parts.getD idx₁ [] →
      ∀ idx₂ < parts.length, partBranch.getD idx₂ 0 = (R_J.graph.edge j).2 → w₂ ∈ parts.getD idx₂ [] →
      R_i.graph.adj.Adj idx₁ idx₂

/-- Every extracted local row `R_i` is a valid `ConcreteRow` on `(CG.ports i).length` terminals. -/
theorem IsLocalPieceRow.isValid {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {i : Fin c} {parts : List (List ℕ)} {partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hL : CG.IsLocalPieceRow X_J R_J W_J i parts partBranch padPorts R_i) :
    R_i.IsValid (CG.ports i).length := by
  refine ⟨hL.row_simple, hL.row_labels_len, ?_, ?_⟩
  · intro u hu
    by_cases hup : u < parts.length
    · obtain ⟨hnd, hfin⟩ := hL.row_label_part u hup
      refine ⟨hnd, fun p hp => ?_⟩
      have hm : p ∈ (R_i.labels.getD u []).toFinset := List.mem_toFinset.mpr hp
      rw [hfin] at hm; exact Finset.mem_range.mp (Finset.mem_inter.mp hm).2
    · let t := u - parts.length
      have ht : t < padPorts.length := by have := hL.row_n; wr_omega
      have hu_eq : u = parts.length + t := by wr_omega
      rw [hu_eq, hL.row_label_pad t ht]
      refine ⟨List.nodup_singleton _, fun p hp => ?_⟩
      rw [List.mem_singleton] at hp; subst hp
      exact (hL.pad_iff _).mp (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht) |>.1
  · intro u hu v hv huv
    rw [Finset.disjoint_left]
    intro p hpu hpv
    by_cases hup : u < parts.length <;> by_cases hvp : v < parts.length
    · rw [(hL.row_label_part u hup).2] at hpu
      rw [(hL.row_label_part v hvp).2] at hpv
      exact Finset.disjoint_left.mp (hL.part_disj u hup v hvp huv)
        (Finset.mem_inter.mp hpu).1 (Finset.mem_inter.mp hpv).1
    · rw [(hL.row_label_part u hup).2] at hpu
      let t := v - parts.length
      have ht : t < padPorts.length := by have := hL.row_n; wr_omega
      rw [show v = parts.length + t by wr_omega, hL.row_label_pad t ht] at hpv
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hpv
      subst hpv
      have hpad := (hL.pad_iff (padPorts.getD t 0)).mp (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
      exact hpad.2 u hup (List.mem_toFinset.mp (Finset.mem_inter.mp hpu).1)
    · rw [(hL.row_label_part v hvp).2] at hpv
      let t := u - parts.length
      have ht : t < padPorts.length := by have := hL.row_n; wr_omega
      rw [show u = parts.length + t by wr_omega, hL.row_label_pad t ht] at hpu
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hpu
      subst hpu
      have hpad := (hL.pad_iff (padPorts.getD t 0)).mp (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
      exact hpad.2 v hvp (List.mem_toFinset.mp (Finset.mem_inter.mp hpv).1)
    · let t₁ := u - parts.length
      let t₂ := v - parts.length
      have ht₁ : t₁ < padPorts.length := by have := hL.row_n; wr_omega
      have ht₂ : t₂ < padPorts.length := by have := hL.row_n; wr_omega
      rw [show u = parts.length + t₁ by wr_omega, hL.row_label_pad t₁ ht₁] at hpu
      rw [show v = parts.length + t₂ by wr_omega, hL.row_label_pad t₂ ht₂] at hpv
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hpu hpv
      have heq : padPorts.getD t₁ 0 = padPorts.getD t₂ 0 := hpu.symm.trans hpv
      have ht12 := injOn_getD_of_nodup hL.pad_nd (Finset.mem_range.mpr ht₁) (Finset.mem_range.mpr ht₂) heq
      wr_omega

/-- **Lemma 14.2:** any part missing all terminals of `repPiece i` is a whole unnamed
global branch of `W_J`, so the extracted local row `R_i` has detail at most `R_J.detail`. -/
theorem IsLocalPieceRow.detail_le {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    (hXJ_ctx : ∀ v ∈ X_J, v < uList.length)
    (hWJ : W_J.IsValid CG.J X_J R_J)
    {i : Fin c} {parts : List (List ℕ)} {partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hL : CG.IsLocalPieceRow X_J R_J W_J i parts partBranch padPorts R_i) :
    R_i.detail ≤ R_J.detail := by
  -- Helper: any part `idx < parts.length` with empty label equals the entire global branch
  -- `u = partBranch[idx]`, and `u` is unnamed in `R_J`.
  have hunlab : ∀ idx < parts.length, R_i.labels.getD idx [] = [] →
      (parts.getD idx []).toFinset.image (CG.repEmb i) =
        (W_J.branches.getD (partBranch.getD idx 0) []).toFinset ∧
      R_J.labels.getD (partBranch.getD idx 0) [] = [] := by
    intro idx hidx hemp
    let u := partBranch.getD idx 0
    have hu : u < R_J.graph.n := hL.partBranch_lt idx hidx
    have hwu := hWJ.2.2.2.1 u hu
    -- Every `w ∈ parts[idx]` is private (`≥ (ports i).length`), because `R_i.labels[idx] = []`.
    have hpriv : ∀ w ∈ parts.getD idx [], (CG.ports i).length ≤ w := by
      intro w hw
      by_contra hlt; push Not at hlt
      have hmem : w ∈ (R_i.labels.getD idx []).toFinset := by
        rw [(hL.row_label_part idx hidx).2]
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hw, Finset.mem_range.mpr hlt⟩
      rw [hemp] at hmem; simp at hmem
    -- Show `(parts[idx]).toFinset.image (repEmb i) = (W_J.branches[u]).toFinset`.
    have hsub : (parts.getD idx []).toFinset.image (CG.repEmb i) ⊆ (W_J.branches.getD u []).toFinset := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact hL.part_mem_global idx hidx w (List.mem_toFinset.mp hw)
    have hfull : (parts.getD idx []).toFinset.image (CG.repEmb i) = (W_J.branches.getD u []).toFinset := by
      apply Finset.Subset.antisymm hsub
      intro y hy
      obtain ⟨⟨w₀, hw₀⟩⟩ := (hL.part_conn idx hidx).nonempty
      have hx₀ : CG.repEmb i w₀ ∈ (W_J.branches.getD u []).toFinset :=
        hL.part_mem_global idx hidx w₀ (List.mem_toFinset.mp hw₀)
      obtain ⟨wk⟩ := hwu.2.2.2.2.2.1.preconnected ⟨CG.repEmb i w₀, hx₀⟩ ⟨y, hy⟩
      -- Walk inside the global branch tree of `u`: starting in `parts[idx]`, every step stays in
      -- `parts[idx]` because every incident `J`-edge to a private vertex has supplier `i + 1`.
      suffices hwalk : ∀ (a b : ((W_J.branches.getD u []).toFinset : Set ℕ))
          (wp : ((branchTreeGraph CG.J (W_J.branchTrees.getD u [])).induce
            ((W_J.branches.getD u []).toFinset : Set ℕ)).Walk a b),
          a.1 ∈ (parts.getD idx []).toFinset.image (CG.repEmb i) →
          b.1 ∈ (parts.getD idx []).toFinset.image (CG.repEmb i) by
        exact hwalk ⟨CG.repEmb i w₀, hx₀⟩ ⟨y, hy⟩ wk (Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩)
      intro a b wp
      induction wp with
      | nil => exact id
      | @cons a z b haz _ ih =>
        intro ha
        obtain ⟨wa, hwa, hwa_eq⟩ := Finset.mem_image.mp ha
        have hwa_mem : wa ∈ parts.getD idx [] := List.mem_toFinset.mp hwa
        have hwa_lt : wa < (CG.repPiece i).n := hL.part_lt idx hidx wa hwa_mem
        have hwa_priv : (CG.ports i).length ≤ wa := hpriv wa hwa_mem
        obtain ⟨hne, eid, heid, hm, hjoin⟩ := haz
        have hinc : (CG.J.edges.getD eid (0, 0)).1 = CG.repEmb i wa ∨
            (CG.J.edges.getD eid (0, 0)).2 = CG.repEmb i wa := by
          rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl (h1.trans hwa_eq.symm)
          · exact Or.inr (h2.trans hwa_eq.symm)
        have hsup := CG.eSup_eq_of_priv_end hm hwa_lt hwa_priv hinc
        obtain ⟨hj_lt, _, q₁, hq₁, q₂, hq₂, he1, he2, _⟩ := CG.eSup_piece eid hm (by wr_omega)
        have hfi : (⟨CG.eSup eid - 1, hj_lt⟩ : Fin c) = i := Fin.ext (show CG.eSup eid - 1 = i.1 by wr_omega)
        rw [hfi] at hq₁ hq₂ he1 he2
        have hz_img : ∃ wz < (CG.repPiece i).n, CG.repEmb i wz = z.1 := by
          rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨q₂, hq₂, he2.trans h2⟩
          · exact ⟨q₁, hq₁, he1.trans h1⟩
        obtain ⟨wz, hwz_lt, hwz_eq⟩ := hz_img
        have hloc_adj : (CG.localBranchAdj W_J i u).Adj wa wz :=
          ⟨fun h => hne (hwa_eq.symm.trans ((congrArg (CG.repEmb i) h).trans hwz_eq)),
            hwa_lt, hwz_lt, eid, heid, hm, hsup,
            by rw [hwa_eq, hwz_eq]; exact hjoin⟩
        have hwz_mem := hL.part_closed idx hidx wa hwa_mem wz hwz_lt hloc_adj
        exact ih (Finset.mem_image.mpr ⟨wz, List.mem_toFinset.mpr hwz_mem, hwz_eq⟩)
    -- Since every vertex of `W_J.branches[u]` is private to `repPiece i`, it misses `X_J`.
    have hlab_empty : R_J.labels.getD u [] = [] := by
      by_contra hne
      cases hl : R_J.labels.getD u [] with
      | nil => exact hne hl
      | cons k ks =>
        have hk : k ∈ R_J.labels.getD u [] := hl ▸ List.mem_cons_self ..
        have hx_in : X_J.getD k 0 ∈ (W_J.branches.getD u []).toFinset ∩ X_J.toFinset := by
          rw [hwu.2.2.1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)
        have hx_br := (Finset.mem_inter.mp hx_in).1
        have hx_X := List.mem_toFinset.mp (Finset.mem_inter.mp hx_in).2
        rw [← hfull] at hx_br
        obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hx_br
        have hge := CG.repEmb_priv i w (hL.part_lt idx hidx w (List.mem_toFinset.mp hw))
          (hpriv w (List.mem_toFinset.mp hw))
        have hlt := hXJ_ctx _ hx_X
        wr_omega
    exact ⟨hfull, hlab_empty⟩
  -- Inject unlabeled indices of `R_i` into unlabeled indices of `R_J` via `idx ↦ partBranch[idx]`.
  unfold ConcreteRow.detail
  have hnd1 := (List.nodup_range (n := R_i.graph.n)).filter fun idx => (R_i.labels.getD idx []).isEmpty
  have hnd2 := (List.nodup_range (n := R_J.graph.n)).filter fun u => (R_J.labels.getD u []).isEmpty
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_le_card_of_injOn (fun idx => partBranch.getD idx 0) ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range, List.isEmpty_iff] at hidx ⊢
    have hlt_parts : idx < parts.length := by
      by_contra hge
      let t := idx - parts.length
      have ht : t < padPorts.length := by have := hL.row_n; wr_omega
      have hpad := hL.row_label_pad t ht
      rw [show parts.length + t = idx by wr_omega, hidx.2] at hpad
      exact List.cons_ne_nil _ _ hpad.symm
    exact ⟨hL.partBranch_lt idx hlt_parts, (hunlab idx hlt_parts hidx.2).2⟩
  · intro idx₁ h₁ idx₂ h₂ heq
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range, List.isEmpty_iff] at h₁ h₂
    have hp₁ : idx₁ < parts.length := by
      by_contra hge
      have hpad := hL.row_label_pad (idx₁ - parts.length) (by have := hL.row_n; wr_omega)
      rw [show parts.length + (idx₁ - parts.length) = idx₁ by wr_omega, h₁.2] at hpad
      exact List.cons_ne_nil _ _ hpad.symm
    have hp₂ : idx₂ < parts.length := by
      by_contra hge
      have hpad := hL.row_label_pad (idx₂ - parts.length) (by have := hL.row_n; wr_omega)
      rw [show parts.length + (idx₂ - parts.length) = idx₂ by wr_omega, h₂.2] at hpad
      exact List.cons_ne_nil _ _ hpad.symm
    by_contra hne
    have h1 := (hunlab idx₁ hp₁ h₁.2).1
    have h2 := (hunlab idx₂ hp₂ h₂.2).1
    dsimp only at heq
    rw [heq] at h1
    obtain ⟨⟨w₁, hw₁⟩⟩ := (hL.part_conn idx₁ hp₁).nonempty
    have hmem : CG.repEmb i w₁ ∈ (parts.getD idx₂ []).toFinset.image (CG.repEmb i) := by
      rw [h2, ← h1]; exact Finset.mem_image.mpr ⟨w₁, hw₁, rfl⟩
    obtain ⟨w₂, hw₂, hw_eq⟩ := Finset.mem_image.mp hmem
    have hw12 := CG.repEmb_inj i (hL.part_lt idx₂ hp₂ w₂ (List.mem_toFinset.mp hw₂))
      (hL.part_lt idx₁ hp₁ w₁ (List.mem_toFinset.mp hw₁)) hw_eq
    exact Finset.disjoint_left.mp (hL.part_disj idx₁ hp₁ idx₂ hp₂ hne) hw₁ (hw12 ▸ hw₂)

/-- `W_J` directly witnesses that the extracted local row `R_i` has a model in `repPiece i`. -/
theorem IsLocalPieceRow.hasModel {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {i : Fin c} {parts : List (List ℕ)} {partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hL : CG.IsLocalPieceRow X_J R_J W_J i parts partBranch padPorts R_i) :
    (R_i.toRow (List.range (CG.ports i).length) List.nodup_range (by simpa using hL.isValid)).HasModel
      (CG.repPiece i) := by
  let a_i := (CG.ports i).length
  let B (u : ℕ) : Finset ℕ :=
    if u < parts.length then (parts.getD u []).toFinset
    else {padPorts.getD (u - parts.length) 0}
  refine ⟨RowModel.mkOfAdj (fun u => B u.1) ?_ ?_ ?_ ?_ ?_⟩
  · intro u w hw
    have hu2 : u.1 < R_i.graph.n := u.2
    dsimp only [B] at hw; split_ifs at hw with hu
    · exact hL.part_lt u.1 hu w (List.mem_toFinset.mp hw)
    · rw [Finset.mem_singleton] at hw; subst hw
      have ht : u.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
      have hp := (hL.pad_iff (padPorts.getD (u.1 - parts.length) 0)).mp
        (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
      exact Nat.lt_of_lt_of_le hp.1 (CG.repPiece_ge i)
  · intro u
    dsimp only [B]; split_ifs with hu
    · exact (hL.part_conn u.1 hu).mono (fun _ _ h => CG.localBranchAdj_le_repPiece W_J i _ h)
    · refine { nonempty := ⟨⟨_, Finset.mem_singleton_self _⟩⟩
               preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_ }
      have hx' : x = padPorts.getD (u.1 - parts.length) 0 := Finset.mem_singleton.mp hx
      have hy' : y = padPorts.getD (u.1 - parts.length) 0 := Finset.mem_singleton.mp hy
      have : (⟨x, hx⟩ : (({padPorts.getD (u.1 - parts.length) 0} : Finset ℕ) : Set ℕ)) = ⟨y, hy⟩ :=
        Subtype.ext (hx'.trans hy'.symm)
      rw [this]
  · intro u v huv
    have hu2 : u.1 < R_i.graph.n := u.2
    have hv2 : v.1 < R_i.graph.n := v.2
    have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    dsimp only [B]; split_ifs with hu hv hv'
    · exact hL.part_disj u.1 hu v.1 hv hne
    · rw [Finset.disjoint_singleton_right]
      intro hm
      have ht : v.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
      exact ((hL.pad_iff _).mp (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)).2
        u.1 hu (List.mem_toFinset.mp hm)
    · rw [Finset.disjoint_singleton_left]
      intro hm
      have ht : u.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
      exact ((hL.pad_iff _).mp (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)).2
        v.1 hv' (List.mem_toFinset.mp hm)
    · rw [Finset.disjoint_singleton]
      intro heq
      have ht₁ : u.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
      have ht₂ : v.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
      have h12 := injOn_getD_of_nodup hL.pad_nd (Finset.mem_range.mpr ht₁) (Finset.mem_range.mpr ht₂) heq
      wr_omega
  · intro u
    have hu2 : u.1 < R_i.graph.n := u.2
    have hrange_fin : (List.range a_i).toFinset = Finset.range a_i := by ext x; simp
    have hlbl_range : ((R_i.labels.getD u.1 []).map fun j => (List.range a_i).getD j 0).toFinset =
        (R_i.labels.getD u.1 []).toFinset := by
      ext p; simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hjl := (hL.isValid.2.2.1 u.1 hu2).2 j hj
        rw [List.getD_eq_getElem (List.range a_i) 0 (by rw [List.length_range]; exact hjl),
          List.getElem_range]; exact hj
      · intro hp
        have hpl := (hL.isValid.2.2.1 u.1 hu2).2 p hp
        exact ⟨p, hp, by rw [List.getD_eq_getElem (List.range a_i) 0 (by rw [List.length_range]; exact hpl),
          List.getElem_range]⟩
    have hgoal : B u.1 ∩ Finset.range a_i = (R_i.labels.getD u.1 []).toFinset := by
      dsimp only [B]; split_ifs with hu
      · exact (hL.row_label_part u.1 hu).2.symm
      · have ht : u.1 - parts.length < padPorts.length := by have := hL.row_n; wr_omega
        have hpad_u := hL.row_label_pad (u.1 - parts.length) ht
        rw [show parts.length + (u.1 - parts.length) = u.1 by wr_omega] at hpad_u
        rw [hpad_u]
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        have hp := (hL.pad_iff (padPorts.getD (u.1 - parts.length) 0)).mp
          (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp.1⟩⟩
    calc B u.1 ∩ (List.range a_i).toFinset
        = B u.1 ∩ Finset.range a_i := congrArg (B u.1 ∩ ·) hrange_fin
      _ = (R_i.labels.getD u.1 []).toFinset := hgoal
      _ = ((R_i.labels.getD u.1 []).map fun j => (List.range a_i).getD j 0).toFinset := hlbl_range.symm
  · intro u v huv
    obtain ⟨_, e, he, hj⟩ := huv
    obtain ⟨h1p, h2p, w₁, hw₁, w₂, hw₂, hadj⟩ := hL.row_edge_sound e he
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨w₁, ?_, w₂, ?_, hadj⟩
      · dsimp only [B]; rw [← h1]; simp only [h1p, ↓reduceIte]; exact List.mem_toFinset.mpr hw₁
      · dsimp only [B]; rw [← h2]; simp only [h2p, ↓reduceIte]; exact List.mem_toFinset.mpr hw₂
    · refine ⟨w₂, ?_, w₁, ?_, SimpleGraph.adj_symm (CG.repPiece i).adj hadj⟩
      · dsimp only [B]; rw [← h2]; simp only [h2p, ↓reduceIte]; exact List.mem_toFinset.mpr hw₂
      · dsimp only [B]; rw [← h1]; simp only [h1p, ↓reduceIte]; exact List.mem_toFinset.mpr hw₁

/-! ## Section 3: Gluing lifted local witnesses and single-pass tree trimming -/

/-- The raw glued vertex set for global branch `u` in `G` obtained by taking the context vertices of
`W_J.branches[u]` together with the lifted vertices of all non-padding parts of every piece `i`
belonging to global branch `u`. -/
def gluedBranchVerts (W_J : RowWitness) (parts : Fin c → List (List ℕ))
    (partBranch : Fin c → List ℕ) (W_i : Fin c → RowWitness) (u : ℕ) : Finset ℕ :=
  (((W_J.branches.getD u []).filter fun v => v < uList.length).map fun v => uList.getD v 0).toFinset ∪
  (Finset.univ : Finset (Fin c)).biUnion fun i =>
    ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
      ((W_i i).branches.getD idx []).toFinset.image (CG.origVert i)

/-- The raw glued original edge IDs in `G` for global branch `u`: all context-supplied tree edges of
`W_J.branchTrees[u]` plus all lifted branch-tree edges of non-padding parts of every piece `i`
belonging to global branch `u`. -/
def gluedBranchEdges (W_J : RowWitness) (parts : Fin c → List (List ℕ))
    (partBranch : Fin c → List ℕ) (W_i : Fin c → RowWitness) (u : ℕ) : Finset ℕ :=
  (((W_J.branchTrees.getD u []).filter fun eid => CG.eSup eid == 0).map CG.eOrigId).toFinset ∪
  (Finset.univ : Finset (Fin c)).biUnion fun i =>
    ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
      ((W_i i).branchTrees.getD idx []).toFinset.image (CG.origEdge i)

/-- **Lemma 14.2 algorithmic lifting soundness:**
given a global witness `W_J` of `R_J` in `(J, X_J)` (where `X = X_J.map (uList.getD · 0)`), an
extracted local row `(parts i, partBranch i, padPorts i, R_i i)` at each piece `i : Fin c`, and a
lifted local witness `W_i i` of `R_i i` in `(origPiece i, List.range (ports i).length)`:
1. For every `u < R_J.graph.n`, the glued vertex set `B u := gluedBranchVerts ... u` lies in
   `Finset.range G.n`, intersects `X` in `R_J.labels[u]`, is pairwise disjoint across `u`, every
   edge in `E u := gluedBranchEdges ... u` lies inside `B u`, and `(B u, E u)` is **connected**
   in `G`!
2. Therefore, ANY `RowWitness W_G` obtained by trimming each `(B u, E u)` once to a spanning tree
   (e.g. by BFS/DFS) and lifting each joining edge via `eOrigId` (for context supplier `0`) or
   `origEdge i` (for piece supplier `i + 1`) satisfies `W_G.IsValid G X R_J`! -/
theorem gluedBranch_properties {X_J : List ℕ} (hXJ_lt : ∀ v ∈ X_J, v < uList.length)
    {R_J : ConcreteRow} (hRJ : R_J.IsValid X_J.length)
    {W_J : RowWitness} (hWJ : W_J.IsValid CG.J X_J R_J)
    {parts : Fin c → List (List ℕ)} {partBranch padPorts : Fin c → List ℕ}
    {R_i : Fin c → ConcreteRow} {W_i : Fin c → RowWitness}
    (hL : ∀ i : Fin c, CG.IsLocalPieceRow X_J R_J W_J i (parts i) (partBranch i) (padPorts i) (R_i i))
    (hWi : ∀ i : Fin c, (W_i i).IsValid (CG.origPiece i) (List.range (CG.ports i).length) (R_i i)) :
    let X := X_J.map fun v => uList.getD v 0
    let B := CG.gluedBranchVerts W_J parts partBranch W_i
    let E := CG.gluedBranchEdges W_J parts partBranch W_i
    (∀ u < R_J.graph.n,
      (∀ v ∈ B u, v < G.n) ∧
      B u ∩ X.toFinset = ((R_J.labels.getD u []).map fun k => X.getD k 0).toFinset ∧
      (∀ eid ∈ E u, eid < G.m ∧
        (G.edges.getD eid (0, 0)).1 ∈ B u ∧ (G.edges.getD eid (0, 0)).2 ∈ B u) ∧
      ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Connected) ∧
    (∀ u < R_J.graph.n, ∀ v < R_J.graph.n, u ≠ v → Disjoint (B u) (B v)) ∧
    (∀ j : Fin R_J.graph.m,
      ∃ eid, ∃ heid : eid < G.m,
        ∃ a ∈ B (R_J.graph.edge j).1, ∃ b ∈ B (R_J.graph.edge j).2,
          Joins (G.edge ⟨eid, heid⟩) a b) := by
  intro X B E
  -- Helper: a lifted local branch vertex `origVert i w` lies in `uList` iff `w < (ports i).length`,
  -- in which case it equals `uList[(ports i)[w]]` and `repEmb i w ∈ W_J.branches[u]`.
  have hWi_inter_ports : ∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length) (p : ℕ),
      p ∈ ((W_i i).branches.getD idx []).toFinset ∧ p < (CG.ports i).length ↔
        p ∈ (parts i).getD idx [] ∧ p < (CG.ports i).length := by
    intro i idx hidx p
    have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
    have hw := ((hWi i).2.2.2.1 idx hidx_lt).2.2.1
    have hrange : (List.range (CG.ports i).length).toFinset = Finset.range (CG.ports i).length := by
      ext x; simp
    have hlbl : (((R_i i).labels.getD idx []).map fun j => (List.range (CG.ports i).length).getD j 0).toFinset =
        ((parts i).getD idx []).toFinset ∩ Finset.range (CG.ports i).length := by
      rw [← ((hL i).row_label_part idx hidx).2]
      ext q; simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hjl := ((hL i).isValid.2.2.1 idx hidx_lt).2 j hj
        rw [List.getD_eq_getElem (List.range (CG.ports i).length) 0 (by rw [List.length_range]; exact hjl),
          List.getElem_range]; exact hj
      · intro hq
        have hql := ((hL i).isValid.2.2.1 idx hidx_lt).2 q hq
        exact ⟨q, hq, by rw [List.getD_eq_getElem (List.range (CG.ports i).length) 0 (by rw [List.length_range]; exact hql),
          List.getElem_range]⟩
    have hmem : p ∈ ((W_i i).branches.getD idx []).toFinset ∩ Finset.range (CG.ports i).length ↔
        p ∈ ((parts i).getD idx []).toFinset ∩ Finset.range (CG.ports i).length := by
      rw [hrange] at hw; rw [hw, hlbl]
    simpa [Finset.mem_inter, Finset.mem_range, List.mem_toFinset] using hmem
  -- Context intersection characterization: `v ∈ B u ∧ v ∈ uList ↔ ∃ k < uList.length, k ∈ W_J.branches[u] ∧ uList[k] = v`.
  have hB_inter_uList : ∀ u < R_J.graph.n, ∀ v,
      v ∈ B u ∧ v ∈ uList ↔
        ∃ k < uList.length, k ∈ (W_J.branches.getD u []).toFinset ∧ uList.getD k 0 = v := by
    intro u hu v
    constructor
    · rintro ⟨hvB, hvu⟩
      rcases Finset.mem_union.mp hvB with hctx | hpc
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
        obtain ⟨k, ⟨hk_br, hk_lt⟩, rfl⟩ := hctx
        exact ⟨k, hk_lt, List.mem_toFinset.mpr hk_br, rfl⟩
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_range, Finset.mem_image] at hpc
        obtain ⟨i, idx, ⟨hidx, hbr_u⟩, w, hw_br, hw_eq⟩ := hpc
        have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
        have hw_lt : w < (CG.origPiece i).n := ((hWi i).2.2.2.1 idx hidx_lt).2.1 w hw_br
        have hw_port : w < (CG.ports i).length := by
          by_contra hge; push Not at hge
          exact CG.origVert_priv i w hw_lt hge (hw_eq.symm ▸ hvu)
        have hw_in_part := ((hWi_inter_ports i idx hidx w).mp ⟨hw_br, hw_port⟩).1
        have hmem_WJ := (hL i).part_mem_global idx hidx w hw_in_part
        rw [hbr_u, CG.repEmb_port i w hw_port] at hmem_WJ
        have hplt := CG.ports_lt i ((CG.ports i).getD w 0)
          (by rw [List.getD_eq_getElem _ _ hw_port]; exact List.getElem_mem hw_port)
        exact ⟨(CG.ports i).getD w 0, hplt, hmem_WJ, (CG.origVert_port i w hw_port).symm.trans hw_eq⟩
    · rintro ⟨k, hk_lt, hk_br, rfl⟩
      refine ⟨Finset.mem_union_left _ ?_, by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt⟩
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨k, ⟨List.mem_toFinset.mp hk_br, hk_lt⟩, rfl⟩
  -- Private vertex characterization: `v ∈ B u ∧ v ∉ uList` comes from a unique `(i, idx, w)`.
  have hB_priv : ∀ u < R_J.graph.n, ∀ v ∈ B u, v ∉ uList →
      ∃ (i : Fin c) (idx : ℕ) (_ : idx < (parts i).length),
        (partBranch i).getD idx 0 = u ∧
        ∃ w ∈ ((W_i i).branches.getD idx []).toFinset,
          (CG.ports i).length ≤ w ∧ w < (CG.origPiece i).n ∧ CG.origVert i w = v := by
    intro u _ v hvB hvnu
    rcases Finset.mem_union.mp hvB with hctx | hpc
    · exfalso
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
      obtain ⟨k, ⟨_, hk_lt⟩, rfl⟩ := hctx
      exact hvnu (by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt)
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_range, Finset.mem_image] at hpc
      obtain ⟨i, idx, ⟨hidx, hbr_u⟩, w, hw_br, hw_eq⟩ := hpc
      have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
      have hw_lt : w < (CG.origPiece i).n := ((hWi i).2.2.2.1 idx hidx_lt).2.1 w hw_br
      have hw_ge : (CG.ports i).length ≤ w := by
        by_contra hlt; push Not at hlt
        have hplt := CG.ports_lt i ((CG.ports i).getD w 0)
          (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
        have hvu : v ∈ uList := by
          rw [← hw_eq, CG.origVert_port i w hlt, List.getD_eq_getElem _ _ hplt]
          exact List.getElem_mem hplt
        exact hvnu hvu
      exact ⟨i, idx, hidx, hbr_u, w, hw_br, hw_ge, hw_lt, hw_eq⟩
  -- Helper: membership of context / piece edges in `(E u).toList` gives `branchTreeGraph` edges.
  have hctx_edge_mem : ∀ u < R_J.graph.n, ∀ eid ∈ W_J.branchTrees.getD u [], CG.eSup eid = 0 →
      CG.eOrigId eid ∈ E u := fun u _ eid heid hsup =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨eid, List.mem_filter.mpr ⟨heid, beq_iff_eq.mpr hsup⟩, rfl⟩))
  have hpiece_edge_mem : ∀ (u : ℕ) (i : Fin c) (idx : ℕ), idx < (parts i).length →
      (partBranch i).getD idx 0 = u → ∀ e ∈ (W_i i).branchTrees.getD idx [],
      CG.origEdge i e ∈ E u := fun u i idx hidx hbu e he =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
        Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩⟩⟩)
  -- Helper: any two vertices in `((W_i i).branches[idx]).image (origVert i)` are connected in `(B u, E u)`.
  have hpiece_reach : ∀ (u : ℕ) (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
      (hbu : (partBranch i).getD idx 0 = u) (w₁ w₂ : ℕ)
      (hw₁ : w₁ ∈ ((W_i i).branches.getD idx []).toFinset)
      (hw₂ : w₂ ∈ ((W_i i).branches.getD idx []).toFinset),
      ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
        ⟨CG.origVert i w₁, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
            Finset.mem_image.mpr ⟨w₁, hw₁, rfl⟩⟩⟩)⟩
        ⟨CG.origVert i w₂, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
            Finset.mem_image.mpr ⟨w₂, hw₂, rfl⟩⟩⟩)⟩ := by
    intro u i idx hidx hbu w₁ w₂ hw₁ hw₂
    have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
    have hwi := (hWi i).2.2.2.1 idx hidx_lt
    obtain ⟨wk⟩ := hwi.2.2.2.2.2.1.preconnected ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    have hmemB : ∀ w ∈ ((W_i i).branches.getD idx []).toFinset, CG.origVert i w ∈ B u :=
      fun w hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
          Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩⟩)
    suffices hwalk : ∀ (a b : (((W_i i).branches.getD idx []).toFinset : Set ℕ))
        (wp : ((branchTreeGraph (CG.origPiece i) ((W_i i).branchTrees.getD idx [])).induce
          (((W_i i).branches.getD idx []).toFinset : Set ℕ)).Walk a b),
        ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
          ⟨CG.origVert i a.1, hmemB a.1 a.2⟩ ⟨CG.origVert i b.1, hmemB b.1 b.2⟩ by
      exact hwalk ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ wk
    intro a b wp
    induction wp with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a z b haz _ ih =>
      obtain ⟨hne, e, he, hem, hjoin⟩ := haz
      obtain ⟨hgm, hjg⟩ := CG.origEdge_spec i e hem
      have hne_o : CG.origVert i a.1 ≠ CG.origVert i z.1 :=
        fun h => hne (CG.origVert_inj i (hwi.2.1 a.1 a.2) (hwi.2.1 z.1 z.2) h)
      have hjg' : Joins (G.edges.getD (CG.origEdge i e) (0, 0)) (CG.origVert i a.1) (CG.origVert i z.1) := by
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at hjg
        · rw [h1, h2] at hjg; exact hjg.symm
      have hstep : ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Adj
          ⟨CG.origVert i a.1, hmemB a.1 a.2⟩ ⟨CG.origVert i z.1, hmemB z.1 z.2⟩ :=
        ⟨hne_o, CG.origEdge i e, Finset.mem_toList.mpr (hpiece_edge_mem u i idx hidx hbu e he), hgm, hjg'⟩
      exact (SimpleGraph.Adj.reachable hstep).trans ih
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: properties of each global branch `u < R_J.graph.n`.
    intro u hu
    have hwu := hWJ.2.2.2.1 u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `v ∈ B u → v < G.n`
      intro v hv
      rcases Finset.mem_union.mp hv with hctx | hpc
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
        obtain ⟨k, ⟨_, hk_lt⟩, rfl⟩ := hctx
        exact CG.hu_lt _ (by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt)
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_range, Finset.mem_image] at hpc
        obtain ⟨i, idx, ⟨hidx, _⟩, w, hw_br, rfl⟩ := hpc
        have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
        exact CG.origVert_lt i w (((hWi i).2.2.2.1 idx hidx_lt).2.1 w hw_br)
    · -- `B u ∩ X.toFinset = (R_J.labels[u].map (X.getD · 0)).toFinset`
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hvB, hvX⟩
        obtain ⟨k, hkXJ, rfl⟩ := List.mem_map.mp hvX
        have hk_lt : k < uList.length := hXJ_lt k hkXJ
        have hvu : uList.getD k 0 ∈ uList := by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt
        obtain ⟨k', hk'_lt, hk'_br, hk'_eq⟩ := (hB_inter_uList u hu _).mp ⟨hvB, hvu⟩
        have hk_eq : k' = k := injOn_getD_of_nodup CG.hu_nd (Finset.mem_range.mpr hk'_lt)
          (Finset.mem_range.mpr hk_lt) hk'_eq
        subst hk_eq
        have hk_in : k' ∈ (W_J.branches.getD u []).toFinset ∩ X_J.toFinset :=
          Finset.mem_inter.mpr ⟨hk'_br, List.mem_toFinset.mpr hkXJ⟩
        rw [hwu.2.2.1] at hk_in
        simp only [List.mem_toFinset, List.mem_map] at hk_in
        obtain ⟨j, hj, hjeq⟩ := hk_in
        have hjl := (hRJ.2.2.1 u hu).2 j hj
        refine ⟨j, hj, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [X, hjl]), List.getElem_map,
          ← List.getD_eq_getElem X_J 0 hjl, hjeq]
      · rintro ⟨j, hj, rfl⟩
        have hjl := (hRJ.2.2.1 u hu).2 j hj
        have hgetX : X.getD j 0 = uList.getD (X_J.getD j 0) 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [X, hjl]), List.getElem_map, List.getD_eq_getElem X_J 0 hjl]
        have hk_in : X_J.getD j 0 ∈ (W_J.branches.getD u []).toFinset ∩ X_J.toFinset := by
          rw [hwu.2.2.1]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩)
        have hk_br := (Finset.mem_inter.mp hk_in).1
        have hk_XJ := List.mem_toFinset.mp (Finset.mem_inter.mp hk_in).2
        rw [hgetX]
        exact ⟨((hB_inter_uList u hu _).mpr ⟨X_J.getD j 0, hXJ_lt _ hk_XJ, hk_br, rfl⟩).1,
          List.mem_map.mpr ⟨X_J.getD j 0, hk_XJ, rfl⟩⟩
    · -- Every `eid ∈ E u` has `eid < G.m` and both endpoints in `B u`.
      intro eid heid
      rcases Finset.mem_union.mp heid with hctx | hpc
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hctx
        obtain ⟨jeid, ⟨hjeid_mem, hsup0⟩, rfl⟩ := hctx
        obtain ⟨hjm, h1br, h2br⟩ := hwu.2.2.2.2.1 jeid hjeid_mem
        obtain ⟨h1lt, h2lt, hgm, hjg⟩ := CG.eSup_ctx jeid hjm hsup0
        have hm1 : uList.getD (CG.J.edges.getD jeid (0, 0)).1 0 ∈ B u :=
          ((hB_inter_uList u hu _).mpr ⟨_, h1lt, h1br, rfl⟩).1
        have hm2 : uList.getD (CG.J.edges.getD jeid (0, 0)).2 0 ∈ B u :=
          ((hB_inter_uList u hu _).mpr ⟨_, h2lt, h2br, rfl⟩).1
        rcases hjg with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨hgm, ha.symm ▸ hm1, hb.symm ▸ hm2⟩
        · exact ⟨hgm, ha.symm ▸ hm2, hb.symm ▸ hm1⟩
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_range, Finset.mem_image] at hpc
        obtain ⟨i, idx, ⟨hidx, hbu⟩, e, he_mem, rfl⟩ := hpc
        have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
        obtain ⟨hem, h1br, h2br⟩ := ((hWi i).2.2.2.1 idx hidx_lt).2.2.2.2.1 e (List.mem_toFinset.mp he_mem)
        obtain ⟨hgm, hjg⟩ := CG.origEdge_spec i e hem
        have hm1 : CG.origVert i ((CG.origPiece i).edges.getD e (0, 0)).1 ∈ B u :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
              Finset.mem_image.mpr ⟨_, h1br, rfl⟩⟩⟩)
        have hm2 : CG.origVert i ((CG.origPiece i).edges.getD e (0, 0)).2 ∈ B u :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
              Finset.mem_image.mpr ⟨_, h2br, rfl⟩⟩⟩)
        rcases hjg with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨hgm, ha.symm ▸ hm1, hb.symm ▸ hm2⟩
        · exact ⟨hgm, ha.symm ▸ hm2, hb.symm ▸ hm1⟩
    · -- **Connectivity of `(B u, E u)` in `G`:**
      -- Map every vertex `x ∈ W_J.branches[u]` to a canonical representative `rep x ∈ B u`:
      -- if `x < uList.length`, `rep x = uList[x]`; if `x` is private to piece `i` in part `idx`,
      -- `rep x` is any vertex in `origVert i '' (W_i i).branches[idx]`.
      have hB_ne : (B u).Nonempty := by
        obtain ⟨⟨x₀, hx₀⟩⟩ := hwu.2.2.2.2.2.1.nonempty
        by_cases hxlt : x₀ < uList.length
        · exact ⟨uList.getD x₀ 0, ((hB_inter_uList u hu _).mpr ⟨x₀, hxlt, hx₀, rfl⟩).1⟩
        · obtain ⟨hi, _, _, hloc_lt, hemb⟩ := CG.vOwner_priv x₀ (hwu.2.1 x₀ hx₀) (by wr_omega)
          let i : Fin c := ⟨CG.vOwner x₀ - 1, hi⟩
          obtain ⟨idx, hidx, hbu, _⟩ := (hL i).part_cover u hu (CG.vLocal x₀) hloc_lt (hemb.symm ▸ hx₀)
          have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
          obtain ⟨⟨w₀, hw₀⟩⟩ := ((hWi i).2.2.2.1 idx hidx_lt).2.2.2.2.2.1.nonempty
          exact ⟨CG.origVert i w₀, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
              Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩⟩⟩)⟩
      -- Any two context vertices `uList[k₁], uList[k₂]` with `k₁, k₂ ∈ W_J.branches[u]` are
      -- connected in `(B u, E u)` (by induction on the walk in `W_J.branchTrees[u]`!).
      -- More generally, associate to every `x ∈ W_J.branches[u]` a vertex `rep x ∈ B u` such that:
      -- (a) if `x < uList.length`, `rep x = uList[x]`;
      -- (b) if `x = repEmb i w` with `w ∈ parts i idx` (`partBranch i idx = u`), `rep x` reaches
      --     every `origVert i w'` (`w' ∈ (W_i i).branches[idx]`) in `(B u, E u)`.
      have hrep_ex : ∀ x ∈ (W_J.branches.getD u []).toFinset,
          ∃ r, ∃ hr : r ∈ B u,
            (x < uList.length → r = uList.getD x 0) ∧
            (∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
              (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
              w ∈ (parts i).getD idx [] → CG.repEmb i w = x →
              ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
                ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                  ⟨r, hr⟩
                  ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                    Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                      Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩) := by
        intro x hx
        by_cases hxlt : x < uList.length
        · refine ⟨uList.getD x 0, ((hB_inter_uList u hu _).mpr ⟨x, hxlt, hx, rfl⟩).1,
            fun _ => rfl, fun i idx hidx hbu w hw hwx w' hw' => ?_⟩
          have hw_lt := (hL i).part_lt idx hidx w hw
          have hw_port : w < (CG.ports i).length := (CG.repEmb_lt_uList_iff hw_lt).mp (hwx.symm ▸ hxlt)
          have hw_in_Wi : w ∈ ((W_i i).branches.getD idx []).toFinset :=
            ((hWi_inter_ports i idx hidx w).mpr ⟨hw, hw_port⟩).1
          have horig : CG.origVert i w = uList.getD x 0 := by
            rw [CG.origVert_port i w hw_port, ← CG.repEmb_port i w hw_port, hwx]
          convert hpiece_reach u i idx hidx hbu w w' hw_in_Wi hw' using 1
          exact Subtype.ext horig.symm
        · obtain ⟨hi, _, hloc_ge, hloc_lt, hemb⟩ := CG.vOwner_priv x (hwu.2.1 x hx) (by wr_omega)
          let i₀ : Fin c := ⟨CG.vOwner x - 1, hi⟩
          obtain ⟨idx₀, hidx₀, hbu₀, hw₀_part⟩ :=
            (hL i₀).part_cover u hu (CG.vLocal x) hloc_lt (hemb.symm ▸ hx)
          have hidx₀_lt : idx₀ < (R_i i₀).graph.n := by have := (hL i₀).row_n; wr_omega
          obtain ⟨⟨w₀, hw₀⟩⟩ := ((hWi i₀).2.2.2.1 idx₀ hidx₀_lt).2.2.2.2.2.1.nonempty
          have hr_mem : CG.origVert i₀ w₀ ∈ B u :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀,
              Finset.mem_biUnion.mpr ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx₀, hbu₀⟩,
                Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩⟩⟩)
          refine ⟨CG.origVert i₀ w₀, hr_mem, fun h => absurd h hxlt,
            fun i idx hidx hbu w hw hwx w' hw' => ?_⟩
          have hw_lt := (hL i).part_lt idx hidx w hw
          have hw_ge : (CG.ports i).length ≤ w := by
            by_contra hlt; push Not at hlt
            exact hxlt (hwx ▸ (CG.repEmb_lt_uList_iff hw_lt).mpr hlt)
          have hi_eq : i = i₀ := by
            by_contra hne
            exact CG.repEmb_priv_disj i i₀ hne w hw_lt hw_ge (CG.vLocal x) hloc_lt hloc_ge
              (hwx.trans hemb.symm)
          subst hi_eq
          have hw_eq : w = CG.vLocal x := CG.repEmb_inj i₀ hw_lt hloc_lt (hwx.trans hemb.symm)
          have hidx_eq : idx = idx₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp ((hL i₀).part_disj idx hidx idx₀ hidx₀ hne)
              (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (hw_eq ▸ hw₀_part))
          subst hidx_eq
          exact hpiece_reach u i₀ idx hidx hbu₀ w₀ w' hw₀ hw'
      -- Now prove every edge `(x, y)` of `W_J.branchTrees[u]` connects `rep x` to `rep y` in `(B u, E u)`.
      have hrep_adj : ∀ (x y : ((W_J.branches.getD u []).toFinset : Set ℕ))
          (hxy : ((branchTreeGraph CG.J (W_J.branchTrees.getD u [])).induce
            ((W_J.branches.getD u []).toFinset : Set ℕ)).Adj x y)
          (rx : ℕ) (hrx : rx ∈ B u) (hx_ctx : x.1 < uList.length → rx = uList.getD x.1 0)
          (hx_pc : ∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
            (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
            w ∈ (parts i).getD idx [] → CG.repEmb i w = x.1 →
            ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
              ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                ⟨rx, hrx⟩
                ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                    Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩)
          (ry : ℕ) (hry : ry ∈ B u) (hy_ctx : y.1 < uList.length → ry = uList.getD y.1 0)
          (hy_pc : ∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
            (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
            w ∈ (parts i).getD idx [] → CG.repEmb i w = y.1 →
            ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
              ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                ⟨ry, hry⟩
                ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                    Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩),
          ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable ⟨rx, hrx⟩ ⟨ry, hry⟩ := by
        intro x y hxy rx hrx hx_ctx hx_pc ry hry hy_ctx hy_pc
        obtain ⟨hne, eid, heid, hm, hjoin⟩ := hxy
        change Joins (CG.J.edges.getD eid (0, 0)) x.1 y.1 at hjoin
        by_cases hsup0 : CG.eSup eid = 0
        · obtain ⟨h1lt, h2lt, hgm, hjg⟩ := CG.eSup_ctx eid hm hsup0
          have hxlt : x.1 < uList.length := by rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
          have hylt : y.1 < uList.length := by rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
          have hrx_eq := hx_ctx hxlt
          have hry_eq := hy_ctx hylt
          have hne_r : rx ≠ ry := by
            rw [hrx_eq, hry_eq]
            intro heq; exact hne (injOn_getD_of_nodup CG.hu_nd
              (Finset.mem_range.mpr hxlt) (Finset.mem_range.mpr hylt) heq)
          have hjg' : Joins (G.edges.getD (CG.eOrigId eid) (0, 0)) rx ry := by
            rw [hrx_eq, hry_eq]
            rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rwa [h1, h2] at hjg
            · rw [h1, h2] at hjg; exact hjg.symm
          have hstep : ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Adj ⟨rx, hrx⟩ ⟨ry, hry⟩ :=
            ⟨hne_r, CG.eOrigId eid, Finset.mem_toList.mpr (hctx_edge_mem u hu eid heid hsup0), hgm, hjg'⟩
          exact SimpleGraph.Adj.reachable hstep
        · obtain ⟨hi, hsup_eq, w₁, hw₁, w₂, hw₂, he1, he2, _⟩ := CG.eSup_piece eid hm hsup0
          let i : Fin c := ⟨CG.eSup eid - 1, hi⟩
          have hx_w : ∃ wx < (CG.repPiece i).n, CG.repEmb i wx = x.1 := by
            rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨w₁, hw₁, he1.trans h1⟩
            · exact ⟨w₂, hw₂, he2.trans h2⟩
          have hy_w : ∃ wy < (CG.repPiece i).n, CG.repEmb i wy = y.1 := by
            rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨w₂, hw₂, he2.trans h2⟩
            · exact ⟨w₁, hw₁, he1.trans h1⟩
          obtain ⟨wx, hwx_lt, hwx_eq⟩ := hx_w
          obtain ⟨wy, hwy_lt, hwy_eq⟩ := hy_w
          obtain ⟨idx, hidx, hbu, hwx_part⟩ := (hL i).part_cover u hu wx hwx_lt (hwx_eq.symm ▸ x.2)
          have hloc_adj : (CG.localBranchAdj W_J i u).Adj wx wy :=
            ⟨fun h => hne (hwx_eq.symm.trans ((congrArg (CG.repEmb i) h).trans hwy_eq)),
              hwx_lt, hwy_lt, eid, heid, hm, hsup_eq, by rw [hwx_eq, hwy_eq]; exact hjoin⟩
          have hwy_part := (hL i).part_closed idx hidx wx hwx_part wy hwy_lt (hbu.symm ▸ hloc_adj)
          have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
          obtain ⟨⟨w₀, hw₀⟩⟩ := ((hWi i).2.2.2.1 idx hidx_lt).2.2.2.2.2.1.nonempty
          exact (hx_pc i idx hidx hbu wx hwx_part hwx_eq w₀ hw₀).trans
            (hy_pc i idx hidx hbu wy hwy_part hwy_eq w₀ hw₀).symm
      -- Conclude connectivity of `(B u, E u)`: every `v ∈ B u` reaches `rep x` for some
      -- `x ∈ W_J.branches[u]`, and any two `rep x, rep y` are connected along the tree `W_J.branchTrees[u]`.
      have hto_rep : ∀ v (hv : v ∈ B u),
          ∃ (x : ((W_J.branches.getD u []).toFinset : Set ℕ)) (r : ℕ) (hr : r ∈ B u),
            (x.1 < uList.length → r = uList.getD x.1 0) ∧
            (∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
              (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
              w ∈ (parts i).getD idx [] → CG.repEmb i w = x.1 →
              ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
                ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                  ⟨r, hr⟩
                  ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                    Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                      Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩) ∧
            ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hctx | hpc
        · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hctx
          obtain ⟨k, ⟨hk_br, hk_lt⟩, rfl⟩ := hctx
          obtain ⟨r, hr, hctx_r, hpc_r⟩ := hrep_ex k (List.mem_toFinset.mpr hk_br)
          refine ⟨⟨k, List.mem_toFinset.mpr hk_br⟩, r, hr, hctx_r, hpc_r, ?_⟩
          have hreq := hctx_r hk_lt
          convert SimpleGraph.Reachable.refl _ using 1; exact Subtype.ext hreq
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_range, Finset.mem_image] at hpc
          obtain ⟨i, idx, ⟨hidx, hbu⟩, w', hw'_br, rfl⟩ := hpc
          obtain ⟨⟨w, hw⟩⟩ := ((hL i).part_conn idx hidx).nonempty
          have hx_br := (hL i).part_mem_global idx hidx w (List.mem_toFinset.mp hw)
          rw [hbu] at hx_br
          obtain ⟨r, hr, hctx_r, hpc_r⟩ := hrep_ex (CG.repEmb i w) hx_br
          exact ⟨⟨CG.repEmb i w, hx_br⟩, r, hr, hctx_r, hpc_r,
            (hpc_r i idx hidx hbu w (List.mem_toFinset.mp hw) rfl w' hw'_br).symm⟩
      refine { nonempty := hB_ne.to_subtype, preconnected := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ => ?_ }
      obtain ⟨x₁, r₁, hr₁, hx1c, hx1p, hvr₁⟩ := hto_rep v₁ hv₁
      obtain ⟨x₂, r₂, hr₂, hx2c, hx2p, hvr₂⟩ := hto_rep v₂ hv₂
      obtain ⟨wk⟩ := hwu.2.2.2.2.2.1.preconnected x₁ x₂
      suffices hwalk : ∀ (a b : ((W_J.branches.getD u []).toFinset : Set ℕ))
          (wp : ((branchTreeGraph CG.J (W_J.branchTrees.getD u [])).induce
            ((W_J.branches.getD u []).toFinset : Set ℕ)).Walk a b)
          (ra : ℕ) (hra : ra ∈ B u) (hac : a.1 < uList.length → ra = uList.getD a.1 0)
          (hap : ∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
            (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
            w ∈ (parts i).getD idx [] → CG.repEmb i w = a.1 →
            ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
              ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                ⟨ra, hra⟩
                ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                    Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩)
          (rb : ℕ) (hrb : rb ∈ B u) (hbc : b.1 < uList.length → rb = uList.getD b.1 0)
          (hbp : ∀ (i : Fin c) (idx : ℕ) (hidx : idx < (parts i).length)
            (hbu : (partBranch i).getD idx 0 = u) (w : ℕ),
            w ∈ (parts i).getD idx [] → CG.repEmb i w = b.1 →
            ∀ w' (hw' : w' ∈ ((W_i i).branches.getD idx []).toFinset),
              ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable
                ⟨rb, hrb⟩
                ⟨CG.origVert i w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
                    Finset.mem_image.mpr ⟨w', hw', rfl⟩⟩⟩)⟩),
          ((branchTreeGraph G (E u).toList).induce (B u : Set ℕ)).Reachable ⟨ra, hra⟩ ⟨rb, hrb⟩ by
        exact hvr₁.trans ((hwalk x₁ x₂ wk r₁ hr₁ hx1c hx1p r₂ hr₂ hx2c hx2p).trans hvr₂.symm)
      intro a b wp
      induction wp with
      | @nil a =>
        intro ra hra hac hap rb hrb hbc hbp
        by_cases halt : a.1 < uList.length
        · have heq := (hac halt).trans (hbc halt).symm
          convert SimpleGraph.Reachable.refl _ using 1; exact Subtype.ext heq.symm
        · obtain ⟨hi, _, _, hloc_lt, hemb⟩ := CG.vOwner_priv a.1 (hwu.2.1 a.1 a.2) (by wr_omega)
          let i : Fin c := ⟨CG.vOwner a.1 - 1, hi⟩
          obtain ⟨idx, hidx, hbu, hw_part⟩ := (hL i).part_cover u hu (CG.vLocal a.1) hloc_lt (hemb.symm ▸ a.2)
          have hidx_lt : idx < (R_i i).graph.n := by have := (hL i).row_n; wr_omega
          obtain ⟨⟨w₀, hw₀⟩⟩ := ((hWi i).2.2.2.1 idx hidx_lt).2.2.2.2.2.1.nonempty
          exact (hap i idx hidx hbu _ hw_part hemb w₀ hw₀).trans
            (hbp i idx hidx hbu _ hw_part hemb w₀ hw₀).symm
      | @cons a z b haz _ ih =>
        intro ra hra hac hap rb hrb hbc hbp
        obtain ⟨rz, hrz, hzc, hzp⟩ := hrep_ex z.1 z.2
        exact (hrep_adj a z haz ra hra hac hap rz hrz hzc hzp).trans
          (ih rz hrz hzc hzp rb hrb hbc hbp)
  · -- Part 2: pairwise disjointness of `B u` and `B v` for `u ≠ v`.
    intro u hu v hv huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    by_cases hxuL : x ∈ uList
    · obtain ⟨k₁, hk₁, hk₁_br, hk₁_eq⟩ := (hB_inter_uList u hu x).mp ⟨hxu, hxuL⟩
      obtain ⟨k₂, hk₂, hk₂_br, hk₂_eq⟩ := (hB_inter_uList v hv x).mp ⟨hxv, hxuL⟩
      have hk12 := injOn_getD_of_nodup CG.hu_nd (Finset.mem_range.mpr hk₁)
        (Finset.mem_range.mpr hk₂) (hk₁_eq.trans hk₂_eq.symm)
      subst hk12
      exact Finset.disjoint_left.mp (hWJ.2.2.2.2.1 u hu v hv huv) hk₁_br hk₂_br
    · obtain ⟨i₁, idx₁, hidx₁, hbu₁, w₁, hw₁_br, hw₁_ge, hw₁_lt, hw₁_eq⟩ := hB_priv u hu x hxu hxuL
      obtain ⟨i₂, idx₂, hidx₂, hbu₂, w₂, hw₂_br, hw₂_ge, hw₂_lt, hw₂_eq⟩ := hB_priv v hv x hxv hxuL
      have hi12 : i₁ = i₂ := by
        by_contra hne
        exact CG.origVert_priv_disj i₁ i₂ hne w₁ hw₁_lt hw₁_ge w₂ hw₂_lt hw₂_ge (hw₁_eq.trans hw₂_eq.symm)
      subst hi12
      have hw12 := CG.origVert_inj i₁ hw₁_lt hw₂_lt (hw₁_eq.trans hw₂_eq.symm)
      subst hw12
      have hidx12 : idx₁ = idx₂ := by
        by_contra hne
        have h1lt : idx₁ < (R_i i₁).graph.n := by have := (hL i₁).row_n; wr_omega
        have h2lt : idx₂ < (R_i i₁).graph.n := by have := (hL i₁).row_n; wr_omega
        exact Finset.disjoint_left.mp ((hWi i₁).2.2.2.2.1 idx₁ h1lt idx₂ h2lt hne) hw₁_br hw₂_br
      subst hidx12
      exact huv (hbu₁.symm.trans hbu₂)
  · -- Part 3: every edge `j` of `R_J.graph` has a lifted original joining edge in `G`.
    intro j
    obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hWJ.2.2.2.2.2 j
    have he_mem : R_J.graph.edge j ∈ R_J.graph.edges := List.getElem_mem j.2
    have hlt_R := hRJ.1.1 _ he_mem
    let jeid := W_J.joinEdges.getD j.1 0
    have hjoin' : Joins (CG.J.edges.getD jeid (0, 0)) a b := by
      change Joins (CG.J.edges[jeid]'hjm) a b at hjoin
      rwa [List.getD_eq_getElem _ (0, 0) hjm]
    by_cases hsup0 : CG.eSup jeid = 0
    · obtain ⟨h1lt, h2lt, hgm, hjg⟩ := CG.eSup_ctx jeid hjm hsup0
      have halt : a < uList.length := by rcases hjoin' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
      have hblt : b < uList.length := by rcases hjoin' with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
      refine ⟨CG.eOrigId jeid, hgm,
        uList.getD a 0, ((hB_inter_uList _ hlt_R.1 _).mpr ⟨a, halt, ha, rfl⟩).1,
        uList.getD b 0, ((hB_inter_uList _ hlt_R.2 _).mpr ⟨b, hblt, hb, rfl⟩).1, ?_⟩
      change Joins (G.edges[CG.eOrigId jeid]'hgm) _ _
      rw [← List.getD_eq_getElem _ (0, 0) hgm]
      rcases hjoin' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hjg
      · rw [h1, h2] at hjg; exact hjg.symm
    · obtain ⟨hi, hsup_eq, w₁, hw₁, w₂, hw₂, he1, he2, _⟩ := CG.eSup_piece jeid hjm hsup0
      let i : Fin c := ⟨CG.eSup jeid - 1, hi⟩
      have ha_w : ∃ wa < (CG.repPiece i).n, CG.repEmb i wa = a := by
        rcases hjoin' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨w₁, hw₁, he1.trans h1⟩
        · exact ⟨w₂, hw₂, he2.trans h2⟩
      have hb_w : ∃ wb < (CG.repPiece i).n, CG.repEmb i wb = b := by
        rcases hjoin' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨w₂, hw₂, he2.trans h2⟩
        · exact ⟨w₁, hw₁, he1.trans h1⟩
      obtain ⟨wa, hwa_lt, hwa_eq⟩ := ha_w
      obtain ⟨wb, hwb_lt, hwb_eq⟩ := hb_w
      obtain ⟨idx₁, hidx₁, hbu₁, hwa_part⟩ := (hL i).part_cover _ hlt_R.1 wa hwa_lt (hwa_eq.symm ▸ ha)
      obtain ⟨idx₂, hidx₂, hbu₂, hwb_part⟩ := (hL i).part_cover _ hlt_R.2 wb hwb_lt (hwb_eq.symm ▸ hb)
      have hjoin_w : Joins (CG.J.edges.getD jeid (0, 0)) (CG.repEmb i wa) (CG.repEmb i wb) := by
        rw [hwa_eq, hwb_eq]; exact hjoin'
      have hadj_Ri : (R_i i).graph.adj.Adj idx₁ idx₂ :=
        (hL i).row_edge_complete j hsup_eq wa hwa_lt wb hwb_lt hjoin_w
          idx₁ hidx₁ hbu₁ hwa_part idx₂ hidx₂ hbu₂ hwb_part
      obtain ⟨_, eR, heR, hjR⟩ := hadj_Ri
      obtain ⟨locJ, hlocJ, heR_eq⟩ := List.mem_iff_getElem.mp heR
      obtain ⟨hem, x, hx, y, hy, hj_loc⟩ := (hWi i).2.2.2.2.2 ⟨locJ, hlocJ⟩
      obtain ⟨hgm, hjg⟩ := CG.origEdge_spec i ((W_i i).joinEdges.getD locJ 0) hem
      change x ∈ ((W_i i).branches.getD ((R_i i).graph.edges[locJ]'hlocJ).1 []).toFinset at hx
      change y ∈ ((W_i i).branches.getD ((R_i i).graph.edges[locJ]'hlocJ).2 []).toFinset at hy
      rw [heR_eq] at hx hy
      have hjg' : Joins (G.edges.getD (CG.origEdge i ((W_i i).joinEdges.getD locJ 0)) (0, 0))
          (CG.origVert i x) (CG.origVert i y) := by
        change Joins ((CG.origPiece i).edges[((W_i i).joinEdges.getD locJ 0)]'hem) x y at hj_loc
        rw [← List.getD_eq_getElem _ (0, 0) hem] at hj_loc
        rcases hj_loc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at hjg
        · rw [h1, h2] at hjg; exact hjg.symm
      have hmemB : ∀ (idx : ℕ) (hidx : idx < (parts i).length) (u : ℕ),
          (partBranch i).getD idx 0 = u → ∀ z ∈ ((W_i i).branches.getD idx []).toFinset,
          CG.origVert i z ∈ B u := fun idx hidx u hbu z hz =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
            Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩⟩)
      rcases hjR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hx; rw [h2] at hy
        refine ⟨CG.origEdge i ((W_i i).joinEdges.getD locJ 0), hgm,
          CG.origVert i x, hmemB idx₁ hidx₁ _ hbu₁ x hx,
          CG.origVert i y, hmemB idx₂ hidx₂ _ hbu₂ y hy, ?_⟩
        change Joins (G.edges[_]'hgm) _ _
        rwa [← List.getD_eq_getElem _ (0, 0) hgm]
      · rw [h1] at hx; rw [h2] at hy
        refine ⟨CG.origEdge i ((W_i i).joinEdges.getD locJ 0), hgm,
          CG.origVert i y, hmemB idx₁ hidx₁ _ hbu₁ y hy,
          CG.origVert i x, hmemB idx₂ hidx₂ _ hbu₂ x hx, ?_⟩
        change Joins (G.edges[_]'hgm) _ _
        rw [← List.getD_eq_getElem _ (0, 0) hgm]
        exact hjg'.symm

end ConcreteGlue

end MinorDecomp
