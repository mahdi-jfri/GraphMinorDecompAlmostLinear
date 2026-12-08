module

public import MinorDecomp.Folio.LiftMath
public import MinorDecomp.Folio.RowIsoAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Local Piece-Row Extraction (`extractLocalRowSpec`, Lemma 14.2)

Specifies the per-used-piece local row extractor for
**Lemma 14.2 (Replacement along an attachment set)** (Section 14):

> Choose a tree in each connected set and assign each used edge to one subgraph or to the common
> graph. Restrict these trees to a replaced subgraph. Every resulting component that is needed by
> the family meets its attachment set; a component that misses it has no required terminal and can
> be discarded. The intersections of the remaining components with the attachment set form a
> disjoint terminal partition. Pad unused attachment vertices by singleton blocks, so that no local
> connected set can use an attachment vertex assigned to another set.

Given a piece's local branch-assignment array `brOfLoc[0 .. n_i - 1]`, bucketed `i`-supplied
branch-tree edges `trEdges`, and bucketed `i`-supplied joining edges `jnEdges`, the extractor
computes the connected parts (`partOf`, `partBranch`), singleton padding (`padPorts`), and encoded
local concrete row `R_i.encode` in time `O(n_i^3 + |trEdges| + |jnEdges| + 1)`. The program is
`extractLocalRowDecompProg` (`LiftLocalMainAlgo.lean`).

Section 2 proves `extractLocalRow_isLocalPieceRow`, showing that any output satisfying the program's
postcondition satisfies `CG.IsLocalPieceRow X_J R_J W_J i parts partBranch padPorts R_i` (from
`LiftMath.lean`), hence `R_i.IsValid a_i`, `R_i.detail ≤ R_J.detail`, and `R_i` has a model in
`CG.repPiece i`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Relational specification and bridge to `ConcreteGlue.IsLocalPieceRow` -/

/-- Pure adjacency graph on `{0, …, n_i - 1}` formed by a list of local vertex pairs `trEdges`. -/
def localPairGraph (n_i : ℕ) (trEdges : List (ℕ × ℕ)) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u < n_i ∧ v < n_i ∧
    ∃ e ∈ trEdges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)
  symm := ⟨fun _ _ ⟨hne, h1, h2, e, he, hj⟩ => ⟨hne.symm, h2, h1, e, he, hj.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Output invariant of the local row extractor on `(a_i, n_i, rN_J, brOfLoc, trEdges, jnEdges)`. -/
structure LocalRowExtraction (a_i n_i rN_J : ℕ) (brOfLoc : List ℕ)
    (trEdges jnEdges : List (ℕ × ℕ))
    (numParts : ℕ) (partOf partBranch padPorts : List ℕ) (R_i : ConcreteRow) : Prop where
  numParts_le : numParts ≤ n_i
  partOf_len : partOf.length = n_i
  partBranch_len : partBranch.length = numParts
  partBranch_lt : ∀ idx < numParts, partBranch.getD idx 0 < rN_J
  partOf_lt_iff : ∀ w < n_i, (partOf.getD w n_i < numParts ↔ brOfLoc.getD w rN_J < rN_J) ∧
    (partOf.getD w n_i < numParts ∨ partOf.getD w n_i = n_i)
  partOf_branch : ∀ w < n_i, partOf.getD w n_i < numParts →
    partBranch.getD (partOf.getD w n_i) 0 = brOfLoc.getD w rN_J
  part_nonempty : ∀ idx < numParts, ∃ w < n_i, partOf.getD w n_i = idx
  part_conn : ∀ idx < numParts,
    ((localPairGraph n_i trEdges).induce {w : ℕ | w < n_i ∧ partOf.getD w n_i = idx}).Connected
  part_closed : ∀ w₁ < n_i, ∀ w₂ < n_i, (localPairGraph n_i trEdges).Adj w₁ w₂ →
    partOf.getD w₁ n_i < numParts → partOf.getD w₂ n_i = partOf.getD w₁ n_i
  pad_nd : padPorts.Nodup
  pad_iff : ∀ p, p ∈ padPorts ↔ p < a_i ∧ partOf.getD p n_i = n_i
  row_n : R_i.graph.n = numParts + padPorts.length
  row_simple : R_i.graph.IsSimple
  row_labels_len : R_i.labels.length = R_i.graph.n
  row_label_part : ∀ idx < numParts,
    R_i.labels.getD idx [] = (List.range a_i).filter fun p => partOf.getD p n_i == idx
  row_label_pad : ∀ t < padPorts.length, R_i.labels.getD (numParts + t) [] = [padPorts.getD t 0]
  row_edge_sound : ∀ e ∈ R_i.graph.edges,
    e.1 < numParts ∧ e.2 < numParts ∧
    ∃ je ∈ jnEdges,
      (partOf.getD je.1 n_i = e.1 ∧ partOf.getD je.2 n_i = e.2) ∨
      (partOf.getD je.1 n_i = e.2 ∧ partOf.getD je.2 n_i = e.1)
  row_edge_complete : ∀ je ∈ jnEdges,
    let p₁ := partOf.getD je.1 n_i
    let p₂ := partOf.getD je.2 n_i
    p₁ < numParts → p₂ < numParts → p₁ ≠ p₂ → R_i.graph.adj.Adj p₁ p₂

/-- Parts vertex-list view of `partOf`: `parts[idx]` lists all `w < n_i` with `partOf[w] = idx`. -/
def partsOfPartOf (n_i numParts : ℕ) (partOf : List ℕ) : List (List ℕ) :=
  (List.range numParts).map fun idx => (List.range n_i).filter fun w => partOf.getD w n_i == idx

theorem mem_partsOfPartOf_iff {n_i numParts : ℕ} {partOf : List ℕ} {idx : ℕ} (hidx : idx < numParts) (w : ℕ) :
    w ∈ (partsOfPartOf n_i numParts partOf).getD idx [] ↔ w < n_i ∧ partOf.getD w n_i = idx := by
  rw [List.getD_eq_getElem _ _ (by simp [partsOfPartOf, hidx])]
  simp [partsOfPartOf]

/-- Bridge theorem: any `LocalRowExtraction` produced from a piece `i`'s exact bucket data
satisfies `CG.IsLocalPieceRow X_J R_J W_J i (partsOfPartOf ...) partBranch padPorts R_i`! -/
theorem extractLocalRow_isLocalPieceRow {G : Graph} {uList : List ℕ} {c : ℕ}
    (CG : ConcreteGlue G uList c) {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    (hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid CG.J X_J R_J) (i : Fin c)
    {brOfLoc : List ℕ} {trEdges jnEdges : List (ℕ × ℕ)}
    (_hbr_len : brOfLoc.length = (CG.repPiece i).n)
    (hbr_spec : ∀ w < (CG.repPiece i).n,
      (∀ u < R_J.graph.n, brOfLoc.getD w R_J.graph.n = u ↔ CG.repEmb i w ∈ (W_J.branches.getD u []).toFinset) ∧
      brOfLoc.getD w R_J.graph.n ≤ R_J.graph.n)
    (htr_iff : ∀ w₁ w₂, (localPairGraph (CG.repPiece i).n trEdges).Adj w₁ w₂ ↔
      ∃ u < R_J.graph.n, brOfLoc.getD w₁ R_J.graph.n = u ∧ brOfLoc.getD w₂ R_J.graph.n = u ∧
        (CG.localBranchAdj W_J i u).Adj w₁ w₂)
    (hjn_sound : ∀ je ∈ jnEdges, je.1 < (CG.repPiece i).n ∧ je.2 < (CG.repPiece i).n ∧
      (CG.repPiece i).adj.Adj je.1 je.2)
    (hjn_comp : ∀ j : Fin R_J.graph.m, CG.eSup (W_J.joinEdges.getD j.1 0) = i.1 + 1 →
      ∀ w₁ < (CG.repPiece i).n, ∀ w₂ < (CG.repPiece i).n,
        Joins (CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0)) (CG.repEmb i w₁) (CG.repEmb i w₂) →
        brOfLoc.getD w₁ R_J.graph.n = (R_J.graph.edge j).1 →
        brOfLoc.getD w₂ R_J.graph.n = (R_J.graph.edge j).2 →
        ∃ je ∈ jnEdges, (je.1 = w₁ ∧ je.2 = w₂) ∨ (je.1 = w₂ ∧ je.2 = w₁))
    {numParts : ℕ} {partOf partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hEx : LocalRowExtraction (CG.ports i).length (CG.repPiece i).n R_J.graph.n
      brOfLoc trEdges jnEdges numParts partOf partBranch padPorts R_i) :
    CG.IsLocalPieceRow X_J R_J W_J i (partsOfPartOf (CG.repPiece i).n numParts partOf)
      partBranch padPorts R_i := by
  wr_set n_i := (CG.repPiece i).n
  wr_set a_i := (CG.ports i).length
  wr_set parts := partsOfPartOf n_i numParts partOf
  have hparts_len : parts.length = numParts := by simp [parts, partsOfPartOf]
  have ha_le : a_i ≤ n_i := CG.repPiece_ge i
  refine
    { parts_len := by rw [hparts_len, hEx.partBranch_len]
      partBranch_lt := fun idx hidx => hEx.partBranch_lt idx (by wr_omega)
      part_nd := fun idx hidx => by
        rw [List.getD_eq_getElem _ _ hidx]; simp only [parts, partsOfPartOf, List.getElem_map, List.getElem_range]
        exact List.nodup_range.filter _
      part_lt := fun idx hidx w hw => ((mem_partsOfPartOf_iff (by wr_omega) w).mp hw).1
      part_mem_global := fun idx hidx w hw => by
        obtain ⟨hw_lt, hpo⟩ := (mem_partsOfPartOf_iff (by wr_omega) w).mp hw
        have hbr := hEx.partOf_branch w hw_lt (by wr_omega)
        rw [hpo] at hbr
        exact ((hbr_spec w hw_lt).1 _ (hEx.partBranch_lt idx (by wr_omega))).mp hbr.symm
      part_conn := fun idx hidx => by
        have hidx' : idx < numParts := by wr_omega
        have hc := hEx.part_conn idx hidx'
        have hset : ((parts.getD idx []).toFinset : Set ℕ) = {w : ℕ | w < n_i ∧ partOf.getD w n_i = idx} := by
          ext w; simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
          exact mem_partsOfPartOf_iff hidx' w
        rw [hset]
        have hle : (localPairGraph n_i trEdges).induce {w : ℕ | w < n_i ∧ partOf.getD w n_i = idx} ≤
            (CG.localBranchAdj W_J i (partBranch.getD idx 0)).induce {w : ℕ | w < n_i ∧ partOf.getD w n_i = idx} := by
          intro x y hxy
          obtain ⟨u, hu, hbx, _, hadj⟩ := (htr_iff x.1 y.1).mp hxy
          have hbrx := hEx.partOf_branch x.1 x.2.1 (by rw [x.2.2]; exact hidx')
          rw [x.2.2] at hbrx
          have hueq : partBranch.getD idx 0 = u := hbrx.trans hbx
          rwa [hueq]
        exact { nonempty := hc.nonempty, preconnected := fun x y => SimpleGraph.Reachable.mono hle (hc.preconnected x y) }
      part_disj := fun idx₁ h1 idx₂ h2 hne => by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have h1' := ((mem_partsOfPartOf_iff (by wr_omega) w).mp (List.mem_toFinset.mp hw1)).2
        have h2' := ((mem_partsOfPartOf_iff (by wr_omega) w).mp (List.mem_toFinset.mp hw2)).2
        exact hne (h1'.symm.trans h2')
      part_cover := fun u hu w hw hmem => by
        have hbu := ((hbr_spec w hw).1 u hu).mpr hmem
        have hpo_lt : partOf.getD w n_i < numParts := (hEx.partOf_lt_iff w hw).1.mpr (by wr_omega)
        have hpb := hEx.partOf_branch w hw hpo_lt
        exact ⟨partOf.getD w n_i, by wr_omega, hpb.trans hbu, (mem_partsOfPartOf_iff hpo_lt w).mpr ⟨hw, rfl⟩⟩
      part_closed := fun idx hidx w₁ hw₁ w₂ hw₂ hadj => by
        have hidx' : idx < numParts := by wr_omega
        obtain ⟨hw1_lt, hpo1⟩ := (mem_partsOfPartOf_iff hidx' w₁).mp hw₁
        have hbr1 : brOfLoc.getD w₁ R_J.graph.n = partBranch.getD idx 0 :=
          (hpo1 ▸ hEx.partOf_branch w₁ hw1_lt (by wr_omega)).symm
        have hbu_lt : partBranch.getD idx 0 < R_J.graph.n := hEx.partBranch_lt idx hidx'
        -- Since `localBranchAdj W_J i u` joins `w₁` and `w₂`, `repEmb i w₂ ∈ W_J.branches[u]` too!
        have hw2_mem : CG.repEmb i w₂ ∈ (W_J.branches.getD (partBranch.getD idx 0) []).toFinset := by
          obtain ⟨_, _, _, eid, heid, hm, _, hj⟩ := hadj
          have htree := (hWJ.2.2.2.1 _ hbu_lt).2.2.2.2.1 eid heid
          rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact htree.2.2
          · rw [← h1]; exact htree.2.1
        have hbr2 : brOfLoc.getD w₂ R_J.graph.n = partBranch.getD idx 0 :=
          ((hbr_spec w₂ hw₂).1 _ hbu_lt).mpr hw2_mem
        have hpair : (localPairGraph n_i trEdges).Adj w₁ w₂ :=
          (htr_iff w₁ w₂).mpr ⟨partBranch.getD idx 0, hbu_lt, hbr1, hbr2, hadj⟩
        have hpo2 := hEx.part_closed w₁ hw1_lt w₂ hw₂ hpair (by wr_omega)
        exact (mem_partsOfPartOf_iff hidx' w₂).mpr ⟨hw₂, hpo2.trans hpo1⟩
      pad_nd := hEx.pad_nd
      pad_iff := fun p => by
        rw [hEx.pad_iff p]
        constructor
        · rintro ⟨hpa, hpo⟩
          refine ⟨hpa, fun idx hidx hmem => ?_⟩
          have := ((mem_partsOfPartOf_iff (by wr_omega) p).mp hmem).2
          have := hEx.numParts_le; wr_omega
        · rintro ⟨hpa, hnot⟩
          refine ⟨hpa, ?_⟩
          rcases (hEx.partOf_lt_iff p (by wr_omega)).2 with hlt | heq
          · exfalso; exact hnot (partOf.getD p n_i) (by wr_omega) ((mem_partsOfPartOf_iff hlt p).mpr ⟨by wr_omega, rfl⟩)
          · exact heq
      row_n := by rw [hEx.row_n, hparts_len]
      row_simple := hEx.row_simple
      row_labels_len := hEx.row_labels_len
      row_label_part := fun idx hidx => by
        have hidx' : idx < numParts := by wr_omega
        rw [hEx.row_label_part idx hidx']
        refine ⟨List.nodup_range.filter _, ?_⟩
        ext p
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
          Finset.mem_inter, Finset.mem_range]
        rw [mem_partsOfPartOf_iff hidx' p]
        exact ⟨fun ⟨hpa, hpo⟩ => ⟨⟨by wr_omega, hpo⟩, hpa⟩, fun ⟨⟨_, hpo⟩, hpa⟩ => ⟨hpa, hpo⟩⟩
      row_label_pad := fun t ht => by rw [hparts_len]; exact hEx.row_label_pad t ht
      row_edge_sound := fun e he => by
        obtain ⟨h1, h2, je, hje, hcases⟩ := hEx.row_edge_sound e he
        obtain ⟨hj1, hj2, hadj_je⟩ := hjn_sound je hje
        refine ⟨by wr_omega, by wr_omega, ?_⟩
        rcases hcases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact ⟨je.1, (mem_partsOfPartOf_iff h1 je.1).mpr ⟨hj1, hp1⟩,
            je.2, (mem_partsOfPartOf_iff h2 je.2).mpr ⟨hj2, hp2⟩, hadj_je⟩
        · exact ⟨je.2, (mem_partsOfPartOf_iff h1 je.2).mpr ⟨hj2, hp2⟩,
            je.1, (mem_partsOfPartOf_iff h2 je.1).mpr ⟨hj1, hp1⟩, hadj_je.symm⟩
      row_edge_complete := fun j hsup w₁ hw₁ w₂ hw₂ hjoin idx₁ h1 hb₁ hw1_p idx₂ h2 hb₂ hw2_p => by
        have hpo1 := ((mem_partsOfPartOf_iff (by wr_omega) w₁).mp hw1_p).2
        have hpo2 := ((mem_partsOfPartOf_iff (by wr_omega) w₂).mp hw2_p).2
        have hbr1 : brOfLoc.getD w₁ R_J.graph.n = (R_J.graph.edge j).1 := by
          have := hEx.partOf_branch w₁ hw₁ (by wr_omega); rw [hpo1, hb₁] at this; exact this.symm
        have hbr2 : brOfLoc.getD w₂ R_J.graph.n = (R_J.graph.edge j).2 := by
          have := hEx.partOf_branch w₂ hw₂ (by wr_omega); rw [hpo2, hb₂] at this; exact this.symm
        obtain ⟨je, hje, hcases⟩ := hjn_comp j hsup w₁ hw₁ w₂ hw₂ hjoin hbr1 hbr2
        have hne12 : idx₁ ≠ idx₂ := by
          intro heq; subst heq
          have hne_e : (R_J.graph.edge j).1 ≠ (R_J.graph.edge j).2 := hRJ.1.2.1 _ (List.getElem_mem j.2)
          exact hne_e (hb₁.symm.trans hb₂)
        rcases hcases with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · have h := hEx.row_edge_complete je hje (by rw [he1, hpo1]; wr_omega) (by rw [he2, hpo2]; wr_omega)
            (by rw [he1, he2, hpo1, hpo2]; exact hne12)
          rwa [he1, he2, hpo1, hpo2] at h
        · have h := hEx.row_edge_complete je hje (by rw [he1, hpo2]; wr_omega) (by rw [he2, hpo1]; wr_omega)
            (by rw [he1, he2, hpo1, hpo2]; exact hne12.symm)
          rw [he1, he2, hpo1, hpo2] at h
          exact h.symm }

/-! ## Section 2: Word-RAM specification `extractLocalRowSpec` -/

/-- Scratch size needed by the local row extractor on a piece of order `n_i`:
`trMat` (`n_i * n_i`) + `que` (`n_i`) + `partMat` (`n_i * n_i`). -/
def extractLocalRowScratch (n_i : ℕ) : ℕ :=
  n_i * n_i + n_i + n_i * n_i

/-- Output capacity needed for `R_i.encode` on a piece of order `n_i` with `a_i` terminals. -/
def extractLocalRowOutCap (a_i n_i : ℕ) : ℕ :=
  2 + 2 * n_i * n_i + 1 + 2 * n_i + a_i

def extractLocalRowSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (a_i, n_i, rN_J, brOfLoc, trEdges, jnEdges) args =>
    ⨆ (brOfLocPtr : ℕ) (trPtr : ℕ) (jnPtr : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (padOut : ℕ) (rOut : ℕ) (scratch : ℕ),
    let trFlat := trEdges.flatMap fun e => [e.1, e.2]
    let jnFlat := jnEdges.flatMap fun e => [e.1, e.2]
    ⌜args = [a_i, n_i, rN_J, brOfLocPtr, trEdges.length, trPtr, jnEdges.length, jnPtr,
              partOfOut, partBrOut, padOut, rOut, scratch] ∧
      a_i ≤ n_i ∧
      brOfLoc.length = n_i ∧
      (∀ w < n_i, brOfLoc.getD w rN_J ≤ rN_J) ∧
      (∀ e ∈ trEdges, e.1 < n_i ∧ e.2 < n_i ∧
        brOfLoc.getD e.1 rN_J < rN_J ∧ brOfLoc.getD e.1 rN_J = brOfLoc.getD e.2 rN_J) ∧
      (∀ e ∈ jnEdges, e.1 < n_i ∧ e.2 < n_i) ∧
      brOfLocPtr + n_i < 2 ^ w ∧
      trPtr + trFlat.length < 2 ^ w ∧
      jnPtr + jnFlat.length < 2 ^ w ∧
      partOfOut + n_i < 2 ^ w ∧
      partBrOut + n_i < 2 ^ w ∧
      padOut + a_i < 2 ^ w ∧
      rOut + extractLocalRowOutCap a_i n_i < 2 ^ w ∧
      scratch + extractLocalRowScratch n_i < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ rN_J + 2 < 2 ^ w ∧
      2 * trEdges.length + 4 < 2 ^ w ∧ 2 * jnEdges.length + 4 < 2 ^ w⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trPtr trFlat *
    Assn.list jnPtr jnFlat *
    Assn.block partOfOut n_i *
    Assn.block partBrOut n_i *
    Assn.block padOut a_i *
    Assn.block rOut (extractLocalRowOutCap a_i n_i) *
    Assn.block scratch (extractLocalRowScratch n_i)
  post := fun (a_i, n_i, rN_J, brOfLoc, trEdges, jnEdges) args numParts =>
    ⨆ (brOfLocPtr : ℕ) (trPtr : ℕ) (jnPtr : ℕ) (partOfOut : ℕ) (partBrOut : ℕ) (padOut : ℕ) (rOut : ℕ) (scratch : ℕ)
      (partOf : List ℕ) (partBranch : List ℕ) (padPorts : List ℕ) (R_i : ConcreteRow),
    let trFlat := trEdges.flatMap fun e => [e.1, e.2]
    let jnFlat := jnEdges.flatMap fun e => [e.1, e.2]
    ⌜args = [a_i, n_i, rN_J, brOfLocPtr, trEdges.length, trPtr, jnEdges.length, jnPtr,
              partOfOut, partBrOut, padOut, rOut, scratch] ∧
      LocalRowExtraction a_i n_i rN_J brOfLoc trEdges jnEdges numParts partOf partBranch padPorts R_i ∧
      R_i.encode.length ≤ extractLocalRowOutCap a_i n_i⌝ *
    Assn.list brOfLocPtr brOfLoc *
    Assn.list trPtr trFlat *
    Assn.list jnPtr jnFlat *
    Assn.list partOfOut partOf *
    Assn.list partBrOut partBranch *
    Assn.block (partBrOut + numParts) (n_i - numParts) *
    Assn.list padOut padPorts *
    Assn.block (padOut + padPorts.length) (a_i - padPorts.length) *
    Assn.list rOut R_i.encode *
    Assn.block (rOut + R_i.encode.length) (extractLocalRowOutCap a_i n_i - R_i.encode.length) *
    Assn.block scratch (extractLocalRowScratch n_i)

end MinorDecomp
