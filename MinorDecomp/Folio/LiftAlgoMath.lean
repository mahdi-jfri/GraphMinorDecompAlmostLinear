module

public import MinorDecomp.Folio.LiftLocalAlgo
public import MinorDecomp.Folio.TableOpsMath
public import MinorDecomp.Folio.TrimTreeMath
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridges for Algorithmic Lifting (Lemma 14.2, `LiftAlgo`)

Supplies the pure mathematical bridges needed by `LiftAlgo.lean`:
1. **Unused-piece trivial extraction (`trivParts`, `trivPartBranch`, `trivPadPorts`, `trivRow`,
   `trivWitness`)**: when a piece `i` has no private vertex in `W_J.branches`, no `i`-supplied tree
   edge in `W_J.branchTrees`, and no `i`-supplied joining edge in `W_J.joinEdges`, its canonical
   trivial singleton extraction satisfies both `CG.IsLocalPieceRow` and `RowWitness.IsValid`, and
   contributes nothing to `gluedBranchVerts` or `gluedBranchEdges` beyond the context vertices!
   This justifies Lemma 14.2's single local read per *used* piece.
2. **Table-lookup hit guarantee (`localWitness_of_tableLookup`)**: any `TableLookupResult` for an
   extracted local row `R_i` against piece `i`'s folio table `entries_i` must be `some W_i` with
   `W_i.IsValid (CG.origPiece i) (List.range a_i) R_i`.
3. **Glued + trimmed witness validity (`gluedTrimmedWitness_isValid`)**: given nodup vertex lists
   `B_list u` matching `gluedBranchVerts` over used pieces, spanning trees `T_list u` (from
   `trimBranchTreeSpec`), and lifted joining edges `J_list` (via `eOrigId` for context supplier `0`
   and `origEdge i ((W_i i).joinEdges[locJ])` for piece supplier `i + 1`), the resulting
   `RowWitness` satisfies `W_G.IsValid G X R_J`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Unused-piece trivial local extraction and witness -/

section UnusedPiece

variable {G : Graph} {uList : List ℕ} {c : ℕ} (CG : ConcreteGlue G uList c)
  {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}

/-- Piece `i` is *unused* by global witness `W_J` if no private vertex of `repPiece i` appears in
`W_J.branches` and no `i`-supplied edge appears in `W_J.branchTrees` or `W_J.joinEdges`. -/
def ConcreteGlue.PieceUnused (W_J : RowWitness) (R_J : ConcreteRow) (i : Fin c) : Prop :=
  (∀ w, (CG.ports i).length ≤ w → w < (CG.repPiece i).n →
    ∀ u < R_J.graph.n, CG.repEmb i w ∉ (W_J.branches.getD u []).toFinset) ∧
  (∀ u < R_J.graph.n, ∀ eid ∈ W_J.branchTrees.getD u [], CG.eSup eid ≠ i.1 + 1) ∧
  (∀ j : Fin R_J.graph.m, CG.eSup (W_J.joinEdges.getD j.1 0) ≠ i.1 + 1)

/-- Terminals `p < a_i` of piece `i` that belong to some global branch of `W_J`. -/
def trivUsedPorts (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness)
    (i : Fin c) : List ℕ :=
  (List.range (CG.ports i).length).filter fun p =>
    (List.range R_J.graph.n).any fun u => (CG.ports i).getD p 0 ∈ W_J.branches.getD u []

/-- Global branch index owning terminal `p` (or `0` if none). -/
def trivBranchOfPort (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness)
    (i : Fin c) (p : ℕ) : ℕ :=
  ((List.range R_J.graph.n).find? fun u => decide ((CG.ports i).getD p 0 ∈ W_J.branches.getD u [])).getD 0

def trivParts (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness) (i : Fin c) :
    List (List ℕ) :=
  (trivUsedPorts CG R_J W_J i).map fun p => [p]

def trivPartBranch (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness) (i : Fin c) :
    List ℕ :=
  (trivUsedPorts CG R_J W_J i).map (trivBranchOfPort CG R_J W_J i)

def trivPadPorts (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness) (i : Fin c) :
    List ℕ :=
  (List.range (CG.ports i).length).filter fun p =>
    !((List.range R_J.graph.n).any fun u => (CG.ports i).getD p 0 ∈ W_J.branches.getD u [])

def trivLocalRow (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness) (i : Fin c) :
    ConcreteRow where
  graph := ⟨(trivUsedPorts CG R_J W_J i).length + (trivPadPorts CG R_J W_J i).length, []⟩
  labels := (trivUsedPorts CG R_J W_J i ++ trivPadPorts CG R_J W_J i).map fun p => [p]

def trivLocalWitness (CG : ConcreteGlue G uList c) (R_J : ConcreteRow) (W_J : RowWitness)
    (i : Fin c) : RowWitness where
  branches := (trivUsedPorts CG R_J W_J i ++ trivPadPorts CG R_J W_J i).map fun p => [p]
  branchTrees := List.replicate ((trivUsedPorts CG R_J W_J i).length + (trivPadPorts CG R_J W_J i).length) []
  joinEdges := []

private lemma mem_trivUsedPorts_iff (i : Fin c) (p : ℕ) :
    p ∈ trivUsedPorts CG R_J W_J i ↔
      p < (CG.ports i).length ∧ ∃ u < R_J.graph.n, (CG.ports i).getD p 0 ∈ W_J.branches.getD u [] := by
  simp [trivUsedPorts]

private lemma mem_trivPadPorts_iff (i : Fin c) (p : ℕ) :
    p ∈ trivPadPorts CG R_J W_J i ↔
      p < (CG.ports i).length ∧ ∀ u < R_J.graph.n, (CG.ports i).getD p 0 ∉ W_J.branches.getD u [] := by
  simp [trivPadPorts]

private lemma trivBranchOfPort_spec (hWJ : W_J.IsValid CG.J X_J R_J) (i : Fin c)
    {p u : ℕ} (hu : u < R_J.graph.n) (hmem : (CG.ports i).getD p 0 ∈ W_J.branches.getD u []) :
    trivBranchOfPort CG R_J W_J i p = u := by
  unfold trivBranchOfPort
  have hex : ∃ x ∈ List.range R_J.graph.n, decide ((CG.ports i).getD p 0 ∈ W_J.branches.getD x []) = true :=
    ⟨u, List.mem_range.mpr hu, decide_eq_true hmem⟩
  cases hf : (List.range R_J.graph.n).find? (fun x => decide ((CG.ports i).getD p 0 ∈ W_J.branches.getD x [])) with
  | none =>
    exfalso; obtain ⟨x, hx, hpx⟩ := hex
    have hnone := List.find?_eq_none.mp hf x hx
    rw [hpx] at hnone; exact absurd rfl hnone
  | some u' =>
    have hu'_mem := List.mem_of_find?_eq_some hf
    have hu'_lt : u' < R_J.graph.n := List.mem_range.mp hu'_mem
    have hu'_p : (CG.ports i).getD p 0 ∈ W_J.branches.getD u' [] :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    simp only [Option.getD_some]
    by_contra hne
    exact Finset.disjoint_left.mp (hWJ.2.2.2.2.1 u' hu'_lt u hu hne)
      (List.mem_toFinset.mpr hu'_p) (List.mem_toFinset.mpr hmem)

/-- For an unused piece `i`, the trivial singleton extraction satisfies `CG.IsLocalPieceRow`. -/
theorem triv_isLocalPieceRow (hWJ : W_J.IsValid CG.J X_J R_J)
    {i : Fin c} (hUn : CG.PieceUnused W_J R_J i) :
    CG.IsLocalPieceRow X_J R_J W_J i (trivParts CG R_J W_J i) (trivPartBranch CG R_J W_J i)
      (trivPadPorts CG R_J W_J i) (trivLocalRow CG R_J W_J i) := by
  wr_set up := trivUsedPorts CG R_J W_J i
  wr_set pp := trivPadPorts CG R_J W_J i
  have hup_nd : up.Nodup := List.nodup_range.filter _
  have hpp_nd : pp.Nodup := List.nodup_range.filter _
  have hup_get : ∀ idx (hidx : idx < up.length),
      (trivParts CG R_J W_J i).getD idx [] = [up[idx]'hidx] := fun idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp [trivParts, up, hidx])]; simp [trivParts, up]
  have hpb_get : ∀ idx (hidx : idx < up.length),
      (trivPartBranch CG R_J W_J i).getD idx 0 = trivBranchOfPort CG R_J W_J i (up[idx]'hidx) := fun idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp [trivPartBranch, up, hidx])]; simp [trivPartBranch, up]
  have hup_prop : ∀ idx (hidx : idx < up.length),
      up[idx]'hidx < (CG.ports i).length ∧
      ∃ u < R_J.graph.n, (CG.ports i).getD (up[idx]'hidx) 0 ∈ W_J.branches.getD u [] := fun idx hidx =>
    (mem_trivUsedPorts_iff CG i _).mp (List.getElem_mem hidx)
  refine
    { parts_len := by simp [trivParts, trivPartBranch]
      partBranch_lt := fun idx hidx => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hpb_get idx hidx']
        obtain ⟨_, u, hu, hmem⟩ := hup_prop idx hidx'
        rw [trivBranchOfPort_spec CG hWJ i hu hmem]; exact hu
      part_nd := fun idx hidx => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hup_get idx hidx']; exact List.nodup_singleton _
      part_lt := fun idx hidx w hw => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hup_get idx hidx', List.mem_singleton] at hw; subst hw
        exact lt_of_lt_of_le (hup_prop idx hidx').1 (CG.repPiece_ge i)
      part_mem_global := fun idx hidx w hw => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hup_get idx hidx', List.mem_singleton] at hw; subst hw
        obtain ⟨hp_lt, u, hu, hmem⟩ := hup_prop idx hidx'
        rw [hpb_get idx hidx', trivBranchOfPort_spec CG hWJ i hu hmem, CG.repEmb_port i _ hp_lt]
        exact List.mem_toFinset.mpr hmem
      part_conn := fun idx hidx => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hup_get idx hidx']
        have : Nonempty (([up[idx]'hidx'] : List ℕ).toFinset : Set ℕ) := ⟨⟨up[idx]'hidx', by simp⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        have ha : a.1 = up[idx]'hidx' := by simpa using a.2
        have hb : b.1 = up[idx]'hidx' := by simpa using b.2
        have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab; exact SimpleGraph.Reachable.refl _
      part_disj := fun idx₁ h1 idx₂ h2 hne => by
        have h1' : idx₁ < up.length := by simpa [trivParts, up] using h1
        have h2' : idx₂ < up.length := by simpa [trivParts, up] using h2
        rw [hup_get idx₁ h1', hup_get idx₂ h2', Finset.disjoint_left]
        intro w hw1 hw2
        simp only [List.mem_toFinset, List.mem_singleton] at hw1 hw2
        have heq := (List.nodup_iff_injective_getElem.mp hup_nd) (a₁ := ⟨idx₁, h1'⟩) (a₂ := ⟨idx₂, h2'⟩) (hw1.symm.trans hw2)
        exact hne (congrArg Fin.val heq)
      part_cover := fun u hu w hw hmem => by
        have hw_port : w < (CG.ports i).length := by
          by_contra hge; exact hUn.1 w (by wr_omega) hw u hu hmem
        have hw_up : w ∈ up := (mem_trivUsedPorts_iff CG i w).mpr
          ⟨hw_port, u, hu, by rw [← CG.repEmb_port i w hw_port]; exact List.mem_toFinset.mp hmem⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hw_up
        refine ⟨idx, by simp [trivParts, up, hidx], ?_, ?_⟩
        · rw [hpb_get idx hidx, hget]
          exact trivBranchOfPort_spec CG hWJ i hu (by rw [← CG.repEmb_port i w hw_port]; exact List.mem_toFinset.mp hmem)
        · rw [hup_get idx hidx, hget]; exact List.mem_singleton_self _
      part_closed := fun idx hidx _ _ _ _ hadj => by
        obtain ⟨_, _, _, eid, heid, _, hsup, _⟩ := hadj
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        have hlt_b : (trivPartBranch CG R_J W_J i).getD idx 0 < R_J.graph.n := by
          rw [hpb_get idx hidx']
          obtain ⟨_, u, hu, hmem⟩ := hup_prop idx hidx'
          rw [trivBranchOfPort_spec CG hWJ i hu hmem]; exact hu
        exact absurd hsup (hUn.2.1 _ hlt_b eid heid)
      pad_nd := hpp_nd
      pad_iff := fun p => by
        rw [mem_trivPadPorts_iff CG i p]
        constructor
        · rintro ⟨hp, hnot⟩
          refine ⟨hp, fun idx hidx hmem => ?_⟩
          have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
          rw [hup_get idx hidx', List.mem_singleton] at hmem
          obtain ⟨_, u, hu, hmu⟩ := hup_prop idx hidx'
          rw [← hmem] at hmu; exact hnot u hu hmu
        · rintro ⟨hp, hnot⟩
          refine ⟨hp, fun u hu hmu => ?_⟩
          have hp_up : p ∈ up := (mem_trivUsedPorts_iff CG i p).mpr ⟨hp, u, hu, hmu⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp_up
          exact hnot idx (by simp [trivParts, up, hidx]) (by rw [hup_get idx hidx, hget]; exact List.mem_singleton_self _)
      row_n := by simp [trivLocalRow, trivParts, pp]
      row_simple := ⟨fun _ h => by simp [trivLocalRow] at h, fun _ h => by simp [trivLocalRow] at h,
        by simp [trivLocalRow]⟩
      row_labels_len := by simp [trivLocalRow]
      row_label_part := fun idx hidx => by
        have hidx' : idx < up.length := by simpa [trivParts, up] using hidx
        rw [hup_get idx hidx']
        have hgetL : (trivLocalRow CG R_J W_J i).labels.getD idx [] = [up[idx]'hidx'] := by
          rw [List.getD_eq_getElem _ _ (by simp [trivLocalRow]; dsimp only [up] at hidx'; wr_omega)]
          simp only [trivLocalRow, List.getElem_map]
          rw [List.getElem_append_left hidx']
        rw [hgetL]
        refine ⟨List.nodup_singleton _, ?_⟩
        ext q; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_inter, Finset.mem_range]
        exact ⟨fun h => ⟨h, h ▸ (hup_prop idx hidx').1⟩, fun h => h.1⟩
      row_label_pad := fun t ht => by
        rw [List.getD_eq_getElem _ _ (by simp [trivLocalRow, trivParts]; wr_omega)]
        simp only [trivLocalRow, trivParts, List.length_map, List.getElem_map]
        rw [List.getElem_append_right (by wr_omega), List.getD_eq_getElem _ _ ht]
        simp [pp]
      row_edge_sound := fun _ h => by simp [trivLocalRow] at h
      row_edge_complete := fun j hsup => absurd hsup (hUn.2.2 j) }

/-- For an unused piece `i`, the trivial singleton witness is valid in `(origPiece i, range a_i)`. -/
theorem triv_witness_isValid (i : Fin c) :
    (trivLocalWitness CG R_J W_J i).IsValid (CG.origPiece i) (List.range (CG.ports i).length)
      (trivLocalRow CG R_J W_J i) := by
  wr_set up := trivUsedPorts CG R_J W_J i
  wr_set pp := trivPadPorts CG R_J W_J i
  wr_set allP := up ++ pp
  have hall_len : allP.length = up.length + pp.length := List.length_append
  have hall_lt : ∀ p ∈ allP, p < (CG.ports i).length := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact ((mem_trivUsedPorts_iff CG i p).mp h1).1
    · exact ((mem_trivPadPorts_iff CG i p).mp h2).1
  have hall_nd : allP.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, fun a ha b hb heq => ?_⟩
    subst heq
    obtain ⟨_, u, hu, hmu⟩ := (mem_trivUsedPorts_iff CG i a).mp ha
    exact ((mem_trivPadPorts_iff CG i a).mp hb).2 u hu hmu
  have hbr_get : ∀ u (hu' : u < allP.length),
      (trivLocalWitness CG R_J W_J i).branches.getD u [] = [allP[u]'hu'] := fun u hu' => by
    have h1 : (trivLocalWitness CG R_J W_J i).branches = allP.map fun p => [p] := rfl
    rw [h1, List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_map]
  have hlbl_get : ∀ u (hu' : u < allP.length),
      (trivLocalRow CG R_J W_J i).labels.getD u [] = [allP[u]'hu'] := fun u hu' => by
    have h1 : (trivLocalRow CG R_J W_J i).labels = allP.map fun p => [p] := rfl
    rw [h1, List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_map]
  refine ⟨by simp [trivLocalWitness, trivLocalRow],
    by simp [trivLocalWitness, trivLocalRow],
    by simp [trivLocalWitness, trivLocalRow, Graph.m], ?_, ?_, ?_⟩
  · intro u hu
    have hu' : u < allP.length := by simpa [trivLocalRow, allP, up, pp] using hu
    have hbr := hbr_get u hu'
    have htr : (trivLocalWitness CG R_J W_J i).branchTrees.getD u [] = [] := by
      rw [List.getD_eq_getElem _ _ (by simp [trivLocalWitness]; dsimp only [allP, up, pp] at hu'; simp at hu'; wr_omega)]
      simp [trivLocalWitness]
    have hlbl := hlbl_get u hu'
    have hp_lt : allP[u]'hu' < (CG.ports i).length := hall_lt _ (List.getElem_mem hu')
    rw [hbr, htr, hlbl]
    refine ⟨List.nodup_singleton _, fun v hv => ?_, ?_, List.nodup_nil, fun _ h => by simp at h, ?_⟩
    · simp only [List.mem_toFinset, List.mem_singleton] at hv; subst hv
      exact lt_of_lt_of_le hp_lt (CG.origPiece_ge i)
    · ext v; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_singleton, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨rfl, _⟩
        exact ⟨allP[u]'hu', rfl, by rw [List.getD_eq_getElem _ _ (by simp [hp_lt]), List.getElem_range]⟩
      · rintro ⟨j, hj, rfl⟩
        subst hj
        rw [List.getD_eq_getElem _ _ (by simp [hp_lt]), List.getElem_range]
        exact ⟨rfl, hp_lt⟩
    · refine ⟨?_, fun v p hp => ?_⟩
      · have : Nonempty (([allP[u]'hu'] : List ℕ).toFinset : Set ℕ) := ⟨⟨allP[u]'hu', by simp⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        have ha : a.1 = allP[u]'hu' := by simpa using a.2
        have hb : b.1 = allP[u]'hu' := by simpa using b.2
        have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab; exact SimpleGraph.Reachable.refl _
      · cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => exact absurd h.2 (by simp)
  · intro u hu v hv huv
    have hu' : u < allP.length := by simpa [trivLocalRow, allP, up, pp] using hu
    have hv' : v < allP.length := by simpa [trivLocalRow, allP, up, pp] using hv
    rw [hbr_get u hu', hbr_get v hv', Finset.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_toFinset, List.mem_singleton] at hx1 hx2
    have := (List.nodup_iff_injective_getElem.mp hall_nd) (a₁ := ⟨u, hu'⟩) (a₂ := ⟨v, hv'⟩) (hx1.symm.trans hx2)
    exact huv (congrArg Fin.val this)
  · intro j; exact Fin.elim0 j

/-- Unused pieces contribute NOTHING new to `gluedBranchVerts` or `gluedBranchEdges`! -/
theorem gluedBranch_eq_used_only (hWJ : W_J.IsValid CG.J X_J R_J)
    (used : Finset (Fin c))
    (_hUnused : ∀ i : Fin c, i ∉ used → CG.PieceUnused W_J R_J i)
    (parts : Fin c → List (List ℕ)) (partBranch : Fin c → List ℕ) (W_i : Fin c → RowWitness)
    (hParts_un : ∀ i, i ∉ used → parts i = trivParts CG R_J W_J i)
    (hPB_un : ∀ i, i ∉ used → partBranch i = trivPartBranch CG R_J W_J i)
    (hW_un : ∀ i, i ∉ used → W_i i = trivLocalWitness CG R_J W_J i)
    {u : ℕ} (hu : u < R_J.graph.n) :
    CG.gluedBranchVerts W_J parts partBranch W_i u =
      (((W_J.branches.getD u []).filter fun v => v < uList.length).map fun v => uList.getD v 0).toFinset ∪
      used.biUnion (fun i =>
        ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
          ((W_i i).branches.getD idx []).toFinset.image (CG.origVert i)) ∧
    CG.gluedBranchEdges W_J parts partBranch W_i u =
      (((W_J.branchTrees.getD u []).filter fun eid => CG.eSup eid == 0).map CG.eOrigId).toFinset ∪
      used.biUnion (fun i =>
        ((Finset.range (parts i).length).filter fun idx => (partBranch i).getD idx 0 = u).biUnion fun idx =>
          ((W_i i).branchTrees.getD idx []).toFinset.image (CG.origEdge i)) := by
  constructor
  · ext v; simp only [ConcreteGlue.gluedBranchVerts, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro (hctx | ⟨i, idx, ⟨hidx, hbu⟩, w, hw, rfl⟩)
      · exact Or.inl hctx
      · by_cases hi : i ∈ used
        · exact Or.inr ⟨i, hi, idx, ⟨hidx, hbu⟩, w, hw, rfl⟩
        · left
          rw [hParts_un i hi] at hidx
          rw [hPB_un i hi] at hbu
          rw [hW_un i hi] at hw
          have hidx' : idx < (trivUsedPorts CG R_J W_J i).length := by simpa [trivParts] using hidx
          have hgetW : (trivLocalWitness CG R_J W_J i).branches.getD idx [] =
              [(trivUsedPorts CG R_J W_J i)[idx]'hidx'] := by
            rw [List.getD_eq_getElem _ _ (by simp [trivLocalWitness]; wr_omega)]
            simp only [trivLocalWitness, List.getElem_map]
            rw [List.getElem_append_left hidx']
          rw [hgetW, List.mem_toFinset, List.mem_singleton] at hw
          subst hw
          obtain ⟨hp_lt, u', hu', hmu'⟩ := (mem_trivUsedPorts_iff CG i _).mp (List.getElem_mem hidx')
          have hpb_eq : (trivPartBranch CG R_J W_J i).getD idx 0 = u' := by
            rw [List.getD_eq_getElem _ _ (by simp [trivPartBranch, hidx'])]
            simp only [trivPartBranch, List.getElem_map]
            exact trivBranchOfPort_spec CG hWJ i hu' hmu'
          have hu_eq : u' = u := hpb_eq.symm.trans hbu
          subst hu_eq
          rw [CG.origVert_port i _ hp_lt]
          simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          have hplt := CG.ports_lt i ((CG.ports i).getD ((trivUsedPorts CG R_J W_J i)[idx]'hidx') 0)
            (by rw [List.getD_eq_getElem _ _ hp_lt]; exact List.getElem_mem hp_lt)
          exact ⟨(CG.ports i).getD _ 0, ⟨hmu', hplt⟩, rfl⟩
    · rintro (hctx | ⟨i, _, idx, h1, w, hw, rfl⟩)
      · exact Or.inl hctx
      · exact Or.inr ⟨i, idx, h1, w, hw, rfl⟩
  · ext e; simp only [ConcreteGlue.gluedBranchEdges, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro (hctx | ⟨i, idx, ⟨hidx, hbu⟩, eid, heid, rfl⟩)
      · exact Or.inl hctx
      · by_cases hi : i ∈ used
        · exact Or.inr ⟨i, hi, idx, ⟨hidx, hbu⟩, eid, heid, rfl⟩
        · exfalso
          rw [hParts_un i hi] at hidx
          rw [hW_un i hi] at heid
          have hidx' : idx < (trivUsedPorts CG R_J W_J i).length := by simpa [trivParts] using hidx
          have hgetT : (trivLocalWitness CG R_J W_J i).branchTrees.getD idx [] = [] := by
            rw [List.getD_eq_getElem _ _ (by simp [trivLocalWitness]; wr_omega)]
            simp [trivLocalWitness]
          rw [hgetT] at heid; simp at heid
    · rintro (hctx | ⟨i, _, idx, h1, eid, heid, rfl⟩)
      · exact Or.inl hctx
      · exact Or.inr ⟨i, idx, h1, eid, heid, rfl⟩

end UnusedPiece

/-! ## Section 2: Guaranteed table-lookup hit for an extracted local row -/

/-- If `R_i` is an extracted local piece row of `repPiece i`, `origPiece i` has the same detail-`d`
folio on `Finset.range a_i` as `repPiece i`, and `entries_i` is a complete detail-`d` folio table
of `(origPiece i, List.range a_i)`, then ANY `TableLookupResult a_i R_i entries_i res` is `some W_i`
with `W_i.IsValid (origPiece i) (List.range a_i) R_i`! -/
theorem localWitness_of_tableLookupResult {G : Graph} {uList : List ℕ} {c : ℕ}
    (CG : ConcreteGlue G uList c) {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    (hXJ_lt : ∀ v ∈ X_J, v < uList.length)
    (_hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid CG.J X_J R_J)
    {d : ℕ} (hdet : R_J.detail ≤ d)
    (i : Fin c) {parts : List (List ℕ)} {partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hL : CG.IsLocalPieceRow X_J R_J W_J i parts partBranch padPorts R_i)
    (hfol : folio (CG.origPiece i) (Finset.range (CG.ports i).length) d =
            folio (CG.repPiece i) (Finset.range (CG.ports i).length) d)
    {entries_i : List (ConcreteRow × RowWitness)}
    (htbl : IsFolioTable (CG.origPiece i) (List.range (CG.ports i).length) List.nodup_range d entries_i)
    {res : Option RowWitness}
    (hres : match res with
      | some W => ∃ e ∈ entries_i, ∃ perm, isRowIsoPerm (CG.ports i).length R_i e.1 perm = true ∧
          W = e.2.pullback R_i e.1 perm
      | none => ∀ e ∈ entries_i, rowIsoCheck (CG.ports i).length R_i e.1 = false) :
    ∃ W_i, res = some W_i ∧ W_i.IsValid (CG.origPiece i) (List.range (CG.ports i).length) R_i := by
  wr_set a_i := (CG.ports i).length
  have hRi_val : R_i.IsValid a_i := hL.isValid
  have hRi_val' : R_i.IsValid (List.range a_i).length := by simpa [List.length_range] using hRi_val
  have hRi_det : R_i.detail ≤ d := le_trans (ConcreteGlue.IsLocalPieceRow.detail_le CG hXJ_lt hWJ hL) hdet
  have hRi_mod_rep : (R_i.toRow (List.range a_i) List.nodup_range hRi_val').HasModel (CG.repPiece i) :=
    ConcreteGlue.IsLocalPieceRow.hasModel CG hL
  have hrange_fin : (List.range a_i).toFinset = Finset.range a_i := by ext x; simp
  have hfol' : folio (CG.origPiece i) (List.range a_i).toFinset d =
      folio (CG.repPiece i) (List.range a_i).toFinset d := by rwa [hrange_fin]
  have hRi_in_orig : (⟦R_i.toRow (List.range a_i) List.nodup_range hRi_val'⟧ :
      RowClass (List.range a_i).toFinset) ∈ folio (CG.origPiece i) (List.range a_i).toFinset d := by
    rw [hfol']
    exact ⟨by change (R_i.toRow (List.range a_i) List.nodup_range hRi_val').detail ≤ d; rw [ConcreteRow.toRow_detail]; exact hRi_det, hRi_mod_rep⟩
  cases res with
  | none =>
    exfalso
    obtain ⟨e, he_mem, he_val, he_eq⟩ := htbl.2.2 _ hRi_in_orig
    have hiso : rowIsoCheck (List.range a_i).length R_i e.1 = true :=
      (rowIsoCheck_eq_true_iff List.nodup_range hRi_val' he_val).mpr (Quotient.exact he_eq.symm)
    rw [List.length_range, hres e he_mem] at hiso
    exact Bool.noConfusion hiso
  | some W =>
    obtain ⟨e', he', perm, hperm, rfl⟩ := hres
    have h_e' := htbl.1 e' he'
    exact ⟨_, rfl, RowWitness.pullback_isValid List.nodup_range hRi_val' h_e'.1
      (by simpa [List.length_range] using hperm) h_e'.2.2⟩

/-! ## Section 3: Final glued + trimmed witness validity -/

/-- Glued + trimmed witness validity: if for every global branch `u < R_J.graph.n`,
`branches[u]` is nodup with toFinset equal to `gluedBranchVerts ... u` and `branchTrees[u]` is a
spanning tree of `branches[u]` in `G` (from `trimBranchTreeSpec`), and for every joining edge
`j : Fin R_J.graph.m`, `joinEdges[j]` is either `CG.eOrigId jeid` (when `CG.eSup jeid = 0`) or
`CG.origEdge i ((W_i i).joinEdges[locJ])` (when `CG.eSup jeid = i + 1` and `R_i[locJ]` joins the
parts containing the two local endpoints of `jeid`), then `W_G.IsValid G X R_J`! -/
theorem gluedTrimmedWitness_isValid {G : Graph} {uList : List ℕ} {c : ℕ}
    (CG : ConcreteGlue G uList c) {X_J : List ℕ} (hXJ_lt : ∀ v ∈ X_J, v < uList.length)
    {R_J : ConcreteRow} (hRJ : R_J.IsValid X_J.length)
    {W_J : RowWitness} (hWJ : W_J.IsValid CG.J X_J R_J)
    {parts : Fin c → List (List ℕ)} {partBranch padPorts : Fin c → List ℕ}
    {R_i : Fin c → ConcreteRow} {W_i : Fin c → RowWitness}
    (hL : ∀ i : Fin c, CG.IsLocalPieceRow X_J R_J W_J i (parts i) (partBranch i) (padPorts i) (R_i i))
    (hWi : ∀ i : Fin c, (W_i i).IsValid (CG.origPiece i) (List.range (CG.ports i).length) (R_i i))
    (W_G : RowWitness)
    (hbr_len : W_G.branches.length = R_J.graph.n)
    (htr_len : W_G.branchTrees.length = R_J.graph.n)
    (hjn_len : W_G.joinEdges.length = R_J.graph.m)
    (hbr_nd : ∀ u < R_J.graph.n, (W_G.branches.getD u []).Nodup)
    (hbr_set : ∀ u < R_J.graph.n,
      (W_G.branches.getD u []).toFinset = CG.gluedBranchVerts W_J parts partBranch W_i u)
    (htr_nd : ∀ u < R_J.graph.n, (W_G.branchTrees.getD u []).Nodup)
    (htr_end : ∀ u < R_J.graph.n, ∀ eid ∈ W_G.branchTrees.getD u [],
      eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ (W_G.branches.getD u []).toFinset ∧
        (G.edges.getD eid (0, 0)).2 ∈ (W_G.branches.getD u []).toFinset)
    (htr_tree : ∀ u < R_J.graph.n,
      ((branchTreeGraph G (W_G.branchTrees.getD u [])).induce
        ((W_G.branches.getD u []).toFinset : Set ℕ)).IsTree)
    (hjn_spec : ∀ j : Fin R_J.graph.m,
      let jeid := W_J.joinEdges.getD j.1 0
      (CG.eSup jeid = 0 → W_G.joinEdges.getD j.1 0 = CG.eOrigId jeid) ∧
      (∀ (i : Fin c), CG.eSup jeid = i.1 + 1 →
        ∃ locJ : Fin (R_i i).graph.m,
          W_G.joinEdges.getD j.1 0 = CG.origEdge i ((W_i i).joinEdges.getD locJ.1 0) ∧
          let eR := (R_i i).graph.edge locJ
          eR.1 < (parts i).length ∧ eR.2 < (parts i).length ∧
          (((partBranch i).getD eR.1 0 = (R_J.graph.edge j).1 ∧ (partBranch i).getD eR.2 0 = (R_J.graph.edge j).2) ∨
           ((partBranch i).getD eR.1 0 = (R_J.graph.edge j).2 ∧ (partBranch i).getD eR.2 0 = (R_J.graph.edge j).1)))) :
    W_G.IsValid G (X_J.map fun v => uList.getD v 0) R_J := by
  obtain ⟨hB_props, hB_disj, _⟩ := CG.gluedBranch_properties hXJ_lt hRJ hWJ hL hWi
  refine ⟨hbr_len, htr_len, hjn_len, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hB_lt, hB_X, _, _⟩ := hB_props u hu
    rw [hbr_set u hu]
    exact ⟨hbr_nd u hu, hB_lt, hB_X, htr_nd u hu,
      fun eid heid => by rw [← hbr_set u hu]; exact htr_end u hu eid heid,
      by rw [← hbr_set u hu]; exact htr_tree u hu⟩
  · intro u hu v hv huv
    rw [hbr_set u hu, hbr_set v hv]
    exact hB_disj u hu v hv huv
  · intro j
    obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hWJ.2.2.2.2.2 j
    have he_mem : R_J.graph.edge j ∈ R_J.graph.edges := List.getElem_mem j.2
    have hlt_R := hRJ.1.1 _ he_mem
    let jeid := W_J.joinEdges.getD j.1 0
    have hjoin' : Joins (CG.J.edges.getD jeid (0, 0)) a b := by
      change Joins (CG.J.edges[jeid]'hjm) a b at hjoin
      rwa [List.getD_eq_getElem _ (0, 0) hjm]
    by_cases hsup0 : CG.eSup jeid = 0
    · rw [(hjn_spec j).1 hsup0]
      obtain ⟨h1lt, h2lt, hgm, hjg⟩ := CG.eSup_ctx jeid hjm hsup0
      have halt : a < uList.length := by rcases hjoin' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
      have hblt : b < uList.length := by rcases hjoin' with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
      have ha_B : uList.getD a 0 ∈ (W_G.branches.getD (R_J.graph.edge j).1 []).toFinset := by
        rw [hbr_set _ hlt_R.1]; unfold ConcreteGlue.gluedBranchVerts
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨a, ⟨List.mem_toFinset.mp ha, halt⟩, rfl⟩
      have hb_B : uList.getD b 0 ∈ (W_G.branches.getD (R_J.graph.edge j).2 []).toFinset := by
        rw [hbr_set _ hlt_R.2]; unfold ConcreteGlue.gluedBranchVerts
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨b, ⟨List.mem_toFinset.mp hb, hblt⟩, rfl⟩
      refine ⟨hgm, uList.getD a 0, ha_B, uList.getD b 0, hb_B, ?_⟩
      change Joins (G.edges[CG.eOrigId jeid]'hgm) _ _
      rw [← List.getD_eq_getElem _ (0, 0) hgm]
      rcases hjoin' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hjg
      · rw [h1, h2] at hjg; exact hjg.symm
    · obtain ⟨hi, hsup_eq, _⟩ := CG.eSup_piece jeid hjm hsup0
      let i : Fin c := ⟨CG.eSup jeid - 1, hi⟩
      obtain ⟨locJ, hje_eq, he1_lt, he2_lt, hcases⟩ := (hjn_spec j).2 i hsup_eq
      rw [hje_eq]
      obtain ⟨hem, x, hx, y, hy, hj_loc⟩ := (hWi i).2.2.2.2.2 locJ
      obtain ⟨hgm, hjg⟩ := CG.origEdge_spec i ((W_i i).joinEdges.getD locJ.1 0) hem
      have hjg' : Joins (G.edges.getD (CG.origEdge i ((W_i i).joinEdges.getD locJ.1 0)) (0, 0))
          (CG.origVert i x) (CG.origVert i y) := by
        change Joins ((CG.origPiece i).edges[(W_i i).joinEdges.getD locJ.1 0]'hem) x y at hj_loc
        rw [← List.getD_eq_getElem _ (0, 0) hem] at hj_loc
        rcases hj_loc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2] at hjg
        · rw [h1, h2] at hjg; exact hjg.symm
      have hmemB : ∀ (idx : ℕ) (hidx : idx < (parts i).length) (u : ℕ) (hu : u < R_J.graph.n),
          (partBranch i).getD idx 0 = u → ∀ z ∈ ((W_i i).branches.getD idx []).toFinset,
          CG.origVert i z ∈ (W_G.branches.getD u []).toFinset := fun idx hidx u hu hbu z hz => by
        rw [hbr_set u hu]; unfold ConcreteGlue.gluedBranchVerts
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hbu⟩,
            Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩⟩)
      rcases hcases with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · refine ⟨hgm, CG.origVert i x, hmemB _ he1_lt _ hlt_R.1 hb1 x hx,
          CG.origVert i y, hmemB _ he2_lt _ hlt_R.2 hb2 y hy, ?_⟩
        change Joins (G.edges[_]'hgm) _ _
        rwa [← List.getD_eq_getElem _ (0, 0) hgm]
      · refine ⟨hgm, CG.origVert i y, hmemB _ he2_lt _ hlt_R.1 hb2 y hy,
          CG.origVert i x, hmemB _ he1_lt _ hlt_R.2 hb1 x hx, ?_⟩
        change Joins (G.edges[_]'hgm) _ _
        rw [← List.getD_eq_getElem _ (0, 0) hgm]
        exact hjg'.symm

end MinorDecomp
