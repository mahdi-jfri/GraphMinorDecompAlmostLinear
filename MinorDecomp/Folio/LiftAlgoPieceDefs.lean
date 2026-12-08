module

public import MinorDecomp.Folio.LiftAlgoLoops
public import MinorDecomp.Folio.LiftAlgoMath
public import MinorDecomp.Folio.LiftLocalMainAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Used-Piece Lifting (`LiftAlgoPiece`, Lemma 14.2)

Implements and verifies the per-used-piece lifting pipeline for **Lemma 14.2** (Section 14):
1. `GlueLayout`: bundles `CG : ConcreteGlue G uList c` with its Word-RAM metadata arrays and
   per-piece folio tables `entries : Fin c → List (ConcreteRow × RowWitness)`.
2. `liftOnePieceP1Prog`: extracts `(numParts, partOf, partBranch, R_i)` for ONE used piece `i`
   using `fillBrOfLoc`, `extractLocalEdgePairs`, `extractLocalJoinPairs`, and `rm_extractLocalRow`,
   and bridges directly to `CG.IsLocalPieceRow` via `extractLocalRow_isLocalPieceRow`.
3. `liftOnePieceP2Prog`: performs **strictly ONE** local table lookup (`rm_tableLookup`) on piece
   `i`'s folio table (guaranteed to hit by `localWitness_of_tableLookupResult`), then applies
   `applyLocalBranches`, `applyLocalTrees`, and `applyLocalJoins`.
4. `liftUsedPiecesLoopProg`: iterates strictly over `usedList` (`usedList.Nodup`), executing
   `liftOnePieceP1` + `liftOnePieceP2` once per used piece while leaving unused pieces untouched.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `GlueLayout` and pure local-bucket bridge lemmas -/

/-- Bundles a `ConcreteGlue` instance together with its flat Word-RAM metadata arrays and
per-piece detail-`d` folio tables. -/
structure GlueLayout where
  G : Graph
  uList : List ℕ
  c : ℕ
  d : ℕ
  CG : ConcreteGlue G uList c
  entries : Fin c → List (ConcreteRow × RowWitness)
  vOwner : List ℕ
  eSup : List ℕ
  eOrig : List ℕ
  eLocU : List ℕ
  eLocV : List ℕ
  repN : List ℕ
  repPrivOff : List ℕ
  maxA : ℕ
  maxRepN : ℕ
  wLocCap : ℕ
  vOwner_len : vOwner.length = CG.J.n
  vOwner_eq : ∀ v < CG.J.n, vOwner.getD v 0 = CG.vOwner v
  eSup_len : eSup.length = CG.J.m
  eSup_eq : ∀ eid < CG.J.m, eSup.getD eid 0 = CG.eSup eid
  eOrig_len : eOrig.length = CG.J.m
  eOrig_eq : ∀ eid < CG.J.m, CG.eSup eid = 0 → eOrig.getD eid 0 = CG.eOrigId eid
  eLocU_len : eLocU.length = CG.J.m
  eLocV_len : eLocV.length = CG.J.m
  eLoc_spec : ∀ eid < CG.J.m, ∀ i : Fin c, CG.eSup eid = i.1 + 1 →
    eLocU.getD eid 0 < (CG.repPiece i).n ∧ eLocV.getD eid 0 < (CG.repPiece i).n ∧
    CG.J.edges.getD eid (0, 0) = (CG.repEmb i (eLocU.getD eid 0), CG.repEmb i (eLocV.getD eid 0)) ∧
    (CG.repPiece i).adj.Adj (eLocU.getD eid 0) (eLocV.getD eid 0)
  repN_len : repN.length = c
  repN_eq : ∀ i : Fin c, repN.getD i.1 0 = (CG.repPiece i).n
  repPrivOff_len : repPrivOff.length = c
  repPrivOff_spec : ∀ i : Fin c,
    repPrivOff.getD i.1 0 + ((CG.repPiece i).n - (CG.ports i).length) ≤ CG.J.n ∧
    ∀ w < (CG.repPiece i).n,
      CG.repEmb i w = if w < (CG.ports i).length then (CG.ports i).getD w 0
        else repPrivOff.getD i.1 0 + (w - (CG.ports i).length)
  folio_eq : ∀ i : Fin c,
    folio (CG.origPiece i) (Finset.range (CG.ports i).length) d =
      folio (CG.repPiece i) (Finset.range (CG.ports i).length) d
  tbl_valid : ∀ i : Fin c,
    IsFolioTable (CG.origPiece i) (List.range (CG.ports i).length) List.nodup_range d (entries i)
  maxA_ge : ∀ i : Fin c, (CG.ports i).length ≤ maxA
  maxRepN_ge : ∀ i : Fin c, (CG.repPiece i).n ≤ maxRepN
  maxA_le_maxRepN : maxA ≤ maxRepN
  wLocCap_ge : ∀ i : Fin c, ∀ e ∈ entries i, e.2.encode.length ≤ wLocCap

def GlueLayout.portsFn (gl : GlueLayout) (i : ℕ) : List ℕ :=
  if hi : i < gl.c then gl.CG.ports ⟨i, hi⟩ else []

def GlueLayout.origVFn (gl : GlueLayout) (i : ℕ) : List ℕ :=
  if hi : i < gl.c then (List.range (gl.CG.origPiece ⟨i, hi⟩).n).map (gl.CG.origVert ⟨i, hi⟩) else []

def GlueLayout.origEFn (gl : GlueLayout) (i : ℕ) : List ℕ :=
  if hi : i < gl.c then (List.range (gl.CG.origPiece ⟨i, hi⟩).m).map (gl.CG.origEdge ⟨i, hi⟩) else []

def GlueLayout.tblFn (gl : GlueLayout) (i : ℕ) : List ℕ :=
  if hi : i < gl.c then encodeFolioTable (gl.entries ⟨i, hi⟩) else []

theorem targets_split_piece (n : ℕ) (F : ℕ → List ℕ) {i : ℕ} (hi : i < n) :
    targets n F = targets i F ++ F i ++ ((List.range n).drop (i + 1)).flatMap F := by
  have hrange : List.range n = List.range i ++ i :: (List.range n).drop (i + 1) := by
    have h1 : (List.range n).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hi)]
    have h2 : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range]
    rw [← h1, ← h2, List.take_append_drop]
  unfold targets; conv_lhs => rw [hrange]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Pure specification of the scanned global witness data (`gBrOf`, `trFn`, `jnFn`) passed into
per-used-piece lifting. -/
structure ScannedWitnessData (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) : Prop where
  gBrOf_len : gBrOf.length = gl.CG.J.n
  gBrOf_in : ∀ u < R_J.graph.n, ∀ v ∈ W_J.branches.getD u [], gBrOf.getD v 0 = u
  gBrOf_out : ∀ v < gl.CG.J.n, (∀ u < R_J.graph.n, v ∉ W_J.branches.getD u []) → gBrOf.getD v 0 = R_J.graph.n
  tr_mem : ∀ (i : Fin gl.c) (eid : ℕ), eid ∈ trFn i.1 ↔
    ∃ u < R_J.graph.n, eid ∈ W_J.branchTrees.getD u [] ∧ gl.CG.eSup eid = i.1 + 1
  jn_mem : ∀ (i : Fin gl.c) (j : ℕ), j ∈ jnFn i.1 ↔
    j < R_J.graph.m ∧ gl.CG.eSup (W_J.joinEdges.getD j 0) = i.1 + 1
  jn_nd : ∀ i : Fin gl.c, (jnFn i.1).Nodup

/-- Pure bridge: `LocalRowExtraction` on piece `i`'s `fillBrOfLoc` / `extractLocalEdgePairs` /
`extractLocalJoinPairs` output satisfies `gl.CG.IsLocalPieceRow`! -/
theorem localRowExtraction_to_isLocalPieceRow {gl : GlueLayout} {X_J : List ℕ}
    {R_J : ConcreteRow} {W_J : RowWitness}
    (hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ}
    (hSc : ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn)
    (i : Fin gl.c) {numParts : ℕ} {partOf partBranch padPorts : List ℕ} {R_i : ConcreteRow}
    (hEx : LocalRowExtraction (gl.CG.ports i).length (gl.CG.repPiece i).n R_J.graph.n
      (localBrOfList (gl.CG.ports i) gBrOf (gl.repPrivOff.getD i.1 0) (gl.CG.repPiece i).n)
      (localEdgePairsOf gl.eLocU gl.eLocV (trFn i.1))
      (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i.1))
      numParts partOf partBranch padPorts R_i) :
    gl.CG.IsLocalPieceRow X_J R_J W_J i
      (partsOfPartOf (gl.CG.repPiece i).n numParts partOf) partBranch padPorts R_i := by
  wr_set n_i := (gl.CG.repPiece i).n
  wr_set a_i := (gl.CG.ports i).length
  wr_set brOfLoc := localBrOfList (gl.CG.ports i) gBrOf (gl.repPrivOff.getD i.1 0) n_i
  wr_set trEdges := localEdgePairsOf gl.eLocU gl.eLocV (trFn i.1)
  wr_set jnEdges := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i.1)
  have hbr_len : brOfLoc.length = n_i := by simp [brOfLoc, localBrOfList]
  have hbr_eq_g : ∀ w < n_i, brOfLoc.getD w R_J.graph.n = gBrOf.getD (gl.CG.repEmb i w) 0 := fun w hw => by
    rw [List.getD_eq_getElem _ _ (by rw [hbr_len]; exact hw)]
    simp only [brOfLoc, localBrOfList, List.getElem_map, List.getElem_range]
    rw [(gl.repPrivOff_spec i).2 w hw]
    split_ifs <;> rfl
  have hbr_spec : ∀ w < n_i,
      (∀ u < R_J.graph.n, brOfLoc.getD w R_J.graph.n = u ↔ gl.CG.repEmb i w ∈ (W_J.branches.getD u []).toFinset) ∧
      brOfLoc.getD w R_J.graph.n ≤ R_J.graph.n := fun w hw => by
    rw [hbr_eq_g w hw]
    have hlt := gl.CG.repEmb_lt i w hw
    by_cases hex : ∃ u < R_J.graph.n, gl.CG.repEmb i w ∈ W_J.branches.getD u []
    · obtain ⟨u₀, hu₀, hmem₀⟩ := hex
      have hgv := hSc.gBrOf_in u₀ hu₀ _ hmem₀
      refine ⟨fun u hu => ?_, by wr_omega⟩
      rw [hgv, List.mem_toFinset]
      constructor
      · rintro rfl; exact hmem₀
      · intro hmem
        by_contra hne
        exact Finset.disjoint_left.mp (hWJ.2.2.2.2.1 u₀ hu₀ u hu hne)
          (List.mem_toFinset.mpr hmem₀) (List.mem_toFinset.mpr hmem)
    · push Not at hex
      have hgv := hSc.gBrOf_out _ hlt hex
      refine ⟨fun u hu => ?_, by wr_omega⟩
      rw [hgv, List.mem_toFinset]
      exact ⟨fun h => by wr_omega, fun h => absurd h (hex u hu)⟩
  have htr_iff : ∀ w₁ w₂, (localPairGraph n_i trEdges).Adj w₁ w₂ ↔
      ∃ u < R_J.graph.n, brOfLoc.getD w₁ R_J.graph.n = u ∧ brOfLoc.getD w₂ R_J.graph.n = u ∧
        (gl.CG.localBranchAdj W_J i u).Adj w₁ w₂ := by
    intro w₁ w₂; constructor
    · rintro ⟨hne, hw1, hw2, e, he, hcases⟩
      obtain ⟨eid, heid_tr, rfl⟩ := List.mem_map.mp he
      obtain ⟨u, hu, heid_bt, hsup⟩ := (hSc.tr_mem i eid).mp heid_tr
      obtain ⟨heid_m, h1B, h2B⟩ := (hWJ.2.2.2.1 u hu).2.2.2.2.1 eid heid_bt
      obtain ⟨hlu, hlv, hedge_eq, _⟩ := gl.eLoc_spec eid heid_m i hsup
      have hjoin : Joins (gl.CG.J.edges.getD eid (0, 0)) (gl.CG.repEmb i w₁) (gl.CG.repEmb i w₂) := by
        rw [hedge_eq]; rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      have hmem1 : gl.CG.repEmb i w₁ ∈ (W_J.branches.getD u []).toFinset := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hedge_eq] at h1B h2B <;> assumption
      have hmem2 : gl.CG.repEmb i w₂ ∈ (W_J.branches.getD u []).toFinset := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hedge_eq] at h1B h2B <;> assumption
      exact ⟨u, hu, ((hbr_spec w₁ hw1).1 u hu).mpr hmem1, ((hbr_spec w₂ hw2).1 u hu).mpr hmem2,
        ⟨hne, hw1, hw2, eid, heid_bt, heid_m, hsup, hjoin⟩⟩
    · rintro ⟨u, hu, _, _, hne, hw1, hw2, eid, heid_bt, heid_m, hsup, hjoin⟩
      obtain ⟨hlu, hlv, hedge_eq, _⟩ := gl.eLoc_spec eid heid_m i hsup
      have heid_tr : eid ∈ trFn i.1 := (hSc.tr_mem i eid).mpr ⟨u, hu, heid_bt, hsup⟩
      refine ⟨hne, hw1, hw2, (gl.eLocU.getD eid 0, gl.eLocV.getD eid 0),
        List.mem_map.mpr ⟨eid, heid_tr, rfl⟩, ?_⟩
      rw [hedge_eq] at hjoin
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨gl.CG.repEmb_inj i hlu hw1 h1, gl.CG.repEmb_inj i hlv hw2 h2⟩
      · exact Or.inr ⟨gl.CG.repEmb_inj i hlu hw2 h1, gl.CG.repEmb_inj i hlv hw1 h2⟩
  have hjn_sound : ∀ je ∈ jnEdges, je.1 < n_i ∧ je.2 < n_i ∧ (gl.CG.repPiece i).adj.Adj je.1 je.2 := by
    intro je hje
    obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hje
    obtain ⟨hj_lt, hsup⟩ := (hSc.jn_mem i j).mp hj_mem
    obtain ⟨heid_m, _⟩ := hWJ.2.2.2.2.2 ⟨j, hj_lt⟩
    obtain ⟨hlu, hlv, _, hadj⟩ := gl.eLoc_spec _ heid_m i hsup
    exact ⟨hlu, hlv, hadj⟩
  have hjn_comp : ∀ j : Fin R_J.graph.m, gl.CG.eSup (W_J.joinEdges.getD j.1 0) = i.1 + 1 →
      ∀ w₁ < n_i, ∀ w₂ < n_i,
        Joins (gl.CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0)) (gl.CG.repEmb i w₁) (gl.CG.repEmb i w₂) →
        brOfLoc.getD w₁ R_J.graph.n = (R_J.graph.edge j).1 →
        brOfLoc.getD w₂ R_J.graph.n = (R_J.graph.edge j).2 →
        ∃ je ∈ jnEdges, (je.1 = w₁ ∧ je.2 = w₂) ∨ (je.1 = w₂ ∧ je.2 = w₁) := by
    intro j hsup w₁ hw1 w₂ hw2 hjoin _ _
    obtain ⟨heid_m, _⟩ := hWJ.2.2.2.2.2 j
    obtain ⟨hlu, hlv, hedge_eq, _⟩ := gl.eLoc_spec _ heid_m i hsup
    have hj_mem : j.1 ∈ jnFn i.1 := (hSc.jn_mem i j.1).mpr ⟨j.2, hsup⟩
    refine ⟨(gl.eLocU.getD (W_J.joinEdges.getD j.1 0) 0, gl.eLocV.getD (W_J.joinEdges.getD j.1 0) 0),
      List.mem_map.mpr ⟨j.1, hj_mem, rfl⟩, ?_⟩
    rw [hedge_eq] at hjoin
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨gl.CG.repEmb_inj i hlu hw1 h1, gl.CG.repEmb_inj i hlv hw2 h2⟩
    · exact Or.inr ⟨gl.CG.repEmb_inj i hlu hw2 h1, gl.CG.repEmb_inj i hlv hw1 h2⟩
  exact extractLocalRow_isLocalPieceRow gl.CG hRJ hWJ i hbr_len hbr_spec htr_iff hjn_sound hjn_comp hEx



/-- Scratch layout size for `liftOnePieceP1Prog` on a piece bounded by
`(maxA, maxRepN, trCap, jnCap)`. -/
def pieceP1BufSize (maxA maxRepN trCap jnCap : ℕ) : ℕ :=
  maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA +
    extractLocalRowOutCap maxA maxRepN + extractLocalRowScratch maxRepN

/-- Size of the preparation prefix (`brOfLoc`, `trLoc`, `jnLoc`) inside `p1Buf`. -/
def pieceP1PrepBufSize (maxRepN trCap jnCap : ℕ) : ℕ :=
  maxRepN + 2 * trCap + 2 * jnCap

/-- Size of the extraction suffix (`partOf`, `partBr`, `padOut`, `rIBuf`, `exScr`) inside `p1Buf`. -/
def pieceP1ExtBufSize (maxA maxRepN : ℕ) : ℕ :=
  maxRepN + maxRepN + maxA + extractLocalRowOutCap maxA maxRepN + extractLocalRowScratch maxRepN

theorem pieceP1Buf_split_two (maxA maxRepN trCap jnCap p1Buf : ℕ) :
    Assn.block p1Buf (pieceP1BufSize maxA maxRepN trCap jnCap) =
      Assn.block p1Buf (pieceP1PrepBufSize maxRepN trCap jnCap) *
      Assn.block (p1Buf + pieceP1PrepBufSize maxRepN trCap jnCap) (pieceP1ExtBufSize maxA maxRepN) := by
  unfold pieceP1BufSize pieceP1PrepBufSize pieceP1ExtBufSize
  rw [← Assn.block_add]
  congr 1; wr_omega


theorem targets_rejoin_piece (dataPtr n i : ℕ) (F : ℕ → List ℕ) (hi : i < n) :
    Assn.list dataPtr (targets i F) *
    Assn.list (dataPtr + start F i) (F i) *
    Assn.list (dataPtr + start F i + (F i).length) (((List.range n).drop (i + 1)).flatMap F) =
    Assn.list dataPtr (targets n F) := by
  rw [targets_split_piece n F hi, Assn.list_append, Assn.list_append, length_targets]
  simp only [List.length_append, length_targets, ← Nat.add_assoc]

theorem pieceP1_extRow_pre {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow}
    {W_J : RowWitness} {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ}
    (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    (hSc : ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn)
    (fi : Fin gl.c) :
    let n_i := (gl.CG.repPiece fi).n
    let brOfLoc := localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD fi.1 0) n_i
    let trPairs := localEdgePairsOf gl.eLocU gl.eLocV (trFn fi.1)
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn fi.1)
    (∀ w < n_i, brOfLoc.getD w R_J.graph.n ≤ R_J.graph.n) ∧
    (∀ e ∈ trPairs, e.1 < n_i ∧ e.2 < n_i ∧
      brOfLoc.getD e.1 R_J.graph.n < R_J.graph.n ∧
      brOfLoc.getD e.1 R_J.graph.n = brOfLoc.getD e.2 R_J.graph.n) ∧
    (∀ e ∈ jnPairs, e.1 < n_i ∧ e.2 < n_i) := by
  intro n_i brOfLoc trPairs jnPairs
  have hbr_eq_g : ∀ w < n_i, brOfLoc.getD w R_J.graph.n = gBrOf.getD (gl.CG.repEmb fi w) 0 := fun w hw => by
    rw [List.getD_eq_getElem _ _ (by simp [brOfLoc, localBrOfList, hw])]
    simp only [brOfLoc, localBrOfList, List.getElem_map, List.getElem_range]
    rw [(gl.repPrivOff_spec fi).2 w hw]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [hbr_eq_g w hw]
    by_cases hex : ∃ u < R_J.graph.n, gl.CG.repEmb fi w ∈ W_J.branches.getD u []
    · obtain ⟨u, hu, hmu⟩ := hex; rw [hSc.gBrOf_in u hu _ hmu]; wr_omega
    · push Not at hex; rw [hSc.gBrOf_out _ (gl.CG.repEmb_lt fi w hw) hex]
  · intro e he
    obtain ⟨eid, heid_tr, rfl⟩ := List.mem_map.mp he
    obtain ⟨u, hu, hbt, hsup⟩ := (hSc.tr_mem fi eid).mp heid_tr
    obtain ⟨heid_m, h1B, h2B⟩ := (hWJ.2.2.2.1 u hu).2.2.2.2.1 eid hbt
    obtain ⟨hlu, hlv, hedge_eq, _⟩ := gl.eLoc_spec eid heid_m fi hsup
    rw [hedge_eq] at h1B h2B
    have hb1 : brOfLoc.getD (gl.eLocU.getD eid 0) R_J.graph.n = u := by
      rw [hbr_eq_g _ hlu]; exact hSc.gBrOf_in u hu _ (List.mem_toFinset.mp h1B)
    have hb2 : brOfLoc.getD (gl.eLocV.getD eid 0) R_J.graph.n = u := by
      rw [hbr_eq_g _ hlv]; exact hSc.gBrOf_in u hu _ (List.mem_toFinset.mp h2B)
    exact ⟨hlu, hlv, by dsimp only; wr_omega, by dsimp only; wr_omega⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    obtain ⟨hj_lt, hsup⟩ := (hSc.jn_mem fi j).mp hj
    obtain ⟨heid_m, _⟩ := hWJ.2.2.2.2.2 ⟨j, hj_lt⟩
    obtain ⟨hlu, hlv, _⟩ := gl.eLoc_spec _ heid_m fi hsup
    exact ⟨hlu, hlv⟩

theorem pieceP1_repack_br_tr {p1Buf n_i maxRepN trLen trCap : ℕ}
    {brOfLoc : List ℕ} {trPairs : List (ℕ × ℕ)}
    (hbr : brOfLoc.length = n_i) (htr : trPairs.length = trLen)
    (hn : n_i ≤ maxRepN) (ht : trLen ≤ trCap) :
    Assn.list p1Buf brOfLoc * Assn.block (p1Buf + n_i) (maxRepN - n_i) *
    Assn.list (p1Buf + maxRepN) (trPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (p1Buf + maxRepN + 2 * trLen) (2 * trCap - 2 * trLen) ≤
    Assn.block p1Buf (maxRepN + 2 * trCap) := by
  have hflat : (trPairs.flatMap fun e => [e.1, e.2]).length = 2 * trLen := by
    have : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := fun ps => by
      induction ps with | nil => simp | cons _ t ih => simp [ih]; wr_omega
    rw [this, htr]
  have h1 : Assn.list p1Buf brOfLoc * Assn.block (p1Buf + n_i) (maxRepN - n_i) ≤ Assn.block p1Buf maxRepN :=
    calc _ ≤ Assn.block p1Buf n_i * Assn.block (p1Buf + n_i) (maxRepN - n_i) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hbr) le_rfl
      _ = Assn.block p1Buf maxRepN := by rw [← Assn.block_add, Nat.add_sub_cancel' hn]
  have h2 : Assn.list (p1Buf + maxRepN) (trPairs.flatMap fun e => [e.1, e.2]) *
      Assn.block (p1Buf + maxRepN + 2 * trLen) (2 * trCap - 2 * trLen) ≤
      Assn.block (p1Buf + maxRepN) (2 * trCap) :=
    calc _ ≤ Assn.block (p1Buf + maxRepN) (2 * trLen) *
          Assn.block (p1Buf + maxRepN + 2 * trLen) (2 * trCap - 2 * trLen) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hflat) le_rfl
      _ = Assn.block (p1Buf + maxRepN) (2 * trCap) := by rw [← Assn.block_add]; congr 1; wr_omega
  calc _ = (Assn.list p1Buf brOfLoc * Assn.block (p1Buf + n_i) (maxRepN - n_i)) *
        (Assn.list (p1Buf + maxRepN) (trPairs.flatMap fun e => [e.1, e.2]) *
         Assn.block (p1Buf + maxRepN + 2 * trLen) (2 * trCap - 2 * trLen)) := by simp [mul_assoc]
    _ ≤ Assn.block p1Buf maxRepN * Assn.block (p1Buf + maxRepN) (2 * trCap) := Assn.mul_le_mul_of_le h1 h2
    _ = Assn.block p1Buf (maxRepN + 2 * trCap) := (Assn.block_add ..).symm

theorem pieceP1_repack_pad {padPtr a_i maxA : ℕ} {padPorts : List ℕ}
    (hpad : padPorts.length ≤ a_i) (ha : a_i ≤ maxA) :
    Assn.list padPtr padPorts * Assn.block (padPtr + padPorts.length) (a_i - padPorts.length) *
    Assn.block (padPtr + a_i) (maxA - a_i) ≤ Assn.block padPtr maxA := by
  calc _ ≤ Assn.block padPtr padPorts.length * Assn.block (padPtr + padPorts.length) (a_i - padPorts.length) *
        Assn.block (padPtr + a_i) (maxA - a_i) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) le_rfl
    _ = Assn.block padPtr a_i * Assn.block (padPtr + a_i) (maxA - a_i) := by
          rw [← Assn.block_add, Nat.add_sub_cancel' hpad]
    _ = Assn.block padPtr maxA := by rw [← Assn.block_add, Nat.add_sub_cancel' ha]


end MinorDecomp
