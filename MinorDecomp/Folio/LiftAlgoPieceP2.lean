module

public import MinorDecomp.Folio.LiftAlgoPieceP2Helpers
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Used-Piece Lifting Phase 2 (`LiftAlgoPieceP2`, Lemma 14.2)

Wraps `applyLocalJoinsProg` in `liftOnePieceP2JoinsProg` (owning only the joining-edge slice
arrays) and composes `liftOnePieceP2LookupProg`, `liftOnePieceP2BrTrProg`, and
`liftOnePieceP2JoinsProg` into `liftOnePieceP2Prog` for **Lemma 14.2** (Section 14).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `liftOnePieceP2JoinsProg` (wrap `applyLocalJoinsProg`) -/

wram_def liftOnePieceP2JoinsProg (appJnP : ℕ)
    (i, jnOffPtr, jnDataPtr, origEOffPtr, origEDataPtr, jnLocPtr, partOfPtr, rIBufPtr, jPtr, lJoinPtr) {
  oeS := mem[origEOffPtr + i]
  jnS := mem[jnOffPtr + i]
  jnE := mem[jnOffPtr + i + 1]
  jnLen := jnE - jnS
  x := appJnP(jnLen, jnDataPtr + jnS, jnLocPtr, partOfPtr, rIBufPtr, jPtr, origEDataPtr + oeS, lJoinPtr)
  return 0
}

def liftOnePieceP2JoinsSpec (w : ℕ) :
    Spec (GlueLayout × ConcreteRow × RowWitness × (ℕ → List ℕ) ×
          ℕ × ℕ × List ℕ × ConcreteRow × RowWitness × List ℕ) where
  pre := fun (gl, R_J, W_J, jnFn, i, numParts, partOf, R_i, W_i, lJoin0) args =>
    ⨆ (jnOffPtr : ℕ) (jnDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (jnLocPtr : ℕ) (partOfPtr : ℕ) (rIBufPtr : ℕ) (wIBuf : ℕ) (lJoinPtr : ℕ),
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    let jPtr := wIBuf + (encLists W_i.branches).length + (encLists W_i.branchTrees).length
    ⌜args = [i, jnOffPtr, jnDataPtr, origEOffPtr, origEDataPtr, jnLocPtr, partOfPtr, rIBufPtr, jPtr, lJoinPtr] ∧
      ∃ hi : i < gl.c,
        let fi : Fin gl.c := ⟨i, hi⟩
        W_i.IsValid (gl.CG.origPiece fi) (List.range (gl.CG.ports fi).length) R_i ∧
        (∀ j, j ∈ jnFn i ↔ j < R_J.graph.m ∧ gl.CG.eSup (W_J.joinEdges.getD j 0) = i + 1) ∧
        (jnFn i).Nodup ∧
        numParts ≤ (gl.CG.repPiece fi).n ∧ partOf.length = (gl.CG.repPiece fi).n ∧
        (∀ k < (jnFn i).length,
          let lu := (jnPairs.getD k (0, 0)).1
          let lv := (jnPairs.getD k (0, 0)).2
          lu < (gl.CG.repPiece fi).n ∧ lv < (gl.CG.repPiece fi).n ∧
          let p1 := partOf.getD lu 0
          let p2 := partOf.getD lv 0
          p1 < numParts ∧ p2 < numParts ∧ p1 ≠ p2 ∧
          ∃ locJ < R_i.graph.m,
            let eR := R_i.graph.edges.getD locJ (0, 0)
            (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)) ∧
        lJoin0.length = R_J.graph.m ∧
        R_i.graph.m + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧ 2 * (jnFn i).length + 2 < 2 ^ w ∧
        jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
        origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
        jnLocPtr + 2 * jnPairs.length < 2 ^ w ∧
        partOfPtr + partOf.length < 2 ^ w ∧ rIBufPtr + R_i.encode.length < 2 ^ w ∧
        wIBuf + W_i.encode.length < 2 ^ w ∧ lJoinPtr + R_J.graph.m < 2 ^ w⌝ *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list rIBufPtr R_i.encode *
    Assn.list wIBuf W_i.encode *
    Assn.list lJoinPtr lJoin0
  post := fun (gl, _R_J, W_J, jnFn, i, _numParts, partOf, R_i, W_i, lJoin0) args res =>
    ⨆ (jnOffPtr : ℕ) (jnDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (jnLocPtr : ℕ) (partOfPtr : ℕ) (rIBufPtr : ℕ) (wIBuf : ℕ) (lJoinPtr : ℕ) (lJoin1 : List ℕ),
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    let jPtr := wIBuf + (encLists W_i.branches).length + (encLists W_i.branchTrees).length
    ⌜args = [i, jnOffPtr, jnDataPtr, origEOffPtr, origEDataPtr, jnLocPtr, partOfPtr, rIBufPtr, jPtr, lJoinPtr] ∧
      res = 0 ∧
      lJoin1.length = lJoin0.length ∧
      (∀ j < lJoin0.length, j ∉ jnFn i → lJoin1.getD j 0 = lJoin0.getD j 0) ∧
      (∀ k < (jnFn i).length,
        let j := (jnFn i).getD k 0
        let p1 := partOf.getD (jnPairs.getD k (0, 0)).1 0
        let p2 := partOf.getD (jnPairs.getD k (0, 0)).2 0
        ∃ locJ < R_i.graph.m,
          lJoin1.getD j 0 = (gl.origEFn i).getD (W_i.joinEdges.getD locJ 0) 0 ∧
          let eR := R_i.graph.edges.getD locJ (0, 0)
          (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1))⌝ *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list rIBufPtr R_i.encode *
    Assn.list wIBuf W_i.encode *
    Assn.list lJoinPtr lJoin1

def liftOnePieceP2JoinsCost (jnLen rIM : ℕ) : ℕ :=
  applyLocalJoinsCost jnLen rIM + 80

theorem liftOnePieceP2Joins_meets {w : ℕ} {prog : Program} {f appJnP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP2JoinsProg appJnP))
    (happJn : Meets w prog appJnP ((applyLocalJoinsSpec w).withCost fun x _ =>
      applyLocalJoinsCost x.2.1.length x.2.2.2.2.1.graph.m)) :
    Meets w prog f ((liftOnePieceP2JoinsSpec w).withCost fun x _ =>
      liftOnePieceP2JoinsCost (x.2.2.2.1 x.2.2.2.2.1).length x.2.2.2.2.2.2.2.1.graph.m) := by
  sep_enter ⟨gl, R_J, W_J, jnFn, i, numParts, partOf, R_i, W_i, lJoin0⟩ with hpre
  rcases hpre with ⟨hi, hWi_valid, hjn_iff, hjn_nd, hnp_le, hpo_len, hjnK, hljLen,
    hrIMW, hmaxNW, h2jW, hjoW, hjdW, hoeoW, hoedW, hjlW, hpoPtrW, hrIPtrW, hwiW, hljPtrW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  let fi : Fin gl.c := ⟨i, hi⟩
  wr_set n_i := (gl.CG.repPiece fi).n
  have hn_le_max : n_i ≤ gl.maxRepN := gl.maxRepN_ge fi
  have horigEFn_i : gl.origEFn i = (List.range (gl.CG.origPiece fi).m).map (gl.CG.origEdge fi) := by
    simp [GlueLayout.origEFn, hi, fi]
  have hoeo_off_len : (offsets gl.c gl.origEFn).length = gl.c + 1 := length_offsets gl.c gl.origEFn
  have hjo_off_len : (offsets gl.c jnFn).length = gl.c + 1 := length_offsets gl.c jnFn
  have hoeo_u : (offsets gl.c gl.origEFn)[i]'(by wr_omega) = start gl.origEFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hjo_u : (offsets gl.c jnFn)[i]'(by wr_omega) = start jnFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hjo_u1 : (offsets gl.c jnFn)[i + 1]'(by wr_omega) = start jnFn i + (jnFn i).length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ]
  have hoe_sliceW : origEDataPtr + start gl.origEFn i + (gl.origEFn i).length < 2 ^ w := by
    have := start_mono gl.origEFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have hjn_sliceW : jnDataPtr + start jnFn i + (jnFn i).length < 2 ^ w := by
    have := start_mono jnFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have hWi_enc : W_i.encode = encLists W_i.branches ++ encLists W_i.branchTrees ++ encList W_i.joinEdges := rfl
  have hWi_sum_len : W_i.encode.length = (encLists W_i.branches).length + (encLists W_i.branchTrees).length +
      (encList W_i.joinEdges).length := by rw [hWi_enc, List.length_append, List.length_append]
  have hWi_rejoin : Assn.list wIBuf (encLists W_i.branches) *
      Assn.list (wIBuf + (encLists W_i.branches).length) (encLists W_i.branchTrees) *
      Assn.list (wIBuf + (encLists W_i.branches).length + (encLists W_i.branchTrees).length) (encList W_i.joinEdges) =
      Assn.list wIBuf W_i.encode := by
    rw [hWi_enc, Assn.list_append, Assn.list_append, List.length_append, ← Nat.add_assoc]
  have hoe_jn : ∀ e ∈ W_i.joinEdges, e < (gl.origEFn i).length := fun e he => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj' : j < R_i.graph.m := by rw [← hWi_valid.2.2.1]; exact hj
    have hlt := (hWi_valid.2.2.2.2.2 ⟨j, hj'⟩).1
    rw [← List.getD_eq_getElem _ 0 hj]; simpa [horigEFn_i] using hlt
  have hjn_prop : ∀ k < (jnFn i).length,
      (jnFn i).getD k 0 < lJoin0.length ∧
      ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).1 < n_i ∧
      ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).2 < n_i ∧
      partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).1 0 < 2 ^ w ∧
      partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).2 0 < 2 ^ w ∧
      ∃ locJ < R_i.graph.m,
        let eR := R_i.graph.edges.getD locJ (0, 0)
        (eR.1 = partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).1 0 ∧
         eR.2 = partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).2 0) ∨
        (eR.1 = partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).2 0 ∧
         eR.2 = partOf.getD ((localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).getD k (0, 0)).1 0) :=
    fun k hk => by
      obtain ⟨h1, h2, h3, h4, _, h5⟩ := hjnK k hk
      have hjk_mem : (jnFn i).getD k 0 ∈ jnFn i := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hjk_lt := ((hjn_iff _).mp hjk_mem).1
      exact ⟨by wr_omega, h1, h2, by wr_omega, by wr_omega, h5⟩
  have hwj_len : W_i.joinEdges.length = R_i.graph.m := hWi_valid.2.2.1
  sep_apply (show Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn =
      Assn.list origEOffPtr (offsets gl.c gl.origEFn) * Assn.list origEDataPtr (targets gl.c gl.origEFn) from rfl)
  sep_apply (show Assn.adj jnOffPtr jnDataPtr gl.c jnFn =
      Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) from rfl)
  sep_step -- oeS
  have hoeS_eq : oeS = start gl.origEFn i := by rw [‹oeS = _›]; exact hoeo_u
  subst hoeS_eq
  sep_step -- jnS
  have hjnS_eq : jnS = start jnFn i := by rw [‹jnS = _›]; exact hjo_u
  subst hjnS_eq
  sep_step -- jnE
  have hjnE_eq : jnE = start jnFn i + (jnFn i).length := by rw [‹jnE = _›]; exact hjo_u1
  subst hjnE_eq
  sep_step -- jnLen
  have hjnLen_eq : jnLen = (jnFn i).length := by wr_omega
  subst hjnLen_eq
  have hjn_rejoin := targets_rejoin_piece jnDataPtr gl.c i jnFn hi
  have hoe_rejoin := targets_rejoin_piece origEDataPtr gl.c i gl.origEFn hi
  sep_apply hWi_rejoin.symm
  sep_apply hjn_rejoin.symm
  sep_apply hoe_rejoin.symm
  have hjp_len : (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).length = (jnFn i).length := by
    simp [localJoinEdgePairsOf]
  sep_step from (n_i, jnFn i, localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i),
      partOf, R_i, W_i.joinEdges, gl.origEFn i, lJoin0) -- appJnP
  sep_apply hoe_rejoin
  sep_apply hjn_rejoin
  sep_apply hWi_rejoin
  sep_apply (show Assn.list origEOffPtr (offsets gl.c gl.origEFn) * Assn.list origEDataPtr (targets gl.c gl.origEFn) =
      Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn from rfl)
  sep_apply (show Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) =
      Assn.adj jnOffPtr jnDataPtr gl.c jnFn from rfl)
  have hcost_jn : applyLocalJoinsCost (jnFn i).length R_i.graph.m + 80 =
      liftOnePieceP2JoinsCost (jnFn i).length R_i.graph.m := rfl
  sep_step -- return 0
  intro k hk
  have huniq : ∀ k' < (jnFn i).length, k < k' → (jnFn i).getD k' 0 ≠ (jnFn i).getD k 0 := fun k' hk' hlt hEq => by
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk] at hEq
    have := (List.Nodup.getElem_inj_iff hjn_nd).mp hEq; wr_omega
  exact ‹∀ t < (jnFn i).length, (∀ t' < (jnFn i).length, t < t' → (jnFn i).getD t' 0 ≠ (jnFn i).getD t 0) →
    ∃ locJ < R_i.graph.m, lJoin1.getD ((jnFn i).getD t 0) 0 = (gl.origEFn i).getD (W_i.joinEdges.getD locJ 0) 0 ∧ _› k hk huniq

/-! ## Section 2: `liftOnePieceP2Prog` (compose lookup + branches/trees + joins) -/

wram_def liftOnePieceP2Prog (lookupWrapP brTrP joinsWrapP : ℕ)
    (i, numParts, jnOffPtr, jnDataPtr, portsOffPtr, origVOffPtr, origVDataPtr,
     origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     jnLocPtr, partOfPtr, partBrPtr, rIBufPtr,
     seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr, p2Buf, wLocCap) {
  wEnd := lookupWrapP(i, portsOffPtr, tblOffPtr, tblDataPtr, rIBufPtr, p2Buf, wLocCap)
  jPtr := brTrP(i, numParts, partBrPtr, p2Buf, origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr,
                seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell)
  x := joinsWrapP(i, jnOffPtr, jnDataPtr, origEOffPtr, origEDataPtr, jnLocPtr, partOfPtr, rIBufPtr, jPtr, lJoinPtr)
  return 0
}

def liftOnePieceP2Spec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × (ℕ → List ℕ) ×
          ℕ × ℕ × List ℕ × List ℕ × List ℕ × ConcreteRow ×
          List ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (gl, X_J, R_J, W_J, jnFn, i, numParts, partOf, partBr, padPorts, R_i,
              seenV0, bPairs0, eCap, ePairs0, lJoin0) args =>
    ⨆ (jnOffPtr : ℕ) (jnDataPtr : ℕ) (portsOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (jnLocPtr : ℕ) (partOfPtr : ℕ) (partBrPtr : ℕ) (rIBufPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p2Buf : ℕ),
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    ⌜args = [i, numParts, jnOffPtr, jnDataPtr, portsOffPtr, origVOffPtr, origVDataPtr,
        origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        jnLocPtr, partOfPtr, partBrPtr, rIBufPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr, p2Buf, gl.wLocCap] ∧
      ∃ hi : i < gl.c,
        let fi : Fin gl.c := ⟨i, hi⟩
        (∀ v ∈ X_J, v < gl.uList.length) ∧
        R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
        (∀ j, j ∈ jnFn i ↔ j < R_J.graph.m ∧ gl.CG.eSup (W_J.joinEdges.getD j 0) = i + 1) ∧
        (jnFn i).Nodup ∧
        numParts ≤ (gl.CG.repPiece fi).n ∧ partOf.length = (gl.CG.repPiece fi).n ∧ partBr.length = numParts ∧
        (∀ idx < numParts, partBr.getD idx 0 < R_J.graph.n) ∧
        gl.CG.IsLocalPieceRow X_J R_J W_J fi
          (partsOfPartOf (gl.CG.repPiece fi).n numParts partOf) partBr padPorts R_i ∧
        (∀ k < (jnFn i).length,
          let lu := (jnPairs.getD k (0, 0)).1
          let lv := (jnPairs.getD k (0, 0)).2
          lu < (gl.CG.repPiece fi).n ∧ lv < (gl.CG.repPiece fi).n ∧
          let p1 := partOf.getD lu 0
          let p2 := partOf.getD lv 0
          p1 < numParts ∧ p2 < numParts ∧ p1 ≠ p2 ∧
          ∃ locJ < R_i.graph.m,
            let eR := R_i.graph.edges.getD locJ (0, 0)
            (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)) ∧
        SeenBPairsValid gl.G.n seenV0 bPairs0 ∧
        ePairs0.length + (gl.tblFn i).length ≤ eCap ∧
        lJoin0.length = R_J.graph.m ∧
        (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
        (gl.entries fi).length + 2 < 2 ^ w ∧
        R_J.graph.n < 2 ^ w ∧
        R_i.graph.n + 2 < 2 ^ w ∧ R_i.graph.m + 2 < 2 ^ w ∧
        gl.maxA + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧
        2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧
        2 * (jnFn i).length + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w ∧
        jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
        portsOffPtr + (gl.c + 1) < 2 ^ w ∧
        origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
        origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
        tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
        jnLocPtr + 2 * jnPairs.length < 2 ^ w ∧
        partOfPtr + partOf.length < 2 ^ w ∧ partBrPtr + partBr.length < 2 ^ w ∧
        rIBufPtr + R_i.encode.length < 2 ^ w ∧
        seenVPtr + gl.G.n < 2 ^ w ∧ bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
        ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧ lJoinPtr + R_J.graph.m < 2 ^ w ∧
        p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w⌝ *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.list portsOffPtr (offsets gl.c gl.portsFn) *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list partBrPtr partBr *
    Assn.list rIBufPtr R_i.encode *
    Assn.list seenVPtr seenV0 *
    Assn.list bPairsPtr (edgeCells bPairs0) *
    Assn.block (bPairsPtr + 2 * bPairs0.length) (2 * gl.G.n - 2 * bPairs0.length) *
    (bLenCell ↦ bPairs0.length) *
    Assn.list ePairsPtr (edgeCells ePairs0) *
    Assn.block (ePairsPtr + 2 * ePairs0.length) (2 * eCap - 2 * ePairs0.length) *
    (eLenCell ↦ ePairs0.length) *
    Assn.list lJoinPtr lJoin0 *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, _X_J, _R_J, W_J, jnFn, i, numParts, partOf, partBr, _padPorts, R_i,
               seenV0, bPairs0, eCap, ePairs0, lJoin0) args res =>
    ⨆ (jnOffPtr : ℕ) (jnDataPtr : ℕ) (portsOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (jnLocPtr : ℕ) (partOfPtr : ℕ) (partBrPtr : ℕ) (rIBufPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p2Buf : ℕ)
      (W_i : RowWitness) (lJoin1 : List ℕ),
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    let bRes := applyBranchesFold partBr (gl.origVFn i) W_i.branches numParts (seenV0, bPairs0)
    let eRes := applyTreesFold partBr (gl.origEFn i) W_i.branchTrees numParts ePairs0
    ⌜args = [i, numParts, jnOffPtr, jnDataPtr, portsOffPtr, origVOffPtr, origVDataPtr,
        origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        jnLocPtr, partOfPtr, partBrPtr, rIBufPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr, p2Buf, gl.wLocCap] ∧
      res = 0 ∧
      W_i.encode.length ≤ (gl.tblFn i).length ∧
      (∃ hi : i < gl.c, W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i) ∧
      lJoin1.length = lJoin0.length ∧
      (∀ j < lJoin0.length, j ∉ jnFn i → lJoin1.getD j 0 = lJoin0.getD j 0) ∧
      (∀ k < (jnFn i).length,
        let j := (jnFn i).getD k 0
        let p1 := partOf.getD (jnPairs.getD k (0, 0)).1 0
        let p2 := partOf.getD (jnPairs.getD k (0, 0)).2 0
        ∃ locJ < R_i.graph.m,
          lJoin1.getD j 0 = (gl.origEFn i).getD (W_i.joinEdges.getD locJ 0) 0 ∧
          let eR := R_i.graph.edges.getD locJ (0, 0)
          (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1))⌝ *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.list portsOffPtr (offsets gl.c gl.portsFn) *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list partBrPtr partBr *
    Assn.list rIBufPtr R_i.encode *
    Assn.list seenVPtr bRes.1 *
    Assn.list bPairsPtr (edgeCells bRes.2) *
    Assn.block (bPairsPtr + 2 * bRes.2.length) (2 * gl.G.n - 2 * bRes.2.length) *
    (bLenCell ↦ bRes.2.length) *
    Assn.list ePairsPtr (edgeCells eRes) *
    Assn.block (ePairsPtr + 2 * eRes.length) (2 * eCap - 2 * eRes.length) *
    (eLenCell ↦ eRes.length) *
    Assn.list lJoinPtr lJoin1 *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)

def liftOnePieceP2Cost (gl : GlueLayout) (R_i : ConcreteRow) (i jnLen : ℕ) : ℕ :=
  liftOnePieceP2LookupCost gl R_i i + liftOnePieceP2BrTrCost R_i.graph.n (gl.tblFn i).length +
    liftOnePieceP2JoinsCost jnLen R_i.graph.m + 100

private lemma p2_repack_buf {p2Buf wLocCap maxA maxRepN : ℕ} {W_i : RowWitness}
    (hle : W_i.encode.length ≤ wLocCap) :
    Assn.list p2Buf W_i.encode * Assn.block (p2Buf + W_i.encode.length) (wLocCap - W_i.encode.length) *
    Assn.block (p2Buf + wLocCap) (tableLookupScratch maxA maxRepN) ≤
    Assn.block p2Buf (pieceP2BufSize maxA maxRepN wLocCap) := by
  calc _ ≤ Assn.block p2Buf W_i.encode.length * Assn.block (p2Buf + W_i.encode.length) (wLocCap - W_i.encode.length) *
        Assn.block (p2Buf + wLocCap) (tableLookupScratch maxA maxRepN) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) le_rfl
    _ = Assn.block p2Buf wLocCap * Assn.block (p2Buf + wLocCap) (tableLookupScratch maxA maxRepN) := by
          rw [← Assn.block_add, Nat.add_sub_cancel' hle]
    _ = Assn.block p2Buf (pieceP2BufSize maxA maxRepN wLocCap) := (pieceP2Buf_split ..).symm

theorem liftOnePieceP2_meets {w : ℕ} {prog : Program} {f lookupWrapP brTrP joinsWrapP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP2Prog lookupWrapP brTrP joinsWrapP))
    (hlookup : Meets w prog lookupWrapP ((liftOnePieceP2LookupSpec w).withCost fun x _ =>
      liftOnePieceP2LookupCost x.1 x.2.2.2.2.2.2.2.2.2 x.2.2.2.2.1))
    (hbrtr : Meets w prog brTrP ((liftOnePieceP2BrTrSpec w).withCost fun x _ =>
      liftOnePieceP2BrTrCost x.2.2.2.2.1.graph.n (x.1.tblFn x.2.1).length))
    (hjoins : Meets w prog joinsWrapP ((liftOnePieceP2JoinsSpec w).withCost fun x _ =>
      liftOnePieceP2JoinsCost (x.2.2.2.1 x.2.2.2.2.1).length x.2.2.2.2.2.2.2.1.graph.m)) :
    Meets w prog f ((liftOnePieceP2Spec w).withCost fun x _ =>
      let gl := x.1; let jnFn := x.2.2.2.2.1; let i := x.2.2.2.2.2.1
      let R_i := x.2.2.2.2.2.2.2.2.2.2.1
      liftOnePieceP2Cost gl R_i i (jnFn i).length) := by
  sep_enter ⟨gl, X_J, R_J, W_J, jnFn, i, numParts, partOf, partBr, padPorts, R_i,
              seenV0, bPairs0, eCap, ePairs0, lJoin0⟩ with hpre
  rcases hpre with ⟨hi, hXJ_lt, hRJ, hRJ_det, hWJ, hjn_iff, hjn_nd, hnp_le, hpo_len, hpb_len, hpb_lt, hLoc, hjnK,
     hseen0, heCap, hljLen, hentNW, hentLenW, hrNJW, hrINW, hrIMW, hmaxAW, hmaxNW, h2gW, h2eW, h2jW, hwCapW,
     hjoW, hjdW, hpoW, hovoW, hovdW, hoeoW, hoedW, htoW, htdW, hjlW, hpoPtrW, hpbPtrW, hrIPtrW,
     hsW, hbpW, hblW, hepW, helW, hljPtrW, hp2W⟩
  let fi : Fin gl.c := ⟨i, hi⟩
  have hp2W_exp : p2Buf + (gl.wLocCap + tableLookupScratch gl.maxA gl.maxRepN) < 2 ^ w := hp2W
  have hlk_pre : ∃ hi : i < gl.c,
      let fi : Fin gl.c := ⟨i, hi⟩
      (∀ v ∈ X_J, v < gl.uList.length) ∧
      R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
      numParts ≤ (gl.CG.repPiece fi).n ∧ partOf.length = (gl.CG.repPiece fi).n ∧ partBr.length = numParts ∧
      gl.CG.IsLocalPieceRow X_J R_J W_J fi
        (partsOfPartOf (gl.CG.repPiece fi).n numParts partOf) partBr padPorts R_i ∧
      (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
      (gl.entries fi).length + 2 < 2 ^ w ∧
      R_i.graph.n + 2 < 2 ^ w ∧ R_i.graph.m + 2 < 2 ^ w ∧
      gl.maxA + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w ∧
      portsOffPtr + (gl.c + 1) < 2 ^ w ∧
      tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
      rIBufPtr + R_i.encode.length < 2 ^ w ∧
      p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w :=
    ⟨hi, hXJ_lt, hRJ, hRJ_det, hWJ, hnp_le, hpo_len, hpb_len, hLoc,
     hentNW, hentLenW, hrINW, hrIMW, hmaxAW, hmaxNW, hwCapW, hpoW, htoW, htdW, hrIPtrW, hp2W⟩
  sep_step from (gl, X_J, R_J, W_J, i, numParts, partOf, partBr, padPorts, R_i) -- lookupWrapP
  obtain ⟨_, hWi_valid⟩ := ‹∃ hi : i < gl.c, W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i›
  have hWi_le_cap : W_i.encode.length ≤ gl.wLocCap := ‹W_i.encode.length ≤ gl.wLocCap›
  have hWi_le_tbl : W_i.encode.length ≤ (gl.tblFn i).length := ‹W_i.encode.length ≤ (gl.tblFn i).length›
  have hnp_le_Ri : numParts ≤ R_i.graph.n := by
    have h1 := hLoc.row_n; have h2 : (partsOfPartOf (gl.CG.repPiece ⟨i, hi⟩).n numParts partOf).length = numParts := by simp [partsOfPartOf]
    wr_omega
  have hbt_pre : ∃ hi : i < gl.c,
      W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i ∧
      numParts ≤ R_i.graph.n ∧ partBr.length = numParts ∧
      (∀ idx < numParts, partBr.getD idx 0 < 2 ^ w) ∧
      W_i.encode.length ≤ gl.wLocCap ∧ W_i.encode.length ≤ (gl.tblFn i).length ∧
      SeenBPairsValid gl.G.n seenV0 bPairs0 ∧ ePairs0.length + (gl.tblFn i).length ≤ eCap ∧
      R_i.graph.n + 2 < 2 ^ w ∧ 2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧
      partBrPtr + partBr.length < 2 ^ w ∧ p2Buf + W_i.encode.length < 2 ^ w ∧
      origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
      origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
      seenVPtr + gl.G.n < 2 ^ w ∧ bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w :=
    ⟨hi, hWi_valid, hnp_le_Ri, hpb_len, fun idx hidx => lt_trans (hpb_lt idx hidx) hrNJW,
     hWi_le_cap, hWi_le_tbl, hseen0, heCap, hrINW, h2gW, h2eW, hpbPtrW, by wr_omega,
     hovoW, hovdW, hoeoW, hoedW, hsW, hbpW, hblW, hepW, helW⟩
  sep_step from (gl, i, numParts, partBr, R_i, W_i, seenV0, bPairs0, eCap, ePairs0) -- brTrP
  have hjn_pre : ∃ hi : i < gl.c,
      let fi : Fin gl.c := ⟨i, hi⟩
      W_i.IsValid (gl.CG.origPiece fi) (List.range (gl.CG.ports fi).length) R_i ∧
      (∀ j, j ∈ jnFn i ↔ j < R_J.graph.m ∧ gl.CG.eSup (W_J.joinEdges.getD j 0) = i + 1) ∧
      (jnFn i).Nodup ∧
      numParts ≤ (gl.CG.repPiece fi).n ∧ partOf.length = (gl.CG.repPiece fi).n ∧
      (∀ k < (jnFn i).length,
        let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
        let lu := (jnPairs.getD k (0, 0)).1
        let lv := (jnPairs.getD k (0, 0)).2
        lu < (gl.CG.repPiece fi).n ∧ lv < (gl.CG.repPiece fi).n ∧
        let p1 := partOf.getD lu 0
        let p2 := partOf.getD lv 0
        p1 < numParts ∧ p2 < numParts ∧ p1 ≠ p2 ∧
        ∃ locJ < R_i.graph.m,
          let eR := R_i.graph.edges.getD locJ (0, 0)
          (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)) ∧
      lJoin0.length = R_J.graph.m ∧
      R_i.graph.m + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧ 2 * (jnFn i).length + 2 < 2 ^ w ∧
      jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
      origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
      jnLocPtr + 2 * (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).length < 2 ^ w ∧
      partOfPtr + partOf.length < 2 ^ w ∧ rIBufPtr + R_i.encode.length < 2 ^ w ∧
      p2Buf + W_i.encode.length < 2 ^ w ∧ lJoinPtr + R_J.graph.m < 2 ^ w :=
    ⟨hi, hWi_valid, hjn_iff, hjn_nd, hnp_le, hpo_len, hjnK, hljLen,
     hrIMW, hmaxNW, h2jW, hjoW, hjdW, hoeoW, hoedW, hjlW, hpoPtrW, hrIPtrW, by wr_omega, hljPtrW⟩
  sep_step from (gl, R_J, W_J, jnFn, i, numParts, partOf, R_i, W_i, lJoin0) -- joinsWrapP
  sep_apply (p2_repack_buf hWi_le_cap)
  have hcost_p2 : liftOnePieceP2LookupCost gl R_i i + liftOnePieceP2BrTrCost R_i.graph.n (gl.tblFn i).length +
      liftOnePieceP2JoinsCost (jnFn i).length R_i.graph.m + 100 =
      liftOnePieceP2Cost gl R_i i (jnFn i).length := rfl
  sep_step -- return 0

end MinorDecomp
