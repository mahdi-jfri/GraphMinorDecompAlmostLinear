module

public import MinorDecomp.Folio.LiftAlgoOnePiece
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Used-Piece Lifting Loop (`LiftAlgoUsedLoop`, Lemma 14.2)

Iterates strictly over `usedList` (`usedList.Nodup`), invoking `liftOnePieceProg` once per used
piece (strictly ONE local table lookup per used piece and ZERO reads on unused pieces).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Accumulated state invariant of `liftUsedPiecesLoopProg` after processing `usedList.take k`. -/
def UsedLoopInv (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (jnFn : ℕ → List ℕ) (usedList : List ℕ)
    (_seenV0 : List ℕ) (bPairs0 ePairs0 : List (ℕ × ℕ)) (lJoin0 : List ℕ) (eCap k : ℕ)
    (seenV : List ℕ) (bPairs ePairs : List (ℕ × ℕ)) (lJoin : List ℕ) : Prop :=
  SeenBPairsValid gl.G.n seenV bPairs ∧
  ePairs.length + ((usedList.drop k).map fun i => (gl.tblFn i).length).sum ≤ eCap ∧
  lJoin.length = R_J.graph.m ∧
  ∃ (parts : Fin gl.c → List (List ℕ)) (partBr padPorts : Fin gl.c → List ℕ)
    (R_i : Fin gl.c → ConcreteRow) (W_i : Fin gl.c → RowWitness),
    (∀ fi : Fin gl.c, fi.1 ∈ usedList.take k →
      gl.CG.IsLocalPieceRow X_J R_J W_J fi (parts fi) (partBr fi) (padPorts fi) (R_i fi) ∧
      (W_i fi).IsValid (gl.CG.origPiece fi) (List.range (gl.CG.ports fi).length) (R_i fi)) ∧
    (∀ p ∈ bPairs0, p ∈ bPairs) ∧
    (∀ p ∈ bPairs, p ∈ bPairs0 ∨
      ∃ fi : Fin gl.c, fi.1 ∈ usedList.take k ∧
        ∃ idx < (parts fi).length, ∃ z ∈ (W_i fi).branches.getD idx [],
          p = ((partBr fi).getD idx 0, gl.CG.origVert fi z)) ∧
    (∀ fi : Fin gl.c, fi.1 ∈ usedList.take k →
      ∀ idx < (parts fi).length, ∀ z ∈ (W_i fi).branches.getD idx [],
        gl.CG.origVert fi z ∈ bPairs.map Prod.snd) ∧
    (∀ p, p ∈ ePairs ↔ p ∈ ePairs0 ∨
      ∃ fi : Fin gl.c, fi.1 ∈ usedList.take k ∧
        ∃ idx < (parts fi).length, ∃ e ∈ (W_i fi).branchTrees.getD idx [],
          p = ((partBr fi).getD idx 0, gl.CG.origEdge fi e)) ∧
    (∀ j < R_J.graph.m, (∀ fi : Fin gl.c, fi.1 ∈ usedList.take k → j ∉ jnFn fi.1) →
      lJoin.getD j 0 = lJoin0.getD j 0) ∧
    (∀ j : Fin R_J.graph.m, ∀ fi : Fin gl.c, fi.1 ∈ usedList.take k →
      gl.CG.eSup (W_J.joinEdges.getD j.1 0) = fi.1 + 1 →
      ∃ locJ : Fin (R_i fi).graph.m,
        lJoin.getD j.1 0 = gl.CG.origEdge fi ((W_i fi).joinEdges.getD locJ.1 0) ∧
        let eR := (R_i fi).graph.edge locJ
        eR.1 < (parts fi).length ∧ eR.2 < (parts fi).length ∧
        (((partBr fi).getD eR.1 0 = (R_J.graph.edge j).1 ∧ (partBr fi).getD eR.2 0 = (R_J.graph.edge j).2) ∨
         ((partBr fi).getD eR.1 0 = (R_J.graph.edge j).2 ∧ (partBr fi).getD eR.2 0 = (R_J.graph.edge j).1)))

private lemma usedLoopInv_zero {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {jnFn : ℕ → List ℕ} {usedList : List ℕ}
    {seenV0 : List ℕ} {bPairs0 ePairs0 : List (ℕ × ℕ)} {lJoin0 : List ℕ} {eCap : ℕ}
    (hseen : SeenBPairsValid gl.G.n seenV0 bPairs0)
    (heCap : ePairs0.length + (usedList.map fun i => (gl.tblFn i).length).sum ≤ eCap)
    (hlj : lJoin0.length = R_J.graph.m) :
    UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap 0
      seenV0 bPairs0 ePairs0 lJoin0 := by
  refine ⟨hseen, by simpa using heCap, hlj,
    fun _ => [], fun _ => [], fun _ => [], fun _ => emptyConcreteRow, fun _ => emptyRowWitness,
    fun _ h => by simp at h, fun _ h => h, fun _ h => Or.inl h, fun _ h => by simp at h,
    fun p => by simp, fun _ _ _ => rfl, fun _ _ h => by simp at h⟩

private lemma usedLoopInv_step {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ} {usedList : List ℕ}
    {seenV0 : List ℕ} {bPairs0 ePairs0 : List (ℕ × ℕ)} {lJoin0 : List ℕ} {eCap k : ℕ}
    {seenV : List ℕ} {bPairs ePairs : List (ℕ × ℕ)} {lJoin : List ℕ}
    {seenV1 : List ℕ} {bPairs1 ePairs1 : List (ℕ × ℕ)} {lJoin1 : List ℕ}
    (hSc : ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn)
    (hnd : usedList.Nodup) (hk : k < usedList.length)
    (hinv : UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap k
      seenV bPairs ePairs lJoin)
    (hstep : LiftOnePiecePost gl X_J R_J W_J jnFn (usedList[k]'hk)
      seenV bPairs ePairs lJoin seenV1 bPairs1 ePairs1 lJoin1) :
    UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap (k + 1)
      seenV1 bPairs1 ePairs1 lJoin1 := by
  classical
  wr_set pi := usedList[k]'hk
  obtain ⟨_, heCap_k, _, parts, partBr, padPorts, R_i, W_i,
    hValid_k, hb0_sub, hb_mem, hb_cov, he_iff, hlj_out, hlj_in⟩ := hinv
  obtain ⟨hi, parts_p, partBr_p, padPorts_p, R_p, W_p,
    hLoc_p, hWi_p, hseen1, hb_mono, hb1_mem, hb1_cov, he1_len, he1_iff,
    hlj1_len, hlj1_out, hlj1_in⟩ := hstep
  let fp : Fin gl.c := ⟨pi, hi⟩
  have hpi_not_prev : pi ∉ usedList.take k := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    have hj_lt : j < k := by simp at hj; wr_omega
    have h1 : usedList[j]'(by wr_omega) = usedList[k]'hk :=
      (List.getElem_take (h := hj)).symm.trans hjeq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨k, hk⟩) h1
    simp at this; wr_omega
  have htake_succ : usedList.take (k + 1) = usedList.take k ++ [pi] :=
    List.take_succ_eq_append_getElem hk
  have hdrop_eq : usedList.drop k = pi :: usedList.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  have heCap_next : ePairs1.length + ((usedList.drop (k + 1)).map fun i => (gl.tblFn i).length).sum ≤ eCap := by
    rw [hdrop_eq, List.map_cons, List.sum_cons] at heCap_k; wr_omega
  let parts' := Function.update parts fp parts_p
  let partBr' := Function.update partBr fp partBr_p
  let padPorts' := Function.update padPorts fp padPorts_p
  let R_i' := Function.update R_i fp R_p
  let W_i' := Function.update W_i fp W_p
  have hmem_succ : ∀ x, x ∈ usedList.take (k + 1) ↔ x ∈ usedList.take k ∨ x = pi := by
    intro x; rw [htake_succ, List.mem_append, List.mem_singleton]
  have hne_of_prev : ∀ fi : Fin gl.c, fi.1 ∈ usedList.take k → fi ≠ fp := fun fi hfi hEq =>
    hpi_not_prev (by have hval : fi.1 = pi := congrArg Fin.val hEq; rwa [← hval])
  refine ⟨hseen1, heCap_next, hlj1_len, parts', partBr', padPorts', R_i', W_i', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fi hfi
    rcases (hmem_succ fi.1).mp hfi with hprev | hEq
    · have hne := hne_of_prev fi hprev
      simp only [parts', partBr', padPorts', R_i', W_i', Function.update_of_ne hne]
      exact hValid_k fi hprev
    · have hf : fi = fp := Fin.ext hEq
      subst hf
      simp only [parts', partBr', padPorts', R_i', W_i', Function.update_self]
      exact ⟨hLoc_p, hWi_p⟩
  · intro p hp; exact hb_mono p (hb0_sub p hp)
  · intro p hp
    rcases hb1_mem p hp with hprev | ⟨idx, hidx, z, hz, rfl⟩
    · rcases hb_mem p hprev with h0 | ⟨fi, hfi, idx, hidx, z, hz, rfl⟩
      · exact Or.inl h0
      · have hne := hne_of_prev fi hfi
        exact Or.inr ⟨fi, (hmem_succ fi.1).mpr (Or.inl hfi), idx,
          by simp only [parts', Function.update_of_ne hne]; exact hidx,
          z, by simp only [W_i', Function.update_of_ne hne]; exact hz,
          by simp only [partBr', Function.update_of_ne hne]⟩
    · exact Or.inr ⟨fp, (hmem_succ fp.1).mpr (Or.inr rfl), idx,
        by simp only [parts', Function.update_self]; exact hidx,
        z, by simp only [W_i', Function.update_self]; exact hz,
        by simp only [partBr', Function.update_self]; rfl⟩
  · intro fi hfi idx hidx z hz
    rcases (hmem_succ fi.1).mp hfi with hprev | hEq
    · have hne := hne_of_prev fi hprev
      simp only [parts', W_i', Function.update_of_ne hne] at hidx hz
      obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (hb_cov fi hprev idx hidx z hz)
      exact List.mem_map.mpr ⟨p, hb_mono p hp, hp2⟩
    · have hf : fi = fp := Fin.ext hEq
      subst hf
      simp only [parts', W_i', Function.update_self] at hidx hz
      exact hb1_cov idx hidx z hz
  · intro p; rw [he1_iff, he_iff]
    constructor
    · rintro ((h0 | ⟨fi, hfi, idx, hidx, e, he, rfl⟩) | ⟨idx, hidx, e, he, rfl⟩)
      · exact Or.inl h0
      · have hne := hne_of_prev fi hfi
        exact Or.inr ⟨fi, (hmem_succ fi.1).mpr (Or.inl hfi), idx,
          by simp only [parts', Function.update_of_ne hne]; exact hidx,
          e, by simp only [W_i', Function.update_of_ne hne]; exact he,
          by simp only [partBr', Function.update_of_ne hne]⟩
      · exact Or.inr ⟨fp, (hmem_succ fp.1).mpr (Or.inr rfl), idx,
          by simp only [parts', Function.update_self]; exact hidx,
          e, by simp only [W_i', Function.update_self]; exact he,
          by simp only [partBr', Function.update_self]; rfl⟩
    · rintro (h0 | ⟨fi, hfi, idx, hidx, e, he, rfl⟩)
      · exact Or.inl (Or.inl h0)
      · rcases (hmem_succ fi.1).mp hfi with hprev | hEq
        · have hne := hne_of_prev fi hprev
          simp only [parts', partBr', W_i', Function.update_of_ne hne] at hidx he ⊢
          exact Or.inl (Or.inr ⟨fi, hprev, idx, hidx, e, he, rfl⟩)
        · have hf : fi = fp := Fin.ext hEq
          subst hf
          simp only [parts', partBr', W_i', Function.update_self] at hidx he ⊢
          exact Or.inr ⟨idx, hidx, e, he, rfl⟩
  · intro j hj hnot
    have hnot_p : j ∉ jnFn pi := hnot fp ((hmem_succ fp.1).mpr (Or.inr rfl))
    rw [hlj1_out j hj hnot_p]
    exact hlj_out j hj fun fi hfi => hnot fi ((hmem_succ fi.1).mpr (Or.inl hfi))
  · intro j fi hfi hsup
    rcases (hmem_succ fi.1).mp hfi with hprev | hEq
    · have hne := hne_of_prev fi hprev
      have hnot_p : j.1 ∉ jnFn pi := by
        intro hm; have := ((hSc.jn_mem fp j.1).mp hm).2
        have : fi.1 = pi := by wr_omega
        exact hne (Fin.ext this)
      rw [hlj1_out j.1 j.2 hnot_p]
      dsimp only [parts', partBr', R_i', W_i']
      rw [Function.update_of_ne hne (f := parts), Function.update_of_ne hne (f := partBr),
          Function.update_of_ne hne (f := R_i), Function.update_of_ne hne (f := W_i)]
      exact hlj_in j fi hprev hsup
    · have hf : fi = fp := Fin.ext hEq
      subst hf
      dsimp only [parts', partBr', R_i', W_i']
      rw [Function.update_self (f := parts), Function.update_self (f := partBr),
          Function.update_self (f := R_i), Function.update_self (f := W_i)]
      exact hlj1_in j hsup

wram_def liftUsedPiecesLoopProg (onePieceP : ℕ)
    (usedCnt, usedListPtr, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
     trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
     p1Buf, p2Buf, trCap, jnCap, maxA, maxRepN, wLocCap) {
  k := 0
  while k < usedCnt {
    pi := mem[usedListPtr + k]
    x := onePieceP(pi, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
      trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
      portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
      origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
      seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
      p1Buf, p2Buf, trCap, jnCap, maxA, maxRepN, wLocCap)
    k := k + 1
  }
  return 0
}

def LiftUsedPiecesPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) (usedList : List ℕ) (trCap jnCap eCap : ℕ)
    (seenV0 : List ℕ) (bPairs0 ePairs0 : List (ℕ × ℕ)) (lJoin0 : List ℕ)
    (usedListPtr gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf : ℕ) : Prop :=
  usedList.Nodup ∧ (∀ i ∈ usedList, i < gl.c) ∧
  (∀ v ∈ X_J, v < gl.uList.length) ∧
  R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
  (∀ i ∈ usedList, (trFn i).length ≤ trCap ∧ (jnFn i).length ≤ jnCap) ∧
  SeenBPairsValid gl.G.n seenV0 bPairs0 ∧
  ePairs0.length + (usedList.map fun i => (gl.tblFn i).length).sum ≤ eCap ∧
  lJoin0.length = R_J.graph.m ∧
  (∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w) ∧
  usedListPtr + usedList.length < 2 ^ w ∧ usedList.length + 2 < 2 ^ w ∧
  gBrOfPtr + gl.CG.J.n < 2 ^ w ∧
  jEdgesPtr + (encList W_J.joinEdges).length < 2 ^ w ∧
  eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
  trOffPtr + (gl.c + 1) < 2 ^ w ∧ trDataPtr + start trFn gl.c < 2 ^ w ∧
  jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
  portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
  repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
  origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
  origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
  tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
  seenVPtr + gl.G.n < 2 ^ w ∧ bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
  ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧ lJoinPtr + R_J.graph.m < 2 ^ w ∧
  p1Buf + pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap < 2 ^ w ∧
  p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w ∧
  2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
  gl.CG.J.n + 2 < 2 ^ w ∧ R_J.graph.n + 2 < 2 ^ w ∧
  2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧
  2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w

def liftUsedPiecesLoopSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap,
              seenV0, bPairs0, ePairs0, lJoin0) args =>
    ⨆ (usedListPtr : ℕ) (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ),
    ⌜args = [usedList.length, usedListPtr, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap] ∧
      LiftUsedPiecesPre w gl X_J R_J W_J gBrOf trFn jnFn usedList trCap jnCap eCap
        seenV0 bPairs0 ePairs0 lJoin0
        usedListPtr gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf⌝ *
    Assn.list usedListPtr usedList *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list seenVPtr seenV0 *
    Assn.list bPairsPtr (edgeCells bPairs0) *
    Assn.block (bPairsPtr + 2 * bPairs0.length) (2 * gl.G.n - 2 * bPairs0.length) *
    (bLenCell ↦ bPairs0.length) *
    Assn.list ePairsPtr (edgeCells ePairs0) *
    Assn.block (ePairsPtr + 2 * ePairs0.length) (2 * eCap - 2 * ePairs0.length) *
    (eLenCell ↦ ePairs0.length) *
    Assn.list lJoinPtr lJoin0 *
    Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap) *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap,
               seenV0, bPairs0, ePairs0, lJoin0) args res =>
    ⨆ (usedListPtr : ℕ) (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ)
      (seenV1 : List ℕ) (bPairs1 : List (ℕ × ℕ)) (ePairs1 : List (ℕ × ℕ)) (lJoin1 : List ℕ),
    ⌜args = [usedList.length, usedListPtr, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap] ∧
      res = 0 ∧
      UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap usedList.length
        seenV1 bPairs1 ePairs1 lJoin1⌝ *
    Assn.list usedListPtr usedList *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list seenVPtr seenV1 *
    Assn.list bPairsPtr (edgeCells bPairs1) *
    Assn.block (bPairsPtr + 2 * bPairs1.length) (2 * gl.G.n - 2 * bPairs1.length) *
    (bLenCell ↦ bPairs1.length) *
    Assn.list ePairsPtr (edgeCells ePairs1) *
    Assn.block (ePairsPtr + 2 * ePairs1.length) (2 * eCap - 2 * ePairs1.length) *
    (eLenCell ↦ ePairs1.length) *
    Assn.list lJoinPtr lJoin1 *
    Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap) *
    Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)

def liftUsedPiecesLoopCost (gl : GlueLayout) (trFn jnFn : ℕ → List ℕ) (usedList : List ℕ) : ℕ :=
  (usedList.map fun i => liftOnePieceCostBound gl (trFn i).length (jnFn i).length i + 60).sum + 60

theorem liftUsedPiecesLoop_meets {w : ℕ} {prog : Program} {f onePieceP : ℕ}
    (hp : prog.procs[f]? = some (liftUsedPiecesLoopProg onePieceP))
    (hone : Meets w prog onePieceP ((liftOnePieceSpec w).withCost fun x _ =>
      let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.2.2.2.1
      liftOnePieceCostBound gl (trFn i).length (jnFn i).length i)) :
    Meets w prog f ((liftUsedPiecesLoopSpec w).withCost fun x _ =>
      liftUsedPiecesLoopCost x.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap,
             seenV0, bPairs0, ePairs0, lJoin0⟩ with hpre
  rcases hpre with ⟨hnd, huLt, hXJ_lt, hRJ, hRJ_det, hWJ, hSc, hCaps, hseen0, heCap0, hljLen,
    hEntW, huW, hu2W, hgBrW, hjeW, heluW, helvW, htoW, htdW, hjoW, hjdW, hpoW, hpdW, hrnW, hrpoW,
    hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, hsW, hbpW, hblW, hepW, helW, hljW, hp1W, hp2W,
    h2nnW, hjnW, hrNJW, h2gW, h2eW, h2trW, h2jnW, hwCapW⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) =>
      let k := st.1; let pi_ := st.2.1; let x_ := st.2.2.1
      let seenV := st.2.2.2.1; let bPairs := st.2.2.2.2.1
      let ePairs := st.2.2.2.2.2.1; let lJoin := st.2.2.2.2.2.2
      ⟨[usedList.length, usedListPtr, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        k, pi_, x_],
       k ≤ usedList.length ∧
         UsedLoopInv gl X_J R_J W_J jnFn usedList seenV0 bPairs0 ePairs0 lJoin0 eCap k
           seenV bPairs ePairs lJoin,
       ((usedList.drop k).map fun i => liftOnePieceCostBound gl (trFn i).length (jnFn i).length i + 60).sum + 25,
       [Assn.list usedListPtr usedList, Assn.list gBrOfPtr gBrOf,
        Assn.list jEdgesPtr (encList W_J.joinEdges),
        Assn.list eLocUPtr gl.eLocU, Assn.list eLocVPtr gl.eLocV,
        Assn.adj trOffPtr trDataPtr gl.c trFn, Assn.adj jnOffPtr jnDataPtr gl.c jnFn,
        Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn,
        Assn.list repNPtr gl.repN, Assn.list repPrivOffPtr gl.repPrivOff,
        Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn,
        Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn,
        Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn,
        Assn.list seenVPtr seenV,
        Assn.list bPairsPtr (edgeCells bPairs),
        Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gl.G.n - 2 * bPairs.length),
        bLenCell ↦ bPairs.length,
        Assn.list ePairsPtr (edgeCells ePairs),
        Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length),
        eLenCell ↦ ePairs.length,
        Assn.list lJoinPtr lJoin,
        Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap),
        Assn.block p2Buf (pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap)]⟩)
    (fun st => usedList.length - st.1)
    from (0, 0, 0, seenV0, bPairs0, ePairs0, lJoin0)
    with ⟨k, pi_, x_, seenV, bPairs, ePairs, lJoin⟩
  · have hk_lt : k < usedList.length := by wr_omega
    wr_set pIdx := usedList[k]'hk_lt
    have hpi_mem : pIdx ∈ usedList := List.getElem_mem hk_lt
    have hpi_lt : pIdx < gl.c := huLt pIdx hpi_mem
    have hdrop_eq : usedList.drop k = pIdx :: usedList.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    have hinv_k := hinv_1
    have heCap_pi : ePairs.length + (gl.tblFn pIdx).length ≤ eCap := by
      have := hinv_k.2.1; rw [hdrop_eq, List.map_cons, List.sum_cons] at this; wr_omega
    have hone_pre : LiftOnePiecePre w gl X_J R_J W_J gBrOf trFn jnFn trCap jnCap eCap pIdx
        seenV bPairs ePairs lJoin
        gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf :=
      ⟨hpi_lt, hXJ_lt, hRJ, hRJ_det, hWJ, hSc, (hCaps pIdx hpi_mem).1, (hCaps pIdx hpi_mem).2,
       hinv_k.1, heCap_pi, hinv_k.2.2.1, (hEntW ⟨pIdx, hpi_lt⟩).1, (hEntW ⟨pIdx, hpi_lt⟩).2,
       hgBrW, hjeW, heluW, helvW, htoW, htdW, hjoW, hjdW, hpoW, hpdW, hrnW, hrpoW,
       hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, hsW, hbpW, hblW, hepW, helW, hljW, hp1W, hp2W,
       h2nnW, hjnW, hrNJW, h2gW, h2eW, h2trW, h2jnW, hwCapW⟩
    sep_step -- pi := mem[usedListPtr + k]
    sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, eCap, pIdx,
                   seenV, bPairs, ePairs, lJoin) -- x := onePieceP(...)
    have hinv_next := usedLoopInv_step hSc hnd hk_lt hinv_k ‹LiftOnePiecePost gl X_J R_J W_J jnFn pIdx _ _ _ _ _ _ _ _›
    have hsum_step :
        ((usedList.drop k).map fun i => liftOnePieceCostBound gl (trFn i).length (jnFn i).length i + 60).sum =
        (liftOnePieceCostBound gl (trFn pIdx).length (jnFn pIdx).length pIdx + 60) +
        ((usedList.drop (k + 1)).map fun i => liftOnePieceCostBound gl (trFn i).length (jnFn i).length i + 60).sum := by
      rw [hdrop_eq, List.map_cons, List.sum_cons]
    sep_step -- k := k + 1
  · have hkeq : k = usedList.length := by wr_omega
    subst hkeq
    sep_step -- return 0
  · unfold liftUsedPiecesLoopCost; simp only [List.drop_zero]; push_cast; wr_omega
  · exact usedLoopInv_zero hseen0 heCap0 hljLen

end MinorDecomp
