module

public import MinorDecomp.Folio.LiftAlgoPiece
public import MinorDecomp.Folio.LiftAlgoPieceP2
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Single-Piece Lifting (`LiftAlgoOnePiece`, Lemma 14.2)

Combines Phase 1 (`liftOnePieceP1Prog`) and Phase 2 (`liftOnePieceP2Prog`) into
`liftOnePieceProg` / `liftOnePiece_meets`: executes Phase 1 + Phase 2 for ONE used piece `i`,
making **strictly ONE** local table lookup on piece `i`'s folio table, updating `seenV`, `bPairs`,
`ePairs`, and `lJoin`, and repacking `p1Buf` and `p2Buf`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure cost monotonicity and buffer repacking -/

/-- Dummy `ConcreteRow` with `graph.n = maxRepN` and `graph.m = maxRepN * maxRepN`,
used to bound `tableLookupCost` independently of `R_i`. -/
def maxLocalRow (maxRepN : ℕ) : ConcreteRow where
  graph := ⟨maxRepN, List.replicate (maxRepN * maxRepN) (0, 0)⟩
  labels := []

private lemma foldl_max_mono {α : Type*} (f : α → ℕ) (xs : List α) {a b : ℕ} (hab : a ≤ b) :
    xs.foldl (fun acc x => max acc (f x)) a ≤ xs.foldl (fun acc x => max acc (f x)) b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x t ih => exact ih (max_le_max_right (f x) hab)

theorem tableLookupCost_mono {a : ℕ} {R₁ R₂ : ConcreteRow} {entries : List (ConcreteRow × RowWitness)}
    (hn : R₁.graph.n ≤ R₂.graph.n) (hm : R₁.graph.m ≤ R₂.graph.m) :
    tableLookupCost a R₁ entries ≤ tableLookupCost a R₂ entries := by
  unfold tableLookupCost tableLookupMaxPer
  dsimp only
  wr_set n1 := entries.foldl (fun acc e => max acc e.1.graph.n) R₁.graph.n
  wr_set n2 := entries.foldl (fun acc e => max acc e.1.graph.n) R₂.graph.n
  wr_set m1 := entries.foldl (fun acc e => max acc e.1.graph.m) R₁.graph.m
  wr_set m2 := entries.foldl (fun acc e => max acc e.1.graph.m) R₂.graph.m
  have hn12 : n1 ≤ n2 := foldl_max_mono (fun e : ConcreteRow × RowWitness => e.1.graph.n) entries hn
  have hm12 : m1 ≤ m2 := foldl_max_mono (fun e : ConcreteRow × RowWitness => e.1.graph.m) entries hm
  have hsq : n1 * n1 ≤ n2 * n2 := Nat.mul_le_mul hn12 hn12
  have hpow : R₁.graph.n ^ R₁.graph.n ≤ R₂.graph.n ^ R₂.graph.n := by
    rcases Nat.eq_zero_or_pos R₂.graph.n with h0 | hpos
    · have : R₁.graph.n = 0 := by wr_omega
      rw [this, h0]
    · exact le_trans (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_right hpos hn)
  have hisop : isRowIsoPermCost a R₁.graph.n ≤ isRowIsoPermCost a R₂.graph.n := by
    unfold isRowIsoPermCost; have := Nat.mul_le_mul hn hn; wr_omega
  have hod : gfOdomNextCost R₁.graph.n ≤ gfOdomNextCost R₂.graph.n := by unfold gfOdomNextCost; wr_omega
  have hpowM : R₁.graph.n ^ R₁.graph.n * (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 50) ≤
      R₂.graph.n ^ R₂.graph.n * (isRowIsoPermCost a R₂.graph.n + gfOdomNextCost R₂.graph.n + 50) :=
    Nat.mul_le_mul hpow (by wr_omega)
  have hsk : rmSkipEncListsCost n1 ≤ rmSkipEncListsCost n2 := by unfold rmSkipEncListsCost; wr_omega
  have hix : indexEncListsCost R₁.graph.n ≤ indexEncListsCost R₂.graph.n := by unfold indexEncListsCost; wr_omega
  have hrmM : R₁.graph.m * (80 * m1 + 90) ≤ R₂.graph.m * (80 * m2 + 90) :=
    Nat.mul_le_mul hm (by wr_omega)
  have hper :
      (20 * (n1 * n1) + 80 * m1 + 100) * 2 +
      (20 * a + 50 * (n1 + a + 2) + 60 * n1 + 100) * 2 +
      20 * R₁.graph.n + R₁.graph.n ^ R₁.graph.n * (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 50) +
      3 * rmSkipEncListsCost n1 +
      2 * indexEncListsCost R₁.graph.n + 50 * entries.foldl (fun acc e => max acc e.2.encode.length) 0 +
      120 * R₁.graph.n + R₁.graph.m * (80 * m1 + 90) + 1500 ≤
      (20 * (n2 * n2) + 80 * m2 + 100) * 2 +
      (20 * a + 50 * (n2 + a + 2) + 60 * n2 + 100) * 2 +
      20 * R₂.graph.n + R₂.graph.n ^ R₂.graph.n * (isRowIsoPermCost a R₂.graph.n + gfOdomNextCost R₂.graph.n + 50) +
      3 * rmSkipEncListsCost n2 +
      2 * indexEncListsCost R₂.graph.n + 50 * entries.foldl (fun acc e => max acc e.2.encode.length) 0 +
      120 * R₂.graph.n + R₂.graph.m * (80 * m2 + 90) + 1500 := by
    generalize n1 * n1 = s1 at hsq ⊢
    generalize n2 * n2 = s2 at hsq ⊢
    generalize R₁.graph.n ^ R₁.graph.n * (isRowIsoPermCost a R₁.graph.n + gfOdomNextCost R₁.graph.n + 50) = p1 at hpowM ⊢
    generalize R₂.graph.n ^ R₂.graph.n * (isRowIsoPermCost a R₂.graph.n + gfOdomNextCost R₂.graph.n + 50) = p2 at hpowM ⊢
    generalize rmSkipEncListsCost n1 = k1 at hsk ⊢
    generalize rmSkipEncListsCost n2 = k2 at hsk ⊢
    generalize indexEncListsCost R₁.graph.n = ix1 at hix ⊢
    generalize indexEncListsCost R₂.graph.n = ix2 at hix ⊢
    generalize R₁.graph.m * (80 * m1 + 90) = rm1 at hrmM ⊢
    generalize R₂.graph.m * (80 * m2 + 90) = rm2 at hrmM ⊢
    wr_omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left entries.length hper) 200

/-- Per-used-piece cost bound independent of `R_i`, strictly linear in `trLen + jnLen + (gl.tblFn i).length`
at fixed `(gl.maxA, gl.maxRepN)`. -/
def liftOnePieceCostBound (gl : GlueLayout) (trLen jnLen i : ℕ) : ℕ :=
  liftOnePieceP1Cost (gl.portsFn i).length (gl.repN.getD i 0) trLen jnLen +
  liftOnePieceP2LookupCost gl (maxLocalRow gl.maxRepN) i +
  liftOnePieceP2BrTrCost gl.maxRepN (gl.tblFn i).length +
  liftOnePieceP2JoinsCost jnLen (gl.maxRepN * gl.maxRepN) + 250

private lemma localRow_m_le_sq {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a) :
    R.graph.m ≤ R.graph.n * R.graph.n := by
  have hcard_e : R.graph.edges.length = (R.graph.edges.map fun e => s(e.1, e.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hR.1.2.2, List.length_map]
  have hsub : (R.graph.edges.map fun e => s(e.1, e.2)).toFinset ⊆
      (Finset.range R.graph.n ×ˢ Finset.range R.graph.n).image fun p => s(p.1, p.2) := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have hlt := hR.1.1 e he
    exact Finset.mem_image.mpr ⟨e, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩, rfl⟩
  have hc := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  simp only [Finset.card_product, Finset.card_range] at hc
  change R.graph.edges.length ≤ _; wr_omega

theorem liftOnePiece_cost_le {gl : GlueLayout} {i trLen jnLen : ℕ} {R_i : ConcreteRow}
    (hRN : R_i.graph.n ≤ gl.maxRepN) (hRM : R_i.graph.m ≤ gl.maxRepN * gl.maxRepN) :
    liftOnePieceP1Cost (gl.portsFn i).length (gl.repN.getD i 0) trLen jnLen +
      liftOnePieceP2Cost gl R_i i jnLen + 120 ≤
    liftOnePieceCostBound gl trLen jnLen i := by
  unfold liftOnePieceCostBound liftOnePieceP2Cost
  have hlk : liftOnePieceP2LookupCost gl R_i i ≤ liftOnePieceP2LookupCost gl (maxLocalRow gl.maxRepN) i := by
    unfold liftOnePieceP2LookupCost
    split_ifs with hi
    · have hmn : (maxLocalRow gl.maxRepN).graph.n = gl.maxRepN := rfl
      have hmm : (maxLocalRow gl.maxRepN).graph.m = gl.maxRepN * gl.maxRepN := by simp [maxLocalRow, Graph.m]
      exact Nat.add_le_add_right (tableLookupCost_mono (by wr_omega) (by wr_omega)) 120
    · exact le_rfl
  have hbt : liftOnePieceP2BrTrCost R_i.graph.n (gl.tblFn i).length ≤
      liftOnePieceP2BrTrCost gl.maxRepN (gl.tblFn i).length := by
    unfold liftOnePieceP2BrTrCost rmSkipEncListsCost; wr_omega
  have hjn : liftOnePieceP2JoinsCost jnLen R_i.graph.m ≤
      liftOnePieceP2JoinsCost jnLen (gl.maxRepN * gl.maxRepN) := by
    unfold liftOnePieceP2JoinsCost applyLocalJoinsCost findEdgeIdxCost
    have := Nat.mul_le_mul_left jnLen (show 50 * R_i.graph.m + 40 + 70 ≤ 50 * (gl.maxRepN * gl.maxRepN) + 40 + 70 by wr_omega)
    wr_omega
  wr_omega

private lemma p1_repack_all {maxA maxRepN trCap jnCap p1Buf : ℕ}
    {jnPairs : List (ℕ × ℕ)} {partOf partBr : List ℕ} {R_i : ConcreteRow}
    (hjn_le : jnPairs.length ≤ jnCap) (hpo_le : partOf.length ≤ maxRepN)
    (hpb_le : partBr.length ≤ maxRepN) (hri_le : R_i.encode.length ≤ extractLocalRowOutCap maxA maxRepN) :
    let jnLocPtr := p1Buf + maxRepN + 2 * trCap
    let partOfPtr := jnLocPtr + 2 * jnCap
    let partBrPtr := partOfPtr + maxRepN
    let rIBufPtr := partBrPtr + maxRepN + maxA
    let rICap := extractLocalRowOutCap maxA maxRepN
    Assn.block p1Buf (maxRepN + 2 * trCap) *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (jnLocPtr + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) *
    Assn.list partOfPtr partOf *
    Assn.block (partOfPtr + partOf.length) (maxRepN - partOf.length) *
    Assn.list partBrPtr partBr *
    Assn.block (partBrPtr + partBr.length) (maxRepN - partBr.length) *
    Assn.block (partBrPtr + maxRepN) maxA *
    Assn.list rIBufPtr R_i.encode *
    Assn.block (rIBufPtr + R_i.encode.length) (rICap - R_i.encode.length) *
    Assn.block (rIBufPtr + rICap) (extractLocalRowScratch maxRepN) ≤
    Assn.block p1Buf (pieceP1BufSize maxA maxRepN trCap jnCap) := by
  dsimp only
  have hfm : (jnPairs.flatMap fun e => [e.1, e.2]).length = 2 * jnPairs.length := by
    induction jnPairs with | nil => simp | cons _ t ih => simp; wr_omega
  have h1 : Assn.list (p1Buf + maxRepN + 2 * trCap) (jnPairs.flatMap fun e => [e.1, e.2]) *
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) ≤
      Assn.block (p1Buf + maxRepN + 2 * trCap) (2 * jnCap) := by
    calc _ ≤ Assn.block (p1Buf + maxRepN + 2 * trCap) (2 * jnPairs.length) *
              Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hfm) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)]
  have h2 : Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap) partOf *
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + partOf.length) (maxRepN - partOf.length) ≤
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap) maxRepN := by
    calc _ ≤ Assn.block _ partOf.length * Assn.block _ (maxRepN - partOf.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' hpo_le]
  have h3 : Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN) partBr *
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + partBr.length) (maxRepN - partBr.length) ≤
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN) maxRepN := by
    calc _ ≤ Assn.block _ partBr.length * Assn.block _ (maxRepN - partBr.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' hpb_le]
  have h4 : Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA) R_i.encode *
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA + R_i.encode.length)
        (extractLocalRowOutCap maxA maxRepN - R_i.encode.length) ≤
      Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA)
        (extractLocalRowOutCap maxA maxRepN) := by
    calc _ ≤ Assn.block _ R_i.encode.length * Assn.block _ (extractLocalRowOutCap maxA maxRepN - R_i.encode.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' hri_le]
  calc _ = Assn.block p1Buf (maxRepN + 2 * trCap) *
          (Assn.list (p1Buf + maxRepN + 2 * trCap) (jnPairs.flatMap fun e => [e.1, e.2]) *
            Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length)) *
          (Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap) partOf *
            Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + partOf.length) (maxRepN - partOf.length)) *
          (Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN) partBr *
            Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + partBr.length) (maxRepN - partBr.length)) *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN) maxA *
          (Assn.list (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA) R_i.encode *
            Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA + R_i.encode.length)
              (extractLocalRowOutCap maxA maxRepN - R_i.encode.length)) *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA + extractLocalRowOutCap maxA maxRepN)
            (extractLocalRowScratch maxRepN) := by simp only [mul_assoc]
    _ ≤ Assn.block p1Buf (maxRepN + 2 * trCap) *
          Assn.block (p1Buf + maxRepN + 2 * trCap) (2 * jnCap) *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap) maxRepN *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN) maxRepN *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN) maxA *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA)
            (extractLocalRowOutCap maxA maxRepN) *
          Assn.block (p1Buf + maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA + extractLocalRowOutCap maxA maxRepN)
            (extractLocalRowScratch maxRepN) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) h3) le_rfl) h4) le_rfl
    _ = Assn.block p1Buf (pieceP1BufSize maxA maxRepN trCap jnCap) := by
        rw [Assn.block_add p1Buf maxRepN (2 * trCap)]
        unfold pieceP1BufSize
        simp only [Assn.block_add, ← Nat.add_assoc]

/-! ## Section 2: `liftOnePieceProg` (Phase 1 + Phase 2 for ONE used piece `i`) -/

wram_def liftOnePieceProg (p1P p2P : ℕ)
    (i, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
     trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
     p1Buf, p2Buf, trCap, jnCap, maxA, maxRepN, wLocCap) {
  numParts := p1P(i, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
    trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
    portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
    p1Buf, trCap, jnCap, maxA, maxRepN)
  jnLocPtr := p1Buf + maxRepN + trCap + trCap
  partOfPtr := jnLocPtr + jnCap + jnCap
  partBrPtr := partOfPtr + maxRepN
  rIBufPtr := partBrPtr + maxRepN + maxA
  x := p2P(i, numParts, jnOffPtr, jnDataPtr, portsOffPtr,
    origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
    jnLocPtr, partOfPtr, partBrPtr, rIBufPtr,
    seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr, p2Buf, wLocCap)
  return 0
}

def LiftOnePiecePre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) (trCap jnCap eCap i : ℕ)
    (seenV0 : List ℕ) (bPairs0 ePairs0 : List (ℕ × ℕ)) (lJoin0 : List ℕ)
    (gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf : ℕ) : Prop :=
  ∃ hi : i < gl.c,
    let fi : Fin gl.c := ⟨i, hi⟩
    (∀ v ∈ X_J, v < gl.uList.length) ∧
    R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
    ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
    (trFn i).length ≤ trCap ∧ (jnFn i).length ≤ jnCap ∧
    SeenBPairsValid gl.G.n seenV0 bPairs0 ∧
    ePairs0.length + (gl.tblFn i).length ≤ eCap ∧
    lJoin0.length = R_J.graph.m ∧
    (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w ∧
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

/-- Pure result of lifting one piece `i`: witnesses `(parts, partBr, padPorts, R_i, W_i)` and
the exact updates to `(seenV, bPairs, ePairs, lJoin)`. -/
def LiftOnePiecePost (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (jnFn : ℕ → List ℕ) (i : ℕ)
    (_seenV0 : List ℕ) (bPairs0 ePairs0 : List (ℕ × ℕ)) (lJoin0 : List ℕ)
    (seenV1 : List ℕ) (bPairs1 ePairs1 : List (ℕ × ℕ)) (lJoin1 : List ℕ) : Prop :=
  ∃ (hi : i < gl.c) (parts : List (List ℕ)) (partBr padPorts : List ℕ) (R_i : ConcreteRow) (W_i : RowWitness),
    let fi : Fin gl.c := ⟨i, hi⟩
    gl.CG.IsLocalPieceRow X_J R_J W_J fi parts partBr padPorts R_i ∧
    W_i.IsValid (gl.CG.origPiece fi) (List.range (gl.CG.ports fi).length) R_i ∧
    SeenBPairsValid gl.G.n seenV1 bPairs1 ∧
    (∀ p ∈ bPairs0, p ∈ bPairs1) ∧
    (∀ p ∈ bPairs1, p ∈ bPairs0 ∨
      ∃ idx < parts.length, ∃ z ∈ W_i.branches.getD idx [], p = (partBr.getD idx 0, gl.CG.origVert fi z)) ∧
    (∀ idx < parts.length, ∀ z ∈ W_i.branches.getD idx [], gl.CG.origVert fi z ∈ bPairs1.map Prod.snd) ∧
    ePairs1.length ≤ ePairs0.length + (gl.tblFn i).length ∧
    (∀ p, p ∈ ePairs1 ↔ p ∈ ePairs0 ∨
      ∃ idx < parts.length, ∃ e ∈ W_i.branchTrees.getD idx [], p = (partBr.getD idx 0, gl.CG.origEdge fi e)) ∧
    lJoin1.length = R_J.graph.m ∧
    (∀ j < R_J.graph.m, j ∉ jnFn i → lJoin1.getD j 0 = lJoin0.getD j 0) ∧
    (∀ j : Fin R_J.graph.m, gl.CG.eSup (W_J.joinEdges.getD j.1 0) = i + 1 →
      ∃ locJ : Fin R_i.graph.m,
        lJoin1.getD j.1 0 = gl.CG.origEdge fi (W_i.joinEdges.getD locJ.1 0) ∧
        let eR := R_i.graph.edge locJ
        eR.1 < parts.length ∧ eR.2 < parts.length ∧
        (((partBr.getD eR.1 0 = (R_J.graph.edge j).1 ∧ partBr.getD eR.2 0 = (R_J.graph.edge j).2) ∨
          (partBr.getD eR.1 0 = (R_J.graph.edge j).2 ∧ partBr.getD eR.2 0 = (R_J.graph.edge j).1))))

def liftOnePieceSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, eCap, i,
              seenV0, bPairs0, ePairs0, lJoin0) args =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ),
    ⌜args = [i, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap] ∧
      LiftOnePiecePre w gl X_J R_J W_J gBrOf trFn jnFn trCap jnCap eCap i
        seenV0 bPairs0 ePairs0 lJoin0
        gBrOfPtr jEdgesPtr eLocUPtr eLocVPtr trOffPtr trDataPtr jnOffPtr jnDataPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        seenVPtr bPairsPtr bLenCell ePairsPtr eLenCell lJoinPtr p1Buf p2Buf⌝ *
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
  post := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, eCap, i,
               seenV0, bPairs0, ePairs0, lJoin0) args res =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ)
      (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (lJoinPtr : ℕ) (p1Buf : ℕ) (p2Buf : ℕ)
      (seenV1 : List ℕ) (bPairs1 : List (ℕ × ℕ)) (ePairs1 : List (ℕ × ℕ)) (lJoin1 : List ℕ),
    ⌜args = [i, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        seenVPtr, bPairsPtr, bLenCell, ePairsPtr, eLenCell, lJoinPtr,
        p1Buf, p2Buf, trCap, jnCap, gl.maxA, gl.maxRepN, gl.wLocCap] ∧
      res = 0 ∧
      LiftOnePiecePost gl X_J R_J W_J jnFn i seenV0 bPairs0 ePairs0 lJoin0 seenV1 bPairs1 ePairs1 lJoin1⌝ *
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

/-- Pure bridge from `liftOnePieceP1` + `liftOnePieceP2` outputs to `LiftOnePiecePost`. -/
private lemma liftOnePiece_build_post {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow}
    {W_J : RowWitness} {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ} {i numParts : ℕ}
    {partOf partBr padPorts : List ℕ} {R_i : ConcreteRow} {W_i : RowWitness}
    {seenV0 : List ℕ} {bPairs0 ePairs0 : List (ℕ × ℕ)} {lJoin0 lJoin1 : List ℕ}
    (hi : i < gl.c)
    (hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    (hSc : ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn)
    (hnp_le : numParts ≤ (gl.CG.repPiece ⟨i, hi⟩).n)
    (hpo_len : partOf.length = (gl.CG.repPiece ⟨i, hi⟩).n)
    (hpb_len : partBr.length = numParts)
    (hEx : LocalRowExtraction (gl.CG.ports ⟨i, hi⟩).length (gl.CG.repPiece ⟨i, hi⟩).n R_J.graph.n
      (localBrOfList (gl.CG.ports ⟨i, hi⟩) gBrOf (gl.repPrivOff.getD i 0) (gl.CG.repPiece ⟨i, hi⟩).n)
      (localEdgePairsOf gl.eLocU gl.eLocV (trFn i))
      (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i))
      numParts partOf partBr padPorts R_i)
    (hLoc : gl.CG.IsLocalPieceRow X_J R_J W_J ⟨i, hi⟩
      (partsOfPartOf (gl.CG.repPiece ⟨i, hi⟩).n numParts partOf) partBr padPorts R_i)
    (hWi : W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i)
    (hWi_le_tbl : W_i.encode.length ≤ (gl.tblFn i).length)
    (hseen0 : SeenBPairsValid gl.G.n seenV0 bPairs0)
    (hlj0_len : lJoin0.length = R_J.graph.m)
    (hlj1_len : lJoin1.length = lJoin0.length)
    (hlj1_out : ∀ j < lJoin0.length, j ∉ jnFn i → lJoin1.getD j 0 = lJoin0.getD j 0)
    (hlj1_in : ∀ k < (jnFn i).length,
      let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
      let j := (jnFn i).getD k 0
      let p1 := partOf.getD (jnPairs.getD k (0, 0)).1 0
      let p2 := partOf.getD (jnPairs.getD k (0, 0)).2 0
      ∃ locJ < R_i.graph.m,
        lJoin1.getD j 0 = (gl.origEFn i).getD (W_i.joinEdges.getD locJ 0) 0 ∧
        let eR := R_i.graph.edges.getD locJ (0, 0)
        (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)) :
    LiftOnePiecePost gl X_J R_J W_J jnFn i seenV0 bPairs0 ePairs0 lJoin0
      (applyBranchesFold partBr (gl.origVFn i) W_i.branches numParts (seenV0, bPairs0)).1
      (applyBranchesFold partBr (gl.origVFn i) W_i.branches numParts (seenV0, bPairs0)).2
      (applyTreesFold partBr (gl.origEFn i) W_i.branchTrees numParts ePairs0)
      lJoin1 := by
  let fi : Fin gl.c := ⟨i, hi⟩
  wr_set parts := partsOfPartOf (gl.CG.repPiece fi).n numParts partOf
  have hparts_len : parts.length = numParts := by simp [parts, partsOfPartOf]
  have hnp_le_Ri : numParts ≤ R_i.graph.n := by have := hLoc.row_n; wr_omega
  have horigVFn_i : gl.origVFn i = (List.range (gl.CG.origPiece fi).n).map (gl.CG.origVert fi) := by
    simp [GlueLayout.origVFn, hi, fi]
  have horigEFn_i : gl.origEFn i = (List.range (gl.CG.origPiece fi).m).map (gl.CG.origEdge fi) := by
    simp [GlueLayout.origEFn, hi, fi]
  have hov_br : ∀ idx < W_i.branches.length, ∀ z ∈ W_i.branches.getD idx [],
      z < (gl.origVFn i).length ∧ (gl.origVFn i).getD z 0 < gl.G.n := by
    intro idx hidx z hz
    have hz_lt : z < (gl.CG.origPiece fi).n :=
      (hWi.2.2.2.1 idx (by rw [← hWi.1]; exact hidx)).2.1 z (List.mem_toFinset.mpr hz)
    refine ⟨by rw [horigVFn_i, List.length_map, List.length_range]; exact hz_lt, ?_⟩
    rw [horigVFn_i, List.getD_eq_getElem _ _ (by simp [hz_lt]), List.getElem_map, List.getElem_range]
    exact gl.CG.origVert_lt fi z hz_lt
  have hov_eq : ∀ idx < W_i.branches.length, ∀ z ∈ W_i.branches.getD idx [],
      (gl.origVFn i).getD z 0 = gl.CG.origVert fi z := by
    intro idx hidx z hz
    have hz_lt : z < (gl.CG.origPiece fi).n :=
      (hWi.2.2.2.1 idx (by rw [← hWi.1]; exact hidx)).2.1 z (List.mem_toFinset.mpr hz)
    rw [horigVFn_i, List.getD_eq_getElem _ _ (by simp [hz_lt]), List.getElem_map, List.getElem_range]
  have hoe_eq : ∀ idx < W_i.branchTrees.length, ∀ e ∈ W_i.branchTrees.getD idx [],
      (gl.origEFn i).getD e 0 = gl.CG.origEdge fi e := by
    intro idx hidx e he
    have he_lt : e < (gl.CG.origPiece fi).m :=
      ((hWi.2.2.2.1 idx (by rw [← hWi.2.1]; exact hidx)).2.2.2.2.1 e he).1
    rw [horigEFn_i, List.getD_eq_getElem _ _ (by simp [he_lt]), List.getElem_map, List.getElem_range]
  obtain ⟨hb1, hb2, hb3, hb4⟩ :=
    applyBranchesFold_preserves (partBr := partBr) hov_br hseen0 numParts (by rw [hWi.1]; exact hnp_le_Ri)
  obtain ⟨he1, he2⟩ := applyTreesFold_spec partBr (gl.origEFn i) W_i.branchTrees ePairs0 numParts
  have he_len_le : ((W_i.branchTrees.take numParts).map List.length).sum ≤ (gl.tblFn i).length := by
    have h1 : ((W_i.branchTrees.take numParts).map List.length).sum ≤ (W_i.branchTrees.map List.length).sum := by
      conv_rhs => rw [← List.take_append_drop numParts W_i.branchTrees, List.map_append, List.sum_append]
      wr_omega
    have h2 : (W_i.branchTrees.map List.length).sum ≤ (encLists W_i.branchTrees).length := by
      unfold encLists; rw [List.length_cons]
      have hfm : ∀ ls : List (List ℕ), (ls.map List.length).sum ≤ (ls.flatMap encList).length := fun ls => by
        induction ls with | nil => simp | cons l t ih => simp [encList]; wr_omega
      have := hfm W_i.branchTrees; wr_omega
    have h3 : (encLists W_i.branchTrees).length ≤ W_i.encode.length := by simp [RowWitness.encode]; wr_omega
    wr_omega
  refine ⟨hi, parts, partBr, padPorts, R_i, W_i, hLoc, hWi, hb1, hb2, ?_, ?_, by wr_omega, ?_, by wr_omega,
    fun j hj hnot => hlj1_out j (by wr_omega) hnot, ?_⟩
  · intro p hp
    rcases hb3 p hp with h0 | ⟨idx, hidx, z, hz, rfl⟩
    · exact Or.inl h0
    · exact Or.inr ⟨idx, by wr_omega, z, hz, by rw [hov_eq idx (by rw [hWi.1]; wr_omega) z hz]⟩
  · intro idx hidx z hz
    have h1 := hb4 idx (by wr_omega) z hz
    rwa [hov_eq idx (by rw [hWi.1]; wr_omega) z hz] at h1
  · intro p; rw [he2]
    constructor
    · rintro (h0 | ⟨idx, hidx, e, he, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨idx, by wr_omega, e, he, by rw [hoe_eq idx (by rw [hWi.2.1]; wr_omega) e he]⟩
    · rintro (h0 | ⟨idx, hidx, e, he, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨idx, by wr_omega, e, he, by rw [hoe_eq idx (by rw [hWi.2.1]; wr_omega) e he]⟩
  · intro j hsup
    have hj_mem : j.1 ∈ jnFn i := (hSc.jn_mem fi j.1).mpr ⟨j.2, hsup⟩
    obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hj_mem
    obtain ⟨locJ, hlocJ_lt, hlj_eq, heR_match⟩ := hlj1_in k hk
    have hjk : (jnFn i).getD k 0 = j.1 := by rw [List.getD_eq_getElem _ _ hk, hkj]
    rw [hjk] at hlj_eq
    have hlocE_lt : W_i.joinEdges.getD locJ 0 < (gl.CG.origPiece fi).m := (hWi.2.2.2.2.2 ⟨locJ, hlocJ_lt⟩).1
    have hoe_j : (gl.origEFn i).getD (W_i.joinEdges.getD locJ 0) 0 = gl.CG.origEdge fi (W_i.joinEdges.getD locJ 0) := by
      rw [horigEFn_i, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hlocE_lt),
          List.getElem_map, List.getElem_range]
    rw [hoe_j] at hlj_eq
    wr_set jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    wr_set lu := (jnPairs.getD k (0, 0)).1
    wr_set lv := (jnPairs.getD k (0, 0)).2
    have hjn_len : jnPairs.length = (jnFn i).length := by simp [jnPairs, localJoinEdgePairsOf]
    have hjn_get : jnPairs.getD k (0, 0) =
        (gl.eLocU.getD (W_J.joinEdges.getD j.1 0) 0, gl.eLocV.getD (W_J.joinEdges.getD j.1 0) 0) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [jnPairs, localJoinEdgePairsOf, List.getElem_map, ← List.getD_eq_getElem _ 0 hk, hjk]
    have hlu_eq : lu = gl.eLocU.getD (W_J.joinEdges.getD j.1 0) 0 := by dsimp only [lu]; rw [hjn_get]
    have hlv_eq : lv = gl.eLocV.getD (W_J.joinEdges.getD j.1 0) 0 := by dsimp only [lv]; rw [hjn_get]
    obtain ⟨hjm, x, hx, y, hy, hjoin⟩ := hWJ.2.2.2.2.2 j
    obtain ⟨hlu_lt, hlv_lt, hedge_J, _⟩ := gl.eLoc_spec (W_J.joinEdges.getD j.1 0) hjm fi hsup
    rw [← hlu_eq] at hlu_lt hedge_J
    rw [← hlv_eq] at hlv_lt hedge_J
    have hbr_loc_eq : ∀ w < (gl.CG.repPiece fi).n,
        (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD i 0) (gl.CG.repPiece fi).n).getD w R_J.graph.n =
        gBrOf.getD (gl.CG.repEmb fi w) 0 := by
      intro w hw
      rw [List.getD_eq_getElem _ _ (by simp [localBrOfList, hw])]
      simp only [localBrOfList, List.getElem_map, List.getElem_range]
      rw [(gl.repPrivOff_spec fi).2 w hw]
      split_ifs <;> rfl
    have hJ_edge_eq : gl.CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0) =
        gl.CG.J.edge ⟨W_J.joinEdges.getD j.1 0, hjm⟩ := List.getD_eq_getElem _ _ hjm
    have he_lt_RJ := hRJ.1.1 (R_J.graph.edge j) (List.getElem_mem j.2)
    have hgu_gv :
        (gBrOf.getD (gl.CG.repEmb fi lu) 0 = (R_J.graph.edge j).1 ∧
         gBrOf.getD (gl.CG.repEmb fi lv) 0 = (R_J.graph.edge j).2) ∨
        (gBrOf.getD (gl.CG.repEmb fi lu) 0 = (R_J.graph.edge j).2 ∧
         gBrOf.getD (gl.CG.repEmb fi lv) 0 = (R_J.graph.edge j).1) := by
      rw [← hJ_edge_eq, hedge_J] at hjoin
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2
        left; exact ⟨h1 ▸ hSc.gBrOf_in _ he_lt_RJ.1 x (List.mem_toFinset.mp hx),
                     h2 ▸ hSc.gBrOf_in _ he_lt_RJ.2 y (List.mem_toFinset.mp hy)⟩
      · dsimp only at h1 h2
        right; exact ⟨h1 ▸ hSc.gBrOf_in _ he_lt_RJ.2 y (List.mem_toFinset.mp hy),
                      h2 ▸ hSc.gBrOf_in _ he_lt_RJ.1 x (List.mem_toFinset.mp hx)⟩
    have hgu_lt : (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD i 0) (gl.CG.repPiece fi).n).getD lu R_J.graph.n < R_J.graph.n := by
      rw [hbr_loc_eq lu hlu_lt]; rcases hgu_gv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
    have hgv_lt : (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD i 0) (gl.CG.repPiece fi).n).getD lv R_J.graph.n < R_J.graph.n := by
      rw [hbr_loc_eq lv hlv_lt]; rcases hgu_gv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
    have hpo_def : ∀ w < (gl.CG.repPiece fi).n, partOf.getD w (gl.CG.repPiece fi).n = partOf.getD w 0 := fun w hw => by
      have hw' : w < partOf.length := by rw [hpo_len]; exact hw
      rw [List.getD_eq_getElem _ _ hw', List.getD_eq_getElem _ _ hw']
    have hp1_lt_n : partOf.getD lu (gl.CG.repPiece fi).n < numParts := (hEx.partOf_lt_iff lu hlu_lt).1.mpr hgu_lt
    have hp2_lt_n : partOf.getD lv (gl.CG.repPiece fi).n < numParts := (hEx.partOf_lt_iff lv hlv_lt).1.mpr hgv_lt
    have hpb1 := hEx.partOf_branch lu hlu_lt hp1_lt_n
    have hpb2 := hEx.partOf_branch lv hlv_lt hp2_lt_n
    rw [hpo_def lu hlu_lt] at hp1_lt_n hpb1
    rw [hpo_def lv hlv_lt] at hp2_lt_n hpb2
    rw [hbr_loc_eq lu hlu_lt] at hpb1
    rw [hbr_loc_eq lv hlv_lt] at hpb2
    have hRi_e : R_i.graph.edge ⟨locJ, hlocJ_lt⟩ = R_i.graph.edges.getD locJ (0, 0) :=
      (List.getD_eq_getElem _ (0, 0) hlocJ_lt).symm
    refine ⟨⟨locJ, hlocJ_lt⟩, hlj_eq, ?_, ?_, ?_⟩
    · rw [hRi_e]; rcases heR_match with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
    · rw [hRi_e]; rcases heR_match with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
    · rw [hRi_e]
      rcases heR_match with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · rw [he1, he2, hpb1, hpb2]; exact hgu_gv
      · rw [he1, he2, hpb1, hpb2]; exact hgu_gv.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)

private lemma localRow_n_le_maxRepN_ex {gl : GlueLayout} {fi : Fin gl.c} {rN_J numParts : ℕ}
    {brOfLoc : List ℕ} {trEdges jnEdges : List (ℕ × ℕ)}
    {partOf partBr padPorts : List ℕ} {R_i : ConcreteRow}
    (hEx : LocalRowExtraction (gl.CG.ports fi).length (gl.CG.repPiece fi).n rN_J
      brOfLoc trEdges jnEdges numParts partOf partBr padPorts R_i) :
    R_i.graph.n ≤ gl.maxRepN := by
  wr_set n_i := (gl.CG.repPiece fi).n
  wr_set S1 := (Finset.range n_i).filter fun w => partOf.getD w n_i < numParts
  wr_set S2 := (Finset.range n_i).filter fun w => partOf.getD w n_i = n_i
  have h1 : numParts ≤ S1.card := by
    have hsub : Finset.range numParts ⊆ S1.image fun w => partOf.getD w n_i := by
      intro idx hidx
      obtain ⟨w, hw, hpw⟩ := hEx.part_nonempty idx (Finset.mem_range.mp hidx)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, by rw [hpw]; exact Finset.mem_range.mp hidx⟩, hpw⟩
    have := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    simpa using this
  have h2 : padPorts.length ≤ S2.card := by
    have hsub : padPorts.toFinset ⊆ S2 := by
      intro p hp
      obtain ⟨hp_a, hp_n⟩ := (hEx.pad_iff p).mp (List.mem_toFinset.mp hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hp_a (gl.CG.repPiece_ge fi)), hp_n⟩
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hEx.pad_nd] at this
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hlt := (Finset.mem_filter.mp hw1).2
    have heq := (Finset.mem_filter.mp hw2).2
    have := hEx.numParts_le; wr_omega
  have hle_ni : S1.card + S2.card ≤ n_i := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : S1 ∪ S2 ⊆ Finset.range n_i := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simpa using Finset.card_le_card hsub
  have := hEx.row_n; have := gl.maxRepN_ge fi; wr_omega

private lemma pieceP1_jnK_pre {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ} {fi : Fin gl.c} {numParts : ℕ}
    {partOf partBr padPorts : List ℕ} {R_i : ConcreteRow}
    (hRJ : R_J.IsValid X_J.length) (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    (hSc : ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn)
    (hEx : LocalRowExtraction (gl.CG.ports fi).length (gl.CG.repPiece fi).n R_J.graph.n
      (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD fi.1 0) (gl.CG.repPiece fi).n)
      (localEdgePairsOf gl.eLocU gl.eLocV (trFn fi.1))
      (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn fi.1))
      numParts partOf partBr padPorts R_i) :
    ∀ k < (jnFn fi.1).length,
      let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn fi.1)
      let lu := (jnPairs.getD k (0, 0)).1
      let lv := (jnPairs.getD k (0, 0)).2
      lu < (gl.CG.repPiece fi).n ∧ lv < (gl.CG.repPiece fi).n ∧
      let p1 := partOf.getD lu 0
      let p2 := partOf.getD lv 0
      p1 < numParts ∧ p2 < numParts ∧ p1 ≠ p2 ∧
      ∃ locJ < R_i.graph.m,
        let eR := R_i.graph.edges.getD locJ (0, 0)
        (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1) := by
  intro k hk
  wr_set jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn fi.1)
  have hjn_len : jnPairs.length = (jnFn fi.1).length := by simp [jnPairs, localJoinEdgePairsOf]
  have hk' : k < jnPairs.length := by wr_omega
  have hmem : jnPairs.getD k (0, 0) ∈ jnPairs := by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  have hlt := (pieceP1_extRow_pre hWJ hSc fi).2.2 _ hmem
  wr_set lu := (jnPairs.getD k (0, 0)).1
  wr_set lv := (jnPairs.getD k (0, 0)).2
  have hj_mem : (jnFn fi.1).getD k 0 ∈ jnFn fi.1 := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨hj_lt, hsup⟩ := (hSc.jn_mem fi _).mp hj_mem
  wr_set j : Fin R_J.graph.m := ⟨(jnFn fi.1).getD k 0, hj_lt⟩
  have hjn_get : jnPairs.getD k (0, 0) =
      (gl.eLocU.getD (W_J.joinEdges.getD j.1 0) 0, gl.eLocV.getD (W_J.joinEdges.getD j.1 0) 0) := by
    rw [List.getD_eq_getElem _ _ hk']
    simp only [jnPairs, localJoinEdgePairsOf, List.getElem_map, ← List.getD_eq_getElem _ 0 hk, j]
  have hlu_eq : lu = gl.eLocU.getD (W_J.joinEdges.getD j.1 0) 0 := by dsimp only [lu]; rw [hjn_get]
  have hlv_eq : lv = gl.eLocV.getD (W_J.joinEdges.getD j.1 0) 0 := by dsimp only [lv]; rw [hjn_get]
  obtain ⟨hjm, x, hx, y, hy, hjoin⟩ := hWJ.2.2.2.2.2 j
  obtain ⟨hlu_lt, hlv_lt, hedge_J, _⟩ := gl.eLoc_spec (W_J.joinEdges.getD j.1 0) hjm fi hsup
  rw [← hlu_eq] at hlu_lt hedge_J
  rw [← hlv_eq] at hlv_lt hedge_J
  have hbr_loc_eq : ∀ w < (gl.CG.repPiece fi).n,
      (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD fi.1 0) (gl.CG.repPiece fi).n).getD w R_J.graph.n =
      gBrOf.getD (gl.CG.repEmb fi w) 0 := fun w hw => by
    rw [List.getD_eq_getElem _ _ (by simp [localBrOfList, hw])]
    simp only [localBrOfList, List.getElem_map, List.getElem_range]
    rw [(gl.repPrivOff_spec fi).2 w hw]
    split_ifs <;> rfl
  have hJ_edge_eq : gl.CG.J.edges.getD (W_J.joinEdges.getD j.1 0) (0, 0) =
      gl.CG.J.edge ⟨W_J.joinEdges.getD j.1 0, hjm⟩ := List.getD_eq_getElem _ _ hjm
  have he_lt_RJ := hRJ.1.1 (R_J.graph.edge j) (List.getElem_mem j.2)
  have he_ne_RJ := hRJ.1.2.1 (R_J.graph.edge j) (List.getElem_mem j.2)
  have hgu_gv :
      (gBrOf.getD (gl.CG.repEmb fi lu) 0 = (R_J.graph.edge j).1 ∧
       gBrOf.getD (gl.CG.repEmb fi lv) 0 = (R_J.graph.edge j).2) ∨
      (gBrOf.getD (gl.CG.repEmb fi lu) 0 = (R_J.graph.edge j).2 ∧
       gBrOf.getD (gl.CG.repEmb fi lv) 0 = (R_J.graph.edge j).1) := by
    rw [← hJ_edge_eq, hedge_J] at hjoin
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      left; exact ⟨h1 ▸ hSc.gBrOf_in _ he_lt_RJ.1 x (List.mem_toFinset.mp hx),
                   h2 ▸ hSc.gBrOf_in _ he_lt_RJ.2 y (List.mem_toFinset.mp hy)⟩
    · dsimp only at h1 h2
      right; exact ⟨h1 ▸ hSc.gBrOf_in _ he_lt_RJ.2 y (List.mem_toFinset.mp hy),
                    h2 ▸ hSc.gBrOf_in _ he_lt_RJ.1 x (List.mem_toFinset.mp hx)⟩
  have hgu_lt : (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD fi.1 0) (gl.CG.repPiece fi).n).getD lu R_J.graph.n < R_J.graph.n := by
    rw [hbr_loc_eq lu hlu_lt]; rcases hgu_gv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
  have hgv_lt : (localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD fi.1 0) (gl.CG.repPiece fi).n).getD lv R_J.graph.n < R_J.graph.n := by
    rw [hbr_loc_eq lv hlv_lt]; rcases hgu_gv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
  have hpo_def : ∀ w < (gl.CG.repPiece fi).n, partOf.getD w (gl.CG.repPiece fi).n = partOf.getD w 0 := fun w hw => by
    have hw' : w < partOf.length := by rw [hEx.partOf_len]; exact hw
    rw [List.getD_eq_getElem _ _ hw', List.getD_eq_getElem _ _ hw']
  have hp1_lt_n : partOf.getD lu (gl.CG.repPiece fi).n < numParts := (hEx.partOf_lt_iff lu hlu_lt).1.mpr hgu_lt
  have hp2_lt_n : partOf.getD lv (gl.CG.repPiece fi).n < numParts := (hEx.partOf_lt_iff lv hlv_lt).1.mpr hgv_lt
  have hpb1 := hEx.partOf_branch lu hlu_lt hp1_lt_n
  have hpb2 := hEx.partOf_branch lv hlv_lt hp2_lt_n
  have hne_n : partOf.getD lu (gl.CG.repPiece fi).n ≠ partOf.getD lv (gl.CG.repPiece fi).n := fun hEq => by
    rw [hEq] at hpb1; rw [hbr_loc_eq lu hlu_lt] at hpb1; rw [hbr_loc_eq lv hlv_lt] at hpb2
    rcases hgu_gv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
  have hadj := hEx.row_edge_complete (jnPairs.getD k (0, 0)) hmem hp1_lt_n hp2_lt_n hne_n
  obtain ⟨e, he_mem, hmatch⟩ := hadj.2
  obtain ⟨locJ, hlocJ_lt, hlocJ_eq⟩ := List.getElem_of_mem he_mem
  rw [hpo_def lu hlu_lt] at hp1_lt_n hne_n hmatch
  rw [hpo_def lv hlv_lt] at hp2_lt_n hne_n hmatch
  refine ⟨hlt.1, hlt.2, hp1_lt_n, hp2_lt_n, hne_n, locJ, hlocJ_lt, ?_⟩
  rw [List.getD_eq_getElem _ (0, 0) hlocJ_lt, hlocJ_eq]
  exact hmatch

theorem liftOnePiece_meets {w : ℕ} {prog : Program} {f p1P p2P : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceProg p1P p2P))
    (hp1 : Meets w prog p1P ((liftOnePieceP1Spec w).withCost fun x _ =>
      let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1; let i := x.2.2.2.2.2.2.2.2.2
      liftOnePieceP1Cost (gl.portsFn i).length (gl.repN.getD i 0) (trFn i).length (jnFn i).length))
    (hp2 : Meets w prog p2P ((liftOnePieceP2Spec w).withCost fun x _ =>
      let gl := x.1; let jnFn := x.2.2.2.2.1; let i := x.2.2.2.2.2.1
      let R_i := x.2.2.2.2.2.2.2.2.2.2.1
      liftOnePieceP2Cost gl R_i i (jnFn i).length)) :
    Meets w prog f ((liftOnePieceSpec w).withCost fun x _ =>
      let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.2.2.2.1
      liftOnePieceCostBound gl (trFn i).length (jnFn i).length i) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, eCap, i,
             seenV0, bPairs0, ePairs0, lJoin0⟩ with hpre
  rcases hpre with ⟨hi, hXJ_lt, hRJ, hRJ_det, hWJ, hSc, htrCap, hjnCap, hseen0, heCap, hljLen,
    hentNW, hentLenW, hgBrW, hjeW, heluW, helvW, htoW, htdW, hjoW, hjdW, hpoW, hpdW, hrnW, hrpoW,
    hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, hsW, hbpW, hblW, hepW, helW, hljW, hp1W, hp2W,
    h2nnW, hjnW, hrNJW, h2gW, h2eW, h2trW, h2jnW, hwCapW⟩
  let fi : Fin gl.c := ⟨i, hi⟩
  have hnnW : gl.maxRepN * gl.maxRepN + 4 < 2 ^ w := by
    have h2 : 2 * gl.maxRepN * gl.maxRepN = 2 * (gl.maxRepN * gl.maxRepN) := by ring
    wr_omega
  have hmaxRepNW : gl.maxRepN + 2 < 2 ^ w := by
    have := Nat.le_mul_self gl.maxRepN; wr_omega
  have hmaxAW : gl.maxA + 2 < 2 ^ w := by have := gl.maxA_le_maxRepN; wr_omega
  have hp1W_exp : p1Buf + (gl.maxRepN + 2 * trCap + 2 * jnCap + gl.maxRepN + gl.maxRepN + gl.maxA +
      extractLocalRowOutCap gl.maxA gl.maxRepN + extractLocalRowScratch gl.maxRepN) < 2 ^ w := by
    unfold pieceP1BufSize at hp1W; wr_omega
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) -- numParts := p1P(...)
  obtain ⟨_, hnp_le, hpo_len, hpb_len, hri_cap, hEx, hLoc⟩ :=
    ‹∃ hi : i < gl.c, _›
  have hnp_le_max : numParts ≤ gl.maxRepN := le_trans hnp_le (gl.maxRepN_ge fi)
  have hpo_le_max : partOf.length ≤ gl.maxRepN := by rw [hpo_len]; exact gl.maxRepN_ge fi
  have hpb_le_max : partBr.length ≤ gl.maxRepN := by rw [hpb_len]; exact hnp_le_max
  have hRi_val : R_i.IsValid (gl.CG.ports fi).length := hLoc.isValid
  have hRi_n_le : R_i.graph.n ≤ gl.maxRepN := localRow_n_le_maxRepN_ex hEx
  have hRi_m_le : R_i.graph.m ≤ gl.maxRepN * gl.maxRepN :=
    le_trans (localRow_m_le_sq hRi_val) (Nat.mul_le_mul hRi_n_le hRi_n_le)
  sep_step -- jnLocPtr
  sep_step -- partOfPtr
  sep_step -- partBrPtr
  sep_step -- rIBufPtr
  have hjnLoc_eq : jnLocPtr = p1Buf + gl.maxRepN + 2 * trCap := by wr_omega
  have hpartOf_eq : partOfPtr = p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap := by wr_omega
  have hpartBr_eq : partBrPtr = p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap + gl.maxRepN := by wr_omega
  have hrIBuf_eq : rIBufPtr = p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap + gl.maxRepN + gl.maxRepN + gl.maxA := by wr_omega
  subst hjnLoc_eq hpartOf_eq hpartBr_eq hrIBuf_eq
  sep_apply (show Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn =
      Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) from rfl)
  have hjn_len_eq : (localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)).length = (jnFn i).length := by
    simp [localJoinEdgePairsOf]
  have hjnK_pre := pieceP1_jnK_pre (fi := fi) hRJ hWJ hSc hEx
  have hp2_pre : ∃ hi : i < gl.c,
      let fi : Fin gl.c := ⟨i, hi⟩
      let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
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
      (p1Buf + gl.maxRepN + 2 * trCap) + 2 * jnPairs.length < 2 ^ w ∧
      (p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap) + partOf.length < 2 ^ w ∧
      (p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap + gl.maxRepN) + partBr.length < 2 ^ w ∧
      (p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap + gl.maxRepN + gl.maxRepN + gl.maxA) + R_i.encode.length < 2 ^ w ∧
      seenVPtr + gl.G.n < 2 ^ w ∧ bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧ lJoinPtr + R_J.graph.m < 2 ^ w ∧
      p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w :=
    ⟨hi, hXJ_lt, hRJ, hRJ_det, hWJ, hSc.jn_mem fi, hSc.jn_nd fi, hnp_le, hpo_len, hpb_len,
     hEx.partBranch_lt, hLoc, hjnK_pre, hseen0, heCap, hljLen, hentNW, hentLenW,
     by wr_omega, by wr_omega, by wr_omega, hmaxAW, hmaxRepNW, h2gW, h2eW, by wr_omega, hwCapW,
     hjoW, hjdW, hpoW, hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW,
     by wr_omega, by wr_omega, by wr_omega, by wr_omega, hsW, hbpW, hblW, hepW, helW, hljW, hp2W⟩
  sep_step from (gl, X_J, R_J, W_J, jnFn, i, numParts, partOf, partBr, padPorts, R_i,
                 seenV0, bPairs0, eCap, ePairs0, lJoin0) -- x := p2P(...)
  sep_apply (show Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) =
      Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn from rfl)
  sep_apply (p1_repack_all (by wr_omega) hpo_le_max hpb_le_max hri_cap)
  obtain ⟨_, hWi_valid⟩ := ‹∃ hi : i < gl.c, W_i.IsValid (gl.CG.origPiece ⟨i, hi⟩) (List.range (gl.CG.ports ⟨i, hi⟩).length) R_i›
  have hWi_le_tbl : W_i.encode.length ≤ (gl.tblFn i).length := ‹W_i.encode.length ≤ (gl.tblFn i).length›
  have hpost := liftOnePiece_build_post (ePairs0 := ePairs0) hi hRJ hWJ hSc hnp_le hpo_len hpb_len hEx hLoc hWi_valid
    hWi_le_tbl hseen0 hljLen ‹lJoin1.length = lJoin0.length› ‹∀ j < lJoin0.length, _› ‹∀ k < (jnFn i).length, _›
  have hcost := liftOnePiece_cost_le (gl := gl) (i := i) (trLen := (trFn i).length) (jnLen := (jnFn i).length) hRi_n_le hRi_m_le
  sep_step -- return 0

end MinorDecomp
