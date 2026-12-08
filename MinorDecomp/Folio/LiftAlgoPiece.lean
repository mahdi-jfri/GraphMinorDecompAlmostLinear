module

public import MinorDecomp.Folio.LiftAlgoPiecePrep
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Per-Used-Piece Lifting Phase 1 (`LiftAlgoPiece`, Lemma 14.2)

Implements and verifies Phase 1 of per-used-piece lifting for **Lemma 14.2** (Section 14) as three
small composable procedures:
1. `liftOnePieceP1PrepProg`: fills `brOfLoc`, `trLoc`, and `jnLoc` for piece `i` using
   `fillBrOfLoc`, `extractLocalEdgePairs`, and `extractLocalJoinPairs`.
2. `liftOnePieceP1RunExtProg`: runs `rm_extractLocalRow` on the prepared local arrays (owning only
   the `p1Buf` scratch slices, independent of the global gluing arrays).
3. `liftOnePieceP1Prog`: composes preparation + local-row extraction and bridges directly to
   `gl.CG.IsLocalPieceRow` via `localRowExtraction_to_isLocalPieceRow`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `liftOnePieceP1PrepProg` (fill `brOfLoc`, `trLoc`, `jnLoc`) -/

wram_def liftOnePieceP1PrepProg (fillBrWrapP extPairsP : ℕ)
    (i, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, maxRepN) {
  x := fillBrWrapP(i, gBrOfPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf)
  x := extPairsP(i, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
                 p1Buf + maxRepN, p1Buf + maxRepN + trCap + trCap)
  return 0
}

def liftOnePieceP1PrepSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) args =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (p1Buf : ℕ),
    ⌜args = [i, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, gl.maxRepN] ∧
      i < gl.c ∧ R_J.IsValid X_J.length ∧ W_J.IsValid gl.CG.J X_J R_J ∧
      ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
      (trFn i).length ≤ trCap ∧ (jnFn i).length ≤ jnCap ∧
      gBrOfPtr + gl.CG.J.n < 2 ^ w ∧
      jEdgesPtr + (encList W_J.joinEdges).length < 2 ^ w ∧
      eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
      trOffPtr + (gl.c + 1) < 2 ^ w ∧ trDataPtr + start trFn gl.c < 2 ^ w ∧
      jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
      portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
      repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
      p1Buf + pieceP1PrepBufSize gl.maxRepN trCap jnCap < 2 ^ w ∧
      gl.CG.J.n + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w ∧
      2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.block p1Buf (pieceP1PrepBufSize gl.maxRepN trCap jnCap)
  post := fun (gl, _X_J, _R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) args res =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (p1Buf : ℕ),
    let n_i := gl.repN.getD i 0
    let brOfLoc := localBrOfList (gl.portsFn i) gBrOf (gl.repPrivOff.getD i 0) n_i
    let trPairs := localEdgePairsOf gl.eLocU gl.eLocV (trFn i)
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    ⌜args = [i, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, gl.maxRepN] ∧
      res = 0⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.list p1Buf brOfLoc *
    Assn.block (p1Buf + n_i) (gl.maxRepN - n_i) *
    Assn.list (p1Buf + gl.maxRepN) (trPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (p1Buf + gl.maxRepN + 2 * (trFn i).length) (2 * trCap - 2 * (trFn i).length) *
    Assn.list (p1Buf + gl.maxRepN + 2 * trCap) (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (p1Buf + gl.maxRepN + 2 * trCap + 2 * (jnFn i).length) (2 * jnCap - 2 * (jnFn i).length)

def liftOnePieceP1PrepCost (n_i trLen jnLen : ℕ) : ℕ :=
  liftOnePieceP1FillBrCost n_i + liftOnePieceP1ExtPairsCost trLen jnLen + 60

private lemma pieceP1PrepBuf_split (maxRepN trCap jnCap p1Buf : ℕ) :
    Assn.block p1Buf (pieceP1PrepBufSize maxRepN trCap jnCap) =
      Assn.block p1Buf maxRepN *
      Assn.block (p1Buf + maxRepN) (2 * trCap) *
      Assn.block (p1Buf + maxRepN + 2 * trCap) (2 * jnCap) := by
  unfold pieceP1PrepBufSize
  rw [Assn.block_add, Assn.block_add, Nat.add_assoc]

theorem liftOnePieceP1Prep_meets {w : ℕ} {prog : Program} {f fillBrWrapP extPairsP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP1PrepProg fillBrWrapP extPairsP))
    (hfill : Meets w prog fillBrWrapP ((liftOnePieceP1FillBrSpec w).withCost fun x _ =>
      liftOnePieceP1FillBrCost (x.1.repN.getD x.2.2.2.2.2.2.2 0)))
    (hext : Meets w prog extPairsP ((liftOnePieceP1ExtPairsSpec w).withCost fun x _ =>
      liftOnePieceP1ExtPairsCost (x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2).length
        (x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2).length)) :
    Meets w prog f ((liftOnePieceP1PrepSpec w).withCost fun x _ =>
      let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1; let i := x.2.2.2.2.2.2.2.2.2
      liftOnePieceP1PrepCost (gl.repN.getD i 0) (trFn i).length (jnFn i).length) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i⟩ with
    hi hRJ hWJ hSc htrCap hjnCap hgBrW hjeW heluW helvW htoW htdW hjoW hjdW hpoW hpdW hrnW hrpoW hbufW hjnW hmaxW h2trW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbufW_exp : p1Buf + (gl.maxRepN + 2 * trCap + 2 * jnCap) < 2 ^ w := hbufW
  sep_apply (pieceP1PrepBuf_split gl.maxRepN trCap jnCap p1Buf)
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, i) -- fillBrWrapP
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) -- extPairsP
  sep_step -- return 0
  unfold liftOnePieceP1PrepCost; push_cast; wr_omega

/-! ## Section 2: `liftOnePieceP1RunExtProg` (run `rm_extractLocalRow` on `p1Buf` alone) -/

wram_def liftOnePieceP1RunExtProg (extRowP : ℕ)
    (a_i, n_i, rN_J, trLen, jnLen, p1Buf, trCap, jnCap, maxA, maxRepN) {
  brOfLoc := p1Buf
  trLoc := brOfLoc + maxRepN
  jnLoc := trLoc + trCap + trCap
  partOf := jnLoc + jnCap + jnCap
  partBr := partOf + maxRepN
  padOut := partBr + maxRepN
  rIBuf := padOut + maxA
  exScr := rIBuf + (2 + 2 * maxRepN * maxRepN + 1 + 2 * maxRepN + maxA)
  numParts := extRowP(a_i, n_i, rN_J, brOfLoc, trLen, trLoc, jnLen, jnLoc, partOf, partBr, padOut, rIBuf, exScr)
  return numParts
}

def liftOnePieceP1RunExtSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (a_i, n_i, rN_J, trCap, jnCap, maxA, maxRepN, brOfLoc, trPairs, jnPairs) args =>
    ⨆ (p1Buf : ℕ),
    let jnLocPtr := p1Buf + maxRepN + 2 * trCap
    let extBuf := jnLocPtr + 2 * jnCap
    ⌜args = [a_i, n_i, rN_J, trPairs.length, jnPairs.length, p1Buf, trCap, jnCap, maxA, maxRepN] ∧
      a_i ≤ n_i ∧ a_i ≤ maxA ∧ n_i ≤ maxRepN ∧
      trPairs.length ≤ trCap ∧ jnPairs.length ≤ jnCap ∧
      brOfLoc.length = n_i ∧
      (∀ v < n_i, brOfLoc.getD v rN_J ≤ rN_J) ∧
      (∀ e ∈ trPairs, e.1 < n_i ∧ e.2 < n_i ∧
        brOfLoc.getD e.1 rN_J < rN_J ∧ brOfLoc.getD e.1 rN_J = brOfLoc.getD e.2 rN_J) ∧
      (∀ e ∈ jnPairs, e.1 < n_i ∧ e.2 < n_i) ∧
      p1Buf + pieceP1BufSize maxA maxRepN trCap jnCap < 2 ^ w ∧
      maxRepN * maxRepN + 4 < 2 ^ w ∧
      2 * maxRepN * maxRepN + 4 < 2 ^ w ∧
      rN_J + 2 < 2 ^ w ∧ 2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w⌝ *
    Assn.list p1Buf brOfLoc *
    Assn.block (p1Buf + n_i) (maxRepN - n_i) *
    Assn.list (p1Buf + maxRepN) (trPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (p1Buf + maxRepN + 2 * trPairs.length) (2 * trCap - 2 * trPairs.length) *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (jnLocPtr + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) *
    Assn.block extBuf (pieceP1ExtBufSize maxA maxRepN)
  post := fun (a_i, n_i, rN_J, trCap, jnCap, maxA, maxRepN, brOfLoc, trPairs, jnPairs) args numParts =>
    ⨆ (p1Buf : ℕ) (partOf : List ℕ) (partBr : List ℕ) (padPorts : List ℕ) (R_i : ConcreteRow),
    let jnLocPtr := p1Buf + maxRepN + 2 * trCap
    let partOfPtr := jnLocPtr + 2 * jnCap
    let partBrPtr := partOfPtr + maxRepN
    let rIBufPtr := partBrPtr + maxRepN + maxA
    let rICap := extractLocalRowOutCap maxA maxRepN
    ⌜args = [a_i, n_i, rN_J, trPairs.length, jnPairs.length, p1Buf, trCap, jnCap, maxA, maxRepN] ∧
      numParts ≤ n_i ∧ partOf.length = n_i ∧ partBr.length = numParts ∧
      R_i.encode.length ≤ rICap ∧
      LocalRowExtraction a_i n_i rN_J brOfLoc trPairs jnPairs numParts partOf partBr padPorts R_i⌝ *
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
    Assn.block (rIBufPtr + rICap) (extractLocalRowScratch maxRepN)

def liftOnePieceP1RunExtCost (a_i n_i trLen jnLen : ℕ) : ℕ :=
  extractLocalRowDecompCost a_i n_i trLen jnLen + 100

private lemma pieceP1ExtBuf_split (maxA maxRepN extBuf : ℕ) :
    let partBrPtr := extBuf + maxRepN
    let padPtr := partBrPtr + maxRepN
    let rIBufPtr := padPtr + maxA
    let rICap := extractLocalRowOutCap maxA maxRepN
    Assn.block extBuf (pieceP1ExtBufSize maxA maxRepN) =
      Assn.block extBuf maxRepN *
      Assn.block partBrPtr maxRepN *
      Assn.block padPtr maxA *
      Assn.block rIBufPtr rICap *
      Assn.block (rIBufPtr + rICap) (extractLocalRowScratch maxRepN) := by
  unfold pieceP1ExtBufSize
  rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc, mul_assoc]

theorem liftOnePieceP1RunExt_meets {w : ℕ} {prog : Program} {f extRowP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP1RunExtProg extRowP))
    (hextRow : Meets w prog extRowP ((extractLocalRowSpec w).withCost fun x _ =>
      extractLocalRowDecompCost x.1 x.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length)) :
    Meets w prog f ((liftOnePieceP1RunExtSpec w).withCost fun x _ =>
      liftOnePieceP1RunExtCost x.1 x.2.1 x.2.2.2.2.2.2.2.2.1.length x.2.2.2.2.2.2.2.2.2.length) := by
  sep_enter ⟨a_i, n_i, rN_J, trCap, jnCap, maxA, maxRepN, brOfLoc, trPairs, jnPairs⟩ with
    ha_n ha_max hn_max htrCap hjnCap hbrLen hbrLe htrBr hjnLt hbufW hnnW h2nnW hrNW h2trW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbufW_exp : p1Buf + (maxRepN + 2 * trCap + 2 * jnCap + maxRepN + maxRepN + maxA +
      (2 + 2 * maxRepN * maxRepN + 1 + 2 * maxRepN + maxA) +
      extractLocalRowScratch maxRepN) < 2 ^ w := hbufW
  have hcap_le : extractLocalRowOutCap a_i n_i ≤ extractLocalRowOutCap maxA maxRepN := by
    unfold extractLocalRowOutCap
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_max) hn_max; wr_omega
  have hscr_le : extractLocalRowScratch n_i ≤ extractLocalRowScratch maxRepN := by
    unfold extractLocalRowScratch; have := Nat.mul_le_mul hn_max hn_max; wr_omega
  sep_step -- brOfLoc
  sep_step -- trLoc
  sep_step -- jnLoc
  sep_step -- partOf
  sep_step -- partBr
  sep_step -- padOut
  sep_step -- rIBuf
  sep_step -- exScr
  wr_set jnLocPtr := p1Buf + maxRepN + 2 * trCap
  wr_set partOfPtr := jnLocPtr + 2 * jnCap
  wr_set partBrPtr := partOfPtr + maxRepN
  wr_set padPtr := partBrPtr + maxRepN
  wr_set rIBufPtr := padPtr + maxA
  wr_set rICap := extractLocalRowOutCap maxA maxRepN
  have hexScr_eq : exScr = rIBufPtr + rICap := by
    rw [‹exScr = _›]
    simp only [rIBufPtr, padPtr, partBrPtr, partOfPtr, jnLocPtr, rICap, extractLocalRowOutCap]; wr_omega
  subst hexScr_eq
  sep_apply (pieceP1ExtBuf_split maxA maxRepN partOfPtr)
  sep_apply (show Assn.block partOfPtr maxRepN =
      Assn.block partOfPtr n_i * Assn.block (partOfPtr + n_i) (maxRepN - n_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hn_max])
  sep_apply (show Assn.block partBrPtr maxRepN =
      Assn.block partBrPtr n_i * Assn.block (partBrPtr + n_i) (maxRepN - n_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hn_max])
  sep_apply (show Assn.block padPtr maxA =
      Assn.block padPtr a_i * Assn.block (padPtr + a_i) (maxA - a_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' ha_max])
  sep_apply (show Assn.block rIBufPtr rICap =
      Assn.block rIBufPtr (extractLocalRowOutCap a_i n_i) *
      Assn.block (rIBufPtr + extractLocalRowOutCap a_i n_i) (rICap - extractLocalRowOutCap a_i n_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hcap_le])
  sep_apply (show Assn.block (rIBufPtr + rICap) (extractLocalRowScratch maxRepN) =
      Assn.block (rIBufPtr + rICap) (extractLocalRowScratch n_i) *
      Assn.block (rIBufPtr + rICap + extractLocalRowScratch n_i)
        (extractLocalRowScratch maxRepN - extractLocalRowScratch n_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hscr_le])
  have hpair_flat : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := fun ps => by
    induction ps with | nil => simp | cons _ t ih => simp [ih]; wr_omega
  have htr_flat := hpair_flat trPairs
  have hjn_flat := hpair_flat jnPairs
  have hni_sqW : n_i * n_i + 4 < 2 ^ w := by have := Nat.mul_le_mul hn_max hn_max; wr_omega
  have h2ni_sqW : 2 * n_i * n_i + 4 < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_max) hn_max; wr_omega
  sep_step from (a_i, n_i, rN_J, brOfLoc, trPairs, jnPairs) -- extRowP
  sep_apply (pieceP1_repack_br_tr hbrLen rfl hn_max htrCap)
  have hEx := ‹LocalRowExtraction a_i n_i rN_J brOfLoc trPairs jnPairs numParts partOf_1 partBranch padPorts R_i›
  have hpo_len : partOf_1.length = n_i := hEx.partOf_len
  have hpb_len : partBranch.length = numParts := hEx.partBranch_len
  have hnp_le : numParts ≤ n_i := hEx.numParts_le
  have hpad_le : padPorts.length ≤ a_i := by
    have hsub : padPorts.toFinset ⊆ Finset.range a_i := fun p hp =>
      Finset.mem_range.mpr ((hEx.pad_iff p).mp (List.mem_toFinset.mp hp)).1
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hEx.pad_nd, Finset.card_range] at hc
  sep_apply (show Assn.block (partBrPtr + numParts) (n_i - numParts) *
      Assn.block (partBrPtr + n_i) (maxRepN - n_i) =
      Assn.block (partBrPtr + partBranch.length) (maxRepN - partBranch.length) by
    rw [show partBrPtr + n_i = (partBrPtr + numParts) + (n_i - numParts) by wr_omega,
      ← Assn.block_add, hpb_len]; congr 1; wr_omega)
  sep_apply (pieceP1_repack_pad hpad_le ha_max)
  have hRi_le : R_i.encode.length ≤ extractLocalRowOutCap a_i n_i := ‹R_i.encode.length ≤ extractLocalRowOutCap a_i n_i›
  sep_apply (show Assn.block (rIBufPtr + R_i.encode.length) (extractLocalRowOutCap a_i n_i - R_i.encode.length) *
      Assn.block (rIBufPtr + extractLocalRowOutCap a_i n_i) (rICap - extractLocalRowOutCap a_i n_i) =
      Assn.block (rIBufPtr + R_i.encode.length) (rICap - R_i.encode.length) by
    rw [show rIBufPtr + extractLocalRowOutCap a_i n_i =
        (rIBufPtr + R_i.encode.length) + (extractLocalRowOutCap a_i n_i - R_i.encode.length) by wr_omega,
      ← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block (rIBufPtr + rICap) (extractLocalRowScratch n_i) *
      Assn.block (rIBufPtr + rICap + extractLocalRowScratch n_i)
        (extractLocalRowScratch maxRepN - extractLocalRowScratch n_i) =
      Assn.block (rIBufPtr + rICap) (extractLocalRowScratch maxRepN) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hscr_le])
  have hcost_run : extractLocalRowDecompCost a_i n_i trPairs.length jnPairs.length + 100 =
      liftOnePieceP1RunExtCost a_i n_i trPairs.length jnPairs.length := rfl
  sep_step -- return numParts
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup (fun p1Buf => _) p1Buf) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ partOf_1) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ partBranch) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ padPorts) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ R_i) le_rfl)
  sep_entail

/-! ## Section 3: `liftOnePieceP1Prog` (compose preparation + local-row extraction) -/

wram_def liftOnePieceP1Prog (prepP runExtP : ℕ)
    (i, rN_J, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, jnCap, maxA, maxRepN) {
  pS := mem[portsOffPtr + i]
  pE := mem[portsOffPtr + i + 1]
  a_i := pE - pS
  n_i := mem[repNPtr + i]
  trS := mem[trOffPtr + i]
  trE := mem[trOffPtr + i + 1]
  trLen := trE - trS
  jnS := mem[jnOffPtr + i]
  jnE := mem[jnOffPtr + i + 1]
  jnLen := jnE - jnS
  x := prepP(i, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
             portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, maxRepN)
  numParts := runExtP(a_i, n_i, rN_J, trLen, jnLen, p1Buf, trCap, jnCap, maxA, maxRepN)
  return numParts
}

def liftOnePieceP1Spec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) args =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (p1Buf : ℕ),
    ⌜args = [i, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, jnCap, gl.maxA, gl.maxRepN] ∧
      i < gl.c ∧ R_J.IsValid X_J.length ∧ W_J.IsValid gl.CG.J X_J R_J ∧
      ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
      (trFn i).length ≤ trCap ∧ (jnFn i).length ≤ jnCap ∧
      gBrOfPtr + gl.CG.J.n < 2 ^ w ∧
      jEdgesPtr + (encList W_J.joinEdges).length < 2 ^ w ∧
      eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
      trOffPtr + (gl.c + 1) < 2 ^ w ∧ trDataPtr + start trFn gl.c < 2 ^ w ∧
      jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
      portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
      repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
      p1Buf + pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap < 2 ^ w ∧
      gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
      2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
      gl.CG.J.n + 2 < 2 ^ w ∧ R_J.graph.n + 2 < 2 ^ w ∧
      2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.block p1Buf (pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap)
  post := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) args numParts =>
    ⨆ (gBrOfPtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (p1Buf : ℕ)
      (partOf : List ℕ) (partBr : List ℕ) (padPorts : List ℕ) (R_i : ConcreteRow),
    let jnLocPtr := p1Buf + gl.maxRepN + 2 * trCap
    let partOfPtr := jnLocPtr + 2 * jnCap
    let partBrPtr := partOfPtr + gl.maxRepN
    let rIBufPtr := partBrPtr + gl.maxRepN + gl.maxA
    let rICap := extractLocalRowOutCap gl.maxA gl.maxRepN
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    ⌜args = [i, R_J.graph.n, gBrOfPtr, jEdgesPtr, eLocUPtr, eLocVPtr,
        trOffPtr, trDataPtr, jnOffPtr, jnDataPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, p1Buf, trCap, jnCap, gl.maxA, gl.maxRepN] ∧
      ∃ hi : i < gl.c,
        numParts ≤ (gl.CG.repPiece ⟨i, hi⟩).n ∧
        partOf.length = (gl.CG.repPiece ⟨i, hi⟩).n ∧
        partBr.length = numParts ∧
        R_i.encode.length ≤ rICap ∧
        LocalRowExtraction (gl.CG.ports ⟨i, hi⟩).length (gl.CG.repPiece ⟨i, hi⟩).n R_J.graph.n
          (localBrOfList (gl.CG.ports ⟨i, hi⟩) gBrOf (gl.repPrivOff.getD i 0) (gl.CG.repPiece ⟨i, hi⟩).n)
          (localEdgePairsOf gl.eLocU gl.eLocV (trFn i)) jnPairs
          numParts partOf partBr padPorts R_i ∧
        gl.CG.IsLocalPieceRow X_J R_J W_J ⟨i, hi⟩
          (partsOfPartOf (gl.CG.repPiece ⟨i, hi⟩).n numParts partOf) partBr padPorts R_i⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.block p1Buf (gl.maxRepN + 2 * trCap) *
    Assn.list jnLocPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (jnLocPtr + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) *
    Assn.list partOfPtr partOf *
    Assn.block (partOfPtr + partOf.length) (gl.maxRepN - partOf.length) *
    Assn.list partBrPtr partBr *
    Assn.block (partBrPtr + partBr.length) (gl.maxRepN - partBr.length) *
    Assn.block (partBrPtr + gl.maxRepN) gl.maxA *
    Assn.list rIBufPtr R_i.encode *
    Assn.block (rIBufPtr + R_i.encode.length) (rICap - R_i.encode.length) *
    Assn.block (rIBufPtr + rICap) (extractLocalRowScratch gl.maxRepN)

def liftOnePieceP1Cost (a_i n_i trLen jnLen : ℕ) : ℕ :=
  liftOnePieceP1PrepCost n_i trLen jnLen + liftOnePieceP1RunExtCost a_i n_i trLen jnLen + 100

theorem liftOnePieceP1_meets {w : ℕ} {prog : Program} {f prepP runExtP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP1Prog prepP runExtP))
    (hprep : Meets w prog prepP ((liftOnePieceP1PrepSpec w).withCost fun x _ =>
      liftOnePieceP1PrepCost (x.1.repN.getD x.2.2.2.2.2.2.2.2.2 0)
        (x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2).length (x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2).length))
    (hrun : Meets w prog runExtP ((liftOnePieceP1RunExtSpec w).withCost fun x _ =>
      liftOnePieceP1RunExtCost x.1 x.2.1 x.2.2.2.2.2.2.2.2.1.length x.2.2.2.2.2.2.2.2.2.length)) :
    Meets w prog f ((liftOnePieceP1Spec w).withCost fun x _ =>
      let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1; let i := x.2.2.2.2.2.2.2.2.2
      liftOnePieceP1Cost (gl.portsFn i).length (gl.repN.getD i 0) (trFn i).length (jnFn i).length) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i⟩ with
    hi hRJ hWJ hSc htrCap hjnCap hgBrW hjeW heluW helvW htoW htdW hjoW hjdW hpoW hpdW hrnW hrpoW hbufW hnnW h2nnW hjnW hrNW h2trW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  let fi : Fin gl.c := ⟨i, hi⟩
  wr_set a_i := (gl.CG.ports fi).length
  wr_set n_i := (gl.CG.repPiece fi).n
  have ha_le_n : a_i ≤ n_i := gl.CG.repPiece_ge fi
  have ha_le_max : a_i ≤ gl.maxA := gl.maxA_ge fi
  have hn_le_max : n_i ≤ gl.maxRepN := gl.maxRepN_ge fi
  have hportsFn_i : gl.portsFn i = gl.CG.ports fi := by simp [GlueLayout.portsFn, hi, fi]
  have hrepN_eq : gl.repN.getD i 0 = n_i := gl.repN_eq fi
  have hrepN_i : gl.repN[i]'(by rw [gl.repN_len]; exact hi) = n_i := by
    rw [← List.getD_eq_getElem _ 0 (by rw [gl.repN_len]; exact hi)]; exact hrepN_eq
  have hpo_off_len : (offsets gl.c gl.portsFn).length = gl.c + 1 := length_offsets gl.c gl.portsFn
  have hto_off_len : (offsets gl.c trFn).length = gl.c + 1 := length_offsets gl.c trFn
  have hjo_off_len : (offsets gl.c jnFn).length = gl.c + 1 := length_offsets gl.c jnFn
  have hrn_len : gl.repN.length = gl.c := gl.repN_len
  have hpo_u : (offsets gl.c gl.portsFn)[i]'(by wr_omega) = start gl.portsFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hpo_u1 : (offsets gl.c gl.portsFn)[i + 1]'(by wr_omega) = start gl.portsFn i + a_i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ, hportsFn_i]
  have hto_u : (offsets gl.c trFn)[i]'(by wr_omega) = start trFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hto_u1 : (offsets gl.c trFn)[i + 1]'(by wr_omega) = start trFn i + (trFn i).length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ]
  have hjo_u : (offsets gl.c jnFn)[i]'(by wr_omega) = start jnFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hjo_u1 : (offsets gl.c jnFn)[i + 1]'(by wr_omega) = start jnFn i + (jnFn i).length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ]
  have hprepBufW : p1Buf + pieceP1PrepBufSize gl.maxRepN trCap jnCap < 2 ^ w := by
    unfold pieceP1BufSize at hbufW; unfold pieceP1PrepBufSize; wr_omega
  have hmaxW : gl.maxRepN + 2 < 2 ^ w := by
    have : gl.maxRepN ≤ gl.maxRepN * gl.maxRepN := Nat.le_mul_self gl.maxRepN; wr_omega
  sep_apply (show Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn =
      Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) from rfl)
  sep_apply (show Assn.adj trOffPtr trDataPtr gl.c trFn =
      Assn.list trOffPtr (offsets gl.c trFn) * Assn.list trDataPtr (targets gl.c trFn) from rfl)
  sep_apply (show Assn.adj jnOffPtr jnDataPtr gl.c jnFn =
      Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) from rfl)
  sep_step -- pS
  have hpS_eq : pS = start gl.portsFn i := by rw [‹pS = _›]; exact hpo_u
  subst hpS_eq
  sep_step -- pE
  have hpE_eq : pE = start gl.portsFn i + a_i := by rw [‹pE = _›]; exact hpo_u1
  subst hpE_eq
  sep_step -- a_i
  have hai_eq : a_i_1 = a_i := by wr_omega
  subst hai_eq
  sep_step -- n_i
  have hni_eq : n_i_1 = n_i := by rw [‹n_i_1 = _›]; exact hrepN_i
  subst hni_eq
  sep_step -- trS
  have htrS_eq : trS = start trFn i := by rw [‹trS = _›]; exact hto_u
  subst htrS_eq
  sep_step -- trE
  have htrE_eq : trE = start trFn i + (trFn i).length := by rw [‹trE = _›]; exact hto_u1
  subst htrE_eq
  sep_step -- trLen
  have htrLen_eq : trLen = (trFn i).length := by wr_omega
  subst htrLen_eq
  sep_step -- jnS
  have hjnS_eq : jnS = start jnFn i := by rw [‹jnS = _›]; exact hjo_u
  subst hjnS_eq
  sep_step -- jnE
  have hjnE_eq : jnE = start jnFn i + (jnFn i).length := by rw [‹jnE = _›]; exact hjo_u1
  subst hjnE_eq
  sep_step -- jnLen
  have hjnLen_eq : jnLen = (jnFn i).length := by wr_omega
  subst hjnLen_eq
  sep_apply (show Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) =
      Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn from rfl)
  sep_apply (show Assn.list trOffPtr (offsets gl.c trFn) * Assn.list trDataPtr (targets gl.c trFn) =
      Assn.adj trOffPtr trDataPtr gl.c trFn from rfl)
  sep_apply (show Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) =
      Assn.adj jnOffPtr jnDataPtr gl.c jnFn from rfl)
  sep_apply (pieceP1Buf_split_two gl.maxA gl.maxRepN trCap jnCap p1Buf)
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) -- prepP
  wr_set brOfLoc := localBrOfList (gl.CG.ports fi) gBrOf (gl.repPrivOff.getD i 0) n_i
  wr_set trPairs := localEdgePairsOf gl.eLocU gl.eLocV (trFn i)
  wr_set jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
  have hbrLen : brOfLoc.length = n_i := by simp [brOfLoc, localBrOfList]
  have htrLen : trPairs.length = (trFn i).length := by simp [trPairs, localEdgePairsOf]
  have hjnLen : jnPairs.length = (jnFn i).length := by simp [jnPairs, localJoinEdgePairsOf]
  obtain ⟨hbr_le_rN, htr_br, hjn_lt_ni⟩ := pieceP1_extRow_pre hWJ hSc fi
  sep_apply (show Assn.list p1Buf (localBrOfList (gl.portsFn i) gBrOf (gl.repPrivOff.getD i 0) (gl.repN.getD i 0)) =
      Assn.list p1Buf brOfLoc by rw [hportsFn_i, hrepN_eq])
  sep_apply (show Assn.block (p1Buf + gl.repN.getD i 0) (gl.maxRepN - gl.repN.getD i 0) =
      Assn.block (p1Buf + n_i) (gl.maxRepN - n_i) by rw [hrepN_eq])
  sep_apply (show Assn.block (p1Buf + gl.maxRepN + 2 * (trFn i).length) (2 * trCap - 2 * (trFn i).length) =
      Assn.block (p1Buf + gl.maxRepN + 2 * trPairs.length) (2 * trCap - 2 * trPairs.length) by rw [htrLen])
  sep_apply (show Assn.block (p1Buf + gl.maxRepN + 2 * trCap + 2 * (jnFn i).length) (2 * jnCap - 2 * (jnFn i).length) =
      Assn.block (p1Buf + gl.maxRepN + 2 * trCap + 2 * jnPairs.length) (2 * jnCap - 2 * jnPairs.length) by rw [hjnLen])
  sep_apply (show Assn.block (p1Buf + pieceP1PrepBufSize gl.maxRepN trCap jnCap) (pieceP1ExtBufSize gl.maxA gl.maxRepN) =
      Assn.block (p1Buf + gl.maxRepN + 2 * trCap + 2 * jnCap) (pieceP1ExtBufSize gl.maxA gl.maxRepN) by
    unfold pieceP1PrepBufSize; congr 1; wr_omega)
  sep_step from (a_i, n_i, R_J.graph.n, trCap, jnCap, gl.maxA, gl.maxRepN, brOfLoc, trPairs, jnPairs) -- runExtP
  have hEx := ‹LocalRowExtraction a_i n_i R_J.graph.n brOfLoc trPairs jnPairs partBr.length partOf partBr padPorts R_i›
  have hLoc := localRowExtraction_to_isLocalPieceRow hRJ hWJ hSc fi hEx
  have hcost_le : liftOnePieceP1PrepCost (gl.repN.getD i 0) (trFn i).length (jnFn i).length +
      liftOnePieceP1RunExtCost a_i n_i trPairs.length jnPairs.length + 100 ≤
      liftOnePieceP1Cost (gl.portsFn i).length (gl.repN.getD i 0) (trFn i).length (jnFn i).length := by
    unfold liftOnePieceP1Cost; rw [hportsFn_i, hrepN_eq, htrLen, hjnLen]
  sep_step -- return numParts
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup (fun gBrOfPtr => _) gBrOfPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ jEdgesPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ eLocUPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ eLocVPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ trOffPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ trDataPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ jnOffPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ jnDataPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ portsOffPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ portsDataPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ repNPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ repPrivOffPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ p1Buf) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ partOf) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ partBr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ padPorts) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ R_i) le_rfl)
  sep_entail
  exact ⟨hi, ‹partBr.length ≤ n_i›, ‹partOf.length = n_i›, rfl,
    ‹R_i.encode.length ≤ extractLocalRowOutCap gl.maxA gl.maxRepN›, hEx, hLoc⟩

end MinorDecomp
