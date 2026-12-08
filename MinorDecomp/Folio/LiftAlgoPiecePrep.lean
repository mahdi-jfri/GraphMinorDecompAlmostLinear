module

public import MinorDecomp.Folio.LiftAlgoPieceDefs
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Local-Piece Preparation Helpers (`LiftAlgoPiecePrep`, Lemma 14.2)

Provides two small, independent preparation procedures used by `liftOnePieceP1PrepProg`:
1. `liftOnePieceP1FillBrProg`: reads `(portsOff[i..i+1], repN[i], repPrivOff[i])` and calls
   `fillBrOfLoc` to fill `brOfLoc`.
2. `liftOnePieceP1ExtPairsProg`: reads `(trOff[i..i+1], jnOff[i..i+1])` and calls
   `extractLocalEdgePairs` and `extractLocalJoinPairs` to fill `trLoc` and `jnLoc`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `liftOnePieceP1FillBrProg` -/

wram_def liftOnePieceP1FillBrProg (fillBrP : ℕ)
    (i, gBrOfPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, brOfLoc) {
  pS := mem[portsOffPtr + i]
  pE := mem[portsOffPtr + i + 1]
  a_i := pE - pS
  n_i := mem[repNPtr + i]
  privOff := mem[repPrivOffPtr + i]
  x := fillBrP(a_i, n_i, portsDataPtr + pS, privOff, gBrOfPtr, brOfLoc)
  return 0
}

def liftOnePieceP1FillBrSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, i) args =>
    ⨆ (gBrOfPtr : ℕ) (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (brOfLoc : ℕ),
    ⌜args = [i, gBrOfPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, brOfLoc] ∧
      i < gl.c ∧ ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
      gBrOfPtr + gl.CG.J.n < 2 ^ w ∧
      portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
      repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
      brOfLoc + gl.maxRepN < 2 ^ w ∧ gl.CG.J.n + 2 < 2 ^ w ∧ gl.maxRepN + 2 < 2 ^ w⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.block brOfLoc gl.maxRepN
  post := fun (gl, _X_J, _R_J, _W_J, gBrOf, _trFn, _jnFn, i) args res =>
    ⨆ (gBrOfPtr : ℕ) (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ) (brOfLoc : ℕ),
    let n_i := gl.repN.getD i 0
    let brList := localBrOfList (gl.portsFn i) gBrOf (gl.repPrivOff.getD i 0) n_i
    ⌜args = [i, gBrOfPtr, portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr, brOfLoc] ∧ res = 0⌝ *
    Assn.list gBrOfPtr gBrOf *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN *
    Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.list brOfLoc brList *
    Assn.block (brOfLoc + n_i) (gl.maxRepN - n_i)

def liftOnePieceP1FillBrCost (n_i : ℕ) : ℕ := fillBrOfLocCost n_i + 60

theorem liftOnePieceP1FillBr_meets {w : ℕ} {prog : Program} {f fillBrP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP1FillBrProg fillBrP))
    (hfill : Meets w prog fillBrP ((fillBrOfLocSpec w).withCost fun x _ => fillBrOfLocCost x.1)) :
    Meets w prog f ((liftOnePieceP1FillBrSpec w).withCost fun x _ =>
      liftOnePieceP1FillBrCost (x.1.repN.getD x.2.2.2.2.2.2.2 0)) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, i⟩ with
    hi hSc hgBrW hpoW hpdW hrnW hrpoW hbrW hjnW hmaxW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hgb_len : gBrOf.length = gl.CG.J.n := hSc.gBrOf_len
  let fi : Fin gl.c := ⟨i, hi⟩
  wr_set a_i := (gl.CG.ports fi).length
  wr_set n_i := (gl.CG.repPiece fi).n
  wr_set privOff := gl.repPrivOff.getD i 0
  have ha_le_n : a_i ≤ n_i := gl.CG.repPiece_ge fi
  have hn_le_max : n_i ≤ gl.maxRepN := gl.maxRepN_ge fi
  have hportsFn_i : gl.portsFn i = gl.CG.ports fi := by simp [GlueLayout.portsFn, hi, fi]
  have hrepN_eq : gl.repN.getD i 0 = n_i := gl.repN_eq fi
  have hrepN_i : gl.repN[i]'(by rw [gl.repN_len]; exact hi) = n_i := by
    rw [← List.getD_eq_getElem _ 0 (by rw [gl.repN_len]; exact hi)]; exact hrepN_eq
  have hpriv_i : gl.repPrivOff[i]'(by rw [gl.repPrivOff_len]; exact hi) = privOff :=
    (List.getD_eq_getElem _ 0 (by rw [gl.repPrivOff_len]; exact hi)).symm
  have hpo_off_len : (offsets gl.c gl.portsFn).length = gl.c + 1 := length_offsets gl.c gl.portsFn
  have hrn_len : gl.repN.length = gl.c := gl.repN_len
  have hrpo_len : gl.repPrivOff.length = gl.c := gl.repPrivOff_len
  have hpo_u : (offsets gl.c gl.portsFn)[i]'(by wr_omega) = start gl.portsFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hpo_u1 : (offsets gl.c gl.portsFn)[i + 1]'(by wr_omega) = start gl.portsFn i + a_i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ, hportsFn_i]
  have hpd_sliceW : portsDataPtr + start gl.portsFn i + a_i < 2 ^ w := by
    have := start_mono gl.portsFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ, hportsFn_i] at this; wr_omega
  have hports_lt_gb : ∀ p ∈ gl.CG.ports fi, p < gBrOf.length := fun p hp => by
    rw [hSc.gBrOf_len]; exact lt_of_lt_of_le (gl.CG.ports_lt fi p hp) gl.CG.u_le_Jn
  have hpriv_le_gb : privOff + (n_i - a_i) ≤ gBrOf.length := by
    rw [hSc.gBrOf_len]; exact (gl.repPrivOff_spec fi).1
  sep_apply (show Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn =
      Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) from rfl)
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
  sep_step -- privOff
  have hpriv_eq : privOff_1 = privOff := by rw [‹privOff_1 = _›]; exact hpriv_i
  subst hpriv_eq
  have hp_rejoin := targets_rejoin_piece portsDataPtr gl.c i gl.portsFn hi
  rw [hportsFn_i] at hp_rejoin
  sep_apply hp_rejoin.symm
  sep_apply (show Assn.block brOfLoc gl.maxRepN =
      Assn.block brOfLoc n_i * Assn.block (brOfLoc + n_i) (gl.maxRepN - n_i) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hn_le_max])
  sep_step from (n_i, privOff, gl.CG.ports fi, gBrOf) -- fillBrP
  sep_apply hp_rejoin
  sep_apply (show Assn.list portsOffPtr (offsets gl.c gl.portsFn) * Assn.list portsDataPtr (targets gl.c gl.portsFn) =
      Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn from rfl)
  sep_apply (show Assn.list brOfLoc (localBrOfList (gl.CG.ports fi) gBrOf privOff n_i) =
      Assn.list brOfLoc (localBrOfList (gl.portsFn i) gBrOf (gl.repPrivOff.getD i 0) (gl.repN.getD i 0)) by
    rw [hportsFn_i, hrepN_eq])
  sep_apply (show Assn.block (brOfLoc + n_i) (gl.maxRepN - n_i) =
      Assn.block (brOfLoc + gl.repN.getD i 0) (gl.maxRepN - gl.repN.getD i 0) by rw [hrepN_eq])
  sep_step -- return 0
  unfold liftOnePieceP1FillBrCost; rw [hrepN_eq]; push_cast; wr_omega

/-! ## Section 2: `liftOnePieceP1ExtPairsProg` -/

wram_def liftOnePieceP1ExtPairsProg (extTrP extJnP : ℕ)
    (i, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr, trLoc, jnLoc) {
  trS := mem[trOffPtr + i]
  trE := mem[trOffPtr + i + 1]
  trLen := trE - trS
  jnS := mem[jnOffPtr + i]
  jnE := mem[jnOffPtr + i + 1]
  jnLen := jnE - jnS
  x := extTrP(trLen, trDataPtr + trS, eLocUPtr, eLocVPtr, trLoc)
  x := extJnP(jnLen, jnDataPtr + jnS, jEdgesPtr, eLocUPtr, eLocVPtr, jnLoc)
  return 0
}

def liftOnePieceP1ExtPairsSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i) args =>
    ⨆ (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ) (trLoc : ℕ) (jnLoc : ℕ),
    ⌜args = [i, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr, trLoc, jnLoc] ∧
      i < gl.c ∧ W_J.IsValid gl.CG.J X_J R_J ∧
      ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
      (trFn i).length ≤ trCap ∧ (jnFn i).length ≤ jnCap ∧
      jEdgesPtr + (encList W_J.joinEdges).length < 2 ^ w ∧
      eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
      trOffPtr + (gl.c + 1) < 2 ^ w ∧ trDataPtr + start trFn gl.c < 2 ^ w ∧
      jnOffPtr + (gl.c + 1) < 2 ^ w ∧ jnDataPtr + start jnFn gl.c < 2 ^ w ∧
      trLoc + 2 * trCap < 2 ^ w ∧ jnLoc + 2 * jnCap < 2 ^ w ∧
      2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w⌝ *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.block trLoc (2 * trCap) *
    Assn.block jnLoc (2 * jnCap)
  post := fun (gl, _X_J, _R_J, W_J, _gBrOf, trFn, jnFn, trCap, jnCap, i) args res =>
    ⨆ (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (trOffPtr : ℕ) (trDataPtr : ℕ) (jnOffPtr : ℕ) (jnDataPtr : ℕ) (trLoc : ℕ) (jnLoc : ℕ),
    let trPairs := localEdgePairsOf gl.eLocU gl.eLocV (trFn i)
    let jnPairs := localJoinEdgePairsOf W_J.joinEdges gl.eLocU gl.eLocV (jnFn i)
    ⌜args = [i, jEdgesPtr, eLocUPtr, eLocVPtr, trOffPtr, trDataPtr, jnOffPtr, jnDataPtr, trLoc, jnLoc] ∧ res = 0⌝ *
    Assn.list jEdgesPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU *
    Assn.list eLocVPtr gl.eLocV *
    Assn.adj trOffPtr trDataPtr gl.c trFn *
    Assn.adj jnOffPtr jnDataPtr gl.c jnFn *
    Assn.list trLoc (trPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (trLoc + 2 * (trFn i).length) (2 * trCap - 2 * (trFn i).length) *
    Assn.list jnLoc (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.block (jnLoc + 2 * (jnFn i).length) (2 * jnCap - 2 * (jnFn i).length)

def liftOnePieceP1ExtPairsCost (trLen jnLen : ℕ) : ℕ :=
  extractLocalEdgePairsCost trLen + extractLocalJoinPairsCost jnLen + 80

theorem liftOnePieceP1ExtPairs_meets {w : ℕ} {prog : Program} {f extTrP extJnP : ℕ}
    (hp : prog.procs[f]? = some (liftOnePieceP1ExtPairsProg extTrP extJnP))
    (hextTr : Meets w prog extTrP ((extractLocalEdgePairsSpec w).withCost fun x _ => extractLocalEdgePairsCost x.2.2.2.length))
    (hextJn : Meets w prog extJnP ((extractLocalJoinPairsSpec w).withCost fun x _ => extractLocalJoinPairsCost x.2.2.2.2.length)) :
    Meets w prog f ((liftOnePieceP1ExtPairsSpec w).withCost fun x _ =>
      let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1; let i := x.2.2.2.2.2.2.2.2.2
      liftOnePieceP1ExtPairsCost (trFn i).length (jnFn i).length) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, trCap, jnCap, i⟩ with
    hi hWJ hSc htrCap hjnCap hjeW heluW helvW htoW htdW hjoW hjdW htrLW hjnLW h2trW h2jnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have helu_len : gl.eLocU.length = gl.CG.J.m := gl.eLocU_len
  have helv_len : gl.eLocV.length = gl.CG.J.m := gl.eLocV_len
  let fi : Fin gl.c := ⟨i, hi⟩
  have hto_off_len : (offsets gl.c trFn).length = gl.c + 1 := length_offsets gl.c trFn
  have hjo_off_len : (offsets gl.c jnFn).length = gl.c + 1 := length_offsets gl.c jnFn
  have hto_u : (offsets gl.c trFn)[i]'(by wr_omega) = start trFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hto_u1 : (offsets gl.c trFn)[i + 1]'(by wr_omega) = start trFn i + (trFn i).length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ]
  have hjo_u : (offsets gl.c jnFn)[i]'(by wr_omega) = start jnFn i := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hjo_u1 : (offsets gl.c jnFn)[i + 1]'(by wr_omega) = start jnFn i + (jnFn i).length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), offsets_getD _ (by wr_omega), start_succ]
  have htd_sliceW : trDataPtr + start trFn i + (trFn i).length < 2 ^ w := by
    have := start_mono trFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have hjd_sliceW : jnDataPtr + start jnFn i + (jnFn i).length < 2 ^ w := by
    have := start_mono jnFn (show i + 1 ≤ gl.c by wr_omega); rw [start_succ] at this; wr_omega
  have htr_lt_jm : ∀ eid ∈ trFn i, eid < gl.CG.J.m := fun eid heid => by
    obtain ⟨u, hu, hbt, _⟩ := (hSc.tr_mem fi eid).mp heid
    exact (hWJ.2.2.2.1 u hu).2.2.2.2.1 eid hbt |>.1
  have hjn_lt_jm : ∀ j ∈ jnFn i, j < W_J.joinEdges.length ∧ W_J.joinEdges.getD j 0 < gl.CG.J.m := fun j hj => by
    obtain ⟨hj_lt, _⟩ := (hSc.jn_mem fi j).mp hj
    exact ⟨by rw [hWJ.2.2.1]; exact hj_lt, (hWJ.2.2.2.2.2 ⟨j, hj_lt⟩).1⟩
  sep_apply (show Assn.adj trOffPtr trDataPtr gl.c trFn =
      Assn.list trOffPtr (offsets gl.c trFn) * Assn.list trDataPtr (targets gl.c trFn) from rfl)
  sep_apply (show Assn.adj jnOffPtr jnDataPtr gl.c jnFn =
      Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) from rfl)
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
  have htr_rejoin := targets_rejoin_piece trDataPtr gl.c i trFn hi
  have hjn_rejoin := targets_rejoin_piece jnDataPtr gl.c i jnFn hi
  sep_apply htr_rejoin.symm
  sep_apply (show Assn.block trLoc (2 * trCap) =
      Assn.block trLoc (2 * (trFn i).length) *
      Assn.block (trLoc + 2 * (trFn i).length) (2 * trCap - 2 * (trFn i).length) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_step from (gl.CG.J.m, gl.eLocU, gl.eLocV, trFn i) -- extTrP
  sep_apply htr_rejoin
  sep_apply hjn_rejoin.symm
  sep_apply (show Assn.block jnLoc (2 * jnCap) =
      Assn.block jnLoc (2 * (jnFn i).length) *
      Assn.block (jnLoc + 2 * (jnFn i).length) (2 * jnCap - 2 * (jnFn i).length) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_step from (gl.CG.J.m, W_J.joinEdges, gl.eLocU, gl.eLocV, jnFn i) -- extJnP
  sep_apply hjn_rejoin
  sep_apply (show Assn.list trOffPtr (offsets gl.c trFn) * Assn.list trDataPtr (targets gl.c trFn) =
      Assn.adj trOffPtr trDataPtr gl.c trFn from rfl)
  sep_apply (show Assn.list jnOffPtr (offsets gl.c jnFn) * Assn.list jnDataPtr (targets gl.c jnFn) =
      Assn.adj jnOffPtr jnDataPtr gl.c jnFn from rfl)
  sep_step -- return 0
  unfold liftOnePieceP1ExtPairsCost; push_cast; wr_omega

end MinorDecomp
