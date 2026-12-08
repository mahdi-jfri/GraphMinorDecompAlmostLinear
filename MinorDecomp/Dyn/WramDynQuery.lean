module

public import MinorDecomp.Dyn.WramDynOpsRebuild

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Witness Query Operation (`dynQuery`)

Implements and verifies `dynQuery (witExtractP : ℕ) (b)`, the steady-state one-free-vertex MSO₂
witness query operation of the dynamic bounded-treewidth data structure
(`[Dyn2023, §7.1]`, `[KPS, Claim B.2 & Theorem 4.4]`):

1. Loads `n`, `root`, `sWit`, `qQ`, `pWitState`, `pWitCtx`, `pWitAcc` from the 36-word `DynHdr`
   at `b`.
2. Reads `pCol := mem[pWitCtx + 5]` (`localColCount ℓ`), which is the word offset inside a root
   witness state row `encodeWitState ℓ n Q q` where the zero-colouring slice `wit[π₀, 0..Q)` starts
   (`base[0..P)` occupies offsets `0..P-1`, and `hornerDecodeLocalCol ℓ 0 = π₀`).
3. Computes `pRootWit := pWitState + root * sWit + pCol`.
4. Calls `witExtract` (`witExtractP`) on `(pRootWit, pWitAcc, qQ, n)` and returns the resulting
   minimum accepting witness vertex `o < n`, or `n` if no vertex satisfies `φ`.

Memory is completely untouched (zero scratch required), and running time is
`O(dynQueryCost M k numColors φ n) = O_{k, numColors, φ}(1)` independent of `n` and `M`.

Exports `dynQueryCost`, `DynQueryIn`, `dynQueryOpSpec`, and `dynQuery_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Procedure, Cost Function, and Operation Specification -/

section DynQueryDef

/-- Named asymptotic cost function for `dynQuery`: `Q + 1 = O_{k, numColors, φ}(1)` (independent
of `M` and `n`). -/
def dynQueryCost (_M k numColors : ℕ) (φ : MSO2Formula numColors) (_n : ℕ) : ℕ :=
  (witnessDTA (dynEllAut k) numColors φ).numStates + 1

/-- Deterministic steady-state one-free-vertex MSO₂ witness query `dynQuery (b)`. -/
wram_def dynQuery (witExtractP : ℕ) (b) {
  n := mem[b]
  root := mem[b + 8]
  sWit := mem[b + 13]
  qQ := mem[b + 14]
  pWitState := mem[b + 27]
  pWitCtx := mem[b + 29]
  pWitAcc := mem[b + 30]
  pCol := mem[pWitCtx + 5]
  off := root * sWit
  pRow := pWitState + off
  pRootWit := pRow + pCol
  ans := witExtractP(pRootWit, pWitAcc, qQ, n)
  return ans
}

/-- Ghost input bundle for `dynQueryOpSpec`. -/
structure DynQueryIn (numColors : ℕ) where
  hp : ℕ
  b : ℕ
  h : DynHdr
  a : DynTDArrays
  s : ColoredGraph numColors
  m : ℕ
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ

/-- Layer-2 operation specification of `dynQuery` in the `dynRep` memory form:
owns only `DynTDCoreHeap d.b d.h d.a d.s φ` (leaving it completely unchanged; scratch is framed
around it untouched), requires `φ.IsOneFreeVertex`, `DynTDCoreValid`, and
`d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws`, and returns a vertex `o < d.s.n`
satisfying `φ.HoldsOne d.s o`, or `d.s.n` if no vertex satisfies `φ`. -/
noncomputable def dynQueryOpSpec (ws M k numColors : ℕ) (φ : MSO2Formula numColors) :
    Spec (DynQueryIn numColors) where
  pre := fun d args =>
    ⌜args = [d.b] ∧
      φ.IsOneFreeVertex ∧
      DynTDCoreValid M k φ d.h d.a d.s d.D d.nid ∧
      d.hp + dynOpsWsBound M k numColors φ d.s.n < 2 ^ ws⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ
  post := fun d args o =>
    ⌜args = [d.b] ∧
      o ≤ d.s.n ∧
      (o < d.s.n → φ.HoldsOne d.s o) ∧
      (o = d.s.n → ∀ x < d.s.n, ¬ φ.HoldsOne d.s x)⌝ *
    DynTDCoreHeap d.b d.h d.a d.s φ

end DynQueryDef

/-! ## Section 2: Witness Row Layout and Extraction Bridge -/

section DynQueryHelpers

private def dynQueryFrame (h : DynHdr) (a : DynTDArrays) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
  Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
  Assn.list h.pDep a.dep * Assn.list h.pHeight a.height * Assn.list h.pSize a.size *
  Assn.list h.pCmp a.cmp * Assn.list h.pTop a.top * Assn.list h.pClState a.clState *
  Assn.list h.pClCtx [h.cCl, h.ell_aut] * Assn.list h.pFree a.freeStack

private def dynQueryBody {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pWitState a.witState *
  Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
    (witnessDTA (dynEllAut h.k) numColors φ)) *
  Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
  dynQueryFrame h a

private lemma dynQueryHeap_hdr_split {numColors : ℕ} (b : ℕ) (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    DynTDCoreHeap b h a s φ = Assn.list b h.toList * dynQueryBody h a s φ := by
  unfold DynTDCoreHeap dynQueryBody dynQueryFrame
  dsimp only
  ac_rfl

private lemma dynQueryBody_unfold {numColors : ℕ} (h : DynHdr) (a : DynTDArrays)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) :
    dynQueryBody h a s φ =
      Assn.list h.pWitState a.witState *
      Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
        (witnessDTA (dynEllAut h.k) numColors φ)) *
      Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) *
      dynQueryFrame h a := rfl

private lemma dynWitCtxList_hdr_split {ℓ n numColors : ℕ} (p : ℕ)
    (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    Assn.list p (witCtxList ℓ n numColors vcol A) =
      Assn.list p [ℓ, n, numColors, A.numStates, A.init.1, localColCount ℓ,
                   3 ^ (ℓ + 1), 2 ^ numColors] *
      Assn.list (p + 8) (((List.range n).map fun v => (vcol v).1) ++ encodeWitDelta A) := by
  unfold witCtxList
  rw [List.append_assoc, Assn.list_append]
  rfl

private lemma dynLocalColCount_pos (ℓ : ℕ) : 0 < localColCount ℓ := by
  unfold localColCount; exact Nat.pow_pos (Nat.succ_pos ℓ)

private lemma dynHornerDecode_zero (ℓ : ℕ) :
    hornerDecodeLocalCol ℓ 0 = (fun _ => ⟨0, Nat.succ_pos ℓ⟩) := by
  funext i
  apply Fin.ext
  simp [hornerDecodeLocalCol]

private lemma dynHornerLocalCols_eq_cons (ℓ : ℕ) :
    hornerLocalCols ℓ = (fun _ => ⟨0, Nat.succ_pos ℓ⟩) :: (hornerLocalCols ℓ).tail := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (dynLocalColCount_pos ℓ))
  unfold hornerLocalCols
  rw [hp, List.range_succ_eq_map, List.map_cons, dynHornerDecode_zero]
  rfl

/-- Splits `encodeWitState ℓ n Q q` into `base[0..P)`, the zero-colouring witness slice
`wit[π₀, 0..Q)` starting at offset `P = localColCount ℓ`, and the remaining colourings. -/
private lemma dynEncodeWitState_split (ℓ n Q : ℕ) (q : WitnessStateOf ℓ Q) :
    let π0 : LocalCol ℓ := fun _ => ⟨0, Nat.succ_pos ℓ⟩
    let baseL := (hornerLocalCols ℓ).map fun π => (q.base π).1
    let wit0 := (List.finRange Q).map fun s => encodeOptWit n (q.wit π0 s)
    let witTail := (hornerLocalCols ℓ).tail.flatMap fun π =>
      (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)
    encodeWitState ℓ n Q q = baseL ++ wit0 ++ witTail ∧
    baseL.length = localColCount ℓ ∧
    wit0.length = Q := by
  intro π0 baseL wit0 witTail
  refine ⟨?_, ?_, by simp [wit0]⟩
  · unfold encodeWitState
    dsimp only
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [dynHornerLocalCols_eq_cons ℓ]
    rfl
  · simp [baseL, hornerLocalCols]

private lemma dynFlatRow_assn_split {p stride idx cap : ℕ} {xs : List ℕ}
    (hlen : xs.length = cap * stride) (hidx : idx < cap) :
    Assn.list p xs =
      Assn.list p (xs.take (idx * stride)) *
      Assn.list (p + idx * stride) (flatRow xs stride idx) *
      Assn.list (p + idx * stride + stride) (xs.drop ((idx + 1) * stride)) := by
  have h1 : idx * stride + stride = (idx + 1) * stride := by ring
  have hle1 : idx * stride ≤ xs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (le_of_lt hidx)
  have hle2 : (idx + 1) * stride ≤ xs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride hidx
  have hxs : xs = xs.take (idx * stride) ++ flatRow xs stride idx ++ xs.drop ((idx + 1) * stride) := by
    unfold flatRow
    rw [List.append_assoc, ← h1, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen_t : (xs.take (idx * stride)).length = idx * stride := by
    rw [List.length_take]; wr_omega
  have hlen_r : (flatRow xs stride idx).length = stride := by
    unfold flatRow; rw [List.length_take, List.length_drop]; wr_omega
  conv_lhs => rw [hxs]
  rw [Assn.list_append, Assn.list_append, List.length_append, hlen_t, hlen_r, Nat.add_assoc]

private lemma dynEncodeWitState_assn_split (p ℓ n Q : ℕ) (q : WitnessStateOf ℓ Q) :
    let π0 : LocalCol ℓ := fun _ => ⟨0, Nat.succ_pos ℓ⟩
    let baseL := (hornerLocalCols ℓ).map fun π => (q.base π).1
    let wit0 := (List.finRange Q).map fun s => encodeOptWit n (q.wit π0 s)
    let witTail := (hornerLocalCols ℓ).tail.flatMap fun π =>
      (List.finRange Q).map fun s => encodeOptWit n (q.wit π s)
    Assn.list p (encodeWitState ℓ n Q q) =
      Assn.list p baseL *
      Assn.list (p + localColCount ℓ) wit0 *
      Assn.list (p + localColCount ℓ + Q) witTail := by
  intro π0 baseL wit0 witTail
  obtain ⟨hsplit, hblen, hwlen⟩ := dynEncodeWitState_split ℓ n Q q
  rw [hsplit, Assn.list_append, Assn.list_append, List.length_append, hblen, hwlen, Nat.add_assoc]

/-- End-to-end semantic bridge from `witExtractModel` on the root witness slice `wit0` and
`acceptTableList A` to the three postconditions of `dynQuerySpec`, via
`witExtractModel_eq_extractWitnessOf` and `horner_claim_B_2`. -/
private theorem dynQuery_extract_correct {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    (hφ : φ.IsOneFreeVertex)
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid) :
    let ℓ := dynEllAut k
    let A := witnessDTA ℓ numColors φ
    let BG : BoundariedGraph :=
      ⟨s.adj, Finset.range s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let qRoot := (hornerWitnessAutomaton ℓ numColors s.colorMask φ).run
      (hornerWitnessAutomaton_isSymmetric _ _ _ _)
      (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hv.isAnn, Finset.empty_subset _, rfl⟩
      hv.isBin D.tree.root
    let π0 : LocalCol ℓ := fun _ => ⟨0, Nat.succ_pos ℓ⟩
    let wit0 := (List.finRange A.numStates).map fun t => encodeOptWit s.n (qRoot.wit π0 t)
    let o := witExtractModel s.n wit0 (acceptTableList A) (acceptTableList A).length
    o ≤ s.n ∧
    (o < s.n → φ.HoldsOne s o) ∧
    (o = s.n → ∀ x < s.n, ¬ φ.HoldsOne s x) := by
  intro ℓ A BG qRoot π0 wit0 o
  have hacc_len : (acceptTableList A).length = A.numStates := by
    simp [acceptTableList]
  have hst := hv.witRep.state_eq D.tree.root
  have hwit_lt : ∀ t : Fin A.numStates, ∀ a0, qRoot.wit π0 t = some a0 → a0 < s.n :=
    fun t a0 hq => hst.2 π0 t a0 hq
  have hwit_getD : ∀ t : Fin A.numStates,
      wit0.getD t.1 s.n = encodeOptWit s.n (qRoot.wit π0 t) := fun t => by
    rw [List.getD_eq_getElem _ _ (by simp [wit0])]
    simp [wit0]
  have hacc_getD : ∀ t : Fin A.numStates,
      (acceptTableList A).getD t.1 0 = if A.accept t = true then 1 else 0 := fun t => by
    rw [List.getD_eq_getElem _ _ (by simp [acceptTableList])]
    simp [acceptTableList]
  have ho_eq : o = encodeOptWit s.n (extractWitnessOf A qRoot) := by
    dsimp only [o]
    rw [hacc_len]
    exact witExtractModel_eq_extractWitnessOf qRoot hwit_lt wit0 (acceptTableList A)
      hwit_getD hacc_getD
  have hW : (BoundariedTD.ofAnnotatedTD D).toRootedTD.WidthAtMost ℓ := fun w =>
    le_trans (hv.width_le w) (by unfold ℓ dynEllAut; wr_omega)
  have hrun := (hornerWitnessAutomaton ℓ numColors s.colorMask φ).run_isRun
    (hornerWitnessAutomaton_isSymmetric _ _ _ _)
    (BoundariedTD.ofAnnotatedTD D) (BG := BG) ⟨hv.isAnn, Finset.empty_subset _, rfl⟩ hv.isBin
  have hB2 := horner_claim_B_2 s hφ (BG := BG) rfl rfl rfl
    (BT := BoundariedTD.ofAnnotatedTD D) ⟨hv.isAnn, Finset.empty_subset _, rfl⟩ hv.isBin hW hrun
  change (∀ a0 : ℕ, extractWitnessOf A qRoot = some a0 ↔
      a0 < s.n ∧ φ.HoldsOne s a0 ∧ ∀ b < a0, ¬ φ.HoldsOne s b) ∧
    (extractWitnessOf A qRoot = none ↔ ∀ a0 < s.n, ¬ φ.HoldsOne s a0) at hB2
  rw [ho_eq]
  cases hext : extractWitnessOf A qRoot with
  | none =>
    simp only [encodeOptWit]
    refine ⟨le_rfl, fun hlt => absurd hlt (lt_irrefl _), fun _ => hB2.2.mp hext⟩
  | some a0 =>
    simp only [encodeOptWit]
    have ha0 := (hB2.1 a0).mp hext
    refine ⟨le_of_lt ha0.1, fun _ => ha0.2.1, fun heq => absurd heq (Nat.ne_of_lt ha0.1)⟩

private lemma dynQuery_ws_facts {numColors ws M k n : ℕ} {φ : MSO2Formula numColors} {hp : ℕ}
    (hM : 1 ≤ M) (hws : hp + dynOpsWsBound M k numColors φ n < 2 ^ ws) :
    let ell := dynEllAut k
    let cap := dynCap M k n
    let Q := (witnessDTA ell numColors φ).numStates
    let Swit := dynSwit k Q
    cap * Swit < 2 ^ ws ∧
    n < 2 ^ ws ∧
    Q + 16 < 2 ^ ws := by
  intro ell cap Q Swit
  have hbound : dynOpsWsBound M k numColors φ n < 2 ^ ws := by wr_omega
  unfold dynOpsWsBound at hbound
  dsimp only at hbound
  have hcap_pos : 4 ≤ cap := dynCap_pos M k n
  have hn_lt_cap : n < cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    wr_omega
  change cap + cap * (dynBagCap k * dynBagCap k) + cap * dynScl k + cap * Swit +
    3 * dynBagCap k + clAutWrapScrWords (leanSmallClosureC k) ell + witEvalScrWords ell +
    leanHeightLimitLin M k n + 2 * leanSmallClosureC k * (cap + 1) + n + 2 ^ numColors +
    3 ^ dynBagCap k + treeAlphabetSize ell (2 ^ numColors) 1 * 2 * Q * Q + Q + 256 <
    2 ^ ws at hbound
  generalize 2 ^ numColors = p2 at hbound
  generalize 3 ^ dynBagCap k = p3 at hbound
  refine ⟨by wr_omega, by wr_omega, by wr_omega⟩

end DynQueryHelpers

/-! ## Section 3: Main Verification Theorems (`dynQuery_meets`) -/

section DynQueryProof

set_option maxHeartbeats 600000 in
/-- Exact correctness and cost bound of `dynQuery` given a verified `witExtract` callee. -/
theorem dynQuery_meets {ws M k numColors : ℕ} (φ : MSO2Formula numColors)
    {prog : Program} {f witExtractP K1 : ℕ}
    (hp : prog.procs[f]? = some (dynQuery witExtractP))
    (hExt : Meets ws prog witExtractP
      ((witExtractSpec ws).withCost fun (_, _, accL) _ => K1 * (accL.length + 1))) :
    Meets ws prog f ((dynQueryOpSpec ws M k numColors φ).withCost fun d _ =>
      (K1 + 120) * dynQueryCost M k numColors φ d.s.n) := by
  sep_enter d with hφ hvalid hws_hp
  have hM : 1 ≤ M := hvalid.one_le_M
  have hws_all :
      dynCap M k d.s.n * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates < 2 ^ ws ∧
      d.s.n < 2 ^ ws ∧
      (witnessDTA (dynEllAut k) numColors φ).numStates + 16 < 2 ^ ws :=
    dynQuery_ws_facts hM hws_hp
  clear hws_hp
  -- Extract `hb_end` with `dynQueryBody` folded (only 2 live atoms)
  sep_apply (dynQueryHeap_hdr_split d.b d.h d.a d.s φ)
  have htoList_len : d.h.toList.length = 36 := d.h.toList_length
  sep_words
  have hb_end : d.b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2
  -- Step through 7 header loads with only 2 live atoms and no heavy bounds in context
  sep_step -- n := mem[b]
  have hn1 : n = d.h.n := hn; subst hn1
  sep_step -- root := mem[b + 8]
  have hroot1 : root = d.h.root := hroot; subst hroot1
  sep_step -- sWit := mem[b + 13]
  have hsWit1 : sWit = d.h.Swit := hsWit; subst hsWit1
  sep_step -- qQ := mem[b + 14]
  have hqQ1 : qQ = d.h.Q := hqQ; subst hqQ1
  sep_step -- pWitState := mem[b + 27]
  have hpWS1 : pWitState = d.h.pWitState := hpWitState; subst hpWS1
  sep_step -- pWitCtx := mem[b + 29]
  have hpWC1 : pWitCtx = d.h.pWitCtx := hpWitCtx; subst hpWC1
  sep_step -- pWitAcc := mem[b + 30]
  have hpWA1 : pWitAcc = d.h.pWitAcc := hpWitAcc; subst hpWA1
  -- Unfold `dynQueryBody` (5 atoms: header, pWitState, pWitCtx, pWitAcc, frame)
  sep_apply (dynQueryBody_unfold d.h d.a d.s φ)
  sep_apply (dynWitCtxList_hdr_split d.h.pWitCtx d.s.colorMask
    (witnessDTA (dynEllAut d.h.k) numColors φ))
  sep_words
  have hpWitState_end_raw : d.a.witState ≠ [] → d.h.pWitState + d.a.witState.length ≤ 2 ^ ws :=
    hwords_2
  have hpWitCtx_5 : d.h.pWitCtx + 5 < 2 ^ ws := by
    have h1 : ([dynEllAut d.h.k, d.s.n, numColors,
        (witnessDTA (dynEllAut d.h.k) numColors φ).numStates,
        (witnessDTA (dynEllAut d.h.k) numColors φ).init.1,
        localColCount (dynEllAut d.h.k), 3 ^ (dynEllAut d.h.k + 1), 2 ^ numColors] : List ℕ).length = 8 := rfl
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8
  -- Load `pCol := mem[pWitCtx + 5]` (`localColCount (dynEllAut d.h.k)`) from the 8-word header
  sep_step -- pCol := mem[pWitCtx + 5]
  -- Now unpack only the needed scalar parameters
  obtain ⟨hn, hk, _, _, _, _, hcap, _, _, _, _, hSwit, hQ, _⟩ := hvalid.params
  wr_set ℓ := dynEllAut k
  wr_set A := witnessDTA ℓ numColors φ
  have hpCol_eq : pCol = localColCount ℓ := by
    have h5 : pCol = localColCount (dynEllAut d.h.k) := hpCol
    rw [h5, hk]
  clear hpCol
  have hQ_pos : 1 ≤ A.numStates := Nat.pos_of_ne_zero (Fin.pos A.init).ne'
  have hP_pos : 1 ≤ localColCount ℓ := dynLocalColCount_pos ℓ
  have hSwit_pos : 1 ≤ d.h.Swit := by
    rw [hSwit]; unfold dynSwit; exact Nat.mul_pos hP_pos (by wr_omega)
  have hcap_pos : 4 ≤ d.h.cap := by rw [hcap]; exact dynCap_pos M k d.s.n
  have hwit_len : d.a.witState.length = d.h.cap * d.h.Swit := by
    rw [hSwit]; exact hvalid.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.2
  have hpWitState_end : d.h.pWitState + d.h.cap * d.h.Swit ≤ 2 ^ ws := by
    have hpos : 0 < d.a.witState.length := by rw [hwit_len]; exact Nat.mul_pos (by wr_omega) hSwit_pos
    have := hpWitState_end_raw (List.ne_nil_of_length_pos hpos)
    wr_omega
  -- Root index and arithmetic bounds
  have hroot_eq : d.h.root = d.nid d.D.tree.root := hvalid.witRep.root_eq
  have hroot_lt : d.h.root < d.h.cap := by rw [hroot_eq]; exact hvalid.witRep.nid_lt d.D.tree.root
  have hmul_le : (d.h.root + 1) * d.h.Swit ≤ d.h.cap * d.h.Swit :=
    Nat.mul_le_mul_right d.h.Swit hroot_lt
  have hP_lt_Swit : pCol < d.h.Swit := by
    rw [hpCol_eq, hSwit]; unfold dynSwit
    have h2 : 2 ≤ 1 + A.numStates := by wr_omega
    calc localColCount ℓ = localColCount ℓ * 1 := (Nat.mul_one _).symm
      _ < localColCount ℓ * (1 + A.numStates) := Nat.mul_lt_mul_of_pos_left (by wr_omega) hP_pos
  have hoff_lt_ws : d.h.root * d.h.Swit < 2 ^ ws := by
    have h1 : d.h.root * d.h.Swit ≤ d.h.cap * d.h.Swit :=
      Nat.mul_le_mul_right d.h.Swit (le_of_lt hroot_lt)
    have h2 : d.h.cap * d.h.Swit < 2 ^ ws := by rw [hcap, hSwit]; exact hws_all.1
    wr_omega
  have hpRow_lt_ws : d.h.pWitState + d.h.root * d.h.Swit < 2 ^ ws := by
    have : d.h.root * d.h.Swit + d.h.Swit = (d.h.root + 1) * d.h.Swit := by ring
    wr_omega
  have hpRootWit_lt_ws : d.h.pWitState + d.h.root * d.h.Swit + pCol < 2 ^ ws := by
    have : d.h.root * d.h.Swit + d.h.Swit = (d.h.root + 1) * d.h.Swit := by ring
    wr_omega
  -- Pre-prove witness row and call preconditions before clearing heavy equalities
  -- Bind `qRoot`, `wit0`, `accL` as opaque free variables so `sep_apply`/`sep_step` never unfold them
  let BG : BoundariedGraph :=
    ⟨d.s.adj, Finset.range d.s.n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨qRoot, hqRoot⟩ : ∃ q : WitnessStateOf ℓ A.numStates,
      q = (hornerWitnessAutomaton ℓ numColors d.s.colorMask φ).run
        (hornerWitnessAutomaton_isSymmetric _ _ _ _)
        (BoundariedTD.ofAnnotatedTD d.D) (BG := BG) ⟨hvalid.isAnn, Finset.empty_subset _, rfl⟩
        hvalid.isBin d.D.tree.root := ⟨_, rfl⟩
  let π0 : LocalCol ℓ := fun _ => ⟨0, Nat.succ_pos ℓ⟩
  obtain ⟨wit0, hwit0_def⟩ : ∃ l : List ℕ,
      l = (List.finRange A.numStates).map fun t => encodeOptWit d.s.n (qRoot.wit π0 t) := ⟨_, rfl⟩
  obtain ⟨accL, haccL_def⟩ : ∃ l : List ℕ, l = acceptTableList A := ⟨_, rfl⟩
  have hrow_eq : flatRow d.a.witState d.h.Swit d.h.root = encodeWitState ℓ d.s.n A.numStates qRoot := by
    rw [hSwit, hroot_eq, hqRoot]
    exact (hvalid.witRep.state_eq d.D.tree.root).1
  have hacc_hk : Assn.list d.h.pWitAcc (acceptTableList (witnessDTA (dynEllAut d.h.k) numColors φ)) =
      Assn.list d.h.pWitAcc accL := by
    rw [haccL_def]; dsimp only [A, ℓ]; rw [hk]
  have hacc_len : accL.length = A.numStates := by rw [haccL_def]; simp [acceptTableList]
  have hwit0_len : wit0.length = accL.length := by rw [hwit0_def, hacc_len]; simp
  have hqQ_eq : d.h.Q = accL.length := by rw [hQ, hacc_len]
  have hn_ws : d.s.n < 2 ^ ws := hws_all.2.1
  have hacc_ws : accL.length + 16 < 2 ^ ws := by rw [hacc_len]; exact hws_all.2.2
  have hcorr :
      let o := witExtractModel d.s.n wit0 accL accL.length
      o ≤ d.s.n ∧ (o < d.s.n → φ.HoldsOne d.s o) ∧ (o = d.s.n → ∀ x < d.s.n, ¬ φ.HoldsOne d.s x) := by
    rw [hwit0_def, haccL_def, hqRoot]
    exact dynQuery_extract_correct hφ hvalid
  have hcost_nat : K1 * (accL.length + 1) + 120 ≤
      (K1 + 120) * dynQueryCost M k numColors φ d.s.n := by
    unfold dynQueryCost
    rw [hacc_len]
    have : 1 ≤ A.numStates + 1 := by wr_omega
    have h1 : 120 ≤ 120 * (A.numStates + 1) := Nat.le_mul_of_pos_right 120 (by wr_omega)
    have h2 : (K1 + 120) * (A.numStates + 1) = K1 * (A.numStates + 1) + 120 * (A.numStates + 1) := by
      ring
    change K1 * (A.numStates + 1) + 120 ≤ (K1 + 120) * (A.numStates + 1)
    wr_omega
  obtain ⟨baseL, hbaseL_def⟩ : ∃ l : List ℕ,
      l = (hornerLocalCols ℓ).map fun π => (qRoot.base π).1 := ⟨_, rfl⟩
  obtain ⟨witTail, hwitTail_def⟩ : ∃ l : List ℕ,
      l = (hornerLocalCols ℓ).tail.flatMap fun π =>
        (List.finRange A.numStates).map fun s => encodeOptWit d.s.n (qRoot.wit π s) := ⟨_, rfl⟩
  have henc_split :
      Assn.list (d.h.pWitState + d.h.root * d.h.Swit) (encodeWitState ℓ d.s.n A.numStates qRoot) =
        Assn.list (d.h.pWitState + d.h.root * d.h.Swit) baseL *
        Assn.list (d.h.pWitState + d.h.root * d.h.Swit + pCol) wit0 *
        Assn.list (d.h.pWitState + d.h.root * d.h.Swit + pCol + A.numStates) witTail := by
    rw [hpCol_eq, hbaseL_def, hwit0_def, hwitTail_def]
    exact dynEncodeWitState_assn_split (d.h.pWitState + d.h.root * d.h.Swit) ℓ d.s.n A.numStates qRoot
  clear hcap hSwit hQ hws_all hcap_pos hP_pos hSwit_pos hQ_pos hmul_le hP_lt_Swit
    hpWitState_end_raw hpWitState_end hk hqRoot hwit0_def haccL_def hacc_len hpCol_eq
    hbaseL_def hwitTail_def
  sep_step -- off := root * sWit
  have hoff1 : off = d.h.root * d.h.Swit := hoff; subst hoff1
  sep_step -- pRow := pWitState + off
  have hpRow1 : pRow = d.h.pWitState + d.h.root * d.h.Swit := hpRow; subst hpRow1
  sep_step -- pRootWit := pRow + pCol
  have hpRW1 : pRootWit = d.h.pWitState + d.h.root * d.h.Swit + pCol := hpRootWit
  subst hpRW1
  -- Split `a.witState` at row `root` and offset `pCol`
  sep_apply (dynFlatRow_assn_split hwit_len hroot_lt)
  sep_apply (show Assn.list (d.h.pWitState + d.h.root * d.h.Swit)
      (flatRow d.a.witState d.h.Swit d.h.root) =
    Assn.list (d.h.pWitState + d.h.root * d.h.Swit) (encodeWitState ℓ d.s.n A.numStates qRoot) from
    congrArg _ hrow_eq)
  sep_apply henc_split
  sep_apply hacc_hk
  -- Call `ans := witExtractP(pRootWit, pWitAcc, qQ, n)`
  sep_step from (d.s.n, wit0, accL)
  -- Rejoin `a.witState` and `DynTDCoreHeap`, then return `ans` directly via `SE.ret`
  apply SE.ret (EvalsTo.reg 12) rfl rfl
  refine le_trans (le_of_eq (mul_comm _ _)) (Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc ?_))
  · have hans_ret : (Outcome.returned (argRegs
        [d.b, d.h.n, d.h.root, d.h.Swit, d.h.Q, d.h.pWitState, d.h.pWitCtx, d.h.pWitAcc, pCol,
          d.h.root * d.h.Swit, d.h.pWitState + d.h.root * d.h.Swit,
          d.h.pWitState + d.h.root * d.h.Swit + pCol, ans] 12)).value =
        witExtractModel d.s.n wit0 accL accL.length := hans
    rw [hans_ret]
    refine Assn.le_pure_mul ⟨rfl, hcorr.1, hcorr.2.1, hcorr.2.2⟩ (le_of_eq ?_)
    rw [dynQueryHeap_hdr_split, dynQueryBody_unfold, hacc_hk,
      dynWitCtxList_hdr_split d.h.pWitCtx d.s.colorMask (witnessDTA (dynEllAut d.h.k) numColors φ)]
    rw [dynFlatRow_assn_split hwit_len hroot_lt, hrow_eq, henc_split]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ac_rfl
  · have hZ := Nat.cast_le (α := ℤ).mpr hcost_nat
    dsimp only [Expr.size]
    push_cast at hZ ⊢
    wr_linarith only [hZ]

end DynQueryProof

end MinorDecomp.Dyn
