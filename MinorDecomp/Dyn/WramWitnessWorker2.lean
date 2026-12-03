module

public import MinorDecomp.Dyn.WramWitnessWorkers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Binary Witness Automaton Worker (`witEvalOnePi2Rows` & `witEvalOnePi2`)

Splits the binary single-colouring worker into:
* `witEvalOnePi2Rows`: applies `witUpdateBorn`, `witUpdateChild1` (arity 2), and `witUpdateChild2`
  to flat witness rows (`O(|born| * (|codes| + 1) + Q + 1)`);
* `witEvalOnePi2`: computes both child local-colouring restrictions, merges their base states via
  `codeGlue`, writes `pOutBase`, and invokes `witEvalOnePi2Rows` (`O(B^3 + Q + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramWitEvalWorker2

/-- Pure three-stage witness-row update model for a binary node (`born`, `child1`, `child2`). -/
def witRows2Model (born codes delta witC1 witC2 initRow : List ℕ)
    (Q qInit pow3 bagCode qL0 qB1 qB2 qR0 n : ℕ) : List ℕ :=
  let r1 := applyWitUpdates initRow (bornUpdList born codes delta Q qInit bagCode qR0 born.length)
  let r2 := applyWitUpdates r1 (child1UpdList 2 witC1 delta Q pow3 bagCode qL0 qB2 n Q)
  applyWitUpdates r2 (child2UpdList witC2 delta Q pow3 bagCode qL0 qB1 n Q)

structure WitRows2In where
  σ : ℕ
  Q : ℕ
  qInit : ℕ
  pow3 : ℕ
  bagCode : ℕ
  qL0 : ℕ
  qB1 : ℕ
  qB2 : ℕ
  qR0 : ℕ
  n : ℕ
  born : List ℕ
  codes : List ℕ
  delta : List ℕ
  witC1 : List ℕ
  witC2 : List ℕ
  initRow : List ℕ

wram_def witEvalOnePi2Rows (updBornP updC1P updC2P : ℕ)
    (pBornVerts, nBorn, pCodes, nItems, pWitC1, pWitC2, pDelta,
     Q, qInit, pow3, bagCode, qL0, qB1, qB2, qR0, n, pOutWitRow) {
  _r := updBornP(pBornVerts, nBorn, pCodes, nItems, pDelta, Q, qInit, bagCode, qR0, pOutWitRow)
  _r := updC1P(2, pWitC1, pDelta, Q, pow3, bagCode, qL0, qB2, n, pOutWitRow)
  _r := updC2P(pWitC2, pDelta, Q, pow3, bagCode, qL0, qB1, n, pOutWitRow)
  return 0
}

def witEvalOnePi2RowsSpec (ws : ℕ) : Spec WitRows2In where
  pre := fun d args =>
    ⨆ (pBornVerts : ℕ) (pCodes : ℕ) (pWitC1 : ℕ) (pWitC2 : ℕ) (pDelta : ℕ) (pOutWitRow : ℕ),
      ⌜args = [pBornVerts, d.born.length, pCodes, d.codes.length, pWitC1, pWitC2, pDelta,
          d.Q, d.qInit, d.pow3, d.bagCode, d.qL0, d.qB1, d.qB2, d.qR0, d.n, pOutWitRow] ∧
        d.delta.length = d.σ * 2 * d.Q * d.Q ∧
        d.witC1.length = d.Q ∧ d.witC2.length = d.Q ∧ d.initRow.length = d.Q ∧
        d.qInit < d.Q ∧ d.pow3 < d.σ ∧ d.bagCode < d.σ ∧
        d.qL0 < d.Q ∧ d.qB1 < d.Q ∧ d.qB2 < d.Q ∧ d.qR0 < d.Q ∧
        (∀ c ∈ d.codes, c < d.σ) ∧ (∀ v ∈ d.delta, v < d.Q) ∧
        d.n + d.born.length + d.codes.length + d.σ * 2 * d.Q * d.Q + 48 < 2 ^ ws⌝ *
      Assn.list pBornVerts d.born *
      Assn.list pCodes d.codes *
      Assn.list pWitC1 d.witC1 *
      Assn.list pWitC2 d.witC2 *
      Assn.list pDelta d.delta *
      Assn.list pOutWitRow d.initRow
  post := fun d args o =>
    ⨆ (pBornVerts : ℕ) (pCodes : ℕ) (pWitC1 : ℕ) (pWitC2 : ℕ) (pDelta : ℕ) (pOutWitRow : ℕ),
      ⌜args = [pBornVerts, d.born.length, pCodes, d.codes.length, pWitC1, pWitC2, pDelta,
          d.Q, d.qInit, d.pow3, d.bagCode, d.qL0, d.qB1, d.qB2, d.qR0, d.n, pOutWitRow] ∧ o = 0⌝ *
      Assn.list pBornVerts d.born *
      Assn.list pCodes d.codes *
      Assn.list pWitC1 d.witC1 *
      Assn.list pWitC2 d.witC2 *
      Assn.list pDelta d.delta *
      Assn.list pOutWitRow (witRows2Model d.born d.codes d.delta d.witC1 d.witC2 d.initRow
        d.Q d.qInit d.pow3 d.bagCode d.qL0 d.qB1 d.qB2 d.qR0 d.n)

set_option maxHeartbeats 400000 in
theorem witEvalOnePi2Rows_meets {ws : ℕ} {prog : Program} {f updBornP updC1P updC2P : ℕ}
    (hp : prog.procs[f]? = some (witEvalOnePi2Rows updBornP updC1P updC2P))
    (hborn : Meets ws prog updBornP ((witUpdateBornSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 60))
    (hc1 : Meets ws prog updC1P ((witUpdateChild1Spec ws).withCost fun d _ => 170 * d.Q + 60))
    (hc2 : Meets ws prog updC2P ((witUpdateChild2Spec ws).withCost fun d _ => 160 * d.Q + 60)) :
    Meets ws prog f ((witEvalOnePi2RowsSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 330 * d.Q + 260) := by
  sep_enter d with hdel hwc1 hwc2 hinit hqi hpow hbag hqL hq1 hq2 hqR hcd hdlt hws
  sep_words
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hws1 : d.born.length + d.codes.length + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws := by wr_omega
  have hws2 : d.n + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws := by wr_omega
  sep_step from (⟨d.σ, d.Q, d.qInit, d.bagCode, d.qR0, d.born, d.codes, d.delta, d.initRow⟩ : WitUpdBornIn)
  let r1 := applyWitUpdates d.initRow (bornUpdList d.born d.codes d.delta d.Q d.qInit d.bagCode d.qR0 d.born.length)
  have hr1_len : r1.length = d.Q := by rw [applyWitUpdates_length, hinit]
  sep_step from (⟨2, d.σ, d.Q, d.pow3, d.bagCode, d.qL0, d.qB2, d.n, d.witC1, d.delta, r1⟩ : WitUpdChild1In)
  let r2 := applyWitUpdates r1 (child1UpdList 2 d.witC1 d.delta d.Q d.pow3 d.bagCode d.qL0 d.qB2 d.n d.Q)
  have hr2_len : r2.length = d.Q := by rw [applyWitUpdates_length, hr1_len]
  sep_step from (⟨d.σ, d.Q, d.pow3, d.bagCode, d.qL0, d.qB1, d.n, d.witC2, d.delta, r2⟩ : WitUpdChild2In)
  sep_step -- return 0

/-- Binary single-colouring worker calling `restrictP` twice and `rows2P` (`witEvalOnePi2Rows`). -/
wram_def witEvalOnePi2 (restrictP rows2P : ℕ)
    (pBagX, lenB, pColBag, pAdh1, k1, pAdh2, k2, B, pSt, pState1, pState2, P,
     pDelta, Q, qInit, pow3, bagCode, qL0, n,
     pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow) {
  idx1 := restrictP(pBagX, lenB, pColBag, pAdh1, k1, B, pSt)
  qB1 := mem[pState1 + idx1]
  pWitC1 := pState1 + P + idx1 * Q
  idx2 := restrictP(pBagX, lenB, pColBag, pAdh2, k2, B, pSt)
  qB2 := mem[pState2 + idx2]
  pWitC2 := pState2 + P + idx2 * Q
  mIdx := ((pow3 * 2) * Q + qB1) * Q + qB2
  qR0 := mem[pDelta + mIdx]
  bIdx := ((bagCode * 2) * Q + qL0) * Q + qR0
  qOut := mem[pDelta + bIdx]
  mem[pOutBase] := qOut
  _r := rows2P(pBornVerts, nBorn, pCodes, nItems, pWitC1, pWitC2, pDelta,
               Q, qInit, pow3, bagCode, qL0, qB1, qB2, qR0, n, pOutWitRow)
  return 0
}

def witEvalOnePi2Spec (ws ℓ numColors : ℕ) : Spec (WitEvalOnePiIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pColBag : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ) (pSt : ℕ) (pState1 : ℕ) (pState2 : ℕ)
      (pDelta : ℕ) (pBornVerts : ℕ) (pCodes : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ),
      let B := ℓ + 1
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      let Q := d.A.numStates
      let P := localColCount ℓ
      let S := P * (1 + Q)
      let π := hornerDecodeLocalCol ℓ d.idx
      let colMap := extendLocalCol ℓ d.HB.verts d.X π
      let born := (d.HB.verts \ d.X).sort (· ≤ ·)
      let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X d.HB.edges colMap
      let codes := items.map fun p => p.2.1
      let bagCode := (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1
      let qL0 := (runChain d.A (items.map fun p => (p.2, fun _ => false))).1
      ⌜args = [pBagX, d.HB.verts.card, pColBag, pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, B, pSt,
          pState1, pState2, P, pDelta, Q, d.A.init.1, 3 ^ B, bagCode, qL0, d.n,
          pBornVerts, born.length, pCodes, codes.length, pOutBase, pOutWitRow] ∧
        d.arity = 2 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.X ⊆ d.HB.verts ∧ d.Y₁ ⊆ d.HB.verts ∧ d.Y₂ ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧ d.idx < P ∧
        (∀ π' t a, d.q₁.wit π' t = some a → a < d.n) ∧
        (∀ π' t a, d.q₂.wit π' t = some a → a < d.n) ∧
        d.n + S + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      Assn.block pSt B *
      Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) *
      Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      Assn.block pOutBase 1 *
      Assn.list pOutWitRow (List.replicate Q d.n)
  post := fun d args o =>
    ⨆ (pBagX : ℕ) (pColBag : ℕ) (pAdh1 : ℕ) (pAdh2 : ℕ) (pSt : ℕ) (pState1 : ℕ) (pState2 : ℕ)
      (pDelta : ℕ) (pBornVerts : ℕ) (pCodes : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ),
      let B := ℓ + 1
      let Q := d.A.numStates
      let P := localColCount ℓ
      let π := hornerDecodeLocalCol ℓ d.idx
      let colMap := extendLocalCol ℓ d.HB.verts d.X π
      let born := (d.HB.verts \ d.X).sort (· ≤ ·)
      let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X d.HB.edges colMap
      let codes := items.map fun p => p.2.1
      let bagCode := (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1
      let qL0 := (runChain d.A (items.map fun p => (p.2, fun _ => false))).1
      let qOut := witOrderedResult d
      ⌜args = [pBagX, d.HB.verts.card, pColBag, pAdh1, d.Y₁.card, pAdh2, d.Y₂.card, B, pSt,
          pState1, pState2, P, pDelta, Q, d.A.init.1, 3 ^ B, bagCode, qL0, d.n,
          pBornVerts, born.length, pCodes, codes.length, pOutBase, pOutWitRow] ∧ o = 0⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.list pAdh2 (d.Y₂.sort (· ≤ ·)) *
      Assn.block pSt B *
      Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) *
      Assn.list pState2 (encodeWitState ℓ d.n Q d.q₂) *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      (pOutBase ↦ (qOut.base π).1) *
      Assn.list pOutWitRow ((List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit π s))

/-- Pure correspondence connecting `witRows2Model` to `witOrderedResult` for `d.arity = 2`. -/
lemma witRows2Model_eq_ordered {ℓ numColors : ℕ} (d : WitEvalOnePiIn ℓ numColors)
    (har2 : d.arity = 2)
    (hB_lt : ∀ v ∈ d.HB.verts, v < d.n)
    (hq1_lt : ∀ π' t a, d.q₁.wit π' t = some a → a < d.n)
    (hq2_lt : ∀ π' t a, d.q₂.wit π' t = some a → a < d.n) :
    let B := ℓ + 1
    let Q := d.A.numStates
    let π := hornerDecodeLocalCol ℓ d.idx
    let colMap := extendLocalCol ℓ d.HB.verts d.X π
    let π₁ := restrictLocalCol ℓ d.Y₁ colMap
    let π₂ := restrictLocalCol ℓ d.Y₂ colMap
    let born := (d.HB.verts \ d.X).sort (· ≤ ·)
    let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X d.HB.edges colMap
    let codes := items.map fun p => p.2.1
    let bagCodeFin := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)
    let qL0Fin := runChain d.A (items.map fun p => (p.2, fun _ => false))
    let cm := codeGlue ℓ (2 ^ numColors) 1
    let qR0Fin := d.A.delta (cm, fun _ => false) (d.q₁.base π₁) (d.q₂.base π₂)
    witRows2Model born codes (encodeWitDelta d.A)
      ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s))
      ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₂.wit π₂ s))
      (List.replicate Q d.n)
      Q d.A.init.1 (3 ^ B) bagCodeFin.1 qL0Fin.1 (d.q₁.base π₁).1 (d.q₂.base π₂).1 qR0Fin.1 d.n =
      (List.finRange Q).map fun s => encodeOptWit d.n ((witOrderedResult d).wit π s) := by
  intro B Q π colMap π₁ π₂ born items codes bagCodeFin qL0Fin cm qR0Fin
  unfold witRows2Model
  let bornFn : Fin Q → Option ℕ := fun s =>
    optMinList (born.map fun v =>
      if d.A.delta (bagCodeFin, fun _ => false) (runChainMark d.A v items) qR0Fin = s
      then some v else none)
  have hborn_row_eq : applyWitUpdates (List.replicate Q d.n)
      (bornUpdList born codes (encodeWitDelta d.A) Q d.A.init.1 bagCodeFin.1 qR0Fin.1 born.length) =
      (List.finRange Q).map fun s => encodeOptWit d.n (bornFn s) := by
    apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_replicate, List.length_map, List.length_finRange])
    intro i hi1 hi2
    have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
    simpa [bornFn, born, items, codes, bagCodeFin, Q, List.getElem_map, List.getElem_finRange] using
      applyWitUpdates_born_eq (vcol := d.vcol) d.A d.HB.verts d.X d.HB.edges colMap qR0Fin hB_lt ⟨i, hiQ⟩
  have hbornFn_lt : ∀ s a, bornFn s = some a → a < d.n := fun s => by
    refine optMinList_lt _ fun x hx => ?_
    rw [List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
    intro c hc; split_ifs at hc
    have hvc : v = c := Option.some.inj hc
    subst hvc; exact hB_lt v (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1
  let after1Fn : Fin Q → Option ℕ := fun s =>
    optMin (bornFn s) (optMinList ((List.finRange Q).map fun s₁ =>
      if d.A.delta (bagCodeFin, fun _ => false) qL0Fin (d.A.delta (cm, fun _ => false) s₁ (d.q₂.base π₂)) = s
      then d.q₁.wit π₁ s₁ else none))
  have hafter1_row_eq : applyWitUpdates ((List.finRange Q).map fun s => encodeOptWit d.n (bornFn s))
      (child1UpdList 2 ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s))
        (encodeWitDelta d.A) Q (3 ^ B) bagCodeFin.1 qL0Fin.1 (d.q₂.base π₂).1 d.n Q) =
      (List.finRange Q).map fun s => encodeOptWit d.n (after1Fn s) := by
    apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_map, List.length_map])
    intro i hi1 hi2
    have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
    have hc1_eq := applyWitUpdates_child1_eq (vcol := d.vcol) d.A 2 (Or.inr rfl) d.HB.verts d.X d.HB.edges colMap
      (d.q₂.base π₂) (d.q₁.wit π₁) (fun s => hq1_lt π₁ s) bornFn hbornFn_lt ⟨i, hiQ⟩
    simpa [after1Fn, cm, List.getElem_map, List.getElem_finRange] using hc1_eq
  have hafter1Fn_lt : ∀ s a, after1Fn s = some a → a < d.n := fun s =>
    optMin_lt (hbornFn_lt s) (optMinList_lt _ fun x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨s₁, _, rfl⟩
      intro c hc; split_ifs at hc; exact hq1_lt π₁ s₁ c hc)
  dsimp only
  rw [hborn_row_eq, hafter1_row_eq]
  apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_map, List.length_map])
  intro i hi1 hi2
  have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
  have hc2_eq := applyWitUpdates_child2_eq (vcol := d.vcol) d.A d.HB.verts d.X d.HB.edges colMap
    (d.q₁.base π₁) (d.q₂.wit π₂) (fun s => hq2_lt π₂ s) after1Fn hafter1Fn_lt ⟨i, hiQ⟩
  simp only [witOrderedResult, har2, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega,
    ↓reduceIte, witnessTransOrderedOf, List.getElem_map, List.getElem_finRange, optMinList_append]
  simpa [after1Fn, bornFn, born, items, bagCodeFin, qL0Fin, qR0Fin, cm, colMap, π₁, π₂] using hc2_eq

set_option maxHeartbeats 800000 in
theorem witEvalOnePi2_meets {ws ℓ numColors : ℕ} {prog : Program} {f restrictP rows2P : ℕ}
    (hp : prog.procs[f]? = some (witEvalOnePi2 restrictP rows2P))
    (hrest : Meets ws prog restrictP ((witRestrictEncodeSpec ws).withCost fun d _ =>
      50 * (d.ℓ + 1) * (d.ℓ + 1) + 180 * (d.ℓ + 1) + 100))
    (hrows : Meets ws prog rows2P ((witEvalOnePi2RowsSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 330 * d.Q + 260)) :
    Meets ws prog f ((witEvalOnePi2Spec ws ℓ numColors).withCost fun d _ =>
      let B := ℓ + 1
      80 * B * (B + B * B) + 100 * B * B + 510 * B + 330 * d.A.numStates + 700) := by
  sep_enter d with har2 hcan hBcard hXB hY1B hY2B hB_lt hidx hq1_lt hq2_lt hws
  sep_apply (block_one_pts_we pOutBase)
  sep_words
  let B := ℓ + 1
  let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
  let Q := d.A.numStates
  let P := localColCount ℓ
  let S := P * (1 + Q)
  let π := hornerDecodeLocalCol ℓ d.idx
  let colMap := extendLocalCol ℓ d.HB.verts d.X π
  let born := (d.HB.verts \ d.X).sort (· ≤ ·)
  let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X d.HB.edges colMap
  let codes := items.map fun p => p.2.1
  let bagCodeFin := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)
  let qL0Fin := runChain d.A (items.map fun p => (p.2, fun _ => false))
  have hQ_pos : 0 < Q := Fin.pos d.A.init
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  have hP_pos : 0 < P := Nat.pow_pos hB_pos
  have hP_le_S : P ≤ S := Nat.le_mul_of_pos_right P (by wr_omega)
  have hws_prep : d.n + P + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws := by
    dsimp only [P, S, σ, Q] at hws hP_le_S ⊢; wr_omega
  obtain ⟨hlc_ws, hB_ws, hpow3_ws, hcap_ws, hsig_ws, hrc_ws, hpowB_ws⟩ := prep_ws_bounds hQ_pos hws_prep
  have hσ_pos : 0 < σ := by unfold σ treeAlphabetSize; positivity
  have hdel_len : (encodeWitDelta d.A).length = σ * 2 * Q * Q := encodeWitDelta_length d.A
  have hdel_lt : ∀ v ∈ encodeWitDelta d.A, v < Q := encodeWitDelta_lt d.A
  have hcodes_lt_σ : ∀ c ∈ codes, c < σ := fun c hc => by
    rw [List.mem_map] at hc; rcases hc with ⟨p, _, rfl⟩; exact p.2.2
  have hborn_le_B : born.length ≤ B := by
    simp only [born, Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hBcard
  have hcodes_le_cap : codes.length ≤ B + B * B := by
    have h1 := sortedEdgePairs_sub_len_le hcan hBcard Finset.Subset.rfl
    simp only [codes, items, localAttachCodes, List.length_map, List.length_append]
    exact Nat.add_le_add hborn_le_B h1
  have hpS1_end : pState1 + S ≤ 2 ^ ws := by
    have hlen := encodeWitState_length ℓ d.n Q d.q₁
    have hpos : 0 < (encodeWitState ℓ d.n Q d.q₁).length := by rw [hlen]; exact Nat.mul_pos hP_pos (by wr_omega)
    have := hwords_5 (List.ne_nil_of_length_pos hpos); rw [hlen] at this; exact this
  have hpS2_end : pState2 + S ≤ 2 ^ ws := by
    have hlen := encodeWitState_length ℓ d.n Q d.q₂
    have hpos : 0 < (encodeWitState ℓ d.n Q d.q₂).length := by rw [hlen]; exact Nat.mul_pos hP_pos (by wr_omega)
    have := hwords_6 (List.ne_nil_of_length_pos hpos); rw [hlen] at this; exact this
  have hpDelta_end : pDelta + σ * 2 * Q * Q ≤ 2 ^ ws := by
    have hpos : 0 < (encodeWitDelta d.A).length := by rw [hdel_len]; positivity
    have := hwords_7 (List.ne_nil_of_length_pos hpos); rw [hdel_len] at this; exact this
  have hPQ_add : P + P * Q = S := by dsimp only [S]; ring
  sep_apply (encodeWitState_split_assn pState1 ℓ d.n Q d.q₁)
  sep_apply (encodeWitState_split_assn pState2 ℓ d.n Q d.q₂)
  wr_set b1L := (hornerLocalCols ℓ).map fun π' => (d.q₁.base π').1
  wr_set w1Flat := (hornerLocalCols ℓ).flatMap fun π' => (List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π' s)
  wr_set b2L := (hornerLocalCols ℓ).map fun π' => (d.q₂.base π').1
  wr_set w2Flat := (hornerLocalCols ℓ).flatMap fun π' => (List.finRange Q).map fun s => encodeOptWit d.n (d.q₂.wit π' s)
  have hb1_len : b1L.length = P := by simp [b1L, hornerLocalCols, P]
  have hb2_len : b2L.length = P := by simp [b2L, hornerLocalCols, P]
  have hw1_len : w1Flat.length = P * Q := by
    have hlen := encodeWitState_length ℓ d.n Q d.q₁
    unfold encodeWitState at hlen; rw [List.length_append] at hlen
    change b1L.length + w1Flat.length = S at hlen
    rw [hb1_len, ← hPQ_add] at hlen; wr_omega
  have hw2_len : w2Flat.length = P * Q := by
    have hlen := encodeWitState_length ℓ d.n Q d.q₂
    unfold encodeWitState at hlen; rw [List.length_append] at hlen
    change b2L.length + w2Flat.length = S at hlen
    rw [hb2_len, ← hPQ_add] at hlen; wr_omega
  sep_step from (⟨ℓ, d.HB.verts, d.Y₁, colMap⟩ : WitRestrictIn)
  subst hidx1
  let π₁ := restrictLocalCol ℓ d.Y₁ colMap
  let idx1V := hornerEncodeLocalCol ℓ π₁
  have hidx1_lt : idx1V < P := hornerEncodeLocalCol_lt ℓ π₁
  have hidx1_b1 : idx1V < b1L.length := by rw [hb1_len]; exact hidx1_lt
  have hget_qB1 : b1L[idx1V]'hidx1_b1 = (d.q₁.base π₁).1 := by
    simp only [b1L, hornerLocalCols, List.getElem_map, List.getElem_range]; rw [hornerDecode_hornerEncode]
  have hidx1Q_lt : idx1V * Q < P * Q := Nat.mul_lt_mul_of_pos_right hidx1_lt hQ_pos
  have hidx1Q_ws : idx1V * Q < 2 ^ ws := by wr_omega
  have hpS1_idx1 : pState1 + idx1V < 2 ^ ws := by wr_omega
  have hpS1_P : pState1 + P < 2 ^ ws := by wr_omega
  have hpWitC1_ws : pState1 + P + idx1V * Q < 2 ^ ws := by wr_omega
  sep_step -- qB1 := mem[pState1 + idx1]
  subst hqB1
  sep_step -- pWitC1 := pState1 + P + idx1 * Q
  subst hpWitC1
  sep_step from (⟨ℓ, d.HB.verts, d.Y₂, colMap⟩ : WitRestrictIn)
  subst hidx2
  let π₂ := restrictLocalCol ℓ d.Y₂ colMap
  let idx2V := hornerEncodeLocalCol ℓ π₂
  have hidx2_lt : idx2V < P := hornerEncodeLocalCol_lt ℓ π₂
  have hidx2_b2 : idx2V < b2L.length := by rw [hb2_len]; exact hidx2_lt
  have hget_qB2 : b2L[idx2V]'hidx2_b2 = (d.q₂.base π₂).1 := by
    simp only [b2L, hornerLocalCols, List.getElem_map, List.getElem_range]; rw [hornerDecode_hornerEncode]
  have hidx2Q_lt : idx2V * Q < P * Q := Nat.mul_lt_mul_of_pos_right hidx2_lt hQ_pos
  have hidx2Q_ws : idx2V * Q < 2 ^ ws := by wr_omega
  have hpS2_idx2 : pState2 + idx2V < 2 ^ ws := by wr_omega
  have hpS2_P : pState2 + P < 2 ^ ws := by wr_omega
  have hpWitC2_ws : pState2 + P + idx2V * Q < 2 ^ ws := by wr_omega
  sep_step -- qB2 := mem[pState2 + idx2]
  subst hqB2
  sep_step -- pWitC2 := pState2 + P + idx2 * Q
  subst hpWitC2
  rw [hget_qB1, hget_qB2]
  wr_set cm := codeGlue ℓ (2 ^ numColors) 1
  have hcm_val : cm.1 = 3 ^ B := rfl
  have hpow3_lt_σ : 3 ^ B < σ := by rw [← hcm_val]; exact cm.2
  have hsig_lt_ws : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates < 2 ^ ws := by
    have : d.n + P + treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates +
        witEvalScrWords ℓ + 64 < 2 ^ ws := hws_prep
    wr_omega
  obtain ⟨hmw1, hmw2, hmw3, hmw4, hmw5⟩ := bag_delta_ws d.A cm (d.q₁.base π₁) (d.q₂.base π₂) hsig_lt_ws
  obtain ⟨hm1, hm2a, hm2, hm3a, hm3, _⟩ := bag_delta_bounds d.A cm (d.q₁.base π₁) (d.q₂.base π₂)
  rw [hcm_val] at hmw1 hmw2 hmw3 hmw4 hmw5 hm1 hm2a hm2 hm3a hm3
  have hm_dlen : ((3 ^ B * 2) * Q + (d.q₁.base π₁).1) * Q + (d.q₂.base π₂).1 < (encodeWitDelta d.A).length := by
    rw [hdel_len]; exact hm3
  wr_set qR0Fin := d.A.delta (cm, fun _ => false) (d.q₁.base π₁) (d.q₂.base π₂)
  have hqR0_eq : (encodeWitDelta d.A)[((3 ^ B * 2) * Q + (d.q₁.base π₁).1) * Q + (d.q₂.base π₂).1]'hm_dlen =
      qR0Fin.1 := by
    simpa [dtaDeltaIdx, hcm_val, qR0Fin] using encodeWitDelta_getElem d.A cm false (d.q₁.base π₁) (d.q₂.base π₂)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hbase_eq⟩ := bag_delta_bounds d.A bagCodeFin qL0Fin qR0Fin
  obtain ⟨hbw1, hbw2, hbw3, hbw4, hbw5⟩ := bag_delta_ws d.A bagCodeFin qL0Fin qR0Fin hsig_lt_ws
  have hbase_dlen : ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + qR0Fin.1 < (encodeWitDelta d.A).length := by
    rw [hdel_len]; exact hb5
  sep_step -- mIdx
  subst hmIdx
  sep_step -- qR0 := mem[pDelta + mIdx]
  subst hqR0
  rw [hqR0_eq]
  sep_step -- bIdx
  subst hbIdx
  sep_step -- qOut := mem[pDelta + bIdx]
  subst hqOut
  sep_step -- mem[pOutBase] := qOut
  sep_apply (assn_flat_split_row (pState1 + P) hw1_len hidx1_lt)
  have hrow1_eq : flatRow w1Flat Q idx1V =
      (List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s) := by
    have h := encodeWitState_witRow (n := d.n) d.q₁ hidx1_lt
    simpa [w1Flat, idx1V, hornerDecode_hornerEncode] using h
  sep_apply (congrArg (Assn.list (pState1 + P + idx1V * Q)) hrow1_eq)
  sep_apply (assn_flat_split_row (pState2 + P) hw2_len hidx2_lt)
  have hrow2_eq : flatRow w2Flat Q idx2V =
      (List.finRange Q).map fun s => encodeOptWit d.n (d.q₂.wit π₂ s) := by
    have h := encodeWitState_witRow (n := d.n) d.q₂ hidx2_lt
    simpa [w2Flat, idx2V, hornerDecode_hornerEncode] using h
  sep_apply (congrArg (Assn.list (pState2 + P + idx2V * Q)) hrow2_eq)
  have hinit_lt : d.A.init.1 < Q := d.A.init.2
  have hbag_lt : bagCodeFin.1 < σ := bagCodeFin.2
  have hqR0_lt : qR0Fin.1 < Q := qR0Fin.2
  have hqL0_lt : qL0Fin.1 < Q := qL0Fin.2
  have hqB1_lt : (d.q₁.base π₁).1 < Q := (d.q₁.base π₁).2
  have hqB2_lt : (d.q₂.base π₂).1 < Q := (d.q₂.base π₂).2
  have hws_r2 : d.n + born.length + codes.length + σ * 2 * Q * Q + 48 < 2 ^ ws := by
    dsimp only [B, σ, Q, witEvalScrWords] at hborn_le_B hcodes_le_cap hws_prep ⊢; wr_omega
  have hlen_r1 : ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s)).length = Q := by simp
  have hlen_r2 : ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₂.wit π₂ s)).length = Q := by simp
  sep_step from (⟨σ, Q, d.A.init.1, 3 ^ B, bagCodeFin.1, qL0Fin.1, (d.q₁.base π₁).1, (d.q₂.base π₂).1,
    qR0Fin.1, d.n, born, codes, encodeWitDelta d.A,
    (List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s),
    (List.finRange Q).map fun s => encodeOptWit d.n (d.q₂.wit π₂ s),
    List.replicate Q d.n⟩ : WitRows2In)
  have hqOut_base : (d.A.delta (bagCodeFin, fun _ => false) qL0Fin qR0Fin).1 =
      ((witOrderedResult d).base π).1 := by
    simp only [witOrderedResult, har2, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega,
      ↓reduceIte, witnessTransOrderedOf]; rfl
  have hqOut_row := witRows2Model_eq_ordered d har2 hB_lt hq1_lt hq2_lt
  have hcost_born : born.length * (80 * codes.length + 150) ≤ 80 * B * (B + B * B) + 150 * B := by
    have h1 : born.length * (80 * codes.length + 150) ≤ B * (80 * (B + B * B) + 150) :=
      Nat.mul_le_mul hborn_le_B (by wr_omega)
    have h2 : B * (80 * (B + B * B) + 150) = 80 * B * (B + B * B) + 150 * B := by ring
    wr_omega
  rw [hbase_eq, hqOut_base]
  sep_apply (congrArg (Assn.list pOutWitRow) hqOut_row)
  sep_apply (congrArg (Assn.list (pState2 + P + idx2V * Q)) hrow2_eq.symm)
  sep_apply (assn_flat_split_row (pState2 + P) hw2_len hidx2_lt).symm
  sep_apply (encodeWitState_split_assn pState2 ℓ d.n Q d.q₂).symm
  sep_apply (congrArg (Assn.list (pState1 + P + idx1V * Q)) hrow1_eq.symm)
  sep_apply (assn_flat_split_row (pState1 + P) hw1_len hidx1_lt).symm
  sep_apply (encodeWitState_split_assn pState1 ℓ d.n Q d.q₁).symm
  sep_step -- return 0
  have hcb_Z : ((born.length * (80 * codes.length + 150) : ℕ) : ℤ) ≤
      ((80 * B * (B + B * B) + 150 * B : ℕ) : ℤ) := by exact_mod_cast hcost_born
  dsimp only [B, Q] at hcb_Z ⊢; push_cast at hcb_Z ⊢; wr_linarith

end WramWitEvalWorker2

end MinorDecomp.Dyn
