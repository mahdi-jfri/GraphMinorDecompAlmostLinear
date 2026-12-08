module

public import MinorDecomp.Dyn.WramWitnessPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Witness Automaton Arity Workers (`witEvalOnePi0/1/2`)

Implements and verifies the leaf (`witEvalOnePi0`), unary (`witEvalOnePi1`), and binary
(`witEvalOnePi2`) single-colouring workers of the Horner witness automaton evaluator, together with
the scratch-repacking lemma `repack_witEval_scratch` and delta-table indexing helper
`bag_delta_bounds`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramWitEvalWorkers

/-- Cost bound for `witEvalOnePi` (`O(B^3 + Q + 1)` with `B = ℓ + 1`). -/
def witOnePiCost (ℓ Q : ℕ) : ℕ :=
  let B := ℓ + 1
  80 * B * (B + B * B) + 700 * B * B + 1800 * B + 500 * Q + 2000

/-- Total cost bound for `witEval` (`O(P * (B^3 + Q + 1) + 1)` with `P = (ℓ + 1)^(ℓ + 1)`). -/
def witEvalCost (ℓ Q : ℕ) : ℕ :=
  let P := localColCount ℓ
  P * (witOnePiCost ℓ Q + 200) + 100 * (P * Q) + 100 * P + 80 * (ℓ + 1) + 500

/-- Input bundle for `witEvalOnePi` (children already ordered as `(Y₁, q₁)` and `(Y₂, q₂)`). -/
structure WitEvalOnePiIn (ℓ numColors : ℕ) where
  n : ℕ
  vcol : ℕ → Fin (2 ^ numColors)
  A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))
  arity : ℕ
  HB : FinGraph
  X : Finset ℕ
  Y₁ : Finset ℕ
  Y₂ : Finset ℕ
  q₁ : WitnessStateOf ℓ A.numStates
  q₂ : WitnessStateOf ℓ A.numStates
  idx : ℕ

/-- Ordered transition result corresponding to `WitEvalOnePiIn`. -/
noncomputable def witOrderedResult {ℓ numColors : ℕ} (d : WitEvalOnePiIn ℓ numColors) :
    WitnessStateOf ℓ d.A.numStates :=
  if d.arity = 0 then witnessInitOf ℓ numColors d.vcol d.A (leafBG d.HB d.X)
  else if d.arity = 1 then witnessTransOrderedOf ℓ numColors d.vcol d.A d.HB.verts d.X d.Y₁ ∅ d.HB.edges d.q₁ none
  else witnessTransOrderedOf ℓ numColors d.vcol d.A d.HB.verts d.X d.Y₁ d.Y₂ d.HB.edges d.q₁ (some d.q₂)

lemma graphEdgesFinset_leafBG_sub (HB : FinGraph) (X : Finset ℕ) :
    graphEdgesFinset (leafBG HB X) ⊆ HB.edges := by
  intro e he
  simp only [graphEdgesFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at he
  rcases he with ⟨⟨⟨u, v⟩, ⟨_, _⟩, rfl⟩, hadj⟩
  exact hadj.1.2.2.2

/-- Repacks all scratch regions written by `witPrepLocal` back into `Assn.block pScr (witEvalScrWords ℓ)`. -/
lemma repack_witEval_scratch (pScr ℓ : ℕ)
    (lCB lIX lB lCd lM : List ℕ) (cB cBn cCd : ℕ)
    (hCB : lCB.length = cB) (hIX : lIX.length = cB) (hcB : cB ≤ ℓ + 1)
    (hB : lB.length = cBn) (hcBn : cBn ≤ ℓ + 1)
    (hCd : lCd.length = cCd) (hcCd : cCd ≤ (ℓ + 1) + (ℓ + 1) * (ℓ + 1))
    (hM : lM.length = 4) :
    let B := ℓ + 1
    Assn.block pScr (3 * B) *
    Assn.list (pScr + 3 * B) lCB * Assn.block (pScr + 3 * B + cB) (B - cB) *
    Assn.list (pScr + 4 * B) lIX * Assn.block (pScr + 4 * B + cB) (B - cB) *
    Assn.block (pScr + 5 * B) B *
    Assn.list (pScr + 6 * B) lB * Assn.block (pScr + 6 * B + cBn) (B - cBn) *
    Assn.list (pScr + 7 * B) lCd * Assn.block (pScr + 7 * B + cCd) ((B + B * B) - cCd) *
    Assn.list (pScr + 8 * B + B * B) lM ≤
      Assn.block pScr (witEvalScrWords ℓ) := by
  intro B
  have r1 : Assn.list (pScr + 3 * B) lCB * Assn.block (pScr + 3 * B + cB) (B - cB) ≤
      Assn.block (pScr + 3 * B) B := by
    calc _ ≤ Assn.block (pScr + 3 * B) cB * Assn.block (pScr + 3 * B + cB) (B - cB) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hCB) le_rfl
      _ = Assn.block (pScr + 3 * B) (cB + (B - cB)) := (Assn.block_add _ _ _).symm
      _ = Assn.block (pScr + 3 * B) B := by congr 1; wr_omega
  have r2 : Assn.list (pScr + 4 * B) lIX * Assn.block (pScr + 4 * B + cB) (B - cB) ≤
      Assn.block (pScr + 4 * B) B := by
    calc _ ≤ Assn.block (pScr + 4 * B) cB * Assn.block (pScr + 4 * B + cB) (B - cB) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hIX) le_rfl
      _ = Assn.block (pScr + 4 * B) (cB + (B - cB)) := (Assn.block_add _ _ _).symm
      _ = Assn.block (pScr + 4 * B) B := by congr 1; wr_omega
  have r3 : Assn.list (pScr + 6 * B) lB * Assn.block (pScr + 6 * B + cBn) (B - cBn) ≤
      Assn.block (pScr + 6 * B) B := by
    calc _ ≤ Assn.block (pScr + 6 * B) cBn * Assn.block (pScr + 6 * B + cBn) (B - cBn) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hB) le_rfl
      _ = Assn.block (pScr + 6 * B) (cBn + (B - cBn)) := (Assn.block_add _ _ _).symm
      _ = Assn.block (pScr + 6 * B) B := by congr 1; wr_omega
  have r4 : Assn.list (pScr + 7 * B) lCd * Assn.block (pScr + 7 * B + cCd) ((B + B * B) - cCd) ≤
      Assn.block (pScr + 7 * B) (B + B * B) := by
    calc _ ≤ Assn.block (pScr + 7 * B) cCd * Assn.block (pScr + 7 * B + cCd) ((B + B * B) - cCd) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hCd) le_rfl
      _ = Assn.block (pScr + 7 * B) (cCd + ((B + B * B) - cCd)) := (Assn.block_add _ _ _).symm
      _ = Assn.block (pScr + 7 * B) (B + B * B) := by congr 1; dsimp only [B]; wr_omega
  have r5 : Assn.list (pScr + 8 * B + B * B) lM ≤ Assn.block (pScr + 8 * B + B * B) 4 :=
    Assn.list_le_block hM
  have hmerge : Assn.block pScr (3 * B) * Assn.block (pScr + 3 * B) B * Assn.block (pScr + 4 * B) B *
      Assn.block (pScr + 5 * B) B * Assn.block (pScr + 6 * B) B *
      Assn.block (pScr + 7 * B) (B + B * B) * Assn.block (pScr + 8 * B + B * B) 4 =
      Assn.block pScr (witEvalScrWords ℓ) := by
    have h1 : 3 * B + B = 4 * B := by wr_omega
    have h2 : 4 * B + B = 5 * B := by wr_omega
    have h3 : 5 * B + B = 6 * B := by wr_omega
    have h4 : 6 * B + B = 7 * B := by wr_omega
    have h5 : 7 * B + (B + B * B) = 8 * B + B * B := by wr_omega
    have h6 : 8 * B + B * B + 4 = witEvalScrWords ℓ := rfl
    have ha6 : pScr + 8 * B + B * B = pScr + (8 * B + B * B) := by wr_omega
    rw [← Assn.block_add, h1, ← Assn.block_add, h2, ← Assn.block_add, h3,
      ← Assn.block_add, h4, ← Assn.block_add, h5, ha6, ← Assn.block_add, h6]
  rw [← hmerge]
  calc _ = Assn.block pScr (3 * B) *
          (Assn.list (pScr + 3 * B) lCB * Assn.block (pScr + 3 * B + cB) (B - cB)) *
          (Assn.list (pScr + 4 * B) lIX * Assn.block (pScr + 4 * B + cB) (B - cB)) *
          Assn.block (pScr + 5 * B) B *
          (Assn.list (pScr + 6 * B) lB * Assn.block (pScr + 6 * B + cBn) (B - cBn)) *
          (Assn.list (pScr + 7 * B) lCd * Assn.block (pScr + 7 * B + cCd) ((B + B * B) - cCd)) *
          Assn.list (pScr + 8 * B + B * B) lM := by ac_rfl
    _ ≤ _ := by
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl r1) r2) le_rfl) r3) r4) r5

/-- Helper: index arithmetic and lookup in `encodeWitDelta A` for `(bagCodeFin, false, qL0Fin, qR)`. -/
lemma bag_delta_bounds {ℓ numColors : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (bagCodeFin : Fin (treeAlphabetSize ℓ (2 ^ numColors) 1))
    (qL0Fin qR : Fin A.numStates) :
    let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
    let Q := A.numStates
    bagCodeFin.1 * 2 < σ * 2 ∧
    (bagCodeFin.1 * 2) * Q < σ * 2 * Q ∧
    (bagCodeFin.1 * 2) * Q + qL0Fin.1 < σ * 2 * Q ∧
    ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q < σ * 2 * Q * Q ∧
    ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + qR.1 < σ * 2 * Q * Q ∧
    (encodeWitDelta A)[((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + qR.1]'(by
        rw [encodeWitDelta_length]
        simpa [dtaDeltaIdx] using dtaDeltaIdx_lt bagCodeFin.2 (by wr_omega : 0 < 2) qL0Fin.2 qR.2) =
      (A.delta (bagCodeFin, fun _ => false) qL0Fin qR).1 := by
  intro σ Q
  have hQ_pos : 0 < Q := Fin.pos A.init
  have h1 : bagCodeFin.1 * 2 < σ * 2 := by have := bagCodeFin.2; wr_omega
  have h2 : (bagCodeFin.1 * 2) * Q + qL0Fin.1 < σ * 2 * Q := by
    have ha : (bagCodeFin.1 * 2 + 1) * Q ≤ σ * 2 * Q := Nat.mul_le_mul_right Q h1
    have hb : (bagCodeFin.1 * 2) * Q + Q = (bagCodeFin.1 * 2 + 1) * Q := by ring
    have := qL0Fin.2; wr_omega
  have h3 : ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + qR.1 < σ * 2 * Q * Q := by
    simpa [dtaDeltaIdx] using dtaDeltaIdx_lt bagCodeFin.2 (by wr_omega : 0 < 2) qL0Fin.2 qR.2
  refine ⟨h1, by wr_omega, h2, by wr_omega, h3, ?_⟩
  simpa [dtaDeltaIdx] using encodeWitDelta_getElem A bagCodeFin false qL0Fin qR

lemma bag_delta_ws {ℓ numColors ws : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (bagCodeFin : Fin (treeAlphabetSize ℓ (2 ^ numColors) 1))
    (qL0Fin qR : Fin A.numStates)
    (hws : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * A.numStates * A.numStates < 2 ^ ws) :
    bagCodeFin.1 * 2 < 2 ^ ws ∧
    (bagCodeFin.1 * 2) * A.numStates < 2 ^ ws ∧
    (bagCodeFin.1 * 2) * A.numStates + qL0Fin.1 < 2 ^ ws ∧
    ((bagCodeFin.1 * 2) * A.numStates + qL0Fin.1) * A.numStates < 2 ^ ws ∧
    ((bagCodeFin.1 * 2) * A.numStates + qL0Fin.1) * A.numStates + qR.1 < 2 ^ ws := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := bag_delta_bounds A bagCodeFin qL0Fin qR
  have hQ : 0 < A.numStates := Fin.pos A.init
  have hle1 : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 ≤
      treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * A.numStates := Nat.le_mul_of_pos_right _ hQ
  have hle2 : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * A.numStates ≤
      treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * A.numStates * A.numStates := Nat.le_mul_of_pos_right _ hQ
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

lemma born_len_le_codes_len {ℓ numColors : ℕ} (vcol : ℕ → Fin (2 ^ numColors))
    (B_bag X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1)) :
    ((B_bag \ X).sort (· ≤ ·)).length ≤
      ((localAttachCodes ℓ numColors vcol B_bag X J colMap).map fun p => p.2.1).length := by
  rw [List.length_map, localAttachCodes, List.length_append, List.length_map]; wr_omega

lemma witBorn_cost_le {ℓ numColors : ℕ} {vcol : ℕ → Fin (2 ^ numColors)}
    {HB : FinGraph} (X : Finset ℕ) {J : Finset (Sym2 ℕ)} {colMap : ℕ → Fin (ℓ + 1)}
    (hcan : HB.IsCanonical) (hBcard : HB.verts.card ≤ ℓ + 1) (hJ : J ⊆ HB.edges) :
    let B := ℓ + 1
    let born := (HB.verts \ X).sort (· ≤ ·)
    let codes := (localAttachCodes ℓ numColors vcol HB.verts X J colMap).map fun p => p.2.1
    born.length ≤ B ∧ codes.length ≤ B + B * B ∧
      born.length * (80 * codes.length + 150) ≤ 80 * B * (B + B * B) + 150 * B := by
  intro B born codes
  have hborn : born.length ≤ B := by
    simp only [born, Finset.length_sort]; exact le_trans (Finset.card_le_card Finset.sdiff_subset) hBcard
  have hcodes : codes.length ≤ B + B * B := by
    have h1 := sortedEdgePairs_sub_len_le hcan hBcard hJ
    simp only [codes, localAttachCodes, List.length_map, List.length_append]
    exact Nat.add_le_add hborn h1
  refine ⟨hborn, hcodes, ?_⟩
  have h1 : born.length * (80 * codes.length + 150) ≤ B * (80 * (B + B * B) + 150) :=
    Nat.mul_le_mul hborn (by wr_omega)
  have h2 : B * (80 * (B + B * B) + 150) = 80 * B * (B + B * B) + 150 * B := by ring
  wr_omega

lemma witState_child_bounds {ℓ n Q : ℕ} (q : WitnessStateOf ℓ Q) (π' : Fin (ℓ + 1) → Fin (ℓ + 1)) :
    let P := localColCount ℓ
    let bL := (hornerLocalCols ℓ).map fun p => (q.base p).1
    let wFlat := (hornerLocalCols ℓ).flatMap fun p => (List.finRange Q).map fun s => encodeOptWit n (q.wit p s)
    let idx := hornerEncodeLocalCol ℓ π'
    bL.length = P ∧ wFlat.length = P * Q ∧ idx < P ∧
      bL[idx]'(by simp [bL, hornerLocalCols]; exact hornerEncodeLocalCol_lt ℓ π') = (q.base π').1 ∧
      flatRow wFlat Q idx = (List.finRange Q).map fun s => encodeOptWit n (q.wit π' s) := by
  intro P bL wFlat idx
  have hb : bL.length = P := by simp [bL, hornerLocalCols, P]
  have hw : wFlat.length = P * Q := by
    have hlen := encodeWitState_length ℓ n Q q
    unfold encodeWitState at hlen; rw [List.length_append] at hlen
    change bL.length + wFlat.length = P * (1 + Q) at hlen
    rw [hb] at hlen; wr_nlinarith
  have hidx : idx < P := hornerEncodeLocalCol_lt ℓ π'
  refine ⟨hb, hw, hidx, ?_, ?_⟩
  · simp only [bL, hornerLocalCols, List.getElem_map, List.getElem_range]; rw [hornerDecode_hornerEncode]
  · simpa [wFlat, idx, hornerDecode_hornerEncode] using encodeWitState_witRow (n := n) q hidx

/-! ### Arity-0 (leaf) worker `witEvalOnePi0` -/

wram_def witEvalOnePi0 (updBornP : ℕ)
    (pDelta, Q, qInit, bagCode, qL0, pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow) {
  bIdx := ((bagCode * 2) * Q + qL0) * Q + qInit
  qOut := mem[pDelta + bIdx]
  mem[pOutBase] := qOut
  _r := updBornP(pBornVerts, nBorn, pCodes, nItems, pDelta, Q, qInit, bagCode, qInit, pOutWitRow)
  return 0
}

def witEvalOnePi0Spec (ws ℓ numColors : ℕ) : Spec (WitEvalOnePiIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pDelta : ℕ) (pBornVerts : ℕ) (pCodes : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ),
      let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
      let Q := d.A.numStates
      let π := hornerDecodeLocalCol ℓ d.idx
      let colMap := extendLocalCol ℓ d.HB.verts d.X π
      let J_eff := graphEdgesFinset (leafBG d.HB d.X)
      let born := (d.HB.verts \ d.X).sort (· ≤ ·)
      let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
      let codes := items.map fun p => p.2.1
      let bagCode := (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1
      let qL0 := (runChain d.A (items.map fun p => (p.2, fun _ => false))).1
      ⌜args = [pDelta, Q, d.A.init.1, bagCode, qL0, pBornVerts, born.length, pCodes, codes.length,
          pOutBase, pOutWitRow] ∧
        d.arity = 0 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ ℓ + 1 ∧ d.X ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧ d.idx < localColCount ℓ ∧
        d.n + born.length + codes.length + σ * 2 * Q * Q + 64 < 2 ^ ws⌝ *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      Assn.block pOutBase 1 *
      Assn.list pOutWitRow (List.replicate Q d.n)
  post := fun d args o =>
    ⨆ (pDelta : ℕ) (pBornVerts : ℕ) (pCodes : ℕ) (pOutBase : ℕ) (pOutWitRow : ℕ),
      let Q := d.A.numStates
      let π := hornerDecodeLocalCol ℓ d.idx
      let colMap := extendLocalCol ℓ d.HB.verts d.X π
      let J_eff := graphEdgesFinset (leafBG d.HB d.X)
      let born := (d.HB.verts \ d.X).sort (· ≤ ·)
      let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
      let codes := items.map fun p => p.2.1
      let bagCode := (codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)).1
      let qL0 := (runChain d.A (items.map fun p => (p.2, fun _ => false))).1
      let qOut := witOrderedResult d
      ⌜args = [pDelta, Q, d.A.init.1, bagCode, qL0, pBornVerts, born.length, pCodes, codes.length,
          pOutBase, pOutWitRow] ∧ o = 0⌝ *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      (pOutBase ↦ (qOut.base π).1) *
      Assn.list pOutWitRow ((List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit π s))

set_option maxHeartbeats 600000 in
theorem witEvalOnePi0_meets {ws ℓ numColors : ℕ} {prog : Program} {f updBornP : ℕ}
    (hp : prog.procs[f]? = some (witEvalOnePi0 updBornP))
    (hborn : Meets ws prog updBornP ((witUpdateBornSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 60)) :
    Meets ws prog f ((witEvalOnePi0Spec ws ℓ numColors).withCost fun _ _ =>
      let B := ℓ + 1
      80 * B * (B + B * B) + 150 * B + 200) := by
  sep_enter d with har0 hcan hBcard hXB hB_lt hidx hws
  sep_apply (block_one_pts_we pOutBase)
  sep_words
  let B := ℓ + 1
  let σ := treeAlphabetSize ℓ (2 ^ numColors) 1
  let Q := d.A.numStates
  let π := hornerDecodeLocalCol ℓ d.idx
  let colMap := extendLocalCol ℓ d.HB.verts d.X π
  let J_eff := graphEdgesFinset (leafBG d.HB d.X)
  let born := (d.HB.verts \ d.X).sort (· ≤ ·)
  let items := localAttachCodes ℓ numColors d.vcol d.HB.verts d.X J_eff colMap
  let codes := items.map fun p => p.2.1
  let bagCodeFin := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ d.HB.verts d.X colMap)
  let qL0Fin := runChain d.A (items.map fun p => (p.2, fun _ => false))
  have hQ_pos : 0 < Q := Fin.pos d.A.init
  have hσ_pos : 0 < σ := by unfold σ treeAlphabetSize; positivity
  have hdel_len : (encodeWitDelta d.A).length = σ * 2 * Q * Q := encodeWitDelta_length d.A
  have hdel_lt : ∀ v ∈ encodeWitDelta d.A, v < Q := encodeWitDelta_lt d.A
  have hcodes_lt_σ : ∀ c ∈ codes, c < σ := fun c hc => by
    rw [List.mem_map] at hc; rcases hc with ⟨p, _, rfl⟩; exact p.2.2
  obtain ⟨hborn_le_B, hcodes_le_cap, hcost_born⟩ :=
    witBorn_cost_le (vcol := d.vcol) d.X (colMap := colMap) hcan hBcard (graphEdgesFinset_leafBG_sub d.HB d.X)
  have hpDelta_end : pDelta + σ * 2 * Q * Q ≤ 2 ^ ws := by
    have hpos : 0 < (encodeWitDelta d.A).length := by rw [hdel_len]; positivity
    have := hwords (List.ne_nil_of_length_pos hpos); rw [hdel_len] at this; exact this
  have hσ2Q_le : σ * 2 * Q ≤ σ * 2 * Q * Q := Nat.le_mul_of_pos_right _ hQ_pos
  have hσ2_le : σ * 2 ≤ σ * 2 * Q := Nat.le_mul_of_pos_right _ hQ_pos
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hbase_eq⟩ := bag_delta_bounds d.A bagCodeFin qL0Fin d.A.init
  have hsig_lt_ws : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates < 2 ^ ws := by
    have : d.n + born.length + codes.length +
        treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates + 64 < 2 ^ ws := hws
    wr_omega
  obtain ⟨hbw1, hbw2, hbw3, hbw4, hbw5⟩ := bag_delta_ws d.A bagCodeFin qL0Fin d.A.init hsig_lt_ws
  have hbase_dlen : ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + d.A.init.1 < (encodeWitDelta d.A).length := by
    rw [hdel_len]; exact hb5
  have hborn_le_codes : born.length ≤ codes.length :=
    born_len_le_codes_len d.vcol d.HB.verts d.X J_eff colMap
  sep_step -- bIdx
  (try subst hbIdx)
  sep_step -- qOut := mem[pDelta + bIdx]
  sep_step -- mem[pOutBase] := qOut
  (try subst hqOut)
  have hinit_lt : d.A.init.1 < Q := d.A.init.2
  have hbag_lt : bagCodeFin.1 < σ := bagCodeFin.2
  have hws_ub : born.length + codes.length + σ * 2 * Q * Q + 32 < 2 ^ ws := by
    dsimp only [born, codes, items, J_eff, colMap, π, σ, Q] at hws ⊢; wr_omega
  sep_step from (⟨σ, Q, d.A.init.1, bagCodeFin.1, d.A.init.1, born, codes, encodeWitDelta d.A,
    List.replicate Q d.n⟩ : WitUpdBornIn)
  have hleaf_verts : (leafBG d.HB d.X).verts = d.HB.verts := rfl
  have hleaf_bnd : (leafBG d.HB d.X).bnd = d.X := Finset.inter_eq_left.mpr hXB
  have hqOut_base : (d.A.delta (bagCodeFin, fun _ => false) qL0Fin d.A.init).1 =
      ((witOrderedResult d).base π).1 := by
    simp only [witOrderedResult, har0, ↓reduceIte, witnessInitOf, hleaf_verts, hleaf_bnd]; rfl
  have hqOut_row : applyWitUpdates (List.replicate Q d.n)
      (bornUpdList born codes (encodeWitDelta d.A) Q d.A.init.1 bagCodeFin.1 d.A.init.1 born.length) =
      (List.finRange Q).map fun s => encodeOptWit d.n ((witOrderedResult d).wit π s) := by
    apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_replicate, List.length_map, List.length_finRange])
    intro i hi1 hi2
    have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
    have hrow := applyWitUpdates_born_eq (vcol := d.vcol) d.A d.HB.verts d.X J_eff colMap d.A.init hB_lt ⟨i, hiQ⟩
    simp only [witOrderedResult, har0, ↓reduceIte, witnessInitOf, hleaf_verts, hleaf_bnd,
      List.getElem_map, List.getElem_finRange]
    simpa [J_eff, born, items, codes, bagCodeFin, colMap, Q] using hrow
  rw [hbase_eq, hqOut_base]
  sep_apply (congrArg (Assn.list pOutWitRow) hqOut_row)
  sep_step -- return 0
  have hcb_Z : ((born.length * (80 * codes.length + 150) : ℕ) : ℤ) ≤
      ((80 * B * (B + B * B) + 150 * B : ℕ) : ℤ) := by exact_mod_cast hcost_born
  dsimp only [B] at hcb_Z ⊢; push_cast at hcb_Z ⊢; wr_linarith

/-! ### Arity-1 (unary) worker `witEvalOnePi1` -/

wram_def witEvalOnePi1 (restrictP updBornP updC1P : ℕ)
    (pBagX, lenB, pColBag, pAdh1, k1, B, pSt, pState1, P,
     pDelta, Q, qInit, pow3, bagCode, qL0, n,
     pBornVerts, nBorn, pCodes, nItems, pOutBase, pOutWitRow) {
  idx1 := restrictP(pBagX, lenB, pColBag, pAdh1, k1, B, pSt)
  qB1 := mem[pState1 + idx1]
  pWitC1 := pState1 + P + idx1 * Q
  bIdx := ((bagCode * 2) * Q + qL0) * Q + qB1
  qOut := mem[pDelta + bIdx]
  mem[pOutBase] := qOut
  _r := updBornP(pBornVerts, nBorn, pCodes, nItems, pDelta, Q, qInit, bagCode, qB1, pOutWitRow)
  _r := updC1P(1, pWitC1, pDelta, Q, pow3, bagCode, qL0, 0, n, pOutWitRow)
  return 0
}

def witEvalOnePi1Spec (ws ℓ numColors : ℕ) : Spec (WitEvalOnePiIn ℓ numColors) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pColBag : ℕ) (pAdh1 : ℕ) (pSt : ℕ) (pState1 : ℕ)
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
      ⌜args = [pBagX, d.HB.verts.card, pColBag, pAdh1, d.Y₁.card, B, pSt, pState1, P,
          pDelta, Q, d.A.init.1, 3 ^ B, bagCode, qL0, d.n,
          pBornVerts, born.length, pCodes, codes.length, pOutBase, pOutWitRow] ∧
        d.arity = 1 ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧
        d.X ⊆ d.HB.verts ∧ d.Y₁ ⊆ d.HB.verts ∧
        (∀ v ∈ d.HB.verts, v < d.n) ∧ d.idx < P ∧
        (∀ π' t a, d.q₁.wit π' t = some a → a < d.n) ∧
        d.n + S + σ * 2 * Q * Q + witEvalScrWords ℓ + 64 < 2 ^ ws⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.block pSt B *
      Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      Assn.block pOutBase 1 *
      Assn.list pOutWitRow (List.replicate Q d.n)
  post := fun d args o =>
    ⨆ (pBagX : ℕ) (pColBag : ℕ) (pAdh1 : ℕ) (pSt : ℕ) (pState1 : ℕ)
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
      ⌜args = [pBagX, d.HB.verts.card, pColBag, pAdh1, d.Y₁.card, B, pSt, pState1, P,
          pDelta, Q, d.A.init.1, 3 ^ B, bagCode, qL0, d.n,
          pBornVerts, born.length, pCodes, codes.length, pOutBase, pOutWitRow] ∧ o = 0⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pColBag ((d.HB.verts.sort (· ≤ ·)).map fun v => (colMap v).1) *
      Assn.list pAdh1 (d.Y₁.sort (· ≤ ·)) *
      Assn.block pSt B *
      Assn.list pState1 (encodeWitState ℓ d.n Q d.q₁) *
      Assn.list pDelta (encodeWitDelta d.A) *
      Assn.list pBornVerts born *
      Assn.list pCodes codes *
      (pOutBase ↦ (qOut.base π).1) *
      Assn.list pOutWitRow ((List.finRange Q).map fun s => encodeOptWit d.n (qOut.wit π s))

set_option maxHeartbeats 1200000 in
theorem witEvalOnePi1_meets {ws ℓ numColors : ℕ} {prog : Program} {f restrictP updBornP updC1P : ℕ}
    (hp : prog.procs[f]? = some (witEvalOnePi1 restrictP updBornP updC1P))
    (hrest : Meets ws prog restrictP ((witRestrictEncodeSpec ws).withCost fun d _ =>
      50 * (d.ℓ + 1) * (d.ℓ + 1) + 180 * (d.ℓ + 1) + 100))
    (hborn : Meets ws prog updBornP ((witUpdateBornSpec ws).withCost fun d _ =>
      d.born.length * (80 * d.codes.length + 150) + 60))
    (hc1 : Meets ws prog updC1P ((witUpdateChild1Spec ws).withCost fun d _ => 165 * d.Q + 60)) :
    Meets ws prog f ((witEvalOnePi1Spec ws ℓ numColors).withCost fun d _ =>
      let B := ℓ + 1
      80 * B * (B + B * B) + 50 * B * B + 330 * B + 170 * d.A.numStates + 400) := by
  sep_enter d with har1 hcan hBcard hXB hY1B hB_lt hidx hq1_lt hws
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
  obtain ⟨hborn_le_B, hcodes_le_cap, hcost_born⟩ :=
    witBorn_cost_le (vcol := d.vcol) d.X (colMap := colMap) hcan hBcard Finset.Subset.rfl
  have hborn_le_codes : born.length ≤ codes.length :=
    born_len_le_codes_len d.vcol d.HB.verts d.X d.HB.edges colMap
  have hpS1_end : pState1 + S ≤ 2 ^ ws := by
    have hlen := encodeWitState_length ℓ d.n Q d.q₁
    have hpos : 0 < (encodeWitState ℓ d.n Q d.q₁).length := by rw [hlen]; exact Nat.mul_pos hP_pos (by wr_omega)
    have := hwords_4 (List.ne_nil_of_length_pos hpos); rw [hlen] at this; exact this
  have hpDelta_end : pDelta + σ * 2 * Q * Q ≤ 2 ^ ws := by
    have hpos : 0 < (encodeWitDelta d.A).length := by rw [hdel_len]; positivity
    have := hwords_5 (List.ne_nil_of_length_pos hpos); rw [hdel_len] at this; exact this
  have hσ2Q_le : σ * 2 * Q ≤ σ * 2 * Q * Q := Nat.le_mul_of_pos_right _ hQ_pos
  have hσ2_le : σ * 2 ≤ σ * 2 * Q := Nat.le_mul_of_pos_right _ hQ_pos
  sep_apply (encodeWitState_split_assn pState1 ℓ d.n Q d.q₁)
  wr_set b1L := (hornerLocalCols ℓ).map fun π' => (d.q₁.base π').1
  wr_set w1Flat := (hornerLocalCols ℓ).flatMap fun π' => (List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π' s)
  let π₁ := restrictLocalCol ℓ d.Y₁ colMap
  let idx1V := hornerEncodeLocalCol ℓ π₁
  obtain ⟨hb1_len, hw1_len, hidx1_lt, hget_qB1, hrow1_eq⟩ := witState_child_bounds (n := d.n) d.q₁ π₁
  sep_step from (⟨ℓ, d.HB.verts, d.Y₁, colMap⟩ : WitRestrictIn)
  subst hidx1
  have hidx1_b1 : idx1V < b1L.length := by rw [hb1_len]; exact hidx1_lt
  have hPQ_add : P + P * Q = S := by dsimp only [S]; ring
  have hidx1Q_lt : idx1V * Q < P * Q := Nat.mul_lt_mul_of_pos_right hidx1_lt hQ_pos
  have hidx1Q_ws : idx1V * Q < 2 ^ ws := by wr_omega
  have hpS1_idx1 : pState1 + idx1V < 2 ^ ws := by wr_omega
  have hpS1_P : pState1 + P < 2 ^ ws := by wr_omega
  have hpWitC1_ws : pState1 + P + idx1V * Q < 2 ^ ws := by wr_omega
  sep_step -- qB1 := mem[pState1 + idx1]
  sep_step -- pWitC1 := pState1 + P + idx1 * Q
  subst hpWitC1
  (try subst qB1)
  rw [hget_qB1]
  sep_apply (assn_flat_split_row (pState1 + P) hw1_len hidx1_lt)
  sep_apply (congrArg (Assn.list (pState1 + P + idx1V * Q)) hrow1_eq)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hbase_eq⟩ := bag_delta_bounds d.A bagCodeFin qL0Fin (d.q₁.base π₁)
  have hsig_lt_ws : treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates < 2 ^ ws := by
    have : d.n + P + treeAlphabetSize ℓ (2 ^ numColors) 1 * 2 * d.A.numStates * d.A.numStates +
        witEvalScrWords ℓ + 64 < 2 ^ ws := hws_prep
    wr_omega
  obtain ⟨hbw1, hbw2, hbw3, hbw4, hbw5⟩ := bag_delta_ws d.A bagCodeFin qL0Fin (d.q₁.base π₁) hsig_lt_ws
  have hbase_dlen : ((bagCodeFin.1 * 2) * Q + qL0Fin.1) * Q + (d.q₁.base π₁).1 < (encodeWitDelta d.A).length := by
    rw [hdel_len]; exact hb5
  sep_step -- bIdx
  (try subst hbIdx)
  sep_step -- qOut := mem[pDelta + bIdx]
  sep_step -- mem[pOutBase] := qOut
  (try subst qOut)
  have hinit_lt : d.A.init.1 < Q := d.A.init.2
  have hbag_lt : bagCodeFin.1 < σ := bagCodeFin.2
  have hqB1_lt : (d.q₁.base π₁).1 < Q := (d.q₁.base π₁).2
  have hqL0_lt : qL0Fin.1 < Q := qL0Fin.2
  have hws_ub : born.length + codes.length + σ * 2 * Q * Q + 32 < 2 ^ ws := by
    dsimp only [B, σ, Q, born, codes, items, witEvalScrWords] at hborn_le_B hcodes_le_cap hws_prep ⊢; wr_omega
  sep_step from (⟨σ, Q, d.A.init.1, bagCodeFin.1, (d.q₁.base π₁).1, born, codes, encodeWitDelta d.A,
    List.replicate Q d.n⟩ : WitUpdBornIn)
  let bornFn : Fin Q → Option ℕ := fun s =>
    optMinList (born.map fun v =>
      if d.A.delta (bagCodeFin, fun _ => false) (runChainMark d.A v items) (d.q₁.base π₁) = s
      then some v else none)
  have hborn_row_eq : applyWitUpdates (List.replicate Q d.n)
      (bornUpdList born codes (encodeWitDelta d.A) Q d.A.init.1 bagCodeFin.1 (d.q₁.base π₁).1 born.length) =
      (List.finRange Q).map fun s => encodeOptWit d.n (bornFn s) := by
    apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_replicate, List.length_map, List.length_finRange])
    intro i hi1 hi2
    have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
    simpa [bornFn, born, items, codes, bagCodeFin, Q, List.getElem_map, List.getElem_finRange] using
      applyWitUpdates_born_eq (vcol := d.vcol) d.A d.HB.verts d.X d.HB.edges colMap (d.q₁.base π₁) hB_lt ⟨i, hiQ⟩
  sep_apply (congrArg (Assn.list pOutWitRow) hborn_row_eq)
  have hpow3_lt_σ : 3 ^ B < σ := (codeGlue ℓ (2 ^ numColors) 1).2
  have hws_c1 : d.n + σ * 2 * Q * Q + 48 < 2 ^ ws := by
    dsimp only [σ, Q] at hws_prep ⊢; wr_omega
  have hlen_r1 : ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s)).length = Q := by simp
  have hlen_rb : ((List.finRange Q).map fun s => encodeOptWit d.n (bornFn s)).length = Q := by simp
  sep_step from (⟨1, σ, Q, 3 ^ B, bagCodeFin.1, qL0Fin.1, 0, d.n,
    (List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s),
    encodeWitDelta d.A,
    (List.finRange Q).map fun s => encodeOptWit d.n (bornFn s)⟩ : WitUpdChild1In)
  have hbornFn_lt : ∀ s a, bornFn s = some a → a < d.n := fun s => by
    refine optMinList_lt _ fun x hx => ?_
    rw [List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
    intro c hc; split_ifs at hc
    have hvc : v = c := Option.some.inj hc
    subst hvc; exact hB_lt v (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1
  have hqOut_base : (d.A.delta (bagCodeFin, fun _ => false) qL0Fin (d.q₁.base π₁)).1 =
      ((witOrderedResult d).base π).1 := by
    simp only [witOrderedResult, har1, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, witnessTransOrderedOf]; rfl
  have hqOut_row : applyWitUpdates ((List.finRange Q).map fun s => encodeOptWit d.n (bornFn s))
      (child1UpdList 1 ((List.finRange Q).map fun s => encodeOptWit d.n (d.q₁.wit π₁ s))
        (encodeWitDelta d.A) Q (3 ^ B) bagCodeFin.1 qL0Fin.1 0 d.n Q) =
      (List.finRange Q).map fun s => encodeOptWit d.n ((witOrderedResult d).wit π s) := by
    apply List.ext_getElem (by rw [applyWitUpdates_length, List.length_map, List.length_map])
    intro i hi1 hi2
    have hiQ : i < Q := by simp [List.length_finRange] at hi2; exact hi2
    have hc1_eq := applyWitUpdates_child1_eq (vcol := d.vcol) d.A 1 (Or.inl rfl) d.HB.verts d.X d.HB.edges colMap
      ⟨0, hQ_pos⟩ (d.q₁.wit π₁) (fun s => hq1_lt π₁ s) bornFn hbornFn_lt ⟨i, hiQ⟩
    simp only [witOrderedResult, har1, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, witnessTransOrderedOf,
      List.getElem_map, List.getElem_finRange, optMinList_append, optMinList, optMin_none_right]
    simpa [bornFn, born, items, bagCodeFin, qL0Fin, colMap, π₁] using hc1_eq
  rw [hbase_eq, hqOut_base]
  sep_apply (congrArg (Assn.list pOutWitRow) hqOut_row)
  sep_apply (congrArg (Assn.list (pState1 + P + idx1V * Q)) hrow1_eq.symm)
  sep_apply (assn_flat_split_row (pState1 + P) hw1_len hidx1_lt).symm
  sep_apply (encodeWitState_split_assn pState1 ℓ d.n Q d.q₁).symm
  sep_step -- return 0
  have hcb_Z : ((born.length * (80 * codes.length + 150) : ℕ) : ℤ) ≤
      ((80 * B * (B + B * B) + 150 * B : ℕ) : ℤ) := by exact_mod_cast hcost_born
  dsimp only [B, Q] at hcb_Z ⊢; push_cast at hcb_Z ⊢; wr_linarith

end WramWitEvalWorkers

end MinorDecomp.Dyn
