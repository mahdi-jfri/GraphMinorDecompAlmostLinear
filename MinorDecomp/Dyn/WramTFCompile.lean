module

public import MinorDecomp.Dyn.WramTFCompileAtom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Recursive Tree-MSO Bytecode Compiler (`dtaCompileTF`)

Implements and verifies the recursive deterministic Word-RAM compiler `dtaCompileTF` reading any
prefix-encoded `TaggedTF n` (tags `0..8`) from memory and allocating its exact `DTA` tables
(`acceptTableList` and `deltaTableList`) matching `(t.toTreeFormula ℓ lv).toDTA` in a bump heap.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramTFCompile

/-- Recursive deterministic Word-RAM compiler turning any prefix-encoded `TaggedTF` (tags `0..8`)
into its exact flat DTA tables `[Q, qInit, pAcc, pDelta]` in bump-heap `[hp, hp')`. -/
wram_def dtaCompileTF (self atomP negP andP projP : ℕ)
    (pCode, pCur, pOut, sig, pow2n, pow3, B, lv, hp) {
  pos := mem[pCur]
  tag := mem[pCode + pos]
  mem[pCur] := pos + 1
  if tag < 6 {
    hp1 := atomP(tag, pCode, pCur, pOut, sig, pow2n, pow3, B, lv, hp)
    return hp1
  }
  if tag == 6 {
    pSub := hp
    hp1 := hp + 4
    hp2 := self(pCode, pCur, pSub, sig, pow2n, pow3, B, lv, hp1)
    hp3 := negP(pSub, pOut, sig * pow2n, hp2)
    return hp3
  }
  if tag == 7 {
    pS1 := hp
    pS2 := hp + 4
    hp1 := hp + 8
    hp2 := self(pCode, pCur, pS1, sig, pow2n, pow3, B, lv, hp1)
    hp3 := self(pCode, pCur, pS2, sig, pow2n, pow3, B, lv, hp2)
    hp4 := andP(pS1, pS2, pOut, sig * pow2n, hp3)
    return hp4
  }
  pSub := hp
  hp1 := hp + 4
  hp2 := self(pCode, pCur, pSub, sig, 2 * pow2n, pow3, B, lv, hp1)
  hp3 := projP(pSub, pOut, sig * pow2n, hp2)
  return hp3
}

def dtaCompileTFSpec (ws : ℕ) : Spec TFAtomIn where
  pre := fun d args =>
    ⨆ (pCode : ℕ) (pCur : ℕ) (pOut : ℕ) (hp : ℕ),
      let σ := treeAlphabetSize d.ℓ d.lv 1
      let full := d.preCode ++ d.t.encode ++ d.sufCode
      ⌜args = [pCode, pCur, pOut, σ, 2 ^ d.n, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, hp] ∧
        d.t.Valid d.ℓ d.lv ∧
        hp + d.t.heapNeed d.ℓ d.lv + d.r + d.t.wsNeed d.ℓ d.lv < 2 ^ ws ∧
        pOut + 4 < 2 ^ ws ∧ full.length + 16 < 2 ^ ws⌝ *
      Assn.list pCode full *
      (pCur ↦ d.preCode.length) *
      Assn.block pOut 4 *
      Assn.free hp (d.t.heapNeed d.ℓ d.lv + d.r)
  post := fun d args hp1 =>
    ⨆ (pCode : ℕ) (pCur : ℕ) (pOut : ℕ) (hp : ℕ) (pAccOut : ℕ),
      let σ := treeAlphabetSize d.ℓ d.lv 1
      let A := d.t.toDTA d.ℓ d.lv
      let full := d.preCode ++ d.t.encode ++ d.sufCode
      ⌜args = [pCode, pCur, pOut, σ, 2 ^ d.n, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, hp] ∧
        hp ≤ pAccOut ∧ hp1 = pAccOut + dtaTableWords σ d.n A.numStates ∧
        hp1 = hp + d.t.heapNeed d.ℓ d.lv⌝ *
      Assn.list pCode full *
      (pCur ↦ d.preCode.length + d.t.encode.length) *
      Assn.list pOut [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] *
      Assn.block hp (pAccOut - hp) *
      Assn.list pAccOut (acceptTableList A) *
      Assn.list (pAccOut + A.numStates) (deltaTableList A) *
      Assn.free hp1 d.r

private def cTFAtom (Tfill Tcopy : ℕ → ℕ) (d : TFAtomIn) : ℕ :=
  d.t.timeNeed Tfill Tcopy d.ℓ d.lv

private def cTFNeg (Tcopy : ℕ → ℕ) (x : Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × ℕ × ℕ) : ℕ :=
  Tcopy (x.1 * 2 ^ x.2.1 * x.2.2.1.numStates * x.2.2.1.numStates) + 60 * x.2.2.1.numStates + 160

private def cTFAnd
    (x : Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × DTA (Fin σ × (Fin n → Bool)) × ℕ × ℕ × ℕ) : ℕ :=
  80 * (x.2.2.1.numStates * x.2.2.2.1.numStates) +
  140 * (x.1 * 2 ^ x.2.1 * (x.2.2.1.numStates * x.2.2.2.1.numStates *
    (x.2.2.1.numStates * x.2.2.2.1.numStates))) + 300

private def cTFProj (x : Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool)) × ℕ × ℕ) : ℕ :=
  80 * x.2.2.1.numStates +
  2 ^ x.2.2.1.numStates * (90 * x.2.2.1.numStates + 80) +
  x.1 * 2 ^ x.2.1 * (2 ^ x.2.2.1.numStates * 2 ^ x.2.2.1.numStates) *
    (x.2.2.1.numStates * (110 * x.2.2.1.numStates + 120) + 110 * x.2.2.1.numStates + 200) + 400

private lemma merge_blocks2 (a b c : ℕ) :
    Assn.block a b * Assn.block (a + b) c = Assn.block a (b + c) :=
  (Assn.block_add a b c).symm

private lemma symCount_le_dtaTableWords (σ n Q : ℕ) (hQ : 0 < Q) :
    σ * 2 ^ n ≤ dtaTableWords σ n Q := by
  unfold dtaTableWords
  have h1 : σ * 2 ^ n ≤ σ * 2 ^ n * Q := Nat.le_mul_of_pos_right _ hQ
  have h2 : σ * 2 ^ n * Q ≤ σ * 2 ^ n * Q * Q := Nat.le_mul_of_pos_right _ hQ
  wr_omega

private lemma taggedTF_wsNeed_ge_256 (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    256 ≤ t.wsNeed ℓ lv := by
  cases t <;> simp [TaggedTF.wsNeed]

private lemma taggedTF_encode_head_lt_6_of_atom {n : ℕ} {t : TaggedTF n} (ha : t.IsAtom) :
    t.encode.headD 0 < 6 := by
  cases t <;> simp [TaggedTF.IsAtom, TaggedTF.encode] at ha ⊢

private lemma taggedTF_encode_ne_nil {n : ℕ} (t : TaggedTF n) : t.encode ≠ [] := by
  cases t <;> simp [TaggedTF.encode]

private lemma taggedTF_encode_head {n : ℕ} (t : TaggedTF n) :
    t.encode[0]'(List.length_pos_of_ne_nil (taggedTF_encode_ne_nil t)) = t.encode.headD 0 := by
  cases t <;> rfl

set_option maxHeartbeats 1200000 in
theorem dtaCompileTF_meets {ws : ℕ} {prog : Program}
    {f atomP negP andP projP : ℕ} {Tfill Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dtaCompileTF f atomP negP andP projP))
    (hatom : Meets ws prog atomP ((dtaCompileTFAtomSpec ws).withCost fun d _ =>
      d.t.timeNeed Tfill Tcopy d.ℓ d.lv))
    (hneg : Meets ws prog negP ((dtaAllocNegSpec ws).withCost fun ⟨σ, n, A, _, _⟩ _ =>
      Tcopy (σ * 2 ^ n * A.numStates * A.numStates) + 60 * A.numStates + 160))
    (hand : Meets ws prog andP ((dtaAllocAndSpec ws).withCost fun ⟨σ, n, A, B, _, _, _⟩ _ =>
      80 * (A.numStates * B.numStates) +
      140 * (σ * 2 ^ n * (A.numStates * B.numStates * (A.numStates * B.numStates))) + 300))
    (hproj : Meets ws prog projP ((dtaAllocProjectSpec ws).withCost fun ⟨σ, n, A, _, _⟩ _ =>
      80 * A.numStates +
      2 ^ A.numStates * (90 * A.numStates + 80) +
      σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) *
        (A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200) + 400)) :
    Meets ws prog f ((dtaCompileTFSpec ws).withCost fun d _ => d.t.timeNeed Tfill Tcopy d.ℓ d.lv + 80) := by
  change Meets ws prog atomP ((dtaCompileTFAtomSpec ws).withCost fun d _ => cTFAtom Tfill Tcopy d) at hatom
  change Meets ws prog negP ((dtaAllocNegSpec ws).withCost fun x _ => cTFNeg Tcopy x) at hneg
  change Meets ws prog andP ((dtaAllocAndSpec ws).withCost fun x _ => cTFAnd x) at hand
  change Meets ws prog projP ((dtaAllocProjectSpec ws).withCost fun x _ => cTFProj x) at hproj
  refine meets_of_below (fun d _ => d.t.size) hp_proc fun N hN => ?_
  sep_enter d with hmeas hval hws hpO_ws hflen
  sep_words
  rcases d with ⟨ℓ, lv, n, t, preCode, sufCode, r⟩
  dsimp only at hmeas hval hws hpO_ws hflen hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8 hwords_9 hwords_10 hwords_11 hwords_12 hwords_13 ⊢
  wr_set σ := treeAlphabetSize ℓ lv 1
  have h256 : 256 < 2 ^ ws :=
    lt_of_le_of_lt (le_trans (taggedTF_wsNeed_ge_256 ℓ lv t) (Nat.le_add_left _ _)) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h6_ws : 6 < 2 ^ ws := by wr_omega
  have h7_ws : 7 < 2 ^ ws := by wr_omega
  have hne : t.encode ≠ [] := taggedTF_encode_ne_nil t
  have hfull_ne : preCode ++ t.encode ++ sufCode ≠ [] := by simp [hne]
  have hpC_end : pCode + (preCode ++ t.encode ++ sufCode).length ≤ 2 ^ ws := hwords hfull_ne
  have hpos_lt : preCode.length < (preCode ++ t.encode ++ sufCode).length := by
    have : 0 < t.encode.length := List.length_pos_of_ne_nil hne
    simp; wr_omega
  have hget0 : (preCode ++ t.encode ++ sufCode)[preCode.length]'hpos_lt = t.encode.headD 0 := by
    have h0 : (preCode ++ t.encode ++ sufCode)[preCode.length]'hpos_lt =
        t.encode[0]'(List.length_pos_of_ne_nil hne) := by
      simp only [List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_append_left (List.length_pos_of_ne_nil hne)]
    rw [h0, taggedTF_encode_head]
  by_cases hat : t.IsAtom
  · have hhead_lt : t.encode.headD 0 < 6 := taggedTF_encode_head_lt_6_of_atom hat
    have hcat : cTFAtom Tfill Tcopy ⟨ℓ, lv, n, t, preCode, sufCode, r⟩ =
        t.timeNeed Tfill Tcopy ℓ lv := rfl
    repeat sep_step
    sep_step from ⟨ℓ, lv, n, t, preCode, sufCode, r⟩
    sep_step -- return hp1
  · cases t with
    | bot | sub _ _ | labPred _ _ _ | isSingleton _ | leftChild _ _ | rightChild _ _ =>
      exact False.elim (hat trivial)
    | neg φ =>
      dsimp only [TaggedTF.size, TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
        TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, TaggedTF.Valid, List.headD] at hmeas hval hws hflen hget0 ⊢
      wr_set A := φ.toDTA ℓ lv
      have hA_eq : A.numStates = (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates := rfl
      wr_set wSub := φ.heapNeed ℓ lv
      wr_set wOut := dtaTableWords σ n A.numStates
      have hsym_ws : σ * 2 ^ n < 2 ^ ws := by
        have : σ * 2 ^ n ≤ wOut := symCount_le_dtaTableWords σ n A.numStates A.init.pos
        wr_omega
      have hsplit_code : preCode ++ (6 :: φ.encode) ++ sufCode = (preCode ++ [6]) ++ φ.encode ++ sufCode := by
        simp [List.append_assoc]
      sep_apply (show Assn.free hp (4 + wSub + wOut + r) =
          Assn.free hp 4 * Assn.free (hp + 4) (wSub + (wOut + r)) by
        rw [show 4 + wSub + wOut + r = 4 + (wSub + (wOut + r)) by wr_omega, free_split_add])
      sep_apply (free_le_block hp 4)
      sep_step -- pos
      sep_step -- tag
      sep_step -- mem[pCur] := pos + 1
      have htag6 : (preCode ++ (6 :: φ.encode) ++ sufCode)[preCode.length]'hpos_lt = 6 := hget0
      repeat sep_step
      wr_set pre1 : List ℕ := preCode ++ [6]
      have hpre1_len : pre1.length = preCode.length + 1 := by simp [pre1]
      sep_apply (show Assn.list pCode (preCode ++ (6 :: φ.encode) ++ sufCode) =
          Assn.list pCode (pre1 ++ φ.encode ++ sufCode) by rw [hsplit_code])
      sep_apply (show (pCur ↦ preCode.length + 1) = (pCur ↦ pre1.length) by rw [hpre1_len])
      have hws_sub : φ.wsNeed ℓ lv ≤ max (φ.wsNeed ℓ lv) (A.numStates + 256) := le_max_left _ _
      sep_step from ⟨ℓ, lv, n, φ, pre1, sufCode, wOut + r⟩
      have hcNeg : cTFNeg Tcopy ⟨σ, n, A, pAccOut, r⟩ =
          Tcopy (treeAlphabetSize ℓ lv 1 * 2 ^ n * (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates *
            (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates) +
          60 * (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates + 160 := rfl
      have hA_eq : A.numStates = (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates := rfl
      have hws_neg : hp2 + wOut + r + A.numStates + 64 < 2 ^ ws := by
        have : A.numStates + 256 ≤ max (φ.wsNeed ℓ lv) (A.numStates + 256) := le_max_right _ _
        wr_omega
      sep_step -- seq_assoc
      sep_step from ⟨σ, n, A, pAccOut, r⟩
      have hdt_sub : dtaTableWords (treeAlphabetSize ℓ lv 1) n A.numStates =
          dtaTableWords (treeAlphabetSize ℓ lv 1) n (TaggedTF.toDTA ℓ lv φ).numStates := rfl
      have hdt_neg : dtaTableWords σ n A.neg.numStates = wOut := rfl
      have hcol1 : Assn.list hp [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] ≤
          Assn.block hp 4 := Assn.list_le_block rfl
      have hcol2 : Assn.block (hp + 4) (pAccOut - (hp + 4)) *
          Assn.list pAccOut (acceptTableList A) *
          Assn.list (pAccOut + A.numStates) (deltaTableList A) ≤
          Assn.block (hp + 4) wSub := by
        have h := dtaOwned_le_block (hp0 := hp + 4) (pAcc := pAccOut) (by wr_omega) A
        have heq : (pAccOut - (hp + 4)) + dtaTableWords (treeAlphabetSize ℓ lv 1) n A.numStates = wSub := by wr_omega
        simpa [dtaOwned, heq] using h
      sep_apply hcol1
      sep_apply hcol2
      sep_apply (show Assn.block hp 4 * Assn.block (hp + 4) wSub = Assn.block hp (hp2 - hp) by
        rw [merge_blocks2]; congr 1; wr_omega)
      sep_apply (show Assn.list pCode (pre1 ++ φ.encode ++ sufCode) =
          Assn.list pCode (preCode ++ (6 :: φ.encode) ++ sufCode) by rw [hsplit_code])
      sep_apply (show (pCur ↦ pre1.length + φ.encode.length) =
          (pCur ↦ preCode.length + (6 :: φ.encode).length) by congr 1; simp [pre1]; wr_omega)
      sep_step -- return hp3
    | and φ ψ =>
      dsimp only [TaggedTF.size, TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
        TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, TaggedTF.Valid, List.headD] at hmeas hval hws hflen hget0 ⊢
      obtain ⟨hval1, hval2⟩ := hval
      wr_set A := φ.toDTA ℓ lv
      wr_set B := ψ.toDTA ℓ lv
      wr_set w1 := φ.heapNeed ℓ lv
      wr_set w2 := ψ.heapNeed ℓ lv
      wr_set wOut := dtaTableWords σ n (A.numStates * B.numStates)
      have hsym_ws : σ * 2 ^ n < 2 ^ ws := by
        have : σ * 2 ^ n ≤ wOut :=
          symCount_le_dtaTableWords σ n (A.numStates * B.numStates) (Nat.mul_pos A.init.pos B.init.pos)
        wr_omega
      have hsplit1 : preCode ++ (7 :: (φ.encode ++ ψ.encode)) ++ sufCode =
          (preCode ++ [7]) ++ φ.encode ++ (ψ.encode ++ sufCode) := by
        simp [List.append_assoc]
      have hsplit2 : (preCode ++ [7]) ++ φ.encode ++ (ψ.encode ++ sufCode) =
          (preCode ++ [7] ++ φ.encode) ++ ψ.encode ++ sufCode := by
        simp [List.append_assoc]
      sep_apply (show Assn.free hp (8 + w1 + w2 + wOut + r) =
          Assn.free hp 4 * Assn.free (hp + 4) 4 * Assn.free (hp + 8) (w1 + (w2 + (wOut + r))) by
        rw [show 8 + w1 + w2 + wOut + r = 4 + (4 + (w1 + (w2 + (wOut + r)))) by wr_omega,
          free_split_add, free_split_add, ← mul_assoc, show hp + 4 + 4 = hp + 8 by wr_omega])
      sep_apply (free_le_block hp 4)
      sep_apply (free_le_block (hp + 4) 4)
      sep_step -- pos
      sep_step -- tag
      sep_step -- mem[pCur] := pos + 1
      have htag7 : (preCode ++ (7 :: (φ.encode ++ ψ.encode)) ++ sufCode)[preCode.length]'hpos_lt = 7 := hget0
      repeat sep_step
      wr_set pre1 : List ℕ := preCode ++ [7]
      wr_set pre2 : List ℕ := pre1 ++ φ.encode
      have hpre1_len : pre1.length = preCode.length + 1 := by simp [pre1]
      have hpre2_len : pre2.length = pre1.length + φ.encode.length := by simp [pre2]
      sep_apply (show Assn.list pCode (preCode ++ (7 :: (φ.encode ++ ψ.encode)) ++ sufCode) =
          Assn.list pCode (pre1 ++ φ.encode ++ (ψ.encode ++ sufCode)) by rw [hsplit1])
      sep_apply (show (pCur ↦ preCode.length + 1) = (pCur ↦ pre1.length) by rw [hpre1_len])
      wr_set qa := (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates
      wr_set qb := (TaggedTF.toTreeFormula ℓ lv ψ).toDTA.numStates
      have hA_eq : A.numStates = qa := rfl
      have hB_eq : B.numStates = qb := rfl
      have hws1 : φ.wsNeed ℓ lv ≤ max (max (φ.wsNeed ℓ lv) (ψ.wsNeed ℓ lv))
          ((qa * qb) * (qa * qb) + qa + qb + 256) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hws2 : ψ.wsNeed ℓ lv ≤ max (max (φ.wsNeed ℓ lv) (ψ.wsNeed ℓ lv))
          ((qa * qb) * (qa * qb) + qa + qb + 256) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hwsA : (qa * qb) * (qa * qb) + qa + qb + 256 ≤
          max (max (φ.wsNeed ℓ lv) (ψ.wsNeed ℓ lv))
            ((qa * qb) * (qa * qb) + qa + qb + 256) :=
        le_max_right _ _
      have hwsA_eq : A.numStates * B.numStates * (A.numStates * B.numStates) = (qa * qb) * (qa * qb) := rfl
      sep_step from ⟨ℓ, lv, n, φ, pre1, ψ.encode ++ sufCode, w2 + (wOut + r)⟩
      sep_apply (show Assn.list pCode (pre1 ++ φ.encode ++ (ψ.encode ++ sufCode)) =
          Assn.list pCode (pre2 ++ ψ.encode ++ sufCode) by rw [hsplit2])
      sep_apply (show (pCur ↦ pre1.length + φ.encode.length) = (pCur ↦ pre2.length) by rw [hpre2_len])
      sep_step -- seq_assoc
      sep_step from ⟨ℓ, lv, n, ψ, pre2, sufCode, wOut + r⟩
      have hcAnd : cTFAnd ⟨σ, n, A, B, pAccOut, pAccOut_1, r⟩ =
          80 * (qa * qb) +
          140 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * (qa * qb * (qa * qb))) + 300 := rfl
      sep_step -- seq_assoc
      sep_step from ⟨σ, n, A, B, pAccOut, pAccOut_1, r⟩
      have hdt1 : dtaTableWords (treeAlphabetSize ℓ lv 1) n A.numStates =
          dtaTableWords (treeAlphabetSize ℓ lv 1) n (TaggedTF.toDTA ℓ lv φ).numStates := rfl
      have hdt2 : dtaTableWords (treeAlphabetSize ℓ lv 1) n B.numStates =
          dtaTableWords (treeAlphabetSize ℓ lv 1) n (TaggedTF.toDTA ℓ lv ψ).numStates := rfl
      have hdt_and : dtaTableWords σ n (A.and B).numStates = wOut := rfl
      have hcol0 : Assn.list hp [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] *
          Assn.list (hp + 4) [B.numStates, B.init.1, pAccOut_1, pAccOut_1 + B.numStates] ≤
          Assn.block hp 8 := by
        calc _ ≤ Assn.block hp 4 * Assn.block (hp + 4) 4 :=
              Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)
          _ = Assn.block hp 8 := merge_blocks2 hp 4 4
      have hcol1 : Assn.block (hp + 8) (pAccOut - (hp + 8)) *
          Assn.list pAccOut (acceptTableList A) *
          Assn.list (pAccOut + A.numStates) (deltaTableList A) ≤
          Assn.block (hp + 8) w1 := by
        have h := dtaOwned_le_block (hp0 := hp + 8) (pAcc := pAccOut) (by wr_omega) A
        have heq : (pAccOut - (hp + 8)) + dtaTableWords (treeAlphabetSize ℓ lv 1) n A.numStates = w1 := by wr_omega
        simpa [dtaOwned, heq] using h
      have hcol2 : Assn.block hp2 (pAccOut_1 - hp2) *
          Assn.list pAccOut_1 (acceptTableList B) *
          Assn.list (pAccOut_1 + B.numStates) (deltaTableList B) ≤
          Assn.block hp2 w2 := by
        have h := dtaOwned_le_block (hp0 := hp2) (pAcc := pAccOut_1) (by wr_omega) B
        have heq : (pAccOut_1 - hp2) + dtaTableWords (treeAlphabetSize ℓ lv 1) n B.numStates = w2 := by wr_omega
        simpa [dtaOwned, heq] using h
      sep_apply hcol0
      sep_apply hcol1
      sep_apply hcol2
      sep_apply (show Assn.block hp 8 * Assn.block (hp + 8) w1 * Assn.block hp2 w2 =
          Assn.block hp (hp3 - hp) by
        have h2 : hp2 = hp + (8 + w1) := by wr_omega
        have h3 : hp3 - hp = 8 + w1 + w2 := by wr_omega
        rw [h3, h2, merge_blocks2, merge_blocks2])
      sep_apply (show Assn.list pCode (pre2 ++ ψ.encode ++ sufCode) =
          Assn.list pCode (preCode ++ (7 :: (φ.encode ++ ψ.encode)) ++ sufCode) by
        rw [← hsplit2, ← hsplit1])
      sep_apply (show (pCur ↦ pre2.length + ψ.encode.length) =
          (pCur ↦ preCode.length + (7 :: (φ.encode ++ ψ.encode)).length) by
        congr 1; simp [pre2, pre1]; wr_omega)
      sep_step -- return hp4
    | ex φ =>
      dsimp only [TaggedTF.size, TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
        TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, TaggedTF.Valid, List.headD] at hmeas hval hws hflen hget0 ⊢
      wr_set A := φ.toDTA ℓ lv
      wr_set qa := (TaggedTF.toTreeFormula ℓ lv φ).toDTA.numStates
      have hA_eq : A.numStates = qa := rfl
      wr_set wSub := φ.heapNeed ℓ lv
      wr_set wOut := dtaTableWords σ n (2 ^ A.numStates)
      have h2pow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hws_sub : φ.wsNeed ℓ lv ≤ max (φ.wsNeed ℓ lv)
          (treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * qa * qa + 2 ^ qa * 2 ^ qa +
            2 ^ (n + 1) + n + 256) := le_max_left _ _
      have hws_ex : treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * qa * qa + 2 ^ qa * 2 ^ qa +
          2 ^ (n + 1) + n + 256 ≤ max (φ.wsNeed ℓ lv)
          (treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * qa * qa + 2 ^ qa * 2 ^ qa +
            2 ^ (n + 1) + n + 256) := le_max_right _ _
      have hdel_len : (deltaTableList A).length = treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * qa * qa := by
        rw [length_deltaTableList, hA_eq]; ring
      have hpow_eq : 2 ^ A.numStates * 2 ^ A.numStates = 2 ^ qa * 2 ^ qa := rfl
      have hsym_ws : σ * 2 ^ n < 2 ^ ws := by
        have : σ * 2 ^ n ≤ wOut :=
          symCount_le_dtaTableWords σ n (2 ^ A.numStates) (Nat.two_pow_pos _)
        wr_omega
      have hsplit_code : preCode ++ (8 :: φ.encode) ++ sufCode = (preCode ++ [8]) ++ φ.encode ++ sufCode := by
        simp [List.append_assoc]
      sep_apply (show Assn.free hp (4 + wSub + A.numStates + wOut + r) =
          Assn.free hp 4 * Assn.free (hp + 4) (wSub + (A.numStates + wOut + r)) by
        rw [show 4 + wSub + A.numStates + wOut + r = 4 + (wSub + (A.numStates + wOut + r)) by wr_omega,
          free_split_add])
      sep_apply (free_le_block hp 4)
      sep_step -- pos
      sep_step -- tag
      sep_step -- mem[pCur] := pos + 1
      have htag8 : (preCode ++ (8 :: φ.encode) ++ sufCode)[preCode.length]'hpos_lt = 8 := hget0
      repeat sep_step
      wr_set pre1 : List ℕ := preCode ++ [8]
      have hpre1_len : pre1.length = preCode.length + 1 := by simp [pre1]
      sep_apply (show Assn.list pCode (preCode ++ (8 :: φ.encode) ++ sufCode) =
          Assn.list pCode (pre1 ++ φ.encode ++ sufCode) by rw [hsplit_code])
      sep_apply (show (pCur ↦ preCode.length + 1) = (pCur ↦ pre1.length) by rw [hpre1_len])
      have h2n_ws : 2 * 2 ^ n < 2 ^ ws := by wr_omega
      sep_step from ⟨ℓ, lv, n + 1, φ, pre1, sufCode, A.numStates + wOut + r⟩
      have hcProj : cTFProj ⟨σ, n, A, pAccOut, r⟩ =
          80 * qa + 2 ^ qa * (90 * qa + 80) +
          treeAlphabetSize ℓ lv 1 * 2 ^ n * (2 ^ qa * 2 ^ qa) *
            (qa * (110 * qa + 120) + 110 * qa + 200) + 400 := rfl
      sep_step from ⟨σ, n, A, pAccOut, r⟩
      have hdt_sub : dtaTableWords (treeAlphabetSize ℓ lv 1) (n + 1) A.numStates =
          dtaTableWords (treeAlphabetSize ℓ lv 1) (n + 1) (TaggedTF.toDTA ℓ lv φ).numStates := rfl
      have hdt_ex : dtaTableWords σ n A.project.numStates = wOut := rfl
      have hcol1 : Assn.list hp [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] ≤
          Assn.block hp 4 := Assn.list_le_block rfl
      have hcol2 : Assn.block (hp + 4) (pAccOut - (hp + 4)) *
          Assn.list pAccOut (acceptTableList A) *
          Assn.list (pAccOut + A.numStates) (deltaTableList A) ≤
          Assn.block (hp + 4) wSub := by
        have h := dtaOwned_le_block (hp0 := hp + 4) (pAcc := pAccOut) (by wr_omega) A
        have heq : (pAccOut - (hp + 4)) + dtaTableWords (treeAlphabetSize ℓ lv 1) (n + 1) A.numStates = wSub := by wr_omega
        simpa [dtaOwned, heq] using h
      sep_apply hcol1
      sep_apply hcol2
      sep_apply (show Assn.block hp 4 * Assn.block (hp + 4) wSub * Assn.block hp2 A.numStates =
          Assn.block hp ((hp2 + A.numStates) - hp) by
        have h2 : hp2 = hp + (4 + wSub) := by wr_omega
        have h3 : (hp2 + A.numStates) - hp = 4 + wSub + A.numStates := by wr_omega
        rw [h3, h2, merge_blocks2, merge_blocks2])
      sep_apply (show Assn.list pCode (pre1 ++ φ.encode ++ sufCode) =
          Assn.list pCode (preCode ++ (8 :: φ.encode) ++ sufCode) by rw [hsplit_code])
      sep_apply (show (pCur ↦ pre1.length + φ.encode.length) =
          (pCur ↦ preCode.length + (8 :: φ.encode).length) by congr 1; simp [pre1]; wr_omega)
      sep_step -- return hp3

end WramTFCompile

end MinorDecomp.Dyn
