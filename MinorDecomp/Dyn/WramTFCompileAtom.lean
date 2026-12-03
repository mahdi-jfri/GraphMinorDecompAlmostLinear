module

public import MinorDecomp.Dyn.WramDTAAlloc2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Tagged Tree-MSO AST and Verified Atomic Bytecode Compiler

Defines `TaggedTF n`, the 9-constructor tree-MSO AST whose `.labPred` nodes carry explicit
`(tag, param)` indices decoded via `predOfTag` (`WramDTAPreds.lean`), together with:
* prefix bytecode serialization `TaggedTF.encode : TaggedTF n → List ℕ` (tags `0..8`),
* exact translation `TaggedTF.toTreeFormula ℓ lv : TaggedTF n → TreeFormula (treeAlphabetSize ℓ lv 1) n`,
* exact heap, word-size slack, and runtime bounds (`heapNeed`, `wsNeed`, `timeNeed`),
* verified Word-RAM atomic bytecode dispatcher `dtaCompileTFAtom` handling tags `0..5`
  (`bot`, `sub`, `labPred`, `isSingleton`, `leftChild`, `rightChild`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section TaggedTreeFormula

/-- 9-constructor tree-MSO AST with explicit predicate tags `(tag, param)` decoded by `predOfTag`. -/
inductive TaggedTF : ℕ → Type
  | bot {n : ℕ} : TaggedTF n
  | sub {n : ℕ} (X Y : Fin n) : TaggedTF n
  | labPred {n : ℕ} (tag param : ℕ) (X : Fin n) : TaggedTF n
  | isSingleton {n : ℕ} (X : Fin n) : TaggedTF n
  | leftChild {n : ℕ} (X Y : Fin n) : TaggedTF n
  | rightChild {n : ℕ} (X Y : Fin n) : TaggedTF n
  | neg {n : ℕ} (φ : TaggedTF n) : TaggedTF n
  | and {n : ℕ} (φ ψ : TaggedTF n) : TaggedTF n
  | ex {n : ℕ} (φ : TaggedTF (n + 1)) : TaggedTF n

namespace TaggedTF

/-- Structural size of a `TaggedTF` (strictly decreasing on recursive subformulas). -/
def size : {n : ℕ} → TaggedTF n → ℕ
  | _, .bot => 1
  | _, .sub _ _ => 1
  | _, .labPred _ _ _ => 1
  | _, .isSingleton _ => 1
  | _, .leftChild _ _ => 1
  | _, .rightChild _ _ => 1
  | _, .neg φ => 1 + φ.size
  | _, .and φ ψ => 1 + φ.size + ψ.size
  | _, .ex φ => 1 + φ.size

/-- Prefix bytecode encoding of `TaggedTF n` (tags `0..8`). -/
def encode : {n : ℕ} → TaggedTF n → List ℕ
  | _, .bot => [0]
  | _, .sub X Y => [1, X.1, Y.1]
  | _, .labPred tag param X => [2, tag, param, X.1]
  | _, .isSingleton X => [3, X.1]
  | _, .leftChild X Y => [4, X.1, Y.1]
  | _, .rightChild X Y => [5, X.1, Y.1]
  | _, .neg φ => 6 :: φ.encode
  | _, .and φ ψ => 7 :: (φ.encode ++ ψ.encode)
  | _, .ex φ => 8 :: φ.encode

/-- Exact semantic interpretation as a `TreeFormula (treeAlphabetSize ℓ lv 1) n`. -/
def toTreeFormula (ℓ lv : ℕ) : {n : ℕ} → TaggedTF n → TreeFormula (treeAlphabetSize ℓ lv 1) n
  | _, .bot => .bot
  | _, .sub X Y => .sub X Y
  | _, .labPred tag param X => .labPred (predOfTag ℓ lv tag param) X
  | _, .isSingleton X => .isSingleton X
  | _, .leftChild X Y => .leftChild X Y
  | _, .rightChild X Y => .rightChild X Y
  | _, .neg φ => .neg (φ.toTreeFormula ℓ lv)
  | _, .and φ ψ => .and (φ.toTreeFormula ℓ lv) (ψ.toTreeFormula ℓ lv)
  | _, .ex φ => .ex (φ.toTreeFormula ℓ lv)

/-- Compiled DTA of `t : TaggedTF n`. -/
abbrev toDTA (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    DTA (Fin (treeAlphabetSize ℓ lv 1) × (Fin n → Bool)) :=
  (t.toTreeFormula ℓ lv).toDTA

/-- Predicate-parameter validity of `t : TaggedTF n` for `(ℓ, lv)`. -/
def Valid (ℓ lv : ℕ) : {n : ℕ} → TaggedTF n → Prop
  | _, .bot => 0 < lv
  | _, .sub _ _ => 0 < lv
  | _, .labPred tag param _ => 0 < lv ∧ (tag = 1 → 0 < param) ∧ (tag = 5 → param ≤ ℓ)
  | _, .isSingleton _ => 0 < lv
  | _, .leftChild _ _ => 0 < lv
  | _, .rightChild _ _ => 0 < lv
  | _, .neg φ => φ.Valid ℓ lv
  | _, .and φ ψ => φ.Valid ℓ lv ∧ ψ.Valid ℓ lv
  | _, .ex φ => φ.Valid ℓ lv

/-- Exact bump-heap word consumption of `dtaCompileTF` on `t : TaggedTF n`. -/
def heapNeed (ℓ lv : ℕ) : {n : ℕ} → TaggedTF n → ℕ
  | n, .bot => dtaTableWords (treeAlphabetSize ℓ lv 1) n 1
  | n, .sub _ _ => dtaTableWords (treeAlphabetSize ℓ lv 1) n 2
  | n, .labPred _ _ _ => treeAlphabetSize ℓ lv 1 + dtaTableWords (treeAlphabetSize ℓ lv 1) n 2
  | n, .isSingleton _ => dtaTableWords (treeAlphabetSize ℓ lv 1) n 3
  | n, .leftChild _ _ => dtaTableWords (treeAlphabetSize ℓ lv 1) n 4
  | n, .rightChild _ _ => dtaTableWords (treeAlphabetSize ℓ lv 1) n 4
  | n, .neg φ =>
      4 + φ.heapNeed ℓ lv + dtaTableWords (treeAlphabetSize ℓ lv 1) n (φ.toDTA ℓ lv).numStates
  | n, .and φ ψ =>
      8 + φ.heapNeed ℓ lv + ψ.heapNeed ℓ lv +
        dtaTableWords (treeAlphabetSize ℓ lv 1) n ((φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates)
  | n, .ex φ =>
      4 + φ.heapNeed ℓ lv + (φ.toDTA ℓ lv).numStates +
        dtaTableWords (treeAlphabetSize ℓ lv 1) n (2 ^ (φ.toDTA ℓ lv).numStates)

/-- Extra word-size headroom above `hp + t.heapNeed ℓ lv + r` required by `dtaCompileTF`. -/
def wsNeed (ℓ lv : ℕ) : {n : ℕ} → TaggedTF n → ℕ
  | n, .bot => 2 ^ n + n + 256
  | n, .sub _ _ => 2 ^ n + n + 256
  | n, .labPred _ param _ => 2 ^ n + n + param + 256
  | n, .isSingleton _ => 2 ^ n + n + 256
  | n, .leftChild _ _ => 2 ^ n + n + 256
  | n, .rightChild _ _ => 2 ^ n + n + 256
  | _, .neg φ => max (φ.wsNeed ℓ lv) ((φ.toDTA ℓ lv).numStates + 256)
  | _, .and φ ψ =>
      let Q1 := (φ.toDTA ℓ lv).numStates
      let Q2 := (ψ.toDTA ℓ lv).numStates
      max (max (φ.wsNeed ℓ lv) (ψ.wsNeed ℓ lv)) ((Q1 * Q2) * (Q1 * Q2) + Q1 + Q2 + 256)
  | n, .ex φ =>
      let Q := (φ.toDTA ℓ lv).numStates
      let P := 2 ^ Q
      max (φ.wsNeed ℓ lv)
        (treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * Q * Q + P * P + 2 ^ (n + 1) + n + 256)

/-- Exact step-count upper bound for `dtaCompileTF` on `t : TaggedTF n`. -/
def timeNeed (Tfill Tcopy : ℕ → ℕ) (ℓ lv : ℕ) : {n : ℕ} → TaggedTF n → ℕ
  | n, .bot => Tfill (treeAlphabetSize ℓ lv 1 * 2 ^ n) + 300
  | n, .sub _ _ => 80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 400
  | n, .labPred _ _ _ =>
      40 * n + 160 * treeAlphabetSize ℓ lv 1 +
        220 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 450
  | n, .isSingleton _ => 40 * n + 150 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 9) + 400
  | n, .leftChild _ _ => 80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 16) + 450
  | n, .rightChild _ _ => 80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 16) + 450
  | n, .neg φ =>
      let Q := (φ.toDTA ℓ lv).numStates
      φ.timeNeed Tfill Tcopy ℓ lv +
        Tcopy (treeAlphabetSize ℓ lv 1 * 2 ^ n * Q * Q) + 60 * Q + 450
  | n, .and φ ψ =>
      let Q1 := (φ.toDTA ℓ lv).numStates
      let Q2 := (ψ.toDTA ℓ lv).numStates
      φ.timeNeed Tfill Tcopy ℓ lv + ψ.timeNeed Tfill Tcopy ℓ lv +
        80 * (Q1 * Q2) +
        140 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * (Q1 * Q2 * (Q1 * Q2))) + 650
  | n, .ex φ =>
      let Q := (φ.toDTA ℓ lv).numStates
      φ.timeNeed Tfill Tcopy ℓ lv +
        80 * Q + 2 ^ Q * (90 * Q + 80) +
        treeAlphabetSize ℓ lv 1 * 2 ^ n * (2 ^ Q * 2 ^ Q) *
          (Q * (110 * Q + 120) + 110 * Q + 200) + 700

/-- Predicate selecting atomic `TaggedTF` nodes (tags `0..5`). -/
def IsAtom : {n : ℕ} → TaggedTF n → Prop
  | _, .bot => True
  | _, .sub _ _ => True
  | _, .labPred _ _ _ => True
  | _, .isSingleton _ => True
  | _, .leftChild _ _ => True
  | _, .rightChild _ _ => True
  | _, .neg _ => False
  | _, .and _ _ => False
  | _, .ex _ => False

end TaggedTF

/-! ## Atomic Bytecode Compiler (`dtaCompileTFAtom`, tags `0..5`) -/

wram_def dtaCompileTFAtom (botP subP labP singP childP : ℕ)
    (tag, pCode, pCur, pOut, sig, pow2n, pow3, B, lv, hp) {
  pos := mem[pCur]
  if tag == 0 {
    hp1 := botP(pOut, sig, pow2n, hp)
    return hp1
  }
  if tag == 1 {
    X := mem[pCode + pos]
    Y := mem[pCode + pos + 1]
    mem[pCur] := pos + 2
    hp1 := subP(pOut, sig, pow2n, X, Y, hp)
    return hp1
  }
  if tag == 2 {
    ptag := mem[pCode + pos]
    param := mem[pCode + pos + 1]
    X := mem[pCode + pos + 2]
    mem[pCur] := pos + 3
    hp1 := labP(pOut, sig, pow2n, ptag, param, pow3, B, lv, X, hp)
    return hp1
  }
  if tag == 3 {
    X := mem[pCode + pos]
    mem[pCur] := pos + 1
    hp1 := singP(pOut, sig, pow2n, X, hp)
    return hp1
  }
  if tag == 4 {
    X := mem[pCode + pos]
    Y := mem[pCode + pos + 1]
    mem[pCur] := pos + 2
    hp1 := childP(pOut, sig, pow2n, 0, X, Y, hp)
    return hp1
  }
  X := mem[pCode + pos]
  Y := mem[pCode + pos + 1]
  mem[pCur] := pos + 2
  hp1 := childP(pOut, sig, pow2n, 1, X, Y, hp)
  return hp1
}

/-- Input bundle for `dtaCompileTFAtomSpec`. -/
structure TFAtomIn where
  ℓ : ℕ
  lv : ℕ
  n : ℕ
  t : TaggedTF n
  preCode : List ℕ
  sufCode : List ℕ
  r : ℕ

def dtaCompileTFAtomSpec (ws : ℕ) : Spec TFAtomIn where
  pre := fun d args =>
    ⨆ (pCode : ℕ) (pCur : ℕ) (pOut : ℕ) (hp : ℕ),
      let σ := treeAlphabetSize d.ℓ d.lv 1
      let full := d.preCode ++ d.t.encode ++ d.sufCode
      ⌜args = [d.t.encode.headD 0, pCode, pCur, pOut, σ, 2 ^ d.n, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, hp] ∧
        d.t.IsAtom ∧ d.t.Valid d.ℓ d.lv ∧
        hp + d.t.heapNeed d.ℓ d.lv + d.r + d.t.wsNeed d.ℓ d.lv < 2 ^ ws ∧
        pOut + 4 < 2 ^ ws ∧ full.length + 16 < 2 ^ ws⌝ *
      Assn.list pCode full *
      (pCur ↦ d.preCode.length + 1) *
      Assn.block pOut 4 *
      Assn.free hp (d.t.heapNeed d.ℓ d.lv + d.r)
  post := fun d args hp1 =>
    ⨆ (pCode : ℕ) (pCur : ℕ) (pOut : ℕ) (hp : ℕ) (pAccOut : ℕ),
      let σ := treeAlphabetSize d.ℓ d.lv 1
      let A := d.t.toDTA d.ℓ d.lv
      let full := d.preCode ++ d.t.encode ++ d.sufCode
      ⌜args = [d.t.encode.headD 0, pCode, pCur, pOut, σ, 2 ^ d.n, 3 ^ (d.ℓ + 1), d.ℓ + 1, d.lv, hp] ∧
        hp ≤ pAccOut ∧ hp1 = pAccOut + dtaTableWords σ d.n A.numStates ∧
        hp1 = hp + d.t.heapNeed d.ℓ d.lv⌝ *
      Assn.list pCode full *
      (pCur ↦ d.preCode.length + d.t.encode.length) *
      Assn.list pOut [A.numStates, A.init.1, pAccOut, pAccOut + A.numStates] *
      Assn.block hp (pAccOut - hp) *
      Assn.list pAccOut (acceptTableList A) *
      Assn.list (pAccOut + A.numStates) (deltaTableList A) *
      Assn.free hp1 d.r

private def cAtomBot (Tfill : ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  Tfill (x.1 * 2 ^ x.2.1) + 120

private def cAtomSub (x : Σ σ n : ℕ, Fin n × Fin n × ℕ) : ℕ :=
  80 * x.2.1 + 200 * (x.1 * 2 ^ x.2.1 * 4) + 220

private def cAtomLab (x : Σ ℓ lv n : ℕ, ℕ × ℕ × Fin n × ℕ) : ℕ :=
  40 * x.2.2.1 + 160 * treeAlphabetSize x.1 x.2.1 1 +
    220 * (treeAlphabetSize x.1 x.2.1 1 * 2 ^ x.2.2.1 * 4) + 260

private def cAtomSing (x : Σ σ n : ℕ, Fin n × ℕ) : ℕ :=
  40 * x.2.1 + 150 * (x.1 * 2 ^ x.2.1 * 9) + 200

private def cAtomChild (x : Σ σ n : ℕ, Bool × Fin n × Fin n × ℕ) : ℕ :=
  80 * x.2.1 + 200 * (x.1 * 2 ^ x.2.1 * 16) + 240

private lemma getElem_pre_mid_suf {pre mid suf : List ℕ} {i : ℕ} (hi : i < mid.length) :
    (pre ++ mid ++ suf)[pre.length + i]'(by simp; wr_omega) = mid[i]'hi := by
  simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pre.length i),
    Nat.add_sub_cancel_left, List.getElem_append_left hi]

private lemma pre_cons_suf_ne_nil (pre suf : List ℕ) (a : ℕ) (rest : List ℕ) :
    pre ++ (a :: rest) ++ suf ≠ [] :=
  List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil a rest)) suf

private lemma attach_empty_block (hp : ℕ) (P : Assn) :
    P = Assn.block hp (hp - hp) * P := by
  simp [Assn.block_zero]

set_option maxHeartbeats 800000 in
theorem dtaCompileTFAtom_meets {ws : ℕ} {prog : Program}
    {f botP subP labP singP childP : ℕ} {Tfill Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dtaCompileTFAtom botP subP labP singP childP))
    (hbot : Meets ws prog botP ((dtaAllocBotSpec ws).withCost fun (σ, n, _) _ => Tfill (σ * 2 ^ n) + 120))
    (hsub : Meets ws prog subP ((dtaAllocSubSpec ws).withCost fun ⟨σ, n, _, _, _⟩ _ =>
      80 * n + 200 * (σ * 2 ^ n * 4) + 220))
    (hlab : Meets ws prog labP ((dtaAllocLabPredSpec ws).withCost fun ⟨ℓ, lv, n, _, _, _, _⟩ _ =>
      40 * n + 160 * treeAlphabetSize ℓ lv 1 + 220 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 260))
    (hsing : Meets ws prog singP ((dtaAllocIsSingletonSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      40 * n + 150 * (σ * 2 ^ n * 9) + 200))
    (hchild : Meets ws prog childP ((dtaAllocChildRelSpec ws).withCost fun ⟨σ, n, _, _, _, _⟩ _ =>
      80 * n + 200 * (σ * 2 ^ n * 16) + 240)) :
    Meets ws prog f ((dtaCompileTFAtomSpec ws).withCost fun d _ => d.t.timeNeed Tfill Tcopy d.ℓ d.lv) := by
  change Meets ws prog botP ((dtaAllocBotSpec ws).withCost fun x _ => cAtomBot Tfill x) at hbot
  change Meets ws prog subP ((dtaAllocSubSpec ws).withCost fun x _ => cAtomSub x) at hsub
  change Meets ws prog labP ((dtaAllocLabPredSpec ws).withCost fun x _ => cAtomLab x) at hlab
  change Meets ws prog singP ((dtaAllocIsSingletonSpec ws).withCost fun x _ => cAtomSing x) at hsing
  change Meets ws prog childP ((dtaAllocChildRelSpec ws).withCost fun x _ => cAtomChild x) at hchild
  sep_enter d with hatom hval hws hpO_ws hflen
  sep_words
  rcases d with ⟨ℓ, lv, n, t, preCode, sufCode, r⟩
  dsimp only at hatom hval hws hpO_ws hflen hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8 hwords_9 hwords_10 hwords_11 hwords_12 hwords_13 hwords_14 ⊢
  -- prefix length fits in a word with room for cursor advances
  have hpre_ws : preCode.length + 16 < 2 ^ ws := by
    simp only [List.length_append] at hflen; wr_omega
  cases t with
  | bot =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, List.headD] at hws hflen ⊢
    have hc : cAtomBot Tfill (treeAlphabetSize ℓ lv 1, n, r) =
        Tfill (treeAlphabetSize ℓ lv 1 * 2 ^ n) + 120 := rfl
    sep_step -- pos := mem[pCur]
    sep_step -- if tag == 0 (true branch)
    sep_step -- seq_assoc
    sep_step from (treeAlphabetSize ℓ lv 1, n, r)
    sep_apply (attach_empty_block hp (Assn.list hp (acceptTableList (DTA.bot (Fin (treeAlphabetSize ℓ lv 1) × (Fin n → Bool))))))
    sep_apply (show (pCur ↦ preCode.length + 1) = (pCur ↦ preCode.length + [0].length) from rfl)
    -- `hp1` equals `hp` plus the 1-state table size
    have hhp1_eq : hp1 = hp + dtaTableWords (treeAlphabetSize ℓ lv 1) n 1 := by rw [hhp1]; rfl
    sep_step -- return hp1
  | sub X Y =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, List.headD] at hwords hws hflen ⊢
    have hc : cAtomSub ⟨treeAlphabetSize ℓ lv 1, n, X, Y, r⟩ =
        80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 220 := rfl
    have hget1 : (preCode ++ [1, X.1, Y.1] ++ sufCode)[preCode.length + 1]'(by simp) = X.1 :=
      getElem_pre_mid_suf (mid := [1, X.1, Y.1]) (i := 1) (by simp)
    have hget2 : (preCode ++ [1, X.1, Y.1] ++ sufCode)[preCode.length + 2]'(by simp) = Y.1 :=
      getElem_pre_mid_suf (mid := [1, X.1, Y.1]) (i := 2) (by simp)
    have hpC_end : pCode + (preCode ++ [1, X.1, Y.1] ++ sufCode).length ≤ 2 ^ ws :=
      hwords (pre_cons_suf_ne_nil preCode sufCode 1 [X.1, Y.1])
    have h256 : 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.le_add_left 256 _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    have h2_ws : 2 < 2 ^ ws := by wr_omega
    repeat sep_step
    sep_step from ⟨treeAlphabetSize ℓ lv 1, n, X, Y, r⟩
    sep_apply (attach_empty_block hp (Assn.list hp (acceptTableList (DTA.sub (treeAlphabetSize ℓ lv 1) n X Y))))
    sep_apply (show (pCur ↦ pos + 2) = (pCur ↦ preCode.length + [1, X.1, Y.1].length) by
      rw [hpos]; simp)
    -- `hp1` equals `hp` plus the 2-state table size
    have hhp1_eq : hp1 = hp + dtaTableWords (treeAlphabetSize ℓ lv 1) n 2 := by rw [hhp1]; rfl
    sep_step -- return hp1
  | labPred ptag param X =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, TaggedTF.Valid, List.headD] at hwords hval hws hflen ⊢
    obtain ⟨hlv, ht1, ht5⟩ := hval
    have hc : cAtomLab ⟨ℓ, lv, n, ptag, param, X, r⟩ =
        40 * n + 160 * treeAlphabetSize ℓ lv 1 +
          220 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 260 := rfl
    have hget1 : (preCode ++ [2, ptag, param, X.1] ++ sufCode)[preCode.length + 1]'(by simp) = ptag :=
      getElem_pre_mid_suf (mid := [2, ptag, param, X.1]) (i := 1) (by simp)
    have hget2 : (preCode ++ [2, ptag, param, X.1] ++ sufCode)[preCode.length + 2]'(by simp) = param :=
      getElem_pre_mid_suf (mid := [2, ptag, param, X.1]) (i := 2) (by simp)
    have hget3 : (preCode ++ [2, ptag, param, X.1] ++ sufCode)[preCode.length + 3]'(by simp) = X.1 :=
      getElem_pre_mid_suf (mid := [2, ptag, param, X.1]) (i := 3) (by simp)
    have hpC_end : pCode + (preCode ++ [2, ptag, param, X.1] ++ sufCode).length ≤ 2 ^ ws :=
      hwords (pre_cons_suf_ne_nil preCode sufCode 2 [ptag, param, X.1])
    have h256 : 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.le_add_left 256 _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    have h2_ws : 2 < 2 ^ ws := by wr_omega
    have h3_ws : 3 < 2 ^ ws := by wr_omega
    repeat sep_step
    sep_step from ⟨ℓ, lv, n, ptag, param, X, r⟩
    sep_apply (show Assn.block hp (treeAlphabetSize ℓ lv 1) =
        Assn.block hp (hp + treeAlphabetSize ℓ lv 1 - hp) by congr 1; wr_omega)
    sep_apply (show (pCur ↦ pos + 3) = (pCur ↦ preCode.length + [2, ptag, param, X.1].length) by
      rw [hpos]; simp)
    have hhp1_eq : hp1 = hp + (treeAlphabetSize ℓ lv 1 + dtaTableWords (treeAlphabetSize ℓ lv 1) n 2) := by
      rw [hhp1, Nat.add_assoc]; rfl
    sep_step -- return hp1
  | isSingleton X =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, List.headD] at hwords hws hflen ⊢
    have hc : cAtomSing ⟨treeAlphabetSize ℓ lv 1, n, X, r⟩ =
        40 * n + 150 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 9) + 200 := rfl
    have hget1 : (preCode ++ [3, X.1] ++ sufCode)[preCode.length + 1]'(by simp) = X.1 :=
      getElem_pre_mid_suf (mid := [3, X.1]) (i := 1) (by simp)
    have hpC_end : pCode + (preCode ++ [3, X.1] ++ sufCode).length ≤ 2 ^ ws :=
      hwords (pre_cons_suf_ne_nil preCode sufCode 3 [X.1])
    have h256 : 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.le_add_left 256 _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    have h2_ws : 2 < 2 ^ ws := by wr_omega
    have h3_ws : 3 < 2 ^ ws := by wr_omega
    repeat sep_step
    sep_step from ⟨treeAlphabetSize ℓ lv 1, n, X, r⟩
    sep_apply (attach_empty_block hp (Assn.list hp (acceptTableList (DTA.isSingleton (treeAlphabetSize ℓ lv 1) n X))))
    sep_apply (show (pCur ↦ pos + 1) = (pCur ↦ preCode.length + [3, X.1].length) by
      rw [hpos]; simp)
    -- `hp1` equals `hp` plus the 3-state table size
    have hhp1_eq : hp1 = hp + dtaTableWords (treeAlphabetSize ℓ lv 1) n 3 := by rw [hhp1]; rfl
    sep_step -- return hp1
  | leftChild X Y =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, List.headD] at hwords hws hflen ⊢
    have hc : cAtomChild ⟨treeAlphabetSize ℓ lv 1, n, false, X, Y, r⟩ =
        80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 16) + 240 := rfl
    have hget1 : (preCode ++ [4, X.1, Y.1] ++ sufCode)[preCode.length + 1]'(by simp) = X.1 :=
      getElem_pre_mid_suf (mid := [4, X.1, Y.1]) (i := 1) (by simp)
    have hget2 : (preCode ++ [4, X.1, Y.1] ++ sufCode)[preCode.length + 2]'(by simp) = Y.1 :=
      getElem_pre_mid_suf (mid := [4, X.1, Y.1]) (i := 2) (by simp)
    have hpC_end : pCode + (preCode ++ [4, X.1, Y.1] ++ sufCode).length ≤ 2 ^ ws :=
      hwords (pre_cons_suf_ne_nil preCode sufCode 4 [X.1, Y.1])
    have h256 : 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.le_add_left 256 _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    have h2_ws : 2 < 2 ^ ws := by wr_omega
    have h3_ws : 3 < 2 ^ ws := by wr_omega
    have h4_ws : 4 < 2 ^ ws := by wr_omega
    repeat sep_step
    sep_step from ⟨treeAlphabetSize ℓ lv 1, n, false, X, Y, r⟩
    sep_apply (attach_empty_block hp (Assn.list hp (acceptTableList (DTA.childRel (treeAlphabetSize ℓ lv 1) n false X Y))))
    sep_apply (show (pCur ↦ pos + 2) = (pCur ↦ preCode.length + [4, X.1, Y.1].length) by
      rw [hpos]; simp)
    -- `hp1` equals `hp` plus the 4-state table size
    have hhp1_eq : hp1 = hp + dtaTableWords (treeAlphabetSize ℓ lv 1) n 4 := by rw [hhp1]; rfl
    sep_step -- return hp1
  | rightChild X Y =>
    dsimp only [TaggedTF.encode, TaggedTF.heapNeed, TaggedTF.wsNeed, TaggedTF.timeNeed,
      TaggedTF.toDTA, TaggedTF.toTreeFormula, TreeFormula.toDTA, List.headD] at hwords hws hflen ⊢
    have hc : cAtomChild ⟨treeAlphabetSize ℓ lv 1, n, true, X, Y, r⟩ =
        80 * n + 200 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 16) + 240 := rfl
    have hget1 : (preCode ++ [5, X.1, Y.1] ++ sufCode)[preCode.length + 1]'(by simp) = X.1 :=
      getElem_pre_mid_suf (mid := [5, X.1, Y.1]) (i := 1) (by simp)
    have hget2 : (preCode ++ [5, X.1, Y.1] ++ sufCode)[preCode.length + 2]'(by simp) = Y.1 :=
      getElem_pre_mid_suf (mid := [5, X.1, Y.1]) (i := 2) (by simp)
    have hpC_end : pCode + (preCode ++ [5, X.1, Y.1] ++ sufCode).length ≤ 2 ^ ws :=
      hwords (pre_cons_suf_ne_nil preCode sufCode 5 [X.1, Y.1])
    have h256 : 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.le_add_left 256 _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
    have h1_ws : 1 < 2 ^ ws := by wr_omega
    have h2_ws : 2 < 2 ^ ws := by wr_omega
    have h3_ws : 3 < 2 ^ ws := by wr_omega
    have h4_ws : 4 < 2 ^ ws := by wr_omega
    repeat sep_step
    sep_step from ⟨treeAlphabetSize ℓ lv 1, n, true, X, Y, r⟩
    sep_apply (attach_empty_block hp (Assn.list hp (acceptTableList (DTA.childRel (treeAlphabetSize ℓ lv 1) n true X Y))))
    sep_apply (show (pCur ↦ pos + 2) = (pCur ↦ preCode.length + [5, X.1, Y.1].length) by
      rw [hpos]; simp)
    -- `hp1` equals `hp` plus the 4-state table size
    have hhp1_eq : hp1 = hp + dtaTableWords (treeAlphabetSize ℓ lv 1) n 4 := by rw [hhp1]; rfl
    sep_step -- return hp1
  | neg _ => exact False.elim hatom
  | and _ _ => exact False.elim hatom
  | ex _ => exact False.elim hatom

end TaggedTreeFormula

end MinorDecomp.Dyn
