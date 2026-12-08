module

public import MinorDecomp.Mso.RpnSpec
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM RPN macro emitters (`emitInstr`, `emitOwnerBag`, `emitBagAlive`, `emitInc`)

This file implements deterministic Word-RAM procedures that append fixed RPN instruction chunks
(4 words per instruction) into a flat output buffer, verifying exact agreement with `rpnToWords`
for `rpnOwnerBag`, `rpnBagAlive`, `rpnIncDisj`, and `rpnInc`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Shared buffer-append specification pattern -/

/-- Specification for a Word-RAM procedure that appends `rpnToWords (progOf x)` (of length
`nWords x` words) to `rpnAddr + outPos` inside a free buffer of `rem ≥ nWords x` words and
returns `outPos + nWords x`. -/
def emitRpnSpec (w : ℕ) {α : Type*} (argsOf : α → ℕ → ℕ → List ℕ)
    (extraPre : α → Prop) (progOf : α → List RpnInstr) (nWords : α → ℕ) : Spec (α × ℕ × ℕ) where
  pre := fun (x, outPos, rem) args => ⨆ rpnAddr : ℕ,
    ⌜args = argsOf x rpnAddr outPos ∧
      extraPre x ∧
      nWords x ≤ rem ∧
      rpnAddr + outPos + rem < 2 ^ w ∧
      100 < 2 ^ w⌝ *
    Assn.free (rpnAddr + outPos) rem
  post := fun (x, outPos, rem) args v => ⨆ rpnAddr : ℕ,
    ⌜args = argsOf x rpnAddr outPos ∧
      v = outPos + nWords x⌝ *
    Assn.list (rpnAddr + outPos) (rpnToWords (progOf x)) *
    Assn.free (rpnAddr + (outPos + nWords x)) (rem - nWords x)

/-- Specification specialized to `emitInstr` taking raw 4-tuple `(op, a1, a2, a3)`. -/
abbrev emitInstrSpec (w : ℕ) :=
  (emitRpnSpec w
    (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [rpnAddr, outPos, x.1, x.2.1, x.2.2.1, x.2.2.2])
    (fun x => x.1 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < 2 ^ w ∧ x.2.2.2 < 2 ^ w)
    (fun x => [⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩])
    (fun _ => 4)).withCost fun _ _ => 40

/-- Helper to combine two adjacent emitted `rpnToWords` chunks into `rpnToWords (p₁ ++ p₂)`. -/
theorem rpn_append_list (rpnAddr outPos n : ℕ) (p₁ p₂ : List RpnInstr)
    (hn : 4 * p₁.length = n) :
    Assn.list (rpnAddr + outPos) (rpnToWords p₁) *
    Assn.list (rpnAddr + (outPos + n)) (rpnToWords p₂) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (p₁ ++ p₂)) * Assn.gc := by
  subst hn
  rw [rpnToWords_append, Assn.list_append, length_rpnToWords, Nat.add_assoc]
  exact Assn.le_mul_gc _

/-- Equality form of `rpn_append_list` for chaining multiple adjacent chunks cleanly. -/
private theorem rpn_list_mul (rpnAddr outPos n : ℕ) (p₁ p₂ : List RpnInstr)
    (hn : 4 * p₁.length = n) :
    Assn.list (rpnAddr + outPos) (rpnToWords p₁) *
    Assn.list (rpnAddr + (outPos + n)) (rpnToWords p₂) =
      Assn.list (rpnAddr + outPos) (rpnToWords (p₁ ++ p₂)) := by
  subst hn
  rw [rpnToWords_append, Assn.list_append, length_rpnToWords, Nat.add_assoc]

/-! ## 2. Primitive instruction emitters (`emitInstr`, `emitNeg2`, `emitCloseOr`, `emitCloseAll`) -/

/-- Write a single 4-word RPN instruction `[op, a1, a2, a3]` at `rpnAddr + outPos`,
returning `outPos + 4`. -/
wram_def emitInstr (rpnAddr, outPos, op, a1, a2, a3) {
  base := rpnAddr + outPos
  mem[base + 0] := op
  mem[base + 1] := a1
  mem[base + 2] := a2
  mem[base + 3] := a3
  return outPos + 4
}

theorem emitInstr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitInstr) :
    Meets w p f (emitInstrSpec w) := by
  sep_enter ⟨⟨op, a1, a2, a3⟩, outPos, rem⟩ with hop ha1 ha2 ha3 hrem houtw hw100
  sep_words
  have hfree_split : Assn.free (rpnAddr + outPos) rem ≤
      Assn.list (rpnAddr + outPos) [0, 0, 0, 0] *
      Assn.free (rpnAddr + (outPos + 4)) (rem - 4) * Assn.gc := by
    have hrem4 : rem = 4 + (rem - 4) := by wr_omega
    conv_lhs => rw [hrem4, Assn.free_add', Nat.add_assoc]
    have h4 : Assn.free (rpnAddr + outPos) 4 = Assn.list (rpnAddr + outPos) [0, 0, 0, 0] := rfl
    rw [h4]
    exact Assn.le_mul_gc _
  sep_apply hfree_split
  sep_step -- base := rpnAddr + outPos
  sep_step -- mem[base + 0] := op
  sep_step -- mem[base + 1] := a1
  sep_step -- mem[base + 2] := a2
  sep_step -- mem[base + 3] := a3
  dsimp only [emitInstrSpec, Spec.withCost, emitRpnSpec]
  have hrpn : rpnToWords [⟨op, a1, a2, a3⟩] = [op, a1, a2, a3] := rfl
  rw [hrpn]
  sep_run

/-- Emit two consecutive `neg` instructions (`[neg, neg]`). -/
wram_def emitNeg2 (emitP : ℕ) (rpnAddr, outPos) {
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  return outPos
}

theorem emitNeg2_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (emitNeg2 emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.neg]) (fun _ => 8)).withCost fun _ _ => 110) := by
  sep_enter ⟨_, outPos, rem⟩ with _ hrem houtw hw100
  sep_words
  sep_step from ((5, 0, 0, 0), outPos, rem)
  sep_step from ((5, 0, 0, 0), outPos + 4, rem - 4)
  sep_apply rpn_append_list rpnAddr outPos 4 [RpnInstr.neg] [RpnInstr.neg] rfl
  sep_run

/-- Emit the 3-instruction disjunction closing sequence `[neg, and, neg]`. -/
wram_def emitCloseOr (emitP : ℕ) (rpnAddr, outPos) {
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  return outPos
}

theorem emitCloseOr_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (emitCloseOr emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160) := by
  sep_enter ⟨_, outPos, rem⟩ with _ hrem houtw hw100
  sep_words
  sep_step from ((5, 0, 0, 0), outPos, rem)
  sep_step from ((6, 0, 0, 0), outPos + 4, rem - 4)
  sep_step from ((5, 0, 0, 0), outPos + 8, rem - 8)
  sep_apply (show
      Assn.list (rpnAddr + outPos) (rpnToWords [RpnInstr.neg]) *
      Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [RpnInstr.and]) *
      Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [RpnInstr.neg]) ≤
        Assn.list (rpnAddr + outPos) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) * Assn.gc by
    rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl]; exact Assn.le_mul_gc _)
  sep_run

/-- Emit the 3-instruction universal-quantifier closing sequence `[neg, project, neg]`. -/
wram_def emitCloseAll (emitP : ℕ) (rpnAddr, outPos) {
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  return outPos
}

theorem emitCloseAll_meets {w : ℕ} {p : Program} {f emitP : ℕ}
    (hp : p.procs[f]? = some (emitCloseAll emitP))
    (hemit : Meets w p emitP (emitInstrSpec w)) :
    Meets w p f ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160) := by
  sep_enter ⟨_, outPos, rem⟩ with _ hrem houtw hw100
  sep_words
  sep_step from ((5, 0, 0, 0), outPos, rem)
  sep_step from ((7, 0, 0, 0), outPos + 4, rem - 4)
  sep_step from ((5, 0, 0, 0), outPos + 8, rem - 8)
  sep_apply (show
      Assn.list (rpnAddr + outPos) (rpnToWords [RpnInstr.neg]) *
      Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [RpnInstr.project]) *
      Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [RpnInstr.neg]) ≤
        Assn.list (rpnAddr + outPos) (rpnToWords [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) * Assn.gc by
    rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl]; exact Assn.le_mul_gc _)
  sep_run

/-! ## 3. `rpnOwnerBag` emitter -/

def rpnOwnerBagHead (nv h z : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 0 nv 0 h, RpnInstr.labPred 5 nv 0 z, RpnInstr.leftChild (nv + 1) (h + 1) 0,
   RpnInstr.sub (nv + 2) 1 0, RpnInstr.neg, RpnInstr.neg,
   RpnInstr.sub (nv + 4) 1 2, RpnInstr.labPred 5 (nv + 4) 0 1, RpnInstr.leftChild (nv + 4) 1 0,
   RpnInstr.and, RpnInstr.and, RpnInstr.neg, RpnInstr.neg]

def rpnOwnerBagTail (nv z : ℕ) : List RpnInstr :=
  [RpnInstr.sub (nv + 4) 0 2, RpnInstr.neg, RpnInstr.and, RpnInstr.neg,
   RpnInstr.neg, RpnInstr.project, RpnInstr.neg,
   RpnInstr.neg, RpnInstr.project, RpnInstr.neg,
   RpnInstr.neg, RpnInstr.neg,
   RpnInstr.sub (nv + 2) (z + 2) 0, RpnInstr.neg, RpnInstr.and, RpnInstr.neg,
   RpnInstr.neg, RpnInstr.and, RpnInstr.neg,
   RpnInstr.neg, RpnInstr.project, RpnInstr.neg,
   RpnInstr.and, RpnInstr.project, RpnInstr.and, RpnInstr.and]

private theorem rpnOwnerBag_split (nv h z : ℕ) :
    rpnOwnerBag nv h z = rpnOwnerBagHead nv h z ++ rpnOwnerBagTail nv z := by
  simp [rpnOwnerBag, rpnOwnerBagHead, rpnOwnerBagTail, rpnAll, rpnImp, rpnOr]

theorem length_rpnOwnerBag (nv h z : ℕ) : (rpnOwnerBag nv h z).length = 39 := by
  rw [rpnOwnerBag_split]; rfl

wram_def emitOwnerBagHead (emitP neg2P : ℕ) (nv, h, z, rpnAddr, outPos) {
  nv1 := nv + 1
  nv2 := nv + 2
  nv4 := nv + 4
  outPos := emitP(rpnAddr, outPos, 10, nv, 0, h)
  outPos := emitP(rpnAddr, outPos, 15, nv, 0, z)
  outPos := emitP(rpnAddr, outPos, 3, nv1, h + 1, 0)
  outPos := emitP(rpnAddr, outPos, 1, nv2, 1, 0)
  outPos := neg2P(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 1, nv4, 1, 2)
  outPos := emitP(rpnAddr, outPos, 15, nv4, 0, 1)
  outPos := emitP(rpnAddr, outPos, 3, nv4, 1, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := neg2P(rpnAddr, outPos)
  return outPos
}

private theorem combine_ownerBagHead (rpnAddr outPos nv h z : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [⟨10, nv, 0, h⟩]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [⟨15, nv, 0, z⟩]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [⟨3, nv + 1, h + 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 12)) (rpnToWords [⟨1, nv + 2, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords [RpnInstr.neg, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 24)) (rpnToWords [⟨1, nv + 4, 1, 2⟩]) *
    Assn.list (rpnAddr + (outPos + 28)) (rpnToWords [⟨15, nv + 4, 0, 1⟩]) *
    Assn.list (rpnAddr + (outPos + 32)) (rpnToWords [⟨3, nv + 4, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 36)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 40)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 44)) (rpnToWords [RpnInstr.neg, RpnInstr.neg]) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnOwnerBagHead nv h z)) * Assn.gc := by
  rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl, rpn_list_mul _ _ 12 _ _ rfl,
    rpn_list_mul _ _ 16 _ _ rfl, rpn_list_mul _ _ 24 _ _ rfl, rpn_list_mul _ _ 28 _ _ rfl,
    rpn_list_mul _ _ 32 _ _ rfl, rpn_list_mul _ _ 36 _ _ rfl, rpn_list_mul _ _ 40 _ _ rfl,
    rpn_list_mul _ _ 44 _ _ rfl]
  exact Assn.le_mul_gc _

theorem emitOwnerBagHead_meets {w : ℕ} {p : Program} {f emitP neg2P : ℕ}
    (hp : p.procs[f]? = some (emitOwnerBagHead emitP neg2P))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hneg2 : Meets w p neg2P ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.neg]) (fun _ => 8)).withCost fun _ _ => 110)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < x.1 ∧ x.2.2 < x.1)
      (fun x => rpnOwnerBagHead x.1 x.2.1 x.2.2) (fun _ => 52)).withCost fun _ _ => 800) := by
  sep_enter ⟨⟨nv, h, z⟩, outPos, rem⟩ with hnv4 hh hz hrem houtw hw100
  sep_words
  sep_step -- nv1
  sep_step -- nv2
  sep_step -- nv4
  sep_step from ((10, nv, 0, h), outPos, rem)
  sep_step from ((15, nv, 0, z), outPos + 4, rem - 4)
  sep_step from ((3, nv + 1, h + 1, 0), outPos + 8, rem - 8)
  sep_step from ((1, nv + 2, 1, 0), outPos + 12, rem - 12)
  sep_step from ((), outPos + 16, rem - 16)
  sep_step from ((1, nv + 4, 1, 2), outPos + 24, rem - 24)
  sep_step from ((15, nv + 4, 0, 1), outPos + 28, rem - 28)
  sep_step from ((3, nv + 4, 1, 0), outPos + 32, rem - 32)
  sep_step from ((6, 0, 0, 0), outPos + 36, rem - 36)
  sep_step from ((6, 0, 0, 0), outPos + 40, rem - 40)
  sep_step from ((), outPos + 44, rem - 44)
  sep_apply combine_ownerBagHead rpnAddr outPos nv h z
  sep_run

wram_def emitOwnerBagTail (emitP neg2P orP allP : ℕ) (nv, z, rpnAddr, outPos) {
  nv2 := nv + 2
  nv4 := nv + 4
  outPos := emitP(rpnAddr, outPos, 1, nv4, 0, 2)
  outPos := orP(rpnAddr, outPos)
  outPos := allP(rpnAddr, outPos)
  outPos := allP(rpnAddr, outPos)
  outPos := neg2P(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 1, nv2, z + 2, 0)
  outPos := orP(rpnAddr, outPos)
  outPos := orP(rpnAddr, outPos)
  outPos := allP(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  return outPos
}

private theorem combine_ownerBagTail (rpnAddr outPos nv z : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [⟨1, nv + 4, 0, 2⟩]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 28)) (rpnToWords [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 40)) (rpnToWords [RpnInstr.neg, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 48)) (rpnToWords [⟨1, nv + 2, z + 2, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 52)) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 64)) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 76)) (rpnToWords [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 88)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 92)) (rpnToWords [⟨7, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 96)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 100)) (rpnToWords [⟨6, 0, 0, 0⟩]) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnOwnerBagTail nv z)) * Assn.gc := by
  rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 16 _ _ rfl, rpn_list_mul _ _ 28 _ _ rfl,
    rpn_list_mul _ _ 40 _ _ rfl, rpn_list_mul _ _ 48 _ _ rfl, rpn_list_mul _ _ 52 _ _ rfl,
    rpn_list_mul _ _ 64 _ _ rfl, rpn_list_mul _ _ 76 _ _ rfl, rpn_list_mul _ _ 88 _ _ rfl,
    rpn_list_mul _ _ 92 _ _ rfl, rpn_list_mul _ _ 96 _ _ rfl, rpn_list_mul _ _ 100 _ _ rfl]
  exact Assn.le_mul_gc _

theorem emitOwnerBagTail_meets {w : ℕ} {p : Program} {f emitP neg2P orP allP : ℕ}
    (hp : p.procs[f]? = some (emitOwnerBagTail emitP neg2P orP allP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hneg2 : Meets w p neg2P ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.neg]) (fun _ => 8)).withCost fun _ _ => 110))
    (hor : Meets w p orP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160))
    (hall : Meets w p allP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ) rpnAddr outPos => [x.1, x.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2 < x.1)
      (fun x => rpnOwnerBagTail x.1 x.2) (fun _ => 104)).withCost fun _ _ => 1600) := by
  sep_enter ⟨⟨nv, z⟩, outPos, rem⟩ with hnv4 hz hrem houtw hw100
  sep_words
  sep_step -- nv2
  sep_step -- nv4
  sep_step from ((1, nv + 4, 0, 2), outPos, rem)
  sep_step from ((), outPos + 4, rem - 4)
  sep_step from ((), outPos + 16, rem - 16)
  sep_step from ((), outPos + 28, rem - 28)
  sep_step from ((), outPos + 40, rem - 40)
  sep_step from ((1, nv + 2, z + 2, 0), outPos + 48, rem - 48)
  sep_step from ((), outPos + 52, rem - 52)
  sep_step from ((), outPos + 64, rem - 64)
  sep_step from ((), outPos + 76, rem - 76)
  sep_step from ((6, 0, 0, 0), outPos + 88, rem - 88)
  sep_step from ((7, 0, 0, 0), outPos + 92, rem - 92)
  sep_step from ((6, 0, 0, 0), outPos + 96, rem - 96)
  sep_step from ((6, 0, 0, 0), outPos + 100, rem - 100)
  sep_apply combine_ownerBagTail rpnAddr outPos nv z
  sep_run

/-- Emit `rpnOwnerBag nv h z`. -/
wram_def emitOwnerBag (headP tailP : ℕ) (nv, h, z, rpnAddr, outPos) {
  outPos := headP(nv, h, z, rpnAddr, outPos)
  outPos := tailP(nv, z, rpnAddr, outPos)
  return outPos
}

theorem emitOwnerBag_meets {w : ℕ} {p : Program} {f headP tailP : ℕ}
    (hp : p.procs[f]? = some (emitOwnerBag headP tailP))
    (hhead : Meets w p headP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < x.1 ∧ x.2.2 < x.1)
      (fun x => rpnOwnerBagHead x.1 x.2.1 x.2.2) (fun _ => 52)).withCost fun _ _ => 800))
    (htail : Meets w p tailP ((emitRpnSpec w
      (fun (x : ℕ × ℕ) rpnAddr outPos => [x.1, x.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2 < x.1)
      (fun x => rpnOwnerBagTail x.1 x.2) (fun _ => 104)).withCost fun _ _ => 1600)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < x.1 ∧ x.2.2 < x.1)
      (fun x => rpnOwnerBag x.1 x.2.1 x.2.2) (fun _ => 156)).withCost fun _ _ => 2500) := by
  sep_enter ⟨⟨nv, h, z⟩, outPos, rem⟩ with hnv4 hh hz hrem houtw hw100
  sep_words
  sep_step from ((nv, h, z), outPos, rem)
  sep_step from ((nv, z), outPos + 52, rem - 52)
  sep_apply rpn_append_list rpnAddr outPos 52 (rpnOwnerBagHead nv h z) (rpnOwnerBagTail nv z) rfl
  dsimp only [Spec.withCost, emitRpnSpec]
  rw [rpnOwnerBag_split]
  sep_run

/-! ## 4. `rpnBagAlive` emitter -/

def rpnBagAliveHead (nv c h₁ h₂ : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 0 nv 0 h₁, RpnInstr.labPred 1 nv c h₂, RpnInstr.rightChild (nv + 1) (h₁ + 1) 0,
   RpnInstr.sub (nv + 2) 1 0, RpnInstr.neg, RpnInstr.neg,
   RpnInstr.sub (nv + 4) 1 2, RpnInstr.labPred 2 (nv + 4) 0 1,
   RpnInstr.leftChild (nv + 4) 1 0, RpnInstr.neg,
   RpnInstr.rightChild (nv + 4) 1 0, RpnInstr.neg, RpnInstr.and, RpnInstr.neg]

def rpnBagAliveMid (nv c : ℕ) : List RpnInstr :=
  [RpnInstr.and, RpnInstr.neg,
   RpnInstr.labPred 1 (nv + 4) c 1, RpnInstr.rightChild (nv + 4) 1 0, RpnInstr.and,
   RpnInstr.neg, RpnInstr.and, RpnInstr.neg, RpnInstr.and, RpnInstr.neg, RpnInstr.neg]

private theorem rpnBagAlive_split (nv c h₁ h₂ : ℕ) :
    rpnBagAlive nv c h₁ h₂ =
      (rpnBagAliveHead nv c h₁ h₂ ++ rpnBagAliveMid nv c) ++ rpnOwnerBagTail nv h₂ := by
  simp [rpnBagAlive, rpnBagAliveHead, rpnBagAliveMid, rpnOwnerBagTail, rpnAll, rpnImp, rpnOr]

theorem length_rpnBagAlive (nv c h₁ h₂ : ℕ) : (rpnBagAlive nv c h₁ h₂).length = 51 := by
  rw [rpnBagAlive_split]; rfl

wram_def emitBagAliveHead (emitP neg2P orP : ℕ) (nv, c, h1, h2, rpnAddr, outPos) {
  nv1 := nv + 1
  nv2 := nv + 2
  nv4 := nv + 4
  outPos := emitP(rpnAddr, outPos, 10, nv, 0, h1)
  outPos := emitP(rpnAddr, outPos, 11, nv, c, h2)
  outPos := emitP(rpnAddr, outPos, 4, nv1, h1 + 1, 0)
  outPos := emitP(rpnAddr, outPos, 1, nv2, 1, 0)
  outPos := neg2P(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 1, nv4, 1, 2)
  outPos := emitP(rpnAddr, outPos, 12, nv4, 0, 1)
  outPos := emitP(rpnAddr, outPos, 3, nv4, 1, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 4, nv4, 1, 0)
  outPos := orP(rpnAddr, outPos)
  return outPos
}

private theorem combine_bagAliveHead (rpnAddr outPos nv c h1 h2 : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [⟨10, nv, 0, h1⟩]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [⟨11, nv, c, h2⟩]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [⟨4, nv + 1, h1 + 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 12)) (rpnToWords [⟨1, nv + 2, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords [RpnInstr.neg, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 24)) (rpnToWords [⟨1, nv + 4, 1, 2⟩]) *
    Assn.list (rpnAddr + (outPos + 28)) (rpnToWords [⟨12, nv + 4, 0, 1⟩]) *
    Assn.list (rpnAddr + (outPos + 32)) (rpnToWords [⟨3, nv + 4, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 36)) (rpnToWords [⟨5, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 40)) (rpnToWords [⟨4, nv + 4, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 44)) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnBagAliveHead nv c h1 h2)) * Assn.gc := by
  rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl, rpn_list_mul _ _ 12 _ _ rfl,
    rpn_list_mul _ _ 16 _ _ rfl, rpn_list_mul _ _ 24 _ _ rfl, rpn_list_mul _ _ 28 _ _ rfl,
    rpn_list_mul _ _ 32 _ _ rfl, rpn_list_mul _ _ 36 _ _ rfl, rpn_list_mul _ _ 40 _ _ rfl,
    rpn_list_mul _ _ 44 _ _ rfl]
  exact Assn.le_mul_gc _

theorem emitBagAliveHead_meets {w : ℕ} {p : Program} {f emitP neg2P orP : ℕ}
    (hp : p.procs[f]? = some (emitBagAliveHead emitP neg2P orP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hneg2 : Meets w p neg2P ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.neg]) (fun _ => 8)).withCost fun _ _ => 110))
    (hor : Meets w p orP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnBagAliveHead x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 56)).withCost fun _ _ => 950) := by
  sep_enter ⟨⟨nv, c, h1, h2⟩, outPos, rem⟩ with hnv4 hc hh1 hh2 hrem houtw hw100
  sep_words
  sep_step -- nv1
  sep_step -- nv2
  sep_step -- nv4
  sep_step from ((10, nv, 0, h1), outPos, rem)
  sep_step from ((11, nv, c, h2), outPos + 4, rem - 4)
  sep_step from ((4, nv + 1, h1 + 1, 0), outPos + 8, rem - 8)
  sep_step from ((1, nv + 2, 1, 0), outPos + 12, rem - 12)
  sep_step from ((), outPos + 16, rem - 16)
  sep_step from ((1, nv + 4, 1, 2), outPos + 24, rem - 24)
  sep_step from ((12, nv + 4, 0, 1), outPos + 28, rem - 28)
  sep_step from ((3, nv + 4, 1, 0), outPos + 32, rem - 32)
  sep_step from ((5, 0, 0, 0), outPos + 36, rem - 36)
  sep_step from ((4, nv + 4, 1, 0), outPos + 40, rem - 40)
  sep_step from ((), outPos + 44, rem - 44)
  sep_apply combine_bagAliveHead rpnAddr outPos nv c h1 h2
  sep_run

wram_def emitBagAliveMid (emitP neg2P orP : ℕ) (nv, c, rpnAddr, outPos) {
  nv4 := nv + 4
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 11, nv4, c, 1)
  outPos := emitP(rpnAddr, outPos, 4, nv4, 1, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := orP(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := neg2P(rpnAddr, outPos)
  return outPos
}

private theorem combine_bagAliveMid (rpnAddr outPos nv c : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [⟨5, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [⟨11, nv + 4, c, 1⟩]) *
    Assn.list (rpnAddr + (outPos + 12)) (rpnToWords [⟨4, nv + 4, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 20)) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 32)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 36)) (rpnToWords [RpnInstr.neg, RpnInstr.neg]) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnBagAliveMid nv c)) * Assn.gc := by
  rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl, rpn_list_mul _ _ 12 _ _ rfl,
    rpn_list_mul _ _ 16 _ _ rfl, rpn_list_mul _ _ 20 _ _ rfl, rpn_list_mul _ _ 32 _ _ rfl,
    rpn_list_mul _ _ 36 _ _ rfl]
  exact Assn.le_mul_gc _

theorem emitBagAliveMid_meets {w : ℕ} {p : Program} {f emitP neg2P orP : ℕ}
    (hp : p.procs[f]? = some (emitBagAliveMid emitP neg2P orP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hneg2 : Meets w p neg2P ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.neg]) (fun _ => 8)).withCost fun _ _ => 110))
    (hor : Meets w p orP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ) rpnAddr outPos => [x.1, x.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2 < 2 ^ w)
      (fun x => rpnBagAliveMid x.1 x.2) (fun _ => 44)).withCost fun _ _ => 750) := by
  sep_enter ⟨⟨nv, c⟩, outPos, rem⟩ with hnv4 hc hrem houtw hw100
  sep_words
  sep_step -- nv4
  sep_step from ((6, 0, 0, 0), outPos, rem)
  sep_step from ((5, 0, 0, 0), outPos + 4, rem - 4)
  sep_step from ((11, nv + 4, c, 1), outPos + 8, rem - 8)
  sep_step from ((4, nv + 4, 1, 0), outPos + 12, rem - 12)
  sep_step from ((6, 0, 0, 0), outPos + 16, rem - 16)
  sep_step from ((), outPos + 20, rem - 20)
  sep_step from ((6, 0, 0, 0), outPos + 32, rem - 32)
  sep_step from ((), outPos + 36, rem - 36)
  sep_apply combine_bagAliveMid rpnAddr outPos nv c
  sep_run

/-- Emit `rpnBagAlive nv c h1 h2`. -/
wram_def emitBagAlive (headP midP tailP : ℕ) (nv, c, h1, h2, rpnAddr, outPos) {
  outPos := headP(nv, c, h1, h2, rpnAddr, outPos)
  outPos := midP(nv, c, rpnAddr, outPos)
  outPos := tailP(nv, h2, rpnAddr, outPos)
  return outPos
}

theorem emitBagAlive_meets {w : ℕ} {p : Program} {f headP midP tailP : ℕ}
    (hp : p.procs[f]? = some (emitBagAlive headP midP tailP))
    (hhead : Meets w p headP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnBagAliveHead x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 56)).withCost fun _ _ => 950))
    (hmid : Meets w p midP ((emitRpnSpec w
      (fun (x : ℕ × ℕ) rpnAddr outPos => [x.1, x.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2 < 2 ^ w)
      (fun x => rpnBagAliveMid x.1 x.2) (fun _ => 44)).withCost fun _ _ => 750))
    (htail : Meets w p tailP ((emitRpnSpec w
      (fun (x : ℕ × ℕ) rpnAddr outPos => [x.1, x.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2 < x.1)
      (fun x => rpnOwnerBagTail x.1 x.2) (fun _ => 104)).withCost fun _ _ => 1600)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnBagAlive x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 204)).withCost fun _ _ => 3400) := by
  sep_enter ⟨⟨nv, c, h1, h2⟩, outPos, rem⟩ with hnv4 hc hh1 hh2 hrem houtw hw100
  sep_words
  sep_step from ((nv, c, h1, h2), outPos, rem)
  sep_step from ((nv, c), outPos + 56, rem - 56)
  sep_step from ((nv, h2), outPos + 100, rem - 100)
  sep_apply (show
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnBagAliveHead nv c h1 h2)) *
      Assn.list (rpnAddr + (outPos + 56)) (rpnToWords (rpnBagAliveMid nv c)) *
      Assn.list (rpnAddr + (outPos + 100)) (rpnToWords (rpnOwnerBagTail nv h2)) ≤
        Assn.list (rpnAddr + outPos) (rpnToWords (rpnBagAlive nv c h1 h2)) * Assn.gc by
    rw [rpn_list_mul _ _ 56 _ _ rfl, rpn_list_mul _ _ 100 _ _ rfl, ← rpnBagAlive_split]
    exact Assn.le_mul_gc _)
  sep_run

/-! ## 5. `rpnIncDisj` and `rpnInc` emitters -/

def rpnIncDisjHead (nv c x y : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 6 nv c x, RpnInstr.labPred 8 nv c y,
   RpnInstr.isSingleton (nv + 1) 0, RpnInstr.isSingleton (nv + 2) 0] ++
  rpnOwnerBag (nv + 2) 1 (x + 2) ++
  rpnOwnerBag (nv + 2) 0 (y + 2) ++
  [RpnInstr.sub (nv + 2) 1 0, RpnInstr.neg] ++
  rpnBagAlive (nv + 2) c 1 0

def rpnIncDisjTail : List RpnInstr :=
  [RpnInstr.neg, RpnInstr.and, RpnInstr.neg,
   RpnInstr.and, RpnInstr.and, RpnInstr.and, RpnInstr.project,
   RpnInstr.and, RpnInstr.project, RpnInstr.and, RpnInstr.and]

private theorem rpnIncDisj_split (nv c x y : ℕ) :
    rpnIncDisj nv c x y = rpnIncDisjHead nv c x y ++ rpnIncDisjTail := by
  simp [rpnIncDisj, rpnIncDisjHead, rpnIncDisjTail, rpnOr, List.append_assoc]

theorem length_rpnIncDisjHead (nv c x y : ℕ) : (rpnIncDisjHead nv c x y).length = 135 := by
  simp [rpnIncDisjHead, length_rpnOwnerBag, length_rpnBagAlive]

theorem length_rpnIncDisj (nv c x y : ℕ) : (rpnIncDisj nv c x y).length = 146 := by
  rw [rpnIncDisj_split, List.length_append, length_rpnIncDisjHead]; rfl

wram_def emitIncDisjHead (emitP obP baP : ℕ) (nv, c, x, y, rpnAddr, outPos) {
  nv1 := nv + 1
  nv2 := nv + 2
  outPos := emitP(rpnAddr, outPos, 16, nv, c, x)
  outPos := emitP(rpnAddr, outPos, 18, nv, c, y)
  outPos := emitP(rpnAddr, outPos, 2, nv1, 0, 0)
  outPos := emitP(rpnAddr, outPos, 2, nv2, 0, 0)
  outPos := obP(nv2, 1, x + 2, rpnAddr, outPos)
  outPos := obP(nv2, 0, y + 2, rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 1, nv2, 1, 0)
  outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
  outPos := baP(nv2, c, 1, 0, rpnAddr, outPos)
  return outPos
}

private theorem combine_incDisjHead (rpnAddr outPos nv c x y : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [⟨16, nv, c, x⟩]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [⟨18, nv, c, y⟩]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [⟨2, nv + 1, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 12)) (rpnToWords [⟨2, nv + 2, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords (rpnOwnerBag (nv + 2) 1 (x + 2))) *
    Assn.list (rpnAddr + (outPos + 172)) (rpnToWords (rpnOwnerBag (nv + 2) 0 (y + 2))) *
    Assn.list (rpnAddr + (outPos + 328)) (rpnToWords [⟨1, nv + 2, 1, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 332)) (rpnToWords [⟨5, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 336)) (rpnToWords (rpnBagAlive (nv + 2) c 1 0)) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (rpnIncDisjHead nv c x y)) * Assn.gc := by
  have hob1 := length_rpnOwnerBag (nv + 2) 1 (x + 2)
  have hob2 := length_rpnOwnerBag (nv + 2) 0 (y + 2)
  rw [rpn_list_mul _ _ 4 _ _ rfl, rpn_list_mul _ _ 8 _ _ rfl, rpn_list_mul _ _ 12 _ _ rfl,
    rpn_list_mul _ _ 16 _ _ rfl,
    rpn_list_mul _ _ 172 _ _ (by simp [hob1]),
    rpn_list_mul _ _ 328 _ _ (by simp [hob1, hob2]),
    rpn_list_mul _ _ 332 _ _ (by simp [hob1, hob2]),
    rpn_list_mul _ _ 336 _ _ (by simp [hob1, hob2])]
  simp only [rpnIncDisjHead, RpnInstr.labPred, RpnInstr.isSingleton, RpnInstr.sub, RpnInstr.neg,
    List.append_assoc, List.cons_append, List.nil_append]
  exact Assn.le_mul_gc _

theorem emitIncDisjHead_meets {w : ℕ} {p : Program} {f emitP obP baP : ℕ}
    (hp : p.procs[f]? = some (emitIncDisjHead emitP obP baP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hob : Meets w p obP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < x.1 ∧ x.2.2 < x.1)
      (fun x => rpnOwnerBag x.1 x.2.1 x.2.2) (fun _ => 156)).withCost fun _ _ => 2500))
    (hba : Meets w p baP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 4 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnBagAlive x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 204)).withCost fun _ _ => 3400)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 6 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnIncDisjHead x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 540)).withCost fun _ _ => 8800) := by
  sep_enter ⟨⟨nv, c, x, y⟩, outPos, rem⟩ with hnv6 hc hx hy hrem houtw hw100
  sep_words
  sep_step -- nv1
  sep_step -- nv2
  sep_step from ((16, nv, c, x), outPos, rem)
  sep_step from ((18, nv, c, y), outPos + 4, rem - 4)
  sep_step from ((2, nv + 1, 0, 0), outPos + 8, rem - 8)
  sep_step from ((2, nv + 2, 0, 0), outPos + 12, rem - 12)
  sep_step from ((nv + 2, 1, x + 2), outPos + 16, rem - 16)
  sep_step from ((nv + 2, 0, y + 2), outPos + 172, rem - 172)
  sep_step from ((1, nv + 2, 1, 0), outPos + 328, rem - 328)
  sep_step from ((5, 0, 0, 0), outPos + 332, rem - 332)
  sep_step from ((nv + 2, c, 1, 0), outPos + 336, rem - 336)
  sep_apply combine_incDisjHead rpnAddr outPos nv c x y
  sep_run

wram_def emitIncDisjTail (emitP orP : ℕ) (rpnAddr, outPos) {
  outPos := orP(rpnAddr, outPos)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 7, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  outPos := emitP(rpnAddr, outPos, 6, 0, 0, 0)
  return outPos
}

private theorem combine_incDisjTail (rpnAddr outPos : ℕ) :
    Assn.list (rpnAddr + outPos) (rpnToWords [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) *
    Assn.list (rpnAddr + (outPos + 12)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 16)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 20)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 24)) (rpnToWords [⟨7, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 28)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 32)) (rpnToWords [⟨7, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 36)) (rpnToWords [⟨6, 0, 0, 0⟩]) *
    Assn.list (rpnAddr + (outPos + 40)) (rpnToWords [⟨6, 0, 0, 0⟩]) ≤
      Assn.list (rpnAddr + outPos) (rpnToWords rpnIncDisjTail) * Assn.gc := by
  rw [rpn_list_mul _ _ 12 _ _ rfl, rpn_list_mul _ _ 16 _ _ rfl, rpn_list_mul _ _ 20 _ _ rfl,
    rpn_list_mul _ _ 24 _ _ rfl, rpn_list_mul _ _ 28 _ _ rfl, rpn_list_mul _ _ 32 _ _ rfl,
    rpn_list_mul _ _ 36 _ _ rfl, rpn_list_mul _ _ 40 _ _ rfl]
  exact Assn.le_mul_gc _

theorem emitIncDisjTail_meets {w : ℕ} {p : Program} {f emitP orP : ℕ}
    (hp : p.procs[f]? = some (emitIncDisjTail emitP orP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hor : Meets w p orP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160)) :
    Meets w p f ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => rpnIncDisjTail) (fun _ => 44)).withCost fun _ _ => 600) := by
  sep_enter ⟨_, outPos, rem⟩ with _ hrem houtw hw100
  sep_words
  sep_step from ((), outPos, rem)
  sep_step from ((6, 0, 0, 0), outPos + 12, rem - 12)
  sep_step from ((6, 0, 0, 0), outPos + 16, rem - 16)
  sep_step from ((6, 0, 0, 0), outPos + 20, rem - 20)
  sep_step from ((7, 0, 0, 0), outPos + 24, rem - 24)
  sep_step from ((6, 0, 0, 0), outPos + 28, rem - 28)
  sep_step from ((7, 0, 0, 0), outPos + 32, rem - 32)
  sep_step from ((6, 0, 0, 0), outPos + 36, rem - 36)
  sep_step from ((6, 0, 0, 0), outPos + 40, rem - 40)
  sep_apply combine_incDisjTail rpnAddr outPos
  sep_run

/-- Emit one color-`c` disjunct `rpnIncDisj nv c x y`. -/
wram_def emitIncDisj (headP tailP : ℕ) (nv, c, x, y, rpnAddr, outPos) {
  outPos := headP(nv, c, x, y, rpnAddr, outPos)
  outPos := tailP(rpnAddr, outPos)
  return outPos
}

theorem emitIncDisj_meets {w : ℕ} {p : Program} {f headP tailP : ℕ}
    (hp : p.procs[f]? = some (emitIncDisj headP tailP))
    (hhead : Meets w p headP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 6 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnIncDisjHead x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 540)).withCost fun _ _ => 8800))
    (htail : Meets w p tailP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => rpnIncDisjTail) (fun _ => 44)).withCost fun _ _ => 600)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 6 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnIncDisj x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 584)).withCost fun _ _ => 9500) := by
  sep_enter ⟨⟨nv, c, x, y⟩, outPos, rem⟩ with hnv6 hc hx hy hrem houtw hw100
  sep_words
  sep_step from ((nv, c, x, y), outPos, rem)
  sep_step from ((), outPos + 540, rem - 540)
  sep_apply rpn_append_list rpnAddr outPos 540 (rpnIncDisjHead nv c x y) rpnIncDisjTail
    (by rw [length_rpnIncDisjHead])
  dsimp only [Spec.withCost, emitRpnSpec]
  rw [rpnIncDisj_split]
  sep_run

/-- Emit `rpnInc k nv x y` using two `for c in 0 .. k + 1` loops matching `rpnBigOr_flat`. -/
wram_def emitInc (emitP orP disjP : ℕ) (k, nv, x, y, rpnAddr, outPos) {
  k1 := k + 1
  for c in 0 .. k1 {
    outPos := disjP(nv, c, x, y, rpnAddr, outPos)
    outPos := emitP(rpnAddr, outPos, 5, 0, 0, 0)
    k1 := k1
  }
  outPos := emitP(rpnAddr, outPos, 0, nv, 0, 0)
  for c in 0 .. k1 {
    outPos := orP(rpnAddr, outPos)
    k1 := k1
  }
  return outPos
}

private def incPrefix (nv x y : ℕ) (n : ℕ) : List RpnInstr :=
  ((List.range n).map fun c => rpnIncDisj nv c x y).flatMap fun p => p ++ [RpnInstr.neg]

private theorem incPrefix_succ (nv x y n : ℕ) :
    incPrefix nv x y (n + 1) = incPrefix nv x y n ++ (rpnIncDisj nv n x y ++ [RpnInstr.neg]) := by
  simp [incPrefix, List.range_succ, List.flatMap_append]

private theorem length_incPrefix (nv x y n : ℕ) : (incPrefix nv x y n).length = 147 * n := by
  induction n with
  | zero => simp [incPrefix]
  | succ n ih =>
    rw [incPrefix_succ, List.length_append, List.length_append, List.length_singleton,
      length_rpnIncDisj, ih]
    wr_omega

theorem length_rpnInc (k nv x y : ℕ) : (rpnInc k nv x y).length = 150 * (k + 1) + 1 := by
  have hflat : rpnInc k nv x y =
      incPrefix nv x y (k + 1) ++ [RpnInstr.bot nv] ++
      (List.replicate (k + 1) [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten := by
    unfold rpnInc incPrefix; rw [rpnBigOr_flat]; simp
  have hrep : ∀ n, (List.replicate n [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten.length = 3 * n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]; wr_omega
  rw [hflat, List.length_append, List.length_append, List.length_singleton, length_incPrefix, hrep]
  wr_omega

theorem emitInc_meets {w : ℕ} {p : Program} {f emitP orP disjP : ℕ}
    (hp : p.procs[f]? = some (emitInc emitP orP disjP))
    (hemit : Meets w p emitP (emitInstrSpec w))
    (hor : Meets w p orP ((emitRpnSpec w (fun (_ : Unit) rpnAddr outPos => [rpnAddr, outPos])
      (fun _ => True) (fun _ => [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]) (fun _ => 12)).withCost fun _ _ => 160))
    (hdisj : Meets w p disjP ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 6 < 2 ^ w ∧ x.2.1 < 2 ^ w ∧ x.2.2.1 < x.1 ∧ x.2.2.2 < x.1)
      (fun x => rpnIncDisj x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 584)).withCost fun _ _ => 9500)) :
    Meets w p f ((emitRpnSpec w
      (fun (x : ℕ × ℕ × ℕ × ℕ) rpnAddr outPos => [x.1, x.2.1, x.2.2.1, x.2.2.2, rpnAddr, outPos])
      (fun x => x.1 + 1 < 2 ^ w ∧ x.2.1 + 6 < 2 ^ w ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.1)
      (fun x => rpnInc x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => 600 * (x.1 + 1) + 4)).withCost fun x _ => 10000 * (x.1.1 + 1) + 200) := by
  sep_enter ⟨⟨k, nv, x, y⟩, outPos, rem⟩ with hk1 hnv6 hx hy hrem houtw hw100
  have hflat : rpnInc k nv x y =
      incPrefix nv x y (k + 1) ++ [RpnInstr.bot nv] ++
      (List.replicate (k + 1) [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten := by
    unfold rpnInc incPrefix; rw [rpnBigOr_flat]; simp
  have hrep_len : ∀ n, (List.replicate n [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten.length = 3 * n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]; wr_omega
  sep_words
  sep_step -- k1 := k + 1
  sep_apply (show Assn.free (rpnAddr + outPos) rem ≤
      Assn.list (rpnAddr + outPos) (rpnToWords (incPrefix nv x y 0)) *
      Assn.free (rpnAddr + (outPos + 588 * 0)) (rem - 588 * 0) * Assn.gc by
    simp [incPrefix, rpnToWords, Assn.list_nil]; exact Assn.le_mul_gc _)
  sep_for (fun c (pos : ℕ) =>
    ⟨[k, nv, x, y, rpnAddr, pos, k + 1, c],
      c ≤ k + 1 ∧ pos = outPos + 588 * c,
      9600 * (k + 1 - c) + 200 * (k + 1) + 120,
      [Assn.list (rpnAddr + outPos) (rpnToWords (incPrefix nv x y c)),
       Assn.free (rpnAddr + (outPos + 588 * c)) (rem - 588 * c)]⟩)
    with pos
  · subst pos
    have hlen_c : 4 * (incPrefix nv x y c).length = 588 * c := by
      rw [length_incPrefix]; wr_omega
    sep_step from ((nv, c, x, y), outPos + 588 * c, rem - 588 * c)
    sep_step from ((5, 0, 0, 0), outPos + (588 * c + 584), rem - (588 * c + 584))
    sep_apply (show
        Assn.list (rpnAddr + outPos) (rpnToWords (incPrefix nv x y c)) *
        Assn.list (rpnAddr + (outPos + 588 * c)) (rpnToWords (rpnIncDisj nv c x y)) *
        Assn.list (rpnAddr + (outPos + (588 * c + 584))) (rpnToWords [⟨5, 0, 0, 0⟩]) ≤
          Assn.list (rpnAddr + outPos) (rpnToWords (incPrefix nv x y (c + 1))) * Assn.gc by
      have hlen_c1 : 4 * (incPrefix nv x y c ++ rpnIncDisj nv c x y).length = 588 * c + 584 := by
        rw [List.length_append, length_incPrefix, length_rpnIncDisj]; wr_omega
      rw [rpn_list_mul _ _ (588 * c) _ _ hlen_c, rpn_list_mul _ _ (588 * c + 584) _ _ hlen_c1]
      have heq : incPrefix nv x y c ++ rpnIncDisj nv c x y ++ [⟨5, 0, 0, 0⟩] = incPrefix nv x y (c + 1) := by
        rw [incPrefix_succ, List.append_assoc]; rfl
      rw [heq]; exact Assn.le_mul_gc _)
    sep_run
  · subst pos
    have hlen_k1 : 4 * (incPrefix nv x y (k + 1)).length = 588 * (k + 1) := by
      rw [length_incPrefix]; wr_omega
    sep_step from ((0, nv, 0, 0), outPos + 588 * (k + 1), rem - 588 * (k + 1))
    sep_apply rpn_append_list rpnAddr outPos (588 * (k + 1))
      (incPrefix nv x y (k + 1)) [⟨0, nv, 0, 0⟩] hlen_k1
    wr_set base2 := incPrefix nv x y (k + 1) ++ [RpnInstr.bot nv]
    have hb2_len : 4 * base2.length = 588 * (k + 1) + 4 := by
      simp [base2, length_incPrefix]; wr_omega
    sep_apply (show Assn.list (rpnAddr + outPos) (rpnToWords (incPrefix nv x y (k + 1) ++ [⟨0, nv, 0, 0⟩])) ≤
        Assn.list (rpnAddr + outPos) (rpnToWords (base2 ++ (List.replicate 0 [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten)) * Assn.gc by
      have heq : incPrefix nv x y (k + 1) ++ [⟨0, nv, 0, 0⟩] =
          base2 ++ (List.replicate 0 [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten := by
        simp [base2, RpnInstr.bot]
      rw [heq]; exact Assn.le_mul_gc _)
    sep_for (fun c (pos2 : ℕ) =>
      let tail := (List.replicate c [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten
      ⟨[k, nv, x, y, rpnAddr, pos2, k + 1, c],
        c ≤ k + 1 ∧ pos2 = outPos + (588 * (k + 1) + 4 + 12 * c),
        180 * (k + 1 - c) + 30,
        [Assn.list (rpnAddr + outPos) (rpnToWords (base2 ++ tail)),
         Assn.free (rpnAddr + (outPos + (588 * (k + 1) + 4 + 12 * c)))
           (rem - (588 * (k + 1) + 4 + 12 * c))]⟩)
      with pos2
    · subst pos2
      wr_set tail := (List.replicate c [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten
      have hbt_len : 4 * (base2 ++ tail).length = 588 * (k + 1) + 4 + 12 * c := by
        rw [List.length_append, hrep_len]; wr_omega
      sep_step from ((), outPos + (588 * (k + 1) + 4 + 12 * c),
        rem - (588 * (k + 1) + 4 + 12 * c))
      sep_apply rpn_append_list rpnAddr outPos (588 * (k + 1) + 4 + 12 * c)
        (base2 ++ tail) [RpnInstr.neg, RpnInstr.and, RpnInstr.neg] hbt_len
      have hrep_s : (List.replicate (c + 1) [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten =
          tail ++ [RpnInstr.neg, RpnInstr.and, RpnInstr.neg] := by
        have hcomm : ∀ n (a : List RpnInstr),
            a ++ (List.replicate n a).flatten = (List.replicate n a).flatten ++ a := by
          intro n a; induction n with
          | zero => simp
          | succ n ihn => simp [List.replicate_succ, List.append_assoc, ← ihn]
        simp [tail, List.replicate_succ, hcomm]
      rw [List.append_assoc, ← hrep_s]
      sep_run
    · subst pos2
      dsimp only [Spec.withCost, emitRpnSpec]
      rw [hflat]
      sep_run

/-! ## 6. Linked deterministic module `rpnMacrosMod` -/

/-- Parameter-free Word-RAM module for RPN instruction and macro emission. -/
def rpnMacrosMod : Module String :=
  ⟨[("emitInstr", fun _ => emitInstr),
    ("emitNeg2", fun idx => emitNeg2 (idx "emitInstr")),
    ("emitCloseOr", fun idx => emitCloseOr (idx "emitInstr")),
    ("emitCloseAll", fun idx => emitCloseAll (idx "emitInstr")),
    ("emitOwnerBagHead", fun idx => emitOwnerBagHead (idx "emitInstr") (idx "emitNeg2")),
    ("emitOwnerBagTail", fun idx =>
      emitOwnerBagTail (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr") (idx "emitCloseAll")),
    ("emitOwnerBag", fun idx =>
      emitOwnerBag (idx "emitOwnerBagHead") (idx "emitOwnerBagTail")),
    ("emitBagAliveHead", fun idx =>
      emitBagAliveHead (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")),
    ("emitBagAliveMid", fun idx =>
      emitBagAliveMid (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")),
    ("emitBagAlive", fun idx =>
      emitBagAlive (idx "emitBagAliveHead") (idx "emitBagAliveMid") (idx "emitOwnerBagTail")),
    ("emitIncDisjHead", fun idx =>
      emitIncDisjHead (idx "emitInstr") (idx "emitOwnerBag") (idx "emitBagAlive")),
    ("emitIncDisjTail", fun idx =>
      emitIncDisjTail (idx "emitInstr") (idx "emitCloseOr")),
    ("emitIncDisj", fun idx =>
      emitIncDisj (idx "emitIncDisjHead") (idx "emitIncDisjTail")),
    ("emitInc", fun idx =>
      emitInc (idx "emitInstr") (idx "emitCloseOr") (idx "emitIncDisj"))]⟩

end MinorDecomp.Mso
