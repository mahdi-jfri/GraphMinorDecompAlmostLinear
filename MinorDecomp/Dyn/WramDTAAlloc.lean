module

public import MinorDecomp.Dyn.WramDTAPreds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Bump-Heap DTA Allocators & Combinators

Wraps the table builders of `WramDTABuild`, `WramDTABuild2`, `WramDTAAtoms`, `WramDTAAtoms2`,
`WramDTAProj`, `WramDTAProjDriver`, and `WramDTAPreds` into uniform bump-heap DTA constructors
that keep a constant 4-atom heap footprint (`[hp0, pAcc)` scratch + `acceptTableList` +
`deltaTableList` + remaining `Assn.free`):

* `dtaHeapSize σ n Q := Q + σ * 2 ^ n * Q * Q`
* `dtaOwned hp0 pAcc A`: `Assn.block hp0 (pAcc - hp0) * Assn.list pAcc (acceptTableList A) * Assn.list (pAcc + A.numStates) (deltaTableList A)`
* `dtaAllocBot`, `dtaAllocSub`, `dtaAllocLabPred`, `dtaAllocIsSingleton`, `dtaAllocChildRel`
* `dtaAllocNeg`, `dtaAllocAnd`, `dtaAllocProject`
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAAlloc

/-- Exact word count of a DTA's `acceptTableList` + `deltaTableList`. -/
def dtaTableWords (σ n Q : ℕ) : ℕ :=
  Q + σ * 2 ^ n * Q * Q

/-- Uniform 3-atom ownership of a bump-heap-allocated DTA `A` occupying `[hp0, hp')` with
`pAcc ≥ hp0` and `hp' = pAcc + dtaTableWords σ n A.numStates`. -/
def dtaOwned {σ n : ℕ} (hp0 pAcc : ℕ) (A : DTA (Fin σ × (Fin n → Bool))) : Assn :=
  Assn.block hp0 (pAcc - hp0) *
  Assn.list pAcc (acceptTableList A) *
  Assn.list (pAcc + A.numStates) (deltaTableList A)

lemma dtaOwned_le_block {σ n : ℕ} {hp0 pAcc : ℕ} (hle : hp0 ≤ pAcc)
    (A : DTA (Fin σ × (Fin n → Bool))) :
    dtaOwned hp0 pAcc A ≤
      Assn.block hp0 ((pAcc - hp0) + dtaTableWords σ n A.numStates) := by
  unfold dtaOwned dtaTableWords
  have hacc : (acceptTableList A).length = A.numStates := by simp [acceptTableList]
  have hdel : (deltaTableList A).length = σ * 2 ^ n * A.numStates * A.numStates := by
    rw [length_deltaTableList]; ring
  calc Assn.block hp0 (pAcc - hp0) * Assn.list pAcc (acceptTableList A) *
        Assn.list (pAcc + A.numStates) (deltaTableList A)
      ≤ Assn.block hp0 (pAcc - hp0) * Assn.block pAcc A.numStates *
        Assn.block (pAcc + A.numStates) (σ * 2 ^ n * A.numStates * A.numStates) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hacc))
          (Assn.list_le_block hdel)
    _ = Assn.block hp0 ((pAcc - hp0) + A.numStates) *
        Assn.block (hp0 + ((pAcc - hp0) + A.numStates)) (σ * 2 ^ n * A.numStates * A.numStates) := by
        have h1 : hp0 + (pAcc - hp0) = pAcc := by wr_omega
        have h2 : hp0 + ((pAcc - hp0) + A.numStates) = pAcc + A.numStates := by wr_omega
        have hblk : Assn.block hp0 ((pAcc - hp0) + A.numStates) =
            Assn.block hp0 (pAcc - hp0) * Assn.block pAcc A.numStates := by
          rw [Assn.block_add, h1]
        rw [hblk, h2]
    _ = Assn.block hp0 ((pAcc - hp0) + (A.numStates + σ * 2 ^ n * A.numStates * A.numStates)) := by
        rw [← Assn.block_add, Nat.add_assoc]

lemma free_split_add (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

lemma free_le_block (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (List.length_replicate)

lemma list_four_eq (p a b c d : ℕ) :
    Assn.list p [a, b, c, d] =
      (p ↦ a) * ((p + 1) ↦ b) * ((p + 2) ↦ c) * ((p + 3) ↦ d) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

lemma block_four_pts (p : ℕ) :
    Assn.block p 4 = ⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, ⨆ d : ℕ,
      (p ↦ a) * ((p + 1) ↦ b) * ((p + 2) ↦ c) * ((p + 3) ↦ d) := by
  simp only [← list_four_eq, Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 4
    · match l, hl with
      | [a, b, c, d], _ =>
        simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul]
        exact le_trans (le_iSup (fun d' => Assn.list p [a, b, c, d']) d)
          (le_trans (le_iSup (fun c' => ⨆ d', Assn.list p [a, b, c', d']) c)
            (le_trans (le_iSup (fun b' => ⨆ c', ⨆ d', Assn.list p [a, b', c', d']) b)
              (le_iSup (fun a' => ⨆ b', ⨆ c', ⨆ d', Assn.list p [a', b', c', d']) a)))
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    rw [iSup_le_iff]; intro c; rw [iSup_le_iff]; intro d
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 4⌝ * Assn.list p l) [a, b, c, d])

/-! ## 1. `dtaAllocNeg`: bump-heap wrapper for `A.neg` -/

wram_def dtaAllocNeg (negP : ℕ) (pIn, pOut, symCount, hp) {
  Q := mem[pIn]
  qInit := mem[pIn + 1]
  pAccIn := mem[pIn + 2]
  pDelIn := mem[pIn + 3]
  pAccOut := hp
  pDelOut := hp + Q
  _r := negP(pAccIn, pDelIn, pAccOut, pDelOut, Q, symCount)
  mem[pOut] := Q
  mem[pOut + 1] := qInit
  mem[pOut + 2] := pAccOut
  mem[pOut + 3] := pDelOut
  hp1 := pDelOut + symCount * Q * Q
  return hp1
}

def dtaAllocNegSpec (ws : ℕ) : Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × ℕ × ℕ) where
  pre := fun ⟨σ, n, A, pAccIn, r⟩ args =>
    ⨆ (pIn : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pIn, pOut, σ * 2 ^ n, hp] ∧
        hp + dtaTableWords σ n A.numStates + r + A.numStates + 64 < 2 ^ ws ∧
        pIn + 4 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.list pIn [A.numStates, A.init.1, pAccIn, pAccIn + A.numStates] *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list (pAccIn + A.numStates) (deltaTableList A) *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n A.numStates + r)
  post := fun ⟨σ, n, A, pAccIn, r⟩ args hp1 =>
    ⨆ (pIn : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pIn, pOut, σ * 2 ^ n, hp] ∧
        hp1 = hp + dtaTableWords σ n A.neg.numStates⌝ *
      Assn.list pIn [A.numStates, A.init.1, pAccIn, pAccIn + A.numStates] *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list (pAccIn + A.numStates) (deltaTableList A) *
      Assn.list pOut [A.neg.numStates, A.neg.init.1, hp, hp + A.neg.numStates] *
      Assn.list hp (acceptTableList A.neg) *
      Assn.list (hp + A.neg.numStates) (deltaTableList A.neg) *
      Assn.free hp1 r

private def cBuildNeg (Tcopy : ℕ → ℕ) (x : Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool))) : ℕ :=
  Tcopy (x.1 * 2 ^ x.2.1 * x.2.2.numStates * x.2.2.numStates) + 60 * x.2.2.numStates + 60

theorem dtaAllocNeg_meets {ws : ℕ} {prog : Program} {f negP : ℕ} {Tcopy : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocNeg negP))
    (hneg : Meets ws prog negP ((dtaBuildNegSpec ws).withCost fun ⟨σ, n, A⟩ _ =>
      Tcopy (σ * 2 ^ n * A.numStates * A.numStates) + 60 * A.numStates + 60)) :
    Meets ws prog f ((dtaAllocNegSpec ws).withCost fun ⟨σ, n, A, _, _⟩ _ =>
      Tcopy (σ * 2 ^ n * A.numStates * A.numStates) + 60 * A.numStates + 160) := by
  change Meets ws prog negP ((dtaBuildNegSpec ws).withCost fun x _ => cBuildNeg Tcopy x) at hneg
  sep_enter ⟨σ, n, A, pAccIn, r⟩ with hws hpIn_ws hpOut_ws
  have hcNeg : cBuildNeg Tcopy ⟨σ, n, A⟩ =
      Tcopy (σ * 2 ^ n * A.numStates * A.numStates) + 60 * A.numStates + 60 := rfl
  sep_apply (list_four_eq pIn A.numStates A.init.1 pAccIn (pAccIn + A.numStates))
  sep_apply (block_four_pts pOut)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n A.numStates = A.numStates + σ * 2 ^ n * A.numStates * A.numStates := rfl
  sep_apply (show Assn.free hp (dtaTableWords σ n A.numStates + r) =
      Assn.free hp A.numStates * Assn.free (hp + A.numStates) (σ * 2 ^ n * A.numStates * A.numStates) *
      Assn.free (hp + A.numStates + σ * 2 ^ n * A.numStates * A.numStates) r by
    rw [htab, Nat.add_assoc, free_split_add, free_split_add, ← mul_assoc])
  sep_apply (free_le_block hp A.numStates)
  sep_apply (free_le_block (hp + A.numStates) (σ * 2 ^ n * A.numStates * A.numStates))
  sep_step -- Q := mem[pIn]
  sep_step -- qInit := mem[pIn + 1]
  sep_step -- pAccIn := mem[pIn + 2]
  sep_step -- pDelIn := mem[pIn + 3]
  sep_step -- pAccOut := hp
  sep_step -- pDelOut := hp + Q
  sep_step from ⟨σ, n, A⟩
  sep_step -- mem[pOut] := Q
  sep_step -- mem[pOut + 1] := qInit
  sep_step -- mem[pOut + 2] := pAccOut
  sep_step -- mem[pOut + 3] := pDelOut
  have hsq_ws : σ * 2 ^ n * A.numStates < 2 ^ ws := by
    have hQpos : 0 < A.numStates := A.init.pos
    have : σ * 2 ^ n * A.numStates ≤ σ * 2 ^ n * A.numStates * A.numStates :=
      Nat.le_mul_of_pos_right _ hQpos
    wr_omega
  sep_step -- hp1 := pDelOut + symCount * Q * Q
  sep_apply (list_four_eq pIn A.numStates A.init.1 pAccIn (pAccIn + A.numStates)).symm
  sep_apply (list_four_eq pOut A.numStates A.init.1 hp (hp + A.numStates)).symm
  sep_apply (show Assn.list (hp + Q) (deltaTableList A.neg) =
      Assn.list (hp + A.neg.numStates) (deltaTableList A.neg) by rw [hQ]; rfl)
  sep_apply (show Assn.free (hp + A.numStates + σ * 2 ^ n * A.numStates * A.numStates) r =
      Assn.free hp1 r by rw [hhp1, hQ])
  have hhp1_eq : hp1 = hp + dtaTableWords σ n A.neg.numStates := by
    rw [hhp1, hQ]; unfold dtaTableWords
    change hp + A.numStates + σ * 2 ^ n * A.numStates * A.numStates =
      hp + (A.numStates + σ * 2 ^ n * A.numStates * A.numStates); wr_omega
  sep_step -- return hp1

/-! ## 2. `dtaAllocAnd`: bump-heap wrapper for `A.and B` -/

wram_def dtaAllocAnd (andAccP andDelP : ℕ) (pIn1, pIn2, pOut, symCount, hp) {
  Q1 := mem[pIn1]
  qI1 := mem[pIn1 + 1]
  pA1 := mem[pIn1 + 2]
  pD1 := mem[pIn1 + 3]
  Q2 := mem[pIn2]
  qI2 := mem[pIn2 + 1]
  pA2 := mem[pIn2 + 2]
  pD2 := mem[pIn2 + 3]
  Q := Q1 * Q2
  qI := qI1 * Q2 + qI2
  pAccOut := hp
  pDelOut := hp + Q
  _r1 := andAccP(pA1, pA2, pAccOut, Q1, Q2)
  _r2 := andDelP(pD1, pD2, pDelOut, Q1, Q2, symCount)
  mem[pOut] := Q
  mem[pOut + 1] := qI
  mem[pOut + 2] := pAccOut
  mem[pOut + 3] := pDelOut
  hp1 := pDelOut + symCount * (Q * Q)
  return hp1
}

def dtaAllocAndSpec (ws : ℕ) :
    Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × DTA (Fin σ × (Fin n → Bool)) × ℕ × ℕ × ℕ) where
  pre := fun ⟨σ, n, A, B, pA1, pA2, r⟩ args =>
    ⨆ (pIn1 : ℕ) (pIn2 : ℕ) (pOut : ℕ) (hp : ℕ),
      let Q := A.numStates * B.numStates
      ⌜args = [pIn1, pIn2, pOut, σ * 2 ^ n, hp] ∧
        hp + dtaTableWords σ n Q + r + Q * Q + A.numStates + B.numStates + 128 < 2 ^ ws ∧
        pIn1 + 4 < 2 ^ ws ∧ pIn2 + 4 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.list pIn1 [A.numStates, A.init.1, pA1, pA1 + A.numStates] *
      Assn.list pIn2 [B.numStates, B.init.1, pA2, pA2 + B.numStates] *
      Assn.list pA1 (acceptTableList A) *
      Assn.list (pA1 + A.numStates) (deltaTableList A) *
      Assn.list pA2 (acceptTableList B) *
      Assn.list (pA2 + B.numStates) (deltaTableList B) *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n Q + r)
  post := fun ⟨σ, n, A, B, pA1, pA2, r⟩ args hp1 =>
    ⨆ (pIn1 : ℕ) (pIn2 : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pIn1, pIn2, pOut, σ * 2 ^ n, hp] ∧
        hp1 = hp + dtaTableWords σ n (A.and B).numStates⌝ *
      Assn.list pIn1 [A.numStates, A.init.1, pA1, pA1 + A.numStates] *
      Assn.list pIn2 [B.numStates, B.init.1, pA2, pA2 + B.numStates] *
      Assn.list pA1 (acceptTableList A) *
      Assn.list (pA1 + A.numStates) (deltaTableList A) *
      Assn.list pA2 (acceptTableList B) *
      Assn.list (pA2 + B.numStates) (deltaTableList B) *
      Assn.list pOut [(A.and B).numStates, (A.and B).init.1, hp, hp + (A.and B).numStates] *
      Assn.list hp (acceptTableList (A.and B)) *
      Assn.list (hp + (A.and B).numStates) (deltaTableList (A.and B)) *
      Assn.free hp1 r

private def cBuildAndDel
    (x : Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × DTA (Fin σ × (Fin n → Bool))) : ℕ :=
  140 * (x.1 * 2 ^ x.2.1 * (x.2.2.1.numStates * x.2.2.2.numStates *
    (x.2.2.1.numStates * x.2.2.2.numStates))) + 80

set_option maxHeartbeats 600000 in
theorem dtaAllocAnd_meets {ws : ℕ} {prog : Program} {f andAccP andDelP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocAnd andAccP andDelP))
    (hacc : Meets ws prog andAccP ((dtaBuildAndAccSpec ws).withCost fun ⟨_, _, A, B⟩ _ =>
      80 * (A.numStates * B.numStates) + 40))
    (hdel : Meets ws prog andDelP ((dtaBuildAndDeltaSpec ws).withCost fun ⟨σ, n, A, B⟩ _ =>
      140 * (σ * 2 ^ n * (A.numStates * B.numStates * (A.numStates * B.numStates))) + 80)) :
    Meets ws prog f ((dtaAllocAndSpec ws).withCost fun ⟨σ, n, A, B, _, _, _⟩ _ =>
      80 * (A.numStates * B.numStates) +
      140 * (σ * 2 ^ n * (A.numStates * B.numStates * (A.numStates * B.numStates))) + 300) := by
  change Meets ws prog andDelP ((dtaBuildAndDeltaSpec ws).withCost fun x _ => cBuildAndDel x) at hdel
  sep_enter ⟨σ, n, A, B, pA1, pA2, r⟩ with hws hp1_ws hp2_ws hpO_ws
  have hcDel : cBuildAndDel ⟨σ, n, A, B⟩ =
      140 * (σ * 2 ^ n * (A.numStates * B.numStates * (A.numStates * B.numStates))) + 80 := rfl
  sep_apply (list_four_eq pIn1 A.numStates A.init.1 pA1 (pA1 + A.numStates))
  sep_apply (list_four_eq pIn2 B.numStates B.init.1 pA2 (pA2 + B.numStates))
  sep_apply (block_four_pts pOut)
  sep_words
  have h128_ws : 128 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 128 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hQ_pos : 0 < A.numStates * B.numStates := Nat.mul_pos A.init.pos B.init.pos
  have hQ_le_QQ : A.numStates * B.numStates ≤ (A.numStates * B.numStates) * (A.numStates * B.numStates) :=
    Nat.le_mul_of_pos_right _ hQ_pos
  have htab : dtaTableWords σ n (A.numStates * B.numStates) =
      A.numStates * B.numStates + σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates)) := by
    unfold dtaTableWords; ring
  have hqI_lt : A.init.1 * B.numStates + B.init.1 < A.numStates * B.numStates :=
    (DTA.pairFin A.init B.init).2
  sep_apply (show Assn.free hp (dtaTableWords σ n (A.numStates * B.numStates) + r) =
      Assn.free hp (A.numStates * B.numStates) *
      Assn.free (hp + A.numStates * B.numStates)
        (σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))) *
      Assn.free (hp + A.numStates * B.numStates +
        σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))) r by
    rw [htab, Nat.add_assoc, free_split_add, free_split_add, ← mul_assoc])
  sep_apply (free_le_block hp (A.numStates * B.numStates))
  sep_apply (free_le_block (hp + A.numStates * B.numStates)
    (σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))))
  sep_step -- Q1
  sep_step -- qI1
  sep_step -- pA1
  sep_step -- pD1
  sep_step -- Q2
  sep_step -- qI2
  sep_step -- pA2
  sep_step -- pD2
  sep_step -- Q := Q1 * Q2
  sep_step -- qI := qI1 * Q2 + qI2
  sep_step -- pAccOut := hp
  sep_step -- pDelOut := hp + Q
  sep_step from ⟨σ, n, A, B⟩
  sep_apply (show Assn.block (hp + A.numStates * B.numStates)
        (σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))) =
      Assn.block pDelOut
        (σ * 2 ^ n * (A.numStates * B.numStates * (A.numStates * B.numStates))) by
    rw [hpDelOut, hQ1, hQ2])
  sep_step from ⟨σ, n, A, B⟩
  sep_step -- mem[pOut] := Q
  sep_step -- mem[pOut + 1] := qI
  sep_step -- mem[pOut + 2] := pAccOut
  sep_step -- mem[pOut + 3] := pDelOut
  sep_step -- hp1 := pDelOut + symCount * (Q * Q)
  sep_apply (list_four_eq pIn1 A.numStates A.init.1 pA1 (pA1 + A.numStates)).symm
  sep_apply (list_four_eq pIn2 B.numStates B.init.1 pA2 (pA2 + B.numStates)).symm
  sep_apply (show (pOut ↦ Q1 * Q2) * ((pOut + 1) ↦ qI) * ((pOut + 2) ↦ hp) * ((pOut + 3) ↦ pDelOut) =
      Assn.list pOut [(A.and B).numStates, (A.and B).init.1, hp, hp + (A.and B).numStates] by
    rw [hqI, hpDelOut, hQ1, hQ2, hqI1, hqI2, ← list_four_eq]; rfl)
  sep_apply (show Assn.list pDelOut (deltaTableList (A.and B)) =
      Assn.list (hp + (A.and B).numStates) (deltaTableList (A.and B)) by
    rw [hpDelOut, hQ1, hQ2]; rfl)
  sep_apply (show Assn.free (hp + A.numStates * B.numStates +
        σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))) r =
      Assn.free hp1 r by rw [hhp1, hpDelOut, hQ1, hQ2])
  have hhp1_eq : hp1 = hp + dtaTableWords σ n (A.and B).numStates := by
    rw [hhp1, hpDelOut, hQ1, hQ2, Nat.add_assoc, ← htab]; rfl
  sep_step -- return hp1

/-! ## 3. `dtaAllocProject`: bump-heap wrapper for `A.project` -/

wram_def dtaAllocProject (powP projAccP projDelP : ℕ) (pIn, pOut, symCount, hp) {
  Q := mem[pIn]
  qInit := mem[pIn + 1]
  pAccIn := mem[pIn + 2]
  pDelIn := mem[pIn + 3]
  pow2Q := powP(2, Q)
  qInitOut := powP(2, qInit)
  pHit := hp
  pAccOut := hp + Q
  pDelOut := pAccOut + pow2Q
  _r1 := projAccP(pAccIn, pAccOut, Q, pow2Q)
  _r2 := projDelP(pDelIn, pDelOut, pHit, Q, pow2Q, symCount)
  mem[pOut] := pow2Q
  mem[pOut + 1] := qInitOut
  mem[pOut + 2] := pAccOut
  mem[pOut + 3] := pDelOut
  hp1 := pDelOut + symCount * (pow2Q * pow2Q)
  return hp1
}

private lemma packBits_false : ∀ k : ℕ, packBits (fun _ : Fin k => false) = 0
  | 0 => rfl
  | k + 1 => by
    simp only [packBits, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [packBits_false k]

lemma project_init_val {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool))) :
    A.project.init.1 = 2 ^ A.init.1 := by
  have hgen : ∀ (k : ℕ) (j : Fin k), packBits (fun q : Fin k => decide (q = j)) = 2 ^ j.1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, packBits, decide_true, ↓reduceIte]
        have h0 : (fun i : Fin k => decide (i.succ = (0 : Fin (k + 1)))) = fun _ => false := by
          funext i; simp [Fin.succ_ne_zero]
        rw [h0, packBits_false k]; wr_omega
      · intro i
        simp only [Fin.val_succ, packBits]
        have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        have heq : (fun x : Fin k => decide (x.succ = i.succ)) = fun x : Fin k => decide (x = i) := by
          funext x; simp [Fin.succ_inj]
        rw [heq, ih i, Nat.pow_succ, Nat.mul_comm]
        simp [hne]
  exact hgen A.numStates A.init

def dtaAllocProjectSpec (ws : ℕ) : Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool)) × ℕ × ℕ) where
  pre := fun ⟨σ, n, A, pAccIn, r⟩ args =>
    ⨆ (pIn : ℕ) (pOut : ℕ) (hp : ℕ),
      let P := 2 ^ A.numStates
      ⌜args = [pIn, pOut, σ * 2 ^ n, hp] ∧
        hp + (A.numStates + dtaTableWords σ n P) + r + (deltaTableList A).length + P * P + 128 < 2 ^ ws ∧
        pIn + 4 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.list pIn [A.numStates, A.init.1, pAccIn, pAccIn + A.numStates] *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list (pAccIn + A.numStates) (deltaTableList A) *
      Assn.block pOut 4 *
      Assn.free hp (A.numStates + dtaTableWords σ n P + r)
  post := fun ⟨σ, n, A, pAccIn, r⟩ args hp1 =>
    ⨆ (pIn : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pIn, pOut, σ * 2 ^ n, hp] ∧
        hp1 = hp + A.numStates + dtaTableWords σ n A.project.numStates⌝ *
      Assn.list pIn [A.numStates, A.init.1, pAccIn, pAccIn + A.numStates] *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list (pAccIn + A.numStates) (deltaTableList A) *
      Assn.list pOut [A.project.numStates, A.project.init.1, hp + A.numStates,
        hp + A.numStates + A.project.numStates] *
      Assn.block hp A.numStates *
      Assn.list (hp + A.numStates) (acceptTableList A.project) *
      Assn.list (hp + A.numStates + A.project.numStates) (deltaTableList A.project) *
      Assn.free hp1 r

private def cBuildProjAcc (x : Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool))) : ℕ :=
  2 ^ x.2.2.numStates * (90 * x.2.2.numStates + 80) + 40

private def cBuildProjDel (x : Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool))) : ℕ :=
  x.1 * 2 ^ x.2.1 * (2 ^ x.2.2.numStates * 2 ^ x.2.2.numStates) *
    (x.2.2.numStates * (110 * x.2.2.numStates + 120) + 110 * x.2.2.numStates + 200) + 80

set_option maxHeartbeats 600000 in
theorem dtaAllocProject_meets {ws : ℕ} {prog : Program} {f powP projAccP projDelP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocProject powP projAccP projDelP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hacc : Meets ws prog projAccP ((dtaBuildProjAccSpec ws).withCost fun ⟨_, _, A⟩ _ =>
      2 ^ A.numStates * (90 * A.numStates + 80) + 40))
    (hdel : Meets ws prog projDelP ((dtaBuildProjDeltaSpec ws).withCost fun ⟨σ, n, A⟩ _ =>
      σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) *
        (A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200) + 80)) :
    Meets ws prog f ((dtaAllocProjectSpec ws).withCost fun ⟨σ, n, A, _, _⟩ _ =>
      80 * A.numStates +
      2 ^ A.numStates * (90 * A.numStates + 80) +
      σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) *
        (A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200) + 400) := by
  change Meets ws prog projAccP ((dtaBuildProjAccSpec ws).withCost fun x _ => cBuildProjAcc x) at hacc
  change Meets ws prog projDelP ((dtaBuildProjDeltaSpec ws).withCost fun x _ => cBuildProjDel x) at hdel
  sep_enter ⟨σ, n, A, pAccIn, r⟩ with hws hpI_ws hpO_ws
  have hcAcc : cBuildProjAcc ⟨σ, n, A⟩ = 2 ^ A.numStates * (90 * A.numStates + 80) + 40 := rfl
  have hcDel : cBuildProjDel ⟨σ, n, A⟩ =
      σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) *
        (A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200) + 80 := rfl
  sep_apply (list_four_eq pIn A.numStates A.init.1 pAccIn (pAccIn + A.numStates))
  sep_apply (block_four_pts pOut)
  sep_words
  have h128_ws : 128 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 128 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hP_pos : 0 < 2 ^ A.numStates := Nat.two_pow_pos A.numStates
  have hP_le_PP : 2 ^ A.numStates ≤ 2 ^ A.numStates * 2 ^ A.numStates :=
    Nat.le_mul_of_pos_right _ hP_pos
  have hqI_lt : A.init.1 < A.numStates := A.init.2
  have h2qI_le : 2 ^ A.init.1 ≤ 2 ^ A.numStates := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have htab : dtaTableWords σ n (2 ^ A.numStates) =
      2 ^ A.numStates + σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) := by
    unfold dtaTableWords; ring
  sep_apply (show Assn.free hp (A.numStates + dtaTableWords σ n (2 ^ A.numStates) + r) =
      Assn.list hp (List.replicate A.numStates 0) * Assn.free (hp + A.numStates) (2 ^ A.numStates) *
      Assn.free (hp + A.numStates + 2 ^ A.numStates) (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) *
      Assn.free (hp + A.numStates + 2 ^ A.numStates + σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) r by
    rw [htab, show A.numStates + (2 ^ A.numStates + σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) + r =
        A.numStates + (2 ^ A.numStates + (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) + r)) by wr_omega,
      free_split_add, free_split_add, free_split_add, Assn.free, ← mul_assoc, ← mul_assoc])
  sep_apply (free_le_block (hp + A.numStates) (2 ^ A.numStates))
  sep_apply (free_le_block (hp + A.numStates + 2 ^ A.numStates)
    (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)))
  sep_step -- Q
  sep_step -- qInit
  sep_step -- pAccIn
  sep_step -- pDelIn
  sep_step from (2, A.numStates)
  sep_step from (2, A.init.1)
  sep_step -- pHit := hp
  sep_step -- pAccOut := hp + Q
  sep_step -- pDelOut := pAccOut + pow2Q
  sep_apply (show Assn.block (hp + A.numStates) (2 ^ A.numStates) =
      Assn.block (hp + Q) (2 ^ A.numStates) by rw [hQ])
  sep_apply (show Assn.block (hp + A.numStates + 2 ^ A.numStates)
        (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) =
      Assn.block pDelOut (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) by
    rw [hpDelOut, hQ, hpow2Q])
  sep_step from ⟨σ, n, A⟩
  sep_step from ⟨σ, n, A⟩
  sep_apply (Assn.list_le_block (a := hp) (l := List.replicate A.numStates 0) (n := A.numStates)
    List.length_replicate)
  sep_step -- mem[pOut] := pow2Q
  sep_step -- mem[pOut + 1] := qInitOut
  sep_step -- mem[pOut + 2] := pAccOut
  sep_step -- mem[pOut + 3] := pDelOut
  sep_step -- hp1 := pDelOut + symCount * (pow2Q * pow2Q)
  sep_apply (list_four_eq pIn A.numStates A.init.1 pAccIn (pAccIn + A.numStates)).symm
  sep_apply (list_four_eq pOut (2 ^ A.numStates) (2 ^ A.init.1)
    (hp + A.numStates) (hp + A.numStates + 2 ^ A.numStates)).symm
  sep_apply (show Assn.list (hp + Q) (acceptTableList A.project) =
      Assn.list (hp + A.numStates) (acceptTableList A.project) by rw [hQ])
  sep_apply (show Assn.list pDelOut (deltaTableList A.project) =
      Assn.list (hp + A.numStates + A.project.numStates) (deltaTableList A.project) by
    rw [hpDelOut, hQ, hpow2Q]; rfl)
  sep_apply (show Assn.free (hp + A.numStates + 2 ^ A.numStates +
        σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) r =
      Assn.free hp1 r by rw [hhp1, hpDelOut, hQ, hpow2Q])
  have hinit_eq : 2 ^ A.init.1 = A.project.init.1 := (project_init_val A).symm
  have hhp1_eq : hp1 = hp + A.numStates + dtaTableWords σ n A.project.numStates := by
    rw [hhp1, hpDelOut, hQ, hpow2Q, Nat.add_assoc, ← htab]; rfl
  rw [hinit_eq]
  sep_step -- return hp1

end WramDTAAlloc

end MinorDecomp.Dyn
