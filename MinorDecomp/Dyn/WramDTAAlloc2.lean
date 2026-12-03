module

public import MinorDecomp.Dyn.WramDTAAlloc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Bump-Heap Atomic DTA Allocators

Provides the atomic bump-heap allocators `dtaAllocBot`, `dtaAllocSub`, `dtaAllocLabPred`,
`dtaAllocIsSingleton`, and `dtaAllocChildRel`. Each writes
`[A.numStates, A.init.1, pAcc, pAcc + A.numStates]` to `pOut[0..4)` and returns the bumped heap
pointer `hp'`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAAlloc2

/-! ## 1. `dtaAllocBot` -/

wram_def dtaAllocBot (botP : ℕ) (pOut, sig, pow2n, hp) {
  pAcc := hp
  pDel := hp + 1
  _r := botP(pAcc, pDel, sig, pow2n)
  mem[pOut] := 1
  mem[pOut + 1] := 0
  mem[pOut + 2] := pAcc
  mem[pOut + 3] := pDel
  hp1 := pDel + sig * pow2n
  return hp1
}

def dtaAllocBotSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (σ, n, r) args =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      ⌜args = [pOut, σ, 2 ^ n, hp] ∧
        hp + dtaTableWords σ n 1 + r + 64 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n 1 + r)
  post := fun (σ, n, r) args hp1 =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let A := DTA.bot (Fin σ × (Fin n → Bool))
      ⌜args = [pOut, σ, 2 ^ n, hp] ∧ hp1 = hp + dtaTableWords σ n A.numStates⌝ *
      Assn.list pOut [A.numStates, A.init.1, hp, hp + A.numStates] *
      Assn.list hp (acceptTableList A) *
      Assn.list (hp + A.numStates) (deltaTableList A) *
      Assn.free hp1 r

private def cBuildBot (Tfill : ℕ → ℕ) (x : ℕ × ℕ) : ℕ := Tfill (x.1 * 2 ^ x.2) + 40

theorem dtaAllocBot_meets {ws : ℕ} {prog : Program} {f botP : ℕ} {Tfill : ℕ → ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocBot botP))
    (hbot : Meets ws prog botP ((dtaBuildBotSpec ws).withCost fun (σ, n) _ => Tfill (σ * 2 ^ n) + 40)) :
    Meets ws prog f ((dtaAllocBotSpec ws).withCost fun (σ, n, _) _ => Tfill (σ * 2 ^ n) + 120) := by
  change Meets ws prog botP ((dtaBuildBotSpec ws).withCost fun x _ => cBuildBot Tfill x) at hbot
  sep_enter ⟨σ, n, r⟩ with hws hpO_ws
  have hcBot : cBuildBot Tfill (σ, n) = Tfill (σ * 2 ^ n) + 40 := rfl
  sep_apply (block_four_pts pOut)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n 1 = 1 + σ * 2 ^ n := by unfold dtaTableWords; ring
  sep_apply (show Assn.free hp (dtaTableWords σ n 1 + r) =
      (hp ↦ 0) * Assn.free (hp + 1) (σ * 2 ^ n) * Assn.free (hp + 1 + σ * 2 ^ n) r by
    rw [htab, show 1 + σ * 2 ^ n + r = 1 + (σ * 2 ^ n + r) by wr_omega,
      free_split_add, free_split_add, Assn.free, List.replicate_one, Assn.list_cons, Assn.list_nil,
      mul_one, ← mul_assoc])
  sep_apply (free_le_block (hp + 1) (σ * 2 ^ n))
  sep_step -- pAcc
  sep_step -- pDel
  sep_step from (σ, n)
  sep_step -- mem[pOut] := 1
  sep_step -- mem[pOut + 1] := 0
  sep_step -- mem[pOut + 2] := pAcc
  sep_step -- mem[pOut + 3] := pDel
  sep_step -- hp1
  sep_apply (list_four_eq pOut 1 0 hp (hp + 1)).symm
  sep_apply (show Assn.list (hp + 1) (deltaTableList (DTA.bot (Fin σ × (Fin n → Bool)))) =
      Assn.list (hp + (DTA.bot (Fin σ × (Fin n → Bool))).numStates)
        (deltaTableList (DTA.bot (Fin σ × (Fin n → Bool)))) from rfl)
  have hhp1_eq : hp + 1 + σ * 2 ^ n = hp + dtaTableWords σ n (DTA.bot (Fin σ × (Fin n → Bool))).numStates := by
    rw [Nat.add_assoc, ← htab]; rfl
  sep_step -- return hp1

/-! ## 2. `dtaAllocSub` -/

wram_def dtaAllocSub (powP subP : ℕ) (pOut, sig, pow2n, X, Y, hp) {
  pow2X := powP(2, X)
  pow2Y := powP(2, Y)
  pAcc := hp
  pDel := hp + 2
  _r := subP(pAcc, pDel, sig, pow2n, pow2X, pow2Y)
  mem[pOut] := 2
  mem[pOut + 1] := 0
  mem[pOut + 2] := pAcc
  mem[pOut + 3] := pDel
  hp1 := pDel + sig * pow2n * 4
  return hp1
}

def dtaAllocSubSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Fin n × Fin n × ℕ) where
  pre := fun ⟨σ, n, X, Y, r⟩ args =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      ⌜args = [pOut, σ, 2 ^ n, X.1, Y.1, hp] ∧
        hp + dtaTableWords σ n 2 + r + 2 ^ n + n + 64 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n 2 + r)
  post := fun ⟨σ, n, X, Y, r⟩ args hp1 =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let A := DTA.sub σ n X Y
      ⌜args = [pOut, σ, 2 ^ n, X.1, Y.1, hp] ∧ hp1 = hp + dtaTableWords σ n A.numStates⌝ *
      Assn.list pOut [A.numStates, A.init.1, hp, hp + A.numStates] *
      Assn.list hp (acceptTableList A) *
      Assn.list (hp + A.numStates) (deltaTableList A) *
      Assn.free hp1 r

private def cBuildSub (x : Σ σ n : ℕ, Fin n × Fin n) : ℕ := 200 * (x.1 * 2 ^ x.2.1 * 4) + 60

theorem dtaAllocSub_meets {ws : ℕ} {prog : Program} {f powP subP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocSub powP subP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hsub : Meets ws prog subP ((dtaBuildSubSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      200 * (σ * 2 ^ n * 4) + 60)) :
    Meets ws prog f ((dtaAllocSubSpec ws).withCost fun ⟨σ, n, _, _, _⟩ _ =>
      80 * n + 200 * (σ * 2 ^ n * 4) + 220) := by
  change Meets ws prog subP ((dtaBuildSubSpec ws).withCost fun x _ => cBuildSub x) at hsub
  sep_enter ⟨σ, n, X, Y, r⟩ with hws hpO_ws
  have hcSub : cBuildSub ⟨σ, n, X, Y⟩ = 200 * (σ * 2 ^ n * 4) + 60 := rfl
  sep_apply (block_four_pts pOut)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n 2 = 2 + σ * 2 ^ n * 4 := by unfold dtaTableWords; ring
  have hX_lt : X.1 < n := X.2
  have hY_lt : Y.1 < n := Y.2
  have h2X_le : 2 ^ X.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2Y_le : 2 ^ Y.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  sep_apply (show Assn.free hp (dtaTableWords σ n 2 + r) =
      Assn.free hp 2 * Assn.free (hp + 2) (σ * 2 ^ n * 4) * Assn.free (hp + 2 + σ * 2 ^ n * 4) r by
    rw [htab, show 2 + σ * 2 ^ n * 4 + r = 2 + (σ * 2 ^ n * 4 + r) by wr_omega,
      free_split_add, free_split_add, ← mul_assoc])
  sep_apply (free_le_block hp 2)
  sep_apply (free_le_block (hp + 2) (σ * 2 ^ n * 4))
  sep_step from (2, X.1)
  sep_step from (2, Y.1)
  sep_step -- pAcc
  sep_step -- pDel
  sep_step from ⟨σ, n, X, Y⟩
  sep_step -- mem[pOut] := 2
  sep_step -- mem[pOut + 1] := 0
  sep_step -- mem[pOut + 2] := pAcc
  sep_step -- mem[pOut + 3] := pDel
  sep_step -- hp1
  sep_apply (list_four_eq pOut 2 0 hp (hp + 2)).symm
  sep_apply (show Assn.list (hp + 2) (deltaTableList (DTA.sub σ n X Y)) =
      Assn.list (hp + (DTA.sub σ n X Y).numStates) (deltaTableList (DTA.sub σ n X Y)) from rfl)
  have hhp1_eq : hp + 2 + σ * 2 ^ n * 4 = hp + dtaTableWords σ n (DTA.sub σ n X Y).numStates := by
    rw [Nat.add_assoc, ← htab]; rfl
  sep_step -- return hp1

/-! ## 3. `dtaAllocLabPred` -/

wram_def dtaAllocLabPred (powP fillPredP labPredP : ℕ)
    (pOut, sig, pow2n, tag, param, pow3, B, lv, X, hp) {
  pow2X := powP(2, X)
  pPred := hp
  pAcc := hp + sig
  pDel := pAcc + 2
  _r1 := fillPredP(pPred, sig, tag, param, pow3, B, lv)
  _r2 := labPredP(pPred, pAcc, pDel, sig, pow2n, pow2X)
  mem[pOut] := 2
  mem[pOut + 1] := 0
  mem[pOut + 2] := pAcc
  mem[pOut + 3] := pDel
  hp1 := pDel + sig * pow2n * 4
  return hp1
}

def dtaAllocLabPredSpec (ws : ℕ) : Spec (Σ ℓ lv n : ℕ, ℕ × ℕ × Fin n × ℕ) where
  pre := fun ⟨ℓ, lv, n, tag, param, X, r⟩ args =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let σ := treeAlphabetSize ℓ lv 1
      ⌜args = [pOut, σ, 2 ^ n, tag, param, 3 ^ (ℓ + 1), ℓ + 1, lv, X.1, hp] ∧
        0 < lv ∧ (tag = 1 → 0 < param) ∧ (tag = 5 → param ≤ ℓ) ∧
        hp + σ + dtaTableWords σ n 2 + r + 2 ^ n + n + param + 64 < 2 ^ ws ∧
        pOut + 4 < 2 ^ ws⌝ *
      Assn.block pOut 4 *
      Assn.free hp (σ + dtaTableWords σ n 2 + r)
  post := fun ⟨ℓ, lv, n, tag, param, X, r⟩ args hp1 =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let σ := treeAlphabetSize ℓ lv 1
      let A := DTA.labPred σ n (predOfTag ℓ lv tag param) X
      ⌜args = [pOut, σ, 2 ^ n, tag, param, 3 ^ (ℓ + 1), ℓ + 1, lv, X.1, hp] ∧
        hp1 = hp + σ + dtaTableWords σ n A.numStates⌝ *
      Assn.list pOut [A.numStates, A.init.1, hp + σ, hp + σ + A.numStates] *
      Assn.block hp σ *
      Assn.list (hp + σ) (acceptTableList A) *
      Assn.list (hp + σ + A.numStates) (deltaTableList A) *
      Assn.free hp1 r

private def cBuildLabPred (x : Σ σ n : ℕ, (Fin σ → Bool) × Fin n) : ℕ :=
  220 * (x.1 * 2 ^ x.2.1 * 4) + 60

theorem dtaAllocLabPred_meets {ws : ℕ} {prog : Program} {f powP fillPredP labPredP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocLabPred powP fillPredP labPredP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hfill : Meets ws prog fillPredP ((dtaFillPredSpec ws).withCost fun (ℓ, lv, _, _) _ =>
      160 * treeAlphabetSize ℓ lv 1 + 40))
    (hlab : Meets ws prog labPredP ((dtaBuildLabPredSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      220 * (σ * 2 ^ n * 4) + 60)) :
    Meets ws prog f ((dtaAllocLabPredSpec ws).withCost fun ⟨ℓ, lv, n, _, _, _, _⟩ _ =>
      40 * n + 160 * treeAlphabetSize ℓ lv 1 + 220 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 260) := by
  change Meets ws prog labPredP ((dtaBuildLabPredSpec ws).withCost fun x _ => cBuildLabPred x) at hlab
  sep_enter ⟨ℓ, lv, n, tag, param, X, r⟩ with hlv htag1 htag5 hws hpO_ws
  sep_apply (block_four_pts pOut)
  sep_words
  wr_set σ := treeAlphabetSize ℓ lv 1
  have hcLab : cBuildLabPred ⟨σ, n, predOfTag ℓ lv tag param, X⟩ =
      220 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * 4) + 60 := rfl
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n 2 = 2 + σ * 2 ^ n * 4 := by unfold dtaTableWords; ring
  have hX_lt : X.1 < n := X.2
  have h2X_le : 2 ^ X.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  sep_apply (show Assn.free hp (σ + dtaTableWords σ n 2 + r) =
      Assn.free hp σ * Assn.free (hp + σ) 2 *
      Assn.free (hp + σ + 2) (σ * 2 ^ n * 4) * Assn.free (hp + σ + 2 + σ * 2 ^ n * 4) r by
    rw [htab, show σ + (2 + σ * 2 ^ n * 4) + r = σ + (2 + (σ * 2 ^ n * 4 + r)) by wr_omega,
      free_split_add, free_split_add, free_split_add, ← mul_assoc, ← mul_assoc])
  sep_apply (free_le_block hp σ)
  sep_apply (free_le_block (hp + σ) 2)
  sep_apply (free_le_block (hp + σ + 2) (σ * 2 ^ n * 4))
  sep_step from (2, X.1)
  sep_step -- pPred
  sep_step -- pAcc
  sep_step -- pDel
  sep_step from (ℓ, lv, tag, param)
  sep_step from ⟨σ, n, predOfTag ℓ lv tag param, X⟩
  sep_apply (Assn.list_le_block (a := hp) (l := predTableList (predOfTag ℓ lv tag param)) (n := σ)
    (by simp [predTableList, σ]))
  sep_step -- mem[pOut] := 2
  sep_step -- mem[pOut + 1] := 0
  sep_step -- mem[pOut + 2] := pAcc
  sep_step -- mem[pOut + 3] := pDel
  have hhp1_ws : pAcc + 2 + treeAlphabetSize ℓ lv 1 * 2 ^ n * 4 < 2 ^ ws := by
    rw [hpAcc]; change hp + σ + 2 + σ * 2 ^ n * 4 < 2 ^ ws; wr_omega
  sep_step -- hp1
  sep_apply (show (pOut ↦ 2) * ((pOut + 1) ↦ 0) * ((pOut + 2) ↦ pAcc) * ((pOut + 3) ↦ pAcc + 2) =
      Assn.list pOut [2, 0, hp + σ, hp + σ + 2] by rw [hpAcc, ← list_four_eq])
  sep_apply (show Assn.list pAcc (acceptTableList (DTA.labPred σ n (predOfTag ℓ lv tag param) X)) =
      Assn.list (hp + σ) (acceptTableList (DTA.labPred σ n (predOfTag ℓ lv tag param) X)) by rw [hpAcc])
  sep_apply (show Assn.list (pAcc + 2) (deltaTableList (DTA.labPred σ n (predOfTag ℓ lv tag param) X)) =
      Assn.list (hp + σ + (DTA.labPred σ n (predOfTag ℓ lv tag param) X).numStates)
        (deltaTableList (DTA.labPred σ n (predOfTag ℓ lv tag param) X)) by rw [hpAcc]; rfl)
  sep_apply (show Assn.free (hp + σ + 2 + σ * 2 ^ n * 4) r = Assn.free hp1 r by rw [hhp1, hpAcc])
  have hhp1_eq : hp1 =
      hp + σ + dtaTableWords σ n (DTA.labPred σ n (predOfTag ℓ lv tag param) X).numStates := by
    rw [hhp1, hpAcc]; change hp + σ + 2 + σ * 2 ^ n * 4 = hp + σ + dtaTableWords σ n 2
    rw [Nat.add_assoc, ← htab]
  sep_step -- return hp1

/-! ## 4. `dtaAllocIsSingleton` & `dtaAllocChildRel` -/

wram_def dtaAllocIsSingleton (powP singP : ℕ) (pOut, sig, pow2n, X, hp) {
  pow2X := powP(2, X)
  pAcc := hp
  pDel := hp + 3
  _r := singP(pAcc, pDel, sig, pow2n, pow2X)
  mem[pOut] := 3
  mem[pOut + 1] := 0
  mem[pOut + 2] := pAcc
  mem[pOut + 3] := pDel
  hp1 := pDel + sig * pow2n * 9
  return hp1
}

def dtaAllocIsSingletonSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Fin n × ℕ) where
  pre := fun ⟨σ, n, X, r⟩ args =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      ⌜args = [pOut, σ, 2 ^ n, X.1, hp] ∧
        hp + dtaTableWords σ n 3 + r + 2 ^ n + n + 64 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n 3 + r)
  post := fun ⟨σ, n, X, r⟩ args hp1 =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let A := DTA.isSingleton σ n X
      ⌜args = [pOut, σ, 2 ^ n, X.1, hp] ∧ hp1 = hp + dtaTableWords σ n A.numStates⌝ *
      Assn.list pOut [A.numStates, A.init.1, hp, hp + A.numStates] *
      Assn.list hp (acceptTableList A) *
      Assn.list (hp + A.numStates) (deltaTableList A) *
      Assn.free hp1 r

private def cBuildSing (x : Σ σ n : ℕ, Fin n) : ℕ := 150 * (x.1 * 2 ^ x.2.1 * 9) + 60

theorem dtaAllocIsSingleton_meets {ws : ℕ} {prog : Program} {f powP singP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocIsSingleton powP singP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hsing : Meets ws prog singP ((dtaBuildIsSingletonSpec ws).withCost fun ⟨σ, n, _⟩ _ =>
      150 * (σ * 2 ^ n * 9) + 60)) :
    Meets ws prog f ((dtaAllocIsSingletonSpec ws).withCost fun ⟨σ, n, _, _⟩ _ =>
      40 * n + 150 * (σ * 2 ^ n * 9) + 200) := by
  change Meets ws prog singP ((dtaBuildIsSingletonSpec ws).withCost fun x _ => cBuildSing x) at hsing
  sep_enter ⟨σ, n, X, r⟩ with hws hpO_ws
  have hcSing : cBuildSing ⟨σ, n, X⟩ = 150 * (σ * 2 ^ n * 9) + 60 := rfl
  sep_apply (block_four_pts pOut)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have h9_ws : 9 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n 3 = 3 + σ * 2 ^ n * 9 := by unfold dtaTableWords; ring
  have hX_lt : X.1 < n := X.2
  have h2X_le : 2 ^ X.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  sep_apply (show Assn.free hp (dtaTableWords σ n 3 + r) =
      Assn.free hp 3 * Assn.free (hp + 3) (σ * 2 ^ n * 9) * Assn.free (hp + 3 + σ * 2 ^ n * 9) r by
    rw [htab, show 3 + σ * 2 ^ n * 9 + r = 3 + (σ * 2 ^ n * 9 + r) by wr_omega,
      free_split_add, free_split_add, ← mul_assoc])
  sep_apply (free_le_block hp 3)
  sep_apply (free_le_block (hp + 3) (σ * 2 ^ n * 9))
  sep_step from (2, X.1)
  sep_step -- pAcc
  sep_step -- pDel
  sep_step from ⟨σ, n, X⟩
  sep_step -- mem[pOut] := 3
  sep_step -- mem[pOut + 1] := 0
  sep_step -- mem[pOut + 2] := pAcc
  sep_step -- mem[pOut + 3] := pDel
  sep_step -- hp1
  sep_apply (list_four_eq pOut 3 0 hp (hp + 3)).symm
  sep_apply (show Assn.list (hp + 3) (deltaTableList (DTA.isSingleton σ n X)) =
      Assn.list (hp + (DTA.isSingleton σ n X).numStates) (deltaTableList (DTA.isSingleton σ n X)) from rfl)
  have hhp1_eq : hp + 3 + σ * 2 ^ n * 9 = hp + dtaTableWords σ n (DTA.isSingleton σ n X).numStates := by
    rw [Nat.add_assoc, ← htab]; rfl
  sep_step -- return hp1

wram_def dtaAllocChildRel (powP childP : ℕ) (pOut, sig, pow2n, dir, X, Y, hp) {
  pow2X := powP(2, X)
  pow2Y := powP(2, Y)
  pAcc := hp
  pDel := hp + 4
  _r := childP(pAcc, pDel, sig, pow2n, dir, pow2X, pow2Y)
  mem[pOut] := 4
  mem[pOut + 1] := 0
  mem[pOut + 2] := pAcc
  mem[pOut + 3] := pDel
  hp1 := pDel + sig * pow2n * 16
  return hp1
}

def dtaAllocChildRelSpec (ws : ℕ) : Spec (Σ σ n : ℕ, Bool × Fin n × Fin n × ℕ) where
  pre := fun ⟨σ, n, dir, X, Y, r⟩ args =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      ⌜args = [pOut, σ, 2 ^ n, if dir then 1 else 0, X.1, Y.1, hp] ∧
        hp + dtaTableWords σ n 4 + r + 2 ^ n + n + 64 < 2 ^ ws ∧ pOut + 4 < 2 ^ ws⌝ *
      Assn.block pOut 4 *
      Assn.free hp (dtaTableWords σ n 4 + r)
  post := fun ⟨σ, n, dir, X, Y, r⟩ args hp1 =>
    ⨆ (pOut : ℕ) (hp : ℕ),
      let A := DTA.childRel σ n dir X Y
      ⌜args = [pOut, σ, 2 ^ n, if dir then 1 else 0, X.1, Y.1, hp] ∧
        hp1 = hp + dtaTableWords σ n A.numStates⌝ *
      Assn.list pOut [A.numStates, A.init.1, hp, hp + A.numStates] *
      Assn.list hp (acceptTableList A) *
      Assn.list (hp + A.numStates) (deltaTableList A) *
      Assn.free hp1 r

private def cBuildChild (x : Σ σ n : ℕ, Bool × Fin n × Fin n) : ℕ :=
  200 * (x.1 * 2 ^ x.2.1 * 16) + 80

theorem dtaAllocChildRel_meets {ws : ℕ} {prog : Program} {f powP childP : ℕ}
    (hp_proc : prog.procs[f]? = some (dtaAllocChildRel powP childP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30))
    (hch : Meets ws prog childP ((dtaBuildChildRelSpec ws).withCost fun ⟨σ, n, _, _, _⟩ _ =>
      200 * (σ * 2 ^ n * 16) + 80)) :
    Meets ws prog f ((dtaAllocChildRelSpec ws).withCost fun ⟨σ, n, _, _, _, _⟩ _ =>
      80 * n + 200 * (σ * 2 ^ n * 16) + 240) := by
  change Meets ws prog childP ((dtaBuildChildRelSpec ws).withCost fun x _ => cBuildChild x) at hch
  sep_enter ⟨σ, n, dir, X, Y, r⟩ with hws hpO_ws
  have hcCh : cBuildChild ⟨σ, n, dir, X, Y⟩ = 200 * (σ * 2 ^ n * 16) + 80 := rfl
  sep_apply (block_four_pts pOut)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have h16_ws : 16 < 2 ^ ws := by wr_omega
  have htab : dtaTableWords σ n 4 = 4 + σ * 2 ^ n * 16 := by unfold dtaTableWords; ring
  have hX_lt : X.1 < n := X.2
  have hY_lt : Y.1 < n := Y.2
  have h2X_le : 2 ^ X.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2Y_le : 2 ^ Y.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  sep_apply (show Assn.free hp (dtaTableWords σ n 4 + r) =
      Assn.free hp 4 * Assn.free (hp + 4) (σ * 2 ^ n * 16) * Assn.free (hp + 4 + σ * 2 ^ n * 16) r by
    rw [htab, show 4 + σ * 2 ^ n * 16 + r = 4 + (σ * 2 ^ n * 16 + r) by wr_omega,
      free_split_add, free_split_add, ← mul_assoc])
  sep_apply (free_le_block hp 4)
  sep_apply (free_le_block (hp + 4) (σ * 2 ^ n * 16))
  sep_step from (2, X.1)
  sep_step from (2, Y.1)
  sep_step -- pAcc
  sep_step -- pDel
  sep_step from ⟨σ, n, dir, X, Y⟩
  sep_step -- mem[pOut] := 4
  sep_step -- mem[pOut + 1] := 0
  sep_step -- mem[pOut + 2] := pAcc
  sep_step -- mem[pOut + 3] := pDel
  sep_step -- hp1
  sep_apply (list_four_eq pOut 4 0 hp (hp + 4)).symm
  sep_apply (show Assn.list (hp + 4) (deltaTableList (DTA.childRel σ n dir X Y)) =
      Assn.list (hp + (DTA.childRel σ n dir X Y).numStates)
        (deltaTableList (DTA.childRel σ n dir X Y)) from rfl)
  have hhp1_eq : hp + 4 + σ * 2 ^ n * 16 = hp + dtaTableWords σ n (DTA.childRel σ n dir X Y).numStates := by
    rw [Nat.add_assoc, ← htab]; rfl
  sep_step -- return hp1

end WramDTAAlloc2

end MinorDecomp.Dyn
