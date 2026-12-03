module

public import MinorDecomp.Lean.TangleUnbrAlgoStep
public import MinorDecomp.Lean.TangleUnbrAlgoPrepareStarSpec
public import MinorDecomp.Lean.TangleUnbrAlgoInitLabels
public import MinorDecomp.Lean.TangleUnbrAlgoRefineMath
import MinorDecomp.Lean.ConnChip
import MinorDecomp.Lean.TangleUnbrAlgoStarResult
import MinorDecomp.Lean.TangleUnbrAlgoStarValid

/-!
# Chipping loop, runtime parameter computation, and Lemma 11.4 invariants

This file provides the core runtime and mathematical components of **Korhonen, Lemma 11.4**
(`lem:algfromunbrtotangunbr`, Section 11 of arXiv:2411.02658v1):

1. `connChipChoose` and `connChipCalcGeom`: compute at run time (with zero baked-in parameters)
   the exact seed-workspace parameters `(T, slotW, outLen, W, stride)` from `(s, kB, r)` in
   `O(kB + r)` steps.
2. `connChipLoop`: iterates `connChipLoopStep` until the pair queue is empty, terminating in
   `(C.budget st + 1) * (connChipLoopStepCost C + 25) + 25` steps (`connChipLoop_meets`).
3. `connChipLoop_post_lemma_11_4`: from `C.StaticOk w ∧ C.Inv w st' ∧ st'.Q = []`, proves all
   structural postconditions of Korhonen's Lemma 11.4 — every active internal torso of `st'.S` is
   `(kB + 1)`-tangle-unbreakable (by Lemma 11.1, `HGraph.isTangleUnbreakable_of_no_connChips`),
   every internal separation is doubly well-linked of order `≤ max kB r`, and `adhSize ≤ max kB r`.
4. `connChipInitState_inv`: establishes the initial loop invariant `C.Inv w st0` from the output
   of `connChipPrepareStar` + `connChipInitLabels` + `connChipEnqueueEdges`.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Runtime computation of `Nat.choose` and seed-workspace geometry -/

/-- Compute `Nat.choose n k` in `O(k)` steps via `c := (c * (n - i)) / (i + 1)`. -/
wram_def connChipChoose (n, k) {
  c := 1
  for i in 0 .. k {
    c := (c * (n - i)) / (i + 1)
  }
  return c
}

def connChipChooseSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, k) args =>
    ⌜args = [n, k] ∧ 2 * k ≤ n + 1 ∧ (n + 1) * Nat.choose n k < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (n, k) args r =>
    ⌜args = [n, k] ∧ r = Nat.choose n k⌝

private lemma choose_le_succ_of_two_mul_le {n i : ℕ} (h : 2 * (i + 1) ≤ n + 1) :
    Nat.choose n i ≤ Nat.choose n (i + 1) := by
  have hstep : Nat.choose n (i + 1) * (i + 1) = Nat.choose n i * (n - i) := by
    rw [Nat.choose_succ_right_eq, Nat.mul_comm]
  have hle : Nat.choose n i * (i + 1) ≤ Nat.choose n (i + 1) * (i + 1) := by
    rw [hstep]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  exact Nat.le_of_mul_le_mul_right hle (by wr_omega)

private lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n + 1) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by wr_omega) (by wr_omega)).trans (choose_le_succ_of_two_mul_le hb)

theorem connChipChoose_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipChoose) :
    Meets w prog f ((connChipChooseSpec w).withCost fun x _ => 30 * x.2 + 30) := by
  sep_enter ⟨n, k⟩ with hhalf hfit hw1
  sep_step
  sep_for (fun i (c : ℕ) => ⟨[n, k, c, i], i ≤ k ∧ c = Nat.choose n i, (k - i) * 20 + 10, []⟩)
    with c
  · have hstep : Nat.choose n (i + 1) * (i + 1) = Nat.choose n i * (n - i) := by
      rw [Nat.choose_succ_right_eq, Nat.mul_comm]
    have hci_le : Nat.choose n i ≤ Nat.choose n k :=
      choose_mono_le_half (by wr_omega) hhalf
    have hmul_lt : c * (n - i) < 2 ^ w := by
      rw [hinv_1]
      have h1 : Nat.choose n i * (n - i) ≤ (n + 1) * Nat.choose n k := by
        rw [Nat.mul_comm (n + 1)]
        exact Nat.mul_le_mul hci_le (by wr_omega)
      wr_omega
    have hdiv : (c * (n - i)) / (i + 1) = Nat.choose n (i + 1) := by
      rw [hinv_1, ← hstep, Nat.mul_div_cancel _ (by wr_omega)]
    have hk_le : k < 2 ^ w := by
      have hpos : 1 ≤ Nat.choose n k := Nat.choose_pos (by wr_omega)
      have h1 : n + 1 ≤ (n + 1) * Nat.choose n k := Nat.le_mul_of_pos_right _ hpos
      wr_omega
    have hni_le : n - i < 2 ^ w := by
      have hpos : 1 ≤ Nat.choose n k := Nat.choose_pos (by wr_omega)
      have h1 : n + 1 ≤ (n + 1) * Nat.choose n k := Nat.le_mul_of_pos_right _ hpos
      wr_omega
    sep_step
  · sep_run

/-- Compute `[T, slotW, outLen, W, stride]` at run time from `(s, kB, r)` and store them at
`outP[0..4]`. -/
wram_def connChipCalcGeom (powP chooseP : ℕ) (s, kB, r, outP) {
  T := powP(3, s + 1, r)
  slotW := (r + 1) * (2 * T + 1) + kB + 4
  pOut := powP(2, s + 2, kB + 2)
  outLen := pOut * (T + 1)
  c1 := chooseP(s + kB + 2, kB + 2)
  B := 2 * c1 - 1
  c2 := chooseP(s + kB + 3, kB + 2)
  B1 := 2 * c2 - 1
  Tr := T * r
  Trr := Tr * r
  W1 := 2 * T + (Tr + (kB + 1) + 4) + (3 * T + 3) + r * (3 * T + 1) + B * (T + 1)
  W2 := (s + 4) + (2 * Trr + 2) + (2 * Tr + 2) + (21 * Tr + 4 * Trr + 6)
  W3 := 3 * (T + Tr) + 1 + 4 * Tr + 10
  W := W1 + W2 + W3
  workLen := 24 * W * B1
  stride := 10 * slotW + outLen + workLen
  mem[outP] := T
  mem[outP + 1] := slotW
  mem[outP + 2] := outLen
  mem[outP + 3] := W
  mem[outP + 4] := stride
  return 0
}

def connChipCalcGeomSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (s, kB, r) args =>
    ⨆ (outP : ℕ) (g0 : ℕ) (g1 : ℕ) (g2 : ℕ) (g3 : ℕ) (g4 : ℕ),
    ⌜args = [s, kB, r, outP] ∧ kB + 1 ≤ s ∧
      (s + kB + 4) * connChipSeedStride s kB r + 2 < 2 ^ w ∧
      outP + 5 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
    (outP ↦ g0) * (outP + 1 ↦ g1) * (outP + 2 ↦ g2) * (outP + 3 ↦ g3) * (outP + 4 ↦ g4)
  post := fun (s, kB, r) args res => ⨆ (outP : ℕ),
    ⌜args = [s, kB, r, outP] ∧ res = 0⌝ *
    (outP ↦ 3 * (s + 1) ^ r) *
    (outP + 1 ↦ connChipSeedSlotWidth s kB r) *
    (outP + 2 ↦ connChipSeedOutLen s kB r) *
    (outP + 3 ↦ connChipSeedWorkW s kB r) *
    (outP + 4 ↦ connChipSeedStride s kB r)

set_option maxHeartbeats 800000 in
theorem connChipCalcGeom_meets {w : ℕ} {prog : Program} {f powP chooseP : ℕ}
    (hp : prog.procs[f]? = some (connChipCalcGeom powP chooseP))
    (hpow : Meets w prog powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hch : Meets w prog chooseP ((connChipChooseSpec w).withCost fun x _ => 30 * x.2 + 30)) :
    Meets w prog f ((connChipCalcGeomSpec w).withCost fun x _ =>
      20 * x.2.2 + 80 * x.2.1 + 550) := by
  sep_enter ⟨s, kB, r⟩ with hks hfit houtP hw24
  have hpos1 : 1 ≤ chipTreeMaxNodes (s + 1) (kB + 1) := by
    unfold chipTreeMaxNodes
    have hchp := Nat.choose_pos (show kB + 1 + 1 ≤ s + 1 + (kB + 1) + 1 by wr_omega)
    wr_omega
  have hposW : 10 ≤ connChipSeedWorkW s kB r := by
    unfold connChipSeedWorkW connChipWorkWidth; wr_omega
  have hStr_lt : connChipSeedStride s kB r < 2 ^ w := by
    have : connChipSeedStride s kB r ≤ (s + kB + 4) * connChipSeedStride s kB r :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hT_le : 3 * (s + 1) ^ r ≤ connChipSeedStride s kB r := by
    unfold connChipSeedStride connChipSeedSlotWidth
    have h1 : 3 * (s + 1) ^ r ≤ (r + 1) * (2 * (3 * (s + 1) ^ r) + 1) := by
      calc 3 * (s + 1) ^ r ≤ 1 * (2 * (3 * (s + 1) ^ r) + 1) := by wr_omega
        _ ≤ (r + 1) * (2 * (3 * (s + 1) ^ r) + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have hOut_le : connChipSeedOutLen s kB r ≤ connChipSeedStride s kB r := by
    unfold connChipSeedStride; wr_omega
  have hW_le : connChipSeedWorkW s kB r ≤ connChipSeedStride s kB r := by
    unfold connChipSeedStride connChipSeedWorkLen
    have : connChipSeedWorkW s kB r ≤ 24 * connChipSeedWorkW s kB r * chipTreeMaxNodes (s + 1) (kB + 1) := by
      wr_nlinarith only [hpos1]
    wr_omega
  have hB1_le : chipTreeMaxNodes (s + 1) (kB + 1) ≤ connChipSeedStride s kB r := by
    unfold connChipSeedStride connChipSeedWorkLen
    have : chipTreeMaxNodes (s + 1) (kB + 1) ≤
        24 * connChipSeedWorkW s kB r * chipTreeMaxNodes (s + 1) (kB + 1) := by
      wr_nlinarith only [hposW]
    wr_omega
  have hc2_le : Nat.choose (s + kB + 3) (kB + 2) ≤ chipTreeMaxNodes (s + 1) (kB + 1) := by
    unfold chipTreeMaxNodes
    have h1 : s + 1 + (kB + 1) + 1 = s + kB + 3 := by wr_omega
    have h2 : kB + 1 + 1 = kB + 2 := by wr_omega
    rw [h1, h2]
    have hp := Nat.choose_pos (show kB + 2 ≤ s + kB + 3 by wr_omega)
    wr_omega
  have hc1_le : Nat.choose (s + kB + 2) (kB + 2) ≤ Nat.choose (s + kB + 3) (kB + 2) := by
    have hpas : Nat.choose ((s + kB + 2) + 1) ((kB + 1) + 1) =
        Nat.choose (s + kB + 2) (kB + 1) + Nat.choose (s + kB + 2) (kB + 2) :=
      Nat.choose_succ_succ (s + kB + 2) (kB + 1)
    have h1 : (s + kB + 2) + 1 = s + kB + 3 := by wr_omega
    have h2 : (kB + 1) + 1 = kB + 2 := by wr_omega
    rw [h1, h2] at hpas
    wr_omega
  have hch1_fit : (s + kB + 2 + 1) * Nat.choose (s + kB + 2) (kB + 2) < 2 ^ w := by
    have h1 : (s + kB + 2 + 1) * Nat.choose (s + kB + 2) (kB + 2) ≤
        (s + kB + 4) * connChipSeedStride s kB r :=
      Nat.mul_le_mul (by wr_omega) (hc1_le.trans (hc2_le.trans hB1_le))
    wr_omega
  have hch2_fit : (s + kB + 3 + 1) * Nat.choose (s + kB + 3) (kB + 2) < 2 ^ w := by
    have h1 : (s + kB + 3 + 1) * Nat.choose (s + kB + 3) (kB + 2) ≤
        (s + kB + 4) * connChipSeedStride s kB r :=
      Nat.mul_le_mul (by wr_omega) (hc2_le.trans hB1_le)
    wr_omega
  have hpOut_le : 2 * (s + 2) ^ (kB + 2) ≤ connChipSeedOutLen s kB r := by
    unfold connChipSeedOutLen
    exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hslotW_le : connChipSeedSlotWidth s kB r ≤ connChipSeedStride s kB r := by
    unfold connChipSeedStride; wr_omega
  have hB_eq : 2 * Nat.choose (s + kB + 2) (kB + 2) - 1 = chipTreeMaxNodes s (kB + 1) := by
    unfold chipTreeMaxNodes
    have h1 : s + (kB + 1) + 1 = s + kB + 2 := by wr_omega
    have h2 : kB + 1 + 1 = kB + 2 := by wr_omega
    rw [h1, h2]
  have hB1_eq : 2 * Nat.choose (s + kB + 3) (kB + 2) - 1 = chipTreeMaxNodes (s + 1) (kB + 1) := by
    unfold chipTreeMaxNodes
    have h1 : s + 1 + (kB + 1) + 1 = s + kB + 3 := by wr_omega
    have h2 : kB + 1 + 1 = kB + 2 := by wr_omega
    rw [h1, h2]
  have hTrr_le : 3 * (s + 1) ^ r * r * r ≤ connChipSeedWorkW s kB r := by
    unfold connChipSeedWorkW connChipWorkWidth
    have : 3 * (s + 1) ^ r * r * r ≤ 2 * (3 * (s + 1) ^ r) * r * r := by
      rw [show 2 * (3 * (s + 1) ^ r) * r * r = 2 * (3 * (s + 1) ^ r * r * r) by ring]; wr_omega
    wr_omega
  have hTr_le : 3 * (s + 1) ^ r * r ≤ connChipSeedWorkW s kB r := by
    unfold connChipSeedWorkW connChipWorkWidth; wr_omega
  have hposStr : 1 ≤ connChipSeedStride s kB r := by wr_omega
  have hsk_lt : s + kB + 4 < 2 ^ w := by
    have h1 : s + kB + 4 ≤ (s + kB + 4) * connChipSeedStride s kB r :=
      Nat.le_mul_of_pos_right _ hposStr
    wr_omega
  have hs1_lt : s + 1 < 2 ^ w := by wr_omega
  have hs2_lt : s + 2 < 2 ^ w := by wr_omega
  have hk2_lt : kB + 2 < 2 ^ w := by wr_omega
  have hsk2_lt : s + kB + 2 < 2 ^ w := by wr_omega
  have hsk3_lt : s + kB + 3 < 2 ^ w := by wr_omega
  have hr1_lt : r + 1 < 2 ^ w := by
    have h1 : r + 1 ≤ connChipSeedSlotWidth s kB r := by
      unfold connChipSeedSlotWidth
      have : r + 1 ≤ (r + 1) * (2 * (3 * (s + 1) ^ r) + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
      wr_omega
    wr_omega
  have h2c1_lt : 2 * Nat.choose (s + kB + 2) (kB + 2) < 2 ^ w := by
    have h1 : 2 * Nat.choose (s + kB + 2) (kB + 2) ≤ (s + kB + 2 + 1) * Nat.choose (s + kB + 2) (kB + 2) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have h2c2_lt : 2 * Nat.choose (s + kB + 3) (kB + 2) < 2 ^ w := by
    have h1 : 2 * Nat.choose (s + kB + 3) (kB + 2) ≤ (s + kB + 3 + 1) * Nat.choose (s + kB + 3) (kB + 2) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have h24W_lt : 24 * connChipSeedWorkW s kB r < 2 ^ w := by
    have h1 : 24 * connChipSeedWorkW s kB r ≤ connChipSeedWorkLen s kB r := by
      unfold connChipSeedWorkLen
      exact Nat.le_mul_of_pos_right _ hpos1
    unfold connChipSeedStride at hStr_lt; wr_omega
  sep_step from (3, s + 1, r) with hT_eq
  wr_set T0 := 3 * (s + 1) ^ r
  have hT_v : T = T0 := hT_eq
  subst hT_v
  have hslotW_def : (r + 1) * (2 * T0 + 1) + kB + 4 = connChipSeedSlotWidth s kB r := rfl
  sep_step
  have hslotW_v : slotW = connChipSeedSlotWidth s kB r := by rw [hslotW, hslotW_def]
  subst hslotW_v
  sep_step from (2, s + 2, kB + 2) with hpOut_eq
  subst hpOut_eq
  have houtLen_def : 2 * (s + 2) ^ (kB + 2) * (T0 + 1) = connChipSeedOutLen s kB r := rfl
  sep_step
  have houtLen_v : outLen = connChipSeedOutLen s kB r := by rw [houtLen, houtLen_def]
  subst houtLen_v
  sep_step from (s + kB + 2, kB + 2) with hc1_eq
  subst hc1_eq
  sep_step
  have hB_v : B = chipTreeMaxNodes s (kB + 1) := by rw [hB, hB_eq]
  subst hB_v
  sep_step from (s + kB + 3, kB + 2) with hc2_eq
  subst hc2_eq
  sep_step
  have hB1_v : B1 = chipTreeMaxNodes (s + 1) (kB + 1) := by rw [hB1, hB1_eq]
  subst hB1_v
  sep_step
  sep_step
  have hW_sum :
      (2 * T0 + (T0 * r + (kB + 1) + 4) + (3 * T0 + 3) + r * (3 * T0 + 1) +
        chipTreeMaxNodes s (kB + 1) * (T0 + 1)) +
      ((s + 4) + (2 * (T0 * r * r) + 2) + (2 * (T0 * r) + 2) +
        (21 * (T0 * r) + 4 * (T0 * r * r) + 6)) +
      (3 * (T0 + T0 * r) + 1 + 4 * (T0 * r) + 10) =
      connChipSeedWorkW s kB r := by
    unfold connChipSeedWorkW connChipWorkWidth; dsimp only [T0]; ring
  have hW1_lt : 2 * T0 + (T0 * r + (kB + 1) + 4) + (3 * T0 + 3) + r * (3 * T0 + 1) +
      chipTreeMaxNodes s (kB + 1) * (T0 + 1) < 2 ^ w := by wr_omega
  have hW2_lt : (s + 4) + (2 * (T0 * r * r) + 2) + (2 * (T0 * r) + 2) +
      (21 * (T0 * r) + 4 * (T0 * r * r) + 6) < 2 ^ w := by wr_omega
  have hW3_lt : 3 * (T0 + T0 * r) + 1 + 4 * (T0 * r) + 10 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  have hW_val : W = connChipSeedWorkW s kB r := by rw [hW, hW1, hW2, hW3, hTrr, hW_sum]
  subst hW_val
  have hwork_lt : 24 * connChipSeedWorkW s kB r * chipTreeMaxNodes (s + 1) (kB + 1) < 2 ^ w := by
    change connChipSeedWorkLen s kB r < 2 ^ w; unfold connChipSeedStride at hStr_lt; wr_omega
  sep_step
  have hwl_val : workLen = connChipSeedWorkLen s kB r := hworkLen
  subst hwl_val
  have hstr_eq : 10 * connChipSeedSlotWidth s kB r + connChipSeedOutLen s kB r +
      connChipSeedWorkLen s kB r = connChipSeedStride s kB r := rfl
  sep_step
  have hstr_v : stride = connChipSeedStride s kB r := by rw [hstride, hstr_eq]
  subst hstr_v
  clear hpos1 hposW hT_le hOut_le hW_le hB1_le hc2_le hc1_le hch1_fit hch2_fit hpOut_le
    hslotW_le hB_eq hB1_eq hTrr_le hTr_le hW_sum hW1_lt hW2_lt hW3_lt hwork_lt hstr_eq
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_run

/-! ## Chipping loop `connChipLoop` -/

/-- Run `connChipLoopStep` repeatedly until the pair queue is empty. -/
wram_def connChipLoop (stepP : ℕ) (cfgP, stateP) {
  go := 1
  while go == 1 {
    go := stepP(cfgP, stateP)
  }
  return 0
}

/-- Total step cost of `connChipLoop`. -/
def connChipLoopCost (C : ConnChipCfg) (st : ConnChipLoopState) : ℕ :=
  (C.budget st + 1) * (connChipLoopStepCost C + 25) + 25

/-- Specification of the chipping loop of Korhonen's Lemma 11.4. -/
def connChipLoopSpec (w : ℕ) : Spec (ConnChipCfg × ConnChipLoopState) where
  pre := fun (C, st) args =>
    ⌜args = [C.cfgP, C.stateP] ∧ C.StaticOk w ∧ C.Inv w st⌝ * C.stateAssn st
  post := fun (C, _st) args r =>
    ⨆ (st' : ConnChipLoopState),
      ⌜args = [C.cfgP, C.stateP] ∧ r = 0 ∧ C.Inv w st' ∧ st'.Q = []⌝ * C.stateAssn st'

private lemma loop_pure_eq_one {p : Prop} (h : p) : (⌜p⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

theorem connChipLoop_meets {w : ℕ} {prog : Program} {f stepP : ℕ}
    (hp : prog.procs[f]? = some (connChipLoop stepP))
    (hstep : Meets w prog stepP ((connChipLoopStepSpec w).withCost fun x _ =>
      connChipLoopStepCost x.1)) :
    Meets w prog f ((connChipLoopSpec w).withCost fun x _ => connChipLoopCost x.1 x.2) := by
  sep_enter ⟨C, st⟩ with hS hI
  have hw1 : 1 < 2 ^ w := by have := hS.h17; wr_omega
  sep_step
  sep_while (fun (g : ℕ × ConnChipLoopState) =>
    (⟨[C.cfgP, C.stateP, g.1],
      (g.1 = 0 ∨ g.1 = 1) ∧ C.Inv w g.2 ∧ (g.1 = 0 → g.2.Q = []),
      g.1 * ((C.budget g.2 + 1) * (connChipLoopStepCost C + 25)) + 15,
      [C.stateAssn g.2]⟩ : SInv))
    (fun (g : ℕ × ConnChipLoopState) => g.1 * (C.budget g.2 + 1))
    from (1, st)
    with ⟨go, stCur⟩
  · -- Loop body: `go = 1`.
    have hgo1 : go = 1 := by wr_omega
    subst hgo1
    sep_step from (C, stCur)
    · have hcred :
          ((go : ℤ) * (((C.budget st' : ℤ) + 1) * ((connChipLoopStepCost C : ℤ) + 25)) + 15) ≤
            (1 : ℤ) * (((C.budget stCur : ℤ) + 1) * ((connChipLoopStepCost C : ℤ) + 25)) + 15 - 4 -
              (connChipLoopStepCost C : ℤ) - 3 := by
        rcases h with rfl | rfl
        · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
          have : (0 : ℤ) ≤ ↑(C.budget stCur) := Int.natCast_nonneg _
          wr_nlinarith only [this]
        · have hlt : (C.budget st' : ℤ) + 1 ≤ (C.budget stCur : ℤ) := by
            have := h_3 rfl; wr_omega
          have hcs : (0 : ℤ) ≤ ↑(connChipLoopStepCost C) := Int.natCast_nonneg _
          simp only [Nat.cast_one, one_mul]
          wr_nlinarith only [hlt, hcs]
      push_cast; wr_linarith only [hcred]
    · rcases h with rfl | rfl
      · simp
      · have := h_3 rfl; simp only [Nat.one_mul]; wr_omega
    · exact fun hz => (h_2 hz).1
  · -- Loop exit: `go ≠ 1`, so `go = 0` and `stCur.Q = []`.
    have hgo0 : go = 0 := by wr_omega
    subst hgo0
    have hQempty : stCur.Q = [] := hinv_2 rfl
    refine SE.ret (EvalsTo.const (show 0 < 2 ^ w by wr_omega)) rfl rfl ?_
    dsimp only [Spec.withCost, connChipLoopSpec, Expr.size, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of stCur le_rfl) le_rfl)
    rw [loop_pure_eq_one ⟨rfl, rfl, hinv_1, hQempty⟩, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one, Nat.cast_zero, zero_mul, zero_add]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  · -- Initial invariant credits/pure check.
    unfold connChipLoopCost; push_cast; wr_omega

/-! ## Structural postconditions of Korhonen, Lemma 11.4 -/

/-- When `connChipLoop` terminates with `st'.Q = []`, every active internal torso of `st'.S` is
`(C.kB + 1)`-tangle-unbreakable, every internal separation is doubly well-linked of order
`≤ max C.kB C.r`, and `adhSize ≤ max C.kB C.r`. -/
theorem connChipLoop_post_lemma_11_4 {C : ConnChipCfg} {w : ℕ} {st' : ConnChipLoopState}
    (hI : C.Inv w st') (hQ : st'.Q = []) (hrank : C.G0.rank ≤ C.r) :
    (∀ x : st'.S.ActiveNode, 2 ≤ st'.S.activeTree.degree x →
      (hI.hVA.1.toSBD.torso x).IsTangleUnbreakable (C.kB + 1)) ∧
    st'.S.AllIntSepDWL C.G0 hI.hVA.1 (max C.kB C.r) ∧
    hI.hVA.1.toSBD.adhSize ≤ max C.kB C.r := by
  classical
  have hV := hI.hVA.1
  refine ⟨?_, hI.hDWL, ?_⟩
  · -- Every active internal torso is `(C.kB + 1)`-tangle-unbreakable by Lemma 11.1!
    intro x hx
    have hx_lt : x.1 < st'.S.nodeNext := hV.active_lt x.1 x.2.1 x.2.2
    have hx_int : st'.S.nIsLeaf.getD x.1 0 = 0 := by
      have hne1 : st'.S.nIsLeaf.getD x.1 0 ≠ 1 := fun h => by
        have := (hV.leaf_flag x).1.mp h; wr_omega
      rcases (hV.leaf_flag x).2 with h | h <;> wr_omega
    have hOk := hI.hLocals x.1 hx_lt x.2.2 hx_int
    have hBridge := connChipLocal_torsoHGraph_bridge (s := C.s) (k := C.kB + 1) hV x.2.1 x.2.2
      hx_int hOk.hEdges hOk.hEdgeInj hOk.hVM hOk.hInc
    have hNoChip : ∀ D : Finset ℕ, ¬ (st'.locals x.1).S.toHGraph.IsConnChip C.s (C.kB + 1) D := by
      intro D hD
      have hDt : (st'.S.torsoHGraph x.1).IsConnChip C.s (C.kB + 1)
          (D.image fun e => (st'.locals x.1).F.getD e 0) := by
        have hsub : D.image (fun e => (st'.locals x.1).F.getD e 0) ⊆ (st'.S.torsoHGraph x.1).edges := by
          change D.image _ ⊆ st'.S.torsoEdgeSet x.1
          rw [← hOk.hEdges]; exact Finset.image_subset_image hD.1
        rw [hBridge.2.1 _ hsub, ← hBridge.1 D hD.1]
        exact hD
      obtain ⟨e, _, hmem⟩ := hI.hQ x.1 hx_lt x.2.2 hx_int _ hDt
      rw [hQ] at hmem
      exact (List.not_mem_nil hmem).elim
    have hLocTU : (st'.locals x.1).S.toHGraph.IsTangleUnbreakable (C.kB + 1) :=
      HGraph.isTangleUnbreakable_of_no_connChips hOk.hUnbr hNoChip
    -- Transfer `IsTangleUnbreakable (C.kB + 1)` from `(st'.locals x.1).S.toHGraph` to `hV.toSBD.torso x`!
    let f : ℕ → st'.S.ActiveNode := arenaEdgeNbr hV x hx
    let em : ℕ → st'.S.ActiveNode := fun e => f ((st'.locals x.1).F.getD e 0)
    have hEf : (st'.S.torsoHGraph x.1).edges.image f = (hV.toSBD.torso x).edges :=
      arenaEdgeNbr_image_all hV hx
    have hInjf : Set.InjOn f (st'.S.torsoHGraph x.1).edges := arenaEdgeNbr_injOn hV hx
    have hEm : (st'.locals x.1).S.toHGraph.edges.image em = (hV.toSBD.torso x).edges := by
      change (st'.locals x.1).S.toHGraph.edges.image (f ∘ fun e => (st'.locals x.1).F.getD e 0) = _
      rw [← Finset.image_image, hOk.hEdges]
      exact hEf
    have hInjEm : Set.InjOn em (st'.locals x.1).S.toHGraph.edges := by
      intro a ha b hb hab
      have ha' : (st'.locals x.1).F.getD a 0 ∈ (st'.S.torsoHGraph x.1).edges := by
        change _ ∈ st'.S.torsoEdgeSet x.1
        rw [← hOk.hEdges]; exact Finset.mem_image_of_mem _ ha
      have hb' : (st'.locals x.1).F.getD b 0 ∈ (st'.S.torsoHGraph x.1).edges := by
        change _ ∈ st'.S.torsoEdgeSet x.1
        rw [← hOk.hEdges]; exact Finset.mem_image_of_mem _ hb
      exact hOk.hEdgeInj ha hb (hInjf ha' hb' hab)
    have hIncEm : ∀ e ∈ (st'.locals x.1).S.toHGraph.edges,
        ((st'.locals x.1).S.toHGraph.inc e).image (st'.locals x.1).vm =
          (hV.toSBD.torso x).inc (em e) := by
      intro e he
      rw [hOk.hInc e he]
      have he' : (st'.locals x.1).F.getD e 0 ∈ st'.S.torsoEdgeSet x.1 := by
        rw [← hOk.hEdges]; exact Finset.mem_image_of_mem _ he
      exact arena_inc_image_eq_adh hI.hVA hx he'
    exact connChipCopy_isTangleUnbreakable hEm hInjEm hOk.hVM hIncEm hLocTU
  · -- `adhSize ≤ max C.kB C.r`: internal edges by `hI.hDWL`, leaf edges by `C.G0.rank ≤ C.r`.
    unfold SuperbranchDecomp.adhSize
    apply Finset.sup_le
    rintro ⟨x, y⟩ _
    dsimp only
    split_ifs with hadj
    · have hadj' : st'.S.activeTree.Adj x y := hadj
      by_cases hx : 2 ≤ st'.S.activeTree.degree x
      · by_cases hy : 2 ≤ st'.S.activeTree.degree y
        · exact (hI.hDWL x y hadj' hx hy).1
        · have hy1 : hV.toSBD.tree.degree y ≤ 1 := by
            convert (show st'.S.activeTree.degree y ≤ 1 by wr_omega) using 1
            exact congrArg (@SimpleGraph.degree st'.S.ActiveNode st'.S.activeTree y) (Subsingleton.elim _ _)
          have hadh_sym : hV.toSBD.adh x y = hV.toSBD.adh y x := hV.toSBD.adh_symm hadj'.symm
          rw [hadh_sym, SuperbranchDecomp.adh, hV.toSBD.edgeSide_leaf hy1 hadj'.symm]
          have he : hV.toSBD.leafVal y hy1 ∈ C.G0.edges := hV.toSBD.leafVal_mem y hy1
          calc (C.G0.bd {hV.toSBD.leafVal y hy1}).card
              ≤ (C.G0.inc (hV.toSBD.leafVal y hy1)).card :=
                Finset.card_le_card (C.G0.bd_singleton_subset _)
            _ ≤ C.G0.rank := Finset.le_sup (f := fun e => (C.G0.inc e).card) he
            _ ≤ C.r := hrank
            _ ≤ max C.kB C.r := le_max_right _ _
      · have hx1 : hV.toSBD.tree.degree x ≤ 1 := by
          convert (show st'.S.activeTree.degree x ≤ 1 by wr_omega) using 1
          exact congrArg (@SimpleGraph.degree st'.S.ActiveNode st'.S.activeTree x) (Subsingleton.elim _ _)
        rw [SuperbranchDecomp.adh, hV.toSBD.edgeSide_leaf hx1 hadj']
        have he : hV.toSBD.leafVal x hx1 ∈ C.G0.edges := hV.toSBD.leafVal_mem x hx1
        calc (C.G0.bd {hV.toSBD.leafVal x hx1}).card
            ≤ (C.G0.inc (hV.toSBD.leafVal x hx1)).card :=
              Finset.card_le_card (C.G0.bd_singleton_subset _)
          _ ≤ C.G0.rank := Finset.le_sup (f := fun e => (C.G0.inc e).card) he
          _ ≤ C.r := hrank
          _ ≤ max C.kB C.r := le_max_right _ _
    · exact Nat.zero_le _

/-! ## Initial loop invariant for the star built by `connChipPrepareStar` -/

/-- Helper: in any valid `HGState`, every vertex's degree is at most `S.numEdges`. -/
lemma hgState_vDeg_le_numEdges {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    S.vDeg.getD v 0 ≤ S.numEdges := by
  have hvD := (hV.vDLL v hv).2.1
  have hnodup : ((S.vSlots v).map fun s => S.incE.getD s 0).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_lt : i < (S.vSlots v).length := by simpa using i.2
    have hj_lt : j < (S.vSlots v).length := by simpa using j.2
    simp only [List.getElem_map] at hij
    let si := (S.vSlots v)[i]'hi_lt
    let sj := (S.vSlots v)[j]'hj_lt
    have hsi_mem : si ∈ S.vSlots v := List.getElem_mem hi_lt
    have hsj_mem : sj ∈ S.vSlots v := List.getElem_mem hj_lt
    have hsi_v := (hV.vDLL v hv).2.2 si hsi_mem
    have hsj_v := (hV.vDLL v hv).2.2 sj hsj_mem
    have hsi_b := (hV.vDLL v hv).1.bounds si hsi_mem
    have hsj_b := (hV.vDLL v hv).1.bounds sj hsj_mem
    have hsi_e := (hV.duality si hsi_b.1 hsi_b.2).mp (hsi_v.1.symm ▸ hsi_mem)
    have hsj_e := (hV.duality sj hsj_b.1 hsj_b.2).mp (hsj_v.1.symm ▸ hsj_mem)
    have he_lt : S.incE.getD si 0 < S.capE := by
      by_contra hge
      have := hV.eActive_ge (S.incE.getD si 0) (by have := hV.edgeNext_le; wr_omega)
      wr_omega
    have hnd_e := ((hV.eSLL _ he_lt).1 hsi_e.2).2.2.1
    have hsj_e' : sj ∈ S.eSlots (S.incE.getD si 0) := hij ▸ hsj_e.1
    obtain ⟨pi, hpi, hsi_eq⟩ := List.getElem_of_mem hsi_e.1
    obtain ⟨pj, hpj, hsj_eq⟩ := List.getElem_of_mem hsj_e'
    have hv_eq : (S.eSlots (S.incE.getD si 0))[pi] = (S.eSlots (S.incE.getD si 0))[pj] := by
      have hmap_eq : ((S.eSlots (S.incE.getD si 0)).map fun s => S.incV.getD s 0)[pi]'(by simpa using hpi) =
          ((S.eSlots (S.incE.getD si 0)).map fun s => S.incV.getD s 0)[pj]'(by simpa using hpj) := by
        simp only [List.getElem_map, hsi_eq, hsj_eq, hsi_v.1, hsj_v.1]
      have hp_eq := (List.Nodup.getElem_inj_iff hnd_e).mp hmap_eq
      congr 1
    have hsisj : si = sj := hsi_eq.symm.trans (hv_eq.trans hsj_eq)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hV.vDLL v hv).1.nodup).mp hsisj)
  have hsub : ((S.vSlots v).map fun s => S.incE.getD s 0).toFinset ⊆ S.toHGraph.edges := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hsv := (hV.vDLL v hv).2.2 s hs
    have hlt : S.incE.getD s 0 < S.edgeNext := by
      by_contra hge
      have h0 := hV.eActive_ge (S.incE.getD s 0) (by wr_omega)
      wr_omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hsv.2⟩
  rw [← hvD, ← List.length_map (f := fun s => S.incE.getD s 0),
    ← List.toFinset_card_of_nodup hnodup, hV.numEdges_eq]
  exact Finset.card_le_card hsub

/-- For an active internal node `t` of a valid SBD `S_src`, every edge `e < m` of its torso copy
`copy` has `copy.toHGraph.bd {e} = copy.toHGraph.inc e` (since every vertex of a torso has degree
at least 2). -/
lemma connChipCopy_bd_singleton_eq_inc {G : HGraph ℕ ℕ} {S_src : SBDState}
    (hVA_src : S_src.ValidAdh G) {tN : S_src.ActiveNode} (ht_deg : 2 ≤ S_src.activeTree.degree tN)
    {copy : HGState} {edgeLabels vertexLabels : List ℕ} {m : ℕ}
    (hLabelsLen : edgeLabels.length = m)
    (hLabelsSet : edgeLabels.toFinset = (S_src.torsoHGraph tN.1).edges)
    (hLabelsNd : edgeLabels.Nodup)
    (hCopyEdges : copy.toHGraph.edges = Finset.range m)
    (hVInj : Set.InjOn (fun v => vertexLabels.getD v 0) copy.toHGraph.verts)
    (hInc : ∀ e < m, (copy.toHGraph.inc e).image (fun v => vertexLabels.getD v 0) =
      (S_src.torsoHGraph tN.1).inc (edgeLabels.getD e 0))
    {e : ℕ} (he : e < m) :
    copy.toHGraph.bd {e} = copy.toHGraph.inc e := by
  classical
  have hV_src := hVA_src.1
  let f : ℕ → S_src.ActiveNode := arenaEdgeNbr hV_src tN ht_deg
  let em : ℕ → S_src.ActiveNode := fun i => f (edgeLabels.getD i 0)
  let vm : ℕ → ℕ := fun v => S_src.vGlob.getD (vertexLabels.getD v 0) 0
  have hEm : copy.toHGraph.edges.image em = (hV_src.toSBD.torso tN).edges := by
    have h1 : copy.toHGraph.edges.image (fun i => edgeLabels.getD i 0) =
        (S_src.torsoHGraph tN.1).edges := by
      rw [← hLabelsSet, hCopyEdges]
      ext a; simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact List.getElem_mem _
      · intro ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        exact ⟨i, by wr_omega, List.getD_eq_getElem _ _ hi⟩
    change copy.toHGraph.edges.image (f ∘ fun i => edgeLabels.getD i 0) = _
    rw [← Finset.image_image, h1]
    exact arenaEdgeNbr_image_all hV_src ht_deg
  have hInjEm : Set.InjOn em copy.toHGraph.edges := by
    intro a ha b hb hab
    rw [Finset.mem_coe, hCopyEdges, Finset.mem_range] at ha hb
    have ha' : edgeLabels.getD a 0 ∈ (S_src.torsoHGraph tN.1).edges := by
      rw [← hLabelsSet, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    have hb' : edgeLabels.getD b 0 ∈ (S_src.torsoHGraph tN.1).edges := by
      rw [← hLabelsSet, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    have hlab := arenaEdgeNbr_injOn hV_src ht_deg ha' hb' hab
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hlab
    exact (List.Nodup.getElem_inj_iff hLabelsNd).mp hlab
  have hV_sub_torso : ∀ v ∈ copy.toHGraph.verts, vertexLabels.getD v 0 ∈ (S_src.torsoHGraph tN.1).verts := by
    intro v hv
    obtain ⟨i, hiE, hvi⟩ := Finset.mem_biUnion.mp hv
    have hi : i < m := Finset.mem_range.mp (hCopyEdges ▸ hiE)
    have hmem : vertexLabels.getD v 0 ∈ (S_src.torsoHGraph tN.1).inc (edgeLabels.getD i 0) :=
      hInc i hi ▸ Finset.mem_image_of_mem _ hvi
    have hiT : edgeLabels.getD i 0 ∈ (S_src.torsoHGraph tN.1).edges := by
      rw [← hLabelsSet, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    exact Finset.mem_biUnion.mpr ⟨edgeLabels.getD i 0, hiT, hmem⟩
  have hInjVm : Set.InjOn vm copy.toHGraph.verts := by
    have ht_int : S_src.nIsLeaf.getD tN.1 0 = 0 := by
      have hne1 : S_src.nIsLeaf.getD tN.1 0 ≠ 1 := fun h => by
        have := (hV_src.leaf_flag tN).1.mp h; wr_omega
      rcases (hV_src.leaf_flag tN).2 with h | h <;> wr_omega
    have hvGlobInj := hV_src.vGlob_injOn_torsoHGraph tN.2.1 tN.2.2 ht_int
    intro a ha b hb hab
    exact hVInj ha hb (hvGlobInj (hV_sub_torso a ha) (hV_sub_torso b hb) hab)
  have hIncVm : ∀ i ∈ copy.toHGraph.edges,
      (copy.toHGraph.inc i).image vm = (hV_src.toSBD.torso tN).inc (em i) := by
    intro i hiE
    have hi : i < m := Finset.mem_range.mp (hCopyEdges ▸ hiE)
    have hiT : edgeLabels.getD i 0 ∈ S_src.torsoEdgeSet tN.1 := by
      change edgeLabels.getD i 0 ∈ (S_src.torsoHGraph tN.1).edges
      rw [← hLabelsSet, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem _
    calc (copy.toHGraph.inc i).image vm
        = ((copy.toHGraph.inc i).image (fun v => vertexLabels.getD v 0)).image
            (fun v => S_src.vGlob.getD v 0) := by rw [Finset.image_image]; rfl
      _ = ((S_src.torsoHGraph tN.1).inc (edgeLabels.getD i 0)).image
            (fun v => S_src.vGlob.getD v 0) := by rw [hInc i hi]
      _ = (S_src.hg.toHGraph.inc (edgeLabels.getD i 0)).image
            (fun v => S_src.vGlob.getD v 0) := by rw [SBDState.torsoHGraph_inc_of_mem hiT]
      _ = (hV_src.toSBD.torso tN).inc (em i) := arena_inc_image_eq_adh hVA_src ht_deg hiT
  apply Finset.Subset.antisymm (copy.toHGraph.bd_singleton_subset e)
  intro v hv
  have heE : e ∈ copy.toHGraph.edges := hCopyEdges ▸ Finset.mem_range.mpr he
  have hsubE : ({e} : Finset ℕ) ⊆ copy.toHGraph.edges := Finset.singleton_subset_iff.mpr heE
  have hem_mem : em e ∈ (hV_src.toSBD.torso tN).edges := hEm ▸ Finset.mem_image_of_mem em heE
  have hem_adj : hV_src.toSBD.tree.Adj tN (em e) := hV_src.toSBD.mem_nbr.mp hem_mem
  have hvm_in_bd : vm v ∈ (copy.toHGraph.bd {e}).image vm := by
    rw [← connChipCopy_bd_image hEm hInjEm hInjVm hIncVm hsubE, Finset.image_singleton]
    have hdeg_sbd : 2 ≤ hV_src.toSBD.tree.degree tN := by
      convert ht_deg using 1
      exact congrArg (@SimpleGraph.degree S_src.ActiveNode S_src.activeTree tN) (Subsingleton.elim _ _)
    have hbd_eq : (hV_src.toSBD.torso tN).bd {em e} = (hV_src.toSBD.torso tN).inc (em e) :=
      torso_bd_singleton_eq_inc hV_src.toSBD (t := tN) (u := em e) hdeg_sbd hem_adj
    have hmem_inc : vm v ∈ (hV_src.toSBD.torso tN).inc (em e) :=
      hIncVm e heE ▸ Finset.mem_image_of_mem vm hv
    exact hbd_eq.symm ▸ hmem_inc
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvm_in_bd
  have huV : u ∈ copy.toHGraph.verts := copy.toHGraph.bd_subset_verts {e} hu
  have hvV : v ∈ copy.toHGraph.verts := copy.toHGraph.inc_subset_verts heE hv
  have heq : u = v := hInjVm huV hvV huv
  rwa [← heq]

set_option maxHeartbeats 400000 in
/-- Initial loop invariant `C.Inv w st0` for the star built by `connChipPrepareStar` +
`connChipInitLabels` + `connChipEnqueueEdges`. -/
theorem connChipInitState_inv {G : HGraph ℕ ℕ} {S_src : SBDState} {w : ℕ}
    (hVA_src : S_src.ValidAdh G) {tN : S_src.ActiveNode} (ht_deg : 2 ≤ S_src.activeTree.degree tN)
    {C : ConnChipCfg} {x : ConnChipPrepareStarIn}
    {copy : HGState} {vs bd : List ℕ} {n dstH starH : ℕ} {q : ConnChipStarLoopState}
    {st0 : ConnChipLoopState}
    (hG0_eq : C.G0 = S_src.torsoHGraph tN.1)
    (hM_eq : C.m = x.prep.init.C.length)
    (hS_eq : st0.S = (x.starInput copy vs bd n dstH starH).result q)
    (hVA0 : st0.S.ValidAdh C.G0)
    (hStarData : connChipStarSemanticData C.G0 (x.starInput copy vs bd n dstH starH))
    (hLoopInv : ConnChipStarLoopInv (x.starInput copy vs bd n dstH starH).prepared q)
    (hqi : q.i = C.m)
    (hCopyV : copy.Valid)
    (hCopyUnbr : copy.toHGraph.IsUnbreakable C.s (C.kB + 1))
    (hCopyRank : copy.toHGraph.rank ≤ C.r)
    (hCopyCapE : copy.capE = 2 * (C.m + 1))
    (hCopyCapI : copy.capI = 1 + 2 * C.r * (C.m + 1))
    (hCopyEdgeNext : copy.edgeNext = C.m + 1)
    (hCopyIncNext : copy.incNext ≤ 1 + C.r * (C.m + 1))
    (hCopyAddrs : (mkHGLayout dstH copy.capV copy.capE copy.capI).FullAddrs w copy)
    (hQ0 : st0.Q = (List.range C.m).map fun e => (0, e))
    (hqHd0 : st0.qHd = 0)
    (hSp0 : st0.splitsDone = 0)
    (hDesc0 : st0.descTable = (List.replicate x.capN 0).set 0 dstH)
    (hFwdTab0 : st0.fwdTable = (List.replicate x.capN 0).set 0 (st0.locals 0).fwdP)
    (hRev0 : st0.reverse = affList (List.replicate x.capE 0) 1 0 1 0 C.m)
    (hLoc0_L : (st0.locals 0).L = mkHGLayout dstH copy.capV copy.capE copy.capI)
    (hLoc0_S : (st0.locals 0).S = copy)
    (hLoc0_F : (st0.locals 0).F = affList (List.replicate (2 * (C.m + 1)) 0) 1 0 1 0 C.m)
    (hLoc0_vm : (st0.locals 0).vm = fun v => st0.S.vGlob.getD v 0)
    (hLoc0_alloc : (st0.locals 0).allocated = C.m + 1)
    (hLoc0_done : (st0.locals 0).done = 0)
    (hLoc0_fwdAddr : (st0.locals 0).fwdP + 2 * (C.m + 1) < 2 ^ w)
    (hCaps :
      x.capN = 2 * C.m + 1 ∧
      x.capTE = 2 * C.m + 2 ∧
      1 + copy.toHGraph.size + C.m * (C.T * C.r) ≤ x.capA ∧
      n + C.m * (2 * C.T * C.r) ≤ x.capV ∧
      C.m + 1 + C.m * (C.T + 2) ≤ x.capE ∧
      1 + copy.toHGraph.size + C.m * (3 * C.T * C.r) ≤ x.capI)
    (hFits :
      x.capN + 2 < 2 ^ w ∧ 2 * (x.capTE + 1) < 2 ^ w ∧
      x.capA + 2 < 2 ^ w ∧ x.capV + 2 < 2 ^ w ∧
      C.m + 2 * C.m + 4 < 2 ^ w ∧
      copy.toHGraph.size + C.m * (3 * C.T * C.r) + 2 < 2 ^ w ∧
      C.m + C.m * (C.T + 2) + 4 < 2 ^ w ∧
      copy.toHGraph.size + C.r + 1 < 2 ^ w)
    (hAddrs :
      C.L.AddrsOk st0.S w ∧
      C.descTableP + x.capN < 2 ^ w ∧
      C.fwdTableP + x.capN < 2 ^ w ∧
      C.reverseP + x.capE < 2 ^ w)
    (hTanks :
      connChipQueueBudget C.m C.m C.T * connChipSeedStride C.s C.kB C.r ≤ st0.seedRem ∧
      st0.seedPtr + st0.seedRem + 2 < 2 ^ w ∧
      C.m * C.childMaxSpace ≤ st0.localRem ∧
      st0.localPtr + st0.localRem + 2 < 2 ^ w ∧
      C.m * (2 * (C.T + 1)) ≤ st0.fwdRem ∧
      st0.fwdPtr + st0.fwdRem + 2 < 2 ^ w)
    (hBufs :
      st0.cArBuf.length = C.T ∧
      st0.vOut.length = C.T * C.r ∧
      st0.bdOut.length = C.T * C.r ∧
      st0.gBdOut.length = C.T * C.r ∧
      st0.touched.length = 2 * C.T * C.r ∧
      st0.mapOut.length = C.T)
    (hCapVG0 : C.capVG0 = x.capVG) :
    C.Inv w st0 := by
  classical
  let y := x.starInput copy vs bd n dstH starH
  rcases hStarData with ⟨hStarStruct, hSD_elLen, hSD_elSet, hSD_elNd, hSD_copyE,
    hSD_capN, hSD_capTE, hSD_capE, hSD_m3, _, _, _, _, hSD_isLeaf0, _, hSD_vInj, hSD_vBnd, hSD_inc, _⟩
  have hV0 := hVA0.1
  have hm_y : y.loop.m = C.m := hM_eq.symm
  have hRes := y.result_eq hLoopInv
  have hqi_y : q.i = y.loop.m := by rw [hm_y]; exact hqi
  have hArena := y.result_arenaInv hLoopInv hqi_y (by rw [← hS_eq]; exact hV0.toStructValid)
  have hN_eq : st0.S.nodeNext = C.m + 1 := by rw [hS_eq, hRes, hm_y]
  have hTE_eq : st0.S.teNext = C.m + 1 := by rw [hS_eq, hRes, hm_y]
  have hcapN_eq : st0.S.capN = x.capN := by rw [hS_eq, hRes]; rfl
  have hcapTE_eq : st0.S.capTE = x.capTE := by rw [hS_eq, hRes]; rfl
  have hcapA_eq : st0.S.capA = x.capA := by rw [hS_eq, hRes]; rfl
  have hcapVG_eq : st0.S.capVG = x.capVG := by rw [hS_eq, hRes]; rfl
  have hcapV_eq : st0.S.hg.capV = x.capV := by
    rw [hS_eq, hRes]
    exact hLoopInv.2.2.2.2.2.2.1
  have hcapE_eq : st0.S.hg.capE = x.capE := by
    rw [hS_eq, hRes]
    exact hLoopInv.2.2.2.2.2.2.2.1
  have hcapI_eq : st0.S.hg.capI = x.capI := by
    rw [hS_eq, hRes]
    exact hLoopInv.2.2.2.2.2.2.2.2.1
  have hvNext_eq : st0.S.vNext = (vs.take n).length := by rw [hS_eq, hRes]; rfl
  have hvNext_le_n : st0.S.vNext ≤ n := by rw [hvNext_eq]; exact List.length_take_le n vs
  have hCopyEdges : copy.toHGraph.edges = Finset.range C.m := by
    change copy.toHGraph.edges = Finset.range x.prep.init.C.length at hSD_copyE
    rwa [← hM_eq] at hSD_copyE
  have hadhSum_le : connChipStarAdhSum copy.toHGraph C.m ≤ copy.toHGraph.size := by
    unfold connChipStarAdhSum HGraph.size
    rw [hCopyEdges]
    have hle : ∑ i ∈ Finset.range C.m, copy.toHGraph.lam {i} ≤
        ∑ i ∈ Finset.range C.m, (copy.toHGraph.inc i).card := by
      apply Finset.sum_le_sum; intro i _
      exact Finset.card_le_card (copy.toHGraph.bd_singleton_subset i)
    wr_omega
  have hadhNext_eq : st0.S.adhNext = 1 + connChipStarAdhSum copy.toHGraph C.m := by
    have h := hArena.cursor
    rw [← hS_eq, hm_y] at h; exact h
  have hedgeNext_eq : st0.S.hg.edgeNext = C.m := by
    have h := hArena.edgeNext
    rw [← hS_eq, hm_y] at h; exact h
  have hnumEdges_eq : st0.S.hg.numEdges = C.m := by
    have h := hArena.numEdges
    rw [← hS_eq, hm_y] at h; exact h
  have hincNext_eq : st0.S.hg.incNext = 1 + connChipStarAdhSum copy.toHGraph C.m := by
    have h := hArena.incNext
    rw [← hS_eq, hm_y] at h; exact h
  have htotInc_eq : st0.S.hg.totalInc = connChipStarAdhSum copy.toHGraph C.m := by
    have h := hArena.totalInc
    rw [← hS_eq, hm_y] at h; exact h
  have hArenaEdges : st0.S.hg.toHGraph.edges = Finset.range C.m := by
    have h := hArena.edges
    rw [← hS_eq, hm_y] at h; exact h
  -- Only node `0` is an active internal node of the initial star!
  have hElLen_m : y.edgeLabels.length = C.m := by rw [hSD_elLen, hm_y]
  have hOnlyZero : ∀ u < st0.S.nodeNext, st0.S.nActive.getD u 0 = 1 →
      st0.S.nIsLeaf.getD u 0 = 0 → u = 0 := by
    intro u hu _ hnl
    by_contra hne
    have hu1 : u < C.m + 1 := by wr_omega
    have hleaf1 : st0.S.nIsLeaf.getD u 0 = 1 := by
      rw [hS_eq, hRes]
      change (affList y.loop.S.nIsLeaf 1 1 0 1 y.edgeLabels.length).getD u 0 = 1
      rw [hElLen_m]
      have hlen : y.loop.S.nIsLeaf.length = x.capN := hStarStruct.len_nIsLeaf
      have := getD_affList_hit (xs := y.loop.S.nIsLeaf) (s := 1) (o := 1) (c := 0) (d := 1)
        (n := C.m) (i := u - 1) (p := u) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      simpa only [Nat.zero_mul, Nat.zero_add] using this
    wr_omega
  have hZeroAct : st0.S.nActive.getD 0 0 = 1 := by
    rw [hS_eq, hRes]
    change (affList y.loop.S.nActive 1 0 0 1 (y.edgeLabels.length + 1)).getD 0 0 = 1
    rw [hElLen_m]
    have hlen : y.loop.S.nActive.length = x.capN := hStarStruct.len_nActive
    have := getD_affList_hit (xs := y.loop.S.nActive) (s := 1) (o := 0) (c := 0) (d := 1)
      (n := C.m + 1) (i := 0) (p := 0) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    simpa only [Nat.zero_mul, Nat.zero_add] using this
  have hZeroLeaf : st0.S.nIsLeaf.getD 0 0 = 0 := by
    rw [hS_eq, hRes]
    change (affList y.loop.S.nIsLeaf 1 1 0 1 y.edgeLabels.length).getD 0 0 = 0
    have hmiss := getD_affList_miss (xs := y.loop.S.nIsLeaf) (s := 1) (o := 1) (c := 0) (d := 1)
      (n := y.edgeLabels.length) (p := 0) (fun j _ => by wr_omega)
    rw [hmiss]; exact hSD_isLeaf0
  have hIntCard : hV0.toSBD.internals.card = 1 := by
    have h0cap : 0 < st0.S.capN := by wr_omega
    let zN : hV0.toSBD.ι := ⟨0, h0cap, hZeroAct⟩
    have hz_deg : 2 ≤ hV0.toSBD.tree.degree zN := by
      by_contra hlt
      have hlt' : st0.S.activeTree.degree zN ≤ 1 := by
        convert (show hV0.toSBD.tree.degree zN ≤ 1 by wr_omega) using 1
        exact congrArg (@SimpleGraph.degree st0.S.ActiveNode st0.S.activeTree zN) (Subsingleton.elim _ _)
      have := (hV0.leaf_flag zN).1.mpr hlt'
      change st0.S.nIsLeaf.getD 0 0 = 1 at this; wr_omega
    have hEq : hV0.toSBD.internals = {zN} := by
      ext u
      simp only [SuperbranchDecomp.internals, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        have hu_nl : st0.S.nIsLeaf.getD u.1 0 = 0 := by
          have hne1 : st0.S.nIsLeaf.getD u.1 0 ≠ 1 := fun h => by
            have hle := (hV0.leaf_flag u).1.mp h
            have hle' : hV0.toSBD.tree.degree u ≤ 1 := by
              convert hle using 1
              exact congrArg (@SimpleGraph.degree st0.S.ActiveNode st0.S.activeTree u) (Subsingleton.elim _ _)
            wr_omega
          rcases (hV0.leaf_flag u).2 with h | h <;> wr_omega
        exact Finset.mem_singleton.mpr (Subtype.ext (hOnlyZero u.1 (hV0.active_lt u.1 u.2.1 u.2.2) u.2.2 hu_nl))
      · intro hu
        rw [Finset.mem_singleton.mp hu]
        exact hz_deg
    rw [hEq, Finset.card_singleton]
  have hDWL0 : st0.S.AllIntSepDWL C.G0 hV0 (max C.kB C.r) := by
    intro a b hab ha hb
    have ha_nl : st0.S.nIsLeaf.getD a.1 0 = 0 := by
      have hne1 : st0.S.nIsLeaf.getD a.1 0 ≠ 1 := fun h => by
        have := (hV0.leaf_flag a).1.mp h; wr_omega
      rcases (hV0.leaf_flag a).2 with h | h <;> wr_omega
    have hb_nl : st0.S.nIsLeaf.getD b.1 0 = 0 := by
      have hne1 : st0.S.nIsLeaf.getD b.1 0 ≠ 1 := fun h => by
        have := (hV0.leaf_flag b).1.mp h; wr_omega
      rcases (hV0.leaf_flag b).2 with h | h <;> wr_omega
    have ha0 := hOnlyZero a.1 (hV0.active_lt a.1 a.2.1 a.2.2) a.2.2 ha_nl
    have hb0 := hOnlyZero b.1 (hV0.active_lt b.1 b.2.1 b.2.2) b.2.2 hb_nl
    exact (hab.ne (Subtype.ext (ha0.trans hb0.symm))).elim
  have hTorso0_edges : st0.S.torsoEdgeSet 0 = Finset.range C.m := by
    apply Finset.Subset.antisymm
    · intro e he
      have h0cap : 0 < st0.S.capN := by wr_omega
      have hsub := SBDState.Valid.mem_torsoEdgeSet_iff_active_owner hV0 h0cap hZeroAct hZeroLeaf (e := e)
      exact hArenaEdges ▸ (hsub.mp he).1
    · intro e he
      obtain ⟨u, hu_deg, hmem, heq⟩ := hV0.arena_edges_cover e (hArenaEdges ▸ he)
      have hu_nl : st0.S.nIsLeaf.getD u.1 0 = 0 := by
        have hne1 : st0.S.nIsLeaf.getD u.1 0 ≠ 1 := fun h => by
          have := (hV0.leaf_flag u).1.mp h; wr_omega
        rcases (hV0.leaf_flag u).2 with h | h <;> wr_omega
      have hu0 : u.1 = 0 := hOnlyZero u.1 (hV0.active_lt u.1 u.2.1 u.2.2) u.2.2 hu_nl
      rw [hu0] at hmem
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, heq⟩)
  have hQcov : st0.S.ConnChipQueueCovered C.s (C.kB + 1) st0.Q := by
    intro u hu ha hi D hD
    have hu0 : u = 0 := hOnlyZero u hu ha hi
    subst hu0
    have hDne : D.Nonempty := Finset.card_pos.mp (by have := hD.2.2.1; wr_omega)
    obtain ⟨e, heD⟩ := hDne
    have heR : e ∈ Finset.range C.m := hTorso0_edges ▸ hD.1 heD
    refine ⟨e, heD, ?_⟩
    rw [hQ0]
    exact List.mem_map.mpr ⟨e, List.mem_range.mpr (Finset.mem_range.mp heR), rfl⟩
  -- Local entry `0` satisfies `ConnChipLocalEntry.Ok`!
  have hOk0 : (st0.locals 0).Ok st0.S w C.s (C.kB + 1) C.r C.m st0.descTable st0.fwdTable st0.reverse 0 := by
    have hCm_le_capE : C.m ≤ x.capE :=
      Nat.le_trans (Nat.le_add_right C.m 1)
        (Nat.le_trans (Nat.le_add_right (C.m + 1) _) hCaps.2.2.2.2.1)
    have hF_getD : ∀ e < C.m, (st0.locals 0).F.getD e 0 = e := fun e he => by
      rw [hLoc0_F]
      exact connChipInitLabels_getD (by rw [List.length_replicate]; wr_omega) he
    have hR_getD : ∀ e < C.m, st0.reverse.getD e 0 = e := fun e he => by
      rw [hRev0]
      exact connChipInitLabels_getD (by rw [List.length_replicate]; exact hCm_le_capE) he
    have hCopyV_sub : ∀ v ∈ copy.toHGraph.verts, v < (vs.take n).length := fun v hv =>
      (hSD_vBnd v hv).1
    have hCopyV_glob : ∀ v ∈ copy.toHGraph.verts, st0.S.vGlob.getD v 0 = (vs.take n).getD v 0 := fun v hv => by
      rw [hS_eq]
      exact y.result_vertexLabel hLoopInv (hCopyV_sub v hv)
    have hCopyVM_inj : Set.InjOn (st0.locals 0).vm copy.toHGraph.verts := by
      intro a ha b hb hab
      rw [hLoc0_vm] at hab
      dsimp only at hab
      rw [hCopyV_glob a (Finset.mem_coe.mp ha), hCopyV_glob b (Finset.mem_coe.mp hb)] at hab
      exact hSD_vInj ha hb hab
    have hSD_elSet' : x.prep.init.C.toFinset = (S_src.torsoHGraph tN.1).edges := by
      change x.prep.init.C.toFinset = C.G0.edges at hSD_elSet
      rwa [hG0_eq] at hSD_elSet
    have hSD_elNd' : x.prep.init.C.Nodup := hSD_elNd
    have hSD_vInj' : Set.InjOn (fun v => (vs.take n).getD v 0) copy.toHGraph.verts := hSD_vInj
    have hSD_inc' : ∀ i < C.m,
        (copy.toHGraph.inc i).image (fun v => (vs.take n).getD v 0) =
          (S_src.torsoHGraph tN.1).inc (x.prep.init.C.getD i 0) := by
      intro i hi
      have hi' : i < x.prep.init.C.length := hM_eq ▸ hi
      have h := hSD_inc i hi'
      change (copy.toHGraph.inc i).image (fun v => (vs.take n).getD v 0) =
        C.G0.inc (x.prep.init.C.getD i 0) at h
      rwa [hG0_eq] at h
    have hCopyBdEq : ∀ e < C.m, copy.toHGraph.bd {e} = copy.toHGraph.inc e := fun e he =>
      connChipCopy_bd_singleton_eq_inc hVA_src ht_deg hM_eq.symm hSD_elSet' hSD_elNd'
        hCopyEdges hSD_vInj' hSD_inc' he
    have h0_lt_capN : 0 < x.capN := by rw [hCaps.1]; exact Nat.succ_pos _
    refine
      { hDescTab := by
          rw [hDesc0, hLoc0_L, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by rw [List.length_replicate]; exact h0_lt_capN), Option.getD_some]; rfl
        hFwdTab := by
          rw [hFwdTab0, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by rw [List.length_replicate]; exact h0_lt_capN), Option.getD_some]
        hV := hLoc0_S ▸ hCopyV
        hUnbr := hLoc0_S ▸ hCopyUnbr
        hRank := hLoc0_S ▸ hCopyRank
        hAlloc_le := by rw [hLoc0_alloc]
        hCapE := by rw [hLoc0_S, hLoc0_alloc, hCopyCapE]
        hCapI := by rw [hLoc0_S, hLoc0_alloc, hCopyCapI]
        hEdgeNext := by rw [hLoc0_S, hLoc0_alloc, hLoc0_done, hCopyEdgeNext, Nat.add_zero]
        hIncNext := by rw [hLoc0_S, hLoc0_alloc, hLoc0_done, Nat.mul_zero, Nat.add_zero]; exact hCopyIncNext
        hBudget := by
          rw [hLoc0_S, hLoc0_alloc, hLoc0_done, Nat.add_zero, hCopyV.numEdges_eq, hCopyEdges, Finset.card_range]
          wr_omega
        hF_len := by
          rw [hLoc0_S, hCopyCapE, hLoc0_F, length_affList, List.length_replicate]
        hEdges := by
          rw [hLoc0_S, hCopyEdges, hTorso0_edges]
          ext a; simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨e, he, heq⟩ => by rw [← heq, hF_getD e he]; exact he,
            fun ha => ⟨a, ha, hF_getD a ha⟩⟩
        hEdgeInj := by
          rw [hLoc0_S, hCopyEdges]
          intro a ha b hb hab
          dsimp only at hab
          rw [hF_getD a (Finset.mem_range.mp (Finset.mem_coe.mp ha)),
              hF_getD b (Finset.mem_range.mp (Finset.mem_coe.mp hb))] at hab
          exact hab
        hVM := hLoc0_S ▸ hCopyVM_inj
        hInc := by
          rw [hLoc0_S, hCopyEdges]
          intro e he
          have he' := Finset.mem_range.mp he
          rw [hF_getD e he', hLoc0_vm]
          have hStInc : st0.S.hg.toHGraph.inc e = copy.toHGraph.bd {e} := by
            have h := hArena.inc e (hm_y.symm ▸ he')
            rw [← hS_eq] at h; exact h
          rw [hStInc, hCopyBdEq e he']
        hRev := by
          rw [hLoc0_S, hCopyEdges]
          intro e he
          have he' := Finset.mem_range.mp he
          rw [hF_getD e he', hR_getD e he']
        hAddrs := by rw [hLoc0_L, hLoc0_S]; exact hCopyAddrs
        hFwdAddr := by rw [hLoc0_F, length_affList, List.length_replicate]; exact hLoc0_fwdAddr
        hFitNum := by
          rw [hLoc0_S, hCopyV.numEdges_eq, hCopyEdges, Finset.card_range]
          wr_linarith only [hFits.2.2.2.2.1]
        hFitInc := by
          rw [hLoc0_S, hCopyV.totalInc_eq]
          have hle : ∑ e ∈ copy.toHGraph.edges, (copy.toHGraph.inc e).card ≤ copy.toHGraph.size := by
            unfold HGraph.size; exact Nat.le_add_left _ _
          wr_linarith only [hle, hFits.2.2.2.2.2.2.2]
        hFitDeg := by
          intro v hv
          rw [hLoc0_S] at hv ⊢
          have hdeg_le := hgState_vDeg_le_numEdges hCopyV hv
          rw [hCopyV.numEdges_eq, hCopyEdges, Finset.card_range] at hdeg_le
          wr_linarith only [hdeg_le, hFits.2.2.2.2.1] }
  clear hLoopInv hRes hArena hStarStruct hSD_elLen hSD_elSet hSD_elNd hSD_copyE
    hSD_capN hSD_capTE hSD_capE hSD_m3 hSD_isLeaf0 hSD_vInj hSD_vBnd hSD_inc
    hCopyEdges hArenaEdges hElLen_m hZeroAct hZeroLeaf hTorso0_edges
  refine
    { hVA := hVA0
      hDWL := hDWL0
      hQ := hQcov
      hSplits_eq := by rw [hN_eq, hSp0, Nat.add_zero]
      hTe_eq := by rw [hTE_eq, hSp0, Nat.add_zero]
      hIntCard := by rw [hIntCard, hSp0, Nat.add_zero]
      hSplits_le := by wr_omega
      hQUsed := by rw [hqHd0, hQ0, List.length_map, List.length_range, hSp0]; wr_omega
      hRemCapN := by rw [hN_eq, hSp0, hcapN_eq]; wr_omega
      hRemCapTE := by rw [hTE_eq, hSp0, hcapTE_eq]; wr_omega
      hRemCapA := by rw [hadhNext_eq, hSp0, hcapA_eq, Nat.sub_zero]; wr_omega
      hRemCapV := by rw [hSp0, hcapV_eq, Nat.sub_zero]; wr_omega
      hRemCapE := by rw [hedgeNext_eq, hSp0, hcapE_eq, Nat.sub_zero]; wr_omega
      hRemCapI := by rw [hincNext_eq, hSp0, hcapI_eq, Nat.sub_zero]; wr_omega
      hCapFit := by rw [hcapN_eq, hcapTE_eq, hcapA_eq, hcapV_eq]; exact ⟨hFits.1, hFits.2.1, hFits.2.2.1, hFits.2.2.2.1⟩
      hRemNumE := by rw [hnumEdges_eq, hSp0, Nat.sub_zero]; exact hFits.2.2.2.2.1
      hRemTotI := by rw [htotInc_eq, hSp0, Nat.sub_zero]; wr_omega
      hRemDeg := by
        intro lv hlv
        have hdeg_le := hgState_vDeg_le_numEdges hV0.hg_valid hlv
        rw [hnumEdges_eq] at hdeg_le
        rw [hSp0, Nat.sub_zero]
        wr_omega
      hAddrsS := hAddrs.1
      hDescLen := by rw [hDesc0, List.length_set, List.length_replicate, hcapN_eq]
      hFwdLen := by rw [hFwdTab0, List.length_set, List.length_replicate, hcapN_eq]
      hRevLen := by rw [hRev0, length_affList, List.length_replicate, hcapE_eq]
      hDescAddr := by rw [hcapN_eq]; exact hAddrs.2.1
      hFwdTabAddr := by rw [hcapN_eq]; exact hAddrs.2.2.1
      hRevAddr := by rw [hcapE_eq]; exact hAddrs.2.2.2
      hLocals := fun u hu ha hi => by
        have hu0 : u = 0 := hOnlyZero u hu ha hi
        subst hu0; exact hOk0
      hSeedTank := by
        rw [hQ0, List.length_map, List.length_range, hSp0, Nat.sub_zero]
        exact hTanks.1
      hSeedAddr := hTanks.2.1
      hLocalTank := by rw [hSp0, Nat.sub_zero]; exact hTanks.2.2.1
      hLocalAddr := hTanks.2.2.2.1
      hFwdTank := by rw [hSp0, Nat.sub_zero]; exact hTanks.2.2.2.2.1
      hFwdAddr := hTanks.2.2.2.2.2
      hcArLen := hBufs.1
      hvOutLen := hBufs.2.1
      hbdOutLen := hBufs.2.2.1
      hgBdOutLen := hBufs.2.2.2.1
      htouchedLen := hBufs.2.2.2.2.1
      hmapOutLen := hBufs.2.2.2.2.2
      hCapVG := hcapVG_eq.trans hCapVG0.symm }

end MinorDecomp
