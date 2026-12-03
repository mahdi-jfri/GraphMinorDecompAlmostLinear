module

public import MinorDecomp.Mso.WramAutomata

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM DTA Table Constructors, Part 1

Implements and verifies parameter-free deterministic Word-RAM constructors for flat DTA tables
matching `Mso.acceptTableList` and `Mso.deltaTableList` (`MinorDecomp/Mso/WramAutomata.lean`):
* `dtaBuildBot`: constructs `Mso.DTA.bot` (`Q = 1, qInit = 0`).
* `dtaBuildNeg`: constructs `A.neg` (flips acceptance bits, copies transition table).
* `dtaBuildAndAcc`: constructs `acceptTableList (A.and B)` (`Q = Q₁ * Q₂`).
* `dtaBuildAndDelta`: constructs `deltaTableList (A.and B)` (`symCount * (Q₁ * Q₂)²` entries).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std Mso

section WramDTABuild

/-! ## 1. `dtaBuildBot`: constructs `DTA.bot` (`O(σ · 2^n + 1)`) -/

/-- Writes `acceptTableList (DTA.bot)` (`[0]`) at `pAcc` and `deltaTableList (DTA.bot)`
(`replicate (sig * pow2n) 0`) at `pDelta` (`O(sig * pow2n + 1)`). -/
wram_def dtaBuildBot (fillP : ℕ) (pAcc, pDelta, sig, pow2n) {
  mem[pAcc] := 0
  tot := sig * pow2n
  _r := fillP(pDelta, tot, 0)
  return 0
}

lemma acceptTableList_bot (σ n : ℕ) :
    acceptTableList (DTA.bot (Fin σ × (Fin n → Bool))) = [0] := by
  simp [acceptTableList, DTA.bot]

lemma deltaTableList_bot (σ n : ℕ) :
    deltaTableList (DTA.bot (Fin σ × (Fin n → Bool))) = List.replicate (σ * 2 ^ n) 0 := by
  apply List.ext_getElem
  · rw [length_deltaTableList]; simp [DTA.bot]
  · intro i hi1 _
    rw [List.getElem_replicate]
    have hmem := List.getElem_mem hi1
    have hlt := deltaTableList_lt (DTA.bot (Fin σ × (Fin n → Bool))) _ hmem
    have h1 : (DTA.bot (Fin σ × (Fin n → Bool))).numStates = 1 := rfl
    wr_omega

def dtaBuildBotSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (σ, n) args =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ) (oldAcc : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n] ∧ σ * 2 ^ n + 32 < 2 ^ ws⌝ *
      (pAcc ↦ oldAcc) * Assn.block pDelta (σ * 2 ^ n)
  post := fun (σ, n) args _ =>
    ⨆ (pAcc : ℕ) (pDelta : ℕ),
      ⌜args = [pAcc, pDelta, σ, 2 ^ n]⌝ *
      Assn.list pAcc (acceptTableList (DTA.bot (Fin σ × (Fin n → Bool)))) *
      Assn.list pDelta (deltaTableList (DTA.bot (Fin σ × (Fin n → Bool))))

theorem dtaBuildBot_meets {ws : ℕ} {prog : Program} {f fillP : ℕ} {Tfill : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dtaBuildBot fillP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Tfill xs.length)) :
    Meets ws prog f ((dtaBuildBotSpec ws).withCost fun (σ, n) _ => Tfill (σ * 2 ^ n) + 40) := by
  sep_enter ⟨σ, n⟩ with hws
  sep_apply (show Assn.block pDelta (σ * 2 ^ n) =
    ⨆ initD : List ℕ, ⌜initD.length = σ * 2 ^ n⌝ * Assn.list pDelta initD from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hTfill : Tfill initD.length = Tfill (σ * 2 ^ n) := congrArg Tfill h
  sep_step -- mem[pAcc] := 0
  sep_step -- tot := sig * pow2n
  sep_step from (initD, 0)
  sep_apply (show (pAcc ↦ 0) = Assn.list pAcc (acceptTableList (DTA.bot (Fin σ × (Fin n → Bool)))) by
    rw [acceptTableList_bot]; simp [Assn.list_cons, Assn.list_nil])
  sep_apply (show Assn.list pDelta (List.replicate initD.length 0) =
    Assn.list pDelta (deltaTableList (DTA.bot (Fin σ × (Fin n → Bool)))) by
    rw [h, deltaTableList_bot])
  sep_step -- return 0

/-! ## 2. `dtaBuildNeg`: constructs `A.neg` (`O(σ · 2^n · Q² + Q + 1)`) -/

/-- Builds `A.neg`: copies `delta` (`symCount * Q * Q` words) via `copyP`, and flips
`accept[q] := 1 - mem[pAccIn + q]` for `q = 0 .. Q - 1`. -/
wram_def dtaBuildNeg (copyP : ℕ) (pAccIn, pDeltaIn, pAccOut, pDeltaOut, Q, symCount) {
  tot := symCount * Q * Q
  _r := copyP(pDeltaIn, pDeltaOut, tot)
  q := 0
  while q < Q {
    a := mem[pAccIn + q]
    mem[pAccOut + q] := 1 - a
    q := q + 1
  }
  return 0
}

lemma acceptTableList_neg {σ n : ℕ} (A : DTA (Fin σ × (Fin n → Bool))) :
    acceptTableList A.neg = (acceptTableList A).map (fun x => 1 - x) := by
  unfold acceptTableList DTA.neg
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  dsimp only [Function.comp_apply]
  by_cases h : A.accept q = true <;> simp [h]

def dtaBuildNegSpec (ws : ℕ) : Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool))) where
  pre := fun ⟨σ, n, A⟩ args =>
    ⨆ (pAccIn : ℕ) (pDeltaIn : ℕ) (pAccOut : ℕ) (pDeltaOut : ℕ),
      ⌜args = [pAccIn, pDeltaIn, pAccOut, pDeltaOut, A.numStates, σ * 2 ^ n] ∧
        σ * 2 ^ n * A.numStates * A.numStates + A.numStates + 32 < 2 ^ ws⌝ *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list pDeltaIn (deltaTableList A) *
      Assn.block pAccOut A.numStates *
      Assn.block pDeltaOut (σ * 2 ^ n * A.numStates * A.numStates)
  post := fun ⟨σ, n, A⟩ args _ =>
    ⨆ (pAccIn : ℕ) (pDeltaIn : ℕ) (pAccOut : ℕ) (pDeltaOut : ℕ),
      ⌜args = [pAccIn, pDeltaIn, pAccOut, pDeltaOut, A.numStates, σ * 2 ^ n]⌝ *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list pDeltaIn (deltaTableList A) *
      Assn.list pAccOut (acceptTableList A.neg) *
      Assn.list pDeltaOut (deltaTableList A.neg)

private irreducible_def DtaNegInv (accIn : List ℕ) (q : ℕ) (out : List ℕ) : Prop :=
  q ≤ accIn.length ∧ out.length = accIn.length ∧
  ∀ i < q, out.getD i 0 = 1 - accIn.getD i 0

theorem dtaBuildNeg_meets {ws : ℕ} {prog : Program} {f copyP : ℕ} {Tcopy : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dtaBuildNeg copyP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length)) :
    Meets ws prog f ((dtaBuildNegSpec ws).withCost fun ⟨σ, n, A⟩ _ =>
      Tcopy (σ * 2 ^ n * A.numStates * A.numStates) + 60 * A.numStates + 60) := by
  sep_enter ⟨σ, n, A⟩ with hws
  sep_apply (show Assn.block pAccOut A.numStates =
    ⨆ out0 : List ℕ, ⌜out0.length = A.numStates⌝ * Assn.list pAccOut out0 from rfl)
  sep_apply (show Assn.block pDeltaOut (σ * 2 ^ n * A.numStates * A.numStates) =
    ⨆ del0 : List ℕ, ⌜del0.length = σ * 2 ^ n * A.numStates * A.numStates⌝ * Assn.list pDeltaOut del0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hacc_len : (acceptTableList A).length = A.numStates := by simp [acceptTableList]
  have hdel_len : (deltaTableList A).length = σ * 2 ^ n * A.numStates * A.numStates := by
    rw [length_deltaTableList]; ring
  have hTcopy : Tcopy (deltaTableList A).length = Tcopy (σ * 2 ^ n * A.numStates * A.numStates) :=
    congrArg Tcopy hdel_len
  have hsq_ws : σ * 2 ^ n * A.numStates < 2 ^ ws := by
    by_cases hQ : A.numStates = 0
    · simp [hQ]
    · have : σ * 2 ^ n * A.numStates ≤ σ * 2 ^ n * A.numStates * A.numStates :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hQ)
      wr_omega
  have hpAI_end : 0 < A.numStates → pAccIn + A.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hacc_len]; exact hpos))
    rw [hacc_len] at this; exact this
  have hpAO_end : 0 < A.numStates → pAccOut + A.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- tot := symCount * Q * Q
  sep_step from (deltaTableList A, del0)
  sep_step -- q := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pAccIn, pDeltaIn, pAccOut, pDeltaOut, A.numStates, σ * 2 ^ n,
        σ * 2 ^ n * A.numStates * A.numStates, 0, st.1, st.2.2],
      DtaNegInv (acceptTableList A) st.1 st.2.1,
      60 * (A.numStates - st.1) + 12,
      [Assn.list pAccIn (acceptTableList A), Assn.list pDeltaIn (deltaTableList A),
       Assn.list pAccOut st.2.1, Assn.list pDeltaOut (deltaTableList A)]⟩ : SInv))
    (fun st => A.numStates - st.1)
    from (0, out0, 0)
    with ⟨q, out, a0⟩
  · rw [DtaNegInv_def] at hinv
    rcases hinv with ⟨hq_le, hout_len, hprev⟩
    have hq_lt : q < (acceptTableList A).length := by wr_omega
    have ha_le1 : (acceptTableList A)[q]'hq_lt ≤ 1 := by
      simp only [acceptTableList, List.getElem_map, List.getElem_finRange]
      split_ifs <;> wr_omega
    sep_step -- a := mem[pAccIn + q]
    sep_step -- mem[pAccOut + q] := 1 - a
    have hinv' : DtaNegInv (acceptTableList A) (q + 1) (out.set q (1 - (acceptTableList A)[q]'hq_lt)) := by
      rw [DtaNegInv_def]
      refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, List.getD_eq_getElem _ _ hq_lt]
    sep_step -- q := q + 1
  · rw [DtaNegInv_def] at hinv
    rcases hinv with ⟨hq_le, hout_len, hprev⟩
    have hq_eq : q = A.numStates := by wr_omega
    subst hq_eq
    have hout_eq : out = acceptTableList A.neg := by
      rw [acceptTableList_neg]
      apply List.ext_getElem
      · simp [hout_len, hacc_len]
      · intro i hi1 hi2
        rw [List.getElem_map, ← List.getD_eq_getElem out 0 hi1,
          ← List.getD_eq_getElem (acceptTableList A) 0 (by wr_omega)]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pAccOut out = Assn.list pAccOut (acceptTableList A.neg) from congrArg _ hout_eq)
    sep_step -- return 0

/-! ## 3. `dtaBuildAndAcc`: acceptance table of `A.and B` (`O(Q₁ · Q₂ + 1)`) -/

lemma acceptTableList_and_getElem {σ n : ℕ} (A B : DTA (Fin σ × (Fin n → Bool)))
    {q1 q2 : ℕ} (h1 : q1 < A.numStates) (h2 : q2 < B.numStates) :
    (acceptTableList (A.and B))[q1 * B.numStates + q2]'(by
      simp only [acceptTableList, List.length_map, List.length_finRange, DTA.and]
      have := Nat.mul_le_mul_right B.numStates (show q1 + 1 ≤ A.numStates by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    (acceptTableList A)[q1]'(by simp [acceptTableList, h1]) *
    (acceptTableList B)[q2]'(by simp [acceptTableList, h2]) := by
  simp only [acceptTableList, List.getElem_map, List.getElem_finRange]
  change (if (A.accept (DTA.fstFin B.init.pos (DTA.pairFin ⟨q1, h1⟩ ⟨q2, h2⟩)) &&
      B.accept (DTA.sndFin B.init.pos (DTA.pairFin ⟨q1, h1⟩ ⟨q2, h2⟩))) = true then 1 else 0) =
    (if A.accept ⟨q1, h1⟩ = true then 1 else 0) * (if B.accept ⟨q2, h2⟩ = true then 1 else 0)
  rw [DTA.fstFin_pairFin, DTA.sndFin_pairFin]
  cases A.accept ⟨q1, h1⟩ <;> cases B.accept ⟨q2, h2⟩ <;> rfl

def dtaBuildAndAccSpec (ws : ℕ) :
    Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × DTA (Fin σ × (Fin n → Bool))) where
  pre := fun ⟨_, _, A, B⟩ args =>
    ⨆ (pAcc1 : ℕ) (pAcc2 : ℕ) (pAccOut : ℕ),
      ⌜args = [pAcc1, pAcc2, pAccOut, A.numStates, B.numStates] ∧
        A.numStates * B.numStates + A.numStates + B.numStates + 32 < 2 ^ ws⌝ *
      Assn.list pAcc1 (acceptTableList A) *
      Assn.list pAcc2 (acceptTableList B) *
      Assn.block pAccOut (A.numStates * B.numStates)
  post := fun ⟨_, _, A, B⟩ args _ =>
    ⨆ (pAcc1 : ℕ) (pAcc2 : ℕ) (pAccOut : ℕ),
      ⌜args = [pAcc1, pAcc2, pAccOut, A.numStates, B.numStates]⌝ *
      Assn.list pAcc1 (acceptTableList A) *
      Assn.list pAcc2 (acceptTableList B) *
      Assn.list pAccOut (acceptTableList (A.and B))

private irreducible_def DtaAndAccInv {σ n : ℕ} (A B : DTA (Fin σ × (Fin n → Bool)))
    (k : ℕ) (out : List ℕ) : Prop :=
  k ≤ A.numStates * B.numStates ∧ out.length = A.numStates * B.numStates ∧
  ∀ i < k, out.getD i 0 = (acceptTableList (A.and B)).getD i 0

/-- Single-loop version of `dtaBuildAndAcc` over `k = 0 .. Q₁ * Q₂ - 1` (`O(Q₁ * Q₂ + 1)`). -/
wram_def dtaBuildAndAccFlat (pAcc1, pAcc2, pAccOut, Q1, Q2) {
  tot := Q1 * Q2
  k := 0
  while k < tot {
    q1 := k / Q2
    q2 := k % Q2
    a1 := mem[pAcc1 + q1]
    a2 := mem[pAcc2 + q2]
    mem[pAccOut + k] := a1 * a2
    k := k + 1
  }
  return 0
}

theorem dtaBuildAndAccFlat_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaBuildAndAccFlat) :
    Meets ws prog f ((dtaBuildAndAccSpec ws).withCost fun ⟨_, _, A, B⟩ _ =>
      80 * (A.numStates * B.numStates) + 40) := by
  sep_enter ⟨σ, n, A, B⟩ with hws
  sep_apply (show Assn.block pAccOut (A.numStates * B.numStates) =
    ⨆ out0 : List ℕ, ⌜out0.length = A.numStates * B.numStates⌝ * Assn.list pAccOut out0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hQ2_pos : 0 < B.numStates := B.init.pos
  have hacc1_len : (acceptTableList A).length = A.numStates := by simp [acceptTableList]
  have hacc2_len : (acceptTableList B).length = B.numStates := by simp [acceptTableList]
  have hp1_end : 0 < A.numStates → pAcc1 + A.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hacc1_len]; exact hpos))
    rw [hacc1_len] at this; exact this
  have hp2_end : 0 < B.numStates → pAcc2 + B.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hacc2_len]; exact hpos))
    rw [hacc2_len] at this; exact this
  have hpO_end : 0 < A.numStates * B.numStates → pAccOut + A.numStates * B.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- tot := Q1 * Q2
  sep_step -- k := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAcc1, pAcc2, pAccOut, A.numStates, B.numStates, A.numStates * B.numStates,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      DtaAndAccInv A B st.1 st.2.1,
      80 * (A.numStates * B.numStates - st.1) + 12,
      [Assn.list pAcc1 (acceptTableList A), Assn.list pAcc2 (acceptTableList B), Assn.list pAccOut st.2.1]⟩ : SInv))
    (fun st => A.numStates * B.numStates - st.1)
    from (0, out0, 0, 0, 0, 0)
    with ⟨k, out, q10, q20, a10, a20⟩
  · rw [DtaAndAccInv_def] at hinv
    rcases hinv with ⟨hk_le, hout_len, hprev⟩
    have hq1_lt : k / B.numStates < A.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcond)
    have hq2_lt : k % B.numStates < B.numStates := Nat.mod_lt k hQ2_pos
    have hdecomp : k / B.numStates * B.numStates + k % B.numStates = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k B.numStates
    have ha1_le1 : (acceptTableList A)[k / B.numStates]'(by rw [hacc1_len]; exact hq1_lt) ≤ 1 := by
      simp only [acceptTableList, List.getElem_map, List.getElem_finRange]; split_ifs <;> wr_omega
    have ha2_le1 : (acceptTableList B)[k % B.numStates]'(by rw [hacc2_len]; exact hq2_lt) ≤ 1 := by
      simp only [acceptTableList, List.getElem_map, List.getElem_finRange]; split_ifs <;> wr_omega
    have hprod_ws : (acceptTableList A)[k / B.numStates]'(by rw [hacc1_len]; exact hq1_lt) *
        (acceptTableList B)[k % B.numStates]'(by rw [hacc2_len]; exact hq2_lt) < 2 ^ ws := by
      have : (acceptTableList A)[k / B.numStates]'(by rw [hacc1_len]; exact hq1_lt) *
          (acceptTableList B)[k % B.numStates]'(by rw [hacc2_len]; exact hq2_lt) ≤ 1 * 1 :=
        Nat.mul_le_mul ha1_le1 ha2_le1
      wr_omega
    sep_step -- q1 := k / Q2
    sep_step -- q2 := k % Q2
    sep_step -- a1 := mem[pAcc1 + q1]
    sep_step -- a2 := mem[pAcc2 + q2]
    sep_step -- mem[pAccOut + k] := a1 * a2
    have hinv' : DtaAndAccInv A B (k + 1)
        (out.set k ((acceptTableList A)[k / B.numStates]'(by rw [hacc1_len]; exact hq1_lt) *
                    (acceptTableList B)[k % B.numStates]'(by rw [hacc2_len]; exact hq2_lt))) := by
      rw [DtaAndAccInv_def]
      refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, List.getD_eq_getElem _ _ (by simp [acceptTableList, DTA.and]; wr_omega)]
        have hget := acceptTableList_and_getElem A B hq1_lt hq2_lt
        simp only [hdecomp] at hget
        exact hget.symm
    sep_step -- k := k + 1
  · rw [DtaAndAccInv_def] at hinv
    rcases hinv with ⟨hk_le, hout_len, hprev⟩
    have hk_eq : k = A.numStates * B.numStates := by wr_omega
    subst hk_eq
    have hout_eq : out = acceptTableList (A.and B) := by
      apply List.ext_getElem
      · simp [hout_len, acceptTableList, DTA.and]
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (acceptTableList (A.and B)) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pAccOut out = Assn.list pAccOut (acceptTableList (A.and B)) from congrArg _ hout_eq)
    sep_step -- return 0

end WramDTABuild

end MinorDecomp.Dyn
