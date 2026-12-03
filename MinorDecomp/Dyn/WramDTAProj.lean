module

public import MinorDecomp.Dyn.WramDTAAtoms2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Projection (`DTA.project`) Table Builders

Implements and verifies deterministic parameter-free Word-RAM procedures that construct the flat
`acceptTableList` and `deltaTableList` for the powerset projection `A.project`:

1. `dtaMaskAccepts` (`O(Q + 1)`) and `dtaBuildProjAcc` (`O(2^Q · (Q + 1))`): acceptance table of
   `A.project`.
2. `dtaProjStep` (`O(Q² + 1)`) and `dtaBuildProjDelta` (`O(σ · 2^n · 2^{2Q} · (Q² + 1))`):
   transition table of `A.project`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAProj

/-! ## 1. `dtaMaskAccepts` & `dtaBuildProjAcc`: acceptance table of `A.project` -/

wram_def dtaMaskAccepts (pAccIn, Q, S) {
  res := 0
  q := 0
  cur := S
  while q < Q {
    bit := cur % 2
    if bit == 1 {
      a := mem[pAccIn + q]
      if a == 1 {
        res := 1
      }
    }
    cur := cur / 2
    q := q + 1
  }
  return res
}

def dtaMaskAcceptsSpec' (ws : ℕ) :
    Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool)) × ℕ) where
  pre := fun ⟨_, _, A, S⟩ args =>
    ⨆ (pAccIn : ℕ),
      ⌜args = [pAccIn, A.numStates, S] ∧ S < 2 ^ A.numStates ∧
        2 ^ A.numStates + A.numStates + 32 < 2 ^ ws⌝ *
      Assn.list pAccIn (acceptTableList A)
  post := fun ⟨_, _, A, S⟩ args o =>
    ⨆ (pAccIn : ℕ),
      ⌜args = [pAccIn, A.numStates, S] ∧
        o = if hS : S < 2 ^ A.numStates then (if A.project.accept ⟨S, hS⟩ then 1 else 0) else 0⌝ *
      Assn.list pAccIn (acceptTableList A)

private irreducible_def DtaMaskAccInv {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (S q res cur : ℕ) : Prop :=
  q ≤ A.numStates ∧ cur = S / 2 ^ q ∧
  (res = 0 ∨ res = 1) ∧
  (res = 1 ↔ ∃ i : Fin A.numStates, i.1 < q ∧ S.testBit i.1 = true ∧ A.accept i = true)

theorem dtaMaskAccepts_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaMaskAccepts) :
    Meets ws prog f ((dtaMaskAcceptsSpec' ws).withCost fun ⟨_, _, A, _⟩ _ =>
      90 * A.numStates + 40) := by
  sep_enter ⟨σ, n, A, S⟩ with hS_lt hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hacc_len : (acceptTableList A).length = A.numStates := by simp [acceptTableList]
  have hpA_end : 0 < A.numStates → pAccIn + A.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hacc_len]; exact hpos))
    rw [hacc_len] at this; exact this
  sep_step -- res := 0
  sep_step -- q := 0
  sep_step -- cur := S
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAccIn, A.numStates, S, st.2.1, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      DtaMaskAccInv A S st.1 st.2.1 st.2.2.1,
      90 * (A.numStates - st.1) + 12,
      [Assn.list pAccIn (acceptTableList A)]⟩ : SInv))
    (fun st => A.numStates - st.1)
    from (0, 0, S, 0, 0)
    with ⟨q, res, cur, rbit, ra⟩
  · rw [DtaMaskAccInv_def] at hinv
    rcases hinv with ⟨hq_le, hcur_eq, hres01, hres_iff⟩
    have hcur_div2 : cur / 2 = S / 2 ^ (q + 1) := by
      rw [hcur_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have htb_iff : S.testBit q = true ↔ cur % 2 = 1 := by
      rw [testBit_eq_true_iff_div_mod, hcur_eq]
    have hacc_get : (acceptTableList A)[q]'(by rw [hacc_len]; exact hcond) =
        if A.accept ⟨q, hcond⟩ = true then 1 else 0 := by
      simp [acceptTableList]
    sep_step -- bit := cur % 2
    sep_step -- if bit == 1
    · have htbq : S.testBit q = true := htb_iff.mpr (by assumption)
      sep_step -- seq_assoc
      sep_step -- a := mem[pAccIn + q]
      sep_step -- if a == 1
      · have haq : A.accept ⟨q, hcond⟩ = true := by
          have ha1 : (if A.accept ⟨q, hcond⟩ = true then 1 else 0) = 1 := by
            rw [← hacc_get]; wr_omega
          cases h : A.accept ⟨q, hcond⟩ <;> simp [h] at ha1; rfl
        sep_step -- res := 1
        sep_step -- cur := cur / 2
        have hinv' : DtaMaskAccInv A S (q + 1) 1 (cur / 2) := by
          rw [DtaMaskAccInv_def]
          refine ⟨by wr_omega, hcur_div2, Or.inr rfl, ?_⟩
          exact ⟨fun _ => ⟨⟨q, hcond⟩, Nat.lt_succ_self q, htbq, haq⟩, fun _ => rfl⟩
        sep_step -- q := q + 1
      · have haq : A.accept ⟨q, hcond⟩ = false := by
          have ha0 : (if A.accept ⟨q, hcond⟩ = true then 1 else 0) ≠ 1 := by
            rw [← hacc_get]; wr_omega
          cases h : A.accept ⟨q, hcond⟩ <;> simp [h] at ha0 ⊢
        sep_step -- skip
        sep_step -- cur := cur / 2
        have hinv' : DtaMaskAccInv A S (q + 1) res (cur / 2) := by
          rw [DtaMaskAccInv_def]
          refine ⟨by wr_omega, hcur_div2, hres01, ?_⟩
          rw [hres_iff]
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by wr_omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
            · exact ⟨i, hilt, h1, h2⟩
            · have hiq : i = ⟨q, hcond⟩ := Fin.ext heq
              rw [hiq, haq] at h2; cases h2
        sep_step -- q := q + 1
    · have htbq : S.testBit q = false := by
        cases h : S.testBit q
        · rfl
        · exfalso; have := htb_iff.mp h; wr_omega
      sep_step -- skip
      sep_step -- cur := cur / 2
      have hinv' : DtaMaskAccInv A S (q + 1) res (cur / 2) := by
        rw [DtaMaskAccInv_def]
        refine ⟨by wr_omega, hcur_div2, hres01, ?_⟩
        rw [hres_iff]
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by wr_omega, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
          · exact ⟨i, hilt, h1, h2⟩
          · rw [heq, htbq] at h1; cases h1
      sep_step -- q := q + 1
  · rw [DtaMaskAccInv_def] at hinv
    rcases hinv with ⟨hq_le, _, hres01, hres_iff⟩
    have hq_eq : q = A.numStates := by wr_omega
    subst hq_eq
    have hres_eq : res = if hS : S < 2 ^ A.numStates then (if A.project.accept ⟨S, hS⟩ = true then 1 else 0) else 0 := by
      simp only [hS_lt, ↓reduceDIte]
      have hacc_iff : A.project.accept ⟨S, hS_lt⟩ = true ↔
          ∃ i : Fin A.numStates, i.1 < A.numStates ∧ S.testBit i.1 = true ∧ A.accept i = true := by
        simp only [DTA.project, anyFin_eq_true, Bool.and_eq_true]
        exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, i.2, h1, h2⟩, fun ⟨i, _, h1, h2⟩ => ⟨i, h1, h2⟩⟩
      cases h : A.project.accept ⟨S, hS_lt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hres01 with rfl | rfl
        · rfl
        · exfalso; have := hacc_iff.mpr (hres_iff.mp rfl); rw [h] at this; cases this
      · simp only [↓reduceIte]
        exact hres_iff.mpr (hacc_iff.mp h)
    rw [hres_eq]
    sep_step -- return res

wram_def dtaBuildProjAcc (maskAccP : ℕ) (pAccIn, pAccOut, Q, pow2Q) {
  s := 0
  while s < pow2Q {
    a := maskAccP(pAccIn, Q, s)
    mem[pAccOut + s] := a
    s := s + 1
  }
  return 0
}

def dtaBuildProjAccSpec (ws : ℕ) : Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool))) where
  pre := fun ⟨_, _, A⟩ args =>
    ⨆ (pAccIn : ℕ) (pAccOut : ℕ),
      ⌜args = [pAccIn, pAccOut, A.numStates, 2 ^ A.numStates] ∧
        2 ^ A.numStates + A.numStates + 32 < 2 ^ ws⌝ *
      Assn.list pAccIn (acceptTableList A) *
      Assn.block pAccOut (2 ^ A.numStates)
  post := fun ⟨_, _, A⟩ args _ =>
    ⨆ (pAccIn : ℕ) (pAccOut : ℕ),
      ⌜args = [pAccIn, pAccOut, A.numStates, 2 ^ A.numStates]⌝ *
      Assn.list pAccIn (acceptTableList A) *
      Assn.list pAccOut (acceptTableList A.project)

private irreducible_def DtaProjAccInv {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (s : ℕ) (out : List ℕ) : Prop :=
  s ≤ 2 ^ A.numStates ∧ out.length = 2 ^ A.numStates ∧
  ∀ i < s, out.getD i 0 = (acceptTableList A.project).getD i 0

theorem dtaBuildProjAcc_meets {ws : ℕ} {prog : Program} {f maskAccP : ℕ}
    (hp : prog.procs[f]? = some (dtaBuildProjAcc maskAccP))
    (hmask : Meets ws prog maskAccP ((dtaMaskAcceptsSpec' ws).withCost fun ⟨_, _, A, _⟩ _ =>
      90 * A.numStates + 40)) :
    Meets ws prog f ((dtaBuildProjAccSpec ws).withCost fun ⟨_, _, A⟩ _ =>
      2 ^ A.numStates * (90 * A.numStates + 80) + 40) := by
  sep_enter ⟨σ, n, A⟩ with hws
  sep_apply (show Assn.block pAccOut (2 ^ A.numStates) =
    ⨆ out0 : List ℕ, ⌜out0.length = 2 ^ A.numStates⌝ * Assn.list pAccOut out0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpO_end : 0 < 2 ^ A.numStates → pAccOut + 2 ^ A.numStates ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- s := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pAccIn, pAccOut, A.numStates, 2 ^ A.numStates, st.1, st.2.2],
      DtaProjAccInv A st.1 st.2.1,
      (2 ^ A.numStates - st.1) * (90 * A.numStates + 80) + 12,
      [Assn.list pAccIn (acceptTableList A), Assn.list pAccOut st.2.1]⟩ : SInv))
    (fun st => 2 ^ A.numStates - st.1)
    from (0, out0, 0)
    with ⟨s, out, ra⟩
  · rw [DtaProjAccInv_def] at hinv
    rcases hinv with ⟨hs_le, hout_len, hprev⟩
    sep_step from ⟨σ, n, A, s⟩
    sep_step -- mem[pAccOut + s] := a
    have hinv' : DtaProjAccInv A (s + 1) (out.set s a) := by
      rw [DtaProjAccInv_def]
      refine ⟨by wr_omega, by simp [hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, ha,
          List.getD_eq_getElem _ _ (by simp [acceptTableList, DTA.project]; exact hcond)]
        simp only [hcond, ↓reduceDIte, acceptTableList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    sep_step -- s := s + 1
  · rw [DtaProjAccInv_def] at hinv
    rcases hinv with ⟨hs_le, hout_len, hprev⟩
    have hs_eq : s = 2 ^ A.numStates := by wr_omega
    subst hs_eq
    have hout_eq : out = acceptTableList A.project := by
      apply List.ext_getElem
      · simp [hout_len, acceptTableList, DTA.project]
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (acceptTableList A.project) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pAccOut out = Assn.list pAccOut (acceptTableList A.project) from congrArg _ hout_eq)
    sep_step -- return 0

end WramDTAProj

end MinorDecomp.Dyn
