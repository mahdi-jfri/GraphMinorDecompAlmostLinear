module

public import MinorDecomp.Dyn.WramDTAProjDelta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Projection Transition Table Driver (`dtaProjStep` & `dtaBuildProjDelta`)

Combines `dtaProjMarkRow` and `dtaPackAndClearHit` (`WramDTAProjDelta.lean`) to implement:
1. `dtaProjStep` (`O(Q² + 1)`): computes `(A.project.delta (a, decodeBits n v) Sl Sr).1`.
2. `dtaBuildProjDelta` (`O(σ · 2^n · 2^{2Q} · (Q² + 1))`): single flat loop filling
   `deltaTableList A.project`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAProjDriver

/-! ## 1. `dtaProjStep`: single transition of `A.project.delta` (`O(Q² + 1)`) -/

wram_def dtaProjStep (markRowP packP : ℕ) (pDelIn, pHit, Q, sym, Sl, Sr) {
  sym0 := 2 * sym
  sym1 := sym0 + 1
  base00 := sym0 * Q * Q
  base10 := sym1 * Q * Q
  ql := 0
  cur := Sl
  while ql < Q {
    bit := cur % 2
    if bit == 1 {
      b0 := base00 + ql * Q
      b1 := base10 + ql * Q
      _r := markRowP(pDelIn, pHit, Q, b0, b1, Sr)
    }
    cur := cur / 2
    ql := ql + 1
  }
  mask := packP(pHit, Q)
  return mask
}

def dtaProjStepModel (delIn : List ℕ) (Q sym Sl Sr : ℕ) : ℕ → List ℕ
  | 0 => List.replicate Q 0
  | k + 1 =>
    let prev := dtaProjStepModel delIn Q sym Sl Sr k
    if Sl.testBit k then
      dtaProjRowModel delIn Q ((2 * sym) * Q * Q + k * Q) ((2 * sym + 1) * Q * Q + k * Q) Sr prev Q
    else prev

lemma dtaProjStepModel_length (delIn : List ℕ) (Q sym Sl Sr : ℕ) :
    ∀ k, (dtaProjStepModel delIn Q sym Sl Sr k).length = Q
  | 0 => by simp [dtaProjStepModel]
  | k + 1 => by
    dsimp only [dtaProjStepModel]
    split_ifs
    · rw [dtaProjRowModel_length, dtaProjStepModel_length]
    · exact dtaProjStepModel_length delIn Q sym Sl Sr k

lemma dtaProjStepModel_getD_eq_one_iff (delIn : List ℕ) (Q sym Sl Sr : ℕ)
    (hvals : ∀ i < delIn.length, delIn.getD i 0 < Q)
    (hbound : (2 * sym + 1) * Q * Q + Q * Q ≤ delIn.length) :
    ∀ k ≤ Q, ∀ q < Q,
      (dtaProjStepModel delIn Q sym Sl Sr k).getD q 0 = 1 ↔
        ∃ ql < k, ∃ qr < Q,
          Sl.testBit ql = true ∧ Sr.testBit qr = true ∧
          (delIn.getD ((2 * sym) * Q * Q + ql * Q + qr) 0 = q ∨
           delIn.getD ((2 * sym + 1) * Q * Q + ql * Q + qr) 0 = q) := by
  intro k hk
  induction k with
  | zero =>
    intro q hq
    simp only [dtaProjStepModel, Nat.not_lt_zero, false_and, exists_false, iff_false]
    rw [List.getD_eq_getElem _ _ (by simp; exact hq), List.getElem_replicate]; wr_omega
  | succ k ih =>
    intro q hq
    have hk_le : k ≤ Q := by wr_omega
    have hb0 : (2 * sym) * Q * Q + k * Q + Q ≤ delIn.length := by
      have h1 : (k + 1) * Q ≤ Q * Q := Nat.mul_le_mul_right Q hk
      have h2 : (2 * sym) * Q * Q ≤ (2 * sym + 1) * Q * Q := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; wr_omega
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hb1 : (2 * sym + 1) * Q * Q + k * Q + Q ≤ delIn.length := by
      have h1 : (k + 1) * Q ≤ Q * Q := Nat.mul_le_mul_right Q hk
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    dsimp only [dtaProjStepModel]
    split_ifs with htb
    · rw [dtaProjRowModel_getD_eq_one_iff delIn Q _ _ Sr _ (dtaProjStepModel_length _ _ _ _ _ k)
        hvals hb0 hb1 Q le_rfl q hq, ih hk_le q hq]
      constructor
      · rintro (⟨ql, hql, qr, hqr, h1, h2, h3⟩ | ⟨qr, hqr, h2, h3⟩)
        · exact ⟨ql, by wr_omega, qr, hqr, h1, h2, h3⟩
        · exact ⟨k, by wr_omega, qr, hqr, htb, h2, h3⟩
      · rintro ⟨ql, hql, qr, hqr, h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hql) with hlt | rfl
        · exact Or.inl ⟨ql, hlt, qr, hqr, h1, h2, h3⟩
        · exact Or.inr ⟨qr, hqr, h2, h3⟩
    · rw [ih hk_le q hq]
      constructor
      · rintro ⟨ql, hql, qr, hqr, h1, h2, h3⟩; exact ⟨ql, by wr_omega, qr, hqr, h1, h2, h3⟩
      · rintro ⟨ql, hql, qr, hqr, h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hql) with hlt | rfl
        · exact ⟨ql, hlt, qr, hqr, h1, h2, h3⟩
        · exact absurd h1 htb

lemma packHitPrefix_dtaProjStepModel {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (a : Fin σ) (v : Fin (2 ^ n)) (Sl Sr : Fin (2 ^ A.numStates)) :
    packHitPrefix (dtaProjStepModel (deltaTableList A) A.numStates (a.1 * 2 ^ n + v.1) Sl.1 Sr.1 A.numStates)
      A.numStates = (A.project.delta (a, decodeBits n v) Sl Sr).1 := by
  rw [packHitPrefix_eq_packBits, deltaTableList_project_getElem A a v Sl Sr]
  congr 1
  funext q
  have hvals : ∀ i < (deltaTableList A).length, (deltaTableList A).getD i 0 < A.numStates := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact deltaTableList_lt A _ (List.getElem_mem hi)
  have hbound : (2 * (a.1 * 2 ^ n + v.1) + 1) * A.numStates * A.numStates + A.numStates * A.numStates ≤
      (deltaTableList A).length := by
    rw [length_deltaTableList]
    have hsym : a.1 * 2 ^ n + v.1 + 1 ≤ σ * 2 ^ n := by
      have := Nat.mul_le_mul_right (2 ^ n) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have h1 : 2 * (a.1 * 2 ^ n + v.1) + 2 ≤ σ * 2 ^ (n + 1) := by
      rw [Nat.pow_succ]; wr_nlinarith
    have h2 : (2 * (a.1 * 2 ^ n + v.1) + 2) * A.numStates * A.numStates ≤
        σ * (2 ^ (n + 1) * A.numStates * A.numStates) := by
      calc (2 * (a.1 * 2 ^ n + v.1) + 2) * A.numStates * A.numStates
          ≤ (σ * 2 ^ (n + 1)) * A.numStates * A.numStates := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact h1
        _ = σ * (2 ^ (n + 1) * A.numStates * A.numStates) := by ring
    wr_linarith
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,
    dtaProjStepModel_getD_eq_one_iff _ _ _ _ _ hvals hbound A.numStates le_rfl q.1 q.2]
  simp only [anyFin_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ql, hql, qr, hqr, h1, h2, h3⟩
    exact ⟨⟨ql, hql⟩, ⟨qr, hqr⟩, ⟨h1, h2⟩, h3⟩
  · rintro ⟨ql, qr, ⟨h1, h2⟩, h3⟩
    exact ⟨ql.1, ql.2, qr.1, qr.2, h1, h2, h3⟩

def dtaProjStepSpec (ws : ℕ) :
    Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool)) × ℕ × ℕ × ℕ) where
  pre := fun ⟨σ, n, A, sym, Sl, Sr⟩ args =>
    ⨆ (pDelIn : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pHit, A.numStates, sym, Sl, Sr] ∧
        sym < σ * 2 ^ n ∧ Sl < 2 ^ A.numStates ∧ Sr < 2 ^ A.numStates ∧
        (deltaTableList A).length + 2 ^ A.numStates + A.numStates + 64 < 2 ^ ws⌝ *
      Assn.list pDelIn (deltaTableList A) *
      Assn.list pHit (List.replicate A.numStates 0)
  post := fun ⟨_, _, A, sym, Sl, Sr⟩ args mask =>
    ⨆ (pDelIn : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pHit, A.numStates, sym, Sl, Sr] ∧
        mask = (deltaTableList A.project).getD
          (sym * (2 ^ A.numStates * 2 ^ A.numStates) + Sl * 2 ^ A.numStates + Sr) 0⌝ *
      Assn.list pDelIn (deltaTableList A) *
      Assn.list pHit (List.replicate A.numStates 0)

private irreducible_def DtaProjStepInv {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (sym Sl Sr ql cur : ℕ) (hitCur : List ℕ) : Prop :=
  ql ≤ A.numStates ∧ cur = Sl / 2 ^ ql ∧
  hitCur = dtaProjStepModel (deltaTableList A) A.numStates sym Sl Sr ql

set_option maxHeartbeats 600000 in
theorem dtaProjStep_meets {ws : ℕ} {prog : Program} {f markRowP packP : ℕ}
    (hp : prog.procs[f]? = some (dtaProjStep markRowP packP))
    (hrow : Meets ws prog markRowP ((dtaProjMarkRowSpec ws).withCost fun d _ => 110 * d.Q + 40))
    (hpack : Meets ws prog packP ((dtaPackAndClearHitSpec ws).withCost fun hit _ => 110 * hit.length + 40)) :
    Meets ws prog f ((dtaProjStepSpec ws).withCost fun ⟨_, _, A, _, _, _⟩ _ =>
      A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 120) := by
  sep_enter ⟨σ, n, A, sym, Sl, Sr⟩ with hsym_lt hSl_lt hSr_lt hws
  sep_words
  wr_set Q := A.numStates
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hQ_pos : 0 < Q := A.init.pos
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have ha_lt : sym / 2 ^ n < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
  have hv_lt : sym % 2 ^ n < 2 ^ n := Nat.mod_lt sym hpow_pos
  have hsym_eq : sym / 2 ^ n * 2 ^ n + sym % 2 ^ n = sym := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
  have hbound : (2 * sym + 1) * Q * Q + Q * Q ≤ (deltaTableList A).length := by
    rw [length_deltaTableList]
    have h1 : 2 * sym + 2 ≤ σ * 2 ^ (n + 1) := by rw [Nat.pow_succ]; wr_nlinarith
    have h2 : (2 * sym + 2) * Q * Q ≤ σ * (2 ^ (n + 1) * Q * Q) := by
      calc (2 * sym + 2) * Q * Q ≤ (σ * 2 ^ (n + 1)) * Q * Q := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact h1
        _ = σ * (2 ^ (n + 1) * Q * Q) := by ring
    wr_linarith
  have h2sym_le : 2 * sym + 1 ≤ (2 * sym + 1) * Q * Q := by
    have h1 : 2 * sym + 1 ≤ (2 * sym + 1) * Q := Nat.le_mul_of_pos_right _ hQ_pos
    have h2 : (2 * sym + 1) * Q ≤ (2 * sym + 1) * Q * Q := Nat.le_mul_of_pos_right _ hQ_pos
    wr_omega
  have h2symQ_le : (2 * sym + 1) * Q ≤ (2 * sym + 1) * Q * Q := Nat.le_mul_of_pos_right _ hQ_pos
  have h2sym0Q_le : (2 * sym) * Q ≤ (2 * sym + 1) * Q := Nat.mul_le_mul_right Q (by wr_omega)
  have h2sym0QQ_le : (2 * sym) * Q * Q ≤ (2 * sym + 1) * Q * Q :=
    Nat.mul_le_mul_right Q h2sym0Q_le
  have hb00_ws : 2 * sym * Q * Q < 2 ^ ws := by wr_omega
  have hb10_ws : (2 * sym + 1) * Q * Q < 2 ^ ws := by wr_omega
  sep_step -- sym0 := 2 * sym
  sep_step -- sym1 := sym0 + 1
  sep_step -- base00 := sym0 * Q * Q
  sep_step -- base10 := sym1 * Q * Q
  sep_step -- ql := 0
  sep_step -- cur := Sl
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pDelIn, pHit, Q, sym, Sl, Sr, 2 * sym, 2 * sym + 1,
        (2 * sym) * Q * Q, (2 * sym + 1) * Q * Q, st.1, st.2.1,
        st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2, 0],
      DtaProjStepInv A sym Sl Sr st.1 st.2.1 st.2.2.1,
      (Q - st.1) * (110 * Q + 120) + 110 * Q + 60,
      [Assn.list pDelIn (deltaTableList A), Assn.list pHit st.2.2.1]⟩ : SInv))
    (fun st => Q - st.1)
    from (0, Sl, List.replicate Q 0, 0, 0, 0, 0)
    with ⟨ql, cur, hitCur, rbit, rb0, rb1, rr⟩
  · rw [DtaProjStepInv_def] at hinv
    rcases hinv with ⟨hql_le, hcur_eq, hhit_eq⟩
    have hhc_len : hitCur.length = Q := by rw [hhit_eq, dtaProjStepModel_length]
    have hcur_div2 : cur / 2 = Sl / 2 ^ (ql + 1) := by
      rw [hcur_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have htb_iff : Sl.testBit ql = true ↔ cur % 2 = 1 := by
      rw [testBit_eq_true_iff_div_mod, hcur_eq]
    have hqlQ_le : ql * Q + Q ≤ Q * Q := by
      have := Nat.mul_le_mul_right Q (show ql + 1 ≤ Q by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    sep_step -- bit := cur % 2
    sep_step -- if bit == 1
    · have htb : Sl.testBit ql = true := htb_iff.mpr (by assumption)
      sep_step -- seq_assoc
      sep_step -- b0 := base00 + ql * Q
      sep_step -- seq_assoc
      sep_step -- b1 := base10 + ql * Q
      have hdel_lt : ∀ x ∈ deltaTableList A, x < Q := deltaTableList_lt A
      sep_step from (DtaProjRowIn.mk (deltaTableList A) hitCur Q
        ((2 * sym) * Q * Q + ql * Q) ((2 * sym + 1) * Q * Q + ql * Q) Sr)
      sep_step -- cur := cur / 2
      have hinv' : DtaProjStepInv A sym Sl Sr (ql + 1) (cur / 2)
          (dtaProjRowModel (deltaTableList A) Q ((2 * sym) * Q * Q + ql * Q)
            ((2 * sym + 1) * Q * Q + ql * Q) Sr hitCur Q) := by
        rw [DtaProjStepInv_def]
        refine ⟨by wr_omega, hcur_div2, ?_⟩
        dsimp only [dtaProjStepModel]
        simp only [htb, ↓reduceIte, ← hhit_eq]; rfl
      sep_step -- ql := ql + 1
    · have htb : Sl.testBit ql = false := by
        cases h : Sl.testBit ql
        · rfl
        · exfalso; have := htb_iff.mp h; wr_omega
      sep_step -- skip
      sep_step -- cur := cur / 2
      have hinv' : DtaProjStepInv A sym Sl Sr (ql + 1) (cur / 2) hitCur := by
        rw [DtaProjStepInv_def]
        refine ⟨by wr_omega, hcur_div2, ?_⟩
        dsimp only [dtaProjStepModel]
        simp only [htb, Bool.false_eq_true, ↓reduceIte, ← hhit_eq]
      sep_step -- ql := ql + 1
  · rw [DtaProjStepInv_def] at hinv
    rcases hinv with ⟨hql_le, _, hhit_eq⟩
    have hql_eq : ql = Q := by wr_omega
    subst hql_eq
    have hhc_len : hitCur.length = Q := by rw [hhit_eq, dtaProjStepModel_length]
    have hpack_ws : 2 ^ hitCur.length + hitCur.length + 32 < 2 ^ ws := by rw [hhc_len]; wr_omega
    sep_step from hitCur
    have hmask_eq : mask = (deltaTableList A.project).getD
        (sym * (2 ^ Q * 2 ^ Q) + Sl * 2 ^ Q + Sr) 0 := by
      rw [hmask, hhc_len, hhit_eq]
      have hpack1 := packHitPrefix_dtaProjStepModel A ⟨sym / 2 ^ n, ha_lt⟩ ⟨sym % 2 ^ n, hv_lt⟩
        ⟨Sl, hSl_lt⟩ ⟨Sr, hSr_lt⟩
      simp only [hsym_eq] at hpack1
      rw [hpack1]
      have hP_pos : 0 < 2 ^ Q := Nat.two_pow_pos Q
      have hidx_lt : sym * (2 ^ Q * 2 ^ Q) + Sl * 2 ^ Q + Sr < (deltaTableList A.project).length := by
        rw [length_deltaTableList]; dsimp only [DTA.project]
        have h1 : Sl * 2 ^ Q + Sr < 2 ^ Q * 2 ^ Q := by
          have := Nat.mul_le_mul_right (2 ^ Q) (show Sl + 1 ≤ 2 ^ Q by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have h2 := Nat.mul_le_mul_right (2 ^ Q * 2 ^ Q) (show sym + 1 ≤ σ * 2 ^ n by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h2
        have h3 : σ * (2 ^ n * 2 ^ A.numStates * 2 ^ A.numStates) = σ * 2 ^ n * (2 ^ Q * 2 ^ Q) := by
          dsimp only [Q]; ring
        rw [h3]; wr_omega
      rw [List.getD_eq_getElem _ _ hidx_lt]
      have hget := deltaTableList_getElem_av A.project ⟨sym / 2 ^ n, ha_lt⟩ ⟨sym % 2 ^ n, hv_lt⟩
        ⟨Sl, hSl_lt⟩ ⟨Sr, hSr_lt⟩
      have hidx_eq : (sym / 2 ^ n * 2 ^ n + sym % 2 ^ n) * A.project.numStates * A.project.numStates +
          Sl * A.project.numStates + Sr = sym * (2 ^ Q * 2 ^ Q) + Sl * 2 ^ Q + Sr := by
        rw [hsym_eq]; dsimp only [DTA.project, Q]; ring
      simp only [hidx_eq] at hget
      exact hget.symm
    sep_apply (show Assn.list pHit (List.replicate hitCur.length 0) =
      Assn.list pHit (List.replicate Q 0) by rw [hhc_len])
    rw [hmask_eq]
    sep_step -- return mask
  · rw [DtaProjStepInv_def]; exact ⟨Nat.zero_le _, by simp, rfl⟩

/-! ## 2. `dtaBuildProjDelta`: flat transition table of `A.project` -/

wram_def dtaBuildProjDelta (stepP : ℕ) (pDelIn, pDelOut, pHit, Q, pow2Q, symCount) {
  PP := pow2Q * pow2Q
  tot := symCount * PP
  idx := 0
  while idx < tot {
    sym := idx / PP
    rem := idx % PP
    Sl := rem / pow2Q
    Sr := rem % pow2Q
    m := stepP(pDelIn, pHit, Q, sym, Sl, Sr)
    mem[pDelOut + idx] := m
    idx := idx + 1
  }
  return 0
}

def dtaBuildProjDeltaSpec (ws : ℕ) : Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin (n + 1) → Bool))) where
  pre := fun ⟨σ, n, A⟩ args =>
    ⨆ (pDelIn : ℕ) (pDelOut : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pDelOut, pHit, A.numStates, 2 ^ A.numStates, σ * 2 ^ n] ∧
        σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) + (deltaTableList A).length +
          2 ^ A.numStates * 2 ^ A.numStates + A.numStates + 64 < 2 ^ ws⌝ *
      Assn.list pDelIn (deltaTableList A) *
      Assn.block pDelOut (σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates)) *
      Assn.list pHit (List.replicate A.numStates 0)
  post := fun ⟨σ, n, A⟩ args _ =>
    ⨆ (pDelIn : ℕ) (pDelOut : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pDelOut, pHit, A.numStates, 2 ^ A.numStates, σ * 2 ^ n]⌝ *
      Assn.list pDelIn (deltaTableList A) *
      Assn.list pDelOut (deltaTableList A.project) *
      Assn.list pHit (List.replicate A.numStates 0)

private irreducible_def DtaProjDelInv {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (idx : ℕ) (out : List ℕ) : Prop :=
  idx ≤ σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) ∧
  out.length = σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList A.project).getD i 0

set_option maxHeartbeats 600000 in
theorem dtaBuildProjDelta_meets {ws : ℕ} {prog : Program} {f stepP : ℕ}
    (hp : prog.procs[f]? = some (dtaBuildProjDelta stepP))
    (hstep : Meets ws prog stepP ((dtaProjStepSpec ws).withCost fun ⟨_, _, A, _, _, _⟩ _ =>
      A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 120)) :
    Meets ws prog f ((dtaBuildProjDeltaSpec ws).withCost fun ⟨σ, n, A⟩ _ =>
      σ * 2 ^ n * (2 ^ A.numStates * 2 ^ A.numStates) *
        (A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200) + 80) := by
  sep_enter ⟨σ, n, A⟩ with hws
  wr_set Q := A.numStates
  wr_set P := 2 ^ Q
  sep_apply (show Assn.block pDelOut (σ * 2 ^ n * (P * P)) =
    ⨆ out0 : List ℕ, ⌜out0.length = σ * 2 ^ n * (P * P)⌝ * Assn.list pDelOut out0 from rfl)
  sep_words
  have h64_ws : 64 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hP_pos : 0 < P := Nat.two_pow_pos Q
  have hPP_pos : 0 < P * P := Nat.mul_pos hP_pos hP_pos
  have hP_le_PP : P ≤ P * P := Nat.le_mul_of_pos_right P hP_pos
  have hpO_end : 0 < σ * 2 ^ n * (P * P) → pDelOut + σ * 2 ^ n * (P * P) ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  wr_set stepC := Q * (110 * Q + 120) + 110 * Q + 200
  sep_step -- PP := pow2Q * pow2Q
  sep_step -- tot := symCount * PP
  subst htot
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pDelIn, pDelOut, pHit, Q, P, σ * 2 ^ n, P * P, σ * 2 ^ n * (P * P), st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      DtaProjDelInv A st.1 st.2.1,
      (σ * 2 ^ n * (P * P) - st.1) * stepC + 12,
      [Assn.list pDelIn (deltaTableList A), Assn.list pDelOut st.2.1, Assn.list pHit (List.replicate Q 0)]⟩ : SInv))
    (fun st => σ * 2 ^ n * (P * P) - st.1)
    from (0, out0, 0, 0, 0, 0, 0)
    with ⟨idx, out, rsym, rrem, rSl, rSr, rm⟩
  · rw [DtaProjDelInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    change idx ≤ σ * 2 ^ n * (P * P) at hidx_le
    change out.length = σ * 2 ^ n * (P * P) at hout_len
    wr_set sym0 := idx / (P * P)
    wr_set rem0 := idx % (P * P)
    wr_set Sl0 := rem0 / P
    wr_set Sr0 := rem0 % P
    have hsym_lt : sym0 < σ * 2 ^ n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcond)
    have hrem_lt : rem0 < P * P := Nat.mod_lt idx hPP_pos
    have hSl_lt : Sl0 < P := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
    have hSr_lt : Sr0 < P := Nat.mod_lt rem0 hP_pos
    have hidx_eq : sym0 * (P * P) + Sl0 * P + Sr0 = idx := by
      have h1 : sym0 * (P * P) + rem0 = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx (P * P)
      have h2 : Sl0 * P + Sr0 = rem0 := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem0 P
      wr_omega
    sep_step -- sym := idx / PP
    sep_step -- rem := idx % PP
    subst hsym; subst hrem
    sep_step -- Sl := rem / pow2Q
    sep_step -- Sr := rem % pow2Q
    sep_step from ⟨σ, n, A, sym0, Sl0, Sr0⟩
    sep_step -- mem[pDelOut + idx] := m
    have hinv' : DtaProjDelInv A (idx + 1) (out.set idx m) := by
      rw [DtaProjDelInv_def]
      refine ⟨by change idx + 1 ≤ σ * 2 ^ n * (P * P); wr_omega,
        by rw [List.length_set, hout_len], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hout_len]; wr_omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hprev i hilt
      · rw [List.getElem_set_self, hm]
        change (deltaTableList A.project).getD (sym0 * (P * P) + Sl0 * P + Sr0) 0 = _
        rw [hidx_eq]
    have hcr_Z : ((σ : ℤ) * 2 ^ n * ((P : ℤ) * (P : ℤ)) - (idx : ℤ)) * (stepC : ℤ) =
        ((σ : ℤ) * 2 ^ n * ((P : ℤ) * (P : ℤ)) - ((idx + 1 : ℕ) : ℤ)) * (stepC : ℤ) +
          ((A.numStates * (110 * A.numStates + 120) + 110 * A.numStates + 200 : ℕ) : ℤ) := by
      dsimp only [stepC, Q]; push_cast; ring
    sep_step -- idx := idx + 1
  · rw [DtaProjDelInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    change idx ≤ σ * 2 ^ n * (P * P) at hidx_le
    change out.length = σ * 2 ^ n * (P * P) at hout_len
    have hidx_eq : idx = σ * 2 ^ n * (P * P) := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList A.project := by
      apply List.ext_getElem
      · rw [length_deltaTableList]; dsimp only [DTA.project]; rw [hout_len]; ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList A.project) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelOut out = Assn.list pDelOut (deltaTableList A.project) from congrArg _ hout_eq)
    sep_step -- return 0
  · rw [DtaProjDelInv_def]; exact ⟨Nat.zero_le _, h, fun _ hi => by wr_omega⟩

end WramDTAProjDriver

end MinorDecomp.Dyn
