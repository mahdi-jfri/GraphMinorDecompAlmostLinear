module

public import MinorDecomp.Mso.DtaAtomic
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime Word-RAM combinator DTA builders (`DtaComb`)

This file implements parameter-free deterministic Word-RAM procedures that materialize the
transition and acceptance tables for the three DTA closure operations in the RPN evaluator:

1. `dtaNegWram`: in-place complement `A.neg`.
2. `dtaAndWram`: product automaton `A.and B`.
3. `projMaskWram`, `projAccWram`, `dtaProjectWram`: subset-construction projection `A.project`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Bit-packing and projection arithmetic lemmas -/

theorem decodeBits_two_mul {nv v : ℕ} (hv : v < 2 ^ nv) :
    decodeBits (nv + 1) ⟨2 * v, by rw [Nat.pow_succ]; wr_omega⟩ =
      Fin.cons false (decodeBits nv ⟨v, hv⟩) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [decodeBits, Nat.testBit_zero]
  · intro j
    simp [decodeBits, Nat.testBit_succ, Nat.mul_div_right _ (by wr_omega : 0 < 2)]

theorem decodeBits_two_mul_add_one {nv v : ℕ} (hv : v < 2 ^ nv) :
    decodeBits (nv + 1) ⟨2 * v + 1, by rw [Nat.pow_succ]; wr_omega⟩ =
      Fin.cons true (decodeBits nv ⟨v, hv⟩) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [decodeBits, Nat.testBit_zero]
  · intro j
    have hdiv : (2 * v + 1) / 2 = v := by wr_omega
    simp [decodeBits, Nat.testBit_succ, hdiv]

theorem project_init_val {σ nv : ℕ} (A : DTA (Fin σ × (Fin (nv + 1) → Bool))) :
    A.project.init.1 = 2 ^ A.init.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (packBits fun q : Fin A.numStates => decide (q = A.init)).testBit i = (2 ^ A.init.1).testBit i
  rw [Nat.testBit_two_pow]
  by_cases hi : i < A.numStates
  · have htb := testBit_packBits (fun q : Fin A.numStates => decide (q = A.init)) ⟨i, hi⟩
    simpa [Fin.ext_iff, eq_comm] using htb
  · have hlt1 : packBits (fun q : Fin A.numStates => decide (q = A.init)) < 2 ^ i :=
      lt_of_lt_of_le (packBits_lt _) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    rw [Nat.testBit_lt_two_pow hlt1]
    have hne : A.init.1 ≠ i := by have := A.init.2; wr_omega
    simp [hne]

theorem or_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n :=
  Nat.or_lt_two_pow ha hb

theorem testBit_or_one_shl (mask q k : ℕ) :
    (mask ||| (1 <<< q)).testBit k = (mask.testBit k || decide (q = k)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem one_shl_lt_two_pow {q n : ℕ} (hq : q < n) : 1 <<< q < 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by wr_omega) hq

/-! ## 2. In-place complement (`dtaNegWram`) -/

/-- Flip `acceptTableList A` in place to `acceptTableList A.neg`. -/
wram_def dtaNegWram (Q, accAddr) {
  for q in 0 .. Q {
    v := mem[accAddr + q]
    mem[accAddr + q] := 1 - v
  }
  return 0
}

def dtaNegSpec (w : ℕ) : Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin nv → Bool))) where
  pre := fun ⟨_σ, _nv, A⟩ args =>
    ⨆ accAddr : ℕ,
      ⌜args = [A.numStates, accAddr] ∧
        accAddr + A.numStates < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list accAddr (acceptTableList A) *
      $ ((40 * A.numStates + 40 : ℕ) : ℤ)
  post := fun ⟨_σ, _nv, A⟩ args v =>
    ⨆ accAddr : ℕ,
      ⌜args = [A.numStates, accAddr] ∧ v = 0⌝ *
      Assn.list accAddr (acceptTableList A.neg)

theorem dtaNegWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dtaNegWram) :
    Meets w p f (dtaNegSpec w) := by
  sep_enter ⟨σ, nv, A⟩ with haccw hw10
  dsimp only [dtaNegSpec] at *
  wr_set Q := A.numStates
  have hlenA : (acceptTableList A).length = Q := length_acceptTableList A
  have hlenN : (acceptTableList A.neg).length = Q := length_acceptTableList A.neg
  sep_words
  sep_for (fun q (st : List ℕ × ℕ) =>
    ⟨[Q, accAddr, q, st.2],
      q ≤ Q ∧ st.1.length = Q ∧
      (∀ j < q, st.1.getD j 0 = (acceptTableList A.neg).getD j 0) ∧
      (∀ j, q ≤ j → j < Q → st.1.getD j 0 = (acceptTableList A).getD j 0),
      30 * (Q - q) + 20,
      [Assn.list accAddr st.1]⟩)
    with ⟨buf, v0⟩
  · sep_step
    have hcur : buf[q]'(by wr_omega) = (acceptTableList A)[q]'(by wr_omega) := by
      have h := hinv_3 q le_rfl hhi
      rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
    have hcur_eq : buf[q]'(by wr_omega) = if A.accept ⟨q, hhi⟩ then 1 else 0 := by
      rw [hcur, getElem_acceptTableList A ⟨q, hhi⟩]
    have hv_le1 : buf[q]'(by wr_omega) ≤ 1 := by rw [hcur_eq]; split_ifs <;> wr_omega
    have hnew : 1 - buf[q]'(by wr_omega) = (acceptTableList A.neg)[q]'(by wr_omega) := by
      rw [hcur_eq, getElem_acceptTableList A.neg ⟨q, hhi⟩]
      change 1 - (if A.accept ⟨q, hhi⟩ then 1 else 0) = if !A.accept ⟨q, hhi⟩ then 1 else 0
      cases A.accept ⟨q, hhi⟩ <;> rfl
    have h1 := list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hnew
    have h2 : ∀ j, q + 1 ≤ j → j < Q →
        (buf.set q (1 - buf[q]'(by wr_omega))).getD j 0 = (acceptTableList A).getD j 0 := by
      intro j hj hjQ
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_ne (by wr_omega)]
      have h := hinv_3 j (by wr_omega) hjQ
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h
    sep_step
  · have hbuf_eq : buf = acceptTableList A.neg :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hlenN] using hinv_2)
    subst hbuf_eq
    sep_run

/-! ## 3. Product automaton (`andStepWram`, `dtaAndWram`) -/

/-- Compute one transition entry of `A.and B` from the tables of `A` and `B`. -/
wram_def andStepWram (qA, qB, tblA, tblB, qqA, totA, qqB, totB, a, v, ql, qr) {
  qlA := ql / qB
  qlB := ql % qB
  qrA := qr / qB
  qrB := qr % qB
  iA := a * totA + v * qqA + qlA * qA + qrA
  iB := a * totB + v * qqB + qlB * qB + qrB
  nA := mem[tblA + iA]
  nB := mem[tblB + iB]
  return nA * qB + nB
}

def andStepSpec (w : ℕ) :
    Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin nv → Bool)) × DTA (Fin σ × (Fin nv → Bool)) ×
      Fin σ × ℕ × ℕ × ℕ) where
  pre := fun ⟨σ, nv, A, B, a, v, ql, qr⟩ args =>
    let qA := A.numStates
    let qB := B.numStates
    ⨆ (tblA : ℕ) (tblB : ℕ),
      ⌜args = [qA, qB, tblA, tblB, qA * qA, 2 ^ nv * (qA * qA),
          qB * qB, 2 ^ nv * (qB * qB), a.1, v, ql, qr] ∧
        v < 2 ^ nv ∧ ql < qA * qB ∧ qr < qA * qB ∧
        qA * qB < 2 ^ w ∧
        tblA + σ * (2 ^ nv * qA * qA) < 2 ^ w ∧
        tblB + σ * (2 ^ nv * qB * qB) < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list tblB (deltaTableList B) *
      $ (120 : ℤ)
  post := fun ⟨_σ, nv, A, B, a, v, ql, qr⟩ args res =>
    let qA := A.numStates
    let qB := B.numStates
    ⨆ (tblA : ℕ) (tblB : ℕ),
      ⌜args = [qA, qB, tblA, tblB, qA * qA, 2 ^ nv * (qA * qA),
          qB * qB, 2 ^ nv * (qB * qB), a.1, v, ql, qr] ∧
        ∀ (hv : v < 2 ^ nv) (hql : ql < qA * qB) (hqr : qr < qA * qB),
          res = ((A.and B).delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql, hql⟩ ⟨qr, hqr⟩).1⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list tblB (deltaTableList B)

private theorem andStep_idx_lt {σ nv Q a v ql qr : ℕ} (ha : a < σ) (hv : v < 2 ^ nv)
    (hql : ql < Q) (hqr : qr < Q) :
    a * (2 ^ nv * (Q * Q)) + v * (Q * Q) + ql * Q + qr < σ * (2 ^ nv * Q * Q) ∧
    a * (2 ^ nv * (Q * Q)) + v * (Q * Q) + ql * Q + qr =
      a * (2 ^ nv * Q * Q) + ((v * Q + ql) * Q + qr) := by
  have heq : a * (2 ^ nv * (Q * Q)) + v * (Q * Q) + ql * Q + qr =
      a * (2 ^ nv * Q * Q) + ((v * Q + ql) * Q + qr) := by ring
  refine ⟨?_, heq⟩
  rw [heq]
  have h1 : (v * Q + ql) * Q + qr < 2 ^ nv * Q * Q := by
    have hv1 : v * Q + ql + 1 ≤ 2 ^ nv * Q := by
      have := Nat.mul_le_mul_right Q (show v + 1 ≤ 2 ^ nv by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hv2 := Nat.mul_le_mul_right Q hv1
    rw [Nat.add_mul, Nat.one_mul] at hv2; wr_omega
  have ha1 := Nat.mul_le_mul_right (2 ^ nv * Q * Q) (show a + 1 ≤ σ by wr_omega)
  rw [Nat.add_mul, Nat.one_mul] at ha1; wr_omega

theorem andStepWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some andStepWram) :
    Meets w p f (andStepSpec w) := by
  sep_enter ⟨σ, nv, A, B, a, v, ql, qr⟩ with hv hql hqr hQ_w htblAw htblBw hw100
  dsimp only [andStepSpec] at *
  wr_set qA := A.numStates
  wr_set qB := B.numStates
  have hqB_pos : 0 < qB := B.init.pos
  have hdtA_len : (deltaTableList A).length = σ * (2 ^ nv * qA * qA) := length_deltaTableList A
  have hdtB_len : (deltaTableList B).length = σ * (2 ^ nv * qB * qB) := length_deltaTableList B
  have hqlA : ql / qB < qA := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hql)
  have hqlB : ql % qB < qB := Nat.mod_lt ql hqB_pos
  have hqrA : qr / qB < qA := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hqr)
  have hqrB : qr % qB < qB := Nat.mod_lt qr hqB_pos
  obtain ⟨hiA_lt, hiA_eq⟩ := andStep_idx_lt a.2 hv hqlA hqrA
  obtain ⟨hiB_lt, hiB_eq⟩ := andStep_idx_lt a.2 hv hqlB hqrB
  have hA_bound : a.1 * (2 ^ nv * (qA * qA)) + v * (qA * qA) + (ql / qB) * qA + qr / qB < 2 ^ w := by wr_omega
  have hB_bound : a.1 * (2 ^ nv * (qB * qB)) + v * (qB * qB) + (ql % qB) * qB + qr % qB < 2 ^ w := by wr_omega
  have hgetA : (deltaTableList A)[a.1 * (2 ^ nv * (qA * qA)) + v * (qA * qA) + (ql / qB) * qA + qr / qB]'(by wr_omega) =
      (A.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql / qB, hqlA⟩ ⟨qr / qB, hqrA⟩).1 := by
    simpa only [hiA_eq] using getElem_deltaTableList A a ⟨v, hv⟩ ⟨ql / qB, hqlA⟩ ⟨qr / qB, hqrA⟩
  have hgetB : (deltaTableList B)[a.1 * (2 ^ nv * (qB * qB)) + v * (qB * qB) + (ql % qB) * qB + qr % qB]'(by wr_omega) =
      (B.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql % qB, hqlB⟩ ⟨qr % qB, hqrB⟩).1 := by
    simpa only [hiB_eq] using getElem_deltaTableList B a ⟨v, hv⟩ ⟨ql % qB, hqlB⟩ ⟨qr % qB, hqrB⟩
  have hA5 : a.1 * (2 ^ nv * (qA * qA)) + v * (qA * qA) + ql / qB * qA < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hA_bound
  have hA4 : a.1 * (2 ^ nv * (qA * qA)) + v * (qA * qA) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hA5
  have hA1 : a.1 * (2 ^ nv * (qA * qA)) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hA4
  have hA2 : v * (qA * qA) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hA4
  have hA3 : ql / qB * qA < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hA5
  have hB5 : a.1 * (2 ^ nv * (qB * qB)) + v * (qB * qB) + ql % qB * qB < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hB_bound
  have hB4 : a.1 * (2 ^ nv * (qB * qB)) + v * (qB * qB) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hB5
  have hB1 : a.1 * (2 ^ nv * (qB * qB)) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hB4
  have hB2 : v * (qB * qB) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hB4
  have hB3 : ql % qB * qB < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hB5
  sep_words
  sep_step; subst qlA
  sep_step; subst qlB
  sep_step; subst qrA
  sep_step; subst qrB
  sep_step
  have hiA_lt' : iA < (deltaTableList A).length := by rw [hiA, hdtA_len]; exact hiA_lt
  have hiA_w : tblA + iA < 2 ^ w := by rw [hiA]; wr_omega
  sep_step
  have hiB_lt' : iB < (deltaTableList B).length := by rw [hiB, hdtB_len]; exact hiB_lt
  have hiB_w : tblB + iB < 2 ^ w := by rw [hiB]; wr_omega
  sep_step
  have hnA_eq : nA = (A.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql / qB, hqlA⟩ ⟨qr / qB, hqrA⟩).1 := by
    rw [hnA]; simpa only [hiA] using hgetA
  sep_step
  have hnB_eq : nB = (B.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql % qB, hqlB⟩ ⟨qr % qB, hqrB⟩).1 := by
    rw [hnB]; simpa only [hiB] using hgetB
  have hpair_lt' : nA * qB + nB < qA * qB := by
    rw [hnA_eq, hnB_eq]
    exact (DTA.pairFin (A.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql / qB, hqlA⟩ ⟨qr / qB, hqrA⟩)
      (B.delta (a, decodeBits nv ⟨v, hv⟩) ⟨ql % qB, hqlB⟩ ⟨qr % qB, hqrB⟩)).2
  have hmul_w : nA * qB < 2 ^ w := by wr_omega
  have hadd_w : nA * qB + nB < 2 ^ w := by wr_omega
  clear hA1 hA2 hA3 hA4 hA5 hB1 hB2 hB3 hB4 hB5 hA_bound hB_bound hiA_lt hiB_lt hgetA hgetB
  sep_run
  intro hv' hql' hqr'
  rw [hnA_eq, hnB_eq]
  simp only [DTA.and, DTA.pairFin, DTA.fstFin, DTA.sndFin]; rfl

/-- Build `A.and B` at `out` from the tables of `A` and `B`. -/
wram_def dtaAndWram (stepP : ℕ) (sigma, V, qA, qB, tblA, accA, tblB, accB, out) {
  Q := qA * qB
  qq := Q * Q
  tot := V * qq
  deltaLen := sigma * tot
  qqA := qA * qA
  totA := V * qqA
  qqB := qB * qB
  totB := V * qqB
  for idx in 0 .. deltaLen {
    a := idx / tot
    rem1 := idx % tot
    v := rem1 / qq
    rem2 := rem1 % qq
    ql := rem2 / Q
    qr := rem2 % Q
    val := stepP(qA, qB, tblA, tblB, qqA, totA, qqB, totB, a, v, ql, qr)
    mem[out + idx] := val
  }
  for q in 0 .. Q {
    qa := q / qB
    qb := q % qB
    aa := mem[accA + qa]
    ab := mem[accB + qb]
    mem[out + deltaLen + q] := aa * ab
  }
  return 0
}

def dtaAndSpec (w : ℕ) :
    Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin nv → Bool)) × DTA (Fin σ × (Fin nv → Bool))) where
  pre := fun ⟨σ, nv, A, B⟩ args =>
    let Q := A.numStates * B.numStates
    let deltaLen := σ * (2 ^ nv * Q * Q)
    ⨆ (tblA : ℕ) (accA : ℕ) (tblB : ℕ) (accB : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, A.numStates, B.numStates, tblA, accA, tblB, accB, out] ∧
        0 < σ ∧
        out + deltaLen + Q < 2 ^ w ∧
        tblA + σ * (2 ^ nv * A.numStates * A.numStates) < 2 ^ w ∧
        accA + A.numStates < 2 ^ w ∧
        tblB + σ * (2 ^ nv * B.numStates * B.numStates) < 2 ^ w ∧
        accB + B.numStates < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list accA (acceptTableList A) *
      Assn.list tblB (deltaTableList B) *
      Assn.list accB (acceptTableList B) *
      Assn.free out (deltaLen + Q) *
      $ ((260 * deltaLen + 90 * Q + 200 : ℕ) : ℤ)
  post := fun ⟨σ, nv, A, B⟩ args v =>
    let Q := A.numStates * B.numStates
    let deltaLen := σ * (2 ^ nv * Q * Q)
    ⨆ (tblA : ℕ) (accA : ℕ) (tblB : ℕ) (accB : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, A.numStates, B.numStates, tblA, accA, tblB, accB, out] ∧ v = 0⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list accA (acceptTableList A) *
      Assn.list tblB (deltaTableList B) *
      Assn.list accB (acceptTableList B) *
      Assn.list out (deltaTableList (A.and B)) *
      Assn.list (out + deltaLen) (acceptTableList (A.and B))

set_option maxHeartbeats 600000 in
theorem dtaAndWram_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dtaAndWram stepP))
    (hstep : Meets w p stepP (andStepSpec w)) :
    Meets w p f (dtaAndSpec w) := by
  sep_enter ⟨σ, nv, A, B⟩ with hσ houtw htblAw haccAw htblBw haccBw hw100
  dsimp only [dtaAndSpec] at *
  wr_set qA := A.numStates
  wr_set qB := B.numStates
  wr_set Q := qA * qB
  wr_set qq := Q * Q
  wr_set tot := 2 ^ nv * qq
  wr_set deltaLen := σ * (2 ^ nv * Q * Q)
  wr_set qqA := qA * qA
  wr_set totA := 2 ^ nv * qqA
  wr_set qqB := qB * qB
  wr_set totB := 2 ^ nv * qqB
  have hqA_pos : 0 < qA := A.init.pos
  have hqB_pos : 0 < qB := B.init.pos
  have hV_pos : 0 < 2 ^ nv := Nat.two_pow_pos nv
  have hQ_pos : 0 < Q := Nat.mul_pos hqA_pos hqB_pos
  have hqq_pos : 0 < qq := Nat.mul_pos hQ_pos hQ_pos
  have htot_eq : tot = 2 ^ nv * Q * Q := by simp only [tot, qq, Nat.mul_assoc]
  have htotA_eq : totA = 2 ^ nv * qA * qA := by simp only [totA, qqA, Nat.mul_assoc]
  have htotB_eq : totB = 2 ^ nv * qB * qB := by simp only [totB, qqB, Nat.mul_assoc]
  have hdtA_len : (deltaTableList A).length = σ * (2 ^ nv * qA * qA) := length_deltaTableList A
  have hdtB_len : (deltaTableList B).length = σ * (2 ^ nv * qB * qB) := length_deltaTableList B
  have hdt_len : (deltaTableList (A.and B)).length = deltaLen := length_deltaTableList (A.and B)
  have haccA_len : (acceptTableList A).length = qA := length_acceptTableList A
  have haccB_len : (acceptTableList B).length = qB := length_acceptTableList B
  have hacc_len : (acceptTableList (A.and B)).length = Q := length_acceptTableList (A.and B)
  have htot_lt : tot < 2 ^ w := by
    have : tot ≤ deltaLen := by rw [htot_eq]; exact Nat.le_mul_of_pos_left _ hσ
    wr_omega
  have hqq_lt : qq < 2 ^ w := by
    have : qq ≤ tot := Nat.le_mul_of_pos_left _ hV_pos
    wr_omega
  have hQ_lt : Q < 2 ^ w := by
    have : Q ≤ qq := Nat.le_mul_of_pos_left _ hQ_pos
    wr_omega
  have htotA_lt : totA < 2 ^ w := by
    have : totA ≤ σ * (2 ^ nv * qA * qA) := by rw [htotA_eq]; exact Nat.le_mul_of_pos_left _ hσ
    wr_omega
  have hqqA_lt : qqA < 2 ^ w := by
    have : qqA ≤ totA := Nat.le_mul_of_pos_left _ hV_pos
    wr_omega
  have htotB_lt : totB < 2 ^ w := by
    have : totB ≤ σ * (2 ^ nv * qB * qB) := by rw [htotB_eq]; exact Nat.le_mul_of_pos_left _ hσ
    wr_omega
  have hqqB_lt : qqB < 2 ^ w := by
    have : qqB ≤ totB := Nat.le_mul_of_pos_left _ hV_pos
    wr_omega
  have htot_pos : 0 < tot := Nat.mul_pos hV_pos hqq_pos
  have hdl_lt' : σ * (2 ^ nv * qq) < 2 ^ w := by
    change σ * tot < 2 ^ w; rw [htot_eq]; wr_omega
  have hdl_eq : σ * tot = deltaLen := by rw [htot_eq]
  sep_words
  sep_apply free_split_delta_acc out deltaLen Q
  sep_step -- Q
  sep_step; change qq_1 = qq at hqq_1; subst qq_1 -- qq
  sep_step; change tot_1 = tot at htot_1; subst tot_1 -- tot
  sep_step; simp only [hdl_eq] -- deltaLen
  sep_step -- qqA
  sep_step; change totA_1 = totA at htotA_1; subst totA_1 -- totA
  sep_step -- qqB
  sep_step; change totB_1 = totB at htotB_1; subst totB_1 -- totB
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, qA, qB, tblA, accA, tblB, accB, out, Q, qq, tot, deltaLen, qqA, totA, qqB, totB,
      idx, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2, 0, 0, 0, 0, 0],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList (A.and B)).getD j 0,
      240 * (deltaLen - idx) + 90 * Q + 100,
      [Assn.list tblA (deltaTableList A), Assn.list accA (acceptTableList A),
       Assn.list tblB (deltaTableList B), Assn.list accB (acceptTableList B),
       Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate Q 0)]⟩)
    with ⟨dtBuf, a0, r1, v0, r2, ql0, qr0, val0⟩
  · obtain ⟨ha, hv, hql, hqr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := Q) hQ_pos hhi
    have hdt_at := deltaTableList_getElem_decomp (A.and B) idx hhi ha hv hql hqr
    wr_set a := idx / (2 ^ nv * Q * Q)
    wr_set rem1 := idx % (2 ^ nv * Q * Q)
    wr_set v := rem1 / (Q * Q)
    wr_set rem2 := rem1 % (Q * Q)
    wr_set ql := rem2 / Q
    wr_set qr := rem2 % Q
    have ha_tot : idx / tot = a := by simp only [a, htot_eq]
    have hrem1_tot : idx % tot = rem1 := by simp only [rem1, htot_eq]
    sep_step; simp only [ha_tot]
    sep_step; simp only [hrem1_tot]
    sep_step; sep_step; sep_step; sep_step
    sep_step from ⟨σ, nv, A, B, ⟨a, ha⟩, v, ql, qr⟩
    have hval_spec : ∀ (hv' : v < 2 ^ nv) (hql' : ql < qA * qB) (hqr' : qr < qA * qB),
        val = ((A.and B).delta (⟨a, ha⟩, decodeBits nv ⟨v, hv'⟩) ⟨ql, hql'⟩ ⟨qr, hqr'⟩).1 := by assumption
    have hval_eq : val = (deltaTableList (A.and B))[idx]'(by wr_omega) := by
      rw [hval_spec hv hql hqr, hdt_at]; rfl
    sep_step
    exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hval_eq
  · have hdt_eq : dtBuf = deltaTableList (A.and B) :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdt_len] using hinv_2)
    subst hdt_eq
    clear hinv hinv_1 hinv_2
    sep_for (fun q (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[σ, 2 ^ nv, qA, qB, tblA, accA, tblB, accB, out, Q, qq, tot, deltaLen, qqA, totA, qqB, totB,
        deltaLen, a0, r1, v0, r2, ql0, qr0, val0,
        q, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        q ≤ Q ∧ st.1.length = Q ∧
        ∀ j < q, st.1.getD j 0 = (acceptTableList (A.and B)).getD j 0,
        70 * (Q - q) + 25,
        [Assn.list tblA (deltaTableList A), Assn.list accA (acceptTableList A),
         Assn.list tblB (deltaTableList B), Assn.list accB (acceptTableList B),
         Assn.list out (deltaTableList (A.and B)), Assn.list (out + deltaLen) st.1]⟩)
      with ⟨accBuf, qa0, qb0, aa0, ab0⟩
    · have hqa : q / qB < qA := Nat.div_lt_of_lt_mul (by simpa [Q, Nat.mul_comm] using hhi)
      have hqb : q % qB < qB := Nat.mod_lt q hqB_pos
      have hgetAA : (acceptTableList A)[q / qB]'(by wr_omega) = if A.accept ⟨q / qB, hqa⟩ = true then 1 else 0 :=
        getElem_acceptTableList A ⟨q / qB, hqa⟩
      have hgetAB : (acceptTableList B)[q % qB]'(by wr_omega) = if B.accept ⟨q % qB, hqb⟩ = true then 1 else 0 :=
        getElem_acceptTableList B ⟨q % qB, hqb⟩
      sep_step; sep_step
      sep_step; rw [hgetAA] at haa; subst aa
      sep_step; rw [hgetAB] at hab; subst ab
      have hmul_le1 : (if A.accept ⟨q / qB, hqa⟩ = true then 1 else 0) *
          (if B.accept ⟨q % qB, hqb⟩ = true then 1 else 0) ≤ 1 := by
        split_ifs <;> wr_omega
      have hval_eq : (if A.accept ⟨q / qB, hqa⟩ = true then 1 else 0) *
          (if B.accept ⟨q % qB, hqb⟩ = true then 1 else 0) =
          (acceptTableList (A.and B))[q]'(by wr_omega) := by
        rw [getElem_acceptTableList (A.and B) ⟨q, hhi⟩]
        change (if A.accept ⟨q / qB, hqa⟩ then 1 else 0) * (if B.accept ⟨q % qB, hqb⟩ then 1 else 0) =
          if A.accept ⟨q / qB, hqa⟩ && B.accept ⟨q % qB, hqb⟩ then 1 else 0
        cases A.accept ⟨q / qB, hqa⟩ <;> cases B.accept ⟨q % qB, hqb⟩ <;> rfl
      sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hval_eq
    · have hacc_eq : accBuf = acceptTableList (A.and B) :=
        list_eq_of_forall_getD (by wr_omega) (by simpa [hacc_len] using hinv_2)
      subst hacc_eq
      sep_run

/-! ## 4. Subset-construction projection (`projMaskWram`, `projAccWram`, `dtaProjectWram`) -/

/-- Compute one transition entry `(A.project.delta (a, decodeBits nv v) sl sr).1`. -/
wram_def projMaskWram (tblA, off0, off1, qA, sl, sr) {
  qqA := qA * qA
  mask := 0
  for p in 0 .. qqA {
    ql := p / qA
    qr := p % qA
    bl := (sl >>> ql) &&& 1
    br := (sr >>> qr) &&& 1
    if bl == 1 {
      if br == 1 {
        q0 := mem[tblA + (off0 + p)]
        q1 := mem[tblA + (off1 + p)]
        mask := mask ||| (1 <<< q0)
        mask := mask ||| (1 <<< q1)
      }
    }
  }
  return mask
}

def projMaskSpec (w : ℕ) :
    Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin (nv + 1) → Bool)) × Fin σ × ℕ × ℕ × ℕ) where
  pre := fun ⟨σ, nv, A, a, v, sl, sr⟩ args =>
    let qA := A.numStates
    let off0 := a.1 * (2 ^ (nv + 1) * qA * qA) + 2 * v * (qA * qA)
    let off1 := off0 + qA * qA
    ⨆ tblA : ℕ,
      ⌜args = [tblA, off0, off1, qA, sl, sr] ∧
        v < 2 ^ nv ∧ sl < 2 ^ qA ∧ sr < 2 ^ qA ∧
        2 ^ qA < 2 ^ w ∧
        tblA + σ * (2 ^ (nv + 1) * qA * qA) < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list tblA (deltaTableList A) *
      $ ((150 * (qA * qA) + 80 : ℕ) : ℤ)
  post := fun ⟨_σ, nv, A, a, v, sl, sr⟩ args res =>
    let qA := A.numStates
    let off0 := a.1 * (2 ^ (nv + 1) * qA * qA) + 2 * v * (qA * qA)
    let off1 := off0 + qA * qA
    ⨆ tblA : ℕ,
      ⌜args = [tblA, off0, off1, qA, sl, sr] ∧
        ∀ (hv : v < 2 ^ nv) (hsl : sl < 2 ^ qA) (hsr : sr < 2 ^ qA),
          res = (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1⌝ *
      Assn.list tblA (deltaTableList A)

set_option maxHeartbeats 800000 in
theorem projMaskWram_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some projMaskWram) :
    Meets w prog f (projMaskSpec w) := by
  sep_enter ⟨σ, nv, A, a, v, sl, sr⟩ with hv hsl hsr h2qA htblAw hw100
  dsimp only [projMaskSpec] at *
  wr_set qA := A.numStates
  wr_set qqA := qA * qA
  wr_set off0 := a.1 * (2 ^ (nv + 1) * qA * qA) + 2 * v * qqA
  wr_set off1 := off0 + qqA
  have hqA_pos : 0 < qA := A.init.pos
  have hdtA_len : (deltaTableList A).length = σ * (2 ^ (nv + 1) * qA * qA) := length_deltaTableList A
  have hv0_lt : 2 * v < 2 ^ (nv + 1) := by rw [Nat.pow_succ]; wr_omega
  have hv1_lt : 2 * v + 1 < 2 ^ (nv + 1) := by rw [Nat.pow_succ]; wr_omega
  have hoff1_le : off1 + qqA ≤ σ * (2 ^ (nv + 1) * qA * qA) := by
    have h1 : (2 * v + 2) * qqA ≤ 2 ^ (nv + 1) * qqA := Nat.mul_le_mul_right qqA (by wr_omega)
    have h2 : a.1 * (2 ^ (nv + 1) * qqA) + 2 ^ (nv + 1) * qqA ≤ σ * (2 ^ (nv + 1) * qqA) := by
      have := Nat.mul_le_mul_right (2 ^ (nv + 1) * qqA) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h3 : off1 + qqA = a.1 * (2 ^ (nv + 1) * qqA) + (2 * v + 2) * qqA := by
      simp only [off1, off0, qqA]; ring
    have h4 : σ * (2 ^ (nv + 1) * qA * qA) = σ * (2 ^ (nv + 1) * qqA) := by
      simp only [qqA, Nat.mul_assoc]
    wr_omega
  have hqqA_lt : qqA < 2 ^ w := by wr_omega
  have hbits0 := decodeBits_two_mul hv
  have hbits1 := decodeBits_two_mul_add_one hv
  sep_words
  sep_step; change qqA_1 = qqA at hqqA_1; subst qqA_1 -- qqA
  sep_step -- mask := 0
  sep_for (fun p (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[tblA, off0, off1, qA, sl, sr, qqA, st.1, p, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      p ≤ qqA ∧ st.1 < 2 ^ qA ∧
      ∀ q : Fin qA, st.1.testBit q.1 = true ↔
        ∃ ql qr : Fin qA,
          ql.1 * qA + qr.1 < p ∧
          sl.testBit ql.1 = true ∧ sr.testBit qr.1 = true ∧
          (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q ∨
           A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q),
      125 * (qqA - p) + 30,
      [Assn.list tblA (deltaTableList A)]⟩)
    with ⟨mask, ql0, qr0, bl0, br0, q0_0, q1_0⟩
  · have hql : p / qA < qA := Nat.div_lt_of_lt_mul hhi
    have hqr : p % qA < qA := Nat.mod_lt p hqA_pos
    have hdiv_mod : (p / qA) * qA + p % qA = p := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod p qA
    have hpair_eq : ∀ ql qr : Fin qA, ql.1 * qA + qr.1 = p →
        ql = ⟨p / qA, hql⟩ ∧ qr = ⟨p % qA, hqr⟩ := by
      intro ql qr hp_eq
      have hd : p / qA = ql.1 := by
        rw [← hp_eq, Nat.mul_comm, Nat.mul_add_div hqA_pos, Nat.div_eq_of_lt qr.2, Nat.add_zero]
      have hm : p % qA = qr.1 := by
        rw [← hp_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2]
      exact ⟨Fin.ext hd.symm, Fin.ext hm.symm⟩
    have hi0_eq : off0 + p = a.1 * (2 ^ (nv + 1) * qA * qA) + ((2 * v * qA + p / qA) * qA + p % qA) := by
      have h4 : (2 * v * qA + p / qA) * qA + p % qA = 2 * v * (qA * qA) + ((p / qA) * qA + p % qA) := by ring
      rw [h4, hdiv_mod]; simp only [off0, qqA]; ring
    have hi1_eq : off1 + p = a.1 * (2 ^ (nv + 1) * qA * qA) + (((2 * v + 1) * qA + p / qA) * qA + p % qA) := by
      have h4 : ((2 * v + 1) * qA + p / qA) * qA + p % qA =
          2 * v * (qA * qA) + qA * qA + ((p / qA) * qA + p % qA) := by ring
      rw [h4, hdiv_mod]; simp only [off1, off0, qqA]; ring
    have hget0 : (deltaTableList A)[off0 + p]'(by wr_omega) =
        (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩).1 := by
      have hg := getElem_deltaTableList A a ⟨2 * v, hv0_lt⟩ ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩
      rw [hbits0] at hg
      simpa only [hi0_eq] using hg
    have hget1 : (deltaTableList A)[off1 + p]'(by wr_omega) =
        (A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩).1 := by
      have hg := getElem_deltaTableList A a ⟨2 * v + 1, hv1_lt⟩ ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩
      rw [hbits1] at hg
      simpa only [hi1_eq] using hg
    have hbl := shr_and_one_eq_testBit sl (p / qA)
    have hbr := shr_and_one_eq_testBit sr (p % qA)
    sep_step; sep_step; sep_step; sep_step
    sep_step -- if bl == 1
    · have hsl_t : sl.testBit (p / qA) = true := by
        cases hb : sl.testBit (p / qA) <;> simp_all
      sep_step -- if br == 1
      · have hsr_t : sr.testBit (p % qA) = true := by
          cases hb : sr.testBit (p % qA) <;> simp_all
        sep_step; rw [hget0] at hq0; subst q0
        sep_step; rw [hget1] at hq1; subst q1
        wr_set d0 := A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩
        wr_set d1 := A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ⟨p / qA, hql⟩ ⟨p % qA, hqr⟩
        have hsh0 : 1 <<< d0.1 < 2 ^ qA := one_shl_lt_two_pow d0.2
        have hsh1 : 1 <<< d1.1 < 2 ^ qA := one_shl_lt_two_pow d1.2
        have hm1 : mask ||| (1 <<< d0.1) < 2 ^ qA := or_lt_two_pow hinv_1 hsh0
        have hm2 : (mask ||| (1 <<< d0.1)) ||| (1 <<< d1.1) < 2 ^ qA := or_lt_two_pow hm1 hsh1
        sep_step; subst mask_1
        sep_step
        have htb : ∀ q : Fin qA, ((mask ||| (1 <<< d0.1)) ||| (1 <<< d1.1)).testBit q.1 = true ↔
            ∃ ql qr : Fin qA,
              ql.1 * qA + qr.1 < p + 1 ∧
              sl.testBit ql.1 = true ∧ sr.testBit qr.1 = true ∧
              (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q ∨
               A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q) := by
          intro q
          rw [testBit_or_one_shl, testBit_or_one_shl, Bool.or_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, decide_eq_true_eq, hinv_2 q]
          constructor
          · rintro ((⟨ql, qr, hp', hrest⟩ | h0) | h1)
            · exact ⟨ql, qr, by wr_omega, hrest⟩
            · exact ⟨⟨p / qA, hql⟩, ⟨p % qA, hqr⟩, by dsimp only; wr_omega, hsl_t, hsr_t, Or.inl (Fin.ext h0)⟩
            · exact ⟨⟨p / qA, hql⟩, ⟨p % qA, hqr⟩, by dsimp only; wr_omega, hsl_t, hsr_t, Or.inr (Fin.ext h1)⟩
          · rintro ⟨ql, qr, hp', hsl', hsr', htr⟩
            by_cases hpe : ql.1 * qA + qr.1 = p
            · obtain ⟨rfl, rfl⟩ := hpair_eq ql qr hpe
              rcases htr with h0 | h1
              · exact Or.inl (Or.inr (congrArg Fin.val h0))
              · exact Or.inr (congrArg Fin.val h1)
            · exact Or.inl (Or.inl ⟨ql, qr, by wr_omega, hsl', hsr', htr⟩)
        exact htb
      · have hsr_f : sr.testBit (p % qA) = false := by
          cases hb : sr.testBit (p % qA) <;> simp_all
        have htb : ∀ q : Fin qA, mask.testBit q.1 = true ↔
            ∃ ql qr : Fin qA,
              ql.1 * qA + qr.1 < p + 1 ∧
              sl.testBit ql.1 = true ∧ sr.testBit qr.1 = true ∧
              (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q ∨
               A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q) := by
          intro q; rw [hinv_2 q]
          constructor
          · rintro ⟨ql, qr, hp', hrest⟩; exact ⟨ql, qr, by wr_omega, hrest⟩
          · rintro ⟨ql, qr, hp', hsl', hsr', htr⟩
            have hne : ql.1 * qA + qr.1 ≠ p := by
              intro he; obtain ⟨rfl, rfl⟩ := hpair_eq ql qr he; dsimp only at hsr'; rw [hsr_f] at hsr'; cases hsr'
            exact ⟨ql, qr, by wr_omega, hsl', hsr', htr⟩
        sep_run
    · have hsl_f : sl.testBit (p / qA) = false := by
        cases hb : sl.testBit (p / qA) <;> simp_all
      have htb : ∀ q : Fin qA, mask.testBit q.1 = true ↔
          ∃ ql qr : Fin qA,
            ql.1 * qA + qr.1 < p + 1 ∧
            sl.testBit ql.1 = true ∧ sr.testBit qr.1 = true ∧
            (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q ∨
             A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q) := by
        intro q; rw [hinv_2 q]
        constructor
        · rintro ⟨ql, qr, hp', hrest⟩; exact ⟨ql, qr, by wr_omega, hrest⟩
        · rintro ⟨ql, qr, hp', hsl', hsr', htr⟩
          have hne : ql.1 * qA + qr.1 ≠ p := by
            intro he; obtain ⟨rfl, rfl⟩ := hpair_eq ql qr he; dsimp only at hsl'; rw [hsl_f] at hsl'; cases hsl'
          exact ⟨ql, qr, by wr_omega, hsl', hsr', htr⟩
      sep_run
  · have hmask_eq : mask = (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < qA
      · have hL := hinv_2 ⟨i, hi⟩
        have hR : (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1.testBit i = true ↔
            ∃ ql qr : Fin qA,
              (sl.testBit ql.1 = true ∧ sr.testBit qr.1 = true) ∧
              (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = ⟨i, hi⟩ ∨
               A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = ⟨i, hi⟩) := by
          change (packBits fun q => anyFin fun ql => anyFin fun qr =>
            (sl.testBit ql.1 && sr.testBit qr.1) &&
            (decide (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q) ||
             decide (A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q))).testBit i = true ↔ _
          have htb := testBit_packBits (fun q => anyFin fun ql => anyFin fun qr =>
            (sl.testBit ql.1 && sr.testBit qr.1) &&
            (decide (A.delta (a, Fin.cons false (decodeBits nv ⟨v, hv⟩)) ql qr = q) ||
             decide (A.delta (a, Fin.cons true (decodeBits nv ⟨v, hv⟩)) ql qr = q))) ⟨i, hi⟩
          simp only [htb, anyFin_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; rfl
        have hiff : mask.testBit i = true ↔
            (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1.testBit i = true := by
          rw [hL, hR]
          constructor
          · rintro ⟨ql, qr, _, hsl', hsr', htr⟩
            exact ⟨ql, qr, ⟨hsl', hsr'⟩, htr⟩
          · rintro ⟨ql, qr, ⟨hsl', hsr'⟩, htr⟩
            exact ⟨ql, qr, (DTA.pairFin ql qr).2, hsl', hsr', htr⟩
        cases hb1 : mask.testBit i <;> cases hb2 : (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1.testBit i <;> simp_all
      · have hlt1 : mask < 2 ^ i := lt_of_lt_of_le hinv_1 (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
        have hlt2 : (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).1 < 2 ^ i :=
          lt_of_lt_of_le (A.project.delta (a, decodeBits nv ⟨v, hv⟩) ⟨sl, hsl⟩ ⟨sr, hsr⟩).2
            (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
    sep_run

/-- Compute one acceptance entry `if A.project.accept S then 1 else 0`. -/
wram_def projAccWram (qA, accA, S) {
  res := 0
  for q in 0 .. qA {
    b := (S >>> q) &&& 1
    if b == 1 {
      a := mem[accA + q]
      if a == 1 {
        res := 1
      }
    }
  }
  return res
}

def projAccSpec (w : ℕ) : Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin (nv + 1) → Bool)) × ℕ) where
  pre := fun ⟨_σ, _nv, A, S⟩ args =>
    ⨆ accA : ℕ,
      ⌜args = [A.numStates, accA, S] ∧
        S < 2 ^ A.numStates ∧
        2 ^ A.numStates < 2 ^ w ∧
        accA + A.numStates < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list accA (acceptTableList A) *
      $ ((70 * A.numStates + 40 : ℕ) : ℤ)
  post := fun ⟨_σ, _nv, A, S⟩ args res =>
    ⨆ accA : ℕ,
      ⌜args = [A.numStates, accA, S] ∧
        ∀ hS : S < 2 ^ A.numStates,
          res = if A.project.accept ⟨S, hS⟩ then 1 else 0⌝ *
      Assn.list accA (acceptTableList A)

theorem projAccWram_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some projAccWram) :
    Meets w p f (projAccSpec w) := by
  sep_enter ⟨σ, nv, A, S⟩ with hS h2qA haccAw hw10
  dsimp only [projAccSpec] at *
  wr_set qA := A.numStates
  have haccA_len : (acceptTableList A).length = qA := length_acceptTableList A
  sep_words
  sep_step -- res := 0
  sep_for (fun q (st : ℕ × ℕ × ℕ) =>
    ⟨[qA, accA, S, st.1, q, st.2.1, st.2.2],
      q ≤ qA ∧ st.1 ≤ 1 ∧
      (st.1 = 1 ↔ ∃ q' : Fin qA, q'.1 < q ∧ S.testBit q'.1 = true ∧ A.accept q' = true),
      60 * (qA - q) + 20,
      [Assn.list accA (acceptTableList A)]⟩)
    with ⟨res, b0, a0⟩
  · have hb := shr_and_one_eq_testBit S q
    sep_step -- b
    sep_step -- if b == 1
    · have hSt : S.testBit q = true := by cases h : S.testBit q <;> simp_all
      sep_step; rw [getElem_acceptTableList A ⟨q, hhi⟩] at ha; subst a
      sep_step -- if a == 1
      · have hAt : A.accept ⟨q, hhi⟩ = true := by cases h : A.accept ⟨q, hhi⟩ <;> simp_all
        sep_step
        exact ⟨fun _ => ⟨⟨q, hhi⟩, Nat.lt_succ_self q, hSt, hAt⟩, fun _ => rfl⟩
      · have hAf : A.accept ⟨q, hhi⟩ = false := by cases h : A.accept ⟨q, hhi⟩ <;> simp_all
        have hiff : res = 1 ↔ ∃ q' : Fin qA, q'.1 < q + 1 ∧ S.testBit q'.1 = true ∧ A.accept q' = true := by
          rw [hinv_2]
          constructor
          · rintro ⟨q', hq', h1, h2⟩; exact ⟨q', by wr_omega, h1, h2⟩
          · rintro ⟨q', hq', h1, h2⟩
            have hne : q'.1 ≠ q := by
              intro he; have : q' = ⟨q, hhi⟩ := Fin.ext he; subst this; rw [hAf] at h2; cases h2
            exact ⟨q', by wr_omega, h1, h2⟩
        sep_run
    · have hSf : S.testBit q = false := by cases h : S.testBit q <;> simp_all
      have hiff : res = 1 ↔ ∃ q' : Fin qA, q'.1 < q + 1 ∧ S.testBit q'.1 = true ∧ A.accept q' = true := by
        rw [hinv_2]
        constructor
        · rintro ⟨q', hq', h1, h2⟩; exact ⟨q', by wr_omega, h1, h2⟩
        · rintro ⟨q', hq', h1, h2⟩
          have hne : q'.1 ≠ q := by intro he; rw [he, hSf] at h1; cases h1
          exact ⟨q', by wr_omega, h1, h2⟩
      sep_run
  · have hres_eq : res = if A.project.accept ⟨S, hS⟩ then 1 else 0 := by
      have hacc : A.project.accept ⟨S, hS⟩ = true ↔
          ∃ q' : Fin qA, S.testBit q'.1 = true ∧ A.accept q' = true := by
        simp [DTA.project, anyFin_eq_true, Bool.and_eq_true]; rfl
      have hiff : res = 1 ↔ A.project.accept ⟨S, hS⟩ = true := by
        rw [hinv_2, hacc]
        exact ⟨fun ⟨q', _, h1, h2⟩ => ⟨q', h1, h2⟩, fun ⟨q', h1, h2⟩ => ⟨q', q'.2, h1, h2⟩⟩
      cases h : A.project.accept ⟨S, hS⟩ <;> simp_all; wr_omega
    sep_run

/-- Build `A.project` at `out` (`V = 2 ^ nv`, `qPrime = 2 ^ A.numStates`). -/
wram_def dtaProjectWram (maskP accP : ℕ) (sigma, V, qA, qPrime, tblA, accA, out) {
  qqA := qA * qA
  totA := 2 * V * qqA
  qqP := qPrime * qPrime
  totP := V * qqP
  deltaLen := sigma * totP
  for idx in 0 .. deltaLen {
    a := idx / totP
    rem1 := idx % totP
    v := rem1 / qqP
    rem2 := rem1 % qqP
    sl := rem2 / qPrime
    sr := rem2 % qPrime
    off0 := a * totA + 2 * v * qqA
    off1 := off0 + qqA
    val := maskP(tblA, off0, off1, qA, sl, sr)
    mem[out + idx] := val
  }
  for S in 0 .. qPrime {
    acc := accP(qA, accA, S)
    mem[out + deltaLen + S] := acc
  }
  return 0
}

def dtaProjectSpec (w : ℕ) :
    Spec (Σ σ nv : ℕ, DTA (Fin σ × (Fin (nv + 1) → Bool))) where
  pre := fun ⟨σ, nv, A⟩ args =>
    let qA := A.numStates
    let qP := 2 ^ qA
    let deltaLen := σ * (2 ^ nv * qP * qP)
    ⨆ (tblA : ℕ) (accA : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, qA, qP, tblA, accA, out] ∧
        0 < σ ∧
        out + deltaLen + qP < 2 ^ w ∧
        tblA + σ * (2 ^ (nv + 1) * qA * qA) < 2 ^ w ∧
        accA + qA < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list accA (acceptTableList A) *
      Assn.free out (deltaLen + qP) *
      $ (((150 * (qA * qA) + 220) * deltaLen + (70 * qA + 100) * qP + 200 : ℕ) : ℤ)
  post := fun ⟨σ, nv, A⟩ args v =>
    let qA := A.numStates
    let qP := 2 ^ qA
    let deltaLen := σ * (2 ^ nv * qP * qP)
    ⨆ (tblA : ℕ) (accA : ℕ) (out : ℕ),
      ⌜args = [σ, 2 ^ nv, qA, qP, tblA, accA, out] ∧ v = 0⌝ *
      Assn.list tblA (deltaTableList A) *
      Assn.list accA (acceptTableList A) *
      Assn.list out (deltaTableList A.project) *
      Assn.list (out + deltaLen) (acceptTableList A.project)

set_option maxHeartbeats 800000 in
theorem dtaProjectWram_meets {w : ℕ} {p : Program} {f maskP accP : ℕ}
    (hp : p.procs[f]? = some (dtaProjectWram maskP accP))
    (hmask : Meets w p maskP (projMaskSpec w))
    (hacc : Meets w p accP (projAccSpec w)) :
    Meets w p f (dtaProjectSpec w) := by
  sep_enter ⟨σ, nv, A⟩ with hσ houtw htblAw haccAw hw100
  dsimp only [dtaProjectSpec] at *
  wr_set qA := A.numStates
  wr_set qqA := qA * qA
  wr_set totA := 2 * 2 ^ nv * qqA
  wr_set qqP := 2 ^ qA * 2 ^ qA
  wr_set totP := 2 ^ nv * qqP
  wr_set deltaLen := σ * (2 ^ nv * 2 ^ qA * 2 ^ qA)
  have hqA_pos : 0 < qA := A.init.pos
  have hqP_pos : 0 < 2 ^ qA := Nat.two_pow_pos qA
  have hV_pos : 0 < 2 ^ nv := Nat.two_pow_pos nv
  have hqqP_pos : 0 < qqP := Nat.mul_pos hqP_pos hqP_pos
  have htotP_pos : 0 < totP := Nat.mul_pos hV_pos hqqP_pos
  have htotP_eq : totP = 2 ^ nv * 2 ^ qA * 2 ^ qA := by simp only [totP, qqP, Nat.mul_assoc]
  have htotA_eq : totA = 2 ^ (nv + 1) * qA * qA := by
    simp only [totA, qqA, Nat.pow_succ]; ring
  have hdtA_len : (deltaTableList A).length = σ * (2 ^ (nv + 1) * qA * qA) := length_deltaTableList A
  have hdtP_len : (deltaTableList A.project).length = deltaLen := length_deltaTableList A.project
  have haccA_len : (acceptTableList A).length = qA := length_acceptTableList A
  have haccP_len : (acceptTableList A.project).length = 2 ^ qA := length_acceptTableList A.project
  have htotP_lt : totP < 2 ^ w := by
    have : totP ≤ deltaLen := by rw [htotP_eq]; exact Nat.le_mul_of_pos_left _ hσ
    wr_omega
  have hqqP_lt : qqP < 2 ^ w := by
    have : qqP ≤ totP := Nat.le_mul_of_pos_left _ hV_pos
    wr_omega
  have hqP_lt : 2 ^ qA < 2 ^ w := by
    have : 2 ^ qA ≤ qqP := Nat.le_mul_of_pos_left _ hqP_pos
    wr_omega
  have htotA_lt : totA < 2 ^ w := by
    have : totA ≤ σ * (2 ^ (nv + 1) * qA * qA) := by rw [htotA_eq]; exact Nat.le_mul_of_pos_left _ hσ
    wr_omega
  have hqqA_lt : qqA < 2 ^ w := by
    have : qqA ≤ totA := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have h2V_lt : 2 * 2 ^ nv < 2 ^ w := by
    have : 2 * 2 ^ nv ≤ totA := Nat.le_mul_of_pos_right _ (Nat.mul_pos hqA_pos hqA_pos)
    wr_omega
  have h2w : 2 < 2 ^ w := by wr_omega
  have hdl_lt' : σ * (2 ^ nv * qqP) < 2 ^ w := by
    change σ * totP < 2 ^ w; rw [htotP_eq]; wr_omega
  have hdl_eq : σ * totP = deltaLen := by rw [htotP_eq]
  sep_words
  sep_apply free_split_delta_acc out deltaLen (2 ^ qA)
  sep_step -- qqA
  sep_step; change totA_1 = totA at htotA_1; subst totA_1 -- totA
  sep_step; change qqP_1 = qqP at hqqP_1; subst qqP_1 -- qqP
  sep_step; change totP_1 = totP at htotP_1; subst totP_1 -- totP
  sep_step; simp only [hdl_eq] -- deltaLen
  wr_set step1 := 150 * qqA + 200
  wr_set step2 := 70 * qA + 85
  sep_for (fun idx (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[σ, 2 ^ nv, qA, 2 ^ qA, tblA, accA, out, qqA, totA, qqP, totP, deltaLen,
      idx, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2, 0, 0],
      idx ≤ deltaLen ∧ st.1.length = deltaLen ∧
      ∀ j < idx, st.1.getD j 0 = (deltaTableList A.project).getD j 0,
      (step1 : ℤ) * ((deltaLen : ℤ) - (idx : ℤ)) + (((step2 + 12) * 2 ^ qA + 100 : ℕ) : ℤ),
      [Assn.list tblA (deltaTableList A), Assn.list accA (acceptTableList A),
       Assn.list out st.1, Assn.list (out + deltaLen) (List.replicate (2 ^ qA) 0)]⟩)
    with ⟨dtBuf, a0, r1, v0, r2, sl0, sr0, off0_0, off1_0, val0⟩
  · obtain ⟨ha, hv, hsl, hsr⟩ := deltaTableList_decomp_lt (σ := σ) (nv := nv) (Q := 2 ^ qA) hqP_pos hhi
    have hdt_at := deltaTableList_getElem_decomp A.project idx hhi ha hv hsl hsr
    wr_set a := idx / (2 ^ nv * 2 ^ qA * 2 ^ qA)
    wr_set rem1 := idx % (2 ^ nv * 2 ^ qA * 2 ^ qA)
    wr_set v := rem1 / qqP
    wr_set rem2 := rem1 % qqP
    wr_set sl := rem2 / 2 ^ qA
    wr_set sr := rem2 % 2 ^ qA
    have ha_totP : idx / totP = a := by simp only [a, htotP_eq]
    have hrem1_totP : idx % totP = rem1 := by simp only [rem1, htotP_eq]
    have hoff_lt : a * totA + 2 * v * qqA + qqA < 2 ^ w := by
      have hv1 : 2 * v + 1 < 2 * 2 ^ nv := by wr_omega
      have h1 : (2 * v + 1) * qqA ≤ 2 * 2 ^ nv * qqA := Nat.mul_le_mul_right qqA (by wr_omega)
      have h2 : a * totA + totA ≤ σ * totA := by
        have := Nat.mul_le_mul_right totA (show a + 1 ≤ σ by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have h3 : a * totA + 2 * v * qqA + qqA = a * totA + (2 * v + 1) * qqA := by ring
      have h4 : σ * totA = σ * (2 ^ (nv + 1) * qA * qA) := by rw [htotA_eq]
      wr_omega
    have hoff0_lt : a * totA + 2 * (rem1 / qqP) * qqA < 2 ^ w := by
      change a * totA + 2 * v * qqA < 2 ^ w; wr_omega
    have hoff0_eq : a * totA + 2 * v * qqA = a * (2 ^ (nv + 1) * qA * qA) + 2 * v * (qA * qA) := by
      rw [htotA_eq]
    sep_step; simp only [ha_totP]
    sep_step; simp only [hrem1_totP]
    sep_step; sep_step
    sep_step; change sl_1 = sl at hsl_1; subst sl_1
    sep_step; change sr_1 = sr at hsr_1; subst sr_1
    sep_step; rw [hoff0_eq] at hoff0; subst off0
    sep_step
    sep_step from ⟨σ, nv, A, ⟨a, ha⟩, v, sl, sr⟩
    have hval_spec : ∀ (hv' : v < 2 ^ nv) (hsl' : sl < 2 ^ qA) (hsr' : sr < 2 ^ qA),
        val = (A.project.delta (⟨a, ha⟩, decodeBits nv ⟨v, hv'⟩) ⟨sl, hsl'⟩ ⟨sr, hsr'⟩).1 := by assumption
    have hval_dt : val = (deltaTableList A.project)[idx]'(by wr_omega) := by
      rw [hval_spec hv hsl hsr, hdt_at]; rfl
    sep_step
    · dsimp only [step1]; push_cast; wr_linarith
    · exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hval_dt
  · have hdt_eq : dtBuf = deltaTableList A.project :=
      list_eq_of_forall_getD (by wr_omega) (by simpa [hdtP_len] using hinv_2)
    subst hdt_eq
    clear hinv hinv_1 hinv_2
    sep_for (fun S (st : List ℕ × ℕ) =>
      ⟨[σ, 2 ^ nv, qA, 2 ^ qA, tblA, accA, out, qqA, totA, qqP, totP, deltaLen,
        deltaLen, a0, r1, v0, r2, sl0, sr0, off0_0, off1_0, val0, S, st.2],
        S ≤ 2 ^ qA ∧ st.1.length = 2 ^ qA ∧
        ∀ j < S, st.1.getD j 0 = (acceptTableList A.project).getD j 0,
        (step2 : ℤ) * (((2 ^ qA : ℕ) : ℤ) - (S : ℤ)) + 25,
        [Assn.list tblA (deltaTableList A), Assn.list accA (acceptTableList A),
         Assn.list out (deltaTableList A.project), Assn.list (out + deltaLen) st.1]⟩)
      with ⟨accBuf, acc0⟩
    · sep_step from ⟨σ, nv, A, S⟩
      have hacc_spec : ∀ hS : S < 2 ^ qA,
          acc = if A.project.accept ⟨S, hS⟩ then 1 else 0 := by assumption
      have hval_acc : acc = (acceptTableList A.project)[S]'(by wr_omega) := by
        rw [hacc_spec hhi, getElem_acceptTableList A.project ⟨S, hhi⟩]
      sep_step
      exact list_set_prefix_getD (by wr_omega) (by wr_omega) hinv_2 hval_acc
    · have hacc_eq : accBuf = acceptTableList A.project :=
        list_eq_of_forall_getD (by wr_omega) (by simpa [haccP_len] using hinv_2)
      subst hacc_eq
      sep_run
  · dsimp only [step1, step2]
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    push_cast; wr_nlinarith

/-! ## 5. Linked deterministic module `dtaCombMod` -/

/-- Parameter-free deterministic Word-RAM module containing all atomic and combinator DTA builders. -/
def dtaCombMod : Module String :=
  ⟨dtaAtomicMod.procs ++
    [("dtaNegWram", fun _ => dtaNegWram),
     ("andStepWram", fun _ => andStepWram),
     ("dtaAndWram", fun idx => dtaAndWram (idx "andStepWram")),
     ("projMaskWram", fun _ => projMaskWram),
     ("projAccWram", fun _ => projAccWram),
     ("dtaProjectWram", fun idx => dtaProjectWram (idx "projMaskWram") (idx "projAccWram"))]⟩

end MinorDecomp.Mso
