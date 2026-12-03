module

public import MinorDecomp.Dyn.WramDTABuild

/-!
# Verified Word-RAM DTA Product & Projection Constructors, Part 2

Implements and verifies parameter-free deterministic Word-RAM constructors for:
* `dtaBuildAndDelta`: transition table `deltaTableList (A.and B)` (`O(σ · 2^n · (Q₁ Q₂)² + 1)`).
* `dtaBitAccept` & `dtaBuildProjAcc`: acceptance table `acceptTableList A.project` (`O(2^Q · Q + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std Mso

section WramDTABuild2

/-! ## 1. `dtaBuildAndDelta`: transition table of `A.and B` -/

lemma deltaTableList_getElem_av {σ n : ℕ} (A : DTA (Fin σ × (Fin n → Bool)))
    (a : Fin σ) (v : Fin (2 ^ n)) (ql qr : Fin A.numStates) :
    have hidx : (a.1 * 2 ^ n + v.1) * A.numStates * A.numStates + ql.1 * A.numStates + qr.1 <
        (deltaTableList A).length := by
      rw [length_deltaTableList]
      have hsym : a.1 * 2 ^ n + v.1 + 1 ≤ σ * 2 ^ n := by
        have := Nat.mul_le_mul_right (2 ^ n) (show a.1 + 1 ≤ σ by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have h1 : (a.1 * 2 ^ n + v.1) * A.numStates + ql.1 + 1 ≤ σ * 2 ^ n * A.numStates := by
        have := Nat.mul_le_mul_right A.numStates hsym
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have h2 := Nat.mul_le_mul_right A.numStates h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 : (a.1 * 2 ^ n + v.1) * A.numStates * A.numStates + ql.1 * A.numStates + qr.1 =
          ((a.1 * 2 ^ n + v.1) * A.numStates + ql.1) * A.numStates + qr.1 := by ring
      have h4 : σ * 2 ^ n * A.numStates * A.numStates = σ * (2 ^ n * A.numStates * A.numStates) := by ring
      wr_omega
    (deltaTableList A)[(a.1 * 2 ^ n + v.1) * A.numStates * A.numStates + ql.1 * A.numStates + qr.1]'hidx =
      (A.delta (a, decodeBits n v) ql qr).1 := by
  intro hidx
  have heq : (a.1 * 2 ^ n + v.1) * A.numStates * A.numStates + ql.1 * A.numStates + qr.1 =
      a.1 * (2 ^ n * A.numStates * A.numStates) + ((v.1 * A.numStates + ql.1) * A.numStates + qr.1) := by ring
  simpa only [heq] using getElem_deltaTableList A a v ql qr

/-- Single-loop transition-table builder for `A.and B` (`O(symCount · (Q₁ Q₂)² + 1)`). -/
wram_def dtaBuildAndDelta (pDel1, pDel2, pDelOut, Q1, Q2, symCount) {
  Q := Q1 * Q2
  QQ := Q * Q
  tot := symCount * QQ
  idx := 0
  while idx < tot {
    sym := idx / QQ
    rem := idx % QQ
    ql := rem / Q
    qr := rem % Q
    ql1 := ql / Q2
    ql2 := ql % Q2
    qr1 := qr / Q2
    qr2 := qr % Q2
    d1 := mem[pDel1 + (sym * Q1 + ql1) * Q1 + qr1]
    d2 := mem[pDel2 + (sym * Q2 + ql2) * Q2 + qr2]
    mem[pDelOut + idx] := d1 * Q2 + d2
    idx := idx + 1
  }
  return 0
}

def dtaBuildAndDeltaSpec (ws : ℕ) :
    Spec (Σ σ n : ℕ, DTA (Fin σ × (Fin n → Bool)) × DTA (Fin σ × (Fin n → Bool))) where
  pre := fun ⟨σ, n, A, B⟩ args =>
    ⨆ (pDel1 : ℕ) (pDel2 : ℕ) (pDelOut : ℕ),
      let Q := A.numStates * B.numStates
      ⌜args = [pDel1, pDel2, pDelOut, A.numStates, B.numStates, σ * 2 ^ n] ∧
        σ * 2 ^ n * (Q * Q) + Q * Q + 64 < 2 ^ ws⌝ *
      Assn.list pDel1 (deltaTableList A) *
      Assn.list pDel2 (deltaTableList B) *
      Assn.block pDelOut (σ * 2 ^ n * (Q * Q))
  post := fun ⟨σ, n, A, B⟩ args _ =>
    ⨆ (pDel1 : ℕ) (pDel2 : ℕ) (pDelOut : ℕ),
      ⌜args = [pDel1, pDel2, pDelOut, A.numStates, B.numStates, σ * 2 ^ n]⌝ *
      Assn.list pDel1 (deltaTableList A) *
      Assn.list pDel2 (deltaTableList B) *
      Assn.list pDelOut (deltaTableList (A.and B))

private irreducible_def DtaAndDelInv {σ n : ℕ} (A B : DTA (Fin σ × (Fin n → Bool)))
    (idx : ℕ) (out : List ℕ) : Prop :=
  let Q := A.numStates * B.numStates
  idx ≤ σ * 2 ^ n * (Q * Q) ∧ out.length = σ * 2 ^ n * (Q * Q) ∧
  ∀ i < idx, out.getD i 0 = (deltaTableList (A.and B)).getD i 0

set_option maxHeartbeats 600000 in
theorem dtaBuildAndDelta_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaBuildAndDelta) :
    Meets ws prog f ((dtaBuildAndDeltaSpec ws).withCost fun ⟨σ, n, A, B⟩ _ =>
      140 * (σ * 2 ^ n * ((A.numStates * B.numStates) * (A.numStates * B.numStates))) + 60) := by
  sep_enter ⟨σ, n, A, B⟩ with hws
  wr_set Q := A.numStates * B.numStates
  sep_apply (show Assn.block pDelOut (σ * 2 ^ n * (Q * Q)) =
    ⨆ out0 : List ℕ, ⌜out0.length = σ * 2 ^ n * (Q * Q)⌝ * Assn.list pDelOut out0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hQ1_pos : 0 < A.numStates := A.init.pos
  have hQ2_pos : 0 < B.numStates := B.init.pos
  have hQ_pos : 0 < Q := Nat.mul_pos hQ1_pos hQ2_pos
  have hQQ_pos : 0 < Q * Q := Nat.mul_pos hQ_pos hQ_pos
  have hQ_le_QQ : Q ≤ Q * Q := Nat.le_mul_of_pos_right Q hQ_pos
  have hdel1_len : (deltaTableList A).length = σ * 2 ^ n * (A.numStates * A.numStates) := by
    rw [length_deltaTableList]; ring
  have hdel2_len : (deltaTableList B).length = σ * 2 ^ n * (B.numStates * B.numStates) := by
    rw [length_deltaTableList]; ring
  have hp1_end : 0 < σ * 2 ^ n → pDel1 + σ * 2 ^ n * (A.numStates * A.numStates) ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hdel1_len]; exact Nat.mul_pos hpos (Nat.mul_pos hQ1_pos hQ1_pos)))
    rw [hdel1_len] at this; exact this
  have hp2_end : 0 < σ * 2 ^ n → pDel2 + σ * 2 ^ n * (B.numStates * B.numStates) ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hdel2_len]; exact Nat.mul_pos hpos (Nat.mul_pos hQ2_pos hQ2_pos)))
    rw [hdel2_len] at this; exact this
  have hpO_end : 0 < σ * 2 ^ n * (Q * Q) → pDelOut + σ * 2 ^ n * (Q * Q) ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- Q := Q1 * Q2
  have hQ_eq : Q_1 = Q := hQ_1
  subst hQ_eq
  sep_step -- QQ := Q * Q
  sep_step -- tot := symCount * QQ
  subst htot
  sep_step -- idx := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pDel1, pDel2, pDelOut, A.numStates, B.numStates, σ * 2 ^ n,
        Q, Q * Q, σ * 2 ^ n * (Q * Q), st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2],
      DtaAndDelInv A B st.1 st.2.1,
      140 * (σ * 2 ^ n * (Q * Q) - st.1) + 12,
      [Assn.list pDel1 (deltaTableList A), Assn.list pDel2 (deltaTableList B), Assn.list pDelOut st.2.1]⟩ : SInv))
    (fun st => σ * 2 ^ n * (Q * Q) - st.1)
    from (0, out0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨idx, out, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
  · rw [DtaAndDelInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    change idx ≤ σ * 2 ^ n * (Q * Q) at hidx_le
    change out.length = σ * 2 ^ n * (Q * Q) at hout_len
    have hsym_pos : 0 < σ * 2 ^ n := by
      by_contra h0; simp [show σ * 2 ^ n = 0 by wr_omega] at hcond
    wr_set sym := idx / (Q * Q)
    wr_set rem := idx % (Q * Q)
    wr_set ql := rem / Q
    wr_set qr := rem % Q
    wr_set ql1 := ql / B.numStates
    wr_set ql2 := ql % B.numStates
    wr_set qr1 := qr / B.numStates
    wr_set qr2 := qr % B.numStates
    have hsym_lt : sym < σ * 2 ^ n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcond)
    have hrem_lt : rem < Q * Q := Nat.mod_lt idx hQQ_pos
    have hql_lt : ql < Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
    have hqr_lt : qr < Q := Nat.mod_lt rem hQ_pos
    have hql1_lt : ql1 < A.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hql_lt)
    have hql2_lt : ql2 < B.numStates := Nat.mod_lt ql hQ2_pos
    have hqr1_lt : qr1 < A.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hqr_lt)
    have hqr2_lt : qr2 < B.numStates := Nat.mod_lt qr hQ2_pos
    have hi1_lt : (sym * A.numStates + ql1) * A.numStates + qr1 < σ * 2 ^ n * (A.numStates * A.numStates) := by
      have ha : sym * A.numStates + ql1 + 1 ≤ σ * 2 ^ n * A.numStates := by
        have := Nat.mul_le_mul_right A.numStates (show sym + 1 ≤ σ * 2 ^ n by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have hb := Nat.mul_le_mul_right A.numStates ha
      rw [Nat.add_mul, Nat.one_mul] at hb
      have hc : σ * 2 ^ n * A.numStates * A.numStates = σ * 2 ^ n * (A.numStates * A.numStates) := by ring
      wr_omega
    have hi2_lt : (sym * B.numStates + ql2) * B.numStates + qr2 < σ * 2 ^ n * (B.numStates * B.numStates) := by
      have ha : sym * B.numStates + ql2 + 1 ≤ σ * 2 ^ n * B.numStates := by
        have := Nat.mul_le_mul_right B.numStates (show sym + 1 ≤ σ * 2 ^ n by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have hb := Nat.mul_le_mul_right B.numStates ha
      rw [Nat.add_mul, Nat.one_mul] at hb
      have hc : σ * 2 ^ n * B.numStates * B.numStates = σ * 2 ^ n * (B.numStates * B.numStates) := by ring
      wr_omega
    have hQ1_le_Q : A.numStates * A.numStates ≤ Q * Q :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hQ2_pos) (Nat.le_mul_of_pos_right _ hQ2_pos)
    have hQ2_le_Q : B.numStates * B.numStates ≤ Q * Q :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hQ1_pos) (Nat.le_mul_of_pos_left _ hQ1_pos)
    have hsQ1_le : sym * A.numStates + ql1 ≤ (sym * A.numStates + ql1) * A.numStates + qr1 :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ hQ1_pos) (Nat.le_add_right _ _)
    have hsQ2_le : sym * B.numStates + ql2 ≤ (sym * B.numStates + ql2) * B.numStates + qr2 :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ hQ2_pos) (Nat.le_add_right _ _)
    have htot1_le : σ * 2 ^ n * (A.numStates * A.numStates) ≤ σ * 2 ^ n * (Q * Q) :=
      Nat.mul_le_mul_left _ hQ1_le_Q
    have htot2_le : σ * 2 ^ n * (B.numStates * B.numStates) ≤ σ * 2 ^ n * (Q * Q) :=
      Nat.mul_le_mul_left _ hQ2_le_Q
    have hidx1_lt : (sym * A.numStates + ql1) * A.numStates + qr1 < (deltaTableList A).length := by
      rw [hdel1_len]; exact hi1_lt
    have hidx2_lt : (sym * B.numStates + ql2) * B.numStates + qr2 < (deltaTableList B).length := by
      rw [hdel2_len]; exact hi2_lt
    have hd1_lt : (deltaTableList A)[(sym * A.numStates + ql1) * A.numStates + qr1]'hidx1_lt < A.numStates :=
      deltaTableList_lt A _ (List.getElem_mem hidx1_lt)
    have hd2_lt : (deltaTableList B)[(sym * B.numStates + ql2) * B.numStates + qr2]'hidx2_lt < B.numStates :=
      deltaTableList_lt B _ (List.getElem_mem hidx2_lt)
    have hval_lt : (deltaTableList A)[(sym * A.numStates + ql1) * A.numStates + qr1]'hidx1_lt * B.numStates +
        (deltaTableList B)[(sym * B.numStates + ql2) * B.numStates + qr2]'hidx2_lt < Q := by
      have := Nat.mul_le_mul_right B.numStates (show (deltaTableList A)[(sym * A.numStates + ql1) * A.numStates + qr1]'hidx1_lt + 1 ≤ A.numStates by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    sep_step -- sym := idx / QQ
    sep_step -- rem := idx % QQ
    sep_step -- ql := rem / Q
    sep_step -- qr := rem % Q
    sep_step -- ql1 := ql / Q2
    sep_step -- ql2 := ql % Q2
    sep_step -- qr1 := qr / Q2
    sep_step -- qr2 := qr % Q2
    have hsym_eq1 : sym_1 = sym := hsym_1
    have hrem_eq1 : rem_1 = rem := hrem_1
    have hql1_eq1 : ql1_1 = ql1 := by rw [hql1_1, hrem_eq1]
    have hql2_eq1 : ql2_1 = ql2 := by rw [hql2_1, hrem_eq1]
    have hqr1_eq1 : qr1_1 = qr1 := by rw [hqr1_1, hrem_eq1]
    have hqr2_eq1 : qr2_1 = qr2 := by rw [hqr2_1, hrem_eq1]
    rw [hsym_eq1, hql1_eq1, hql2_eq1, hqr1_eq1, hqr2_eq1]
    sep_step -- d1 := mem[...]
    sep_step -- d2 := mem[...]
    sep_step -- mem[pDelOut + idx] := d1 * Q2 + d2
    have hinv' : DtaAndDelInv A B (idx + 1)
        (out.set idx ((deltaTableList A)[(sym * A.numStates + ql1) * A.numStates + qr1]'hidx1_lt * B.numStates +
                      (deltaTableList B)[(sym * B.numStates + ql2) * B.numStates + qr2]'hidx2_lt)) := by
      rw [DtaAndDelInv_def]
      have hQQ_eq : Q * Q = A.numStates * B.numStates * (A.numStates * B.numStates) := rfl
      refine ⟨by rw [← hQQ_eq]; wr_omega, by simp [hout_len, hQQ_eq], fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega),
          List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact hprev i hilt
      · rw [List.getD_eq_getElem _ _ (by simp [hout_len]; wr_omega),
          List.getElem_set_self, List.getD_eq_getElem _ _ (by
            rw [length_deltaTableList]; dsimp only [DTA.and]
            have : σ * (2 ^ n * (A.numStates * B.numStates) * (A.numStates * B.numStates)) = σ * 2 ^ n * (Q * Q) := by
              dsimp only [Q]; ring
            wr_omega)]
        have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
        have ha_lt : sym / 2 ^ n < σ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsym_lt)
        have hv_lt : sym % 2 ^ n < 2 ^ n := Nat.mod_lt sym hpow_pos
        have hsym_eq : sym / 2 ^ n * 2 ^ n + sym % 2 ^ n = sym := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod sym (2 ^ n)
        have hidx_eq : (sym / 2 ^ n * 2 ^ n + sym % 2 ^ n) * Q * Q + ql * Q + qr = i := by
          rw [hsym_eq]
          have h1 : sym * (Q * Q) + rem = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i (Q * Q)
          have h2 : ql * Q + qr = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem Q
          calc sym * Q * Q + ql * Q + qr = sym * (Q * Q) + (ql * Q + qr) := by ring
            _ = i := by rw [h2, h1]
        have hgAB := deltaTableList_getElem_av (A.and B) ⟨sym / 2 ^ n, ha_lt⟩ ⟨sym % 2 ^ n, hv_lt⟩
          ⟨ql, hql_lt⟩ ⟨qr, hqr_lt⟩
        have hgA := deltaTableList_getElem_av A ⟨sym / 2 ^ n, ha_lt⟩ ⟨sym % 2 ^ n, hv_lt⟩
          ⟨ql1, hql1_lt⟩ ⟨qr1, hqr1_lt⟩
        have hgB := deltaTableList_getElem_av B ⟨sym / 2 ^ n, ha_lt⟩ ⟨sym % 2 ^ n, hv_lt⟩
          ⟨ql2, hql2_lt⟩ ⟨qr2, hqr2_lt⟩
        have hidxA : (sym / 2 ^ n * 2 ^ n + sym % 2 ^ n) * A.numStates * A.numStates +
            ql1 * A.numStates + qr1 = (sym * A.numStates + ql1) * A.numStates + qr1 := by
          rw [hsym_eq]; ring
        have hidxB : (sym / 2 ^ n * 2 ^ n + sym % 2 ^ n) * B.numStates * B.numStates +
            ql2 * B.numStates + qr2 = (sym * B.numStates + ql2) * B.numStates + qr2 := by
          rw [hsym_eq]; ring
        change (deltaTableList (A.and B))[(sym / 2 ^ n * 2 ^ n + sym % 2 ^ n) * Q * Q + ql * Q + qr]'_ = _ at hgAB
        simp only [hidx_eq] at hgAB
        simp only [hidxA] at hgA
        simp only [hidxB] at hgB
        rw [hgAB, hgA, hgB]
        rfl
    sep_step -- idx := idx + 1
  · rw [DtaAndDelInv_def] at hinv
    rcases hinv with ⟨hidx_le, hout_len, hprev⟩
    change idx ≤ σ * 2 ^ n * (Q * Q) at hidx_le
    change out.length = σ * 2 ^ n * (Q * Q) at hout_len
    have hidx_eq : idx = σ * 2 ^ n * (Q * Q) := by wr_omega
    subst hidx_eq
    have hout_eq : out = deltaTableList (A.and B) := by
      apply List.ext_getElem
      · rw [length_deltaTableList]; dsimp only [DTA.and]; rw [hout_len]; ring
      · intro i hi1 hi2
        rw [← List.getD_eq_getElem out 0 hi1, ← List.getD_eq_getElem (deltaTableList (A.and B)) 0 hi2]
        exact hprev i (by wr_omega)
    sep_apply (show Assn.list pDelOut out = Assn.list pDelOut (deltaTableList (A.and B)) from congrArg _ hout_eq)
    sep_step -- return 0

end WramDTABuild2

end MinorDecomp.Dyn
