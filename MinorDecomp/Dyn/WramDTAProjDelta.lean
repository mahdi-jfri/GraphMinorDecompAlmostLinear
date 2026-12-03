module

public import MinorDecomp.Dyn.WramDTAProj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Word-RAM Projection Transition Table Builder (`DTA.project.delta`)

Implements and verifies deterministic parameter-free Word-RAM procedures computing the flat
`deltaTableList A.project` for powerset projection `A.project`:

1. `dtaProjMarkRow` (`O(Q + 1)`): given a fixed `ql` (with bit `ql` set in `Sl`), scans
   `qr = 0 .. Q - 1` with bit `qr` set in `Sr` and marks both `delta(sym0, ql, qr)` and
   `delta(sym1, ql, qr)` in `pHit[0..Q)`.
2. `dtaProjStep` (`O(Q² + 1)`): runs `dtaProjMarkRow` for each `ql` set in `Sl`, then packs and
   clears `pHit[0..Q)` into the bitmask `mask = (A.project.delta (a, bits) Sl Sr).1 < 2^Q`.
3. `dtaBuildProjDelta` (`O(σ · 2^n · 2^{2Q} · (Q² + 1))`): single flat loop filling
   `deltaTableList A.project`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

section WramDTAProjDelta

lemma decodeBits_two_mul {n : ℕ} (v : Fin (2 ^ n)) (b : Bool) :
    decodeBits (n + 1) ⟨2 * v.1 + if b then 1 else 0, by rw [Nat.pow_succ]; cases b <;> simp <;> wr_omega⟩ =
      Fin.cons b (decodeBits n v) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [decodeBits, Fin.val_zero, Fin.cons_zero, Nat.testBit_zero]
    cases b <;> simp
  · intro j
    simp only [decodeBits, Fin.val_succ, Fin.cons_succ, Nat.testBit_succ]
    have hdiv : (2 * v.1 + if b then 1 else 0) / 2 = v.1 := by
      cases b <;> simp <;> wr_omega
    rw [hdiv]

lemma deltaTableList_project_getElem {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (a : Fin σ) (v : Fin (2 ^ n)) (Sl Sr : Fin (2 ^ A.numStates)) :
    let Q := A.numStates
    let sym := a.1 * 2 ^ n + v.1
    let sym0 := 2 * sym
    let sym1 := 2 * sym + 1
    let v0 : Fin (2 ^ (n + 1)) := ⟨2 * v.1, by rw [Nat.pow_succ]; wr_omega⟩
    let v1 : Fin (2 ^ (n + 1)) := ⟨2 * v.1 + 1, by rw [Nat.pow_succ]; wr_omega⟩
    (A.project.delta (a, decodeBits n v) Sl Sr).1 =
      packBits fun q : Fin Q =>
        anyFin fun ql : Fin Q => anyFin fun qr : Fin Q =>
          (Sl.1.testBit ql.1 && Sr.1.testBit qr.1) &&
            (decide ((deltaTableList A).getD (sym0 * Q * Q + ql.1 * Q + qr.1) 0 = q.1) ||
             decide ((deltaTableList A).getD (sym1 * Q * Q + ql.1 * Q + qr.1) 0 = q.1)) := by
  intro Q sym sym0 sym1 v0 v1
  dsimp only [DTA.project]
  congr 1
  funext q
  congr 1
  funext ql
  congr 1
  funext qr
  have hsym0 : sym0 = a.1 * 2 ^ (n + 1) + v0.1 := by
    dsimp only [sym0, sym, v0]; rw [Nat.pow_succ]; ring
  have hsym1 : sym1 = a.1 * 2 ^ (n + 1) + v1.1 := by
    dsimp only [sym1, sym, v1]; rw [Nat.pow_succ]; ring
  have h0_lt : sym0 * Q * Q + ql.1 * Q + qr.1 < (deltaTableList A).length := by
    rw [length_deltaTableList, hsym0]
    have h1 : a.1 * 2 ^ (n + 1) + v0.1 < σ * 2 ^ (n + 1) := by
      have := Nat.mul_le_mul_right (2 ^ (n + 1)) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have h2 := Nat.mul_le_mul_right Q (show (a.1 * 2 ^ (n + 1) + v0.1) + 1 ≤ σ * 2 ^ (n + 1) by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : (a.1 * 2 ^ (n + 1) + v0.1) * Q + ql.1 + 1 ≤ σ * 2 ^ (n + 1) * Q := by wr_omega
    have h4 := Nat.mul_le_mul_right Q h3
    rw [Nat.add_mul, Nat.one_mul] at h4
    have h4' : ((a.1 * 2 ^ (n + 1) + v0.1) * Q + ql.1) * Q = (a.1 * 2 ^ (n + 1) + v0.1) * Q * Q + ql.1 * Q := by ring
    have h5 : σ * (2 ^ (n + 1) * A.numStates * A.numStates) = σ * 2 ^ (n + 1) * Q * Q := by dsimp only [Q]; ring
    rw [h5]; wr_omega
  have h1_lt : sym1 * Q * Q + ql.1 * Q + qr.1 < (deltaTableList A).length := by
    rw [length_deltaTableList, hsym1]
    have h1 : a.1 * 2 ^ (n + 1) + v1.1 < σ * 2 ^ (n + 1) := by
      have := Nat.mul_le_mul_right (2 ^ (n + 1)) (show a.1 + 1 ≤ σ by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have h2 := Nat.mul_le_mul_right Q (show (a.1 * 2 ^ (n + 1) + v1.1) + 1 ≤ σ * 2 ^ (n + 1) by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : (a.1 * 2 ^ (n + 1) + v1.1) * Q + ql.1 + 1 ≤ σ * 2 ^ (n + 1) * Q := by wr_omega
    have h4 := Nat.mul_le_mul_right Q h3
    rw [Nat.add_mul, Nat.one_mul] at h4
    have h4' : ((a.1 * 2 ^ (n + 1) + v1.1) * Q + ql.1) * Q = (a.1 * 2 ^ (n + 1) + v1.1) * Q * Q + ql.1 * Q := by ring
    have h5 : σ * (2 ^ (n + 1) * A.numStates * A.numStates) = σ * 2 ^ (n + 1) * Q * Q := by dsimp only [Q]; ring
    rw [h5]; wr_omega
  have hget0 : (deltaTableList A).getD (sym0 * Q * Q + ql.1 * Q + qr.1) 0 =
      (A.delta (a, Fin.cons false (decodeBits n v)) ql qr).1 := by
    rw [List.getD_eq_getElem _ _ h0_lt]
    have h := deltaTableList_getElem_av A a v0 ql qr
    have hdec := decodeBits_two_mul v false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdec
    rw [hdec] at h
    simpa only [hsym0] using h
  have hget1 : (deltaTableList A).getD (sym1 * Q * Q + ql.1 * Q + qr.1) 0 =
      (A.delta (a, Fin.cons true (decodeBits n v)) ql qr).1 := by
    rw [List.getD_eq_getElem _ _ h1_lt]
    have h := deltaTableList_getElem_av A a v1 ql qr
    have hdec := decodeBits_two_mul v true
    simp only [↓reduceIte] at hdec
    rw [hdec] at h
    simpa only [hsym1] using h
  rw [hget0, hget1]
  simp only [Fin.ext_iff]

/-! ## 1. `dtaProjMarkRow`: mark transitions for one active `ql` over all `qr < Q` (`O(Q + 1)`) -/

wram_def dtaProjMarkRow (pDelIn, pHit, Q, base0, base1, Sr) {
  qr := 0
  cur := Sr
  while qr < Q {
    bit := cur % 2
    if bit == 1 {
      q0 := mem[pDelIn + (base0 + qr)]
      mem[pHit + q0] := 1
      q1 := mem[pDelIn + (base1 + qr)]
      mem[pHit + q1] := 1
    }
    cur := cur / 2
    qr := qr + 1
  }
  return 0
}

structure DtaProjRowIn where
  delIn : List ℕ
  hit : List ℕ
  Q : ℕ
  base0 : ℕ
  base1 : ℕ
  Sr : ℕ

def dtaProjRowModel (delIn : List ℕ) (Q base0 base1 Sr : ℕ) (hit : List ℕ) (k : ℕ) : List ℕ :=
  match k with
  | 0 => hit
  | k' + 1 =>
    let hPrev := dtaProjRowModel delIn Q base0 base1 Sr hit k'
    if Sr.testBit k' then
      (hPrev.set (delIn.getD (base0 + k') 0) 1).set (delIn.getD (base1 + k') 0) 1
    else hPrev

lemma dtaProjRowModel_length (delIn : List ℕ) (Q base0 base1 Sr : ℕ) (hit : List ℕ) (k : ℕ) :
    (dtaProjRowModel delIn Q base0 base1 Sr hit k).length = hit.length := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [dtaProjRowModel]; split_ifs <;> simp [ih]

lemma dtaProjRowModel_getD_eq_one_iff (delIn : List ℕ) (Q base0 base1 Sr : ℕ) (hit : List ℕ)
    (hlen : hit.length = Q) (hvals : ∀ i < delIn.length, delIn.getD i 0 < Q)
    (hb0 : base0 + Q ≤ delIn.length) (hb1 : base1 + Q ≤ delIn.length) :
    ∀ k ≤ Q, ∀ q < Q,
      (dtaProjRowModel delIn Q base0 base1 Sr hit k).getD q 0 = 1 ↔
        hit.getD q 0 = 1 ∨
        ∃ qr < k, Sr.testBit qr = true ∧
          (delIn.getD (base0 + qr) 0 = q ∨ delIn.getD (base1 + qr) 0 = q) := by
  intro k hk
  induction k with
  | zero =>
    intro q _
    simp [dtaProjRowModel]
  | succ k ih =>
    intro q hq
    have hk_le : k ≤ Q := by wr_omega
    have hq0_lt : delIn.getD (base0 + k) 0 < Q := hvals (base0 + k) (by wr_omega)
    have hq1_lt : delIn.getD (base1 + k) 0 < Q := hvals (base1 + k) (by wr_omega)
    wr_set prev := dtaProjRowModel delIn Q base0 base1 Sr hit k
    have hplen : prev.length = Q := by rw [dtaProjRowModel_length, hlen]
    dsimp only [dtaProjRowModel]
    split_ifs with htb
    · have hget : ((prev.set (delIn.getD (base0 + k) 0) 1).set (delIn.getD (base1 + k) 0) 1).getD q 0 =
          if delIn.getD (base1 + k) 0 = q then 1
          else if delIn.getD (base0 + k) 0 = q then 1
          else prev.getD q 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hplen]; exact hq)]
        by_cases h1 : delIn.getD (base1 + k) 0 = q
        · simp only [h1, List.getElem_set_self, ↓reduceIte]
        · rw [List.getElem_set_ne (by wr_omega)]
          simp only [h1, ↓reduceIte]
          by_cases h0 : delIn.getD (base0 + k) 0 = q
          · simp only [h0, List.getElem_set_self, ↓reduceIte]
          · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem prev 0 (by wr_omega)]
            simp only [h0, ↓reduceIte]
      rw [hget]
      constructor
      · intro h
        by_cases h1 : delIn.getD (base1 + k) 0 = q
        · exact Or.inr ⟨k, by wr_omega, htb, Or.inr h1⟩
        · by_cases h0 : delIn.getD (base0 + k) 0 = q
          · exact Or.inr ⟨k, by wr_omega, htb, Or.inl h0⟩
          · simp only [h1, h0, ↓reduceIte] at h
            rcases (ih hk_le q hq).mp h with hhit | ⟨qr, hqr, htbr, hdel⟩
            · exact Or.inl hhit
            · exact Or.inr ⟨qr, by wr_omega, htbr, hdel⟩
      · rintro (hhit | ⟨qr, hqr, htbr, hdel⟩)
        · split_ifs
          · rfl
          · rfl
          · exact (ih hk_le q hq).mpr (Or.inl hhit)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hqr) with hlt | rfl
          · split_ifs
            · rfl
            · rfl
            · exact (ih hk_le q hq).mpr (Or.inr ⟨qr, hlt, htbr, hdel⟩)
          · rcases hdel with h0 | h1
            · split_ifs <;> simp_all
            · simp only [h1, ↓reduceIte]
    · rw [ih hk_le q hq]
      constructor
      · rintro (hhit | ⟨qr, hqr, htbr, hdel⟩)
        · exact Or.inl hhit
        · exact Or.inr ⟨qr, by wr_omega, htbr, hdel⟩
      · rintro (hhit | ⟨qr, hqr, htbr, hdel⟩)
        · exact Or.inl hhit
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hqr) with hlt | rfl
          · exact Or.inr ⟨qr, hlt, htbr, hdel⟩
          · exact absurd htbr htb

def dtaProjMarkRowSpec (ws : ℕ) : Spec DtaProjRowIn where
  pre := fun d args =>
    ⨆ (pDelIn : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pHit, d.Q, d.base0, d.base1, d.Sr] ∧
        d.hit.length = d.Q ∧
        d.base0 + d.Q ≤ d.delIn.length ∧
        d.base1 + d.Q ≤ d.delIn.length ∧
        (∀ x ∈ d.delIn, x < d.Q) ∧
        d.Sr < 2 ^ d.Q ∧
        d.delIn.length + 2 ^ d.Q + d.Q + 32 < 2 ^ ws⌝ *
      Assn.list pDelIn d.delIn * Assn.list pHit d.hit
  post := fun d args _ =>
    ⨆ (pDelIn : ℕ) (pHit : ℕ),
      ⌜args = [pDelIn, pHit, d.Q, d.base0, d.base1, d.Sr]⌝ *
      Assn.list pDelIn d.delIn *
      Assn.list pHit (dtaProjRowModel d.delIn d.Q d.base0 d.base1 d.Sr d.hit d.Q)

private irreducible_def DtaProjRowInv (d : DtaProjRowIn) (qr cur : ℕ) (hitCur : List ℕ) : Prop :=
  qr ≤ d.Q ∧ cur = d.Sr / 2 ^ qr ∧
  hitCur = dtaProjRowModel d.delIn d.Q d.base0 d.base1 d.Sr d.hit qr

set_option maxHeartbeats 600000 in
theorem dtaProjMarkRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaProjMarkRow) :
    Meets ws prog f ((dtaProjMarkRowSpec ws).withCost fun d _ => 110 * d.Q + 40) := by
  sep_enter d with hhit_len hb0 hb1 hdel_lt hSr_lt hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hpD_end : 0 < d.delIn.length → pDelIn + d.delIn.length ≤ 2 ^ ws := fun hpos =>
    hwords (List.ne_nil_of_length_pos hpos)
  have hpH_end : 0 < d.Q → pHit + d.Q ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- qr := 0
  sep_step -- cur := Sr
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pDelIn, pHit, d.Q, d.base0, d.base1, d.Sr, st.1, st.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      DtaProjRowInv d st.1 st.2.1 st.2.2.1,
      110 * (d.Q - st.1) + 12,
      [Assn.list pDelIn d.delIn, Assn.list pHit st.2.2.1]⟩ : SInv))
    (fun st => d.Q - st.1)
    from (0, d.Sr, d.hit, 0, 0, 0)
    with ⟨qr, cur, hitCur, rbit, rq0, rq1⟩
  · rw [DtaProjRowInv_def] at hinv
    rcases hinv with ⟨hqr_le, hcur_eq, hhit_eq⟩
    have hhc_len : hitCur.length = d.Q := by rw [hhit_eq, dtaProjRowModel_length, hhit_len]
    have hcur_div2 : cur / 2 = d.Sr / 2 ^ (qr + 1) := by
      rw [hcur_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have htb_iff : d.Sr.testBit qr = true ↔ cur % 2 = 1 := by
      rw [testBit_eq_true_iff_div_mod, hcur_eq]
    have h0_lt : d.base0 + qr < d.delIn.length := by wr_omega
    have h1_lt : d.base1 + qr < d.delIn.length := by wr_omega
    have hq0_lt : d.delIn[d.base0 + qr]'h0_lt < d.Q := hdel_lt _ (List.getElem_mem h0_lt)
    have hq1_lt : d.delIn[d.base1 + qr]'h1_lt < d.Q := hdel_lt _ (List.getElem_mem h1_lt)
    have h0_get : d.delIn[d.base0 + qr]'h0_lt = d.delIn.getD (d.base0 + qr) 0 :=
      (List.getD_eq_getElem _ _ h0_lt).symm
    have h1_get : d.delIn[d.base1 + qr]'h1_lt = d.delIn.getD (d.base1 + qr) 0 :=
      (List.getD_eq_getElem _ _ h1_lt).symm
    sep_step -- bit := cur % 2
    sep_step -- if bit == 1
    · have htb : d.Sr.testBit qr = true := htb_iff.mpr (by assumption)
      sep_step -- seq_assoc
      sep_step -- q0 := mem[pDelIn + (base0 + qr)]
      sep_step -- mem[pHit + q0] := 1
      sep_step -- q1 := mem[pDelIn + (base1 + qr)]
      sep_step -- mem[pHit + q1] := 1
      sep_step -- seq_assoc
      sep_step -- cur := cur / 2
      have hinv' : DtaProjRowInv d (qr + 1) (cur / 2)
          ((hitCur.set q0 1).set q1 1) := by
        rw [DtaProjRowInv_def]
        refine ⟨by wr_omega, hcur_div2, ?_⟩
        dsimp only [dtaProjRowModel]
        simp only [htb, ↓reduceIte, ← hhit_eq, hq0, hq1, h0_get, h1_get]
      sep_step -- qr := qr + 1
      sep_step -- loop back
    · have htb : d.Sr.testBit qr = false := by
        cases h : d.Sr.testBit qr
        · rfl
        · exfalso; have := htb_iff.mp h; wr_omega
      sep_step -- skip
      sep_step -- cur := cur / 2
      have hinv' : DtaProjRowInv d (qr + 1) (cur / 2) hitCur := by
        rw [DtaProjRowInv_def]
        refine ⟨by wr_omega, hcur_div2, ?_⟩
        dsimp only [dtaProjRowModel]
        simp only [htb, Bool.false_eq_true, ↓reduceIte, ← hhit_eq]
      sep_step -- qr := qr + 1
  · rw [DtaProjRowInv_def] at hinv
    rcases hinv with ⟨hqr_le, _, hhit_eq⟩
    have hqr_eq : qr = d.Q := by wr_omega
    subst hqr_eq
    sep_apply (show Assn.list pHit hitCur =
      Assn.list pHit (dtaProjRowModel d.delIn d.Q d.base0 d.base1 d.Sr d.hit d.Q) from congrArg _ hhit_eq)
    sep_step -- return 0
  · rw [DtaProjRowInv_def]; exact ⟨Nat.zero_le _, by simp, rfl⟩

/-! ## 2. `dtaPackAndClearHit`: packs `pHit[0..Q)` into bitmask and zeroes `pHit` (`O(Q + 1)`) -/

wram_def dtaPackAndClearHit (pHit, Q) {
  mask := 0
  pw := 1
  q := 0
  while q < Q {
    h := mem[pHit + q]
    if h == 1 {
      mask := mask + pw
    }
    mem[pHit + q] := 0
    pw := pw * 2
    q := q + 1
  }
  return mask
}

def packHitPrefix (hit : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packHitPrefix hit k + (if hit.getD k 0 = 1 then 2 ^ k else 0)

lemma packHitPrefix_lt (hit : List ℕ) : ∀ k, packHitPrefix hit k < 2 ^ k
  | 0 => by simp [packHitPrefix]
  | k + 1 => by
    have ih := packHitPrefix_lt hit k
    dsimp only [packHitPrefix]
    rw [Nat.pow_succ]; split_ifs <;> wr_omega

lemma packHitPrefix_eq_packBits {Q : ℕ} (hit : List ℕ) :
    packHitPrefix hit Q = packBits (fun q : Fin Q => decide (hit.getD q.1 0 = 1)) := by
  have hgen : ∀ (k : ℕ) (f : ℕ → Bool),
      (Nat.rec 0 (fun j acc => acc + if f j = true then 2 ^ j else 0) k) =
      packBits (fun q : Fin k => f q.1) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      have hrec : ∀ m (g : ℕ → Bool),
          (Nat.rec 0 (fun j acc => acc + if g j = true then 2 ^ j else 0) (m + 1)) =
          (if g 0 = true then 1 else 0) +
          2 * (Nat.rec 0 (fun j acc => acc + if g (j + 1) = true then 2 ^ j else 0) m) := by
        intro m
        induction m with
        | zero => intro g; simp
        | succ m ihm =>
          intro g
          have h1 := ihm g
          dsimp only at h1 ⊢
          rw [h1]
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          split_ifs <;> wr_omega
      rw [hrec k f, ih (fun j => f (j + 1))]
      rfl
  have heq : packHitPrefix hit Q =
      Nat.rec 0 (fun j acc => acc + if decide (hit.getD j 0 = 1) = true then 2 ^ j else 0) Q := by
    induction Q with
    | zero => rfl
    | succ k ih => simp [packHitPrefix, ih]
  rw [heq, hgen]

def dtaPackAndClearHitSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun hit args =>
    ⨆ (pHit : ℕ),
      ⌜args = [pHit, hit.length] ∧ 2 ^ hit.length + hit.length + 32 < 2 ^ ws⌝ *
      Assn.list pHit hit
  post := fun hit args mask =>
    ⨆ (pHit : ℕ),
      ⌜args = [pHit, hit.length] ∧ mask = packHitPrefix hit hit.length⌝ *
      Assn.list pHit (List.replicate hit.length 0)

private irreducible_def DtaPackInv (hit : List ℕ) (q mask pw : ℕ) (cur : List ℕ) : Prop :=
  q ≤ hit.length ∧ mask = packHitPrefix hit q ∧ pw = 2 ^ q ∧ cur.length = hit.length ∧
  (∀ i < q, cur.getD i 0 = 0) ∧
  (∀ i, q ≤ i → i < hit.length → cur.getD i 0 = hit.getD i 0)

set_option maxHeartbeats 600000 in
theorem dtaPackAndClearHit_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some dtaPackAndClearHit) :
    Meets ws prog f ((dtaPackAndClearHitSpec ws).withCost fun hit _ => 110 * hit.length + 40) := by
  sep_enter hit with hws
  sep_words
  have h32_ws : 32 < 2 ^ ws := lt_of_le_of_lt (Nat.le_add_left 32 _) hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have hpH_end : 0 < hit.length → pHit + hit.length ≤ 2 ^ ws := fun hpos =>
    hwords (List.ne_nil_of_length_pos hpos)
  sep_step -- mask := 0
  sep_step -- pw := 1
  sep_step -- q := 0
  sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × ℕ =>
    (⟨[pHit, hit.length, st.2.1, st.2.2.1, st.1, st.2.2.2.2],
      DtaPackInv hit st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      110 * (hit.length - st.1) + 12,
      [Assn.list pHit st.2.2.2.1]⟩ : SInv))
    (fun st => hit.length - st.1)
    from (0, 0, 1, hit, 0)
    with ⟨q, mask, pw, cur, rh⟩
  · rw [DtaPackInv_def] at hinv
    rcases hinv with ⟨hq_le, hmask_eq, hpw_eq, hcur_len, hzero, hrest⟩
    have hpow_le : 2 ^ (q + 1) ≤ 2 ^ hit.length := Nat.pow_le_pow_right (by wr_omega) hcond
    have hpw2_ws : pw * 2 < 2 ^ ws := by rw [hpw_eq, ← Nat.pow_succ]; wr_omega
    have hmask_lt : mask < 2 ^ q := by rw [hmask_eq]; exact packHitPrefix_lt hit q
    have hmask_add_ws : mask + pw < 2 ^ ws := by
      have : 2 ^ q + 2 ^ q = 2 ^ (q + 1) := by rw [Nat.pow_succ]; wr_omega
      rw [hpw_eq]; wr_omega
    have hget_eq : cur[q]'(by wr_omega) = hit.getD q 0 := by
      rw [← List.getD_eq_getElem cur 0 (by wr_omega)]; exact hrest q le_rfl hcond
    sep_step -- h := mem[pHit + q]
    sep_step -- if h == 1
    · have hq1 : hit.getD q 0 = 1 := by rw [← hget_eq]; wr_omega
      sep_step -- mask := mask + pw
      sep_step -- mem[pHit + q] := 0
      sep_step -- pw := pw * 2
      have hinv' : DtaPackInv hit (q + 1) (mask + pw) (pw * 2) (cur.set q 0) := by
        rw [DtaPackInv_def]
        refine ⟨by wr_omega, ?_, by rw [hpw_eq, Nat.pow_succ], by simp [hcur_len], ?_, ?_⟩
        · dsimp only [packHitPrefix]; simp only [hq1, ↓reduceIte, hmask_eq, hpw_eq]
        · intro i hi
          rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega)]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hzero i hilt
          · rw [List.getElem_set_self]
        · intro i hi1 hi2
          rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
          exact hrest i (by wr_omega) hi2
      sep_step -- q := q + 1
    · have hq0 : hit.getD q 0 ≠ 1 := by rw [← hget_eq]; wr_omega
      sep_step -- skip
      sep_step -- mem[pHit + q] := 0
      sep_step -- pw := pw * 2
      have hinv' : DtaPackInv hit (q + 1) mask (pw * 2) (cur.set q 0) := by
        rw [DtaPackInv_def]
        refine ⟨by wr_omega, ?_, by rw [hpw_eq, Nat.pow_succ], by simp [hcur_len], ?_, ?_⟩
        · dsimp only [packHitPrefix]; simp only [hq0, ↓reduceIte, Nat.add_zero, hmask_eq]
        · intro i hi
          rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega)]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · rw [List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hzero i hilt
          · rw [List.getElem_set_self]
        · intro i hi1 hi2
          rw [List.getD_eq_getElem _ _ (by simp [hcur_len]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
          exact hrest i (by wr_omega) hi2
      sep_step -- q := q + 1
  · rw [DtaPackInv_def] at hinv
    rcases hinv with ⟨hq_le, hmask_eq, _, hcur_len, hzero, _⟩
    have hq_eq : q = hit.length := by wr_omega
    subst hq_eq
    have hcur_eq : cur = List.replicate hit.length 0 := by
      apply List.ext_getElem
      · simp [hcur_len]
      · intro i hi1 hi2
        rw [List.getElem_replicate, ← List.getD_eq_getElem cur 0 hi1]
        exact hzero i (by wr_omega)
    sep_apply (show Assn.list pHit cur = Assn.list pHit (List.replicate hit.length 0) from congrArg _ hcur_eq)
    rw [hmask_eq]
    sep_step -- return mask
  · rw [DtaPackInv_def]
    exact ⟨Nat.zero_le _, rfl, rfl, rfl, fun i hi => by wr_omega, fun i _ _ => rfl⟩

end WramDTAProjDelta

end MinorDecomp.Dyn
