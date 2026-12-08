module

public import MinorDecomp.Lean.LocalSearchTry
public import MinorDecomp.Lean.LocalSearchOdo
import MinorDecomp.Wram.FastArithHook

/-!
# The loop over all splits (for Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) tries all splits of
`bd(A)` into three parts. Here a split is a list `D` of `β = |bd(A)|` digits in `{0, 1, 2}`.
The program `lsSearch` starts from the all-zero list and counts up in base 3 with `lsOdoNext`. For
each `D` it calls `lsTrySplit`. It stops at the first good answer, or after the all-`2` list.

The loop keeps this fact: no list of digits with a smaller value is a good split (`LsGood`). So
when the loop ends without an answer, no split is good (`LsNoSplit`). Each list is tried at most
once, so the loop makes at most `3^β` calls of `lsTrySplit`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The search found the separator `out` for the split `D`. The marks are those of `D`. -/
def LsHit (H : Graph) (I : List ℕ) (b₁ b₂ : ℕ) (D cA cB cV L : List ℕ) : Prop :=
  cA = lsMarkArr H.n (lsPartSet I D 0 I.length) 1 0 ∧
    cB = lsMarkArr H.n (lsPartSet I D 1 I.length) 1 0 ∧
    cV = lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1 ∧
    ∃ out, out <+: L ∧ LsAnswer H I D b₁ b₂ out ∧ out.headD 0 = 1

/-- No split of the boundary is good. -/
def LsNoSplit (H : Graph) (I : List ℕ) (b₁ b₂ : ℕ) : Prop :=
  ∀ E : List ℕ, E.length = I.length → (∀ x ∈ E, x < 3) → ¬ LsGood H I E b₁ b₂

/-- The fact kept by the loop of `lsSearch`. -/
structure LsSearchInv (H : Graph) (I : List ℕ) (b₁ b₂ : ℕ) (D cA cB cV L : List ℕ)
    (go found : ℕ) : Prop where
  lenD : D.length = I.length
  dig : ∀ x ∈ D, x < 3
  lenA : cA.length = H.n
  lenB : cB.length = H.n
  lenV : cV.length = H.n
  lenL : L.length = Flow.flowSpace H.n
  run : go = 1 → found = 0 ∧ L = List.replicate (Flow.flowSpace H.n) 0 ∧
    ∀ E : List ℕ, E.length = I.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E < Nat.ofDigits 3 D → ¬ LsGood H I E b₁ b₂
  hit : go ≠ 1 → found = 1 → LsHit H I b₁ b₂ D cA cB cV L
  miss : go ≠ 1 → found ≠ 1 →
    found = 0 ∧ L = List.replicate (Flow.flowSpace H.n) 0 ∧ LsNoSplit H I b₁ b₂

/-- After a bad split `D`, no list up to the value of `D` is good. -/
lemma ls_bad_upto {H : Graph} {I : List ℕ} {b₁ b₂ : ℕ} {D : List ℕ}
    (hlen : D.length = I.length) (hdig : ∀ x ∈ D, x < 3)
    (hrun : ∀ E : List ℕ, E.length = I.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E < Nat.ofDigits 3 D → ¬ LsGood H I E b₁ b₂)
    (hbad : ¬ LsGood H I D b₁ b₂) :
    ∀ E : List ℕ, E.length = I.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E ≤ Nat.ofDigits 3 D → ¬ LsGood H I E b₁ b₂ := by
  intro E hE hEd hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hrun E hE hEd hlt
  · rw [Nat.ofDigits_inj_of_len_eq (by norm_num) (hE.trans hlen.symm) hEd hdig heq]
    exact hbad

/-- After the last split `2 … 2`, no split is good. -/
lemma ls_noSplit_of_last {H : Graph} {I : List ℕ} {b₁ b₂ : ℕ} {D : List ℕ}
    (hlen : D.length = I.length) (hdig : ∀ x ∈ D, x < 3)
    (hrun : ∀ E : List ℕ, E.length = I.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E < Nat.ofDigits 3 D → ¬ LsGood H I E b₁ b₂)
    (hbad : ¬ LsGood H I D b₁ b₂) (hlast : D = List.replicate D.length 2) :
    LsNoSplit H I b₁ b₂ := by
  intro E hE hEd
  refine ls_bad_upto hlen hdig hrun hbad E hE hEd ?_
  have h1 := Nat.ofDigits_lt_base_pow_length (b := 3) (by norm_num) hEd
  have h2 := ofDigits_replicate_two D.length
  rw [← hlast] at h2
  rw [hE, ← hlen] at h1
  wr_omega

lemma ls_ofDigits_replicate_zero (β : ℕ) : Nat.ofDigits 3 (List.replicate β 0) = 0 := by
  induction β with
  | zero => simp
  | succ β ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma ls_getD_lt_three {D : List ℕ} (hdig : ∀ x ∈ D, x < 3) : ∀ t < D.length, D.getD t 0 < 3 :=
  fun t ht => by rw [List.getD_eq_getElem _ _ ht]; exact hdig _ (List.getElem_mem ht)

/-- The number of splits still to try. -/
def lsSearchLeft (β : ℕ) (D : List ℕ) (go : ℕ) : ℕ :=
  if go = 1 then 3 ^ β - Nat.ofDigits 3 D else 0

/-- The cost of one turn of the loop of `lsSearch`. -/
def lsSearchStep (n m β : ℕ) : ℕ := lsTryCost n m β + 30 * β + 80

/-- The cost of `lsSearch`: at most `3^β` turns of the loop. -/
def lsSearchCost (n m β : ℕ) : ℕ := 3 ^ β * lsSearchStep n m β + 14 * β + 60

/-- Try the splits in increasing order, and stop at the first good answer. Return `1` when one is
found. -/
wram_def lsSearch (tryP odoP fillP : ℕ)
    (idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h) {
  x := fillP(digP, beta, 0)
  go := 1
  found := 0
  while go == 1 {
    t := tryP(idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h)
    if t == 1 {
      go := 0
      found := 1
    } else {
      go := odoP(digP, beta)
    }
  }
  return found
}

/-- The spec of `lsSearch`. The input is `(G*, I, D₀, mA, mB, mV, b₁, b₂, R)` as for
`lsTrySplit`, where `D₀` is the old content of the digit array. -/
def lsSearchSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (H, I, D₀, mA, mB, mV, b₁, b₂, R) args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, o, b, e, H.n, b₁, b₂, h] ∧ H.IsValid ∧
        D₀.length = I.length ∧ (∀ t < I.length, I.getD t 0 < H.n) ∧
        mA.length = H.n ∧ mB.length = H.n ∧ mV.length = H.n ∧ I.length + 1 < 2 ^ w ∧
        h + Flow.flowSpace H.n < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      Wram.incAssn o b e H * Assn.list idxP I * Assn.list digP D₀ *
      Assn.list mAP mA * Assn.list mBP mB * Assn.list mVP mV *
      Assn.list h (List.replicate (Flow.flowSpace H.n) 0) *
      Assn.tank (h + Flow.flowSpace H.n) R
  post := fun (H, I, _D₀, _mA, _mB, _mV, b₁, b₂, R) args v =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (D : List ℕ) (cA : List ℕ) (cB : List ℕ) (cV : List ℕ) (L : List ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, o, b, e, H.n, b₁, b₂, h] ∧
        D.length = I.length ∧ (∀ x ∈ D, x < 3) ∧
        cA.length = H.n ∧ cB.length = H.n ∧ cV.length = H.n ∧
        L.length = Flow.flowSpace H.n ∧
        (v = 1 → LsHit H I b₁ b₂ D cA cB cV L) ∧
        (v ≠ 1 → v = 0 ∧ L = List.replicate (Flow.flowSpace H.n) 0 ∧ LsNoSplit H I b₁ b₂)⌝ *
      Wram.incAssn o b e H * Assn.list idxP I * Assn.list digP D *
      Assn.list mAP cA * Assn.list mBP cB * Assn.list mVP cV *
      Assn.list h L * Assn.tank (h + Flow.flowSpace H.n) R

theorem lsSearch_meets {w : ℕ} {p : Program} {f tryP odoP fillP : ℕ}
    (hp : p.procs[f]? = some (lsSearch tryP odoP fillP))
    (htry : Meets w p tryP ((lsTrySplitSpec w).withCost fun x _ =>
      lsTryCost x.1.n x.1.m x.2.1.length))
    (hodo : Meets w p odoP ((lsOdoNextSpec w).withCost fun D _ => 30 * D.length + 25))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((lsSearchSpec w).withCost fun x _ =>
      lsSearchCost x.1.n x.1.m x.2.1.length) := by
  sep_enter ⟨H, I, D₀, mA, mB, mV, b₁, b₂, R⟩ with hH hD₀ hIn hlA hlB hlV hw hhw hw15
  sep_step from (D₀, 0)
  sep_step
  sep_step
  wr_set C := lsSearchStep H.n H.m I.length
  -- Registers: [idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h, x, go, found, t]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[idxP, digP, I.length, mAP, mBP, mVP, o, b, e, H.n, b₁, b₂, h, 0,
       q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      LsSearchInv H I b₁ b₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2.1,
      lsSearchLeft I.length q.1 q.2.2.2.2.2.1 * C + 20,
      [Wram.incAssn o b e H, Assn.list idxP I, Assn.list digP q.1,
       Assn.list mAP q.2.1, Assn.list mBP q.2.2.1, Assn.list mVP q.2.2.2.1,
       Assn.list h q.2.2.2.2.1, Assn.tank (h + Flow.flowSpace H.n) R]⟩ : SInv))
    (fun q => lsSearchLeft I.length q.1 q.2.2.2.2.2.1)
    from (List.replicate I.length 0, mA, mB, mV, List.replicate (Flow.flowSpace H.n) 0, 1, 0, 0)
    with ⟨D, cA, cB, cV, L, go, found, t⟩
  · have hgo : go = 1 := by assumption
    obtain ⟨hf0, hL, hrun⟩ := hinv.run hgo
    have hlenD := hinv.lenD
    have hdig := hinv.dig
    have hlA' := hinv.lenA
    have hlB' := hinv.lenB
    have hlV' := hinv.lenV
    have hD3 := ls_getD_lt_three hdig
    rw [hlenD] at hD3
    subst hf0 hL hgo
    have hlt : Nat.ofDigits 3 D < 3 ^ I.length :=
      hlenD ▸ Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
    have hleft : lsSearchLeft I.length D 1 = 3 ^ I.length - Nat.ofDigits 3 D := by
      simp [lsSearchLeft]
    have hpos : 1 ≤ lsSearchLeft I.length D 1 := by rw [hleft]; wr_omega
    have hCdef : C = lsTryCost H.n H.m I.length + 30 * I.length + 80 := rfl
    have hkey : ((lsSearchLeft I.length D 1 : ℕ) : ℤ) * (C : ℤ) =
        ((lsSearchLeft I.length D 1 - 1 : ℕ) : ℤ) * C + C := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    have h0 : ∀ E, lsSearchLeft I.length E 0 = 0 := fun E => by simp [lsSearchLeft]
    have hnn : 0 ≤ ((lsSearchLeft I.length D 1 - 1 : ℕ) : ℤ) * C := by positivity
    sep_step from (H, I, D, cA, cB, cV, b₁, b₂, R) with hL'len hv1 hv0
    sep_step
    · have ht1 : t_1 = 1 := by assumption
      sep_step
      sep_step
      all_goals first
        | (simp only [h0, Nat.cast_zero, zero_mul]; wr_omega)
        | exact ⟨hlenD, hdig, length_lsMarkArr _ _ _ _, length_lsMarkArr _ _ _ _,
          length_lsMarkArr _ _ _ _, hL'len, fun h => absurd h (by norm_num),
          fun _ _ => ⟨rfl, rfl, rfl, hv1 ht1⟩, fun _ h => absurd rfl h⟩
    · have ht1 : t_1 ≠ 1 := by assumption
      obtain ⟨_, hLrep, hbad⟩ := hv0 ht1
      subst hLrep
      sep_step from D
      all_goals
        have hD'len : D'.length = D.length := by assumption
        have hD'dig : ∀ x ∈ D', x < 3 := by assumption
        have hr : (go = 1 ∧ Nat.ofDigits 3 D' = Nat.ofDigits 3 D + 1) ∨
            (go = 0 ∧ D = List.replicate D.length 2) := by assumption
        rcases hr with ⟨rfl, hsucc⟩ | ⟨rfl, hlast⟩
        · have hleft' : lsSearchLeft I.length D' 1 = lsSearchLeft I.length D 1 - 1 := by
            simp only [lsSearchLeft, ite_true]; wr_omega
          first
            | (rw [hleft']; wr_omega)
            | exact ⟨hD'len.trans hlenD, hD'dig, length_lsMarkArr _ _ _ _,
                length_lsMarkArr _ _ _ _, length_lsMarkArr _ _ _ _, hL'len,
                fun _ => ⟨rfl, rfl, fun E hE hEd hEl =>
                  ls_bad_upto hlenD hdig hrun hbad E hE hEd (by wr_omega)⟩,
                fun h => absurd rfl h, fun h => absurd rfl h⟩
        · first
            | (simp only [h0, Nat.cast_zero, zero_mul]; wr_omega)
            | exact ⟨hD'len.trans hlenD, hD'dig, length_lsMarkArr _ _ _ _,
                length_lsMarkArr _ _ _ _, length_lsMarkArr _ _ _ _, hL'len,
                fun h => absurd h (by norm_num), fun _ h => absurd h (by norm_num),
                fun _ _ => ⟨rfl, rfl, ls_noSplit_of_last hlenD hdig hrun hbad hlast⟩⟩
  · have hgo : go ≠ 1 := by assumption
    have hhit := hinv.hit hgo
    have hmiss := hinv.miss hgo
    sep_run
    all_goals first
      | exact hinv.lenD
      | exact hinv.dig
      | exact hinv.lenA
      | exact hinv.lenB
      | exact hinv.lenV
      | exact hinv.lenL
  · have hl0 : lsSearchLeft I.length (List.replicate I.length 0) 1 = 3 ^ I.length := by
      simp [lsSearchLeft]
    rw [hl0]
    unfold lsSearchCost
    push_cast
    have hCC : (C : ℤ) = (lsSearchStep H.n H.m I.length : ℤ) := rfl
    rw [hCC, hD₀]
    wr_omega
  · exact ⟨by simp, by simp, hlA, hlB, hlV, by simp,
      fun _ => ⟨rfl, rfl, fun E _ _ hE => absurd hE (by rw [ls_ofDigits_replicate_zero]; wr_omega)⟩,
      fun h => absurd rfl h, fun h => absurd rfl h⟩