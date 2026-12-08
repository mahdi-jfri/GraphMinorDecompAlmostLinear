module

public import MinorDecomp.Drivers.SmallSocietyDigits
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Finite enumeration for the vortex depth test

Enumerate candidates of one length in rank order. Rank and the number of
candidates are used in the proof. The program stores only the current
candidate and a carry bit.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The test called by the depth search reads the candidate and keeps its other
input data in an owned assertion. -/
def depthCandidateSpec {α : Type} (w : ℕ) (Frame : α → ℕ → Assn) (Accept : α → List ℕ → Prop)
    (Cost : α → ℕ → ℕ) : Spec (α × ℕ × List ℕ) where
  pre := fun (x, info, ws) args => ⨆ a : ℕ,
    ⌜args = [info, a, ws.length] ∧ a + ws.length < 2 ^ w⌝ * Assn.list a ws * Frame x info * $ (Cost x ws.length : ℤ)
  post := fun (x, info, ws) args r => ⨆ a : ℕ,
    ⌜args = [info, a, ws.length] ∧ r ≤ 1 ∧ (r = 1 ↔ Accept x ws)⌝ *
    Assn.list a ws * Frame x info

/-- Try the candidates in a zeroed buffer of length `n` over digits below `base`. -/
wram_def scanDepthCandidates (test increment : ℕ) (info, a, n, base) {
  live := 1
  while live == 1 {
    ok := test(info, a, n)
    if ok == 1 { return 1 }
    live := increment(a, n, base)
  }
  return 0
}

/-- The fixed-length depth scan decides whether it encountered an accepted string. -/
def scanDepthCandidatesSpec {α : Type} (w : ℕ) (Frame : α → ℕ → Assn)
    (Accept : α → List ℕ → Prop) (Cost : α → ℕ → ℕ) :
    Spec (α × ℕ × ℕ × ℕ) where
  pre := fun (x, info, n, base) args => ⨆ a : ℕ,
    ⌜args = [info, a, n, base] ∧ a + n < 2 ^ w ∧ 0 < base ∧ 1 < 2 ^ w⌝ *
    Assn.list a (List.replicate n 0) * Frame x info *
    $ (((Cost x n + 70 * n + 160) * base ^ n + 50 : ℕ) : ℤ)
  post := fun (x, info, n, base) args r => ⨆ a : ℕ,
    ⌜args = [info, a, n, base] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ ws : List ℕ, ws.length = n ∧ (∀ v ∈ ws, v < base) ∧ Accept x ws)⌝ *
    Assn.block a n * Frame x info

/-- The successful buffer contains the first acceptable string of its length. -/
def firstCandidateAtLength (Accept : List ℕ → Prop) (base : ℕ) (ws : List ℕ) : Prop :=
  (∀ v ∈ ws, v < base) ∧ Accept ws ∧
    ∀ ys : List ℕ, ys.length = ws.length → (∀ v ∈ ys, v < base) →
      digitRank base ys < digitRank base ws → ¬ Accept ys

/-- The same bounded scan also preserves the actual witness when it succeeds. -/
def scanFirstCandidateSpec {α : Type} (w : ℕ) (Frame : α → ℕ → Assn)
    (Accept : α → List ℕ → Prop) (Cost : α → ℕ → ℕ) : Spec (α × ℕ × ℕ × ℕ) :=
  { scanDepthCandidatesSpec w Frame Accept Cost with
    post := fun (x, info, n, base) args r => ⨆ (a : ℕ) (ws : List ℕ),
      ⌜args = [info, a, n, base] ∧ r ≤ 1 ∧ ws.length = n ∧
        (r = 1 → firstCandidateAtLength (Accept x) base ws) ∧
        (r = 1 ↔ ∃ ys : List ℕ, ys.length = n ∧ (∀ v ∈ ys, v < base) ∧ Accept x ys)⌝ *
      Assn.list a ws * Frame x info }

private def rankRejected (Accept : List ℕ → Prop) (base n rank : ℕ) : Prop :=
  ∀ ws : List ℕ, ws.length = n → (∀ v ∈ ws, v < base) →
    digitRank base ws < rank → ¬ Accept ws

private theorem rankRejected_succ {Accept : List ℕ → Prop} {base n : ℕ} {ws : List ℕ}
    (hb : 0 < base) (hlen : ws.length = n) (hws : ∀ v ∈ ws, v < base)
    (hprior : rankRejected Accept base n (digitRank base ws)) (hrej : ¬ Accept ws) :
    rankRejected Accept base n (digitRank base ws + 1) := by
  intro ys hlen' hys hlt hh
  rcases Nat.lt_or_eq_of_le (show digitRank base ys ≤ digitRank base ws by wr_omega) with hl | he
  · exact hprior ys hlen' hys hl hh
  · have heq := eq_of_digitRank_eq hb (hlen'.trans hlen.symm) hys hws he
    exact hrej (heq ▸ hh)

private def depthRankLeft (base n : ℕ) (st : ℕ × List ℕ × ℕ) : ℕ :=
  if st.1 = 0 then 0 else base ^ n - digitRank base st.2.1

/-- The depth scan tests each rank once and exits at the first accepted candidate,
or after the carry passes the last digit. -/
theorem scanFirstCandidate_meets {α : Type} {w : ℕ} {p : Program} {f test increment : ℕ}
    {Frame : α → ℕ → Assn} {Accept : α → List ℕ → Prop} {Cost : α → ℕ → ℕ}
    (hp : p.procs[f]? = some (scanDepthCandidates test increment))
    (hTest : Meets w p test (depthCandidateSpec w Frame Accept Cost))
    (hInc : Meets w p increment (advanceDigitArraySpec w)) :
    Meets w p f (scanFirstCandidateSpec w Frame Accept Cost) := by
  sep_enter ⟨x, info, n, base⟩ with hfit hb hw
  sep_step
  sep_while
    (fun st : ℕ × List ℕ × ℕ =>
      ⟨[info, a, n, base, st.1, st.2.2],
        st.1 ≤ 1 ∧ st.2.1.length = n ∧ (∀ v ∈ st.2.1, v < base) ∧
          rankRejected (Accept x) base n (if st.1 = 0 then base ^ n else digitRank base st.2.1),
        (Cost x n + 70 * n + 140) * depthRankLeft base n st + 20,
        [Assn.list a st.2.1, Frame x info]⟩)
    (depthRankLeft base n) from (1, List.replicate n 0, 0) with ⟨live, ws, oldOk⟩
  · have hlt : digitRank base ws < base ^ n := hinv_1 ▸ digitRank_lt_pow ws hinv_2
    have hstep := advanceDigits_rank ws hb hinv_2
    dsimp only at hstep
    obtain ⟨hnextLen, hnextWords, hnextRank⟩ := hstep
    have hprior : rankRejected (Accept x) base n (digitRank base ws) := by
      simpa [hcond] using hinv_3
    sep_step from (x, info, ws) with _ hbit hcorrect
    sep_step
    · have hFirst : firstCandidateAtLength (Accept x) base ws :=
        ⟨hinv_2, hcorrect.mp hcond_1, fun ys hy => hprior ys (hy.trans hinv_1)⟩
      sep_run
      · have hm : 1 ≤ depthRankLeft base n (live, ws, oldOk) := by
          simp [depthRankLeft, hcond]
          wr_omega
        have hm' : (1 : ℤ) ≤ depthRankLeft base n (live, ws, oldOk) := by exact_mod_cast hm
        have hh := mul_le_mul_of_nonneg_left hm'
          (show (0 : ℤ) ≤ Cost x n + 70 * n + 140 by positivity)
        simp only [hinv_1]
        wr_nlinarith only [hh, show (0 : ℤ) ≤ n by positivity]
      exact ⟨fun _ => ⟨ws, hinv_1, hinv_2, hcorrect.mp hcond_1⟩, fun _ => rfl⟩
    · have hreject : ¬ Accept x ws := fun hh => hcond_1 (hcorrect.mpr hh)
      have hthrough := rankRejected_succ hb hinv_1 hinv_2 hprior hreject
      sep_step
      have hnewLen : (advanceDigits base ws).2.length = n := hnextLen.trans hinv_1
      have hprogress :
          depthRankLeft base n ((advanceDigits base ws).1, (advanceDigits base ws).2, ok) + 1 =
            depthRankLeft base n (live, ws, oldOk) := by
        unfold depthRankLeft
        dsimp only
        rw [hcond]
        rcases hnextRank with ⟨hbit, hnextRank⟩ | ⟨hbit, hlast, _⟩
        · simp [hbit, hnextRank]
          wr_omega
        · simp [hbit, ← hinv_1, ← hlast]
      have hnew :
          rankRejected (Accept x) base n
            (if (advanceDigits base ws).1 = 0 then base ^ n
             else digitRank base (advanceDigits base ws).2) := by
        rcases hnextRank with ⟨hbit, hnextRank⟩ | ⟨hbit, hlast, _⟩
        · simpa [hbit, hnextRank] using hthrough
        · simpa [hbit, ← hinv_1, ← hlast] using hthrough
      have hnewBit : (advanceDigits base ws).1 ≤ 1 := by rcases hnextRank with h | h <;> wr_omega
      have hprog : (depthRankLeft base n ((advanceDigits base ws).1,
          (advanceDigits base ws).2, ok) : ℤ) + 1 = depthRankLeft base n (live, ws, oldOk) := by
        exact_mod_cast hprogress
      sep_step from (ws, base)
      all_goals
        have hnext : live_1 = (advanceDigits base ws).1 := by assumption
        first
          | (rw [hnext]; done)
          | (simp only [hnext, hinv_1]; push_cast; wr_nlinarith only [hprog])
  · have hlive : live = 0 := by wr_omega
    have hreject : rankRejected (Accept x) base n (base ^ n) := by simpa [hlive] using hinv_3
    sep_run
    refine ⟨fun he => by wr_omega, fun ⟨ys, hy, hys, hyA⟩ => False.elim ?_⟩
    exact hreject ys hy hys (hy ▸ digitRank_lt_pow ys hys) hyA
  all_goals simp [depthRankLeft, digitRank_replicate_zero, rankRejected]
  all_goals first | exact fun _ => hb | wr_nlinarith only [show (0 : ℤ) ≤ (base : ℤ) ^ n by positivity]

/-- The depth check needs only the existence bit from the verified scan. -/
theorem scanDepthCandidates_meets {α : Type} {w : ℕ} {p : Program} {f test increment : ℕ}
    {Frame : α → ℕ → Assn} {Accept : α → List ℕ → Prop} {Cost : α → ℕ → ℕ}
    (hp : p.procs[f]? = some (scanDepthCandidates test increment))
    (hTest : Meets w p test (depthCandidateSpec w Frame Accept Cost))
    (hInc : Meets w p increment (advanceDigitArraySpec w)) :
    Meets w p f (scanDepthCandidatesSpec w Frame Accept Cost) := by
  apply (scanFirstCandidate_meets hp hTest hInc).conseq
  · intro x args
    exact Assn.le_mul_gc _
  · rintro ⟨x, info, n, base⟩ args r
    change (⨆ (a : ℕ) (ws : List ℕ),
      ⌜args = [info, a, n, base] ∧ r ≤ 1 ∧ ws.length = n ∧
        (r = 1 → firstCandidateAtLength (Accept x) base ws) ∧
        (r = 1 ↔ ∃ ys : List ℕ, ys.length = n ∧ (∀ v ∈ ys, v < base) ∧ Accept x ys)⌝ *
        Assn.list a ws * Frame x info) ≤ _
    simp only [Assn.iSup_le_iff', mul_assoc, Assn.pure_mul_le]
    intro a ws h
    refine le_trans ?_ (Assn.le_mul_gc _)
    unfold scanDepthCandidatesSpec
    apply Assn.le_iSup_of a
    rw [mul_assoc]
    apply Assn.le_pure_mul ⟨h.1, h.2.1, h.2.2.2.2⟩
    exact Assn.mul_le_mul_of_le (Assn.list_le_block h.2.2.1) le_rfl

/-- Reuse the same digit buffer to test all lengths from zero to the bound. -/
wram_def scanDepthLengths (fill scan : ℕ) (info, a, lim, base) {
  count := lim + 1
  for len in 0 .. count {
    filled := fill(a, len, 0)
    found := scan(info, a, len, base)
    if found == 1 { return 1 }
  }
  return 0
}

/-- One uniform credit bound covers a depth search at every candidate length. -/
def scanDepthRoundCost (cost lim base : ℕ) : ℕ :=
  (cost + 70 * lim + 160) * base ^ lim + 14 * lim + 200

/-- The depth search tests exactly the bounded candidate domain, reusing the scratch block. -/
def scanDepthLengthsSpec {α : Type} (w : ℕ) (Frame : α → ℕ → Assn)
    (Accept : α → List ℕ → Prop) (Cost : α → ℕ) : Spec (α × ℕ × ℕ × ℕ) where
  pre := fun (x, info, lim, base) args => ⨆ a : ℕ,
    ⌜args = [info, a, lim, base] ∧ a + lim + 1 < 2 ^ w ∧ 0 < base ∧ 1 < 2 ^ w⌝ *
    Assn.block a lim * Frame x info *
    $ (((scanDepthRoundCost (Cost x) lim base + 15) * (lim + 1) + 40 : ℕ) : ℤ)
  post := fun (x, info, lim, base) args r => ⨆ a : ℕ,
    ⌜args = [info, a, lim, base] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ ws : List ℕ, ws.length ≤ lim ∧ (∀ v ∈ ws, v < base) ∧ Accept x ws)⌝ *
    Assn.block a lim * Frame x info

theorem depthRoundCost_le {cost lim base len : ℕ} (hl : len ≤ lim) (hb : 0 < base) :
    (cost + 70 * len + 160) * base ^ len + (14 * len + 200) ≤ scanDepthRoundCost cost lim base := by
  have hm := Nat.mul_le_mul (show cost + 70 * len + 160 ≤ cost + 70 * lim + 160 by wr_omega)
    (Nat.pow_le_pow_right hb hl)
  unfold scanDepthRoundCost
  wr_omega

/-- The outer search has an explicit cost bound and needs only one candidate buffer. -/
theorem scanDepthLengths_meets {α : Type} {w : ℕ} {p : Program} {f fill scan : ℕ}
    {Frame : α → ℕ → Assn} {Accept : α → List ℕ → Prop} {Cost : α → ℕ}
    (hp : p.procs[f]? = some (scanDepthLengths fill scan))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hScan : Meets w p scan (scanDepthCandidatesSpec w Frame Accept (fun x _ => Cost x))) :
    Meets w p f (scanDepthLengthsSpec w Frame Accept Cost) := by
  have hFillSpec := WordRAM.Std.fill_meets (w := w) hFill
  sep_enter ⟨x, info, lim, base⟩ with hfit hb hw
  let round := scanDepthRoundCost (Cost x) lim base
  sep_step
  sep_for (fun len (r : ℕ × ℕ) =>
    ⟨[info, a, lim, base, lim + 1, len, r.1, r.2],
      len ≤ lim + 1 ∧ (∀ ws : List ℕ, ws.length < len → (∀ v ∈ ws, v < base) → ¬ Accept x ws),
      round * (lim + 1 - len) + 5,
      [Assn.block a lim, Frame x info]⟩) with ⟨oldFilled, oldFound⟩
  · have hl : len ≤ lim := by wr_omega
    have hsplit : Assn.block a lim = Assn.block a len * Assn.block (a + len) (lim - len) := by
      conv_lhs => rw [← Nat.add_sub_of_le hl]
      exact Assn.block_add _ _ _
    sep_apply hsplit
    sep_apply (show Assn.block a len = ⨆ ys : List ℕ, ⌜ys.length = len⌝ * Assn.list a ys from rfl)
    have hys : ys.length = len := by assumption
    have hc : (↑(Cost x) + 70 * (len : ℤ) + 160) * (base : ℤ) ^ len +
        (14 * (len : ℤ) + 200) ≤ round := by
      exact_mod_cast depthRoundCost_le (cost := Cost x) hl hb
    have hround : (0 : ℤ) ≤ round := by positivity
    sep_step from (ys, 0)
    sep_step from (x, info, len, base) with hbit hgood
    sep_apply hsplit.symm
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ lim + 1 - len := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd hround
        simp only [hys]
        push_cast
        wr_nlinarith only [hc, hm]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨ws, hlen, hw, ha⟩ := hgood.mp hcond
      exact ⟨ws, hlen ▸ hl, hw, ha⟩
    · sep_run
      · simp only [hys]
        push_cast
        wr_nlinarith only [hc]
      intro ws hlen hws ha
      rcases Nat.lt_or_eq_of_le (show ws.length ≤ len by wr_omega) with hlt | he
      · exact hinv_1 ws hlt hws ha
      · exact hcond (hgood.mpr ⟨ws, he, hws, ha⟩)
  · sep_run
    exact ⟨fun he => by wr_omega, fun ⟨ws, hlen, hw, ha⟩ => False.elim
      (hinv_1 ws (by wr_omega) hw ha)⟩
  all_goals
    first | wr_omega | (push_cast; dsimp only [round]; wr_nlinarith)

end MinorDecomp
