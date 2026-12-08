module

public import MinorDecomp.Drivers.SmallSocietyDepthSearch
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Searching lengths and digit ranks

Search the lengths in increasing order and use the verified digit scan at
each length. On success the returned length identifies the first answer
in the buffer.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The length precedes the digit rank in the search order. -/
def firstBoundedCandidate (Accept : List ℕ → Prop) (base : ℕ) (ws : List ℕ) : Prop :=
  firstCandidateAtLength Accept base ws ∧
    ∀ ys : List ℕ, ys.length < ws.length → (∀ v ∈ ys, v < base) → ¬ Accept ys

/-- A positive result is the length plus one. The zero result means the search exhausted the domain. -/
wram_def scanFirstAnswer (fill scan : ℕ) (info, a, lim, base) {
  stop := lim + 1
  for len in 0 .. stop {
    cleared := fill(a, len, 0)
    has := scan(info, a, len, base)
    if has == 1 { return len + 1 }
  }
  return 0
}

def scanFirstAnswerCost (cost lim base : ℕ) : ℕ :=
  (scanDepthRoundCost cost lim base + 15) * (lim + 1) + 60

def scanFirstAnswerSpec {α : Type} (w : ℕ) (Frame : α → ℕ → Assn)
    (Accept : α → List ℕ → Prop) (Cost : α → ℕ) : Spec (α × ℕ × ℕ × ℕ) where
  pre := fun (x, info, lim, base) args => ⨆ a : ℕ,
    ⌜args = [info, a, lim, base] ∧ a + lim + 1 < 2 ^ w ∧ 0 < base ∧ 1 < 2 ^ w⌝ *
    Assn.block a lim * Frame x info * $ (scanFirstAnswerCost (Cost x) lim base : ℤ)
  post := fun (x, info, lim, base) args r => ⨆ (a : ℕ) (ws : List ℕ),
    ⌜args = [info, a, lim, base] ∧ ws.length ≤ lim ∧
      (r = 0 ↔ ∀ ys : List ℕ, ys.length ≤ lim → (∀ v ∈ ys, v < base) → ¬ Accept x ys) ∧
      (r ≠ 0 → r = ws.length + 1 ∧ firstBoundedCandidate (Accept x) base ws)⌝ *
    Assn.list a ws * Assn.block (a + ws.length) (lim - ws.length) * Frame x info

/-- The prefix of rejected lengths and the digit scan prove the first-answer guarantee. -/
theorem scanFirstAnswer_meets {α : Type} {w : ℕ} {p : Program} {f fill scan : ℕ}
    {Frame : α → ℕ → Assn} {Accept : α → List ℕ → Prop} {Cost : α → ℕ}
    (hp : p.procs[f]? = some (scanFirstAnswer fill scan))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hScan : Meets w p scan (scanFirstCandidateSpec w Frame Accept (fun x _ => Cost x))) :
    Meets w p f (scanFirstAnswerSpec w Frame Accept Cost) := by
  have hFillSpec := WordRAM.Std.fill_meets (w := w) hFill
  sep_enter ⟨x, info, lim, base⟩ with hfit hb hw
  let round := scanDepthRoundCost (Cost x) lim base
  simp only [scanFirstAnswerCost]
  sep_step
  sep_for (fun len (r : ℕ × ℕ) =>
    ⟨[info, a, lim, base, lim + 1, len, r.1, r.2],
      len ≤ lim + 1 ∧ (∀ xs : List ℕ, xs.length < len → (∀ v ∈ xs, v < base) → ¬ Accept x xs),
      round * (lim + 1 - len) + 5, [Assn.block a lim, Frame x info]⟩)
    with ⟨oldClear, oldHas⟩
  · have hl : len ≤ lim := by wr_omega
    have hsplit : Assn.block a lim = Assn.block a len * Assn.block (a + len) (lim - len) := by
      conv_lhs => rw [← Nat.add_sub_of_le hl]
      exact Assn.block_add _ _ _
    sep_apply hsplit
    sep_apply (show Assn.block a len = ⨆ ys : List ℕ, ⌜ys.length = len⌝ * Assn.list a ys from rfl)
    have hy : ys.length = len := by assumption
    have hc : (↑(Cost x) + 70 * (len : ℤ) + 160) * (base : ℤ) ^ len + (14 * (len : ℤ) + 200) ≤
        round := by exact_mod_cast depthRoundCost_le (cost := Cost x) hl hb
    have hround : (0 : ℤ) ≤ round := by positivity
    sep_step from (ys, 0)
    sep_step from (x, info, len, base)
    have hlen : ws.length = len := by assumption
    have hFirst : has = 1 → firstCandidateAtLength (Accept x) base ws := by assumption
    have hHas : has = 1 ↔ ∃ zs : List ℕ, zs.length = len ∧ (∀ v ∈ zs, v < base) ∧ Accept x zs := by
      assumption
    sep_step
    · have hws : ws.length ≤ lim := hlen ▸ hl
      have hFound : len + 1 ≠ 0 → len + 1 = ws.length + 1 ∧
          firstBoundedCandidate (Accept x) base ws :=
        fun _ => ⟨congrArg (· + 1) hlen.symm, hFirst hcond, fun zs hz => hinv_1 zs (hlen ▸ hz)⟩
      have hNo : len + 1 = 0 ↔ ∀ zs : List ℕ, zs.length ≤ lim →
          (∀ v ∈ zs, v < base) → ¬ Accept x zs := by
        refine ⟨fun hh => by wr_omega, fun h => ?_⟩
        have hf := hFirst hcond
        exact (h ws hws hf.1 hf.2.1).elim
      sep_run
      all_goals
        have hd : (1 : ℤ) ≤ lim + 1 - len := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd hround
        simp only [hy]
        push_cast
        wr_nlinarith only [hc, hm]
    · sep_apply Assn.list_le_block (a := a) hlen
      sep_apply hsplit.symm
      sep_run
      · simp only [hy]
        push_cast
        wr_nlinarith only [hc]
      intro zs hz hw' ha
      rcases Nat.lt_or_eq_of_le (show zs.length ≤ len by wr_omega) with hs | he
      · exact hinv_1 zs hs hw' ha
      · exact hcond (hHas.mpr ⟨zs, he, hw', ha⟩)
  · have hNo : (0 : ℕ) = 0 ↔ ∀ ys : List ℕ, ys.length ≤ lim →
        (∀ v ∈ ys, v < base) → ¬ Accept x ys :=
      ⟨fun _ ys hy => hinv_1 ys (Nat.lt_succ_of_le hy), fun _ => rfl⟩
    have hOut : Assn.block a lim = Assn.list a [] * Assn.block (a + ([] : List ℕ).length)
        (lim - ([] : List ℕ).length) := by simp
    sep_apply hOut
    sep_run
  all_goals
    first | wr_omega | (push_cast; dsimp only [round]; wr_nlinarith)

end MinorDecomp
