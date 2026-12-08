module

public import MinorDecomp.Wram.PartrecMachine
public import MinorDecomp.Folio.ApexGridDefs
public import WordRAM.Std.Array
public import WordRAM.Module
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Universal deterministic Word-RAM evaluator for computable functions and threshold testers

This file implements and verifies the deterministic Word-RAM procedures corresponding to the
capped call-stack machine of `MinorDecomp/Wram/PartrecMachine.lean`:

* `prSqrt`: binary-search integer square root `Nat.sqrt n` in `O(log(n + 2))` time and `O(1)`
  space, using `n / mid < mid` to avoid intermediate squaring overflow (`n + 1 < 2 ^ w`).
* `prPairCap`: overflow-safe capped Cantor pairing `Nat.pair a b` (returning `cap + 1` whenever
  `Nat.pair a b > cap`), in `O(1)` time (`3 * cap + 2 < 2 ^ w`).
* `prUnpair`: Cantor unpairing `Nat.unpair n` into a 2-word buffer in `O(log(n + 2))` time.
* `prStep0`, `prStep1`, `prRunCapped`: exact Word-RAM execution of `runCode tbl cap x` in
  `O((cap + 1) * (log(cap + 2) + 1))` time and `4 * cap + 5` scratch words.
* `prRunDoubling`: exponential doubling (`cap = 1, 2, 4, ...`) evaluating any total
  `c : Nat.Partrec.Code` in computable time and space `O(codeCap c _ x * log(codeCap c _ x + 2))`.
* `partrecEval1_of_computable`, `partrecEval2_of_computable`: turnkey runtime Word-RAM evaluators
  for arbitrary `Computable` functions `ℕ → ℕ` and `ℕ × ℕ → ℕ`.
* `partrecFits3_of_computable`: turnkey 3-parameter capped-evaluation threshold tester meeting
  `thresholdFitsSpec3` (`dFits = 2`) in `O((N + 1) * log(N + 2))` (`AlmostLinear`) time for any
  `Computable θ₀ : ℕ × ℕ × ℕ → ℕ`, returning a computable threshold `θ ≥ θ₀`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Nat.Partrec

/-! ## Section 1: Pure stack representation and arithmetic lemmas -/

/-- Flat 4-word encoding of an `EvalFrame`. -/
def frameCells (f : EvalFrame) : List ℕ :=
  [f.1, f.2.1, f.2.2.1, f.2.2.2]

/-- Flat bottom-to-top encoding of a stack `stk : List EvalFrame` (top frame last). -/
def stackCells (stk : List EvalFrame) : List ℕ :=
  stk.reverse.flatMap frameCells

theorem length_stackCells (stk : List EvalFrame) :
    (stackCells stk).length = 4 * stk.length := by
  unfold stackCells
  induction stk with
  | nil => simp
  | cons f rest ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_cons, List.length_nil, frameCells, ih]
      wr_omega

/-- Stack array invariant: `S` has length `4 * cap` and its first `4 * stk.length` entries equal
`stackCells stk`. -/
def StackRep (stk : List EvalFrame) (cap : ℕ) (S : List ℕ) : Prop :=
  S.length = 4 * cap ∧ S.take (4 * stk.length) = stackCells stk

theorem stackRep_nil (cap : ℕ) (S : List ℕ) (hlen : S.length = 4 * cap) :
    StackRep [] cap S := ⟨hlen, by simp [stackCells]⟩

theorem stackRep_pop {fr : EvalFrame} {rest : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep (fr :: rest) cap S) : StackRep rest cap S := by
  refine ⟨h.1, ?_⟩
  have htake : S.take (4 * rest.length) = (S.take (4 * (fr :: rest).length)).take (4 * rest.length) := by
    rw [List.take_take, Nat.min_eq_left (by simp)]
  rw [htake, h.2]
  have hlen_r : (rest.reverse.flatMap frameCells).length = 4 * rest.length := length_stackCells rest
  simp only [stackCells, List.reverse_cons, List.flatMap_append]
  rw [List.take_append_of_le_length (by wr_omega)]
  exact List.take_of_length_le (by wr_omega)

theorem stackRep_top_getElem {fr : EvalFrame} {rest : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep (fr :: rest) cap S) (hle : (fr :: rest).length ≤ cap) :
    let base := 4 * rest.length
    S[base]'(by rw [h.1]; simp at hle; wr_omega) = fr.1 ∧
    S[base + 1]'(by rw [h.1]; simp at hle; wr_omega) = fr.2.1 ∧
    S[base + 2]'(by rw [h.1]; simp at hle; wr_omega) = fr.2.2.1 ∧
    S[base + 3]'(by rw [h.1]; simp at hle; wr_omega) = fr.2.2.2 := by
  have hle' : rest.length + 1 ≤ cap := by simpa using hle
  have hlen_r : (rest.reverse.flatMap frameCells).length = 4 * rest.length := length_stackCells rest
  have hlen : 4 * (fr :: rest).length ≤ S.length := by rw [h.1]; simp; wr_omega
  have hget : ∀ (j : ℕ) (hj : j < 4), S[4 * rest.length + j]'(by rw [h.1]; wr_omega) =
      (frameCells fr)[j]'(by simp [frameCells]; wr_omega) := by
    intro j hj
    have hlt : 4 * rest.length + j < 4 * (fr :: rest).length := by simp; wr_omega
    have h1 : S[4 * rest.length + j]'(by rw [h.1]; wr_omega) =
        (S.take (4 * (fr :: rest).length))[4 * rest.length + j]'(by
          rw [List.length_take, Nat.min_eq_left hlen]; exact hlt) := by
      rw [List.getElem_take]
    rw [h1]
    have h2 : (S.take (4 * (fr :: rest).length))[4 * rest.length + j]'(by
        rw [List.length_take, Nat.min_eq_left hlen]; exact hlt) =
        (stackCells (fr :: rest))[4 * rest.length + j]'(by rw [length_stackCells]; exact hlt) := by
      congr 1; exact h.2
    rw [h2]
    simp only [stackCells, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [List.getElem_append_right (by wr_omega)]
    simp only [hlen_r, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [frameCells] using hget 0 (by wr_omega)
  · simpa [frameCells] using hget 1 (by wr_omega)
  · simpa [frameCells] using hget 2 (by wr_omega)
  · simpa [frameCells] using hget 3 (by wr_omega)

/-- Writing 4 words at `4 * stk.length` pushes `fr` onto `stk`. -/
theorem stackRep_push {stk : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep stk cap S) (fr : EvalFrame) (hcap : stk.length + 1 ≤ cap) :
    let base := 4 * stk.length
    let S' := (((S.set base fr.1).set (base + 1) fr.2.1).set (base + 2) fr.2.2.1).set (base + 3) fr.2.2.2
    StackRep (fr :: stk) cap S' := by
  intro base S'
  have hlen_r : (stk.reverse.flatMap frameCells).length = base := length_stackCells stk
  have hlenS' : S'.length = 4 * cap := by simp [S', h.1]
  refine ⟨hlenS', ?_⟩
  apply List.ext_getElem
  · rw [List.length_take, hlenS', length_stackCells, List.length_cons]
    exact Nat.min_eq_left (by wr_omega)
  · intro i hi1 hi2
    rw [List.getElem_take]
    simp only [stackCells, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    by_cases hlt : i < base
    · rw [List.getElem_append_left (by wr_omega)]
      have hne0 : base ≠ i := by wr_omega
      have hne1 : base + 1 ≠ i := by wr_omega
      have hne2 : base + 2 ≠ i := by wr_omega
      have hne3 : base + 3 ≠ i := by wr_omega
      simp only [S', List.getElem_set_ne hne3, List.getElem_set_ne hne2,
        List.getElem_set_ne hne1, List.getElem_set_ne hne0]
      have h3 : S[i]'(by rw [h.1]; wr_omega) = (S.take base)[i]'(by
          rw [List.length_take, h.1, Nat.min_eq_left (by wr_omega)]; exact hlt) := by
        rw [List.getElem_take]
      rw [h3]
      congr 1; exact h.2
    · rw [List.getElem_append_right (by wr_omega)]
      simp only [hlen_r]
      have hi_lt : i < base + 4 := by
        rw [length_stackCells, List.length_cons] at hi2; wr_omega
      have hd : i - base = 0 ∨ i - base = 1 ∨ i - base = 2 ∨ i - base = 3 := by wr_omega
      rcases hd with hd | hd | hd | hd
      · have hieq : i = base := by wr_omega
        subst hieq
        simp only [S', Nat.sub_self, frameCells, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
          List.getElem_set_ne (by wr_omega), List.getElem_set_self]
      · have hieq : i = base + 1 := by wr_omega
        subst hieq
        simp only [S', Nat.add_sub_cancel_left, frameCells, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega), List.getElem_set_self]
      · have hieq : i = base + 2 := by wr_omega
        subst hieq
        simp only [S', Nat.add_sub_cancel_left, frameCells, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by wr_omega), List.getElem_set_self]
      · have hieq : i = base + 3 := by wr_omega
        subst hieq
        simp only [S', Nat.add_sub_cancel_left, frameCells, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [List.getElem_set_self]

private lemma list_set_getElem_self {L : List ℕ} {i : ℕ} (hi : i < L.length) {v : ℕ}
    (hv : L[i]'hi = v) : L.set i v = L := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    by_cases h : j = i
    · subst h; rw [List.getElem_set_self, hv]
    · rw [List.getElem_set_ne (Ne.symm h)]

private lemma list_getElem_of_getD {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L[i]'hi = L.getD i 0 := (List.getD_eq_getElem L 0 hi).symm

private lemma sqrt_iter_bound (d : ℕ) (hd : 2 ≤ d) :
    let mid := d / 2
    let d1 := mid
    let d2 := d - mid
    (d1 ≤ 1 ∨ Nat.log 2 (d1 - 1) + 1 ≤ Nat.log 2 (d - 1)) ∧
    (d2 ≤ 1 ∨ Nat.log 2 (d2 - 1) + 1 ≤ Nat.log 2 (d - 1)) := by
  constructor
  · by_cases h1 : d / 2 ≤ 1
    · exact Or.inl h1
    · right
      have h2 : 2 * (d / 2 - 1) ≤ d - 1 := by wr_omega
      have hlog := Nat.log_mono_right (b := 2) h2
      rw [Nat.mul_comm, Nat.log_mul_base (by wr_omega) (by wr_omega)] at hlog
      exact hlog
  · by_cases h2 : d - d / 2 ≤ 1
    · exact Or.inl h2
    · right
      have hmul : 2 * (d - d / 2 - 1) ≤ d - 1 := by wr_omega
      have hlog := Nat.log_mono_right (b := 2) hmul
      rw [Nat.mul_comm, Nat.log_mul_base (by wr_omega) (by wr_omega)] at hlog
      exact hlog

/-! ## Section 2: `prSqrt`, `prPairCap`, `prUnpair` -/

/-- Binary-search integer square root `Nat.sqrt n` with no squaring overflow. -/
wram_def prSqrt (n) {
  if n == 0 {
    return 0
  }
  lo := 1
  hi := n + 1
  while lo + 1 < hi {
    mid := lo + ((hi - lo) >>> 1)
    q := n / mid
    if q < mid {
      hi := mid
    } else {
      lo := mid
    }
  }
  return lo
}

def prSqrtSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun n args res =>
    ⌜args = [n] ∧ res = Nat.sqrt n⌝

def prSqrtCost (n : ℕ) : ℕ :=
  60 * (Nat.log 2 (n + 2) + 1) + 60

set_option maxHeartbeats 600000 in
theorem prSqrt_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some prSqrt) :
    Meets w prog f ((prSqrtSpec w).withCost fun n _ => prSqrtCost n) := by
  sep_enter n with hnw hw1
  sep_step -- if n == 0
  · subst n
    sep_step -- return 0
    · unfold prSqrtCost; push_cast; wr_omega
  · sep_step -- skip else
    have hn_pos : 1 ≤ n := by wr_omega
    sep_step -- lo := 1
    sep_step -- hi := n + 1
    sep_while
      (fun (st : ℕ × ℕ × ℕ × ℕ) =>
        let lo := st.1; let hi := st.2.1; let mid_ := st.2.2.1; let q_ := st.2.2.2
        ⟨[n, lo, hi, mid_, q_],
         1 ≤ lo ∧ lo < hi ∧ hi ≤ n + 1 ∧ lo * lo ≤ n ∧ n < hi * hi,
         (if lo + 1 < hi then 60 * (Nat.log 2 (hi - lo - 1) + 1) else 0) + 25,
         []⟩)
      (fun st => st.2.1 - st.1)
      from (1, n + 1, 0, 0)
      with ⟨lo, hi, mid_, q_⟩
    · have hlo_lt_hi : lo + 1 < hi := by wr_omega
      have hd_ge : 2 ≤ hi - lo := by wr_omega
      have hmid_eq : lo + (hi - lo) >>> 1 = lo + (hi - lo) / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      have hmid_lo : lo < lo + (hi - lo) >>> 1 := by rw [hmid_eq]; wr_omega
      have hmid_hi : lo + (hi - lo) >>> 1 < hi := by rw [hmid_eq]; wr_omega
      have hmid_w : lo + (hi - lo) >>> 1 < 2 ^ w := by wr_omega
      have hsub_w : hi - lo < 2 ^ w := by wr_omega
      have hmid_pos : 0 < lo + (hi - lo) >>> 1 := by wr_omega
      sep_step -- mid := lo + ((hi - lo) >>> 1)
      subst mid
      have hdiv_w : n / (lo + (hi - lo) >>> 1) < 2 ^ w := by
        have := Nat.div_le_self n (lo + (hi - lo) >>> 1); wr_omega
      sep_step -- q := n / mid
      subst q
      have hiter := sqrt_iter_bound (hi - lo) hd_ge
      sep_step with hbr -- if q < mid
      · have hlt_sq : n < (lo + (hi - lo) >>> 1) * (lo + (hi - lo) >>> 1) :=
          (Nat.div_lt_iff_lt_mul hmid_pos).mp hbr
        sep_step -- hi := mid
        · have hdiff1 : lo + (hi - lo) >>> 1 - lo = (hi - lo) / 2 := by rw [hmid_eq]; wr_omega
          rcases hiter.1 with hle1 | hlog1
          · have hnot : ¬ (lo + 1 < lo + (hi - lo) >>> 1) := by rw [hmid_eq]; wr_omega
            simp only [hlo_lt_hi, ↓reduceIte, hnot]; push_cast; wr_omega
          · by_cases hnext : lo + 1 < lo + (hi - lo) >>> 1
            · have hle_log : Nat.log 2 (lo + (hi - lo) >>> 1 - lo - 1) + 1 ≤ Nat.log 2 (hi - lo - 1) := by
                rw [hdiff1]; exact hlog1
              simp only [hlo_lt_hi, ↓reduceIte, hnext]; push_cast; wr_omega
            · simp only [hlo_lt_hi, ↓reduceIte, hnext]; push_cast; wr_omega
      · have hq_ge : lo + (hi - lo) >>> 1 ≤ n / (lo + (hi - lo) >>> 1) := by wr_omega
        have hle_sq : (lo + (hi - lo) >>> 1) * (lo + (hi - lo) >>> 1) ≤ n :=
          (Nat.le_div_iff_mul_le hmid_pos).mp hq_ge
        sep_step -- lo := mid
        · have hdiff2 : hi - (lo + (hi - lo) >>> 1) = hi - lo - (hi - lo) / 2 := by rw [hmid_eq]; wr_omega
          rcases hiter.2 with hle1 | hlog2
          · have hnot : ¬ (lo + (hi - lo) >>> 1 + 1 < hi) := by rw [hmid_eq]; wr_omega
            simp only [hlo_lt_hi, ↓reduceIte, hnot]; push_cast; wr_omega
          · by_cases hnext : lo + (hi - lo) >>> 1 + 1 < hi
            · have hle_log : Nat.log 2 (hi - (lo + (hi - lo) >>> 1) - 1) + 1 ≤ Nat.log 2 (hi - lo - 1) := by
                rw [hdiff2]; exact hlog2
              simp only [hlo_lt_hi, ↓reduceIte, hnext]; push_cast; wr_omega
            · simp only [hlo_lt_hi, ↓reduceIte, hnext]; push_cast; wr_omega
    · have hhi_eq : hi = lo + 1 := by wr_omega
      have h1 : lo * lo ≤ n := by assumption
      have h2 : n < (lo + 1) * (lo + 1) := by rw [← hhi_eq]; assumption
      have hsq : lo = Nat.sqrt n := Nat.eq_sqrt.mpr ⟨h1, h2⟩
      sep_step -- return lo
    · have hlog_le : Nat.log 2 (n - 1) ≤ Nat.log 2 (n + 2) :=
        Nat.log_mono_right (by wr_omega)
      unfold prSqrtCost
      split_ifs <;> push_cast <;> wr_omega

/-- Overflow-safe capped Cantor pairing: returns `Nat.pair a b` if `≤ cap`, else `cap + 1`. -/
wram_def prPairCap (a, b, cap) {
  if a < b {
    m := b
  } else {
    m := a
  }
  if 0 < m {
    q := cap / m
    if q < m {
      return cap + 1
    }
  }
  if a < b {
    r := m * m + a
  } else {
    r := m * m + a + b
  }
  if cap < r {
    return cap + 1
  }
  return r
}

def prPairCapSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, cap) args =>
    ⌜args = [a, b, cap] ∧ a ≤ cap ∧ b ≤ cap ∧ 3 * cap + 2 < 2 ^ w⌝
  post := fun (a, b, cap) args res =>
    ⌜args = [a, b, cap] ∧ res = if Nat.pair a b ≤ cap then Nat.pair a b else cap + 1⌝

def prPairCapCost : ℕ := 80

set_option maxHeartbeats 600000 in
theorem prPairCap_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some prPairCap) :
    Meets w prog f ((prPairCapSpec w).withCost fun _ _ => prPairCapCost) := by
  sep_enter ⟨a, b, cap⟩ with ha hb hcapw
  sep_step with hab -- if a < b
  · sep_step -- m := b
    have hb_pos : 0 < b := by wr_omega
    sep_step -- if 0 < b
    · have hdiv_w : cap / b < 2 ^ w := by have := Nat.div_le_self cap b; wr_omega
      sep_step; sep_step -- q := cap / b
      sep_step with hqb -- if q < b
      · have hgt : cap < b * b := (Nat.div_lt_iff_lt_mul hb_pos).mp hqb
        have hp_gt : ¬ Nat.pair a b ≤ cap := by simp only [Nat.pair, hab, ↓reduceIte]; wr_omega
        sep_step -- return cap + 1
        unfold prPairCapCost; wr_omega
      · sep_step -- skip else
        have hle_sq : b * b ≤ cap := (Nat.le_div_iff_mul_le hb_pos).mp (by wr_omega)
        have hp_eq : Nat.pair a b = b * b + a := by simp [Nat.pair, hab]
        sep_step -- if a < b
        sep_step -- r := b * b + a
        subst r
        sep_step with hcr -- if cap < r
        · have hnot : ¬ Nat.pair a b ≤ cap := by rw [hp_eq]; wr_omega
          sep_step -- return cap + 1
          unfold prPairCapCost; wr_omega
        · sep_step -- skip else
          have hle : Nat.pair a b ≤ cap := by rw [hp_eq]; wr_omega
          sep_step -- return r
          unfold prPairCapCost; wr_omega
  · sep_step -- m := a
    sep_step with ha0 -- if 0 < a
    · have ha_pos : 0 < a := by wr_omega
      have hdiv_w : cap / a < 2 ^ w := by have := Nat.div_le_self cap a; wr_omega
      sep_step; sep_step -- q := cap / a
      sep_step with hqa -- if q < a
      · have hgt : cap < a * a := (Nat.div_lt_iff_lt_mul ha_pos).mp hqa
        have hp_gt : ¬ Nat.pair a b ≤ cap := by
          simp only [Nat.pair, show ¬ a < b by wr_omega, ↓reduceIte]; wr_omega
        sep_step -- return cap + 1
        unfold prPairCapCost; wr_omega
      · sep_step -- skip else
        have hle_sq : a * a ≤ cap := (Nat.le_div_iff_mul_le ha_pos).mp (by wr_omega)
        have hp_eq : Nat.pair a b = a * a + a + b := by
          simp [Nat.pair, show ¬ a < b by wr_omega]
        sep_step -- if a < b
        sep_step -- r := a * a + a + b
        subst r
        sep_step with hcr -- if cap < r
        · have hnot : ¬ Nat.pair a b ≤ cap := by rw [hp_eq]; wr_omega
          sep_step -- return cap + 1
          unfold prPairCapCost; wr_omega
        · sep_step -- skip else
          have hle : Nat.pair a b ≤ cap := by rw [hp_eq]; wr_omega
          sep_step -- return r
          unfold prPairCapCost; wr_omega
    · sep_step -- skip else (a = 0, b = 0)
      have ha_eq : a = 0 := by wr_omega
      have hb_eq : b = 0 := by wr_omega
      subst ha_eq; subst hb_eq
      sep_step -- if 0 < 0
      sep_step -- r := 0 * 0 + 0 + 0
      sep_step -- if cap < 0
      sep_step -- skip else
      sep_step -- return 0
      unfold prPairCapCost; wr_omega

/-- Cantor unpairing into `outPtr[0..1]`. -/
wram_def prUnpair (sqrtP : ℕ) (n, outPtr) {
  s := sqrtP(n)
  rem := n - s * s
  if rem < s {
    mem[outPtr] := rem
    mem[outPtr + 1] := s
  } else {
    mem[outPtr] := s
    mem[outPtr + 1] := rem - s
  }
  return 0
}

def prUnpairSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, u0, u1) args => ⨆ outPtr : ℕ,
    ⌜args = [n, outPtr] ∧ n + 1 < 2 ^ w ∧ outPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list outPtr [u0, u1]
  post := fun (n, _u0, _u1) args _ => ⨆ outPtr : ℕ,
    ⌜args = [n, outPtr]⌝ *
    Assn.list outPtr [(Nat.unpair n).1, (Nat.unpair n).2]

def prUnpairCost (n : ℕ) : ℕ :=
  prSqrtCost n + 60

set_option maxHeartbeats 600000 in
theorem prUnpair_meets {w : ℕ} {prog : Program} {f sqrtP : ℕ}
    (hp : prog.procs[f]? = some (prUnpair sqrtP))
    (hsqrt : Meets w prog sqrtP ((prSqrtSpec w).withCost fun n _ => prSqrtCost n)) :
    Meets w prog f ((prUnpairSpec w).withCost fun x _ => prUnpairCost x.1) := by
  sep_enter ⟨n, u0, u1⟩ with hnw houtw hw1
  sep_step from n -- s := sqrtP(n)
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hrem_w : n - Nat.sqrt n * Nat.sqrt n < 2 ^ w := by wr_omega
  sep_step -- rem := n - s * s
  subst rem
  sep_step with hlt -- if rem < s
  · have hunp : Nat.unpair n = (n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n) := by
      simp [Nat.unpair, hlt]
    sep_step; sep_step -- mem[outPtr] := rem
    sep_step -- mem[outPtr + 1] := s
    have hl : (([u0, u1].set 0 (n - Nat.sqrt n * Nat.sqrt n)).set 1 (Nat.sqrt n)) =
        [(Nat.unpair n).1, (Nat.unpair n).2] := by simp [hunp]
    sep_apply (congrArg (Assn.list outPtr) hl)
    sep_step -- return 0
    · unfold prUnpairCost; push_cast; wr_omega
  · have hunp : Nat.unpair n = (Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n) := by
      simp [Nat.unpair, hlt]
    sep_step; sep_step -- mem[outPtr] := s
    sep_step -- mem[outPtr + 1] := rem - s
    have hl : (([u0, u1].set 0 (Nat.sqrt n)).set 1 (n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n)) =
        [(Nat.unpair n).1, (Nat.unpair n).2] := by simp [hunp]
    sep_apply (congrArg (Assn.list outPtr) hl)
    sep_step -- return 0
    · unfold prUnpairCost; push_cast; wr_omega

/-! ## Section 3: Single-step procedures `prStep0` and `prStep1` -/

/-- Execute one mode-0 step of `stepEval tbl cap`. -/
wram_def prStep0 (pairP unpairP : ℕ) (tblPtr, cap, stPtr, mPtr) {
  sp := mem[mPtr + 2]
  if sp == 0 {
    mem[mPtr] := 3
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := 0
    return 0
  }
  base := 4 * (sp - 1)
  node := mem[stPtr + base]
  arg := mem[stPtr + base + 1]
  tIdx := 3 * node
  tag := mem[tblPtr + tIdx]
  if tag == 0 {
    mem[mPtr] := 1
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := sp - 1
    return 0
  }
  if tag == 1 {
    if arg + 1 < cap + 1 {
      mem[mPtr] := 1
      mem[mPtr + 1] := arg + 1
      mem[mPtr + 2] := sp - 1
    } else {
      mem[mPtr] := 3
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := 0
    }
    return 0
  }
  if tag == 2 {
    x := unpairP(arg, mPtr + 3)
    mem[mPtr] := 1
    mem[mPtr + 1] := mem[mPtr + 3]
    mem[mPtr + 2] := sp - 1
    return 0
  }
  if tag == 3 {
    x := unpairP(arg, mPtr + 3)
    mem[mPtr] := 1
    mem[mPtr + 1] := mem[mPtr + 4]
    mem[mPtr + 2] := sp - 1
    return 0
  }
  if tag == 4 {
    if sp + 1 < cap + 1 {
      c1 := mem[tblPtr + tIdx + 1]
      mem[stPtr + base + 2] := 1
      mem[stPtr + base + 3] := 0
      nBase := base + 4
      mem[stPtr + nBase] := c1
      mem[stPtr + nBase + 1] := arg
      mem[stPtr + nBase + 2] := 0
      mem[stPtr + nBase + 3] := 0
      mem[mPtr] := 0
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := sp + 1
    } else {
      mem[mPtr] := 3
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := 0
    }
    return 0
  }
  if tag == 5 {
    if sp + 1 < cap + 1 {
      c2 := mem[tblPtr + tIdx + 2]
      mem[stPtr + base + 2] := 1
      mem[stPtr + base + 3] := 0
      nBase := base + 4
      mem[stPtr + nBase] := c2
      mem[stPtr + nBase + 1] := arg
      mem[stPtr + nBase + 2] := 0
      mem[stPtr + nBase + 3] := 0
      mem[mPtr] := 0
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := sp + 1
    } else {
      mem[mPtr] := 3
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := 0
    }
    return 0
  }
  if tag == 6 {
    x := unpairP(arg, mPtr + 3)
    p1 := mem[mPtr + 3]
    p2 := mem[mPtr + 4]
    if p2 == 0 {
      c1 := mem[tblPtr + tIdx + 1]
      mem[stPtr + base] := c1
      mem[stPtr + base + 1] := p1
      mem[stPtr + base + 2] := 0
      mem[stPtr + base + 3] := 0
      mem[mPtr] := 0
      mem[mPtr + 1] := 0
    } else {
      argP := pairP(p1, p2 - 1, cap)
      if sp + 1 < cap + 1 {
        if argP < cap + 1 {
          mem[stPtr + base + 2] := 1
          mem[stPtr + base + 3] := 0
          nBase := base + 4
          mem[stPtr + nBase] := node
          mem[stPtr + nBase + 1] := argP
          mem[stPtr + nBase + 2] := 0
          mem[stPtr + nBase + 3] := 0
          mem[mPtr] := 0
          mem[mPtr + 1] := 0
          mem[mPtr + 2] := sp + 1
        } else {
          mem[mPtr] := 3
          mem[mPtr + 1] := 0
          mem[mPtr + 2] := 0
        }
      } else {
        mem[mPtr] := 3
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := 0
      }
    }
    return 0
  }
  if sp + 1 < cap + 1 {
    c1 := mem[tblPtr + tIdx + 1]
    mem[stPtr + base + 2] := 1
    mem[stPtr + base + 3] := 0
    nBase := base + 4
    mem[stPtr + nBase] := c1
    mem[stPtr + nBase + 1] := arg
    mem[stPtr + nBase + 2] := 0
    mem[stPtr + nBase + 3] := 0
    mem[mPtr] := 0
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := sp + 1
  } else {
    mem[mPtr] := 3
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := 0
  }
  return 0
}

/-- Execute one mode-1 step of `stepEval tbl cap`. -/
wram_def prStep1 (pairP unpairP : ℕ) (tblPtr, cap, stPtr, mPtr) {
  rv := mem[mPtr + 1]
  sp := mem[mPtr + 2]
  if sp == 0 {
    mem[mPtr] := 2
    return 0
  }
  base := 4 * (sp - 1)
  node := mem[stPtr + base]
  arg := mem[stPtr + base + 1]
  phase := mem[stPtr + base + 2]
  saved := mem[stPtr + base + 3]
  tIdx := 3 * node
  tag := mem[tblPtr + tIdx]
  if tag == 4 {
    if phase == 1 {
      if sp + 1 < cap + 1 {
        c2 := mem[tblPtr + tIdx + 2]
        mem[stPtr + base + 2] := 2
        mem[stPtr + base + 3] := rv
        nBase := base + 4
        mem[stPtr + nBase] := c2
        mem[stPtr + nBase + 1] := arg
        mem[stPtr + nBase + 2] := 0
        mem[stPtr + nBase + 3] := 0
        mem[mPtr] := 0
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := sp + 1
      } else {
        mem[mPtr] := 3
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := 0
      }
    } else {
      r := pairP(saved, rv, cap)
      if r < cap + 1 {
        mem[mPtr] := 1
        mem[mPtr + 1] := r
        mem[mPtr + 2] := sp - 1
      } else {
        mem[mPtr] := 3
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := 0
      }
    }
    return 0
  }
  if tag == 5 {
    c1 := mem[tblPtr + tIdx + 1]
    mem[stPtr + base] := c1
    mem[stPtr + base + 1] := rv
    mem[stPtr + base + 2] := 0
    mem[stPtr + base + 3] := 0
    mem[mPtr] := 0
    mem[mPtr + 1] := 0
    return 0
  }
  if tag == 6 {
    x := unpairP(arg, mPtr + 3)
    p1 := mem[mPtr + 3]
    p2 := mem[mPtr + 4]
    q1 := pairP(p2 - 1, rv, cap)
    if q1 < cap + 1 {
      q2 := pairP(p1, q1, cap)
      if q2 < cap + 1 {
        c2 := mem[tblPtr + tIdx + 2]
        mem[stPtr + base] := c2
        mem[stPtr + base + 1] := q2
        mem[stPtr + base + 2] := 0
        mem[stPtr + base + 3] := 0
        mem[mPtr] := 0
        mem[mPtr + 1] := 0
      } else {
        mem[mPtr] := 3
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := 0
      }
    } else {
      mem[mPtr] := 3
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := 0
    }
    return 0
  }
  x := unpairP(arg, mPtr + 3)
  p1 := mem[mPtr + 3]
  p2 := mem[mPtr + 4]
  if rv == 0 {
    mem[mPtr] := 1
    mem[mPtr + 1] := p2
    mem[mPtr + 2] := sp - 1
  } else {
    if p2 + 1 < cap + 1 {
      np := pairP(p1, p2 + 1, cap)
      if np < cap + 1 {
        mem[stPtr + base] := node
        mem[stPtr + base + 1] := np
        mem[stPtr + base + 2] := 0
        mem[stPtr + base + 3] := 0
        mem[mPtr] := 0
        mem[mPtr + 1] := 0
      } else {
        mem[mPtr] := 3
        mem[mPtr + 1] := 0
        mem[mPtr + 2] := 0
      }
    } else {
      mem[mPtr] := 3
      mem[mPtr + 1] := 0
      mem[mPtr + 2] := 0
    }
  }
  return 0
}

def prStepCost (cap : ℕ) : ℕ :=
  prUnpairCost cap + 2 * prPairCapCost + 350

def prStepSpec (w : ℕ) (reqMode : ℕ) : Spec (List ℕ × ℕ × EvalState × List ℕ × ℕ × ℕ) where
  pre := fun (tbl, cap, st, S, u0, u1) args =>
    ⨆ (tblPtr : ℕ) (stPtr : ℕ) (mPtr : ℕ),
      ⌜args = [tblPtr, cap, stPtr, mPtr] ∧
        st.mode = reqMode ∧
        TableValid tbl ∧ StateBounded tbl cap st ∧
        StackRep st.stack cap S ∧
        tblPtr + tbl.length < 2 ^ w ∧
        stPtr + 4 * cap < 2 ^ w ∧
        mPtr + 5 < 2 ^ w ∧
        3 * cap + 10 < 2 ^ w⌝ *
      Assn.list tblPtr tbl *
      Assn.list stPtr S *
      Assn.list mPtr [st.mode, st.retVal, st.stack.length] *
      Assn.list (mPtr + 3) [u0, u1]
  post := fun (tbl, cap, st, _S, _u0, _u1) args _ =>
    let st' := stepEval tbl cap st
    ⨆ (tblPtr : ℕ) (stPtr : ℕ) (mPtr : ℕ) (S' : List ℕ) (u0' : ℕ) (u1' : ℕ),
      ⌜args = [tblPtr, cap, stPtr, mPtr] ∧ StackRep st'.stack cap S'⌝ *
      Assn.list tblPtr tbl *
      Assn.list stPtr S' *
      Assn.list mPtr [st'.mode, st'.retVal, st'.stack.length] *
      Assn.list (mPtr + 3) [u0', u1']

private lemma stackRep_set4_top {fr : EvalFrame} {rest : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep (fr :: rest) cap S) (fr' : EvalFrame) (hcap : rest.length + 1 ≤ cap) :
    let base := 4 * rest.length
    let S' := (((S.set base fr'.1).set (base + 1) fr'.2.1).set (base + 2) fr'.2.2.1).set (base + 3) fr'.2.2.2
    StackRep (fr' :: rest) cap S' :=
  stackRep_push (stackRep_pop h) fr' hcap

private lemma stackRep_set2_top {fr : EvalFrame} {rest : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep (fr :: rest) cap S) (ph' sv' : ℕ) (hcap : rest.length + 1 ≤ cap) :
    let base := 4 * rest.length
    let S' := (S.set (base + 2) ph').set (base + 3) sv'
    StackRep ((fr.1, fr.2.1, ph', sv') :: rest) cap S' := by
  intro base S'
  have htop := stackRep_top_getElem h (by simp; exact hcap)
  have h0 : S.set base fr.1 = S := list_set_getElem_self _ htop.1
  have h1 : (S.set base fr.1).set (base + 1) fr.2.1 = S := by
    rw [h0]; exact list_set_getElem_self _ htop.2.1
  have heq : S' = (((S.set base fr.1).set (base + 1) fr.2.1).set (base + 2) ph').set (base + 3) sv' := by
    simp [S', h1]
  rw [heq]
  exact stackRep_set4_top h (fr.1, fr.2.1, ph', sv') hcap

private lemma stackRep_push2_top {fr : EvalFrame} {rest : List EvalFrame} {cap : ℕ} {S : List ℕ}
    (h : StackRep (fr :: rest) cap S) (ph' sv' : ℕ) (fr1 : EvalFrame) (hcap : rest.length + 2 ≤ cap) :
    let base := 4 * rest.length
    let S1 := (S.set (base + 2) ph').set (base + 3) sv'
    let S2 := (((S1.set (base + 4) fr1.1).set (base + 5) fr1.2.1).set (base + 6) fr1.2.2.1).set (base + 7) fr1.2.2.2
    StackRep (fr1 :: (fr.1, fr.2.1, ph', sv') :: rest) cap S2 := by
  have h1 := stackRep_set2_top h ph' sv' (by wr_omega)
  have h2 := stackRep_push h1 fr1 (by simp; wr_omega)
  simpa only [List.length_cons, show 4 * (rest.length + 1) = 4 * rest.length + 4 by wr_omega,
    show 4 * rest.length + 4 + 1 = 4 * rest.length + 5 by wr_omega,
    show 4 * rest.length + 4 + 2 = 4 * rest.length + 6 by wr_omega,
    show 4 * rest.length + 4 + 3 = 4 * rest.length + 7 by wr_omega] using h2

private lemma stackRep_fail {stk : List EvalFrame} {cap : ℕ} {S : List ℕ} (h : StackRep stk cap S) :
    StackRep failState.stack cap S :=
  stackRep_nil cap S h.1

private lemma prUnpairCost_mono {a b : ℕ} (h : a ≤ b) : prUnpairCost a ≤ prUnpairCost b := by
  unfold prUnpairCost prSqrtCost
  have := Nat.log_mono_right (b := 2) (show a + 2 ≤ b + 2 by wr_omega)
  wr_omega

set_option maxHeartbeats 1600000 in
theorem prStep0_meets {w : ℕ} {prog : Program} {f pairP unpairP : ℕ}
    (hp : prog.procs[f]? = some (prStep0 pairP unpairP))
    (hpair : Meets w prog pairP ((prPairCapSpec w).withCost fun _ _ => prPairCapCost))
    (hunp : Meets w prog unpairP ((prUnpairSpec w).withCost fun x _ => prUnpairCost x.1)) :
    Meets w prog f ((prStepSpec w 0).withCost fun x _ => prStepCost x.2.1) := by
  sep_enter ⟨tbl, cap, st, S, u0, u1⟩ with hmd htv hbd hS htblW hstW hmW hcapW
  have hsp_le : st.stack.length ≤ cap := hbd.2.2.1
  have hsp_w : st.stack.length < 2 ^ w := by wr_omega
  sep_step -- sp := mem[mPtr + 2]
  subst sp
  sep_step with hsp0 -- if sp == 0
  · have hnil : st.stack = [] := List.eq_nil_of_length_eq_zero hsp0
    have hstep : stepEval tbl cap st = failState := by simp [stepEval, hmd, hnil]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hm_upd : (([st.mode, st.retVal, st.stack.length].set 0 3).set 1 0).set 2 0 =
        [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
      rw [hstep]; simp [failState]
    have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hstep]; exact stackRep_fail hS
    sep_apply (congrArg (Assn.list mPtr) hm_upd)
    sep_step -- return 0
    · unfold prStepCost; push_cast; wr_omega
  · sep_step -- skip else
    cases hstk : st.stack with
    | nil => simp [hstk] at hsp0
    | cons fr rest =>
        rw [hstk] at hS hsp_le hsp_w
        have hSlen : S.length = 4 * cap := hS.1
        have hfr_bd : FrameBounded tbl cap fr := hbd.2.2.2.2 fr (by rw [hstk]; simp)
        have htop := stackRep_top_getElem hS hsp_le
        have hbase_w : 4 * rest.length + 4 ≤ 4 * cap := by simp at hsp_le; wr_omega
        have htIdx_lt : 3 * fr.1 + 2 < tbl.length := hfr_bd.1
        have harg_le : fr.2.1 ≤ cap := hfr_bd.2.1
        have hstep_eq : stepEval tbl cap st = stepMode0 tbl cap fr rest := by
          simp [stepEval, hmd, hstk]
        sep_step -- base := 4 * (sp - 1)
        subst base
        have hbase_eq : 4 * ((fr :: rest).length - 1) = 4 * rest.length := by simp
        sep_step -- node
        subst node
        sep_step -- arg
        subst arg
        simp only [htop.1, htop.2.1] at *
        sep_step -- tIdx
        subst tIdx
        sep_step -- tag
        subst tag
        have htag_eq : tbl[3 * fr.1]'(by wr_omega) = tbl.getD (3 * fr.1) 0 := list_getElem_of_getD _
        -- Case tag == 0
        sep_step with ht0_raw
        · have ht0 : tbl.getD (3 * fr.1) 0 = 0 := by rw [← htag_eq]; exact ht0_raw
          have hsm : stepEval tbl cap st = ⟨1, 0, rest⟩ := by rw [hstep_eq, stepMode0, ht0]; rfl
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 0).set 2 rest.length =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · unfold prStepCost; push_cast; wr_omega
        sep_step -- skip else
        -- Case tag == 1
        sep_step with ht1_raw
        · have ht1 : tbl.getD (3 * fr.1) 0 = 1 := by rw [← htag_eq]; exact ht1_raw
          sep_step -- assoc
          sep_step with h1_raw -- if arg + 1 < cap + 1
          · have hle : fr.2.1 + 1 ≤ cap := by wr_omega
            have hsm : stepEval tbl cap st = ⟨1, fr.2.1 + 1, rest⟩ := by rw [hstep_eq, stepMode0, ht1]; simp [hle]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 (fr.2.1 + 1)).set 2 rest.length =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp
            have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
          · have hgt : ¬ fr.2.1 + 1 ≤ cap := by wr_omega
            have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode0, ht1]; simp [hgt]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp [failState]
            have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 2
        sep_step with ht2_raw
        · have ht2 : tbl.getD (3 * fr.1) 0 = 2 := by rw [← htag_eq]; exact ht2_raw
          have hsm : stepEval tbl cap st = ⟨1, (Nat.unpair fr.2.1).1, rest⟩ := by rw [hstep_eq, stepMode0, ht2]; rfl
          sep_step -- assoc
          sep_step from (fr.2.1, u0, u1)
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 (Nat.unpair fr.2.1).1).set 2 rest.length =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 3
        sep_step with ht3_raw
        · have ht3 : tbl.getD (3 * fr.1) 0 = 3 := by rw [← htag_eq]; exact ht3_raw
          have hsm : stepEval tbl cap st = ⟨1, (Nat.unpair fr.2.1).2, rest⟩ := by rw [hstep_eq, stepMode0, ht3]; rfl
          sep_step -- assoc
          sep_step from (fr.2.1, u0, u1)
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 (Nat.unpair fr.2.1).2).set 2 rest.length =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 4
        sep_step with ht4_raw
        · have ht4 : tbl.getD (3 * fr.1) 0 = 4 := by rw [← htag_eq]; exact ht4_raw
          sep_step -- assoc
          sep_step with hsp_raw
          · have hsp2 : rest.length + 2 ≤ cap := by wr_omega
            have hc1_eq : tbl[3 * fr.1 + 1]'(by wr_omega) = tbl.getD (3 * fr.1 + 1) 0 := list_getElem_of_getD _
            have hsm : stepEval tbl cap st =
                ⟨0, 0, (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest⟩ := by
              rw [hstep_eq, stepMode0, ht4]; simp [hsp2]
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hS' := stackRep_push2_top hS 1 0 (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) hsp2
            rw [show (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest =
                (stepEval tbl cap st).stack by rw [hsm]] at hS'
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0).set 2 (rest.length + 1 + 1) =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp
            simp only [hc1_eq] at *
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
          · have hsp2 : ¬ rest.length + 2 ≤ cap := by wr_omega
            have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode0, ht4]; simp [hsp2]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp [failState]
            have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 5
        sep_step with ht5_raw
        · have ht5 : tbl.getD (3 * fr.1) 0 = 5 := by rw [← htag_eq]; exact ht5_raw
          sep_step -- assoc
          sep_step with hsp_raw
          · have hsp2 : rest.length + 2 ≤ cap := by wr_omega
            have hc2_eq : tbl[3 * fr.1 + 2]'(by wr_omega) = tbl.getD (3 * fr.1 + 2) 0 := list_getElem_of_getD _
            have hsm : stepEval tbl cap st =
                ⟨0, 0, (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest⟩ := by
              rw [hstep_eq, stepMode0, ht5]; simp [hsp2]
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hS' := stackRep_push2_top hS 1 0 (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) hsp2
            rw [show (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest =
                (stepEval tbl cap st).stack by rw [hsm]] at hS'
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0).set 2 (rest.length + 1 + 1) =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp
            simp only [hc2_eq] at *
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
          · have hsp2 : ¬ rest.length + 2 ≤ cap := by wr_omega
            have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode0, ht5]; simp [hsp2]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp [failState]
            have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 6
        sep_step with ht6_raw
        · have ht6 : tbl.getD (3 * fr.1) 0 = 6 := by rw [← htag_eq]; exact ht6_raw
          sep_step -- assoc
          sep_step from (fr.2.1, u0, u1)
          sep_step; sep_step; sep_step; sep_step -- p1, p2
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
          subst p1; subst p2
          have hp1_le : (Nat.unpair fr.2.1).1 ≤ cap := le_trans (Nat.unpair_left_le _) harg_le
          have hp2_le : (Nat.unpair fr.2.1).2 ≤ cap := le_trans (Nat.unpair_right_le _) harg_le
          sep_step -- assoc
          sep_step with hp20
          · have hc1_eq : tbl[3 * fr.1 + 1]'(by wr_omega) = tbl.getD (3 * fr.1 + 1) 0 := list_getElem_of_getD _
            have hsm : stepEval tbl cap st =
                ⟨0, 0, (tbl.getD (3 * fr.1 + 1) 0, (Nat.unpair fr.2.1).1, 0, 0) :: rest⟩ := by
              rw [hstep_eq, stepMode0, ht6]; simp [hp20]
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            have hS' := stackRep_set4_top hS (tbl.getD (3 * fr.1 + 1) 0, (Nat.unpair fr.2.1).1, 0, 0)
              (by simp at hsp_le; wr_omega)
            rw [show (tbl.getD (3 * fr.1 + 1) 0, (Nat.unpair fr.2.1).1, 0, 0) :: rest =
                (stepEval tbl cap st).stack by rw [hsm]] at hS'
            have hm_upd : ([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp
            simp only [hc1_eq] at *
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
          · sep_step -- assoc
            sep_step from ((Nat.unpair fr.2.1).1, (Nat.unpair fr.2.1).2 - 1, cap)
            subst argP
            sep_step with hsp_raw
            · have hsp2 : rest.length + 2 ≤ cap := by wr_omega
              sep_step with hargP_raw
              · have hpair_le : Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1) ≤ cap := by
                  split_ifs at hargP_raw <;> wr_omega
                have hargP_eq : (if Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1) ≤ cap
                    then Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1) else cap + 1) =
                    Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1) := ite_eq_left hpair_le
                have hsm : stepEval tbl cap st =
                    ⟨0, 0, (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1), 0, 0) ::
                      (fr.1, fr.2.1, 1, 0) :: rest⟩ := by
                  rw [hstep_eq, stepMode0, ht6]; simp [hp20, hsp2, hpair_le]
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
                sep_step; sep_step; sep_step; sep_step; sep_step
                have hS' := stackRep_push2_top hS 1 0
                  (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1), 0, 0) hsp2
                rw [show (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1), 0, 0) ::
                    (fr.1, fr.2.1, 1, 0) :: rest = (stepEval tbl cap st).stack by rw [hsm]] at hS'
                have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0).set 2 (rest.length + 1 + 1) =
                    [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                  rw [hsm]; simp
                simp only [hargP_eq] at *
                sep_apply (congrArg (Assn.list mPtr) hm_upd)
                sep_step
                · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
              · have hpair_gt : ¬ Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 - 1) ≤ cap := by
                  split_ifs at hargP_raw <;> wr_omega
                have hsm : stepEval tbl cap st = failState := by
                  rw [hstep_eq, stepMode0, ht6]; simp [hp20, hpair_gt]
                sep_step; sep_step; sep_step; sep_step; sep_step
                have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                    [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                  rw [hsm]; simp [failState]
                have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
                sep_apply (congrArg (Assn.list mPtr) hm_upd)
                sep_step
                · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
            · have hsp2 : ¬ rest.length + 2 ≤ cap := by wr_omega
              have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode0, ht6]; simp [hp20, hsp2]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp [failState]
              have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
        sep_step
        have ht7 : tbl.getD (3 * fr.1) 0 = 7 := by
          have := (htv fr.1 htIdx_lt).2.2; rw [← htag_eq]; wr_omega
        sep_step with hsp_raw
        · have hsp2 : rest.length + 2 ≤ cap := by wr_omega
          have hc1_eq : tbl[3 * fr.1 + 1]'(by wr_omega) = tbl.getD (3 * fr.1 + 1) 0 := list_getElem_of_getD _
          have hsm : stepEval tbl cap st =
              ⟨0, 0, (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest⟩ := by
            rw [hstep_eq, stepMode0, ht7]; simp [hsp2]
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          sep_step; sep_step; sep_step; sep_step; sep_step
          have hS' := stackRep_push2_top hS 1 0 (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) hsp2
          rw [show (tbl.getD (3 * fr.1 + 1) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 1, 0) :: rest =
              (stepEval tbl cap st).stack by rw [hsm]] at hS'
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0).set 2 (rest.length + 1 + 1) =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          simp only [hc1_eq] at *
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · unfold prStepCost; push_cast; wr_omega
        · have hsp2 : ¬ rest.length + 2 ≤ cap := by wr_omega
          have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode0, ht7]; simp [hsp2]
          sep_step; sep_step; sep_step; sep_step; sep_step
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp [failState]
          have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · unfold prStepCost; push_cast; wr_omega

set_option maxHeartbeats 1600000 in
theorem prStep1_meets {w : ℕ} {prog : Program} {f pairP unpairP : ℕ}
    (hp : prog.procs[f]? = some (prStep1 pairP unpairP))
    (hpair : Meets w prog pairP ((prPairCapSpec w).withCost fun _ _ => prPairCapCost))
    (hunp : Meets w prog unpairP ((prUnpairSpec w).withCost fun x _ => prUnpairCost x.1)) :
    Meets w prog f ((prStepSpec w 1).withCost fun x _ => prStepCost x.2.1) := by
  sep_enter ⟨tbl, cap, st, S, u0, u1⟩ with hmd htv hbd hS htblW hstW hmW hcapW
  have hrv_le : st.retVal ≤ cap := hbd.2.1
  have hsp_le : st.stack.length ≤ cap := hbd.2.2.1
  sep_step -- rv
  subst rv
  sep_step -- sp
  subst sp
  sep_step with hsp0 -- if sp == 0
  · have hnil : st.stack = [] := List.eq_nil_of_length_eq_zero hsp0
    have hstep : stepEval tbl cap st = ⟨2, st.retVal, []⟩ := by simp [stepEval, hmd, hnil]
    sep_step; sep_step -- mem[mPtr] := 2
    have hm_upd : [st.mode, st.retVal, st.stack.length].set 0 2 =
        [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
      rw [hstep]; simp [hnil]
    have hSnil : StackRep (stepEval tbl cap st).stack cap S := by rw [hstep]; exact stackRep_nil cap S hS.1
    sep_apply (congrArg (Assn.list mPtr) hm_upd)
    sep_step
    · unfold prStepCost; push_cast; wr_omega
  · sep_step -- skip else
    cases hstk : st.stack with
    | nil => simp [hstk] at hsp0
    | cons fr rest =>
        rw [hstk] at hS hsp_le
        have hSlen : S.length = 4 * cap := hS.1
        have hfr_bd : FrameBounded tbl cap fr := hbd.2.2.2.2 fr (by rw [hstk]; simp)
        have htop := stackRep_top_getElem hS hsp_le
        have hbase_w : 4 * rest.length + 4 ≤ 4 * cap := by simp at hsp_le; wr_omega
        have htIdx_lt : 3 * fr.1 + 2 < tbl.length := hfr_bd.1
        have harg_le : fr.2.1 ≤ cap := hfr_bd.2.1
        have hsaved_le : fr.2.2.2 ≤ cap := hfr_bd.2.2
        have hstep_eq : stepEval tbl cap st = stepMode1 tbl cap st.retVal fr rest := by
          simp [stepEval, hmd, hstk]
        sep_step -- base
        subst base
        sep_step; subst node; sep_step; subst arg; sep_step; subst phase; sep_step; subst saved
        simp only [htop.1, htop.2.1, htop.2.2.1, htop.2.2.2] at *
        sep_step; subst tIdx; sep_step; subst tag
        have htag_eq : tbl[3 * fr.1]'(by wr_omega) = tbl.getD (3 * fr.1) 0 := list_getElem_of_getD _
        -- Case tag == 4
        sep_step with ht4_raw
        · have ht4 : tbl.getD (3 * fr.1) 0 = 4 := by rw [← htag_eq]; exact ht4_raw
          sep_step -- assoc
          sep_step with hph1
          · sep_step with hsp_raw
            · have hsp2 : rest.length + 2 ≤ cap := by wr_omega
              have hc2_eq : tbl[3 * fr.1 + 2]'(by wr_omega) = tbl.getD (3 * fr.1 + 2) 0 := list_getElem_of_getD _
              have hsm : stepEval tbl cap st =
                  ⟨0, 0, (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 2, st.retVal) :: rest⟩ := by
                rw [hstep_eq, stepMode1, ht4]; simp [hph1, hsp2]
              sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
              sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hS' := stackRep_push2_top hS 2 st.retVal (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) hsp2
              rw [show (tbl.getD (3 * fr.1 + 2) 0, fr.2.1, 0, 0) :: (fr.1, fr.2.1, 2, st.retVal) :: rest =
                  (stepEval tbl cap st).stack by rw [hsm]] at hS'
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0).set 2 (rest.length + 1 + 1) =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp
              simp only [hc2_eq] at *
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · unfold prStepCost; push_cast; wr_omega
            · have hsp2 : ¬ rest.length + 2 ≤ cap := by wr_omega
              have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode1, ht4]; simp [hph1, hsp2]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp [failState]
              have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · unfold prStepCost; push_cast; wr_omega
          · sep_step -- assoc
            sep_step from (fr.2.2.2, st.retVal, cap)
            subst r
            sep_step with hr_raw
            · have hle : Nat.pair fr.2.2.2 st.retVal ≤ cap := by split_ifs at hr_raw <;> wr_omega
              have hr_eq : (if Nat.pair fr.2.2.2 st.retVal ≤ cap then Nat.pair fr.2.2.2 st.retVal else cap + 1) =
                  Nat.pair fr.2.2.2 st.retVal := ite_eq_left hle
              have hsm : stepEval tbl cap st = ⟨1, Nat.pair fr.2.2.2 st.retVal, rest⟩ := by
                rw [hstep_eq, stepMode1, ht4]; simp [hph1, hle]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 (Nat.pair fr.2.2.2 st.retVal)).set 2 rest.length =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp
              have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
              simp only [hr_eq] at *
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · unfold prStepCost; push_cast; wr_omega
            · have hgt : ¬ Nat.pair fr.2.2.2 st.retVal ≤ cap := by split_ifs at hr_raw <;> wr_omega
              have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode1, ht4]; simp [hph1, hgt]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp [failState]
              have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 5
        sep_step with ht5_raw
        · have ht5 : tbl.getD (3 * fr.1) 0 = 5 := by rw [← htag_eq]; exact ht5_raw
          have hc1_eq : tbl[3 * fr.1 + 1]'(by wr_omega) = tbl.getD (3 * fr.1 + 1) 0 := list_getElem_of_getD _
          have hsm : stepEval tbl cap st =
              ⟨0, 0, (tbl.getD (3 * fr.1 + 1) 0, st.retVal, 0, 0) :: rest⟩ := by
            rw [hstep_eq, stepMode1, ht5]; rfl
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          have hS' := stackRep_set4_top hS (tbl.getD (3 * fr.1 + 1) 0, st.retVal, 0, 0) (by simp at hsp_le; wr_omega)
          rw [show (tbl.getD (3 * fr.1 + 1) 0, st.retVal, 0, 0) :: rest =
              (stepEval tbl cap st).stack by rw [hsm]] at hS'
          have hm_upd : ([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0 =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          simp only [hc1_eq] at *
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · unfold prStepCost; push_cast; wr_omega
        sep_step
        -- Case tag == 6
        sep_step with ht6_raw
        · have ht6 : tbl.getD (3 * fr.1) 0 = 6 := by rw [← htag_eq]; exact ht6_raw
          sep_step -- assoc
          sep_step from (fr.2.1, u0, u1)
          sep_step; sep_step; sep_step; sep_step -- p1, p2
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
          subst p1; subst p2
          have hp1_le : (Nat.unpair fr.2.1).1 ≤ cap := le_trans (Nat.unpair_left_le _) harg_le
          have hp2_le : (Nat.unpair fr.2.1).2 ≤ cap := le_trans (Nat.unpair_right_le _) harg_le
          sep_step -- assoc
          sep_step from ((Nat.unpair fr.2.1).2 - 1, st.retVal, cap)
          subst q1
          sep_step -- assoc
          sep_step with hq1_raw
          · have hq1_le : Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal ≤ cap := by
              split_ifs at hq1_raw <;> wr_omega
            have hq1_eq : (if Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal ≤ cap
                then Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal else cap + 1) =
                Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal := ite_eq_left hq1_le
            simp only [hq1_eq] at *
            sep_step -- assoc
            sep_step from ((Nat.unpair fr.2.1).1, Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal, cap)
            subst q2
            sep_step with hq2_raw
            · have hq2_le : Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal) ≤ cap := by
                split_ifs at hq2_raw <;> wr_omega
              have hq2_eq : (if Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal) ≤ cap
                  then Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal) else cap + 1) =
                  Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal) := ite_eq_left hq2_le
              have hc2_eq : tbl[3 * fr.1 + 2]'(by wr_omega) = tbl.getD (3 * fr.1 + 2) 0 := list_getElem_of_getD _
              have hsm : stepEval tbl cap st =
                  ⟨0, 0, (tbl.getD (3 * fr.1 + 2) 0,
                    Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal), 0, 0) :: rest⟩ := by
                rw [hstep_eq, stepMode1, ht6]; simp [hq1_le, hq2_le]
              sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
              sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
              have hS' := stackRep_set4_top hS
                (tbl.getD (3 * fr.1 + 2) 0,
                  Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal), 0, 0)
                (by simp at hsp_le; wr_omega)
              rw [show (tbl.getD (3 * fr.1 + 2) 0,
                  Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal), 0, 0) :: rest =
                  (stepEval tbl cap st).stack by rw [hsm]] at hS'
              have hm_upd : ([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp
              simp only [hq2_eq, hc2_eq] at *
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
            · have hq2_gt : ¬ Nat.pair (Nat.unpair fr.2.1).1 (Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal) ≤ cap := by
                split_ifs at hq2_raw <;> wr_omega
              have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode1, ht6]; simp [hq2_gt]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp [failState]
              have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
          · have hq1_gt : ¬ Nat.pair ((Nat.unpair fr.2.1).2 - 1) st.retVal ≤ cap := by
              split_ifs at hq1_raw <;> wr_omega
            have hsm : stepEval tbl cap st = failState := by rw [hstep_eq, stepMode1, ht6]; simp [hq1_gt]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp [failState]
            have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
        sep_step
        have hne456 : tbl.getD (3 * fr.1) 0 ≠ 4 ∧ tbl.getD (3 * fr.1) 0 ≠ 5 ∧ tbl.getD (3 * fr.1) 0 ≠ 6 := by
          rw [← htag_eq]; wr_omega
        have hsm_other : stepMode1 tbl cap st.retVal fr rest =
            let p := Nat.unpair fr.2.1
            if st.retVal = 0 then ⟨1, p.2, rest⟩
            else if p.2 + 1 ≤ cap ∧ Nat.pair p.1 (p.2 + 1) ≤ cap then
              ⟨0, 0, (fr.1, Nat.pair p.1 (p.2 + 1), 0, 0) :: rest⟩
            else failState := by
          unfold stepMode1; dsimp only; split <;> first | wr_omega | rfl
        sep_step from (fr.2.1, u0, u1)
        sep_step; sep_step
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
        have hp1_le : (Nat.unpair fr.2.1).1 ≤ cap := le_trans (Nat.unpair_left_le _) harg_le
        have hp2_le : (Nat.unpair fr.2.1).2 ≤ cap := le_trans (Nat.unpair_right_le _) harg_le
        sep_step with hrv0
        · have hsm : stepEval tbl cap st = ⟨1, (Nat.unpair fr.2.1).2, rest⟩ := by
            rw [hstep_eq, hsm_other]; simp [hrv0]
          sep_step; sep_step; sep_step; sep_step; sep_step
          have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 1).set 1 (Nat.unpair fr.2.1).2).set 2 rest.length =
              [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
            rw [hsm]; simp
          have hSp : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_pop hS
          sep_apply (congrArg (Assn.list mPtr) hm_upd)
          sep_step
          · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
        · sep_step with hm1_raw
          · have hm1_le : (Nat.unpair fr.2.1).2 + 1 ≤ cap := by wr_omega
            sep_step -- assoc
            sep_step from ((Nat.unpair fr.2.1).1, (Nat.unpair fr.2.1).2 + 1, cap)
            subst np
            sep_step with hnp_raw
            · have hnp_le : Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) ≤ cap := by
                split_ifs at hnp_raw <;> wr_omega
              have hnp_eq : (if Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) ≤ cap
                  then Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) else cap + 1) =
                  Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) := ite_eq_left hnp_le
              have hsm : stepEval tbl cap st =
                  ⟨0, 0, (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1), 0, 0) :: rest⟩ := by
                rw [hstep_eq, hsm_other]; simp [hrv0, hm1_le, hnp_le]
              sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hS' := stackRep_set4_top hS
                (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1), 0, 0)
                (by simp at hsp_le; wr_omega)
              rw [show (fr.1, Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1), 0, 0) :: rest =
                  (stepEval tbl cap st).stack by rw [hsm]] at hS'
              have hm_upd : ([st.mode, st.retVal, rest.length + 1].set 0 0).set 1 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp
              simp only [hnp_eq] at *
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
            · have hnp_gt : ¬ Nat.pair (Nat.unpair fr.2.1).1 ((Nat.unpair fr.2.1).2 + 1) ≤ cap := by
                split_ifs at hnp_raw <;> wr_omega
              have hsm : stepEval tbl cap st = failState := by
                rw [hstep_eq, hsm_other]; simp [hrv0, hnp_gt]
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                  [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
                rw [hsm]; simp [failState]
              have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
              sep_apply (congrArg (Assn.list mPtr) hm_upd)
              sep_step
              · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega
          · have hm1_gt : ¬ (Nat.unpair fr.2.1).2 + 1 ≤ cap := by wr_omega
            have hsm : stepEval tbl cap st = failState := by
              rw [hstep_eq, hsm_other]; simp [hrv0, hm1_gt]
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hm_upd : (([st.mode, st.retVal, rest.length + 1].set 0 3).set 1 0).set 2 0 =
                [(stepEval tbl cap st).mode, (stepEval tbl cap st).retVal, (stepEval tbl cap st).stack.length] := by
              rw [hsm]; simp [failState]
            have hSf : StackRep (stepEval tbl cap st).stack cap S := by rw [hsm]; exact stackRep_fail hS
            sep_apply (congrArg (Assn.list mPtr) hm_upd)
            sep_step
            · have := prUnpairCost_mono harg_le; unfold prStepCost; push_cast; wr_omega

/-! ## Section 4: Capped runner `prRunCapped` and doubling runner `prRunDoubling` -/

/-- Run `runCode tbl cap x`: returns `1` with output at `mPtr + 1` on `some v`, or `0` on `none`. -/
wram_def prRunCapped (step0P step1P : ℕ) (tblPtr, cap, x, stPtr, mPtr) {
  if cap == 0 {
    mem[mPtr] := 3
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := 0
    return 0
  }
  if cap < x {
    mem[mPtr] := 3
    mem[mPtr + 1] := 0
    mem[mPtr + 2] := 0
    return 0
  }
  mem[mPtr] := 0
  mem[mPtr + 1] := 0
  mem[mPtr + 2] := 1
  mem[stPtr] := 0
  mem[stPtr + 1] := x
  mem[stPtr + 2] := 0
  mem[stPtr + 3] := 0
  i := 0
  while i < cap {
    md := mem[mPtr]
    if md == 0 {
      z := step0P(tblPtr, cap, stPtr, mPtr)
    } else {
      if md == 1 {
        z := step1P(tblPtr, cap, stPtr, mPtr)
      }
    }
    i := i + 1
  }
  md := mem[mPtr]
  if md == 2 {
    return 1
  }
  return 0
}

def prRunCappedSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (tbl, cap, x, S, m0, m1, m2, u0, u1) args =>
    ⨆ (tblPtr : ℕ) (stPtr : ℕ) (mPtr : ℕ),
      ⌜args = [tblPtr, cap, x, stPtr, mPtr] ∧
        TableValid tbl ∧ 2 < tbl.length ∧ S.length = 4 * cap ∧
        tblPtr + tbl.length < 2 ^ w ∧
        stPtr + 4 * cap < 2 ^ w ∧
        mPtr + 5 < 2 ^ w ∧
        3 * cap + 10 < 2 ^ w⌝ *
      Assn.list tblPtr tbl *
      Assn.list stPtr S *
      Assn.list mPtr [m0, m1, m2] *
      Assn.list (mPtr + 3) [u0, u1]
  post := fun (tbl, cap, x, _S, _m0, _m1, _m2, _u0, _u1) args res =>
    ⨆ (tblPtr : ℕ) (stPtr : ℕ) (mPtr : ℕ) (S' : List ℕ) (m0' : ℕ) (v : ℕ) (m2' : ℕ) (u0' : ℕ) (u1' : ℕ),
      ⌜args = [tblPtr, cap, x, stPtr, mPtr] ∧ S'.length = 4 * cap ∧
        ((res = 1 ∧ runCode tbl cap x = some v) ∨ (res = 0 ∧ runCode tbl cap x = Option.none))⌝ *
      Assn.list tblPtr tbl *
      Assn.list stPtr S' *
      Assn.list mPtr [m0', v, m2'] *
      Assn.list (mPtr + 3) [u0', u1']

def prRunCappedCost (cap : ℕ) : ℕ :=
  (cap + 1) * (prStepCost cap + 80) + 120

set_option maxHeartbeats 1200000 in
theorem prRunCapped_meets {w : ℕ} {prog : Program} {f step0P step1P : ℕ}
    (hp : prog.procs[f]? = some (prRunCapped step0P step1P))
    (hs0 : Meets w prog step0P ((prStepSpec w 0).withCost fun x _ => prStepCost x.2.1))
    (hs1 : Meets w prog step1P ((prStepSpec w 1).withCost fun x _ => prStepCost x.2.1)) :
    Meets w prog f ((prRunCappedSpec w).withCost fun x _ => prRunCappedCost x.2.1) := by
  sep_enter ⟨tbl, cap, x, S, m0, m1, m2, u0, u1⟩ with htv htbl_len hSlen htblW hstW hmW hcapW
  sep_step -- if cap == 0
  · subst cap
    have hnone : runCode tbl 0 x = Option.none := by simp [runCode, initEvalState, failState]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hm_upd : (([m0, m1, m2].set 0 3).set 1 0).set 2 0 = [3, 0, 0] := by simp
    sep_apply (congrArg (Assn.list mPtr) hm_upd)
    have hret : (0 = 1 ∧ runCode tbl 0 x = some 0) ∨ (0 = 0 ∧ runCode tbl 0 x = Option.none) :=
      Or.inr ⟨rfl, hnone⟩
    sep_step -- return 0
    · simp only [prRunCappedCost, Nat.zero_add, Nat.one_mul]; push_cast; wr_omega
  sep_step -- skip else (cap >= 1)
  have hcap1 : 1 ≤ cap := by wr_omega
  sep_step with hcx -- if cap < x
  · have hnone : runCode tbl cap x = Option.none := by
      have hinit : initEvalState cap x = failState := by
        simp [initEvalState, show ¬ x ≤ cap by wr_omega]
      rw [runCode, hinit, iterate_stepEval_fail]; simp [failState]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hm_upd : (([m0, m1, m2].set 0 3).set 1 0).set 2 0 = [3, 0, 0] := by simp
    sep_apply (congrArg (Assn.list mPtr) hm_upd)
    have hret : (0 = 1 ∧ runCode tbl cap x = some 0) ∨ (0 = 0 ∧ runCode tbl cap x = Option.none) :=
      Or.inr ⟨rfl, hnone⟩
    sep_step -- return 0
    · unfold prRunCappedCost; push_cast; wr_nlinarith
  sep_step -- skip else (x <= cap)
  have hx_le : x ≤ cap := by wr_omega
  have hinit_eq : initEvalState cap x = ⟨0, 0, [(0, x, 0, 0)]⟩ := by
    simp [initEvalState, hx_le, hcap1]
  have hinit_bd : StateBounded tbl cap (initEvalState cap x) := by
    rw [hinit_eq]; dsimp only [StateBounded]
    refine ⟨by wr_omega, Nat.zero_le _, by simp [hcap1], fun _ => List.cons_ne_nil _ _, ?_⟩
    intro f hf; simp at hf; subst hf
    exact ⟨by wr_omega, hx_le, Nat.zero_le _⟩
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  wr_set Sinit := (((S.set 0 0).set 1 x).set 2 0).set 3 0
  have hSinit : StackRep (initEvalState cap x).stack cap Sinit := by
    rw [hinit_eq]
    exact stackRep_push (stackRep_nil cap S hSlen) (0, x, 0, 0) (by simp [hcap1])
  have hm_init : (([m0, m1, m2].set 0 0).set 1 0).set 2 1 =
      [(initEvalState cap x).mode, (initEvalState cap x).retVal, (initEvalState cap x).stack.length] := by
    simp [hinit_eq]
  sep_apply (congrArg (Assn.list mPtr) hm_init)
  sep_step -- i := 0
  sep_while
    (fun (stLoop : ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) =>
      let i := stLoop.1; let md_ := stLoop.2.1; let z_ := stLoop.2.2.1
      let Si := stLoop.2.2.2.1; let u0i := stLoop.2.2.2.2.1; let u1i := stLoop.2.2.2.2.2
      let sti := (stepEval tbl cap)^[i] (initEvalState cap x)
      ⟨[tblPtr, cap, x, stPtr, mPtr, i, md_, z_],
       i ≤ cap ∧ StackRep sti.stack cap Si,
       (cap - i) * (prStepCost cap + 80) + 50,
       [Assn.list tblPtr tbl,
        Assn.list stPtr Si,
        Assn.list mPtr [sti.mode, sti.retVal, sti.stack.length],
        Assn.list (mPtr + 3) [u0i, u1i]]⟩)
    (fun stLoop => cap - stLoop.1)
    from (0, 0, 0, Sinit, u0, u1)
    with ⟨i, md_, z_, Si, u0i, u1i⟩
  · have hi_lt : i < cap := by wr_omega
    wr_set sti := (stepEval tbl cap)^[i] (initEvalState cap x)
    have hbd_i : StateBounded tbl cap sti := iterate_stepEval_bounded htv hinit_bd i
    sep_step -- md := mem[mPtr]
    subst md
    sep_step with hmd0 -- if md == 0
    · sep_step from (tbl, cap, sti, Si, u0i, u1i) -- step0P
      have hsucc : stepEval tbl cap sti = (stepEval tbl cap)^[i + 1] (initEvalState cap x) :=
        (Function.iterate_succ_apply' (stepEval tbl cap) i (initEvalState cap x)).symm
      sep_step -- i := i + 1
      · rw [← hsucc]; assumption
    · sep_step with hmd1 -- if md == 1
      · sep_step from (tbl, cap, sti, Si, u0i, u1i) -- step1P
        have hsucc : stepEval tbl cap sti = (stepEval tbl cap)^[i + 1] (initEvalState cap x) :=
          (Function.iterate_succ_apply' (stepEval tbl cap) i (initEvalState cap x)).symm
        sep_step -- i := i + 1
        · rw [← hsucc]; assumption
      · have hfix : stepEval tbl cap sti = sti := by
          unfold stepEval
          cases hm : sti.mode with
          | zero => exact absurd hm hmd0
          | succ m' => cases m' with
            | zero => exact absurd hm hmd1
            | succ _ => rfl
        have hsucc : sti = (stepEval tbl cap)^[i + 1] (initEvalState cap x) := by
          rw [Function.iterate_succ_apply', hfix]
        sep_step -- skip else
        sep_step -- i := i + 1
        · rw [← hsucc]; assumption
  · have hi_eq : i = cap := by wr_omega
    subst i
    wr_set stf := (stepEval tbl cap)^[cap] (initEvalState cap x)
    have hSilen : Si.length = 4 * cap := (by assumption : StackRep stf.stack cap Si).1
    sep_step -- md := mem[mPtr]
    subst md
    sep_step with hmd2 -- if md == 2
    · have hrun : runCode tbl cap x = some stf.retVal := by simp [runCode, stf, hmd2]
      have hret : (1 = 1 ∧ runCode tbl cap x = some stf.retVal) ∨
          (1 = 0 ∧ runCode tbl cap x = Option.none) := Or.inl ⟨rfl, hrun⟩
      sep_step -- return 1
    · have hrun : runCode tbl cap x = Option.none := by simp [runCode, stf, hmd2]
      have hret : (0 = 1 ∧ runCode tbl cap x = some stf.retVal) ∨
          (0 = 0 ∧ runCode tbl cap x = Option.none) := Or.inr ⟨rfl, hrun⟩
      sep_step -- skip else
      sep_step -- return 0
  · unfold prRunCappedCost; push_cast; wr_nlinarith

/-- Exponential-doubling runner for any total compiled code table `tbl`. -/
wram_def prRunDoubling (cappedP : ℕ) (tblPtr, x, hp) {
  cap := 1
  done := 0
  while done == 0 {
    ok := cappedP(tblPtr, cap, x, hp + 6, hp + 1)
    if ok == 1 {
      done := 1
    } else {
      cap := cap + cap
    }
  }
  mem[hp] := mem[hp + 2]
  return hp + 6 + 4 * cap
}

/-- Combined space budget for `prRunDoubling` with minimal cap `K`. -/
def prDoublingSpace (K : ℕ) : ℕ :=
  6 + 8 * K

/-- Combined time budget for `prRunDoubling` with minimal cap `K`. -/
def prDoublingCost (K : ℕ) : ℕ :=
  (Nat.log 2 (2 * K + 2) + 2) * (prRunCappedCost (2 * K) + 60) + 120

private lemma prRunCappedCost_mono {a b : ℕ} (h : a ≤ b) : prRunCappedCost a ≤ prRunCappedCost b := by
  unfold prRunCappedCost prStepCost
  have h1 := prUnpairCost_mono h
  have h2 : (a + 1) * (prUnpairCost a + 2 * prPairCapCost + 350 + 80) ≤
      (b + 1) * (prUnpairCost b + 2 * prPairCapCost + 350 + 80) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_nlinarith

/-- Specification of `prRunDoubling` for a total code `c` computing `f : ℕ → ℕ`. -/
def prRunDoublingSpec (w : ℕ) (c : Code) {f : ℕ → ℕ} (hcf : ∀ n, c.eval n = Part.some (f n)) :
    Spec (ℕ × ℕ) where
  pre := fun (x, r) args =>
    ⨆ (tblPtr : ℕ) (hp : ℕ),
      let K := codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x
      ⌜args = [tblPtr, x, hp] ∧
        tblPtr + (compileCode c).length < 2 ^ w ∧
        hp + prDoublingSpace K + r < 2 ^ w ∧
        6 * K + 10 < 2 ^ w⌝ *
      Assn.list tblPtr (compileCode c) *
      Assn.free hp (prDoublingSpace K + r)
  post := fun (x, r) args v =>
    ⨆ (tblPtr : ℕ) (hp : ℕ),
      let K := codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x
      ⌜args = [tblPtr, x, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + prDoublingSpace K⌝ *
      Assn.list tblPtr (compileCode c) *
      (hp ↦ f x) *
      Assn.block (hp + 1) (v - (hp + 1)) *
      Assn.free v r

private lemma free_split_1_3_2 (hp n : ℕ) :
    Assn.free hp (6 + n) =
      (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0] * Assn.list (hp + 4) [0, 0] * Assn.free (hp + 6) n := by
  rw [show 6 + n = (3 + (2 + n)) + 1 by wr_omega, Assn.free_succ,
    Assn.free_add, show hp + 1 + 3 = hp + 4 by wr_omega,
    Assn.free_add, show hp + 4 + 2 = hp + 6 by wr_omega]
  simp only [List.replicate_succ, List.replicate_zero, mul_assoc]

set_option maxHeartbeats 1200000 in
theorem prRunDoubling_meets {w : ℕ} {prog : Program} {fP cappedP : ℕ}
    (hproc : prog.procs[fP]? = some (prRunDoubling cappedP))
    (hcap : Meets w prog cappedP ((prRunCappedSpec w).withCost fun x _ => prRunCappedCost x.2.1))
    (c : Code) {f : ℕ → ℕ} (hcf : ∀ n, c.eval n = Part.some (f n)) :
    Meets w prog fP ((prRunDoublingSpec w c hcf).withCost fun x _ =>
      prDoublingCost (codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x.1)) := by
  sep_enter ⟨x, r⟩ with htblW hhpW hKW
  wr_set htot : ∀ n, ∃ v, v ∈ c.eval n := fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩
  wr_set K := codeCap c htot x
  have hK1 : 1 ≤ K := codeCap_pos c htot x
  have htbl_val : TableValid (compileCode c) := tableValid_compileCode c
  have htbl_len : 2 < (compileCode c).length := (codeAt_compileCode c).lt_length
  have hsp_split : Assn.free hp (prDoublingSpace K + r) =
      (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0] * Assn.list (hp + 1 + 3) [0, 0] *
      Assn.list (hp + 6) (List.replicate 4 0) * Assn.free (hp + 10) (8 * K - 4 + r) := by
    unfold prDoublingSpace
    rw [show 6 + 8 * K + r = 6 + (4 + (8 * K - 4 + r)) by wr_omega,
      free_split_1_3_2, Assn.free_add, show hp + 6 + 4 = hp + 10 by wr_omega,
      show hp + 1 + 3 = hp + 4 by wr_omega]
    ac_rfl
  sep_apply hsp_split
  sep_step -- cap := 1
  sep_step -- done := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let cap := st.1; let done := st.2.1; let ok := st.2.2.1
      let S := st.2.2.2.1; let m0 := st.2.2.2.2.1; let rv := st.2.2.2.2.2.1
      let m2 := st.2.2.2.2.2.2.1; let u0 := st.2.2.2.2.2.2.2.1; let u1 := st.2.2.2.2.2.2.2.2
      ⟨[tblPtr, x, hp, cap, done, ok],
       1 ≤ cap ∧ cap < 2 * K ∧ S.length = 4 * cap ∧ (done ≠ 0 → rv = f x ∧ K ≤ cap),
       (if done = 0 then (Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 cap + 1) * (prRunCappedCost (2 * K) + 60) else 0) + 40,
       [Assn.list tblPtr (compileCode c),
        hp ↦ 0,
        Assn.list (hp + 1) [m0, rv, m2],
        Assn.list (hp + 1 + 3) [u0, u1],
        Assn.list (hp + 6) S,
        Assn.free (hp + 6 + 4 * cap) (8 * K - 4 * cap + r)]⟩)
    (fun st => if st.2.1 = 0 then 2 * K + 1 - st.1 else 0)
    from (1, 0, 0, List.replicate 4 0, 0, 0, 0, 0, 0)
    with ⟨cap, done, ok_, S, m0, rv, m2, u0, u1⟩
  · subst done
    have hcap_le2K : cap ≤ 2 * K := by wr_omega
    have h3cap : 3 * cap + 10 < 2 ^ w := by wr_omega
    have hst_w : hp + 6 + 4 * cap < 2 ^ w := by unfold prDoublingSpace at hhpW; wr_omega
    have hm_w : hp + 1 + 5 < 2 ^ w := by unfold prDoublingSpace at hhpW; wr_omega
    sep_step from (compileCode c, cap, x, S, m0, rv, m2, u0, u1) -- ok := cappedP(...)
    sep_step with hok1 -- if ok == 1
    · have hsome : runCode (compileCode c) cap x = some v := by
        rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨_, h⟩ | ⟨h0, _⟩
        · exact h
        · wr_omega
      have hv_eq : v = f x := by
        have hsnd := runCode_sound hsome
        rw [hcf] at hsnd; exact Part.mem_some_iff.mp hsnd
      have hK_le : K ≤ cap := by
        by_contra hlt
        have hnone := runCode_of_lt_codeCap htot (show cap < K by wr_omega)
        rw [hnone] at hsome; simp at hsome
      sep_step -- done := 1
      · have hcm := prRunCappedCost_mono hcap_le2K
        have hpos : 1 ≤ Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 cap + 1 := by wr_omega
        have hmul : prRunCappedCost (2 * K) + 60 ≤
            (Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 cap + 1) * (prRunCappedCost (2 * K) + 60) :=
          Nat.le_mul_of_pos_left _ hpos
        simp only [↓reduceIte, one_ne_zero]
        wr_omega
    · have hnone : runCode (compileCode c) cap x = Option.none := by
        rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨h1, _⟩ | ⟨_, h⟩
        · wr_omega
        · exact h
      have hcap_ltK : cap < K := by
        by_contra hge
        have hsome := runCode_of_ge_codeCap hcf (show K ≤ cap by wr_omega)
        rw [hsome] at hnone; simp at hnone
      have h2cap_lt : cap + cap < 2 * K := by wr_omega
      have hS'len : S'.length = 4 * cap := by assumption
      have hS_grow_len : (S' ++ List.replicate (4 * cap) 0).length = 4 * (cap + cap) := by
        simp [hS'len]; wr_omega
      have hgrow : Assn.list (hp + 6) S' * Assn.free (hp + 6 + 4 * cap) (8 * K - 4 * cap + r) =
          Assn.list (hp + 6) (S' ++ List.replicate (4 * cap) 0) *
          Assn.free (hp + 6 + 4 * (cap + cap)) (8 * K - 4 * (cap + cap) + r) := by
        rw [show 8 * K - 4 * cap + r = 4 * cap + (8 * K - 4 * (cap + cap) + r) by wr_omega,
          Assn.free_add, ← mul_assoc, Assn.list_append, hS'len,
          show hp + 6 + 4 * cap + 4 * cap = hp + 6 + 4 * (cap + cap) by wr_omega]
      sep_apply hgrow
      sep_step -- cap := cap + cap
      · have hcm := prRunCappedCost_mono hcap_le2K
        have hlog_inc : Nat.log 2 (cap + cap) = Nat.log 2 cap + 1 := by
          rw [show cap + cap = cap * 2 by wr_omega, Nat.log_mul_base (by wr_omega) (by wr_omega)]
        have hlog_le : Nat.log 2 (cap + cap) ≤ Nat.log 2 (2 * K + 2) :=
          Nat.log_mono_right (by wr_omega)
        have hdiff : Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 cap + 1 =
            (Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 (cap + cap) + 1) + 1 := by
          rw [hlog_inc]; wr_omega
        have hmul : (Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 cap + 1) * (prRunCappedCost (2 * K) + 60) =
            (Nat.log 2 (2 * K + 2) + 1 - Nat.log 2 (cap + cap) + 1) * (prRunCappedCost (2 * K) + 60) +
              (prRunCappedCost (2 * K) + 60) := by
          rw [hdiff, Nat.add_mul, Nat.one_mul]
        simp only [↓reduceIte, hmul]
        push_cast; wr_omega
  · sep_step -- mem[hp] := mem[hp + 2]
    have hv_le : hp + 6 + 4 * cap ≤ hp + prDoublingSpace K := by unfold prDoublingSpace; wr_omega
    have hfree_drop : Assn.free (hp + 6 + 4 * cap) (8 * K - 4 * cap + r) ≤
        Assn.free (hp + 6 + 4 * cap) r * Assn.gc := by
      rw [show 8 * K - 4 * cap + r = r + (8 * K - 4 * cap) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have hSlen_fin : S.length = 4 * cap := by assumption
    have hblk_merge : Assn.list (hp + 1) [m0, rv, m2] * Assn.list (hp + 1 + 3) [u0, u1] *
        Assn.list (hp + 6) S ≤
        Assn.block (hp + 1) (hp + 6 + 4 * cap - (hp + 1)) := by
      calc Assn.list (hp + 1) [m0, rv, m2] * Assn.list (hp + 1 + 3) [u0, u1] * Assn.list (hp + 6) S
          ≤ Assn.block (hp + 1) 3 * Assn.block (hp + 1 + 3) 2 * Assn.block (hp + 6) (4 * cap) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
              (Assn.list_le_block hSlen_fin)
        _ = Assn.block (hp + 1) (hp + 6 + 4 * cap - (hp + 1)) := by
            rw [← Assn.block_add,
              show hp + 6 = (hp + 1) + (3 + 2) by wr_omega, ← Assn.block_add,
              show 3 + 2 + 4 * cap = hp + 6 + 4 * cap - (hp + 1) by wr_omega]
    sep_apply hblk_merge
    sep_apply hfree_drop
    sep_step -- return hp + 6 + 4 * cap
  · unfold prDoublingCost
    have hlog1 : Nat.log 2 1 = 0 := by decide
    simp only [↓reduceIte, hlog1, Nat.sub_zero]
    push_cast; wr_nlinarith

/-! ## Section 5: Core module, constant-list emitter, and turnkey factories -/

/-- Core universal evaluator module (parameter-free, deterministic, 7 procedures). -/
def partrecCoreMod : Module String :=
  ⟨[("prSqrt", fun _ => prSqrt),
    ("prPairCap", fun _ => prPairCap),
    ("prUnpair", fun idx => prUnpair (idx "prSqrt")),
    ("prStep0", fun idx => prStep0 (idx "prPairCap") (idx "prUnpair")),
    ("prStep1", fun idx => prStep1 (idx "prPairCap") (idx "prUnpair")),
    ("prRunCapped", fun idx => prRunCapped (idx "prStep0") (idx "prStep1")),
    ("prRunDoubling", fun idx => prRunDoubling (idx "prRunCapped"))]⟩

theorem partrecCoreMod_noRand : partrecCoreMod.NoRand := by
  unfold partrecCoreMod; wram_no_rand

theorem partrecCoreMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hp : partrecCoreMod.Placed prog idx) :
    Meets w prog (idx "prSqrt") ((prSqrtSpec w).withCost fun n _ => prSqrtCost n) ∧
    Meets w prog (idx "prPairCap") ((prPairCapSpec w).withCost fun _ _ => prPairCapCost) ∧
    Meets w prog (idx "prUnpair") ((prUnpairSpec w).withCost fun x _ => prUnpairCost x.1) ∧
    Meets w prog (idx "prStep0") ((prStepSpec w 0).withCost fun x _ => prStepCost x.2.1) ∧
    Meets w prog (idx "prStep1") ((prStepSpec w 1).withCost fun x _ => prStepCost x.2.1) ∧
    Meets w prog (idx "prRunCapped") ((prRunCappedSpec w).withCost fun x _ => prRunCappedCost x.2.1) ∧
    ∀ (c : Code) {f : ℕ → ℕ} (hcf : ∀ n, c.eval n = Part.some (f n)),
      Meets w prog (idx "prRunDoubling") ((prRunDoublingSpec w c hcf).withCost fun x _ =>
        prDoublingCost (codeCap c (fun n => ⟨f n, by rw [hcf]; exact Part.mem_some _⟩) x.1)) := by
  have h1 := prSqrt_meets (w := w) (hp "prSqrt" (fun _ => prSqrt) (by first | mem_step | simp [partrecCoreMod]))
  have h2 := prPairCap_meets (w := w) (hp "prPairCap" (fun _ => prPairCap) (by first | mem_step | simp [partrecCoreMod]))
  have h3 := prUnpair_meets (w := w) (hp "prUnpair" (fun i => prUnpair (i "prSqrt")) (by first | mem_step | simp [partrecCoreMod])) h1
  have h4 := prStep0_meets (w := w) (hp "prStep0" (fun i => prStep0 (i "prPairCap") (i "prUnpair")) (by first | mem_step | simp [partrecCoreMod])) h2 h3
  have h5 := prStep1_meets (w := w) (hp "prStep1" (fun i => prStep1 (i "prPairCap") (i "prUnpair")) (by first | mem_step | simp [partrecCoreMod])) h2 h3
  have h6 := prRunCapped_meets (w := w) (hp "prRunCapped" (fun i => prRunCapped (i "prStep0") (i "prStep1")) (by first | mem_step | simp [partrecCoreMod])) h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6, fun c _ hcf =>
    prRunDoubling_meets (w := w) (hp "prRunDoubling" (fun i => prRunDoubling (i "prRunCapped")) (by first | mem_step | simp [partrecCoreMod])) h6 c hcf⟩

/-- Deterministic straight-line `Stmt` writing a fixed constant list `xs` at `mem[reg + off ..]`. -/
def writeConstListAux (reg : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .nop
  | off, x :: xs =>
      .seq (.store (.bin .add (.reg reg) (.const off)) (.const x))
        (writeConstListAux reg (off + 1) xs)

theorem writeConstListAux_noRand (reg off : ℕ) (xs : List ℕ) :
    (writeConstListAux reg off xs).NoRand := by
  induction xs generalizing off with
  | nil => simp [writeConstListAux, Stmt.NoRand]
  | cons x xs ih => simp [writeConstListAux, Stmt.NoRand, ih]

private lemma writeConstListAux_tri {w : ℕ} {prog : Program} (reg : ℕ) (base : ℕ)
    (off : ℕ) (xs : List ℕ) (ρ : Regs) (F : Assn) (c : ℤ)
    (hreg : ρ reg = base)
    (haddr : base + off + xs.length < 2 ^ w)
    (hvals : ∀ x ∈ xs, x < 2 ^ w) :
    Tri w prog
      (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (Assn.free (base + off) xs.length * F))
      (writeConstListAux reg off xs)
      (fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - (6 * xs.length + 1)) * (Assn.list (base + off) xs * F)) := by
  induction xs generalizing off c F with
  | nil =>
      simp only [writeConstListAux, List.length_nil, Assn.free_zero, Assn.list_nil, one_mul]
      exact (Tri.nop (w := w) (p := prog) (ρ := ρ) (c := c) (H := F))
  | cons x xs ih =>
      simp only [writeConstListAux, List.length_cons] at haddr ⊢
      have hx : x < 2 ^ w := hvals x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y < 2 ^ w := fun y hy => hvals y (List.mem_cons_of_mem _ hy)
      have hsplit : Assn.free (base + off) (xs.length + 1) =
          (base + off ↦ 0) * Assn.free (base + (off + 1)) xs.length := by
        rw [Assn.free_succ, show base + off + 1 = base + (off + 1) by wr_omega]
      have ha : EvalsTo w ρ ((base + off ↦ 0) * (Assn.free (base + (off + 1)) xs.length * F))
          (.bin .add (.reg reg) (.const off)) (base + off) := by
        have h1 : EvalsTo w ρ ((base + off ↦ 0) * (Assn.free (base + (off + 1)) xs.length * F))
            (.reg reg) base := hreg ▸ EvalsTo.reg reg
        have h2 : EvalsTo w ρ ((base + off ↦ 0) * (Assn.free (base + (off + 1)) xs.length * F))
            (.const off) off := EvalsTo.const (by wr_omega)
        exact EvalsTo.bin h1 h2 (by simp [BinOp.eval]; wr_omega)
      have he : EvalsTo w ρ ((base + off ↦ 0) * (Assn.free (base + (off + 1)) xs.length * F))
          (.const x) x := EvalsTo.const hx
      have hstore := Tri.store (w := w) (p := prog) (ρ := ρ) (c := c - 1)
        (H := Assn.free (base + (off + 1)) xs.length * F) ha he
      have hrec := ih (off + 1) ((base + off ↦ x) * F) (c - 6) (by wr_omega) hxs
      have hseq := Tri.seq_normal (s := .store (.bin .add (.reg reg) (.const off)) (.const x))
        (t := writeConstListAux reg (off + 1) xs)
        (R := fun ρ' => ⌜ρ' = ρ⌝ * $ (c - 6) * (Assn.free (base + (off + 1)) xs.length * ((base + off ↦ x) * F)))
        (Q := fun o ρ' => ⌜o = .normal ∧ ρ' = ρ⌝ * $ (c - (6 * ((xs.length + 1 : ℕ) : ℤ) + 1)) * (Assn.list (base + off) (x :: xs) * F))
        (h₁ := hstore.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
          rw [Assn.pure_of_holds ho, one_mul, Assn.pure_of_holds hρ', one_mul]
          have hsz : ((Expr.bin .add (.reg reg) (.const off)).size + (Expr.const x).size + 1 : ℤ) = 5 := by
            simp [Expr.size]
          rw [hsz, show c - 1 - 5 = c - 6 by wr_omega]
          exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
        (h₂ := hrec.conseq (fun ρ' => le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)) fun o ρ' => by
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun h => ?_
          rw [Assn.pure_of_holds h, one_mul, Assn.list_cons,
            show base + off + 1 = base + (off + 1) by wr_omega,
            show c - 6 - (6 * (xs.length : ℤ) + 1) = c - (6 * ((xs.length + 1 : ℕ) : ℤ) + 1) by push_cast; wr_omega]
          exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
      refine hseq.conseq (fun ρ' => ?_) (fun _ _ => Assn.le_mul_gc _)
      rw [hsplit]
      have hc1 : $ c = $ 1 * $ (c - 1) := by rw [← Assn.credits_add]; congr 1; wr_omega
      rw [hc1]
      exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)

/-- Helper procedure emitting a fixed constant list `xs` at `dst` (argument 0). -/
def partrecEmitConstProc (xs : List ℕ) : Stmt :=
  .seq (writeConstListAux 0 0 xs) (.ret (.const 0))

theorem partrecEmitConstProc_noRand (xs : List ℕ) : (partrecEmitConstProc xs).NoRand := by
  simp [partrecEmitConstProc, Stmt.NoRand, writeConstListAux_noRand]

def partrecEmitConstSpec (w : ℕ) (xs : List ℕ) : Spec Unit where
  pre := fun _ args => ⨆ dst : ℕ,
    ⌜args = [dst] ∧ dst + xs.length < 2 ^ w ∧ (∀ x ∈ xs, x < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
    Assn.free dst xs.length
  post := fun _ args _ => ⨆ dst : ℕ,
    ⌜args = [dst]⌝ * Assn.list dst xs

theorem partrecEmitConstProc_meets {w : ℕ} {prog : Program} {f : ℕ} {xs : List ℕ}
    (hp : prog.procs[f]? = some (partrecEmitConstProc xs)) :
    Meets w prog f ((partrecEmitConstSpec w xs).withCost fun _ _ => 6 * xs.length + 10) := by
  refine ⟨partrecEmitConstProc xs, hp, fun _ args => ?_⟩
  simp only [Spec.withCost, partrecEmitConstSpec]
  refine Tri.of_regs fun ρ _ => ?_
  by_cases hρ : ρ = argRegs args
  · refine (Tri.exists_pre fun dst =>
      Tri.pure_pre (φ := args = [dst] ∧ dst + xs.length < 2 ^ w ∧ (∀ x ∈ xs, x < 2 ^ w) ∧ 1 < 2 ^ w)
        (P := fun ρ' => ⌜ρ' = ρ⌝ * $ ((6 * xs.length + 10 : ℕ) : ℤ) * Assn.free dst xs.length)
        fun ⟨hargs, haddr, hvals, hw1⟩ => ?_).mono_pre fun ρ' => by
      refine Assn.pure_mul_le.mpr fun h1 => Assn.pure_mul_le.mpr fun _ => ?_
      rw [mul_comm _ ($ _), Assn.mul_iSup]
      refine iSup_le fun dst => Assn.le_iSup_of dst ?_
      rw [← mul_assoc, mul_comm ($ _) ⌜_⌝, mul_assoc]
      refine Assn.pure_mul_le.mpr fun h => ?_
      rw [Assn.pure_of_holds h, one_mul, Assn.pure_of_holds h1, one_mul]
    have hr0 : ρ 0 = dst := by simp [hρ, hargs, argRegs]
    have hw := writeConstListAux_tri (w := w) (prog := prog) 0 dst 0 xs ρ 1
      ((6 * xs.length + 9 : ℕ) : ℤ) hr0 (by wr_omega) hvals
    have hret := Tri.ret (w := w) (p := prog) (ρ := ρ)
      (c := ((6 * xs.length + 9 : ℕ) : ℤ) - (6 * xs.length + 1))
      (H := Assn.list (dst + 0) xs * 1) (EvalsTo.const (by wr_omega) (k := 0))
    have hseq := Tri.seq_normal
      (R := fun ρ' => ⌜ρ' = ρ⌝ * $ (((6 * xs.length + 9 : ℕ) : ℤ) - (6 * xs.length + 1)) * (Assn.list (dst + 0) xs * 1))
      (Q := fun _ _ => ⨆ dst, ⌜args = [dst]⌝ * Assn.list dst xs)
      (h₁ := hw.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
        rw [Assn.pure_of_holds ho, one_mul, Assn.pure_of_holds hρ', one_mul]
        exact Assn.le_mul_gc _)
      (h₂ := hret.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨_ho, _⟩ => ?_
        rw [Nat.add_zero, mul_one]
        have hcred : $ (((6 * xs.length + 9 : ℕ) : ℤ) - (6 * xs.length + 1) - ((Expr.const 0).size + 1)) ≤ Assn.gc :=
          Assn.credits_le_gc (by simp [Expr.size])
        calc $ (((6 * xs.length + 9 : ℕ) : ℤ) - (6 * xs.length + 1) - ((Expr.const 0).size + 1)) * Assn.list dst xs
            ≤ Assn.gc * Assn.list dst xs := Assn.mul_le_mul_of_le hcred le_rfl
          _ = Assn.list dst xs * Assn.gc := by ac_rfl
          _ ≤ (⨆ dst, ⌜args = [dst]⌝ * Assn.list dst xs) * Assn.gc := by
              refine Assn.mul_le_mul_of_le (Assn.le_iSup_of dst ?_) le_rfl
              rw [Assn.pure_of_holds hargs, one_mul])
    refine hseq.conseq (fun ρ' => ?_) (fun _ _ => Assn.le_mul_gc _)
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hρ' => ?_
    rw [Assn.pure_of_holds hρ', one_mul, Nat.add_zero, mul_one]
    have hc1 : $ ((6 * xs.length + 10 : ℕ) : ℤ) = $ 1 * $ ((6 * xs.length + 9 : ℕ) : ℤ) := by
      rw [← Assn.credits_add]; congr 1; push_cast; wr_omega
    rw [hc1]
    exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)
  · exact (Tri.pure_pre (φ := False) (P := fun _ => 1) False.elim).mono_pre fun ρ' =>
      Assn.pure_mul_le.mpr fun (h1 : ρ' = ρ) =>
        Assn.pure_mul_le.mpr fun (h2 : ρ' = argRegs args) => absurd (h1.symm.trans h2) hρ

/-- Straight-line right-shift by 1 bit repeated `k` times on register `reg`, using only constant `1`. -/
def shrRepeat (reg : ℕ) : ℕ → Stmt
  | 0 => .nop
  | k + 1 => .seq (.assign reg (.bin .shiftRight (.reg reg) (.const 1))) (shrRepeat reg k)

theorem shrRepeat_noRand (reg k : ℕ) : (shrRepeat reg k).NoRand := by
  induction k with
  | zero => simp [shrRepeat, Stmt.NoRand]
  | succ k ih => simp [shrRepeat, Stmt.NoRand, ih]

private lemma shrRepeat_tri {w : ℕ} {prog : Program} (reg : ℕ) (k : ℕ) (ρ : Regs) (F : Assn) (c : ℤ)
    (hreg : ρ reg < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    Tri w prog
      (fun ρ' => ⌜ρ' = ρ⌝ * $ c * F)
      (shrRepeat reg k)
      (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ reg (ρ reg / 2 ^ k)⌝ * $ (c - (5 * k + 1)) * F) := by
  induction k generalizing ρ c with
  | zero =>
      simp only [shrRepeat, pow_zero, Nat.div_one, Function.update_eq_self]
      exact Tri.nop (w := w) (p := prog) (ρ := ρ) (c := c) (H := F)
  | succ k ih =>
      simp only [shrRepeat]
      have hdiv_lt : ρ reg >>> 1 < 2 ^ w := by
        rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self (ρ reg) (2 ^ 1); wr_omega
      have heval : EvalsTo w ρ F (.bin .shiftRight (.reg reg) (.const 1)) (ρ reg >>> 1) :=
        EvalsTo.bin (EvalsTo.reg reg) (EvalsTo.const hw1) (by simp [BinOp.eval, hdiv_lt])
      have ha := Tri.assign (w := w) (p := prog) (r := reg) (ρ := ρ) (c := c - 1) (H := F) heval
      have hupd_lt : (Function.update ρ reg (ρ reg >>> 1)) reg < 2 ^ w := by
        simp only [Function.update_self]; exact hdiv_lt
      have hrec := ih (Function.update ρ reg (ρ reg >>> 1)) (c - 5) hupd_lt
      have hseq := Tri.seq_normal
        (R := fun ρ' => ⌜ρ' = Function.update ρ reg (ρ reg >>> 1)⌝ * $ (c - 5) * F)
        (Q := fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ reg (ρ reg / 2 ^ (k + 1))⌝ * $ (c - (5 * ((k + 1 : ℕ) : ℤ) + 1)) * F)
        (h₁ := ha.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
          rw [Assn.pure_of_holds ho, one_mul, Assn.pure_of_holds hρ', one_mul]
          have hsz : ((Expr.bin .shiftRight (.reg reg) (.const 1)).size + 1 : ℤ) = 4 := by
            simp [Expr.size]
          rw [hsz, show c - 1 - 4 = c - 5 by wr_omega]
          exact Assn.le_mul_gc _)
        (h₂ := hrec.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
          have hdiv : (Function.update ρ reg (ρ reg >>> 1)) reg / 2 ^ k = ρ reg / 2 ^ (k + 1) := by
            simp only [Function.update_self, Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul,
              Nat.pow_succ, Nat.mul_comm]
          rw [hdiv, Function.update_idem] at hρ'
          rw [Assn.pure_of_holds ⟨ho, hρ'⟩, one_mul,
            show c - 5 - (5 * (k : ℤ) + 1) = c - (5 * ((k + 1 : ℕ) : ℤ) + 1) by push_cast; wr_omega]
          exact Assn.le_mul_gc _)
      refine hseq.conseq (fun ρ' => ?_) (fun _ _ => Assn.le_mul_gc _)
      have hc1 : $ c = $ 1 * $ (c - 1) := by rw [← Assn.credits_add]; congr 1; wr_omega
      rw [hc1]
      exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)

/-- Procedure returning `N / 2 ^ kBits` using only constants `0` and `1`. -/
def shrPow2Proc (kBits : ℕ) : Stmt :=
  .seq (shrRepeat 0 kBits) (.ret (.reg 0))

theorem shrPow2Proc_noRand (kBits : ℕ) : (shrPow2Proc kBits).NoRand := by
  simp [shrPow2Proc, Stmt.NoRand, shrRepeat_noRand]

def shrPow2Spec (w kBits : ℕ) : Spec ℕ where
  pre := fun N args => ⌜args = [N] ∧ N < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun N args res => ⌜args = [N] ∧ res = N / 2 ^ kBits⌝

theorem shrPow2Proc_meets {w : ℕ} {prog : Program} {f : ℕ} (kBits : ℕ)
    (hp : prog.procs[f]? = some (shrPow2Proc kBits)) :
    Meets w prog f ((shrPow2Spec w kBits).withCost fun _ _ => 5 * kBits + 10) := by
  refine ⟨shrPow2Proc kBits, hp, fun N args => ?_⟩
  simp only [Spec.withCost, shrPow2Spec]
  refine Tri.of_regs fun ρ _ => ?_
  by_cases hρ : ρ = argRegs args
  · refine (Tri.pure_pre (φ := args = [N] ∧ N < 2 ^ w ∧ 1 < 2 ^ w)
        (P := fun ρ' => ⌜ρ' = ρ⌝ * $ ((5 * kBits + 10 : ℕ) : ℤ))
        fun ⟨hargs, hNw, hw1⟩ => ?_).mono_pre fun ρ' => by
      refine Assn.pure_mul_le.mpr fun h1 => Assn.pure_mul_le.mpr fun _ => Assn.pure_mul_le.mpr fun h => ?_
      rw [Assn.pure_of_holds h, one_mul, Assn.pure_of_holds h1, one_mul]
    have hr0 : ρ 0 = N := by simp [hρ, hargs, argRegs]
    have hshr := shrRepeat_tri (w := w) (prog := prog) 0 kBits ρ 1
      ((5 * kBits + 9 : ℕ) : ℤ) (by rw [hr0]; exact hNw) hw1
    let ρ1 := Function.update ρ 0 (N / 2 ^ kBits)
    have hret := Tri.ret (w := w) (p := prog) (ρ := ρ1)
      (c := ((5 * kBits + 9 : ℕ) : ℤ) - (5 * kBits + 1)) (H := 1)
      (show EvalsTo w ρ1 1 (.reg 0) (N / 2 ^ kBits) by
        have : ρ1 0 = N / 2 ^ kBits := by simp [ρ1]
        exact this ▸ EvalsTo.reg 0)
    have hseq := Tri.seq_normal
      (R := fun ρ' => ⌜ρ' = ρ1⌝ * $ (((5 * kBits + 9 : ℕ) : ℤ) - (5 * kBits + 1)) * 1)
      (Q := fun o _ => ⌜args = [N] ∧ o.value = N / 2 ^ kBits⌝)
      (h₁ := hshr.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
        rw [hr0] at hρ'
        rw [Assn.pure_of_holds ho, one_mul, Assn.pure_of_holds hρ', one_mul]
        exact Assn.le_mul_gc _)
      (h₂ := hret.conseq (fun _ => Assn.le_mul_gc _) fun o ρ' => by
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
        rw [ho]; simp only [Outcome.value, and_true]
        rw [Assn.pure_of_holds hargs, one_mul, mul_one]
        have hcred : $ (((5 * kBits + 9 : ℕ) : ℤ) - (5 * kBits + 1) - ((Expr.reg 0).size + 1)) ≤ Assn.gc :=
          Assn.credits_le_gc (by simp [Expr.size])
        simpa using hcred)
    refine hseq.conseq (fun ρ' => ?_) (fun _ _ => Assn.le_mul_gc _)
    refine Assn.pure_mul_le.mpr fun hρ' => ?_
    rw [Assn.pure_of_holds hρ', one_mul, mul_one]
    have hc1 : $ ((5 * kBits + 10 : ℕ) : ℤ) = $ 1 * $ ((5 * kBits + 9 : ℕ) : ℤ) := by
      rw [← Assn.credits_add]; congr 1; push_cast; wr_omega
    rw [hc1]
    exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _)
  · exact (Tri.pure_pre (φ := False) (P := fun _ => 1) False.elim).mono_pre fun ρ' =>
      Assn.pure_mul_le.mpr fun (h1 : ρ' = ρ) =>
        Assn.pure_mul_le.mpr fun (h2 : ρ' = argRegs args) => absurd (h1.symm.trans h2) hρ

private lemma list_le_foldr_max (xs : List ℕ) : ∀ x ∈ xs, x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)

/-- Threshold tester body using `shrPow2P` (only constants `0..6` before `2 ^ kBits ≤ N` is established).
Arguments: `[p, a, d, N, hp]`. -/
wram_def prFits3Body (shrP pairP cappedP emitTblP tblLen : ℕ) (p, a, d, N, hp) {
  q := shrP(N)
  if q == 0 {
    mem[hp] := 0
    return hp + 1
  }
  if N < p {
    mem[hp] := 0
    return hp + 1
  }
  if N < a {
    mem[hp] := 0
    return hp + 1
  }
  if N < d {
    mem[hp] := 0
    return hp + 1
  }
  ad := pairP(a, d, N)
  if N < ad {
    mem[hp] := 0
    return hp + 1
  }
  x := pairP(p, ad, N)
  if N < x {
    mem[hp] := 0
    return hp + 1
  }
  tblPtr := hp + 6
  z := emitTblP(tblPtr)
  ok := cappedP(tblPtr, N, x, tblPtr + tblLen, hp + 1)
  if ok == 0 {
    mem[hp] := 0
    return tblPtr + tblLen + 4 * N
  }
  v := mem[hp + 2]
  if N < v {
    mem[hp] := 0
  } else {
    mem[hp] := 1
  }
  return tblPtr + tblLen + 4 * N
}

set_option maxHeartbeats 1400000 in
/-- **Universal 3-parameter threshold tester factory (`partrecFits3_of_computable`):**
For ANY computable `θ₀ : ℕ × ℕ × ℕ → ℕ`, produces a computable threshold `θ ≥ θ₀`, an
`AlmostLinear` time bound `T_f`, and a deterministic `Module String` with entry `fitsEntry`
meeting `thresholdFitsSpec3 w θ 2 T_f` at every word size `w`. -/
theorem partrecFits3_of_computable {θ₀ : ℕ × ℕ × ℕ → ℕ} (hθ₀ : Computable θ₀) :
    ∃ (θ : ℕ × ℕ × ℕ → ℕ) (T_f : ℕ × ℕ × ℕ → ℕ → ℕ)
      (mod : Module String) (fitsEntry : String),
      Computable θ ∧ AlmostLinear T_f ∧
      (∀ p a d, θ₀ (p, a, d) ≤ θ (p, a, d)) ∧
      mod.NoRand ∧ mod.names.Nodup ∧ fitsEntry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx fitsEntry) (thresholdFitsSpec3 w θ 2 T_f) := by
  let decode3 : ℕ → ℕ × ℕ × ℕ := fun x =>
    let q := Nat.unpair x
    (q.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2)
  have hdec : Computable decode3 :=
    (Primrec.pair (Primrec.fst.comp Primrec.unpair)
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).to_comp
  have hf_comp : Computable (fun x => θ₀ (decode3 x)) := hθ₀.comp hdec
  obtain ⟨c, hcf⟩ := exists_code_of_computable hf_comp
  let tbl := compileCode c
  let kRaw := max 10 (max tbl.length (tbl.foldr max 0 + 1))
  let kBits := Nat.log 2 kRaw + 1
  let kPow := 2 ^ kBits
  have hkRaw_lt : kRaw < kPow := Nat.lt_pow_succ_log_self (by wr_omega) kRaw
  have hkPow_ge : 10 < kPow := lt_of_le_of_lt (le_max_left _ _) hkRaw_lt
  have htbl_len_lt : tbl.length < kPow :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hkRaw_lt
  have htbl_vals_lt : ∀ y ∈ tbl, y < kPow := fun y hy =>
    lt_of_le_of_lt (le_trans (Nat.le_succ_of_le (list_le_foldr_max tbl y hy))
      (le_trans (le_max_right _ _) (le_max_right _ _))) hkRaw_lt
  let htot : ∀ x, ∃ v, v ∈ c.eval x := fun x => ⟨θ₀ (decode3 x), by rw [hcf]; exact Part.mem_some _⟩
  let enc3 : ℕ × ℕ × ℕ → ℕ := fun t => Nat.pair t.1 (Nat.pair t.2.1 t.2.2)
  have henc3 : Computable enc3 :=
    (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to_comp
  have hdec_enc : ∀ p a d, decode3 (enc3 (p, a, d)) = (p, a, d) := by
    intro p a d; simp [decode3, enc3, Nat.unpair_pair]
  let θ : ℕ × ℕ × ℕ → ℕ := fun t =>
    max kPow (max t.1 (max t.2.1 (max t.2.2 (max (enc3 t)
      (max (θ₀ t) (codeCap c htot (enc3 t)))))))
  have hθ_comp : Computable θ := by
    have hmax {g1 g2 : ℕ × ℕ × ℕ → ℕ} (hg1 : Computable g1) (hg2 : Computable g2) :
        Computable (fun t => max (g1 t) (g2 t)) := by
      have heq : (fun t => max (g1 t) (g2 t)) = fun t => g1 t + (g2 t - g1 t) := by funext t; wr_omega
      rw [heq]; exact Primrec.nat_add.to_comp.comp hg1 (Primrec.nat_sub.to_comp.comp hg2 hg1)
    exact hmax (Computable.const kPow)
      (hmax Computable.fst
        (hmax (Computable.fst.comp Computable.snd)
          (hmax (Computable.snd.comp Computable.snd)
            (hmax henc3
              (hmax hθ₀ ((computable_codeCap c htot).comp henc3))))))
  let T_f : ℕ × ℕ × ℕ → ℕ → ℕ := fun _ N =>
    prRunCappedCost N + 5 * kBits + 6 * tbl.length + 2 * prPairCapCost + 600
  have hTf_al : AlmostLinear T_f := by
    have hle : ∀ (q : ℕ × ℕ × ℕ) (N : ℕ),
        T_f q N ≤ 1400 * (N + 1) * (Nat.log 2 (N + 2) + 1) + (5 * kBits + 6 * tbl.length + 1400) := by
      intro _ N
      unfold T_f prRunCappedCost prStepCost prUnpairCost prSqrtCost prPairCapCost
      have h1 : 1 ≤ Nat.log 2 (N + 2) + 1 := by wr_omega
      have h2 : (N + 1) * (60 * (Nat.log 2 (N + 2) + 1) + 60 + 60 + 2 * 80 + 350 + 80) ≤
          700 * (N + 1) * (Nat.log 2 (N + 2) + 1) + 700 * (N + 1) := by wr_nlinarith
      have h3 : 700 * (N + 1) ≤ 700 * (N + 1) * (Nat.log 2 (N + 2) + 1) := by wr_nlinarith
      wr_nlinarith
    exact AlmostLinear.of_le hle (AlmostLinear.linear_log 1400 (5 * kBits + 6 * tbl.length + 1400))
  let fitsMod : Module String :=
    ⟨partrecCoreMod.procs ++
      [("prFits3Shr", fun _ => shrPow2Proc kBits),
       ("prFits3Tbl", fun _ => partrecEmitConstProc tbl),
       ("prFits3", fun idx => prFits3Body (idx "prFits3Shr") (idx "prPairCap")
          (idx "prRunCapped") (idx "prFits3Tbl") tbl.length)]⟩
  refine ⟨θ, T_f, fitsMod, "prFits3", hθ_comp, hTf_al,
    fun p a d => le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))),
    ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [fitsMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl | rfl
    · exact partrecCoreMod_noRand q hq idx
    · exact shrPow2Proc_noRand _
    · exact partrecEmitConstProc_noRand _
    · unfold prFits3Body; wram_no_rand
  · simp only [fitsMod, Module.names, partrecCoreMod, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact nodup_of_check (by decide)
  · simp [fitsMod, Module.names, partrecCoreMod]
  · intro w prog idx hpl
    have hcore := partrecCoreMod_meets (w := w) (fun n b hq => hpl n b (by first | mem_step | simp [fitsMod, hq]))
    have hpair := hcore.2.1
    have hcap := hcore.2.2.2.2.2.1
    have hshr := shrPow2Proc_meets (w := w) kBits (hp := hpl "prFits3Shr" (fun _ => shrPow2Proc kBits) (by first | mem_step | simp [fitsMod]))
    have hemit := partrecEmitConstProc_meets (w := w) (hp := hpl "prFits3Tbl" (fun _ => partrecEmitConstProc tbl) (by first | mem_step | simp [fitsMod]))
    have hproc := hpl "prFits3" (fun i => prFits3Body (i "prFits3Shr") (i "prPairCap")
      (i "prRunCapped") (i "prFits3Tbl") tbl.length) (by first | mem_step | simp [fitsMod])
    sep_enter ⟨p, a, d, N, r⟩ with hspW
    have hsp_ge8 : 8 ≤ fitsSpace3 2 p a d N := by
      unfold fitsSpace3
      have h2 : 2 ≤ p + a + d + N + 2 := by wr_omega
      have : 2 ^ 3 ≤ (p + a + d + N + 2) ^ 3 := Nat.pow_le_pow_left h2 3
      wr_omega
    have hN_lt_sp : N < fitsSpace3 2 p a d N := by
      unfold fitsSpace3
      have h1 : N + 2 ≤ p + a + d + N + 2 := by wr_omega
      have h2 : (N + 2) ^ 1 ≤ (p + a + d + N + 2) ^ (2 + 1) :=
        le_trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)) (Nat.pow_le_pow_left h1 (2 + 1))
      rw [pow_one] at h2; wr_omega
    have hhp1_split : Assn.free hp (fitsSpace3 2 p a d N + r) =
        (hp ↦ 0) * Assn.free (hp + 1) (fitsSpace3 2 p a d N - 1 + r) := by
      rw [show fitsSpace3 2 p a d N + r = (fitsSpace3 2 p a d N - 1 + r) + 1 by wr_omega, Assn.free_succ]
    have hdrop1 : Assn.free (hp + 1) (fitsSpace3 2 p a d N - 1 + r) ≤
        Assn.free (hp + 1) r * Assn.gc := by
      rw [show fitsSpace3 2 p a d N - 1 + r = r + (fitsSpace3 2 p a d N - 1) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have hret0_assn : ∀ (hgt : ¬ θ (p, a, d) ≤ N),
        (hp ↦ 0) * Assn.free (hp + 1) (fitsSpace3 2 p a d N - 1 + r) ≤
          (hp ↦ (if θ (p, a, d) ≤ N then 1 else 0)) * Assn.block (hp + 1) (hp + 1 - (hp + 1)) *
          Assn.free (hp + 1) r * Assn.gc := by
      intro hgt
      rw [ite_eq_right hgt, Nat.sub_self, Assn.block_zero, mul_one]
      calc (hp ↦ 0) * Assn.free (hp + 1) (fitsSpace3 2 p a d N - 1 + r)
          ≤ (hp ↦ 0) * (Assn.free (hp + 1) r * Assn.gc) := Assn.mul_le_mul_of_le le_rfl hdrop1
        _ = (hp ↦ 0) * Assn.free (hp + 1) r * Assn.gc := by ac_rfl
    sep_step from N -- q := shrP(N)
    subst q
    sep_step with hq0 -- if q == 0
    · have hN_lt_kPow : N < kPow := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mp hq0
      have hgt : ¬ θ (p, a, d) ≤ N := by
        have : kPow ≤ θ (p, a, d) := le_max_left _ _; wr_omega
      sep_apply hhp1_split
      sep_step; sep_step
      sep_apply (hret0_assn hgt)
      sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step -- skip else (`kPow ≤ N`)
    have hkPow_le_N : kPow ≤ N := by
      by_contra hlt; exact hq0 ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos kBits)).mpr (by wr_omega))
    have hsp_big : 6 + tbl.length + 4 * N < fitsSpace3 2 p a d N := by
      unfold fitsSpace3
      have h1 : N + 2 ≤ p + a + d + N + 2 := by wr_omega
      have h3 : (N + 2) ^ (2 + 1) ≤ (p + a + d + N + 2) ^ (2 + 1) := Nat.pow_le_pow_left h1 (2 + 1)
      have hN11 : 11 ≤ N := by wr_omega
      have hcub_eq : (N + 2) ^ (2 + 1) = (N + 2) * (N + 2) * (N + 2) := by ring
      have hcub : 6 + N + 4 * N < (N + 2) ^ (2 + 1) := by rw [hcub_eq]; wr_nlinarith
      wr_omega
    have h3N : 3 * N + 10 < 2 ^ w := by wr_omega
    sep_step with hNp
    · have hgt : ¬ θ (p, a, d) ≤ N := by
        have : p ≤ θ (p, a, d) := le_trans (le_max_left _ _) (le_max_right _ _); wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step with hNa
    · have hgt : ¬ θ (p, a, d) ≤ N := by
        have : a ≤ θ (p, a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)); wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step with hNd
    · have hgt : ¬ θ (p, a, d) ≤ N := by
        have : d ≤ θ (p, a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))); wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    sep_step from (a, d, N) -- ad := pairP(a, d, N)
    subst ad
    sep_step with hNad
    · have had_gt : ¬ Nat.pair a d ≤ N := by split_ifs at hNad <;> wr_omega
      have hgt : ¬ θ (p, a, d) ≤ N := by
        have h1 : Nat.pair a d ≤ enc3 (p, a, d) := Nat.right_le_pair p (Nat.pair a d)
        have h2 : enc3 (p, a, d) ≤ θ (p, a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have had_le : Nat.pair a d ≤ N := by split_ifs at hNad <;> wr_omega
    have had_eq : (if Nat.pair a d ≤ N then Nat.pair a d else N + 1) = Nat.pair a d := ite_eq_left had_le
    sep_step from (p, Nat.pair a d, N) -- x := pairP(p, ad, N)
    subst x
    sep_step with hNx
    · have hx_gt : ¬ enc3 (p, a, d) ≤ N := by simp only [enc3]; split_ifs at hNx <;> wr_omega
      have hgt : ¬ θ (p, a, d) ≤ N := by
        have h2 : enc3 (p, a, d) ≤ θ (p, a, d) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        wr_omega
      sep_apply hhp1_split; sep_step; sep_step; sep_apply (hret0_assn hgt); sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have hx_le : enc3 (p, a, d) ≤ N := by simp only [enc3]; split_ifs at hNx <;> wr_omega
    have hx_eq : (if Nat.pair p (Nat.pair a d) ≤ N then Nat.pair p (Nat.pair a d) else N + 1) =
        enc3 (p, a, d) := ite_eq_left hx_le
    let vEnd := hp + 6 + tbl.length + 4 * N
    have hvEnd_le : vEnd ≤ hp + fitsSpace3 2 p a d N := by dsimp only [vEnd]; wr_omega
    have hsplit_all : Assn.free hp (fitsSpace3 2 p a d N + r) =
        (hp ↦ 0) * Assn.list (hp + 1) [0, 0, 0] * Assn.list (hp + 4) [0, 0] *
        Assn.free (hp + 6) tbl.length *
        Assn.list (hp + 6 + tbl.length) (List.replicate (4 * N) 0) *
        Assn.free vEnd (fitsSpace3 2 p a d N - (6 + tbl.length + 4 * N) + r) := by
      dsimp only [vEnd]
      rw [show fitsSpace3 2 p a d N + r = 6 + (tbl.length + (4 * N +
            (fitsSpace3 2 p a d N - (6 + tbl.length + 4 * N) + r))) by wr_omega,
        free_split_1_3_2, Assn.free_add', Assn.free_add]
      ac_rfl
    have hdrop_end : Assn.free vEnd (fitsSpace3 2 p a d N - (6 + tbl.length + 4 * N) + r) ≤
        Assn.free vEnd r * Assn.gc := by
      rw [show fitsSpace3 2 p a d N - (6 + tbl.length + 4 * N) + r =
            r + (fitsSpace3 2 p a d N - (6 + tbl.length + 4 * N)) by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have htbl_vals_w : ∀ y ∈ tbl, y < 2 ^ w := fun y hy =>
      lt_of_lt_of_le (htbl_vals_lt y hy) (by wr_omega)
    sep_apply hsplit_all
    sep_step -- tblPtr := hp + 6
    sep_step from () -- z := emitTblP(tblPtr)
    have htv_tbl : TableValid tbl := tableValid_compileCode c
    have htbl_gt2 : 2 < tbl.length := (codeAt_compileCode c).lt_length
    sep_step from (tbl, N, enc3 (p, a, d), List.replicate (4 * N) 0, 0, 0, 0, 0, 0) -- ok := cappedP(...)
    have hmerge_blk : ∀ (S' : List ℕ) (_hSl : S'.length = 4 * N) (m0' v0 m2' u0' u1' : ℕ),
        Assn.list (hp + 6) tbl * Assn.list (hp + 6 + tbl.length) S' *
        Assn.list (hp + 1) [m0', v0, m2'] * Assn.list (hp + 4) [u0', u1'] ≤
        Assn.block (hp + 1) (vEnd - (hp + 1)) := by
      intro S' hSl m0' v0 m2' u0' u1'
      have hre : Assn.list (hp + 6) tbl * Assn.list (hp + 6 + tbl.length) S' *
          Assn.list (hp + 1) [m0', v0, m2'] * Assn.list (hp + 4) [u0', u1'] =
          (Assn.list (hp + 1) [m0', v0, m2'] * Assn.list (hp + 4) [u0', u1']) *
          (Assn.list (hp + 6) tbl * Assn.list (hp + 6 + tbl.length) S') := by ac_rfl
      rw [hre]
      calc (Assn.list (hp + 1) [m0', v0, m2'] * Assn.list (hp + 4) [u0', u1']) *
            (Assn.list (hp + 6) tbl * Assn.list (hp + 6 + tbl.length) S')
          ≤ (Assn.block (hp + 1) 3 * Assn.block (hp + 4) 2) *
            (Assn.block (hp + 6) tbl.length * Assn.block (hp + 6 + tbl.length) (4 * N)) :=
            Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl))
              (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block hSl))
        _ = Assn.block (hp + 1) (vEnd - (hp + 1)) := by
            rw [show hp + 4 = (hp + 1) + 3 by wr_omega, ← Assn.block_add,
              ← Assn.block_add, show hp + 6 = (hp + 1) + (3 + 2) by wr_omega, ← Assn.block_add]
            congr 1; dsimp only [vEnd]; wr_omega
    sep_step with hok0 -- if ok == 0
    · have hnone : runCode tbl N (enc3 (p, a, d)) = Option.none := by
        rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨h1, _⟩ | ⟨_, h⟩
        · wr_omega
        · exact h
      have hcap_gt : N < codeCap c htot (enc3 (p, a, d)) := by
        by_contra hge
        have hsome := runCode_of_ge_codeCap hcf (show codeCap c htot (enc3 (p, a, d)) ≤ N by wr_omega)
        rw [hsome] at hnone; simp at hnone
      have hgt : ¬ θ (p, a, d) ≤ N := by
        have hle : codeCap c htot (enc3 (p, a, d)) ≤ θ (p, a, d) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        wr_omega
      sep_step; sep_step
      sep_apply (hmerge_blk S' (by assumption) m0' v m2' u0' u1')
      sep_apply hdrop_end
      have h0 : (hp ↦ 0) = (hp ↦ (if θ (p, a, d) ≤ N then 1 else 0)) := by rw [ite_eq_right hgt]
      sep_apply h0
      sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    sep_step
    have hsome : runCode tbl N (enc3 (p, a, d)) = some v := by
      rcases (by assumption : (ok = 1 ∧ _) ∨ (ok = 0 ∧ _)) with ⟨_, h⟩ | ⟨h0, _⟩
      · exact h
      · wr_omega
    have hv_eq : v = θ₀ (p, a, d) := by
      have hsnd := runCode_sound hsome
      rw [hcf, hdec_enc] at hsnd; exact Part.mem_some_iff.mp hsnd
    have hcap_le : codeCap c htot (enc3 (p, a, d)) ≤ N := by
      by_contra hlt
      have hnone := runCode_of_lt_codeCap htot (show N < codeCap c htot (enc3 (p, a, d)) by wr_omega)
      rw [hnone] at hsome; simp at hsome
    sep_step -- v := mem[hp + 2]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at *
    sep_step with hNv -- if N < v
    · have hgt : ¬ θ (p, a, d) ≤ N := by
        have hle : θ₀ (p, a, d) ≤ θ (p, a, d) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        wr_omega
      sep_step
      sep_apply (hmerge_blk S' (by assumption) m0' v m2' u0' u1')
      sep_apply hdrop_end
      have h0 : (hp ↦ 0) = (hp ↦ (if θ (p, a, d) ≤ N then 1 else 0)) := by rw [ite_eq_right hgt]
      sep_apply h0
      sep_step
      · dsimp only [T_f]; push_cast; wr_omega
    · have hle_θ : θ (p, a, d) ≤ N := by dsimp only [θ]; wr_omega
      sep_step
      sep_apply (hmerge_blk S' (by assumption) m0' v m2' u0' u1')
      sep_apply hdrop_end
      have h1 : (hp ↦ 1) = (hp ↦ (if θ (p, a, d) ≤ N then 1 else 0)) := by rw [ite_eq_left hle_θ]
      sep_apply h1
      sep_step
      · dsimp only [T_f]; push_cast; wr_omega

/-- Runtime evaluator body for a compiled 1-arg code `tbl`: writes `f x` at `hp`.
Arguments: `[x, hp]`. -/
wram_def prEval1Body (emitTblP dblP tblLen : ℕ) (x, hp) {
  z := emitTblP(hp + 1)
  vEnd := dblP(hp + 1, x, hp + 1 + tblLen)
  mem[hp] := mem[hp + 1 + tblLen]
  return vEnd
}

/-- Specification of a runtime evaluator for `f : ℕ → ℕ`: given `[x, hp]`, writes `f x` at `hp`. -/
def partrecEval1Spec (w : ℕ) (f T_f : ℕ → ℕ) : Spec (ℕ × ℕ) where
  pre := fun (x, r) args => ⨆ hp : ℕ,
    ⌜args = [x, hp] ∧ hp + T_f x + r < 2 ^ w⌝ *
    Assn.free hp (T_f x + r) * $ (T_f x : ℤ)
  post := fun (x, r) args v => ⨆ hp : ℕ,
    ⌜args = [x, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_f x⌝ *
    (hp ↦ f x) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

private lemma computable_nat_log2 : Computable (fun n : ℕ => Nat.log 2 n) := by
  have hlt_pr : Primrec (fun p : ℕ × ℕ => decide (p.1 < 2 ^ (p.2 + 1))) := by
    have h1 : Primrec (fun p : ℕ × ℕ => p.1 + 1 - 2 ^ (p.2 + 1)) :=
      Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    have hpred : PrimrecPred (fun p : ℕ × ℕ => p.1 + 1 - 2 ^ (p.2 + 1) = 0) :=
      Primrec.eq.comp h1 (Primrec.const 0)
    exact (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun p => by
      by_cases h : p.1 < 2 ^ (p.2 + 1)
      · simp [h, show p.1 + 1 - 2 ^ (p.2 + 1) = 0 by wr_omega]
      · simp [h, show p.1 + 1 - 2 ^ (p.2 + 1) ≠ 0 by wr_omega]
  have hrf : Partrec (fun n : ℕ => Nat.rfind fun k => Part.some (decide (n < 2 ^ (k + 1)))) :=
    Partrec.rfind hlt_pr.to_comp
  refine hrf.of_eq fun n => ?_
  show Nat.rfind (fun k => Part.some (decide (n < 2 ^ (k + 1)))) = Part.some (Nat.log 2 n)
  rw [Part.eq_some_iff]
  refine (@Nat.mem_rfind (fun k => Part.some (decide (n < 2 ^ (k + 1)))) (Nat.log 2 n)).mpr ?_
  refine ⟨Part.mem_some_iff.mpr (decide_eq_true (Nat.lt_pow_succ_log_self (by wr_omega) n)).symm,
    fun {m} hm => Part.mem_some_iff.mpr (decide_eq_false (by
      have : m + 1 ≤ Nat.log 2 n := by wr_omega
      have h1 : 2 ^ (m + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by wr_omega) this
      have h2 : 2 ^ Nat.log 2 n ≤ n := by
        by_cases hn0 : n = 0
        · subst hn0; simp at hm
        · exact Nat.pow_log_le_self 2 hn0
      wr_omega)).symm⟩

set_option maxHeartbeats 1200000 in
/-- **Universal 1-argument runtime evaluator (`partrecEval1_of_computable`):**
For ANY `Computable f : ℕ → ℕ`, produces a computable budget `T_f` and a deterministic
`Module String` with entry `entry` meeting `partrecEval1Spec w f T_f` at every word size `w`. -/
theorem partrecEval1_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (T_f : ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_f ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (partrecEval1Spec w f T_f) := by
  obtain ⟨c, hcf⟩ := exists_code_of_computable hf
  let tbl := compileCode c
  let htot : ∀ x, ∃ v, v ∈ c.eval x := fun x => ⟨f x, by rw [hcf]; exact Part.mem_some _⟩
  let K : ℕ → ℕ := codeCap c htot
  let T_f : ℕ → ℕ := fun x =>
    max (tbl.foldr max 0 + 1)
      (max (6 * K x + 20)
        (1 + tbl.length + prDoublingSpace (K x) + prDoublingCost (K x) + 6 * tbl.length + 200))
  have hK_comp : Computable K := computable_codeCap c htot
  have hTf_comp : Computable T_f := by
    have hmax {g1 g2 : ℕ → ℕ} (hg1 : Computable g1) (hg2 : Computable g2) :
        Computable (fun x => max (g1 x) (g2 x)) := by
      have heq : (fun x => max (g1 x) (g2 x)) = fun x => g1 x + (g2 x - g1 x) := by funext x; wr_omega
      rw [heq]; exact Primrec.nat_add.to_comp.comp hg1 (Primrec.nat_sub.to_comp.comp hg2 hg1)
    have hadd {g1 g2 : ℕ → ℕ} (hg1 : Computable g1) (hg2 : Computable g2) :
        Computable (fun x => g1 x + g2 x) := Primrec.nat_add.to_comp.comp hg1 hg2
    have hmul {g1 g2 : ℕ → ℕ} (hg1 : Computable g1) (hg2 : Computable g2) :
        Computable (fun x => g1 x * g2 x) := Primrec.nat_mul.to_comp.comp hg1 hg2
    have hsp : Computable (fun x => prDoublingSpace (K x)) :=
      hadd (Computable.const 6) (hmul (Computable.const 8) hK_comp)
    have h2K : Computable (fun x => 2 * K x) := hmul (Computable.const 2) hK_comp
    have hlog2K : Computable (fun x => Nat.log 2 (2 * K x + 2)) :=
      computable_nat_log2.comp (hadd h2K (Computable.const 2))
    have hstep : Computable (fun x => prStepCost (2 * K x)) := by
      unfold prStepCost prUnpairCost prSqrtCost prPairCapCost
      exact hadd (hadd (hadd (hadd (hmul (Computable.const 60) (hadd hlog2K (Computable.const 1)))
        (Computable.const 60)) (Computable.const 60)) (Computable.const (2 * 80))) (Computable.const 350)
    have hcapC : Computable (fun x => prRunCappedCost (2 * K x)) := by
      unfold prRunCappedCost
      exact hadd (hmul (hadd h2K (Computable.const 1)) (hadd hstep (Computable.const 80))) (Computable.const 120)
    have hcost : Computable (fun x => prDoublingCost (K x)) := by
      unfold prDoublingCost
      exact hadd (hmul (hadd hlog2K (Computable.const 2)) (hadd hcapC (Computable.const 60))) (Computable.const 120)
    exact hmax (Computable.const _)
      (hmax (hadd (hmul (Computable.const 6) hK_comp) (Computable.const 20))
        (hadd (hadd (hadd (hadd (Computable.const (1 + tbl.length)) hsp) hcost)
          (Computable.const (6 * tbl.length))) (Computable.const 200)))
  let evalMod : Module String :=
    ⟨partrecCoreMod.procs ++
      [("prEval1Tbl", fun _ => partrecEmitConstProc tbl),
       ("prEval1", fun idx => prEval1Body (idx "prEval1Tbl") (idx "prRunDoubling") tbl.length)]⟩
  refine ⟨T_f, evalMod, "prEval1", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [evalMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact partrecCoreMod_noRand q hq idx
    · exact partrecEmitConstProc_noRand _
    · unfold prEval1Body; wram_no_rand
  · simp only [evalMod, Module.names, partrecCoreMod, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact nodup_of_check (by decide)
  · simp [evalMod, Module.names, partrecCoreMod]
  · intro w prog idx hpl
    have hcore := partrecCoreMod_meets (w := w) (fun n b hq => hpl n b (by first | mem_step | simp [evalMod, hq]))
    have hdbl := hcore.2.2.2.2.2.2 c hcf
    have hemit := partrecEmitConstProc_meets (w := w) (hp := hpl "prEval1Tbl" (fun _ => partrecEmitConstProc tbl) (by first | mem_step | simp [evalMod]))
    have hproc := hpl "prEval1" (fun i => prEval1Body (i "prEval1Tbl") (i "prRunDoubling") tbl.length) (by first | mem_step | simp [evalMod])
    sep_enter ⟨x, r⟩ with hhpW
    have hTf_vals : ∀ y ∈ tbl, y < 2 ^ w := fun y hy => by
      have h1 := list_le_foldr_max tbl y hy
      have h2 : tbl.foldr max 0 + 1 ≤ T_f x := le_max_left _ _
      wr_omega
    have hTf_K : 6 * K x + 10 < 2 ^ w := by
      have : 6 * K x + 20 ≤ T_f x := le_trans (le_max_left _ _) (le_max_right _ _)
      wr_omega
    have hTf_sp : 1 + tbl.length + prDoublingSpace (K x) + prDoublingCost (K x) + 6 * tbl.length + 200 ≤ T_f x :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    let remExtra := T_f x - (1 + tbl.length + prDoublingSpace (K x))
    have hsplit : Assn.free hp (T_f x + r) =
        (hp ↦ 0) * Assn.free (hp + 1) tbl.length *
        Assn.free (hp + 1 + tbl.length) (prDoublingSpace (K x) + (remExtra + r)) := by
      dsimp only [remExtra]
      rw [show T_f x + r = (tbl.length + (prDoublingSpace (K x) +
            (T_f x - (1 + tbl.length + prDoublingSpace (K x)) + r))) + 1 by wr_omega,
        Assn.free_succ, Assn.free_add', mul_assoc]
    sep_apply hsplit
    sep_step from () -- z := emitTblP(hp + 1)
    -- table end address fits in a word
    have htbl_end : hp + 1 + (compileCode c).length < 2 ^ w := by
      change hp + 1 + tbl.length < 2 ^ w; wr_omega
    sep_step from (x, remExtra + r) -- vEnd := dblP(hp + 1, x, hp + 1 + tblLen)
    · sep_step -- mem[hp] := mem[hp + 1 + tblLen]
      have hdrop : Assn.free vEnd (remExtra + r) ≤ Assn.free vEnd r * Assn.gc := by
        rw [show remExtra + r = r + remExtra by wr_omega, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
      have hmerge : Assn.list (hp + 1) tbl * (hp + 1 + tbl.length ↦ f x) *
          Assn.block (hp + 1 + tbl.length + 1) (vEnd - (hp + 1 + tbl.length + 1)) ≤
          Assn.block (hp + 1) (vEnd - (hp + 1)) := by
        have h1 : Assn.list (hp + 1) tbl ≤ Assn.block (hp + 1) tbl.length := Assn.list_le_block rfl
        have h2 : (hp + 1 + tbl.length ↦ f x) ≤ Assn.block (hp + 1 + tbl.length) 1 := by
          simpa [Assn.list_cons, Assn.list_nil, mul_one] using
            Assn.list_le_block (a := hp + 1 + tbl.length) (l := [f x]) rfl
        calc Assn.list (hp + 1) tbl * (hp + 1 + tbl.length ↦ f x) *
              Assn.block (hp + 1 + tbl.length + 1) (vEnd - (hp + 1 + tbl.length + 1))
            ≤ Assn.block (hp + 1) tbl.length * Assn.block (hp + 1 + tbl.length) 1 *
              Assn.block (hp + 1 + tbl.length + 1) (vEnd - (hp + 1 + tbl.length + 1)) :=
              Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) le_rfl
          _ = Assn.block (hp + 1) (vEnd - (hp + 1)) := by
              rw [← Assn.block_add, show hp + 1 + tbl.length + 1 = hp + 1 + (tbl.length + 1) by wr_omega,
                ← Assn.block_add]; congr 1; wr_omega
      sep_apply hmerge
      sep_apply hdrop
      sep_step -- return vEnd
      all_goals (dsimp only [K, remExtra] at *; push_cast; wr_omega)
    · dsimp only [K, remExtra] at *; wr_omega

/-- Specification of a runtime evaluator for `f : ℕ × ℕ → ℕ`: given `[a, b, hp]`, writes `f (a, b)` at `hp`. -/
def partrecEval2Spec (w : ℕ) (f T_f : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, r) args => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + T_f (a, b) + r < 2 ^ w⌝ *
    Assn.free hp (T_f (a, b) + r) * $ (T_f (a, b) : ℤ)
  post := fun (a, b, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, b, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_f (a, b)⌝ *
    (hp ↦ f (a, b)) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

wram_def prEval2Body (eval1P : ℕ) (a, b, hp) {
  if a < b {
    x := b * b + a
  } else {
    x := a * a + a + b
  }
  vEnd := eval1P(x, hp)
  return vEnd
}

private lemma string_prefix_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro s1 s2 h
  have h1 : (pfx ++ s1).toList = (pfx ++ s2).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  have h2 := List.append_cancel_left h1
  exact String.ext_iff.mpr h2

set_option maxHeartbeats 800000 in
/-- **Universal 2-argument runtime evaluator (`partrecEval2_of_computable`):**
For ANY `Computable f : ℕ × ℕ → ℕ`, produces a computable budget `T_f` and a deterministic
`Module String` with entry `entry` meeting `partrecEval2Spec w f T_f` at every word size `w`. -/
theorem partrecEval2_of_computable {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    ∃ (T_f : ℕ × ℕ → ℕ) (mod : Module String) (entry : String),
      Computable T_f ∧
      mod.NoRand ∧ mod.names.Nodup ∧ entry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (partrecEval2Spec w f T_f) := by
  have hf1 : Computable (fun x : ℕ => f (Nat.unpair x)) := hf.comp Primrec.unpair.to_comp
  obtain ⟨T1, mod1, ent1, hT1_comp, hnr1, hnd1, hmem1, hmeets1⟩ := partrecEval1_of_computable hf1
  let T_f : ℕ × ℕ → ℕ := fun p => T1 (Nat.pair p.1 p.2) + Nat.pair p.1 p.2 + 100
  have hTf_comp : Computable T_f :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hT1_comp.comp Primrec₂.natPair.to_comp) Primrec₂.natPair.to_comp)
      (Computable.const 100)
  let mod1R : Module String := renameModule ("e1_" ++ ·) mod1
  let mod2 : Module String :=
    ⟨mod1R.procs ++ [("prEval2", fun idx => prEval2Body (idx ("e1_" ++ ent1)))]⟩
  have hnd1R : mod1R.names.Nodup := renameModule_names_nodup (string_prefix_inj "e1_") hnd1
  have hnotmem : "prEval2" ∉ mod1R.names := by
    intro hm
    rw [renameModule_names] at hm
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    have hlist := congrArg String.toList hs
    simp [String.toList_append] at hlist
  refine ⟨T_f, mod2, "prEval2", hTf_comp, ?_, ?_, ?_, ?_⟩
  · intro q hq idx
    simp only [mod2, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact renameModule_noRand ("e1_" ++ ·) hnr1 q hq idx
    · unfold prEval2Body; wram_no_rand
  · have hnames : mod2.names = mod1R.names ++ ["prEval2"] := by
      simp [mod2, Module.names, List.map_append]
    rw [hnames, List.nodup_append]
    exact ⟨hnd1R, List.nodup_singleton _, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hnotmem hx⟩
  · simp [mod2, Module.names]
  · intro w prog idx hpl
    have hpl1R : mod1R.Placed prog idx := fun n b hq => hpl n b (List.mem_append_left _ hq)
    have he1 := hmeets1 w prog (idx ∘ ("e1_" ++ ·)) (placed_of_renameModule hpl1R)
    have hproc := hpl "prEval2" (fun i => prEval2Body (i ("e1_" ++ ent1))) (by simp [mod2])
    sep_enter ⟨a, b, r⟩ with hhpW
    have hpair_lt : Nat.pair a b < 2 ^ w := by dsimp only [T_f] at hhpW; wr_omega
    let remExtra := Nat.pair a b + 100
    have hsp_split : Assn.free hp (T_f (a, b) + r) =
        Assn.free hp (T1 (Nat.pair a b) + (remExtra + r)) := by
      congr 1; dsimp only [T_f, remExtra]; wr_omega
    have hdrop : ∀ v : ℕ, Assn.free v (remExtra + r) ≤ Assn.free v r * Assn.gc := fun v => by
      rw [show remExtra + r = r + remExtra by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
    have hw1 : 1 < 2 ^ w := by dsimp only [T_f] at hhpW; wr_omega
    sep_step with hab -- if a < b
    · have hp_eq : Nat.pair a b = b * b + a := by simp [Nat.pair, hab]
      have hbb_lt : b * b < 2 ^ w := by wr_omega
      sep_step -- x := b * b + a
      subst x
      rw [← hp_eq]
      sep_apply hsp_split
      sep_step from (Nat.pair a b, remExtra + r) -- vEnd := eval1P(x, hp)
      · rw [Nat.unpair_pair]
        sep_apply (hdrop vEnd)
        sep_step -- return vEnd
        all_goals (dsimp only [T_f, remExtra] at *; push_cast; wr_omega)
      · dsimp only [T_f, remExtra] at *; wr_omega
    · have hp_eq : Nat.pair a b = a * a + a + b := by simp [Nat.pair, hab]
      have haa_lt : a * a < 2 ^ w := by wr_omega
      have haaa_lt : a * a + a < 2 ^ w := by wr_omega
      sep_step -- x := a * a + a + b
      subst x
      rw [← hp_eq]
      sep_apply hsp_split
      sep_step from (Nat.pair a b, remExtra + r) -- vEnd := eval1P(x, hp)
      · rw [Nat.unpair_pair]
        sep_apply (hdrop vEnd)
        sep_step -- return vEnd
        all_goals (dsimp only [T_f, remExtra] at *; push_cast; wr_omega)
      · dsimp only [T_f, remExtra] at *; wr_omega

end

end MinorDecomp
