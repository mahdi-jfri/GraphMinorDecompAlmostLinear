module

public import MinorDecomp.Dyn.TypicalSeq
public import WordRAM.Std.Array
public import WordRAM.Sep.Layouts
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM typical-sequence and odometer primitives (`[BK96, §3]`)

This file implements and verifies on the deterministic word RAM the sequence primitives used by
the Bodlaender–Kloks treewidth automaton evaluator and the closure automaton evaluator:

* **Mixed-radix odometer (`odoNext`)**: increments an array `arr[0 .. n - 1]` with per-coordinate
  bounds `0 ≤ arr[i] < bounds[i]` in lexicographic order without ever forming the exponential
  product `∏ bounds[i]` in a word; cost `O(n + 1)`.
* **Extension dominance (`extLe`)**: decides `ExtLe a b` via a 2D DP over a flat scratch array of
  size `la * lb`; cost `O(la * lb + 1)`.
* **Extrema scans (`firstMin`, `lastMin`, `firstMax`, `lastMax`)**: linear scans returning the
  first/last index of the minimum/maximum of a nonempty array; cost `O(n + 1)`.
* **Canonical typical sequence (`typLeft`, `typRight`, `typSeq`)**: computes `typicalSeq a`
  in `O(n² + 1)` steps using iterative reduction and `WordRAM.Std.reverse`/`copySlice`.
* **Typical-sum membership (`simSumPath`, `inTypSums`)**: decides `u ∈ typicalSums s t bound`
  using `odoNext` over monotone step vectors in `{0, 1, 2}^{ls + lt - 2}` and `typSeq`;
  cost `O(3^{ls + lt} * (ls + lt)² + 1)` with all words bounded by `O(ls + lt + bound + max(s, t))`.

All procedures are collected into `typSeqMod : Module String` (linked with `WordRAM.Std.arrayMod`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Dyn

/-! ## Section 1: Mixed-radix odometer (`odoNext`) -/

section Odometer

/-- Mixed-radix integer value of a digit list `xs` under per-digit bases `bs` (most significant
digit first). -/
def odoVal : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, b :: bs => x * bs.prod + odoVal xs bs

/-- Valid digit tuple `xs` with respect to positive bases `bs`. -/
def OdoValid (xs bs : List ℕ) : Prop :=
  ∃ hlen : xs.length = bs.length, ∀ i (hi : i < xs.length), xs[i]'hi < bs[i]'(hlen ▸ hi)

lemma odoProd_pos {bs : List ℕ} (hbs : ∀ b ∈ bs, 0 < b) : 0 < bs.prod := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (hbs b List.mem_cons_self) (ih fun x hx => hbs x (List.mem_cons_of_mem _ hx))

lemma odoVal_lt_prod {xs bs : List ℕ} (hv : OdoValid xs bs) : odoVal xs bs < bs.prod := by
  rcases hv with ⟨hlen, hlt⟩
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [odoVal]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hx : x < b := hlt 0 (by simp)
      have hlen' : xs.length = bs.length := by simpa using hlen
      have hsub : odoVal xs bs < bs.prod :=
        ih hlen' (fun i hi => by
          have := hlt (i + 1) (by simp; wr_omega)
          exact this)
      simp only [odoVal, List.prod_cons]
      have h1 : (x + 1) * bs.prod ≤ b * bs.prod := Nat.mul_le_mul_right bs.prod hx
      rw [Nat.add_mul, Nat.one_mul] at h1
      wr_omega

lemma odoVal_injective {xs ys bs : List ℕ} (hx : OdoValid xs bs) (hy : OdoValid ys bs)
    (heq : odoVal xs bs = odoVal ys bs) : xs = ys := by
  induction xs generalizing ys bs with
  | nil =>
    rcases hx with ⟨hlx, _⟩
    rcases hy with ⟨hly, _⟩
    cases bs with
    | nil => cases ys <;> simp at hly ⊢
    | cons _ _ => simp at hlx
  | cons x xs ih =>
    rcases hx with ⟨hlx, hbx⟩
    rcases hy with ⟨hly, hby⟩
    cases bs with
    | nil => simp at hlx
    | cons b bs =>
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        have hlx' : xs.length = bs.length := by simpa using hlx
        have hly' : ys.length = bs.length := by simpa using hly
        have hbx' : ∀ i (hi : i < xs.length), xs[i]'hi < bs[i]'(hlx' ▸ hi) := fun i hi => by
          have := hbx (i + 1) (by simp; wr_omega); exact this
        have hby' : ∀ i (hi : i < ys.length), ys[i]'hi < bs[i]'(hly' ▸ hi) := fun i hi => by
          have := hby (i + 1) (by simp; wr_omega); exact this
        have hrx : odoVal xs bs < bs.prod := odoVal_lt_prod ⟨hlx', hbx'⟩
        have hry : odoVal ys bs < bs.prod := odoVal_lt_prod ⟨hly', hby'⟩
        have hbp : 0 < bs.prod := by wr_omega
        simp only [odoVal] at heq
        have hxy : x = y := by
          have hdiv1 : (x * bs.prod + odoVal xs bs) / bs.prod = x := by
            rw [Nat.mul_comm, Nat.mul_add_div hbp, Nat.div_eq_of_lt hrx, Nat.add_zero]
          have hdiv2 : (y * bs.prod + odoVal ys bs) / bs.prod = y := by
            rw [Nat.mul_comm, Nat.mul_add_div hbp, Nat.div_eq_of_lt hry, Nat.add_zero]
          rw [← hdiv1, heq, hdiv2]
        subst hxy
        have htail : odoVal xs bs = odoVal ys bs := by wr_omega
        congr 1
        exact ih ⟨hlx', hbx'⟩ ⟨hly', hby'⟩ htail

/-- Inverse of `odoVal`: decode a natural number `v` into mixed-radix digits under bases `bs`. -/
def odoDecode : ℕ → List ℕ → List ℕ
  | _, [] => []
  | v, _ :: bs => (v / bs.prod) :: odoDecode (v % bs.prod) bs

lemma odoDecode_valid {bs : List ℕ} (hbs : ∀ b ∈ bs, 0 < b) {v : ℕ} (hv : v < bs.prod) :
    OdoValid (odoDecode v bs) bs := by
  induction bs generalizing v with
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons b bs ih =>
    have hb : 0 < b := hbs b List.mem_cons_self
    have hprod : 0 < bs.prod := odoProd_pos fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    simp only [List.prod_cons] at hv
    have hq : v / bs.prod < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : v % bs.prod < bs.prod := Nat.mod_lt v hprod
    have hsub := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hr
    refine ⟨congrArg (· + 1) hsub.1, fun i hi => ?_⟩
    cases i with
    | zero => exact hq
    | succ i' => exact hsub.2 i' (by simpa [odoDecode] using hi)

lemma odoVal_odoDecode {bs : List ℕ} (hbs : ∀ b ∈ bs, 0 < b) {v : ℕ} (hv : v < bs.prod) :
    odoVal (odoDecode v bs) bs = v := by
  induction bs generalizing v with
  | nil => simp [odoDecode, odoVal] at hv ⊢; wr_omega
  | cons b bs ih =>
    have hprod : 0 < bs.prod := odoProd_pos fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hlt : v % bs.prod < bs.prod := Nat.mod_lt v hprod
    simp only [odoDecode, odoVal, ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hlt]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod v bs.prod

/-- Pure step function of `odoNext`: increments `xs` in place from index `i` downward. -/
def odoStepFrom (xs bs : List ℕ) : ℕ → Bool × List ℕ
  | 0 => (false, xs)
  | i + 1 =>
    if xs.getD i 0 + 1 < bs.getD i 0 then
      (true, xs.set i (xs.getD i 0 + 1))
    else
      odoStepFrom (xs.set i 0) bs i

/-- Pure model of `odoNext`. -/
def odoNextModel (xs bs : List ℕ) : Bool × List ℕ :=
  odoStepFrom xs bs xs.length

lemma odoVal_append {xs₁ xs₂ bs₁ bs₂ : List ℕ} (h1 : xs₁.length = bs₁.length) :
    odoVal (xs₁ ++ xs₂) (bs₁ ++ bs₂) = odoVal xs₁ bs₁ * bs₂.prod + odoVal xs₂ bs₂ := by
  induction xs₁ generalizing bs₁ with
  | nil =>
    cases bs₁ with
    | nil => simp [odoVal]
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases bs₁ with
    | nil => simp at h1
    | cons b bs =>
      simp only [List.cons_append, odoVal, List.prod_append, ih (by simpa using h1)]
      ring

lemma odoVal_replicate_zero (bs : List ℕ) : odoVal (List.replicate bs.length 0) bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, odoVal, Nat.zero_mul, zero_add, ih]

lemma odoVal_set_inc {xs bs : List ℕ} {i : ℕ} (hlen : xs.length = bs.length) (hi : i < xs.length)
    (hdrop : xs.drop (i + 1) = List.replicate (xs.length - (i + 1)) 0) :
    odoVal (xs.set i (xs[i]'hi + 1)) bs = odoVal xs bs + (bs.drop (i + 1)).prod := by
  have hbi : i < bs.length := hlen ▸ hi
  have hxs : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
  have hset : xs.set i (xs[i]'hi + 1) = xs.take i ++ [xs[i]'hi + 1] ++ xs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hi, List.append_assoc, List.singleton_append]
  have hbs : bs = bs.take i ++ [bs[i]'hbi] ++ bs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
  have hlt1 : (xs.take i).length = (bs.take i).length := by simp only [List.length_take, hlen]
  have hlt2 : (xs.take i ++ [xs[i]'hi]).length = (bs.take i ++ [bs[i]'hbi]).length := by
    simp only [List.length_append, List.length_take, List.length_singleton, hlen]
  have hlt3 : (xs.take i ++ [xs[i]'hi + 1]).length = (bs.take i ++ [bs[i]'hbi]).length := by
    simp only [List.length_append, List.length_take, List.length_singleton, hlen]
  conv_lhs => rw [hset, hbs]
  conv_rhs => arg 1; rw [hxs, hbs]
  rw [odoVal_append hlt3, odoVal_append hlt2, odoVal_append hlt1, odoVal_append hlt1]
  simp only [odoVal, List.prod_nil, List.prod_singleton]
  ring

lemma odoStepFrom_spec {xs bs : List ℕ} (hv : OdoValid xs bs) :
    ∀ i ≤ xs.length,
      (∀ j (hj : j < xs.length), i ≤ j → xs[j]'hj = 0) →
      let r := odoStepFrom xs bs i
      OdoValid r.2 bs ∧
      (r.1 = true → odoVal r.2 bs = odoVal xs bs + (bs.drop i).prod) ∧
      (r.1 = false → r.2 = List.replicate xs.length 0 ∧
        odoVal xs bs + (bs.drop i).prod = bs.prod) := by
  intro i
  induction i generalizing xs with
  | zero =>
    intro _ hzero
    simp only [odoStepFrom]
    have hrep : xs = List.replicate xs.length 0 := by
      apply List.ext_getElem (by simp)
      intro j hj _; simp [hzero j hj (Nat.zero_le j)]
    refine ⟨hv, (fun h => by cases h), fun _ => ⟨hrep, ?_⟩⟩
    rw [hrep, hv.1, odoVal_replicate_zero, List.drop_zero, zero_add]
  | succ i ih =>
    intro hi hzero
    simp only [odoStepFrom]
    have hi_lt : i < xs.length := by wr_omega
    have hbi_lt : i < bs.length := hv.1 ▸ hi_lt
    rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hbi_lt]
    by_cases hlt : xs[i]'hi_lt + 1 < bs[i]'hbi_lt
    · simp only [hlt, ↓reduceIte]
      have hvalid : OdoValid (xs.set i (xs[i]'hi_lt + 1)) bs := by
        refine ⟨by simp [hv.1], fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simpa using hlt
        · rw [List.getElem_set_ne (Ne.symm hji)]; exact hv.2 j (by simpa using hj)
      have hdrop : xs.drop (i + 1) = List.replicate (xs.length - (i + 1)) 0 := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.getElem_drop, List.getElem_replicate]
        exact hzero (i + 1 + j) (by simp at hj; wr_omega) (by wr_omega)
      refine ⟨hvalid, fun _ => odoVal_set_inc hv.1 hi_lt hdrop, fun h => by cases h⟩
    · simp only [hlt, ↓reduceIte]
      have hmax : xs[i]'hi_lt + 1 = bs[i]'hbi_lt := by
        have := hv.2 i hi_lt; wr_omega
      have hvalid' : OdoValid (xs.set i 0) bs := by
        refine ⟨by simp [hv.1], fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [List.getElem_set_self]; have := hv.2 j hi_lt; wr_omega
        · rw [List.getElem_set_ne (Ne.symm hji)]; exact hv.2 j (by simpa using hj)
      have hzero' : ∀ j (hj : j < (xs.set i 0).length), i ≤ j → (xs.set i 0)[j]'hj = 0 := by
        intro j hj hji_le
        by_cases hji : j = i
        · subst hji; simp
        · rw [List.getElem_set_ne (Ne.symm hji)]
          exact hzero j (by simpa using hj) (by wr_omega)
      have hih := ih hvalid' (by simp; wr_omega) hzero'
      have hdrop_prod : (bs.drop i).prod = bs[i]'hbi_lt * (bs.drop (i + 1)).prod := by
        rw [List.drop_eq_getElem_cons hbi_lt, List.prod_cons]
      have hval_rel : odoVal (xs.set i 0) bs + (bs.drop i).prod =
          odoVal xs bs + (bs.drop (i + 1)).prod := by
        have hxs : xs = xs.take i ++ [xs[i]'hi_lt] ++ xs.drop (i + 1) := by
          rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
        have hset : xs.set i 0 = xs.take i ++ [0] ++ xs.drop (i + 1) := by
          rw [List.set_eq_take_append_cons_drop, if_pos hi_lt, List.append_assoc, List.singleton_append]
        have hbs : bs = bs.take i ++ [bs[i]'hbi_lt] ++ bs.drop (i + 1) := by
          rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
        have hlt1 : (xs.take i).length = (bs.take i).length := by simp only [List.length_take, hv.1]
        have hlt2 : (xs.take i ++ [xs[i]'hi_lt]).length = (bs.take i ++ [bs[i]'hbi_lt]).length := by
          simp only [List.length_append, List.length_take, List.length_singleton, hv.1]
        have hlt3 : (xs.take i ++ [0]).length = (bs.take i ++ [bs[i]'hbi_lt]).length := by
          simp only [List.length_append, List.length_take, List.length_singleton, hv.1]
        conv_lhs => arg 1; rw [hset, hbs]
        conv_rhs => arg 1; rw [hxs, hbs]
        rw [odoVal_append hlt3, odoVal_append hlt2, odoVal_append hlt1, odoVal_append hlt1, hdrop_prod]
        simp only [odoVal, List.prod_nil, List.prod_singleton, Nat.zero_mul, Nat.add_zero]
        have h1 : (xs[i]'hi_lt + 1) * (bs.drop (i + 1)).prod = bs[i]'hbi_lt * (bs.drop (i + 1)).prod :=
          congrArg (· * _) hmax
        rw [Nat.add_mul, Nat.one_mul] at h1
        wr_linarith
      refine ⟨hih.1, fun ht => by rw [hih.2.1 ht, hval_rel], fun hf => ?_⟩
      obtain ⟨hrep, hprod⟩ := hih.2.2 hf
      exact ⟨by simpa using hrep, by rw [← hval_rel, hprod]⟩

theorem odoNextModel_spec {xs bs : List ℕ} (hv : OdoValid xs bs) :
    let r := odoNextModel xs bs
    OdoValid r.2 bs ∧
    (r.1 = true ↔ odoVal xs bs + 1 < bs.prod) ∧
    (r.1 = true → odoVal r.2 bs = odoVal xs bs + 1) ∧
    (r.1 = false → r.2 = List.replicate xs.length 0 ∧ odoVal xs bs + 1 = bs.prod) := by
  have h := odoStepFrom_spec hv xs.length le_rfl (fun _ h1 h2 => by wr_omega)
  have hdrop : (bs.drop xs.length).prod = 1 := by
    rw [hv.1, List.drop_length, List.prod_nil]
  rw [hdrop] at h
  dsimp only [odoNextModel]
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  cases hr : (odoStepFrom xs bs xs.length).1 with
  | true =>
    simp only [true_iff]
    have := odoVal_lt_prod h.1
    rw [h.2.1 hr] at this
    exact this
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_lt]
    have := (h.2.2 hr).2
    wr_omega

/-- Word-RAM mixed-radix odometer increment: increments `arr[0..n-1]` under `bounds[0..n-1]`,
returning `1` if a next tuple exists or `0` on wrap-around to all zeros. -/
wram_def odoNext (arr, bounds, n) {
  i := n
  while i {
    i := i - 1
    v := mem[arr + i] + 1
    if v < mem[bounds + i] {
      mem[arr + i] := v
      return 1
    } else {
      mem[arr + i] := 0
    }
  }
  return 0
}

/-- Specification of `odoNext`. -/
def odoNextSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, bs) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ OdoValid xs bs ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list b bs
  post := fun (xs, bs) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ r = if (odoNextModel xs bs).1 then 1 else 0⌝ *
      Assn.list a (odoNextModel xs bs).2 * Assn.list b bs

theorem odoNext_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some odoNext) :
    Meets w p f ((odoNextSpec w).withCost fun x _ => 28 * x.1.length + 14) := by
  sep_enter ⟨xs, bs⟩
  sep_words
  sep_run
  sep_while (fun q : ℕ × List ℕ × ℕ => (⟨[a, b, xs.length, q.1, q.2.2],
      q.1 ≤ xs.length ∧ q.2.1.length = xs.length ∧
      odoStepFrom q.2.1 bs q.1 = odoNextModel xs bs ∧
      (∀ j < q.1, q.2.1.getD j 0 < bs.getD j 0),
      28 * q.1 + 6, [Assn.list a q.2.1, Assn.list b bs]⟩ : SInv))
    (fun q => q.1) from (xs.length, xs, 0) with ⟨i, cur, v⟩
  · have hi : i - 1 < cur.length := by wr_omega
    have hbi : i - 1 < bs.length := by have := h.1; wr_omega
    have hlt_cur : cur[i - 1]'hi < bs[i - 1]'hbi := by
      have := hinv_3 (i - 1) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hbi] at this
    have hbs_w : bs[i - 1]'hbi < 2 ^ w := hwords_2_1 _ (List.getElem_mem hbi)
    have hv_w : cur[i - 1]'hi + 1 < 2 ^ w := by wr_omega
    have hstep_eq : odoStepFrom cur bs i =
        if cur[i - 1]'hi + 1 < bs[i - 1]'hbi then (true, cur.set (i - 1) (cur[i - 1]'hi + 1))
        else odoStepFrom (cur.set (i - 1) 0) bs (i - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
      simp only [Nat.add_sub_cancel, odoStepFrom]
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    sep_run
    · -- Branch `v < mem[bounds + i - 1]`: returns `1` (list equality + return value)!
      have hcond' : cur[i - 1]'hi + 1 < bs[i - 1]'hbi := by wr_omega
      rw [← hinv_2, hstep_eq, if_pos hcond']
      simp [hv_1]
    · have hcond' : cur[i - 1]'hi + 1 < bs[i - 1]'hbi := by wr_omega
      rw [← hinv_2, hstep_eq, if_pos hcond']; rfl
    · -- Branch `v ≥ mem[bounds + i - 1]`: sets cell `i - 1` to `0` and continues!
      have hcond' : ¬ (cur[i - 1]'hi + 1 < bs[i - 1]'hbi) := by wr_omega
      rw [← hinv_2, hstep_eq, if_neg hcond']
    · intro j hj
      have hne : i - 1 ≠ j := by wr_omega
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_ne hne,
        ← List.getD_eq_getElem _ _ (by wr_omega)]
      exact hinv_3 j (by wr_omega)
  · -- Loop exits at `i = 0`: returns `0`!
    sep_run
    · have h0 : odoNextModel xs bs = (false, cur) := hinv_2.symm
      simp [h0]
    · have h0 : odoNextModel xs bs = (false, cur) := hinv_2.symm
      simp [h0]
  · intro j hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (h.1 ▸ hj)]
    exact h.2 j hj

end Odometer

/-! ## Section 2: `ExtLe` 2D DP (`extLeRow`, `extLe`) -/

section WramExtLe

/-- Pure 2D DP deciding `ExtLe (a.take (i + 1)) (b.take (j + 1))`. -/
def extLeDP (a b : List ℕ) : ℕ → ℕ → Bool
  | 0, 0 => decide (a.getD 0 0 ≤ b.getD 0 0)
  | 0, j + 1 => decide (a.getD 0 0 ≤ b.getD (j + 1) 0) && extLeDP a b 0 j
  | i + 1, 0 => decide (a.getD (i + 1) 0 ≤ b.getD 0 0) && extLeDP a b i 0
  | i + 1, j + 1 =>
    decide (a.getD (i + 1) 0 ≤ b.getD (j + 1) 0) &&
      (extLeDP a b i (j + 1) || extLeDP a b (i + 1) j || extLeDP a b i j)

/-- Helper: appending a copy of the last element of `l` preserves `IsExtension l`. -/
private lemma isExtension_append_last {l e : List ℕ} {x : ℕ}
    (h : IsExtension (l ++ [x]) e) : IsExtension (l ++ [x]) (e ++ [x]) := by
  induction l generalizing e with
  | nil =>
    simp only [List.nil_append] at h ⊢
    cases h with
    | cons hk hnil =>
      have he0 : _ = [] := isExtension_nil_left hnil
      subst he0
      simp only [List.append_nil]
      rw [show List.replicate _ x ++ [x] = List.replicate (_ + 1) x by rw [List.replicate_succ']]
      exact isExtension_singleton (by wr_omega)
  | cons a as ih =>
    simp only [List.cons_append] at h ⊢
    cases h with
    | cons hk hrest =>
      rw [List.append_assoc]
      exact IsExtension.cons hk (ih hrest)

/-- Helper: appending `[x]` to both `l` and `e` preserves `IsExtension`. -/
private lemma isExtension_append_singleton {l e : List ℕ} (x : ℕ) (h : IsExtension l e) :
    IsExtension (l ++ [x]) (e ++ [x]) :=
  isExtension_append h (isExtension_refl [x])

/-- Helper: split an extension of `l ++ [x]` at its final positive block of `x`s. -/
private lemma isExtension_snoc_elim {l e : List ℕ} {x : ℕ} (h : IsExtension (l ++ [x]) e) :
    ∃ (e' : List ℕ) (k : ℕ), 0 < k ∧ IsExtension l e' ∧ e = e' ++ List.replicate k x := by
  induction l generalizing e with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | @cons _ k hk _ rest hrest =>
      have h0 : rest = [] := isExtension_nil_left hrest
      subst h0
      exact ⟨[], k, hk, .nil, by simp⟩
  | cons a as ih =>
    simp only [List.cons_append] at h
    cases h with
    | @cons _ k₁ hk₁ _ rest hrest =>
      obtain ⟨e', k, hk, he', rfl⟩ := ih hrest
      exact ⟨List.replicate k₁ a ++ e', k, hk, IsExtension.cons hk₁ he', by rw [List.append_assoc]⟩

private lemma extLe_snoc_append_right {a b : List ℕ} {x y : ℕ}
    (h : ExtLe a (b ++ [y])) (hle : x ≤ y) : ExtLe (a ++ [x]) (b ++ [y]) := by
  obtain ⟨a', b', ha', hb', hlen, hpw⟩ := h
  refine ⟨a' ++ [x], b' ++ [y], isExtension_append_singleton x ha', isExtension_append_last hb',
    by simp [hlen], fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  by_cases htl : t < a'.length
  · rw [List.getElem_append_left htl, List.getElem_append_left (by wr_omega)]
    exact hpw t htl
  · have ht_eq : t = a'.length := by wr_omega
    subst ht_eq
    rw [List.getElem_append_right le_rfl, List.getElem_append_right (by wr_omega)]
    simp [hlen, hle]

private lemma extLe_snoc_append_left {a b : List ℕ} {x y : ℕ}
    (h : ExtLe (a ++ [x]) b) (hle : x ≤ y) : ExtLe (a ++ [x]) (b ++ [y]) := by
  obtain ⟨a', b', ha', hb', hlen, hpw⟩ := h
  refine ⟨a' ++ [x], b' ++ [y], isExtension_append_last ha', isExtension_append_singleton y hb',
    by simp [hlen], fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  by_cases htl : t < a'.length
  · rw [List.getElem_append_left htl, List.getElem_append_left (by wr_omega)]
    exact hpw t htl
  · have ht_eq : t = a'.length := by wr_omega
    subst ht_eq
    rw [List.getElem_append_right le_rfl, List.getElem_append_right (by wr_omega)]
    simp [hlen, hle]

private lemma extLe_snoc_append_both {a b : List ℕ} {x y : ℕ}
    (h : ExtLe a b) (hle : x ≤ y) : ExtLe (a ++ [x]) (b ++ [y]) := by
  obtain ⟨a', b', ha', hb', hlen, hpw⟩ := h
  refine ⟨a' ++ [x], b' ++ [y], isExtension_append_singleton x ha', isExtension_append_singleton y hb',
    by simp [hlen], fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  by_cases htl : t < a'.length
  · rw [List.getElem_append_left htl, List.getElem_append_left (by wr_omega)]
    exact hpw t htl
  · have ht_eq : t = a'.length := by wr_omega
    subst ht_eq
    rw [List.getElem_append_right le_rfl, List.getElem_append_right (by wr_omega)]
    simp [hlen, hle]

/-- Exact characterization: `extLeDP a b i j = true ↔ ExtLe (a.take (i + 1)) (b.take (j + 1))`. -/
theorem extLeDP_iff_extLe (a b : List ℕ) :
    ∀ {i j : ℕ}, i < a.length → j < b.length →
      (extLeDP a b i j = true ↔ ExtLe (a.take (i + 1)) (b.take (j + 1))) := by
  suffices h : ∀ n i j, i + j = n → i < a.length → j < b.length →
      (extLeDP a b i j = true ↔ ExtLe (a.take (i + 1)) (b.take (j + 1))) from
    fun {i j} hi hj => h (i + j) i j rfl hi hj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hsum hi hj
    have ha_take : a.take (i + 1) = a.take i ++ [a.getD i 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl
    have hb_take : b.take (j + 1) = b.take j ++ [b.getD j 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]; rfl
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [extLeDP, decide_eq_true_eq]
        rw [ha_take, hb_take, List.take_zero, List.take_zero, List.nil_append, List.nil_append]
        constructor
        · intro hle
          exact ⟨[a.getD 0 0], [b.getD 0 0], isExtension_refl _, isExtension_refl _, rfl,
            fun t ht => by
              have ht0 : t = 0 := by simp at ht; wr_omega
              subst ht0; exact hle⟩
        · intro hext
          obtain ⟨a', b', ha', hb', hlen, hpw⟩ := hext
          obtain ⟨e₁, k₁, hk₁, h1nil, rfl⟩ := isExtension_snoc_elim (l := []) ha'
          obtain ⟨e₂, k₂, hk₂, h2nil, rfl⟩ := isExtension_snoc_elim (l := []) hb'
          have he1 : e₁ = [] := isExtension_nil_left h1nil
          have he2 : e₂ = [] := isExtension_nil_left h2nil
          subst he1 he2
          simpa using hpw 0 (by simp [hk₁])
      | succ j' =>
        simp only [extLeDP, Bool.and_eq_true, decide_eq_true_eq]
        rw [ih (0 + j') (by wr_omega) 0 j' rfl hi (by wr_omega)]
        constructor
        · rintro ⟨hle, hprev⟩
          rw [ha_take, List.take_zero, List.nil_append] at hprev ⊢
          rw [hb_take]
          exact extLe_snoc_append_left (a := []) hprev hle
        · intro hcur
          rw [ha_take, hb_take] at hcur
          obtain ⟨a', b', ha', hb', hlen, hpw⟩ := hcur
          obtain ⟨e₁, k₁, hk₁, h1nil, rfl⟩ := isExtension_snoc_elim (l := []) ha'
          obtain ⟨e₂, k₂, hk₂, h2ext, rfl⟩ := isExtension_snoc_elim hb'
          have he1 : e₁ = [] := isExtension_nil_left h1nil
          subst he1
          simp only [List.nil_append, List.length_replicate, List.length_append] at hlen
          have he2_pos : 0 < e₂.length := by
            by_contra h0
            have hnil : e₂ = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
            have htb : b.take (j' + 1) = [] := isExtension_nil_right (hnil ▸ h2ext)
            have hlen_tb := congrArg List.length htb
            simp only [List.length_take, List.length_nil, Nat.min_eq_left (by wr_omega : j' + 1 ≤ b.length)] at hlen_tb
            wr_omega
          have hle : a.getD 0 0 ≤ b.getD (j' + 1) 0 := by
            have h1 := hpw (e₂.length + k₂ - 1) (by simp [hlen]; wr_omega)
            simp only [List.nil_append, List.getElem_replicate,
              List.getElem_append_right (by wr_omega : e₂.length ≤ e₂.length + k₂ - 1)] at h1
            exact h1
          refine ⟨hle, List.replicate e₂.length (a.getD 0 0), e₂, ?_, h2ext, by simp, fun t ht => ?_⟩
          · rw [ha_take, List.take_zero, List.nil_append]
            exact isExtension_singleton he2_pos
          · have ht2 : t < e₂.length := by simpa using ht
            have h1 := hpw t (by simp; wr_omega)
            simp only [List.nil_append, List.getElem_replicate,
              List.getElem_append_left ht2] at h1
            simpa using h1
    | succ i' =>
      cases j with
      | zero =>
        simp only [extLeDP, Bool.and_eq_true, decide_eq_true_eq]
        rw [ih (i' + 0) (by wr_omega) i' 0 rfl (by wr_omega) hj]
        constructor
        · rintro ⟨hle, hprev⟩
          rw [hb_take, List.take_zero, List.nil_append] at hprev ⊢
          rw [ha_take]
          exact extLe_snoc_append_right (b := []) hprev hle
        · intro hcur
          rw [ha_take, hb_take] at hcur
          obtain ⟨a', b', ha', hb', hlen, hpw⟩ := hcur
          obtain ⟨e₁, k₁, hk₁, h1ext, rfl⟩ := isExtension_snoc_elim ha'
          obtain ⟨e₂, k₂, hk₂, h2nil, rfl⟩ := isExtension_snoc_elim (l := []) hb'
          have he2 : e₂ = [] := isExtension_nil_left h2nil
          subst he2
          simp only [List.nil_append, List.length_replicate, List.length_append] at hlen
          have he1_pos : 0 < e₁.length := by
            by_contra h0
            have hnil : e₁ = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
            have hta : a.take (i' + 1) = [] := isExtension_nil_right (hnil ▸ h1ext)
            have hlen_ta := congrArg List.length hta
            simp only [List.length_take, List.length_nil, Nat.min_eq_left (by wr_omega : i' + 1 ≤ a.length)] at hlen_ta
            wr_omega
          have hle : a.getD (i' + 1) 0 ≤ b.getD 0 0 := by
            have h1 := hpw (e₁.length + k₁ - 1) (by simp [hlen]; wr_omega)
            simp only [List.nil_append, List.getElem_replicate,
              List.getElem_append_right (by wr_omega : e₁.length ≤ e₁.length + k₁ - 1)] at h1
            exact h1
          refine ⟨hle, e₁, List.replicate e₁.length (b.getD 0 0), h1ext, ?_, by simp, fun t ht => ?_⟩
          · rw [hb_take, List.take_zero, List.nil_append]
            exact isExtension_singleton he1_pos
          · have h1 := hpw t (by simp; wr_omega)
            simp only [List.nil_append, List.getElem_replicate,
              List.getElem_append_left ht] at h1
            simpa using h1
      | succ j' =>
        simp only [extLeDP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        rw [ih (i' + (j' + 1)) (by wr_omega) i' (j' + 1) rfl (by wr_omega) hj,
            ih ((i' + 1) + j') (by wr_omega) (i' + 1) j' rfl hi (by wr_omega),
            ih (i' + j') (by wr_omega) i' j' rfl (by wr_omega) (by wr_omega)]
        constructor
        · rintro ⟨hle, (hup | hleft) | hdiag⟩
          · rw [ha_take, hb_take]; rw [hb_take] at hup
            exact extLe_snoc_append_right hup hle
          · rw [ha_take, hb_take]; rw [ha_take] at hleft
            exact extLe_snoc_append_left hleft hle
          · rw [ha_take, hb_take]
            exact extLe_snoc_append_both hdiag hle
        · intro hcur
          rw [ha_take, hb_take] at hcur
          obtain ⟨a', b', ha', hb', hlen, hpw⟩ := hcur
          obtain ⟨e₁, k₁, hk₁, h1ext, rfl⟩ := isExtension_snoc_elim ha'
          obtain ⟨e₂, k₂, hk₂, h2ext, rfl⟩ := isExtension_snoc_elim hb'
          simp only [List.length_append, List.length_replicate] at hlen
          have hle : a.getD (i' + 1) 0 ≤ b.getD (j' + 1) 0 := by
            have := hpw (e₁.length + k₁ - 1) (by simp; wr_omega)
            rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega),
              List.getElem_replicate, List.getElem_replicate] at this
            exact this
          refine ⟨hle, ?_⟩
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · left; left
            refine ⟨e₁, e₂ ++ List.replicate (k₂ - k₁) (b.getD (j' + 1) 0), h1ext, ?_,
              by simp; wr_omega, fun t ht => ?_⟩
            · rw [hb_take]
              exact isExtension_append h2ext (isExtension_singleton (show 0 < k₂ - k₁ by wr_omega))
            · have h1 := hpw t (by simp; wr_omega)
              rw [List.getElem_append_left ht] at h1
              by_cases ht2 : t < e₂.length
              · rw [List.getElem_append_left ht2] at h1 ⊢; exact h1
              · rw [List.getElem_append_right (by wr_omega), List.getElem_replicate] at h1 ⊢; exact h1
          · right
            refine ⟨e₁, e₂, h1ext, h2ext, by wr_omega, fun t ht => ?_⟩
            have h1 := hpw t (by simp; wr_omega)
            rwa [List.getElem_append_left ht, List.getElem_append_left (by wr_omega)] at h1
          · left; right
            refine ⟨e₁ ++ List.replicate (k₁ - k₂) (a.getD (i' + 1) 0), e₂, ?_, h2ext,
              by simp; wr_omega, fun t ht => ?_⟩
            · rw [ha_take]
              exact isExtension_append h1ext (isExtension_singleton (show 0 < k₁ - k₂ by wr_omega))
            · have ht_len : t < e₁.length + (k₁ - k₂) := by simpa using ht
              have h1 := hpw t (by simp; wr_omega)
              rw [List.getElem_append_left (by wr_omega : t < e₂.length)] at h1
              by_cases ht1 : t < e₁.length
              · rw [List.getElem_append_left ht1] at h1 ⊢; exact h1
              · rw [List.getElem_append_right (by wr_omega), List.getElem_replicate] at h1 ⊢; exact h1

/-- Pure flat DP table for `extLe` after filling the first `r` rows (`0 ≤ r ≤ a.length`)
and the first `c` entries of row `r` (`0 ≤ c ≤ b.length`). -/
def extLeTable (a b dp0 : List ℕ) (r c : ℕ) : List ℕ :=
  (List.range dp0.length).map fun idx =>
    let i := idx / b.length
    let j := idx % b.length
    if i < r ∨ (i = r ∧ j < c) then
      if extLeDP a b i j then 1 else 0
    else dp0.getD idx 0

lemma extLeTable_length (a b dp0 : List ℕ) (r c : ℕ) :
    (extLeTable a b dp0 r c).length = dp0.length := by
  simp [extLeTable]

lemma extLeTable_zero (a b dp0 : List ℕ) (hb : 0 < b.length) :
    extLeTable a b dp0 0 0 = dp0 := by
  apply List.ext_getElem (extLeTable_length _ _ _ _ _)
  intro idx hidx _
  simp only [extLeTable, List.getElem_map, List.getElem_range, Nat.not_lt_zero, false_or,
    and_false, ↓reduceIte, List.getD_eq_getElem _ _ (by simpa [extLeTable_length] using hidx)]

lemma extLeTable_getElem_filled {a b dp0 : List ℕ} {r c i j : ℕ}
    (hlen : dp0.length = a.length * b.length) (hi : i < a.length) (hj : j < b.length)
    (hfill : i < r ∨ (i = r ∧ j < c)) :
    (extLeTable a b dp0 r c)[i * b.length + j]'(by
      rw [extLeTable_length, hlen]
      have h1 : (i + 1) * b.length ≤ a.length * b.length := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega) =
      if extLeDP a b i j then 1 else 0 := by
  have hb : 0 < b.length := by wr_omega
  have hdiv : (i * b.length + j) / b.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * b.length + j) % b.length = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [extLeTable, List.getElem_map, List.getElem_range, hdiv, hmod, hfill, ↓reduceIte]

lemma extLeTable_row_end (a b dp0 : List ℕ) (r : ℕ) (hb : 0 < b.length) :
    extLeTable a b dp0 r b.length = extLeTable a b dp0 (r + 1) 0 := by
  apply List.ext_getElem (by simp [extLeTable_length])
  intro idx hidx _
  simp only [extLeTable, List.getElem_map, List.getElem_range]
  have hm : idx % b.length < b.length := Nat.mod_lt idx hb
  have hiff : (idx / b.length < r ∨ (idx / b.length = r ∧ idx % b.length < b.length)) ↔
      (idx / b.length < r + 1 ∨ (idx / b.length = r + 1 ∧ idx % b.length < 0)) := by
    wr_omega
  simp only [hiff]

lemma extLeTable_set_step {a b dp0 : List ℕ} {r j : ℕ}
    (hlen : dp0.length = a.length * b.length) (hr : r < a.length) (hj : j < b.length) :
    (extLeTable a b dp0 r j).set (r * b.length + j) (if extLeDP a b r j then 1 else 0) =
      extLeTable a b dp0 r (j + 1) := by
  have hb : 0 < b.length := by wr_omega
  have hpos : r * b.length + j < dp0.length := by
    rw [hlen]
    have h1 : (r + 1) * b.length ≤ a.length * b.length := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  apply List.ext_getElem (by simp [extLeTable_length])
  intro idx hidx _
  have hidx_dp : idx < dp0.length := by simpa [extLeTable_length] using hidx
  by_cases hEq : idx = r * b.length + j
  · subst hEq
    rw [List.getElem_set_self]
    exact (extLeTable_getElem_filled hlen hr hj (Or.inr ⟨rfl, by wr_omega⟩)).symm
  · rw [List.getElem_set_ne (Ne.symm hEq)]
    simp only [extLeTable, List.getElem_map, List.getElem_range]
    have hneq_pair : ¬ (idx / b.length = r ∧ idx % b.length = j) := by
      rintro ⟨hd, hm⟩
      have hdiv := Nat.div_add_mod idx b.length
      rw [hd, hm, Nat.mul_comm] at hdiv
      exact hEq hdiv.symm
    have hiff : (idx / b.length < r ∨ (idx / b.length = r ∧ idx % b.length < j)) ↔
        (idx / b.length < r ∨ (idx / b.length = r ∧ idx % b.length < j + 1)) := by
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by wr_omega⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by wr_omega⟩
    simp only [hiff]

/-- Inner row fill of `extLe`: fills row `i` (`0 ≤ i < la`) of `dp[0 .. la * lb - 1]`. -/
wram_def extLeRow (a, b, lb, dp, i) {
  ai := mem[a + i]
  rowOff := i * lb
  for j in 0 .. lb {
    ok := 0
    if mem[b + j] < ai {
      ok := 0
    } else {
      if i == 0 {
        if j == 0 {
          ok := 1
        } else {
          ok := mem[dp + (j - 1)]
        }
      } else {
        if j == 0 {
          ok := mem[dp + (rowOff - lb)]
        } else {
          u := mem[dp + ((rowOff - lb) + j)]
          l := mem[dp + (rowOff + j - 1)]
          d := mem[dp + ((rowOff - lb) + j - 1)]
          if u ||| l ||| d {
            ok := 1
          }
        }
      }
    }
    mem[dp + (rowOff + j)] := ok
  }
  return 0
}

def extLeRowSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (a, b, dp0, i) args => ⨆ (pa : ℕ) (pb : ℕ) (pdp : ℕ),
    ⌜args = [pa, pb, b.length, pdp, i] ∧
      dp0.length = a.length * b.length ∧ i < a.length ∧ 0 < b.length ∧
      1 < 2 ^ w⌝ *
      Assn.list pa a * Assn.list pb b * Assn.list pdp (extLeTable a b dp0 i 0)
  post := fun (a, b, dp0, i) args r => ⨆ (pa : ℕ) (pb : ℕ) (pdp : ℕ),
    ⌜args = [pa, pb, b.length, pdp, i] ∧ r = 0⌝ *
      Assn.list pa a * Assn.list pb b * Assn.list pdp (extLeTable a b dp0 (i + 1) 0)

theorem extLeRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some extLeRow) :
    Meets w p f ((extLeRowSpec w).withCost fun x _ => 95 * x.2.1.length + 30) := by
  sep_enter ⟨a, b, dp0, i⟩
  sep_words
  have hmul_le : (i + 1) * b.length ≤ dp0.length := by
    rw [h]; exact Nat.mul_le_mul_right _ h_1
  have hrow_lt : i * b.length < dp0.length := by
    rw [Nat.add_mul, Nat.one_mul] at hmul_le; wr_omega
  have hdp_len : (extLeTable a b dp0 i 0).length = dp0.length := extLeTable_length ..
  have hdp_ne : extLeTable a b dp0 i 0 ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hpdp_end : pdp + dp0.length ≤ 2 ^ w := by
    rw [← hdp_len]
    exact (by assumption : extLeTable a b dp0 i 0 ≠ [] → _) hdp_ne
  have hrow_w : i * b.length < 2 ^ w := by wr_omega
  sep_run
  sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[pa, pb, b.length, pdp, i, a[i]'h_1, i * b.length, j, t.1, t.2.1, t.2.2.1, t.2.2.2],
        j ≤ b.length, 80 * (b.length - j) + 2,
        [Assn.list pa a, Assn.list pb b, Assn.list pdp (extLeTable a b dp0 i j)]⟩)
    with ⟨ok0, u0, l0, d0⟩
  · -- Single cell `(i, j)`:
    have hdp_j : (extLeTable a b dp0 i j).length = dp0.length := extLeTable_length ..
    have hj_pos : i * b.length + j < dp0.length := by
      rw [Nat.add_mul, Nat.one_mul] at hmul_le; wr_omega
    have hstep_val : ∀ ok : ℕ,
        ok = (if extLeDP a b i j then 1 else 0) →
        (extLeTable a b dp0 i j).set (i * b.length + j) ok = extLeTable a b dp0 i (j + 1) := by
      rintro _ rfl; exact extLeTable_set_step h h_1 hhi
    sep_run
    · -- `b[j] < a[i]`: `extLeDP a b i j = false`, `ok = 0`!
      refine hstep_val 0 ?_
      have hnot : ¬ (a.getD i 0 ≤ b.getD j 0) := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      have hff : extLeDP a b i j = false := by
        cases i <;> cases j <;> simp only [extLeDP, decide_eq_false hnot, Bool.false_and]
      simp [hff]
    · -- `a[i] ≤ b[j]`, `i = 0`, `j = 0`: `ok = 1`!
      subst hcond_1 hcond_2
      refine hstep_val 1 ?_
      have hle : a.getD 0 0 ≤ b.getD 0 0 := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      simp only [extLeDP, hle, decide_true, ↓reduceIte]
    · -- `a[i] ≤ b[j]`, `i = 0`, `j > 0`: `ok = dp[j - 1]`!
      subst hcond_1
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
      have hg := extLeTable_getElem_filled (a := a) (b := b) (dp0 := dp0) (r := 0) (c := j' + 1)
        (i := 0) (j := j') h h_1 (by wr_omega) (Or.inr ⟨rfl, by wr_omega⟩)
      simp only [Nat.zero_mul, Nat.zero_add] at hg
      refine hstep_val _ ?_
      have hle : a.getD 0 0 ≤ b.getD (j' + 1) 0 := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      rw [hok]
      simp only [extLeDP, hle, decide_true, Bool.true_and, Nat.add_sub_cancel, hg]
    · -- `a[i] ≤ b[j]`, `i > 0`, `j = 0`: `ok = dp[(i - 1) * lb]`!
      subst hcond_2
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by wr_omega⟩
      have hg := extLeTable_getElem_filled (a := a) (b := b) (dp0 := dp0) (r := i' + 1) (c := 0)
        (i := i') (j := 0) h (by wr_omega) hhi (Or.inl (by wr_omega))
      have hsub : (i' + 1) * b.length - b.length = i' * b.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      simp only [Nat.add_zero] at hg
      refine hstep_val _ ?_
      have hle : a.getD (i' + 1) 0 ≤ b.getD 0 0 := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      rw [hok]
      simp only [extLeDP, hle, decide_true, Bool.true_and, hsub, hg]
    · -- `a[i] ≤ b[j]`, `i > 0`, `j > 0`, `u ||| l ||| d ≠ 0`: `ok = 1`!
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by wr_omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
      have hsub : (i' + 1) * b.length - b.length = i' * b.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      have hu_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i') (j := j' + 1) h (by wr_omega) hhi (Or.inl (by wr_omega))
      have hl_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i' + 1) (j := j') h h_1 (by wr_omega) (Or.inr ⟨rfl, by wr_omega⟩)
      have hd_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i') (j := j') h (by wr_omega) (by wr_omega) (Or.inl (by wr_omega))
      refine hstep_val 1 ?_
      have hle : a.getD (i' + 1) 0 ≤ b.getD (j' + 1) 0 := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      have hidx_l : (i' + 1) * b.length + (j' + 1) - 1 = (i' + 1) * b.length + j' := by wr_omega
      have hidx_d : i' * b.length + (j' + 1) - 1 = i' * b.length + j' := by wr_omega
      rw [hu, hl, hd] at hcond_3
      simp only [hsub, hidx_l, hidx_d] at hcond_3
      rw [hu_v, hl_v, hd_v] at hcond_3
      simp only [extLeDP, hle, decide_true, Bool.true_and]
      cases h1 : extLeDP a b i' (j' + 1) <;> cases h2 : extLeDP a b (i' + 1) j' <;> cases h3 : extLeDP a b i' j' <;>
        (simp only [h1, h2, h3, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hcond_3 ⊢;
          try exact absurd hcond_3 (by decide))
    · -- `a[i] ≤ b[j]`, `i > 0`, `j > 0`, `u ||| l ||| d = 0`: `ok = 0`!
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by wr_omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
      have hsub : (i' + 1) * b.length - b.length = i' * b.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      have hu_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i') (j := j' + 1) h (by wr_omega) hhi (Or.inl (by wr_omega))
      have hl_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i' + 1) (j := j') h h_1 (by wr_omega) (Or.inr ⟨rfl, by wr_omega⟩)
      have hd_v := extLeTable_getElem_filled (dp0 := dp0) (r := i' + 1) (c := j' + 1)
        (i := i') (j := j') h (by wr_omega) (by wr_omega) (Or.inl (by wr_omega))
      refine hstep_val 0 ?_
      have hle : a.getD (i' + 1) 0 ≤ b.getD (j' + 1) 0 := by
        rw [List.getD_eq_getElem _ _ h_1, List.getD_eq_getElem _ _ hhi]; wr_omega
      have hidx_l : (i' + 1) * b.length + (j' + 1) - 1 = (i' + 1) * b.length + j' := by wr_omega
      have hidx_d : i' * b.length + (j' + 1) - 1 = i' * b.length + j' := by wr_omega
      rw [hu, hl, hd] at hcond_3
      simp only [hsub, hidx_l, hidx_d] at hcond_3
      rw [hu_v, hl_v, hd_v] at hcond_3
      simp only [extLeDP, hle, decide_true, Bool.true_and]
      cases h1 : extLeDP a b i' (j' + 1) <;> cases h2 : extLeDP a b (i' + 1) j' <;> cases h3 : extLeDP a b i' j' <;>
        (simp only [h1, h2, h3, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hcond_3 ⊢;
          try exact absurd hcond_3 (by decide))
  · sep_run
    exact extLeTable_row_end a b dp0 i h_2

/-- Word-RAM decision procedure for `ExtLe a b` (handles empty and nonempty lists). -/
wram_def extLe (rowP : ℕ) (a, la, b, lb, dp) {
  if la == 0 {
    if lb == 0 { return 1 } else { return 0 }
  } else {
    if lb == 0 {
      return 0
    } else {
      for i in 0 .. la {
        _r := rowP(a, b, lb, dp, i)
      }
      return mem[dp + (la * lb - 1)]
    }
  }
}

/-- Specification of `extLe`: decides `ExtLe a b` in `O(a.length * b.length + 1)` using a
scratch block of `a.length * b.length` words. -/
def extLeSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (a, b) args => ⨆ (pa : ℕ) (pb : ℕ) (pdp : ℕ) (dp0 : List ℕ),
    ⌜args = [pa, a.length, pb, b.length, pdp] ∧ dp0.length = a.length * b.length ∧
      a.length * b.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pa a * Assn.list pb b * Assn.list pdp dp0
  post := fun (a, b) args r => ⨆ (pa : ℕ) (pb : ℕ) (pdp : ℕ),
    ⌜args = [pa, a.length, pb, b.length, pdp] ∧
      r = if @decide (ExtLe a b) (Classical.propDecidable _) then 1 else 0⌝ *
      Assn.list pa a * Assn.list pb b * Assn.block pdp (a.length * b.length)

theorem extLe_meets {w : ℕ} {p : Program} {f rowP : ℕ} {Trow : ℕ → ℕ}
    (hp : p.procs[f]? = some (extLe rowP))
    (hrow : Meets w p rowP ((extLeRowSpec w).withCost fun x _ => Trow x.2.1.length)) :
    Meets w p f ((extLeSpec w).withCost fun x _ => x.1.length * (Trow x.2.length + 24) + 36) := by
  sep_enter ⟨a, b⟩
  sep_words
  sep_step -- if la == 0
  · sep_step -- if lb == 0
    · have ha0 : a = [] := List.eq_nil_of_length_eq_zero hcond
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero hcond_1
      subst ha0 hb0
      have hdp_nil : dp0 = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst hdp_nil
      sep_run
      · simp only [List.length_nil, Nat.zero_mul, Assn.block_zero, Assn.list_nil, mul_one, one_mul]
        refine Assn.credits_le_gc ?_; wr_omega
      · simp [extLe_refl]
    · have ha0 : a = [] := List.eq_nil_of_length_eq_zero hcond
      subst ha0
      have hdp_nil : dp0 = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst hdp_nil
      sep_run
      · simp only [List.length_nil, Nat.zero_mul, Assn.block_zero, Assn.list_nil, mul_one, one_mul]
        refine Assn.credits_le_gc ?_; wr_omega
      · have hnot : ¬ ExtLe [] b := by
          rintro ⟨a', b', ha', hb', hlen, _⟩
          have ha'0 : a' = [] := isExtension_nil_left ha'
          have hb'0 : b' = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ha'0]; rfl)
          have hb0 : b = [] := isExtension_nil_right (hb'0 ▸ hb')
          rw [hb0] at hcond_1; exact hcond_1 rfl
        simp [hnot]
  · sep_step -- if lb == 0
    · have hb0 : b = [] := List.eq_nil_of_length_eq_zero hcond_1
      subst hb0
      have hdp_nil : dp0 = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst hdp_nil
      sep_run
      · simp only [List.length_nil, Nat.mul_zero, Assn.block_zero, Assn.list_nil, mul_one, one_mul]
        refine Assn.credits_le_gc ?_; wr_omega
      · have hnot : ¬ ExtLe a [] := by
          rintro ⟨a', b', ha', hb', hlen, _⟩
          have hb'0 : b' = [] := isExtension_nil_left hb'
          have ha'0 : a' = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hb'0]; rfl)
          have ha0 : a = [] := isExtension_nil_right (ha'0 ▸ ha')
          rw [ha0] at hcond; exact hcond rfl
        simp [hnot]
    · have ha_pos : 0 < a.length := Nat.pos_of_ne_zero hcond
      have hb_pos : 0 < b.length := Nat.pos_of_ne_zero hcond_1
      have hab_pos : 0 < a.length * b.length := Nat.mul_pos ha_pos hb_pos
      have hzero : extLeTable a b dp0 0 0 = dp0 := extLeTable_zero a b dp0 hb_pos
      sep_for fun i => ⟨[pa, a.length, pb, b.length, pdp, i, 0], i ≤ a.length,
          (a.length - i) * (Trow b.length + 12) + 12,
          [Assn.list pa a, Assn.list pb b, Assn.list pdp (extLeTable a b dp0 i 0)]⟩
      · have hmul : (a.length - i) * (Trow b.length + 12) =
            (Trow b.length + 12) + (a.length - (i + 1)) * (Trow b.length + 12) := by
          conv_lhs => rw [show a.length - i = 1 + (a.length - (i + 1)) by wr_omega]
          rw [Nat.add_mul, Nat.one_mul]
        sep_run
      · have hlast_idx : (a.length - 1) * b.length + (b.length - 1) = a.length * b.length - 1 := by
          have h1 : (a.length - 1) * b.length + b.length = a.length * b.length := by
            conv_rhs => rw [show a.length = (a.length - 1) + 1 by wr_omega]
            rw [Nat.add_mul, Nat.one_mul]
          wr_omega
        have hdp_len : (extLeTable a b dp0 a.length 0).length = a.length * b.length := by
          rw [extLeTable_length, h]
        have hget : (extLeTable a b dp0 a.length 0)[a.length * b.length - 1]'(by wr_omega) =
            if extLeDP a b (a.length - 1) (b.length - 1) then 1 else 0 := by
          have hg := extLeTable_getElem_filled (a := a) (b := b) (dp0 := dp0)
            (r := a.length) (c := 0) (i := a.length - 1) (j := b.length - 1)
            h (by wr_omega) (by wr_omega) (Or.inl (by wr_omega))
          simpa only [hlast_idx] using hg
        have hiff := extLeDP_iff_extLe a b (i := a.length - 1) (j := b.length - 1) (by wr_omega) (by wr_omega)
        rw [show a.length - 1 + 1 = a.length by wr_omega, show b.length - 1 + 1 = b.length by wr_omega,
          List.take_length, List.take_length] at hiff
        sep_run
        · refine le_trans (Assn.mul_le_mul_of_le (le_refl _) (Assn.list_le_block hdp_len)) ?_
          rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
        · rw [hget]
          by_cases hE : ExtLe a b
          · simp [hE, hiff.mpr hE]
          · have hf : extLeDP a b (a.length - 1) (b.length - 1) = false :=
              Bool.eq_false_iff.mpr fun ht => hE (hiff.mp ht)
            simp [hE, hf]

end WramExtLe

/-! ## Section 3: Extrema index scans (`firstMin`, `lastMin`, `firstMax`, `lastMax`) -/

section ExtremaScans

/-- First index of the minimum value in `a[0 .. n - 1]` (`n > 0`). -/
wram_def firstMin (a, n) {
  best := 0
  bestV := mem[a]
  for i in 1 .. n {
    v := mem[a + i]
    if v < bestV {
      best := i
      bestV := v
    }
  }
  return best
}

/-- Last index of the minimum value in `a[0 .. n - 1]` (`n > 0`). -/
wram_def lastMin (a, n) {
  best := 0
  bestV := mem[a]
  for i in 1 .. n {
    v := mem[a + i]
    if bestV < v {
      skip
    } else {
      best := i
      bestV := v
    }
  }
  return best
}

/-- First index of the maximum value in `a[0 .. n - 1]` (`n > 0`). -/
wram_def firstMax (a, n) {
  best := 0
  bestV := mem[a]
  for i in 1 .. n {
    v := mem[a + i]
    if bestV < v {
      best := i
      bestV := v
    }
  }
  return best
}

/-- Last index of the maximum value in `a[0 .. n - 1]` (`n > 0`). -/
wram_def lastMax (a, n) {
  best := 0
  bestV := mem[a]
  for i in 1 .. n {
    v := mem[a + i]
    if v < bestV {
      skip
    } else {
      best := i
      bestV := v
    }
  }
  return best
}

/-- Specification of `firstMin`: returns the unique index `k < n` of the first occurrence of
`seqMin (xs.take n)` in `xs.take n`. -/
def firstMinSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, n) args => ⨆ a : ℕ, ⌜args = [a, n] ∧ 0 < n ∧ n ≤ xs.length ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, n) args r => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ r < n ∧ xs.getD r 0 = seqMin (xs.take n) ∧
      (∀ j < r, seqMin (xs.take n) < xs.getD j 0) ∧
      r = (splitAtFirst (seqMin (xs.take n)) (xs.take n)).1.length⌝ * Assn.list a xs

/-- Specification of `lastMin`: returns the unique index `k < n` of the last occurrence of
`seqMin xs` in `xs`. -/
def lastMinSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 0 < xs.length ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post xs args r := ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ r < xs.length ∧ xs.getD r 0 = seqMin xs ∧
      (∀ j, r < j → j < xs.length → seqMin xs < xs.getD j 0) ∧
      xs.drop (r + 1) = (splitAtLast (seqMin xs) xs).2⌝ * Assn.list a xs

/-- Specification of `firstMax`: returns the unique index `k < n` of the first occurrence of
`seqMax (xs.take n)` in `xs.take n`. -/
def firstMaxSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, n) args => ⨆ a : ℕ, ⌜args = [a, n] ∧ 0 < n ∧ n ≤ xs.length ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, n) args r => ⨆ a : ℕ,
    ⌜args = [a, n] ∧ r < n ∧ xs.getD r 0 = seqMax (xs.take n) ∧
      (∀ j < r, xs.getD j 0 < seqMax (xs.take n)) ∧
      r = (splitAtFirst (seqMax (xs.take n)) (xs.take n)).1.length⌝ * Assn.list a xs

/-- Specification of `lastMax`: returns the unique index `k < n` of the last occurrence of
`seqMax xs` in `xs`. -/
def lastMaxSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ a : ℕ, ⌜args = [a, xs.length] ∧ 0 < xs.length ∧ 1 < 2 ^ w⌝ * Assn.list a xs
  post xs args r := ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ r < xs.length ∧ xs.getD r 0 = seqMax xs ∧
      (∀ j, r < j → j < xs.length → xs.getD j 0 < seqMax xs) ∧
      xs.drop (r + 1) = (splitAtLast (seqMax xs) xs).2⌝ * Assn.list a xs

private lemma splitAtFirst_length_eq {xs : List ℕ} {x r : ℕ} (hr : r < xs.length)
    (hget : xs.getD r 0 = x) (hpre : ∀ j < r, xs.getD j 0 ≠ x) :
    r = (splitAtFirst x xs).1.length := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons y ys ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at hget
      simp [splitAtFirst, hget]
    | succ r' =>
      have hne : y ≠ x := by simpa using hpre 0 (by wr_omega)
      simp only [splitAtFirst, hne, ↓reduceIte, List.length_cons]
      have hrec := ih (r := r') (by simp at hr; wr_omega) (by simpa using hget)
        (fun j hj => by simpa using hpre (j + 1) (by wr_omega))
      wr_omega

private lemma splitAtLast_drop_eq {xs : List ℕ} {x r : ℕ} (hr : r < xs.length)
    (hget : xs.getD r 0 = x) (hsuf : ∀ j, r < j → j < xs.length → xs.getD j 0 ≠ x) :
    xs.drop (r + 1) = (splitAtLast x xs).2 := by
  dsimp only [splitAtLast]
  have hrev_idx : xs.length - 1 - r < xs.reverse.length := by simp; wr_omega
  have hrev_get : xs.reverse.getD (xs.length - 1 - r) 0 = x := by
    rw [List.getD_eq_getElem _ _ hrev_idx, List.getElem_reverse]
    have hidx : xs.length - 1 - (xs.length - 1 - r) = r := by wr_omega
    simp only [hidx]
    rwa [← List.getD_eq_getElem _ _ hr]
  have hrev_pre : ∀ j < xs.length - 1 - r, xs.reverse.getD j 0 ≠ x := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_reverse,
      ← List.getD_eq_getElem _ _ (by wr_omega)]
    exact hsuf (xs.length - 1 - j) (by wr_omega) (by wr_omega)
  have hlen_eq : xs.length - 1 - r = (splitAtFirst x xs.reverse).1.length :=
    splitAtFirst_length_eq hrev_idx hrev_get hrev_pre
  have hmem : x ∈ xs.reverse := List.mem_reverse.mpr (by rw [← hget, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
  have hspec := splitAtFirst_spec hmem
  have htake : (splitAtFirst x xs.reverse).1 = xs.reverse.take (xs.length - 1 - r) := by
    conv_rhs => rw [hspec.1]
    rw [List.append_assoc, List.take_append_of_le_length (by wr_omega), hlen_eq, List.take_length]
  rw [htake, List.take_reverse, List.reverse_reverse, show xs.length - (xs.length - 1 - r) = r + 1 by wr_omega]

private lemma eq_seqMin_of_bounds {xs : List ℕ} {r : ℕ} (hr : r < xs.length)
    (hle : ∀ j < xs.length, xs.getD r 0 ≤ xs.getD j 0) : xs.getD r 0 = seqMin xs := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  apply le_antisymm
  · obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem (seqMin_mem hne)
    rw [← hgj, ← List.getD_eq_getElem _ _ hj]
    exact hle j hj
  · exact seqMin_le_of_mem (by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)

private lemma eq_seqMax_of_bounds {xs : List ℕ} {r : ℕ} (hr : r < xs.length)
    (hge : ∀ j < xs.length, xs.getD j 0 ≤ xs.getD r 0) : xs.getD r 0 = seqMax xs := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  apply le_antisymm
  · exact le_seqMax_of_mem (by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
  · obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem (seqMax_mem hne)
    rw [← hgj, ← List.getD_eq_getElem _ _ hj]
    exact hge j hj

theorem firstMin_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some firstMin) :
    Meets w p f ((firstMinSpec w).withCost fun x _ => 25 * x.2 + 18) := by
  sep_enter ⟨xs, n⟩
  have hn_lt : 0 < xs.length := by wr_omega
  sep_run
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
      ⟨[a, n, q.1, q.2.1, i, q.2.2],
        1 ≤ i ∧ i ≤ n ∧ q.1 < i ∧ q.2.1 = xs.getD q.1 0 ∧
        (∀ j < i, q.2.1 ≤ xs.getD j 0) ∧ (∀ j < q.1, q.2.1 < xs.getD j 0),
        16 * (n - i) + 2, [Assn.list a xs]⟩) with ⟨best, bestV, v0⟩
  · sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact le_trans (le_of_lt hcond) (hinv_4 j hji)
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]
    · intro j hj
      exact lt_of_lt_of_le hcond (hinv_4 j hj)
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_4 j hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
  · sep_run
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmin_take : (xs.take n).getD best 0 = seqMin (xs.take n) :=
        eq_seqMin_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      rwa [hget_take best hinv_2] at hmin_take
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmin_take : (xs.take n).getD best 0 = seqMin (xs.take n) :=
        eq_seqMin_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      have hmin : xs.getD best 0 = seqMin (xs.take n) := by rwa [hget_take best hinv_2] at hmin_take
      intro j hj; rw [← hmin, ← hinv_3]; exact hinv_5 j hj
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmin_take : (xs.take n).getD best 0 = seqMin (xs.take n) :=
        eq_seqMin_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      have hmin : xs.getD best 0 = seqMin (xs.take n) := by rwa [hget_take best hinv_2] at hmin_take
      exact splitAtFirst_length_eq (xs := xs.take n) (by wr_omega) hmin_take
        fun j hj => by rw [hget_take j (by wr_omega), ← hmin, ← hinv_3]; exact ne_of_gt (hinv_5 j hj)
  · intro j hj; rw [show j = 0 by wr_omega, List.getD_eq_getElem _ _ hn_lt]

theorem lastMin_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lastMin) :
    Meets w p f ((lastMinSpec w).withCost fun xs _ => 25 * xs.length + 18) := by
  sep_enter xs
  sep_run
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
      ⟨[a, xs.length, q.1, q.2.1, i, q.2.2],
        1 ≤ i ∧ i ≤ xs.length ∧ q.1 < i ∧ q.2.1 = xs.getD q.1 0 ∧
        (∀ j < i, q.2.1 ≤ xs.getD j 0) ∧ (∀ j, q.1 < j → j < i → q.2.1 < xs.getD j 0),
        16 * (xs.length - i) + 2, [Assn.list a xs]⟩) with ⟨best, bestV, v0⟩
  · sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_4 j hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]; wr_omega
    · intro j hj1 hj2
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_5 j hj1 hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]; wr_omega
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact le_trans (by wr_omega) (hinv_4 j hji)
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]
  · sep_run
    · exact eq_seqMin_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
    · have hmin : xs.getD best 0 = seqMin xs := eq_seqMin_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
      intro j hj1 hj2; rw [← hmin, ← hinv_3]; exact hinv_5 j hj1 hj2
    · have hmin : xs.getD best 0 = seqMin xs := eq_seqMin_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
      exact splitAtLast_drop_eq hinv_2 hmin fun j h1 h2 => by
        rw [← hmin, ← hinv_3]; exact ne_of_gt (hinv_5 j h1 h2)
  · intro j hj; rw [show j = 0 by wr_omega, List.getD_eq_getElem _ _ h]

theorem firstMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some firstMax) :
    Meets w p f ((firstMaxSpec w).withCost fun x _ => 25 * x.2 + 18) := by
  sep_enter ⟨xs, n⟩
  have hn_lt : 0 < xs.length := by wr_omega
  sep_run
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
      ⟨[a, n, q.1, q.2.1, i, q.2.2],
        1 ≤ i ∧ i ≤ n ∧ q.1 < i ∧ q.2.1 = xs.getD q.1 0 ∧
        (∀ j < i, xs.getD j 0 ≤ q.2.1) ∧ (∀ j < q.1, xs.getD j 0 < q.2.1),
        16 * (n - i) + 2, [Assn.list a xs]⟩) with ⟨best, bestV, v0⟩
  · sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact le_trans (hinv_4 j hji) (le_of_lt hcond)
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]
    · intro j hj
      exact lt_of_le_of_lt (hinv_4 j hj) hcond
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_4 j hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
  · sep_run
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmax_take : (xs.take n).getD best 0 = seqMax (xs.take n) :=
        eq_seqMax_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      rwa [hget_take best hinv_2] at hmax_take
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmax_take : (xs.take n).getD best 0 = seqMax (xs.take n) :=
        eq_seqMax_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      have hmax : xs.getD best 0 = seqMax (xs.take n) := by rwa [hget_take best hinv_2] at hmax_take
      intro j hj; rw [← hmax, ← hinv_3]; exact hinv_5 j hj
    · have htl : (xs.take n).length = n := by simp [h_1]
      have hget_take : ∀ j < n, (xs.take n).getD j 0 = xs.getD j 0 := fun j hj => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hmax_take : (xs.take n).getD best 0 = seqMax (xs.take n) :=
        eq_seqMax_of_bounds (by wr_omega) fun j hj => by
          rw [hget_take best hinv_2, hget_take j (by wr_omega), ← hinv_3]; exact hinv_4 j (by wr_omega)
      have hmax : xs.getD best 0 = seqMax (xs.take n) := by rwa [hget_take best hinv_2] at hmax_take
      exact splitAtFirst_length_eq (xs := xs.take n) (by wr_omega) hmax_take
        fun j hj => by rw [hget_take j (by wr_omega), ← hmax, ← hinv_3]; exact ne_of_lt (hinv_5 j hj)
  · intro j hj; rw [show j = 0 by wr_omega, List.getD_eq_getElem _ _ hn_lt]

theorem lastMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lastMax) :
    Meets w p f ((lastMaxSpec w).withCost fun xs _ => 25 * xs.length + 18) := by
  sep_enter xs
  sep_run
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
      ⟨[a, xs.length, q.1, q.2.1, i, q.2.2],
        1 ≤ i ∧ i ≤ xs.length ∧ q.1 < i ∧ q.2.1 = xs.getD q.1 0 ∧
        (∀ j < i, xs.getD j 0 ≤ q.2.1) ∧ (∀ j, q.1 < j → j < i → xs.getD j 0 < q.2.1),
        16 * (xs.length - i) + 2, [Assn.list a xs]⟩) with ⟨best, bestV, v0⟩
  · sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_4 j hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]; wr_omega
    · intro j hj1 hj2
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_5 j hj1 hji
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]; wr_omega
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact le_trans (hinv_4 j hji) (by wr_omega)
      · rw [show j = i by wr_omega, List.getD_eq_getElem _ _ hhi]
  · sep_run
    · exact eq_seqMax_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
    · have hmax : xs.getD best 0 = seqMax xs := eq_seqMax_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
      intro j hj1 hj2; rw [← hmax, ← hinv_3]; exact hinv_5 j hj1 hj2
    · have hmax : xs.getD best 0 = seqMax xs := eq_seqMax_of_bounds hinv_2 (by simpa [hinv_3] using hinv_4)
      exact splitAtLast_drop_eq hinv_2 hmax fun j h1 h2 => by
        rw [← hmax, ← hinv_3]; exact ne_of_lt (hinv_5 j h1 h2)
  · intro j hj; rw [show j = 0 by wr_omega, List.getD_eq_getElem _ _ h]

end ExtremaScans

/-! ## Section 4: Canonical typical sequence (`typLeft`, `typRight`, `typSeq`) -/

section WramTypicalSeq

/-- Unified target of `typLeft`: `mode = 0` computes `typicalLeftMin`, `mode ≠ 0` computes
`typicalLeftMax`. -/
def typLeftTarget (xs : List ℕ) (endVal mode : ℕ) : List ℕ :=
  if mode = 0 then typicalLeftMin xs endVal else typicalLeftMax xs endVal

lemma typLeftTarget_nil (endVal mode : ℕ) : typLeftTarget [] endVal mode = [endVal] := by
  unfold typLeftTarget
  split_ifs <;> simp [typicalLeftMin, typicalLeftMax]

lemma typLeftTarget_length_le (xs : List ℕ) (endVal mode : ℕ) :
    (typLeftTarget xs endVal mode).length ≤ xs.length + 1 := by
  suffices h : ∀ n (l : List ℕ) (e m : ℕ), l.length ≤ n → (typLeftTarget l e m).length ≤ l.length + 1 from
    h xs.length xs endVal mode le_rfl
  intro n
  induction n with
  | zero =>
    intro l e m hl
    have h0 : l = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    subst h0; simp [typLeftTarget_nil]
  | succ n ih =>
    intro l e m hl
    cases l with
    | nil => simp [typLeftTarget_nil]
    | cons a rest =>
      unfold typLeftTarget
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte, typicalLeftMin]
        split_ifs
        · simp
        · have hlt := splitAtFirst_fst_length_lt (seqMax_mem (List.cons_ne_nil a rest))
          have hsub := ih (splitAtFirst (seqMax (a :: rest)) (a :: rest)).1 (seqMax (a :: rest)) 1 (by wr_omega)
          simp only [typLeftTarget, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte] at hsub
          simp only [List.length_append, List.length_singleton]
          wr_omega
      · simp only [hm, ↓reduceIte, typicalLeftMax]
        split_ifs
        · simp
        · have hlt := splitAtFirst_fst_length_lt (seqMin_mem (List.cons_ne_nil a rest))
          have hsub := ih (splitAtFirst (seqMin (a :: rest)) (a :: rest)).1 (seqMin (a :: rest)) 0 (by wr_omega)
          simp only [typLeftTarget, ↓reduceIte] at hsub
          simp only [List.length_append, List.length_singleton]
          wr_omega

/-- Helper: `splitAtFirst v l` has `.1 = l.take (splitAtFirst v l).1.length`. -/
private lemma splitAtFirst_fst_eq_take {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    (splitAtFirst v l).1 = l.take (splitAtFirst v l).1.length := by
  have h := (splitAtFirst_spec hv).1
  conv_rhs => arg 2; rw [h]
  rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]

/-- Iterative Word-RAM reduction computing `typicalLeftMin (a.take len) endVal` (`mode = 0`)
or `typicalLeftMax (a.take len) endVal` (`mode = 1`) into `out`, returning its length. -/
wram_def typLeft (fMin fMax rev : ℕ) (a, len, endVal, mode, out) {
  k := 0
  while len {
    if mode == 0 {
      idx := fMax(a, len)
      v := mem[a + idx]
      if endVal < v {
        mem[out + k] := endVal
        k := k + 1
        endVal := v
        len := idx
        mode := 1
      } else {
        len := 0
      }
    } else {
      idx := fMin(a, len)
      v := mem[a + idx]
      if v < endVal {
        mem[out + k] := endVal
        k := k + 1
        endVal := v
        len := idx
        mode := 0
      } else {
        len := 0
      }
    }
  }
  mem[out + k] := endVal
  k := k + 1
  _r := rev(out, k)
  return k
}

/-- Specification of `typLeft`: writes `typLeftTarget (xs.take len) endVal mode` into the prefix
of `out` (which has length `≥ len + 1`) and returns its length `≤ len + 1`. -/
def typLeftSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, len, endVal, mode, outCap) args => ⨆ (pa : ℕ) (po : ℕ) (out0 : List ℕ),
    ⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
      len + 1 < 2 ^ w ∧ out0.length = outCap ∧ 1 < 2 ^ w⌝ *
      Assn.list pa xs * Assn.list po out0
  post := fun (xs, len, endVal, mode, outCap) args r => ⨆ (pa : ℕ) (po : ℕ),
    let res := typLeftTarget (xs.take len) endVal mode
    ⌜args = [pa, len, endVal, mode, po] ∧ r = res.length ∧ r ≤ len + 1⌝ *
      Assn.list pa xs * Assn.list po res * Assn.block (po + r) (outCap - r)

theorem typLeft_meets {w : ℕ} {p : Program} {f fMin fMax rev : ℕ} {Tscan Trev : ℕ → ℕ}
    (hp : p.procs[f]? = some (typLeft fMin fMax rev))
    (hfMin : Meets w p fMin ((firstMinSpec w).withCost fun x _ => Tscan x.2))
    (hfMax : Meets w p fMax ((firstMaxSpec w).withCost fun x _ => Tscan x.2))
    (hrev : Meets w p rev ((reverseSpec w).withCost fun xs _ => Trev xs.length))
    (hscan_mono : ∀ m n, m ≤ n → Tscan m ≤ Tscan n)
    (hrev_mono : ∀ m n, m ≤ n → Trev m ≤ Trev n) :
    Meets w p f ((typLeftSpec w).withCost fun x _ =>
      x.2.1 * (Tscan x.2.1 + 50) + Trev (x.2.1 + 1) + 45) := by
  sep_enter ⟨xs, len0, end0, mode0, outCap⟩
  sep_words
  let target := typLeftTarget (xs.take len0) end0 mode0
  have htarget_le : target.length ≤ len0 + 1 := by
    have := typLeftTarget_length_le (xs.take len0) end0 mode0
    simp only [List.length_take, Nat.min_eq_left h] at this
    exact this
  sep_run
  sep_while (fun q : ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ =>
      (⟨[pa, q.1, q.2.1, q.2.2.1, po, q.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2, 0],
        q.1 ≤ len0 ∧ q.2.2.2.1 + q.1 ≤ len0 ∧ q.2.2.2.2.1.length = outCap ∧
        typLeftTarget (xs.take q.1) q.2.1 q.2.2.1 ++ (q.2.2.2.2.1.take q.2.2.2.1).reverse = target,
        q.1 * (Tscan len0 + 50) + Trev (len0 + 1) + 30,
        [Assn.list pa xs, Assn.list po q.2.2.2.2.1]⟩ : SInv))
    (fun q => q.1) from (len0, end0, mode0, 0, out0, 0, 0) with ⟨curLen, curEnd, curMode, k, outCur, idx, v⟩
  · have hcur_pos : 0 < curLen := Nat.pos_of_ne_zero hcond
    have hcur_le : curLen ≤ xs.length := by wr_omega
    have htake_ne : xs.take curLen ≠ [] := List.ne_nil_of_length_pos (by simp [hcur_le, hcur_pos])
    have hscan_le : Tscan curLen ≤ Tscan len0 := hscan_mono curLen len0 hinv
    have hmul_step : curLen * (Tscan len0 + 50) =
        (Tscan len0 + 50) + (curLen - 1) * (Tscan len0 + 50) := by
      conv_lhs => rw [show curLen = 1 + (curLen - 1) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    have hmul_step_z : (curLen : ℤ) * ((Tscan len0 : ℤ) + 50) =
        ((Tscan len0 : ℤ) + 50) + ((curLen - 1 : ℕ) : ℤ) * ((Tscan len0 : ℤ) + 50) := by
      exact_mod_cast hmul_step
    have hscan_z : (Tscan curLen : ℤ) ≤ (Tscan len0 : ℤ) := Int.ofNat_le.mpr hscan_le
    sep_step -- if curMode == 0
    · sep_step -- idx := fMax(a, len)
      sep_step -- v := mem[a + idx]
      sep_step -- if endVal < v
      · have hv_eq : xs[idx_1]'(by wr_omega) = seqMax (xs.take curLen) := by
          rw [← List.getD_eq_getElem _ _ (by wr_omega), hidx_1]; exact h_6
        have hmul_dec_z : (idx_1 : ℤ) * ((Tscan len0 : ℤ) + 50) ≤
            ((curLen - 1 : ℕ) : ℤ) * ((Tscan len0 : ℤ) + 50) := by
          exact_mod_cast Nat.mul_le_mul_right (Tscan len0 + 50) (show idx_1 ≤ curLen - 1 by wr_omega)
        obtain ⟨a₀, rest₀, htr⟩ := List.exists_cons_of_ne_nil htake_ne
        have hstep_eq : typLeftTarget (xs.take curLen) curEnd 0 =
            typLeftTarget (xs.take idx_1) (xs[idx_1]'(by wr_omega)) 1 ++ [curEnd] := by
          simp only [typLeftTarget, ↓reduceIte, show (1 : ℕ) ≠ 0 by wr_omega, htr, typicalLeftMin]
          rw [← htr, ← hv_eq, ite_eq_right (by wr_omega)]
          have hfst : (splitAtFirst (seqMax (xs.take curLen)) (xs.take curLen)).1 = xs.take idx_1 := by
            rw [splitAtFirst_fst_eq_take (seqMax_mem htake_ne), ← hidx_1, List.take_take,
              Nat.min_eq_left (by wr_omega)]
          rw [hv_eq, hfst]
        have hset_take : ((outCur.set k curEnd).take (k + 1)).reverse = curEnd :: (outCur.take k).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), List.getElem_set_self,
            List.take_set_of_le (le_refl k)]
          simp
        sep_run
        rw [hset_take, ← List.singleton_append, ← List.append_assoc, ← hstep_eq, ← hcond_1, hinv_3]
      · have hv_eq : xs[idx_1]'(by wr_omega) = seqMax (xs.take curLen) := by
          rw [← List.getD_eq_getElem _ _ (by wr_omega), hidx_1]; exact h_6
        have hnonneg_z : (0 : ℤ) ≤ ((curLen - 1 : ℕ) : ℤ) * ((Tscan len0 : ℤ) + 50) := by positivity
        obtain ⟨a₀, rest₀, htr⟩ := List.exists_cons_of_ne_nil htake_ne
        have hstep_eq : typLeftTarget (xs.take curLen) curEnd 0 = typLeftTarget (xs.take 0) curEnd 0 := by
          simp only [typLeftTarget, ↓reduceIte, List.take_zero, typicalLeftMin, htr]
          rw [← htr, ← hv_eq, ite_eq_left (by wr_omega)]
        sep_run
        rw [hcond_1] at hinv_3 ⊢
        rwa [← hstep_eq]
    · sep_step -- idx := fMin(a, len)
      sep_step -- v := mem[a + idx]
      sep_step -- if v < endVal
      · have hv_eq : xs[idx_1]'(by wr_omega) = seqMin (xs.take curLen) := by
          rw [← List.getD_eq_getElem _ _ (by wr_omega), hidx_1]; exact h_6
        have hmul_dec_z : (idx_1 : ℤ) * ((Tscan len0 : ℤ) + 50) ≤
            ((curLen - 1 : ℕ) : ℤ) * ((Tscan len0 : ℤ) + 50) := by
          exact_mod_cast Nat.mul_le_mul_right (Tscan len0 + 50) (show idx_1 ≤ curLen - 1 by wr_omega)
        obtain ⟨a₀, rest₀, htr⟩ := List.exists_cons_of_ne_nil htake_ne
        have hstep_eq : typLeftTarget (xs.take curLen) curEnd curMode =
            typLeftTarget (xs.take idx_1) (xs[idx_1]'(by wr_omega)) 0 ++ [curEnd] := by
          simp only [typLeftTarget, hcond_1, ↓reduceIte, htr, typicalLeftMax]
          rw [← htr, ← hv_eq, ite_eq_right (by wr_omega)]
          have hfst : (splitAtFirst (seqMin (xs.take curLen)) (xs.take curLen)).1 = xs.take idx_1 := by
            rw [splitAtFirst_fst_eq_take (seqMin_mem htake_ne), ← hidx_1, List.take_take,
              Nat.min_eq_left (by wr_omega)]
          rw [hv_eq, hfst]
        have hset_take : ((outCur.set k curEnd).take (k + 1)).reverse = curEnd :: (outCur.take k).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), List.getElem_set_self,
            List.take_set_of_le (le_refl k)]
          simp
        sep_run
        rw [hset_take, ← List.singleton_append, ← List.append_assoc, ← hstep_eq, hinv_3]
      · have hv_eq : xs[idx_1]'(by wr_omega) = seqMin (xs.take curLen) := by
          rw [← List.getD_eq_getElem _ _ (by wr_omega), hidx_1]; exact h_6
        have hnonneg_z : (0 : ℤ) ≤ ((curLen - 1 : ℕ) : ℤ) * ((Tscan len0 : ℤ) + 50) := by positivity
        obtain ⟨a₀, rest₀, htr⟩ := List.exists_cons_of_ne_nil htake_ne
        have hstep_eq : typLeftTarget (xs.take curLen) curEnd curMode =
            typLeftTarget (xs.take 0) curEnd curMode := by
          simp only [typLeftTarget, hcond_1, ↓reduceIte, List.take_zero, typicalLeftMax, htr]
          rw [← htr, ← hv_eq, ite_eq_left (by wr_omega)]
        sep_run
        rwa [← hstep_eq]
  · -- Loop exit (`curLen = 0`): push `curEnd`, reverse `out[0..k]`, return `k + 1`!
    have hk_le : k ≤ len0 := by wr_omega
    have hk1_w : k + 1 < 2 ^ w := by wr_omega
    have hset_take : ((outCur.set k curEnd).take (k + 1)).reverse = target := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), List.getElem_set_self,
        List.take_set_of_le (le_refl k)]
      simp only [Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [List.take_zero, typLeftTarget_nil, List.singleton_append] at hinv_3
      exact hinv_3
    have htake_len : ((outCur.set k curEnd).take (k + 1)).length = k + 1 := by
      rw [List.length_take, List.length_set, hinv_2]; wr_omega
    have htarget_len : k + 1 = target.length := by
      rw [← hset_take, List.length_reverse, htake_len]
    have hrev_le : Trev ((outCur.set k curEnd).take (k + 1)).length ≤ Trev (len0 + 1) := by
      rw [htake_len]; exact hrev_mono (k + 1) (len0 + 1) (by wr_omega)
    sep_step
    sep_step
    have hsplit : Assn.list po (outCur.set k curEnd) =
        Assn.list po ((outCur.set k curEnd).take (k + 1)) *
        Assn.list (po + (k + 1)) ((outCur.set k curEnd).drop (k + 1)) := by
      conv_lhs => rw [← List.take_append_drop (k + 1) (outCur.set k curEnd)]
      rw [Assn.list_append, htake_len]
    sep_apply hsplit
    sep_run
    refine le_trans (Assn.mul_le_mul_of_le (le_refl _)
      (Assn.list_le_block (show ((outCur.set k curEnd).drop (k + 1)).length = outCap - (k + 1) by
        simp [hinv_2]))) ?_
    rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  · simp [target]

/-- Unified target of `typRight`: `mode = 0` computes `typicalRightMin`, `mode ≠ 0` computes
`typicalRightMax`. -/
def typRightTarget (xs : List ℕ) (endVal mode : ℕ) : List ℕ :=
  if mode = 0 then typicalRightMin endVal xs else typicalRightMax endVal xs

lemma typRightTarget_eq_rev (xs : List ℕ) (endVal mode : ℕ) :
    typRightTarget xs endVal mode = (typLeftTarget xs.reverse endVal mode).reverse := by
  unfold typRightTarget typLeftTarget typicalRightMin typicalRightMax
  split_ifs <;> rfl

/-- Word-RAM wrapper computing `typicalRightMin endVal ((a.drop start).take len)` (`mode = 0`)
or `typicalRightMax endVal ((a.drop start).take len)` (`mode = 1`) into `out`, returning its length. -/
wram_def typRight (copySlice rev typLeft : ℕ) (a, start, len, endVal, mode, tmp, out) {
  _r := copySlice(a, start, tmp, 0, len)
  _r := rev(tmp, len)
  k := typLeft(tmp, len, endVal, mode, out)
  _r := rev(out, k)
  return k
}

def typRightSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, start, len, endVal, mode, tmpCap, outCap) args =>
    ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ),
      ⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧
        start + len ≤ xs.length ∧ len ≤ tmpCap ∧ len + 1 ≤ outCap ∧
        len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list pa xs * Assn.block ptmp tmpCap * Assn.block po outCap
  post := fun (xs, start, len, endVal, mode, tmpCap, outCap) args r =>
    ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ),
      let res := typRightTarget ((xs.drop start).take len) endVal mode
      ⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧ r = res.length ∧ r ≤ len + 1⌝ *
        Assn.list pa xs * Assn.block ptmp tmpCap * Assn.list po res *
        Assn.block (po + r) (outCap - r)

private lemma typLeft_block_meets {w : ℕ} {p : Program} {f : ℕ} {Ttl : ℕ → ℕ}
    (htl : Meets w p f ((typLeftSpec w).withCost fun x _ => Ttl x.2.1)) :
    Meets w p f ({
      pre := fun (xs, len, endVal, mode, outCap) args =>
        ⨆ (pa : ℕ) (po : ℕ),
          ⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
            len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
            Assn.list pa xs * Assn.block po outCap * ($ (Ttl len))
      post := (typLeftSpec w).post
    } : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  refine htl.conseq (fun ⟨xs, len, endVal, mode, outCap⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, typLeftSpec]
  refine Assn.iSup_le_iff'.mpr fun pa => Assn.iSup_le_iff'.mpr fun po => ?_
  rw [Assn.block]
  have h1 : ⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
      len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list pa xs *
      (⨆ l : List ℕ, ⌜l.length = outCap⌝ * Assn.list po l) * ($ (Ttl len)) =
      ⨆ l : List ℕ, (⌜l.length = outCap⌝ *
        (⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
          len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list pa xs * Assn.list po l * ($ (Ttl len)))) := by
    rw [Assn.mul_iSup, Assn.iSup_mul]
    congr 1; funext l; ac_rfl
  rw [h1]
  refine Assn.iSup_le_iff'.mpr fun out0 => Assn.pure_mul_le.mpr fun hout0 => ?_
  rw [show ⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
      len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ =
      ⌜args = [pa, len, endVal, mode, po] ∧ len ≤ xs.length ∧ len + 1 ≤ outCap ∧
        len + 1 < 2 ^ w ∧ out0.length = outCap ∧ 1 < 2 ^ w⌝ by
    congr 1; exact propext (by simp [hout0])]
  simp only [Assn.iSup_mul]
  exact Assn.le_iSup_of pa (Assn.le_iSup_of po (Assn.le_iSup_of out0
    (le_trans (Assn.le_mul_gc _) (le_of_eq (by ac_rfl)))))

private def typRightSpecList (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, start, len, endVal, mode, tmpCap, outCap) args =>
    ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ) (tmp0 : List ℕ) (out0 : List ℕ),
      ⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧
        start + len ≤ xs.length ∧ len ≤ tmpCap ∧ len + 1 ≤ outCap ∧
        len + 1 < 2 ^ w ∧ 1 < 2 ^ w ∧ tmp0.length = tmpCap ∧ out0.length = outCap⌝ *
        Assn.list pa xs * Assn.list ptmp tmp0 * Assn.list po out0
  post := (typRightSpec w).post

private theorem typRight_meets_list {w : ℕ} {p : Program} {f copySliceP revP typLeftP : ℕ}
    {Tcs Trev Ttl : ℕ → ℕ}
    (hp : p.procs[f]? = some (typRight copySliceP revP typLeftP))
    (hcs : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => Tcs x.2.2.2.2))
    (hrev : Meets w p revP ((reverseSpec w).withCost fun xs _ => Trev xs.length))
    (htl : Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => Ttl x.2.1))
    (hrev_mono : ∀ m n, m ≤ n → Trev m ≤ Trev n) :
    Meets w p f ((typRightSpecList w).withCost fun x _ =>
      Tcs x.2.2.1 + Trev x.2.2.1 + Ttl x.2.2.1 + Trev (x.2.2.1 + 1) + 40) := by
  sep_enter ⟨xs, start, len, endVal, mode, tmpCap, outCap⟩
  have hslice_len : ((xs.drop start).take len).length = len := by simp; wr_omega
  have htmp_split : Assn.list ptmp tmp0 =
      Assn.list ptmp (tmp0.take len) * Assn.list (ptmp + len) (tmp0.drop len) := by
    conv_lhs => rw [← List.take_append_drop len tmp0]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
  sep_apply htmp_split
  sep_step -- copySlice(a, start, tmp, 0, len)
  have htmp_eq : (tmp0.take len).take 0 ++ ((xs.drop start).take len ++ (tmp0.take len).drop (0 + len)) =
      (xs.drop start).take len := by
    simp [List.drop_eq_nil_of_le (show (tmp0.take len).length ≤ len by simp)]
  sep_apply (show Assn.list ptmp ((tmp0.take len).take 0 ++ ((xs.drop start).take len ++ (tmp0.take len).drop (0 + len))) =
      Assn.list ptmp ((xs.drop start).take len) by rw [htmp_eq])
  sep_step -- rev(tmp, len)
  sep_step -- k := typLeft(tmp, len, endVal, mode, out)
  have hleft_len : (typLeftTarget (((xs.drop start).take len).reverse.take len) endVal mode).length ≤ len + 1 := by
    have := typLeftTarget_length_le (((xs.drop start).take len).reverse.take len) endVal mode
    simp only [List.length_take, List.length_reverse, hslice_len, Nat.min_self] at this
    exact this
  have htake_rev : (((xs.drop start).take len).reverse).take len = ((xs.drop start).take len).reverse :=
    List.take_of_length_le (by simp [hslice_len])
  have hrev_le : Trev (typLeftTarget (((xs.drop start).take len).reverse.take len) endVal mode).length ≤
      Trev (len + 1) := hrev_mono _ _ hleft_len
  have hres_eq : (typLeftTarget (((xs.drop start).take len).reverse.take len) endVal mode).reverse =
      typRightTarget ((xs.drop start).take len) endVal mode := by
    rw [htake_rev, ← typRightTarget_eq_rev]
  have htmp_bl : Assn.list ptmp ((xs.drop start).take len).reverse *
      Assn.list (ptmp + len) (tmp0.drop len) ≤ Assn.block ptmp tmpCap := by
    rw [show ptmp + len = ptmp + ((xs.drop start).take len).reverse.length by simp [hslice_len],
      ← Assn.list_append]
    exact Assn.list_le_block (by simp [hslice_len]; wr_omega)
  sep_step -- _r := rev(out, k)
  sep_apply (show Assn.list po (typLeftTarget (((xs.drop start).take len).reverse.take len) endVal mode).reverse =
      Assn.list po (typRightTarget ((xs.drop start).take len) endVal mode) by rw [hres_eq])
  sep_run
  · rw [mul_comm]
    exact Assn.mul_le_mul_of_le (le_trans (le_of_eq (mul_comm _ _)) htmp_bl)
      (Assn.credits_le_gc (by rw [hslice_len]; wr_omega))
  · rw [← hres_eq, List.length_reverse]; exact hk

theorem typRight_meets {w : ℕ} {p : Program} {f copySliceP revP typLeftP : ℕ}
    {Tcs Trev Ttl : ℕ → ℕ}
    (hp : p.procs[f]? = some (typRight copySliceP revP typLeftP))
    (hcs : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => Tcs x.2.2.2.2))
    (hrev : Meets w p revP ((reverseSpec w).withCost fun xs _ => Trev xs.length))
    (htl : Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => Ttl x.2.1))
    (hrev_mono : ∀ m n, m ≤ n → Trev m ≤ Trev n) :
    Meets w p f ((typRightSpec w).withCost fun x _ =>
      Tcs x.2.2.1 + Trev x.2.2.1 + Ttl x.2.2.1 + Trev (x.2.2.1 + 1) + 40) := by
  refine (typRight_meets_list hp hcs hrev htl hrev_mono).conseq
    (fun ⟨xs, start, len, endVal, mode, tmpCap, outCap⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, typRightSpec, typRightSpecList, Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun pa => Assn.iSup_le_iff'.mpr fun ptmp => Assn.iSup_le_iff'.mpr fun po =>
    Assn.iSup_le_iff'.mpr fun out0 => Assn.iSup_le_iff'.mpr fun tmp0 => ?_
  refine le_trans (le_of_eq (show _ =
      ⌜tmp0.length = tmpCap⌝ * (⌜out0.length = outCap⌝ *
        (⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧
          start + len ≤ xs.length ∧ len ≤ tmpCap ∧ len + 1 ≤ outCap ∧
          len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
          Assn.list pa xs * Assn.list ptmp tmp0 * Assn.list po out0 *
          ($ (Tcs len + Trev len + Ttl len + Trev (len + 1) + 40)))) by ac_rfl)) ?_
  refine Assn.pure_mul_le.mpr fun htmp0 => Assn.pure_mul_le.mpr fun hout0 => ?_
  refine Assn.le_iSup_of pa (Assn.le_iSup_of ptmp (Assn.le_iSup_of po
    (Assn.le_iSup_of tmp0 (Assn.le_iSup_of out0 ?_))))
  rw [show ⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧
      start + len ≤ xs.length ∧ len ≤ tmpCap ∧ len + 1 ≤ outCap ∧
      len + 1 < 2 ^ w ∧ 1 < 2 ^ w ∧ tmp0.length = tmpCap ∧ out0.length = outCap⌝ =
      ⌜args = [pa, start, len, endVal, mode, ptmp, po] ∧
      start + len ≤ xs.length ∧ len ≤ tmpCap ∧ len + 1 ≤ outCap ∧
      len + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ by
    congr 1; exact propext (by simp [htmp0, hout0])]
  push_cast
  exact le_trans (Assn.le_mul_gc _) (le_of_eq (by ac_rfl))

/-- Word-RAM canonical typical sequence `τ(a[0..n-1])` (`TypicalSeq.typicalSeq`), written into
`out` (of capacity `≥ n + 2`) using scratch `tmp` (of capacity `≥ n`), returning its length. -/
wram_def typSeq (fMin lMin fMax lMax typLeftP typRightP : ℕ) (a, n, tmp, out) {
  if n == 0 {
    return 0
  } else {
    iMin := fMin(a, n)
    m := mem[a + iMin]
    iMax := fMax(a, n)
    M := mem[a + iMax]
    if m == M {
      mem[out] := m
      return 1
    } else {
      jMin := lMin(a, n)
      jMax := lMax(a, n)
      rMinStart := jMin + 1
      rMinLen := n - rMinStart
      rMaxStart := jMax + 1
      rMaxLen := n - rMaxStart
      if iMin < iMax {
        if rMaxLen < rMinLen {
          k1 := typLeftP(a, iMin, m, 0, out)
          k2 := typRightP(a, rMaxStart, rMaxLen, M, 1, tmp, out + k1)
          return k1 + k2
        } else {
          k1 := typLeftP(a, iMin, m, 0, out)
          mem[out + k1] := M
          k2 := typRightP(a, rMinStart, rMinLen, m, 0, tmp, out + k1 + 1)
          return k1 + 1 + k2
        }
      } else {
        if rMinLen < rMaxLen {
          k1 := typLeftP(a, iMax, M, 1, out)
          k2 := typRightP(a, rMinStart, rMinLen, m, 0, tmp, out + k1)
          return k1 + k2
        } else {
          k1 := typLeftP(a, iMax, M, 1, out)
          mem[out + k1] := m
          k2 := typRightP(a, rMaxStart, rMaxLen, M, 1, tmp, out + k1 + 1)
          return k1 + 1 + k2
        }
      }
    }
  }
}

def typSeqSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, tmpCap, outCap) args => ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ),
    ⌜args = [pa, xs.length, ptmp, po] ∧ xs.length ≤ tmpCap ∧ xs.length + 2 ≤ outCap ∧
      xs.length + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pa xs * Assn.block ptmp tmpCap * Assn.block po outCap
  post := fun (xs, tmpCap, outCap) args r => ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ),
    let res := typicalSeq xs
    ⌜args = [pa, xs.length, ptmp, po] ∧ r = res.length ∧ r ≤ xs.length⌝ *
      Assn.list pa xs * Assn.block ptmp tmpCap * Assn.list po res *
      Assn.block (po + r) (outCap - r)

/-- Helper: `(a :: rest).drop (j + 1) = (splitAtLast v (a :: rest)).2` rewritten for `take`. -/
private lemma drop_eq_take_drop {xs : List ℕ} {s : ℕ} :
    (xs.drop s).take (xs.length - s) = xs.drop s :=
  List.take_of_length_le (by simp)

/-- Helper: `Assn.block p (n + 1)` splits into a first cell `p ↦ y` and `Assn.block (p + 1) n`. -/
private lemma block_split_first {p k : ℕ} (hk : 0 < k) :
    Assn.block p k = ⨆ y : ℕ, (p ↦ y) * Assn.block (p + 1) (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by wr_omega]
  exact Assn.block_succ p (k - 1)

/-- Helper: `typicalSeq xs` is never longer than `xs`. -/
private lemma typicalSeq_length_le_self (xs : List ℕ) : (typicalSeq xs).length ≤ xs.length := by
  have hstep : ∀ {a b : List ℕ}, TypicalStep a b → b.length < a.length := by
    intro a b hs
    cases hs with
    | dup pre suf x => simp
    | mid pre mid suf x y hne _ =>
      have hpos : 0 < mid.length := List.length_pos_iff.mpr hne
      simp; wr_omega
  have hred : ∀ {a b : List ℕ}, TypicalReduces a b → b.length ≤ a.length := by
    intro a b hr
    induction hr with
    | refl => exact le_rfl
    | step hs _ ih => exact le_trans ih (le_of_lt (hstep hs))
  exact hred (typicalSeq_reduces xs)

private lemma typicalSeq_of_pos {xs : List ℕ} (h : 0 < xs.length) :
    typicalSeq xs =
      let m := seqMin xs
      let M := seqMax xs
      if m = M then [m]
      else
        let Lm := (splitAtFirst m xs).1
        let Rm := (splitAtLast m xs).2
        let LM := (splitAtFirst M xs).1
        let RM := (splitAtLast M xs).2
        if Lm.length < LM.length then
          if RM.length < Rm.length then typicalLeftMin Lm m ++ typicalRightMax M RM
          else typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm
        else
          if Rm.length < RM.length then typicalLeftMax LM M ++ typicalRightMin m Rm
          else typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM := by
  cases xs with
  | nil => simp at h
  | cons a rest => rfl

private def typSeqSpecList (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, tmpCap, outCap) args => ⨆ (pa : ℕ) (ptmp : ℕ) (po : ℕ) (out0 : List ℕ),
    ⌜args = [pa, xs.length, ptmp, po] ∧ xs.length ≤ tmpCap ∧ xs.length + 2 ≤ outCap ∧
      xs.length + 2 < 2 ^ w ∧ 1 < 2 ^ w ∧ out0.length = outCap⌝ *
      Assn.list pa xs * Assn.block ptmp tmpCap * Assn.list po out0
  post := (typSeqSpec w).post

set_option maxHeartbeats 400000 in
private theorem typSeq_meets_list {w : ℕ} {p : Program} {f fMin lMin fMax lMax typLeftP typRightP : ℕ}
    {Tscan Ttl Ttr : ℕ → ℕ}
    (hp : p.procs[f]? = some (typSeq fMin lMin fMax lMax typLeftP typRightP))
    (hfMin : Meets w p fMin ((firstMinSpec w).withCost fun x _ => Tscan x.2))
    (hlMin : Meets w p lMin ((lastMinSpec w).withCost fun xs _ => Tscan xs.length))
    (hfMax : Meets w p fMax ((firstMaxSpec w).withCost fun x _ => Tscan x.2))
    (hlMax : Meets w p lMax ((lastMaxSpec w).withCost fun xs _ => Tscan xs.length))
    (htl : Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => Ttl x.2.1))
    (htr : Meets w p typRightP ((typRightSpec w).withCost fun x _ => Ttr x.2.2.1))
    (htl_mono : ∀ m n, m ≤ n → Ttl m ≤ Ttl n)
    (htr_mono : ∀ m n, m ≤ n → Ttr m ≤ Ttr n) :
    Meets w p f ((typSeqSpecList w).withCost fun x _ =>
      4 * Tscan x.1.length + Ttl x.1.length + Ttr x.1.length + 120) := by
  have htlB := typLeft_block_meets htl
  sep_enter ⟨xs, tmpCap, outCap⟩
  sep_words
  have hout0_ne : out0 ≠ [] := by intro h0; subst h0; simp at *; wr_omega
  have hpo_end : po + outCap ≤ 2 ^ w := by
    have h1 : out0 ≠ [] → po + out0.length ≤ 2 ^ w := by assumption
    have := h1 hout0_ne
    wr_omega
  sep_apply (Assn.list_le_block (show out0.length = outCap by assumption))
  sep_step -- if n == 0
  · have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hcond
    subst hxs0
    sep_run
    simp only [typicalSeq, List.length_nil, Assn.list_nil, one_mul]
    refine Assn.credits_le_gc ?_; wr_omega
  · have hpos : 0 < xs.length := Nat.pos_of_ne_zero hcond
    have htake_all : xs.take xs.length = xs := List.take_length
    sep_step -- iMin := fMin(a, n)
    sep_step -- m := mem[a + iMin]
    sep_step -- iMax := fMax(a, n)
    sep_step -- M := mem[a + iMax]
    have hiMin_eq : iMin = (splitAtFirst (seqMin xs) xs).1.length := by simpa [htake_all] using hiMin
    have hiMax_eq : iMax = (splitAtFirst (seqMax xs) xs).1.length := by simpa [htake_all] using hiMax
    have hiMin_lt : iMin < xs.length := by rw [hiMin_eq]; simpa [htake_all] using h_5
    have hiMax_lt : iMax < xs.length := by rw [hiMax_eq]; simpa [htake_all] using h_8
    have hm_eq : xs[iMin]'hiMin_lt = seqMin xs := by
      rw [← List.getD_eq_getElem _ _ hiMin_lt, hiMin_eq]; simpa [htake_all] using h_6
    have hM_eq : xs[iMax]'hiMax_lt = seqMax xs := by
      rw [← List.getD_eq_getElem _ _ hiMax_lt, hiMax_eq]; simpa [htake_all] using h_9
    sep_step -- if m == M
    · -- Constant sequence: `typicalSeq xs = [seqMin xs]`.
      have hts : typicalSeq xs = [xs[iMin]'hiMin_lt] := by
        rw [typicalSeq_of_pos hpos, ← hm_eq, ← hM_eq, ite_eq_left hcond_1]
      sep_apply (block_split_first (p := po) (k := outCap) (by wr_omega))
      sep_step -- mem[out] := m
      sep_apply (show (po ↦ xs[iMin]'hiMin_lt) = Assn.list po (typicalSeq xs) by rw [hts, Assn.list_singleton])
      sep_run
    · sep_step -- jMin := lMin(a, n)
      sep_step -- jMax := lMax(a, n)
      have hjMin_ge : iMin ≤ jMin := by
        by_contra hlt
        have := h_7 jMin (by rw [htake_all, ← hiMin_eq]; wr_omega)
        rw [htake_all, h_12] at this
        wr_omega
      have hjMax_ge : iMax ≤ jMax := by
        by_contra hlt
        have := h_10 jMax (by rw [htake_all, ← hiMax_eq]; wr_omega)
        rw [htake_all, h_16] at this
        wr_omega
      have hLm : (splitAtFirst (seqMin xs) xs).1 = xs.take iMin := by
        rw [hiMin_eq]; exact splitAtFirst_fst_eq_take (seqMin_mem (List.ne_nil_of_length_pos hpos))
      have hLM : (splitAtFirst (seqMax xs) xs).1 = xs.take iMax := by
        rw [hiMax_eq]; exact splitAtFirst_fst_eq_take (seqMax_mem (List.ne_nil_of_length_pos hpos))
      have hRm : (splitAtLast (seqMin xs) xs).2 = (xs.drop (jMin + 1)).take (xs.length - (jMin + 1)) := by
        rw [drop_eq_take_drop]; exact h_14.symm
      have hRM : (splitAtLast (seqMax xs) xs).2 = (xs.drop (jMax + 1)).take (xs.length - (jMax + 1)) := by
        rw [drop_eq_take_drop]; exact h_18.symm
      have hRm_len : (splitAtLast (seqMin xs) xs).2.length = xs.length - (jMin + 1) := by
        rw [← h_14]; simp
      have hRM_len : (splitAtLast (seqMax xs) xs).2.length = xs.length - (jMax + 1) := by
        rw [← h_18]; simp
      have htl_iMin : Ttl iMin ≤ Ttl xs.length := htl_mono _ _ (by wr_omega)
      have htl_iMax : Ttl iMax ≤ Ttl xs.length := htl_mono _ _ (by wr_omega)
      have htr_rMin : Ttr (xs.length - (jMin + 1)) ≤ Ttr xs.length := htr_mono _ _ (by wr_omega)
      have htr_rMax : Ttr (xs.length - (jMax + 1)) ≤ Ttr xs.length := htr_mono _ _ (by wr_omega)
      have hts_len : (typicalSeq xs).length ≤ xs.length := typicalSeq_length_le_self xs
      sep_step; sep_step; sep_step; sep_step
      subst hrMinLen; subst hrMaxLen
      sep_step -- if iMin < iMax
      · sep_step -- if rMaxLen < rMinLen
        · -- Case 1: `typicalLeftMin Lm m ++ typicalRightMax M RM`
          have hts : typicalSeq xs =
              typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0 ++
              typRightTarget ((xs.drop (jMax + 1)).take (xs.length - (jMax + 1))) (xs[iMax]'hiMax_lt) 1 := by
            rw [typicalSeq_of_pos hpos]
            dsimp only
            rw [ite_eq_right (by rw [← hm_eq, ← hM_eq]; exact hcond_1),
              ite_eq_left (by rw [← hiMin_eq, ← hiMax_eq]; exact hcond_2),
              ite_eq_left (by rw [hRM_len, hRm_len]; wr_omega),
              hLm, hRM, ← hm_eq, ← hM_eq]
            simp [typLeftTarget, typRightTarget]
          sep_step -- k1 := typLeftP(a, iMin, m, 0, out)
          have hpo_k1 : po + k1 < 2 ^ w := by wr_omega
          sep_step -- k2 := typRightP(a, rMaxStart, rMaxLen, M, 1, tmp, out + k1)
          have hsum_eq : k1 + k2 = (typicalSeq xs).length := by
            rw [hts, List.length_append, ← hk1, ← hk2]
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0) *
              Assn.list (po + k1) (typRightTarget ((xs.drop (jMax + 1)).take (xs.length - (jMax + 1))) (xs[iMax]'hiMax_lt) 1) =
              Assn.list po (typicalSeq xs) by rw [hts, Assn.list_append, ← hk1])
          sep_apply (show Assn.block (po + k1 + k2) (outCap - k1 - k2) =
              Assn.block (po + (typicalSeq xs).length) (outCap - (typicalSeq xs).length) by
            rw [show po + k1 + k2 = po + (typicalSeq xs).length by wr_omega,
              show outCap - k1 - k2 = outCap - (typicalSeq xs).length by wr_omega])
          sep_run
        · -- Case 2: `typicalLeftMin Lm m ++ [M] ++ typicalRightMin m Rm`
          have hts : typicalSeq xs =
              typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0 ++
              [xs[iMax]'hiMax_lt] ++
              typRightTarget ((xs.drop (jMin + 1)).take (xs.length - (jMin + 1))) (xs[iMin]'hiMin_lt) 0 := by
            rw [typicalSeq_of_pos hpos]
            dsimp only
            rw [ite_eq_right (by rw [← hm_eq, ← hM_eq]; exact hcond_1),
              ite_eq_left (by rw [← hiMin_eq, ← hiMax_eq]; exact hcond_2),
              ite_eq_right (by rw [hRM_len, hRm_len]; wr_omega),
              hLm, hRm, ← hm_eq, ← hM_eq]
            simp [typLeftTarget, typRightTarget]
          sep_step -- k1 := typLeftP(a, iMin, m, 0, out)
          have hpo_k1 : po + k1 + 1 < 2 ^ w := by wr_omega
          sep_apply (block_split_first (p := po + k1) (k := outCap - k1) (by wr_omega))
          sep_step -- mem[out + k1] := M
          sep_step -- k2 := typRightP(a, rMinStart, rMinLen, m, 0, tmp, out + k1 + 1)
          have hsum_eq : k1 + 1 + k2 = (typicalSeq xs).length := by
            rw [hts]; simp [List.length_append, ← hk1, ← hk2]; wr_omega
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0) *
              (po + k1 ↦ xs[iMax]'hiMax_lt) =
              Assn.list po (typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0 ++ [xs[iMax]'hiMax_lt]) by
            rw [Assn.list_append, Assn.list_singleton, ← hk1])
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMin) (xs[iMin]'hiMin_lt) 0 ++ [xs[iMax]'hiMax_lt]) *
              Assn.list (po + k1 + 1) (typRightTarget ((xs.drop (jMin + 1)).take (xs.length - (jMin + 1))) (xs[iMin]'hiMin_lt) 0) =
              Assn.list po (typicalSeq xs) by
            conv_rhs => rw [hts, Assn.list_append, List.length_append, List.length_singleton, ← hk1, ← Nat.add_assoc])
          sep_apply (show Assn.block (po + k1 + 1 + k2) (outCap - k1 - 1 - k2) =
              Assn.block (po + (typicalSeq xs).length) (outCap - (typicalSeq xs).length) by
            rw [show po + k1 + 1 + k2 = po + (typicalSeq xs).length by wr_omega,
              show outCap - k1 - 1 - k2 = outCap - (typicalSeq xs).length by wr_omega])
          sep_run
      · sep_step -- if rMinLen < rMaxLen
        · -- Case 3: `typicalLeftMax LM M ++ typicalRightMin m Rm`
          have hts : typicalSeq xs =
              typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1 ++
              typRightTarget ((xs.drop (jMin + 1)).take (xs.length - (jMin + 1))) (xs[iMin]'hiMin_lt) 0 := by
            rw [typicalSeq_of_pos hpos]
            dsimp only
            rw [ite_eq_right (by rw [← hm_eq, ← hM_eq]; exact hcond_1),
              ite_eq_right (by rw [← hiMin_eq, ← hiMax_eq]; wr_omega),
              ite_eq_left (by rw [hRM_len, hRm_len]; wr_omega),
              hLM, hRm, ← hm_eq, ← hM_eq]
            simp [typLeftTarget, typRightTarget]
          sep_step -- k1 := typLeftP(a, iMax, M, 1, out)
          have hpo_k1 : po + k1 < 2 ^ w := by wr_omega
          sep_step -- k2 := typRightP(a, rMinStart, rMinLen, m, 0, tmp, out + k1)
          have hsum_eq : k1 + k2 = (typicalSeq xs).length := by
            rw [hts, List.length_append, ← hk1, ← hk2]
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1) *
              Assn.list (po + k1) (typRightTarget ((xs.drop (jMin + 1)).take (xs.length - (jMin + 1))) (xs[iMin]'hiMin_lt) 0) =
              Assn.list po (typicalSeq xs) by rw [hts, Assn.list_append, ← hk1])
          sep_apply (show Assn.block (po + k1 + k2) (outCap - k1 - k2) =
              Assn.block (po + (typicalSeq xs).length) (outCap - (typicalSeq xs).length) by
            rw [show po + k1 + k2 = po + (typicalSeq xs).length by wr_omega,
              show outCap - k1 - k2 = outCap - (typicalSeq xs).length by wr_omega])
          sep_run
        · -- Case 4: `typicalLeftMax LM M ++ [m] ++ typicalRightMax M RM`
          have hts : typicalSeq xs =
              typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1 ++
              [xs[iMin]'hiMin_lt] ++
              typRightTarget ((xs.drop (jMax + 1)).take (xs.length - (jMax + 1))) (xs[iMax]'hiMax_lt) 1 := by
            rw [typicalSeq_of_pos hpos]
            dsimp only
            rw [ite_eq_right (by rw [← hm_eq, ← hM_eq]; exact hcond_1),
              ite_eq_right (by rw [← hiMin_eq, ← hiMax_eq]; wr_omega),
              ite_eq_right (by rw [hRM_len, hRm_len]; wr_omega),
              hLM, hRM, ← hm_eq, ← hM_eq]
            simp [typLeftTarget, typRightTarget]
          sep_step -- k1 := typLeftP(a, iMax, M, 1, out)
          have hpo_k1 : po + k1 + 1 < 2 ^ w := by wr_omega
          sep_apply (block_split_first (p := po + k1) (k := outCap - k1) (by wr_omega))
          sep_step -- mem[out + k1] := m
          sep_step -- k2 := typRightP(a, rMaxStart, rMaxLen, M, 1, tmp, out + k1 + 1)
          have hsum_eq : k1 + 1 + k2 = (typicalSeq xs).length := by
            rw [hts]; simp [List.length_append, ← hk1, ← hk2]; wr_omega
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1) *
              (po + k1 ↦ xs[iMin]'hiMin_lt) =
              Assn.list po (typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1 ++ [xs[iMin]'hiMin_lt]) by
            rw [Assn.list_append, Assn.list_singleton, ← hk1])
          sep_apply (show Assn.list po (typLeftTarget (xs.take iMax) (xs[iMax]'hiMax_lt) 1 ++ [xs[iMin]'hiMin_lt]) *
              Assn.list (po + k1 + 1) (typRightTarget ((xs.drop (jMax + 1)).take (xs.length - (jMax + 1))) (xs[iMax]'hiMax_lt) 1) =
              Assn.list po (typicalSeq xs) by
            conv_rhs => rw [hts, Assn.list_append, List.length_append, List.length_singleton, ← hk1, ← Nat.add_assoc])
          sep_apply (show Assn.block (po + k1 + 1 + k2) (outCap - k1 - 1 - k2) =
              Assn.block (po + (typicalSeq xs).length) (outCap - (typicalSeq xs).length) by
            rw [show po + k1 + 1 + k2 = po + (typicalSeq xs).length by wr_omega,
              show outCap - k1 - 1 - k2 = outCap - (typicalSeq xs).length by wr_omega])
          sep_run

theorem typSeq_meets {w : ℕ} {p : Program} {f fMin lMin fMax lMax typLeftP typRightP : ℕ}
    {Tscan Ttl Ttr : ℕ → ℕ}
    (hp : p.procs[f]? = some (typSeq fMin lMin fMax lMax typLeftP typRightP))
    (hfMin : Meets w p fMin ((firstMinSpec w).withCost fun x _ => Tscan x.2))
    (hlMin : Meets w p lMin ((lastMinSpec w).withCost fun xs _ => Tscan xs.length))
    (hfMax : Meets w p fMax ((firstMaxSpec w).withCost fun x _ => Tscan x.2))
    (hlMax : Meets w p lMax ((lastMaxSpec w).withCost fun xs _ => Tscan xs.length))
    (htl : Meets w p typLeftP ((typLeftSpec w).withCost fun x _ => Ttl x.2.1))
    (htr : Meets w p typRightP ((typRightSpec w).withCost fun x _ => Ttr x.2.2.1))
    (htl_mono : ∀ m n, m ≤ n → Ttl m ≤ Ttl n)
    (htr_mono : ∀ m n, m ≤ n → Ttr m ≤ Ttr n) :
    Meets w p f ((typSeqSpec w).withCost fun x _ =>
      4 * Tscan x.1.length + Ttl x.1.length + Ttr x.1.length + 120) := by
  refine (typSeq_meets_list hp hfMin hlMin hfMax hlMax htl htr htl_mono htr_mono).conseq
    (fun ⟨xs, tmpCap, outCap⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, typSeqSpec, typSeqSpecList, Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun pa => Assn.iSup_le_iff'.mpr fun ptmp => Assn.iSup_le_iff'.mpr fun po => ?_
  rw [show Assn.block po outCap = ⨆ l : List ℕ, ⌜l.length = outCap⌝ * Assn.list po l from rfl]
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun out0 => ?_
  refine le_trans (le_of_eq (show _ =
      ⌜out0.length = outCap⌝ *
        (⌜args = [pa, xs.length, ptmp, po] ∧ xs.length ≤ tmpCap ∧ xs.length + 2 ≤ outCap ∧
          xs.length + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
          Assn.list pa xs * Assn.block ptmp tmpCap * Assn.list po out0 *
          ($ (↑(4 * Tscan xs.length + Ttl xs.length + Ttr xs.length + 120) : ℤ))) by ac_rfl)) ?_
  refine Assn.pure_mul_le.mpr fun hout0 => ?_
  refine Assn.le_iSup_of pa (Assn.le_iSup_of ptmp (Assn.le_iSup_of po (Assn.le_iSup_of out0 ?_)))
  rw [show ⌜args = [pa, xs.length, ptmp, po] ∧ xs.length ≤ tmpCap ∧ xs.length + 2 ≤ outCap ∧
      xs.length + 2 < 2 ^ w ∧ 1 < 2 ^ w ∧ out0.length = outCap⌝ =
      ⌜args = [pa, xs.length, ptmp, po] ∧ xs.length ≤ tmpCap ∧ xs.length + 2 ≤ outCap ∧
      xs.length + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ by
    congr 1; exact propext (by simp [hout0])]
  exact le_trans (Assn.le_mul_gc _) (le_of_eq (by ac_rfl))

end WramTypicalSeq

/-! ## Section 5: Sequence-sum path simulator and `typicalSums` membership (`simSumPath`, `inTypSums`) -/

section WramTypicalSums

/-- Pure recursive model of simulating a ternary step-code list `steps` starting from `(i, j)`
in `s, t` with entry cap `bound`. Returns `some tail` if the path reaches `(s.length - 1, t.length - 1)`
with all visited sums `≤ bound`, or `none` otherwise. -/
def simSumPathAux (s t : List ℕ) (bound : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | i, j, [] =>
    if i + 1 = s.length ∧ j + 1 = t.length then some [] else none
  | i, j, d :: rest =>
    if i + 1 = s.length ∧ j + 1 = t.length then some []
    else if d = 0 then
      if i + 1 < s.length ∧ s.getD (i + 1) 0 + t.getD j 0 ≤ bound then
        (simSumPathAux s t bound (i + 1) j rest).map ((s.getD (i + 1) 0 + t.getD j 0) :: ·)
      else none
    else if d = 1 then
      if j + 1 < t.length ∧ s.getD i 0 + t.getD (j + 1) 0 ≤ bound then
        (simSumPathAux s t bound i (j + 1) rest).map ((s.getD i 0 + t.getD (j + 1) 0) :: ·)
      else none
    else
      if i + 1 < s.length ∧ j + 1 < t.length ∧ s.getD (i + 1) 0 + t.getD (j + 1) 0 ≤ bound then
        (simSumPathAux s t bound (i + 1) (j + 1) rest).map
          ((s.getD (i + 1) 0 + t.getD (j + 1) 0) :: ·)
      else none

/-- Top-level pure model of `simSumPath`: starts at `(0, 0)` emitting `s[0] + t[0]`. -/
def simSumPathModel (s t steps : List ℕ) (bound : ℕ) : Option (List ℕ) :=
  if 0 < s.length ∧ 0 < t.length ∧ s.getD 0 0 + t.getD 0 0 ≤ bound then
    (simSumPathAux s t bound 0 0 steps).map ((s.getD 0 0 + t.getD 0 0) :: ·)
  else none

lemma simSumPathAux_length_le {s t : List ℕ} {bound i j : ℕ} {steps tail : List ℕ}
    (h : simSumPathAux s t bound i j steps = some tail) :
    tail.length ≤ steps.length := by
  induction steps generalizing i j tail with
  | nil =>
    simp only [simSumPathAux] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; simp
  | cons d rest ih =>
    simp only [simSumPathAux] at h
    split_ifs at h <;> try cases h
    · simp
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨t', ht', rfl⟩; have := ih ht'; simp; wr_omega
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨t', ht', rfl⟩; have := ih ht'; simp; wr_omega
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨t', ht', rfl⟩; have := ih ht'; simp; wr_omega

lemma simSumPathModel_length_le {s t steps c : List ℕ} {bound : ℕ}
    (h : simSumPathModel s t steps bound = some c) :
    0 < c.length ∧ c.length ≤ steps.length + 1 := by
  unfold simSumPathModel at h
  split_ifs at h with hc
  · simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨tail, htail, rfl⟩
    have := simSumPathAux_length_le htail
    simp; wr_omega

lemma simSumPathAux_sound {s t : List ℕ} {bound : ℕ} :
    ∀ {steps i j tail}, i < s.length → j < t.length →
      s.getD i 0 + t.getD j 0 ≤ bound →
      simSumPathAux s t bound i j steps = some tail →
      ((s.getD i 0 + t.getD j 0) :: tail) ∈ rawSeqSums (s.drop i) (t.drop j) ∧
      (∀ x ∈ tail, x ≤ bound) := by
  intro steps
  induction steps with
  | nil =>
    intro i j tail hi hj hbd h
    simp only [simSumPathAux] at h
    split_ifs at h with hend
    · simp only [Option.some.injEq] at h; subst h
      have hs : s.drop i = [s[i]'hi] := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by wr_omega)]
      have ht : t.drop j = [t[j]'hj] := by
        rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by wr_omega)]
      rw [hs, ht, rawSeqSums, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simp
  | cons d rest ih =>
    intro i j tail hi hj hbd h
    simp only [simSumPathAux] at h
    by_cases hend : i + 1 = s.length ∧ j + 1 = t.length
    · simp only [hend, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hs : s.drop i = [s[i]'hi] := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by wr_omega)]
      have ht : t.drop j = [t[j]'hj] := by
        rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by wr_omega)]
      rw [hs, ht, rawSeqSums, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simp
    · simp only [hend, ↓reduceIte] at h
      have hs_cons : s.drop i = s[i]'hi :: s.drop (i + 1) := List.drop_eq_getElem_cons hi
      have ht_cons : t.drop j = t[j]'hj :: t.drop (j + 1) := List.drop_eq_getElem_cons hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte] at h
        split_ifs at h with hstep
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨tail', htail', rfl⟩
          obtain ⟨hmem, hall⟩ := ih hstep.1 hj hstep.2 htail'
          refine ⟨?_, fun x hx => ?_⟩
          · rw [hs_cons, ht_cons]
            cases hs1 : s.drop (i + 1) with
            | nil =>
              have := congrArg List.length hs1; simp at this; wr_omega
            | cons x' xs' =>
              rw [hs1] at hmem
              cases ht1 : t.drop (j + 1) with
              | nil =>
                rw [rawSeqSums]
                exact List.mem_map.mpr ⟨_, by simpa [ht_cons, ht1] using hmem, rfl⟩
              | cons y' ys' =>
                rw [rawSeqSums]
                exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨_, by simpa [ht_cons, ht1] using hmem, rfl⟩))
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hstep.2
            · exact hall x hx'
      · simp only [hd0, ↓reduceIte] at h
        by_cases hd1 : d = 1
        · simp only [hd1, ↓reduceIte] at h
          split_ifs at h with hstep
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨tail', htail', rfl⟩
            obtain ⟨hmem, hall⟩ := ih hi hstep.1 hstep.2 htail'
            refine ⟨?_, fun x hx => ?_⟩
            · rw [hs_cons, ht_cons]
              cases ht1 : t.drop (j + 1) with
              | nil =>
                have := congrArg List.length ht1; simp at this; wr_omega
              | cons y' ys' =>
                rw [ht1] at hmem
                cases hs1 : s.drop (i + 1) with
                | nil =>
                  rw [rawSeqSums]
                  exact List.mem_map.mpr ⟨_, by simpa [hs_cons, hs1] using hmem, rfl⟩
                | cons x' xs' =>
                  rw [rawSeqSums]
                  exact List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, by simpa [hs_cons, hs1] using hmem, rfl⟩))
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hstep.2
              · exact hall x hx'
        · simp only [hd1, ↓reduceIte] at h
          split_ifs at h with hstep
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨tail', htail', rfl⟩
            obtain ⟨hmem, hall⟩ := ih hstep.1 hstep.2.1 hstep.2.2 htail'
            refine ⟨?_, fun x hx => ?_⟩
            · rw [hs_cons, ht_cons]
              cases hs1 : s.drop (i + 1) with
              | nil => have := congrArg List.length hs1; simp at this; wr_omega
              | cons x' xs' =>
                cases ht1 : t.drop (j + 1) with
                | nil => have := congrArg List.length ht1; simp at this; wr_omega
                | cons y' ys' =>
                  rw [hs1, ht1] at hmem
                  rw [rawSeqSums]
                  exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hstep.2.2
              · exact hall x hx'

theorem simSumPathModel_sound {s t steps c : List ℕ} {bound : ℕ}
    (h : simSumPathModel s t steps bound = some c) :
    c ∈ rawSeqSums s t ∧ ∀ x ∈ c, x ≤ bound := by
  unfold simSumPathModel at h
  split_ifs at h with hc
  · simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨tail, htail, rfl⟩
    obtain ⟨hmem, hall⟩ := simSumPathAux_sound hc.1 hc.2.1 hc.2.2 htail
    simp only [List.drop_zero] at hmem
    refine ⟨hmem, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc.2.2
    · exact hall x hx'

lemma simSumPathAux_complete {s t : List ℕ} {bound : ℕ} :
    ∀ (n i j : ℕ) (c : List ℕ),
      (s.length - 1 - i) + (t.length - 1 - j) ≤ n →
      i < s.length → j < t.length →
      c ∈ rawSeqSums (s.drop i) (t.drop j) →
      (∀ x ∈ c, x ≤ bound) →
      ∃ tail steps,
        c = (s.getD i 0 + t.getD j 0) :: tail ∧
        steps.length = n ∧ (∀ d ∈ steps, d < 3) ∧
        simSumPathAux s t bound i j steps = some tail := by
  intro n
  induction n with
  | zero =>
    intro i j c hn hi hj hmem hbd
    have hend : i + 1 = s.length ∧ j + 1 = t.length := by wr_omega
    have hs : s.drop i = [s[i]'hi] := by
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by wr_omega)]
    have ht : t.drop j = [t[j]'hj] := by
      rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by wr_omega)]
    rw [hs, ht, rawSeqSums, List.mem_singleton] at hmem
    refine ⟨[], [], ?_, rfl, fun _ h => absurd h List.not_mem_nil, ?_⟩
    · rw [hmem, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    · simp [simSumPathAux, hend]
  | succ n ih =>
    intro i j c hn hi hj hmem hbd
    by_cases hend : i + 1 = s.length ∧ j + 1 = t.length
    · have hs : s.drop i = [s[i]'hi] := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by wr_omega)]
      have ht : t.drop j = [t[j]'hj] := by
        rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by wr_omega)]
      rw [hs, ht, rawSeqSums, List.mem_singleton] at hmem
      · refine ⟨[], List.replicate (n + 1) 0, ?_, by simp, fun d hd => by
          simp only [List.mem_replicate] at hd; wr_omega, ?_⟩
        · rw [hmem, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        · rw [List.replicate_succ]; simp [simSumPathAux, hend]
    · have hs_cons : s.drop i = s[i]'hi :: s.drop (i + 1) := List.drop_eq_getElem_cons hi
      have ht_cons : t.drop j = t[j]'hj :: t.drop (j + 1) := List.drop_eq_getElem_cons hj
      rw [hs_cons, ht_cons] at hmem
      cases hs1 : s.drop (i + 1) with
      | nil =>
        have hi_end : i + 1 = s.length := by
          have := congrArg List.length hs1; simp at this; wr_omega
        have hj_lt : j + 1 < t.length := by wr_omega
        cases ht1 : t.drop (j + 1) with
        | nil => have := congrArg List.length ht1; simp at this; wr_omega
        | cons y' ys' =>
          rw [hs1, ht1, rawSeqSums, List.mem_map] at hmem
          rcases hmem with ⟨c', hc', rfl⟩
          have hc'_in : c' ∈ rawSeqSums (s.drop i) (t.drop (j + 1)) := by
            rw [hs_cons, hs1, ht1]; exact hc'
          have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
          obtain ⟨tail', steps', hc'_eq, hlen', hd', haux'⟩ :=
            ih i (j + 1) c' (by wr_omega) hi hj_lt hc'_in hbd'
          have hstep_bd : s.getD i 0 + t.getD (j + 1) 0 ≤ bound :=
            hbd' _ (hc'_eq ▸ List.mem_cons_self)
          refine ⟨c', 1 :: steps', ?_, by simp [hlen'], ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd0
            · wr_omega
            · exact hd' d hd0
          · simp only [simSumPathAux, hend, ↓reduceIte, show (1 : ℕ) ≠ 0 by wr_omega, hj_lt, hstep_bd, and_self,
              haux', Option.map_some, hc'_eq]
      | cons x' xs' =>
        have hi_lt : i + 1 < s.length := by
          have := congrArg List.length hs1; simp at this; wr_omega
        cases ht1 : t.drop (j + 1) with
        | nil =>
          have hj_end : j + 1 = t.length := by
            have := congrArg List.length ht1; simp at this; wr_omega
          rw [hs1, ht1, rawSeqSums, List.mem_map] at hmem
          rcases hmem with ⟨c', hc', rfl⟩
          have hc'_in : c' ∈ rawSeqSums (s.drop (i + 1)) (t.drop j) := by
            rw [hs1, ht_cons, ht1]; exact hc'
          have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
          obtain ⟨tail', steps', hc'_eq, hlen', hd', haux'⟩ :=
            ih (i + 1) j c' (by wr_omega) hi_lt hj hc'_in hbd'
          have hstep_bd : s.getD (i + 1) 0 + t.getD j 0 ≤ bound :=
            hbd' _ (hc'_eq ▸ List.mem_cons_self)
          refine ⟨c', 0 :: steps', ?_, by simp [hlen'], ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd0
            · wr_omega
            · exact hd' d hd0
          · simp only [simSumPathAux, hend, ↓reduceIte, hi_lt, hstep_bd, and_self, haux', Option.map_some, hc'_eq]
        | cons y' ys' =>
          have hj_lt : j + 1 < t.length := by
            have := congrArg List.length ht1; simp at this; wr_omega
          rw [hs1, ht1, rawSeqSums] at hmem
          simp only [List.mem_append, List.mem_map] at hmem
          rcases hmem with (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
          · -- Step `d = 0`: advance `i`.
            have hc'_in : c' ∈ rawSeqSums (s.drop (i + 1)) (t.drop j) := by
              rw [hs1, ht_cons, ht1]; exact hc'
            have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
            obtain ⟨tail', steps', hc'_eq, hlen', hd', haux'⟩ :=
              ih (i + 1) j c' (by wr_omega) hi_lt hj hc'_in hbd'
            have hstep_bd : s.getD (i + 1) 0 + t.getD j 0 ≤ bound :=
              hbd' _ (hc'_eq ▸ List.mem_cons_self)
            refine ⟨c', 0 :: steps', ?_, by simp [hlen'], ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | hd0
              · wr_omega
              · exact hd' d hd0
            · simp only [simSumPathAux, hend, ↓reduceIte, hi_lt, hstep_bd, and_self, haux', Option.map_some, hc'_eq]
          · -- Step `d = 1`: advance `j`.
            have hc'_in : c' ∈ rawSeqSums (s.drop i) (t.drop (j + 1)) := by
              rw [hs_cons, hs1, ht1]; exact hc'
            have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
            obtain ⟨tail', steps', hc'_eq, hlen', hd', haux'⟩ :=
              ih i (j + 1) c' (by wr_omega) hi hj_lt hc'_in hbd'
            have hstep_bd : s.getD i 0 + t.getD (j + 1) 0 ≤ bound :=
              hbd' _ (hc'_eq ▸ List.mem_cons_self)
            refine ⟨c', 1 :: steps', ?_, by simp [hlen'], ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | hd0
              · wr_omega
              · exact hd' d hd0
            · simp only [simSumPathAux, hend, ↓reduceIte, show (1 : ℕ) ≠ 0 by wr_omega, hj_lt, hstep_bd, and_self,
                haux', Option.map_some, hc'_eq]
          · -- Step `d = 2`: advance both `i` and `j`.
            have hc'_in : c' ∈ rawSeqSums (s.drop (i + 1)) (t.drop (j + 1)) := by
              rw [hs1, ht1]; exact hc'
            have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
            obtain ⟨tail', steps', hc'_eq, hlen', hd', haux'⟩ :=
              ih (i + 1) (j + 1) c' (by wr_omega) hi_lt hj_lt hc'_in hbd'
            have hstep_bd : s.getD (i + 1) 0 + t.getD (j + 1) 0 ≤ bound :=
              hbd' _ (hc'_eq ▸ List.mem_cons_self)
            refine ⟨c', 2 :: steps', ?_, by simp [hlen'], ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | hd0
              · wr_omega
              · exact hd' d hd0
            · simp only [simSumPathAux, hend, ↓reduceIte, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega,
                hi_lt, hj_lt, hstep_bd, and_self, haux', Option.map_some, hc'_eq]

theorem simSumPathModel_complete {s t c : List ℕ} {bound : ℕ}
    (hs : 0 < s.length) (ht : 0 < t.length)
    (hmem : c ∈ rawSeqSums s t) (hbd : ∀ x ∈ c, x ≤ bound) :
    ∃ steps, OdoValid steps (List.replicate (s.length + t.length - 2) 3) ∧
      simSumPathModel s t steps bound = some c := by
  have hmem0 : c ∈ rawSeqSums (s.drop 0) (t.drop 0) := by simpa using hmem
  obtain ⟨tail, steps, hc_eq, hlen, hd, haux⟩ :=
    simSumPathAux_complete (s.length + t.length - 2) 0 0 c (by wr_omega) hs ht hmem0 hbd
  have hbd0 : s.getD 0 0 + t.getD 0 0 ≤ bound := hbd _ (hc_eq ▸ List.mem_cons_self)
  refine ⟨steps, ⟨by simp [hlen], fun i hi => by
    simp only [List.getElem_replicate]
    exact hd steps[i] (List.getElem_mem hi)⟩, ?_⟩
  unfold simSumPathModel
  simp only [hs, ht, hbd0, and_self, ↓reduceIte, haux, Option.map_some, hc_eq]

/-- Word-RAM path simulator for `simSumPathModel`: writes the sum sequence into `out` and returns
its positive length `k`, or returns `0` when the step code is invalid or exceeds `bound`. -/
wram_def simSumPath (s, ls, t, lt, steps, nSteps, bound, out) {
  v := mem[s] + mem[t]
  if bound < v { return 0 }
  mem[out] := v
  k := 1
  i := 0
  j := 0
  for step in 0 .. nSteps {
    if i + 1 == ls {
      if j + 1 == lt {
        return k
      }
    }
    d := mem[steps + step]
    if d == 0 {
      if i + 1 < ls { i := i + 1 } else { return 0 }
    } else {
      if d == 1 {
        if j + 1 < lt { j := j + 1 } else { return 0 }
      } else {
        if i + 1 < ls {
          if j + 1 < lt {
            i := i + 1
            j := j + 1
          } else { return 0 }
        } else { return 0 }
      }
    }
    v := mem[s + i] + mem[t + j]
    if bound < v { return 0 }
    mem[out + k] := v
    k := k + 1
  }
  if i + 1 == ls {
    if j + 1 == lt {
      return k
    } else {
      return 0
    }
  } else {
    return 0
  }
}

def simSumPathSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (s, t, steps, bound, outCap) args =>
    ⨆ (ps : ℕ) (pt : ℕ) (psteps : ℕ) (po : ℕ),
      ⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
        0 < s.length ∧ 0 < t.length ∧ steps.length + 1 ≤ outCap ∧
        steps.length + 1 < 2 ^ w ∧
        (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
        Assn.list ps s * Assn.list pt t * Assn.list psteps steps * Assn.block po outCap
  post := fun (s, t, steps, bound, outCap) args r =>
    ⨆ (ps : ℕ) (pt : ℕ) (psteps : ℕ) (po : ℕ),
      ⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
        r = (simSumPathModel s t steps bound).elim 0 List.length⌝ *
        Assn.list ps s * Assn.list pt t * Assn.list psteps steps *
        match simSumPathModel s t steps bound with
        | some c => Assn.list po c * Assn.block (po + c.length) (outCap - c.length)
        | none => Assn.block po outCap

private def simSumPathSpecList (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (s, t, steps, bound, outCap) args =>
    ⨆ (ps : ℕ) (pt : ℕ) (psteps : ℕ) (po : ℕ) (out0 : List ℕ),
      ⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
        0 < s.length ∧ 0 < t.length ∧ steps.length + 1 ≤ outCap ∧
        steps.length + 1 < 2 ^ w ∧
        (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 1 < 2 ^ w ∧ out0.length = outCap⌝ *
        Assn.list ps s * Assn.list pt t * Assn.list psteps steps * Assn.list po out0
  post := (simSumPathSpec w).post

private theorem simSumPath_meets_list {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some simSumPath) :
    Meets w p f ((simSumPathSpecList w).withCost fun x _ => 95 * x.2.2.1.length + 60) := by
  sep_enter ⟨s, t, steps, bound, outCap⟩
  sep_words
  have hret_none : ∀ (z : ℤ) (xs : List ℕ), 0 ≤ z → xs.length = outCap →
      simSumPathModel s t steps bound = none →
      $ z * Assn.list po xs ≤
        (match simSumPathModel s t steps bound with
        | some c => Assn.list po c * Assn.block (po + c.length) (outCap - c.length)
        | none => Assn.block po outCap) * Assn.gc := by
    intro z xs hz hx hno
    rw [hno]; dsimp only
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block hx) (Assn.credits_le_gc hz)
  have hret_some : ∀ (z : ℤ) (k : ℕ) (xs : List ℕ), 0 ≤ z → k ≤ outCap →
      xs.length = outCap →
      simSumPathModel s t steps bound = some (xs.take k) →
      $ z * (Assn.list po (xs.take k) * Assn.list (po + k) (xs.drop k)) ≤
        (match simSumPathModel s t steps bound with
        | some c => Assn.list po c * Assn.block (po + c.length) (outCap - c.length)
        | none => Assn.block po outCap) * Assn.gc := by
    intro z k xs hz hkle hx hsome
    rw [hsome]; dsimp only
    have htk : (xs.take k).length = k := by simp; wr_omega
    have hdp : (xs.drop k).length = outCap - k := by simp; wr_omega
    rw [htk, mul_comm]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hdp))
      (Assn.credits_le_gc hz)
  have hv0_w : s[0]'h + t[0]'h_1 < 2 ^ w := h_4 _ (List.getElem_mem h) _ (List.getElem_mem h_1)
  sep_step -- v := mem[s] + mem[t]
  sep_step -- if bound < v
  · have hnone : simSumPathModel s t steps bound = none := by
      unfold simSumPathModel
      rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h_1]
      simp [show ¬ (s[0]'h + t[0]'h_1 ≤ bound) by wr_omega]
    sep_run
    exact hret_none _ out0 (by wr_omega) h_6 hnone
  · have hbd0 : s.getD 0 0 + t.getD 0 0 ≤ bound := by
      rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h_1]; wr_omega
    sep_run
    sep_for (fun step (q : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
        ⟨[ps, s.length, pt, t.length, psteps, steps.length, bound, po,
          q.1, q.2.1, q.2.2.1, q.2.2.2.1, step, q.2.2.2.2.1],
          step ≤ steps.length ∧ q.2.1 = step + 1 ∧ q.2.2.1 < s.length ∧ q.2.2.2.1 < t.length ∧
          q.2.2.2.2.2.length = outCap ∧
          simSumPathModel s t steps bound =
            (simSumPathAux s t bound q.2.2.1 q.2.2.2.1 (steps.drop step)).map
              (q.2.2.2.2.2.take q.2.1 ++ ·),
          80 * (steps.length - step) + 25,
          [Assn.list ps s, Assn.list pt t, Assn.list psteps steps, Assn.list po q.2.2.2.2.2]⟩)
      with ⟨vCur, kCur, iCur, jCur, dCur, outCur⟩
    · have hdrop_cons : steps.drop step = steps[step]'hhi :: steps.drop (step + 1) :=
        List.drop_eq_getElem_cons hhi
      have htake_set : ∀ x : ℕ,
          (outCur.set (step + 1) x).take (step + 2) = outCur.take (step + 1) ++ [x] := fun x => by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), List.getElem_set_self,
          List.take_set_of_le (le_refl _)]
        simp
      have hfinish_some : ∀ (h1 : iCur + 1 = s.length) (h2 : jCur + 1 = t.length),
          simSumPathModel s t steps bound = some (outCur.take (step + 1)) := fun h1 h2 => by
        rw [hinv_5, hdrop_cons, hinv_1]
        simp [simSumPathAux, h1, h2]
      have hnone_of : simSumPathAux s t bound iCur jCur (steps.drop step) = none →
          simSumPathModel s t steps bound = none := fun hn => by
        rw [hinv_5, hn]; rfl
      have hout_split : Assn.list po outCur =
          Assn.list po (outCur.take (step + 1)) * Assn.list (po + (step + 1)) (outCur.drop (step + 1)) := by
        conv_lhs => rw [← List.take_append_drop (step + 1) outCur]
        rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
      sep_step -- if i + 1 == ls
      · sep_step -- if j + 1 == lt
        · have hsome := hfinish_some hcond_1 hcond_2
          sep_apply hout_split
          sep_run
          · exact hret_some _ (step + 1) outCur (by wr_omega) (by wr_omega) hinv_4 hsome
          · rw [hsome, hinv_1]; simp [hinv_4]; wr_omega
        · -- `i + 1 = ls`, `j + 1 < lt`: only `d = 1` can succeed
          have hnotend : ¬ (iCur + 1 = s.length ∧ jCur + 1 = t.length) := fun hh => hcond_2 hh.2
          sep_step -- skip
          sep_step -- d := mem[steps + step]
          sep_step -- if d == 0
          · have hno : simSumPathModel s t steps bound = none := hnone_of (by
              rw [hdrop_cons]; simp [simSumPathAux, hnotend, show steps[step]'hhi = 0 by wr_omega,
                show ¬ (iCur + 1 < s.length) by wr_omega])
            sep_run
            · exact hret_none _ outCur (by wr_omega) hinv_4 hno
            · rw [hno]; rfl
          · sep_step -- if d == 1
            · have hj_lt : jCur + 1 < t.length := by wr_omega
              have hv_w : s[iCur]'hinv_2 + t[jCur + 1]'hj_lt < 2 ^ w :=
                h_4 _ (List.getElem_mem hinv_2) _ (List.getElem_mem hj_lt)
              sep_step -- if j + 1 < lt (true; false branch closed automatically)
              sep_step -- j := j + 1
              sep_step -- v := mem[s + i] + mem[t + j]
              sep_step -- if bound < v
              · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                  rw [hdrop_cons]; simp only [simSumPathAux, hnotend,
                    show steps[step]'hhi = 1 by wr_omega, Nat.one_ne_zero, ↓reduceIte,
                    List.getD_eq_getElem _ _ hinv_2, List.getD_eq_getElem _ _ hj_lt,
                    show ¬ (s[iCur]'hinv_2 + t[jCur + 1]'hj_lt ≤ bound) by wr_omega, and_false])
                sep_run
                · exact hret_none _ outCur (by wr_omega) hinv_4 hno
                · rw [hno]; rfl
              · sep_run
                rw [hinv_5, hdrop_cons, hinv_1, htake_set]
                simp only [simSumPathAux, hnotend,
                  show steps[step]'hhi = 1 by wr_omega, Nat.one_ne_zero, ↓reduceIte, hj_lt,
                  List.getD_eq_getElem _ _ hinv_2, List.getD_eq_getElem _ _ hj_lt,
                  show s[iCur]'hinv_2 + t[jCur + 1]'hj_lt ≤ bound by wr_omega, and_self, Option.map_map]
                congr 1; funext tl; simp [List.append_assoc, hv_1]
            · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                rw [hdrop_cons]; simp [simSumPathAux, hnotend,
                  show steps[step]'hhi ≠ 0 by wr_omega, show steps[step]'hhi ≠ 1 by wr_omega,
                  show ¬ (iCur + 1 < s.length) by wr_omega])
              sep_run
              · exact hret_none _ outCur (by wr_omega) hinv_4 hno
              · rw [hno]; rfl
      · -- `i + 1 < ls`:
        have hi_lt : iCur + 1 < s.length := by wr_omega
        have hnotend : ¬ (iCur + 1 = s.length ∧ jCur + 1 = t.length) := fun hh => hcond_1 hh.1
        sep_step -- skip
        sep_step -- d := mem[steps + step]
        sep_step -- if d == 0
        · have hv_w : s[iCur + 1]'hi_lt + t[jCur]'hinv_3 < 2 ^ w :=
            h_4 _ (List.getElem_mem hi_lt) _ (List.getElem_mem hinv_3)
          sep_step -- if i + 1 < ls (true; false branch closed automatically)
          sep_step -- i := i + 1
          sep_step -- v := mem[s + i] + mem[t + j]
          sep_step -- if bound < v
          · have hno : simSumPathModel s t steps bound = none := hnone_of (by
              rw [hdrop_cons]; simp only [simSumPathAux, hnotend,
                show steps[step]'hhi = 0 by wr_omega, ↓reduceIte,
                List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hinv_3,
                show ¬ (s[iCur + 1]'hi_lt + t[jCur]'hinv_3 ≤ bound) by wr_omega, and_false])
            sep_run
            · exact hret_none _ outCur (by wr_omega) hinv_4 hno
            · rw [hno]; rfl
          · sep_run
            rw [hinv_5, hdrop_cons, hinv_1, htake_set]
            simp only [simSumPathAux, hnotend,
              show steps[step]'hhi = 0 by wr_omega, ↓reduceIte, hi_lt,
              List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hinv_3,
              show s[iCur + 1]'hi_lt + t[jCur]'hinv_3 ≤ bound by wr_omega, and_self, Option.map_map]
            congr 1; funext tl; simp [List.append_assoc, hv_1]
        · sep_step -- if d == 1
          · sep_step -- if j + 1 < lt
            · have hv_w : s[iCur]'hinv_2 + t[jCur + 1]'hcond_4 < 2 ^ w :=
                h_4 _ (List.getElem_mem hinv_2) _ (List.getElem_mem hcond_4)
              sep_step -- j := j + 1
              sep_step -- v := mem[s + i] + mem[t + j]
              sep_step -- if bound < v
              · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                  rw [hdrop_cons]; simp only [simSumPathAux, hnotend,
                    show steps[step]'hhi = 1 by wr_omega, Nat.one_ne_zero, ↓reduceIte,
                    List.getD_eq_getElem _ _ hinv_2, List.getD_eq_getElem _ _ hcond_4,
                    show ¬ (s[iCur]'hinv_2 + t[jCur + 1]'hcond_4 ≤ bound) by wr_omega, and_false])
                sep_run
                · exact hret_none _ outCur (by wr_omega) hinv_4 hno
                · rw [hno]; rfl
              · sep_run
                rw [hinv_5, hdrop_cons, hinv_1, htake_set]
                simp only [simSumPathAux, hnotend,
                  show steps[step]'hhi = 1 by wr_omega, Nat.one_ne_zero, ↓reduceIte, hcond_4,
                  List.getD_eq_getElem _ _ hinv_2, List.getD_eq_getElem _ _ hcond_4,
                  show s[iCur]'hinv_2 + t[jCur + 1]'hcond_4 ≤ bound by wr_omega, and_self, Option.map_map]
                congr 1; funext tl; simp [List.append_assoc, hv_1]
            · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                rw [hdrop_cons]; simp [simSumPathAux, hnotend,
                  show steps[step]'hhi = 1 by wr_omega,
                  show ¬ (jCur + 1 < t.length) by wr_omega])
              sep_run
              · exact hret_none _ outCur (by wr_omega) hinv_4 hno
              · rw [hno]; rfl
          · sep_step -- if i + 1 < ls (true; false branch closed automatically)
            sep_step -- if j + 1 < lt
            · have hv_w : s[iCur + 1]'hi_lt + t[jCur + 1]'hcond_5 < 2 ^ w :=
                h_4 _ (List.getElem_mem hi_lt) _ (List.getElem_mem hcond_5)
              sep_step -- i := i + 1
              sep_step -- j := j + 1
              sep_step -- v := mem[s + i] + mem[t + j] (load 1 / eval)
              sep_step -- v := mem[s + i] + mem[t + j] (load 2 / store)
              sep_step -- if bound < v
              · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                  rw [hdrop_cons]; simp only [simSumPathAux, hnotend,
                    show steps[step]'hhi ≠ 0 by wr_omega, show steps[step]'hhi ≠ 1 by wr_omega, ↓reduceIte,
                    List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hcond_5,
                    show ¬ (s[iCur + 1]'hi_lt + t[jCur + 1]'hcond_5 ≤ bound) by wr_omega, and_false])
                sep_run
                · exact hret_none _ outCur (by wr_omega) hinv_4 hno
                · rw [hno]; rfl
              · sep_run
                rw [hinv_5, hdrop_cons, hinv_1, htake_set]
                simp only [simSumPathAux, hnotend,
                  show steps[step]'hhi ≠ 0 by wr_omega, show steps[step]'hhi ≠ 1 by wr_omega, ↓reduceIte,
                  hi_lt, hcond_5,
                  List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hcond_5,
                  show s[iCur + 1]'hi_lt + t[jCur + 1]'hcond_5 ≤ bound by wr_omega, and_self, Option.map_map]
                congr 1; funext tl; simp [List.append_assoc, hv_1]
            · have hno : simSumPathModel s t steps bound = none := hnone_of (by
                rw [hdrop_cons]; simp [simSumPathAux, hnotend,
                  show steps[step]'hhi ≠ 0 by wr_omega, show steps[step]'hhi ≠ 1 by wr_omega,
                  show ¬ (jCur + 1 < t.length) by wr_omega])
              sep_run
              · exact hret_none _ outCur (by wr_omega) hinv_4 hno
              · rw [hno]; rfl
    · -- Loop exit (`step = steps.length`): check if `(iCur + 1 == ls ∧ jCur + 1 == lt)`!
      rw [List.drop_length] at hinv_5
      sep_step -- if i + 1 == ls
      · sep_step -- if j + 1 == lt
        · have hsome : simSumPathModel s t steps bound = some (outCur.take (steps.length + 1)) := by
            rw [hinv_5, hinv_1]; simp [simSumPathAux, hcond_1, hcond_2]
          have hout_split : Assn.list po outCur =
              Assn.list po (outCur.take (steps.length + 1)) *
              Assn.list (po + (steps.length + 1)) (outCur.drop (steps.length + 1)) := by
            conv_lhs => rw [← List.take_append_drop (steps.length + 1) outCur]
            rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
          sep_apply hout_split
          sep_run
          · exact hret_some _ (steps.length + 1) outCur (by wr_omega) (by wr_omega) hinv_4 hsome
          · rw [hsome, hinv_1]; simp [hinv_4]; wr_omega
        · have hno : simSumPathModel s t steps bound = none := by
            rw [hinv_5]; simp [simSumPathAux, hcond_2]
          sep_run
          · exact hret_none _ outCur (by wr_omega) hinv_4 hno
          · rw [hno]; rfl
      · have hno : simSumPathModel s t steps bound = none := by
          rw [hinv_5]; simp [simSumPathAux, hcond_1]
        sep_run
        · exact hret_none _ outCur (by wr_omega) hinv_4 hno
        · rw [hno]; rfl
    · -- Loop entry invariant:
      unfold simSumPathModel
      simp only [h, h_1, hbd0, and_self, ↓reduceIte, List.drop_zero]
      have htk1 : (out0.set 0 (s[0]'h + t[0]'h_1)).take 1 = [s.getD 0 0 + t.getD 0 0] := by
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; wr_omega),
          List.getElem_set_self, Option.toList_some,
          List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h_1]
      rw [hv, htk1]
      congr 1

theorem simSumPath_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some simSumPath) :
    Meets w p f ((simSumPathSpec w).withCost fun x _ => 95 * x.2.2.1.length + 60) := by
  refine (simSumPath_meets_list hp).conseq
    (fun ⟨s, t, steps, bound, outCap⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, simSumPathSpec, simSumPathSpecList, Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun ps => Assn.iSup_le_iff'.mpr fun pt =>
    Assn.iSup_le_iff'.mpr fun psteps => Assn.iSup_le_iff'.mpr fun po =>
      Assn.iSup_le_iff'.mpr fun out0 => ?_
  refine le_trans (le_of_eq (show _ =
      ⌜out0.length = outCap⌝ *
        (⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
          0 < s.length ∧ 0 < t.length ∧ steps.length + 1 ≤ outCap ∧
          steps.length + 1 < 2 ^ w ∧ (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
          Assn.list ps s * Assn.list pt t * Assn.list psteps steps * Assn.list po out0 *
          ($ (95 * steps.length + 60))) by ac_rfl)) ?_
  refine Assn.pure_mul_le.mpr fun hout0 => ?_
  refine Assn.le_iSup_of ps (Assn.le_iSup_of pt (Assn.le_iSup_of psteps
    (Assn.le_iSup_of po (Assn.le_iSup_of out0 ?_))))
  rw [show ⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
      0 < s.length ∧ 0 < t.length ∧ steps.length + 1 ≤ outCap ∧
      steps.length + 1 < 2 ^ w ∧ (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 1 < 2 ^ w ∧
      out0.length = outCap⌝ =
      ⌜args = [ps, s.length, pt, t.length, psteps, steps.length, bound, po] ∧
      0 < s.length ∧ 0 < t.length ∧ steps.length + 1 ≤ outCap ∧
      steps.length + 1 < 2 ^ w ∧ (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 1 < 2 ^ w⌝ by
    congr 1; exact propext (by simp [hout0])]
  rw [show (95 * steps.length + 60 : ℤ) = ↑(95 * steps.length + 60) by push_cast; ring]
  exact le_trans (Assn.le_mul_gc _) (le_of_eq (by ac_rfl))

/-- Word-RAM decision procedure for `u ∈ typicalSums s t bound`: enumerates all ternary step
codes of length `ls + lt - 2` via `odoNext`, simulates each path via `simSumPath`, reduces via
`typSeq`, and compares with `u` via `equal`. -/
wram_def inTypSums (fillP odoNextP simP typSeqP eqP : ℕ)
    (s, ls, t, lt, u, lu, bound, steps, bounds, raw, tmp, typ) {
  if ls == 0 {
    if lt == 0 {
      if lu == 0 { return 1 } else { return 0 }
    } else { return 0 }
  } else {
    if lt == 0 {
      return 0
    } else {
      nSteps := ls + lt - 2
      _r := fillP(steps, nSteps, 0)
      _r := fillP(bounds, nSteps, 3)
      running := 1
      while running {
        k := simP(s, ls, t, lt, steps, nSteps, bound, raw)
        if 0 < k {
          m := typSeqP(raw, k, tmp, typ)
          if m == lu {
            eq := eqP(typ, u, lu)
            if eq { return 1 }
          }
        }
        running := odoNextP(steps, bounds, nSteps)
      }
      return 0
    }
  }
}

/-- Specification of `inTypSums`: decides `u ∈ typicalSums s t bound` in
`O(3 ^ (s.length + t.length - 2) * (s.length + t.length + 1) ^ 2)` using five scratch arrays
of lengths `nSteps, nSteps, nSteps + 1, nSteps + 1, nSteps + 3` (`nSteps = ls + lt - 2`). -/
def inTypSumsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (s, t, u, bound) args =>
    let nSteps := s.length + t.length - 2
    ⨆ (ps : ℕ) (pt : ℕ) (pu : ℕ) (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [ps, s.length, pt, t.length, pu, u.length, bound, psteps, pbounds, praw, ptmp, ptyp] ∧
        s.length + t.length + 3 < 2 ^ w ∧
        (∀ x ∈ s, ∀ y ∈ t, x + y < 2 ^ w) ∧ 3 < 2 ^ w⌝ *
        Assn.list ps s * Assn.list pt t * Assn.list pu u *
        Assn.block psteps nSteps * Assn.block pbounds nSteps *
        Assn.block praw (nSteps + 1) * Assn.block ptmp (nSteps + 1) *
        Assn.block ptyp (nSteps + 3)
  post := fun (s, t, u, bound) args r =>
    let nSteps := s.length + t.length - 2
    ⨆ (ps : ℕ) (pt : ℕ) (pu : ℕ) (psteps : ℕ) (pbounds : ℕ) (praw : ℕ) (ptmp : ℕ) (ptyp : ℕ),
      ⌜args = [ps, s.length, pt, t.length, pu, u.length, bound, psteps, pbounds, praw, ptmp, ptyp] ∧
        r = if u ∈ typicalSums s t bound then 1 else 0⌝ *
        Assn.list ps s * Assn.list pt t * Assn.list pu u *
        Assn.block psteps nSteps * Assn.block pbounds nSteps *
        Assn.block praw (nSteps + 1) * Assn.block ptmp (nSteps + 1) *
        Assn.block ptyp (nSteps + 3)

private lemma list_join_block {p n : ℕ} {xs : List ℕ} {k : ℕ} (hk : xs.length = k) (hle : k ≤ n) :
    Assn.list p xs * Assn.block (p + k) (n - k) ≤ Assn.block p n := by
  rw [Assn.block, Assn.mul_iSup]
  refine Assn.iSup_le_iff'.mpr fun rest => ?_
  rw [mul_left_comm, Assn.pure_mul_le]
  intro hrest
  rw [← hk, ← Assn.list_append]
  exact Assn.list_le_block (by simp [hk, hrest]; wr_omega)

private lemma fill_block_meets {w : ℕ} {p : Program} {f : ℕ} {T : ℕ → ℕ}
    (hf : Meets w p f ((fillSpec w).withCost fun x _ => T x.1.length)) :
    Meets w p f ({
      pre := fun (n, v) args =>
        ⨆ a : ℕ, ⌜args = [a, n, v] ∧ 1 < 2 ^ w⌝ * Assn.block a n * ($ (T n))
      post := fun (n, v) args r =>
        ⨆ a : ℕ, ⌜args = [a, n, v] ∧ r = 0⌝ * Assn.list a (List.replicate n v)
    } : Spec (ℕ × ℕ)) := by
  rcases hf with ⟨body, hbody, htri⟩
  refine ⟨body, hbody, fun ⟨n, v⟩ args => ?_⟩
  have h1 : Tri w p (fun ρ => ⨆ l : List ℕ, ⌜l.length = n⌝ *
      (⌜ρ = argRegs args⌝ * (⨆ a : ℕ, ⌜args = [a, n, v] ∧ 1 < 2 ^ w⌝ * Assn.list a l * ($ (T n)))))
      body (fun o _ => ⨆ a : ℕ, ⌜args = [a, n, v] ∧ o.value = 0⌝ * Assn.list a (List.replicate n v)) := by
    refine Tri.exists_pre fun l => Tri.pure_pre fun hl => ?_
    subst hl
    exact (htri (l, v) args).mono_pre fun ρ => by
      simp only [Spec.withCost, fillSpec, Assn.mul_iSup, Assn.iSup_mul]; exact le_rfl
  exact h1.mono_pre fun ρ => by
    simp only [Assn.block, Assn.mul_iSup, Assn.iSup_mul]
    refine Assn.iSup_le_iff'.mpr fun a => Assn.iSup_le_iff'.mpr fun l => ?_
    exact Assn.le_iSup_of l (Assn.le_iSup_of a (le_of_eq (by ac_rfl)))

set_option maxHeartbeats 600000 in
theorem inTypSums_meets {w : ℕ} {p : Program} {f fillP odoNextP simP typSeqP eqP : ℕ}
    {Tfill Todo Tsim Ttyp Teq : ℕ → ℕ}
    (hp : p.procs[f]? = some (inTypSums fillP odoNextP simP typSeqP eqP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => Tfill x.1.length))
    (hodo : Meets w p odoNextP ((odoNextSpec w).withCost fun x _ => Todo x.1.length))
    (hsim : Meets w p simP ((simSumPathSpec w).withCost fun x _ => Tsim x.2.2.1.length))
    (htyp : Meets w p typSeqP ((typSeqSpec w).withCost fun x _ => Ttyp x.1.length))
    (heq : Meets w p eqP ((equalSpec w).withCost fun x _ => Teq x.1.length))
    (htyp_mono : ∀ m n, m ≤ n → Ttyp m ≤ Ttyp n)
    (heq_mono : ∀ m n, m ≤ n → Teq m ≤ Teq n) :
    Meets w p f ((inTypSumsSpec w).withCost fun x _ =>
      let nSteps := x.1.length + x.2.1.length - 2
      2 * Tfill nSteps +
        3 ^ nSteps * (Tsim nSteps + Ttyp (nSteps + 1) + Teq (nSteps + 1) + Todo nSteps + 70) + 60) := by
  have hfillB := fill_block_meets hfill
  sep_enter ⟨s, t, u, bound⟩
  sep_words
  let N := s.length + t.length - 2
  sep_step -- if ls == 0
  · sep_step -- if lt == 0
    · sep_step -- if lu == 0
      · have hs0 : s = [] := List.eq_nil_of_length_eq_zero hcond
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero hcond_1
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero hcond_2
        subst hs0 ht0 hu0
        sep_run
        simp [typicalSums, rawSeqSums, typicalSeq]
      · have hs0 : s = [] := List.eq_nil_of_length_eq_zero hcond
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero hcond_1
        subst hs0 ht0
        sep_run
        have hne : u ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hcond_2)
        simp [typicalSums, rawSeqSums, typicalSeq, hne]
    · have hs0 : s = [] := List.eq_nil_of_length_eq_zero hcond
      subst hs0
      have htne : t ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hcond_1)
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil htne
      sep_run
      simp [typicalSums, rawSeqSums]
  · sep_step -- if lt == 0
    · have ht0 : t = [] := List.eq_nil_of_length_eq_zero hcond_1
      subst ht0
      have hsne : s ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hcond)
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hsne
      sep_run
      simp [typicalSums, rawSeqSums]
    · have hs_pos : 0 < s.length := Nat.pos_of_ne_zero hcond
      have ht_pos : 0 < t.length := Nat.pos_of_ne_zero hcond_1
      let bs := List.replicate N 3
      have hbs_prod : bs.prod = 3 ^ N := List.prod_replicate N 3
      have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb => by simp [bs] at hb; wr_omega
      have h0_valid : OdoValid (List.replicate N 0) bs :=
        ⟨by simp [bs], fun i hi => by simp [bs]⟩
      have h0_val : odoVal (List.replicate N 0) bs = 0 := by
        simpa [bs] using odoVal_replicate_zero bs
      let stepCost := Tsim N + Ttyp (N + 1) + Teq (N + 1) + Todo N + 70
      sep_step -- nSteps := ls + lt - 2
      have hnSteps_eq : nSteps = N := by assumption
      subst hnSteps_eq
      sep_step -- fillP(steps, nSteps, 0)
      sep_step -- fillP(bounds, nSteps, 3)
      sep_step -- running := 1
      sep_while (fun q : ℕ × List ℕ × ℕ × ℕ × ℕ =>
          (⟨[ps, s.length, pt, t.length, pu, u.length, bound, psteps, pbounds, praw, ptmp, ptyp,
            N, 0, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2],
            OdoValid q.2.1 bs ∧ (q.1 = 0 ∨ q.1 = 1) ∧
            (q.1 = 1 → ∀ v' < odoVal q.2.1 bs,
              ∀ c, simSumPathModel s t (odoDecode v' bs) bound = some c → typicalSeq c ≠ u) ∧
            (q.1 = 0 → ∀ v' < 3 ^ N,
              ∀ c, simSumPathModel s t (odoDecode v' bs) bound = some c → typicalSeq c ≠ u),
            (if q.1 = 1 then (3 ^ N - odoVal q.2.1 bs) * stepCost else 0) + 15,
            [Assn.list ps s, Assn.list pt t, Assn.list pu u,
              Assn.list psteps q.2.1, Assn.list pbounds bs,
              Assn.block praw (N + 1), Assn.block ptmp (N + 1), Assn.block ptyp (N + 3)]⟩ : SInv))
        (fun q => if q.1 = 1 then 3 ^ N - odoVal q.2.1 bs else 0)
        from (1, List.replicate N 0, 0, 0, 0) with ⟨running, curSteps, kCur, mCur, eqCur⟩
      · have hrun1 : running = 1 := by wr_omega
        subst hrun1
        have hv_lt : odoVal curSteps bs < 3 ^ N := hbs_prod ▸ odoVal_lt_prod hinv
        have hcur_len : curSteps.length = N := by simpa [bs] using hinv.1
        have hmul_step : (3 ^ N - odoVal curSteps bs) * stepCost =
            stepCost + (3 ^ N - (odoVal curSteps bs + 1)) * stepCost := by
          conv_lhs => rw [show 3 ^ N - odoVal curSteps bs =
            1 + (3 ^ N - (odoVal curSteps bs + 1)) by wr_omega]
          rw [Nat.add_mul, Nat.one_mul]
        have hmul_step_z : ((3 ^ N - odoVal curSteps bs : ℕ) : ℤ) * (stepCost : ℤ) =
            (stepCost : ℤ) + ((3 ^ N - (odoVal curSteps bs + 1) : ℕ) : ℤ) * (stepCost : ℤ) := by
          exact_mod_cast hmul_step
        have hodo_inv : ∀ (running : ℕ),
            running = (if (odoNextModel curSteps bs).1 = true then 1 else 0) →
            (∀ c', simSumPathModel s t curSteps bound = some c' → typicalSeq c' ≠ u) →
            (running = 0 ∨ running = 1) ∧
            (running = 1 → ∀ v' < odoVal (odoNextModel curSteps bs).2 bs,
              ∀ c', simSumPathModel s t (odoDecode v' bs) bound = some c' → typicalSeq c' ≠ u) ∧
            (running = 0 → ∀ v' < 3 ^ N,
              ∀ c', simSumPathModel s t (odoDecode v' bs) bound = some c' → typicalSeq c' ≠ u) ∧
            (if running = 1 then 3 ^ N - odoVal (odoNextModel curSteps bs).2 bs else 0) <
              3 ^ N - odoVal curSteps bs := by
          intro running hrun hcur_ne
          have hodo_spec := odoNextModel_spec hinv
          cases hr : (odoNextModel curSteps bs).1 with
          | true =>
            have hrun1 : running = 1 := by simpa [hr] using hrun
            have hval_inc : odoVal (odoNextModel curSteps bs).2 bs = odoVal curSteps bs + 1 :=
              hodo_spec.2.2.1 hr
            refine ⟨Or.inr hrun1, ?_, by simp [hrun1], by simp [hrun1, hval_inc]; wr_omega⟩
            intro _ v' hv' c' hc'
            rw [hval_inc] at hv'
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv') with hlt | rfl
            · exact hinv_2 rfl v' hlt c' hc'
            · have hdec : odoDecode (odoVal curSteps bs) bs = curSteps := by
                have hd := odoDecode_valid hbs_pos (hbs_prod ▸ hv_lt)
                exact odoVal_injective hd hinv (odoVal_odoDecode hbs_pos (hbs_prod ▸ hv_lt))
              rw [hdec] at hc'
              exact hcur_ne c' hc'
          | false =>
            have hrun0 : running = 0 := by simpa [hr] using hrun
            have hval_end : odoVal curSteps bs + 1 = 3 ^ N := by
              rw [← hbs_prod]; exact (hodo_spec.2.2.2 hr).2
            refine ⟨Or.inl hrun0, by simp [hrun0], ?_, by simp [hrun0]; wr_omega⟩
            intro _ v' hv' c' hc'
            rcases Nat.lt_or_eq_of_le (show v' ≤ odoVal curSteps bs by wr_omega) with hlt | rfl
            · exact hinv_2 rfl v' hlt c' hc'
            · have hdec : odoDecode (odoVal curSteps bs) bs = curSteps := by
                have hd := odoDecode_valid hbs_pos (hbs_prod ▸ hv_lt)
                exact odoVal_injective hd hinv (odoVal_odoDecode hbs_pos (hbs_prod ▸ hv_lt))
              rw [hdec] at hc'
              exact hcur_ne c' hc'
        have hodo_cred : ∀ (running : ℕ),
            running = (if (odoNextModel curSteps bs).1 = true then 1 else 0) →
            ((if running = 1 then
                (3 ^ N - odoVal (odoNextModel curSteps bs).2 bs) * stepCost else 0 : ℕ) : ℤ) ≤
              ((3 ^ N - (odoVal curSteps bs + 1) : ℕ) : ℤ) * (stepCost : ℤ) := by
          intro running hrun
          have hodo_spec := odoNextModel_spec hinv
          cases hr : (odoNextModel curSteps bs).1 with
          | true =>
            have hrun1 : running = 1 := by simpa [hr] using hrun
            have hval_inc : odoVal (odoNextModel curSteps bs).2 bs = odoVal curSteps bs + 1 :=
              hodo_spec.2.2.1 hr
            simp only [hrun1, ↓reduceIte, hval_inc, Nat.cast_mul]; exact le_rfl
          | false =>
            have hrun0 : running = 0 := by simpa [hr] using hrun
            simp only [hrun0, Nat.zero_ne_one, ↓reduceIte, Nat.cast_zero]; positivity
        sep_step -- k := simP(s, ls, t, lt, steps, nSteps, bound, raw)
        cases hsim_res : simSumPathModel s t curSteps bound with
        | none =>
          simp only [hsim_res] at hk ⊢
          simp only [Option.elim] at hk
          have hcur_ne : ∀ c', simSumPathModel s t curSteps bound = some c' → typicalSeq c' ≠ u := by
            intro c' hc'; rw [hsim_res] at hc'; cases hc'
          sep_run
          all_goals first
            | (have hcr := hodo_cred running (by assumption)
               rw [hcur_len]
               simp only [↓reduceIte, stepCost] at hmul_step_z hcr ⊢
               push_cast at hmul_step_z hcr ⊢; wr_linarith)
            | exact (odoNextModel_spec hinv).1
            | exact (hodo_inv running (by assumption) hcur_ne).1
            | exact (hodo_inv running (by assumption) hcur_ne).2.1
            | exact (hodo_inv running (by assumption) hcur_ne).2.2.1
            | exact (hodo_inv running (by assumption) hcur_ne).2.2.2
        | some c =>
          simp only [hsim_res] at hk ⊢
          simp only [Option.elim] at hk
          have ⟨hc_pos, hc_le'⟩ := simSumPathModel_length_le hsim_res
          have hc_le : c.length ≤ N + 1 := by wr_omega
          have htyp_le : Ttyp c.length ≤ Ttyp (N + 1) := htyp_mono _ _ hc_le
          have htyp_z : (Ttyp c.length : ℤ) ≤ (Ttyp (N + 1) : ℤ) := by exact_mod_cast htyp_le
          have hts_len : (typicalSeq c).length ≤ c.length := typicalSeq_length_le_self c
          have hts_le : (typicalSeq c).length ≤ N + 1 := by wr_omega
          have hbl_raw : Assn.list praw c * Assn.block (praw + c.length) (N + 1 - c.length) ≤
              Assn.block praw (N + 1) := list_join_block rfl hc_le
          have hbl_typ : Assn.list ptyp (typicalSeq c) *
              Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length) ≤
              Assn.block ptyp (N + 3) := list_join_block rfl (by wr_omega)
          have hbl_rt : (Assn.block (praw + c.length) (N + 1 - c.length) *
                (Assn.list praw c *
                  (Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length) *
                    Assn.list ptyp (typicalSeq c)))) ≤
              Assn.block praw (N + 1) * Assn.block ptyp (N + 3) := by
            refine le_trans (le_of_eq (show _ =
                (Assn.list praw c * Assn.block (praw + c.length) (N + 1 - c.length)) *
                (Assn.list ptyp (typicalSeq c) *
                  Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length)) by ac_rfl)) ?_
            exact Assn.mul_le_mul_of_le hbl_raw hbl_typ
          have hbl_rt2 : (Assn.block (praw + c.length) (N + 1 - c.length) *
                (Assn.list praw c *
                  (Assn.list ptyp (typicalSeq c) *
                    Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length)))) ≤
              Assn.block praw (N + 1) * Assn.block ptyp (N + 3) :=
            le_trans (le_of_eq (by ac_rfl)) hbl_rt
          sep_step -- if 0 < k (true; false branch closed automatically)
          sep_step -- m := typSeqP(raw, k, tmp, typ)
          have heq_le : Teq (typicalSeq c).length ≤ Teq (N + 1) := heq_mono _ _ hts_le
          have heq_z : (Teq (typicalSeq c).length : ℤ) ≤ (Teq (N + 1) : ℤ) := by exact_mod_cast heq_le
          by_cases hts_eq_u : typicalSeq c = u
          · have hu_mem : u ∈ typicalSums s t bound := by
              obtain ⟨hraw, hbd⟩ := simSumPathModel_sound hsim_res
              exact mem_typicalSums_iff.mpr ⟨c, rawSeqSums_sound hraw, hbd, hts_eq_u.symm⟩
            have hlen_u : (typicalSeq c).length = u.length := congrArg List.length hts_eq_u
            have hite1 : (if typicalSeq c = u then 1 else 0) = 1 := by simp [hts_eq_u]
            have hbl_steps : Assn.list psteps curSteps ≤ Assn.block psteps N :=
              Assn.list_le_block hcur_len
            have hbl_bs : Assn.list pbounds bs ≤ Assn.block pbounds N :=
              Assn.list_le_block (by simp [bs])
            have hbl_all : (Assn.list pbounds bs *
                  (Assn.list psteps curSteps *
                    (Assn.block (praw + c.length) (N + 1 - c.length) *
                      (Assn.list praw c *
                        (Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length) *
                          Assn.list ptyp (typicalSeq c)))))) ≤
                Assn.block psteps N * (Assn.block pbounds N * (Assn.block praw (N + 1) * Assn.block ptyp (N + 3))) :=
              le_trans (le_of_eq (show _ =
                  (Assn.list psteps curSteps * Assn.list pbounds bs) *
                    (Assn.block (praw + c.length) (N + 1 - c.length) *
                      (Assn.list praw c *
                        (Assn.block (ptyp + (typicalSeq c).length) (N + 3 - (typicalSeq c).length) *
                          Assn.list ptyp (typicalSeq c)))) by ac_rfl))
                (le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hbl_steps hbl_bs) hbl_rt)
                  (le_of_eq (by ac_rfl)))
            sep_run
            all_goals first
              | wr_omega
              | (rw [mul_comm]
                 exact Assn.mul_le_mul_of_le hbl_all (Assn.credits_le_gc (by
                   have hpos_rem : (0 : ℤ) ≤ ((3 ^ N - (odoVal curSteps bs + 1) : ℕ) : ℤ) * (stepCost : ℤ) := by positivity
                   rw [hcur_len]
                   simp only [↓reduceIte, stepCost] at hmul_step_z hpos_rem ⊢
                   push_cast at hmul_step_z hpos_rem ⊢; wr_linarith)))
          · have hcur_ne : ∀ c', simSumPathModel s t curSteps bound = some c' → typicalSeq c' ≠ u := by
              intro c' hc'; rw [hsim_res] at hc'; cases hc'; exact hts_eq_u
            have hite0 : (if typicalSeq c = u then 1 else 0) = 0 := by simp [hts_eq_u]
            sep_run
            all_goals first
              | wr_omega
              | (rw [mul_comm]
                 exact Assn.mul_le_mul_of_le hbl_rt (Assn.credits_le_gc (by
                   have hcr := hodo_cred running (by assumption)
                   rw [hcur_len]
                   simp only [↓reduceIte, stepCost] at hmul_step_z hcr ⊢
                   push_cast at hmul_step_z hcr ⊢; wr_linarith)))
              | (rw [mul_comm]
                 exact Assn.mul_le_mul_of_le hbl_rt2 (Assn.credits_le_gc (by
                   have hcr := hodo_cred running (by assumption)
                   rw [hcur_len]
                   simp only [↓reduceIte, stepCost] at hmul_step_z hcr ⊢
                   push_cast at hmul_step_z hcr ⊢; wr_linarith)))
              | exact (odoNextModel_spec hinv).1
              | exact (hodo_inv running (by assumption) hcur_ne).1
              | exact (hodo_inv running (by assumption) hcur_ne).2.1
              | exact (hodo_inv running (by assumption) hcur_ne).2.2.1
              | exact (hodo_inv running (by assumption) hcur_ne).2.2.2
      · -- Loop exit (`running = 0`): no path matched, so `u ∉ typicalSums s t bound`!
        have hnot_mem : u ∉ typicalSums s t bound := by
          intro hmem
          obtain ⟨c, hseq, hbd, hu_eq⟩ := mem_typicalSums_iff.mp hmem
          obtain ⟨a, b, ha, hb, hlen, rfl⟩ := hseq
          obtain ⟨c', hc'_raw, hext⟩ := rawSeqSums_complete ha hb hlen
          have hbd' : ∀ x ∈ c', x ≤ bound := fun x hx => hbd x ((isExtension_mem_iff hext x).mpr hx)
          obtain ⟨steps', hv', hsim'⟩ := simSumPathModel_complete hs_pos ht_pos hc'_raw hbd'
          have hv'_lt : odoVal steps' bs < 3 ^ N := hbs_prod ▸ odoVal_lt_prod hv'
          have hdec : odoDecode (odoVal steps' bs) bs = steps' := by
            have hd := odoDecode_valid hbs_pos (hbs_prod ▸ hv'_lt)
            exact odoVal_injective hd hv' (odoVal_odoDecode hbs_pos (hbs_prod ▸ hv'_lt))
          have hne := hinv_3 rfl (odoVal steps' bs) hv'_lt c' (by rwa [hdec])
          exact hne (by rw [← typicalSeq_of_isExtension hext, hu_eq])
        have hcur_len : curSteps.length = N := by simpa [bs] using hinv.1
        have hbl_steps : Assn.list psteps curSteps ≤ Assn.block psteps N :=
          Assn.list_le_block hcur_len
        have hbl_bs : Assn.list pbounds bs ≤ Assn.block pbounds N :=
          Assn.list_le_block (by simp [bs])
        sep_run
        rw [mul_comm]
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hbl_steps hbl_bs)
          (Assn.credits_le_gc (by wr_omega))
      · simp only [h0_val, Nat.sub_zero, ↓reduceIte, stepCost, N]; push_cast; wr_linarith

end WramTypicalSums

/-! ## Section 6: Composed Word-RAM module `typSeqMod` -/

section TypSeqModule

/-- Composed deterministic Word-RAM module providing `odoNext`, `extLe`, extrema scans,
`typLeft`, `typRight`, `typSeq`, `simSumPath`, and `inTypSums` (links with `WordRAM.Std.arrayMod`). -/
def typSeqMod : Module String :=
  ⟨[
    ("odoNext", fun _ => odoNext),
    ("extLeRow", fun _ => extLeRow),
    ("extLe", fun i => extLe (i "extLeRow")),
    ("firstMin", fun _ => firstMin),
    ("lastMin", fun _ => lastMin),
    ("firstMax", fun _ => firstMax),
    ("lastMax", fun _ => lastMax),
    ("typLeft", fun i => typLeft (i "firstMin") (i "firstMax") (i "reverse")),
    ("typRight", fun i => typRight (i "copySlice") (i "reverse") (i "typLeft")),
    ("typSeq", fun i => typSeq (i "firstMin") (i "lastMin") (i "firstMax") (i "lastMax")
      (i "typLeft") (i "typRight")),
    ("simSumPath", fun _ => simSumPath),
    ("inTypSums", fun i => inTypSums (i "fill") (i "odoNext") (i "simSumPath")
      (i "typSeq") (i "equal"))
  ]⟩

theorem typSeqMod_noRand : typSeqMod.NoRand := by
  wram_no_rand

end TypSeqModule

end MinorDecomp.Dyn
