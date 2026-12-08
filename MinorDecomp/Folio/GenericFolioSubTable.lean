module

public import MinorDecomp.Folio.GenericFolioSpec
public import WordRAM.Std.Array
public import WordRAM.Module
public import Mathlib.Computability.Partrec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime table generators for `[KPS, Lemma 8.1]`

This file implements and verifies the parameter-free deterministic Word-RAM table generators for
`[KPS, Lemma 8.1]`, replacing compile-time constant tables with runtime generation from `(k, δ)`:

* `gfNextComb` and `gfGenSubTable`: lexicographic combination generator writing the exact flat
  table `(subsetsOfSize (2 * k + δ) (k + δ)).flatten` and returning its subset count.
* `gfOdomNext`, `gfFillPairs`, `gfBuildConstBuf`, `gfEmitEdgeSubsets`, and `gfGenRowTable`:
  nested odometer generators writing the exact flat canonical row table
  `(allCanonicalRowSpecs k δ).flatMap RowSpec.encodeFlat` and returning `(rowTblLen, numRows)`
  using only `O((k + δ)^2)` scratch words (iterating edge subsets with a binary odometer).
* `gfTablesMod`: deterministic linkable `Module String` bundling all seven procedures.
* Explicit closed-form upper bounds on table sizes for computable linear-time factors.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure combinatorial properties of `subsetsOfSize`, `allLists`, and `allSublists` -/

lemma head?_eq_getElem?_zero {α : Type*} (l : List α) : l.head? = l[0]? := by
  cases l <;> rfl

/-- Flattened table of all `(k + δ)`-subsets of `{0, …, 2k + δ - 1}`. -/
def subTable (k δ : ℕ) : List ℕ :=
  (subsetsOfSize (2 * k + δ) (k + δ)).flatten

/-- Flattened table of all canonical `RowSpec k δ` encodings. -/
def rowTable (k δ : ℕ) : List ℕ :=
  (allCanonicalRowSpecs k δ).flatMap RowSpec.encodeFlat

theorem subsetsFrom_eq_nil_of_lt {n lo r : ℕ} (hr : 0 < r) (h : n < lo + r) : subsetsFrom n lo r = [] := by
  induction r generalizing lo with
  | zero => wr_omega
  | succ r ih =>
    rw [subsetsFrom]
    by_cases hlt : lo < n
    · simp only [hlt, ↓reduceIte]
      have h1 : subsetsFrom n (lo + 1) r = [] := by
        cases r with
        | zero => wr_omega
        | succ r' => exact ih (by wr_omega) (by wr_omega)
      have h2 : subsetsFrom n (lo + 1) (r + 1) = [] := by
        have hgo : ∀ d lo', n - lo' ≤ d → n < lo' + (r + 1) → subsetsFrom n lo' (r + 1) = [] := by
          intro d; induction d with
          | zero =>
            intro lo' hd _
            rw [subsetsFrom]; simp [show ¬ lo' < n by wr_omega]
          | succ d ihd =>
            intro lo' hd hlt'
            rw [subsetsFrom]
            by_cases hlt2 : lo' < n
            · have hsub : subsetsFrom n (lo' + 1) r = [] := by
                cases r with
                | zero => wr_omega
                | succ r' => exact ih (by wr_omega) (by wr_omega)
              simp only [hlt2, ↓reduceIte, hsub, List.map_nil, List.nil_append]
              exact ihd (lo' + 1) (by wr_omega) (by wr_omega)
            · simp [hlt2]
        exact hgo (n - (lo + 1)) (lo + 1) le_rfl (by wr_omega)
      simp [h1, h2]
    · simp [hlt]

theorem subsetsFrom_head {n lo r : ℕ} (h : lo + r ≤ n) :
    (subsetsFrom n lo r).head? = some ((List.range r).map (lo + ·)) := by
  induction r generalizing lo with
  | zero => simp [subsetsFrom]
  | succ r ih =>
    rw [subsetsFrom]
    have hlt : lo < n := by wr_omega
    simp only [hlt, ↓reduceIte]
    have hhead := ih (lo := lo + 1) (by wr_omega)
    cases hsub : subsetsFrom n (lo + 1) r with
    | nil => rw [hsub] at hhead; simp at hhead
    | cons a t =>
      rw [hsub] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left; intro x _; simp [Function.comp]; wr_omega

/-- Pure specification of Knuth Algorithm L's successor step on an `r`-combination of `{0, …, n - 1}`. -/
def nextCombFrom (n r : ℕ) (cur : List ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | idx + 1 =>
    if cur.getD idx 0 + r < n + idx then
      some (cur.take idx ++ (List.range (r - idx)).map fun t => cur.getD idx 0 + 1 + t)
    else nextCombFrom n r cur idx

def nextComb (n r : ℕ) (cur : List ℕ) : Option (List ℕ) :=
  nextCombFrom n r cur r

private lemma nextCombFrom_cons (n r lo : ℕ) (t : List ℕ) :
    ∀ k, nextCombFrom n (r + 1) (lo :: t) (k + 1) =
      match nextCombFrom n r t k with
      | some t' => some (lo :: t')
      | none =>
        if lo + (r + 1) < n then
          some ((List.range (r + 1)).map fun j => lo + 1 + j)
        else none := by
  intro k
  induction k with
  | zero =>
    simp only [nextCombFrom, List.getD_cons_zero, Nat.add_zero, Nat.sub_zero, List.take_zero, List.nil_append]
  | succ k ih =>
    simp only [nextCombFrom]
    have hget : (lo :: t).getD (k + 1) 0 = t.getD k 0 := rfl
    have hcond : (t.getD k 0 + (r + 1) < n + (k + 1)) ↔ (t.getD k 0 + r < n + k) := by wr_omega
    rw [hget]
    by_cases hc : t.getD k 0 + r < n + k
    · have hc' : t.getD k 0 + (r + 1) < n + (k + 1) := hcond.mpr hc
      simp only [hc, hc', ↓reduceIte, List.take_succ_cons, List.cons_append,
        show r + 1 - (k + 1) = r - k by wr_omega]
    · have hc' : ¬ (t.getD k 0 + (r + 1) < n + (k + 1)) := fun h => hc (hcond.mp h)
      simp only [hc, hc', ↓reduceIte]
      exact ih

theorem nextComb_subsetsFrom {n : ℕ} :
    ∀ (d lo r : ℕ), n - lo ≤ d → lo + r ≤ n →
      ∀ (idx : ℕ) (hidx : idx < (subsetsFrom n lo r).length),
        nextComb n r ((subsetsFrom n lo r)[idx]'hidx) = (subsetsFrom n lo r)[idx + 1]? := by
  intro d
  induction d with
  | zero =>
    intro lo r hd hle idx hidx
    have hr0 : r = 0 := by wr_omega
    subst hr0
    simp only [subsetsFrom, List.length_singleton] at hidx
    have h0 : idx = 0 := by wr_omega
    subst h0
    simp [subsetsFrom, nextComb, nextCombFrom]
  | succ d ih =>
    intro lo r hd hle idx hidx
    cases r with
    | zero =>
      simp only [subsetsFrom, List.length_singleton] at hidx
      have h0 : idx = 0 := by wr_omega
      subst h0
      simp [subsetsFrom, nextComb, nextCombFrom]
    | succ r =>
      have hlt : lo < n := by wr_omega
      have hdef : subsetsFrom n lo (r + 1) =
          (subsetsFrom n (lo + 1) r).map (lo :: ·) ++ subsetsFrom n (lo + 1) (r + 1) := by
        rw [subsetsFrom]; simp [hlt]
      wr_set L1 := (subsetsFrom n (lo + 1) r).map (lo :: ·)
      wr_set L2 := subsetsFrom n (lo + 1) (r + 1)
      have hlen_eq : (subsetsFrom n lo (r + 1)).length = L1.length + L2.length := by
        rw [hdef, List.length_append]
      have hget_eq : (subsetsFrom n lo (r + 1))[idx]'hidx =
          (L1 ++ L2)[idx]'(by rw [List.length_append]; wr_omega) := by
        simp only [hdef]
      rw [hget_eq, hdef]
      by_cases h1 : idx < L1.length
      · have hidx_s : idx < (subsetsFrom n (lo + 1) r).length := by simpa [L1] using h1
        rw [List.getElem_append_left h1]
        have helem : L1[idx]'h1 = lo :: (subsetsFrom n (lo + 1) r)[idx]'hidx_s := by
          simp [L1]
        rw [helem, nextComb, nextCombFrom_cons]
        have hih := ih (lo + 1) r (by wr_omega) (by wr_omega) idx hidx_s
        rw [show nextCombFrom n r ((subsetsFrom n (lo + 1) r)[idx]'hidx_s) r =
          nextComb n r ((subsetsFrom n (lo + 1) r)[idx]'hidx_s) from rfl, hih]
        by_cases hnext : idx + 1 < L1.length
        · have hnext_s : idx + 1 < (subsetsFrom n (lo + 1) r).length := by simpa [L1] using hnext
          rw [List.getElem?_eq_getElem hnext_s, List.getElem?_append_left hnext,
            List.getElem?_eq_getElem hnext]
          simp [L1]
        · have hnext_ge : (subsetsFrom n (lo + 1) r).length ≤ idx + 1 := by simp [L1] at hnext; wr_omega
          rw [List.getElem?_eq_none hnext_ge, List.getElem?_append_right (by wr_omega)]
          have hsub0 : idx + 1 - L1.length = 0 := by wr_omega
          rw [hsub0]
          dsimp only
          by_cases hroom : lo + (r + 1) < n
          · simp only [hroom, ↓reduceIte]
            have hh2 := subsetsFrom_head (n := n) (lo := lo + 1) (r := r + 1) (by wr_omega)
            rw [head?_eq_getElem?_zero] at hh2
            exact hh2.symm
          · simp only [hroom, ↓reduceIte]
            have hnil : L2 = [] := subsetsFrom_eq_nil_of_lt (by wr_omega) (by wr_omega)
            simp [hnil]
      · have h2 : idx - L1.length < L2.length := by wr_omega
        have hroom : lo + 1 + (r + 1) ≤ n := by
          by_contra hc
          have hnil : L2 = [] := subsetsFrom_eq_nil_of_lt (by wr_omega) (by wr_omega)
          simp [hnil] at h2
        rw [List.getElem_append_right (by wr_omega), List.getElem?_append_right (by wr_omega)]
        have hidx1 : idx + 1 - L1.length = (idx - L1.length) + 1 := by wr_omega
        rw [hidx1]
        exact ih (lo + 1) (r + 1) (by wr_omega) hroom (idx - L1.length) h2

/-- Pure lexicographic successor on base-`base` length-`len` lists (`allLists base len`). -/
def odomNextFrom (base len : ℕ) (arr : List ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | idx + 1 =>
    if arr.getD idx 0 + 1 < base then
      some (arr.take idx ++ (arr.getD idx 0 + 1) :: List.replicate (len - (idx + 1)) 0)
    else odomNextFrom base len arr idx

def odomNext (base len : ℕ) (arr : List ℕ) : Option (List ℕ) :=
  odomNextFrom base len arr len

theorem allLists_length (base len : ℕ) : (allLists base len).length = base ^ len := by
  induction len with
  | zero => simp [allLists]
  | succ len ih =>
    simp only [allLists, List.length_flatMap, List.length_map, ih]
    have hsum : ((List.range base).map fun _ => base ^ len).sum = base * base ^ len := by
      have hgo : ∀ k, ((List.range k).map fun _ => base ^ len).sum = k * base ^ len := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => simp [List.range_succ, Nat.add_mul]
      exact hgo base
    rw [hsum, Nat.pow_succ, Nat.mul_comm]

theorem allLists_head {base len : ℕ} (hb : 1 ≤ base) :
    (allLists base len).head? = some (List.replicate len 0) := by
  induction len with
  | zero => simp [allLists]
  | succ len ih =>
    rw [allLists]
    obtain ⟨b', rfl⟩ : ∃ b', base = b' + 1 := ⟨base - 1, by wr_omega⟩
    rw [List.range_succ_eq_map, List.flatMap_cons]
    cases hsub : allLists (b' + 1) len with
    | nil => rw [hsub] at ih; simp at ih
    | cons a t =>
      rw [hsub] at ih
      simp only [List.head?_cons, Option.some.injEq] at ih
      subst a
      simp [List.replicate_succ]

private lemma odomNextFrom_cons (base len a : ℕ) (t : List ℕ) :
    ∀ k, odomNextFrom base (len + 1) (a :: t) (k + 1) =
      match odomNextFrom base len t k with
      | some t' => some (a :: t')
      | none =>
        if a + 1 < base then
          some ((a + 1) :: List.replicate len 0)
        else none := by
  intro k
  induction k with
  | zero =>
    simp [odomNextFrom]
  | succ k ih =>
    simp only [odomNextFrom]
    have hget : (a :: t).getD (k + 1) 0 = t.getD k 0 := rfl
    rw [hget]
    by_cases hc : t.getD k 0 + 1 < base
    · simp only [hc, ↓reduceIte, List.take_succ_cons, List.cons_append,
        show len + 1 - (k + 1 + 1) = len - (k + 1) by wr_omega]
    · simp only [hc, ↓reduceIte]
      exact ih

private lemma nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b) (h1 : q * b ≤ a) (h2 : a < (q + 1) * b) :
    a / b = q := by
  have hdm := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb
  have hle : q ≤ a / b := by
    by_contra hc; push Not at hc
    have h3 : (a / b + 1) * b ≤ q * b := Nat.mul_le_mul_right b (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [Nat.mul_comm b] at hdm
    wr_omega
  have hge : a / b ≤ q := by
    by_contra hc; push Not at hc
    have h3 : (q + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b (by wr_omega)
    rw [Nat.mul_comm b] at hdm
    wr_omega
  wr_omega

private lemma allLists_getElem_eq {base len : ℕ} (hb : 1 ≤ base)
    {idx : ℕ} (hidx : idx < (allLists base (len + 1)).length) :
    let q := idx / base ^ len
    let r := idx % base ^ len
    have hr : r < (allLists base len).length := by
      rw [allLists_length]
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
    (allLists base (len + 1))[idx]'hidx = q :: (allLists base len)[r]'hr := by
  intro q r hr
  have hpow_pos : 0 < base ^ len := Nat.pos_of_ne_zero (by positivity)
  have hflat : ∀ m (hm : m ≤ base) (i : ℕ) (hi : i < m * base ^ len),
      ((List.range m).flatMap fun a => (allLists base len).map (a :: ·))[i]'(by
        have hlen : ((List.range m).flatMap fun a => (allLists base len).map (a :: ·)).length = m * base ^ len := by
          simp only [List.length_flatMap, List.length_map, allLists_length]
          induction m with
          | zero => simp
          | succ m ihm => simp [List.range_succ, Nat.add_mul]
        wr_omega) =
        (i / base ^ len) :: (allLists base len)[i % base ^ len]'(by rw [allLists_length]; exact Nat.mod_lt _ hpow_pos) := by
    intro m
    induction m with
    | zero => intro _ _ hi; simp at hi
    | succ m ihm =>
      intro hm i hi
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hleft_len : ((List.range m).flatMap fun a => (allLists base len).map (a :: ·)).length = m * base ^ len := by
        simp only [List.length_flatMap, List.length_map, allLists_length]
        induction m with
        | zero => simp
        | succ m' ihm' => simp [List.range_succ, Nat.add_mul]
      by_cases hlt : i < m * base ^ len
      · rw [List.getElem_append_left (by wr_omega)]
        exact ihm (by wr_omega) i hlt
      · rw [List.getElem_append_right (by wr_omega), List.getElem_map]
        have hdiv : i / base ^ len = m := nat_div_eq_of_bounds hpow_pos (by wr_omega) hi
        have hmod : i % base ^ len = i - m * base ^ len := by
          have := Nat.div_add_mod i (base ^ len)
          rw [hdiv, Nat.mul_comm] at this; wr_omega
        rw [hdiv]
        congr 1
        simp only [hleft_len, hmod]
  exact hflat base le_rfl idx (by rw [allLists_length, Nat.pow_succ, Nat.mul_comm] at hidx; exact hidx)

theorem odomNext_allLists {base len : ℕ} (hb : 1 ≤ base) :
    ∀ (idx : ℕ) (hidx : idx < (allLists base len).length),
      odomNext base len ((allLists base len)[idx]'hidx) = (allLists base len)[idx + 1]? := by
  induction len with
  | zero =>
    intro idx hidx
    simp only [allLists, List.length_singleton] at hidx
    have h0 : idx = 0 := by wr_omega
    subst h0
    simp [allLists, odomNext, odomNextFrom]
  | succ len ih =>
    intro idx hidx
    have hpow_pos : 0 < base ^ len := Nat.pos_of_ne_zero (by positivity)
    wr_set q := idx / base ^ len
    wr_set r := idx % base ^ len
    have hq : q < base := by
      rw [allLists_length, Nat.pow_succ] at hidx
      exact Nat.div_lt_of_lt_mul hidx
    have hr : r < (allLists base len).length := by rw [allLists_length]; exact Nat.mod_lt _ hpow_pos
    rw [allLists_getElem_eq hb hidx, odomNext, odomNextFrom_cons]
    rw [show odomNextFrom base len ((allLists base len)[r]'hr) len =
      odomNext base len ((allLists base len)[r]'hr) from rfl, ih r hr]
    by_cases hr1 : r + 1 < (allLists base len).length
    · rw [List.getElem?_eq_getElem hr1]
      dsimp only
      have hidx1 : idx + 1 < (allLists base (len + 1)).length := by
        rw [allLists_length] at hr1 ⊢
        have hdm : base ^ len * q + r = idx := Nat.div_add_mod idx (base ^ len)
        have hcm : base ^ len * q = q * base ^ len := Nat.mul_comm _ _
        rw [Nat.pow_succ, Nat.mul_comm]
        have hq1 : (q + 1) * base ^ len ≤ base * base ^ len := Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at hq1
        wr_omega
      rw [List.getElem?_eq_getElem hidx1, allLists_getElem_eq hb hidx1]
      have hq_eq : (idx + 1) / base ^ len = q := by
        have h1 : base ^ len * q + r = idx := Nat.div_add_mod idx (base ^ len)
        have hcm : base ^ len * q = q * base ^ len := Nat.mul_comm _ _
        rw [hcm] at h1
        rw [allLists_length] at hr1
        have hlo : q * base ^ len ≤ idx + 1 := by wr_linarith only [h1]
        have hhi : idx + 1 < (q + 1) * base ^ len := by rw [Nat.add_mul, Nat.one_mul]; wr_linarith only [h1, hr1]
        exact nat_div_eq_of_bounds hpow_pos hlo hhi
      have hr_eq : (idx + 1) % base ^ len = r + 1 := by
        have h1 : base ^ len * q + r = idx := Nat.div_add_mod idx (base ^ len)
        have h2 : base ^ len * ((idx + 1) / base ^ len) + (idx + 1) % base ^ len = idx + 1 :=
          Nat.div_add_mod (idx + 1) (base ^ len)
        rw [hq_eq] at h2; wr_omega
      simp only [hq_eq, hr_eq]
      rfl
    · rw [List.getElem?_eq_none (by wr_omega)]
      dsimp only
      have hr_max : r + 1 = base ^ len := by rw [allLists_length] at hr hr1; wr_omega
      by_cases hq1 : q + 1 < base
      · have hq1' : idx / base ^ len + 1 < base := hq1
        simp only [hq1', ↓reduceIte]
        have hidx_eq : idx + 1 = (q + 1) * base ^ len := by
          have h1 : base ^ len * q + r = idx := Nat.div_add_mod idx (base ^ len)
          have hcm : base ^ len * q = q * base ^ len := Nat.mul_comm _ _
          rw [Nat.add_mul, Nat.one_mul]; wr_omega
        have hidx1 : idx + 1 < (allLists base (len + 1)).length := by
          rw [allLists_length, Nat.pow_succ, Nat.mul_comm, hidx_eq]
          exact Nat.mul_lt_mul_of_pos_right hq1 hpow_pos
        rw [List.getElem?_eq_getElem hidx1, allLists_getElem_eq hb hidx1]
        have hq_eq : (idx + 1) / base ^ len = q + 1 := by
          rw [hidx_eq, Nat.mul_div_cancel _ hpow_pos]
        have hr_eq : (idx + 1) % base ^ len = 0 := by
          rw [hidx_eq, Nat.mul_mod_left]
        have h0_eq : (allLists base len)[0]'(by rw [allLists_length]; exact hpow_pos) = List.replicate len 0 := by
          have hh := allLists_head (base := base) (len := len) hb
          rw [head?_eq_getElem?_zero, List.getElem?_eq_getElem (by rw [allLists_length]; exact hpow_pos)] at hh
          exact Option.some.inj hh
        simp only [hq_eq, hr_eq, h0_eq]
        rfl
      · have hq1' : ¬ (idx / base ^ len + 1 < base) := hq1
        simp only [hq1', ↓reduceIte]
        have hge : (allLists base (len + 1)).length ≤ idx + 1 := by
          rw [allLists_length, Nat.pow_succ, Nat.mul_comm]
          have h1 : base ^ len * q + r = idx := Nat.div_add_mod idx (base ^ len)
          have hcm : base ^ len * q = q * base ^ len := Nat.mul_comm _ _
          have hq_max : q + 1 = base := by wr_omega
          have h3 : idx + 1 = (q + 1) * base ^ len := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
          rw [h3, hq_max]
        rw [List.getElem?_eq_none hge]

/-- Filter elements of `l` whose corresponding bit in `bits` is `1`. -/
def selectByBits {α : Type*} : List α → List ℕ → List α
  | [], _ => []
  | a :: t, b :: bs => if b == 1 then a :: selectByBits t bs else selectByBits t bs
  | _, [] => []

theorem allSublists_eq_map_selectByBits {α : Type*} (l : List α) :
    allSublists l = (allLists 2 l.length).map (selectByBits l) := by
  induction l with
  | nil => simp [allSublists, allLists, selectByBits]
  | cons a t ih =>
    simp only [allSublists, List.length_cons, allLists, List.range_succ, List.range_zero,
      List.nil_append, List.flatMap_append, List.flatMap_singleton, List.map_append, List.map_map,
      Function.comp_def, ih, selectByBits]
    rfl

/-! ## Section 2: Elementary closed-form upper bounds on table sizes -/

theorem subsetsFrom_length_le (n lo r : ℕ) : (subsetsFrom n lo r).length ≤ 2 ^ (n - lo) := by
  have hgo : ∀ d lo r, n - lo ≤ d → (subsetsFrom n lo r).length ≤ 2 ^ (n - lo) := by
    intro d
    induction d with
    | zero =>
      intro lo r hd
      cases r with
      | zero => simp [subsetsFrom]; exact Nat.one_le_pow _ _ (by wr_omega)
      | succ r =>
        rw [subsetsFrom]; simp [show ¬ lo < n by wr_omega]
    | succ d ih =>
      intro lo r hd
      cases r with
      | zero => simp [subsetsFrom]; exact Nat.one_le_pow _ _ (by wr_omega)
      | succ r =>
        rw [subsetsFrom]
        by_cases hlt : lo < n
        · simp only [hlt, ↓reduceIte, List.length_append, List.length_map]
          have h1 := ih (lo + 1) r (by wr_omega)
          have h2 := ih (lo + 1) (r + 1) (by wr_omega)
          have hpow : 2 ^ (n - lo) = 2 ^ (n - (lo + 1)) + 2 ^ (n - (lo + 1)) := by
            have : n - lo = (n - (lo + 1)) + 1 := by wr_omega
            rw [this, Nat.pow_succ]; wr_omega
          wr_omega
        · simp [hlt]
  exact hgo (n - lo) lo r le_rfl

theorem subsetsOfSize_length_le (n r : ℕ) : (subsetsOfSize n r).length ≤ 2 ^ n := by
  simpa [subsetsOfSize] using subsetsFrom_length_le n 0 r

theorem allPairs_length_le (n : ℕ) : (allPairs n).length ≤ n * n := by
  have hsub : (allPairs n).toFinset ⊆ Finset.range n ×ˢ Finset.range n := by
    intro e he
    have hmem := List.mem_toFinset.mp he
    have hlt := mem_completeGraph_edges_iff.mp hmem
    simp only [Finset.mem_product, Finset.mem_range]; wr_omega
  rw [← List.toFinset_card_of_nodup (allPairs_nodup n)]
  calc (allPairs n).toFinset.card ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_le_card hsub
    _ = n * n := by simp [Finset.card_product]

theorem allSublists_length {α : Type*} (l : List α) : (allSublists l).length = 2 ^ l.length := by
  rw [allSublists_eq_map_selectByBits, List.length_map, allLists_length]

theorem allCanonicalRowSpecs_length_le (k δ : ℕ) :
    (allCanonicalRowSpecs k δ).length ≤ (k + δ + 1) * (k + δ + 1) ^ k * 2 ^ ((k + δ) * (k + δ)) := by
  unfold allCanonicalRowSpecs
  wr_set K := k + δ
  have hinner : ∀ (rN : ℕ) (hrN : rN ≤ K),
      ((allLists (rN + 1) k).flatMap fun assign =>
        if hdet : ((List.range rN).filter fun u =>
            ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
          (allSublists (allPairs rN)).attach.map fun ⟨es, hes⟩ =>
            mkRowSpec k δ rN hrN assign es hdet (mem_allSublists_iff.mp hes)
        else []).length ≤ (K + 1) ^ k * 2 ^ (K * K) := by
    intro rN hrN
    have heach : ∀ assign ∈ allLists (rN + 1) k,
        (if hdet : ((List.range rN).filter fun u =>
            ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ then
          (allSublists (allPairs rN)).attach.map fun ⟨es, hes⟩ =>
            mkRowSpec k δ rN hrN assign es hdet (mem_allSublists_iff.mp hes)
        else []).length ≤ 2 ^ (K * K) := by
      intro assign _
      split_ifs
      · simp only [List.length_map, List.length_attach, allSublists_length]
        exact Nat.pow_le_pow_right (by wr_omega)
          (le_trans (allPairs_length_le rN) (Nat.mul_le_mul hrN hrN))
      · simp
    have hsum : ∀ (ls : List (List ℕ)) (f : List ℕ → List (RowSpec k δ)),
        (∀ x ∈ ls, (f x).length ≤ 2 ^ (K * K)) → (ls.flatMap f).length ≤ ls.length * 2 ^ (K * K) := by
      intro ls f hf; induction ls with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hf a (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        wr_omega
    have hle := hsum _ _ heach
    rw [allLists_length] at hle
    exact le_trans hle (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by wr_omega) k))
  have houter : ∀ (ls : List {x // x ∈ List.range (K + 1)}) (f : {x // x ∈ List.range (K + 1)} → List (RowSpec k δ)),
      (∀ x ∈ ls, (f x).length ≤ (K + 1) ^ k * 2 ^ (K * K)) →
      (ls.flatMap f).length ≤ ls.length * ((K + 1) ^ k * 2 ^ (K * K)) := by
    intro ls f hf; induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hf a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      wr_omega
  change ((List.range (K + 1)).attach.flatMap _).length ≤ _
  refine le_trans (houter _ _ fun ⟨rN, hrN⟩ _ => hinner rN (by have := List.mem_range.mp hrN; wr_omega)) ?_
  simp only [List.length_attach, List.length_range]
  rw [Nat.mul_assoc]

theorem rowSpec_encodeFlat_length_le {k δ : ℕ} (spec : RowSpec k δ) :
    spec.encodeFlat.length ≤ 2 * (k + δ) * (k + δ) + 2 * (k + δ) + 2 := by
  have henc_c : (encLists spec.constituents).length = 1 + spec.constituents.length + spec.constituents.flatten.length := by
    simp only [encLists, List.length_cons, List.length_flatMap, List.length_flatten]
    have haux : ∀ m : List (List ℕ), (m.map fun l => (encList l).length).sum = m.length + (m.map List.length).sum := by
      intro m; induction m with
      | nil => simp
      | cons a t ih =>
        have h1 : (encList a).length = 1 + a.length := by simp [encList]; wr_omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, h1, ih]; wr_omega
    rw [haux]; wr_omega
  have hflat_le : spec.constituents.flatten.length ≤ k + δ := by
    have hnd : spec.constituents.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨spec.constituents_nd, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < spec.rN := by rw [← spec.constituents_len]; exact hi
      have hj' : j < spec.rN := by rw [← spec.constituents_len]; exact hj
      rw [← List.getD_eq_getElem _ [] hi, ← List.getD_eq_getElem _ [] hj]
      exact spec.constituents_disj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
    have hsub : spec.constituents.flatten.toFinset ⊆ Finset.range (k + δ) := by
      intro x hx
      rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨c, hc, hxc⟩
      exact Finset.mem_range.mpr (spec.constituents_lt c hc x hxc)
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (by simp)
  have he_len : (spec.rEdges.flatMap fun e => [e.1, e.2]).length = 2 * spec.rEdges.length := by
    induction spec.rEdges with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega
  have hre_le : spec.rEdges.length ≤ (k + δ) * (k + δ) := by
    have hsub : spec.rEdges.toFinset ⊆ Finset.range (k + δ) ×ˢ Finset.range (k + δ) := by
      intro e he
      have hlt := spec.rEdges_lt e (List.mem_toFinset.mp he)
      have hrN := spec.rN_le
      simp only [Finset.mem_product, Finset.mem_range]; wr_omega
    rw [← List.toFinset_card_of_nodup spec.rEdges_nd]
    calc spec.rEdges.toFinset.card ≤ (Finset.range (k + δ) ×ˢ Finset.range (k + δ)).card := Finset.card_le_card hsub
      _ = (k + δ) * (k + δ) := by simp [Finset.card_product]
  simp only [RowSpec.encodeFlat, List.length_append, List.length_cons, henc_c, spec.constituents_len, he_len]
  have hrN := spec.rN_le
  have h2sq : 2 * (k + δ) * (k + δ) = 2 * ((k + δ) * (k + δ)) := by ring
  wr_omega

theorem rowTable_length_le (k δ : ℕ) :
    (rowTable k δ).length ≤
      (k + δ + 1) * (k + δ + 1) ^ k * 2 ^ ((k + δ) * (k + δ)) *
        (2 * (k + δ) * (k + δ) + 2 * (k + δ) + 2) := by
  unfold rowTable
  have hsum : ∀ (ls : List (RowSpec k δ)),
      (ls.flatMap RowSpec.encodeFlat).length ≤ ls.length * (2 * (k + δ) * (k + δ) + 2 * (k + δ) + 2) := by
    intro ls; induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := rowSpec_encodeFlat_length_le a
      wr_omega
  exact le_trans (hsum _) (Nat.mul_le_mul_right _ (allCanonicalRowSpecs_length_le k δ))

/-! ## Section 3: Combination table generator (`gfNextComb`, `gfGenSubTable`) -/

/-- Advances `cur[0..r-1]` to the next `r`-combination of `{0, …, n - 1}` in lexicographic order,
returning `1` on success or `0` if `cur` is the last combination. -/
wram_def gfNextComb (n, r, cur) {
  idx := r
  while 0 < idx {
    idx := idx - 1
    v := mem[cur + idx]
    if v + r < n + idx {
      base := v + 1
      mem[cur + idx] := base
      j := idx + 1
      while j < r {
        base := base + 1
        mem[cur + j] := base
        j := j + 1
      }
      return 1
    }
  }
  return 0
}

def gfNextCombSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (n, r, cur) args => ⨆ curA : ℕ,
    ⌜args = [n, r, curA] ∧
      cur.length = r ∧ r ≤ n ∧ (∀ x ∈ cur, x < n) ∧
      curA + r < 2 ^ w ∧ n + r + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list curA cur
  post := fun (n, r, cur) args res => ⨆ curA : ℕ,
    ⌜args = [n, r, curA] ∧
      ((res = 1 ∧ ∃ nxt, nextComb n r cur = some nxt) ∨ (res = 0 ∧ nextComb n r cur = none))⌝ *
    Assn.list curA ((nextComb n r cur).getD cur)

def gfNextCombCost (r : ℕ) : ℕ :=
  70 * r + 70

lemma list_set_append_right_eq {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i) (a : α) :
    (l₁ ++ l₂).set i a = l₁ ++ l₂.set (i - l₁.length) a := by
  rw [List.set_append]; simp [show ¬ i < l₁.length by wr_omega]

private lemma list_set_take_range {cur : List ℕ} {idx j r base : ℕ}
    (hlen : cur.length = r) (hj_ge : idx + 1 ≤ j) (hj_lt : j < r) :
    ((cur.take idx ++ (List.range (j - idx)).map fun t => base + t) ++ cur.drop j).set j (base + (j - idx)) =
      (cur.take idx ++ (List.range (j + 1 - idx)).map fun t => base + t) ++ cur.drop (j + 1) := by
  have h1len : (cur.take idx ++ (List.range (j - idx)).map fun t => base + t).length = j := by
    simp only [List.length_append, List.length_take, List.length_map, List.length_range, hlen]
    wr_omega
  rw [list_set_append_right_eq _ _ (by wr_omega), h1len, Nat.sub_self]
  have hdrop : cur.drop j = cur[j]'(by wr_omega) :: cur.drop (j + 1) := List.drop_eq_getElem_cons (by wr_omega)
  rw [hdrop, List.set_cons_zero, show j + 1 - idx = (j - idx) + 1 by wr_omega,
    List.range_succ, List.map_append, List.map_singleton, List.append_assoc, List.append_assoc]
  simp

set_option maxHeartbeats 800000 in
theorem gfNextComb_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some gfNextComb) :
    Meets w prog f ((gfNextCombSpec w).withCost fun x _ => gfNextCombCost x.2.1) := by
  sep_enter ⟨n, r, cur⟩ with hlen hrn hlt hcurW hnw hw1
  sep_step -- idx := r
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let idx := st.1; let v_ := st.2.1; let base_ := st.2.2.1; let j_ := st.2.2.2
      ⟨[n, r, curA, idx, v_, base_, j_],
       idx ≤ r ∧ nextComb n r cur = nextCombFrom n r cur idx,
       35 * r + 35 * idx + 45,
       [Assn.list curA cur]⟩)
    (fun st => st.1)
    from (r, 0, 0, 0)
    with ⟨idx, v_, base_, j_⟩
  · have hidx_pos : 0 < idx := by wr_omega
    obtain ⟨k, rfl⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by wr_omega⟩
    have hk_lt : k < r := by wr_omega
    sep_step -- idx := idx - 1
    wr_set v := cur[k]'(by wr_omega)
    have hv_eq : v = cur.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hv_lt : v < n := hlt _ (List.getElem_mem _)
    have hvr_w : v + r < 2 ^ w := by wr_omega
    have hnk_w : n + k < 2 ^ w := by wr_omega
    sep_step -- v := mem[cur + k]
    sep_step -- if v + r < n + k
    · have hcond' : cur.getD k 0 + r < n + k := by wr_omega
      have hnc : nextComb n r cur =
          some (cur.take k ++ (List.range (r - k)).map fun t => cur.getD k 0 + 1 + t) := by
        rw [hinv_1, nextCombFrom]; simp only [hcond', ↓reduceIte]
      have hbase_w : v + 1 < 2 ^ w := by wr_omega
      sep_step -- base := v + 1
      sep_step -- mem[cur + k] := base
      have hset0 : cur.set k (v + 1) =
          (cur.take k ++ (List.range (k + 1 - k)).map fun t => v + 1 + t) ++ cur.drop (k + 1) := by
        have hdrop : cur = cur.take k ++ cur[k]'(by wr_omega) :: cur.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons (by wr_omega), List.take_append_drop]
        conv_lhs => rw [hdrop]
        rw [list_set_append_right_eq _ _ (by rw [List.length_take, hlen]; wr_omega),
          List.length_take_of_le (by wr_omega), Nat.sub_self, List.set_cons_zero]
        simp [show k + 1 - k = 1 by wr_omega]
      sep_apply (congrArg (Assn.list curA) hset0)
      sep_step -- j := k + 1
      sep_while
        (fun (j : ℕ) =>
          ⟨[n, r, curA, k, v, v + (j - k), j],
           k + 1 ≤ j ∧ j ≤ r,
           30 * (r - j) + 15,
           [Assn.list curA ((cur.take k ++ (List.range (j - k)).map fun t => v + 1 + t) ++ cur.drop j)]⟩)
        (fun j => r - j)
        from (k + 1)
        with j
      · have hj_lt : j < r := by wr_omega
        have hbase_lt : v + (j - k) + 1 < 2 ^ w := by wr_omega
        have hlen_cur : ((cur.take k ++ (List.range (j - k)).map fun t => v + 1 + t) ++ cur.drop j).length = r := by
          simp only [List.length_append, List.length_take, List.length_map, List.length_range, List.length_drop, hlen]
          wr_omega
        sep_step -- base := base + 1
        subst base
        sep_step -- mem[cur + j] := base
        have hset_j : ((cur.take k ++ (List.range (j - k)).map fun t => v + 1 + t) ++ cur.drop j).set j (v + (j - k) + 1) =
            (cur.take k ++ (List.range (j + 1 - k)).map fun t => v + 1 + t) ++ cur.drop (j + 1) := by
          rw [show v + (j - k) + 1 = (v + 1) + (j - k) by wr_omega]
          exact list_set_take_range hlen (by wr_omega) hj_lt
        sep_apply (congrArg (Assn.list curA) hset_j)
        sep_step -- j := j + 1
      · have hj_eq : j = r := by wr_omega
        subst j
        have hdrop_nil : cur.drop r = [] := List.drop_eq_nil_of_le (by wr_omega)
        have hcur_fin : (cur.take k ++ (List.range (r - k)).map fun t => v + 1 + t) ++ cur.drop r =
            (nextComb n r cur).getD cur := by
          rw [hdrop_nil, List.append_nil, hnc, Option.getD_some, hv_eq]
        sep_apply (congrArg (Assn.list curA) hcur_fin)
        have hret1 : (1 = 1 ∧ ∃ nxt, nextComb n r cur = some nxt) ∨ (1 = 0 ∧ nextComb n r cur = none) :=
          Or.inl ⟨rfl, _, hnc⟩
        sep_step -- return 1
    · have hcond' : ¬ (cur.getD k 0 + r < n + k) := by wr_omega
      have hnc' : nextComb n r cur = nextCombFrom n r cur k := by
        rw [hinv_1, nextCombFrom]; simp only [hcond', ↓reduceIte]
      sep_step
  · have hidx0 : idx = 0 := by wr_omega
    subst idx
    have hnone : nextComb n r cur = none := by rw [hinv_1]; rfl
    have hcur_none : cur = (nextComb n r cur).getD cur := by simp [hnone]
    sep_apply (congrArg (Assn.list curA) hcur_none)
    have hret0 : (0 = 1 ∧ ∃ nxt, nextComb n r cur = some nxt) ∨ (0 = 0 ∧ nextComb n r cur = none) :=
      Or.inr ⟨rfl, hnone⟩
    sep_step -- return 0
  · unfold gfNextCombCost; push_cast; wr_omega

/-- Generates the exact flat table `(subsetsOfSize n r).flatten` at `tbl` using `cur[0..r-1]` as
scratch, returning `(subsetsOfSize n r).length`. -/
wram_def gfGenSubTable (copySliceP nextCombP : ℕ) (n, r, tbl, cur) {
  if r == 0 {
    return 1
  }
  for j in 0 .. r {
    mem[cur + j] := j
  }
  pos := 0
  cnt := 0
  done := 0
  while done == 0 {
    x := copySliceP(cur, 0, tbl, pos, r)
    pos := pos + r
    cnt := cnt + 1
    has := nextCombP(n, r, cur)
    if has == 0 {
      done := 1
    }
  }
  return cnt
}

def gfGenSubTableSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, r) args => ⨆ (tbl : ℕ) (cur : ℕ),
    let subs := subsetsOfSize n r
    ⌜args = [n, r, tbl, cur] ∧
      r ≤ n ∧
      tbl + subs.length * r < 2 ^ w ∧
      cur + r < 2 ^ w ∧
      n + r + 2 < 2 ^ w ∧
      subs.length + 1 < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.free tbl (subs.length * r) *
    Assn.free cur r
  post := fun (n, r) args cnt => ⨆ (tbl : ℕ) (cur : ℕ),
    let subs := subsetsOfSize n r
    ⌜args = [n, r, tbl, cur] ∧ cnt = subs.length⌝ *
    Assn.list tbl subs.flatten *
    Assn.block cur r

def gfGenSubTableCost (n r : ℕ) : ℕ :=
  (subsetsOfSize n r).length * (120 * r + 150) + 45 * r + 150

private lemma subsetsOfSize_elem_len_lt {n r : ℕ} {s : List ℕ} (hs : s ∈ subsetsOfSize n r) :
    s.length = r ∧ ∀ x ∈ s, x < n := by
  have h := mem_subsetsOfSize_iff.mp hs
  exact ⟨h.1, h.2.2⟩

private lemma subsetsOfSize_take_flatten_len {n r idx : ℕ} (hidx : idx ≤ (subsetsOfSize n r).length) :
    ((subsetsOfSize n r).take idx).flatten.length = idx * r := by
  induction idx with
  | zero => simp
  | succ idx ih =>
    have hlt : idx < (subsetsOfSize n r).length := by wr_omega
    rw [List.take_succ_eq_append_getElem hlt, List.flatten_append, List.flatten_singleton,
      List.length_append, ih (by wr_omega), (subsetsOfSize_elem_len_lt (List.getElem_mem hlt)).1,
      Nat.add_mul, Nat.one_mul]

set_option maxHeartbeats 1000000 in
theorem gfGenSubTable_meets {w : ℕ} {prog : Program} {f copySliceP nextCombP : ℕ}
    (hp : prog.procs[f]? = some (gfGenSubTable copySliceP nextCombP))
    (hcopy : Meets w prog copySliceP ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20))
    (hnext : Meets w prog nextCombP ((gfNextCombSpec w).withCost fun x _ => gfNextCombCost x.2.1)) :
    Meets w prog f ((gfGenSubTableSpec w).withCost fun x _ => gfGenSubTableCost x.1 x.2) := by
  sep_enter ⟨n, r⟩ with hrn htblW hcurW hnw hcntW hw1
  wr_set subs := subsetsOfSize n r
  sep_step -- if r == 0
  · subst r
    have hsubs0 : subs = [[]] := by simp [subs, subsetsOfSize, subsetsFrom]
    have htbl0 : Assn.free tbl (subs.length * 0) = Assn.list tbl subs.flatten := by
      simp [hsubs0, Assn.free]
    have hcnt1 : 1 = subs.length := by simp [hsubs0]
    sep_apply htbl0
    sep_apply (Assn.free_le_block cur 0)
    sep_step -- return 1
    · unfold gfGenSubTableCost; push_cast; wr_omega
  · have hr_pos : 1 ≤ r := by wr_omega
    sep_step -- skip past empty else
    have hcur_sp : Assn.free cur r = Assn.list cur (List.replicate r 0) := rfl
    sep_apply hcur_sp
    -- Init `cur[0..r-1] := [0, ..., r-1]`
    sep_for fun j =>
      ⟨[n, r, tbl, cur, j, 0, 0, 0, 0, 0],
       True,
       25 * (r - j) + subs.length * (120 * r + 150) + 60,
       [Assn.free tbl (subs.length * r),
        Assn.list cur (List.range j ++ List.replicate (r - j) 0)]⟩
    · have hlen_c : (List.range j ++ List.replicate (r - j) 0).length = r := by simp; wr_omega
      have hset : (List.range j ++ List.replicate (r - j) 0).set j j =
          List.range (j + 1) ++ List.replicate (r - (j + 1)) 0 := by
        rw [list_set_append_right_eq _ _ (by simp), List.length_range, Nat.sub_self,
          show r - j = (r - (j + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
          List.range_succ, List.append_assoc]; simp
      sep_step
    have hinit_cur : List.range r ++ List.replicate (r - r) 0 = List.range r := by simp
    sep_apply (congrArg (Assn.list cur) hinit_cur)
    have hhead : subs.head? = some (List.range r) := by
      have h := subsetsFrom_head (n := n) (lo := 0) (r := r) (by wr_omega)
      simpa [subs, subsetsOfSize] using h
    have hsubs_pos : 0 < subs.length := by
      cases hs : subs with
      | nil => rw [hs] at hhead; simp at hhead
      | cons _ _ => simp
    have hsubs0 : subs[0]'hsubs_pos = List.range r := by
      rw [head?_eq_getElem?_zero, List.getElem?_eq_getElem hsubs_pos] at hhead
      exact Option.some.inj hhead
    have htbl_sp : Assn.free tbl (subs.length * r) =
        Assn.list tbl ((subs.take 0).flatten ++ List.replicate (subs.length * r - 0 * r) 0) := by
      simp [Assn.free]
    sep_apply htbl_sp
    sep_step; sep_step; sep_step -- pos := 0, cnt := 0, done := 0
    sep_while
      (fun (st : ℕ × ℕ × List ℕ × ℕ × ℕ) =>
        let cnt := st.1; let done := st.2.1; let curL := st.2.2.1; let x_ := st.2.2.2.1; let has_ := st.2.2.2.2
        ⟨[n, r, tbl, cur, r, cnt * r, cnt, done, x_, has_],
         cnt ≤ subs.length ∧
           (done = 0 → ∃ hc : cnt < subs.length, curL = subs[cnt]'hc) ∧
           (done ≠ 0 → cnt = subs.length ∧ curL.length = r),
         (subs.length - cnt) * (120 * r + 150) + 25,
         [Assn.list tbl ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0),
          Assn.list cur curL]⟩)
      (fun st => if st.2.1 = 0 then subs.length - st.1 + 1 else 0)
      from (0, 0, List.range r, 0, 0)
      with ⟨cnt, done, curL, x_, has_⟩
    · have hcnt_le : cnt ≤ subs.length := by assumption
      have hcur_0 : done = 0 → ∃ hc : cnt < subs.length, curL = subs[cnt]'hc := by assumption
      obtain ⟨hcnt_lt, hcur_eq⟩ := hcur_0 (by wr_omega)
      have hcur_info := subsetsOfSize_elem_len_lt (hcur_eq ▸ List.getElem_mem hcnt_lt)
      have htbl_len : ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).length = subs.length * r := by
        rw [List.length_append, List.length_replicate, subsetsOfSize_take_flatten_len hcnt_le]
        have : cnt * r ≤ subs.length * r := Nat.mul_le_mul_right r hcnt_le
        wr_omega
      have hcopy_fit : cnt * r + r ≤ ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).length := by
        rw [htbl_len, show cnt * r + r = (cnt + 1) * r by ring]
        exact Nat.mul_le_mul_right r (by wr_omega)
      sep_step from (curL, (subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0, 0, cnt * r, r)
      have htbl_upd :
          ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).take (cnt * r) ++
          (curL.drop 0).take r ++
          ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).drop (cnt * r + r) =
          (subs.take (cnt + 1)).flatten ++ List.replicate (subs.length * r - (cnt + 1) * r) 0 := by
        have hpref : (subs.take cnt).flatten.length = cnt * r :=
          subsetsOfSize_take_flatten_len (n := n) (r := r) hcnt_le
        have htk : ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).take (cnt * r) =
            (subs.take cnt).flatten := by
          rw [List.take_append_of_le_length (by rw [hpref]), List.take_of_length_le (by rw [hpref])]
        have hcur_tk : (curL.drop 0).take r = curL := by
          rw [List.drop_zero, List.take_of_length_le (by rw [hcur_info.1])]
        have hdrp : ((subs.take cnt).flatten ++ List.replicate (subs.length * r - cnt * r) 0).drop (cnt * r + r) =
            List.replicate (subs.length * r - (cnt + 1) * r) 0 := by
          rw [List.drop_append, hpref, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
            Nat.add_sub_cancel_left, List.drop_replicate,
            show subs.length * r - cnt * r - r = subs.length * r - (cnt + 1) * r by
              rw [Nat.add_mul, Nat.one_mul]; wr_omega]
        rw [htk, hcur_tk, hdrp, List.take_succ_eq_append_getElem hcnt_lt, List.flatten_append,
          List.flatten_singleton, hcur_eq]
      sep_apply (congrArg (Assn.list tbl) htbl_upd)
      have hpos1_w : cnt * r + r < 2 ^ w := by
        have : (cnt + 1) * r ≤ subs.length * r := Nat.mul_le_mul_right r (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      sep_step -- pos := pos + r
      sep_step -- cnt := cnt + 1
      sep_step from (n, r, curL) -- has := nextCombP(n, r, cur)
      have hnc_step : nextComb n r curL = subs[cnt + 1]? := by
        rw [hcur_eq]; exact nextComb_subsetsFrom (n - 0) 0 r le_rfl (by wr_omega) cnt hcnt_lt
      sep_step -- if has == 0
      · have hnone : nextComb n r curL = none := by
          rcases (by assumption : (has = 1 ∧ _) ∨ (has = 0 ∧ _)) with ⟨h1, _⟩ | ⟨_, h2⟩
          · wr_omega
          · exact h2
        have hge : subs.length ≤ cnt + 1 := by
          rw [hnc_step] at hnone
          exact List.getElem?_eq_none_iff.mp hnone
        have hcur_same : (nextComb n r curL).getD curL = curL := by rw [hnone]; rfl
        sep_apply (congrArg (Assn.list cur) hcur_same)
        sep_step -- done := 1
        · unfold gfNextCombCost; push_cast; wr_linarith
        · simp [show done = 0 by wr_omega]
      · obtain ⟨nxt, hsome⟩ : ∃ nxt, nextComb n r curL = some nxt := by
          rcases (by assumption : (has = 1 ∧ _) ∨ (has = 0 ∧ _)) with ⟨_, h1⟩ | ⟨h0, _⟩
          · exact h1
          · wr_omega
        have hlt1 : cnt + 1 < subs.length := by
          by_contra hc
          have hnone : subs[cnt + 1]? = none := List.getElem?_eq_none (by wr_omega)
          rw [hnc_step, hnone] at hsome; cases hsome
        have hnxt_eq : nxt = subs[cnt + 1]'hlt1 := by
          rw [hnc_step, List.getElem?_eq_getElem hlt1] at hsome
          exact (Option.some.inj hsome).symm
        have hcur_nxt : (nextComb n r curL).getD curL = subs[cnt + 1]'hlt1 := by
          rw [hsome, Option.getD_some, hnxt_eq]
        sep_apply (congrArg (Assn.list cur) hcur_nxt)
        sep_step -- skip
        · unfold gfNextCombCost; push_cast; wr_linarith
        · simp only [show done = 0 by wr_omega, ↓reduceIte]; wr_omega
    · have hcur_1 : done ≠ 0 → cnt = subs.length ∧ curL.length = r := by assumption
      obtain ⟨hcnt_eq, hcur_len⟩ := hcur_1 (by wr_omega)
      subst cnt
      have htbl_fin : (subs.take subs.length).flatten ++ List.replicate (subs.length * r - subs.length * r) 0 = subs.flatten := by
        simp [List.take_of_length_le le_rfl]
      sep_apply (congrArg (Assn.list tbl) htbl_fin)
      sep_apply (Assn.list_le_block (a := cur) hcur_len)
      sep_step -- return cnt
    · unfold gfGenSubTableCost; dsimp only [subs]; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-! ## Section 4: Canonical row table generator (`gfOdomNext` .. `gfGenRowTable`) -/

/-- Lexicographic increment of a base-`base` odometer array `arr[0..len-1]`, returning `1` if
incremented and `0` if wrapped around. -/
wram_def gfOdomNext (len, base, arr) {
  idx := len
  while 0 < idx {
    idx := idx - 1
    v := mem[arr + idx] + 1
    if v < base {
      mem[arr + idx] := v
      j := idx + 1
      while j < len {
        mem[arr + j] := 0
        j := j + 1
      }
      return 1
    }
  }
  return 0
}

def gfOdomNextSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (len, base, arr) args => ⨆ arrA : ℕ,
    ⌜args = [len, base, arrA] ∧
      arr.length = len ∧ 1 ≤ base ∧ (∀ x ∈ arr, x < base) ∧
      arrA + len < 2 ^ w ∧ base + 2 < 2 ^ w ∧ len + 2 < 2 ^ w⌝ *
    Assn.list arrA arr
  post := fun (len, base, arr) args res => ⨆ arrA : ℕ,
    ⌜args = [len, base, arrA] ∧
      ((res = 1 ∧ ∃ nxt, odomNext base len arr = some nxt) ∨
       (res = 0 ∧ odomNext base len arr = none))⌝ *
    Assn.list arrA ((odomNext base len arr).getD arr)

def gfOdomNextCost (len : ℕ) : ℕ :=
  70 * len + 70

private lemma list_set_odom_zero {arr : List ℕ} {idx j len val : ℕ}
    (hlen : arr.length = len) (hj_ge : idx + 1 ≤ j) (hj_lt : j < len) :
    ((arr.take idx ++ val :: List.replicate (j - (idx + 1)) 0) ++ arr.drop j).set j 0 =
      (arr.take idx ++ val :: List.replicate (j + 1 - (idx + 1)) 0) ++ arr.drop (j + 1) := by
  have h1len : (arr.take idx ++ val :: List.replicate (j - (idx + 1)) 0).length = j := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_replicate, hlen]
    wr_omega
  rw [list_set_append_right_eq _ _ (by wr_omega), h1len, Nat.sub_self]
  have hdrop : arr.drop j = arr[j]'(by wr_omega) :: arr.drop (j + 1) := List.drop_eq_getElem_cons (by wr_omega)
  rw [hdrop, List.set_cons_zero, show j + 1 - (idx + 1) = (j - (idx + 1)) + 1 by wr_omega,
    List.replicate_succ']
  simp [List.append_assoc]

set_option maxHeartbeats 800000 in
theorem gfOdomNext_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some gfOdomNext) :
    Meets w prog f ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1) := by
  sep_enter ⟨len, base, arr⟩ with hlen hbase hlt harrW hbaseW hlenW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- idx := len
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let idx := st.1; let v_ := st.2.1; let j_ := st.2.2
      ⟨[len, base, arrA, idx, v_, j_],
       idx ≤ len ∧ odomNext base len arr = odomNextFrom base len arr idx,
       35 * len + 35 * idx + 45,
       [Assn.list arrA arr]⟩)
    (fun st => st.1)
    from (len, 0, 0)
    with ⟨idx, v_, j_⟩
  · have hidx_pos : 0 < idx := by wr_omega
    obtain ⟨k, rfl⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by wr_omega⟩
    have hk_lt : k < len := by wr_omega
    sep_step -- idx := idx - 1
    have hget_lt : arr[k]'(by wr_omega) < base := hlt _ (List.getElem_mem _)
    sep_step -- v := mem[arr + k] + 1
    have hv_eq : v = arr.getD k 0 + 1 := by
      rw [hv, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step -- if v < base
    · have hcond' : arr.getD k 0 + 1 < base := by wr_omega
      have hod : odomNext base len arr =
          some (arr.take k ++ (arr.getD k 0 + 1) :: List.replicate (len - (k + 1)) 0) := by
        rw [hinv_1, odomNextFrom]; simp only [hcond', ↓reduceIte]
      sep_step -- mem[arr + k] := v
      have hset0 : arr.set k v =
          (arr.take k ++ v :: List.replicate (k + 1 - (k + 1)) 0) ++ arr.drop (k + 1) := by
        have hdrop : arr = arr.take k ++ arr[k]'(by wr_omega) :: arr.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons (by wr_omega), List.take_append_drop]
        conv_lhs => rw [hdrop]
        rw [list_set_append_right_eq _ _ (by rw [List.length_take, hlen]; wr_omega),
          List.length_take_of_le (by wr_omega), Nat.sub_self, List.set_cons_zero]
        simp
      sep_apply (congrArg (Assn.list arrA) hset0)
      sep_step -- j := k + 1
      sep_while
        (fun (j : ℕ) =>
          ⟨[len, base, arrA, k, v, j],
           k + 1 ≤ j ∧ j ≤ len,
           25 * (len - j) + 15,
           [Assn.list arrA ((arr.take k ++ v :: List.replicate (j - (k + 1)) 0) ++ arr.drop j)]⟩)
        (fun j => len - j)
        from (k + 1)
        with j
      · have hj_lt : j < len := by wr_omega
        have hlen_c : ((arr.take k ++ v :: List.replicate (j - (k + 1)) 0) ++ arr.drop j).length = len := by
          simp only [List.length_append, List.length_take, List.length_cons, List.length_replicate, List.length_drop, hlen]
          wr_omega
        sep_step -- mem[arr + j] := 0
        sep_apply (congrArg (Assn.list arrA) (list_set_odom_zero hlen (by wr_omega) hj_lt))
        sep_step -- j := j + 1
      · have hj_eq : j = len := by wr_omega
        subst j
        have hdrop_nil : arr.drop len = [] := List.drop_eq_nil_of_le (by wr_omega)
        have harr_fin : (arr.take k ++ v :: List.replicate (len - (k + 1)) 0) ++ arr.drop len =
            (odomNext base len arr).getD arr := by
          rw [hdrop_nil, List.append_nil, hod, Option.getD_some, hv_eq]
        sep_apply (congrArg (Assn.list arrA) harr_fin)
        have hret1 : (1 = 1 ∧ ∃ nxt, odomNext base len arr = some nxt) ∨ (1 = 0 ∧ odomNext base len arr = none) :=
          Or.inl ⟨rfl, _, hod⟩
        sep_step -- return 1
    · have hcond' : ¬ (arr.getD k 0 + 1 < base) := by wr_omega
      have hod' : odomNext base len arr = odomNextFrom base len arr k := by
        rw [hinv_1, odomNextFrom]; simp only [hcond', ↓reduceIte]
      sep_step
  · have hidx0 : idx = 0 := by wr_omega
    subst idx
    have hnone : odomNext base len arr = none := by rw [hinv_1]; rfl
    have harr_none : arr = (odomNext base len arr).getD arr := by simp [hnone]
    sep_apply (congrArg (Assn.list arrA) harr_none)
    have hret0 : (0 = 1 ∧ ∃ nxt, odomNext base len arr = some nxt) ∨ (0 = 0 ∧ odomNext base len arr = none) :=
      Or.inr ⟨rfl, hnone⟩
    sep_step -- return 0
  · unfold gfOdomNextCost; push_cast; wr_omega

/-- Fills `pairsU[0..E-1]` and `pairsV[0..E-1]` with `(allPairs rN).map Prod.fst` and
`(allPairs rN).map Prod.snd`, returning `E = (allPairs rN).length`. -/
wram_def gfFillPairs (rN, pairsU, pairsV) {
  pos := 0
  for u in 0 .. rN {
    v := u + 1
    while v < rN {
      mem[pairsU + pos] := u
      mem[pairsV + pos] := v
      pos := pos + 1
      v := v + 1
    }
  }
  return pos
}

private def pairsPrefix (rN uLim : ℕ) : List (ℕ × ℕ) :=
  (List.range uLim).flatMap fun u =>
    (List.range rN).filterMap fun v => if u < v then some (u, v) else none

private lemma pairsPrefix_full (rN : ℕ) : pairsPrefix rN rN = allPairs rN := rfl

private lemma pairsFromU_eq {rN u v : ℕ} (_hu : u < rN) (hv1 : u + 1 ≤ v) (hv2 : v ≤ rN) :
    ((List.range v).filterMap fun b => if u < b then some (u, b) else none) =
      (List.range (v - (u + 1))).map fun t => (u, u + 1 + t) := by
  induction v with
  | zero => wr_omega
  | succ v ih =>
    by_cases hbase : v = u
    · subst v
      have hnil : ((List.range (u + 1)).filterMap fun b => if u < b then some (u, b) else none) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro b hb
        have := List.mem_range.mp hb; simp [show ¬ u < b by wr_omega]
      simp [hnil]
    · rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      have huv : u < v := by wr_omega
      simp only [huv, ↓reduceIte]
      rw [ih (by wr_omega) (by wr_omega), show v + 1 - (u + 1) = (v - (u + 1)) + 1 by wr_omega,
        List.range_succ, List.map_append, List.map_singleton]
      congr 2; exact Prod.ext rfl (by wr_omega)

def gfFillPairsSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (rN, cap) args => ⨆ (pU : ℕ) (pV : ℕ),
    ⌜args = [rN, pU, pV] ∧
      rN * rN ≤ cap ∧
      pU + cap < 2 ^ w ∧ pV + cap < 2 ^ w ∧ rN + 2 < 2 ^ w⌝ *
    Assn.block pU cap * Assn.block pV cap
  post := fun (rN, cap) args E => ⨆ (pU : ℕ) (pV : ℕ),
    let ps := allPairs rN
    ⌜args = [rN, pU, pV] ∧ E = ps.length⌝ *
    Assn.list pU (ps.map Prod.fst) * Assn.block (pU + ps.length) (cap - ps.length) *
    Assn.list pV (ps.map Prod.snd) * Assn.block (pV + ps.length) (cap - ps.length)

def gfFillPairsCost (rN : ℕ) : ℕ :=
  40 * rN * rN + 35 * rN + 80

lemma se_unpack_block {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {pre post : List Assn} {a n : ℕ} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (pre ++ Assn.list a xs :: post) s Q) :
    SE w p names l c (pre ++ Assn.block a n :: post) s Q := by
  rw [Assn.block]
  exact SE.norm_iSup fun xs => SE.norm_mul (SE.norm_pure (h xs))

set_option maxHeartbeats 800000 in
theorem gfFillPairs_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some gfFillPairs) :
    Meets w prog f ((gfFillPairsSpec w).withCost fun x _ => gfFillPairsCost x.1) := by
  sep_enter ⟨rN, cap⟩ with hcap hpUW hpVW hrNW
  refine se_unpack_block (pre := []) (post := [Assn.block pV cap]) fun u0 hu0L => ?_
  refine se_unpack_block (pre := [Assn.list pU u0]) (post := []) fun v0 hv0L => ?_
  have h1w : 1 < 2 ^ w := by wr_omega
  have hpU_sp : u0 = (pairsPrefix rN 0).map Prod.fst ++ u0.drop (pairsPrefix rN 0).length := by
    simp [pairsPrefix]
  have hpV_sp : v0 = (pairsPrefix rN 0).map Prod.snd ++ v0.drop (pairsPrefix rN 0).length := by
    simp [pairsPrefix]
  sep_apply (congrArg (Assn.list pU) hpU_sp)
  sep_apply (congrArg (Assn.list pV) hpV_sp)
  sep_step -- pos := 0
  have hpre_le : ∀ u ≤ rN, (pairsPrefix rN u).length ≤ u * rN := by
    intro u; induction u with
    | zero => intro _; simp [pairsPrefix]
    | succ u ih =>
      intro hu
      have ih' := ih (by wr_omega)
      have hstep : pairsPrefix rN (u + 1) =
          pairsPrefix rN u ++ ((List.range rN).filterMap fun v => if u < v then some (u, v) else none) := by
        simp [pairsPrefix, List.range_succ, List.flatMap_append]
      rw [hstep, List.length_append]
      have h1 : ((List.range rN).filterMap fun v => if u < v then some (u, v) else none).length ≤ rN := by
        calc _ ≤ (List.range rN).length := List.length_filterMap_le ..
          _ = rN := List.length_range
      rw [Nat.add_mul, Nat.one_mul]; wr_omega
  sep_for fun u =>
    let ps := pairsPrefix rN u
    ⟨[rN, pU, pV, ps.length, u, if u = 0 then 0 else rN],
     True,
     40 * (rN - u) * rN + 25 * (rN - u) + 15,
     [Assn.list pU (ps.map Prod.fst ++ u0.drop ps.length),
      Assn.list pV (ps.map Prod.snd ++ v0.drop ps.length)]⟩
  · wr_set ps := pairsPrefix rN u
    have hps_le : ps.length ≤ u * rN := hpre_le u (by wr_omega)
    have hps_cap : ps.length + (rN - (u + 1)) ≤ cap := by
      have : (u + 1) * rN ≤ rN * rN := Nat.mul_le_mul_right rN (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    sep_step -- v := u + 1
    sep_while
      (fun v =>
        let row := (List.range (v - (u + 1))).map fun t => (u, u + 1 + t)
        let cur := ps ++ row
        ⟨[rN, pU, pV, cur.length, u, v],
         u + 1 ≤ v ∧ v ≤ rN,
         40 * (rN - (u + 1)) * rN + 25 * (rN - (u + 1)) + 35 * (rN - v) + 25,
         [Assn.list pU (cur.map Prod.fst ++ u0.drop cur.length),
          Assn.list pV (cur.map Prod.snd ++ v0.drop cur.length)]⟩)
      (fun v => rN - v)
      from (u + 1)
      with v
    · have hv_lt : v < rN := by wr_omega
      wr_set row := (List.range (v - (u + 1))).map fun t => (u, u + 1 + t)
      wr_set cur := ps ++ row
      have hcur_len : cur.length = ps.length + (v - (u + 1)) := by simp [cur, row]
      have hcur_lt_cap : cur.length < cap := by wr_omega
      have hlenU : (cur.map Prod.fst ++ u0.drop cur.length).length = cap := by simp [hu0L]; wr_omega
      have hlenV : (cur.map Prod.snd ++ v0.drop cur.length).length = cap := by simp [hv0L]; wr_omega
      sep_step -- mem[pairsU + pos] := u
      sep_step -- mem[pairsV + pos] := v
      sep_step -- pos := pos + 1
      have hrow1 : (List.range (v + 1 - (u + 1))).map (fun t => (u, u + 1 + t)) = row ++ [(u, v)] := by
        rw [show v + 1 - (u + 1) = (v - (u + 1)) + 1 by wr_omega, List.range_succ, List.map_append, List.map_singleton]
        congr 2; exact Prod.ext rfl (by wr_omega)
      have hcur_lt_u0 : cur.length < u0.length := by rw [hu0L]; exact hcur_lt_cap
      have hcur_lt_v0 : cur.length < v0.length := by rw [hv0L]; exact hcur_lt_cap
      have hsetU : (cur.map Prod.fst ++ u0.drop cur.length).set cur.length u =
          ((ps ++ (List.range (v + 1 - (u + 1))).map (fun t => (u, u + 1 + t))).map Prod.fst) ++
            u0.drop (ps ++ (List.range (v + 1 - (u + 1))).map (fun t => (u, u + 1 + t))).length := by
        rw [hrow1, list_set_append_right_eq _ _ (by simp), List.length_map, Nat.sub_self,
          List.drop_eq_getElem_cons hcur_lt_u0, List.set_cons_zero]
        simp [cur, List.append_assoc, Nat.add_assoc]
      have hsetV : (cur.map Prod.snd ++ v0.drop cur.length).set cur.length v =
          ((ps ++ (List.range (v + 1 - (u + 1))).map (fun t => (u, u + 1 + t))).map Prod.snd) ++
            v0.drop (ps ++ (List.range (v + 1 - (u + 1))).map (fun t => (u, u + 1 + t))).length := by
        rw [hrow1, list_set_append_right_eq _ _ (by simp), List.length_map, Nat.sub_self,
          List.drop_eq_getElem_cons hcur_lt_v0, List.set_cons_zero]
        simp [cur, List.append_assoc, Nat.add_assoc]
      sep_apply (congrArg (Assn.list pU) hsetU)
      sep_apply (congrArg (Assn.list pV) hsetV)
      sep_step -- v := v + 1
    · have hv_eq : v = rN := by wr_omega
      subst v
      have hps1 : ps ++ (List.range (rN - (u + 1))).map (fun t => (u, u + 1 + t)) = pairsPrefix rN (u + 1) := by
        rw [← pairsFromU_eq hhi (by wr_omega) le_rfl]
        simp [ps, pairsPrefix, List.range_succ, List.flatMap_append]
      rw [← hps1]
    · have hv_eq : v = rN := by wr_omega
      subst v
      have hps1 : ps ++ (List.range (rN - (u + 1))).map (fun t => (u, u + 1 + t)) = pairsPrefix rN (u + 1) := by
        rw [← pairsFromU_eq hhi (by wr_omega) le_rfl]
        simp [ps, pairsPrefix, List.range_succ, List.flatMap_append]
      rw [← hps1]
    · simp only [Expr.size]; push_cast; wr_omega
    · have hv_eq : v = rN := by wr_omega
      subst v
      have hps1 : ps ++ (List.range (rN - (u + 1))).map (fun t => (u, u + 1 + t)) = pairsPrefix rN (u + 1) := by
        rw [← pairsFromU_eq hhi (by wr_omega) le_rfl]
        simp [ps, pairsPrefix, List.range_succ, List.flatMap_append]
      rw [← hps1]
    · have hstep : 40 * (rN - u) * rN = 40 * (rN - (u + 1)) * rN + 40 * rN := by
        have : rN - u = (rN - (u + 1)) + 1 := by wr_omega
        rw [this]; ring
      push_cast; wr_linarith
  -- Exit outer loop: `pairsPrefix rN rN = allPairs rN`
  rw [pairsPrefix_full]
  have hspU : Assn.list pU ((allPairs rN).map Prod.fst ++ u0.drop (allPairs rN).length) ≤
      Assn.list pU ((allPairs rN).map Prod.fst) * Assn.block (pU + (allPairs rN).length) (cap - (allPairs rN).length) := by
    rw [Assn.list_append, List.length_map]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hu0L]))
  have hspV : Assn.list pV ((allPairs rN).map Prod.snd ++ v0.drop (allPairs rN).length) ≤
      Assn.list pV ((allPairs rN).map Prod.snd) * Assn.block (pV + (allPairs rN).length) (cap - (allPairs rN).length) := by
    rw [Assn.list_append, List.length_map]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hv0L]))
  sep_apply hspU; sep_apply hspV
  sep_step -- return pos
  · unfold gfFillPairsCost; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-- Pure constituent list for `(k, rN, assign)` matching `mkRowSpec`. -/
def rowConsList (k rN : ℕ) (assign : List ℕ) : List (List ℕ) :=
  let labelOf (u : ℕ) : List ℕ := (List.range k).filter fun i => assign.getD i rN == u
  let emptyRank (u : ℕ) : ℕ := ((List.range u).filter fun v => (labelOf v).isEmpty).length
  (List.range rN).map fun u =>
    if (labelOf u).isEmpty then [k + emptyRank u] else labelOf u

/-- Builds `encLists (rowConsList k rN assign)` into `constBuf` if the number of empty vertices
is at most `δ` (returning its length `≥ 1`), or returns `0` if more than `δ` vertices are empty. -/
wram_def gfBuildConstBuf (k, δ, rN, assign, constBuf) {
  emptyCnt := 0
  pos := 1
  mem[constBuf] := rN
  for u in 0 .. rN {
    cnt := 0
    for i in 0 .. k {
      if mem[assign + i] == u {
        cnt := cnt + 1
      }
    }
    if cnt == 0 {
      if emptyCnt < δ {
        mem[constBuf + pos] := 1
        mem[constBuf + pos + 1] := k + emptyCnt
        pos := pos + 2
        emptyCnt := emptyCnt + 1
      } else {
        return 0
      }
    } else {
      mem[constBuf + pos] := cnt
      pos := pos + 1
      for i in 0 .. k {
        if mem[assign + i] == u {
          mem[constBuf + pos] := i
          pos := pos + 1
        }
      }
    }
  }
  return pos
}

def gfBuildConstBufSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (k, δ, rN, assign, cap) args => ⨆ (assignA : ℕ) (constBuf : ℕ),
    ⌜args = [k, δ, rN, assignA, constBuf] ∧
      rN ≤ k + δ ∧ assign.length = k ∧ 2 * (k + δ) + 2 ≤ cap ∧
      assignA + k < 2 ^ w ∧ constBuf + cap < 2 ^ w ∧ k + δ + 2 < 2 ^ w⌝ *
    Assn.list assignA assign * Assn.block constBuf cap
  post := fun (k, δ, rN, assign, cap) args res => ⨆ (assignA : ℕ) (constBuf : ℕ),
    let emptyTotal := ((List.range rN).filter fun u =>
      ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length
    let enc := encLists (rowConsList k rN assign)
    ⌜args = [k, δ, rN, assignA, constBuf] ∧
      (if emptyTotal ≤ δ then res = enc.length ∧ 1 ≤ res ∧ res ≤ cap else res = 0)⌝ *
    Assn.list assignA assign *
    (if emptyTotal ≤ δ then
      Assn.list constBuf enc * Assn.block (constBuf + enc.length) (cap - enc.length)
     else Assn.block constBuf cap)

def gfBuildConstBufCost (k δ : ℕ) : ℕ :=
  (k + δ + 1) * (100 * k + 160) + 100

private lemma rowConsList_prefix_len_le {k δ rN u : ℕ} {assign : List ℕ}
    (_hrN : rN ≤ k + δ) (_hu : u ≤ rN)
    (_hemp : ((List.range u).filter fun v => ((List.range k).filter fun i => assign.getD i rN == v).isEmpty).length ≤ δ) :
    let pref := ((List.range u).map fun v =>
      let lbl := (List.range k).filter fun i => assign.getD i rN == v
      let rk := ((List.range v).filter fun v' => ((List.range k).filter fun i => assign.getD i rN == v').isEmpty).length
      if lbl.isEmpty then [k + rk] else lbl)
    1 + (pref.flatMap encList).length ≤ 1 + u + k + ((List.range u).filter fun v =>
      ((List.range k).filter fun i => assign.getD i rN == v).isEmpty).length := by
  dsimp only
  have hgo : ∀ m ≤ u,
      let pref := ((List.range m).map fun v =>
        let lbl := (List.range k).filter fun i => assign.getD i rN == v
        let rk := ((List.range v).filter fun v' => ((List.range k).filter fun i => assign.getD i rN == v').isEmpty).length
        if lbl.isEmpty then [k + rk] else lbl)
      let lblSum := ((List.range m).map fun v => ((List.range k).filter fun i => assign.getD i rN == v).length).sum
      let empCnt := ((List.range m).filter fun v => ((List.range k).filter fun i => assign.getD i rN == v).isEmpty).length
      (pref.flatMap encList).length = m + lblSum + empCnt := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have ihm' := ihm (by wr_omega)
      dsimp only at ihm' ⊢
      simp only [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.length_append, List.sum_append, List.sum_singleton,
        List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hem : ((List.range k).filter fun i => assign.getD i rN == m).isEmpty = true
      · have hlen0 : ((List.range k).filter fun i => assign.getD i rN == m).length = 0 := by
          rw [List.isEmpty_iff] at hem; rw [hem]; rfl
        simp only [hem, ↓reduceIte, encList, List.length_cons, List.length_nil, hlen0, ihm']
        wr_omega
      · have hne : ((List.range k).filter fun i => assign.getD i rN == m).isEmpty = false := by
          cases h : ((List.range k).filter fun i => assign.getD i rN == m).isEmpty
          · rfl
          · exact absurd h hem
        simp only [hne, Bool.false_eq_true, ↓reduceIte, encList, List.length_cons, List.length_nil, ihm']
        wr_omega
  have h1 := hgo u le_rfl
  -- Sum of disjoint filtered slices of `List.range k` is `≤ k`.
  have hlbl_le : ((List.range u).map fun v => ((List.range k).filter fun i => assign.getD i rN == v).length).sum ≤ k := by
    have hnd : ((List.range u).flatMap fun v => (List.range k).filter fun i => assign.getD i rN == v).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun _ _ => List.Nodup.filter _ List.nodup_range, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun v1 _ v2 _ hne i hi1 hi2 => ?_
      have h1' : assign.getD i rN = v1 := by simpa using (List.mem_filter.mp hi1).2
      have h2' : assign.getD i rN = v2 := by simpa using (List.mem_filter.mp hi2).2
      exact hne (h1'.symm.trans h2')
    have hsub : ((List.range u).flatMap fun v => (List.range k).filter fun i => assign.getD i rN == v).toFinset ⊆ Finset.range k := by
      intro i hi
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hi) with ⟨_, _, hi'⟩
      exact Finset.mem_range.mpr (List.mem_range.mp (List.mem_filter.mp hi').1)
    rw [← List.length_flatMap, ← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (by simp)
  dsimp only at h1; wr_omega

set_option maxHeartbeats 1200000 in
theorem gfBuildConstBuf_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some gfBuildConstBuf) :
    Meets w prog f ((gfBuildConstBufSpec w).withCost fun x _ => gfBuildConstBufCost x.1 x.2.1) := by
  sep_enter ⟨k, δ, rN, assign, cap⟩ with hrN hlen hcap hassW hcbW hkdW
  refine se_unpack_block (pre := [Assn.list assignA assign]) (post := []) fun cb0 hcb0L => ?_
  have hw1 : 1 < 2 ^ w := by wr_omega
  let labelOf (u : ℕ) : List ℕ := (List.range k).filter fun i => assign.getD i rN == u
  let emptyRank (u : ℕ) : ℕ := ((List.range u).filter fun v => (labelOf v).isEmpty).length
  let prefEnc (u : ℕ) : List ℕ :=
    rN :: (((List.range u).map fun v => if (labelOf v).isEmpty then [k + emptyRank v] else labelOf v).flatMap encList)
  sep_step; sep_step; sep_step -- emptyCnt := 0, pos := 1, mem[constBuf] := rN
  have hset0 : cb0.set 0 rN = prefEnc 0 ++ cb0.drop 1 := by
    cases cb0 with
    | nil => simp at hcb0L; wr_omega
    | cons _ _ => simp [prefEnc]
  sep_apply (congrArg (Assn.list constBuf) hset0)
  sep_for fun u =>
    ⟨[k, δ, rN, assignA, constBuf, emptyRank u, (prefEnc u).length, u,
      if u = 0 then 0 else (labelOf (u - 1)).length, if u = 0 then 0 else k],
     emptyRank u ≤ δ,
     (rN - u) * (100 * k + 140) + 40,
     [Assn.list assignA assign,
      Assn.list constBuf (prefEnc u ++ cb0.drop (prefEnc u).length)]⟩
  · have hpref_le : (prefEnc u).length ≤ 1 + u + k + emptyRank u := by
      have h1 := rowConsList_prefix_len_le hrN (by wr_omega : u ≤ rN) (by assumption)
      dsimp only [prefEnc, emptyRank, labelOf] at h1 ⊢
      simp only [List.length_cons] at ⊢
      wr_omega
    have hpref_cap : (prefEnc u).length < cap := by wr_omega
    sep_step -- cnt := 0
    -- First inner loop: count `cnt = (labelOf u).length`
    sep_for fun i =>
      ⟨[k, δ, rN, assignA, constBuf, emptyRank u, (prefEnc u).length, u,
        ((List.range i).filter fun j => assign.getD j rN == u).length, i],
       True,
       30 * (k - i) + (rN - (u + 1)) * (100 * k + 140) + 55 * k + 90,
       [Assn.list assignA assign,
        Assn.list constBuf (prefEnc u ++ cb0.drop (prefEnc u).length)]⟩
    · have hget : assign[i]'(by wr_omega) = assign.getD i rN := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hcnt1_lt : ((List.range i).filter fun j => assign.getD j rN == u).length + 1 < 2 ^ w := by
        have := List.length_filter_le (fun j => assign.getD j rN == u) (List.range i)
        rw [List.length_range] at this; wr_omega
      sep_step -- if mem[assign + i] == u
      · sep_step -- cnt := cnt + 1
        · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ← hget, hcond]
          simp
      · sep_step -- skip
        · rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ← hget]
          simp [hcond]
    -- Now `cnt = (labelOf u).length`
    have hlen_lbl : (labelOf u).length ≤ k := by
      calc (labelOf u).length ≤ (List.range k).length := List.length_filter_le ..
        _ = k := List.length_range
    sep_step -- if cnt == 0
    · have hnil : labelOf u = [] := List.eq_nil_of_length_eq_zero hcond
      have hempty : (labelOf u).isEmpty = true := by simp [hnil]
      sep_step -- if emptyCnt < δ
      · have hemp1 : emptyRank (u + 1) = emptyRank u + 1 := by
          simp [emptyRank, List.range_succ, List.filter_append, hempty]
        have hpref_cap2 : (prefEnc u).length + 2 ≤ cap := by wr_omega
        have hlen_cb : (prefEnc u ++ cb0.drop (prefEnc u).length).length = cap := by simp [hcb0L]; wr_omega
        sep_step -- mem[constBuf + pos] := 1
        sep_step -- mem[constBuf + pos + 1] := k + emptyCnt
        sep_step -- pos := pos + 2
        have hpref1 : prefEnc (u + 1) = prefEnc u ++ [1, k + emptyRank u] := by
          simp [prefEnc, List.range_succ, List.flatMap_append, hnil, encList]
        have hset2 : ((prefEnc u ++ cb0.drop (prefEnc u).length).set (prefEnc u).length 1).set
            ((prefEnc u).length + 1) (k + emptyRank u) =
            prefEnc (u + 1) ++ cb0.drop (prefEnc (u + 1)).length := by
          rw [hpref1, List.length_append, show [1, k + emptyRank u].length = 2 from rfl]
          have hd2 : cb0.drop (prefEnc u).length =
              cb0[(prefEnc u).length]'(by wr_omega) :: cb0[(prefEnc u).length + 1]'(by wr_omega) ::
                cb0.drop ((prefEnc u).length + 2) := by
            rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]
          rw [list_set_append_right_eq _ _ le_rfl, Nat.sub_self, hd2, List.set_cons_zero,
            list_set_append_right_eq _ _ (by wr_omega), show (prefEnc u).length + 1 - (prefEnc u).length = 1 by wr_omega,
            List.set_cons_succ, List.set_cons_zero, List.append_assoc]
          simp
        sep_apply (congrArg (Assn.list constBuf) hset2)
        sep_step -- emptyCnt := emptyCnt + 1
      · -- Early exit: `emptyRank u = δ` and `u` is also empty, so `emptyRank rN > δ`!
        have hemp_gt : δ < emptyRank rN := by
          have hsub : (List.range (u + 1)).Sublist (List.range rN) := list_range_sublist_of_le (by wr_omega)
          have hle := (hsub.filter fun v => (labelOf v).isEmpty).length_le
          rw [List.range_succ, List.filter_append] at hle
          simp only [List.filter_cons, hempty, ↓reduceIte, List.filter_nil, List.length_append,
            List.length_cons, List.length_nil] at hle
          dsimp only [emptyRank] at hinv hcond_1 hle ⊢; wr_omega
        have hne_le : ¬ ((List.range rN).filter fun u =>
            ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ :=
          not_le.mpr hemp_gt
        have hlen_cb : (prefEnc u ++ cb0.drop (prefEnc u).length).length = cap := by simp [hcb0L]; wr_omega
        sep_apply (Assn.list_le_block (a := constBuf) hlen_cb)
        sep_step -- return 0
        · simp only [hne_le, ↓reduceIte]; sep_entail
          have : (0 : ℤ) ≤ (↑rN - (↑u + 1)) * (100 * ↑k + 140) := mul_nonneg (by wr_omega) (by wr_omega)
          wr_omega
        · simp only [hne_le, ↓reduceIte]
    · -- Nonempty `labelOf u`
      have hne_nil : labelOf u ≠ [] := fun h => hcond (by change (labelOf u).length = 0; rw [h]; rfl)
      have hne : (labelOf u).isEmpty = false := by
        cases hl : labelOf u with
        | nil => exact absurd hl hne_nil
        | cons _ _ => rfl
      have hemp1 : emptyRank (u + 1) = emptyRank u := by
        simp [emptyRank, List.range_succ, List.filter_append, hne]
      have hpref1 : prefEnc (u + 1) = prefEnc u ++ (labelOf u).length :: labelOf u := by
        simp [prefEnc, List.range_succ, List.flatMap_append, hne_nil, encList]
      have hpref_next_le : (prefEnc u).length + 1 + (labelOf u).length ≤ cap := by
        have h1 := rowConsList_prefix_len_le (u := u + 1) (assign := assign) hrN (by wr_omega)
          (by change emptyRank (u + 1) ≤ δ; rw [hemp1]; exact hinv)
        have hlen1 : (prefEnc (u + 1)).length = (prefEnc u).length + 1 + (labelOf u).length := by
          rw [hpref1, List.length_append]
          have hc : ((labelOf u).length :: labelOf u).length = (labelOf u).length + 1 := rfl
          wr_omega
        have h1' : (prefEnc (u + 1)).length ≤ 1 + (u + 1) + k + emptyRank (u + 1) := by
          change (rN :: _).length ≤ _
          rw [List.length_cons, Nat.add_comm]
          exact h1
        wr_omega
      have hlen_cb : (prefEnc u ++ cb0.drop (prefEnc u).length).length = cap := by simp [hcb0L]; wr_omega
      sep_step -- mem[constBuf + pos] := cnt
      sep_step -- pos := pos + 1
      have hset_cnt : (prefEnc u ++ cb0.drop (prefEnc u).length).set (prefEnc u).length (labelOf u).length =
          (prefEnc u ++ [(labelOf u).length]) ++ cb0.drop ((prefEnc u).length + 1) := by
        rw [list_set_append_right_eq _ _ le_rfl, Nat.sub_self,
          List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero, List.append_assoc]; simp
      sep_apply (congrArg (Assn.list constBuf) hset_cnt)
      -- Second inner loop: write all `i ∈ labelOf u`
      sep_for fun i =>
        let part := (List.range i).filter fun j => assign.getD j rN == u
        let cur := prefEnc u ++ (labelOf u).length :: part
        ⟨[k, δ, rN, assignA, constBuf, emptyRank u, cur.length, u, (labelOf u).length, i],
         True,
         35 * (k - i) + (rN - (u + 1)) * (100 * k + 140) + 50,
         [Assn.list assignA assign,
          Assn.list constBuf (cur ++ cb0.drop cur.length)]⟩
      · wr_set part := (List.range i).filter fun j => assign.getD j rN == u
        wr_set cur := prefEnc u ++ (labelOf u).length :: part
        have hpart_le : part.length ≤ (labelOf u).length :=
          ((list_range_sublist_of_le (by wr_omega : i ≤ k)).filter _).length_le
        have hcur_len : cur.length = (prefEnc u).length + 1 + part.length := by simp [cur]; wr_omega
        have hget : assign[i]'(by wr_omega) = assign.getD i rN := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step -- if mem[assign + i] == u
        · have hpart1_le : part.length + 1 ≤ (labelOf u).length := by
            have hsub := (list_range_sublist_of_le (by wr_omega : i + 1 ≤ k)).filter (fun j => assign.getD j rN == u)
            have hle := hsub.length_le
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ← hget, hcond_1] at hle
            simpa [part, labelOf] using hle
          have hcur_lt_cap : cur.length < cap := by wr_omega
          have hlen_c : (cur ++ cb0.drop cur.length).length = cap := by simp [hcb0L]; wr_omega
          sep_step -- mem[constBuf + pos] := i
          have hpart1 : ((List.range (i + 1)).filter fun j => assign.getD j rN == u) = part ++ [i] := by
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ← hget, hcond_1]
            simp [part]
          have hset_i : (cur ++ cb0.drop cur.length).set cur.length i =
              (prefEnc u ++ (labelOf u).length :: (part ++ [i])) ++
                cb0.drop (prefEnc u ++ (labelOf u).length :: (part ++ [i])).length := by
            rw [list_set_append_right_eq _ _ le_rfl, Nat.sub_self,
              List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero]
            simp [cur, List.append_assoc, Nat.add_assoc]
          have hset_i' : (cur ++ cb0.drop cur.length).set cur.length i =
              (prefEnc u ++ (labelOf u).length :: ((List.range (i + 1)).filter fun j => assign.getD j rN == u)) ++
                cb0.drop (prefEnc u ++ (labelOf u).length :: ((List.range (i + 1)).filter fun j => assign.getD j rN == u)).length := by
            rw [hpart1]; exact hset_i
          sep_apply (congrArg (Assn.list constBuf) hset_i')
          sep_step -- pos := pos + 1
          · rw [hpart1]; simp [cur]; wr_omega
        · have hpart1 : ((List.range (i + 1)).filter fun j => assign.getD j rN == u) = part := by
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ← hget]
            simp [hcond_1, part]
          sep_step -- skip
          · rw [hpart1]
          · rw [hpart1]
      -- Finish `u` iteration (entailment goals for outer `sep_for`)
      · rw [hpref1]
      · rw [hpref1, List.length_append]
  -- Finished outer loop: `emptyRank rN ≤ δ`!
  have hpref_full : prefEnc rN = encLists (rowConsList k rN assign) := by
    simp [prefEnc, encLists, rowConsList, labelOf, emptyRank]
  have hpref_le : (prefEnc rN).length ≤ cap := by
    have h1 := rowConsList_prefix_len_le hrN le_rfl hinv
    have h1' : (prefEnc rN).length ≤ 1 + rN + k + emptyRank rN := by
      change (rN :: _).length ≤ _
      rw [List.length_cons, Nat.add_comm]
      exact h1
    wr_omega
  have hle_post : ((List.range rN).filter fun u =>
      ((List.range k).filter fun i => assign.getD i rN == u).isEmpty).length ≤ δ := hinv
  have hsp : Assn.list constBuf (prefEnc rN ++ cb0.drop (prefEnc rN).length) ≤
      Assn.list constBuf (encLists (rowConsList k rN assign)) *
        Assn.block (constBuf + (encLists (rowConsList k rN assign)).length)
          (cap - (encLists (rowConsList k rN assign)).length) := by
    rw [hpref_full, Assn.list_append]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hcb0L]))
  sep_apply hsp
  sep_step -- return pos
  · simp only [hle_post, ↓reduceIte]; sep_entail
  · simp only [hle_post, ↓reduceIte, hpref_full]
    exact ⟨trivial, by simp [encLists], by rwa [← hpref_full]⟩
  · unfold gfBuildConstBufCost
    have hle : rN ≤ k + δ := hrN
    have hmul : rN * (100 * k + 149) ≤ (k + δ) * (100 * k + 149) := Nat.mul_le_mul_right _ hle
    simp only [Nat.sub_zero]; push_cast; wr_linarith
  · simp [emptyRank]

end

end MinorDecomp
