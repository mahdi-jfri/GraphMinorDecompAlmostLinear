module

public import MinorDecomp.Nest.Lemma108ChoiceMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The program of the planar choice (a step of `splitEntry`)

This file writes the planar choice of `Lemma108ChoiceMath.lean` as a program on the words `πw` of
the matching.

* `l108GrRow`, `l108Greedy`: the greedy family of disjoint crossing pairs (`l108Used`), one row of
  pairs `(a, b)` at a time.
* `l108Collect`: the unmarked paths in order (`l108Rs`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The greedy family -/

/-- The pairs `(a, b)` with `a < b < e`. -/
theorem l108Row_succ {a e : ℕ} (hae : a + 1 ≤ e) :
    (List.range' (a + 1) (e + 1 - (a + 1))).map (fun b => (a, b)) =
      (List.range' (a + 1) (e - (a + 1))).map (fun b => (a, b)) ++ [(a, e)] := by
  rw [show e + 1 - (a + 1) = (e - (a + 1)) + 1 by wr_omega, List.range'_concat,
    List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 3
  wr_omega

theorem l108GrRun_append (πw us : List ℕ) (L L' : List (ℕ × ℕ)) :
    l108GrRun πw us (L ++ L') = l108GrRun πw (l108GrRun πw us L) L' := by
  simp [l108GrRun, List.foldl_append]

theorem l108GrRun_single (πw us : List ℕ) (q : ℕ × ℕ) :
    l108GrRun πw us [q] = l108GrStep πw us q := rfl

theorem l108GrStep_fire {πw G : List ℕ} {a b : ℕ} (ha : a < G.length) (hb : b < G.length)
    (hpa : a < πw.length) (hpb : b < πw.length) (h1 : G[a] = 0) (h2 : G[b] = 0)
    (h3 : πw[a] < πw[b]) : l108GrStep πw G (a, b) = (G.set a 1).set b 1 := by
  unfold l108GrStep
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hpa,
    List.getD_eq_getElem _ _ hpb]
  simp [h1, h2, h3]

theorem l108GrStep_skip {πw G : List ℕ} {a b : ℕ} (ha : a < G.length) (hb : b < G.length)
    (hpa : a < πw.length) (hpb : b < πw.length) (h : ¬ (G[a] = 0 ∧ G[b] = 0 ∧ πw[a] < πw[b])) :
    l108GrStep πw G (a, b) = G := by
  unfold l108GrStep
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hpa,
    List.getD_eq_getElem _ _ hpb]
  simp only at h ⊢
  rw [ite_eq_right h]

/-- One row of the greedy family: the pairs `(a, b)` for `a < b < u`. -/
wram_def l108GrRow (pw, us, u, a) {
  lo := a + 1
  for b in lo .. u {
    if mem[us + a] == 0 {
      if mem[us + b] == 0 {
        if mem[pw + a] < mem[pw + b] {
          mem[us + a] := 1
          mem[us + b] := 1
        }
      }
    }
  }
  return 0
}

/-- `l108GrRow` does the steps of the greedy family over the row `a`. -/
def l108GrRowSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (πw, us, a) args => ⨆ (pw : ℕ) (usP : ℕ),
    ⌜args = [pw, usP, us.length, a] ∧ 1 < 2 ^ w ∧ a < us.length ∧ us.length ≤ πw.length ∧
      pw + πw.length < 2 ^ w ∧ usP + us.length < 2 ^ w⌝ *
    Assn.list pw πw * Assn.list usP us
  post := fun (πw, us, a) args v => ⨆ (pw : ℕ) (usP : ℕ),
    ⌜args = [pw, usP, us.length, a] ∧ v = 0⌝ *
    Assn.list pw πw * Assn.list usP (l108GrRun πw us (l108Row us.length a))

/-- `l108GrRow` meets `l108GrRowSpec` in time `50 u + 20`. -/
theorem l108GrRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108GrRow) :
    Meets w p f ((l108GrRowSpec w).withCost fun x _ => 50 * x.2.1.length + 20) := by
  sep_enter ⟨πw, us, a⟩ with hw ha hle hpw hus
  sep_step
  sep_for (fun b => ⟨[pw, usP, us.length, a, a + 1, b],
    a + 1 ≤ b ∧ b ≤ us.length, 40 * (us.length - b) + 2,
    [Assn.list pw πw,
      Assn.list usP (l108GrRun πw us ((List.range' (a + 1) (b - (a + 1))).map fun b => (a, b)))]⟩)
  · have hnext : l108GrRun πw us ((List.range' (a + 1) (b + 1 - (a + 1))).map fun b => (a, b)) =
        l108GrStep πw (l108GrRun πw us ((List.range' (a + 1) (b - (a + 1))).map fun b => (a, b)))
          (a, b) := by
      rw [l108Row_succ (by wr_omega), l108GrRun_append, l108GrRun_single]
    rw [hnext]
    have hGl := l108GrRun_length πw us ((List.range' (a + 1) (b - (a + 1))).map fun b => (a, b))
    generalize l108GrRun πw us ((List.range' (a + 1) (b - (a + 1))).map fun b => (a, b)) = G at hGl ⊢
    sep_run
    all_goals first
      | exact (l108GrStep_fire (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hcond hcond_1
          hcond_2).symm
      | exact (l108GrStep_skip (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (fun h => by wr_omega)).symm
  · sep_run
  · simp [l108GrRun]

/-- The greedy family: the rows `a = 0, …, u - 1`. -/
wram_def l108Greedy (rowP : ℕ) (pw, usP, u) {
  for a in 0 .. u {
    z := rowP(pw, usP, u, a)
    skip
  }
  return 0
}

/-- `l108Greedy` does the steps of the greedy family over all pairs. -/
def l108GreedySpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (πw, us) args => ⨆ (pw : ℕ) (usP : ℕ),
    ⌜args = [pw, usP, us.length] ∧ 1 < 2 ^ w ∧ us.length ≤ πw.length ∧
      pw + πw.length < 2 ^ w ∧ usP + us.length < 2 ^ w⌝ *
    Assn.list pw πw * Assn.list usP us
  post := fun (πw, us) args v => ⨆ (pw : ℕ) (usP : ℕ),
    ⌜args = [pw, usP, us.length] ∧ v = 0⌝ *
    Assn.list pw πw * Assn.list usP (l108GrRun πw us (l108Pairs us.length))

theorem l108_range_flatMap_succ (u a : ℕ) :
    (List.range (a + 1)).flatMap (l108Row u) = (List.range a).flatMap (l108Row u) ++ l108Row u a := by
  rw [List.range_succ, List.flatMap_append]
  simp

/-- `l108Greedy` meets `l108GreedySpec` in time `(50 u + 70) u + 20`. -/
theorem l108Greedy_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (l108Greedy rowP))
    (hrow : Meets w p rowP ((l108GrRowSpec w).withCost fun x _ => 50 * x.2.1.length + 20)) :
    Meets w p f ((l108GreedySpec w).withCost fun x _ =>
      (50 * x.2.length + 70) * x.2.length + 20) := by
  sep_enter ⟨πw, us⟩ with hw hle hpw hus
  sep_for (fun a (z : ℕ) => ⟨[pw, usP, us.length, a, z],
    a ≤ us.length, (50 * us.length + 60) * (us.length - a) + 2,
    [Assn.list pw πw,
      Assn.list usP (l108GrRun πw us ((List.range a).flatMap (l108Row us.length)))]⟩) with z0
  · have hGl := l108GrRun_length πw us ((List.range a).flatMap (l108Row us.length))
    generalize hG : l108GrRun πw us ((List.range a).flatMap (l108Row us.length)) = G at hGl ⊢
    rw [← hGl]
    sep_step from (πw, G, a)
    sep_step
    rw [hGl, l108_range_flatMap_succ, l108GrRun_append, hG]
  · sep_run

/-! ## The unmarked paths -/

/-- The places `v < k` where `us` holds `0`, in order. -/
def l108Zeros (us : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun v => us.getD v 0 = 0

theorem l108Zeros_succ (us : List ℕ) (k : ℕ) :
    l108Zeros us (k + 1) = l108Zeros us k ++ if us.getD k 0 = 0 then [k] else [] := by
  unfold l108Zeros
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem l108Zeros_length_le (us : List ℕ) (k : ℕ) : (l108Zeros us k).length ≤ k := by
  unfold l108Zeros
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem l108Rs_eq (πw : List ℕ) (u : ℕ) : l108Rs πw u = l108Zeros (l108Used πw u) u := rfl

theorem l108_set_zeros (l : List ℕ) (n x : ℕ) :
    (l ++ List.replicate (n + 1) 0).set l.length x = (l ++ [x]) ++ List.replicate n 0 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ,
    List.set_cons_zero, List.append_assoc]
  rfl

/-- Write the places where `us` holds `0`, in order, and return their number. -/
wram_def l108Collect (usP, u, dst) {
  n := 0
  for v in 0 .. u {
    if mem[usP + v] == 0 {
      mem[dst + n] := v
      n := n + 1
    }
  }
  return n
}

/-- `l108Collect` writes `l108Zeros us |us|` in a free block of `|us|` words. -/
def l108CollectSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun us args => ⨆ (usP : ℕ) (dst : ℕ),
    ⌜args = [usP, us.length, dst] ∧ 1 < 2 ^ w ∧ usP + us.length < 2 ^ w ∧
      dst + us.length < 2 ^ w⌝ *
    Assn.list usP us * Assn.free dst us.length
  post := fun us args v => ⨆ (usP : ℕ) (dst : ℕ),
    ⌜args = [usP, us.length, dst] ∧ v = (l108Zeros us us.length).length⌝ *
    Assn.list usP us * Assn.list dst (l108Zeros us us.length) *
    Assn.free (dst + (l108Zeros us us.length).length)
      (us.length - (l108Zeros us us.length).length)

/-- `l108Collect` meets `l108CollectSpec` in time `30 u + 20`. -/
theorem l108Collect_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Collect) :
    Meets w p f ((l108CollectSpec w).withCost fun us _ => 30 * us.length + 20) := by
  sep_enter us with hw hus hdst
  sep_apply (show Assn.free dst us.length = Assn.list dst
      (l108Zeros us 0 ++ List.replicate (us.length - (l108Zeros us 0).length) 0) by
    simp [Assn.free, l108Zeros])
  sep_step
  sep_for (fun v => ⟨[usP, us.length, dst, (l108Zeros us v).length, v],
    v ≤ us.length, 20 * (us.length - v) + 2,
    [Assn.list usP us,
      Assn.list dst (l108Zeros us v ++ List.replicate (us.length - (l108Zeros us v).length) 0)]⟩)
  · have hzl := l108Zeros_length_le us v
    have hsucc := l108Zeros_succ us v
    have hg : us.getD v 0 = us[v] := List.getD_eq_getElem _ _ hhi
    sep_step
    · rw [← hg] at hcond
      simp only [hsucc, hcond, ↓reduceIte, List.length_append]
      have hl : (l108Zeros us v ++ List.replicate (us.length - (l108Zeros us v).length) 0).length =
          us.length := by simp; wr_omega
      sep_step
      sep_step
      · rw [show us.length - (l108Zeros us v).length =
          (us.length - ((l108Zeros us v).length + 1)) + 1 by wr_omega, l108_set_zeros]
        simp
    · rw [← hg] at hcond
      simp only [hsucc, hcond, ↓reduceIte, List.append_nil]
      sep_step
  · sep_apply (show Assn.list dst (l108Zeros us us.length ++
        List.replicate (us.length - (l108Zeros us us.length).length) 0) =
        Assn.list dst (l108Zeros us us.length) * Assn.free (dst + (l108Zeros us us.length).length)
          (us.length - (l108Zeros us us.length).length) by
      rw [Assn.list_append, Assn.free])
    sep_run

/-! ## The tests and the first good index -/

/-- The first `v < n` with `P v`, or `n`, when `v` is known by its two properties. -/
theorem l108_find_range (P : ℕ → Bool) {n v : ℕ} (hv : v ≤ n) (hlt : ∀ j < v, P j = false)
    (hat : v < n → P v = true) : ((List.range n).find? P).getD n = v := by
  induction n with
  | zero => simp; wr_omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge n v with hnv | hnv
    · have hv' : v = n + 1 := by wr_omega
      have hnone : (List.range n).find? P = none :=
        List.find?_eq_none.mpr fun x hx => by
          rw [List.mem_range] at hx; simp [hlt x (by wr_omega)]
      simp [hnone, hlt n (by wr_omega), hv']
    · have hih := ih hnv (fun h => hat (by wr_omega))
      rcases Nat.lt_or_ge v n with hvn | hvn
      · have hs : (List.range n).find? P = some v := by
          cases h : (List.range n).find? P with
          | none => rw [h] at hih; simp at hih; wr_omega
          | some x => rw [h] at hih; simp at hih; rw [hih]
        simp [hs]
      · have hvn' : v = n := by wr_omega
        subst hvn'
        have hnone : (List.range v).find? P = none :=
          List.find?_eq_none.mpr fun x hx => by
            rw [List.mem_range] at hx; simp [hlt x hx]
        simp [hnone, hat (by wr_omega)]

/-- A test on the words `πw` of the matching and three places `lo`, `hi` and `m`: it returns `1`
when `P πw lo hi m` holds, and `0` otherwise. -/
def l108TestSpec (w : ℕ) (P : List ℕ → ℕ → ℕ → ℕ → Prop) [∀ πw lo hi m, Decidable (P πw lo hi m)] :
    Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (πw, lo, hi, m) args => ⨆ pw : ℕ,
    ⌜args = [pw, lo, hi, m] ∧ 1 < 2 ^ w ∧ lo < πw.length ∧ hi < πw.length ∧ m < πw.length ∧
      pw + πw.length < 2 ^ w⌝ * Assn.list pw πw
  post := fun (πw, lo, hi, m) args v => ⨆ pw : ℕ,
    ⌜args = [pw, lo, hi, m] ∧ v = if P πw lo hi m then 1 else 0⌝ * Assn.list pw πw

/-- Whether the path `m` misses the block from `lo` to `hi` (`L108Miss`). -/
wram_def l108MissT (pw, lo, hi, m) {
  a := 0
  if m < lo { a := 1 }
  if hi < m { a := 1 }
  b := 0
  if mem[pw + m] < mem[pw + hi] { b := 1 }
  if mem[pw + lo] < mem[pw + m] { b := 1 }
  return a * b
}

/-- `l108MissT` meets `l108TestSpec` for `L108Miss` in time `60`. -/
theorem l108MissT_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MissT) :
    Meets w p f ((l108TestSpec w L108Miss).withCost fun _ _ => 60) := by
  sep_enter ⟨πw, lo, hi, m⟩ with hw hlo hhi hm hpw
  have g1 : πw.getD m 0 = πw[m] := List.getD_eq_getElem _ _ hm
  have g2 : πw.getD lo 0 = πw[lo] := List.getD_eq_getElem _ _ hlo
  have g3 : πw.getD hi 0 = πw[hi] := List.getD_eq_getElem _ _ hhi
  sep_run

/-- Whether the path `m` is a sole guard of the block from `lo` to `hi` (`L108Sole`). -/
wram_def l108SoleT (pw, lo, hi, m) {
  a := 0
  if m < lo {
    if mem[pw + m] < mem[pw + hi] { a := 1 }
  }
  if hi < m {
    if mem[pw + lo] < mem[pw + m] { a := 1 }
  }
  return a
}

/-- `l108SoleT` meets `l108TestSpec` for `L108Sole` in time `40`. -/
theorem l108SoleT_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108SoleT) :
    Meets w p f ((l108TestSpec w L108Sole).withCost fun _ _ => 40) := by
  sep_enter ⟨πw, lo, hi, m⟩ with hw hlo hhi hm hpw
  have g1 : πw.getD m 0 = πw[m] := List.getD_eq_getElem _ _ hm
  have g2 : πw.getD lo 0 = πw[lo] := List.getD_eq_getElem _ _ hlo
  have g3 : πw.getD hi 0 = πw[hi] := List.getD_eq_getElem _ _ hhi
  sep_run

theorem l108_ite_mul4 (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (if A then 1 else 0) * (if B then 1 else 0) * (if C then 1 else 0) * (if D then 1 else 0) =
      (if A ∧ B ∧ C ∧ D then 1 else 0 : ℕ) := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp [*]

/-- Whether block `c` of the unmarked paths `rs` (at `rsP`) is good (`L108Good`). -/
wram_def l108GoodT (missP : ℕ) (pw, rsP, r, u, j0, ju, c) {
  i := c * r
  lo := mem[rsP + i]
  k := i + r - 1
  hi := mem[rsP + k]
  e := u - 1
  m1 := missP(pw, lo, hi, 0)
  m2 := missP(pw, lo, hi, e)
  m3 := missP(pw, lo, hi, j0)
  m4 := missP(pw, lo, hi, ju)
  return m1 * m2 * m3 * m4
}

/-- The common facts of the block tests: `rs` has at least `9 r` places below `u = |πw|`, and
`j0`, `ju` are places of `πw`. -/
abbrev L108BlockPre (w : ℕ) (πw rs : List ℕ) (r j0 ju pw rsP : ℕ) : Prop :=
  1 < 2 ^ w ∧ 1 ≤ r ∧ 9 * r ≤ rs.length ∧ (∀ x ∈ rs, x < πw.length) ∧ j0 < πw.length ∧
    ju < πw.length ∧ pw + πw.length < 2 ^ w ∧ rsP + rs.length < 2 ^ w

/-- `l108GoodT` returns `1` when block `c` is good and `0` otherwise. -/
def l108GoodTSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (πw, rs, r, j0, ju, c) args => ⨆ (pw : ℕ) (rsP : ℕ),
    ⌜args = [pw, rsP, r, πw.length, j0, ju, c] ∧ c < 9 ∧ L108BlockPre w πw rs r j0 ju pw rsP⌝ *
    Assn.list pw πw * Assn.list rsP rs
  post := fun (πw, rs, r, j0, ju, c) args v => ⨆ (pw : ℕ) (rsP : ℕ),
    ⌜args = [pw, rsP, r, πw.length, j0, ju, c] ∧
      v = if L108Good πw πw.length j0 ju (l108Lo rs r c) (l108Hi rs r c) then 1 else 0⌝ *
    Assn.list pw πw * Assn.list rsP rs

/-- `l108GoodT` meets `l108GoodTSpec` in time `320`, when `missP` is `l108MissT`. -/
theorem l108GoodT_meets {w : ℕ} {p : Program} {f missP : ℕ}
    (hp : p.procs[f]? = some (l108GoodT missP))
    (hmiss : Meets w p missP ((l108TestSpec w L108Miss).withCost fun _ _ => 60)) :
    Meets w p f ((l108GoodTSpec w).withCost fun _ _ => 320) := by
  sep_enter ⟨πw, rs, r, j0, ju, c⟩ with hc hB
  obtain ⟨hw, hr, h9, hrs, hj0, hju, hpw, hrsP⟩ := hB
  have h1 : c * r < rs.length := by have := l108_place_lt h9 hc (j := 0) (by wr_omega); wr_omega
  have h2 : c * r + r - 1 < rs.length := by
    have := l108_place_lt h9 hc (j := r - 1) (by wr_omega); wr_omega
  have hlo : rs[c * r] < πw.length := hrs _ (List.getElem_mem _)
  have hhi : rs[c * r + r - 1] < πw.length := hrs _ (List.getElem_mem _)
  have hu : 0 < πw.length := by wr_omega
  have eLo : l108Lo rs r c = rs[c * r] := List.getD_eq_getElem _ _ h1
  have eHi : l108Hi rs r c = rs[c * r + r - 1] := by
    unfold l108Hi; rw [List.getD_eq_getElem _ _ (by wr_omega)]; congr 1; wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (πw, rs[c * r], rs[c * r + r - 1], 0)
  sep_step from (πw, rs[c * r], rs[c * r + r - 1], πw.length - 1)
  sep_step from (πw, rs[c * r], rs[c * r + r - 1], j0)
  sep_step from (πw, rs[c * r], rs[c * r + r - 1], ju)
  sep_run
  · rw [hm1, hm2]; split_ifs <;> wr_omega
  · rw [hm1, hm2, hm3]; split_ifs <;> wr_omega
  · rw [hm1, hm2, hm3, hm4]; split_ifs <;> wr_omega
  · rw [hm1, hm2, hm3, hm4, eLo, eHi]; exact l108_ite_mul4 _ _ _ _

/-! ## The first good block and the first sole guard -/

/-- Block `c` is good, as a `Bool`. -/
def l108GoodB (πw rs : List ℕ) (r j0 ju c : ℕ) : Bool :=
  decide (L108Good πw πw.length j0 ju (l108Lo rs r c) (l108Hi rs r c))

/-- The first good block among `c = 0, …, 8`, or `9` if there is none. -/
wram_def l108PickC (goodP : ℕ) (pw, rsP, r, u, j0, ju) {
  for c in 0 .. 9 {
    g := goodP(pw, rsP, r, u, j0, ju, c)
    if g == 1 { return c }
  }
  return 9
}

/-- `l108PickC` returns the first good block, or `9`. -/
def l108PickCSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (πw, rs, r, j0, ju) args => ⨆ (pw : ℕ) (rsP : ℕ),
    ⌜args = [pw, rsP, r, πw.length, j0, ju] ∧ L108BlockPre w πw rs r j0 ju pw rsP⌝ *
    Assn.list pw πw * Assn.list rsP rs
  post := fun (πw, rs, r, j0, ju) args v => ⨆ (pw : ℕ) (rsP : ℕ),
    ⌜args = [pw, rsP, r, πw.length, j0, ju] ∧
      v = ((List.range 9).find? (l108GoodB πw rs r j0 ju)).getD 9⌝ *
    Assn.list pw πw * Assn.list rsP rs

/-- `l108PickC` meets `l108PickCSpec` in time `3200`, when `goodP` is `l108GoodT`. -/
theorem l108PickC_meets {w : ℕ} {p : Program} {f goodP : ℕ}
    (hp : p.procs[f]? = some (l108PickC goodP))
    (hgood : Meets w p goodP ((l108GoodTSpec w).withCost fun _ _ => 320)) :
    Meets w p f ((l108PickCSpec w).withCost fun _ _ => 3200) := by
  sep_enter ⟨πw, rs, r, j0, ju⟩ with hB
  sep_for (fun c (g : ℕ) => ⟨[pw, rsP, r, πw.length, j0, ju, c, g],
    c ≤ 9 ∧ ∀ j < c, l108GoodB πw rs r j0 ju j = false, 340 * (9 - c) + 2,
    [Assn.list pw πw, Assn.list rsP rs]⟩) with g0
  · sep_step from (πw, rs, r, j0, ju, c)
    sep_run
    · refine (l108_find_range _ (by wr_omega) hinv_1 fun _ => ?_).symm
      unfold l108GoodB
      by_cases h : L108Good πw πw.length j0 ju (l108Lo rs r c) (l108Hi rs r c)
      · exact decide_eq_true h
      · rw [ite_eq_right h] at hg; wr_omega
    · intro j hj
      rcases Nat.lt_or_ge j c with hjc | hjc
      · exact hinv_1 j hjc
      · rw [show j = c by wr_omega]
        unfold l108GoodB
        by_cases h : L108Good πw πw.length j0 ju (l108Lo rs r c) (l108Hi rs r c)
        · rw [ite_eq_left h] at hg; wr_omega
        · exact decide_eq_false h
  · sep_run
    exact (l108_find_range _ le_rfl hinv_1 fun h => absurd h (lt_irrefl _)).symm

/-- The first sole guard `m < u` of the block from `lo` to `hi`, or `u` if there is none. -/
wram_def l108PickM (soleP : ℕ) (pw, u, lo, hi) {
  for m in 0 .. u {
    g := soleP(pw, lo, hi, m)
    if g == 1 { return m }
  }
  return u
}

/-- `l108PickM` returns the first sole guard (`l108SoleM`), or `u = |πw|`. -/
def l108PickMSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (πw, lo, hi) args => ⨆ pw : ℕ,
    ⌜args = [pw, πw.length, lo, hi] ∧ 1 < 2 ^ w ∧ lo < πw.length ∧ hi < πw.length ∧
      pw + πw.length < 2 ^ w⌝ * Assn.list pw πw
  post := fun (πw, lo, hi) args v => ⨆ pw : ℕ,
    ⌜args = [pw, πw.length, lo, hi] ∧ v = (l108SoleM πw πw.length lo hi).getD πw.length⌝ *
    Assn.list pw πw

/-- `l108PickM` meets `l108PickMSpec` in time `70 u + 20`, when `soleP` is `l108SoleT`. -/
theorem l108PickM_meets {w : ℕ} {p : Program} {f soleP : ℕ}
    (hp : p.procs[f]? = some (l108PickM soleP))
    (hsole : Meets w p soleP ((l108TestSpec w L108Sole).withCost fun _ _ => 40)) :
    Meets w p f ((l108PickMSpec w).withCost fun x _ => 70 * x.1.length + 20) := by
  sep_enter ⟨πw, lo, hi⟩ with hw hlo hhi hpw
  sep_for (fun m (g : ℕ) => ⟨[pw, πw.length, lo, hi, m, g],
    m ≤ πw.length ∧ ∀ j < m, decide (L108Sole πw lo hi j) = false, 60 * (πw.length - m) + 2,
    [Assn.list pw πw]⟩) with g0
  · sep_step from (πw, lo, hi, m)
    sep_run
    · refine (l108_find_range _ (by wr_omega) hinv_1 fun _ => ?_).symm
      by_cases h : L108Sole πw lo hi m
      · exact decide_eq_true h
      · rw [ite_eq_right h] at hg; wr_omega
    · intro j hj
      rcases Nat.lt_or_ge j m with hjm | hjm
      · exact hinv_1 j hjm
      · rw [show j = m by wr_omega]
        by_cases h : L108Sole πw lo hi m
        · rw [ite_eq_left h] at hg; wr_omega
        · exact decide_eq_false h
  · sep_run
    exact (l108_find_range _ le_rfl hinv_1 fun h => absurd h (lt_irrefl _)).symm

end

end MinorDecomp
