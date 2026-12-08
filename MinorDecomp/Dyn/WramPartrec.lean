module

public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Sep.CostSpec
public import WordRAM.Link
public import Mathlib.Computability.PartrecCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Deterministic Word-RAM Compiler for `Computable` Functions (`WramPartrec`)

Compiles any total computable function `f : ℕ → ℕ` (`Computable f`, via `Nat.Partrec.Code.exists_code`)
into a heap-free deterministic `WordRAM.Module String` with computable word-size bound `B : ℕ → ℕ`
and computable step-cost bound `T : ℕ → ℕ`.

Used in `DynMSO2Main.lean` to evaluate the computable vertex-linear coefficient `C : ℕ → ℕ` of
`LeanContract` at runtime inside `dynInit` (`C (2 * k + 3)` and `C (k + 2)`), deriving the exact
bag-count factor `M(k)` in `O_k(1)` time and `0` heap space.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

section WramPartrecPrimitives

/-- Computes `Nat.sqrt n` by linear scan (`O(√n + 1)` steps, requires `(n + 2)^2 < 2^ws`). -/
wram_def prSqrt (n) {
  s := 0
  while (s + 1) * (s + 1) < n + 1 {
    s := s + 1
  }
  return s
}

def prSqrtSpec (ws : ℕ) : Spec ℕ where
  pre := fun n args => ⌜args = [n] ∧ (n + 2) * (n + 2) + 16 < 2 ^ ws⌝
  post := fun n args r => ⌜args = [n] ∧ r = Nat.sqrt n⌝

theorem prSqrt_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some prSqrt) :
    Meets ws prog f ((prSqrtSpec ws).withCost fun n _ => 25 * (n + 1) + 25) := by
  sep_enter n with hws
  sep_words
  have hbound : ∀ s ≤ Nat.sqrt n, s + 1 < 2 ^ ws ∧ (s + 1) * (s + 1) < 2 ^ ws := fun s hs => by
    have h1 : s + 1 ≤ n + 1 := le_trans (Nat.add_le_add_right hs 1) (Nat.add_le_add_right (Nat.sqrt_le_self n) 1)
    have h2 : (s + 1) * (s + 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have h3 : s + 1 ≤ (s + 1) * (s + 1) := Nat.le_mul_self _
    wr_omega
  have hinit_bd := hbound 0 (Nat.zero_le _)
  sep_step -- s := 0
  sep_while (fun s : ℕ =>
    (⟨[n, s], s ≤ Nat.sqrt n ∧ s + 1 < 2 ^ ws ∧ (s + 1) * (s + 1) < 2 ^ ws,
      25 * (Nat.sqrt n + 1 - s) + 12, []⟩ : SInv))
    (fun s => Nat.sqrt n + 1 - s)
    from 0 with s
  · have hle : (s + 1) * (s + 1) ≤ n := by wr_omega
    have hs1 : s + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hle
    have hnext_bd := hbound (s + 1) hs1
    sep_step -- s := s + 1
  · have hgt : n < (s + 1) * (s + 1) := by wr_omega
    have hsq : s * s ≤ n := Nat.le_sqrt.mp hinv
    have hreq : s = Nat.sqrt n := by
      have h1 : s ≤ Nat.sqrt n := hinv
      have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt.mpr hgt
      wr_omega
    subst hreq
    sep_step -- return s
  · have : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    push_cast; wr_linarith

/-- Computes Cantor/Szudzik pair `Nat.pair a b = if a < b then b*b + a else a*a + a + b`. -/
wram_def prPair (a, b) {
  if a < b {
    return b * b + a
  } else {
    return a * a + a + b
  }
}

def prPairSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ (max a b + 2) * (max a b + 2) + 16 < 2 ^ ws⌝
  post := fun (a, b) args r => ⌜args = [a, b] ∧ r = Nat.pair a b⌝

theorem prPair_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some prPair) :
    Meets ws prog f ((prPairSpec ws).withCost fun _ _ => 30) := by
  sep_enter ⟨a, b⟩ with hws
  sep_words
  have ha_le : a ≤ max a b := le_max_left a b
  have hb_le : b ≤ max a b := le_max_right a b
  have hbb : b * b + a < 2 ^ ws := by
    have : b * b ≤ (max a b) * (max a b) := Nat.mul_le_mul hb_le hb_le
    wr_nlinarith
  have haa : a * a + a + b < 2 ^ ws := by
    have : a * a ≤ (max a b) * (max a b) := Nat.mul_le_mul ha_le ha_le
    wr_nlinarith
  sep_step -- if a < b
  · have heq : b * b + a = Nat.pair a b := by simp [Nat.pair, hcond]
    sep_step -- return b * b + a
  · have heq : a * a + a + b = Nat.pair a b := by simp [Nat.pair, hcond]
    sep_step -- return a * a + a + b

/-- Computes `(Nat.unpair n).1`. -/
wram_def prLeft (sqrtP : ℕ) (n) {
  s := sqrtP(n)
  d := n - s * s
  if d < s {
    return d
  } else {
    return s
  }
}

/-- Computes `(Nat.unpair n).2`. -/
wram_def prRight (sqrtP : ℕ) (n) {
  s := sqrtP(n)
  d := n - s * s
  if d < s {
    return s
  } else {
    return d - s
  }
}

def prLeftSpec (ws : ℕ) : Spec ℕ where
  pre := fun n args => ⌜args = [n] ∧ (n + 2) * (n + 2) + 16 < 2 ^ ws⌝
  post := fun n args r => ⌜args = [n] ∧ r = (Nat.unpair n).1⌝

def prRightSpec (ws : ℕ) : Spec ℕ where
  pre := fun n args => ⌜args = [n] ∧ (n + 2) * (n + 2) + 16 < 2 ^ ws⌝
  post := fun n args r => ⌜args = [n] ∧ r = (Nat.unpair n).2⌝

theorem prLeft_meets {ws : ℕ} {prog : Program} {f sqrtP : ℕ}
    (hf : prog.procs[f]? = some (prLeft sqrtP))
    (hsq : Meets ws prog sqrtP ((prSqrtSpec ws).withCost fun n _ => 25 * (n + 1) + 25)) :
    Meets ws prog f ((prLeftSpec ws).withCost fun n _ => 25 * (n + 1) + 70) := by
  sep_enter n with hws
  sep_words
  sep_step from n -- s := sqrtP(n)
  have hs_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  sep_step -- d := n - s * s
  subst d
  sep_step -- if d < s
  · have heq : n - Nat.sqrt n * Nat.sqrt n = (Nat.unpair n).1 := by
      simp [Nat.unpair, hcond]
    sep_step -- return d
  · have heq : Nat.sqrt n = (Nat.unpair n).1 := by
      have hnot : ¬ n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n := by wr_omega
      simp [Nat.unpair, hnot]
    sep_step -- return s

theorem prRight_meets {ws : ℕ} {prog : Program} {f sqrtP : ℕ}
    (hf : prog.procs[f]? = some (prRight sqrtP))
    (hsq : Meets ws prog sqrtP ((prSqrtSpec ws).withCost fun n _ => 25 * (n + 1) + 25)) :
    Meets ws prog f ((prRightSpec ws).withCost fun n _ => 25 * (n + 1) + 70) := by
  sep_enter n with hws
  sep_words
  sep_step from n -- s := sqrtP(n)
  have hs_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  sep_step -- d := n - s * s
  subst d
  sep_step -- if d < s
  · have heq : Nat.sqrt n = (Nat.unpair n).2 := by
      simp [Nat.unpair, hcond]
    sep_step -- return s
  · have heq : n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n = (Nat.unpair n).2 := by
      have hnot : ¬ n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n := by wr_omega
      simp [Nat.unpair, hnot]
    sep_step -- return d - s

wram_def prZero (_x) {
  return 0
}

wram_def prSucc (x) {
  return x + 1
}

wram_def prPairCode (fP gP pairP : ℕ) (x) {
  a := fP(x)
  b := gP(x)
  r := pairP(a, b)
  return r
}

wram_def prCompCode (fP gP : ℕ) (x) {
  y := gP(x)
  r := fP(y)
  return r
}

wram_def prPrecCode (leftP rightP pairP fP gP : ℕ) (x) {
  a := leftP(x)
  n := rightP(x)
  acc := fP(a)
  i := 0
  while i < n {
    p1 := pairP(i, acc)
    p2 := pairP(a, p1)
    acc := gP(p2)
    i := i + 1
  }
  return acc
}

wram_def prRfindCode (leftP rightP pairP fP : ℕ) (x) {
  a := leftP(x)
  m := rightP(x)
  arg := pairP(a, m)
  v := fP(arg)
  while 0 < v {
    m := m + 1
    arg := pairP(a, m)
    v := fP(arg)
  }
  return m
}

end WramPartrecPrimitives

section WramPartrecCompiler

open Nat.Partrec

/-- Compiles a `Nat.Partrec.Code` into a list of uniquely-prefixed deterministic procedures.
The entry procedure is named `pfx`. -/
def compileCodeEntries : String → Code → List (String × ((String → ℕ) → Stmt))
  | pfx, .zero => [(pfx, fun _ => prZero)]
  | pfx, .succ => [(pfx, fun _ => prSucc)]
  | pfx, .left => [(pfx, fun (i : String → ℕ) => prLeft (i "prSqrt"))]
  | pfx, .right => [(pfx, fun (i : String → ℕ) => prRight (i "prSqrt"))]
  | pfx, .pair cf cg =>
    compileCodeEntries (pfx ++ "_L") cf ++
    compileCodeEntries (pfx ++ "_R") cg ++
    [(pfx, fun (i : String → ℕ) => prPairCode (i (pfx ++ "_L")) (i (pfx ++ "_R")) (i "prPair"))]
  | pfx, .comp cf cg =>
    compileCodeEntries (pfx ++ "_L") cf ++
    compileCodeEntries (pfx ++ "_R") cg ++
    [(pfx, fun (i : String → ℕ) => prCompCode (i (pfx ++ "_L")) (i (pfx ++ "_R")))]
  | pfx, .prec cf cg =>
    compileCodeEntries (pfx ++ "_L") cf ++
    compileCodeEntries (pfx ++ "_R") cg ++
    [(pfx, fun (i : String → ℕ) => prPrecCode (i "prLeft") (i "prRight") (i "prPair") (i (pfx ++ "_L")) (i (pfx ++ "_R")))]
  | pfx, .rfind' cf =>
    compileCodeEntries (pfx ++ "_L") cf ++
    [(pfx, fun (i : String → ℕ) => prRfindCode (i "prLeft") (i "prRight") (i "prPair") (i (pfx ++ "_L")))]

private lemma compileCodeEntries_names_prefix (pfx : String) (c : Code) :
    ∀ s ∈ (compileCodeEntries pfx c).map Prod.fst, ∃ suf : String, s = pfx ++ suf := by
  induction c generalizing pfx with
  | zero | succ | left | right =>
    intro s hs; simp [compileCodeEntries] at hs; exact ⟨"", by simp [hs]⟩
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    intro s hs
    simp only [compileCodeEntries, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    rcases hs with (hf | hg) | rfl
    · obtain ⟨suf, rfl⟩ := ihf _ s hf; exact ⟨"_L" ++ suf, by simp [String.append_assoc]⟩
    · obtain ⟨suf, rfl⟩ := ihg _ s hg; exact ⟨"_R" ++ suf, by simp [String.append_assoc]⟩
    · exact ⟨"", by simp⟩
  | rfind' cf ihf =>
    intro s hs
    simp only [compileCodeEntries, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    rcases hs with hf | rfl
    · obtain ⟨suf, rfl⟩ := ihf _ s hf; exact ⟨"_L" ++ suf, by simp [String.append_assoc]⟩
    · exact ⟨"", by simp⟩

private lemma compileCodeEntries_names_nodup (pfx : String) (c : Code) :
    ((compileCodeEntries pfx c).map Prod.fst).Nodup := by
  induction c generalizing pfx with
  | zero | succ | left | right => simp [compileCodeEntries]
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    simp only [compileCodeEntries, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ihf _, ihg _, ?_⟩, List.nodup_singleton _, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨sx, rfl⟩ := compileCodeEntries_names_prefix _ _ x hx
      obtain ⟨sy, rfl⟩ := compileCodeEntries_names_prefix _ _ y hy
      have h1 := congrArg String.toList hxy
      simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq] at h1
      simp at h1
    · intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      have hxp : x = pfx := hxy.trans hy
      rw [hxp] at hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨s, hs⟩ := compileCodeEntries_names_prefix _ _ pfx h
        have := congrArg String.length hs
        have hL : ("_L" : String).length = 2 := by decide
        simp [String.length_append, hL] at this; wr_omega
      · obtain ⟨s, hs⟩ := compileCodeEntries_names_prefix _ _ pfx h
        have := congrArg String.length hs
        have hR : ("_R" : String).length = 2 := by decide
        simp [String.length_append, hR] at this; wr_omega
  | rfind' cf ihf =>
    simp only [compileCodeEntries, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨ihf _, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    have hxp : x = pfx := hxy.trans hy
    rw [hxp] at hx
    obtain ⟨s, hs⟩ := compileCodeEntries_names_prefix _ _ pfx hx
    have := congrArg String.length hs
    have hL : ("_L" : String).length = 2 := by decide
    simp [String.length_append, hL] at this; wr_omega

private lemma compileCodeEntries_noRand (pfx : String) (c : Code) :
    ∀ e ∈ compileCodeEntries pfx c, ∀ idx, (e.2 idx).NoRand := by
  induction c generalizing pfx with
  | zero => intro e he idx; simp [compileCodeEntries] at he; rcases he with rfl; simp [prZero, Stmt.NoRand]
  | succ => intro e he idx; simp [compileCodeEntries] at he; rcases he with rfl; simp [prSucc, Stmt.NoRand]
  | left => intro e he idx; simp [compileCodeEntries] at he; rcases he with rfl; simp [prLeft, Stmt.NoRand]
  | right => intro e he idx; simp [compileCodeEntries] at he; rcases he with rfl; simp [prRight, Stmt.NoRand]
  | pair cf cg ihf ihg =>
    intro e he idx
    simp only [compileCodeEntries, List.mem_append, List.mem_singleton] at he
    rcases he with (h | h) | rfl
    · exact ihf _ e h idx
    · exact ihg _ e h idx
    · simp [prPairCode, Stmt.NoRand]
  | comp cf cg ihf ihg =>
    intro e he idx
    simp only [compileCodeEntries, List.mem_append, List.mem_singleton] at he
    rcases he with (h | h) | rfl
    · exact ihf _ e h idx
    · exact ihg _ e h idx
    · simp [prCompCode, Stmt.NoRand]
  | prec cf cg ihf ihg =>
    intro e he idx
    simp only [compileCodeEntries, List.mem_append, List.mem_singleton] at he
    rcases he with (h | h) | rfl
    · exact ihf _ e h idx
    · exact ihg _ e h idx
    · simp [prPrecCode, Stmt.NoRand]
  | rfind' cf ihf =>
    intro e he idx
    simp only [compileCodeEntries, List.mem_append, List.mem_singleton] at he
    rcases he with h | rfl
    · exact ihf _ e h idx
    · simp [prRfindCode, Stmt.NoRand]

/-- Full deterministic Word-RAM module evaluating `code : Nat.Partrec.Code` under entry `"prEntry"`. -/
def partrecMod (code : Code) : WordRAM.Module String :=
  ⟨[("prSqrt", fun _ => prSqrt),
    ("prPair", fun _ => prPair),
    ("prLeft", fun i => prLeft (i "prSqrt")),
    ("prRight", fun i => prRight (i "prSqrt"))] ++
   compileCodeEntries "prEntry" code⟩

theorem partrecMod_noRand (code : Code) : (partrecMod code).NoRand := by
  intro e he idx
  simp only [partrecMod, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl | rfl | rfl) | hc
  · simp [prSqrt, Stmt.NoRand]
  · simp [prPair, Stmt.NoRand]
  · simp [prLeft, Stmt.NoRand]
  · simp [prRight, Stmt.NoRand]
  · exact compileCodeEntries_noRand "prEntry" code e hc idx

theorem partrecMod_names_nodup (code : Code) : (partrecMod code).names.Nodup := by
  simp only [partrecMod, WordRAM.Module.names, List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨by decide, compileCodeEntries_names_nodup "prEntry" code, ?_⟩
  intro x hx y hy hxy
  obtain ⟨s, rfl⟩ := compileCodeEntries_names_prefix "prEntry" code y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    (have h := congrArg String.toList hxy; simp [String.toList_append] at h)

theorem partrecMod_entry_mem (code : Code) : "prEntry" ∈ (partrecMod code).names := by
  simp only [partrecMod, WordRAM.Module.names, List.map_append, List.mem_append]
  right
  cases code <;> simp [compileCodeEntries]

/-- Recursive upper bound on the step cost of `compileCodeEntries` whenever `evaln k c x = some v`. -/
def codeEvalCost : ℕ → Code → ℕ
  | 0, _ => 0
  | k + 1, .zero => 20
  | k + 1, .succ => 20
  | k + 1, .left => 25 * (k + 1) + 70
  | k + 1, .right => 25 * (k + 1) + 70
  | k + 1, .pair cf cg => codeEvalCost (k + 1) cf + codeEvalCost (k + 1) cg + 80
  | k + 1, .comp cf cg => codeEvalCost (k + 1) cf + codeEvalCost (k + 1) cg + 50
  | k + 1, .prec cf cg =>
      50 * (k + 1) + 200 + codeEvalCost (k + 1) cf + (k + 1) * (codeEvalCost (k + 1) cg + 100)
  | k + 1, .rfind' cf =>
      50 * (k + 1) + 200 + (k + 1) * (codeEvalCost (k + 1) cf + 100)

/-- Recursive upper bound on the maximum word value touched by `compileCodeEntries` whenever
`evaln k c x = some v` (strictly monotone in `k` and primitive recursive in `k`). -/
def codeEvalBound : ℕ → Code → ℕ
  | 0, _ => 32
  | k + 1, .zero => k + 32
  | k + 1, .succ => k + 32
  | k + 1, .left => (k + 3) * (k + 3) + 32
  | k + 1, .right => (k + 3) * (k + 3) + 32
  | k + 1, .pair cf cg =>
      let B := max (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg)
      (B + 3) * (B + 3) + 32
  | k + 1, .comp cf cg => max (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg) + 32
  | k + 1, .prec cf cg =>
      let B := max (max (k + 3) (codeEvalBound (k + 1) cf)) (codeEvalBound (k + 1) cg)
      (B + 3) * (B + 3) + 32
  | k + 1, .rfind' cf =>
      let B := max (k + 3) (codeEvalBound (k + 1) cf)
      (B + 3) * (B + 3) + 32

private lemma codeEvalBound_mono : ∀ {k₁ k₂ : ℕ} (c : Code), k₁ ≤ k₂ →
    codeEvalBound k₁ c ≤ codeEvalBound k₂ c
  | 0, 0, _, _ => le_rfl
  | 0, k₂ + 1, c, _ => by
    cases c <;> unfold codeEvalBound <;> first | wr_omega | (dsimp only; wr_nlinarith)
  | k₁ + 1, 0, _, h => by wr_omega
  | k₁ + 1, k₂ + 1, .zero, h => by unfold codeEvalBound; wr_omega
  | k₁ + 1, k₂ + 1, .succ, h => by unfold codeEvalBound; wr_omega
  | k₁ + 1, k₂ + 1, .left, h => by unfold codeEvalBound; wr_nlinarith
  | k₁ + 1, k₂ + 1, .right, h => by unfold codeEvalBound; wr_nlinarith
  | k₁ + 1, k₂ + 1, .pair cf cg, h => by
    unfold codeEvalBound; dsimp only
    have h1 := codeEvalBound_mono cf h
    have h2 := codeEvalBound_mono cg h
    have hm : max (codeEvalBound (k₁ + 1) cf) (codeEvalBound (k₁ + 1) cg) ≤
        max (codeEvalBound (k₂ + 1) cf) (codeEvalBound (k₂ + 1) cg) := max_le_max h1 h2
    have := Nat.mul_le_mul (Nat.add_le_add_right hm 3) (Nat.add_le_add_right hm 3)
    wr_omega
  | k₁ + 1, k₂ + 1, .comp cf cg, h => by
    unfold codeEvalBound
    have h1 := codeEvalBound_mono cf h
    have h2 := codeEvalBound_mono cg h
    have hm := max_le_max h1 h2; wr_omega
  | k₁ + 1, k₂ + 1, .prec cf cg, h => by
    unfold codeEvalBound; dsimp only
    have h1 := codeEvalBound_mono cf h
    have h2 := codeEvalBound_mono cg h
    have hm : max (max (k₁ + 3) (codeEvalBound (k₁ + 1) cf)) (codeEvalBound (k₁ + 1) cg) ≤
        max (max (k₂ + 3) (codeEvalBound (k₂ + 1) cf)) (codeEvalBound (k₂ + 1) cg) :=
      max_le_max (max_le_max (by wr_omega) h1) h2
    have := Nat.mul_le_mul (Nat.add_le_add_right hm 3) (Nat.add_le_add_right hm 3)
    wr_omega
  | k₁ + 1, k₂ + 1, .rfind' cf, h => by
    unfold codeEvalBound; dsimp only
    have h1 := codeEvalBound_mono cf h
    have hm := max_le_max (show k₁ + 3 ≤ k₂ + 3 by wr_omega) h1
    have := Nat.mul_le_mul (Nat.add_le_add_right hm 3) (Nat.add_le_add_right hm 3)
    wr_omega

private lemma evaln_val_lt_bound : ∀ {k : ℕ} {c : Code} {x v : ℕ},
    v ∈ Code.evaln k c x → v < codeEvalBound k c
  | 0, _, _, _, h => by simp [Code.evaln] at h
  | k + 1, .zero, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      pure, Option.some.injEq] at h
    rcases h with ⟨_, _, rfl⟩; unfold codeEvalBound; wr_omega
  | k + 1, .succ, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      pure, Option.some.injEq] at h
    rcases h with ⟨hx, _, rfl⟩; unfold codeEvalBound; wr_omega
  | k + 1, .left, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      pure, Option.some.injEq] at h
    rcases h with ⟨hx, _, rfl⟩
    have : (Nat.unpair x).1 ≤ x := Nat.unpair_left_le x
    unfold codeEvalBound; wr_nlinarith
  | k + 1, .right, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      pure, Option.some.injEq] at h
    rcases h with ⟨hx, _, rfl⟩
    have : (Nat.unpair x).2 ≤ x := Nat.unpair_right_le x
    unfold codeEvalBound; wr_nlinarith
  | k + 1, .pair cf cg, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Seq.seq] at h
    rcases h with ⟨_, _, hseq⟩
    cases ha : Code.evaln (k + 1) cf x with
    | none => simp [ha] at hseq
    | some a =>
      cases hb : Code.evaln (k + 1) cg x with
      | none => simp [ha, hb] at hseq
      | some b =>
        simp only [ha, hb] at hseq
        rcases hseq with ⟨f1, hf1, hf2⟩
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hf1 hf2
        subst hf1; subst hf2
        have h1 := evaln_val_lt_bound ha
        have h2 := evaln_val_lt_bound hb
        wr_set B := max (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg)
        have h1' : a < B := lt_of_lt_of_le h1 (le_max_left _ _)
        have h2' : b < B := lt_of_lt_of_le h2 (le_max_right _ _)
        unfold codeEvalBound; dsimp only [Nat.pair]
        dsimp only [B] at h1' h2'
        split_ifs <;> wr_nlinarith
  | k + 1, .comp cf cg, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at h
    rcases h with ⟨_, _, y, hy, hv⟩
    have h1 := evaln_val_lt_bound hv
    unfold codeEvalBound; wr_omega
  | k + 1, .prec cf cg, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Nat.unpaired] at h
    rcases h with ⟨hx, _, hrec⟩
    cases hn : (Nat.unpair x).2 with
    | zero =>
      rw [hn] at hrec
      have h1 := evaln_val_lt_bound hrec
      unfold codeEvalBound; dsimp only
      have : codeEvalBound (k + 1) cf ≤ max (max (k + 3) (codeEvalBound (k + 1) cf)) (codeEvalBound (k + 1) cg) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      wr_nlinarith
    | succ y =>
      rw [hn] at hrec; simp only [Option.bind_eq_some_iff] at hrec
      rcases hrec with ⟨_, _, hv⟩
      have h1 := evaln_val_lt_bound hv
      unfold codeEvalBound; dsimp only
      have : codeEvalBound (k + 1) cg ≤ max (max (k + 3) (codeEvalBound (k + 1) cf)) (codeEvalBound (k + 1) cg) :=
        le_max_right _ _
      wr_nlinarith
  | k + 1, .rfind' cf, x, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Nat.unpaired] at h
    rcases h with ⟨hx, _, r, _, hite⟩
    split_ifs at hite with hr0
    · simp only [pure, Option.some.injEq] at hite; subst hite
      have : (Nat.unpair x).2 ≤ x := Nat.unpair_right_le x
      unfold codeEvalBound; dsimp only
      have : k + 3 ≤ max (k + 3) (codeEvalBound (k + 1) cf) := le_max_left _ _
      wr_nlinarith
    · exact lt_of_lt_of_le (evaln_val_lt_bound hite) (codeEvalBound_mono (.rfind' cf) (Nat.le_succ k))

private lemma primrec_max_comp {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun k => max (f k) (g k)) :=
  (Primrec.nat_add.comp hf (Primrec.nat_sub.comp hg hf)).of_eq fun k => by wr_omega

private lemma primrec_codeEvalBound (c : Code) : Primrec (fun k => codeEvalBound k c) := by
  have haux : Primrec (fun k => codeEvalBound (k + 1) c) := by
    induction c with
    | zero => exact Primrec.nat_add.comp Primrec.id (Primrec.const 32)
    | succ => exact Primrec.nat_add.comp Primrec.id (Primrec.const 32)
    | left =>
      have ha : Primrec (fun k => k + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp ha ha) (Primrec.const 32)
    | right =>
      have ha : Primrec (fun k => k + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp ha ha) (Primrec.const 32)
    | pair cf cg ihf ihg =>
      have hm : Primrec (fun k => max (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg) + 3) :=
        Primrec.nat_add.comp (primrec_max_comp ihf ihg) (Primrec.const 3)
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp hm hm) (Primrec.const 32)
    | comp cf cg ihf ihg =>
      exact Primrec.nat_add.comp (primrec_max_comp ihf ihg) (Primrec.const 32)
    | prec cf cg ihf ihg =>
      have hk3 : Primrec (fun k => k + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
      have hm : Primrec (fun k => max (max (k + 3) (codeEvalBound (k + 1) cf)) (codeEvalBound (k + 1) cg) + 3) :=
        Primrec.nat_add.comp (primrec_max_comp (primrec_max_comp hk3 ihf) ihg) (Primrec.const 3)
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp hm hm) (Primrec.const 32)
    | rfind' cf ihf =>
      have hk3 : Primrec (fun k => k + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
      have hm : Primrec (fun k => max (k + 3) (codeEvalBound (k + 1) cf) + 3) :=
        Primrec.nat_add.comp (primrec_max_comp hk3 ihf) (Primrec.const 3)
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp hm hm) (Primrec.const 32)
  exact (Primrec.nat_casesOn Primrec.id (Primrec.const 32)
    (show Primrec₂ (fun _ n => codeEvalBound (n + 1) c) from haux.comp Primrec.snd)).of_eq fun k => by
    cases k <;> simp [codeEvalBound]

private lemma primrec_codeEvalCost (c : Code) : Primrec (fun k => codeEvalCost k c) := by
  have haux : Primrec (fun k => codeEvalCost (k + 1) c) := by
    induction c with
    | zero => exact Primrec.const 20
    | succ => exact Primrec.const 20
    | left =>
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 25) (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 70)
    | right =>
      exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 25) (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 70)
    | pair cf cg ihf ihg =>
      exact Primrec.nat_add.comp (Primrec.nat_add.comp ihf ihg) (Primrec.const 80)
    | comp cf cg ihf ihg =>
      exact Primrec.nat_add.comp (Primrec.nat_add.comp ihf ihg) (Primrec.const 50)
    | prec cf cg ihf ihg =>
      have hk1 : Primrec (fun k => k + 1) := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
      have h1 : Primrec (fun k => 50 * (k + 1) + 200 + codeEvalCost (k + 1) cf) :=
        Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 50) hk1) (Primrec.const 200)) ihf
      have h2 : Primrec (fun k => (k + 1) * (codeEvalCost (k + 1) cg + 100)) :=
        Primrec.nat_mul.comp hk1 (Primrec.nat_add.comp ihg (Primrec.const 100))
      exact Primrec.nat_add.comp h1 h2
    | rfind' cf ihf =>
      have hk1 : Primrec (fun k => k + 1) := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
      have h1 : Primrec (fun k => 50 * (k + 1) + 200) :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 50) hk1) (Primrec.const 200)
      have h2 : Primrec (fun k => (k + 1) * (codeEvalCost (k + 1) cf + 100)) :=
        Primrec.nat_mul.comp hk1 (Primrec.nat_add.comp ihf (Primrec.const 100))
      exact Primrec.nat_add.comp h1 h2
  exact (Primrec.nat_casesOn Primrec.id (Primrec.const 0)
    (show Primrec₂ (fun _ n => codeEvalCost (n + 1) c) from haux.comp Primrec.snd)).of_eq fun k => by
    cases k <;> simp [codeEvalCost]

/-- Specification for a compiled `Nat.Partrec.Code` procedure at bound `k`. -/
def codeEvalSpec (ws : ℕ) (c : Code) : Spec (ℕ × ℕ) where
  pre := fun (k, x) args =>
    ⌜args = [x] ∧ (Code.evaln k c x).isSome ∧ codeEvalBound k c < 2 ^ ws⌝
  post := fun (k, x) args r =>
    ⌜args = [x] ∧ r ∈ Code.evaln k c x⌝

private lemma prec_evaln_chain {cf cg : Code} :
    ∀ {k a n v : ℕ},
      v ∈ Code.evaln (k + 1) (.prec cf cg) (Nat.pair a n) →
      ∃ seq : ℕ → ℕ,
        seq 0 ∈ Code.evaln (k + 1) cf a ∧
        seq n = v ∧
        ∀ i < n, seq (i + 1) ∈ Code.evaln (k + 1) cg (Nat.pair a (Nat.pair i (seq i)))
  | k, a, 0, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Nat.unpaired, Nat.unpair_pair] at h
    rcases h with ⟨_, _, hf⟩
    exact ⟨fun _ => v, hf, rfl, fun _ hi => by wr_omega⟩
  | 0, a, n + 1, v, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Nat.unpaired, Nat.unpair_pair] at h
    rcases h with ⟨_, _, i, hi, _⟩
    simp [Code.evaln] at hi
  | k + 1, a, n + 1, v, h => by
    rw [Option.mem_def, Code.evaln] at h
    simp only [bind, Option.bind_eq_some_iff, Option.guard_eq_some', Nat.unpaired, Nat.unpair_pair] at h
    rcases h with ⟨_, _, prev, hprev, hcg⟩
    obtain ⟨seq, h0, hn, hstep⟩ := prec_evaln_chain hprev
    refine ⟨fun j => if j ≤ n then seq j else v, by simp; exact Code.evaln_mono (Nat.le_succ _) h0,
      by simp, fun i hi => ?_⟩
    by_cases hin : i < n
    · have hi1 : i + 1 ≤ n := by wr_omega
      simp only [show i ≤ n by wr_omega, hi1, ↓reduceIte]
      exact Code.evaln_mono (Nat.le_succ _) (hstep i hin)
    · have hieq : i = n := by wr_omega
      subst i
      simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by wr_omega, hn]
      exact hcg

private lemma rfind_evaln_chain {cf : Code} :
    ∀ {k a m r : ℕ},
      r ∈ Code.evaln k (.rfind' cf) (Nat.pair a m) →
      m ≤ r ∧ r - m < k ∧
      0 ∈ Code.evaln k cf (Nat.pair a r) ∧
      ∀ j, m ≤ j → j < r → ∃ w > 0, w ∈ Code.evaln k cf (Nat.pair a j)
  | 0, _, _, _, h => by simp [Code.evaln] at h
  | k + 1, a, m, r, h => by
    simp only [Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Nat.unpaired, Nat.unpair_pair] at h
    rcases h with ⟨_, _, w, hw, hite⟩
    split_ifs at hite with hw0
    · simp only [pure, Option.some.injEq] at hite; subst hite; subst hw0
      exact ⟨le_rfl, by wr_omega, hw, fun j hj1 hj2 => by wr_omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := rfind_evaln_chain hite
      refine ⟨by wr_omega, by wr_omega, Code.evaln_mono (Nat.le_succ k) h3, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · subst hjm; exact ⟨w, by wr_omega, hw⟩
      · obtain ⟨w', hw', hmem⟩ := h4 j (by wr_omega) hj2
        exact ⟨w', hw', Code.evaln_mono (Nat.le_succ k) hmem⟩

private lemma compileCodeEntries_meets {ws : ℕ} {prog : Program} {idx : String → ℕ}
    (hleft : Meets ws prog (idx "prLeft") ((prLeftSpec ws).withCost fun n _ => 25 * (n + 1) + 70))
    (hright : Meets ws prog (idx "prRight") ((prRightSpec ws).withCost fun n _ => 25 * (n + 1) + 70))
    (hpair : Meets ws prog (idx "prPair") ((prPairSpec ws).withCost fun _ _ => 30))
    (hsqrt : Meets ws prog (idx "prSqrt") ((prSqrtSpec ws).withCost fun n _ => 25 * (n + 1) + 25)) :
    ∀ (c : Code) (pfx : String),
      (∀ e ∈ compileCodeEntries pfx c, prog.procs[idx e.1]? = some (e.2 idx)) →
      Meets ws prog (idx pfx) ((codeEvalSpec ws c).withCost fun (k, _) _ => codeEvalCost k c) := by
  intro c
  induction c with
  | zero =>
    intro pfx hpl
    have hf : prog.procs[idx pfx]? = some prZero :=
      hpl (pfx, fun _ => prZero) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hv0 : v = 0 := by
        simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', pure, Option.some.injEq] at hv
        rcases hv with ⟨_, _, rfl⟩; rfl
      subst hv0
      have hce : codeEvalCost (k + 1) Code.zero = 20 := rfl
      sep_words
      sep_step
  | succ =>
    intro pfx hpl
    have hf : prog.procs[idx pfx]? = some prSucc :=
      hpl (pfx, fun _ => prSucc) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hxk : x ≤ k ∧ v = x + 1 := by
        simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', pure, Option.some.injEq] at hv
        rcases hv with ⟨_, hle, rfl⟩; exact ⟨hle, rfl⟩
      have hx1_ws : x + 1 < 2 ^ ws := by unfold codeEvalBound at hws; wr_omega
      have hce : codeEvalCost (k + 1) Code.succ = 20 := rfl
      sep_words
      sep_step
  | left =>
    intro pfx hpl
    have hf : prog.procs[idx pfx]? = some (prLeft (idx "prSqrt")) :=
      hpl (pfx, fun i => prLeft (i "prSqrt")) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hxk : x ≤ k ∧ v = (Nat.unpair x).1 := by
        simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', pure, Option.some.injEq] at hv
        rcases hv with ⟨_, hle, rfl⟩
        exact ⟨hle, rfl⟩
      have hx_ws : (x + 2) * (x + 2) + 16 < 2 ^ ws := by
        unfold codeEvalBound at hws
        have : (x + 2) * (x + 2) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_omega
      have hce : codeEvalCost (k + 1) Code.left = 25 * (k + 1) + 70 := rfl
      sep_words
      sep_step from x -- s := sqrtP(x)
      have hs_le : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
      sep_step -- d := x - s * s
      subst d
      sep_step -- if d < s
      · have heq : x - Nat.sqrt x * Nat.sqrt x = (Nat.unpair x).1 := by simp [Nat.unpair, hcond]
        have hcost : 25 * (x + 1) + 25 ≤ 25 * (k + 1) + 25 := by wr_omega
        sep_step
      · have heq : Nat.sqrt x = (Nat.unpair x).1 := by
          have hnot : ¬ x - Nat.sqrt x * Nat.sqrt x < Nat.sqrt x := by wr_omega
          simp [Nat.unpair, hnot]
        have hcost : 25 * (x + 1) + 25 ≤ 25 * (k + 1) + 25 := by wr_omega
        sep_step
  | right =>
    intro pfx hpl
    have hf : prog.procs[idx pfx]? = some (prRight (idx "prSqrt")) :=
      hpl (pfx, fun i => prRight (i "prSqrt")) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hxk : x ≤ k ∧ v = (Nat.unpair x).2 := by
        simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', pure, Option.some.injEq] at hv
        rcases hv with ⟨_, hle, rfl⟩
        exact ⟨hle, rfl⟩
      have hx_ws : (x + 2) * (x + 2) + 16 < 2 ^ ws := by
        unfold codeEvalBound at hws
        have : (x + 2) * (x + 2) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        wr_omega
      have hce : codeEvalCost (k + 1) Code.right = 25 * (k + 1) + 70 := rfl
      sep_words
      sep_step from x
      have hs_le : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
      sep_step -- d := x - s * s
      subst d
      sep_step -- if d < s
      · have heq : Nat.sqrt x = (Nat.unpair x).2 := by simp [Nat.unpair, hcond]
        have hcost : 25 * (x + 1) + 25 ≤ 25 * (k + 1) + 25 := by wr_omega
        sep_step
      · have heq : x - Nat.sqrt x * Nat.sqrt x - Nat.sqrt x = (Nat.unpair x).2 := by
          have hnot : ¬ x - Nat.sqrt x * Nat.sqrt x < Nat.sqrt x := by wr_omega
          simp [Nat.unpair, hnot]
        have hcost : 25 * (x + 1) + 25 ≤ 25 * (k + 1) + 25 := by wr_omega
        sep_step
  | pair cf cg ihf ihg =>
    intro pfx hpl
    have hplF : ∀ e ∈ compileCodeEntries (pfx ++ "_L") cf, prog.procs[idx e.1]? = some (e.2 idx) :=
      fun e he => hpl e (by simp [compileCodeEntries, he])
    have hplG : ∀ e ∈ compileCodeEntries (pfx ++ "_R") cg, prog.procs[idx e.1]? = some (e.2 idx) :=
      fun e he => hpl e (by simp [compileCodeEntries, he])
    have hmf := ihf (pfx ++ "_L") hplF
    have hmg := ihg (pfx ++ "_R") hplG
    have hf : prog.procs[idx pfx]? = some (prPairCode (idx (pfx ++ "_L")) (idx (pfx ++ "_R")) (idx "prPair")) :=
      hpl (pfx, fun i => prPairCode (i (pfx ++ "_L")) (i (pfx ++ "_R")) (i "prPair")) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hv' := hv
      simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some', Seq.seq] at hv'
      rcases hv' with ⟨_, hxk, hseq⟩
      cases ha : Code.evaln (k + 1) cf x with
      | none => simp [ha] at hseq
      | some a =>
        cases hb : Code.evaln (k + 1) cg x with
        | none => simp [ha, hb] at hseq
        | some b =>
          simp only [ha, hb] at hseq
          rcases hseq with ⟨f1, hf1, hf2⟩
          simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hf1 hf2
          subst hf1; subst hf2
          have hwsF : codeEvalBound (k + 1) cf < 2 ^ ws := by
            unfold codeEvalBound at hws; dsimp only at hws
            have := le_max_left (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg); wr_nlinarith
          have hwsG : codeEvalBound (k + 1) cg < 2 ^ ws := by
            unfold codeEvalBound at hws; dsimp only at hws
            have := le_max_right (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg); wr_nlinarith
          sep_words
          have hsomeF : (Code.evaln (k + 1) cf x).isSome := Option.isSome_iff_exists.mpr ⟨a, ha⟩
          have hsomeG : (Code.evaln (k + 1) cg x).isSome := Option.isSome_iff_exists.mpr ⟨b, hb⟩
          sep_step from (k + 1, x) -- a := fP(x)
          sep_step from (k + 1, x) -- b := gP(x)
          have ha_eq : a_1 = a := Option.some.inj (‹a_1 ∈ Code.evaln (k + 1) cf x›.symm.trans ha)
          have hb_eq : b_1 = b := Option.some.inj (‹b_1 ∈ Code.evaln (k + 1) cg x›.symm.trans hb)
          subst a_1; subst b_1
          have hwsP : (max a b + 2) * (max a b + 2) + 16 < 2 ^ ws := by
            have h1 := evaln_val_lt_bound ha
            have h2 := evaln_val_lt_bound hb
            unfold codeEvalBound at hws; dsimp only at hws
            have hm : max a b + 2 ≤ max (codeEvalBound (k + 1) cf) (codeEvalBound (k + 1) cg) + 3 := by
              have := max_le_max (show a ≤ codeEvalBound (k + 1) cf by wr_omega) (show b ≤ codeEvalBound (k + 1) cg by wr_omega); wr_omega
            have := Nat.mul_le_mul hm hm; wr_omega
          sep_step from (a, b) -- r := pairP(a, b)
          have hce : codeEvalCost (k + 1) (cf.pair cg) =
              codeEvalCost (k + 1) cf + codeEvalCost (k + 1) cg + 80 := rfl
          sep_step -- return r
  | comp cf cg ihf ihg =>
    intro pfx hpl
    have hmf := ihf (pfx ++ "_L") (fun e he => hpl e (by simp [compileCodeEntries, he]))
    have hmg := ihg (pfx ++ "_R") (fun e he => hpl e (by simp [compileCodeEntries, he]))
    have hf : prog.procs[idx pfx]? = some (prCompCode (idx (pfx ++ "_L")) (idx (pfx ++ "_R"))) :=
      hpl (pfx, fun i => prCompCode (i (pfx ++ "_L")) (i (pfx ++ "_R"))) (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hv' := hv
      simp only [Code.evaln, bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hv'
      rcases hv' with ⟨hxk, _, y, hy, hfv⟩
      have hwsF : codeEvalBound (k + 1) cf < 2 ^ ws := by unfold codeEvalBound at hws; wr_omega
      have hwsG : codeEvalBound (k + 1) cg < 2 ^ ws := by unfold codeEvalBound at hws; wr_omega
      sep_words
      have hsomeG : (Code.evaln (k + 1) cg x).isSome := Option.isSome_iff_exists.mpr ⟨y, hy⟩
      sep_step from (k + 1, x) -- y := gP(x)
      have hy_eq : y_1 = y := Option.some.inj (‹y_1 ∈ Code.evaln (k + 1) cg x›.symm.trans hy)
      subst y_1
      have hsomeF : (Code.evaln (k + 1) cf y).isSome := Option.isSome_iff_exists.mpr ⟨v, hfv⟩
      sep_step from (k + 1, y) -- r := fP(y)
      have hr_eq : r = v := Option.some.inj (‹r ∈ Code.evaln (k + 1) cf y›.symm.trans hfv)
      subst r
      have hce : codeEvalCost (k + 1) (cf.comp cg) =
          codeEvalCost (k + 1) cf + codeEvalCost (k + 1) cg + 50 := rfl
      sep_step -- return r
  | prec cf cg ihf ihg =>
    intro pfx hpl
    have hmf := ihf (pfx ++ "_L") (fun e he => hpl e (by simp [compileCodeEntries, he]))
    have hmg := ihg (pfx ++ "_R") (fun e he => hpl e (by simp [compileCodeEntries, he]))
    have hf : prog.procs[idx pfx]? =
        some (prPrecCode (idx "prLeft") (idx "prRight") (idx "prPair") (idx (pfx ++ "_L")) (idx (pfx ++ "_R"))) :=
      hpl (pfx, fun i => prPrecCode (i "prLeft") (i "prRight") (i "prPair") (i (pfx ++ "_L")) (i (pfx ++ "_R")))
        (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hxk : x < k + 1 := Code.evaln_bound hv
      wr_set a := (Nat.unpair x).1
      wr_set n := (Nat.unpair x).2
      have hpair_x : Nat.pair a n = x := Nat.pair_unpair x
      have ha_le : a ≤ x := Nat.unpair_left_le x
      have hn_le : n ≤ x := Nat.unpair_right_le x
      obtain ⟨seq, hseq0, hseqn, hseqstep⟩ := prec_evaln_chain (hpair_x.symm ▸ hv)
      wr_set Bmax := max (max (k + 3) (codeEvalBound (k + 1) cf)) (codeEvalBound (k + 1) cg)
      have hB_k3 : k + 3 ≤ Bmax := le_trans (le_max_left _ _) (le_max_left _ _)
      have hB_cf : codeEvalBound (k + 1) cf ≤ Bmax := le_trans (le_max_right _ _) (le_max_left _ _)
      have hB_cg : codeEvalBound (k + 1) cg ≤ Bmax := le_max_right _ _
      have hws_B : (Bmax + 3) * (Bmax + 3) + 32 < 2 ^ ws := hws
      have hwsX : (x + 2) * (x + 2) + 16 < 2 ^ ws := by
        have : x + 2 ≤ Bmax + 3 := by wr_omega
        wr_nlinarith
      have hwsF : codeEvalBound (k + 1) cf < 2 ^ ws := by wr_nlinarith
      have hwsG : codeEvalBound (k + 1) cg < 2 ^ ws := by wr_nlinarith
      sep_words
      sep_step from x -- a := leftP(x)
      sep_step from x -- n := rightP(x)
      have hsome0 : (Code.evaln (k + 1) cf a).isSome := Option.isSome_iff_exists.mpr ⟨seq 0, hseq0⟩
      sep_step from (k + 1, a) -- acc := fP(a)
      have hacc0 : acc = seq 0 := Option.some.inj (‹acc ∈ Code.evaln (k + 1) cf a›.symm.trans hseq0)
      subst hacc0
      sep_step -- i := 0
      wr_set stepC := codeEvalCost (k + 1) cg + 100
      sep_while (fun st : ℕ × ℕ × ℕ =>
        let i := st.1
        (⟨[x, a, n, seq i, i, st.2.1, st.2.2],
          i ≤ n,
          (n - i) * stepC + 14,
          []⟩ : SInv))
        (fun st => n - st.1)
        from (0, 0, 0) with ⟨i, p10, p20⟩
      · have hi_lt : i < n := by wr_omega
        have hstep_i := hseqstep i hi_lt
        have harg_lt : Nat.pair a (Nat.pair i (seq i)) < k + 1 := Code.evaln_bound hstep_i
        have hseqi_lt : seq i < k + 1 := by
          have h1 := Nat.unpair_right_le (Nat.pair a (Nat.pair i (seq i)))
          rw [Nat.unpair_pair] at h1
          have h2 := Nat.unpair_right_le (Nat.pair i (seq i))
          rw [Nat.unpair_pair] at h2; wr_omega
        have hwsP1 : (max i (seq i) + 2) * (max i (seq i) + 2) + 16 < 2 ^ ws := by
          have : max i (seq i) + 2 ≤ Bmax + 3 := by wr_omega
          have := Nat.mul_le_mul this this; wr_omega
        have hp1_lt : Nat.pair i (seq i) < k + 1 := by
          have h1 := Nat.unpair_right_le (Nat.pair a (Nat.pair i (seq i)))
          rw [Nat.unpair_pair] at h1; wr_omega
        have hwsP2 : (max a (Nat.pair i (seq i)) + 2) * (max a (Nat.pair i (seq i)) + 2) + 16 < 2 ^ ws := by
          have : max a (Nat.pair i (seq i)) + 2 ≤ Bmax + 3 := by wr_omega
          have := Nat.mul_le_mul this this; wr_omega
        have hstep_split : ((n : ℤ) - (i : ℤ)) * (stepC : ℤ) =
            ((n : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
        sep_step from (i, seq i) -- p1 := pairP(i, acc)
        sep_step from (a, Nat.pair i (seq i)) -- p2 := pairP(a, p1)
        have hsomeG : (Code.evaln (k + 1) cg (Nat.pair a (Nat.pair i (seq i)))).isSome :=
          Option.isSome_iff_exists.mpr ⟨seq (i + 1), hstep_i⟩
        sep_step from (k + 1, Nat.pair a (Nat.pair i (seq i))) -- acc := gP(p2)
        have hacc' : acc = seq (i + 1) := Option.some.inj (‹acc ∈ Code.evaln (k + 1) cg _›.symm.trans hstep_i)
        subst hacc'
        sep_step -- i := i + 1
      · have hieq : i = n := by wr_omega
        subst hieq
        rw [hseqn]
        sep_step -- return acc
      · have h1 : n * stepC ≤ (k + 1) * stepC := Nat.mul_le_mul_right stepC (by wr_omega)
        have h2 : 25 * (x + 1) + 70 ≤ 25 * (k + 1) + 70 := by wr_omega
        have hce : codeEvalCost (k + 1) (cf.prec cg) =
            50 * (k + 1) + 200 + codeEvalCost (k + 1) cf + (k + 1) * stepC := rfl
        rw [hce]; simp only [Nat.cast_zero, sub_zero]; wr_omega
  | rfind' cf ihf =>
    intro pfx hpl
    have hmf := ihf (pfx ++ "_L") (fun e he => hpl e (by simp [compileCodeEntries, he]))
    have hf : prog.procs[idx pfx]? =
        some (prRfindCode (idx "prLeft") (idx "prRight") (idx "prPair") (idx (pfx ++ "_L"))) :=
      hpl (pfx, fun i => prRfindCode (i "prLeft") (i "prRight") (i "prPair") (i (pfx ++ "_L")))
        (by simp [compileCodeEntries])
    sep_enter ⟨k, x⟩ with hsome hws
    cases k with
    | zero => simp [Code.evaln] at hsome
    | succ k =>
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
      have hxk : x < k + 1 := Code.evaln_bound hr
      wr_set a := (Nat.unpair x).1
      wr_set m0 := (Nat.unpair x).2
      have hpair_x : Nat.pair a m0 = x := Nat.pair_unpair x
      have ha_le : a ≤ x := Nat.unpair_left_le x
      have hm0_le : m0 ≤ x := Nat.unpair_right_le x
      obtain ⟨hm0_r, hdiff_lt, h0_r, hpos_lt⟩ := rfind_evaln_chain (hpair_x.symm ▸ hr)
      wr_set Bmax := max (k + 3) (codeEvalBound (k + 1) cf)
      have hB_k3 : k + 3 ≤ Bmax := le_max_left _ _
      have hB_cf : codeEvalBound (k + 1) cf ≤ Bmax := le_max_right _ _
      have hws_B : (Bmax + 3) * (Bmax + 3) + 32 < 2 ^ ws := hws
      have hwsX : (x + 2) * (x + 2) + 16 < 2 ^ ws := by
        have : x + 2 ≤ Bmax + 3 := by wr_omega
        wr_nlinarith
      have hwsF : codeEvalBound (k + 1) cf < 2 ^ ws := by wr_nlinarith
      have hpair_step : ∀ m, m0 ≤ m → m ≤ r →
          ∃ w, w ∈ Code.evaln (k + 1) cf (Nat.pair a m) ∧ (w = 0 ↔ m = r) := by
        intro m hm1 hm2
        by_cases hmr : m = r
        · subst hmr; exact ⟨0, h0_r, by simp⟩
        · obtain ⟨w, hw_pos, hw_mem⟩ := hpos_lt m hm1 (by wr_omega)
          exact ⟨w, hw_mem, by wr_omega⟩
      sep_words
      sep_step from x -- a := leftP(x)
      sep_step from x -- m := rightP(x)
      have hwsP0 : (max a m0 + 2) * (max a m0 + 2) + 16 < 2 ^ ws := by
        have : max a m0 + 2 ≤ Bmax + 3 := by wr_omega
        have := Nat.mul_le_mul this this; wr_omega
      sep_step from (a, m0) -- arg := pairP(a, m0)
      obtain ⟨v0, hv0_mem, hv0_iff⟩ := hpair_step m0 le_rfl hm0_r
      have hsome0 : (Code.evaln (k + 1) cf (Nat.pair a m0)).isSome := Option.isSome_iff_exists.mpr ⟨v0, hv0_mem⟩
      sep_step from (k + 1, Nat.pair a m0) -- v := fP(arg)
      have hv0_eq : v = v0 := Option.some.inj (‹v ∈ Code.evaln (k + 1) cf _›.symm.trans hv0_mem)
      rw [← hv0_eq] at hv0_iff
      wr_set stepC := codeEvalCost (k + 1) cf + 100
      sep_while (fun st : ℕ × ℕ =>
        let m := st.1
        let vCur := st.2
        (⟨[x, a, m, Nat.pair a m, vCur],
          m0 ≤ m ∧ m ≤ r ∧ (vCur = 0 ↔ m = r),
          (r - m) * stepC + 14,
          []⟩ : SInv))
        (fun st => r - st.1)
        from (m0, v) with ⟨m, vCur⟩
      · have hmr : m < r := by
          have : vCur ≠ 0 := by wr_omega
          have : m ≠ r := fun h => this (hinv_2.mpr h)
          wr_omega
        have hm1_le : m + 1 ≤ r := by wr_omega
        obtain ⟨v1, hv1_mem, hv1_iff⟩ := hpair_step (m + 1) (by wr_omega) hm1_le
        have hm1_lt_k : m + 1 < k + 1 := by
          have := Code.evaln_bound hv1_mem
          have h2 := Nat.unpair_right_le (Nat.pair a (m + 1))
          rw [Nat.unpair_pair] at h2; wr_omega
        have hwsP1 : (max a (m + 1) + 2) * (max a (m + 1) + 2) + 16 < 2 ^ ws := by
          have : max a (m + 1) + 2 ≤ Bmax + 3 := by wr_omega
          have := Nat.mul_le_mul this this; wr_omega
        have hm1_ws : m + 1 < 2 ^ ws := by wr_nlinarith
        have hstep_split : ((r : ℤ) - (m : ℤ)) * (stepC : ℤ) =
            ((r : ℤ) - ((m + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
        sep_step -- m := m + 1
        sep_step from (a, m + 1) -- arg := pairP(a, m)
        have hsome1 : (Code.evaln (k + 1) cf (Nat.pair a (m + 1))).isSome := Option.isSome_iff_exists.mpr ⟨v1, hv1_mem⟩
        sep_step from (k + 1, Nat.pair a (m + 1)) -- v := fP(arg)
        have hv1_eq : v_1 = v1 := Option.some.inj (‹v_1 ∈ Code.evaln (k + 1) cf _›.symm.trans hv1_mem)
        rw [← hv1_eq] at hv1_iff
        exact hv1_iff
      · have hmr : m = r := hinv_2.mp (by wr_omega)
        subst hmr
        sep_step -- return m
      · have h1 : (r - m0) * stepC + codeEvalCost (k + 1) cf ≤ (k + 1) * stepC := by
          have hle := Nat.mul_le_mul_right stepC (show (r - m0) + 1 ≤ k + 1 by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at hle
          have hle2 : codeEvalCost (k + 1) cf ≤ stepC := by dsimp only [stepC]; wr_omega
          wr_omega
        have h2 : 25 * (x + 1) + 70 ≤ 25 * (k + 1) + 70 := by wr_omega
        have hs : ((r : ℤ) - (m0 : ℤ)) * (stepC : ℤ) = (((r - m0) * stepC : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hm0_r]
        have hce : codeEvalCost (k + 1) cf.rfind' =
            50 * (k + 1) + 200 + (k + 1) * stepC := rfl
        rw [hce]; wr_omega

/-- **Main theorem (`wram_of_computable`):** Every total `Computable` function `f : ℕ → ℕ` is
implemented by a heap-free deterministic `WordRAM.Module String` with computable word-size bound
`B : ℕ → ℕ` and computable step-cost bound `T : ℕ → ℕ`. -/
theorem wram_of_computable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ (m : WordRAM.Module String) (entry : String) (B T : ℕ → ℕ),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      Computable B ∧ Computable T ∧
      ∀ ws prog idx, m.Placed prog idx →
        Meets ws prog (idx entry)
          (({ pre := fun x args => ⌜args = [x] ∧ B x < 2 ^ ws⌝,
              post := fun x args r => ⌜args = [x] ∧ r = f x⌝ } : Spec ℕ).withCost fun x _ => T x) := by
  have hpr : Nat.Partrec (fun x => Part.some (f x)) := Partrec.nat_iff.mp hf
  obtain ⟨code, hcode⟩ := Code.exists_code.mp hpr
  have heval : ∀ x, f x ∈ Code.eval code x := fun x => by rw [hcode]; exact Part.mem_some _
  have hstep_ex : ∀ x, ∃ k, (Code.evaln k code x).isSome := fun x => by
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp (heval x)
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨f x, hk⟩⟩
  let sPart : ℕ →. ℕ := fun x =>
    Nat.rfind fun k => Part.some (Code.evaln k code x).isSome
  have hsPart_rec : Partrec sPart := by
    have hpred : Primrec₂ (fun x k => (Code.evaln k code x).isSome) :=
      Primrec.option_isSome.comp
        (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const code)).pair Primrec.fst))
    exact Partrec.rfind (Primrec₂.to_comp hpred)
  have hsPart_dom : ∀ x, (sPart x).Dom := fun x => Nat.rfind_dom.mpr
    ⟨(hstep_ex x).choose, Part.mem_some_iff.mpr (hstep_ex x).choose_spec.symm, by intro _ _; trivial⟩
  let sFun : ℕ → ℕ := fun x => (sPart x).get (hsPart_dom x)
  have hsFun_comp : Computable sFun := by
    rw [Computable]
    exact hsPart_rec.of_eq fun x => (Part.some_get (hsPart_dom x)).symm
  have hsFun_some : ∀ x, (Code.evaln (sFun x) code x).isSome := fun x =>
    (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hsPart_dom x)))).symm
  have hsFun_val : ∀ x r, r ∈ Code.evaln (sFun x) code x → r = f x := fun x r hr => by
    have h1 : r ∈ Code.eval code x := Code.evaln_complete.mpr ⟨sFun x, hr⟩
    rw [hcode] at h1
    exact Part.mem_some_iff.mp h1
  let B : ℕ → ℕ := fun x => codeEvalBound (sFun x) code
  let T : ℕ → ℕ := fun x => codeEvalCost (sFun x) code
  refine ⟨partrecMod code, "prEntry", B, T, partrecMod_noRand code, partrecMod_names_nodup code,
    partrecMod_entry_mem code,
    (primrec_codeEvalBound code).to_comp.comp hsFun_comp,
    (primrec_codeEvalCost code).to_comp.comp hsFun_comp, ?_⟩
  intro ws prog idx hpl
  have hsq := prSqrt_meets (ws := ws) (hpl "prSqrt" (fun _ => prSqrt) (by first | mem_step | simp [partrecMod]))
  have hpa := prPair_meets (ws := ws) (hpl "prPair" (fun _ => prPair) (by first | mem_step | simp [partrecMod]))
  have hle := prLeft_meets (hpl "prLeft" (fun i => prLeft (i "prSqrt")) (by first | mem_step | simp [partrecMod])) hsq
  have hri := prRight_meets (hpl "prRight" (fun i => prRight (i "prSqrt")) (by first | mem_step | simp [partrecMod])) hsq
  have hentry := compileCodeEntries_meets hle hri hpa hsq code "prEntry"
    (fun e he => hpl e.1 e.2 (by first | mem_step | simp [partrecMod, he]))
  obtain ⟨body, hbody, htri⟩ := hentry
  refine ⟨body, hbody, fun x args => (htri (sFun x, x) args).conseq (fun ρ => ?_) (fun o _ => ?_)⟩
  · simp only [Spec.withCost, codeEvalSpec, B, T]
    refine (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl)).trans (Assn.le_mul_gc _)
    intro s c ⟨h1, h2⟩
    exact ⟨⟨h1.1, hsFun_some x, h1.2⟩, h2⟩
  · simp only [Spec.withCost, codeEvalSpec]
    exact le_trans (fun s c ⟨h1, h2⟩ => ⟨⟨h1.1, hsFun_val x o.value h1.2⟩, h2⟩) (Assn.le_mul_gc _)

end WramPartrecCompiler

end MinorDecomp.Dyn
