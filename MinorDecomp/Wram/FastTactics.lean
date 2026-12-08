module

public meta import Lean
public import MinorDecomp.Wram.FastArithChain
public meta import MinorDecomp.Wram.FastArithChain

/-!
# Fast Direct-Term Tactic Provers (`FastACRfl`, `FastRing`, `FastLinarith`)

Provides zero-Mathlib, fail-fast direct proof-term builders for three tactics that account for a
large share of non-`omega` kernel checking time across `MinorDecomp`:

1. **`FastACRfl.prove`** (hooks `ac_rfl`):
   Replaces `Lean.Data.AC` kernel reflection (`AC.Expr.sort` / `AC.evalList`) with direct
   `Std.Associative` / `Std.Commutative` tree-flattening and permutation terms. Cuts a 12-atom
   `Assn` `ac_rfl` from ~220 ms kernel time to ~0.2 ms (~1000× faster), covering both standalone
   `Assn` lemmas and internal `sep_apply`/`trySide` calls.
2. **`FastRing.prove`** (hooks `ring1` and therefore `ring`):
   Direct core `Nat` and `Int` polynomial normalizer emitting core `Nat.*` / `Int.*` lemma terms
   (zero Mathlib `Ring.Common`, zero `NormNum`, zero `CommSemiring` typeclass chains). Cuts a
   typical `Nat` monomial/polynomial `ring` call from ~54 ms kernel time to ~0.2 ms.
3. **`FastLinarith.prove`** (hooks `wr_linarith` and `linarith`):
   Delegates `Nat`/`Int` linear goals to `FastArithChain.prove`, replacing 120 ms `linarith` +
   `Ring.Common` + `NormNum` certificates with ~0.2 ms direct core `Nat`/`Int` proofs.

All three restore `Meta.SavedState` completely on failure and fall back to the original tactic.
-/

namespace MinorDecomp.Wram.FastTactics

/-! ## Section 1: Core Helper Lemmas (Zero Mathlib Dependencies) -/

public section

universe u

-- AC helpers (universe-polymorphic over `Sort u`, covers `Prop`, `Assn`, `Nat`, `Int`, `Finset`, ...)

theorem ac_assoc {α : Sort u} {op : α → α → α} (ha : Std.Associative op) (a b c : α) :
    op (op a b) c = op a (op b c) :=
  ha.assoc a b c

theorem ac_comm {α : Sort u} {op : α → α → α} (hc : Std.Commutative op) (a b : α) :
    op a b = op b a :=
  hc.comm a b

theorem ac_left_comm {α : Sort u} {op : α → α → α} (ha : Std.Associative op)
    (hc : Std.Commutative op) (a b c : α) :
    op a (op b c) = op b (op a c) :=
  Eq.trans (ha.assoc a b c).symm (Eq.trans (congrArg (fun x => op x c) (hc.comm a b)) (ha.assoc b a c))

theorem ac_congr_right {α : Sort u} {op : α → α → α} (a : α) {b c : α} (h : b = c) :
    op a b = op a c :=
  h ▸ rfl

theorem ac_congr_left {α : Sort u} {op : α → α → α} {a b : α} (h : a = b) (c : α) :
    op a c = op b c :=
  h ▸ rfl

theorem ac_congr_both {α : Sort u} {op : α → α → α} {a b c d : α} (h1 : a = b) (h2 : c = d) :
    op a c = op b d :=
  h1 ▸ h2 ▸ rfl

theorem ac_merge_lt {α : Sort u} {op : α → α → α} (ha : Std.Associative op)
    {a b c d : α} (h : op b c = d) :
    op (op a b) c = op a d :=
  Eq.trans (ha.assoc a b c) (h ▸ rfl)

theorem ac_merge_gt {α : Sort u} {op : α → α → α} (ha : Std.Associative op)
    (hc : Std.Commutative op) {a b c d : α} (h : op a c = d) :
    op a (op b c) = op b d :=
  Eq.trans (ac_left_comm ha hc a b c) (h ▸ rfl)

-- Nat polynomial helpers

theorem np_add_eq {a b c d : Nat} (h1 : a = b) (h2 : c = d) : Nat.add a c = Nat.add b d :=
  h1 ▸ h2 ▸ rfl

theorem np_mul_eq {a b c d : Nat} (h1 : a = b) (h2 : c = d) : Nat.mul a c = Nat.mul b d :=
  h1 ▸ h2 ▸ rfl

theorem np_mul_assoc (a b c : Nat) : Nat.mul (Nat.mul a b) c = Nat.mul a (Nat.mul b c) :=
  Nat.mul_assoc a b c

theorem np_mul_comm (a b : Nat) : Nat.mul a b = Nat.mul b a :=
  Nat.mul_comm a b

theorem np_mul_left_comm (a b c : Nat) : Nat.mul a (Nat.mul b c) = Nat.mul b (Nat.mul a c) :=
  Nat.mul_left_comm a b c

theorem np_mul_merge_lt {a b c d : Nat} (h : Nat.mul b c = d) :
    Nat.mul (Nat.mul a b) c = Nat.mul a d :=
  Eq.trans (Nat.mul_assoc a b c) (congrArg (Nat.mul a) h)

theorem np_mul_merge_gt {a b c d : Nat} (h : Nat.mul a c = d) :
    Nat.mul a (Nat.mul b c) = Nat.mul b d :=
  Eq.trans (Nat.mul_left_comm a b c) (congrArg (Nat.mul b) h)

theorem np_add_merge_lt {a b c d : Nat} (h : Nat.add b c = d) :
    Nat.add (Nat.add a b) c = Nat.add a d :=
  Eq.trans (Nat.add_assoc a b c) (congrArg (Nat.add a) h)

theorem np_add_merge_gt {a b c d : Nat} (h : Nat.add a c = d) :
    Nat.add a (Nat.add b c) = Nat.add b d :=
  Eq.trans (Nat.add_left_comm a b c) (congrArg (Nat.add b) h)

theorem np_term_add_same (k1 k2 m : Nat) :
    Nat.add (Nat.mul k1 m) (Nat.mul k2 m) = Nat.mul (Nat.add k1 k2) m :=
  (Nat.add_mul k1 k2 m).symm

theorem np_one_mul_symm (a : Nat) : a = Nat.mul 1 a := (Nat.one_mul a).symm

theorem np_add_const_assoc (k1 k2 r : Nat) :
    Nat.add k1 (Nat.add k2 r) = Nat.add (Nat.add k1 k2) r :=
  (Nat.add_assoc k1 k2 r).symm

theorem np_add_const_both {k1 k2 r1 r2 d : Nat} (h : Nat.add r1 r2 = d) :
    Nat.add (Nat.add k1 r1) (Nat.add k2 r2) = Nat.add (Nat.add k1 k2) d := by
  change (k1 + r1) + (k2 + r2) = (k1 + k2) + d
  have h' : r1 + r2 = d := h
  rw [Nat.add_assoc, Nat.add_left_comm r1 k2 r2, ← Nat.add_assoc, h']

theorem np_term_add_same_tail {k1 k2 m r1 r2 d : Nat} (h : Nat.add r1 r2 = d) :
    Nat.add (Nat.add (Nat.mul k1 m) r1) (Nat.add (Nat.mul k2 m) r2) =
    Nat.add (Nat.mul (Nat.add k1 k2) m) d := by
  change (k1 * m + r1) + (k2 * m + r2) = (k1 + k2) * m + d
  have h' : r1 + r2 = d := h
  rw [Nat.add_assoc, Nat.add_left_comm r1 (k2 * m) r2, ← Nat.add_assoc, ← Nat.add_mul, h']

theorem np_term_add_same_left {k1 k2 m r1 : Nat} :
    Nat.add (Nat.add (Nat.mul k1 m) r1) (Nat.mul k2 m) =
    Nat.add (Nat.mul (Nat.add k1 k2) m) r1 := by
  change (k1 * m + r1) + k2 * m = (k1 + k2) * m + r1
  rw [Nat.add_right_comm, ← Nat.add_mul]

theorem np_term_add_same_right {k1 k2 m r2 : Nat} :
    Nat.add (Nat.mul k1 m) (Nat.add (Nat.mul k2 m) r2) =
    Nat.add (Nat.mul (Nat.add k1 k2) m) r2 := by
  change k1 * m + (k2 * m + r2) = (k1 + k2) * m + r2
  rw [← Nat.add_assoc, ← Nat.add_mul]

theorem np_term_mul_term {k1 k2 m1 m2 m3 : Nat} (hm : Nat.mul m1 m2 = m3) :
    Nat.mul (Nat.mul k1 m1) (Nat.mul k2 m2) = Nat.mul (Nat.mul k1 k2) m3 := by
  change (k1 * m1) * (k2 * m2) = (k1 * k2) * m3
  have hm' : m1 * m2 = m3 := hm
  rw [← hm', Nat.mul_assoc, Nat.mul_left_comm m1 k2 m2, ← Nat.mul_assoc]

theorem np_term_mul_const (k1 m k2 : Nat) :
    Nat.mul (Nat.mul k1 m) k2 = Nat.mul (Nat.mul k1 k2) m := by
  change (k1 * m) * k2 = (k1 * k2) * m
  rw [Nat.mul_right_comm]

theorem np_const_mul_term (k1 k2 m : Nat) :
    Nat.mul k1 (Nat.mul k2 m) = Nat.mul (Nat.mul k1 k2) m :=
  (Nat.mul_assoc k1 k2 m).symm

theorem np_mul_add_eq {a b c r1 r2 r : Nat} (h1 : Nat.mul a b = r1) (h2 : Nat.mul a c = r2)
    (h3 : Nat.add r1 r2 = r) : Nat.mul a (Nat.add b c) = r := by
  change a * (b + c) = r
  have h1' : a * b = r1 := h1; have h2' : a * c = r2 := h2; have h3' : r1 + r2 = r := h3
  rw [Nat.mul_add, h1', h2', h3']

theorem np_add_mul_eq {a b c r1 r2 r : Nat} (h1 : Nat.mul a c = r1) (h2 : Nat.mul b c = r2)
    (h3 : Nat.add r1 r2 = r) : Nat.mul (Nat.add a b) c = r := by
  change (a + b) * c = r
  have h1' : a * c = r1 := h1; have h2' : b * c = r2 := h2; have h3' : r1 + r2 = r := h3
  rw [Nat.add_mul, h1', h2', h3']

theorem np_succ (a : Nat) : Nat.succ a = Nat.add a 1 := rfl

theorem np_pow_zero (a : Nat) : Nat.pow a 0 = 1 := Nat.pow_zero a
theorem np_pow_one (a : Nat) : Nat.pow a 1 = a := Nat.pow_one a
theorem np_pow_succ (a k : Nat) : Nat.pow a (Nat.succ k) = Nat.mul (Nat.pow a k) a := Nat.pow_succ a k

-- Int polynomial helpers

theorem ip_one_mul_symm (a : Int) : a = Int.mul 1 a := (Int.one_mul a).symm

theorem ip_add_eq {a b c d : Int} (h1 : a = b) (h2 : c = d) : Int.add a c = Int.add b d :=
  h1 ▸ h2 ▸ rfl

theorem ip_mul_eq {a b c d : Int} (h1 : a = b) (h2 : c = d) : Int.mul a c = Int.mul b d :=
  h1 ▸ h2 ▸ rfl

theorem ip_neg_eq {a b : Int} (h : a = b) : Int.neg a = Int.neg b :=
  h ▸ rfl

theorem ip_sub_eq_add_neg (a b : Int) : Int.sub a b = Int.add a (Int.neg b) :=
  Int.sub_eq_add_neg

theorem ip_add_const_assoc (k1 k2 r : Int) :
    Int.add k1 (Int.add k2 r) = Int.add (Int.add k1 k2) r :=
  (Int.add_assoc k1 k2 r).symm

theorem ip_add_const_assoc_zero {k1 k2 r : Int} (hz : Int.add k1 k2 = 0) :
    Int.add k1 (Int.add k2 r) = r := by
  change k1 + (k2 + r) = r; have hz' : k1 + k2 = 0 := hz
  rw [← Int.add_assoc, hz', Int.zero_add]

theorem ip_add_const_left_zero {k1 k2 r1 : Int} (hz : Int.add k1 k2 = 0) :
    Int.add (Int.add k1 r1) k2 = r1 := by
  change (k1 + r1) + k2 = r1; have hz' : k1 + k2 = 0 := hz
  rw [Int.add_right_comm, hz', Int.zero_add]

theorem ip_add_const_both {k1 k2 r1 r2 d : Int} (h : Int.add r1 r2 = d) :
    Int.add (Int.add k1 r1) (Int.add k2 r2) = Int.add (Int.add k1 k2) d := by
  change (k1 + r1) + (k2 + r2) = (k1 + k2) + d; have h' : r1 + r2 = d := h
  rw [Int.add_assoc, Int.add_left_comm r1 k2 r2, ← Int.add_assoc, h']

theorem ip_add_const_both_zero {k1 k2 r1 r2 d : Int} (hz : Int.add k1 k2 = 0) (h : Int.add r1 r2 = d) :
    Int.add (Int.add k1 r1) (Int.add k2 r2) = d := by
  change (k1 + r1) + (k2 + r2) = d; have hz' : k1 + k2 = 0 := hz; have h' : r1 + r2 = d := h
  rw [Int.add_assoc, Int.add_left_comm r1 k2 r2, ← Int.add_assoc, hz', Int.zero_add, h']

theorem ip_add_const_both_rem_zero {k1 k2 r1 r2 : Int} (h : Int.add r1 r2 = 0) :
    Int.add (Int.add k1 r1) (Int.add k2 r2) = Int.add k1 k2 := by
  change (k1 + r1) + (k2 + r2) = k1 + k2; have h' : r1 + r2 = 0 := h
  rw [Int.add_assoc, Int.add_left_comm r1 k2 r2, ← Int.add_assoc, h', Int.add_zero]

theorem ip_mul_merge_lt {a b c d : Int} (h : Int.mul b c = d) :
    Int.mul (Int.mul a b) c = Int.mul a d :=
  Eq.trans (Int.mul_assoc a b c) (congrArg (Int.mul a) h)

theorem ip_mul_merge_gt {a b c d : Int} (h : Int.mul a c = d) :
    Int.mul a (Int.mul b c) = Int.mul b d :=
  Eq.trans (Int.mul_left_comm a b c) (congrArg (Int.mul b) h)

theorem ip_add_merge_lt {a b c d : Int} (h : Int.add b c = d) :
    Int.add (Int.add a b) c = Int.add a d :=
  Eq.trans (Int.add_assoc a b c) (congrArg (Int.add a) h)

theorem ip_add_merge_gt {a b c d : Int} (h : Int.add a c = d) :
    Int.add a (Int.add b c) = Int.add b d :=
  Eq.trans (Int.add_left_comm a b c) (congrArg (Int.add b) h)

theorem ip_term_add_same (k1 k2 m : Int) :
    Int.add (Int.mul k1 m) (Int.mul k2 m) = Int.mul (Int.add k1 k2) m :=
  (Int.add_mul k1 k2 m).symm

theorem ip_term_add_same_zero {k1 k2 m : Int} (hz : Int.add k1 k2 = 0) :
    Int.add (Int.mul k1 m) (Int.mul k2 m) = 0 := by
  change k1 * m + k2 * m = 0; have hz' : k1 + k2 = 0 := hz
  rw [← Int.add_mul, hz', Int.zero_mul]

theorem ip_term_add_same_tail {k1 k2 m r1 r2 d : Int} (h : Int.add r1 r2 = d) :
    Int.add (Int.add (Int.mul k1 m) r1) (Int.add (Int.mul k2 m) r2) =
    Int.add (Int.mul (Int.add k1 k2) m) d := by
  change (k1 * m + r1) + (k2 * m + r2) = (k1 + k2) * m + d; have h' : r1 + r2 = d := h
  rw [Int.add_assoc, Int.add_left_comm r1 (k2 * m) r2, ← Int.add_assoc, ← Int.add_mul, h']

theorem ip_term_add_same_tail_rem_zero {k1 k2 m r1 r2 : Int} (h : Int.add r1 r2 = 0) :
    Int.add (Int.add (Int.mul k1 m) r1) (Int.add (Int.mul k2 m) r2) =
    Int.mul (Int.add k1 k2) m := by
  change (k1 * m + r1) + (k2 * m + r2) = (k1 + k2) * m; have h' : r1 + r2 = 0 := h
  rw [Int.add_assoc, Int.add_left_comm r1 (k2 * m) r2, ← Int.add_assoc, ← Int.add_mul, h', Int.add_zero]

theorem ip_term_add_same_tail_zero {k1 k2 m r1 r2 d : Int} (hz : Int.add k1 k2 = 0)
    (h : Int.add r1 r2 = d) :
    Int.add (Int.add (Int.mul k1 m) r1) (Int.add (Int.mul k2 m) r2) = d := by
  change (k1 * m + r1) + (k2 * m + r2) = d; have hz' : k1 + k2 = 0 := hz; have h' : r1 + r2 = d := h
  rw [Int.add_assoc, Int.add_left_comm r1 (k2 * m) r2, ← Int.add_assoc, ← Int.add_mul, hz', Int.zero_mul, Int.zero_add, h']

theorem ip_term_add_same_left {k1 k2 m r1 : Int} :
    Int.add (Int.add (Int.mul k1 m) r1) (Int.mul k2 m) =
    Int.add (Int.mul (Int.add k1 k2) m) r1 := by
  change (k1 * m + r1) + k2 * m = (k1 + k2) * m + r1
  rw [Int.add_right_comm, ← Int.add_mul]

theorem ip_term_add_same_left_zero {k1 k2 m r1 : Int} (hz : Int.add k1 k2 = 0) :
    Int.add (Int.add (Int.mul k1 m) r1) (Int.mul k2 m) = r1 := by
  change (k1 * m + r1) + k2 * m = r1; have hz' : k1 + k2 = 0 := hz
  rw [Int.add_right_comm, ← Int.add_mul, hz', Int.zero_mul, Int.zero_add]

theorem ip_term_add_same_right {k1 k2 m r2 : Int} :
    Int.add (Int.mul k1 m) (Int.add (Int.mul k2 m) r2) =
    Int.add (Int.mul (Int.add k1 k2) m) r2 := by
  change k1 * m + (k2 * m + r2) = (k1 + k2) * m + r2
  rw [← Int.add_assoc, ← Int.add_mul]

theorem ip_term_add_same_right_zero {k1 k2 m r2 : Int} (hz : Int.add k1 k2 = 0) :
    Int.add (Int.mul k1 m) (Int.add (Int.mul k2 m) r2) = r2 := by
  change k1 * m + (k2 * m + r2) = r2; have hz' : k1 + k2 = 0 := hz
  rw [← Int.add_assoc, ← Int.add_mul, hz', Int.zero_mul, Int.zero_add]

theorem ip_neg_term (k m : Int) : Int.neg (Int.mul k m) = Int.mul (Int.neg k) m :=
  (Int.neg_mul k m).symm

theorem ip_neg_add {a b a' b' : Int} (h1 : Int.neg a = a') (h2 : Int.neg b = b') :
    Int.neg (Int.add a b) = Int.add a' b' := by
  change -(a + b) = a' + b'; have h1' : -a = a' := h1; have h2' : -b = b' := h2
  rw [Int.neg_add, h1', h2']

theorem ip_term_mul_term {k1 k2 m1 m2 m3 : Int} (hm : Int.mul m1 m2 = m3) :
    Int.mul (Int.mul k1 m1) (Int.mul k2 m2) = Int.mul (Int.mul k1 k2) m3 := by
  change (k1 * m1) * (k2 * m2) = (k1 * k2) * m3; have hm' : m1 * m2 = m3 := hm
  rw [← hm', Int.mul_assoc, Int.mul_left_comm m1 k2 m2, ← Int.mul_assoc]

theorem ip_term_mul_const (k1 m k2 : Int) :
    Int.mul (Int.mul k1 m) k2 = Int.mul (Int.mul k1 k2) m := by
  change (k1 * m) * k2 = (k1 * k2) * m
  rw [Int.mul_right_comm]

theorem ip_const_mul_term (k1 k2 m : Int) :
    Int.mul k1 (Int.mul k2 m) = Int.mul (Int.mul k1 k2) m :=
  (Int.mul_assoc k1 k2 m).symm

theorem ip_mul_add_eq {a b c r1 r2 r : Int} (h1 : Int.mul a b = r1) (h2 : Int.mul a c = r2)
    (h3 : Int.add r1 r2 = r) : Int.mul a (Int.add b c) = r := by
  change a * (b + c) = r; have h1' : a * b = r1 := h1; have h2' : a * c = r2 := h2; have h3' : r1 + r2 = r := h3
  rw [Int.mul_add, h1', h2', h3']

theorem ip_add_mul_eq {a b c r1 r2 r : Int} (h1 : Int.mul a c = r1) (h2 : Int.mul b c = r2)
    (h3 : Int.add r1 r2 = r) : Int.mul (Int.add a b) c = r := by
  change (a + b) * c = r; have h1' : a * c = r1 := h1; have h2' : b * c = r2 := h2; have h3' : r1 + r2 = r := h3
  rw [Int.add_mul, h1', h2', h3']

theorem ip_natCast_add (a b : Nat) : ((Nat.add a b : Nat) : Int) = Int.add (a : Int) (b : Int) :=
  Int.natCast_add a b

theorem ip_natCast_mul (a b : Nat) : ((Nat.mul a b : Nat) : Int) = Int.mul (a : Int) (b : Int) :=
  Int.natCast_mul a b

theorem ip_natCast_succ (a : Nat) : ((Nat.succ a : Nat) : Int) = Int.add (a : Int) 1 :=
  Int.natCast_add a 1

theorem ip_pow_zero (a : Int) : Int.pow a 0 = 1 := Int.pow_zero a
theorem ip_pow_one (a : Int) : Int.pow a 1 = a := Int.pow_one a
theorem ip_pow_succ (a : Int) (k : Nat) : Int.pow a (Nat.succ k) = Int.mul (Int.pow a k) a := Int.pow_succ a k

end

/-! ## Section 2: `FastACRfl` — Direct Associative-Commutative Equality Prover -/

public meta section

open Lean Meta Elab Tactic

namespace FastACRfl

private def mkOp (op a b : Expr) : Expr := mkApp2 op a b

private def mkRefl (u : Level) (α a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [u]) α a

private def mkTrans (u : Level) (α a b c h1 h2 : Expr) : Expr :=
  if h1.isAppOfArity ``Eq.refl 2 then h2
  else if h2.isAppOfArity ``Eq.refl 2 then h1
  else mkApp6 (mkConst ``Eq.trans [u]) α a b c h1 h2

private def mkSymm (u : Level) (α a b h : Expr) : Expr :=
  if h.isAppOfArity ``Eq.refl 2 then h
  else mkApp4 (mkConst ``Eq.symm [u]) α a b h

private def mkCongrR (u : Level) (α op a b c h : Expr) : Expr :=
  if h.isAppOfArity ``Eq.refl 2 then mkRefl u α (mkOp op a b)
  else mkApp6 (mkConst ``ac_congr_right [u]) α op a b c h

private def mkCongrBoth (u : Level) (α op a b c d h1 h2 : Expr) : Expr :=
  if h1.isAppOfArity ``Eq.refl 2 then mkCongrR u α op a c d h2
  else if h2.isAppOfArity ``Eq.refl 2 then mkApp6 (mkConst ``ac_congr_left [u]) α op a b h1 c
  else mkApp8 (mkConst ``ac_congr_both [u]) α op a b c d h1 h2

private def chainExpr (op : Expr) (xs : List Expr) : Expr :=
  match xs with
  | [] => op -- unreachable for non-empty
  | [a] => a
  | a :: rest => mkOp op a (chainExpr op rest)

/-- Given right-associated chains `xs` and `ys`, return `op (chain xs) (chain ys) = chain (xs ++ ys)`. -/
private def appendChains (u : Level) (α op ha : Expr) : List Expr → List Expr → Expr
  | [], _ => mkRefl u α op
  | [x], ys => mkRefl u α (mkOp op x (chainExpr op ys))
  | x :: rest, ys =>
    let rE := chainExpr op rest
    let yE := chainExpr op ys
    let ryE := chainExpr op (rest ++ ys)
    let pAssoc := mkApp6 (mkConst ``ac_assoc [u]) α op ha x rE yE
    let pTail := appendChains u α op ha rest ys
    let pCong := mkCongrR u α op x (mkOp op rE yE) ryE pTail
    mkTrans u α (mkOp op (mkOp op x rE) yE) (mkOp op x (mkOp op rE yE)) (mkOp op x ryE) pAssoc pCong

/-- Check if `e` is `op a b` (structural match on `op`). -/
private def splitOp? (op e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  match e with
  | .app (.app f a) b => if f == op then some (a, b) else none
  | _ => none

/-- Collect raw leaves of an `op`-tree without building any proof term (O(n) fast pre-check). -/
private partial def collectLeaves (op e : Expr) (acc : Array Expr) (limit : Nat := 96) :
    Option (Array Expr) := do
  if acc.size > limit then none
  match splitOp? op e with
  | none =>
    if acc.size >= limit then none
    else some (acc.push e)
  | some (a, b) =>
    let acc1 ← collectLeaves op a acc limit
    collectLeaves op b acc1 limit

/-- Flatten `e` into a right-associated list of leaves + proof `e = chain leaves` (for associative-only ops). -/
private partial def flattenRight (u : Level) (α op ha e : Expr) (limit : Nat) :
    Option (List Expr × Expr × Expr) := do
  if limit == 0 then none
  match splitOp? op e with
  | none => some ([e], e, mkRefl u α e)
  | some (a, b) =>
    let (la, ca, pfa) ← flattenRight u α op ha a (limit - 1)
    let (lb, cb, pfb) ← flattenRight u α op ha b (limit - 1)
    if la.length + lb.length > 96 then none
    let pCong := mkCongrBoth u α op a ca b cb pfa pfb
    let (cab, pApp) :=
      match la with
      | [_] => (mkOp op ca cb, mkRefl u α (mkOp op ca cb))
      | _ => (chainExpr op (la ++ lb), appendChains u α op ha la lb)
    some (la ++ lb, cab, mkTrans u α e (mkOp op ca cb) cab pCong pApp)

/-- Merge two sorted right-associated `(atomId, expr)` chains using `ac_merge_lt` / `ac_merge_gt`.
Produces an O(len1 + len2) proof term, so bottom-up `sortAC` is strictly O(n log n) total nodes! -/
private partial def mergeChains (u : Level) (α op ha hc : Expr)
    (xs ys : List (Nat × Expr)) : List (Nat × Expr) × Expr × Expr :=
  match xs, ys with
  | [], _ => (ys, chainExpr op (ys.map (·.2)), mkRefl u α op)
  | _, [] => (xs, chainExpr op (xs.map (·.2)), mkRefl u α op)
  | (ix, ex) :: rx, (iy, ey) :: ry =>
    if ix <= iy then
      match rx with
      | [] =>
        let yE := chainExpr op (ys.map (·.2))
        let resE := mkOp op ex yE
        ((ix, ex) :: ys, resE, mkRefl u α resE)
      | _ =>
        let (rem, remE, pRem) := mergeChains u α op ha hc rx ys
        let rxE := chainExpr op (rx.map (·.2))
        let yE := chainExpr op (ys.map (·.2))
        let resE := mkOp op ex remE
        let pf := mkApp8 (mkConst ``ac_merge_lt [u]) α op ha ex rxE yE remE pRem
        ((ix, ex) :: rem, resE, pf)
    else
      match ry with
      | [] =>
        let xE := chainExpr op (xs.map (·.2))
        let resE := mkOp op ey xE
        let pf := mkApp5 (mkConst ``ac_comm [u]) α op hc xE ey
        ((iy, ey) :: xs, resE, pf)
      | _ =>
        let (rem, remE, pRem) := mergeChains u α op ha hc xs ry
        let xE := chainExpr op (xs.map (·.2))
        let ryE := chainExpr op (ry.map (·.2))
        let resE := mkOp op ey remE
        let pf := mkApp9 (mkConst ``ac_merge_gt [u]) α op ha hc xE ey ryE remE pRem
        ((iy, ey) :: rem, resE, pf)

/-- Bottom-up O(n log n) AC tree sort: returns `(sortedList, sortedExpr, pf : e = sortedExpr)`. -/
private partial def sortAC (u : Level) (α op ha hc : Expr) (idMap : Array Nat)
    (e : Expr) (idx : Nat) : List (Nat × Expr) × Expr × Expr × Nat :=
  match splitOp? op e with
  | none =>
    let id := idMap[idx]!
    ([(id, e)], e, mkRefl u α e, idx + 1)
  | some (a, b) =>
    let (la, ca, pfa, idx1) := sortAC u α op ha hc idMap a idx
    let (lb, cb, pfb, idx2) := sortAC u α op ha hc idMap b idx1
    let pCong := mkCongrBoth u α op a ca b cb pfa pfb
    let (lm, cm, pMerge) := mergeChains u α op ha hc la lb
    (lm, cm, mkTrans u α e (mkOp op ca cb) cm pCong pMerge, idx2)

/-- Assign canonical atom IDs to `lLeaves` and `rLeaves` (returning `none` unless they are a
permutation of each other). Uses exact `==` first, then at most 12 `withReducible (isDefEq)`
checks only between unmatched leaves sharing the same head `getAppFn`. -/
private def matchLeaves (lLeaves rLeaves : Array Expr) (allowPerm : Bool) :
    MetaM (Option (Array Nat × Array Nat)) := do
  let n := lLeaves.size
  if n != rLeaves.size || n < 2 then return none
  if !allowPerm then
    let mut defEqLeft : Nat := 8
    for i in [:n] do
      if lLeaves[i]! == rLeaves[i]! then continue
      if defEqLeft == 0 then return none
      if lLeaves[i]!.getAppFn != rLeaves[i]!.getAppFn then return none
      defEqLeft := defEqLeft - 1
      if !(← withNewMCtxDepth (withReducible (isDefEq lLeaves[i]! rLeaves[i]!))) then
        return none
    let ids := Array.range n
    return some (ids, ids)
  -- Intern left leaves by structural equality (`==`)
  let mut atoms : Array Expr := #[]
  let mut lIds : Array Nat := Array.mkEmpty n
  let mut counts : Array Nat := #[]
  for e in lLeaves do
    let mut found : Option Nat := none
    for i in [:atoms.size] do
      if atoms[i]! == e then found := some i; break
    match found with
    | some id =>
      lIds := lIds.push id
      counts := counts.set! id (counts[id]! + 1)
    | none =>
      let id := atoms.size
      atoms := atoms.push e
      lIds := lIds.push id
      counts := counts.push 1
  -- Match right leaves: exact `==` first
  let mut rIds : Array (Option Nat) := Array.replicate n none
  let mut unmatchedR : Array Nat := #[]
  for j in [:n] do
    let e := rLeaves[j]!
    let mut found : Option Nat := none
    for id in [:atoms.size] do
      if counts[id]! > 0 && atoms[id]! == e then
        found := some id
        counts := counts.set! id (counts[id]! - 1)
        break
    match found with
    | some id => rIds := rIds.set! j (some id)
    | none => unmatchedR := unmatchedR.push j
  -- Bounded reducible `isDefEq` ONLY for remaining unmatched leaves with matching head symbol
  if !unmatchedR.isEmpty then
    if unmatchedR.size > 12 then return none
    let mut defEqLeft : Nat := 12
    for j in unmatchedR do
      let e := rLeaves[j]!
      let eFn := e.getAppFn
      let mut found : Option Nat := none
      for id in [:atoms.size] do
        if counts[id]! == 0 then continue
        if atoms[id]!.getAppFn != eFn then continue
        if defEqLeft == 0 then return none
        defEqLeft := defEqLeft - 1
        if ← withNewMCtxDepth (withReducible (isDefEq atoms[id]! e)) then
          found := some id
          counts := counts.set! id (counts[id]! - 1)
          break
      match found with
      | some id => rIds := rIds.set! j (some id)
      | none => return none
  if counts.any (· > 0) then return none
  let mut rIdsFinal : Array Nat := Array.mkEmpty n
  for x in rIds do
    let some id := x | return none
    rIdsFinal := rIdsFinal.push id
  return some (lIds, rIdsFinal)

/-- Try to prove `g` (`lhs = rhs`) by direct O(n log n) AC/A rewriting without kernel reflection. -/
public def prove (g : MVarId) : MetaM Bool := do
  let s ← saveState
  let run : MetaM Bool := g.withContext do
    let origTy ← instantiateMVars (← g.getType)
    if origTy.hasExprMVar then return false
    let origTyC := origTy.consumeMData
    let some (α, lhs, rhs) := origTyC.eq? | return false
    let u ← getLevel α
    -- Fast structural rfl check
    if lhs == rhs then
      g.assign (mkRefl u α lhs)
      return true
    -- Respect tight enclosing heartbeat budgets (allow WordRAM's `sideBudgetOf "ac_rfl" = 2000`)
    let ctx ← readThe Core.Context
    let cur ← IO.getNumHeartbeats
    let used := cur - ctx.initHeartbeats
    let rem := if ctx.maxHeartbeats > used then ctx.maxHeartbeats - used else 0
    if ctx.maxHeartbeats > 0 && rem < 500_000 then return false
    let cap := if ctx.maxHeartbeats > 0 then min (rem / 2) 4_000_000 else 4_000_000
    Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := cap }) do
        -- Extract binary operator `op` from `lhs` or `rhs`
        let op? : Option Expr :=
          match lhs.consumeMData with
          | .app (.app f _) _ => some f
          | _ => match rhs.consumeMData with
            | .app (.app f _) _ => some f
            | _ => none
        let some op := op? | return false
        -- Fast leaf count & pre-check BEFORE synthesizing instances!
        let some lLeaves := collectLeaves op lhs #[] 96 | return false
        let some rLeaves := collectLeaves op rhs #[] 96 | return false
        if lLeaves.size != rLeaves.size || lLeaves.size < 2 then return false
        -- Synthesize `Std.Associative op` (and optional `Std.Commutative op`) without touching outer mvars
        let .some ha ← withNewMCtxDepth (trySynthInstance (mkApp2 (mkConst ``Std.Associative [u]) α op))
          | return false
        let hc? : Option Expr ← withNewMCtxDepth do
          match ← trySynthInstance (mkApp2 (mkConst ``Std.Commutative [u]) α op) with
          | .some e => return some e
          | _ => return none
        let some (lIds, rIds) ← matchLeaves lLeaves rLeaves hc?.isSome | return false
        let pf : Expr ←
          match hc? with
          | some hc =>
            let (_, cL, pL, _) := sortAC u α op ha hc lIds lhs 0
            let (_, cR, pR, _) := sortAC u α op ha hc rIds rhs 0
            pure (mkTrans u α lhs cL rhs pL (mkSymm u α rhs cR pR))
          | none =>
            let some (_, cL, pL) := flattenRight u α op ha lhs 128 | return false
            let some (_, cR, pR) := flattenRight u α op ha rhs 128 | return false
            pure (mkTrans u α lhs cL rhs pL (mkSymm u α rhs cR pR))
        if pf.hasExprMVar then return false
        let pfTy ← withReducibleAndInstances (inferType pf)
        let okTy ← if pfTy == origTy then pure true
                   else withNewMCtxDepth (withReducibleAndInstances (isDefEq pfTy origTy))
        unless okTy do return false
        let pf := ShareCommon.shareCommon pf
        let aux ← try mkAuxTheorem origTy pf (zetaDelta := true) (cache := false) catch _ => pure pf
        g.assign (mkApp2 (mkConst ``id [Level.zero]) origTy aux)
        return true
  let ok ← tryCatchRuntimeEx (try run catch _ => pure false) (fun _ => pure false)
  if ok then return true
  else s.restore; return false

end FastACRfl

/-! ## Section 3: `FastRing` — Direct Core `Nat`/`Int` Polynomial Equality Prover -/

namespace FastRing

private abbrev Mon := Array Nat

private def monCmp (a b : Mon) : Ordering :=
  let n := min a.size b.size
  let rec go (i : Nat) : Ordering :=
    if h : i < n then
      let ai := a[i]!; let bi := b[i]!
      if ai < bi then .lt
      else if ai > bi then .gt
      else go (i + 1)
    else compare a.size b.size
  go 0

private def mkNatLitRaw (n : Nat) : Expr := mkRawNatLit n
private def mkNatAdd (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b
private def mkNatMul (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.mul) a b
private def mkNatRefl (e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e
private def mkNatTrans (a b c h1 h2 : Expr) : Expr :=
  if h1.isAppOfArity ``Eq.refl 2 then h2
  else if h2.isAppOfArity ``Eq.refl 2 then h1
  else mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) a b c h1 h2

private def monToNatExpr (atoms : Array Expr) (m : Mon) : Expr :=
  if m.isEmpty then mkNatLitRaw 1
  else
    let rec go (i : Nat) : Expr :=
      if i + 1 >= m.size then atoms[m[i]!]!
      else mkNatMul atoms[m[i]!]! (go (i + 1))
    go 0

private def natTermExpr (atoms : Array Expr) (m : Mon) (k : Nat) : Expr :=
  if m.isEmpty then mkNatLitRaw k
  else mkNatMul (mkNatLitRaw k) (monToNatExpr atoms m)

private abbrev NatPoly := Array (Mon × Nat) -- sorted by `monCmp`, `coeff > 0`

private def natPolyExpr (atoms : Array Expr) (p : NatPoly) : Expr :=
  if p.isEmpty then mkNatLitRaw 0
  else
    let rec go (i : Nat) : Expr :=
      let (m, k) := p[i]!
      let t := natTermExpr atoms m k
      if i + 1 >= p.size then t
      else mkNatAdd t (go (i + 1))
    go 0

/-- Multiply two sorted monomials, returning `(m3, pf : m1 * m2 = m3)`. -/
private partial def mulMonNat (atoms : Array Expr) (m1 m2 : Mon) : Mon × Expr :=
  if m1.isEmpty then
    (m2, mkApp (mkConst ``Nat.one_mul) (monToNatExpr atoms m2))
  else if m2.isEmpty then
    (m1, mkApp (mkConst ``Nat.mul_one) (monToNatExpr atoms m1))
  else
    let rec go (i j : Nat) : Mon × Expr :=
      let a := m1[i]!; let b := m2[j]!
      let ea := atoms[a]!; let eb := atoms[b]!
      let last1 := i + 1 >= m1.size
      let last2 := j + 1 >= m2.size
      if a <= b then
        if last1 then
          let r2 := m2.extract j m2.size
          (#[a] ++ r2, mkNatRefl (mkNatMul ea (monToNatExpr atoms r2)))
        else
          let (rem, pfRem) := go (i + 1) j
          let r1E := monToNatExpr atoms (m1.extract (i + 1) m1.size)
          let r2E := monToNatExpr atoms (m2.extract j m2.size)
          let remE := monToNatExpr atoms rem
          (#[a] ++ rem, mkApp5 (mkConst ``np_mul_merge_lt) ea r1E r2E remE pfRem)
      else
        if last2 then
          let r1 := m1.extract i m1.size
          let r1E := monToNatExpr atoms r1
          (#[b] ++ r1, mkApp2 (mkConst ``np_mul_comm) r1E eb)
        else
          let (rem, pfRem) := go i (j + 1)
          let r1E := monToNatExpr atoms (m1.extract i m1.size)
          let r2E := monToNatExpr atoms (m2.extract (j + 1) m2.size)
          let remE := monToNatExpr atoms rem
          (#[b] ++ rem, mkApp5 (mkConst ``np_mul_merge_gt) r1E eb r2E remE pfRem)
    go 0 0

/-- Merge two sorted `NatPoly`s, returning `(p3, pf : p1 + p2 = p3)`. -/
private partial def addPolyNat (atoms : Array Expr) (p1 p2 : NatPoly) : NatPoly × Expr :=
  if p1.isEmpty then (p2, mkApp (mkConst ``Nat.zero_add) (natPolyExpr atoms p2))
  else if p2.isEmpty then (p1, mkApp (mkConst ``Nat.add_zero) (natPolyExpr atoms p1))
  else
    let rec go (i j : Nat) : NatPoly × Expr :=
      let (m1, k1) := p1[i]!; let (m2, k2) := p2[j]!
      let t1 := natTermExpr atoms m1 k1; let t2 := natTermExpr atoms m2 k2
      let last1 := i + 1 >= p1.size; let last2 := j + 1 >= p2.size
      match monCmp m1 m2 with
      | .lt =>
        if last1 then
          let r2 := p2.extract j p2.size
          (#[(m1, k1)] ++ r2, mkNatRefl (mkNatAdd t1 (natPolyExpr atoms r2)))
        else
          let (rem, pfRem) := go (i + 1) j
          let r1E := natPolyExpr atoms (p1.extract (i + 1) p1.size)
          let r2E := natPolyExpr atoms (p2.extract j p2.size)
          (#[(m1, k1)] ++ rem, mkApp5 (mkConst ``np_add_merge_lt) t1 r1E r2E (natPolyExpr atoms rem) pfRem)
      | .gt =>
        if last2 then
          let r1 := p1.extract i p1.size
          (#[(m2, k2)] ++ r1, mkApp2 (mkConst ``Nat.add_comm) (natPolyExpr atoms r1) t2)
        else
          let (rem, pfRem) := go i (j + 1)
          let r1E := natPolyExpr atoms (p1.extract i p1.size)
          let r2E := natPolyExpr atoms (p2.extract (j + 1) p2.size)
          (#[(m2, k2)] ++ rem, mkApp5 (mkConst ``np_add_merge_gt) r1E t2 r2E (natPolyExpr atoms rem) pfRem)
      | .eq =>
        let ks := k1 + k2
        if m1.isEmpty then
          -- Both are constant terms (at the front since `#[]` is smallest in `monCmp`!)
          if last1 && last2 then
            (#[(#[], ks)], mkNatRefl (mkNatLitRaw ks))
          else if last1 then
            let r2 := p2.extract (j + 1) p2.size
            let r2E := natPolyExpr atoms r2
            (#[(#[], ks)] ++ r2, mkApp3 (mkConst ``np_add_const_assoc) (mkNatLitRaw k1) (mkNatLitRaw k2) r2E)
          else if last2 then
            let r1 := p1.extract (i + 1) p1.size
            let r1E := natPolyExpr atoms r1
            (#[(#[], ks)] ++ r1, mkApp3 (mkConst ``Nat.add_right_comm) (mkNatLitRaw k1) r1E (mkNatLitRaw k2))
          else
            let (rem, pfRem) := go (i + 1) (j + 1)
            let r1E := natPolyExpr atoms (p1.extract (i + 1) p1.size)
            let r2E := natPolyExpr atoms (p2.extract (j + 1) p2.size)
            let remE := natPolyExpr atoms rem
            (#[(#[], ks)] ++ rem, mkApp6 (mkConst ``np_add_const_both) (mkNatLitRaw k1) (mkNatLitRaw k2) r1E r2E remE pfRem)
        else
          let mE := monToNatExpr atoms m1
          if last1 && last2 then
            (#[(m1, ks)], mkApp3 (mkConst ``np_term_add_same) (mkNatLitRaw k1) (mkNatLitRaw k2) mE)
          else if last1 then
            let r2 := p2.extract (j + 1) p2.size
            (#[(m1, ks)] ++ r2, mkApp4 (mkConst ``np_term_add_same_right) (mkNatLitRaw k1) (mkNatLitRaw k2) mE (natPolyExpr atoms r2))
          else if last2 then
            let r1 := p1.extract (i + 1) p1.size
            (#[(m1, ks)] ++ r1, mkApp4 (mkConst ``np_term_add_same_left) (mkNatLitRaw k1) (mkNatLitRaw k2) mE (natPolyExpr atoms r1))
          else
            let (rem, pfRem) := go (i + 1) (j + 1)
            let r1E := natPolyExpr atoms (p1.extract (i + 1) p1.size)
            let r2E := natPolyExpr atoms (p2.extract (j + 1) p2.size)
            (#[(m1, ks)] ++ rem, mkApp7 (mkConst ``np_term_add_same_tail) (mkNatLitRaw k1) (mkNatLitRaw k2) mE r1E r2E (natPolyExpr atoms rem) pfRem)
    go 0 0

/-- Multiply one `Nat` term `(m1, k1)` by a `NatPoly` `p2`. -/
private partial def mulTermPolyNat (atoms : Array Expr) (m1 : Mon) (k1 : Nat) (p2 : NatPoly) :
    Option (NatPoly × Expr) := do
  if p2.isEmpty then
    return (#[], mkApp (mkConst ``Nat.mul_zero) (natTermExpr atoms m1 k1))
  let mulSingle (m2 : Mon) (k2 : Nat) : Option (NatPoly × Expr) := do
    if m1.size + m2.size > 16 then none
    let ks := k1 * k2
    if m1.isEmpty && m2.isEmpty then
      return (#[(#[], ks)], mkNatRefl (mkNatLitRaw ks))
    else if m1.isEmpty then
      return (#[(m2, ks)], mkApp3 (mkConst ``np_const_mul_term) (mkNatLitRaw k1) (mkNatLitRaw k2) (monToNatExpr atoms m2))
    else if m2.isEmpty then
      return (#[(m1, ks)], mkApp3 (mkConst ``np_term_mul_const) (mkNatLitRaw k1) (monToNatExpr atoms m1) (mkNatLitRaw k2))
    else
      let (m3, pfM) := mulMonNat atoms m1 m2
      return (#[(m3, ks)], mkApp6 (mkConst ``np_term_mul_term) (mkNatLitRaw k1) (mkNatLitRaw k2)
        (monToNatExpr atoms m1) (monToNatExpr atoms m2) (monToNatExpr atoms m3) pfM)
  let rec go (j : Nat) : Option (NatPoly × Expr) := do
    let (m2, k2) := p2[j]!
    if j + 1 >= p2.size then
      mulSingle m2 k2
    else
      let (pHead, pfHead) ← mulSingle m2 k2
      let (pTail, pfTail) ← go (j + 1)
      if pHead.size + pTail.size > 48 then none
      let (pSum, pfSum) := addPolyNat atoms pHead pTail
      let t1E := natTermExpr atoms m1 k1
      let h2E := natTermExpr atoms m2 k2
      let restE := natPolyExpr atoms (p2.extract (j + 1) p2.size)
      return (pSum, mkApp9 (mkConst ``np_mul_add_eq) t1E h2E restE
        (natPolyExpr atoms pHead) (natPolyExpr atoms pTail) (natPolyExpr atoms pSum) pfHead pfTail pfSum)
  go 0

/-- Multiply two `NatPoly`s. -/
private partial def mulPolyNat (atoms : Array Expr) (p1 p2 : NatPoly) : Option (NatPoly × Expr) := do
  if p1.isEmpty then
    return (#[], mkApp (mkConst ``Nat.zero_mul) (natPolyExpr atoms p2))
  if p2.isEmpty then
    return (#[], mkApp (mkConst ``Nat.mul_zero) (natPolyExpr atoms p1))
  let rec go (i : Nat) : Option (NatPoly × Expr) := do
    let (m1, k1) := p1[i]!
    if i + 1 >= p1.size then
      mulTermPolyNat atoms m1 k1 p2
    else
      let (pHead, pfHead) ← mulTermPolyNat atoms m1 k1 p2
      let (pTail, pfTail) ← go (i + 1)
      if pHead.size + pTail.size > 48 then none
      let (pSum, pfSum) := addPolyNat atoms pHead pTail
      let t1E := natTermExpr atoms m1 k1
      let restE := natPolyExpr atoms (p1.extract (i + 1) p1.size)
      let p2E := natPolyExpr atoms p2
      return (pSum, mkApp9 (mkConst ``np_add_mul_eq) t1E restE p2E
        (natPolyExpr atoms pHead) (natPolyExpr atoms pTail) (natPolyExpr atoms pSum) pfHead pfTail pfSum)
  go 0

private def getNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
      match (e.getArg! 1).consumeMData with | .lit (.natVal n) => some n | _ => none
    else none

private def isNatAdd? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.add 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private def isNatMul? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.mul 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private def isNatPow? (e : Expr) : Option (Expr × Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat && (e.getArg! 1).isConstOf ``Nat then
    match getNatLit? (e.getArg! 5) with
    | some k => if k <= 8 then some (e.getArg! 4, k) else none
    | none => none
  else if e.isAppOfArity ``Nat.pow 2 then
    match getNatLit? (e.getArg! 1) with
    | some k => if k <= 8 then some (e.getArg! 0, k) else none
    | none => none
  else none

private def internAtom (atoms : Array Expr) (e : Expr) : Array Expr × Nat :=
  match atoms.findIdx? (· == e) with
  | some i => (atoms, i)
  | none => (atoms.push e, atoms.size)

/-- Normalize a `Nat` expression into `(atoms', poly, pf : e = natPolyExpr atoms' poly)`. -/
private partial def normNat (atoms : Array Expr) (e : Expr) (depth : Nat := 64) :
    Option (Array Expr × NatPoly × Expr) := do
  if depth == 0 then none
  let e0 := e.consumeMData
  if let some n := getNatLit? e0 then
    if n == 0 then return (atoms, #[], mkNatRefl e0)
    else return (atoms, #[(#[], n)], mkNatRefl e0)
  else if let some (a, b) := isNatAdd? e0 then
    let (atoms, pa, pfa) ← normNat atoms a (depth - 1)
    let (atoms, pb, pfb) ← normNat atoms b (depth - 1)
    if pa.size + pb.size > 48 then none
    let (pm, pfm) := addPolyNat atoms pa pb
    let ea' := natPolyExpr atoms pa; let eb' := natPolyExpr atoms pb; let em' := natPolyExpr atoms pm
    let pf1 := mkApp6 (mkConst ``np_add_eq) a ea' b eb' pfa pfb
    return (atoms, pm, mkNatTrans e0 (mkNatAdd ea' eb') em' pf1 pfm)
  else if e0.isAppOfArity ``Nat.succ 1 then
    let a := e0.appArg!
    let (atoms, pa, pfa) ← normNat atoms a (depth - 1)
    let p1 : NatPoly := #[(#[], 1)]
    let (pm, pfm) := addPolyNat atoms pa p1
    let ea' := natPolyExpr atoms pa; let em' := natPolyExpr atoms pm
    let pf0 := mkApp (mkConst ``np_succ) a
    let pf1 := mkApp6 (mkConst ``np_add_eq) a ea' (mkNatLitRaw 1) (mkNatLitRaw 1) pfa (mkNatRefl (mkNatLitRaw 1))
    return (atoms, pm, mkNatTrans e0 (mkNatAdd a (mkNatLitRaw 1)) em' pf0
      (mkNatTrans (mkNatAdd a (mkNatLitRaw 1)) (mkNatAdd ea' (mkNatLitRaw 1)) em' pf1 pfm))
  else if let some (a, b) := isNatMul? e0 then
    let (atoms, pa, pfa) ← normNat atoms a (depth - 1)
    let (atoms, pb, pfb) ← normNat atoms b (depth - 1)
    let (pm, pfm) ← mulPolyNat atoms pa pb
    let ea' := natPolyExpr atoms pa; let eb' := natPolyExpr atoms pb; let em' := natPolyExpr atoms pm
    let pf1 := mkApp6 (mkConst ``np_mul_eq) a ea' b eb' pfa pfb
    return (atoms, pm, mkNatTrans e0 (mkNatMul ea' eb') em' pf1 pfm)
  else if let some (a, k) := isNatPow? e0 then
    match k with
    | 0 => return (atoms, #[(#[], 1)], mkApp (mkConst ``np_pow_zero) a)
    | 1 =>
      let (atoms, pa, pfa) ← normNat atoms a (depth - 1)
      return (atoms, pa, mkNatTrans e0 a (natPolyExpr atoms pa) (mkApp (mkConst ``np_pow_one) a) pfa)
    | k' + 1 =>
      let prevE := mkApp2 (mkConst ``Nat.pow) a (mkNatLitRaw k')
      let (atoms, pPrev, pfPrev) ← normNat atoms prevE (depth - 1)
      let (atoms, pa, pfa) ← normNat atoms a (depth - 1)
      let (pm, pfm) ← mulPolyNat atoms pPrev pa
      let ePrev' := natPolyExpr atoms pPrev; let ea' := natPolyExpr atoms pa; let em' := natPolyExpr atoms pm
      let pf0 := mkApp2 (mkConst ``np_pow_succ) a (mkNatLitRaw k')
      let pf1 := mkApp6 (mkConst ``np_mul_eq) prevE ePrev' a ea' pfPrev pfa
      return (atoms, pm, mkNatTrans e0 (mkNatMul prevE a) em' pf0
        (mkNatTrans (mkNatMul prevE a) (mkNatMul ePrev' ea') em' pf1 pfm))
  else
    let (atoms, id) := internAtom atoms e0
    return (atoms, #[(#[id], 1)], mkApp (mkConst ``np_one_mul_symm) e0)

-- Int polynomial normalizer

private def mkIntLit (k : Int) : Expr :=
  if k >= 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit k.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkRawNatLit ((-k - 1).toNat))

private def mkIntAdd (a b : Expr) : Expr := mkApp2 (mkConst ``Int.add) a b
private def mkIntMul (a b : Expr) : Expr := mkApp2 (mkConst ``Int.mul) a b
private def mkIntNeg (a : Expr) : Expr := mkApp (mkConst ``Int.neg) a
private def mkIntRefl (e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Int) e
private def mkIntTrans (a b c h1 h2 : Expr) : Expr :=
  if h1.isAppOfArity ``Eq.refl 2 then h2
  else if h2.isAppOfArity ``Eq.refl 2 then h1
  else mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Int) a b c h1 h2

private def monToIntExpr (atoms : Array Expr) (m : Mon) : Expr :=
  if m.isEmpty then mkIntLit 1
  else
    let rec go (i : Nat) : Expr :=
      if i + 1 >= m.size then atoms[m[i]!]!
      else mkIntMul atoms[m[i]!]! (go (i + 1))
    go 0

private def intTermExpr (atoms : Array Expr) (m : Mon) (k : Int) : Expr :=
  if m.isEmpty then mkIntLit k
  else mkIntMul (mkIntLit k) (monToIntExpr atoms m)

private abbrev IntPoly := Array (Mon × Int) -- sorted by `monCmp`, `coeff != 0`

private def intPolyExpr (atoms : Array Expr) (p : IntPoly) : Expr :=
  if p.isEmpty then mkIntLit 0
  else
    let rec go (i : Nat) : Expr :=
      let (m, k) := p[i]!
      let t := intTermExpr atoms m k
      if i + 1 >= p.size then t
      else mkIntAdd t (go (i + 1))
    go 0

private partial def mulMonInt (atoms : Array Expr) (m1 m2 : Mon) : Mon × Expr :=
  if m1.isEmpty then (m2, mkApp (mkConst ``Int.one_mul) (monToIntExpr atoms m2))
  else if m2.isEmpty then (m1, mkApp (mkConst ``Int.mul_one) (monToIntExpr atoms m1))
  else
    let rec go (i j : Nat) : Mon × Expr :=
      let a := m1[i]!; let b := m2[j]!
      let ea := atoms[a]!; let eb := atoms[b]!
      let last1 := i + 1 >= m1.size; let last2 := j + 1 >= m2.size
      if a <= b then
        if last1 then
          let r2 := m2.extract j m2.size
          (#[a] ++ r2, mkIntRefl (mkIntMul ea (monToIntExpr atoms r2)))
        else
          let (rem, pfRem) := go (i + 1) j
          let r1E := monToIntExpr atoms (m1.extract (i + 1) m1.size)
          let r2E := monToIntExpr atoms (m2.extract j m2.size)
          (#[a] ++ rem, mkApp5 (mkConst ``ip_mul_merge_lt) ea r1E r2E (monToIntExpr atoms rem) pfRem)
      else
        if last2 then
          let r1 := m1.extract i m1.size
          (#[b] ++ r1, mkApp2 (mkConst ``Int.mul_comm) (monToIntExpr atoms r1) eb)
        else
          let (rem, pfRem) := go i (j + 1)
          let r1E := monToIntExpr atoms (m1.extract i m1.size)
          let r2E := monToIntExpr atoms (m2.extract (j + 1) m2.size)
          (#[b] ++ rem, mkApp5 (mkConst ``ip_mul_merge_gt) r1E eb r2E (monToIntExpr atoms rem) pfRem)
    go 0 0

private partial def addPolyInt (atoms : Array Expr) (p1 p2 : IntPoly) : IntPoly × Expr :=
  if p1.isEmpty then (p2, mkApp (mkConst ``Int.zero_add) (intPolyExpr atoms p2))
  else if p2.isEmpty then (p1, mkApp (mkConst ``Int.add_zero) (intPolyExpr atoms p1))
  else
    let rec go (i j : Nat) : IntPoly × Expr :=
      let (m1, k1) := p1[i]!; let (m2, k2) := p2[j]!
      let t1 := intTermExpr atoms m1 k1; let t2 := intTermExpr atoms m2 k2
      let last1 := i + 1 >= p1.size; let last2 := j + 1 >= p2.size
      match monCmp m1 m2 with
      | .lt =>
        if last1 then
          let r2 := p2.extract j p2.size
          (#[(m1, k1)] ++ r2, mkIntRefl (mkIntAdd t1 (intPolyExpr atoms r2)))
        else
          let (rem, pfRem) := go (i + 1) j
          let r1E := intPolyExpr atoms (p1.extract (i + 1) p1.size)
          let r2E := intPolyExpr atoms (p2.extract j p2.size)
          let remE := intPolyExpr atoms rem
          if rem.isEmpty then
            (#[(m1, k1)], mkIntTrans (mkIntAdd (mkIntAdd t1 r1E) r2E) (mkIntAdd t1 (mkIntLit 0)) t1
              (mkApp5 (mkConst ``ip_add_merge_lt) t1 r1E r2E (mkIntLit 0) pfRem) (mkApp (mkConst ``Int.add_zero) t1))
          else
            (#[(m1, k1)] ++ rem, mkApp5 (mkConst ``ip_add_merge_lt) t1 r1E r2E remE pfRem)
      | .gt =>
        if last2 then
          let r1 := p1.extract i p1.size
          (#[(m2, k2)] ++ r1, mkApp2 (mkConst ``Int.add_comm) (intPolyExpr atoms r1) t2)
        else
          let (rem, pfRem) := go i (j + 1)
          let r1E := intPolyExpr atoms (p1.extract i p1.size)
          let r2E := intPolyExpr atoms (p2.extract (j + 1) p2.size)
          let remE := intPolyExpr atoms rem
          if rem.isEmpty then
            (#[(m2, k2)], mkIntTrans (mkIntAdd r1E (mkIntAdd t2 r2E)) (mkIntAdd t2 (mkIntLit 0)) t2
              (mkApp5 (mkConst ``ip_add_merge_gt) r1E t2 r2E (mkIntLit 0) pfRem) (mkApp (mkConst ``Int.add_zero) t2))
          else
            (#[(m2, k2)] ++ rem, mkApp5 (mkConst ``ip_add_merge_gt) r1E t2 r2E remE pfRem)
      | .eq =>
        let ks := k1 + k2
        if m1.isEmpty then
          let k1E := mkIntLit k1; let k2E := mkIntLit k2; let ksE := mkIntLit ks
          if last1 && last2 then
            if ks == 0 then (#[], mkIntRefl (mkIntLit 0))
            else (#[(#[], ks)], mkIntRefl ksE)
          else if last1 then
            let r2 := p2.extract (j + 1) p2.size; let r2E := intPolyExpr atoms r2
            if ks == 0 then
              (r2, mkApp4 (mkConst ``ip_add_const_assoc_zero) k1E k2E r2E (mkIntRefl (mkIntLit 0)))
            else (#[(#[], ks)] ++ r2, mkApp3 (mkConst ``ip_add_const_assoc) k1E k2E r2E)
          else if last2 then
            let r1 := p1.extract (i + 1) p1.size; let r1E := intPolyExpr atoms r1
            if ks == 0 then
              (r1, mkApp4 (mkConst ``ip_add_const_left_zero) k1E k2E r1E (mkIntRefl (mkIntLit 0)))
            else (#[(#[], ks)] ++ r1, mkApp3 (mkConst ``Int.add_right_comm) k1E r1E k2E)
          else
            let (rem, pfRem) := go (i + 1) (j + 1)
            let r1E := intPolyExpr atoms (p1.extract (i + 1) p1.size)
            let r2E := intPolyExpr atoms (p2.extract (j + 1) p2.size)
            let remE := intPolyExpr atoms rem
            if ks == 0 then
              (rem, mkApp7 (mkConst ``ip_add_const_both_zero) k1E k2E r1E r2E remE (mkIntRefl (mkIntLit 0)) pfRem)
            else if rem.isEmpty then
              (#[(#[], ks)], mkApp5 (mkConst ``ip_add_const_both_rem_zero) k1E k2E r1E r2E pfRem)
            else (#[(#[], ks)] ++ rem, mkApp6 (mkConst ``ip_add_const_both) k1E k2E r1E r2E remE pfRem)
        else
          let k1E := mkIntLit k1; let k2E := mkIntLit k2; let mE := monToIntExpr atoms m1
          if last1 && last2 then
            if ks == 0 then (#[], mkApp4 (mkConst ``ip_term_add_same_zero) k1E k2E mE (mkIntRefl (mkIntLit 0)))
            else (#[(m1, ks)], mkApp3 (mkConst ``ip_term_add_same) k1E k2E mE)
          else if last1 then
            let r2 := p2.extract (j + 1) p2.size; let r2E := intPolyExpr atoms r2
            if ks == 0 then (r2, mkApp5 (mkConst ``ip_term_add_same_right_zero) k1E k2E mE r2E (mkIntRefl (mkIntLit 0)))
            else (#[(m1, ks)] ++ r2, mkApp4 (mkConst ``ip_term_add_same_right) k1E k2E mE r2E)
          else if last2 then
            let r1 := p1.extract (i + 1) p1.size; let r1E := intPolyExpr atoms r1
            if ks == 0 then (r1, mkApp5 (mkConst ``ip_term_add_same_left_zero) k1E k2E mE r1E (mkIntRefl (mkIntLit 0)))
            else (#[(m1, ks)] ++ r1, mkApp4 (mkConst ``ip_term_add_same_left) k1E k2E mE r1E)
          else
            let (rem, pfRem) := go (i + 1) (j + 1)
            let r1E := intPolyExpr atoms (p1.extract (i + 1) p1.size)
            let r2E := intPolyExpr atoms (p2.extract (j + 1) p2.size)
            let remE := intPolyExpr atoms rem
            if ks == 0 then
              (rem, mkApp8 (mkConst ``ip_term_add_same_tail_zero) k1E k2E mE r1E r2E remE (mkIntRefl (mkIntLit 0)) pfRem)
            else if rem.isEmpty then
              (#[(m1, ks)], mkApp6 (mkConst ``ip_term_add_same_tail_rem_zero) k1E k2E mE r1E r2E pfRem)
            else
              (#[(m1, ks)] ++ rem, mkApp7 (mkConst ``ip_term_add_same_tail) k1E k2E mE r1E r2E remE pfRem)
    go 0 0

private partial def negPolyInt (atoms : Array Expr) (p : IntPoly) : IntPoly × Expr :=
  if p.isEmpty then (#[], mkIntRefl (mkIntLit 0))
  else
    let rec go (i : Nat) : IntPoly × Expr :=
      let (m, k) := p[i]!
      let pfHead := if m.isEmpty then mkIntRefl (mkIntLit (-k))
                    else mkApp2 (mkConst ``ip_neg_term) (mkIntLit k) (monToIntExpr atoms m)
      if i + 1 >= p.size then
        (#[(m, -k)], pfHead)
      else
        let (pTail, pfTail) := go (i + 1)
        let aE := intTermExpr atoms m k; let bE := intPolyExpr atoms (p.extract (i + 1) p.size)
        let a'E := intTermExpr atoms m (-k); let b'E := intPolyExpr atoms pTail
        (#[(m, -k)] ++ pTail, mkApp6 (mkConst ``ip_neg_add) aE bE a'E b'E pfHead pfTail)
    go 0

private partial def mulTermPolyInt (atoms : Array Expr) (m1 : Mon) (k1 : Int) (p2 : IntPoly) :
    Option (IntPoly × Expr) := do
  if p2.isEmpty then return (#[], mkApp (mkConst ``Int.mul_zero) (intTermExpr atoms m1 k1))
  let mulSingle (m2 : Mon) (k2 : Int) : Option (IntPoly × Expr) := do
    if m1.size + m2.size > 16 then none
    let ks := k1 * k2
    if m1.isEmpty && m2.isEmpty then return (#[(#[], ks)], mkIntRefl (mkIntLit ks))
    else if m1.isEmpty then
      return (#[(m2, ks)], mkApp3 (mkConst ``ip_const_mul_term) (mkIntLit k1) (mkIntLit k2) (monToIntExpr atoms m2))
    else if m2.isEmpty then
      return (#[(m1, ks)], mkApp3 (mkConst ``ip_term_mul_const) (mkIntLit k1) (monToIntExpr atoms m1) (mkIntLit k2))
    else
      let (m3, pfM) := mulMonInt atoms m1 m2
      return (#[(m3, ks)], mkApp6 (mkConst ``ip_term_mul_term) (mkIntLit k1) (mkIntLit k2)
        (monToIntExpr atoms m1) (monToIntExpr atoms m2) (monToIntExpr atoms m3) pfM)
  let rec go (j : Nat) : Option (IntPoly × Expr) := do
    let (m2, k2) := p2[j]!
    if j + 1 >= p2.size then mulSingle m2 k2
    else
      let (pHead, pfHead) ← mulSingle m2 k2
      let (pTail, pfTail) ← go (j + 1)
      if pHead.size + pTail.size > 48 then none
      let (pSum, pfSum) := addPolyInt atoms pHead pTail
      let t1E := intTermExpr atoms m1 k1; let h2E := intTermExpr atoms m2 k2
      let restE := intPolyExpr atoms (p2.extract (j + 1) p2.size)
      return (pSum, mkApp9 (mkConst ``ip_mul_add_eq) t1E h2E restE
        (intPolyExpr atoms pHead) (intPolyExpr atoms pTail) (intPolyExpr atoms pSum) pfHead pfTail pfSum)
  go 0

private partial def mulPolyInt (atoms : Array Expr) (p1 p2 : IntPoly) : Option (IntPoly × Expr) := do
  if p1.isEmpty then return (#[], mkApp (mkConst ``Int.zero_mul) (intPolyExpr atoms p2))
  if p2.isEmpty then return (#[], mkApp (mkConst ``Int.mul_zero) (intPolyExpr atoms p1))
  let rec go (i : Nat) : Option (IntPoly × Expr) := do
    let (m1, k1) := p1[i]!
    if i + 1 >= p1.size then mulTermPolyInt atoms m1 k1 p2
    else
      let (pHead, pfHead) ← mulTermPolyInt atoms m1 k1 p2
      let (pTail, pfTail) ← go (i + 1)
      if pHead.size + pTail.size > 48 then none
      let (pSum, pfSum) := addPolyInt atoms pHead pTail
      let t1E := intTermExpr atoms m1 k1; let restE := intPolyExpr atoms (p1.extract (i + 1) p1.size)
      return (pSum, mkApp9 (mkConst ``ip_add_mul_eq) t1E restE (intPolyExpr atoms p2)
        (intPolyExpr atoms pHead) (intPolyExpr atoms pTail) (intPolyExpr atoms pSum) pfHead pfTail pfSum)
  go 0

private def getIntLit? (e : Expr) : Option Int :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Int then
    match (e.getArg! 1).consumeMData with | .lit (.natVal n) => some (Int.ofNat n) | _ => none
  else if e.isAppOfArity ``Int.ofNat 1 then
    match getNatLit? e.appArg! with | some n => some (Int.ofNat n) | none => none
  else if e.isAppOfArity ``Int.negSucc 1 then
    match getNatLit? e.appArg! with | some n => some (Int.negSucc n) | none => none
  else none

private def isIntAdd? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Int.add 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private def isIntSub? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Int.sub 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private def isIntNeg? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 2)
  else if e.isAppOfArity ``Int.neg 1 then some e.appArg!
  else none

private def isIntMul? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Int.mul 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private def isIntPow? (e : Expr) : Option (Expr × Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Int && (e.getArg! 1).isConstOf ``Nat then
    match getNatLit? (e.getArg! 5) with
    | some k => if k <= 8 then some (e.getArg! 4, k) else none
    | none => none
  else if e.isAppOfArity ``Int.pow 2 then
    match getNatLit? (e.getArg! 1) with
    | some k => if k <= 8 then some (e.getArg! 0, k) else none
    | none => none
  else none

private def isIntNatCast? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Int then some (e.getArg! 2)
  else if e.isAppOfArity ``Int.ofNat 1 then some e.appArg!
  else none

private partial def normInt (atoms : Array Expr) (e : Expr) (depth : Nat := 64) :
    Option (Array Expr × IntPoly × Expr) := do
  if depth == 0 then none
  let e0 := e.consumeMData
  if let some k := getIntLit? e0 then
    if k == 0 then return (atoms, #[], mkIntRefl e0)
    else return (atoms, #[(#[], k)], mkIntRefl e0)
  else if let some (a, b) := isIntAdd? e0 then
    let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
    let (atoms, pb, pfb) ← normInt atoms b (depth - 1)
    if pa.size + pb.size > 48 then none
    let (pm, pfm) := addPolyInt atoms pa pb
    let ea' := intPolyExpr atoms pa; let eb' := intPolyExpr atoms pb; let em' := intPolyExpr atoms pm
    let pf1 := mkApp6 (mkConst ``ip_add_eq) a ea' b eb' pfa pfb
    return (atoms, pm, mkIntTrans e0 (mkIntAdd ea' eb') em' pf1 pfm)
  else if let some (a, b) := isIntSub? e0 then
    let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
    let (atoms, pb, pfb) ← normInt atoms b (depth - 1)
    if pa.size + pb.size > 48 then none
    let (pnb, pfnb) := negPolyInt atoms pb
    let (pm, pfm) := addPolyInt atoms pa pnb
    let ea' := intPolyExpr atoms pa; let eb' := intPolyExpr atoms pb
    let enb' := intPolyExpr atoms pnb; let em' := intPolyExpr atoms pm
    let pf0 := mkApp2 (mkConst ``ip_sub_eq_add_neg) a b
    let pfNegB := mkIntTrans (mkIntNeg b) (mkIntNeg eb') enb' (mkApp3 (mkConst ``ip_neg_eq) b eb' pfb) pfnb
    let pf1 := mkApp6 (mkConst ``ip_add_eq) a ea' (mkIntNeg b) enb' pfa pfNegB
    return (atoms, pm, mkIntTrans e0 (mkIntAdd a (mkIntNeg b)) em' pf0
      (mkIntTrans (mkIntAdd a (mkIntNeg b)) (mkIntAdd ea' enb') em' pf1 pfm))
  else if let some a := isIntNeg? e0 then
    let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
    let (pna, pfna) := negPolyInt atoms pa
    let ea' := intPolyExpr atoms pa; let ena' := intPolyExpr atoms pna
    return (atoms, pna, mkIntTrans e0 (mkIntNeg ea') ena' (mkApp3 (mkConst ``ip_neg_eq) a ea' pfa) pfna)
  else if let some (a, b) := isIntMul? e0 then
    let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
    let (atoms, pb, pfb) ← normInt atoms b (depth - 1)
    let (pm, pfm) ← mulPolyInt atoms pa pb
    let ea' := intPolyExpr atoms pa; let eb' := intPolyExpr atoms pb; let em' := intPolyExpr atoms pm
    let pf1 := mkApp6 (mkConst ``ip_mul_eq) a ea' b eb' pfa pfb
    return (atoms, pm, mkIntTrans e0 (mkIntMul ea' eb') em' pf1 pfm)
  else if let some (a, k) := isIntPow? e0 then
    match k with
    | 0 => return (atoms, #[(#[], 1)], mkApp (mkConst ``ip_pow_zero) a)
    | 1 =>
      let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
      return (atoms, pa, mkIntTrans e0 a (intPolyExpr atoms pa) (mkApp (mkConst ``ip_pow_one) a) pfa)
    | k' + 1 =>
      let prevE := mkApp2 (mkConst ``Int.pow) a (mkNatLitRaw k')
      let (atoms, pPrev, pfPrev) ← normInt atoms prevE (depth - 1)
      let (atoms, pa, pfa) ← normInt atoms a (depth - 1)
      let (pm, pfm) ← mulPolyInt atoms pPrev pa
      let ePrev' := intPolyExpr atoms pPrev; let ea' := intPolyExpr atoms pa; let em' := intPolyExpr atoms pm
      let pf0 := mkApp2 (mkConst ``ip_pow_succ) a (mkNatLitRaw k')
      let pf1 := mkApp6 (mkConst ``ip_mul_eq) prevE ePrev' a ea' pfPrev pfa
      return (atoms, pm, mkIntTrans e0 (mkIntMul prevE a) em' pf0
        (mkIntTrans (mkIntMul prevE a) (mkIntMul ePrev' ea') em' pf1 pfm))
  else if let some natArg := isIntNatCast? e0 then
    let natArgC := natArg.consumeMData
    if let some (a, b) := isNatAdd? natArgC then
      let ca := mkApp (mkConst ``Int.ofNat) a; let cb := mkApp (mkConst ``Int.ofNat) b
      let (atoms, pm, pfm) ← normInt atoms (mkIntAdd ca cb) (depth - 1)
      return (atoms, pm, mkIntTrans e0 (mkIntAdd ca cb) (intPolyExpr atoms pm) (mkApp2 (mkConst ``ip_natCast_add) a b) pfm)
    else if let some (a, b) := isNatMul? natArgC then
      let ca := mkApp (mkConst ``Int.ofNat) a; let cb := mkApp (mkConst ``Int.ofNat) b
      let (atoms, pm, pfm) ← normInt atoms (mkIntMul ca cb) (depth - 1)
      return (atoms, pm, mkIntTrans e0 (mkIntMul ca cb) (intPolyExpr atoms pm) (mkApp2 (mkConst ``ip_natCast_mul) a b) pfm)
    else if natArgC.isAppOfArity ``Nat.succ 1 then
      let a := natArgC.appArg!
      let ca := mkApp (mkConst ``Int.ofNat) a
      let (atoms, pm, pfm) ← normInt atoms (mkIntAdd ca (mkIntLit 1)) (depth - 1)
      return (atoms, pm, mkIntTrans e0 (mkIntAdd ca (mkIntLit 1)) (intPolyExpr atoms pm) (mkApp (mkConst ``ip_natCast_succ) a) pfm)
    else
      let atomE := mkApp (mkConst ``Int.ofNat) natArgC
      let (atoms, id) := internAtom atoms atomE
      return (atoms, #[(#[id], 1)], mkApp (mkConst ``ip_one_mul_symm) atomE)
  else
    let (atoms, id) := internAtom atoms e0
    return (atoms, #[(#[id], 1)], mkApp (mkConst ``ip_one_mul_symm) e0)

/-- Try to prove `g` (`lhs = rhs` on `Nat` or `Int`) by direct core polynomial normalization. -/
public def prove (g : MVarId) : MetaM Bool := do
  let s ← saveState
  let run : MetaM Bool := g.withContext do
    let origTy ← instantiateMVars (← g.getType)
    if origTy.hasExprMVar then return false
    let some (α, lhs, rhs) := origTy.consumeMData.eq? | return false
    unless α.isConstOf ``Nat || α.isConstOf ``Int do return false
    -- Respect tight enclosing heartbeat budgets (allow WordRAM's `sideBudgetOf "ac_rfl" = 2000`)
    let ctx ← readThe Core.Context
    let cur ← IO.getNumHeartbeats
    let used := cur - ctx.initHeartbeats
    let rem := if ctx.maxHeartbeats > used then ctx.maxHeartbeats - used else 0
    if ctx.maxHeartbeats > 0 && rem < 500_000 then return false
    let cap := if ctx.maxHeartbeats > 0 then min (rem / 2) 4_000_000 else 4_000_000
    Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := cap }) do
        let pf? : Option Expr :=
          if α.isConstOf ``Nat then do
            let (atoms, pl, pfl) ← normNat #[] lhs
            let (atoms, pr, pfr) ← normNat atoms rhs
            if pl != pr then none
            let normE := natPolyExpr atoms pl
            some (mkNatTrans lhs normE rhs pfl (mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Nat) rhs normE pfr))
          else do
            let (atoms, pl, pfl) ← normInt #[] lhs
            let (atoms, pr, pfr) ← normInt atoms rhs
            if pl != pr then none
            let normE := intPolyExpr atoms pl
            some (mkIntTrans lhs normE rhs pfl (mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Int) rhs normE pfr))
        let some pf := pf? | return false
        if pf.hasExprMVar then return false
        let pfTy ← withReducibleAndInstances (inferType pf)
        let okTy ← if pfTy == origTy then pure true
                   else withNewMCtxDepth (withReducibleAndInstances (isDefEq pfTy origTy))
        unless okTy do return false
        let pf := ShareCommon.shareCommon pf
        let aux ← try mkAuxTheorem origTy pf (zetaDelta := true) (cache := false) catch _ => pure pf
        g.assign (mkApp2 (mkConst ``id [Level.zero]) origTy aux)
        return true
  let ok ← tryCatchRuntimeEx (try run catch _ => pure false) (fun _ => pure false)
  if ok then return true
  else s.restore; return false

end FastRing

/-! ## Section 4: `FastLinarith` — Fast Direct-Term `Nat`/`Int` Front-End for `wr_linarith` / `linarith` -/

namespace FastLinarith

private def isPureScalarLinGoal (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isConstOf ``False then true
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 ||
          ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else if ty.isAppOfArity ``Eq 3 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else false

/-- Try to close a `Nat`/`Int` linear goal using `FastArithChain.prove`, optionally introducing
extra proof terms passed via `[t1, ..., tk]` and respecting `only` by restricting `FastArithChain`
to the listed hypotheses. Restores state completely on failure. -/
public def prove (g : MVarId) (isOnly : Bool := false) (extraTerms : Array Term := #[]) :
    TacticM Bool := do
  let s ← saveState
  let run : TacticM Bool := g.withContext do
    let origTy ← instantiateMVars (← g.getType)
    if origTy.hasExprMVar then return false
    unless isPureScalarLinGoal origTy do return false
    -- Respect tight heartbeat budgets
    let ctx ← readThe Core.Context
    let cur ← IO.getNumHeartbeats
    let used := cur - ctx.initHeartbeats
    let rem := if ctx.maxHeartbeats > used then ctx.maxHeartbeats - used else 0
    if ctx.maxHeartbeats > 0 && rem < 4_500_000 then return false
    if extraTerms.isEmpty then
      let only? := if isOnly then some ({} : Std.HashSet FVarId) else none
      MinorDecomp.Wram.FastArithChain.prove g only? (useCache := true)
    else
      -- Elaborate extra terms; record bare fvars for `only` and assert non-fvar proofs temporarily
      let mut allowed : Std.HashSet FVarId := {}
      let mut extraPfTys : Array (Expr × Expr) := #[]
      for stx in extraTerms do
        let e ← instantiateMVars (← Term.elabTerm stx none)
        if e.hasExprMVar then return false
        if e.isFVar then
          allowed := allowed.insert e.fvarId!
        else
          let eTy ← instantiateMVars (← inferType e)
          if eTy.hasExprMVar then return false
          unless ← isProp eTy do return false
          extraPfTys := extraPfTys.push (e, eTy)
      if extraPfTys.isEmpty then
        let only? := if isOnly then some allowed else none
        MinorDecomp.Wram.FastArithChain.prove g only? (useCache := true)
      else
        -- Introduce extra facts as local `have`s inside a fresh subgoal, then prove with `FastArithChain`
        let mut curG := g
        for i in [:extraPfTys.size] do
          let (e, eTy) := extraPfTys[i]!
          let curG' ← curG.assert (Name.mkSimple s!"_flh_{i}") eTy e
          let (fvid, curG'') ← curG'.intro1
          allowed := allowed.insert fvid
          curG := curG''
        let only? := if isOnly then some allowed else none
        MinorDecomp.Wram.FastArithChain.prove curG only? (useCache := true)
  let ok ← tryCatchRuntimeEx (try run catch _ => pure false) (fun _ => pure false)
  if ok then return true
  else s.restore; return false

end FastLinarith

end

end MinorDecomp.Wram.FastTactics
