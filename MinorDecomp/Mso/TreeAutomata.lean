module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Bitwise
import MinorDecomp.Wram.FastArithHook

/-!
# MSO on finite labelled binary trees and deterministic bottom-up tree automata

This file implements the Thatcher–Wright / Doner translation from monadic second-order logic on
finite labelled binary trees into deterministic bottom-up tree automata (DTA):

* `BTree α`: finite binary trees (`empty` and `node label left right`), with positions `Pos := List Bool`
  (`false` = left, `true` = right), `BTree.labelAt?`, `BTree.ValidPos`, and `BTree.tag`.
* `TreeFormula σ n`: set-only MSO over `BTree (Fin σ)` with `n` set variables: subset (`sub`),
  label (`lab`), singleton (`isSingleton`), left/right child (`leftChild`, `rightChild`), boolean
  connectives (`bot`, `neg`, `and`, plus derived `top`, `or`, `imp`, `all`, `disjoint`, `bigOr`,
  `bigAnd`), and existential set quantification (`ex`).
* `DTA α`: deterministic bottom-up tree automata with finite state space `Fin numStates`, empty-tree
  state `init`, transition function `delta`, and acceptance predicate `accept`.
* Computable closure operations (`DTA.bot`, `DTA.neg`, `DTA.and`, `DTA.project` via the subset
  construction with bit-packed state masks) and atomic automata (`DTA.sub`, `DTA.lab`,
  `DTA.isSingleton`, `DTA.leftChild`, `DTA.rightChild`).
* `TreeFormula.toDTA` and `TreeFormula.toDTA_accepts_iff`: every `TreeFormula σ n` compiles to a
  DTA accepting precisely the tagged trees satisfying the formula, with explicit computable state
  count `TreeFormula.stateCount`.
* `dpReach` and `topDown_sound`: bottom-up reachability DP and top-down witness recovery lemmas
  used by the word-RAM algorithm in `BagQuery`.
-/

@[expose] public section

namespace MinorDecomp.Mso

/-! ## Finite binary trees and positions -/

/-- A finite binary tree with node labels in `α`. -/
inductive BTree (α : Type*) where
  | empty : BTree α
  | node (label : α) (left right : BTree α) : BTree α
  deriving DecidableEq

/-- A position (node address) in a binary tree: a path from the root (`false` = left, `true` = right). -/
abbrev Pos := List Bool

namespace BTree

variable {α β : Type*}

/-- Number of nodes in a binary tree. -/
def size : BTree α → ℕ
  | .empty => 0
  | .node _ l r => 1 + l.size + r.size

/-- The label at position `p`, or `none` if `p` is not a valid node of `t`. -/
def labelAt? : BTree α → Pos → Option α
  | .empty, _ => none
  | .node a _ _, [] => some a
  | .node _ l _, false :: p => l.labelAt? p
  | .node _ _ r, true :: p => r.labelAt? p

/-- `p` is a valid node position of `t`. -/
def ValidPos (t : BTree α) (p : Pos) : Prop :=
  (t.labelAt? p).isSome = true

instance (t : BTree α) (p : Pos) : Decidable (t.ValidPos p) := by
  unfold ValidPos; infer_instance

/-- The subtree of `t` rooted at position `p` (or `empty` if `p` is invalid). -/
def subtreeAt : BTree α → Pos → BTree α
  | .empty, _ => .empty
  | t, [] => t
  | .node _ l _, false :: p => l.subtreeAt p
  | .node _ _ r, true :: p => r.subtreeAt p

@[simp] theorem validPos_empty (p : Pos) : ¬ (BTree.empty : BTree α).ValidPos p := by
  simp [ValidPos, labelAt?]

@[simp] theorem validPos_node_nil (a : α) (l r : BTree α) : (BTree.node a l r).ValidPos [] := by
  simp [ValidPos, labelAt?]

@[simp] theorem validPos_node_false (a : α) (l r : BTree α) (p : Pos) :
    (BTree.node a l r).ValidPos (false :: p) ↔ l.ValidPos p := by
  simp [ValidPos, labelAt?]

@[simp] theorem validPos_node_true (a : α) (l r : BTree α) (p : Pos) :
    (BTree.node a l r).ValidPos (true :: p) ↔ r.ValidPos p := by
  simp [ValidPos, labelAt?]

theorem validPos_of_labelAt?_eq_some {t : BTree α} {p : Pos} {a : α}
    (h : t.labelAt? p = some a) : t.ValidPos p := by
  simp [ValidPos, h]

theorem validPos_prefix {t : BTree α} {p q : Pos} (h : t.ValidPos (p ++ q)) : t.ValidPos p := by
  induction t generalizing p with
  | empty => exact absurd h (validPos_empty _)
  | node a l r ihl ihr =>
    cases p with
    | nil => exact validPos_node_nil a l r
    | cons b p =>
      cases b
      · exact (validPos_node_false ..).mpr (ihl ((validPos_node_false ..).mp h))
      · exact (validPos_node_true ..).mpr (ihr ((validPos_node_true ..).mp h))

theorem labelAt?_subtreeAt (t : BTree α) (p q : Pos) :
    (t.subtreeAt p).labelAt? q = t.labelAt? (p ++ q) := by
  induction t generalizing p with
  | empty => simp [subtreeAt, labelAt?]
  | node a l r ihl ihr =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases b
      · exact ihl p
      · exact ihr p

/-- Shift a position predicate into the left subtree. -/
@[simp] def shiftL {n : ℕ} (V : Fin n → Pos → Bool) : Fin n → Pos → Bool :=
  fun i p => V i (false :: p)

/-- Shift a position predicate into the right subtree. -/
@[simp] def shiftR {n : ℕ} (V : Fin n → Pos → Bool) : Fin n → Pos → Bool :=
  fun i p => V i (true :: p)

/-- Combine a root bit and two child predicates into a single predicate on `Pos`. -/
def combine (b : Bool) (Sl Sr : Pos → Bool) : Pos → Bool
  | [] => b
  | false :: p => Sl p
  | true :: p => Sr p

/-- Tag every node of `t` with the `n`-bit vector of set memberships from `V`. -/
def tag {n : ℕ} : BTree α → (Fin n → Pos → Bool) → BTree (α × (Fin n → Bool))
  | .empty, _ => .empty
  | .node a l r, V =>
      .node (a, fun i => V i []) (l.tag (shiftL V)) (r.tag (shiftR V))

theorem tag_congr {n : ℕ} {t : BTree α} {V W : Fin n → Pos → Bool}
    (h : ∀ i p, t.ValidPos p → V i p = W i p) : t.tag V = t.tag W := by
  induction t generalizing V W with
  | empty => rfl
  | node a l r ihl ihr =>
    simp only [tag]
    congr 1
    · congr 1
      funext i
      exact h i [] (validPos_node_nil a l r)
    · exact ihl fun i p hp => h i (false :: p) ((validPos_node_false ..).mpr hp)
    · exact ihr fun i p hp => h i (true :: p) ((validPos_node_true ..).mpr hp)

theorem tag_cons_combine {n : ℕ} (a : α) (l r : BTree α) (b : Bool) (Sl Sr : Pos → Bool)
    (V : Fin n → Pos → Bool) :
    (BTree.node a l r).tag (Fin.cons (combine b Sl Sr) V) =
      .node (a, Fin.cons b (fun i => V i []))
        (l.tag (Fin.cons Sl (shiftL V))) (r.tag (Fin.cons Sr (shiftR V))) := by
  simp only [tag]
  congr 1
  · congr 1
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [combine]
  · congr 1
    funext i p
    refine Fin.cases ?_ ?_ i <;> simp [shiftL, combine]
  · congr 1
    funext i p
    refine Fin.cases ?_ ?_ i <;> simp [shiftR, combine]

end BTree

/-! ## MSO on binary trees -/

/-- Set-only MSO formulas over finite binary trees with alphabet `Fin σ` and `n` free set variables. -/
inductive TreeFormula (σ : ℕ) : ℕ → Type where
  /-- Set inclusion `X ⊆ Y`. -/
  | sub {n : ℕ} (X Y : Fin n) : TreeFormula σ n
  /-- Every node in `X` has label `a`. -/
  | lab {n : ℕ} (a : Fin σ) (X : Fin n) : TreeFormula σ n
  /-- Every node in `X` has a label satisfying predicate `P`. -/
  | labPred {n : ℕ} (P : Fin σ → Bool) (X : Fin n) : TreeFormula σ n
  /-- `X` is a singleton set `{p}`. -/
  | isSingleton {n : ℕ} (X : Fin n) : TreeFormula σ n
  /-- `X = {p}` and `Y = {p ++ [false]}` (`Y` is the left child of `X`). -/
  | leftChild {n : ℕ} (X Y : Fin n) : TreeFormula σ n
  /-- `X = {p}` and `Y = {p ++ [true]}` (`Y` is the right child of `X`). -/
  | rightChild {n : ℕ} (X Y : Fin n) : TreeFormula σ n
  /-- Falsehood `⊥`. -/
  | bot {n : ℕ} : TreeFormula σ n
  /-- Negation `¬ φ`. -/
  | neg {n : ℕ} (φ : TreeFormula σ n) : TreeFormula σ n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : TreeFormula σ n) : TreeFormula σ n
  /-- Existential set quantification `∃ X, φ`. -/
  | ex {n : ℕ} (φ : TreeFormula σ (n + 1)) : TreeFormula σ n

namespace TreeFormula

variable {σ n : ℕ}

/-- Truth `⊤`. -/
def top : TreeFormula σ n := .neg .bot

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : TreeFormula σ n) : TreeFormula σ n :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Implication `φ → ψ`. -/
def imp (φ ψ : TreeFormula σ n) : TreeFormula σ n :=
  or (.neg φ) ψ

/-- Universal set quantification `∀ X, φ`. -/
def all (φ : TreeFormula σ (n + 1)) : TreeFormula σ n :=
  .neg (.ex (.neg φ))

/-- Disjunction over a list of formulas. -/
def bigOr : List (TreeFormula σ n) → TreeFormula σ n
  | [] => .bot
  | φ :: fs => or φ (bigOr fs)

/-- Conjunction over a list of formulas. -/
def bigAnd : List (TreeFormula σ n) → TreeFormula σ n
  | [] => top
  | φ :: fs => .and φ (bigAnd fs)

/-- Satisfaction of a `TreeFormula` on `t : BTree (Fin σ)` under set assignment
`V : Fin n → Pos → Bool`. Positions outside `t` are ignored. -/
def Sat {σ : ℕ} (t : BTree (Fin σ)) : {n : ℕ} → (Fin n → Pos → Bool) → TreeFormula σ n → Prop
  | _, V, .sub X Y =>
      ∀ p, t.ValidPos p → V X p = true → V Y p = true
  | _, V, .lab a X =>
      ∀ p, t.ValidPos p → V X p = true → t.labelAt? p = some a
  | _, V, .labPred P X =>
      ∀ p, t.ValidPos p → V X p = true → ∃ a, t.labelAt? p = some a ∧ P a = true
  | _, V, .isSingleton X =>
      ∃ p, t.ValidPos p ∧ ∀ q, t.ValidPos q → (V X q = true ↔ q = p)
  | _, V, .leftChild X Y =>
      ∃ p, t.ValidPos p ∧ t.ValidPos (p ++ [false]) ∧
        (∀ q, t.ValidPos q → (V X q = true ↔ q = p)) ∧
        (∀ q, t.ValidPos q → (V Y q = true ↔ q = p ++ [false]))
  | _, V, .rightChild X Y =>
      ∃ p, t.ValidPos p ∧ t.ValidPos (p ++ [true]) ∧
        (∀ q, t.ValidPos q → (V X q = true ↔ q = p)) ∧
        (∀ q, t.ValidPos q → (V Y q = true ↔ q = p ++ [true]))
  | _, _, .bot => False
  | _, V, .neg φ => ¬ Sat t V φ
  | _, V, .and φ ψ => Sat t V φ ∧ Sat t V ψ
  | _, V, .ex φ => ∃ S : Pos → Bool, Sat t (Fin.cons S V) φ

/-- Explicit computable state count of the deterministic bottom-up tree automaton compiled from
a `TreeFormula`. -/
def stateCount {σ : ℕ} : {n : ℕ} → TreeFormula σ n → ℕ
  | _, .sub _ _ => 2
  | _, .lab _ _ => 2
  | _, .labPred _ _ => 2
  | _, .isSingleton _ => 3
  | _, .leftChild _ _ => 4
  | _, .rightChild _ _ => 4
  | _, .bot => 1
  | _, .neg φ => φ.stateCount
  | _, .and φ ψ => φ.stateCount * ψ.stateCount
  | _, .ex φ => 2 ^ φ.stateCount

@[simp] theorem sat_top (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    (top : TreeFormula σ n).Sat t V ↔ True := by
  simp [top, Sat]

@[simp] theorem sat_or (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (φ ψ : TreeFormula σ n) :
    (or φ ψ).Sat t V ↔ φ.Sat t V ∨ ψ.Sat t V := by
  simp only [or, Sat]; tauto

@[simp] theorem sat_imp (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (φ ψ : TreeFormula σ n) :
    (imp φ ψ).Sat t V ↔ (φ.Sat t V → ψ.Sat t V) := by
  simp only [imp, sat_or, Sat]; tauto

@[simp] theorem sat_all (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (φ : TreeFormula σ (n + 1)) :
    (all φ).Sat t V ↔ ∀ S : Pos → Bool, φ.Sat t (Fin.cons S V) := by
  simp [all, Sat]

@[simp] theorem sat_bigOr (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (fs : List (TreeFormula σ n)) :
    (bigOr fs).Sat t V ↔ ∃ φ ∈ fs, φ.Sat t V := by
  induction fs with
  | nil => simp [bigOr, Sat]
  | cons φ fs ih => simp [bigOr, ih]

@[simp] theorem sat_bigAnd (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (fs : List (TreeFormula σ n)) :
    (bigAnd fs).Sat t V ↔ ∀ φ ∈ fs, φ.Sat t V := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih => simp [bigAnd, Sat, ih]

end TreeFormula

/-! ## Bit packing and finite disjunction helpers -/

/-- Pack a boolean predicate on `Fin Q` into a natural number `< 2 ^ Q`. -/
def packBits : {Q : ℕ} → (Fin Q → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, P => (if P 0 then 1 else 0) + 2 * packBits (fun i => P i.succ)

theorem packBits_lt : {Q : ℕ} → (P : Fin Q → Bool) → packBits P < 2 ^ Q
  | 0, _ => by simp [packBits]
  | Q + 1, P => by
    have ih := packBits_lt (fun i : Fin Q => P i.succ)
    simp only [packBits, Nat.pow_succ]
    cases P 0 <;> simp <;> omega

theorem testBit_packBits : {Q : ℕ} → (P : Fin Q → Bool) → (q : Fin Q) →
    (packBits P).testBit q.1 = P q
  | 0, _, q => Fin.elim0 q
  | Q + 1, P, q => by
    refine Fin.cases ?_ ?_ q
    · simp only [Fin.val_zero, packBits]
      rw [Nat.testBit_zero]
      cases P 0 <;> simp
    · intro i
      simp only [Fin.val_succ, packBits]
      rw [Nat.testBit_succ]
      have hdiv : ((if P 0 then 1 else 0) + 2 * packBits (fun j : Fin Q => P j.succ)) / 2 =
          packBits (fun j : Fin Q => P j.succ) := by
        cases P 0 <;> simp; omega
      rw [hdiv]
      exact testBit_packBits (fun j : Fin Q => P j.succ) i

/-- Decode a bitmask `< 2 ^ n` into a boolean vector `Fin n → Bool`. -/
def decodeBits (n : ℕ) (v : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => v.1.testBit i.1

/-- Encode a boolean vector `Fin n → Bool` into a bitmask `Fin (2 ^ n)`. -/
def encodeBits (n : ℕ) (b : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨packBits b, packBits_lt b⟩

@[simp] theorem decodeBits_encodeBits (n : ℕ) (b : Fin n → Bool) :
    decodeBits n (encodeBits n b) = b := by
  funext i
  exact testBit_packBits b i

/-- Computable existential check over `Fin Q`. -/
def anyFin : {Q : ℕ} → (Fin Q → Bool) → Bool
  | 0, _ => false
  | _ + 1, P => P 0 || anyFin (fun i => P i.succ)

theorem anyFin_eq_true : {Q : ℕ} → {P : Fin Q → Bool} →
    anyFin P = true ↔ ∃ q : Fin Q, P q = true
  | 0, _ => by simp [anyFin]
  | Q + 1, P => by
    simp only [anyFin, Bool.or_eq_true, anyFin_eq_true]
    constructor
    · rintro (h | ⟨q, hq⟩)
      · exact ⟨0, h⟩
      · exact ⟨q.succ, hq⟩
    · rintro ⟨q, hq⟩
      exact Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) q hq

/-! ## Deterministic bottom-up tree automata -/

/-- A deterministic bottom-up tree automaton over binary trees with node labels in `α`. -/
structure DTA (α : Type*) where
  /-- Number of states. -/
  numStates : ℕ
  /-- State assigned to the empty tree. -/
  init : Fin numStates
  /-- Transition function at a node given its label and left/right child states. -/
  delta : α → Fin numStates → Fin numStates → Fin numStates
  /-- Acceptance predicate on states. -/
  accept : Fin numStates → Bool

namespace DTA

variable {α : Type*}

/-- Run a DTA bottom-up on a binary tree. -/
def run (A : DTA α) : BTree α → Fin A.numStates
  | .empty => A.init
  | .node a l r => A.delta a (A.run l) (A.run r)

/-- Whether `A` accepts tree `t`. -/
def accepts (A : DTA α) (t : BTree α) : Bool :=
  A.accept (A.run t)

/-- Constant false automaton (`1` state). -/
def bot (α : Type*) : DTA α where
  numStates := 1
  init := ⟨0, by omega⟩
  delta _ _ _ := ⟨0, by omega⟩
  accept _ := false

theorem accepts_bot (t : BTree α) : (bot α).accepts t = false := rfl

/-- Complement automaton (same state count). -/
def neg (A : DTA α) : DTA α where
  numStates := A.numStates
  init := A.init
  delta := A.delta
  accept q := !A.accept q

theorem run_neg (A : DTA α) (t : BTree α) : A.neg.run t = A.run t := by
  induction t with
  | empty => rfl
  | node a l r ihl ihr =>
    change A.delta a (A.neg.run l) (A.neg.run r) = A.delta a (A.run l) (A.run r)
    rw [ihl, ihr]

theorem accepts_neg (A : DTA α) (t : BTree α) : A.neg.accepts t = !A.accepts t := by
  change (!A.accept (A.neg.run t)) = (!A.accept (A.run t))
  rw [run_neg]

/-- Pair two `Fin` indices into `Fin (a * b)`. -/
def pairFin {a b : ℕ} (x : Fin a) (y : Fin b) : Fin (a * b) :=
  ⟨x.1 * b + y.1, by
    have hx : x.1 + 1 ≤ a := x.2
    have h1 : x.1 * b + y.1 < x.1 * b + b := Nat.add_lt_add_left y.2 _
    have h2 : x.1 * b + b = (x.1 + 1) * b := (Nat.succ_mul x.1 b).symm
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right b hx)⟩

/-- First projection from `Fin (a * b)` when `0 < b`. -/
def fstFin {a b : ℕ} (_hb : 0 < b) (p : Fin (a * b)) : Fin a :=
  ⟨p.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm a b))⟩

/-- Second projection from `Fin (a * b)` when `0 < b`. -/
def sndFin {a b : ℕ} (hb : 0 < b) (p : Fin (a * b)) : Fin b :=
  ⟨p.1 % b, Nat.mod_lt p.1 hb⟩

theorem fstFin_pairFin {a b : ℕ} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    fstFin hb (pairFin x y) = x := by
  ext
  simp only [fstFin, pairFin]
  rw [Nat.mul_comm x.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt y.2, Nat.add_zero]

theorem sndFin_pairFin {a b : ℕ} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    sndFin hb (pairFin x y) = y := by
  ext
  simp only [sndFin, pairFin]
  rw [Nat.mul_comm x.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]

/-- Product (intersection) automaton (`A.numStates * B.numStates` states). -/
def and (A B : DTA α) : DTA α where
  numStates := A.numStates * B.numStates
  init := pairFin A.init B.init
  delta a ql qr :=
    pairFin
      (A.delta a (fstFin B.init.pos ql) (fstFin B.init.pos qr))
      (B.delta a (sndFin B.init.pos ql) (sndFin B.init.pos qr))
  accept q := A.accept (fstFin B.init.pos q) && B.accept (sndFin B.init.pos q)

theorem run_and (A B : DTA α) (t : BTree α) :
    (A.and B).run t = pairFin (A.run t) (B.run t) := by
  induction t with
  | empty => rfl
  | node a l r ihl ihr =>
    change pairFin
      (A.delta a (fstFin B.init.pos ((A.and B).run l)) (fstFin B.init.pos ((A.and B).run r)))
      (B.delta a (sndFin B.init.pos ((A.and B).run l)) (sndFin B.init.pos ((A.and B).run r))) =
      pairFin (A.delta a (A.run l) (A.run r)) (B.delta a (B.run l) (B.run r))
    rw [ihl, ihr, fstFin_pairFin, fstFin_pairFin, sndFin_pairFin, sndFin_pairFin]

theorem accepts_and (A B : DTA α) (t : BTree α) :
    (A.and B).accepts t = (A.accepts t && B.accepts t) := by
  change (A.accept (fstFin B.init.pos ((A.and B).run t)) &&
      B.accept (sndFin B.init.pos ((A.and B).run t))) = (A.accepts t && B.accepts t)
  rw [run_and, fstFin_pairFin, sndFin_pairFin]
  rfl

/-- Projection automaton via the subset construction (`2 ^ A.numStates` states): eliminates variable
`0` from `Fin (n + 1) → Bool`. -/
def project {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool))) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 2 ^ A.numStates
  init := ⟨packBits (fun q => decide (q = A.init)), packBits_lt _⟩
  delta sym Sl Sr :=
    let a := sym.1
    let bits := sym.2
    ⟨packBits fun q =>
      anyFin fun ql => anyFin fun qr =>
        (Sl.1.testBit ql.1 && Sr.1.testBit qr.1) &&
          (decide (A.delta (a, Fin.cons false bits) ql qr = q) ||
           decide (A.delta (a, Fin.cons true bits) ql qr = q)),
      packBits_lt _⟩
  accept S := anyFin fun q => S.1.testBit q.1 && A.accept q

/-- Subset construction invariant: bit `q` of `(A.project).run (t.tag V)` is set iff some choice of
variable `0` drives `A` to state `q`. -/
theorem testBit_run_project {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) (q : Fin A.numStates) :
    (A.project.run (t.tag V)).1.testBit q.1 = true ↔
      ∃ S : Pos → Bool, A.run (t.tag (Fin.cons S V)) = q := by
  induction t generalizing V q with
  | empty =>
    simp only [BTree.tag, run, project, testBit_packBits, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun _ => false, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | node a l r ihl ihr =>
    have hstep : (A.project.run ((BTree.node a l r).tag V)).1.testBit q.1 = true ↔
        ∃ ql qr, ((A.project.run (l.tag (BTree.shiftL V))).1.testBit ql.1 = true ∧
          (A.project.run (r.tag (BTree.shiftR V))).1.testBit qr.1 = true) ∧
          (A.delta (a, Fin.cons false (fun i => V i [])) ql qr = q ∨
           A.delta (a, Fin.cons true (fun i => V i [])) ql qr = q) := by
      change (packBits fun q' =>
        anyFin fun ql => anyFin fun qr =>
          ((A.project.run (l.tag (BTree.shiftL V))).1.testBit ql.1 &&
           (A.project.run (r.tag (BTree.shiftR V))).1.testBit qr.1) &&
            (decide (A.delta (a, Fin.cons false (fun i => V i [])) ql qr = q') ||
             decide (A.delta (a, Fin.cons true (fun i => V i [])) ql qr = q'))).testBit q.1 = true ↔ _
      simp only [testBit_packBits, anyFin_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
    rw [hstep]
    constructor
    · rintro ⟨ql, qr, ⟨hql, hqr⟩, htr⟩
      obtain ⟨Sl, hSl⟩ := (ihl (BTree.shiftL V) ql).mp hql
      obtain ⟨Sr, hSr⟩ := (ihr (BTree.shiftR V) qr).mp hqr
      rcases htr with htr | htr
      · refine ⟨BTree.combine false Sl Sr, ?_⟩
        simp only [BTree.tag_cons_combine, run, hSl, hSr, htr]
      · refine ⟨BTree.combine true Sl Sr, ?_⟩
        simp only [BTree.tag_cons_combine, run, hSl, hSr, htr]
    · rintro ⟨S, hS⟩
      have hS' : (BTree.node a l r).tag (Fin.cons S V) =
          .node (a, Fin.cons (S []) (fun i => V i []))
            (l.tag (Fin.cons (fun p => S (false :: p)) (BTree.shiftL V)))
            (r.tag (Fin.cons (fun p => S (true :: p)) (BTree.shiftR V))) := by
        have hcomb : S = BTree.combine (S []) (fun p => S (false :: p)) (fun p => S (true :: p)) := by
          funext p; cases p with
          | nil => rfl
          | cons b p => cases b <;> rfl
        conv_lhs => rw [hcomb]
        exact BTree.tag_cons_combine a l r (S []) _ _ V
      rw [hS'] at hS
      simp only [run] at hS
      refine ⟨A.run (l.tag (Fin.cons (fun p => S (false :: p)) (BTree.shiftL V))),
              A.run (r.tag (Fin.cons (fun p => S (true :: p)) (BTree.shiftR V))),
              ⟨(ihl (BTree.shiftL V) _).mpr ⟨_, rfl⟩, (ihr (BTree.shiftR V) _).mpr ⟨_, rfl⟩⟩, ?_⟩
      cases hb : S []
      · exact Or.inl (hb ▸ hS)
      · exact Or.inr (hb ▸ hS)

theorem accepts_project {σ n : ℕ} (A : DTA (Fin σ × (Fin (n + 1) → Bool)))
    (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    A.project.accepts (t.tag V) = true ↔
      ∃ S : Pos → Bool, A.accepts (t.tag (Fin.cons S V)) = true := by
  simp only [accepts, project, anyFin_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨S, rfl⟩ := (testBit_run_project A t V q).mp hq
    exact ⟨S, hacc⟩
  · rintro ⟨S, hacc⟩
    exact ⟨A.run (t.tag (Fin.cons S V)), (testBit_run_project A t V _).mpr ⟨S, rfl⟩, hacc⟩

/-! ### Atomic automata -/

/-- Automaton for `sub X Y` (`∀ p ∈ t, X p → Y p`), with `2` states. -/
def sub (σ n : ℕ) (X Y : Fin n) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 2
  init := ⟨0, by omega⟩
  delta sym ql qr :=
    if ql.1 == 0 && qr.1 == 0 && (!sym.2 X || sym.2 Y) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  accept q := q.1 == 0

theorem accepts_sub {σ n : ℕ} (X Y : Fin n) (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    (sub σ n X Y).accepts (t.tag V) = true ↔ ∀ p, t.ValidPos p → V X p = true → V Y p = true := by
  induction t generalizing V with
  | empty => simp [accepts, run, sub, BTree.tag]
  | node a l r ihl ihr =>
    set ql := (sub σ n X Y).run (l.tag (BTree.shiftL V))
    set qr := (sub σ n X Y).run (r.tag (BTree.shiftR V))
    have hacc : (sub σ n X Y).accepts ((BTree.node a l r).tag V) = true ↔
        ql.1 = 0 ∧ qr.1 = 0 ∧ (V X [] = true → V Y [] = true) := by
      change (if (ql.1 == 0 && qr.1 == 0 && (!V X [] || V Y [])) = true then (⟨0, by omega⟩ : Fin 2)
        else ⟨1, by omega⟩).1 == 0 ↔ _
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        simp [hc.1.1, hc.1.2]
        rcases hc.2 with hf | ht
        · intro h; simp [hf] at h
        · intro _; exact ht
      · simp only [false_iff, not_and]
        intro hql hqr hxy
        apply hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨⟨hql, hqr⟩, ?_⟩
        cases hx : V X []
        · exact Or.inl rfl
        · exact Or.inr (hxy hx)
    have hl : ql.1 = 0 ↔ ∀ p, l.ValidPos p → V X (false :: p) = true → V Y (false :: p) = true := by
      have := ihl (BTree.shiftL V)
      change (ql.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftL] using this
    have hr : qr.1 = 0 ↔ ∀ p, r.ValidPos p → V X (true :: p) = true → V Y (true :: p) = true := by
      have := ihr (BTree.shiftR V)
      change (qr.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftR] using this
    rw [hacc, hl, hr]
    constructor
    · rintro ⟨hl', hr', hroot⟩ p hp hx
      cases p with
      | nil => exact hroot hx
      | cons b p =>
        cases b
        · exact hl' p ((BTree.validPos_node_false ..).mp hp) hx
        · exact hr' p ((BTree.validPos_node_true ..).mp hp) hx
    · intro h
      exact ⟨fun p hp => h (false :: p) ((BTree.validPos_node_false ..).mpr hp),
        fun p hp => h (true :: p) ((BTree.validPos_node_true ..).mpr hp),
        h [] (BTree.validPos_node_nil a l r)⟩

/-- Automaton for `lab c X` (`∀ p ∈ t, X p → label(p) = c`), with `2` states. -/
def lab (σ n : ℕ) (c : Fin σ) (X : Fin n) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 2
  init := ⟨0, by omega⟩
  delta sym ql qr :=
    if ql.1 == 0 && qr.1 == 0 && (!sym.2 X || (sym.1 == c)) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  accept q := q.1 == 0

theorem accepts_lab {σ n : ℕ} (c : Fin σ) (X : Fin n) (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    (lab σ n c X).accepts (t.tag V) = true ↔
      ∀ p, t.ValidPos p → V X p = true → t.labelAt? p = some c := by
  induction t generalizing V with
  | empty => simp [accepts, run, lab, BTree.tag]
  | node a l r ihl ihr =>
    set ql := (lab σ n c X).run (l.tag (BTree.shiftL V))
    set qr := (lab σ n c X).run (r.tag (BTree.shiftR V))
    have hacc : (lab σ n c X).accepts ((BTree.node a l r).tag V) = true ↔
        ql.1 = 0 ∧ qr.1 = 0 ∧ (V X [] = true → a = c) := by
      change (if (ql.1 == 0 && qr.1 == 0 && (!V X [] || (a == c))) = true then (⟨0, by omega⟩ : Fin 2)
        else ⟨1, by omega⟩).1 == 0 ↔ _
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        simp [hc.1.1, hc.1.2]
        rcases hc.2 with hf | ht
        · intro h; simp [hf] at h
        · intro _; exact ht
      · simp only [false_iff, not_and]
        intro hql hqr hxy
        apply hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨⟨hql, hqr⟩, ?_⟩
        cases hx : V X []
        · exact Or.inl rfl
        · exact Or.inr (hxy hx)
    have hl : ql.1 = 0 ↔ ∀ p, l.ValidPos p → V X (false :: p) = true → l.labelAt? p = some c := by
      have := ihl (BTree.shiftL V)
      change (ql.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftL] using this
    have hr : qr.1 = 0 ↔ ∀ p, r.ValidPos p → V X (true :: p) = true → r.labelAt? p = some c := by
      have := ihr (BTree.shiftR V)
      change (qr.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftR] using this
    rw [hacc, hl, hr]
    constructor
    · rintro ⟨hl', hr', hroot⟩ p hp hx
      cases p with
      | nil => simp [BTree.labelAt?, hroot hx]
      | cons b p =>
        cases b
        · exact hl' p ((BTree.validPos_node_false ..).mp hp) hx
        · exact hr' p ((BTree.validPos_node_true ..).mp hp) hx
    · intro h
      refine ⟨fun p hp => h (false :: p) ((BTree.validPos_node_false ..).mpr hp),
        fun p hp => h (true :: p) ((BTree.validPos_node_true ..).mpr hp), fun hx => ?_⟩
      have := h [] (BTree.validPos_node_nil a l r) hx
      simpa [BTree.labelAt?] using this

/-- Automaton for `labPred P X` (`∀ p ∈ t, X p → P (label p) = true`), with `2` states. -/
def labPred (σ n : ℕ) (P : Fin σ → Bool) (X : Fin n) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 2
  init := ⟨0, by omega⟩
  delta sym ql qr :=
    if ql.1 == 0 && qr.1 == 0 && (!sym.2 X || P sym.1) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  accept q := q.1 == 0

theorem accepts_labPred {σ n : ℕ} (P : Fin σ → Bool) (X : Fin n) (t : BTree (Fin σ))
    (V : Fin n → Pos → Bool) :
    (labPred σ n P X).accepts (t.tag V) = true ↔
      ∀ p, t.ValidPos p → V X p = true → ∃ a, t.labelAt? p = some a ∧ P a = true := by
  induction t generalizing V with
  | empty => simp [accepts, run, labPred, BTree.tag]
  | node a l r ihl ihr =>
    set ql := (labPred σ n P X).run (l.tag (BTree.shiftL V))
    set qr := (labPred σ n P X).run (r.tag (BTree.shiftR V))
    have hacc : (labPred σ n P X).accepts ((BTree.node a l r).tag V) = true ↔
        ql.1 = 0 ∧ qr.1 = 0 ∧ (V X [] = true → P a = true) := by
      change (if (ql.1 == 0 && qr.1 == 0 && (!V X [] || P a)) = true then (⟨0, by omega⟩ : Fin 2)
        else ⟨1, by omega⟩).1 == 0 ↔ _
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        simp [hc.1.1, hc.1.2]
        rcases hc.2 with hf | ht
        · intro h; simp [hf] at h
        · intro _; exact ht
      · simp only [false_iff, not_and]
        intro hql hqr hxy
        apply hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨⟨hql, hqr⟩, ?_⟩
        cases hx : V X []
        · exact Or.inl rfl
        · exact Or.inr (hxy hx)
    have hl : ql.1 = 0 ↔
        ∀ p, l.ValidPos p → V X (false :: p) = true → ∃ b, l.labelAt? p = some b ∧ P b = true := by
      have := ihl (BTree.shiftL V)
      change (ql.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftL] using this
    have hr : qr.1 = 0 ↔
        ∀ p, r.ValidPos p → V X (true :: p) = true → ∃ b, r.labelAt? p = some b ∧ P b = true := by
      have := ihr (BTree.shiftR V)
      change (qr.1 == 0) = true ↔ _ at this
      simpa only [beq_iff_eq, BTree.shiftR] using this
    rw [hacc, hl, hr]
    constructor
    · rintro ⟨hl', hr', hroot⟩ p hp hx
      cases p with
      | nil => exact ⟨a, rfl, hroot hx⟩
      | cons b p =>
        cases b
        · exact hl' p ((BTree.validPos_node_false ..).mp hp) hx
        · exact hr' p ((BTree.validPos_node_true ..).mp hp) hx
    · intro h
      refine ⟨fun p hp => h (false :: p) ((BTree.validPos_node_false ..).mpr hp),
        fun p hp => h (true :: p) ((BTree.validPos_node_true ..).mpr hp), fun hx => ?_⟩
      obtain ⟨b, hb, hPb⟩ := h [] (BTree.validPos_node_nil a l r) hx
      simp only [BTree.labelAt?, Option.some.injEq] at hb
      exact hb ▸ hPb

/-- Automaton for `isSingleton X`, with `3` states: `0` = empty, `1` = singleton, `2` = size ≥ 2. -/
def isSingleton (σ n : ℕ) (X : Fin n) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 3
  init := ⟨0, by omega⟩
  delta sym ql qr :=
    let s := (if sym.2 X then 1 else 0) + ql.1 + qr.1
    ⟨min s 2, by omega⟩
  accept q := q.1 == 1

/-- Invariant for `isSingleton`: state `0` iff `X` is empty in `t`, state `1` iff `X` is a singleton
in `t`. -/
theorem run_isSingleton_spec {σ n : ℕ} (X : Fin n) (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    (((isSingleton σ n X).run (t.tag V)).1 = 0 ↔ ∀ p, t.ValidPos p → V X p = false) ∧
    (((isSingleton σ n X).run (t.tag V)).1 = 1 ↔
      ∃ p, t.ValidPos p ∧ ∀ q, t.ValidPos q → (V X q = true ↔ q = p)) := by
  induction t generalizing V with
  | empty =>
    simp [run, isSingleton, BTree.tag]
  | node a l r ihl ihr =>
    obtain ⟨hl0, hl1⟩ := ihl (BTree.shiftL V)
    obtain ⟨hr0, hr1⟩ := ihr (BTree.shiftR V)
    simp only [BTree.shiftL, BTree.shiftR] at hl0 hl1 hr0 hr1
    set ql := ((isSingleton σ n X).run (l.tag (BTree.shiftL V))).1
    set qr := ((isSingleton σ n X).run (r.tag (BTree.shiftR V))).1
    have hval : ((isSingleton σ n X).run ((BTree.node a l r).tag V)).1 =
        min ((if V X [] then 1 else 0) + ql + qr) 2 := rfl
    constructor
    · rw [hval]
      constructor
      · intro h0 p hp
        have hsum : (if V X [] then 1 else 0) + ql + qr = 0 := by omega
        have hnil : V X [] = false := by cases h : V X [] <;> simp_all
        have hql0 : ql = 0 := by omega
        have hqr0 : qr = 0 := by omega
        cases p with
        | nil => exact hnil
        | cons b p =>
          cases b
          · exact hl0.mp hql0 p ((BTree.validPos_node_false ..).mp hp)
          · exact hr0.mp hqr0 p ((BTree.validPos_node_true ..).mp hp)
      · intro h
        have hnil : V X [] = false := h [] (BTree.validPos_node_nil a l r)
        have hql0 : ql = 0 := hl0.mpr fun p hp => h (false :: p) ((BTree.validPos_node_false ..).mpr hp)
        have hqr0 : qr = 0 := hr0.mpr fun p hp => h (true :: p) ((BTree.validPos_node_true ..).mpr hp)
        simp [hnil, hql0, hqr0]
    · rw [hval]
      constructor
      · intro h1
        have hsum : (if V X [] then 1 else 0) + ql + qr = 1 := by omega
        cases hnil : V X []
        · simp only [hnil, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsum
          rcases (show (ql = 1 ∧ qr = 0) ∨ (ql = 0 ∧ qr = 1) by omega) with ⟨hql1, hqr0⟩ | ⟨hql0, hqr1⟩
          · obtain ⟨p, hp, huniq⟩ := hl1.mp hql1
            refine ⟨false :: p, (BTree.validPos_node_false ..).mpr hp, fun q hq => ?_⟩
            cases q with
            | nil => simp [hnil]
            | cons b q =>
              cases b
              · simpa using huniq q ((BTree.validPos_node_false ..).mp hq)
              · simp [hr0.mp hqr0 q ((BTree.validPos_node_true ..).mp hq)]
          · obtain ⟨p, hp, huniq⟩ := hr1.mp hqr1
            refine ⟨true :: p, (BTree.validPos_node_true ..).mpr hp, fun q hq => ?_⟩
            cases q with
            | nil => simp [hnil]
            | cons b q =>
              cases b
              · simp [hl0.mp hql0 q ((BTree.validPos_node_false ..).mp hq)]
              · simpa using huniq q ((BTree.validPos_node_true ..).mp hq)
        · simp only [hnil, ↓reduceIte] at hsum
          have hql0 : ql = 0 := by omega
          have hqr0 : qr = 0 := by omega
          refine ⟨[], BTree.validPos_node_nil a l r, fun q hq => ?_⟩
          cases q with
          | nil => simp [hnil]
          | cons b q =>
            cases b
            · simp [hl0.mp hql0 q ((BTree.validPos_node_false ..).mp hq)]
            · simp [hr0.mp hqr0 q ((BTree.validPos_node_true ..).mp hq)]
      · rintro ⟨p, hp, huniq⟩
        cases p with
        | nil =>
          have hnil : V X [] = true := (huniq [] (BTree.validPos_node_nil a l r)).mpr rfl
          have hql0 : ql = 0 := hl0.mpr fun q hq => by
            cases h : V X (false :: q)
            · rfl
            · exact absurd ((huniq (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp)
          have hqr0 : qr = 0 := hr0.mpr fun q hq => by
            cases h : V X (true :: q)
            · rfl
            · exact absurd ((huniq (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp)
          simp [hnil, hql0, hqr0]
        | cons b p =>
          have hnil : V X [] = false := by
            cases h : V X []
            · rfl
            · exact absurd ((huniq [] (BTree.validPos_node_nil a l r)).mp h) (by simp)
          cases b
          · have hql1 : ql = 1 := hl1.mpr ⟨p, (BTree.validPos_node_false ..).mp hp, fun q hq => by
              simpa using huniq (false :: q) ((BTree.validPos_node_false ..).mpr hq)⟩
            have hqr0 : qr = 0 := hr0.mpr fun q hq => by
              cases h : V X (true :: q)
              · rfl
              · exact absurd ((huniq (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp)
            simp [hnil, hql1, hqr0]
          · have hql0 : ql = 0 := hl0.mpr fun q hq => by
              cases h : V X (false :: q)
              · rfl
              · exact absurd ((huniq (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp)
            have hqr1 : qr = 1 := hr1.mpr ⟨p, (BTree.validPos_node_true ..).mp hp, fun q hq => by
              simpa using huniq (true :: q) ((BTree.validPos_node_true ..).mpr hq)⟩
            simp [hnil, hql0, hqr1]

theorem accepts_isSingleton {σ n : ℕ} (X : Fin n) (t : BTree (Fin σ)) (V : Fin n → Pos → Bool) :
    (isSingleton σ n X).accepts (t.tag V) = true ↔
      ∃ p, t.ValidPos p ∧ ∀ q, t.ValidPos q → (V X q = true ↔ q = p) := by
  simp only [accepts, isSingleton, beq_iff_eq]
  exact (run_isSingleton_spec X t V).2

/-- Transition helper for `childRel`. -/
def childStep (dir bx by_ : Bool) (ql qr : ℕ) : ℕ :=
  match bx, by_ with
  | false, false =>
    if ql == 0 && qr == 0 then 0
    else if (ql == 2 && qr == 0) || (ql == 0 && qr == 2) then 2
    else 3
  | false, true =>
    if ql == 0 && qr == 0 then 1 else 3
  | true, false =>
    if (!dir && ql == 1 && qr == 0) || (dir && ql == 0 && qr == 1) then 2
    else 3
  | true, true => 3

theorem childStep_lt (dir bx by_ : Bool) (ql qr : ℕ) : childStep dir bx by_ ql qr < 4 := by
  unfold childStep
  cases bx <;> cases by_ <;> dsimp only <;> (repeat split_ifs) <;> omega

/-- Automaton for child relation `X = {p} ∧ Y = {p ++ [dir]}` (`4` states):
`0` = both empty, `1` = `X` empty and `Y = {[]}`, `2` = matched pair, `3` = invalid. -/
def childRel (σ n : ℕ) (dir : Bool) (X Y : Fin n) : DTA (Fin σ × (Fin n → Bool)) where
  numStates := 4
  init := ⟨0, by omega⟩
  delta sym ql qr := ⟨childStep dir (sym.2 X) (sym.2 Y) ql.1 qr.1, childStep_lt ..⟩
  accept q := q.1 == 2

private theorem childStep_eq_zero (dir bx by_ : Bool) (ql qr : ℕ) :
    childStep dir bx by_ ql qr = 0 ↔ bx = false ∧ by_ = false ∧ ql = 0 ∧ qr = 0 := by
  unfold childStep
  cases bx <;> cases by_ <;> dsimp only
  · split_ifs with h1 h2
    · simp_all
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; simp [h1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; simp [h1]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

private theorem childStep_eq_one (dir bx by_ : Bool) (ql qr : ℕ) :
    childStep dir bx by_ ql qr = 1 ↔ bx = false ∧ by_ = true ∧ ql = 0 ∧ qr = 0 := by
  unfold childStep
  cases bx <;> cases by_ <;> dsimp only
  · split_ifs <;> simp
  · split_ifs with h1
    · simp_all
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; simp [h1]
  · split_ifs <;> simp
  · simp

private theorem childStep_eq_two (dir bx by_ : Bool) (ql qr : ℕ) :
    childStep dir bx by_ ql qr = 2 ↔
      (bx = false ∧ by_ = false ∧ ((ql = 2 ∧ qr = 0) ∨ (ql = 0 ∧ qr = 2))) ∨
      (bx = true ∧ by_ = false ∧ ((dir = false ∧ ql = 1 ∧ qr = 0) ∨ (dir = true ∧ ql = 0 ∧ qr = 1))) := by
  unfold childStep
  cases bx <;> cases by_ <;> cases dir <;> dsimp only
  · split_ifs with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; simp [h1]
    · simp_all
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2; simp [h2]
  · split_ifs with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; simp [h1]
    · simp_all
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2; simp [h2]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs with h1
    · simp_all
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
        Bool.and_eq_true, beq_iff_eq] at h1
      simp [h1]
  · split_ifs with h1
    · simp_all
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at h1
      simp [h1]
  · simp
  · simp

/-- Full 3-state invariant for `childRel`. -/
theorem run_childRel_spec {σ n : ℕ} (dir : Bool) (X Y : Fin n) (t : BTree (Fin σ))
    (V : Fin n → Pos → Bool) :
    (((childRel σ n dir X Y).run (t.tag V)).1 = 0 ↔
      (∀ p, t.ValidPos p → V X p = false) ∧ (∀ p, t.ValidPos p → V Y p = false)) ∧
    (((childRel σ n dir X Y).run (t.tag V)).1 = 1 ↔
      (∀ p, t.ValidPos p → V X p = false) ∧
      t.ValidPos [] ∧ (∀ q, t.ValidPos q → (V Y q = true ↔ q = []))) ∧
    (((childRel σ n dir X Y).run (t.tag V)).1 = 2 ↔
      ∃ p, t.ValidPos p ∧ t.ValidPos (p ++ [dir]) ∧
        (∀ q, t.ValidPos q → (V X q = true ↔ q = p)) ∧
        (∀ q, t.ValidPos q → (V Y q = true ↔ q = p ++ [dir]))) := by
  induction t generalizing V with
  | empty =>
    simp [run, childRel, BTree.tag]
  | node a l r ihl ihr =>
    obtain ⟨hl0, hl1, hl2⟩ := ihl (BTree.shiftL V)
    obtain ⟨hr0, hr1, hr2⟩ := ihr (BTree.shiftR V)
    set ql := ((childRel σ n dir X Y).run (l.tag (BTree.shiftL V))).1
    set qr := ((childRel σ n dir X Y).run (r.tag (BTree.shiftR V))).1
    have hval : ((childRel σ n dir X Y).run ((BTree.node a l r).tag V)).1 =
        childStep dir (V X []) (V Y []) ql qr := rfl
    rw [hval, childStep_eq_zero, childStep_eq_one, childStep_eq_two, hl0, hl1, hl2, hr0, hr1, hr2]
    simp only [BTree.shiftL, BTree.shiftR]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨hx, hy, ⟨hlx, hly⟩, ⟨hrx, hry⟩⟩
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · cases p with
          | nil => exact hx
          | cons b p =>
            cases b
            · exact hlx p ((BTree.validPos_node_false ..).mp hp)
            · exact hrx p ((BTree.validPos_node_true ..).mp hp)
        · cases p with
          | nil => exact hy
          | cons b p =>
            cases b
            · exact hly p ((BTree.validPos_node_false ..).mp hp)
            · exact hry p ((BTree.validPos_node_true ..).mp hp)
      · rintro ⟨hxall, hyall⟩
        exact ⟨hxall [] (BTree.validPos_node_nil a l r), hyall [] (BTree.validPos_node_nil a l r),
          ⟨fun p hp => hxall (false :: p) ((BTree.validPos_node_false ..).mpr hp),
           fun p hp => hyall (false :: p) ((BTree.validPos_node_false ..).mpr hp)⟩,
          ⟨fun p hp => hxall (true :: p) ((BTree.validPos_node_true ..).mpr hp),
           fun p hp => hyall (true :: p) ((BTree.validPos_node_true ..).mpr hp)⟩⟩
    · constructor
      · rintro ⟨hx, hy, ⟨hlx, hly⟩, ⟨hrx, hry⟩⟩
        refine ⟨fun p hp => ?_, BTree.validPos_node_nil a l r, fun q hq => ?_⟩
        · cases p with
          | nil => exact hx
          | cons b p =>
            cases b
            · exact hlx p ((BTree.validPos_node_false ..).mp hp)
            · exact hrx p ((BTree.validPos_node_true ..).mp hp)
        · cases q with
          | nil => simp [hy]
          | cons b q =>
            cases b
            · simp [hly q ((BTree.validPos_node_false ..).mp hq)]
            · simp [hry q ((BTree.validPos_node_true ..).mp hq)]
      · rintro ⟨hxall, _, hyuniq⟩
        refine ⟨hxall [] (BTree.validPos_node_nil a l r),
          (hyuniq [] (BTree.validPos_node_nil a l r)).mpr rfl,
          ⟨fun p hp => hxall (false :: p) ((BTree.validPos_node_false ..).mpr hp),
           fun p hp => Bool.eq_false_iff.mpr fun h =>
             absurd ((hyuniq (false :: p) ((BTree.validPos_node_false ..).mpr hp)).mp h) (by simp)⟩,
          ⟨fun p hp => hxall (true :: p) ((BTree.validPos_node_true ..).mpr hp),
           fun p hp => Bool.eq_false_iff.mpr fun h =>
             absurd ((hyuniq (true :: p) ((BTree.validPos_node_true ..).mpr hp)).mp h) (by simp)⟩⟩
    · constructor
      · rintro (⟨hx, hy, ⟨⟨p, hp, hpd, hpx, hpy⟩, ⟨hrx, hry⟩⟩ | ⟨⟨hlx, hly⟩, ⟨p, hp, hpd, hpx, hpy⟩⟩⟩ |
                ⟨hx, hy, ⟨rfl, ⟨hlx, hlroot, hly⟩, ⟨hrx, hry⟩⟩ | ⟨rfl, ⟨hlx, hly⟩, ⟨hrx, hrroot, hry⟩⟩⟩)
        · refine ⟨false :: p, (BTree.validPos_node_false ..).mpr hp,
            (BTree.validPos_node_false ..).mpr hpd, fun q hq => ?_, fun q hq => ?_⟩
          · cases q with
            | nil => simp [hx]
            | cons b q =>
              cases b
              · simp [hpx q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hrx q ((BTree.validPos_node_true ..).mp hq)]
          · cases q with
            | nil => simp [hy]
            | cons b q =>
              cases b
              · simp [hpy q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hry q ((BTree.validPos_node_true ..).mp hq)]
        · refine ⟨true :: p, (BTree.validPos_node_true ..).mpr hp,
            (BTree.validPos_node_true ..).mpr hpd, fun q hq => ?_, fun q hq => ?_⟩
          · cases q with
            | nil => simp [hx]
            | cons b q =>
              cases b
              · simp [hlx q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hpx q ((BTree.validPos_node_true ..).mp hq)]
          · cases q with
            | nil => simp [hy]
            | cons b q =>
              cases b
              · simp [hly q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hpy q ((BTree.validPos_node_true ..).mp hq)]
        · refine ⟨[], BTree.validPos_node_nil a l r, (BTree.validPos_node_false ..).mpr hlroot,
            fun q hq => ?_, fun q hq => ?_⟩
          · cases q with
            | nil => simp [hx]
            | cons b q =>
              cases b
              · simp [hlx q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hrx q ((BTree.validPos_node_true ..).mp hq)]
          · cases q with
            | nil => simp [hy]
            | cons b q =>
              cases b
              · simpa using hly q ((BTree.validPos_node_false ..).mp hq)
              · simp [hry q ((BTree.validPos_node_true ..).mp hq)]
        · refine ⟨[], BTree.validPos_node_nil a l r, (BTree.validPos_node_true ..).mpr hrroot,
            fun q hq => ?_, fun q hq => ?_⟩
          · cases q with
            | nil => simp [hx]
            | cons b q =>
              cases b
              · simp [hlx q ((BTree.validPos_node_false ..).mp hq)]
              · simp [hrx q ((BTree.validPos_node_true ..).mp hq)]
          · cases q with
            | nil => simp [hy]
            | cons b q =>
              cases b
              · simp [hly q ((BTree.validPos_node_false ..).mp hq)]
              · simpa using hry q ((BTree.validPos_node_true ..).mp hq)
      · rintro ⟨p, hp, hpd, hpx, hpy⟩
        cases p with
        | nil =>
          right
          refine ⟨(hpx [] (BTree.validPos_node_nil a l r)).mpr rfl,
            Bool.eq_false_iff.mpr fun h => by
              exact absurd ((hpy [] (BTree.validPos_node_nil a l r)).mp h) (by simp), ?_⟩
          cases dir
          · left
            refine ⟨rfl, ⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp),
              (BTree.validPos_node_false ..).mp hpd,
              fun q hq => by simpa using hpy (false :: q) ((BTree.validPos_node_false ..).mpr hq)⟩,
              ⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp),
               fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpy (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp)⟩⟩
          · right
            refine ⟨rfl, ⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp),
               fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpy (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp)⟩,
              ⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp),
               (BTree.validPos_node_true ..).mp hpd,
               fun q hq => by simpa using hpy (true :: q) ((BTree.validPos_node_true ..).mpr hq)⟩⟩
        | cons b p =>
          left
          refine ⟨Bool.eq_false_iff.mpr fun h =>
              absurd ((hpx [] (BTree.validPos_node_nil a l r)).mp h) (by simp),
            Bool.eq_false_iff.mpr fun h =>
              absurd ((hpy [] (BTree.validPos_node_nil a l r)).mp h) (by simp), ?_⟩
          cases b
          · left
            refine ⟨⟨p, (BTree.validPos_node_false ..).mp hp, (BTree.validPos_node_false ..).mp hpd,
              fun q hq => by simpa using hpx (false :: q) ((BTree.validPos_node_false ..).mpr hq),
              fun q hq => by simpa using hpy (false :: q) ((BTree.validPos_node_false ..).mpr hq)⟩,
              ⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp),
               fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpy (true :: q) ((BTree.validPos_node_true ..).mpr hq)).mp h) (by simp)⟩⟩
          · right
            refine ⟨⟨fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpx (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp),
               fun q hq => Bool.eq_false_iff.mpr fun h =>
                absurd ((hpy (false :: q) ((BTree.validPos_node_false ..).mpr hq)).mp h) (by simp)⟩,
              ⟨p, (BTree.validPos_node_true ..).mp hp, (BTree.validPos_node_true ..).mp hpd,
              fun q hq => by simpa using hpx (true :: q) ((BTree.validPos_node_true ..).mpr hq),
              fun q hq => by simpa using hpy (true :: q) ((BTree.validPos_node_true ..).mpr hq)⟩⟩

theorem accepts_childRel {σ n : ℕ} (dir : Bool) (X Y : Fin n) (t : BTree (Fin σ))
    (V : Fin n → Pos → Bool) :
    (childRel σ n dir X Y).accepts (t.tag V) = true ↔
      ∃ p, t.ValidPos p ∧ t.ValidPos (p ++ [dir]) ∧
        (∀ q, t.ValidPos q → (V X q = true ↔ q = p)) ∧
        (∀ q, t.ValidPos q → (V Y q = true ↔ q = p ++ [dir])) := by
  simp only [accepts, childRel, beq_iff_eq]
  exact (run_childRel_spec dir X Y t V).2.2

end DTA

/-! ## Compiling `TreeFormula` to a deterministic bottom-up tree automaton -/

namespace TreeFormula

/-- Compile a `TreeFormula σ n` into an equivalent deterministic bottom-up tree automaton. -/
def toDTA {σ : ℕ} : {n : ℕ} → TreeFormula σ n → DTA (Fin σ × (Fin n → Bool))
  | n, .sub X Y => DTA.sub σ n X Y
  | n, .lab c X => DTA.lab σ n c X
  | n, .labPred P X => DTA.labPred σ n P X
  | n, .isSingleton X => DTA.isSingleton σ n X
  | n, .leftChild X Y => DTA.childRel σ n false X Y
  | n, .rightChild X Y => DTA.childRel σ n true X Y
  | n, .bot => DTA.bot (Fin σ × (Fin n → Bool))
  | _, .neg φ => φ.toDTA.neg
  | _, .and φ ψ => φ.toDTA.and ψ.toDTA
  | _, .ex φ => φ.toDTA.project

/-- The number of states of `φ.toDTA` equals the explicit computable function `φ.stateCount`. -/
theorem toDTA_numStates {σ n : ℕ} (φ : TreeFormula σ n) :
    φ.toDTA.numStates = φ.stateCount := by
  induction φ with
  | sub _ _ | lab _ _ | labPred _ _ | isSingleton _ | leftChild _ _ | rightChild _ _ | bot => rfl
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [toDTA, DTA.and, stateCount, ih₁, ih₂]
  | ex _ ih => simp [toDTA, DTA.project, stateCount, ih]

/-- **Thatcher–Wright / Doner theorem**: `φ.toDTA` accepts `t.tag V` if and only if `φ` holds on
`t` under set assignment `V`. -/
theorem toDTA_accepts_iff {σ n : ℕ} (φ : TreeFormula σ n) (t : BTree (Fin σ))
    (V : Fin n → Pos → Bool) :
    φ.toDTA.accepts (t.tag V) = true ↔ φ.Sat t V := by
  induction φ with
  | sub X Y => exact DTA.accepts_sub X Y t V
  | lab c X => exact DTA.accepts_lab c X t V
  | labPred P X => exact DTA.accepts_labPred P X t V
  | isSingleton X => exact DTA.accepts_isSingleton X t V
  | leftChild X Y => exact DTA.accepts_childRel false X Y t V
  | rightChild X Y => exact DTA.accepts_childRel true X Y t V
  | bot => simp [toDTA, DTA.accepts_bot, Sat]
  | neg φ ih =>
    simp only [toDTA, DTA.accepts_neg, Sat, Bool.not_eq_true', ← ih]
    cases φ.toDTA.accepts (t.tag V) <;> simp
  | and φ ψ ihφ ihψ => simp [toDTA, DTA.accepts_and, Sat, ihφ, ihψ]
  | ex φ ih =>
    simp only [toDTA, DTA.accepts_project, Sat]
    exact exists_congr fun S => ih (Fin.cons S V)

end TreeFormula

/-! ## Bottom-up reachability DP and top-down witness recovery -/

namespace DTA

/-- Bottom-up DP reachability: whether state `q` of `A` is reachable on `t` under some assignment
to the `n` free set variables. -/
def dpReach {σ n : ℕ} (A : DTA (Fin σ × (Fin n → Bool))) :
    BTree (Fin σ) → Fin A.numStates → Bool
  | .empty, q => decide (q = A.init)
  | .node a l r, q =>
      anyFin fun v : Fin (2 ^ n) =>
        anyFin fun ql =>
          anyFin fun qr =>
            dpReach A l ql && dpReach A r qr &&
              decide (A.delta (a, decodeBits n v) ql qr = q)

/-- `dpReach A t q = true` iff some assignment `V` drives `A` to state `q` on `t.tag V`. -/
theorem dpReach_iff {σ n : ℕ} (A : DTA (Fin σ × (Fin n → Bool))) (t : BTree (Fin σ))
    (q : Fin A.numStates) :
    dpReach A t q = true ↔ ∃ V : Fin n → Pos → Bool, A.run (t.tag V) = q := by
  induction t generalizing q with
  | empty =>
    simp only [dpReach, decide_eq_true_eq, BTree.tag, run]
    exact ⟨fun h => ⟨fun _ _ => false, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | node a l r ihl ihr =>
    simp only [dpReach, anyFin_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, ql, qr, ⟨hql, hqr⟩, htr⟩
      obtain ⟨Vl, hVl⟩ := (ihl ql).mp hql
      obtain ⟨Vr, hVr⟩ := (ihr qr).mp hqr
      refine ⟨fun i => BTree.combine (decodeBits n v i) (Vl i) (Vr i), ?_⟩
      have htag : (BTree.node a l r).tag (fun i => BTree.combine (decodeBits n v i) (Vl i) (Vr i)) =
          .node (a, decodeBits n v) (l.tag Vl) (r.tag Vr) :=
        congrArg₂ (BTree.node (a, decodeBits n v))
          (congrArg l.tag (funext fun _ => funext fun _ => rfl))
          (congrArg r.tag (funext fun _ => funext fun _ => rfl))
      rw [htag, run, hVl, hVr, htr]
    · rintro ⟨V, hV⟩
      simp only [BTree.tag, run] at hV
      refine ⟨encodeBits n (fun i => V i []),
              A.run (l.tag (BTree.shiftL V)),
              A.run (r.tag (BTree.shiftR V)),
              ⟨(ihl _).mpr ⟨BTree.shiftL V, rfl⟩, (ihr _).mpr ⟨BTree.shiftR V, rfl⟩⟩, ?_⟩
      rw [decodeBits_encodeBits]
      exact hV

/-- Top-down witness recovery soundness: if at every valid node `p` of `t`, `val p` and the child
targets transition to `target p` (using `A.init` for missing children), then running `A` on `t`
tagged with `val` yields `target []` (when `t` is nonempty). -/
theorem topDown_sound {σ n : ℕ} (A : DTA (Fin σ × (Fin n → Bool))) (t : BTree (Fin σ))
    (target : Pos → Fin A.numStates) (val : Pos → Fin (2 ^ n))
    (hstep : ∀ p a, t.labelAt? p = some a →
      A.delta (a, decodeBits n (val p))
        (if t.ValidPos (p ++ [false]) then target (p ++ [false]) else A.init)
        (if t.ValidPos (p ++ [true]) then target (p ++ [true]) else A.init) = target p) :
    A.run (t.tag (fun i p => (val p).1.testBit i.1)) =
      if t.ValidPos [] then target [] else A.init := by
  induction t generalizing target val with
  | empty => simp [BTree.tag, run]
  | node a l r ihl ihr =>
    simp only [BTree.tag, run, BTree.validPos_node_nil, ↓reduceIte]
    have hl := ihl (fun p => target (false :: p)) (fun p => val (false :: p)) (fun p a' hp => by
      have := hstep (false :: p) a' hp
      simpa [BTree.validPos_node_false] using this)
    have hr := ihr (fun p => target (true :: p)) (fun p => val (true :: p)) (fun p a' hp => by
      have := hstep (true :: p) a' hp
      simpa [BTree.validPos_node_true] using this)
    have hroot := hstep [] a rfl
    simp only [List.nil_append, BTree.validPos_node_false, BTree.validPos_node_true] at hroot
    have hShiftL : BTree.shiftL (fun i : Fin n => fun p => (val p).1.testBit i.1) =
        fun i : Fin n => fun p => (val (false :: p)).1.testBit i.1 := rfl
    have hShiftR : BTree.shiftR (fun i : Fin n => fun p => (val p).1.testBit i.1) =
        fun i : Fin n => fun p => (val (true :: p)).1.testBit i.1 := rfl
    rw [hShiftL, hShiftR, hl, hr]
    exact hroot

end DTA

end MinorDecomp.Mso
