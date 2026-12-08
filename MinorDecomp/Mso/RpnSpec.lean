module

public import MinorDecomp.Mso.Fits
public import MinorDecomp.Mso.GraphTree
import MinorDecomp.Wram.FastArithHook

/-!
# Reverse Polish Notation (RPN) intermediate representation for runtime DTA compilation

This file defines a flat 4-word RPN instruction stream (`RpnInstr`) that compiles any MSO₂ query
`φ : Formula lv le 0 0 nV nE` and width bound `k` into the exact deterministic bottom-up tree
automaton `queryDTA k φ = (translateQuery k φ).toDTA`.

## Instruction format (`[op, a1, a2, a3]`)

* `0`: `bot(nv)` — push `DTA.bot` with `nv = a1` set variables.
* `1`: `sub(nv, X, Y)` — push `DTA.sub σ nv X Y`.
* `2`: `isSingleton(nv, X)` — push `DTA.isSingleton σ nv X`.
* `3`: `leftChild(nv, X, Y)` — push `DTA.childRel σ nv false X Y`.
* `4`: `rightChild(nv, X, Y)` — push `DTA.childRel σ nv true X Y`.
* `5`: `neg` — replace top automaton `A` with `A.neg`.
* `6`: `and` — pop `B` then `A`, push `A.and B`.
* `7`: `project` — pop `A` (with `nv + 1` variables), push `A.project` (with `nv` variables).
* `10 + predId` (`predId ∈ {0, …, 9}`): `labPred(predId, nv, param, X)` — push
  `DTA.labPred σ nv (evalPred k lv le predId param) X`.

## Main results

* `rpnOfQuery k φ`: pure translation of `translateQuery k φ` to `List RpnInstr`.
* `rpnOfQuery_wellTyped`: proves simultaneously that evaluating `rpnOfQuery k φ` on an empty stack
  yields `[⟨nV + nE, queryDTA k φ⟩]`, and bounds every intermediate stack depth, variable count,
  and automaton state count well below `bagQueryTheta (k, φ.encode)`.
-/

@[expose] public section

namespace MinorDecomp.Mso

/-! ## 1. Unified label predicates (`evalPred`) -/

/-- Unified runtime evaluator for the 10 `GraphTree` label predicates on `Fin (treeAlphabetSize k lv le)`. -/
def evalPred (k lv le predId param : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  match predId with
  | 0 => isBagCode k lv le a
  | 1 => decide (a.1 < 3 ^ (k + 1) ∧ getTrit a.1 param = 1)
  | 2 => isGlueCode k lv le a
  | 3 => isVertCode k lv le a
  | 4 => isEdgeCode k lv le a
  | 5 => isAttachCode k lv le a
  | 6 => decide (3 ^ (k + 1) + 1 + param * lv ≤ a.1 ∧ a.1 < 3 ^ (k + 1) + 1 + (param + 1) * lv)
  | 7 => isVertCode k lv le a && decide ((a.1 - (3 ^ (k + 1) + 1)) % lv = param)
  | 8 => isEdgeCode k lv le a &&
      (let off := (a.1 - (3 ^ (k + 1) + 1 + (k + 1) * lv)) / le
       decide (off / (k + 1) = param ∨ off % (k + 1) = param))
  | 9 => isEdgeCode k lv le a &&
      decide ((a.1 - (3 ^ (k + 1) + 1 + (k + 1) * lv)) % le = param)
  | _ => false

@[simp] theorem evalPred_0 (k lv le : ℕ) : evalPred k lv le 0 0 = isBagCode k lv le := rfl
@[simp] theorem evalPred_1 (k lv le : ℕ) (c : Fin (k + 1)) :
    evalPred k lv le 1 c.1 = isBagInheritedCode k lv le c := rfl
@[simp] theorem evalPred_2 (k lv le : ℕ) : evalPred k lv le 2 0 = isGlueCode k lv le := rfl
@[simp] theorem evalPred_3 (k lv le : ℕ) : evalPred k lv le 3 0 = isVertCode k lv le := rfl
@[simp] theorem evalPred_4 (k lv le : ℕ) : evalPred k lv le 4 0 = isEdgeCode k lv le := rfl
@[simp] theorem evalPred_5 (k lv le : ℕ) : evalPred k lv le 5 0 = isAttachCode k lv le := rfl
@[simp] theorem evalPred_6 (k lv le : ℕ) (c : Fin (k + 1)) :
    evalPred k lv le 6 c.1 = isVertWithColor k lv le c := rfl
@[simp] theorem evalPred_7 (k lv le : ℕ) (lbl : Fin lv) :
    evalPred k lv le 7 lbl.1 = isVertWithLab k lv le lbl := rfl
@[simp] theorem evalPred_8 (k lv le : ℕ) (c : Fin (k + 1)) :
    evalPred k lv le 8 c.1 = isEdgeWithColor k lv le c := rfl
@[simp] theorem evalPred_9 (k lv le : ℕ) (lbl : Fin le) :
    evalPred k lv le 9 lbl.1 = isEdgeWithLab k lv le lbl := rfl

/-! ## 2. RPN instructions and stack semantics -/

/-- A single 4-word RPN instruction `[op, a1, a2, a3]`. -/
structure RpnInstr where
  op : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  deriving DecidableEq

namespace RpnInstr

/-- Encode an instruction as 4 consecutive words. -/
def toWords (i : RpnInstr) : List ℕ := [i.op, i.a1, i.a2, i.a3]

def bot (nv : ℕ) : RpnInstr := ⟨0, nv, 0, 0⟩
def sub (nv x y : ℕ) : RpnInstr := ⟨1, nv, x, y⟩
def isSingleton (nv x : ℕ) : RpnInstr := ⟨2, nv, x, 0⟩
def leftChild (nv x y : ℕ) : RpnInstr := ⟨3, nv, x, y⟩
def rightChild (nv x y : ℕ) : RpnInstr := ⟨4, nv, x, y⟩
def neg : RpnInstr := ⟨5, 0, 0, 0⟩
def and : RpnInstr := ⟨6, 0, 0, 0⟩
def project : RpnInstr := ⟨7, 0, 0, 0⟩
def labPred (predId nv param x : ℕ) : RpnInstr := ⟨10 + predId, nv, param, x⟩

end RpnInstr

/-- Flat word-RAM encoding of an RPN instruction list (4 words per instruction). -/
def rpnToWords (prog : List RpnInstr) : List ℕ :=
  prog.flatMap RpnInstr.toWords

theorem length_rpnToWords (prog : List RpnInstr) :
    (rpnToWords prog).length = 4 * prog.length := by
  induction prog with
  | nil => simp [rpnToWords]
  | cons i rest ih =>
    simp only [rpnToWords, List.flatMap_cons, List.length_append, RpnInstr.toWords,
      List.length_cons, List.length_nil] at ih ⊢
    wr_omega

theorem rpnToWords_append (p₁ p₂ : List RpnInstr) :
    rpnToWords (p₁ ++ p₂) = rpnToWords p₁ ++ rpnToWords p₂ :=
  List.flatMap_append ..

/-- One entry on the DTA evaluation stack: variable count `nv` paired with a DTA over
`Fin σ × (Fin nv → Bool)`. -/
abbrev DtaEntry (σ : ℕ) := Σ nv : ℕ, DTA (Fin σ × (Fin nv → Bool))

/-- Stack of DTAs during RPN evaluation (head = top of stack). -/
abbrev DtaStack (σ : ℕ) := List (DtaEntry σ)

/-- Execute a single RPN instruction on a DTA stack. -/
def evalRpnStep (k lv le : ℕ) (ins : RpnInstr)
    (stk : DtaStack (treeAlphabetSize k lv le)) :
    Option (DtaStack (treeAlphabetSize k lv le)) :=
  let σ := treeAlphabetSize k lv le
  match ins.op with
  | 0 => some (⟨ins.a1, DTA.bot _⟩ :: stk)
  | 1 =>
    if hx : ins.a2 < ins.a1 then
      if hy : ins.a3 < ins.a1 then
        some (⟨ins.a1, DTA.sub σ ins.a1 ⟨ins.a2, hx⟩ ⟨ins.a3, hy⟩⟩ :: stk)
      else none
    else none
  | 2 =>
    if hx : ins.a2 < ins.a1 then
      some (⟨ins.a1, DTA.isSingleton σ ins.a1 ⟨ins.a2, hx⟩⟩ :: stk)
    else none
  | 3 =>
    if hx : ins.a2 < ins.a1 then
      if hy : ins.a3 < ins.a1 then
        some (⟨ins.a1, DTA.childRel σ ins.a1 false ⟨ins.a2, hx⟩ ⟨ins.a3, hy⟩⟩ :: stk)
      else none
    else none
  | 4 =>
    if hx : ins.a2 < ins.a1 then
      if hy : ins.a3 < ins.a1 then
        some (⟨ins.a1, DTA.childRel σ ins.a1 true ⟨ins.a2, hx⟩ ⟨ins.a3, hy⟩⟩ :: stk)
      else none
    else none
  | 5 =>
    match stk with
    | ⟨nv, A⟩ :: rest => some (⟨nv, A.neg⟩ :: rest)
    | [] => none
  | 6 =>
    match stk with
    | ⟨nvB, B⟩ :: ⟨nvA, A⟩ :: rest =>
      if h : nvA = nvB then
        some (⟨nvA, A.and (h ▸ B)⟩ :: rest)
      else none
    | _ => none
  | 7 =>
    match stk with
    | ⟨nv + 1, A⟩ :: rest => some (⟨nv, A.project⟩ :: rest)
    | _ => none
  | op =>
    if 10 ≤ op ∧ op < 20 then
      if hx : ins.a3 < ins.a1 then
        some (⟨ins.a1, DTA.labPred σ ins.a1 (evalPred k lv le (op - 10) ins.a2) ⟨ins.a3, hx⟩⟩ :: stk)
      else none
    else none

/-- Execute an RPN instruction list sequentially. -/
def evalRpn (k lv le : ℕ) : List RpnInstr → DtaStack (treeAlphabetSize k lv le) →
    Option (DtaStack (treeAlphabetSize k lv le))
  | [], stk => some stk
  | ins :: rest, stk => (evalRpnStep k lv le ins stk).bind (evalRpn k lv le rest)

theorem evalRpn_nil (k lv le : ℕ) (stk : DtaStack (treeAlphabetSize k lv le)) :
    evalRpn k lv le [] stk = some stk := rfl

theorem evalRpn_cons (k lv le : ℕ) (ins : RpnInstr) (rest : List RpnInstr)
    (stk : DtaStack (treeAlphabetSize k lv le)) :
    evalRpn k lv le (ins :: rest) stk = (evalRpnStep k lv le ins stk).bind (evalRpn k lv le rest) := rfl

theorem evalRpn_append (k lv le : ℕ) (p₁ p₂ : List RpnInstr)
    (stk : DtaStack (treeAlphabetSize k lv le)) :
    evalRpn k lv le (p₁ ++ p₂) stk = (evalRpn k lv le p₁ stk).bind (evalRpn k lv le p₂) := by
  induction p₁ generalizing stk with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, evalRpn_cons]
    cases evalRpnStep k lv le ins stk with
    | none => rfl
    | some stk' => exact ih stk'

/-! ## 3. Compositional trace bounds (`WellTypedRpn`) -/

/-- Well-formedness of a single RPN instruction with respect to `(k, lv, le, maxNv)`. -/
def RpnInstr.Valid (k lv le maxNv : ℕ) (ins : RpnInstr) : Prop :=
  (ins.op = 0 ∧ ins.a1 ≤ maxNv ∧ ins.a2 = 0 ∧ ins.a3 = 0) ∨
  (ins.op = 1 ∧ ins.a1 ≤ maxNv ∧ ins.a2 < ins.a1 ∧ ins.a3 < ins.a1) ∨
  (ins.op = 2 ∧ ins.a1 ≤ maxNv ∧ ins.a2 < ins.a1 ∧ ins.a3 = 0) ∨
  ((ins.op = 3 ∨ ins.op = 4) ∧ ins.a1 ≤ maxNv ∧ ins.a2 < ins.a1 ∧ ins.a3 < ins.a1) ∨
  ((ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7) ∧ ins.a1 = 0 ∧ ins.a2 = 0 ∧ ins.a3 = 0) ∨
  (10 ≤ ins.op ∧ ins.op < 20 ∧ ins.a1 ≤ maxNv ∧ ins.a3 < ins.a1 ∧
    ((ins.op = 10 ∨ ins.op = 12 ∨ ins.op = 13 ∨ ins.op = 14 ∨ ins.op = 15) ∧ ins.a2 = 0 ∨
     (ins.op = 11 ∨ ins.op = 16 ∨ ins.op = 18) ∧ ins.a2 < k + 1 ∨
     ins.op = 17 ∧ ins.a2 < lv ∨
     ins.op = 19 ∧ ins.a2 < le))

theorem RpnInstr.Valid.mono {k lv le n₁ n₂ : ℕ} {ins : RpnInstr}
    (h : ins.Valid k lv le n₁) (hn : n₁ ≤ n₂) : ins.Valid k lv le n₂ := by
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl ⟨h0.1, le_trans h0.2.1 hn, h0.2.2⟩
  · exact Or.inr (Or.inl ⟨h1.1, le_trans h1.2.1 hn, h1.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2.1, le_trans h2.2.1 hn, h2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.1, le_trans h3.2.1 hn, h3.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.1, h5.2.1, le_trans h5.2.2.1 hn, h5.2.2.2⟩))))

/-- `WellTypedRpn k lv le maxQ maxNv maxDepth prog nv A` states that `prog` has net stack effect
`+1` pushing `⟨nv, A⟩` onto any base stack `stk`, every instruction in `prog` is `Valid`, and
every intermediate stack prefix `prog.take j` keeps extra stack depth `≤ maxDepth`, variable
counts `≤ maxNv`, and automaton state counts `≤ maxQ`. -/
structure WellTypedRpn (k lv le maxQ maxNv maxDepth : ℕ) (prog : List RpnInstr)
    (nv : ℕ) (A : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))) : Prop where
  valid_instrs : ∀ ins ∈ prog, ins.Valid k lv le maxNv
  eval_eq : ∀ stk, evalRpn k lv le prog stk = some (⟨nv, A⟩ :: stk)
  prefix_bounds : ∀ (stk : DtaStack (treeAlphabetSize k lv le)) (j : ℕ), j ≤ prog.length →
    ∃ extra : DtaStack (treeAlphabetSize k lv le),
      evalRpn k lv le (prog.take j) stk = some (extra ++ stk) ∧
      extra.length ≤ maxDepth ∧
      (∀ e ∈ extra, e.1 ≤ maxNv ∧ e.2.numStates ≤ maxQ)

namespace WellTypedRpn

theorem numStates_le {k lv le maxQ maxNv maxDepth nv : ℕ} {prog : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (h : WellTypedRpn k lv le maxQ maxNv maxDepth prog nv A) :
    A.numStates ≤ maxQ := by
  obtain ⟨extra, hev, _, hmem⟩ := h.prefix_bounds [] prog.length le_rfl
  rw [List.take_length, h.eval_eq] at hev
  simp at hev; subst hev
  exact (hmem ⟨nv, A⟩ (by simp)).2

theorem mono {k lv le q₁ q₂ n₁ n₂ d₁ d₂ nv : ℕ} {prog : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (h : WellTypedRpn k lv le q₁ n₁ d₁ prog nv A)
    (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) (hd : d₁ ≤ d₂) :
    WellTypedRpn k lv le q₂ n₂ d₂ prog nv A where
  valid_instrs ins hins := by
    rcases h.valid_instrs ins hins with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl ⟨h0.1, le_trans h0.2.1 hn, h0.2.2⟩
    · exact Or.inr (Or.inl ⟨h1.1, le_trans h1.2.1 hn, h1.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2.1, le_trans h2.2.1 hn, h2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.1, le_trans h3.2.1 hn, h3.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.1, h5.2.1, le_trans h5.2.2.1 hn, h5.2.2.2⟩))))
  eval_eq := h.eval_eq
  prefix_bounds stk j hj := by
    obtain ⟨extra, hev, hlen, hmem⟩ := h.prefix_bounds stk j hj
    exact ⟨extra, hev, le_trans hlen hd, fun e he => ⟨le_trans (hmem e he).1 hn, le_trans (hmem e he).2 hq⟩⟩

theorem singleton {k lv le maxQ maxNv maxDepth nv : ℕ} {ins : RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (hval : ins.Valid k lv le maxNv)
    (hstep : ∀ stk, evalRpnStep k lv le ins stk = some (⟨nv, A⟩ :: stk))
    (hnv : nv ≤ maxNv) (hQ : A.numStates ≤ maxQ) (hd : 1 ≤ maxDepth) :
    WellTypedRpn k lv le maxQ maxNv maxDepth [ins] nv A where
  valid_instrs x hx := by simp at hx; exact hx ▸ hval
  eval_eq stk := by simp [evalRpn, hstep]
  prefix_bounds stk j hj := by
    cases j with
    | zero => exact ⟨[], rfl, by simp, by simp⟩
    | succ j =>
      have hj0 : j = 0 := by simp at hj; wr_omega
      subst hj0
      refine ⟨[⟨nv, A⟩], by simp [evalRpn, hstep], hd, ?_⟩
      intro e he; simp at he; subst he; exact ⟨hnv, hQ⟩

theorem neg {k lv le maxQ maxNv maxDepth nv : ℕ} {prog : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (h : WellTypedRpn k lv le maxQ maxNv maxDepth prog nv A) :
    WellTypedRpn k lv le maxQ maxNv maxDepth (prog ++ [RpnInstr.neg]) nv A.neg where
  valid_instrs x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.valid_instrs x hx
    · simp at hx; subst hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩))))
  eval_eq stk := by
    rw [evalRpn_append, h.eval_eq]
    rfl
  prefix_bounds stk j hj := by
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjp : j ≤ prog.length
    · rw [List.take_append_of_le_length hjp]
      exact h.prefix_bounds stk j hjp
    · have hjeq : j = prog.length + 1 := by wr_omega
      subst hjeq
      rw [show prog.length + 1 = (prog ++ [RpnInstr.neg]).length by simp, List.take_length,
        evalRpn_append, h.eval_eq]
      obtain ⟨extra, hev, hlen, hmem⟩ := h.prefix_bounds stk prog.length le_rfl
      rw [List.take_length, h.eval_eq] at hev
      have hextra : extra = [⟨nv, A⟩] := by
        have h1 := Option.some.inj hev
        have h2 : extra.length = 1 := by
          have := congrArg List.length h1; simp at this; wr_omega
        cases extra with
        | nil => simp at h2
        | cons e rest =>
          cases rest with
          | nil => simp at h1; simp [h1]
          | cons _ _ => simp at h2
      subst hextra
      have hA := hmem ⟨nv, A⟩ (by simp)
      refine ⟨[⟨nv, A.neg⟩], rfl, hlen, ?_⟩
      intro e he; simp at he; subst he; exact ⟨hA.1, hA.2⟩

theorem and {k lv le q₁ q₂ n₁ n₂ d₁ d₂ nv : ℕ} {p₁ p₂ : List RpnInstr}
    {A B : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (h₁ : WellTypedRpn k lv le q₁ n₁ d₁ p₁ nv A)
    (h₂ : WellTypedRpn k lv le q₂ n₂ d₂ p₂ nv B) :
    WellTypedRpn k lv le (max (max q₁ q₂) (A.numStates * B.numStates))
      (max n₁ n₂) (max d₁ (1 + d₂)) (p₁ ++ p₂ ++ [RpnInstr.and]) nv (A.and B) := by
  have hA_info : nv ≤ n₁ ∧ A.numStates ≤ q₁ ∧ 1 ≤ d₁ := by
    obtain ⟨extra, hev, hlen, hmem⟩ := h₁.prefix_bounds [] p₁.length le_rfl
    rw [List.take_length, h₁.eval_eq] at hev
    simp at hev; subst hev
    exact ⟨(hmem ⟨nv, A⟩ (by simp)).1, (hmem ⟨nv, A⟩ (by simp)).2, by simpa using hlen⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (h₁.valid_instrs x hx).mono (le_max_left _ _)
      · exact (h₂.valid_instrs x hx).mono (le_max_right _ _)
    · simp at hx; subst hx
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl, rfl⟩))))
  · intro stk
    rw [evalRpn_append, evalRpn_append, h₁.eval_eq]
    simp only [Option.bind_some, h₂.eval_eq, evalRpn, evalRpnStep, RpnInstr.and, ↓reduceDIte]
  · intro stk j hj
    rw [List.length_append, List.length_append, List.length_singleton] at hj
    by_cases hj1 : j ≤ p₁.length
    · rw [List.append_assoc, List.take_append_of_le_length hj1]
      obtain ⟨extra, hev, hlen, hmem⟩ := h₁.prefix_bounds stk j hj1
      exact ⟨extra, hev, le_trans hlen (le_max_left _ _),
        fun e he => ⟨le_trans (hmem e he).1 (le_max_left _ _),
          le_trans (hmem e he).2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩⟩
    · by_cases hj2 : j ≤ p₁.length + p₂.length
      · have htake : (p₁ ++ p₂ ++ [RpnInstr.and]).take j = p₁ ++ p₂.take (j - p₁.length) := by
          rw [List.take_append_of_le_length (by rw [List.length_append]; wr_omega),
            List.take_append, List.take_of_length_le (by wr_omega)]
        rw [htake, evalRpn_append, h₁.eval_eq]
        obtain ⟨extra, hev, hlen, hmem⟩ := h₂.prefix_bounds (⟨nv, A⟩ :: stk) (j - p₁.length) (by wr_omega)
        refine ⟨extra ++ [⟨nv, A⟩], ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using hev
        · simp only [List.length_append, List.length_singleton]; wr_omega
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact ⟨le_trans (hmem e he).1 (le_max_right _ _),
              le_trans (hmem e he).2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩
          · simp at he; subst he
            exact ⟨le_trans hA_info.1 (le_max_left _ _),
              le_trans hA_info.2.1 (le_trans (le_max_left _ _) (le_max_left _ _))⟩
      · have hjeq : j = (p₁ ++ p₂ ++ [RpnInstr.and]).length := by simp; wr_omega
        rw [hjeq, List.take_length, evalRpn_append, evalRpn_append, h₁.eval_eq]
        simp only [Option.bind_some, h₂.eval_eq, evalRpn, evalRpnStep, RpnInstr.and, ↓reduceDIte]
        refine ⟨[⟨nv, A.and B⟩], rfl, ?_, ?_⟩
        · simp
        · intro e he; simp at he; subst he
          exact ⟨le_trans hA_info.1 (le_max_left _ _), le_max_right _ _⟩

theorem project {k lv le maxQ maxNv maxDepth nv : ℕ} {prog : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin (nv + 1) → Bool))}
    (h : WellTypedRpn k lv le maxQ maxNv maxDepth prog (nv + 1) A) :
    WellTypedRpn k lv le (max maxQ (2 ^ A.numStates)) maxNv maxDepth
      (prog ++ [RpnInstr.project]) nv A.project := by
  have hA_info : nv + 1 ≤ maxNv ∧ 1 ≤ maxDepth := by
    obtain ⟨extra, hev, hlen, hmem⟩ := h.prefix_bounds [] prog.length le_rfl
    rw [List.take_length, h.eval_eq] at hev
    simp at hev; subst hev
    exact ⟨(hmem ⟨nv + 1, A⟩ (by simp)).1, by simpa using hlen⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.valid_instrs x hx
    · simp at hx; subst hx
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl, rfl⟩))))
  · intro stk
    rw [evalRpn_append, h.eval_eq]
    rfl
  · intro stk j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjp : j ≤ prog.length
    · rw [List.take_append_of_le_length hjp]
      obtain ⟨extra, hev, hlen, hmem⟩ := h.prefix_bounds stk j hjp
      exact ⟨extra, hev, hlen, fun e he => ⟨(hmem e he).1, le_trans (hmem e he).2 (le_max_left _ _)⟩⟩
    · have hjeq : j = (prog ++ [RpnInstr.project]).length := by simp; wr_omega
      rw [hjeq, List.take_length, evalRpn_append, h.eval_eq]
      refine ⟨[⟨nv, A.project⟩], rfl, ?_, ?_⟩
      · simp; exact hA_info.2
      · intro e he; simp at he; subst he
        exact ⟨by dsimp only; wr_omega, le_max_right _ _⟩

theorem and_tower {k lv le h b n₁ n₂ d₁ d₂ nv : ℕ} {p₁ p₂ : List RpnInstr}
    {A B : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (hb : 4 ≤ b)
    (h₁ : WellTypedRpn k lv le (tower2 h b) n₁ d₁ p₁ nv A)
    (h₂ : WellTypedRpn k lv le (tower2 h b) n₂ d₂ p₂ nv B) :
    WellTypedRpn k lv le (tower2 (h + 1) b) (max n₁ n₂) (max d₁ (1 + d₂))
      (p₁ ++ p₂ ++ [RpnInstr.and]) nv (A.and B) := by
  have hq : max (max (tower2 h b) (tower2 h b)) (A.numStates * B.numStates) ≤ tower2 (h + 1) b := by
    refine max_le (max_le (tower2_le_succ h b) (tower2_le_succ h b)) ?_
    calc A.numStates * B.numStates
        ≤ tower2 h b * tower2 h b := Nat.mul_le_mul h₁.numStates_le h₂.numStates_le
      _ ≤ 2 ^ tower2 h b := sq_le_two_pow (le_trans hb (le_tower2 h b))
      _ = tower2 (h + 1) b := rfl
  exact (h₁.and h₂).mono hq le_rfl le_rfl

theorem project_tower {k lv le h b maxNv maxDepth nv : ℕ} {prog : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin (nv + 1) → Bool))}
    (h₁ : WellTypedRpn k lv le (tower2 h b) maxNv maxDepth prog (nv + 1) A) :
    WellTypedRpn k lv le (tower2 (h + 1) b) maxNv maxDepth
      (prog ++ [RpnInstr.project]) nv A.project := by
  have hq : max (tower2 h b) (2 ^ A.numStates) ≤ tower2 (h + 1) b :=
    max_le (tower2_le_succ h b) (Nat.pow_le_pow_right (by wr_omega) h₁.numStates_le)
  exact h₁.project.mono hq le_rfl le_rfl

end WellTypedRpn

/-! ## 4. Derived RPN combinators and `GraphTree` macro translations -/

def rpnTop (nv : ℕ) : List RpnInstr :=
  [RpnInstr.bot nv, RpnInstr.neg]

def rpnOr (p₁ p₂ : List RpnInstr) : List RpnInstr :=
  p₁ ++ [RpnInstr.neg] ++ (p₂ ++ [RpnInstr.neg]) ++ [RpnInstr.and, RpnInstr.neg]

def rpnImp (p₁ p₂ : List RpnInstr) : List RpnInstr :=
  rpnOr (p₁ ++ [RpnInstr.neg]) p₂

def rpnAll (p : List RpnInstr) : List RpnInstr :=
  p ++ [RpnInstr.neg, RpnInstr.project, RpnInstr.neg]

/-- RPN translation of `ownerBagF k lv le h z`. -/
def rpnOwnerBag (nv h z : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 0 nv 0 h] ++
  ([RpnInstr.labPred 5 nv 0 z] ++
    (([RpnInstr.leftChild (nv + 1) (h + 1) 0] ++
      (rpnAll
        (rpnImp [RpnInstr.sub (nv + 2) 1 0]
          (rpnImp
            (rpnAll (rpnAll
              (rpnImp
                ([RpnInstr.sub (nv + 4) 1 2] ++
                  ([RpnInstr.labPred 5 (nv + 4) 0 1] ++ [RpnInstr.leftChild (nv + 4) 1 0] ++
                    [RpnInstr.and]) ++ [RpnInstr.and])
                [RpnInstr.sub (nv + 4) 0 2])))
            [RpnInstr.sub (nv + 2) (z + 2) 0]))) ++
      [RpnInstr.and, RpnInstr.project])) ++ [RpnInstr.and]) ++ [RpnInstr.and]

/-- RPN translation of `bagAliveF k lv le c h₁ h₂`. -/
def rpnBagAlive (nv c h₁ h₂ : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 0 nv 0 h₁] ++
  ([RpnInstr.labPred 1 nv c h₂] ++
    (([RpnInstr.rightChild (nv + 1) (h₁ + 1) 0] ++
      (rpnAll
        (rpnImp [RpnInstr.sub (nv + 2) 1 0]
          (rpnImp
            (rpnAll (rpnAll
              (rpnImp
                ([RpnInstr.sub (nv + 4) 1 2] ++
                  (rpnOr
                    ([RpnInstr.labPred 2 (nv + 4) 0 1] ++
                      (rpnOr [RpnInstr.leftChild (nv + 4) 1 0] [RpnInstr.rightChild (nv + 4) 1 0]) ++
                      [RpnInstr.and])
                    ([RpnInstr.labPred 1 (nv + 4) c 1] ++ [RpnInstr.rightChild (nv + 4) 1 0] ++
                      [RpnInstr.and])) ++ [RpnInstr.and])
                [RpnInstr.sub (nv + 4) 0 2])))
            [RpnInstr.sub (nv + 2) (h₂ + 2) 0]))) ++
      [RpnInstr.and, RpnInstr.project])) ++ [RpnInstr.and]) ++ [RpnInstr.and]

/-- One color-`c` disjunct of `incF k lv le x y`. -/
def rpnIncDisj (nv c x y : ℕ) : List RpnInstr :=
  [RpnInstr.labPred 6 nv c x] ++
  ([RpnInstr.labPred 8 nv c y] ++
    (([RpnInstr.isSingleton (nv + 1) 0] ++
      (([RpnInstr.isSingleton (nv + 2) 0] ++
        (rpnOwnerBag (nv + 2) 1 (x + 2) ++
          (rpnOwnerBag (nv + 2) 0 (y + 2) ++
            rpnOr [RpnInstr.sub (nv + 2) 1 0] (rpnBagAlive (nv + 2) c 1 0) ++
            [RpnInstr.and]) ++ [RpnInstr.and]) ++
        [RpnInstr.and, RpnInstr.project])) ++
      [RpnInstr.and, RpnInstr.project])) ++ [RpnInstr.and]) ++ [RpnInstr.and]

/-- RPN translation of `TreeFormula.bigOr` over a list of RPN chunks. -/
def rpnBigOr (nv : ℕ) : List (List RpnInstr) → List RpnInstr
  | [] => [RpnInstr.bot nv]
  | p :: ps => rpnOr p (rpnBigOr nv ps)

/-- RPN translation of `TreeFormula.bigAnd` over a list of RPN chunks. -/
def rpnBigAnd (nv : ℕ) : List (List RpnInstr) → List RpnInstr
  | [] => rpnTop nv
  | p :: ps => p ++ rpnBigAnd nv ps ++ [RpnInstr.and]

/-- Flat iterative form of `rpnBigOr` matching the Word-RAM loop emission order. -/
theorem rpnBigOr_flat (nv : ℕ) (ps : List (List RpnInstr)) :
    rpnBigOr nv ps =
      (ps.flatMap fun p => p ++ [RpnInstr.neg]) ++ [RpnInstr.bot nv] ++
      (List.replicate ps.length [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten := by
  induction ps with
  | nil => simp [rpnBigOr]
  | cons p ps ih =>
    simp only [rpnBigOr, rpnOr, ih, List.flatMap_cons, List.length_cons, List.replicate_succ,
      List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
    have hrep : ∀ n (x : List RpnInstr),
        x ++ (List.replicate n x).flatten = (List.replicate n x).flatten ++ x := by
      intro n x
      induction n with
      | zero => simp
      | succ n ihn => simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ← ihn]
    have h1 := hrep ps.length [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]
    simp only [List.cons_append, List.nil_append] at h1
    simp only [h1]

/-- Flat iterative form of `rpnBigAnd` matching the Word-RAM loop emission order. -/
theorem rpnBigAnd_flat (nv : ℕ) (ps : List (List RpnInstr)) :
    rpnBigAnd nv ps = ps.flatten ++ rpnTop nv ++ List.replicate ps.length RpnInstr.and := by
  induction ps with
  | nil => simp [rpnBigAnd]
  | cons p ps ih =>
    simp only [rpnBigAnd, ih, List.flatten_cons, List.length_cons, List.replicate_succ,
      List.append_assoc]
    have hrep : ∀ n (x : RpnInstr), x :: List.replicate n x = List.replicate n x ++ [x] := by
      intro n x
      induction n with
      | zero => rfl
      | succ n ihn => rw [List.replicate_succ, List.cons_append, ihn]
    rw [hrep ps.length RpnInstr.and]

/-- RPN translation of `incF k lv le x y`. -/
def rpnInc (k nv x y : ℕ) : List RpnInstr :=
  rpnBigOr nv ((List.range (k + 1)).map fun c => rpnIncDisj nv c x y)

/-- RPN translation of `translateFormula k μ φ`. -/
def rpnOfFormula {lv le : ℕ} (k : ℕ) :
    {nv ne nV nE m : ℕ} → VarMap nv ne nV nE m → Formula lv le nv ne nV nE → List RpnInstr
  | _, _, _, _, m, μ, .vEq x y => [RpnInstr.sub m (μ.v x).1 (μ.v y).1]
  | _, _, _, _, m, μ, .eEq e₁ e₂ => [RpnInstr.sub m (μ.e e₁).1 (μ.e e₂).1]
  | _, _, _, _, m, μ, .inc x e => rpnInc k m (μ.v x).1 (μ.e e).1
  | _, _, _, _, m, μ, .vLab c x => [RpnInstr.labPred 7 m c.1 (μ.v x).1]
  | _, _, _, _, m, μ, .eLab c e => [RpnInstr.labPred 9 m c.1 (μ.e e).1]
  | _, _, _, _, m, μ, .vMem x X => [RpnInstr.sub m (μ.v x).1 (μ.V X).1]
  | _, _, _, _, m, μ, .eMem e Y => [RpnInstr.sub m (μ.e e).1 (μ.E Y).1]
  | _, _, _, _, m, _, .bot => [RpnInstr.bot m]
  | _, _, _, _, _, μ, .neg φ => rpnOfFormula k μ φ ++ [RpnInstr.neg]
  | _, _, _, _, _, μ, .and φ ψ => rpnOfFormula k μ φ ++ rpnOfFormula k μ ψ ++ [RpnInstr.and]
  | _, _, _, _, m, μ, .exV φ =>
      [RpnInstr.isSingleton (m + 1) 0, RpnInstr.labPred 3 (m + 1) 0 0] ++
        rpnOfFormula k μ.pushV φ ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project]
  | _, _, _, _, m, μ, .exE φ =>
      [RpnInstr.isSingleton (m + 1) 0, RpnInstr.labPred 4 (m + 1) 0 0] ++
        rpnOfFormula k μ.pushE φ ++ [RpnInstr.and, RpnInstr.and, RpnInstr.project]
  | _, _, _, _, m, μ, .exVS φ =>
      [RpnInstr.labPred 3 (m + 1) 0 0] ++
        rpnOfFormula k μ.pushVS φ ++ [RpnInstr.and, RpnInstr.project]
  | _, _, _, _, m, μ, .exES φ =>
      [RpnInstr.labPred 4 (m + 1) 0 0] ++
        rpnOfFormula k μ.pushES φ ++ [RpnInstr.and, RpnInstr.project]

/-- RPN translation of `translateQuery k φ`. -/
def rpnOfQuery {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : List RpnInstr :=
  rpnBigAnd (nV + nE) ((List.range nV).map fun i => [RpnInstr.labPred 3 (nV + nE) 0 i]) ++
  (rpnBigAnd (nV + nE) ((List.range nE).map fun j => [RpnInstr.labPred 4 (nV + nE) 0 (nV + j)]) ++
    rpnOfFormula k (VarMap.init nV nE) φ ++ [RpnInstr.and]) ++ [RpnInstr.and]

/-! ## 5. Soundness and resource bounds for `rpnOfQuery` -/

private theorem wt_or_tower {k lv le h b n₁ n₂ d₁ d₂ nv : ℕ} {p₁ p₂ : List RpnInstr}
    {A B : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (hb : 4 ≤ b)
    (h₁ : WellTypedRpn k lv le (tower2 h b) n₁ d₁ p₁ nv A)
    (h₂ : WellTypedRpn k lv le (tower2 h b) n₂ d₂ p₂ nv B) :
    WellTypedRpn k lv le (tower2 (h + 1) b) (max n₁ n₂) (max d₁ (1 + d₂))
      (rpnOr p₁ p₂) nv ((A.neg).and (B.neg)).neg := by
  unfold rpnOr
  simpa [List.append_assoc] using (h₁.neg.and_tower hb h₂.neg).neg

private theorem wt_imp_tower {k lv le h b n₁ n₂ d₁ d₂ nv : ℕ} {p₁ p₂ : List RpnInstr}
    {A B : DTA (Fin (treeAlphabetSize k lv le) × (Fin nv → Bool))}
    (hb : 4 ≤ b)
    (h₁ : WellTypedRpn k lv le (tower2 h b) n₁ d₁ p₁ nv A)
    (h₂ : WellTypedRpn k lv le (tower2 h b) n₂ d₂ p₂ nv B) :
    WellTypedRpn k lv le (tower2 (h + 1) b) (max n₁ n₂) (max d₁ (1 + d₂))
      (rpnImp p₁ p₂) nv (((A.neg).neg).and (B.neg)).neg :=
  wt_or_tower hb h₁.neg h₂

private theorem wt_all_tower {k lv le h b maxNv maxDepth nv : ℕ} {p : List RpnInstr}
    {A : DTA (Fin (treeAlphabetSize k lv le) × (Fin (nv + 1) → Bool))}
    (h₁ : WellTypedRpn k lv le (tower2 h b) maxNv maxDepth p (nv + 1) A) :
    WellTypedRpn k lv le (tower2 (h + 1) b) maxNv maxDepth
      (rpnAll p) nv (A.neg).project.neg := by
  unfold rpnAll
  simpa [List.append_assoc] using h₁.neg.project_tower.neg

private theorem wt_bot (k lv le nv : ℕ) :
    WellTypedRpn k lv le 1 nv 1 [RpnInstr.bot nv] nv (TreeFormula.bot (σ := treeAlphabetSize k lv le)).toDTA :=
  WellTypedRpn.singleton (Or.inl ⟨rfl, le_rfl, rfl, rfl⟩) (fun _ => rfl) le_rfl le_rfl le_rfl

private theorem wt_top (k lv le nv : ℕ) :
    WellTypedRpn k lv le 1 nv 1 (rpnTop nv) nv (TreeFormula.top (σ := treeAlphabetSize k lv le)).toDTA :=
  (wt_bot k lv le nv).neg

private theorem wt_sub (k lv le nv : ℕ) (x y : Fin nv) :
    WellTypedRpn k lv le 2 nv 1 [RpnInstr.sub nv x.1 y.1] nv
      (TreeFormula.sub (σ := treeAlphabetSize k lv le) x y).toDTA :=
  WellTypedRpn.singleton (Or.inr (Or.inl ⟨rfl, le_rfl, x.2, y.2⟩))
    (fun stk => by simp [evalRpnStep, RpnInstr.sub, x.2, y.2, TreeFormula.toDTA])
    le_rfl le_rfl le_rfl

private theorem wt_isSingleton (k lv le nv : ℕ) (x : Fin nv) :
    WellTypedRpn k lv le 3 nv 1 [RpnInstr.isSingleton nv x.1] nv
      (TreeFormula.isSingleton (σ := treeAlphabetSize k lv le) x).toDTA :=
  WellTypedRpn.singleton (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, x.2, rfl⟩)))
    (fun stk => by simp [evalRpnStep, RpnInstr.isSingleton, x.2, TreeFormula.toDTA])
    le_rfl le_rfl le_rfl

private theorem wt_leftChild (k lv le nv : ℕ) (x y : Fin nv) :
    WellTypedRpn k lv le 4 nv 1 [RpnInstr.leftChild nv x.1 y.1] nv
      (TreeFormula.leftChild (σ := treeAlphabetSize k lv le) x y).toDTA :=
  WellTypedRpn.singleton (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, le_rfl, x.2, y.2⟩))))
    (fun stk => by simp [evalRpnStep, RpnInstr.leftChild, x.2, y.2, TreeFormula.toDTA])
    le_rfl le_rfl le_rfl

private theorem wt_rightChild (k lv le nv : ℕ) (x y : Fin nv) :
    WellTypedRpn k lv le 4 nv 1 [RpnInstr.rightChild nv x.1 y.1] nv
      (TreeFormula.rightChild (σ := treeAlphabetSize k lv le) x y).toDTA :=
  WellTypedRpn.singleton (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, le_rfl, x.2, y.2⟩))))
    (fun stk => by simp [evalRpnStep, RpnInstr.rightChild, x.2, y.2, TreeFormula.toDTA])
    le_rfl le_rfl le_rfl

private theorem wt_labPred (k lv le predId nv param : ℕ) (x : Fin nv)
    (hpred : predId < 10)
    (hparam : (predId = 0 ∨ predId = 2 ∨ predId = 3 ∨ predId = 4 ∨ predId = 5) ∧ param = 0 ∨
      (predId = 1 ∨ predId = 6 ∨ predId = 8) ∧ param < k + 1 ∨
      predId = 7 ∧ param < lv ∨
      predId = 9 ∧ param < le) :
    WellTypedRpn k lv le 2 nv 1 [RpnInstr.labPred predId nv param x.1] nv
      (TreeFormula.labPred (σ := treeAlphabetSize k lv le) (evalPred k lv le predId param) x).toDTA := by
  have hval : (RpnInstr.labPred predId nv param x.1).Valid k lv le nv := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [RpnInstr.labPred], by simp [RpnInstr.labPred]; wr_omega,
      le_rfl, x.2, ?_⟩))))
    rcases hparam with ⟨hp, h0⟩ | ⟨hp, hc⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · left; refine ⟨?_, h0⟩; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [RpnInstr.labPred]
    · right; left; refine ⟨?_, hc⟩; rcases hp with rfl | rfl | rfl <;> simp [RpnInstr.labPred]
    · right; right; left; exact ⟨rfl, hl⟩
    · right; right; right; exact ⟨rfl, hl⟩
  refine WellTypedRpn.singleton hval (fun stk => ?_) le_rfl le_rfl le_rfl
  rcases (show predId = 0 ∨ predId = 1 ∨ predId = 2 ∨ predId = 3 ∨ predId = 4 ∨
      predId = 5 ∨ predId = 6 ∨ predId = 7 ∨ predId = 8 ∨ predId = 9 by wr_omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalRpnStep, RpnInstr.labPred, x.2, TreeFormula.toDTA]

private theorem wt_ownerBag {b : ℕ} (hb : 16 ≤ b) (k lv le nv : ℕ) (h z : Fin nv) :
    WellTypedRpn k lv le (tower2 10 b) (nv + 4) 10 (rpnOwnerBag nv h.1 z.1) nv
      (ownerBagF k lv le h z).toDTA := by
  have hb4 : 4 ≤ b := by wr_omega
  have hbag := wt_labPred k lv le 0 nv 0 h (by wr_omega) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have hatt := wt_labPred k lv le 5 nv 0 z (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
  have hlc0 := wt_leftChild k lv le (nv + 1) h.succ 0
  have hsub10 := wt_sub k lv le (nv + 2) 1 0
  have hsub12 := wt_sub k lv le (nv + 4) 1 2
  have hatt1 := wt_labPred k lv le 5 (nv + 4) 0 1 (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩)
  have hlc10 := wt_leftChild k lv le (nv + 4) 1 0
  have hsub02 := wt_sub k lv le (nv + 4) 0 2
  have hsubz := wt_sub k lv le (nv + 2) z.succ.succ 0
  have h0 := (hsub12.and (hatt1.and hlc10)).mono (q₂ := tower2 0 b) (n₂ := nv + 4) (d₂ := 3)
    (by simp [DTA.and, TreeFormula.toDTA_numStates, TreeFormula.stateCount, tower2]; wr_omega)
    (by wr_omega) (by wr_omega)
  have h1 := wt_imp_tower hb4 h0 (hsub02.mono (q₂ := tower2 0 b) (by simp [tower2]; wr_omega) le_rfl le_rfl)
  have h2 := wt_all_tower (wt_all_tower h1)
  have h3 := wt_imp_tower hb4 h2
    (hsubz.mono (q₂ := tower2 3 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 3 b)) (by wr_omega) le_rfl)
  have h4 := wt_imp_tower hb4
    (hsub10.mono (q₂ := tower2 4 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 4 b)) (by wr_omega) le_rfl) h3
  have h5 := wt_all_tower h4
  have h6 := ((hlc0.mono (q₂ := tower2 6 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 6 b))
    (by wr_omega) le_rfl).and_tower hb4 h5).project_tower
  have h7 := (hatt.mono (q₂ := tower2 8 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 8 b))
    (by wr_omega) le_rfl).and_tower hb4 h6
  have h8 := (hbag.mono (q₂ := tower2 9 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 9 b))
    (by wr_omega) le_rfl).and_tower hb4 h7
  simpa [rpnOwnerBag, ownerBagF, TreeFormula.toDTA, TreeFormula.all, TreeFormula.imp, TreeFormula.or,
    List.append_assoc, Nat.mod_eq_of_lt (show 2 < nv + 4 by wr_omega), Nat.add_assoc] using
    h8.mono le_rfl (by wr_omega) (by wr_omega)

private theorem wt_bagAlive {b : ℕ} (hb : 16 ≤ b) (k lv le nv : ℕ) (c : Fin (k + 1)) (h₁ h₂ : Fin nv) :
    WellTypedRpn k lv le (tower2 11 b) (nv + 4) 12 (rpnBagAlive nv c.1 h₁.1 h₂.1) nv
      (bagAliveF k lv le c h₁ h₂).toDTA := by
  have hb4 : 4 ≤ b := by wr_omega
  have hbag := wt_labPred k lv le 0 nv 0 h₁ (by wr_omega) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have hinh := wt_labPred k lv le 1 nv c.1 h₂ (by wr_omega) (Or.inr (Or.inl ⟨Or.inl rfl, c.2⟩))
  have hrc0 := wt_rightChild k lv le (nv + 1) h₁.succ 0
  have hsub10 := wt_sub k lv le (nv + 2) 1 0
  have hsub12 := wt_sub k lv le (nv + 4) 1 2
  have hglue := wt_labPred k lv le 2 (nv + 4) 0 1 (by wr_omega) (Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩)
  have hlc10 := wt_leftChild k lv le (nv + 4) 1 0
  have hrc10 := wt_rightChild k lv le (nv + 4) 1 0
  have hinh1 := wt_labPred k lv le 1 (nv + 4) c.1 1 (by wr_omega) (Or.inr (Or.inl ⟨Or.inl rfl, c.2⟩))
  have hsub02 := wt_sub k lv le (nv + 4) 0 2
  have hsubh2 := wt_sub k lv le (nv + 2) h₂.succ.succ 0
  have hlr := ((hlc10.neg.and hrc10.neg).neg).mono (q₂ := tower2 0 b) (n₂ := nv + 4) (d₂ := 2)
    (by simp [DTA.neg, TreeFormula.toDTA_numStates, TreeFormula.stateCount, tower2]; wr_omega)
    (by wr_omega) (by wr_omega)
  have hbr1 := (hglue.and hlr).mono (q₂ := tower2 1 b) (n₂ := nv + 4) (d₂ := 3)
    (by simp only [DTA.and, DTA.neg, TreeFormula.toDTA_numStates, TreeFormula.stateCount, tower2]
        have h32 : 32 ≤ 2 ^ b := le_trans (by decide) (Nat.pow_le_pow_right (by wr_omega) hb)
        have h1 := le_two_pow b
        wr_omega)
    (by wr_omega) (by wr_omega)
  have hbr2 := (hinh1.and hrc10).mono (q₂ := tower2 1 b) (n₂ := nv + 4) (d₂ := 2)
    (by simp [TreeFormula.toDTA_numStates, TreeFormula.stateCount, tower2]
        exact le_trans (by wr_omega : 8 ≤ b) (le_tower2 1 b))
    (by wr_omega) (by wr_omega)
  have hmid := (hsub12.and ((hbr1.neg.and hbr2.neg).neg)).mono (q₂ := tower2 1 b) (n₂ := nv + 4) (d₂ := 5)
    (by simp only [DTA.and, DTA.neg, TreeFormula.toDTA_numStates, TreeFormula.stateCount]
        have h512 : 512 ≤ tower2 1 b :=
          le_trans (by decide : 512 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by wr_omega) hb)
        repeat' apply max_le
        all_goals wr_omega)
    (by wr_omega) (by wr_omega)
  have h1 := wt_imp_tower hb4 hmid
    (hsub02.mono (q₂ := tower2 1 b) (le_trans (by wr_omega) (le_tower2 1 b)) le_rfl le_rfl)
  have h2 := wt_all_tower (wt_all_tower h1)
  have h3 := wt_imp_tower hb4 h2
    (hsubh2.mono (q₂ := tower2 4 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 4 b)) (by wr_omega) le_rfl)
  have h4 := wt_imp_tower hb4
    (hsub10.mono (q₂ := tower2 5 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 5 b)) (by wr_omega) le_rfl) h3
  have h5 := wt_all_tower h4
  have h6 := ((hrc0.mono (q₂ := tower2 7 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 7 b))
    (by wr_omega) le_rfl).and_tower hb4 h5).project_tower
  have h7 := (hinh.mono (q₂ := tower2 9 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 9 b))
    (by wr_omega) le_rfl).and_tower hb4 h6
  have h8 := (hbag.mono (q₂ := tower2 10 b) (n₂ := nv + 4) (le_trans (by wr_omega) (le_tower2 10 b))
    (by wr_omega) le_rfl).and_tower hb4 h7
  simpa [rpnBagAlive, bagAliveF, TreeFormula.toDTA, TreeFormula.all, TreeFormula.imp, TreeFormula.or,
    rpnOr, List.append_assoc, Nat.mod_eq_of_lt (show 2 < nv + 4 by wr_omega), Nat.add_assoc] using
    h8.mono le_rfl (by wr_omega) (by wr_omega)

private theorem wt_incDisj {b : ℕ} (hb : 16 ≤ b) (k lv le nv : ℕ) (c : Fin (k + 1)) (x y : Fin nv) :
    WellTypedRpn k lv le (tower2 20 b) (nv + 6) 20 (rpnIncDisj nv c.1 x.1 y.1) nv
      (TreeFormula.and (.labPred (isVertWithColor k lv le c) x)
        (.and (.labPred (isEdgeWithColor k lv le c) y)
          (.ex (.and (.isSingleton 0)
            (.ex (.and (.isSingleton 0)
              (.and (ownerBagF k lv le 1 x.succ.succ)
                (.and (ownerBagF k lv le 0 y.succ.succ)
                  (TreeFormula.or (.sub 1 0) (bagAliveF k lv le c 1 0)))))))))).toDTA := by
  have hb4 : 4 ≤ b := by wr_omega
  have hvc := wt_labPred k lv le 6 nv c.1 x (by wr_omega) (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), c.2⟩))
  have hec := wt_labPred k lv le 8 nv c.1 y (by wr_omega) (Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), c.2⟩))
  have hs1 := wt_isSingleton k lv le (nv + 1) 0
  have hs2 := wt_isSingleton k lv le (nv + 2) 0
  have hob1 := wt_ownerBag hb k lv le (nv + 2) 1 x.succ.succ
  have hob2 := wt_ownerBag hb k lv le (nv + 2) 0 y.succ.succ
  have hsub10 := wt_sub k lv le (nv + 2) 1 0
  have hba := wt_bagAlive hb k lv le (nv + 2) c 1 0
  have h1 := wt_or_tower hb4
    (hsub10.mono (q₂ := tower2 11 b) (n₂ := nv + 6) (le_trans (by wr_omega) (le_tower2 11 b)) (by wr_omega) le_rfl) hba
  have h2 := (hob2.mono (tower2_mono_left (by wr_omega)) le_rfl le_rfl).and_tower hb4 h1
  have h3 := (hob1.mono (tower2_mono_left (by wr_omega)) le_rfl le_rfl).and_tower hb4 h2
  have h4 := ((hs2.mono (q₂ := tower2 14 b) (n₂ := nv + 6) (le_trans (by wr_omega) (le_tower2 14 b))
    (by wr_omega) le_rfl).and_tower hb4 h3).project_tower
  have h5 := ((hs1.mono (q₂ := tower2 16 b) (n₂ := nv + 6) (le_trans (by wr_omega) (le_tower2 16 b))
    (by wr_omega) le_rfl).and_tower hb4 h4).project_tower
  have h6 := (hec.mono (q₂ := tower2 18 b) (n₂ := nv + 6) (le_trans (by wr_omega) (le_tower2 18 b))
    (by wr_omega) le_rfl).and_tower hb4 h5
  have h7 := (hvc.mono (q₂ := tower2 19 b) (n₂ := nv + 6) (le_trans (by wr_omega) (le_tower2 19 b))
    (by wr_omega) le_rfl).and_tower hb4 h6
  simpa [rpnIncDisj, TreeFormula.toDTA, TreeFormula.or, List.append_assoc, Nat.add_assoc] using
    h7.mono le_rfl (by wr_omega) (by wr_omega)

private theorem wt_bigOr {k lv le q n d nv : ℕ}
    (ps : List (List RpnInstr)) (fs : List (TreeFormula (treeAlphabetSize k lv le) nv))
    (hlen : ps.length = fs.length)
    (hq_pos : 1 ≤ q) (hnv : nv ≤ n)
    (hall : ∀ i (hi : i < ps.length),
      WellTypedRpn k lv le q n d (ps[i]'hi) nv (fs[i]'(hlen ▸ hi)).toDTA) :
    WellTypedRpn k lv le (q ^ (ps.length + 1)) n (ps.length + max d 1)
      (rpnBigOr nv ps) nv (TreeFormula.bigOr fs).toDTA := by
  induction ps generalizing fs with
  | nil =>
    cases fs with
    | nil =>
      exact (wt_bot k lv le nv).mono (by simpa using hq_pos) hnv (by wr_omega)
    | cons _ _ => simp at hlen
  | cons p rest ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs' =>
      have hlen' : rest.length = fs'.length := by simp at hlen; wr_omega
      have hp : WellTypedRpn k lv le q n d p nv f.toDTA := hall 0 (by simp)
      have hrest := ih fs' hlen' fun i hi => hall (i + 1) (by simp; wr_omega)
      have hor := (hp.neg.and hrest.neg).neg
      have hQ : max (max q (q ^ (rest.length + 1)))
          (f.toDTA.neg.numStates * (TreeFormula.bigOr fs').toDTA.neg.numStates) ≤
          q ^ (rest.length + 1 + 1) := by
        have h1 : q ≤ q ^ (rest.length + 1 + 1) := le_self_pow₀ hq_pos (by wr_omega)
        have h2 : q ^ (rest.length + 1) ≤ q ^ (rest.length + 1 + 1) :=
          Nat.pow_le_pow_right hq_pos (by wr_omega)
        have h3 : f.toDTA.neg.numStates * (TreeFormula.bigOr fs').toDTA.neg.numStates ≤
            q ^ (rest.length + 1 + 1) := by
          calc f.toDTA.numStates * (TreeFormula.bigOr fs').toDTA.numStates
              ≤ q * q ^ (rest.length + 1) := Nat.mul_le_mul hp.numStates_le hrest.numStates_le
            _ = q ^ (rest.length + 1 + 1) := by ring
        exact max_le (max_le h1 h2) h3
      simpa [rpnBigOr, rpnOr, TreeFormula.bigOr, TreeFormula.or, TreeFormula.toDTA,
        List.append_assoc] using hor.mono hQ (by wr_omega) (by wr_omega)

private theorem wt_bigAnd {k lv le q n d nv : ℕ}
    (ps : List (List RpnInstr)) (fs : List (TreeFormula (treeAlphabetSize k lv le) nv))
    (hlen : ps.length = fs.length)
    (hq_pos : 1 ≤ q) (hnv : nv ≤ n)
    (hall : ∀ i (hi : i < ps.length),
      WellTypedRpn k lv le q n d (ps[i]'hi) nv (fs[i]'(hlen ▸ hi)).toDTA) :
    WellTypedRpn k lv le (q ^ (ps.length + 1)) n (ps.length + max d 1)
      (rpnBigAnd nv ps) nv (TreeFormula.bigAnd fs).toDTA := by
  induction ps generalizing fs with
  | nil =>
    cases fs with
    | nil =>
      exact (wt_top k lv le nv).mono (by simpa using hq_pos) hnv (by wr_omega)
    | cons _ _ => simp at hlen
  | cons p rest ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs' =>
      have hlen' : rest.length = fs'.length := by simp at hlen; wr_omega
      have hp : WellTypedRpn k lv le q n d p nv f.toDTA := hall 0 (by simp)
      have hrest := ih fs' hlen' fun i hi => hall (i + 1) (by simp; wr_omega)
      have hand := hp.and hrest
      have hQ : max (max q (q ^ (rest.length + 1))) (f.toDTA.numStates * (TreeFormula.bigAnd fs').toDTA.numStates) ≤
          q ^ (rest.length + 1 + 1) := by
        have h1 : q ≤ q ^ (rest.length + 1 + 1) := le_self_pow₀ hq_pos (by wr_omega)
        have h2 : q ^ (rest.length + 1) ≤ q ^ (rest.length + 1 + 1) :=
          Nat.pow_le_pow_right hq_pos (by wr_omega)
        have h3 : f.toDTA.numStates * (TreeFormula.bigAnd fs').toDTA.numStates ≤ q ^ (rest.length + 1 + 1) := by
          calc f.toDTA.numStates * (TreeFormula.bigAnd fs').toDTA.numStates
              ≤ q * q ^ (rest.length + 1) := Nat.mul_le_mul hp.numStates_le hrest.numStates_le
            _ = q ^ (rest.length + 1 + 1) := by ring
        exact max_le (max_le h1 h2) h3
      simpa [rpnBigAnd, TreeFormula.bigAnd, TreeFormula.toDTA, List.append_assoc] using
        hand.mono hQ (by wr_omega) (by wr_omega)

private theorem wt_inc {k b : ℕ} (hb : 16 + k ≤ b) (lv le nv : ℕ) (x y : Fin nv) :
    WellTypedRpn k lv le (tower2 22 b) (nv + 6) (k + 21) (rpnInc k nv x.1 y.1) nv
      (incF k lv le x y).toDTA := by
  have hb16 : 16 ≤ b := by wr_omega
  have hb4 : 4 ≤ b := by wr_omega
  let ps := (List.range (k + 1)).map fun c => rpnIncDisj nv c x.1 y.1
  let fs := (List.finRange (k + 1)).map fun c =>
    TreeFormula.and (.labPred (isVertWithColor k lv le c) x)
      (.and (.labPred (isEdgeWithColor k lv le c) y)
        (.ex (.and (.isSingleton 0)
          (.ex (.and (.isSingleton 0)
            (.and (ownerBagF k lv le 1 x.succ.succ)
              (.and (ownerBagF k lv le 0 y.succ.succ)
                (TreeFormula.or (.sub 1 0) (bagAliveF k lv le c 1 0)))))))))
  have hlen : ps.length = fs.length := by simp [ps, fs]
  have hall : ∀ i (hi : i < ps.length),
      WellTypedRpn k lv le (tower2 20 b) (nv + 6) 20 (ps[i]'hi) nv (fs[i]'(hlen ▸ hi)).toDTA := by
    intro i hi
    have hik : i < k + 1 := by simp [ps] at hi; wr_omega
    simpa [ps, fs, List.getElem_finRange] using wt_incDisj hb16 k lv le nv ⟨i, hik⟩ x y
  have hbo := wt_bigOr ps fs hlen (tower2_pos 20 (by wr_omega)) (by wr_omega) hall
  have hQ : (tower2 20 b) ^ (ps.length + 1) ≤ tower2 22 b := by
    have hps_len : ps.length + 1 = k + 2 := by simp [ps]
    rw [hps_len]
    exact pow_le_tower2_add_two hb4 (le_trans (by wr_omega : k + 2 ≤ b) (le_tower2 20 b))
  simpa [rpnInc, incF, ps, fs] using hbo.mono hQ le_rfl (by simp [ps])

/-- Main inductive RPN soundness and resource bound for `rpnOfFormula`. -/
theorem rpnOfFormula_wellTyped {lv le nv ne nV nE m b : ℕ} (k : ℕ)
    (hb : 16 + k ≤ b) (μ : VarMap nv ne nV nE m) (φ : Formula lv le nv ne nV nE) :
    WellTypedRpn k lv le (tower2 (8 * φ.encodeBody.length) b)
      (m + φ.encodeBody.length + 6)
      (k + 2 * φ.encodeBody.length + 22)
      (rpnOfFormula k μ φ) m (translateFormula k μ φ).toDTA := by
  have hb4 : 4 ≤ b := by wr_omega
  induction φ generalizing m with
  | vEq x y =>
    exact (wt_sub k lv le m (μ.v x) (μ.v y)).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | eEq e₁ e₂ =>
    exact (wt_sub k lv le m (μ.e e₁) (μ.e e₂)).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | inc x e =>
    exact (wt_inc hb lv le m (μ.v x) (μ.e e)).mono
      (tower2_mono_left (by simp [Formula.encodeBody])) (by wr_omega) (by wr_omega)
  | vLab c x =>
    exact (wt_labPred k lv le 7 m c.1 (μ.v x) (by wr_omega) (Or.inr (Or.inr (Or.inl ⟨rfl, c.2⟩)))).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | eLab c e =>
    exact (wt_labPred k lv le 9 m c.1 (μ.e e) (by wr_omega) (Or.inr (Or.inr (Or.inr ⟨rfl, c.2⟩)))).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | vMem x X =>
    exact (wt_sub k lv le m (μ.v x) (μ.V X)).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | eMem e Y =>
    exact (wt_sub k lv le m (μ.e e) (μ.E Y)).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | bot =>
    exact (wt_bot k lv le m).mono
      (le_trans (by wr_omega) (le_tower2 _ b)) (by wr_omega) (by wr_omega)
  | neg φ ih =>
    have hlen : (Formula.neg φ).encodeBody.length = φ.encodeBody.length + 1 := by simp [Formula.encodeBody]
    exact (ih μ).neg.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)
  | and φ ψ ihφ ihψ =>
    wr_set l₁ := φ.encodeBody.length
    wr_set l₂ := ψ.encodeBody.length
    have h1 := (ihφ μ).mono (tower2_mono_left (show 8 * l₁ ≤ 8 * (l₁ + l₂) by wr_omega)) le_rfl le_rfl
    have h2 := (ihψ μ).mono (tower2_mono_left (show 8 * l₂ ≤ 8 * (l₁ + l₂) by wr_omega)) le_rfl le_rfl
    have hand := h1.and_tower hb4 h2
    have hlen : (Formula.and φ ψ).encodeBody.length = l₁ + l₂ + 1 := by
      simp [Formula.encodeBody, l₁, l₂]
    exact hand.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)
  | exV φ ih =>
    wr_set l := φ.encodeBody.length
    have hs := (wt_isSingleton k lv le (m + 1) 0).mono (q₂ := tower2 (8 * l + 1) b) (n₂ := m + l + 7)
      (le_trans (by wr_omega) (le_tower2 (8 * l + 1) b)) (by wr_omega) le_rfl
    have hv := (wt_labPred k lv le 3 (m + 1) 0 0 (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)).mono
      (q₂ := tower2 (8 * l) b) (n₂ := m + l + 7) (le_trans (by wr_omega) (le_tower2 (8 * l) b)) (by wr_omega) le_rfl
    have h1 := hv.and_tower hb4 (ih μ.pushV)
    have h2 := (hs.and_tower hb4 h1).project_tower
    have hlen : (Formula.exV φ).encodeBody.length = l + 1 := by simp [Formula.encodeBody, l]
    simpa [rpnOfFormula, translateFormula, TreeFormula.toDTA, List.append_assoc] using
      h2.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)
  | exE φ ih =>
    wr_set l := φ.encodeBody.length
    have hs := (wt_isSingleton k lv le (m + 1) 0).mono (q₂ := tower2 (8 * l + 1) b) (n₂ := m + l + 7)
      (le_trans (by wr_omega) (le_tower2 (8 * l + 1) b)) (by wr_omega) le_rfl
    have he := (wt_labPred k lv le 4 (m + 1) 0 0 (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)).mono
      (q₂ := tower2 (8 * l) b) (n₂ := m + l + 7) (le_trans (by wr_omega) (le_tower2 (8 * l) b)) (by wr_omega) le_rfl
    have h1 := he.and_tower hb4 (ih μ.pushE)
    have h2 := (hs.and_tower hb4 h1).project_tower
    have hlen : (Formula.exE φ).encodeBody.length = l + 1 := by simp [Formula.encodeBody, l]
    simpa [rpnOfFormula, translateFormula, TreeFormula.toDTA, List.append_assoc] using
      h2.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)
  | exVS φ ih =>
    wr_set l := φ.encodeBody.length
    have hv := (wt_labPred k lv le 3 (m + 1) 0 0 (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)).mono
      (q₂ := tower2 (8 * l) b) (n₂ := m + l + 7) (le_trans (by wr_omega) (le_tower2 (8 * l) b)) (by wr_omega) le_rfl
    have h1 := (hv.and_tower hb4 (ih μ.pushVS)).project_tower
    have hlen : (Formula.exVS φ).encodeBody.length = l + 1 := by simp [Formula.encodeBody, l]
    simpa [rpnOfFormula, translateFormula, TreeFormula.toDTA, List.append_assoc] using
      h1.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)
  | exES φ ih =>
    wr_set l := φ.encodeBody.length
    have he := (wt_labPred k lv le 4 (m + 1) 0 0 (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)).mono
      (q₂ := tower2 (8 * l) b) (n₂ := m + l + 7) (le_trans (by wr_omega) (le_tower2 (8 * l) b)) (by wr_omega) le_rfl
    have h1 := (he.and_tower hb4 (ih μ.pushES)).project_tower
    have hlen : (Formula.exES φ).encodeBody.length = l + 1 := by simp [Formula.encodeBody, l]
    simpa [rpnOfFormula, translateFormula, TreeFormula.toDTA, List.append_assoc] using
      h1.mono (tower2_mono_left (by wr_omega)) (by wr_omega) (by wr_omega)

/-- Main RPN compilation theorem for `translateQuery k φ` and `queryDTA k φ`. -/
theorem rpnOfQuery_wellTyped {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    let b := bagQueryBase k φ.encode
    let h := 8 * φ.encodeBody.length + 3
    WellTypedRpn k lv le (tower2 h b)
      (nV + nE + φ.encodeBody.length + 6)
      (nV + nE + k + 2 * φ.encodeBody.length + 25)
      (rpnOfQuery k φ) (nV + nE) (queryDTA k φ) := by
  dsimp only
  wr_set b := bagQueryBase k φ.encode
  have hb_eq : b = 16 + k + (6 + φ.encodeBody.length) + lv + le + nV + nE := by
    simp only [b, bagQueryBase, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    have hg0 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 0 0 = lv := rfl
    have hg1 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 1 0 = le := rfl
    have hg4 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 4 0 = nV := rfl
    have hg5 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 5 0 = nE := rfl
    rw [hg0, hg1, hg4, hg5]
  have hb4 : 4 ≤ b := by wr_omega
  have hb16k : 16 + k ≤ b := by wr_omega
  let psV := (List.range nV).map fun i => [RpnInstr.labPred 3 (nV + nE) 0 i]
  let fsV : List (TreeFormula (treeAlphabetSize k lv le) (nV + nE)) :=
    (List.finRange nV).map fun i =>
      TreeFormula.labPred (isVertCode k lv le) ⟨i.1, by wr_omega⟩
  have hV := wt_bigAnd (n := nV + nE) psV fsV (by simp [psV, fsV]) (by wr_omega : 1 ≤ 2) le_rfl fun i hi => by
    have hiV : i < nV := by simp [psV] at hi; exact hi
    simpa [psV, fsV, List.getElem_finRange] using
      wt_labPred k lv le 3 (nV + nE) 0 ⟨i, by wr_omega⟩ (by wr_omega) (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
  let psE := (List.range nE).map fun j => [RpnInstr.labPred 4 (nV + nE) 0 (nV + j)]
  let fsE : List (TreeFormula (treeAlphabetSize k lv le) (nV + nE)) :=
    (List.finRange nE).map fun j =>
      TreeFormula.labPred (isEdgeCode k lv le) ⟨nV + j.1, by wr_omega⟩
  have hE := wt_bigAnd (n := nV + nE) psE fsE (by simp [psE, fsE]) (by wr_omega : 1 ≤ 2) le_rfl fun j hj => by
    have hjE : j < nE := by simp [psE] at hj; exact hj
    simpa [psE, fsE, List.getElem_finRange] using
      wt_labPred k lv le 4 (nV + nE) 0 ⟨nV + j, by wr_omega⟩ (by wr_omega)
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩)
  have hV_q : 2 ^ (psV.length + 1) ≤ tower2 1 b := by
    simp only [psV, List.length_map, List.length_range, tower2]
    exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hE_q : 2 ^ (psE.length + 1) ≤ tower2 1 b := by
    simp only [psE, List.length_map, List.length_range, tower2]
    exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hφ := rpnOfFormula_wellTyped k hb16k (VarMap.init nV nE) φ
  have h1 := (hE.mono (le_trans hE_q (tower2_mono_left (by wr_omega : 1 ≤ 8 * φ.encodeBody.length + 1)))
    le_rfl le_rfl).and_tower hb4
    (hφ.mono (tower2_mono_left (by wr_omega : 8 * φ.encodeBody.length ≤ 8 * φ.encodeBody.length + 1)) le_rfl le_rfl)
  have h2 := (hV.mono (le_trans hV_q (tower2_mono_left (by wr_omega : 1 ≤ 8 * φ.encodeBody.length + 2)))
    le_rfl le_rfl).and_tower hb4 h1
  simpa [rpnOfQuery, queryDTA, translateQuery, TreeFormula.toDTA, psV, fsV, psE, fsE,
    List.append_assoc] using
    h2.mono le_rfl (by wr_omega) (by simp [psV, psE]; wr_omega)

/-! ## 6. Length upper bounds for `rpnOfFormula` and `rpnOfQuery` -/

theorem length_rpnOwnerBag_le (nv h z : ℕ) : (rpnOwnerBag nv h z).length ≤ 60 := by
  simp [rpnOwnerBag, rpnAll, rpnImp, rpnOr]

theorem length_rpnBagAlive_le (nv c h₁ h₂ : ℕ) : (rpnBagAlive nv c h₁ h₂).length ≤ 80 := by
  simp [rpnBagAlive, rpnAll, rpnImp, rpnOr]

theorem length_rpnIncDisj_le (nv c x y : ℕ) : (rpnIncDisj nv c x y).length ≤ 220 := by
  have h1 := length_rpnOwnerBag_le (nv + 2) 1 (x + 2)
  have h2 := length_rpnOwnerBag_le (nv + 2) 0 (y + 2)
  have h3 := length_rpnBagAlive_le (nv + 2) c 1 0
  simp only [rpnIncDisj, rpnOr, List.length_append, List.length_cons, List.length_nil] at *
  wr_omega

theorem length_rpnInc_le (k nv x y : ℕ) : (rpnInc k nv x y).length ≤ 230 * (k + 1) + 1 := by
  unfold rpnInc
  rw [rpnBigOr_flat]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  have h1 : (((List.range (k + 1)).map fun c => rpnIncDisj nv c x y).flatMap fun p => p ++ [RpnInstr.neg]).length ≤
      221 * (k + 1) := by
    induction k with
    | zero => have := length_rpnIncDisj_le nv 0 x y; simp; wr_omega
    | succ k ih =>
      have hd := length_rpnIncDisj_le nv (k + 1) x y
      simp only [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.length_append, List.length_singleton] at ih ⊢
      wr_omega
  have h2 : (List.replicate (k + 1) [RpnInstr.neg, RpnInstr.and, RpnInstr.neg]).flatten.length =
      3 * (k + 1) := by
    induction k with
    | zero => simp
    | succ k _ => simp [List.replicate_succ]; wr_omega
  wr_omega

theorem length_rpnOfFormula_le {lv le nv ne nV nE m : ℕ} (k : ℕ) (μ : VarMap nv ne nV nE m)
    (φ : Formula lv le nv ne nV nE) :
    (rpnOfFormula k μ φ).length ≤ (240 * (k + 1) + 10) * φ.encodeBody.length := by
  induction φ generalizing m with
  | vEq _ _ | eEq _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [rpnOfFormula, Formula.encodeBody]; try wr_omega
  | inc x e =>
    have hi := length_rpnInc_le k m (μ.v x).1 (μ.e e).1
    simp only [rpnOfFormula, Formula.encodeBody, List.length_cons, List.length_nil]
    wr_omega
  | neg φ ih =>
    have h := ih μ
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; wr_omega
  | and φ ψ ihφ ihψ =>
    have h1 := ihφ μ
    have h2 := ihψ μ
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h1 h2 ⊢
    have hmul : (240 * (k + 1) + 10) * (φ.encodeBody.length + ψ.encodeBody.length + 1) =
        (240 * (k + 1) + 10) * φ.encodeBody.length +
        (240 * (k + 1) + 10) * ψ.encodeBody.length + (240 * (k + 1) + 10) := by ring
    wr_omega
  | exV φ ih =>
    have h := ih μ.pushV
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; wr_omega
  | exE φ ih =>
    have h := ih μ.pushE
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; wr_omega
  | exVS φ ih =>
    have h := ih μ.pushVS
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; wr_omega
  | exES φ ih =>
    have h := ih μ.pushES
    simp only [rpnOfFormula, Formula.encodeBody, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; wr_omega

private theorem length_flatten_map_singleton (f : ℕ → RpnInstr) (n : ℕ) :
    ((List.range n).map fun i => [f i]).flatten.length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatten_append, ih]

theorem length_rpnOfQuery_le {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    (rpnOfQuery k φ).length ≤ 2 * (nV + nE) + (240 * (k + 1) + 10) * φ.encodeBody.length + 6 := by
  unfold rpnOfQuery
  rw [rpnBigAnd_flat, rpnBigAnd_flat]
  have h1 := length_flatten_map_singleton (fun i => RpnInstr.labPred 3 (nV + nE) 0 i) nV
  have h2 := length_flatten_map_singleton (fun j => RpnInstr.labPred 4 (nV + nE) 0 (nV + j)) nE
  have h3 := length_rpnOfFormula_le k (VarMap.init nV nE) φ
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range, rpnTop,
    List.length_cons, List.length_nil] at *
  wr_omega

end MinorDecomp.Mso
